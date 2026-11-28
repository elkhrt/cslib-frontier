module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
public import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
public import CslibFrontier.Logics.Propositional.Tseitin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Treewidth Duality, Minor Monotonicity, and Tseitin Resolution Lower Bounds

This module proves structural treewidth bounds and an exponential Resolution size lower bound for
bounded-degree linear-treewidth Tseitin formulas on top of `SimpleGraph.TreeDecomposition`,
`SimpleGraph.RootedTreeDecomposition`, `SimpleGraph.treewidth`, and
`Cslib.Logic.PL.CNF.tseitinFormula`:

* **Quotient, contraction, and minor treewidth bounds**:
  `treewidth_le_of_quotient_excess`, `treewidth_le_two_mul_add_one_of_two_to_one`, `MinorModel`,
  and `treewidth_le_of_minorModel`.
* **Balanced separators and cuts from tree decompositions**:
  `exists_balanced_separator_of_treewidth` and `exists_balanced_cut_of_treewidth`.
* **Rich-set treewidth duality**: `HasRichSet` and `treewidth_le_three_mul_of_not_hasRichSet`
  showing `¬ HasRichSet G k → G.treewidth ≤ 3 * k` by strong induction and binary gluing of rooted
  tree decompositions.
* **Tseitin Resolution width and size lower bounds**:
  `treewidth_le_six_mul_width_add_six_of_tseitin`, `tseitin_exp_le_of_refutableInSize_treewidth`,
  and `linear_tw_resolution_lower_bound`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution.TseitinTreewidth

open Cslib Cslib.Logic.PL Finset

/-! ### Quotient, Contraction, and Minor Treewidth Bounds -/

section TreewidthOperations

variable {V W : Type*}

/-- General fiber-size treewidth bound for a graph quotient: if `f : V → W` satisfies
`∀ u v, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)` and the total excess
`∑ w, (card (f ⁻¹' {w}) - 1)` is at most `k`, then `G.treewidth ≤ H.treewidth + k`. -/
theorem treewidth_le_of_quotient_excess [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hmap : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    {k : ℕ} (hexcess : (∑ w : W, (#(Finset.univ.filter fun v : V => f v = w) - 1)) ≤ k) :
    G.treewidth ≤ H.treewidth + k := by
  classical
  obtain ⟨m, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := H)
  let D' : G.TreeDecomposition (Fin m) :=
    { tree := D.tree
      isTree := D.isTree
      bag := fun t => Finset.univ.filter fun v => f v ∈ D.bag t
      exists_mem_bag := fun v => by
        obtain ⟨t, ht⟩ := D.exists_mem_bag (f v)
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        rcases hmap huv with heq | hadj
        · obtain ⟨t, ht⟩ := D.exists_mem_bag (f u)
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, heq ▸ ht⟩⟩
        · obtain ⟨t, hu, hv⟩ := D.exists_adj_mem_bag hadj
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
      preconnected_bag := fun v => by
        have heq : {t : Fin m | v ∈ Finset.univ.filter fun u => f u ∈ D.bag t} =
            {t : Fin m | f v ∈ D.bag t} := by
          ext t; simp
        rw [heq]
        exact D.preconnected_bag (f v) }
  refine (SimpleGraph.treewidth_le_width D').trans ((D'.width_le_iff).2 fun t => ?_)
  have hfib : #(D'.bag t) =
      ∑ w ∈ D.bag t, #(Finset.univ.filter fun v : V => f v = w) := by
    have hunion : D'.bag t =
        (D.bag t).biUnion fun w => Finset.univ.filter fun v : V => f v = w := by
      ext v; simp [D']
    rw [hunion, Finset.card_biUnion]
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.1 hv1).2.symm.trans (Finset.mem_filter.1 hv2).2)
  have hbound : ∑ w ∈ D.bag t, #(Finset.univ.filter fun v : V => f v = w) ≤
      #(D.bag t) + ∑ w ∈ D.bag t, (#(Finset.univ.filter fun v : V => f v = w) - 1) := by
    calc ∑ w ∈ D.bag t, #(Finset.univ.filter fun v : V => f v = w)
        ≤ ∑ w ∈ D.bag t, (1 + (#(Finset.univ.filter fun v : V => f v = w) - 1)) :=
          Finset.sum_le_sum fun _ _ => by omega
      _ = #(D.bag t) + ∑ w ∈ D.bag t, (#(Finset.univ.filter fun v : V => f v = w) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsub : ∑ w ∈ D.bag t, (#(Finset.univ.filter fun v : V => f v = w) - 1) ≤
      ∑ w : W, (#(Finset.univ.filter fun v : V => f v = w) - 1) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hbag : #(D.bag t) ≤ H.treewidth + 1 := hD ▸ D.card_bag_le t
  omega

/-- If `f : V → W` maps edges of `G` to equal vertices or edges of `H` and every fiber of `f` has
size at most `2`, then `G.treewidth ≤ 2 * H.treewidth + 1`. -/
theorem treewidth_le_two_mul_add_one_of_two_to_one [Fintype V] [Finite W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hmap : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    (hfiber : ∀ w : W, #(Finset.univ.filter fun v : V => f v = w) ≤ 2) :
    G.treewidth ≤ 2 * H.treewidth + 1 := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨m, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := H)
  let D' : G.TreeDecomposition (Fin m) :=
    { tree := D.tree
      isTree := D.isTree
      bag := fun t => Finset.univ.filter fun v => f v ∈ D.bag t
      exists_mem_bag := fun v => by
        obtain ⟨t, ht⟩ := D.exists_mem_bag (f v)
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        rcases hmap huv with heq | hadj
        · obtain ⟨t, ht⟩ := D.exists_mem_bag (f u)
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, heq ▸ ht⟩⟩
        · obtain ⟨t, hu, hv⟩ := D.exists_adj_mem_bag hadj
          exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
      preconnected_bag := fun v => by
        have heq : {t : Fin m | v ∈ Finset.univ.filter fun u => f u ∈ D.bag t} =
            {t : Fin m | f v ∈ D.bag t} := by
          ext t; simp
        rw [heq]
        exact D.preconnected_bag (f v) }
  refine (SimpleGraph.treewidth_le_width D').trans ((D'.width_le_iff).2 fun t => ?_)
  have hfib : #(D'.bag t) =
      ∑ w ∈ D.bag t, #(Finset.univ.filter fun v : V => f v = w) := by
    have hunion : D'.bag t =
        (D.bag t).biUnion fun w => Finset.univ.filter fun v : V => f v = w := by
      ext v; simp [D']
    rw [hunion, Finset.card_biUnion]
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.1 hv1).2.symm.trans (Finset.mem_filter.1 hv2).2)
  have hle : ∑ w ∈ D.bag t, #(Finset.univ.filter fun v : V => f v = w) ≤ 2 * #(D.bag t) := by
    calc ∑ w ∈ D.bag t, #(Finset.univ.filter fun v : V => f v = w)
        ≤ ∑ _w ∈ D.bag t, 2 := Finset.sum_le_sum fun w _ => hfiber w
      _ = 2 * #(D.bag t) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbag : #(D.bag t) ≤ H.treewidth + 1 := hD ▸ D.card_bag_le t
  omega

/-- A minor model of `H` in `G`: pairwise disjoint nonempty connected branch sets `φ w ⊆ V` such
that every edge of `H` is witnessed by an edge of `G` between the corresponding branch sets. -/
structure MinorModel (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- The branch set assigned to each vertex of `H`. -/
  branch : W → Finset V
  /-- Each branch set is nonempty. -/
  nonempty : ∀ w, (branch w).Nonempty
  /-- Distinct vertices of `H` have disjoint branch sets. -/
  disjoint : ∀ ⦃w₁ w₂⦄, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)
  /-- Each branch set induces a connected subgraph of `G`. -/
  preconnected : ∀ w, (G.induce (branch w : Set V)).Preconnected
  /-- Every edge of `H` has a witnessing edge of `G` between the corresponding branch sets. -/
  adj_witness : ∀ ⦃u v⦄, H.Adj u v → ∃ x ∈ branch u, ∃ y ∈ branch v, G.Adj x y

/-- **Minor monotonicity of treewidth**: if `H` has a minor model in a finite graph `G`, then
`H.treewidth ≤ G.treewidth`. -/
theorem treewidth_le_of_minorModel [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (M : MinorModel H G) : H.treewidth ≤ G.treewidth := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨m, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := G)
  let D' : H.TreeDecomposition (Fin m) :=
    { tree := D.tree
      isTree := D.isTree
      bag := fun t => Finset.univ.filter fun w : W => (M.branch w ∩ D.bag t).Nonempty
      exists_mem_bag := fun w => by
        obtain ⟨x, hx⟩ := M.nonempty w
        obtain ⟨t, ht⟩ := D.exists_mem_bag x
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.2 ⟨hx, ht⟩⟩⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        obtain ⟨x, hx, y, hy, hxy⟩ := M.adj_witness huv
        obtain ⟨t, hxt, hyt⟩ := D.exists_adj_mem_bag hxy
        exact ⟨t,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.2 ⟨hx, hxt⟩⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨y, Finset.mem_inter.2 ⟨hy, hyt⟩⟩⟩⟩
      preconnected_bag := fun w => by
        let S : Set (Fin m) := {t | w ∈ Finset.univ.filter fun u => (M.branch u ∩ D.bag t).Nonempty}
        have hstep : ∀ {a b : ↥(M.branch w : Set V)},
            (G.induce (M.branch w : Set V)).Walk a b →
            ∀ (t₁ t₂ : Fin m) (h1 : a.1 ∈ D.bag t₁) (h2 : b.1 ∈ D.bag t₂),
              (D.tree.induce S).Reachable
                ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  ⟨a.1, Finset.mem_inter.2 ⟨a.2, h1⟩⟩⟩⟩
                ⟨t₂, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  ⟨b.1, Finset.mem_inter.2 ⟨b.2, h2⟩⟩⟩⟩ := by
          intro a b p
          induction p with
          | nil =>
            intro t₁ t₂ h1 h2
            let f : D.tree.induce {t | _ ∈ D.bag t} →g D.tree.induce S :=
              { toFun := fun t => ⟨t.1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  ⟨_, Finset.mem_inter.2 ⟨(‹↥(M.branch w : Set V)›).2, t.2⟩⟩⟩⟩
                map_rel' := fun h => h }
            exact (D.preconnected_bag _ ⟨t₁, h1⟩ ⟨t₂, h2⟩).map f
          | @cons x y z hadj q ih =>
            intro t₁ t₂ hx1 hz2
            obtain ⟨t', hxt', hyt'⟩ := D.exists_adj_mem_bag hadj
            let f : D.tree.induce {t | x.1 ∈ D.bag t} →g D.tree.induce S :=
              { toFun := fun t => ⟨t.1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  ⟨x.1, Finset.mem_inter.2 ⟨x.2, t.2⟩⟩⟩⟩
                map_rel' := fun h => h }
            exact ((D.preconnected_bag x.1 ⟨t₁, hx1⟩ ⟨t', hxt'⟩).map f).trans (ih t' t₂ hyt' hz2)
        rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.1 ht₁).2
        obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.1 ht₂).2
        obtain ⟨hx₁b, hx₁t⟩ := Finset.mem_inter.1 hx₁
        obtain ⟨hx₂b, hx₂t⟩ := Finset.mem_inter.1 hx₂
        obtain ⟨p⟩ := M.preconnected w ⟨x₁, hx₁b⟩ ⟨x₂, hx₂b⟩
        exact hstep p t₁ t₂ hx₁t hx₂t }
  refine (SimpleGraph.treewidth_le_width D').trans ((D'.width_le_iff).2 fun t => ?_)
  have hcard : #(D'.bag t) ≤ #(D.bag t) := by
    by_cases hne : (D'.bag t).Nonempty
    · obtain ⟨w₀, _⟩ := hne
      obtain ⟨v₀, _⟩ := M.nonempty w₀
      have hex : ∀ w ∈ D'.bag t, ∃ x ∈ D.bag t, x ∈ M.branch w := fun w hw => by
        obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hw).2
        exact ⟨x, (Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hx).1⟩
      choose g hgD hgB using hex
      refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ D'.bag t then g w hw else v₀)
        (fun w hw => by
          have hw' : w ∈ D'.bag t := Finset.mem_coe.1 hw
          simpa [hw'] using hgD w hw') fun w₁ hw₁ w₂ hw₂ heq => ?_
      simp only [Finset.mem_coe] at hw₁ hw₂
      simp only [hw₁, hw₂, dite_true] at heq
      by_contra hne'
      exact Finset.disjoint_left.1 (M.disjoint hne') (hgB w₁ hw₁) (heq ▸ hgB w₂ hw₂)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  exact hcard.trans (hD ▸ D.card_bag_le t)

end TreewidthOperations

/-! ### Connected Components After Vertex Deletion and Balanced Separators -/

section ComponentsAndSeparators

variable {V : Type*}

/-- The connected component of `u` in `G - X` (empty if `u ∈ X`). -/
noncomputable def compSet [Fintype V] (G : SimpleGraph V) (X : Finset V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ (hu : u ∉ X) (hv : v ∉ X), (G.induce {x : V | x ∉ X}).Reachable ⟨u, hu⟩ ⟨v, hv⟩

/-- Membership characterization for `compSet`. -/
theorem mem_compSet [Fintype V] {G : SimpleGraph V} {X : Finset V} {u v : V} :
    v ∈ compSet G X u ↔
      ∃ (hu : u ∉ X) (hv : v ∉ X), (G.induce {x : V | x ∉ X}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp [compSet]

/-- Every vertex in `compSet G X u` lies outside `X`. -/
theorem notMem_of_mem_compSet [Fintype V] {G : SimpleGraph V} {X : Finset V} {u v : V}
    (hv : v ∈ compSet G X u) : v ∉ X :=
  (mem_compSet.1 hv).2.1

/-- Any vertex `u ∉ X` belongs to its own component `compSet G X u`. -/
theorem self_mem_compSet [Fintype V] {G : SimpleGraph V} {X : Finset V} {u : V} (hu : u ∉ X) :
    u ∈ compSet G X u :=
  mem_compSet.2 ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

/-- `compSet G X u` is symmetric in `u` and `v`. -/
theorem mem_compSet_comm [Fintype V] {G : SimpleGraph V} {X : Finset V} {u v : V} :
    v ∈ compSet G X u ↔ u ∈ compSet G X v := by
  simp only [mem_compSet]
  exact ⟨fun ⟨hu, hv, hr⟩ => ⟨hv, hu, hr.symm⟩, fun ⟨hv, hu, hr⟩ => ⟨hu, hv, hr.symm⟩⟩

/-- Vertices in the same component of `G - X` have equal `compSet`. -/
theorem compSet_eq_of_mem [Fintype V] {G : SimpleGraph V} {X : Finset V} {u v : V}
    (hv : v ∈ compSet G X u) : compSet G X v = compSet G X u := by
  obtain ⟨hu, hv', hrv⟩ := mem_compSet.1 hv
  ext w
  simp only [mem_compSet]
  exact ⟨fun ⟨_, hw, hr⟩ => ⟨hu, hw, hrv.trans hr⟩,
    fun ⟨_, hw, hr⟩ => ⟨hv', hw, hrv.symm.trans hr⟩⟩

/-- `compSet G X u` is closed under edges of `G` whose endpoint lies outside `X`. -/
theorem compSet_adj_mem [Fintype V] {G : SimpleGraph V} {X : Finset V} {u v w : V}
    (hv : v ∈ compSet G X u) (hvw : G.Adj v w) (hw : w ∉ X) : w ∈ compSet G X u := by
  obtain ⟨hu, hv', hrv⟩ := mem_compSet.1 hv
  exact mem_compSet.2 ⟨hu, hw, hrv.trans (SimpleGraph.Adj.reachable (G := G.induce _) hvw)⟩

/-- Deleting fewer vertices can only enlarge components:
`X₁ ⊆ X₂ → compSet G X₂ u ⊆ compSet G X₁ u`. -/
theorem compSet_subset_of_subset [Fintype V] {G : SimpleGraph V} {X₁ X₂ : Finset V}
    (hsub : X₁ ⊆ X₂) (u : V) : compSet G X₂ u ⊆ compSet G X₁ u := by
  intro v hv
  obtain ⟨hu, hv', hr⟩ := mem_compSet.1 hv
  let f : G.induce {x : V | x ∉ X₂} →g G.induce {x : V | x ∉ X₁} :=
    { toFun := fun x => ⟨x.1, fun hx => x.2 (hsub hx)⟩
      map_rel' := fun h => h }
  exact mem_compSet.2 ⟨fun h => hu (hsub h), fun h => hv' (hsub h), hr.map f⟩

private theorem exists_parent_iterate_zero {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) (t : Fin (n + 1)) : ∃ a, R.parent^[a] t = 0 := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases ht : t = 0
    · exact ⟨0, ht⟩
    · obtain ⟨a, ha⟩ := ih (R.parent t) (R.parent_lt t ht)
      exact ⟨a + 1, by rwa [Function.iterate_succ_apply]⟩

private theorem mem_bag_parent_of_ancestor_split {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) {c t₁ t₂ : Fin (n + 1)} {v : V}
    (hv1 : v ∈ R.bag t₁) (hv2 : v ∈ R.bag t₂)
    (hanc1 : ∃ a, R.parent^[a] t₁ = c) (hanc2 : ¬ ∃ b, R.parent^[b] t₂ = c) :
    v ∈ R.bag (R.parent c) := by
  obtain ⟨a₁, ha₁⟩ := hanc1
  obtain ⟨a, ha⟩ := R.exists_iterate_eq_top hv1
  obtain ⟨b, hb⟩ := R.exists_iterate_eq_top hv2
  have hlt : a₁ < a := by
    by_contra hle
    push Not at hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
    have htop_c : R.parent^[d] (R.top v) = c := by
      rw [← ha, ← Function.iterate_add_apply, ← hd, ha₁]
    exact hanc2 ⟨d + b, by rw [Function.iterate_add_apply, hb, htop_c]⟩
  have hpar_eq : R.parent^[a₁ + 1] t₁ = R.parent c := by
    rw [Function.iterate_succ_apply', ha₁]
  exact hpar_eq ▸ R.mem_bag_parent_iterate hv1 ha (Nat.succ_le_of_lt hlt)

/-- **Balanced 1/2-separator from treewidth**: every nonempty finite graph `G` has a separator
`X` of size at most `G.treewidth + 1` such that every connected component of `G - X` has at most
`Fintype.card V / 2` vertices. -/
theorem exists_balanced_separator_of_treewidth [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ X : Finset V, #X ≤ G.treewidth + 1 ∧ ∀ u : V, 2 * #(compSet G X u) ≤ Fintype.card V := by
  classical
  obtain ⟨n, R, hR⟩ := SimpleGraph.treewidth_le_iff_exists_rooted.1 (le_refl G.treewidth)
  let isAnc : Fin (n + 1) → Fin (n + 1) → Prop := fun i t => ∃ a, R.parent^[a] t = i
  let cover : Fin (n + 1) → Finset V := fun i =>
    Finset.univ.filter fun v => ∃ t, isAnc i t ∧ v ∈ R.bag t
  have hcov0 : cover 0 = Finset.univ := by
    ext v
    simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨t, ht⟩ := R.exists_mem_bag v
    exact ⟨t, exists_parent_iterate_zero R t, ht⟩
  let heavy : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i => Fintype.card V < 2 * #(cover i)
  have h0_heavy : (0 : Fin (n + 1)) ∈ heavy := by
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, hcov0, Finset.card_univ]
    have hpos := Fintype.card_pos (α := V)
    omega
  let i : Fin (n + 1) := heavy.max' ⟨0, h0_heavy⟩
  have hi_heavy : Fintype.card V < 2 * #(cover i) :=
    (Finset.mem_filter.1 (Finset.max'_mem heavy ⟨0, h0_heavy⟩)).2
  have hi_max : ∀ j : Fin (n + 1), i < j → 2 * #(cover j) ≤ Fintype.card V := fun j hj => by
    by_contra hlt
    push Not at hlt
    have hj_mem : j ∈ heavy := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    exact not_lt_of_ge (Finset.le_max' heavy j hj_mem) hj
  refine ⟨R.bag i, (R.card_bag_le i).trans (Nat.succ_le_succ hR), fun u => ?_⟩
  by_cases hu : u ∈ R.bag i
  · have hemp : compSet G (R.bag i) u = ∅ := by
      ext v; simp [mem_compSet, hu]
    simp [hemp]
  · -- Closure of `cover c` under edges of `G - R.bag i` for any child `c` of `i`.
    have hchild_closed : ∀ (c : Fin (n + 1)), R.parent c = i →
        ∀ {x y : V}, x ∉ R.bag i → y ∉ R.bag i → G.Adj x y →
          (x ∈ cover c ↔ y ∈ cover c) := by
      intro c hpc x y hx hy hxy
      obtain ⟨s, hxs, hys⟩ := R.exists_adj_mem_bag hxy
      constructor
      · intro hxc
        obtain ⟨t, ht, hxt⟩ := (Finset.mem_filter.1 hxc).2
        have hcs : isAnc c s := by
          by_contra hnot
          exact hx (hpc ▸ mem_bag_parent_of_ancestor_split R hxt hxs ht hnot)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hcs, hys⟩
      · intro hyc
        obtain ⟨t, ht, hyt⟩ := (Finset.mem_filter.1 hyc).2
        have hcs : isAnc c s := by
          by_contra hnot
          exact hy (hpc ▸ mem_bag_parent_of_ancestor_split R hyt hys ht hnot)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hcs, hxs⟩
    -- Every `v ∈ cover i \ R.bag i` lies in `cover c` for some child `c` of `i`.
    have hex_child : ∀ {v : V}, v ∈ cover i → v ∉ R.bag i →
        ∃ c : Fin (n + 1), c ≠ 0 ∧ R.parent c = i ∧ v ∈ cover c := by
      intro v hvi hvnot
      obtain ⟨t, ⟨a, ha⟩, hvt⟩ := (Finset.mem_filter.1 hvi).2
      have hne : t ≠ i := fun h => hvnot (h ▸ hvt)
      have hclimb : ∀ (k : ℕ) (t₀ : Fin (n + 1)), R.parent^[k] t₀ = i → t₀ ≠ i →
          ∃ c : Fin (n + 1), c ≠ 0 ∧ R.parent c = i ∧ isAnc c t₀ := by
        intro k
        induction k with
        | zero => intro _ h1 h2; exact absurd h1 h2
        | succ k ih =>
          intro t₀ hiter ht0ne
          by_cases hpar_i : R.parent t₀ = i
          · refine ⟨t₀, ?_, hpar_i, ⟨0, rfl⟩⟩
            intro ht0
            subst ht0
            rw [R.parent_zero] at hpar_i
            exact ht0ne hpar_i
          · rw [Function.iterate_succ_apply] at hiter
            obtain ⟨c, hc0, hpc, ⟨d, hd⟩⟩ := ih (R.parent t₀) hiter hpar_i
            exact ⟨c, hc0, hpc, ⟨d + 1, by rwa [Function.iterate_succ_apply]⟩⟩
      obtain ⟨c, hc0, hpc, hanc⟩ := hclimb a t ha hne
      exact ⟨c, hc0, hpc, Finset.mem_filter.2 ⟨Finset.mem_univ _, t, hanc, hvt⟩⟩
    by_cases hui : u ∈ cover i
    · obtain ⟨c, hc0, hpc, huc⟩ := hex_child hui hu
      have hsub : compSet G (R.bag i) u ⊆ cover c := by
        intro v hv
        obtain ⟨hu', hv', hr⟩ := mem_compSet.1 hv
        obtain ⟨p⟩ := hr
        have hwalk : ∀ {a b : ↥{x : V | x ∉ R.bag i}},
            (G.induce {x : V | x ∉ R.bag i}).Walk a b → a.1 ∈ cover c → b.1 ∈ cover c := by
          intro a b p
          induction p with
          | nil => intro h; exact h
          | @cons x y z hadj _ ih =>
            intro hx
            exact ih ((hchild_closed c hpc x.2 y.2 hadj).1 hx)
        exact hwalk p huc
      have hic : i < c := hpc ▸ R.parent_lt c hc0
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans (hi_max c hic)
    · have hsub : compSet G (R.bag i) u ⊆ Finset.univ \ cover i := by
        intro v hv
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
        intro hvi
        obtain ⟨hu', hv', hr⟩ := mem_compSet.1 hv
        obtain ⟨c, _, hpc, hvc⟩ := hex_child hvi hv'
        obtain ⟨p⟩ := hr.symm
        have hwalk : ∀ {a b : ↥{x : V | x ∉ R.bag i}},
            (G.induce {x : V | x ∉ R.bag i}).Walk a b → a.1 ∈ cover c → b.1 ∈ cover c := by
          intro a b p
          induction p with
          | nil => intro h; exact h
          | @cons x y z hadj _ ih =>
            intro hx
            exact ih ((hchild_closed c hpc x.2 y.2 hadj).1 hx)
        have huc : u ∈ cover c := hwalk p hvc
        obtain ⟨t, ⟨a, ha⟩, hut⟩ := (Finset.mem_filter.1 huc).2
        exact hui (Finset.mem_filter.2 ⟨Finset.mem_univ _, t,
          ⟨a + 1, by rw [Function.iterate_succ_apply', ha, hpc]⟩, hut⟩)
      have hcard : #(Finset.univ \ cover i) = Fintype.card V - #(cover i) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hle := Finset.card_le_card hsub
      omega

/-- **Balanced vertex cut from treewidth**: if `4 * (G.treewidth + 1) ≤ 3 * Fintype.card V`,
there exist disjoint `X, S : Finset V` with `#X ≤ G.treewidth + 1`, `N / 4 ≤ #S ≤ N / 2`, and
all external neighbors of `S` lying inside `X`. -/
theorem exists_balanced_cut_of_treewidth [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hsmall : 4 * (G.treewidth + 1) ≤ 3 * Fintype.card V) :
    ∃ X S : Finset V, #X ≤ G.treewidth + 1 ∧ Disjoint S X ∧
      Fintype.card V ≤ 4 * #S ∧ 2 * #S ≤ Fintype.card V ∧
      ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S ∨ v ∈ X := by
  classical
  obtain ⟨X, hXcard, hcomp⟩ := exists_balanced_separator_of_treewidth G
  set N := Fintype.card V
  by_cases hex : ∃ u : V, N ≤ 4 * #(compSet G X u)
  · obtain ⟨u, hu⟩ := hex
    refine ⟨X, compSet G X u, hXcard, Finset.disjoint_left.2 fun v hv => notMem_of_mem_compSet hv,
      hu, hcomp u, fun x hx y hxy => ?_⟩
    by_cases hyX : y ∈ X
    · exact Or.inr hyX
    · exact Or.inl (compSet_adj_mem hx hxy hyX)
  · push Not at hex
    -- Accumulate distinct components greedily from `Finset.univ \ X` until `N ≤ 4 * #S`.
    have hgreed : ∀ (R S : Finset V), R ⊆ Finset.univ \ X → Disjoint S X → Disjoint S R →
        (∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S ∨ v ∈ X) →
        (∀ u ∈ R, compSet G X u ⊆ R) →
        4 * #S < N → N ≤ 4 * (#S + #R) →
        ∃ S' : Finset V, Disjoint S' X ∧ N ≤ 4 * #S' ∧ 2 * #S' ≤ N ∧
          ∀ u ∈ S', ∀ v, G.Adj u v → v ∈ S' ∨ v ∈ X := by
      intro R
      induction R using Finset.strongInduction with
      | H R ih =>
        intro S hRX hSX hSR hSclosed hRclosed hSsmall htot
        have hRne : R.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.card_empty] at htot
          omega
        obtain ⟨u, huR⟩ := hRne
        let C := compSet G X u
        have hCR : C ⊆ R := hRclosed u huR
        have huX : u ∉ X := (Finset.mem_sdiff.1 (hRX huR)).2
        have huC : u ∈ C := self_mem_compSet huX
        have hCne : C.Nonempty := ⟨u, huC⟩
        have hCS_disj : Disjoint S C := hSR.mono_right hCR
        have hCX_disj : Disjoint C X :=
          Finset.disjoint_left.2 fun v hv => notMem_of_mem_compSet hv
        let S₁ := S ∪ C
        have hS₁_card : #S₁ = #S + #C := Finset.card_union_of_disjoint hCS_disj
        have hS₁X : Disjoint S₁ X := Finset.disjoint_union_left.2 ⟨hSX, hCX_disj⟩
        have hS₁closed : ∀ a ∈ S₁, ∀ b, G.Adj a b → b ∈ S₁ ∨ b ∈ X := by
          intro a ha b hab
          rcases Finset.mem_union.1 ha with haS | haC
          · rcases hSclosed a haS b hab with hbS | hbX
            · exact Or.inl (Finset.mem_union_left _ hbS)
            · exact Or.inr hbX
          · by_cases hbX : b ∈ X
            · exact Or.inr hbX
            · exact Or.inl (Finset.mem_union_right _ (compSet_adj_mem haC hab hbX))
        by_cases hdone : N ≤ 4 * #S₁
        · have hCu : 4 * #C < N := hex u
          refine ⟨S₁, hS₁X, hdone, by omega, hS₁closed⟩
        · push Not at hdone
          have hR'lt : R \ C ⊂ R := Finset.sdiff_ssubset hCR hCne
          have hR'X : R \ C ⊆ Finset.univ \ X := Finset.sdiff_subset.trans hRX
          have hS₁R' : Disjoint S₁ (R \ C) := Finset.disjoint_union_left.2
            ⟨hSR.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
          have hR'closed : ∀ w ∈ R \ C, compSet G X w ⊆ R \ C := by
            intro w hw v hv
            refine Finset.mem_sdiff.2 ⟨hRclosed w (Finset.mem_sdiff.1 hw).1 hv, fun hvC => ?_⟩
            have hcw : compSet G X w = C := by
              rw [← compSet_eq_of_mem hv, compSet_eq_of_mem hvC]
            have hwX : w ∉ X := (Finset.mem_sdiff.1 (hRX (Finset.mem_sdiff.1 hw).1)).2
            exact (Finset.mem_sdiff.1 hw).2 (hcw ▸ self_mem_compSet hwX)
          have htot' : N ≤ 4 * (#S₁ + #(R \ C)) := by
            have := Finset.card_sdiff_of_subset hCR
            omega
          exact ih (R \ C) hR'lt S₁ hR'X hS₁X hS₁R' hS₁closed hR'closed hdone htot'
    have hcard_rem : #(Finset.univ \ X) = N - #X := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hNpos : 0 < N := Fintype.card_pos
    obtain ⟨S, hSX, hS1, hS2, hScl⟩ := hgreed (Finset.univ \ X) ∅ (Subset.refl _)
      (Finset.disjoint_empty_left X) (Finset.disjoint_empty_left _) (by simp)
      (fun u _ v hv => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, notMem_of_mem_compSet hv⟩)
      (by simp; omega) (by rw [Finset.card_empty, zero_add, hcard_rem]; omega)
    exact ⟨X, S, hXcard, hSX, hS1, hS2, hScl⟩

end ComponentsAndSeparators

/-! ### Robertson–Seymour Rich-Set Duality (`¬ HasRichSet G k → G.treewidth ≤ 3 * k`) -/

section RichSetDuality

variable {V : Type*}

/-- `HasRichSet G k` states that there exists a vertex set `W` with no `W`-balanced separator of
size at most `k`: for every `X` with `#X ≤ k`, some connected component of `G - X` meets `W` in
strictly more than `#W / 2` vertices. -/
def HasRichSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ W : Finset V, ∀ X : Finset V, #X ≤ k → ∃ u : V, u ∉ X ∧ #W < 2 * #(compSet G X u ∩ W)

/-- Binary gluing of two rooted tree decompositions of induced subgraphs `G[U₀]` and `G[U₁]` along
a separator `B ⊆ U₀` such that `U₀ ∩ U₁ ⊆ B`, `B ⊆ R₀.bag 0`, `U₁ ∩ B ⊆ R₁.bag 0`, and every edge
between `U₀` and `U₁` lies inside `U₀` or inside `U₁`. -/
private noncomputable def glueRooted {G : SimpleGraph V} [DecidableEq V]
    {U₀ U₁ B : Finset V} {n₀ n₁ : ℕ}
    (R₀ : (G.induce (U₀ : Set V)).RootedTreeDecomposition n₀)
    (R₁ : (G.induce (U₁ : Set V)).RootedTreeDecomposition n₁)
    (hBU₀ : B ⊆ U₀) (hinter : U₀ ∩ U₁ ⊆ B)
    (hB0 : ∀ u (hu : u ∈ B), ⟨u, hBU₀ hu⟩ ∈ R₀.bag 0)
    (hB1 : ∀ u (hu : u ∈ U₁), u ∈ B → ⟨u, hu⟩ ∈ R₁.bag 0)
    (hedge : ∀ u ∈ U₀, ∀ v ∈ U₁, G.Adj u v → v ∈ U₀ ∨ u ∈ U₁) :
    (G.induce ((U₀ ∪ U₁ : Finset V) : Set V)).RootedTreeDecomposition (n₀ + n₁ + 1) := by
  classical
  let emb₀ : ↥(U₀ : Set V) ↪ ↥((U₀ ∪ U₁ : Finset V) : Set V) :=
    ⟨fun x => ⟨x.1, Finset.mem_union_left U₁ x.2⟩,
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let emb₁ : ↥(U₁ : Set V) ↪ ↥((U₀ ∪ U₁ : Finset V) : Set V) :=
    ⟨fun x => ⟨x.1, Finset.mem_union_right U₀ x.2⟩,
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let par : Fin (n₀ + n₁ + 2) → Fin (n₀ + n₁ + 2) := fun i =>
    if hi : i.val < n₀ + 1 then
      ⟨(R₀.parent ⟨i.val, hi⟩).val, by omega⟩
    else if h0 : i.val = n₀ + 1 then
      0
    else
      ⟨n₀ + 1 + (R₁.parent ⟨i.val - (n₀ + 1), by omega⟩).val, by omega⟩
  have hpar_lt0 : ∀ (k : Fin (n₀ + n₁ + 2)) (hk : k.val < n₀ + 1),
      par k = ⟨(R₀.parent ⟨k.val, hk⟩).val, by omega⟩ := fun k hk => by
    dsimp only [par]; simp only [hk, ↓reduceDIte]
  have hpar_mid : ∀ (k : Fin (n₀ + n₁ + 2)) (hk : ¬ k.val < n₀ + 1) (hk1 : k.val = n₀ + 1),
      par k = 0 := fun k hk hk1 => by
    dsimp only [par]; simp only [hk, ↓reduceDIte]; simp only [hk1, ↓reduceDIte]
  have hpar_gt : ∀ (k : Fin (n₀ + n₁ + 2)) (hk : ¬ k.val < n₀ + 1) (hk1 : k.val ≠ n₀ + 1),
      par k = ⟨n₀ + 1 + (R₁.parent ⟨k.val - (n₀ + 1), by omega⟩).val, by omega⟩ :=
    fun k hk hk1 => by
      dsimp only [par]; simp only [hk, hk1, ↓reduceDIte]
  let bg : Fin (n₀ + n₁ + 2) → Finset ↥((U₀ ∪ U₁ : Finset V) : Set V) := fun i =>
    if hi : i.val < n₀ + 1 then
      (R₀.bag ⟨i.val, hi⟩).map emb₀
    else
      (R₁.bag ⟨i.val - (n₀ + 1), by omega⟩).map emb₁
  have hmem_bg₀ : ∀ (i : Fin (n₀ + n₁ + 2)) (hi : i.val < n₀ + 1)
      (v : ↥((U₀ ∪ U₁ : Finset V) : Set V)),
      v ∈ bg i ↔ ∃ hv : v.1 ∈ U₀, ⟨v.1, hv⟩ ∈ R₀.bag ⟨i.val, hi⟩ := by
    intro i hi v
    dsimp only [bg]
    simp only [hi, ↓reduceDIte, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hx⟩, hmem, heq⟩
      have hxv : x = v.1 := congrArg Subtype.val heq
      subst hxv; exact ⟨hx, hmem⟩
    · rintro ⟨hv, hmem⟩
      exact ⟨⟨v.1, hv⟩, hmem, Subtype.ext rfl⟩
  have hmem_bg₁ : ∀ (i : Fin (n₀ + n₁ + 2)) (hi : ¬ i.val < n₀ + 1)
      (v : ↥((U₀ ∪ U₁ : Finset V) : Set V)),
      v ∈ bg i ↔ ∃ hv : v.1 ∈ U₁, ⟨v.1, hv⟩ ∈ R₁.bag ⟨i.val - (n₀ + 1), by omega⟩ := by
    intro i hi v
    dsimp only [bg]
    simp only [hi, ↓reduceDIte, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hx⟩, hmem, heq⟩
      have hxv : x = v.1 := congrArg Subtype.val heq
      subst hxv; exact ⟨hx, hmem⟩
    · rintro ⟨hv, hmem⟩
      exact ⟨⟨v.1, hv⟩, hmem, Subtype.ext rfl⟩
  have hmem_bg₁_shift : ∀ (j : Fin (n₁ + 1)) (v : ↥((U₀ ∪ U₁ : Finset V) : Set V)),
      v ∈ bg ⟨n₀ + 1 + j.val, by omega⟩ ↔ ∃ hv : v.1 ∈ U₁, ⟨v.1, hv⟩ ∈ R₁.bag j := by
    intro j v
    rw [hmem_bg₁ ⟨n₀ + 1 + j.val, by omega⟩ (by dsimp only; omega)]
    have hidx : (⟨(⟨n₀ + 1 + j.val, by omega⟩ : Fin (n₀ + n₁ + 2)).val - (n₀ + 1), by
        dsimp only; omega⟩ : Fin (n₁ + 1)) = j := by
      ext; dsimp only; omega
    rw [hidx]
  refine
    { parent := par
      parent_zero := by
        ext
        rw [hpar_lt0 0 (Nat.zero_lt_succ _)]
        change (R₀.parent 0).val = 0
        rw [R₀.parent_zero]; rfl
      parent_lt := fun i hi => by
        rw [Fin.lt_def]
        by_cases hlt : i.val < n₀ + 1
        · rw [hpar_lt0 i hlt]
          have hi0 : (⟨i.val, hlt⟩ : Fin (n₀ + 1)) ≠ 0 := fun h => by
            have hval := congrArg Fin.val h
            exact hi (Fin.ext hval)
          exact R₀.parent_lt ⟨i.val, hlt⟩ hi0
        · by_cases h0 : i.val = n₀ + 1
          · rw [hpar_mid i hlt h0]; simp only [Fin.val_zero]; omega
          · rw [hpar_gt i hlt h0]
            have hj0 : (⟨i.val - (n₀ + 1), by omega⟩ : Fin (n₁ + 1)) ≠ 0 := fun h => by
              have hval := congrArg Fin.val h
              dsimp only at hval
              change i.val - (n₀ + 1) = 0 at hval
              omega
            have hlt1 := R₁.parent_lt ⟨i.val - (n₀ + 1), by omega⟩ hj0
            change n₀ + 1 + (R₁.parent ⟨i.val - (n₀ + 1), by omega⟩).val < i.val
            have : (R₁.parent ⟨i.val - (n₀ + 1), by omega⟩).val < i.val - (n₀ + 1) := hlt1
            omega
      bag := bg
      exists_mem_bag := fun v => by
        rcases Finset.mem_union.1 v.2 with hv0 | hv1
        · obtain ⟨i, hi⟩ := R₀.exists_mem_bag ⟨v.1, hv0⟩
          exact ⟨⟨i.val, by omega⟩, (hmem_bg₀ _ i.isLt v).2 ⟨hv0, hi⟩⟩
        · obtain ⟨j, hj⟩ := R₁.exists_mem_bag ⟨v.1, hv1⟩
          exact ⟨⟨n₀ + 1 + j.val, by omega⟩, (hmem_bg₁_shift j v).2 ⟨hv1, hj⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        have huvG : G.Adj u.1 v.1 := huv
        rcases Finset.mem_union.1 u.2 with hu0 | hu1 <;>
          rcases Finset.mem_union.1 v.2 with hv0 | hv1
        · obtain ⟨i, hui, hvi⟩ :=
            R₀.exists_adj_mem_bag (u := ⟨u.1, hu0⟩) (v := ⟨v.1, hv0⟩) huvG
          exact ⟨⟨i.val, by omega⟩, (hmem_bg₀ _ i.isLt u).2 ⟨hu0, hui⟩,
            (hmem_bg₀ _ i.isLt v).2 ⟨hv0, hvi⟩⟩
        · rcases hedge u.1 hu0 v.1 hv1 huvG with hv0 | hu1
          · obtain ⟨i, hui, hvi⟩ :=
              R₀.exists_adj_mem_bag (u := ⟨u.1, hu0⟩) (v := ⟨v.1, hv0⟩) huvG
            exact ⟨⟨i.val, by omega⟩, (hmem_bg₀ _ i.isLt u).2 ⟨hu0, hui⟩,
              (hmem_bg₀ _ i.isLt v).2 ⟨hv0, hvi⟩⟩
          · obtain ⟨j, huj, hvj⟩ :=
              R₁.exists_adj_mem_bag (u := ⟨u.1, hu1⟩) (v := ⟨v.1, hv1⟩) huvG
            exact ⟨⟨n₀ + 1 + j.val, by omega⟩, (hmem_bg₁_shift j u).2 ⟨hu1, huj⟩,
              (hmem_bg₁_shift j v).2 ⟨hv1, hvj⟩⟩
        · rcases hedge v.1 hv0 u.1 hu1 huvG.symm with hu0 | hv1
          · obtain ⟨i, hui, hvi⟩ :=
              R₀.exists_adj_mem_bag (u := ⟨u.1, hu0⟩) (v := ⟨v.1, hv0⟩) huvG
            exact ⟨⟨i.val, by omega⟩, (hmem_bg₀ _ i.isLt u).2 ⟨hu0, hui⟩,
              (hmem_bg₀ _ i.isLt v).2 ⟨hv0, hvi⟩⟩
          · obtain ⟨j, huj, hvj⟩ :=
              R₁.exists_adj_mem_bag (u := ⟨u.1, hu1⟩) (v := ⟨v.1, hv1⟩) huvG
            exact ⟨⟨n₀ + 1 + j.val, by omega⟩, (hmem_bg₁_shift j u).2 ⟨hu1, huj⟩,
              (hmem_bg₁_shift j v).2 ⟨hv1, hvj⟩⟩
        · obtain ⟨j, huj, hvj⟩ :=
            R₁.exists_adj_mem_bag (u := ⟨u.1, hu1⟩) (v := ⟨v.1, hv1⟩) huvG
          exact ⟨⟨n₀ + 1 + j.val, by omega⟩, (hmem_bg₁_shift j u).2 ⟨hu1, huj⟩,
            (hmem_bg₁_shift j v).2 ⟨hv1, hvj⟩⟩
      top_unique := fun v i j hi hit hj hjt => by
        have hpar_not_top_B : ∀ (k : Fin (n₀ + n₁ + 2)), v.1 ∈ B → v ∈ bg k →
            (k = 0 ∨ v ∉ bg (par k)) → k = 0 := by
          intro k hvB hvk hkt
          rcases hkt with rfl | hnot
          · rfl
          · exfalso
            by_cases hk : k.val < n₀ + 1
            · obtain ⟨hv0, hmem0⟩ := (hmem_bg₀ k hk v).1 hvk
              have hk0 : (⟨k.val, hk⟩ : Fin (n₀ + 1)) = 0 := by
                refine R₀.top_unique ⟨v.1, hv0⟩ ⟨k.val, hk⟩ 0 hmem0 ?_ (hB0 v.1 hvB) (Or.inl rfl)
                right
                intro hpar_mem
                apply hnot
                rw [hpar_lt0 k hk]
                exact (hmem_bg₀ _ (R₀.parent ⟨k.val, hk⟩).isLt v).2 ⟨hv0, hpar_mem⟩
              have hkz : k = 0 := Fin.ext (by simpa using congrArg Fin.val hk0)
              subst hkz
              apply hnot
              have hpar0 : par 0 = 0 := by
                ext
                rw [hpar_lt0 0 (Nat.zero_lt_succ _)]
                change (R₀.parent 0).val = 0
                rw [R₀.parent_zero]; rfl
              rw [hpar0]
              exact (hmem_bg₀ 0 (Nat.zero_lt_succ _) v).2 ⟨hv0, hB0 v.1 hvB⟩
            · by_cases hk1 : k.val = n₀ + 1
              · apply hnot
                rw [hpar_mid k hk hk1]
                exact (hmem_bg₀ 0 (Nat.zero_lt_succ _) v).2 ⟨hBU₀ hvB, hB0 v.1 hvB⟩
              · obtain ⟨hv1, hmem1⟩ := (hmem_bg₁ k hk v).1 hvk
                have hjk0 : (⟨k.val - (n₀ + 1), by omega⟩ : Fin (n₁ + 1)) = 0 := by
                  refine R₁.top_unique ⟨v.1, hv1⟩ _ 0 hmem1 ?_ (hB1 v.1 hv1 hvB) (Or.inl rfl)
                  right
                  intro hpar_mem
                  apply hnot
                  rw [hpar_gt k hk hk1]
                  exact (hmem_bg₁_shift (R₁.parent ⟨k.val - (n₀ + 1), by omega⟩) v).2
                    ⟨hv1, hpar_mem⟩
                have := congrArg Fin.val hjk0
                simp at this; omega
        by_cases hvB : v.1 ∈ B
        · exact (hpar_not_top_B i hvB hi hit).trans (hpar_not_top_B j hvB hj hjt).symm
        · rcases Finset.mem_union.1 v.2 with hv0 | hv1
          · have hv1not : v.1 ∉ U₁ := fun hv1 => hvB (hinter (Finset.mem_inter.2 ⟨hv0, hv1⟩))
            have hi_lt : i.val < n₀ + 1 := by
              by_contra hge; exact hv1not ((hmem_bg₁ i hge v).1 hi).1
            have hj_lt : j.val < n₀ + 1 := by
              by_contra hge; exact hv1not ((hmem_bg₁ j hge v).1 hj).1
            have htop0 : ∀ (k : Fin (n₀ + n₁ + 2)) (hk : k.val < n₀ + 1),
                (k = 0 ∨ v ∉ bg (par k)) →
                (⟨k.val, hk⟩ : Fin (n₀ + 1)) = 0 ∨
                  ⟨v.1, hv0⟩ ∉ R₀.bag (R₀.parent ⟨k.val, hk⟩) := fun k hk hkt => by
              rcases hkt with rfl | hnot
              · exact Or.inl rfl
              · right
                intro hmem
                apply hnot
                rw [hpar_lt0 k hk]
                exact (hmem_bg₀ _ (R₀.parent ⟨k.val, hk⟩).isLt v).2 ⟨hv0, hmem⟩
            have heq := R₀.top_unique ⟨v.1, hv0⟩ ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩
              ((hmem_bg₀ i hi_lt v).1 hi).2 (htop0 i hi_lt hit)
              ((hmem_bg₀ j hj_lt v).1 hj).2 (htop0 j hj_lt hjt)
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · have hv0not : v.1 ∉ U₀ := fun hv0 => hvB (hinter (Finset.mem_inter.2 ⟨hv0, hv1⟩))
            have hi_ge : ¬ i.val < n₀ + 1 := fun hlt => hv0not ((hmem_bg₀ i hlt v).1 hi).1
            have hj_ge : ¬ j.val < n₀ + 1 := fun hlt => hv0not ((hmem_bg₀ j hlt v).1 hj).1
            have htop1 : ∀ (k : Fin (n₀ + n₁ + 2)) (hk : ¬ k.val < n₀ + 1),
                (k = 0 ∨ v ∉ bg (par k)) →
                (⟨k.val - (n₀ + 1), by omega⟩ : Fin (n₁ + 1)) = 0 ∨
                  ⟨v.1, hv1⟩ ∉ R₁.bag (R₁.parent ⟨k.val - (n₀ + 1), by omega⟩) := fun k hk hkt => by
              by_cases hk1 : k.val = n₀ + 1
              · left; ext; simp [hk1]
              · rcases hkt with rfl | hnot
                · simp at hk
                · right
                  intro hmem
                  apply hnot
                  rw [hpar_gt k hk hk1]
                  exact (hmem_bg₁_shift (R₁.parent ⟨k.val - (n₀ + 1), by omega⟩) v).2 ⟨hv1, hmem⟩
            have heq := R₁.top_unique ⟨v.1, hv1⟩
              ⟨i.val - (n₀ + 1), by omega⟩ ⟨j.val - (n₀ + 1), by omega⟩
              ((hmem_bg₁ i hi_ge v).1 hi).2 (htop1 i hi_ge hit)
              ((hmem_bg₁ j hj_ge v).1 hj).2 (htop1 j hj_ge hjt)
            have hval := congrArg Fin.val heq
            simp only at hval
            exact Fin.ext (by omega) }

private theorem glueRooted_width_le {G : SimpleGraph V} [DecidableEq V]
    {U₀ U₁ B : Finset V} {n₀ n₁ w : ℕ}
    (R₀ : (G.induce (U₀ : Set V)).RootedTreeDecomposition n₀)
    (R₁ : (G.induce (U₁ : Set V)).RootedTreeDecomposition n₁)
    (hBU₀ : B ⊆ U₀) (hinter : U₀ ∩ U₁ ⊆ B)
    (hB0 : ∀ u (hu : u ∈ B), ⟨u, hBU₀ hu⟩ ∈ R₀.bag 0)
    (hB1 : ∀ u (hu : u ∈ U₁), u ∈ B → ⟨u, hu⟩ ∈ R₁.bag 0)
    (hedge : ∀ u ∈ U₀, ∀ v ∈ U₁, G.Adj u v → v ∈ U₀ ∨ u ∈ U₁)
    (h0 : R₀.width ≤ w) (h1 : R₁.width ≤ w) :
    (glueRooted R₀ R₁ hBU₀ hinter hB0 hB1 hedge).width ≤ w := by
  rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
  intro i
  dsimp only [glueRooted]
  split_ifs with hi
  · rw [Finset.card_map]
    exact (R₀.card_bag_le _).trans (Nat.succ_le_succ h0)
  · rw [Finset.card_map]
    exact (R₁.card_bag_le _).trans (Nat.succ_le_succ h1)

private theorem glueRooted_mem_bag_zero {G : SimpleGraph V} [DecidableEq V]
    {U₀ U₁ B : Finset V} {n₀ n₁ : ℕ}
    (R₀ : (G.induce (U₀ : Set V)).RootedTreeDecomposition n₀)
    (R₁ : (G.induce (U₁ : Set V)).RootedTreeDecomposition n₁)
    (hBU₀ : B ⊆ U₀) (hinter : U₀ ∩ U₁ ⊆ B)
    (hB0 : ∀ u (hu : u ∈ B), ⟨u, hBU₀ hu⟩ ∈ R₀.bag 0)
    (hB1 : ∀ u (hu : u ∈ U₁), u ∈ B → ⟨u, hu⟩ ∈ R₁.bag 0)
    (hedge : ∀ u ∈ U₀, ∀ v ∈ U₁, G.Adj u v → v ∈ U₀ ∨ u ∈ U₁)
    {u : V} (hu : u ∈ B) :
    ⟨u, Finset.mem_union_left U₁ (hBU₀ hu)⟩ ∈
      (glueRooted R₀ R₁ hBU₀ hinter hB0 hB1 hedge).bag 0 := by
  dsimp only [glueRooted]
  split_ifs with h
  · exact Finset.mem_map.2 ⟨⟨u, hBU₀ hu⟩, hB0 u hu, rfl⟩
  · simp at h

private theorem transport_rooted {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ = U₂)
    {n w : ℕ} {B : Finset V} (hB₁ : B ⊆ U₁)
    (R : (G.induce (U₁ : Set V)).RootedTreeDecomposition n)
    (hw : R.width ≤ w) (hB : ∀ b (hb : b ∈ B), ⟨b, hB₁ hb⟩ ∈ R.bag 0) :
    ∃ R' : (G.induce (U₂ : Set V)).RootedTreeDecomposition n,
      R'.width ≤ w ∧ ∀ b (hb : b ∈ B), ⟨b, h ▸ hB₁ hb⟩ ∈ R'.bag 0 := by
  subst h
  exact ⟨R, hw, hB⟩

/-- **Robertson–Seymour rich-set duality**: if `G` has no rich set of order `k` (i.e., every
subset `W` admits a `W`-balanced separator of size at most `k`), then `G.treewidth ≤ 3 * k`. -/
theorem treewidth_le_three_mul_of_not_hasRichSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hno : ¬ HasRichSet G k) : G.treewidth ≤ 3 * k := by
  classical
  have hsep : ∀ W : Finset V, ∃ S : Finset V, #S ≤ k ∧
      ∀ u : V, 2 * #(compSet G S u ∩ W) ≤ #W := by
    intro W
    by_contra hall
    push Not at hall
    refine hno ⟨W, fun X hX => ?_⟩
    obtain ⟨u, hu⟩ := hall X hX
    have huX : u ∉ X := by
      intro hmem
      have hemp : compSet G X u = ∅ := by ext v; simp [mem_compSet, hmem]
      simp [hemp] at hu
    exact ⟨u, huX, hu⟩
  -- Strong induction on `#U`: for any `W ⊆ U` with `#W ≤ 2 * k + 1`, `G[U]` has a rooted tree
  -- decomposition of width `≤ 3 * k` whose root bag contains `W`.
  have hind : ∀ (m : ℕ) (U W : Finset V), #U = m → (hWU : W ⊆ U) → #W ≤ 2 * k + 1 →
      ∃ n, ∃ R : (G.induce (U : Set V)).RootedTreeDecomposition n,
        R.width ≤ 3 * k ∧ ∀ w (hw : w ∈ W), ⟨w, hWU hw⟩ ∈ R.bag 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U W hUm hWU hWk
      by_cases hsmall : #U ≤ 3 * k + 1
      · -- Base case: single bag containing all of `U`.
        refine ⟨0,
          { parent := fun _ => 0
            parent_zero := rfl
            parent_lt := fun i hi => absurd (Fin.ext (by omega)) hi
            bag := fun _ => Finset.univ
            exists_mem_bag := fun v => ⟨0, Finset.mem_univ v⟩
            exists_adj_mem_bag := fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
            top_unique := fun _ i j _ _ _ _ => Fin.ext (by omega) },
          (SimpleGraph.RootedTreeDecomposition.width_le_iff _).2 fun _ => by
            simpa [Fintype.card_coe] using hsmall,
          fun _ _ => Finset.mem_univ _⟩
      · -- Inductive step: extend `W` to `W₁ ⊆ U` of size `2 * k + 1`, separate `W₁` by `S`.
        have hrem : 2 * k + 1 - #W ≤ #(U \ W) := by
          rw [Finset.card_sdiff_of_subset hWU]; omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
        let W₁ : Finset V := W ∪ E
        have hWdisj : Disjoint W E := Finset.disjoint_sdiff.mono_right hEsub
        have hW₁_sub : W₁ ⊆ U := Finset.union_subset hWU (hEsub.trans Finset.sdiff_subset)
        have hW₁_card : #W₁ = 2 * k + 1 := by
          rw [Finset.card_union_of_disjoint hWdisj, hEcard]; omega
        obtain ⟨S, hScard, hSbal⟩ := hsep W₁
        let B : Finset V := W₁ ∪ (S ∩ U)
        have hB_sub : B ⊆ U := Finset.union_subset hW₁_sub Finset.inter_subset_right
        have hB_card : #B ≤ 3 * k + 1 := by
          have h1 : #B ≤ #W₁ + #(S ∩ U) := Finset.card_union_le W₁ (S ∩ U)
          have h2 : #(S ∩ U) ≤ #S := Finset.card_le_card Finset.inter_subset_left
          omega
        -- Gluing connected components of `G[U \ B]` onto `B` one by one.
        have hglue_all : ∀ (Rem Cur : Finset V),
            (hBCur : B ⊆ Cur) → Cur ⊆ U → Rem ⊆ U \ Cur →
            (∀ u ∈ Rem, ∀ v ∈ Cur \ B, ¬ G.Adj u v) →
            (∀ u ∈ Rem, ∀ v ∈ U \ B, G.Adj u v → v ∈ Rem) →
            ∀ (n₀ : ℕ) (R₀ : (G.induce (Cur : Set V)).RootedTreeDecomposition n₀),
              R₀.width ≤ 3 * k →
              (∀ b (hb : b ∈ B), ⟨b, hBCur hb⟩ ∈ R₀.bag 0) →
              ∃ n, ∃ R : (G.induce ((Cur ∪ Rem : Finset V) : Set V)).RootedTreeDecomposition n,
                R.width ≤ 3 * k ∧
                ∀ b (hb : b ∈ B), ⟨b, Finset.mem_union_left Rem (hBCur hb)⟩ ∈ R.bag 0 := by
          intro Rem
          induction Rem using Finset.strongInduction with
          | H Rem ihRem =>
            intro Cur hBCur hCurU hRemSub hRemCur hRemClosed n₀ R₀ hR₀w hR₀B
            rcases Rem.eq_empty_or_nonempty with rfl | hRemNe
            · obtain ⟨R', hR'w, hR'B⟩ :=
                transport_rooted (Finset.union_empty Cur).symm hBCur R₀ hR₀w hR₀B
              exact ⟨n₀, R', hR'w, hR'B⟩
            · obtain ⟨u, huRem⟩ := hRemNe
              -- Let `C` be the connected component of `u` in `G[U \ B]`.
              let C : Finset V := compSet G (Finset.univ \ (U \ B)) u
              have hnot_del : ∀ x : V, x ∉ (Finset.univ \ (U \ B)) ↔ x ∈ U \ B := fun x => by
                simp
              have huUB : u ∈ U \ B := by
                have hu1 := Finset.mem_sdiff.1 (hRemSub huRem)
                exact Finset.mem_sdiff.2 ⟨hu1.1, fun h => hu1.2 (hBCur h)⟩
              have huC : u ∈ C := self_mem_compSet (by rw [hnot_del]; exact huUB)
              have hC_sub_Rem : C ⊆ Rem := by
                intro v hv
                obtain ⟨hu', hv', hr⟩ := mem_compSet.1 hv
                obtain ⟨p⟩ := hr
                have hwalk : ∀ {a b : ↥{x : V | x ∉ Finset.univ \ (U \ B)}},
                    (G.induce {x : V | x ∉ Finset.univ \ (U \ B)}).Walk a b →
                    a.1 ∈ Rem → b.1 ∈ Rem := by
                  intro a b p
                  induction p with
                  | nil => intro h; exact h
                  | @cons x y z hadj _ ihp =>
                    intro hx
                    exact ihp (hRemClosed x.1 hx y.1 ((hnot_del y.1).1 y.2) hadj)
                exact hwalk p huRem
              have hC_sub_U : C ⊆ U := hC_sub_Rem.trans (hRemSub.trans Finset.sdiff_subset)
              have hC_disj_B : Disjoint C B := Finset.disjoint_left.2 fun v hv =>
                (Finset.mem_sdiff.1 ((hnot_del v).1 (notMem_of_mem_compSet hv))).2
              -- Since `S ⊆ Finset.univ \ (U \ B)` (Wait: `S ∩ U ⊆ B`, so `C ⊆ compSet G S u`!).
              have hC_sub_compS : C ⊆ compSet G S u := by
                refine compSet_subset_of_subset (fun x hx => ?_) u
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
                intro hxU
                exact Finset.mem_union_right W₁ (Finset.mem_inter.2 ⟨hx, hxU⟩)
              -- Define `W_C := (compSet G S u ∩ W₁) ∪ (S ∩ U)` and `U_C := C ∪ W_C`.
              let Wc : Finset V := (compSet G S u ∩ W₁) ∪ (S ∩ U)
              let Uc : Finset V := C ∪ Wc
              have hWc_sub_B : Wc ⊆ B :=
                Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
                  Finset.subset_union_right
              have hWc_card : #Wc ≤ 2 * k + 1 := by
                have h1 : #Wc ≤ #(compSet G S u ∩ W₁) + #(S ∩ U) :=
                  Finset.card_union_le (compSet G S u ∩ W₁) (S ∩ U)
                have h2 : 2 * #(compSet G S u ∩ W₁) ≤ #W₁ := hSbal u
                have h3 : #(S ∩ U) ≤ #S := Finset.card_le_card Finset.inter_subset_left
                omega
              have hUc_sub_U : Uc ⊆ U := Finset.union_subset hC_sub_U (hWc_sub_B.trans hB_sub)
              -- Key strict decrease: `#Uc < #U` because `W₁ ⊆ U` has size `2k + 1` while
              -- `#(Uc ∩ W₁) ≤ 2k`.
              have hUc_lt : #Uc < #U := by
                have hnot_all : ¬ W₁ ⊆ Uc := by
                  intro hsub
                  have hle : #W₁ ≤ #(Uc ∩ W₁) := by
                    simp [Finset.inter_eq_right.2 hsub]
                  have hinter : Uc ∩ W₁ ⊆ (compSet G S u ∩ W₁) ∪ (S ∩ U) := by
                    intro x hx
                    rcases Finset.mem_inter.1 hx with ⟨hxUc, hxW₁⟩
                    rcases Finset.mem_union.1 hxUc with hxC | hxWc
                    · exact absurd (Finset.mem_union_left _ hxW₁)
                        (Finset.disjoint_left.1 hC_disj_B hxC)
                    · exact hxWc
                  have h1 := (Finset.card_le_card hinter).trans
                    (Finset.card_union_le (compSet G S u ∩ W₁) (S ∩ U))
                  have h2 : 2 * #(compSet G S u ∩ W₁) ≤ #W₁ := hSbal u
                  have h3 : #(S ∩ U) ≤ #S := Finset.card_le_card Finset.inter_subset_left
                  omega
                obtain ⟨w₀, hw₀W₁, hw₀not⟩ := Finset.not_subset.1 hnot_all
                have hssub : Uc ⊂ U := Finset.ssubset_iff_subset_ne.2
                  ⟨hUc_sub_U, fun heq => hw₀not (heq ▸ hW₁_sub hw₀W₁)⟩
                exact Finset.card_lt_card hssub
              obtain ⟨n₁, R₁, hR₁w, hR₁Wc⟩ :=
                ih #Uc (hUm ▸ hUc_lt) Uc Wc rfl Finset.subset_union_right hWc_card
              -- Glue `R₁` (on `Uc`) onto `R₀` (on `Cur`) along `B`!
              have hinter_sub : Cur ∩ Uc ⊆ B := by
                intro x hx
                rcases Finset.mem_inter.1 hx with ⟨hxCur, hxUc⟩
                rcases Finset.mem_union.1 hxUc with hxC | hxWc
                · exact absurd hxCur (Finset.mem_sdiff.1 (hRemSub (hC_sub_Rem hxC))).2
                · exact hWc_sub_B hxWc
              have hB1 : ∀ x (hx : x ∈ Uc), x ∈ B → ⟨x, hx⟩ ∈ R₁.bag 0 := by
                intro x hx hxB
                rcases Finset.mem_union.1 hx with hxC | hxWc
                · exact absurd hxB (Finset.disjoint_left.1 hC_disj_B hxC)
                · exact hR₁Wc x hxWc
              have hedge : ∀ a ∈ Cur, ∀ b ∈ Uc, G.Adj a b → b ∈ Cur ∨ a ∈ Uc := by
                intro a haCur b hbUc hab
                rcases Finset.mem_union.1 hbUc with hbC | hbWc
                · right
                  by_cases haB : a ∈ B
                  · refine Finset.mem_union_right C ?_
                    by_cases haS : a ∈ S
                    · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨haS, hCurU haCur⟩)
                    · refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨?_, ?_⟩)
                      · exact compSet_adj_mem (hC_sub_compS hbC) hab.symm haS
                      · rcases Finset.mem_union.1 haB with haW₁ | haSU
                        · exact haW₁
                        · exact absurd (Finset.mem_inter.1 haSU).1 haS
                  · exact absurd hab.symm
                      (hRemCur b (hC_sub_Rem hbC) a (Finset.mem_sdiff.2 ⟨haCur, haB⟩))
                · exact Or.inl (hBCur (hWc_sub_B hbWc))
              let R₂ := glueRooted R₀ R₁ hBCur hinter_sub hR₀B hB1 hedge
              have hR₂w : R₂.width ≤ 3 * k :=
                glueRooted_width_le R₀ R₁ hBCur hinter_sub hR₀B hB1 hedge hR₀w hR₁w
              have hR₂B : ∀ b (hb : b ∈ B),
                  ⟨b, Finset.mem_union_left Uc (hBCur hb)⟩ ∈ R₂.bag 0 := fun b hb =>
                glueRooted_mem_bag_zero R₀ R₁ hBCur hinter_sub hR₀B hB1 hedge hb
              have hCurUnion : Cur ∪ Uc = Cur ∪ C := by
                ext x
                simp only [Uc, Finset.mem_union]
                exact ⟨fun h => h.elim Or.inl fun h' => h'.elim Or.inr fun hw =>
                  Or.inl (hBCur (hWc_sub_B hw)),
                  fun h => h.elim Or.inl fun hc => Or.inr (Or.inl hc)⟩
              -- Recurse on `Rem \ C ⊂ Rem` and `Cur ∪ Uc`!
              have hRem'lt : Rem \ C ⊂ Rem := Finset.sdiff_ssubset hC_sub_Rem ⟨u, huC⟩
              have hB_Cur2 : B ⊆ Cur ∪ Uc := hBCur.trans Finset.subset_union_left
              have hCur2_U : Cur ∪ Uc ⊆ U := Finset.union_subset hCurU hUc_sub_U
              have hRem'Sub : Rem \ C ⊆ U \ (Cur ∪ Uc) := by
                intro x hx
                rcases Finset.mem_sdiff.1 hx with ⟨hxRem, hxnotC⟩
                refine Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (hRemSub hxRem)).1, ?_⟩
                rw [hCurUnion]
                intro hxmem
                rcases Finset.mem_union.1 hxmem with hxCur | hxC
                · exact (Finset.mem_sdiff.1 (hRemSub hxRem)).2 hxCur
                · exact hxnotC hxC
              have hRem'Cur : ∀ a ∈ Rem \ C, ∀ b ∈ (Cur ∪ Uc) \ B, ¬ G.Adj a b := by
                intro a ha b hb hab
                rcases Finset.mem_sdiff.1 ha with ⟨haRem, hanotC⟩
                rcases Finset.mem_sdiff.1 hb with ⟨hbCur2, hbnotB⟩
                rw [hCurUnion] at hbCur2
                rcases Finset.mem_union.1 hbCur2 with hbCur | hbC
                · exact hRemCur a haRem b (Finset.mem_sdiff.2 ⟨hbCur, hbnotB⟩) hab
                · have haUB : a ∈ U \ B := Finset.mem_sdiff.2
                    ⟨(Finset.mem_sdiff.1 (hRemSub haRem)).1,
                      fun h => (Finset.mem_sdiff.1 (hRemSub haRem)).2 (hBCur h)⟩
                  exact hanotC (compSet_adj_mem hbC hab.symm (by rw [hnot_del]; exact haUB))
              have hRem'Closed : ∀ a ∈ Rem \ C, ∀ b ∈ U \ B, G.Adj a b → b ∈ Rem \ C := by
                intro a ha b hb hab
                rcases Finset.mem_sdiff.1 ha with ⟨haRem, hanotC⟩
                refine Finset.mem_sdiff.2 ⟨hRemClosed a haRem b hb hab, fun hbC => ?_⟩
                have haUB : a ∈ U \ B := Finset.mem_sdiff.2
                  ⟨(Finset.mem_sdiff.1 (hRemSub haRem)).1,
                    fun h => (Finset.mem_sdiff.1 (hRemSub haRem)).2 (hBCur h)⟩
                exact hanotC (compSet_adj_mem hbC hab.symm (by rw [hnot_del]; exact haUB))
              obtain ⟨n_fin, R_fin, hRfin_w, hRfin_B⟩ :=
                ihRem (Rem \ C) hRem'lt (Cur ∪ Uc) hB_Cur2 hCur2_U hRem'Sub hRem'Cur hRem'Closed
                  (n₀ + n₁ + 1) R₂ hR₂w hR₂B
              have hEqUnion : (Cur ∪ Uc) ∪ (Rem \ C) = Cur ∪ Rem := by
                rw [hCurUnion]
                ext x
                simp only [Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ((h | h) | ⟨h, _⟩)
                  · exact Or.inl h
                  · exact Or.inr (hC_sub_Rem h)
                  · exact Or.inr h
                · rintro (h | h)
                  · exact Or.inl (Or.inl h)
                  · by_cases hxC : x ∈ C
                    · exact Or.inl (Or.inr hxC)
                    · exact Or.inr ⟨h, hxC⟩
              obtain ⟨R', hR'w, hR'B⟩ := transport_rooted hEqUnion
                (hB_Cur2.trans Finset.subset_union_left) R_fin hRfin_w hRfin_B
              exact ⟨n_fin, R', hR'w, hR'B⟩
        -- Start with the single bag `B` and glue `U \ B` onto it!
        let R_base : (G.induce (B : Set V)).RootedTreeDecomposition 0 :=
          { parent := fun _ => 0
            parent_zero := rfl
            parent_lt := fun i hi => absurd (Fin.ext (by omega)) hi
            bag := fun _ => Finset.univ
            exists_mem_bag := fun v => ⟨0, Finset.mem_univ v⟩
            exists_adj_mem_bag := fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
            top_unique := fun _ i j _ _ _ _ => Fin.ext (by omega) }
        have hRbase_w : R_base.width ≤ 3 * k :=
          (SimpleGraph.RootedTreeDecomposition.width_le_iff _).2 fun _ => by
            simpa [R_base, Fintype.card_coe] using hB_card
        obtain ⟨n_all, R_all, hRall_w, hRall_B⟩ :=
          hglue_all (U \ B) B (Subset.refl B) hB_sub (Subset.refl (U \ B))
            (by simp) (fun _ _ v hv _ => hv) 0 R_base hRbase_w (fun _ _ => Finset.mem_univ _)
        have hBU_eq : B ∪ (U \ B) = U := Finset.union_sdiff_of_subset hB_sub
        obtain ⟨R', hR'w, hR'B⟩ := transport_rooted hBU_eq
          (Finset.subset_union_left : B ⊆ B ∪ (U \ B)) R_all hRall_w hRall_B
        exact ⟨n_all, R', hR'w, fun w hw =>
          hR'B w (Finset.mem_union_left _ (Finset.mem_union_left _ hw))⟩
  obtain ⟨n, R, hRw, -⟩ :=
    hind (Fintype.card V) Finset.univ ∅ Finset.card_univ (Finset.empty_subset _) (by simp)
  let e : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v => ⟨v, Finset.mem_univ v⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [e.treewidth_eq]
  exact SimpleGraph.treewidth_le_iff_exists_rooted.2 ⟨n, R, hRw⟩

end RichSetDuality

/-! ### Tseitin Width and Size Lower Bounds from Treewidth -/

section TseitinWidth

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of vertices incident to at least one edge in `S : Finset E`. -/
private def endVertsFinset (ends : E → Sym2 V) (S : Finset E) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ S, v ∈ ends e

private theorem mem_endVertsFinset {ends : E → Sym2 V} {S : Finset E} {v : V} :
    v ∈ endVertsFinset ends S ↔ ∃ e ∈ S, v ∈ ends e := by
  simp [endVertsFinset]

private theorem card_endVertsFinset_le (ends : E → Sym2 V) (S : Finset E) :
    #(endVertsFinset ends S) ≤ 2 * #S := by
  have hsub : endVertsFinset ends S ⊆ S.biUnion fun e => Finset.univ.filter (· ∈ ends e) := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_endVertsFinset.1 hv
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩⟩
  calc #(endVertsFinset ends S)
      ≤ #(S.biUnion fun e => Finset.univ.filter (· ∈ ends e)) := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ S, #(Finset.univ.filter (· ∈ ends e)) := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
          Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e)
        have hle : Finset.univ.filter (· ∈ ends e) ⊆ ({a, b} : Finset V) := by
          intro v hv
          have := (Finset.mem_filter.1 hv).2
          rw [hab, Sym2.mem_iff] at this
          simpa using this
        exact (Finset.card_le_card hle).trans (Finset.card_le_two)
    _ = 2 * #S := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Flipping edges along a walk `p` from `u` to `u'` in `Multigraph.toSimpleGraph ends` whose
support avoids `endVertsFinset ends S` preserves an assignment `σ` on `S` and flips parities only
at the endpoints `u` and `u'`. -/
private theorem exists_parityOn_incidence_of_walk [Fintype E] {ends : E → Sym2 V} {S : Finset E}
    {u u' : V} (p : (Multigraph.toSimpleGraph ends).Walk u u')
    (havoid : ∀ z ∈ p.support, z ∉ endVertsFinset ends S) (σ : E → Bool) :
    ∃ σ' : E → Bool, (∀ e ∈ S, σ' e = σ e) ∧
      ∀ v : V, parityOn (Multigraph.incidence ends v) σ' =
        ((decide (v = u) ^^ decide (v = u')) ^^ parityOn (Multigraph.incidence ends v) σ) := by
  classical
  induction p generalizing σ with
  | nil =>
    exact ⟨σ, fun _ _ => rfl, fun v => by simp⟩
  | @cons x y z hadj q ih =>
    obtain ⟨hxy, e, he⟩ := Multigraph.toSimpleGraph_adj.1 hadj
    have heS : e ∉ S := fun hemem =>
      havoid x (SimpleGraph.Walk.start_mem_support _)
        (mem_endVertsFinset.2 ⟨e, hemem, he ▸ Sym2.mem_mk_left x y⟩)
    let τ : E → Bool := Function.update σ e (!σ e)
    have hτS : ∀ f ∈ S, τ f = σ f := fun f hf =>
      Function.update_of_ne (fun (hfe : f = e) => heS (hfe ▸ hf)) _ _
    have hτpar : ∀ v : V, parityOn (Multigraph.incidence ends v) τ =
        ((decide (v = x) ^^ decide (v = y)) ^^ parityOn (Multigraph.incidence ends v) σ) := by
      intro v
      rw [Tseitin.parityOn_incidence_update_not]
      congr 1
      have hmem_iff : e ∈ Multigraph.incidence ends v ↔ (v = x ∨ v = y) ∧ x ≠ y :=
        Multigraph.mem_incidence_of_ends_eq he
      by_cases hmem : e ∈ Multigraph.incidence ends v
      · rw [decide_eq_true hmem]
        rcases (hmem_iff.1 hmem).1 with rfl | rfl
        · simp [hxy]
        · simp [hxy.symm]
      · rw [decide_eq_false hmem]
        have hnot : v ≠ x ∧ v ≠ y := by
          constructor <;> intro h <;> exact hmem (hmem_iff.2 ⟨by simp [h], hxy⟩)
        simp [hnot.1, hnot.2]
    have havoid_q : ∀ w ∈ q.support, w ∉ endVertsFinset ends S := fun w hw =>
      havoid w (List.mem_cons_of_mem _ hw)
    obtain ⟨σ', hσ'S, hσ'par⟩ := ih havoid_q τ
    refine ⟨σ', fun f hf => (hσ'S f hf).trans (hτS f hf), fun v => ?_⟩
    rw [hσ'par v, hτpar v]
    cases decide (v = x) <;> cases decide (v = y) <;> cases decide (v = z) <;>
      cases parityOn (Multigraph.incidence ends v) σ <;> decide

/-- **Treewidth lower bound on resolution width of Tseitin formulas**:
if `G = Multigraph.toSimpleGraph ends` is connected and `CNF.tseitinFormula ends χ` has a
resolution refutation of width at most `w`, then `G.treewidth ≤ 6 * w + 6`. -/
theorem treewidth_le_six_mul_width_add_six_of_tseitin [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (Multigraph.toSimpleGraph ends).Connected) {w : ℕ}
    (hw : (CNF.tseitinFormula ends χ).RefutableInWidth w) :
    (Multigraph.toSimpleGraph ends).treewidth ≤ 6 * w + 6 := by
  let G := Multigraph.toSimpleGraph ends
  change G.treewidth ≤ 6 * w + 6
  by_cases hV1 : Fintype.card V ≤ 1
  · exact SimpleGraph.treewidth_le_card.trans (by omega)
  · have hVcard : 2 ≤ Fintype.card V := by omega
    suffices hno : ¬ HasRichSet G (2 * w + 2) by
      have := treewidth_le_three_mul_of_not_hasRichSet hno
      omega
    rintro ⟨W, hW⟩
    obtain ⟨ls, hp, hnil, hwidth⟩ := hw
    have hunsat : ¬ (CNF.tseitinFormula ends χ).Satisfiable :=
      (hp.derives hnil).not_satisfiable
    -- Pick the unique `> #W / 2` component `bigComp X` for every `X` with `#X ≤ 2 * w + 2`.
    let bigComp : ∀ X : Finset V, #X ≤ 2 * w + 2 → Finset V := fun X hX =>
      compSet G X (hW X hX).choose
    have hbig_heavy : ∀ (X : Finset V) (hX : #X ≤ 2 * w + 2),
        #W < 2 * #(bigComp X hX ∩ W) := fun X hX => (hW X hX).choose_spec.2
    have hbig_nonempty : ∀ (X : Finset V) (hX : #X ≤ 2 * w + 2), (bigComp X hX).Nonempty := by
      intro X hX
      have hpos : 0 < #(bigComp X hX ∩ W) := by have := hbig_heavy X hX; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 hpos
      exact ⟨z, (Finset.mem_inter.1 hz).1⟩
    have hbig_disj : ∀ (X : Finset V) (hX : #X ≤ 2 * w + 2) {v : V},
        v ∈ bigComp X hX → v ∉ X := fun X hX _ hv => notMem_of_mem_compSet hv
    have hbig_anti : ∀ {X₁ X₂ : Finset V} (hsub : X₁ ⊆ X₂)
        (hX₁ : #X₁ ≤ 2 * w + 2) (hX₂ : #X₂ ≤ 2 * w + 2),
        bigComp X₂ hX₂ ⊆ bigComp X₁ hX₁ := by
      intro X₁ X₂ hsub hX₁ hX₂ y hy
      have hinter_ne : ((bigComp X₁ hX₁ ∩ W) ∩ (bigComp X₂ hX₂ ∩ W)).Nonempty := by
        have h1 := hbig_heavy X₁ hX₁
        have h2 := hbig_heavy X₂ hX₂
        have hu : #((bigComp X₁ hX₁ ∩ W) ∪ (bigComp X₂ hX₂ ∩ W)) ≤ #W :=
          Finset.card_le_card
            (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hiu := Finset.card_union_add_card_inter (bigComp X₁ hX₁ ∩ W) (bigComp X₂ hX₂ ∩ W)
        exact Finset.card_pos.1 (by omega)
      obtain ⟨z, hz⟩ := hinter_ne
      have hz1 : z ∈ bigComp X₁ hX₁ := (Finset.mem_inter.1 (Finset.mem_inter.1 hz).1).1
      have hz2 : z ∈ bigComp X₂ hX₂ := (Finset.mem_inter.1 (Finset.mem_inter.1 hz).2).1
      have hy_in_z : y ∈ compSet G X₂ z := by
        rw [compSet_eq_of_mem hz2]; exact hy
      have hy_in_z1 : y ∈ compSet G X₁ z := compSet_subset_of_subset hsub z hy_in_z
      rwa [compSet_eq_of_mem hz1] at hy_in_z1
    let cvars : Clause E → Finset E := fun c => (c.map Prod.fst).toFinset
    have hcvars_le : ∀ c : Clause E, #(cvars c) ≤ c.width := fun c => by
      have hsub : cvars c ⊆ c.toFinset.image Prod.fst := by
        intro e he
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
        exact Finset.mem_image.2 ⟨l, List.mem_toFinset.2 hl, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    -- Forward induction invariant along the width-`w` proof `ls`.
    have hinv : ∀ {ks : CNF E}, (CNF.tseitinFormula ends χ).IsProof ks →
        (∀ c ∈ ks, c.width ≤ w) →
        ∀ c ∈ ks, ∀ (hXc : #(endVertsFinset ends (cvars c)) ≤ 2 * w + 2)
          (u : V) (σ : E → Bool),
          u ∈ bigComp (endVertsFinset ends (cvars c)) hXc →
          (∀ v : V, v ≠ u → parityOn (Multigraph.incidence ends v) σ = χ v) →
          c.eval σ = true := by
      intro ks hpk
      induction hpk with
      | nil => intro _ c hc; simp at hc
      | @mem ks c _ hc ih =>
        intro hwk d hd hXd u σ hu hσ
        rcases List.mem_cons.1 hd with rfl | hd'
        · obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
          by_cases hvu : v = u
          · exfalso
            subst hvu
            obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
            obtain ⟨p⟩ := hG.preconnected v y
            cases p with
            | nil => exact hy rfl
            | @cons _ z _ hadj _ =>
              obtain ⟨hvz, e, he⟩ := Multigraph.toSimpleGraph_adj.1 hadj
              have he_inc : e ∈ Multigraph.incidence ends v :=
                (Multigraph.mem_incidence_of_ends_eq he).2 ⟨Or.inl rfl, hvz⟩
              obtain ⟨y₀, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
              have he_c : (e, !y₀ e) ∈ Clause.exclude (Multigraph.incidence ends v) y₀ :=
                Clause.mem_exclude.2 ⟨he_inc, rfl⟩
              have he_cv : e ∈ cvars (Clause.exclude (Multigraph.incidence ends v) y₀) :=
                List.mem_toFinset.2 (List.mem_map.2 ⟨(e, !y₀ e), he_c, rfl⟩)
              have hv_end : v ∈ endVertsFinset ends
                  (cvars (Clause.exclude (Multigraph.incidence ends v) y₀)) :=
                mem_endVertsFinset.2 ⟨e, he_cv, he ▸ Sym2.mem_mk_left v z⟩
              exact hbig_disj _ hXd hu hv_end
          · exact (CNF.eval_eq_true_iff σ _).1
              ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v hvu)) d hv
        · exact ih (fun e he => hwk e (List.mem_cons_of_mem _ he)) d hd' hXd u σ hu hσ
      | @resolvent ks c₁ c₂ e _ h₁ h₂ _ _ ih =>
        intro hwk d hd hXd u σ hu hσ
        rcases List.mem_cons.1 hd with rfl | hd'
        · let c := c₁.resolvent c₂ e
          let D := cvars c
          let D' := insert e D
          have hD_le : #D ≤ w := (hcvars_le c).trans (hwk c List.mem_cons_self)
          have hD'_le : #D' ≤ w + 1 := (Finset.card_insert_le e D).trans (Nat.succ_le_succ hD_le)
          have hED'_le : #(endVertsFinset ends D') ≤ 2 * w + 2 := by
            have := card_endVertsFinset_le ends D'
            omega
          have hED_sub : endVertsFinset ends D ⊆ endVertsFinset ends D' := by
            intro v hv
            obtain ⟨f, hf, hvf⟩ := mem_endVertsFinset.1 hv
            exact mem_endVertsFinset.2 ⟨f, Finset.mem_insert_of_mem hf, hvf⟩
          obtain ⟨u', hu'⟩ := hbig_nonempty (endVertsFinset ends D') hED'_le
          have hu'_in_D : u' ∈ bigComp (endVertsFinset ends D) hXd :=
            hbig_anti hED_sub hXd hED'_le hu'
          -- Connect `u` to `u'` inside `G - endVertsFinset ends D`.
          have hu'_in_u : u' ∈ compSet G (endVertsFinset ends D) u := by
            rw [compSet_eq_of_mem hu]; exact hu'_in_D
          obtain ⟨_, _, hr⟩ := mem_compSet.1 hu'_in_u
          obtain ⟨p_ind⟩ := hr
          let p := p_ind.map (SimpleGraph.Embedding.induce _).toHom
          have hp_avoid : ∀ z ∈ p.support, z ∉ endVertsFinset ends D := by
            intro z hz
            dsimp only [p] at hz
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨⟨z', hz'⟩, -, rfl⟩ := hz
            exact hz'
          obtain ⟨σ', hσ'D, hσ'par⟩ := exists_parityOn_incidence_of_walk p hp_avoid σ
          have hσ_u_ne : parityOn (Multigraph.incidence ends u) σ ≠ χ u := fun hsat_u =>
            hunsat ⟨σ, (CNF.eval_tseitinFormula_eq_true_iff σ).2 fun v =>
              if hvu : v = u then hvu ▸ hsat_u else hσ v hvu⟩
          have hσ'_ok : ∀ v : V, v ≠ u' → parityOn (Multigraph.incidence ends v) σ' = χ v := by
            intro v hvu'
            rw [hσ'par v]
            change ((decide (v = u) ^^ decide (v = u')) ^^
              parityOn (Multigraph.incidence ends v) σ) = χ v
            rw [decide_eq_false hvu', Bool.xor_false]
            by_cases hvu : v = u
            · subst hvu
              simp only [decide_true, Bool.true_xor]
              cases hpv : parityOn (Multigraph.incidence ends v) σ <;>
                cases hχv : χ v <;> simp_all
            · simp only [decide_eq_false hvu, Bool.false_xor]
              exact hσ v hvu
          have hsub1 : endVertsFinset ends (cvars c₁) ⊆ endVertsFinset ends D' := by
            intro v hv
            obtain ⟨f, hf, hvf⟩ := mem_endVertsFinset.1 hv
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
            refine mem_endVertsFinset.2 ⟨l.1, ?_, hvf⟩
            by_cases hle : l = (e, true)
            · rw [hle]; exact Finset.mem_insert_self e D
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hle⟩), rfl⟩))
          have hsub2 : endVertsFinset ends (cvars c₂) ⊆ endVertsFinset ends D' := by
            intro v hv
            obtain ⟨f, hf, hvf⟩ := mem_endVertsFinset.1 hv
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
            refine mem_endVertsFinset.2 ⟨l.1, ?_, hvf⟩
            by_cases hle : l = (e, false)
            · rw [hle]; exact Finset.mem_insert_self e D
            · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hle⟩), rfl⟩))
          have hX1 : #(endVertsFinset ends (cvars c₁)) ≤ 2 * w + 2 :=
            (Finset.card_le_card hsub1).trans hED'_le
          have hX2 : #(endVertsFinset ends (cvars c₂)) ≤ 2 * w + 2 :=
            (Finset.card_le_card hsub2).trans hED'_le
          have hc1' : c₁.eval σ' = true :=
            ih (fun x hx => hwk x (List.mem_cons_of_mem _ hx)) c₁ h₁ hX1 u' σ'
              (hbig_anti hsub1 hX1 hED'_le hu') hσ'_ok
          have hc2' : c₂.eval σ' = true :=
            ih (fun x hx => hwk x (List.mem_cons_of_mem _ hx)) c₂ h₂ hX2 u' σ'
              (hbig_anti hsub2 hX2 hED'_le hu') hσ'_ok
          have hc' : c.eval σ' = true := Clause.eval_resolvent e hc1' hc2'
          rw [Clause.eval_eq_true_iff] at hc' ⊢
          obtain ⟨l, hlc, hlσ'⟩ := hc'
          have hlD : l.1 ∈ D := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hlc, rfl⟩)
          exact ⟨l, hlc, by rwa [← hσ'D l.1 hlD]⟩
        · exact ih (fun x hx => hwk x (List.mem_cons_of_mem _ hx)) d hd' hXd u σ hu hσ
    have hempty_le : #(endVertsFinset ends (cvars [])) ≤ 2 * w + 2 := by
      have : endVertsFinset ends (cvars []) = ∅ := by ext v; simp [endVertsFinset, cvars]
      rw [this, Finset.card_empty]; omega
    obtain ⟨u, hu⟩ := hbig_nonempty _ hempty_le
    obtain ⟨σ, hσ⟩ := Tseitin.exists_forall_parityOn_incidence_eq hG χ u
    have hσ_ok : ∀ v : V, v ≠ u → parityOn (Multigraph.incidence ends v) σ = χ v := fun v hvu => by
      rw [hσ v, decide_eq_false hvu, Bool.and_false, Bool.false_xor]
    have hcontra := hinv hp hwidth [] hnil hempty_le u σ hu hσ_ok
    simp at hcontra

/-- **Explicit exponential size lower bound for Tseitin formulas from treewidth**:
on a connected finite multigraph `ends : E → Sym2 V` with max degree `≤ Δ`, at most `N` edges,
and `6 * (Δ + 2) + 6 ≤ tw(G)`, every resolution refutation of `CNF.tseitinFormula ends χ` has at
least `exp (((tw(G) - 6) / 6 - Δ - 2)² / (8 * N))` lines. -/
theorem tseitin_exp_le_of_refutableInSize_treewidth [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (Multigraph.toSimpleGraph ends).Connected) {Δ N s : ℕ}
    (hΔ : ∀ v : V, #(Multigraph.incidence ends v) ≤ Δ)
    (hN : Fintype.card E ≤ N)
    (htw : 6 * (Δ + 2) + 6 ≤ (Multigraph.toSimpleGraph ends).treewidth)
    (hs : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Real.exp (((((Multigraph.toSimpleGraph ends).treewidth - 6) / 6 : ℕ) - (Δ : ℝ) - 2) ^ 2 /
      (8 * (N : ℝ))) ≤ s := by
  let W : ℕ := ((Multigraph.toSimpleGraph ends).treewidth - 6) / 6
  have hW : ∀ w, (CNF.tseitinFormula ends χ).RefutableInWidth w → W ≤ w := fun w hw => by
    have hle := treewidth_le_six_mul_width_add_six_of_tseitin hG hw
    omega
  have hΔW : Δ + 2 ≤ W := by omega
  exact CNF.exp_le_of_refutableInSize
    (fun c hc => (List.toFinset_card_le c).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc))
    (CNF.card_toFinset_vars_tseitinFormula_le.trans hN) hW hΔW hs

/-- Handshaking bound on non-loop edges: if every vertex has at most `Δ` non-loop incident edges
and `ends` has no self-loops, then `Fintype.card E ≤ Δ * Fintype.card V`. -/
theorem card_edges_le_mul_of_degree_le [Fintype E] {ends : E → Sym2 V} {Δ : ℕ}
    (hloopless : ∀ e : E, ¬ (ends e).IsDiag)
    (hΔ : ∀ v : V, #(Multigraph.incidence ends v) ≤ Δ) :
    Fintype.card E ≤ Δ * Fintype.card V := by
  classical
  have h1 : Fintype.card E ≤ ∑ v : V, #(Multigraph.incidence ends v) := by
    have hsub : (Finset.univ : Finset E) ⊆
        (Finset.univ : Finset V).biUnion (Multigraph.incidence ends) := by
      intro e _
      obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
        Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e)
      refine Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, Multigraph.mem_incidence.2
        ⟨hab ▸ Sym2.mem_mk_left a b, hloopless e⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ v : V, #(Multigraph.incidence ends v) ≤ ∑ _v : V, Δ :=
    Finset.sum_le_sum fun v _ => hΔ v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h2
  exact h1.trans h2

/-- **Exponential Resolution lower bound for linear-treewidth Tseitin formulas**: for any
constant degree bound `Δ` and linear treewidth constant `c > 0`, there exist `α > 0` and
`N₀ : ℕ` such that for every connected loopless multigraph on `n ≥ N₀` vertices with maximum degree
at most `Δ` and treewidth at least `c * n`, every resolution refutation of an unsatisfiable Tseitin
formula `CNF.tseitinFormula ends χ` has length at least `2 ^ (α * n)`. -/
theorem linear_tw_resolution_lower_bound (Δ : ℕ) (hΔpos : 0 < Δ) {c : ℝ} (hc : 0 < c) :
    ∃ α > (0 : ℝ), ∃ N₀ : ℕ, ∀ (V E : Type*) [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool),
      N₀ ≤ Fintype.card V →
      (Multigraph.toSimpleGraph ends).Connected →
      (∀ e : E, ¬ (ends e).IsDiag) →
      (∀ v : V, #(Multigraph.incidence ends v) ≤ Δ) →
      c * (Fintype.card V : ℝ) ≤ ((Multigraph.toSimpleGraph ends).treewidth : ℝ) →
      ∀ s : ℕ, (CNF.tseitinFormula ends χ).RefutableInSize s →
        (2 : ℝ) ^ (α * (Fintype.card V : ℝ)) ≤ s := by
  let α : ℝ := c ^ 2 / (1152 * (Δ : ℝ) * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔR : (0 : ℝ) < Δ := Nat.cast_pos.2 hΔpos
  have hα : 0 < α := by positivity
  let N₀ : ℕ := Nat.ceil ((12 * (Δ : ℝ) + 48) / c) + 1
  refine ⟨α, hα, N₀, ?_⟩
  intro V E _ _ _ _ ends χ hn hG hloop hdeg htw s hs
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 1 ≤ Fintype.card V := by omega
    exact_mod_cast this
  have hN0_le : (12 * (Δ : ℝ) + 48) / c ≤ (Fintype.card V : ℝ) := by
    have h1 : (N₀ : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have h2 : (12 * (Δ : ℝ) + 48) / c ≤ (Nat.ceil ((12 * (Δ : ℝ) + 48) / c) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil ((12 * (Δ : ℝ) + 48) / c) : ℝ) ≤ (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; linarith
    linarith
  have hcn_ge : 12 * (Δ : ℝ) + 48 ≤ c * (Fintype.card V : ℝ) := by
    rw [div_le_iff₀ hc] at hN0_le
    linarith
  have htw_ge_R : 12 * (Δ : ℝ) + 48 ≤ ((Multigraph.toSimpleGraph ends).treewidth : ℝ) :=
    hcn_ge.trans htw
  have htw_ge : 6 * (Δ + 2) + 6 ≤ (Multigraph.toSimpleGraph ends).treewidth := by
    have : (6 * (Δ + 2) + 6 : ℝ) ≤ (Multigraph.toSimpleGraph ends).treewidth := by linarith
    exact_mod_cast this
  have hE : Fintype.card E ≤ Δ * Fintype.card V := card_edges_le_mul_of_degree_le hloop hdeg
  have hexp := tseitin_exp_le_of_refutableInSize_treewidth hG hdeg hE htw_ge hs
  refine le_trans ?_ hexp
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
  set tw := (Multigraph.toSimpleGraph ends).treewidth
  have hW_ge : (tw : ℝ) / 6 - 2 ≤ (((tw - 6) / 6 : ℕ) : ℝ) := by
    have hnat : tw ≤ 6 * ((tw - 6) / 6) + 12 := by omega
    have hreal : (tw : ℝ) ≤ 6 * (((tw - 6) / 6 : ℕ) : ℝ) + 12 := by exact_mod_cast hnat
    linarith
  have hmargin : c * (Fintype.card V : ℝ) / 12 ≤
      (((tw - 6) / 6 : ℕ) : ℝ) - (Δ : ℝ) - 2 := by
    linarith
  have hsq : (c * (Fintype.card V : ℝ) / 12) ^ 2 ≤
      ((((tw - 6) / 6 : ℕ) : ℝ) - (Δ : ℝ) - 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmargin 2
  have hdenom_pos : (0 : ℝ) < 8 * ((Δ * Fintype.card V : ℕ) : ℝ) := by
    push_cast; positivity
  calc Real.log 2 * (α * (Fintype.card V : ℝ))
      = (c * (Fintype.card V : ℝ) / 12) ^ 2 / (8 * ((Δ * Fintype.card V : ℕ) : ℝ)) := by
        dsimp only [α]
        push_cast
        field_simp [hlog2.ne', hΔR.ne', hn_pos.ne']
        ring
    _ ≤ ((((tw - 6) / 6 : ℕ) : ℝ) - (Δ : ℝ) - 2) ^ 2 /
          (8 * ((Δ * Fintype.card V : ℕ) : ℝ)) := by
        gcongr

end TseitinWidth

end CslibFrontier.Logics.Propositional.Resolution.TseitinTreewidth
