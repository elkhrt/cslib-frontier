/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepCount
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Graph homomorphism counting, component factorization, and dichotomy structure

This module formalizes homomorphism counting `#Hom(G, H)` and list-homomorphism counting
`#LHom(G, H, L)` for finite undirected graphs that may contain self-loops (`LoopedGraph`),
component factorization, explicit closed-form formulas and a certified polynomial-time evaluation
algorithm for tractable targets, and the five-way structural dichotomy with hardness-gadget
characterizations for all remaining target graphs.

## Main definitions

* `Cslib.Complexity.Counting.LoopedGraph`: an undirected graph on a vertex type `V` represented as
  a symmetric adjacency relation, allowing self-loops, with conversions `ofSimpleGraph` and
  `toSimpleGraph`.
* `Cslib.Complexity.Counting.LoopedGraph.Hom`, `Cslib.Complexity.Counting.LoopedGraph.ListHom`:
  homomorphisms and list-constrained homomorphisms between looped graphs.
* `Cslib.Complexity.Counting.LoopedGraph.homCount`,
  `Cslib.Complexity.Counting.LoopedGraph.listHomCount`: exact counts `#Hom(G, H)` and
  `#LHom(G, H, L)`.
* `Cslib.Complexity.Counting.LoopedGraph.IsCompleteReflexive`,
  `Cslib.Complexity.Counting.LoopedGraph.IsCompleteUnloopedBipartite`,
  `Cslib.Complexity.Counting.LoopedGraph.IsTractableTarget`: tractable target graph classes.
* `Cslib.Complexity.Counting.LoopedGraph.BisGadget`,
  `Cslib.Complexity.Counting.LoopedGraph.IsRectangular`,
  `Cslib.Complexity.Counting.LoopedGraph.CommonNeighborSameNeighborhood`,
  `Cslib.Complexity.Counting.LoopedGraph.HasHardObstruction`,
  `Cslib.Complexity.Counting.LoopedGraph.HasNonDegenerateTwoWalkBlock`: structural dichotomy
  predicates and hardness-gadget witnesses.
* `Cslib.Complexity.Counting.LoopedGraph.thickenEdges`,
  `Cslib.Complexity.Counting.LoopedGraph.attachBristles`: unlisted homomorphism gadgets for edge
  `t`-thickening (parallel 2-paths) and vertex-bristle degree weighting.
* `Cslib.Complexity.Counting.LoopedGraph.TractableProfile`,
  `Cslib.Complexity.Counting.LoopedGraph.TractableProfile.evalGraph`: executable polynomial-time
  `#Hom` evaluator on `Cslib.Complexity.Graph`.

## Main results

* `Cslib.Complexity.Counting.LoopedGraph.homCount_eq_prod_components`,
  `Cslib.Complexity.Counting.LoopedGraph.listHomCount_eq_prod_components`: multiplicative
  factorization of `#Hom(G, H)` and `#LHom(G, H, L)` over connected components of `G`.
* `Cslib.Complexity.Counting.LoopedGraph.homCount_eq_sum_components`,
  `Cslib.Complexity.Counting.LoopedGraph.listHomCount_eq_sum_components`: additive decomposition
  over connected components of `H` when `G` is connected.
* `Cslib.Complexity.Counting.LoopedGraph.homCount_eq_prod_sum_components`,
  `Cslib.Complexity.Counting.LoopedGraph.listHomCount_eq_prod_sum_components`: combined
  product-of-sums factorization for general finite `G` and `H`.
* `Cslib.Complexity.Counting.LoopedGraph.homCount_of_isCompleteReflexive`,
  `Cslib.Complexity.Counting.LoopedGraph.listHomCount_of_isCompleteReflexive`,
  `Cslib.Complexity.Counting.LoopedGraph.homCount_of_isCompleteUnloopedBipartiteWith`,
  `Cslib.Complexity.Counting.LoopedGraph.listHomCount_of_isCompleteUnloopedBipartiteWith`:
  explicit closed-form formulas for complete reflexive and complete unlooped bipartite targets.
* `Cslib.Complexity.Counting.LoopedGraph.dichotomy_five_way`: five-way equivalence among tractable
  component structure, rectangular adjacency (no `2 × 2` implication gadget), uniform neighborhoods
  on common neighbors, absence of the four minimal induced obstructions `{H_IS, P_3°, K_3, P_4}`,
  and absence of non-degenerate `2 × 2` principal blocks in the 2-walk matrix `A_H ^ 2`.
* `Cslib.Complexity.Counting.LoopedGraph.exists_bisLists_of_not_isTractableTarget`: every
  non-tractable target graph admits two 2-element vertex lists realizing exact bipartite
  independent-set counting `#BIS` on every finite bipartite simple graph.
* `Cslib.Complexity.Counting.LoopedGraph.homCount_thickenEdges`,
  `Cslib.Complexity.Counting.LoopedGraph.homCount_attachBristles`: exact weighted partition-function
  identities for edge `t`-thickening and vertex-bristle gadgets.
* `Cslib.Complexity.Counting.LoopedGraph.TractableProfile.evalGraph_eq_homCount`,
  `Cslib.Complexity.Counting.LoopedGraph.computableInPolyTime_homCount_of_isTractableTarget`,
  `Cslib.Complexity.Counting.LoopedGraph.computableInPolyTime_homCount_simple_of_isTractableTarget`:
  exactness and polynomial-time Turing-machine computability of `#Hom(-, H)` on looped and simple
  graphs for every finite tractable target `H`.
-/

public section

namespace Cslib.Complexity.Counting

/-! ### Undirected graphs with possible self-loops -/

/-- An undirected graph on vertex type `V` that may contain self-loops: a symmetric binary
adjacency relation on `V`. -/
@[ext]
structure LoopedGraph (V : Type*) where
  /-- The adjacency relation. -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ ⦃u v : V⦄, Adj u v → Adj v u

namespace LoopedGraph

variable {U V W : Type*}

instance instSymmAdj (G : LoopedGraph V) : Std.Symm G.Adj where
  symm _ _ h := G.symm h

/-- Symmetry of adjacency in a looped graph. -/
theorem adj_comm (G : LoopedGraph V) {u v : V} : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h => G.symm h, fun h => G.symm h⟩

/-- View a Mathlib `SimpleGraph` as an unlooped `LoopedGraph`. -/
@[expose] def ofSimpleGraph (G : SimpleGraph V) : LoopedGraph V where
  Adj := G.Adj
  symm _ _ h := G.symm.symm _ _ h

@[simp]
theorem ofSimpleGraph_adj (G : SimpleGraph V) {u v : V} :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v :=
  Iff.rfl

/-- The underlying loopless `SimpleGraph` obtained by discarding self-loops. -/
@[expose] def toSimpleGraph (G : LoopedGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem toSimpleGraph_adj (G : LoopedGraph V) {u v : V} :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ G.Adj u v :=
  Iff.rfl

@[simp]
theorem toSimpleGraph_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).toSimpleGraph = G := by
  ext u v
  simp only [toSimpleGraph_adj, ofSimpleGraph_adj, and_iff_right_iff_imp]
  exact SimpleGraph.ne_of_adj G

/-- Vertex `v` carries a self-loop in `G`. -/
@[expose] def HasLoop (G : LoopedGraph V) (v : V) : Prop :=
  G.Adj v v

/-- `G` has no self-loops. -/
@[expose] def IsUnlooped (G : LoopedGraph V) : Prop :=
  ∀ v, ¬G.Adj v v

/-- Every vertex of `G` has a self-loop. -/
@[expose] def IsReflexive (G : LoopedGraph V) : Prop :=
  ∀ v, G.Adj v v

theorem isUnlooped_ofSimpleGraph (G : SimpleGraph V) : (ofSimpleGraph G).IsUnlooped :=
  fun v => G.loopless.irrefl v

theorem ofSimpleGraph_toSimpleGraph {G : LoopedGraph V} (h : G.IsUnlooped) :
    ofSimpleGraph G.toSimpleGraph = G := by
  ext u v
  simp only [ofSimpleGraph_adj, toSimpleGraph_adj, and_iff_right_iff_imp]
  rintro huv rfl
  exact h u huv

/-- The induced subgraph of `G` on a vertex subset `S`. -/
@[expose] def induce (G : LoopedGraph V) (S : Set V) : LoopedGraph S where
  Adj u v := G.Adj u.1 v.1
  symm _ _ h := G.symm h

@[simp]
theorem induce_adj (G : LoopedGraph V) (S : Set V) {u v : S} :
    (G.induce S).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

theorem toSimpleGraph_induce (G : LoopedGraph V) (S : Set V) :
    (G.induce S).toSimpleGraph = G.toSimpleGraph.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [toSimpleGraph_adj, induce_adj, SimpleGraph.induce_adj, ne_eq, Subtype.mk.injEq]

/-- Disjoint union of two looped graphs. -/
@[expose] def sum (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) : LoopedGraph (U ⊕ V) where
  Adj
    | Sum.inl u₁, Sum.inl u₂ => G₁.Adj u₁ u₂
    | Sum.inr v₁, Sum.inr v₂ => G₂.Adj v₁ v₂
    | _, _ => False
  symm := by
    rintro (u₁ | v₁) (u₂ | v₂) h
    · exact G₁.symm h
    · exact False.elim h
    · exact False.elim h
    · exact G₂.symm h

@[simp]
theorem sum_adj_inl_inl (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) (u₁ u₂ : U) :
    (G₁.sum G₂).Adj (Sum.inl u₁) (Sum.inl u₂) ↔ G₁.Adj u₁ u₂ :=
  Iff.rfl

@[simp]
theorem sum_adj_inr_inr (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) (v₁ v₂ : V) :
    (G₁.sum G₂).Adj (Sum.inr v₁) (Sum.inr v₂) ↔ G₂.Adj v₁ v₂ :=
  Iff.rfl

@[simp]
theorem sum_adj_inl_inr (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) (u : U) (v : V) :
    ¬(G₁.sum G₂).Adj (Sum.inl u) (Sum.inr v) :=
  id

@[simp]
theorem sum_adj_inr_inl (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) (v : V) (u : U) :
    ¬(G₁.sum G₂).Adj (Sum.inr v) (Sum.inl u) :=
  id

/-- The neighborhood `{w | G.Adj v w}` of a vertex `v` (including `v` itself if it has a loop). -/
@[expose] def neighborSet (G : LoopedGraph V) (v : V) : Set V :=
  {w | G.Adj v w}

@[simp]
theorem mem_neighborSet (G : LoopedGraph V) {v w : V} :
    w ∈ G.neighborSet v ↔ G.Adj v w :=
  Iff.rfl

/-- The degree of a vertex `v` in a finite looped graph (counting a self-loop once). -/
@[expose] noncomputable def degree (G : LoopedGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

/-- The number of common neighbors of `x` and `y` in `G`, i.e. the `(x, y)` entry of `A_G ^ 2`. -/
@[expose] noncomputable def commonNeighborCount (G : LoopedGraph V) (x y : V) : ℕ :=
  Nat.card {z : V // G.Adj x z ∧ G.Adj y z}

theorem commonNeighborCount_comm (G : LoopedGraph V) (x y : V) :
    G.commonNeighborCount x y = G.commonNeighborCount y x := by
  unfold commonNeighborCount
  refine Nat.card_congr
    { toFun := fun ⟨z, hx, hy⟩ => ⟨z, hy, hx⟩
      invFun := fun ⟨z, hy, hx⟩ => ⟨z, hx, hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem commonNeighborCount_self (G : LoopedGraph V) (x : V) :
    G.commonNeighborCount x x = G.degree x := by
  unfold commonNeighborCount degree neighborSet
  refine Nat.card_congr
    { toFun := fun ⟨z, hx, _⟩ => ⟨z, hx⟩
      invFun := fun ⟨z, hx⟩ => ⟨z, hx, hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Connectivity and bipartiteness of looped graphs -/

/-- Reachability in a looped graph coincides with reachability in its underlying simple graph. -/
abbrev Reachable (G : LoopedGraph V) (u v : V) : Prop :=
  G.toSimpleGraph.Reachable u v

/-- Connected components of a looped graph are those of its underlying simple graph. -/
abbrev ConnectedComponent (G : LoopedGraph V) : Type _ :=
  G.toSimpleGraph.ConnectedComponent

/-- The connected component containing vertex `v`. -/
abbrev connectedComponentMk (G : LoopedGraph V) (v : V) : G.ConnectedComponent :=
  G.toSimpleGraph.connectedComponentMk v

/-- A looped graph is connected when its underlying simple graph is connected (in particular
nonempty). -/
abbrev Connected (G : LoopedGraph V) : Prop :=
  G.toSimpleGraph.Connected

/-- Reachability in `G` is the reflexive transitive closure of `G.Adj` (including self-loops). -/
theorem reachable_iff_reflTransGen (G : LoopedGraph V) {u v : V} :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v := by
  rw [Reachable, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail hab.2
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      rename_i b c _
      by_cases heq : b = c
      · exact heq ▸ ih
      · exact ih.tail ⟨heq, hab⟩

theorem adj_reachable (G : LoopedGraph V) {u v : V} (h : G.Adj u v) : G.Reachable u v :=
  (G.reachable_iff_reflTransGen).2 (Relation.ReflTransGen.single h)

theorem connectedComponentMk_eq_of_adj (G : LoopedGraph V) {u v : V} (h : G.Adj u v) :
    G.connectedComponentMk u = G.connectedComponentMk v :=
  Quot.sound (G.adj_reachable h)

theorem connected_induce_component (G : LoopedGraph V) (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  rw [Connected, toSimpleGraph_induce]
  exact C.connected_toSimpleGraph

/-- A bipartition `(X, Y)` of a looped graph `G` partitions all vertices into two disjoint parts
such that every edge (including any potential self-loop) crosses between `X` and `Y`. -/
structure IsBipartiteWith (G : LoopedGraph V) (X Y : Set V) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint X Y
  /-- The two parts cover all vertices. -/
  union_eq : X ∪ Y = Set.univ
  /-- Every edge crosses between `X` and `Y`. -/
  mem_of_adj : ∀ {u v}, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

/-- A looped graph is bipartite if it admits a covering bipartition (which forces it to be
unlooped). -/
@[expose] def IsBipartite (G : LoopedGraph V) : Prop :=
  ∃ X Y : Set V, G.IsBipartiteWith X Y

theorem IsBipartiteWith.isUnlooped {G : LoopedGraph V} {X Y : Set V}
    (h : G.IsBipartiteWith X Y) : G.IsUnlooped := by
  intro v hv
  rcases h.mem_of_adj hv with ⟨hX, hY⟩ | ⟨hY, hX⟩ <;>
    exact Set.disjoint_left.mp h.disjoint hX hY

theorem IsBipartite.isUnlooped {G : LoopedGraph V} (h : G.IsBipartite) : G.IsUnlooped :=
  let ⟨_, _, hXY⟩ := h
  hXY.isUnlooped

theorem IsBipartiteWith.symm {G : LoopedGraph V} {X Y : Set V}
    (h : G.IsBipartiteWith X Y) : G.IsBipartiteWith Y X where
  disjoint := h.disjoint.symm
  union_eq := by rw [Set.union_comm, h.union_eq]
  mem_of_adj huv := (h.mem_of_adj huv).symm

/-- A looped graph is bipartite iff it admits a 2-coloring `V → Bool` assigning distinct colors
to adjacent vertices (including loops). -/
theorem isBipartite_iff_exists_twoColoring (G : LoopedGraph V) :
    G.IsBipartite ↔ ∃ c : V → Bool, ∀ {u v}, G.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨X, Y, h⟩
    classical
    refine ⟨fun v => decide (v ∈ Y), fun {u v} huv => ?_⟩
    rcases h.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · have huY : u ∉ Y := Set.disjoint_left.mp h.disjoint huX
      simp [huY, hvY]
    · have hvY : v ∉ Y := Set.disjoint_left.mp h.disjoint hvX
      simp [huY, hvY]
  · rintro ⟨c, hc⟩
    refine ⟨{v | c v = false}, {v | c v = true}, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v h0 h1
      simp only [Set.mem_ofPred_eq] at h0 h1
      rw [h0] at h1
      exact Bool.false_ne_true h1
    · ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      cases c v <;> simp
    · intro u v huv
      have hne := hc huv
      cases hcu : c u <;> cases hcv : c v <;> simp_all

/-- A looped graph is bipartite iff it is unlooped and its underlying simple graph is bipartite. -/
theorem isBipartite_iff_isUnlooped_and_simple (G : LoopedGraph V) :
    G.IsBipartite ↔ G.IsUnlooped ∧ G.toSimpleGraph.IsBipartite := by
  rw [isBipartite_iff_exists_twoColoring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v hv => hc hv rfl, ?_⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) ?_⟩
    intro u v huv
    have hne := hc huv.2
    cases hcu : c u <;> cases hcv : c v <;> simp_all
  · rintro ⟨hunl, ⟨col⟩⟩
    refine ⟨fun v => decide (col v = 1), fun {u v} huv => ?_⟩
    have hne : u ≠ v := by
      rintro rfl
      exact hunl u huv
    have hcol : col u ≠ col v := col.valid ⟨hne, huv⟩
    intro heq
    apply hcol
    apply Fin.ext
    have hu := (col u).isLt
    have hv := (col v).isLt
    have heq' : (col u).val = 1 ↔ (col v).val = 1 := by
      simpa only [decide_eq_decide, Fin.ext_iff, Fin.val_one'] using heq
    omega

/-! ### Canonical target graphs -/

/-- The complete reflexive graph `K_W°` on `W`: every pair of vertices (including self-loops) is
adjacent. -/
@[expose] def completeReflexive (W : Type*) : LoopedGraph W where
  Adj _ _ := True
  symm _ _ _ := trivial

/-- The complete unlooped bipartite graph `K_{A, B}` on `A ⊕ B`. -/
@[expose] def completeBipartite (A B : Type*) : LoopedGraph (A ⊕ B) where
  Adj
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := by
    rintro (_ | _) (_ | _) h <;> exact h

/-- The hard-core (independent-set) target graph `H_IS` on `Bool`: `false` has a loop and an edge
to `true`, while `true` has no loop. -/
@[expose] def hardCoreTarget : LoopedGraph Bool where
  Adj a b := ¬(a = true ∧ b = true)
  symm _ _ h h' := h ⟨h'.2, h'.1⟩

instance : DecidableRel hardCoreTarget.Adj := fun a b =>
  inferInstanceAs (Decidable ¬(a = true ∧ b = true))

/-- The reflexive 3-vertex path `P_3°` on `Fin 3`: all three vertices carry loops, with edges
`0—1` and `1—2` and non-edge `0—2`. -/
@[expose] def reflexivePath3 : LoopedGraph (Fin 3) where
  Adj a b := (a.val + 1 ≠ b.val + 3) ∧ (b.val + 1 ≠ a.val + 3)
  symm _ _ h := ⟨h.2, h.1⟩

instance : DecidableRel reflexivePath3.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1 ≠ b.val + 3) ∧ (b.val + 1 ≠ a.val + 3)))

/-- The unlooped triangle `K_3` on `Fin 3`. -/
@[expose] def triangle : LoopedGraph (Fin 3) :=
  ofSimpleGraph (⊤ : SimpleGraph (Fin 3))

instance : DecidableRel triangle.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b))

/-- The unlooped 4-vertex path `P_4` on `Fin 4`: `0—1—2—3` with no loops and no chords. -/
@[expose] def path4 : LoopedGraph (Fin 4) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm _ _ h := h.symm

instance : DecidableRel path4.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

/-! ### Graph homomorphisms, list homomorphisms, and exact counts -/

/-- A homomorphism `G → H` of looped graphs: a vertex map preserving adjacency (including
self-loops). -/
@[ext]
structure Hom (G : LoopedGraph V) (H : LoopedGraph W) where
  /-- Underlying vertex function. -/
  toFun : V → W
  /-- Adjacency preservation. -/
  map_adj' : ∀ {u v : V}, G.Adj u v → H.Adj (toFun u) (toFun v)

instance instFunLikeHom {G : LoopedGraph V} {H : LoopedGraph W} : FunLike (Hom G H) V W where
  coe := Hom.toFun
  coe_injective _ _ h := Hom.ext h

theorem Hom.map_adj {G : LoopedGraph V} {H : LoopedGraph W} (f : Hom G H)
    {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) :=
  f.map_adj' h

/-- Identity homomorphism on a looped graph. -/
@[expose] def Hom.id (G : LoopedGraph V) : Hom G G where
  toFun := _root_.id
  map_adj' h := h

/-- Composition of looped graph homomorphisms. -/
@[expose] def Hom.comp {G : LoopedGraph U} {H : LoopedGraph V} {K : LoopedGraph W}
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toFun := g ∘ f
  map_adj' h := g.map_adj (f.map_adj h)

/-- A homomorphism maps reachable pairs to reachable pairs. -/
theorem Hom.map_reachable {G : LoopedGraph V} {H : LoopedGraph W} (f : Hom G H)
    {u v : V} (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  rw [reachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (f.map_adj hab)

/-- An isomorphism between looped graphs. -/
structure Iso (G : LoopedGraph V) (H : LoopedGraph W) where
  /-- Underlying bijection on vertices. -/
  toEquiv : V ≃ W
  /-- Exact preservation of adjacency (including self-loops). -/
  map_adj_iff' : ∀ {u v : V}, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v

/-- Forward homomorphism of an isomorphism. -/
@[expose] def Iso.toHom {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) : Hom G H where
  toFun := e.toEquiv
  map_adj' h := e.map_adj_iff'.2 h

/-- Inverse isomorphism. -/
@[expose] def Iso.symm {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) : Iso H G where
  toEquiv := e.toEquiv.symm
  map_adj_iff' {x y} := by
    have h := e.map_adj_iff' (u := e.toEquiv.symm x) (v := e.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- A list homomorphism `G → H` respecting vertex constraint lists `L : V → Set W`. -/
@[ext]
structure ListHom (G : LoopedGraph V) (H : LoopedGraph W) (L : V → Set W) extends Hom G H where
  /-- Every vertex maps into its allowed list. -/
  mem_list' : ∀ v : V, toFun v ∈ L v

instance instFunLikeListHom {G : LoopedGraph V} {H : LoopedGraph W} {L : V → Set W} :
    FunLike (ListHom G H L) V W where
  coe f := f.toHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact Hom.ext h

theorem ListHom.map_adj {G : LoopedGraph V} {H : LoopedGraph W} {L : V → Set W}
    (f : ListHom G H L) {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) :=
  f.toHom.map_adj h

theorem ListHom.mem_list {G : LoopedGraph V} {H : LoopedGraph W} {L : V → Set W}
    (f : ListHom G H L) (v : V) : f v ∈ L v :=
  f.mem_list' v

instance instFiniteHom [Finite V] [Finite W] {G : LoopedGraph V} {H : LoopedGraph W} :
    Finite (Hom G H) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

instance instFiniteListHom [Finite V] [Finite W] {G : LoopedGraph V} {H : LoopedGraph W}
    {L : V → Set W} : Finite (ListHom G H L) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- The number `#Hom(G, H)` of graph homomorphisms from `G` to `H`. -/
@[expose] noncomputable def homCount (G : LoopedGraph V) (H : LoopedGraph W) : ℕ :=
  Nat.card (Hom G H)

/-- The number `#LHom(G, H, L)` of list homomorphisms from `G` to `H` respecting `L`. -/
@[expose] noncomputable def listHomCount (G : LoopedGraph V) (H : LoopedGraph W)
    (L : V → Set W) : ℕ :=
  Nat.card (ListHom G H L)

/-- Homomorphisms coincide with list homomorphisms when every list is `Set.univ`. -/
def listHomUnivEquiv (G : LoopedGraph V) (H : LoopedGraph W) :
    ListHom G H (fun _ => Set.univ) ≃ Hom G H where
  toFun f := f.toHom
  invFun f := ⟨f, fun _ => trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem listHomCount_univ (G : LoopedGraph V) (H : LoopedGraph W) :
    listHomCount G H (fun _ => Set.univ) = homCount G H :=
  Nat.card_congr (listHomUnivEquiv G H)

theorem listHomCount_mono [Finite V] [Finite W] (G : LoopedGraph V) (H : LoopedGraph W)
    {L₁ L₂ : V → Set W} (hL : ∀ v, L₁ v ⊆ L₂ v) :
    listHomCount G H L₁ ≤ listHomCount G H L₂ := by
  refine Nat.card_le_card_of_injective
    (fun f : ListHom G H L₁ => (⟨f.toHom, fun v => hL v (f.mem_list v)⟩ : ListHom G H L₂)) ?_
  intro f g hfg
  apply DFunLike.coe_injective
  exact congrArg (fun k : ListHom G H L₂ => (k : V → W)) hfg

theorem listHomCount_le_homCount [Finite V] [Finite W] (G : LoopedGraph V) (H : LoopedGraph W)
    (L : V → Set W) : listHomCount G H L ≤ homCount G H := by
  rw [← listHomCount_univ]
  exact listHomCount_mono G H fun _ _ _ => trivial

/-- Graph isomorphisms preserve `#Hom`. -/
theorem homCount_congr {G₁ : LoopedGraph U} {G₂ : LoopedGraph V}
    {H₁ : LoopedGraph W} {W' : Type*} {H₂ : LoopedGraph W'}
    (eG : Iso G₁ G₂) (eH : Iso H₁ H₂) :
    homCount G₁ H₁ = homCount G₂ H₂ := by
  refine Nat.card_congr
    { toFun := fun f => (eH.toHom.comp f).comp eG.symm.toHom
      invFun := fun g => (eH.symm.toHom.comp g).comp eG.toHom
      left_inv := fun f => by
        ext u
        change eH.toEquiv.symm (eH.toEquiv (f (eG.toEquiv.symm (eG.toEquiv u)))) = f u
        simp only [Equiv.symm_apply_apply]
      right_inv := fun g => by
        ext v
        change eH.toEquiv (eH.toEquiv.symm (g (eG.toEquiv (eG.toEquiv.symm v)))) = g v
        simp only [Equiv.apply_symm_apply] }

theorem homCount_empty_left [IsEmpty V] (G : LoopedGraph V) (H : LoopedGraph W) :
    homCount G H = 1 := by
  have : Unique (Hom G H) :=
    { default := ⟨isEmptyElim, fun {u} => isEmptyElim u⟩
      uniq := fun f => by ext u; exact isEmptyElim u }
  exact Nat.card_unique

theorem homCount_empty_right [Nonempty V] [IsEmpty W] (G : LoopedGraph V) (H : LoopedGraph W) :
    homCount G H = 0 := by
  have : IsEmpty (Hom G H) := ⟨fun f => isEmptyElim (f (Classical.arbitrary V))⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

theorem homCount_eq_zero_of_hasLoop_of_isUnlooped {G : LoopedGraph V} {H : LoopedGraph W}
    {v : V} (hv : G.HasLoop v) (hH : H.IsUnlooped) : homCount G H = 0 := by
  have : IsEmpty (Hom G H) := ⟨fun f => hH (f v) (f.map_adj hv)⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

theorem listHomCount_eq_zero_of_hasLoop_of_isUnlooped {G : LoopedGraph V} {H : LoopedGraph W}
    {L : V → Set W} {v : V} (hv : G.HasLoop v) (hH : H.IsUnlooped) :
    listHomCount G H L = 0 := by
  have : IsEmpty (ListHom G H L) := ⟨fun f => hH (f v) (f.map_adj hv)⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- Explicit finite `Finset.filter` formula for `#Hom(G, H)`. -/
theorem homCount_eq_card_filter [Fintype V] [DecidableEq V] [Fintype W] (G : LoopedGraph V)
    (H : LoopedGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    homCount G H =
      (Finset.univ.filter fun f : V → W => ∀ u v, G.Adj u v → H.Adj (f u) (f v)).card := by
  have : Fintype (Hom G H) := Fintype.ofFinite _
  rw [homCount, Nat.card_eq_fintype_card]
  have e : Hom G H ≃ {f : V → W // ∀ u v, G.Adj u v → H.Adj (f u) (f v)} :=
    { toFun := fun f => ⟨f, fun _ _ h => f.map_adj h⟩
      invFun := fun f => ⟨f.1, fun h => f.2 _ _ h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

/-- Explicit finite `Finset.filter` formula for `#LHom(G, H, L)`. -/
theorem listHomCount_eq_card_filter [Fintype V] [DecidableEq V] [Fintype W] (G : LoopedGraph V)
    (H : LoopedGraph W) (L : V → Set W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [∀ v, DecidablePred (· ∈ L v)] :
    listHomCount G H L =
      (Finset.univ.filter fun f : V → W =>
        (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧ ∀ v, f v ∈ L v).card := by
  have : Fintype (ListHom G H L) := Fintype.ofFinite _
  rw [listHomCount, Nat.card_eq_fintype_card]
  have e : ListHom G H L ≃
      {f : V → W // (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧ ∀ v, f v ∈ L v} :=
    { toFun := fun f => ⟨f, ⟨fun _ _ h => f.map_adj h, f.mem_list⟩⟩
      invFun := fun f => ⟨⟨f.1, fun h => f.2.1 _ _ h⟩, f.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

/-- Homomorphisms from a simple graph `G` to `H_IS` correspond bijectively to independent sets
of `G`, so `#Hom(G, H_IS) = G.indepSetCount`. -/
theorem homCount_ofSimpleGraph_hardCoreTarget [Finite V] (G : SimpleGraph V) :
    homCount (ofSimpleGraph G) hardCoreTarget = G.indepSetCount := by
  classical
  rw [homCount, SimpleGraph.indepSetCount, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun f => ⟨{v | f v = true}, fun u hu v hv _ huv =>
        f.map_adj huv ⟨hu, hv⟩⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨fun v => decide (v ∈ S), fun {u v} huv ⟨hu, hv⟩ => by
          simp only [decide_eq_true_eq] at hu hv
          exact hS hu hv (G.ne_of_adj huv) huv⟩
      left_inv := fun f => by
        ext v
        dsimp only
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Set.mem_ofPred_eq]
        rfl
      right_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext
        ext v
        change decide (v ∈ S) = true ↔ v ∈ S
        exact decide_eq_true_iff }

/-- Homomorphisms from a simple graph `G` to the complete unlooped graph `K_q` correspond
bijectively to proper `q`-colorings of `G`. -/
theorem homCount_ofSimpleGraph_completeUnlooped (G : SimpleGraph V) (q : ℕ) :
    homCount (ofSimpleGraph G) (ofSimpleGraph (⊤ : SimpleGraph (Fin q))) =
      Nat.card (G.Coloring (Fin q)) := by
  refine Nat.card_congr
    { toFun := fun f => SimpleGraph.Coloring.mk f fun {u v} huv => f.map_adj huv
      invFun := fun c => ⟨c, fun {u v} huv => c.valid huv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Component factorization: multiplicative in `G` and additive in `H` -/

private theorem pi_component_eval_eq {G : LoopedGraph V} {H : LoopedGraph W} {L : V → Set W}
    (fs : ∀ C : G.ConnectedComponent, ListHom (G.induce C.supp) H (fun v => L v.1))
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) {v : V} (hv₁ : v ∈ C₁.supp)
    (hv₂ : v ∈ C₂.supp) :
    fs C₁ ⟨v, hv₁⟩ = fs C₂ ⟨v, hv₂⟩ := by
  subst hC
  rfl

/-- A list homomorphism from `G` to `H` is equivalent to an independent family of list
homomorphisms on the connected components of `G`. -/
def listHomEquivPiComponents (G : LoopedGraph V) (H : LoopedGraph W) (L : V → Set W) :
    ListHom G H L ≃
      ∀ C : G.ConnectedComponent, ListHom (G.induce C.supp) H (fun v => L v.1) where
  toFun f C := ⟨⟨fun v => f v.1, fun h => f.map_adj h⟩, fun v => f.mem_list v.1⟩
  invFun fs :=
    ⟨⟨fun v => fs (G.connectedComponentMk v) ⟨v, rfl⟩, by
        intro u v huv
        have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
          G.connectedComponentMk_eq_of_adj huv
        have hmem : v ∈ (G.connectedComponentMk u).supp := hC.symm
        rw [pi_component_eval_eq fs hC.symm rfl hmem]
        exact (fs (G.connectedComponentMk u)).map_adj (u := ⟨u, rfl⟩) (v := ⟨v, hmem⟩) huv⟩,
      fun v => (fs (G.connectedComponentMk v)).mem_list ⟨v, rfl⟩⟩
  left_inv f := by
    ext v
    rfl
  right_inv fs := by
    funext C
    ext ⟨v, hv⟩
    exact pi_component_eval_eq fs hv rfl hv

/-- A homomorphism from `G` to `H` is equivalent to an independent family of homomorphisms on
the connected components of `G`. -/
def homEquivPiComponents (G : LoopedGraph V) (H : LoopedGraph W) :
    Hom G H ≃ ∀ C : G.ConnectedComponent, Hom (G.induce C.supp) H :=
  (listHomUnivEquiv G H).symm.trans <|
    (listHomEquivPiComponents G H _).trans <|
      Equiv.piCongrRight fun C => listHomUnivEquiv (G.induce C.supp) H

/-- **Multiplicative factorization of `#LHom` over connected components of `G`.** -/
theorem listHomCount_eq_prod_components (G : LoopedGraph V) (H : LoopedGraph W) (L : V → Set W)
    [Fintype G.ConnectedComponent] :
    listHomCount G H L =
      ∏ C : G.ConnectedComponent, listHomCount (G.induce C.supp) H (fun v => L v.1) := by
  rw [listHomCount, Nat.card_congr (listHomEquivPiComponents G H L), Nat.card_pi]
  rfl

/-- **Multiplicative factorization of `#Hom` over connected components of `G`.** -/
theorem homCount_eq_prod_components (G : LoopedGraph V) (H : LoopedGraph W)
    [Fintype G.ConnectedComponent] :
    homCount G H = ∏ C : G.ConnectedComponent, homCount (G.induce C.supp) H := by
  rw [homCount, Nat.card_congr (homEquivPiComponents G H), Nat.card_pi]
  rfl

/-- `#LHom` multiplies over a disjoint union on the left. -/
theorem listHomCount_sum_left [Finite U] [Finite V] [Finite W]
    (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) (H : LoopedGraph W)
    (L₁ : U → Set W) (L₂ : V → Set W) :
    listHomCount (G₁.sum G₂) H (Sum.elim L₁ L₂) =
      listHomCount G₁ H L₁ * listHomCount G₂ H L₂ := by
  rw [listHomCount, listHomCount, listHomCount, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun f =>
        (⟨⟨fun u => f (Sum.inl u), fun h => f.map_adj h⟩, fun u => f.mem_list (Sum.inl u)⟩,
         ⟨⟨fun v => f (Sum.inr v), fun h => f.map_adj h⟩, fun v => f.mem_list (Sum.inr v)⟩)
      invFun := fun ⟨f₁, f₂⟩ =>
        ⟨⟨Sum.elim f₁ f₂, by
            rintro (u₁ | v₁) (u₂ | v₂) h
            · exact f₁.map_adj h
            · exact False.elim h
            · exact False.elim h
            · exact f₂.map_adj h⟩,
          by rintro (u | v); exacts [f₁.mem_list u, f₂.mem_list v]⟩
      left_inv := fun f => by ext (u | v) <;> rfl
      right_inv := fun ⟨f₁, f₂⟩ => by
        apply Prod.ext <;> ext x <;> rfl }

/-- `#Hom` multiplies over a disjoint union on the left. -/
theorem homCount_sum_left [Finite U] [Finite V] [Finite W]
    (G₁ : LoopedGraph U) (G₂ : LoopedGraph V) (H : LoopedGraph W) :
    homCount (G₁.sum G₂) H = homCount G₁ H * homCount G₂ H := by
  have h := listHomCount_sum_left G₁ G₂ H (fun _ => Set.univ) (fun _ => Set.univ)
  have helim : (Sum.elim (fun _ : U => (Set.univ : Set W)) (fun _ : V => Set.univ)) =
      fun _ => Set.univ := by
    funext x
    cases x <;> rfl
  simpa only [helim, listHomCount_univ] using h

private theorem sigma_listHom_ext {G : LoopedGraph V} {H : LoopedGraph W} {L : V → Set W}
    {D₁ D₂ : H.ConnectedComponent} (hD : D₁ = D₂)
    (g₁ : ListHom G (H.induce D₁.supp) (fun v => {w : D₁.supp | w.1 ∈ L v}))
    (g₂ : ListHom G (H.induce D₂.supp) (fun v => {w : D₂.supp | w.1 ∈ L v}))
    (hval : ∀ v, (g₁ v).1 = (g₂ v).1) :
    (⟨D₁, g₁⟩ : Σ D : H.ConnectedComponent,
        ListHom G (H.induce D.supp) (fun v => {w : D.supp | w.1 ∈ L v})) = ⟨D₂, g₂⟩ := by
  subst hD
  congr 1
  ext v
  exact hval v

/-- A list homomorphism from a connected graph `G` into `H` maps all vertices into a single
connected component of `H`. -/
noncomputable def listHomEquivSigmaComponents {G : LoopedGraph V} (hG : G.Connected)
    (H : LoopedGraph W) (L : V → Set W) :
    ListHom G H L ≃
      Σ D : H.ConnectedComponent, ListHom G (H.induce D.supp) (fun v => {w : D.supp | w.1 ∈ L v}) :=
  let v₀ : V := hG.nonempty.some
  { toFun := fun f =>
      ⟨H.connectedComponentMk (f v₀),
        ⟨⟨fun v => ⟨f v, Quot.sound (f.toHom.map_reachable (hG.preconnected v v₀))⟩,
          fun h => f.map_adj h⟩,
        fun v => f.mem_list v⟩⟩
    invFun := fun ⟨_, g⟩ =>
      ⟨⟨fun v => (g v).1, fun h => g.map_adj h⟩, fun v => g.mem_list v⟩
    left_inv := fun f => by ext v; rfl
    right_inv := fun ⟨D, g⟩ =>
      sigma_listHom_ext (g v₀).2 _ g fun _ => rfl }

/-- A homomorphism from a connected graph `G` into `H` maps into a unique connected component
of `H`. -/
noncomputable def homEquivSigmaComponents {G : LoopedGraph V} (hG : G.Connected)
    (H : LoopedGraph W) :
    Hom G H ≃ Σ D : H.ConnectedComponent, Hom G (H.induce D.supp) :=
  (listHomUnivEquiv G H).symm.trans <|
    (listHomEquivSigmaComponents hG H _).trans <|
      Equiv.sigmaCongrRight fun D =>
        (Equiv.refl _).trans (listHomUnivEquiv G (H.induce D.supp))

/-- **Additive decomposition of `#LHom` over connected components of `H`** for connected `G`. -/
theorem listHomCount_eq_sum_components [Finite V] [Finite W]
    {G : LoopedGraph V} (hG : G.Connected) (H : LoopedGraph W) (L : V → Set W)
    [Fintype H.ConnectedComponent] :
    listHomCount G H L =
      ∑ D : H.ConnectedComponent,
        listHomCount G (H.induce D.supp) (fun v => {w : D.supp | w.1 ∈ L v}) := by
  rw [listHomCount, Nat.card_congr (listHomEquivSigmaComponents hG H L), Nat.card_sigma]
  rfl

/-- **Additive decomposition of `#Hom` over connected components of `H`** for connected `G`. -/
theorem homCount_eq_sum_components [Finite V] [Finite W]
    {G : LoopedGraph V} (hG : G.Connected) (H : LoopedGraph W)
    [Fintype H.ConnectedComponent] :
    homCount G H = ∑ D : H.ConnectedComponent, homCount G (H.induce D.supp) := by
  rw [homCount, Nat.card_congr (homEquivSigmaComponents hG H), Nat.card_sigma]
  rfl

/-- `#Hom` adds over a disjoint union on the right when `G` is connected. -/
theorem homCount_sum_right [Finite U] [Finite V] [Finite W]
    {G : LoopedGraph U} (hG : G.Connected) (H₁ : LoopedGraph V) (H₂ : LoopedGraph W) :
    homCount G (H₁.sum H₂) = homCount G H₁ + homCount G H₂ := by
  rw [homCount, homCount, homCount, ← Nat.card_sum]
  let u₀ : U := hG.nonempty.some
  have hall_l (f : Hom G (H₁.sum H₂)) (v₀ : V) (h0 : f u₀ = Sum.inl v₀) (u : U) :
      ∃ v : V, f u = Sum.inl v := by
    have hreach := f.map_reachable (hG.preconnected u₀ u)
    rw [reachable_iff_reflTransGen, h0] at hreach
    generalize hx : f u = x at hreach
    clear hx u
    induction hreach with
    | refl => exact ⟨v₀, rfl⟩
    | tail _ hab ih =>
      obtain ⟨v, rfl⟩ := ih
      cases ‹V ⊕ W› with
      | inl v' => exact ⟨v', rfl⟩
      | inr w' => exact False.elim hab
  have hall_r (f : Hom G (H₁.sum H₂)) (w₀ : W) (h0 : f u₀ = Sum.inr w₀) (u : U) :
      ∃ w : W, f u = Sum.inr w := by
    have hreach := f.map_reachable (hG.preconnected u₀ u)
    rw [reachable_iff_reflTransGen, h0] at hreach
    generalize hx : f u = x at hreach
    clear hx u
    induction hreach with
    | refl => exact ⟨w₀, rfl⟩
    | tail _ hab ih =>
      obtain ⟨w, rfl⟩ := ih
      cases ‹V ⊕ W› with
      | inl v' => exact False.elim hab
      | inr w' => exact ⟨w', rfl⟩
  classical
  have hall_r' (f : Hom G (H₁.sum H₂)) (h : ¬∃ v₀, f u₀ = Sum.inl v₀) (u : U) :
      ∃ w : W, f u = Sum.inr w := by
    cases h0 : f u₀ with
    | inl v₀ => exact False.elim (h ⟨v₀, h0⟩)
    | inr w₀ => exact hall_r f w₀ h0 u
  refine Nat.card_congr
    { toFun := fun f =>
        if h : ∃ v₀, f u₀ = Sum.inl v₀ then
          Sum.inl ⟨fun u => (hall_l f h.choose h.choose_spec u).choose, fun {u₁ u₂} hadj => by
            have h1 := (hall_l f h.choose h.choose_spec u₁).choose_spec
            have h2 := (hall_l f h.choose h.choose_spec u₂).choose_spec
            have hf := f.map_adj hadj
            rw [h1, h2] at hf
            exact hf⟩
        else
          Sum.inr ⟨fun u => (hall_r' f h u).choose, fun {u₁ u₂} hadj => by
            have h1 := (hall_r' f h u₁).choose_spec
            have h2 := (hall_r' f h u₂).choose_spec
            have hf := f.map_adj hadj
            rw [h1, h2] at hf
            exact hf⟩
      invFun := fun
        | Sum.inl g => ⟨fun u => Sum.inl (g u), fun h => g.map_adj h⟩
        | Sum.inr g => ⟨fun u => Sum.inr (g u), fun h => g.map_adj h⟩
      left_inv := fun f => by
        ext u
        dsimp only
        by_cases h : ∃ v₀, f u₀ = Sum.inl v₀
        · simp only [dite_eq_left h]
          exact (hall_l f h.choose h.choose_spec u).choose_spec.symm
        · simp only [dite_eq_right h]
          exact (hall_r' f h u).choose_spec.symm
      right_inv := fun
        | Sum.inl g => by
          have h : ∃ v₀, (⟨fun u => Sum.inl (g u), fun h => g.map_adj h⟩ :
              Hom G (H₁.sum H₂)) u₀ = Sum.inl v₀ := ⟨g u₀, rfl⟩
          dsimp only
          rw [dite_eq_left h]
          refine congrArg Sum.inl (Hom.ext (funext fun u => ?_))
          exact Sum.inl.inj (hall_l _ h.choose h.choose_spec u).choose_spec.symm
        | Sum.inr g => by
          have h : ¬∃ v₀, (⟨fun u => Sum.inr (g u), fun h => g.map_adj h⟩ :
              Hom G (H₁.sum H₂)) u₀ = Sum.inl v₀ := by
            rintro ⟨v₀, hv⟩
            exact Sum.inr_ne_inl hv
          dsimp only
          rw [dite_eq_right h]
          refine congrArg Sum.inr (Hom.ext (funext fun u => ?_))
          exact Sum.inr.inj (hall_r' _ h u).choose_spec.symm }

/-- **Master product-of-sums factorization for `#LHom(G, H, L)`.** -/
theorem listHomCount_eq_prod_sum_components [Finite V] [Finite W]
    (G : LoopedGraph V) (H : LoopedGraph W) (L : V → Set W)
    [Fintype G.ConnectedComponent] [Fintype H.ConnectedComponent] :
    listHomCount G H L =
      ∏ C : G.ConnectedComponent, ∑ D : H.ConnectedComponent,
        listHomCount (G.induce C.supp) (H.induce D.supp)
          (fun v => {w : D.supp | w.1 ∈ L v.1}) := by
  rw [listHomCount_eq_prod_components]
  refine Finset.prod_congr rfl fun C _ => ?_
  exact listHomCount_eq_sum_components (G.connected_induce_component C) H (fun v => L v.1)

/-- **Master product-of-sums factorization for `#Hom(G, H)`.** -/
theorem homCount_eq_prod_sum_components [Finite V] [Finite W]
    (G : LoopedGraph V) (H : LoopedGraph W)
    [Fintype G.ConnectedComponent] [Fintype H.ConnectedComponent] :
    homCount G H =
      ∏ C : G.ConnectedComponent, ∑ D : H.ConnectedComponent,
        homCount (G.induce C.supp) (H.induce D.supp) := by
  rw [homCount_eq_prod_components]
  refine Finset.prod_congr rfl fun C _ => ?_
  exact homCount_eq_sum_components (G.connected_induce_component C) H

/-! ### Tractable targets and explicit closed-form counting formulas -/

/-- A looped graph is complete reflexive when every pair of vertices (including self-loops) is
adjacent. -/
@[expose] def IsCompleteReflexive (H : LoopedGraph W) : Prop :=
  ∀ x y : W, H.Adj x y

/-- A looped graph is complete unlooped bipartite with parts `(A, B)` when `(A, B)` partitions
all vertices and adjacency holds precisely between `A` and `B`. Note that this includes an
isolated unlooped vertex (`K_{1, 0}`). -/
structure IsCompleteUnloopedBipartiteWith (H : LoopedGraph W) (A B : Set W) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint A B
  /-- The two parts cover all vertices. -/
  union_eq : A ∪ B = Set.univ
  /-- Adjacency holds precisely between opposite parts. -/
  adj_iff : ∀ x y : W, H.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

/-- A looped graph is complete unlooped bipartite if it admits some covering complete
bipartition. -/
@[expose] def IsCompleteUnloopedBipartite (H : LoopedGraph W) : Prop :=
  ∃ A B : Set W, H.IsCompleteUnloopedBipartiteWith A B

theorem IsCompleteUnloopedBipartiteWith.isBipartiteWith {H : LoopedGraph W} {A B : Set W}
    (h : H.IsCompleteUnloopedBipartiteWith A B) : H.IsBipartiteWith A B where
  disjoint := h.disjoint
  union_eq := h.union_eq
  mem_of_adj huv := (h.adj_iff _ _).1 huv

theorem IsCompleteUnloopedBipartiteWith.isUnlooped {H : LoopedGraph W} {A B : Set W}
    (h : H.IsCompleteUnloopedBipartiteWith A B) : H.IsUnlooped :=
  h.isBipartiteWith.isUnlooped

theorem IsCompleteUnloopedBipartite.isBipartite {H : LoopedGraph W}
    (h : H.IsCompleteUnloopedBipartite) : H.IsBipartite :=
  let ⟨A, B, hAB⟩ := h
  ⟨A, B, hAB.isBipartiteWith⟩

theorem IsCompleteUnloopedBipartite.isUnlooped {H : LoopedGraph W}
    (h : H.IsCompleteUnloopedBipartite) : H.IsUnlooped :=
  h.isBipartite.isUnlooped

/-- A connected component is tractable when it is either complete reflexive or complete unlooped
bipartite. -/
@[expose] def IsTractableComponent (H : LoopedGraph W) : Prop :=
  H.IsCompleteReflexive ∨ H.IsCompleteUnloopedBipartite

/-- A target graph `H` is tractable when every connected component of `H` is complete reflexive
or complete unlooped bipartite. -/
@[expose] def IsTractableTarget (H : LoopedGraph W) : Prop :=
  ∀ D : H.ConnectedComponent, (H.induce D.supp).IsTractableComponent

/-- Pullback of bipartiteness along a homomorphism. -/
theorem isBipartite_of_hom {G : LoopedGraph V} {H : LoopedGraph W}
    (f : Hom G H) (hH : H.IsBipartite) : G.IsBipartite := by
  obtain ⟨A, B, hAB⟩ := hH
  refine ⟨f ⁻¹' A, f ⁻¹' B, ?_, ?_, ?_⟩
  · exact hAB.disjoint.preimage f
  · rw [← Set.preimage_union, hAB.union_eq, Set.preimage_univ]
  · intro u v huv
    exact hAB.mem_of_adj (f.map_adj huv)

/-- If `G` is not bipartite and `H` is bipartite, then `#Hom(G, H) = 0`. -/
theorem homCount_eq_zero_of_not_isBipartite {G : LoopedGraph V} {H : LoopedGraph W}
    (hG : ¬G.IsBipartite) (hH : H.IsBipartite) : homCount G H = 0 := by
  have : IsEmpty (Hom G H) := ⟨fun f => hG (isBipartite_of_hom f hH)⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- If `G` is not bipartite and `H` is bipartite, then `#LHom(G, H, L) = 0`. -/
theorem listHomCount_eq_zero_of_not_isBipartite {G : LoopedGraph V} {H : LoopedGraph W}
    {L : V → Set W} (hG : ¬G.IsBipartite) (hH : H.IsBipartite) :
    listHomCount G H L = 0 := by
  have : IsEmpty (ListHom G H L) := ⟨fun f => hG (isBipartite_of_hom f.toHom hH)⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- **Closed form for `#LHom` into a complete reflexive graph**: every vertex independently
chooses an element of its allowed list. -/
theorem listHomCount_of_isCompleteReflexive [Fintype V]
    (G : LoopedGraph V) {H : LoopedGraph W} (hH : H.IsCompleteReflexive) (L : V → Set W) :
    listHomCount G H L = ∏ v : V, Nat.card (L v) := by
  rw [listHomCount, ← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun f v => ⟨f v, f.mem_list v⟩
      invFun := fun g => ⟨⟨fun v => (g v).1, fun _ => hH _ _⟩, fun v => (g v).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Closed form for `#Hom` into a complete reflexive graph**: `#Hom(G, K_k°) = k ^ |V|`. -/
theorem homCount_of_isCompleteReflexive [Finite V]
    (G : LoopedGraph V) {H : LoopedGraph W} (hH : H.IsCompleteReflexive) :
    homCount G H = Nat.card W ^ Nat.card V := by
  rw [homCount, ← Nat.card_fun]
  refine Nat.card_congr
    { toFun := fun f => f
      invFun := fun g => ⟨g, fun _ => hH _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem listHom_bipartite_orient {G : LoopedGraph V} (hG : G.Connected)
    {X Y : Set V} (hG_bip : G.IsBipartiteWith X Y)
    {H : LoopedGraph W} {A B : Set W} (hH : H.IsCompleteUnloopedBipartiteWith A B)
    (f : Hom G H) {v₀ : V} (h0 : (v₀ ∈ X ∧ f v₀ ∈ A) ∨ (v₀ ∈ Y ∧ f v₀ ∈ B)) :
    ∀ u : V, (u ∈ X → f u ∈ A) ∧ (u ∈ Y → f u ∈ B) := by
  intro u
  have hreach := (G.reachable_iff_reflTransGen).1 (hG.preconnected v₀ u)
  induction hreach with
  | refl =>
    rcases h0 with ⟨hX, hA⟩ | ⟨hY, hB⟩
    · exact ⟨fun _ => hA, fun hY => False.elim (Set.disjoint_left.mp hG_bip.disjoint hX hY)⟩
    · exact ⟨fun hX => False.elim (Set.disjoint_left.mp hG_bip.disjoint hX hY), fun _ => hB⟩
  | tail _ hab ih =>
    rename_i b c _
    rcases hG_bip.mem_of_adj hab with ⟨hbX, hcY⟩ | ⟨hbY, hcX⟩
    · have hfb : f b ∈ A := ih.1 hbX
      have hfc : f c ∈ B := by
        rcases (hH.adj_iff _ _).1 (f.map_adj hab) with ⟨_, hB⟩ | ⟨hB, _⟩
        · exact hB
        · exact False.elim (Set.disjoint_left.mp hH.disjoint hfb hB)
      exact ⟨fun hcX => False.elim (Set.disjoint_left.mp hG_bip.disjoint hcX hcY), fun _ => hfc⟩
    · have hfb : f b ∈ B := ih.2 hbY
      have hfc : f c ∈ A := by
        rcases (hH.adj_iff _ _).1 (f.map_adj hab) with ⟨hA, _⟩ | ⟨_, hA⟩
        · exact False.elim (Set.disjoint_left.mp hH.disjoint hA hfb)
        · exact hA
      exact ⟨fun _ => hfc, fun hcY => False.elim (Set.disjoint_left.mp hG_bip.disjoint hcX hcY)⟩

private theorem listHom_bipartite_orient_neg {G : LoopedGraph V} (hG : G.Connected)
    {X Y : Set V} (hG_bip : G.IsBipartiteWith X Y)
    {H : LoopedGraph W} {A B : Set W} (hH : H.IsCompleteUnloopedBipartiteWith A B)
    (f : Hom G H) {v₀ : V} (h0 : ¬((v₀ ∈ X ∧ f v₀ ∈ A) ∨ (v₀ ∈ Y ∧ f v₀ ∈ B))) :
    ∀ u : V, (u ∈ X → f u ∈ B) ∧ (u ∈ Y → f u ∈ A) := by
  have hH' : H.IsCompleteUnloopedBipartiteWith B A :=
    { disjoint := hH.disjoint.symm
      union_eq := by rw [Set.union_comm, hH.union_eq]
      adj_iff := fun x y => by rw [hH.adj_iff, or_comm] }
  have h0' : (v₀ ∈ X ∧ f v₀ ∈ B) ∨ (v₀ ∈ Y ∧ f v₀ ∈ A) := by
    have hv : v₀ ∈ X ∨ v₀ ∈ Y := by
      have : v₀ ∈ X ∪ Y := by rw [hG_bip.union_eq]; trivial
      exact this
    have hf : f v₀ ∈ A ∨ f v₀ ∈ B := by
      have : f v₀ ∈ A ∪ B := by rw [hH.union_eq]; trivial
      exact this
    rcases hv with hX | hY <;> rcases hf with hA | hB
    · exact False.elim (h0 (Or.inl ⟨hX, hA⟩))
    · exact Or.inl ⟨hX, hB⟩
    · exact Or.inr ⟨hY, hA⟩
    · exact False.elim (h0 (Or.inr ⟨hY, hB⟩))
  exact listHom_bipartite_orient hG hG_bip hH' f h0'

/-- Equivalence decomposing `#LHom` from a connected bipartite graph into a complete unlooped
bipartite graph into its two bipartition orientations. -/
noncomputable def listHomEquivBipartiteOrientations
    {G : LoopedGraph V} (hG : G.Connected) {X Y : Set V} (hG_bip : G.IsBipartiteWith X Y)
    {H : LoopedGraph W} {A B : Set W} (hH : H.IsCompleteUnloopedBipartiteWith A B)
    (L : V → Set W) :
    ListHom G H L ≃
      ((∀ u : X, ↑(L u.1 ∩ A)) × (∀ v : Y, ↑(L v.1 ∩ B))) ⊕
      ((∀ u : X, ↑(L u.1 ∩ B)) × (∀ v : Y, ↑(L v.1 ∩ A))) := by
  classical
  let v₀ : V := hG.nonempty.some
  let isFwd (f : ListHom G H L) : Prop := (v₀ ∈ X ∧ f v₀ ∈ A) ∨ (v₀ ∈ Y ∧ f v₀ ∈ B)
  have memY_of_not_memX (u : V) (hu : u ∉ X) : u ∈ Y := by
    have : u ∈ X ∪ Y := by rw [hG_bip.union_eq]; trivial
    exact this.resolve_left hu
  refine
    { toFun := fun f =>
        if hf : isFwd f then
          Sum.inl
            (fun u => ⟨f u.1, f.mem_list u.1,
                (listHom_bipartite_orient hG hG_bip hH f.toHom hf u.1).1 u.2⟩,
             fun v => ⟨f v.1, f.mem_list v.1,
                (listHom_bipartite_orient hG hG_bip hH f.toHom hf v.1).2 v.2⟩)
        else
          Sum.inr
            (fun u => ⟨f u.1, f.mem_list u.1,
                (listHom_bipartite_orient_neg hG hG_bip hH f.toHom hf u.1).1 u.2⟩,
             fun v => ⟨f v.1, f.mem_list v.1,
                (listHom_bipartite_orient_neg hG hG_bip hH f.toHom hf v.1).2 v.2⟩)
      invFun := fun
        | Sum.inl (fX, fY) =>
          ⟨⟨fun u => if hu : u ∈ X then (fX ⟨u, hu⟩).1 else (fY ⟨u, memY_of_not_memX u hu⟩).1,
            by
              intro u v huv
              rcases hG_bip.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
              · have hvX : v ∉ X := Set.disjoint_right.mp hG_bip.disjoint hvY
                simp only [dite_eq_left huX, dite_eq_right hvX]
                exact (hH.adj_iff _ _).2 (Or.inl ⟨(fX ⟨u, huX⟩).2.2, (fY ⟨v, hvY⟩).2.2⟩)
              · have huX : u ∉ X := Set.disjoint_right.mp hG_bip.disjoint huY
                simp only [dite_eq_right huX, dite_eq_left hvX]
                exact (hH.adj_iff _ _).2 (Or.inr ⟨(fY ⟨u, huY⟩).2.2, (fX ⟨v, hvX⟩).2.2⟩)⟩,
            fun u => by
              by_cases hu : u ∈ X
              · simp only [dite_eq_left hu]; exact (fX ⟨u, hu⟩).2.1
              · simp only [dite_eq_right hu]; exact (fY ⟨u, memY_of_not_memX u hu⟩).2.1⟩
        | Sum.inr (fX, fY) =>
          ⟨⟨fun u => if hu : u ∈ X then (fX ⟨u, hu⟩).1 else (fY ⟨u, memY_of_not_memX u hu⟩).1,
            by
              intro u v huv
              rcases hG_bip.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
              · have hvX : v ∉ X := Set.disjoint_right.mp hG_bip.disjoint hvY
                simp only [dite_eq_left huX, dite_eq_right hvX]
                exact (hH.adj_iff _ _).2 (Or.inr ⟨(fX ⟨u, huX⟩).2.2, (fY ⟨v, hvY⟩).2.2⟩)
              · have huX : u ∉ X := Set.disjoint_right.mp hG_bip.disjoint huY
                simp only [dite_eq_right huX, dite_eq_left hvX]
                exact (hH.adj_iff _ _).2 (Or.inl ⟨(fY ⟨u, huY⟩).2.2, (fX ⟨v, hvX⟩).2.2⟩)⟩,
            fun u => by
              by_cases hu : u ∈ X
              · simp only [dite_eq_left hu]; exact (fX ⟨u, hu⟩).2.1
              · simp only [dite_eq_right hu]; exact (fY ⟨u, memY_of_not_memX u hu⟩).2.1⟩
      left_inv := fun f => by
        ext u
        dsimp only
        by_cases hf : isFwd f
        · simp only [dite_eq_left hf]
          by_cases hu : u ∈ X
          · simp only [dite_eq_left hu]; rfl
          · simp only [dite_eq_right hu]; rfl
        · simp only [dite_eq_right hf]
          by_cases hu : u ∈ X
          · simp only [dite_eq_left hu]; rfl
          · simp only [dite_eq_right hu]; rfl
      right_inv := fun
        | Sum.inl (fX, fY) => by
          dsimp only
          rw [dite_eq_left]
          · congr 1
            apply Prod.ext
            · funext ⟨u, hu⟩
              apply Subtype.ext
              dsimp only
              change (if hu' : u ∈ X then (fX ⟨u, hu'⟩).1 else _) = (fX ⟨u, hu⟩).1
              rw [dite_eq_left hu]
            · funext ⟨v, hv⟩
              apply Subtype.ext
              have hvX : v ∉ X := Set.disjoint_right.mp hG_bip.disjoint hv
              dsimp only
              change (if hu' : v ∈ X then _ else (fY ⟨v, memY_of_not_memX v hu'⟩).1) =
                (fY ⟨v, hv⟩).1
              rw [dite_eq_right hvX]
          · by_cases hv : v₀ ∈ X
            · left
              refine ⟨hv, ?_⟩
              change (if hu' : v₀ ∈ X then (fX ⟨v₀, hu'⟩).1 else _) ∈ A
              rw [dite_eq_left hv]
              exact (fX ⟨v₀, hv⟩).2.2
            · right
              refine ⟨memY_of_not_memX v₀ hv, ?_⟩
              change (if hu' : v₀ ∈ X then _ else (fY ⟨v₀, memY_of_not_memX v₀ hu'⟩).1) ∈ B
              rw [dite_eq_right hv]
              exact (fY ⟨v₀, memY_of_not_memX v₀ hv⟩).2.2
        | Sum.inr (fX, fY) => by
          dsimp only
          rw [dite_eq_right]
          · congr 1
            apply Prod.ext
            · funext ⟨u, hu⟩
              apply Subtype.ext
              dsimp only
              change (if hu' : u ∈ X then (fX ⟨u, hu'⟩).1 else _) = (fX ⟨u, hu⟩).1
              rw [dite_eq_left hu]
            · funext ⟨v, hv⟩
              apply Subtype.ext
              have hvX : v ∉ X := Set.disjoint_right.mp hG_bip.disjoint hv
              dsimp only
              change (if hu' : v ∈ X then _ else (fY ⟨v, memY_of_not_memX v hu'⟩).1) =
                (fY ⟨v, hv⟩).1
              rw [dite_eq_right hvX]
          · by_cases hv : v₀ ∈ X
            · rintro (⟨_, hA⟩ | ⟨hvY, _⟩)
              · change (if hu' : v₀ ∈ X then (fX ⟨v₀, hu'⟩).1 else _) ∈ A at hA
                rw [dite_eq_left hv] at hA
                exact Set.disjoint_left.mp hH.disjoint hA (fX ⟨v₀, hv⟩).2.2
              · exact Set.disjoint_left.mp hG_bip.disjoint hv hvY
            · rintro (⟨hvX, _⟩ | ⟨_, hB⟩)
              · exact hv hvX
              · change (if hu' : v₀ ∈ X then _ else (fY ⟨v₀, memY_of_not_memX v₀ hu'⟩).1) ∈ B at hB
                rw [dite_eq_right hv] at hB
                exact Set.disjoint_left.mp hH.disjoint (fY ⟨v₀, memY_of_not_memX v₀ hv⟩).2.2 hB }

/-- **Closed form for `#LHom` from a connected bipartite graph into a complete unlooped bipartite
graph.** Works uniformly even for isolated vertices (`X = ∅` or `Y = ∅`) or `K_{1, 0}`. -/
theorem listHomCount_of_isCompleteUnloopedBipartiteWith [Finite V] [Finite W]
    {G : LoopedGraph V} (hG : G.Connected) {X Y : Set V} (hG_bip : G.IsBipartiteWith X Y)
    [Fintype X] [Fintype Y]
    {H : LoopedGraph W} {A B : Set W} (hH : H.IsCompleteUnloopedBipartiteWith A B)
    (L : V → Set W) :
    listHomCount G H L =
      (∏ u : X, Nat.card ↑(L u.1 ∩ A)) * (∏ v : Y, Nat.card ↑(L v.1 ∩ B)) +
        (∏ u : X, Nat.card ↑(L u.1 ∩ B)) * (∏ v : Y, Nat.card ↑(L v.1 ∩ A)) := by
  rw [listHomCount, Nat.card_congr (listHomEquivBipartiteOrientations hG hG_bip hH L),
    Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi,
    Nat.card_pi]

/-- **Closed form for `#Hom` from a connected bipartite graph into a complete unlooped bipartite
graph**: `#Hom(G, K_{a, b}) = a ^ |X| * b ^ |Y| + b ^ |X| * a ^ |Y|`. -/
theorem homCount_of_isCompleteUnloopedBipartiteWith [Finite V] [Finite W]
    {G : LoopedGraph V} (hG : G.Connected) {X Y : Set V} (hG_bip : G.IsBipartiteWith X Y)
    {H : LoopedGraph W} {A B : Set W} (hH : H.IsCompleteUnloopedBipartiteWith A B) :
    homCount G H =
      Nat.card A ^ Nat.card X * Nat.card B ^ Nat.card Y +
        Nat.card B ^ Nat.card X * Nat.card A ^ Nat.card Y := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  rw [← listHomCount_univ, listHomCount_of_isCompleteUnloopedBipartiteWith hG hG_bip hH]
  simp only [Set.univ_inter, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- Component-size summary of a tractable target graph: lists the sizes of its complete reflexive
components and the bipartition sizes `(a, b)` of its complete unlooped bipartite components. -/
structure TractableProfile where
  /-- Vertex counts of complete reflexive components. -/
  reflexiveSizes : List ℕ
  /-- Bipartition part sizes `(a, b)` of complete unlooped bipartite components. -/
  bipartiteSizes : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Closed-form contribution of a tractable target profile `(R, B)` to a connected source
component of size `c`, bipartition sizes `(x, y)`, and bipartiteness flag `isBip`. -/
@[expose] def TractableProfile.componentSum (P : TractableProfile)
    (compSize evenSize oddSize : ℕ) (isBip : Bool) : ℕ :=
  (P.reflexiveSizes.map fun r => r ^ compSize).sum +
    if isBip then
      (P.bipartiteSizes.map fun ab =>
        ab.1 ^ evenSize * ab.2 ^ oddSize + ab.2 ^ evenSize * ab.1 ^ oddSize).sum
    else 0

/-- A `TractableProfile` matches a target graph `H` when `P.componentSum` gives the exact
homomorphism count from every connected finite graph `G` into `H`. -/
def HasTractableProfile (H : LoopedGraph W) (P : TractableProfile) : Prop :=
  ∀ {V : Type} [Finite V] (G : LoopedGraph V), G.Connected →
    (∀ {X Y : Set V}, G.IsBipartiteWith X Y →
      homCount G H = P.componentSum (Nat.card V) (Nat.card X) (Nat.card Y) true) ∧
    (¬G.IsBipartite → homCount G H = P.componentSum (Nat.card V) 0 0 false)

/-- **Every finite tractable target graph admits an explicit `TractableProfile`** yielding a
closed-form polynomial-time evaluation of `#Hom(G, H)` on every connected component. -/
theorem exists_hasTractableProfile [Finite W] {H : LoopedGraph W} (hH : H.IsTractableTarget) :
    ∃ P : TractableProfile, H.HasTractableProfile P := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let comps : List H.ConnectedComponent := Finset.univ.toList
  let reflComps := comps.filter fun D => decide (H.induce D.supp).IsCompleteReflexive
  let bipComps := comps.filter fun D => decide ¬(H.induce D.supp).IsCompleteReflexive
  have hbip_spec : ∀ D ∈ bipComps, (H.induce D.supp).IsCompleteUnloopedBipartite := by
    intro D hD
    have hnot : ¬(H.induce D.supp).IsCompleteReflexive := by
      simpa only [bipComps, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hD).2
    exact (hH D).resolve_left hnot
  let R : List ℕ := reflComps.map fun D => Nat.card D.supp
  let B : List (ℕ × ℕ) := bipComps.attach.map fun ⟨D, hD⟩ =>
    let h := hbip_spec D hD
    (Nat.card h.choose, Nat.card h.choose_spec.choose)
  refine ⟨⟨R, B⟩, fun {V} _ G hG => ?_⟩
  have hsum_split :
      homCount G H =
        (reflComps.map fun D => homCount G (H.induce D.supp)).sum +
        (bipComps.map fun D => homCount G (H.induce D.supp)).sum := by
    rw [homCount_eq_sum_components hG H]
    have hlist : ∑ D : H.ConnectedComponent, homCount G (H.induce D.supp) =
        (comps.map fun D => homCount G (H.induce D.supp)).sum := by
      have htoF : comps.toFinset = Finset.univ := by
        ext D
        simp [comps]
      rw [← htoF, List.sum_toFinset _ (Finset.nodup_toList _)]
    rw [hlist]
    have hpart : ∀ l : List H.ConnectedComponent,
        (l.map fun D => homCount G (H.induce D.supp)).sum =
          ((l.filter fun D => decide (H.induce D.supp).IsCompleteReflexive).map
            fun D => homCount G (H.induce D.supp)).sum +
          ((l.filter fun D => decide ¬(H.induce D.supp).IsCompleteReflexive).map
            fun D => homCount G (H.induce D.supp)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons D ds ih =>
        by_cases hR : (H.induce D.supp).IsCompleteReflexive
        · simp only [List.filter_cons, hR, decide_true, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          omega
        · simp only [List.filter_cons, hR, decide_false, not_false_eq_true, decide_true,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          omega
    exact hpart comps
  have hrefl_sum :
      (reflComps.map fun D => homCount G (H.induce D.supp)).sum =
        (R.map fun r => r ^ Nat.card V).sum := by
    simp only [R, List.map_map]
    congr 1
    refine List.map_congr_left fun D hD => ?_
    have hR : (H.induce D.supp).IsCompleteReflexive := by
      simpa only [reflComps, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hD).2
    exact homCount_of_isCompleteReflexive G hR
  constructor
  · intro X Y hXY
    rw [hsum_split, hrefl_sum]
    simp only [TractableProfile.componentSum, ↓reduceIte]
    congr 1
    simp only [B, List.map_map]
    have hattach :
        (bipComps.map fun D => homCount G (H.induce D.supp)) =
          bipComps.attach.map fun x => homCount G (H.induce x.1.supp) := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map fun D : H.ConnectedComponent => homCount G (H.induce D.supp))
          (List.attach_map_val (l := bipComps)).symm
    rw [hattach]
    congr 1
    refine List.map_congr_left fun ⟨D, hD⟩ _ => ?_
    exact homCount_of_isCompleteUnloopedBipartiteWith hG hXY
      (hbip_spec D hD).choose_spec.choose_spec
  · intro hnbip
    rw [hsum_split, hrefl_sum, TractableProfile.componentSum]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hzero : (bipComps.map fun D => homCount G (H.induce D.supp)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro n hn
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hn
      exact homCount_eq_zero_of_not_isBipartite hnbip (hbip_spec D hD).isBipartite
    omega

/-! ### Five-way structural dichotomy and hardness-gadget characterizations -/

/-- A `2 × 2` implication (`#BIS`) gadget in `H`: vertices `u₀, u₁, w₀, w₁` whose adjacency
submatrix is `[[1, 1], [1, 0]]`. -/
structure BisGadget (H : LoopedGraph W) where
  /-- First left vertex. -/
  u₀ : W
  /-- Second left vertex. -/
  u₁ : W
  /-- First right vertex. -/
  w₀ : W
  /-- Second right vertex. -/
  w₁ : W
  /-- Edge `(u₀, w₀)`. -/
  adj_00 : H.Adj u₀ w₀
  /-- Edge `(u₀, w₁)`. -/
  adj_01 : H.Adj u₀ w₁
  /-- Edge `(u₁, w₀)`. -/
  adj_10 : H.Adj u₁ w₀
  /-- Missing edge `(u₁, w₁)`. -/
  not_adj_11 : ¬H.Adj u₁ w₁

theorem BisGadget.u_ne {H : LoopedGraph W} (g : BisGadget H) : g.u₀ ≠ g.u₁ := by
  intro h
  exact g.not_adj_11 (h ▸ g.adj_01)

theorem BisGadget.w_ne {H : LoopedGraph W} (g : BisGadget H) : g.w₀ ≠ g.w₁ := by
  intro h
  exact g.not_adj_11 (h ▸ g.adj_10)

/-- Difunctional (rectangular) adjacency: `H` has no `2 × 2` submatrix `[[1, 1], [1, 0]]`. -/
@[expose] def IsRectangular (H : LoopedGraph W) : Prop :=
  ∀ ⦃u₀ u₁ w₀ w₁ : W⦄, H.Adj u₀ w₀ → H.Adj u₀ w₁ → H.Adj u₁ w₀ → H.Adj u₁ w₁

theorem isRectangular_iff_isEmpty_bisGadget (H : LoopedGraph W) :
    H.IsRectangular ↔ IsEmpty (BisGadget H) := by
  constructor
  · intro h
    exact ⟨fun g => g.not_adj_11 (h g.adj_00 g.adj_01 g.adj_10)⟩
  · intro h u₀ u₁ w₀ w₁ h00 h01 h10
    by_contra h11
    exact h.false ⟨u₀, u₁, w₀, w₁, h00, h01, h10, h11⟩

theorem not_isRectangular_iff_nonempty_bisGadget (H : LoopedGraph W) :
    ¬H.IsRectangular ↔ Nonempty (BisGadget H) := by
  rw [isRectangular_iff_isEmpty_bisGadget, not_isEmpty_iff]

/-- Any two vertices sharing a common neighbor have identical neighborhoods. -/
@[expose] def CommonNeighborSameNeighborhood (H : LoopedGraph W) : Prop :=
  ∀ ⦃x y : W⦄, (∃ z : W, H.Adj x z ∧ H.Adj y z) → H.neighborSet x = H.neighborSet y

/-- Equivalence between rectangular adjacency and uniform neighborhoods on 2-step neighbors. -/
theorem isRectangular_iff_commonNeighborSameNeighborhood (H : LoopedGraph W) :
    H.IsRectangular ↔ H.CommonNeighborSameNeighborhood := by
  constructor
  · intro h x y ⟨z, hxz, hyz⟩
    ext w
    simp only [mem_neighborSet]
    exact ⟨fun hxw => h hxz hxw hyz, fun hyw => h hyz hyw hxz⟩
  · intro h u₀ u₁ w₀ w₁ h00 h01 h10
    have hset : H.neighborSet u₀ = H.neighborSet u₁ := h ⟨w₀, h00, h10⟩
    have : w₁ ∈ H.neighborSet u₁ := hset ▸ h01
    exact this

/-- Induced hard-core obstruction `H_IS`: two distinct adjacent vertices, one looped and one
unlooped. -/
@[expose] def HasInducedHardCore (H : LoopedGraph W) : Prop :=
  ∃ a b : W, a ≠ b ∧ H.Adj a a ∧ H.Adj a b ∧ ¬H.Adj b b

/-- Induced reflexive 3-vertex path `P_3°`: three distinct looped vertices `a—b—c` with
`¬Adj a c`. -/
@[expose] def HasInducedReflexivePath3 (H : LoopedGraph W) : Prop :=
  ∃ a b c : W, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    H.Adj a a ∧ H.Adj b b ∧ H.Adj c c ∧ H.Adj a b ∧ H.Adj b c ∧ ¬H.Adj a c

/-- Induced unlooped triangle `K_3`: three distinct unlooped mutually adjacent vertices. -/
@[expose] def HasInducedTriangle (H : LoopedGraph W) : Prop :=
  ∃ a b c : W, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ¬H.Adj a a ∧ ¬H.Adj b b ∧ ¬H.Adj c c ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj a c

/-- Induced unlooped 4-vertex path `P_4`: four distinct unlooped vertices `v₀—v₁—v₂—v₃` with no
chords. -/
@[expose] def HasInducedPath4 (H : LoopedGraph W) : Prop :=
  ∃ v₀ v₁ v₂ v₃ : W,
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    ¬H.Adj v₀ v₀ ∧ ¬H.Adj v₁ v₁ ∧ ¬H.Adj v₂ v₂ ∧ ¬H.Adj v₃ v₃ ∧
    H.Adj v₀ v₁ ∧ H.Adj v₁ v₂ ∧ H.Adj v₂ v₃ ∧
    ¬H.Adj v₀ v₂ ∧ ¬H.Adj v₁ v₃ ∧ ¬H.Adj v₀ v₃

/-- `H` contains one of the four minimal hard induced obstructions `{H_IS, P_3°, K_3, P_4}`. -/
@[expose] def HasHardObstruction (H : LoopedGraph W) : Prop :=
  H.HasInducedHardCore ∨ H.HasInducedReflexivePath3 ∨ H.HasInducedTriangle ∨ H.HasInducedPath4

/-- The 2-walk matrix `A_H ^ 2` (common-neighbor counts) has a strictly non-degenerate
positive-off-diagonal `2 × 2` principal block: `B(x, y) > 0` and `B(x, y)^2 < B(x, x) B(y, y)`. -/
@[expose] def HasNonDegenerateTwoWalkBlock (H : LoopedGraph W) : Prop :=
  ∃ x y : W, 0 < H.commonNeighborCount x y ∧
    H.commonNeighborCount x y ^ 2 < H.commonNeighborCount x x * H.commonNeighborCount y y

/-- Every tractable target graph has rectangular adjacency. -/
theorem isRectangular_of_isTractableTarget {H : LoopedGraph W} (hH : H.IsTractableTarget) :
    H.IsRectangular := by
  intro u₀ u₁ w₀ w₁ h00 h01 h10
  let D : H.ConnectedComponent := H.connectedComponentMk u₀
  have hu₀ : u₀ ∈ D.supp := rfl
  have hw₀ : w₀ ∈ D.supp := (H.connectedComponentMk_eq_of_adj h00).symm
  have hw₁ : w₁ ∈ D.supp := (H.connectedComponentMk_eq_of_adj h01).symm
  have hu₁ : u₁ ∈ D.supp := by
    have h1 : H.connectedComponentMk u₁ = H.connectedComponentMk w₀ :=
      H.connectedComponentMk_eq_of_adj h10
    exact h1.trans hw₀
  rcases hH D with hrefl | ⟨A, B, hbip⟩
  · exact hrefl ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩
  · have h00' : (H.induce D.supp).Adj ⟨u₀, hu₀⟩ ⟨w₀, hw₀⟩ := h00
    have h01' : (H.induce D.supp).Adj ⟨u₀, hu₀⟩ ⟨w₁, hw₁⟩ := h01
    have h10' : (H.induce D.supp).Adj ⟨u₁, hu₁⟩ ⟨w₀, hw₀⟩ := h10
    have h11' : (H.induce D.supp).Adj ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩ := by
      rcases (hbip.adj_iff _ _).1 h00' with ⟨hu₀A, hw₀B⟩ | ⟨hu₀B, hw₀A⟩
      · have hw₁B : ⟨w₁, hw₁⟩ ∈ B := by
          rcases (hbip.adj_iff _ _).1 h01' with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact False.elim (Set.disjoint_left.mp hbip.disjoint hu₀A h)
        have hu₁A : ⟨u₁, hu₁⟩ ∈ A := by
          rcases (hbip.adj_iff _ _).1 h10' with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · exact False.elim (Set.disjoint_left.mp hbip.disjoint h hw₀B)
        exact (hbip.adj_iff _ _).2 (Or.inl ⟨hu₁A, hw₁B⟩)
      · have hw₁A : ⟨w₁, hw₁⟩ ∈ A := by
          rcases (hbip.adj_iff _ _).1 h01' with ⟨h, _⟩ | ⟨_, h⟩
          · exact False.elim (Set.disjoint_left.mp hbip.disjoint h hu₀B)
          · exact h
        have hu₁B : ⟨u₁, hu₁⟩ ∈ B := by
          rcases (hbip.adj_iff _ _).1 h10' with ⟨_, h⟩ | ⟨h, _⟩
          · exact False.elim (Set.disjoint_left.mp hbip.disjoint hw₀A h)
          · exact h
        exact (hbip.adj_iff _ _).2 (Or.inr ⟨hu₁B, hw₁A⟩)
    exact h11'

/-- Every rectangular target graph is tractable (every connected component is complete reflexive
or complete unlooped bipartite). -/
theorem isTractableTarget_of_isRectangular {H : LoopedGraph W} (hR : H.IsRectangular) :
    H.IsTractableTarget := by
  intro D
  let H' : LoopedGraph D.supp := H.induce D.supp
  have hconn : H'.Connected := H.connected_induce_component D
  have hR' : H'.IsRectangular := fun _ _ _ _ h1 h2 h3 => hR h1 h2 h3
  by_cases hedge : ∃ x y : D.supp, H'.Adj x y
  · obtain ⟨x, y, hxy⟩ := hedge
    let A : Set D.supp := {z | H'.Adj y z}
    let B : Set D.supp := {z | H'.Adj x z}
    have hAB_adj : ∀ ⦃a b : D.supp⦄, a ∈ A → b ∈ B → H'.Adj a b := fun a b ha hb =>
      hR' hxy hb (H'.symm ha)
    have hA_step : ∀ ⦃a z : D.supp⦄, a ∈ A → H'.Adj a z → z ∈ B := fun a z ha haz =>
      hR' (H'.symm ha) haz hxy
    have hB_step : ∀ ⦃b z : D.supp⦄, b ∈ B → H'.Adj b z → z ∈ A := fun b z hb hbz =>
      hR' (H'.symm hb) hbz (H'.symm hxy)
    have hunion : A ∪ B = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hreach := (H'.reachable_iff_reflTransGen).1 (hconn.preconnected x z)
      induction hreach with
      | refl => exact Or.inl (H'.symm hxy)
      | tail _ hab ih =>
        rcases ih with hA | hB
        · exact Or.inr (hA_step hA hab)
        · exact Or.inl (hB_step hB hab)
    by_cases hinter : ∃ z : D.supp, z ∈ A ∧ z ∈ B
    · obtain ⟨z, hzA, hzB⟩ := hinter
      left
      have hA_sub_B : A ⊆ B := fun a ha => hA_step hzA (H'.symm (hAB_adj ha hzB))
      have hB_sub_A : B ⊆ A := fun b hb => hB_step hzB (hAB_adj hzA hb)
      have hallA : ∀ u : D.supp, u ∈ A := fun u => by
        have : u ∈ A ∪ B := by rw [hunion]; trivial
        exact this.elim id (fun h => hB_sub_A h)
      have hallB : ∀ u : D.supp, u ∈ B := fun u => hA_sub_B (hallA u)
      intro u v
      exact hAB_adj (hallA u) (hallB v)
    · right
      have hdisj : Disjoint A B := Set.disjoint_left.2 fun z hzA hzB => hinter ⟨z, hzA, hzB⟩
      refine ⟨A, B, hdisj, hunion, fun u v => ⟨?_, ?_⟩⟩
      · intro huv
        have hu : u ∈ A ∪ B := by rw [hunion]; trivial
        rcases hu with huA | huB
        · exact Or.inl ⟨huA, hA_step huA huv⟩
        · exact Or.inr ⟨huB, hB_step huB huv⟩
      · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
        · exact hAB_adj huA hvB
        · exact H'.symm (hAB_adj hvA huB)
  · push Not at hedge
    right
    refine ⟨Set.univ, ∅, Set.disjoint_empty _, Set.union_empty _, fun u v => ?_⟩
    exact iff_of_false (hedge u v) (by simp)

/-- **Equivalence between tractable component structure and rectangular adjacency.** -/
theorem isTractableTarget_iff_isRectangular (H : LoopedGraph W) :
    H.IsTractableTarget ↔ H.IsRectangular :=
  ⟨isRectangular_of_isTractableTarget, isTractableTarget_of_isRectangular⟩

/-- Every one of the four minimal hard induced obstructions supplies an explicit `BisGadget`. -/
theorem nonempty_bisGadget_of_hasHardObstruction {H : LoopedGraph W}
    (h : H.HasHardObstruction) : Nonempty (BisGadget H) := by
  rcases h with
    ⟨a, b, _, haa, hab, hbb⟩ |
    ⟨a, b, c, _, _, _, _, hbb, _, hab, hbc, hac⟩ |
    ⟨a, b, c, _, _, _, _, hbb, _, hab, hbc, hac⟩ |
    ⟨v₀, v₁, v₂, v₃, _, _, _, _, _, _, _, _, _, _, h01, h12, h23, _, _, h03⟩
  · exact ⟨⟨a, b, a, b, haa, hab, H.symm hab, hbb⟩⟩
  · exact ⟨⟨b, a, b, c, hbb, hbc, hab, hac⟩⟩
  · exact ⟨⟨a, b, c, b, hac, hab, hbc, hbb⟩⟩
  · exact ⟨⟨v₂, v₀, v₁, v₃, H.symm h12, h23, h01, h03⟩⟩

private theorem walk_exists_loop_boundary {H : LoopedGraph W} {u v : W}
    (p : H.toSimpleGraph.Walk u v) (hu : H.Adj u u) (hv : ¬H.Adj v v) :
    H.HasInducedHardCore := by
  induction p with
  | nil => exact False.elim (hv hu)
  | cons hadj q ih =>
    rename_i a b c
    by_cases hb : H.Adj b b
    · exact ih hb hv
    · exact ⟨a, b, hadj.1, hu, hadj.2, hb⟩

private theorem hasInducedReflexivePath3_of_reflexive_not_complete {H : LoopedGraph W}
    (hconn : H.Connected) (hrefl : H.IsReflexive) {u v : W} (huv : ¬H.Adj u v) :
    H.HasInducedReflexivePath3 := by
  classical
  have hex : ∃ k : ℕ, ∃ p : H.toSimpleGraph.Walk u v, p.length = k := by
    obtain ⟨p⟩ := hconn.preconnected u v
    exact ⟨p.length, p, rfl⟩
  let m := Nat.find hex
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin : ∀ q : H.toSimpleGraph.Walk u v, m ≤ q.length := fun q =>
    Nat.find_min' hex ⟨q, rfl⟩
  cases p with
  | nil => exact False.elim (huv (hrefl u))
  | cons h₁ q =>
    rename_i b
    cases q with
    | nil => exact False.elim (huv h₁.2)
    | cons h₂ r =>
      rename_i c
      have huc : ¬H.Adj u c := by
        intro h
        by_cases heq : u = c
        · have hle := hmin (r.copy heq.symm rfl)
          simp only [m, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons] at hle hp
          omega
        · have hadj : H.toSimpleGraph.Adj u c := ⟨heq, h⟩
          have hle := hmin (.cons hadj r)
          simp only [m, SimpleGraph.Walk.length_cons] at hle hp
          omega
      have hne_uc : u ≠ c := by
        rintro rfl
        exact huc (hrefl u)
      exact ⟨u, b, c, h₁.1, h₂.1, hne_uc, hrefl u, hrefl b, hrefl c, h₁.2, h₂.2, huc⟩

private def walk_subwalk_copy {G : SimpleGraph W} {u v : W} (p : G.Walk u v)
    {i j : ℕ} (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j - i)).copy rfl
    (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij])

private theorem walk_subwalk_copy_length {G : SimpleGraph W} {u v : W} (p : G.Walk u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    (walk_subwalk_copy p hij).length = j - i := by
  simp only [walk_subwalk_copy, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length]
  omega

private theorem hasInducedTriangle_or_path4_of_unlooped_not_bipartite {H : LoopedGraph W}
    (hconn : H.Connected) (hunl : H.IsUnlooped) (hnbip : ¬H.toSimpleGraph.IsBipartite) :
    H.HasInducedTriangle ∨ H.HasInducedPath4 := by
  classical
  let G := H.toSimpleGraph
  let v₀ : W := hconn.nonempty.some
  have hodd_closed : ∃ k : ℕ, Odd k ∧ ∃ u : W, ∃ w : G.Walk u u, w.length = k := by
    by_contra hno
    push Not at hno
    have hsame_par : ∀ (v : W) (p q : G.Walk v₀ v), Even p.length ↔ Even q.length := by
      intro v p q
      have hev : ¬Odd (p.append q.reverse).length := fun hodd =>
        hno (p.append q.reverse).length hodd v₀ (p.append q.reverse) rfl
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        Nat.not_odd_iff_even, Nat.even_add] at hev
      exact hev
    let col : W → Fin 2 := fun v =>
      if ∃ p : G.Walk v₀ v, Odd p.length then 1 else 0
    have hvalid : ∀ {a b : W}, G.Adj a b → col a ≠ col b := by
      intro a b hab
      obtain ⟨pa⟩ := hconn.preconnected v₀ a
      let pb : G.Walk v₀ b := pa.append (.cons hab .nil)
      have hlen : pb.length = pa.length + 1 := by
        simp [pb]
      by_cases ha : ∃ p : G.Walk v₀ a, Odd p.length
      · have hpa_odd : Odd pa.length := by
          obtain ⟨p, hp⟩ := ha
          rw [← Nat.not_even_iff_odd] at hp ⊢
          rwa [hsame_par a pa p]
        have hb : ¬∃ q : G.Walk v₀ b, Odd q.length := by
          rintro ⟨q, hq⟩
          have hpb_ev : Even pb.length := by
            rw [hlen]
            exact hpa_odd.add_one
          have hq_ev : Even q.length := (hsame_par b pb q).1 hpb_ev
          exact (Nat.not_even_iff_odd.2 hq) hq_ev
        simp [col, ha, hb]
      · have hpa_ev : Even pa.length := by
          rw [← Nat.not_odd_iff_even]
          exact fun h => ha ⟨pa, h⟩
        have hb : ∃ q : G.Walk v₀ b, Odd q.length := ⟨pb, by rw [hlen]; exact hpa_ev.add_one⟩
        simp [col, ha, hb]
    exact hnbip ⟨SimpleGraph.Coloring.mk col hvalid⟩
  let m := Nat.find hodd_closed
  have hm_spec := Nat.find_spec hodd_closed
  obtain ⟨hm_odd, u, w, hw⟩ := hm_spec
  have hm_min : ∀ {k : ℕ}, Odd k → (∃ x : W, ∃ q : G.Walk x x, q.length = k) → m ≤ k :=
    fun hodd hq => Nat.find_min' hodd_closed ⟨hodd, hq⟩
  have hm_ge3 : 3 ≤ m := by
    obtain ⟨t, ht⟩ := hm_odd
    cases t with
    | zero =>
      have hw1 : w.length = 1 := by omega
      cases w with
      | nil => simp at hw1
      | cons hadj r =>
        cases r with
        | nil => exact False.elim (hadj.1 rfl)
        | cons _ _ => simp at hw1
    | succ t => omega
  have hget_ne : ∀ {i j : ℕ}, i < j → j < m → w.getVert i ≠ w.getVert j := by
    intro i j hij hjm heq
    let w₁ : G.Walk (w.getVert i) (w.getVert i) :=
      (walk_subwalk_copy w hij.le).copy rfl heq.symm
    let w₂ : G.Walk u u := (w.take i).append ((w.drop j).copy heq.symm rfl)
    have hlen₁ : w₁.length = j - i := by
      simp only [w₁, SimpleGraph.Walk.length_copy]
      exact walk_subwalk_copy_length w hij.le (by omega)
    have hlen₂ : w₂.length = i + (m - j) := by
      simp only [w₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hw]
      omega
    have hsum : w₁.length + w₂.length = m := by omega
    by_cases hodd₁ : Odd w₁.length
    · have hle := hm_min hodd₁ ⟨w.getVert i, w₁, rfl⟩
      omega
    · have hev₁ : Even w₁.length := Nat.not_odd_iff_even.1 hodd₁
      have hodd₂ : Odd w₂.length := by
        rcases hm_odd with ⟨a, ha⟩
        rcases hev₁ with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      have hle := hm_min hodd₂ ⟨u, w₂, rfl⟩
      omega
  have hno_chord : ∀ {i j : ℕ}, i < j → j < m → 2 ≤ j - i → j - i ≤ m - 2 →
      ¬G.Adj (w.getVert i) (w.getVert j) := by
    intro i j hij hjm hlo hhi hadj
    let w₁ : G.Walk (w.getVert j) (w.getVert j) :=
      .cons hadj.symm (walk_subwalk_copy w hij.le)
    let w₂ : G.Walk u u := (w.take i).append (.cons hadj (w.drop j))
    have hlen₁ : w₁.length = (j - i) + 1 := by
      simp only [w₁, SimpleGraph.Walk.length_cons]
      rw [walk_subwalk_copy_length w hij.le (by omega)]
    have hlen₂ : w₂.length = i + 1 + (m - j) := by
      simp only [w₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length, hw]
      omega
    have hsum : w₁.length + w₂.length = m + 2 := by omega
    by_cases hodd₁ : Odd w₁.length
    · have hle := hm_min hodd₁ ⟨w.getVert j, w₁, rfl⟩
      omega
    · have hev₁ : Even w₁.length := Nat.not_odd_iff_even.1 hodd₁
      have hodd₂ : Odd w₂.length := by
        rcases hm_odd with ⟨a, ha⟩
        rcases hev₁ with ⟨b, hb⟩
        exact ⟨a + 1 - b, by omega⟩
      have hle := hm_min hodd₂ ⟨u, w₂, rfl⟩
      omega
  have hadj_step : ∀ {i : ℕ}, i < m → H.Adj (w.getVert i) (w.getVert (i + 1)) := fun hi =>
    (w.adj_getVert_succ (by omega)).2
  by_cases hm3 : m = 3
  · left
    have h01 : H.Adj (w.getVert 0) (w.getVert 1) := hadj_step (by omega)
    have h12 : H.Adj (w.getVert 1) (w.getVert 2) := hadj_step (by omega)
    have h23 : H.Adj (w.getVert 2) (w.getVert 3) := hadj_step (by omega)
    have hw3 : w.getVert 3 = w.getVert 0 := by
      have hw' : 3 = w.length := by omega
      rw [hw', SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rw [hw3] at h23
    exact ⟨w.getVert 0, w.getVert 1, w.getVert 2,
      hget_ne (by omega) (by omega), hget_ne (by omega) (by omega), hget_ne (by omega) (by omega),
      hunl _, hunl _, hunl _, h01, h12, H.symm h23⟩
  · right
    have hm5 : 5 ≤ m := by
      rcases hm_odd with ⟨t, ht⟩
      omega
    have hnot_adj : ∀ {i j : ℕ}, i < j → j < m → 2 ≤ j - i → j - i ≤ m - 2 →
        ¬H.Adj (w.getVert i) (w.getVert j) := by
      intro i j hij hjm hlo hhi h
      exact hno_chord hij hjm hlo hhi ⟨hget_ne hij hjm, h⟩
    exact ⟨w.getVert 0, w.getVert 1, w.getVert 2, w.getVert 3,
      hget_ne (by omega) (by omega), hget_ne (by omega) (by omega), hget_ne (by omega) (by omega),
      hget_ne (by omega) (by omega), hget_ne (by omega) (by omega), hget_ne (by omega) (by omega),
      hunl _, hunl _, hunl _, hunl _,
      hadj_step (by omega), hadj_step (by omega), hadj_step (by omega),
      hnot_adj (by omega) (by omega) (by omega) (by omega),
      hnot_adj (by omega) (by omega) (by omega) (by omega),
      hnot_adj (by omega) (by omega) (by omega) (by omega)⟩

private theorem hasInducedPath4_of_bipartite_not_complete {H : LoopedGraph W}
    (hconn : H.Connected) {A B : Set W} (hAB : H.IsBipartiteWith A B)
    {a b : W} (ha : a ∈ A) (hb : b ∈ B) (hab : ¬H.Adj a b) :
    H.HasInducedPath4 := by
  classical
  let G := H.toSimpleGraph
  have hunl : H.IsUnlooped := hAB.isUnlooped
  have hex : ∃ k : ℕ, ∃ p : G.Walk a b, p.length = k := by
    obtain ⟨p⟩ := hconn.preconnected a b
    exact ⟨p.length, p, rfl⟩
  let m := Nat.find hex
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk a b, m ≤ q.length := fun q => Nat.find_min' hex ⟨q, rfl⟩
  have hmemB_iff : ∀ {x : W}, x ∈ B ↔ x ∉ A := fun {x} => by
    constructor
    · exact fun h => Set.disjoint_right.mp hAB.disjoint h
    · intro hnotA
      have hx : x ∈ A ∪ B := by rw [hAB.union_eq]; trivial
      exact hx.resolve_left hnotA
  have hstep_flip : ∀ {x y : W}, G.Adj x y → (x ∈ A ↔ y ∉ A) := by
    intro x y hxy
    rcases hAB.mem_of_adj hxy.2 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · exact iff_of_true hxA (hmemB_iff.1 hyB)
    · exact iff_of_false (hmemB_iff.1 hxB) (not_not.2 hyA)
  have hpar : ∀ {x y : W} (q : G.Walk x y), (Even q.length → (x ∈ A ↔ y ∈ A)) ∧
      (Odd q.length → (x ∈ A ↔ y ∉ A)) := by
    intro x y q
    induction q with
    | nil => exact ⟨fun _ => Iff.rfl, fun h => False.elim (Nat.not_odd_zero h)⟩
    | cons hxy r ih =>
      have hflip := hstep_flip hxy
      constructor
      · intro hev
        have hodd : Odd r.length := by
          rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at hev
          exact hev
        have h2 := ih.2 hodd
        tauto
      · intro hodd
        have hev : Even r.length := by
          rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
          exact hodd
        have h1 := ih.1 hev
        tauto
  have hm_odd : Odd m := by
    change Odd (Nat.find hex)
    rw [← hp, ← Nat.not_even_iff_odd]
    intro hev
    have hbA : b ∈ A := (hpar p).1 hev |>.1 ha
    exact Set.disjoint_left.mp hAB.disjoint hbA hb
  have hm_ge3 : 3 ≤ m := by
    rcases hm_odd with ⟨t, ht⟩
    cases t with
    | zero =>
      have hp1 : p.length = 1 := by omega
      cases p with
      | nil => simp at hp1
      | cons h₁ r =>
        cases r with
        | nil => exact False.elim (hab h₁.2)
        | cons _ _ => simp at hp1
    | succ t => omega
  have hget_ne : ∀ {i j : ℕ}, i < j → j ≤ m → p.getVert i ≠ p.getVert j := by
    intro i j hij hjm heq
    let q : G.Walk a b := (p.take i).append ((p.drop j).copy heq.symm rfl)
    have hle := hmin q
    simp only [q, m, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hp] at hle
    omega
  have hno_chord : ∀ {i j : ℕ}, i < j → j ≤ m → 2 ≤ j - i →
      ¬H.Adj (p.getVert i) (p.getVert j) := by
    intro i j hij hjm hgap h
    have hadj : G.Adj (p.getVert i) (p.getVert j) := ⟨hget_ne hij hjm, h⟩
    let q : G.Walk a b := (p.take i).append (.cons hadj (p.drop j))
    have hle := hmin q
    dsimp only [q, m] at hle
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length, hp] at hle
    omega
  have hadj_step : ∀ {i : ℕ}, i < m → H.Adj (p.getVert i) (p.getVert (i + 1)) := fun hi =>
    (p.adj_getVert_succ (by omega)).2
  exact ⟨p.getVert 0, p.getVert 1, p.getVert 2, p.getVert 3,
    hget_ne (by omega) (by omega), hget_ne (by omega) (by omega), hget_ne (by omega) (by omega),
    hget_ne (by omega) (by omega), hget_ne (by omega) (by omega), hget_ne (by omega) (by omega),
    hunl _, hunl _, hunl _, hunl _,
    hadj_step (by omega), hadj_step (by omega), hadj_step (by omega),
    hno_chord (by omega) (by omega) (by omega),
    hno_chord (by omega) (by omega) (by omega),
    hno_chord (by omega) (by omega) (by omega)⟩

private theorem hasHardObstruction_of_induce {H : LoopedGraph W} {S : Set W}
    (h : (H.induce S).HasHardObstruction) : H.HasHardObstruction := by
  rcases h with
    ⟨a, b, hab, haa, h1, hbb⟩ |
    ⟨a, b, c, h1, h2, h3, haa, hbb, hcc, hab, hbc, hac⟩ |
    ⟨a, b, c, h1, h2, h3, haa, hbb, hcc, hab, hbc, hac⟩ |
    ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, l0, l1, l2, l3, e01, e12, e23, n02, n13, n03⟩
  · exact Or.inl ⟨a.1, b.1, fun h => hab (Subtype.ext h), haa, h1, hbb⟩
  · exact Or.inr (Or.inl ⟨a.1, b.1, c.1, fun h => h1 (Subtype.ext h),
      fun h => h2 (Subtype.ext h), fun h => h3 (Subtype.ext h), haa, hbb, hcc, hab, hbc, hac⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a.1, b.1, c.1, fun h => h1 (Subtype.ext h),
      fun h => h2 (Subtype.ext h), fun h => h3 (Subtype.ext h), haa, hbb, hcc, hab, hbc, hac⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v₀.1, v₁.1, v₂.1, v₃.1,
      fun h => h01 (Subtype.ext h), fun h => h02 (Subtype.ext h), fun h => h03 (Subtype.ext h),
      fun h => h12 (Subtype.ext h), fun h => h13 (Subtype.ext h), fun h => h23 (Subtype.ext h),
      l0, l1, l2, l3, e01, e12, e23, n02, n13, n03⟩))

/-- **Forbidden induced subgraph characterization**: a target graph is tractable iff it contains
none of the four minimal hard induced subgraphs `{H_IS, P_3°, K_3, P_4}`. -/
theorem isTractableTarget_iff_not_hasHardObstruction (H : LoopedGraph W) :
    H.IsTractableTarget ↔ ¬H.HasHardObstruction := by
  constructor
  · intro hH hobs
    have hR := isRectangular_of_isTractableTarget hH
    obtain ⟨g⟩ := nonempty_bisGadget_of_hasHardObstruction hobs
    exact (isRectangular_iff_isEmpty_bisGadget H).1 hR |>.false g
  · intro hno D
    let H' : LoopedGraph D.supp := H.induce D.supp
    have hconn : H'.Connected := H.connected_induce_component D
    have hno' : ¬H'.HasHardObstruction := fun h => hno (hasHardObstruction_of_induce h)
    by_cases hloop : ∃ x : D.supp, H'.Adj x x
    · obtain ⟨x₀, hx₀⟩ := hloop
      have hrefl : H'.IsReflexive := by
        intro y
        by_contra hy
        obtain ⟨p⟩ := hconn.preconnected x₀ y
        exact hno' (Or.inl (walk_exists_loop_boundary p hx₀ hy))
      left
      intro u v
      by_contra huv
      exact hno' (Or.inr (Or.inl
        (hasInducedReflexivePath3_of_reflexive_not_complete hconn hrefl huv)))
    · push Not at hloop
      have hunl : H'.IsUnlooped := hloop
      by_cases hbip : H'.toSimpleGraph.IsBipartite
      · have hbip' : H'.IsBipartite :=
          (isBipartite_iff_isUnlooped_and_simple H').2 ⟨hunl, hbip⟩
        obtain ⟨A, B, hAB⟩ := hbip'
        right
        refine ⟨A, B, hAB.disjoint, hAB.union_eq, fun x y => ⟨hAB.mem_of_adj, ?_⟩⟩
        rintro (⟨hxA, hyB⟩ | ⟨hxB, hyA⟩)
        · by_contra hxy
          exact hno' (Or.inr (Or.inr (Or.inr
            (hasInducedPath4_of_bipartite_not_complete hconn hAB hxA hyB hxy))))
        · by_contra hxy
          exact hno' (Or.inr (Or.inr (Or.inr
            (hasInducedPath4_of_bipartite_not_complete hconn hAB hyA hxB
              (fun h => hxy (H'.symm h))))))
      · rcases hasInducedTriangle_or_path4_of_unlooped_not_bipartite hconn hunl hbip with hK3 | hP4
        · exact False.elim (hno' (Or.inr (Or.inr (Or.inl hK3))))
        · exact False.elim (hno' (Or.inr (Or.inr (Or.inr hP4))))

/-- **2-walk matrix rank-1 block characterization**: a finite target graph is tractable iff its
2-walk matrix `A_H ^ 2` has no strictly non-degenerate positive-off-diagonal `2 × 2` principal
block. -/
theorem isTractableTarget_iff_not_hasNonDegenerateTwoWalkBlock [Finite W] (H : LoopedGraph W) :
    H.IsTractableTarget ↔ ¬H.HasNonDegenerateTwoWalkBlock := by
  rw [isTractableTarget_iff_isRectangular, isRectangular_iff_commonNeighborSameNeighborhood]
  classical
  have : Fintype W := Fintype.ofFinite W
  constructor
  · rintro hsame ⟨x, y, hpos, hlt⟩
    have hex : ∃ z : W, H.Adj x z ∧ H.Adj y z := by
      rw [commonNeighborCount, Nat.card_pos_iff] at hpos
      obtain ⟨⟨z, hxz, hyz⟩⟩ := hpos.1
      exact ⟨z, hxz, hyz⟩
    have hN : H.neighborSet x = H.neighborSet y := hsame hex
    have hxy_eq_x : H.commonNeighborCount x y = H.commonNeighborCount x x := by
      unfold commonNeighborCount
      refine Nat.card_congr
        { toFun := fun ⟨z, hxz, _⟩ => ⟨z, hxz, hxz⟩
          invFun := fun ⟨z, hxz, _⟩ => ⟨z, hxz, by
            have : z ∈ H.neighborSet y := hN ▸ hxz
            exact this⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hyy_eq_xx : H.commonNeighborCount y y = H.commonNeighborCount x x := by
      rw [commonNeighborCount_self, commonNeighborCount_self, degree, degree, hN]
    rw [hxy_eq_x, hyy_eq_xx, sq] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro hno x y ⟨z, hxz, hyz⟩
    by_contra hne
    apply hno
    refine ⟨x, y, ?_, ?_⟩
    · rw [commonNeighborCount, Nat.card_pos_iff]
      exact ⟨⟨⟨z, hxz, hyz⟩⟩, Subtype.finite⟩
    · let Sx : Finset W := Finset.univ.filter fun w => H.Adj x w
      let Sy : Finset W := Finset.univ.filter fun w => H.Adj y w
      let Sxy : Finset W := Finset.univ.filter fun w => H.Adj x w ∧ H.Adj y w
      have hcxy : H.commonNeighborCount x y = Sxy.card := by
        rw [commonNeighborCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcxx : H.commonNeighborCount x x = Sx.card := by
        rw [commonNeighborCount_self, degree, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl
      have hcyy : H.commonNeighborCount y y = Sy.card := by
        rw [commonNeighborCount_self, degree, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl
      have hsub_x : Sxy ⊆ Sx := fun w hw => by
        simp only [Sxy, Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.1
      have hsub_y : Sxy ⊆ Sy := fun w hw => by
        simp only [Sxy, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.2
      have hpos_xy : 0 < Sxy.card := Finset.card_pos.2 ⟨z, by simp [Sxy, hxz, hyz]⟩
      have hle_x : Sxy.card ≤ Sx.card := Finset.card_le_card hsub_x
      have hle_y : Sxy.card ≤ Sy.card := Finset.card_le_card hsub_y
      have hstrict : Sxy.card < Sx.card ∨ Sxy.card < Sy.card := by
        by_contra hnot
        push Not at hnot
        have hx_eq : Sxy = Sx := Finset.eq_of_subset_of_card_le hsub_x hnot.1
        have hy_eq : Sxy = Sy := Finset.eq_of_subset_of_card_le hsub_y hnot.2
        apply hne
        ext w
        have h1 : w ∈ Sx ↔ w ∈ Sy := by rw [← hx_eq, hy_eq]
        simpa only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborSet] using h1
      rw [hcxy, hcxx, hcyy, sq]
      rcases hstrict with hlt_x | hlt_y
      · exact Nat.mul_lt_mul_of_lt_of_le' hlt_x hle_y hpos_xy
      · exact Nat.mul_lt_mul_of_le_of_lt hle_x hlt_y (lt_of_lt_of_le hpos_xy hle_x)

/-- **Five-way structural dichotomy theorem** for finite target graphs `H`: tractable component
structure, rectangular adjacency (absence of `#BIS` gadgets), uniform neighborhoods on common
neighbors, absence of the four minimal induced obstructions `{H_IS, P_3°, K_3, P_4}`, and
absence of non-degenerate `2 × 2` principal blocks in `A_H ^ 2` are all equivalent. -/
theorem dichotomy_five_way [Finite W] (H : LoopedGraph W) :
    (H.IsTractableTarget ↔ H.IsRectangular) ∧
    (H.IsTractableTarget ↔ H.CommonNeighborSameNeighborhood) ∧
    (H.IsTractableTarget ↔ ¬H.HasHardObstruction) ∧
    (H.IsTractableTarget ↔ ¬H.HasNonDegenerateTwoWalkBlock) :=
  ⟨isTractableTarget_iff_isRectangular H,
   (isTractableTarget_iff_isRectangular H).trans
     (isRectangular_iff_commonNeighborSameNeighborhood H),
   isTractableTarget_iff_not_hasHardObstruction H,
   isTractableTarget_iff_not_hasNonDegenerateTwoWalkBlock H⟩

/-! ### Exact parsimonious `#BIS` list-homomorphism gadget for every non-tractable target -/

/-- The 2-element vertex lists induced by a `BisGadget` on a 2-colored bipartite graph. -/
@[expose] def BisGadget.lists {H : LoopedGraph W} (g : BisGadget H) (side : V → Bool) (v : V) :
    Set W :=
  if side v then {g.w₀, g.w₁} else {g.u₀, g.u₁}

/-- Explicit parsimonious bijection between `#LHom(G, H, g.lists side)` and independent sets of a
bipartite simple graph `G` with 2-coloring `side`. -/
noncomputable def BisGadget.listHomEquivIndepSet {H : LoopedGraph W} (g : BisGadget H)
    {G : SimpleGraph V} {side : V → Bool} (hside : ∀ {u v : V}, G.Adj u v → side u ≠ side v) :
    ListHom (ofSimpleGraph G) H (g.lists side) ≃ {S : Set V // G.IsIndepSet S} := by
  classical
  refine
    { toFun := fun f =>
        ⟨{v | if side v then f v = g.w₁ else f v = g.u₁}, by
          intro u hu v hv _ huv
          simp only [Set.mem_ofPred_eq] at hu hv
          have hne := hside huv
          have hadj := f.map_adj huv
          cases hsu : side u <;> cases hsv : side v
          · exact hne (hsu.trans hsv.symm)
          · simp only [hsu, hsv, Bool.false_eq_true, ↓reduceIte] at hu hv
            rw [hu, hv] at hadj
            exact g.not_adj_11 hadj
          · simp only [hsu, hsv, Bool.false_eq_true, ↓reduceIte] at hu hv
            rw [hu, hv] at hadj
            exact g.not_adj_11 (H.symm hadj)
          · exact hne (hsu.trans hsv.symm)⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨⟨fun v => if side v then (if v ∈ S then g.w₁ else g.w₀)
            else (if v ∈ S then g.u₁ else g.u₀), by
          intro u v huv
          have hne := hside huv
          cases hsu : side u <;> cases hsv : side v
          · exact False.elim (hne (hsu.trans hsv.symm))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
            · exact False.elim (hS hu hv (G.ne_of_adj huv) huv)
            · simp only [hu, hv, ↓reduceIte]; exact g.adj_10
            · simp only [hu, hv, ↓reduceIte]; exact g.adj_01
            · simp only [hu, hv, ↓reduceIte]; exact g.adj_00
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
            · exact False.elim (hS hu hv (G.ne_of_adj huv) huv)
            · simp only [hu, hv, ↓reduceIte]; exact H.symm g.adj_01
            · simp only [hu, hv, ↓reduceIte]; exact H.symm g.adj_10
            · simp only [hu, hv, ↓reduceIte]; exact H.symm g.adj_00
          · exact False.elim (hne (hsu.trans hsv.symm))⟩,
          fun v => by
            cases hsv : side v
            · simp only [BisGadget.lists, hsv, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> simp
            · simp only [BisGadget.lists, hsv, ↓reduceIte]
              split_ifs <;> simp⟩
      left_inv := fun f => by
        ext v
        dsimp only
        have hmem := f.mem_list v
        cases hsv : side v
        · simp only [BisGadget.lists, hsv, Bool.false_eq_true, ↓reduceIte,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem ⊢
          rcases hmem with h0 | h1
          · have hne : f v ≠ g.u₁ := by rw [h0]; exact g.u_ne
            rw [ite_eq_right hne]
            exact h0.symm
          · rw [ite_eq_left h1]
            exact h1.symm
        · simp only [BisGadget.lists, hsv, ↓reduceIte,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem ⊢
          rcases hmem with h0 | h1
          · have hne : f v ≠ g.w₁ := by rw [h0]; exact g.w_ne
            rw [ite_eq_right hne]
            exact h0.symm
          · rw [ite_eq_left h1]
            exact h1.symm
      right_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext
        ext v
        change (if side v = true then
            (if side v = true then (if v ∈ S then g.w₁ else g.w₀)
              else (if v ∈ S then g.u₁ else g.u₀)) = g.w₁
          else
            (if side v = true then (if v ∈ S then g.w₁ else g.w₀)
              else (if v ∈ S then g.u₁ else g.u₀)) = g.u₁) ↔ v ∈ S
        cases hsv : side v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hv : v ∈ S
          · simp [hv]
          · simp [hv, g.u_ne]
        · simp only [↓reduceIte]
          by_cases hv : v ∈ S
          · simp [hv]
          · simp [hv, g.w_ne] }

/-- **Exact parsimonious `#BIS` reduction via a `BisGadget`**: for every finite bipartite graph `G`
with 2-coloring `side`, `#LHom(G, H, g.lists side) = G.indepSetCount`. -/
theorem BisGadget.listHomCount_eq_indepSetCount [Finite V] {H : LoopedGraph W} (g : BisGadget H)
    {G : SimpleGraph V} {side : V → Bool} (hside : ∀ {u v : V}, G.Adj u v → side u ≠ side v) :
    listHomCount (ofSimpleGraph G) H (g.lists side) = G.indepSetCount := by
  rw [listHomCount, SimpleGraph.indepSetCount, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (g.listHomEquivIndepSet hside)

/-- **Universal `#BIS` list-homomorphism hardness gadget**: every non-tractable target graph `H`
admits two 2-element vertex lists `L₀, L₁` realizing exact bipartite independent-set counting
`#BIS` on every finite bipartite simple graph. -/
theorem exists_bisLists_of_not_isTractableTarget {H : LoopedGraph W}
    (hH : ¬H.IsTractableTarget) :
    ∃ L₀ L₁ : Set W, Nat.card L₀ = 2 ∧ Nat.card L₁ = 2 ∧
      ∀ {V : Type*} [Finite V] (G : SimpleGraph V) (side : V → Bool),
        (∀ {u v : V}, G.Adj u v → side u ≠ side v) →
        listHomCount (ofSimpleGraph G) H (fun v => if side v then L₁ else L₀) =
          G.indepSetCount := by
  have hnotR : ¬H.IsRectangular := fun h => hH (isTractableTarget_of_isRectangular h)
  obtain ⟨g⟩ := (not_isRectangular_iff_nonempty_bisGadget H).1 hnotR
  refine ⟨{g.u₀, g.u₁}, {g.w₀, g.w₁}, ?_, ?_, fun G side hside =>
    g.listHomCount_eq_indepSetCount hside⟩
  · rw [Nat.card_coe_set_eq, Set.ncard_pair g.u_ne]
  · rw [Nat.card_coe_set_eq, Set.ncard_pair g.w_ne]

/-! ### Unlisted homomorphism gadget algebra: `t`-edge thickening and vertex bristles -/

/-- Edge `t`-thickening (parallel 2-paths): replace each edge `e` of a simple graph `G` with `t`
fresh degree-2 vertices adjacent to the endpoints of `e`. For `t = 1`, this is the 2-subdivision
of `G`. -/
@[expose] def thickenEdges (G : SimpleGraph V) (t : ℕ) :
    LoopedGraph (V ⊕ (G.edgeSet × Fin t)) where
  Adj
    | Sum.inl u, Sum.inr (e, _) => u ∈ e.1
    | Sum.inr (e, _), Sum.inl u => u ∈ e.1
    | _, _ => False
  symm := by
    rintro (u | ⟨e, i⟩) (v | ⟨e', j⟩) h <;> exact h

/-- Common-neighbor weight assigned to an edge `e : Sym2 V` under a vertex map `f : V → W`. -/
@[expose] noncomputable def edgeCommonNeighbors (H : LoopedGraph W) (f : V → W) (e : Sym2 V) : ℕ :=
  Nat.card {z : W // ∀ u ∈ e, H.Adj (f u) z}

theorem edgeCommonNeighbors_mk (H : LoopedGraph W) (f : V → W) (u v : V) :
    edgeCommonNeighbors H f s(u, v) = H.commonNeighborCount (f u) (f v) := by
  unfold edgeCommonNeighbors commonNeighborCount
  refine Nat.card_congr
    { toFun := fun ⟨z, hz⟩ => ⟨z, hz u (by simp), hz v (by simp)⟩
      invFun := fun ⟨z, hu, hv⟩ => ⟨z, fun a ha => by
        rw [Sym2.mem_iff] at ha
        rcases ha with rfl | rfl <;> assumption⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Edge `t`-thickening homomorphism count identity**: replacing each edge of `G` with `t`
parallel 2-paths weights each vertex assignment `f : V → W` by the `t`-th power of the 2-walk
common-neighbor weight on every edge of `G`. -/
theorem homCount_thickenEdges [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (H : LoopedGraph W) :
    homCount (thickenEdges G t) H =
      ∑ f : V → W, ∏ e : G.edgeSet, edgeCommonNeighbors H f e.1 ^ t := by
  classical
  rw [homCount]
  let eHom : Hom (thickenEdges G t) H ≃
      Σ f : V → W, ∀ p : G.edgeSet × Fin t, {z : W // ∀ u ∈ p.1.1, H.Adj (f u) z} :=
    { toFun := fun φ =>
        ⟨fun v => φ (Sum.inl v), fun p => ⟨φ (Sum.inr p), fun u hu => φ.map_adj hu⟩⟩
      invFun := fun ⟨f, g⟩ =>
        ⟨Sum.elim f (fun p => (g p).1), by
          rintro (u | p) (v | q) h
          · exact False.elim h
          · exact (g q).2 u h
          · exact H.symm ((g p).2 v h)
          · exact False.elim h⟩
      left_inv := fun φ => by ext (u | p) <;> rfl
      right_inv := fun ⟨f, g⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext p
        rfl }
  rw [Nat.card_congr eHom, Nat.card_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Nat.card_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Vertex-bristle pinning gadget: attach `p v` pendant leaves to each vertex `v` of `G`. -/
@[expose] def attachBristles (G : LoopedGraph V) (p : V → ℕ) :
    LoopedGraph (V ⊕ Σ v : V, Fin (p v)) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr ⟨v, _⟩ => u = v
    | Sum.inr ⟨v, _⟩, Sum.inl u => v = u
    | Sum.inr _, Sum.inr _ => False
  symm := by
    rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) h
    · exact G.symm h
    · exact h.symm
    · exact h.symm
    · exact False.elim h

/-- **Vertex-bristle homomorphism count identity**: attaching `p v` pendant leaves to each vertex
`v` multiplies every homomorphism `f : G → H` by `∏ v, (deg_H (f v)) ^ (p v)`. -/
theorem homCount_attachBristles [Fintype V] [Finite W]
    (G : LoopedGraph V) (p : V → ℕ) (H : LoopedGraph W) [Fintype (Hom G H)] :
    homCount (attachBristles G p) H =
      ∑ f : Hom G H, ∏ v : V, H.degree (f v) ^ p v := by
  classical
  rw [homCount]
  let eHom : Hom (attachBristles G p) H ≃
      Σ f : Hom G H, ∀ v : V, Fin (p v) → H.neighborSet (f v) :=
    { toFun := fun φ =>
        ⟨⟨fun v => φ (Sum.inl v), fun h => φ.map_adj h⟩,
         fun v i => ⟨φ (Sum.inr ⟨v, i⟩), φ.map_adj (u := Sum.inl v) (v := Sum.inr ⟨v, i⟩) rfl⟩⟩
      invFun := fun ⟨f, g⟩ =>
        ⟨Sum.elim f (fun ⟨v, i⟩ => (g v i).1), by
          rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) h
          · exact f.map_adj h
          · cases h; exact (g u j).2
          · cases h; exact H.symm (g u i).2
          · exact False.elim h⟩
      left_inv := fun φ => by ext (u | ⟨v, i⟩) <;> rfl
      right_inv := fun ⟨f, g⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext v i
        rfl }
  rw [Nat.card_congr eHom, Nat.card_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (p v)), Fintype.card_fin]
  rfl

/-! ### Executable polynomial-time algorithm and `ComputableInPolyTime` certificate -/

section PolyTimeAlgorithm

open Turing.MultiTapeTM ComputableInPolyTime

/-- Executable looped-adjacency test on `Cslib.Complexity.Graph`: two vertices (possibly equal,
allowing self-loops) are adjacent when `(u, v)` or `(v, u)` appears in `G.edges`. -/
@[expose] def loopedAdjBool (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ G.edges) || decide ((v, u) ∈ G.edges)

theorem loopedAdjBool_eq_true_iff (G : Cslib.Complexity.Graph) (u v : ℕ) :
    loopedAdjBool G u v = true ↔ (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges := by
  simp [loopedAdjBool]

/-- The looped graph on declared vertices `{v // v ∈ G.vertices}` induced by `G.edges`,
retaining self-loops `(v, v) ∈ G.edges`. -/
@[expose] def graphToLoopedGraph (G : Cslib.Complexity.Graph) :
    LoopedGraph {v // v ∈ G.vertices} where
  Adj u v := (u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges
  symm _ _ h := h.symm

/-- Remove self-loop entries `(v, v)` from a `Cslib.Complexity.Graph`. -/
@[expose] def stripSelfLoops (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  ⟨G.vertices, G.edges.filter fun e => decide (e.1 ≠ e.2)⟩

theorem graphToLoopedGraph_stripSelfLoops (G : Cslib.Complexity.Graph) :
    graphToLoopedGraph (stripSelfLoops G) = ofSimpleGraph G.induced := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change ((u, v) ∈ G.edges.filter (fun e => decide (e.1 ≠ e.2)) ∨
      (v, u) ∈ G.edges.filter (fun e => decide (e.1 ≠ e.2))) ↔
    G.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne.symm, Or.inr h⟩
  · rintro ⟨hne, h | h⟩
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, hne.symm⟩

/-- One relaxation step of parity reachability on the vertex list `vs`. Each entry `(ev, od)`
records whether the corresponding vertex is reachable by an even- or odd-length walk. -/
@[expose] def parityStep (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (st : List (Bool × Bool)) : List (Bool × Bool) :=
  let paired := vs.zip st
  paired.map fun vp =>
    (vp.2.1 || paired.any fun up => up.2.2 && loopedAdjBool G up.1 vp.1,
     vp.2.2 || paired.any fun up => up.2.1 && loopedAdjBool G up.1 vp.1)

/-- Initial parity-reachability state for source vertex `s`: only `s` is evenly reachable in `0`
steps. -/
@[expose] def parityInit (vs : List ℕ) (s : ℕ) : List (Bool × Bool) :=
  vs.map fun v => (decide (v = s), false)

/-- Parity reachability from source `s` after `2 * vs.length` relaxation rounds. -/
@[expose] def parityReach (G : Cslib.Complexity.Graph) (vs : List ℕ) (s : ℕ) :
    List (Bool × Bool) :=
  (parityStep G vs)^[2 * vs.length] (parityInit vs s)

/-- Executable polynomial-time `#Hom(G, H)` evaluator for any target graph with tractable
component profile `P`. -/
@[expose] def TractableProfile.evalGraph (P : TractableProfile)
    (G : Cslib.Complexity.Graph) : ℕ :=
  let vs := G.distinctVertices
  ((List.range vs.length).map fun i =>
    let st := parityReach G vs (vs.getD i 0)
    if (st.take i).any fun p => p.1 || p.2 then 1
    else P.componentSum
      (st.countP fun p => p.1 || p.2)
      (st.countP fun p => p.1)
      (st.countP fun p => p.2)
      (st.all fun p => !(p.1 && p.2))).prod

private theorem length_parityInit (vs : List ℕ) (s : ℕ) :
    (parityInit vs s).length = vs.length := by
  simp [parityInit]

private theorem length_parityStep (G : Cslib.Complexity.Graph) (vs : List ℕ)
    {st : List (Bool × Bool)} (hst : st.length = vs.length) :
    (parityStep G vs st).length = vs.length := by
  simp [parityStep, hst]

private theorem length_parityStep_iterate (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (s : ℕ) (k : ℕ) :
    ((parityStep G vs)^[k] (parityInit vs s)).length = vs.length := by
  induction k with
  | zero => exact length_parityInit vs s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact length_parityStep G vs ih

/-- Existence of a walk of exact length `m` from `u` to `v` in a looped graph `G` (using `G.Adj`,
including self-loops). -/
private def HasWalkLen (G : LoopedGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, HasWalkLen G k u w ∧ G.Adj w v

private theorem hasWalkLen_trans {G : LoopedGraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h₁ : HasWalkLen G k₁ u v) (h₂ : HasWalkLen G k₂ v w) :
    HasWalkLen G (k₁ + k₂) u w := by
  induction k₂ generalizing w with
  | zero =>
    rw [HasWalkLen] at h₂
    simpa only [Nat.add_zero, h₂] using h₁
  | succ k₂ ih =>
    obtain ⟨x, hx, hxw⟩ := h₂
    exact ⟨x, ih hx, hxw⟩

private theorem reachable_iff_exists_hasWalkLen {G : LoopedGraph V} {u v : V} :
    G.Reachable u v ↔ ∃ m : ℕ, HasWalkLen G m u v := by
  rw [reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hab ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, _, hm, hab⟩
  · rintro ⟨m, hm⟩
    induction m generalizing v with
    | zero =>
      rw [HasWalkLen] at hm
      rw [hm]
    | succ m ih =>
      obtain ⟨w, hw, hwv⟩ := hm
      exact (ih hw).tail hwv

private theorem hasWalkLen_to_seq {G : LoopedGraph V} {m : ℕ} {u v : V}
    (h : HasWalkLen G m u v) :
    ∃ γ : Fin (m + 1) → V, γ ⟨0, Nat.zero_lt_succ m⟩ = u ∧
      γ ⟨m, Nat.lt_succ_self m⟩ = v ∧
      ∀ (t : ℕ) (ht : t < m), G.Adj (γ ⟨t, by omega⟩) (γ ⟨t + 1, by omega⟩) := by
  induction m generalizing v with
  | zero =>
    rw [HasWalkLen] at h
    refine ⟨fun _ => u, rfl, h, fun t ht => by omega⟩
  | succ m ih =>
    obtain ⟨w, hw, hwv⟩ := h
    obtain ⟨γ, h0, hm, hadj⟩ := ih hw
    refine ⟨fun i => if hi : i.val ≤ m then γ ⟨i.val, by omega⟩ else v, ?_, ?_, ?_⟩
    · simp only [Nat.zero_le, ↓reduceDIte]
      exact h0
    · simp only [show ¬(m + 1 ≤ m) by omega, ↓reduceDIte]
    · intro t ht
      by_cases htm : t < m
      · have h1 : t ≤ m := by omega
        have h2 : t + 1 ≤ m := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hadj t htm
      · have hteq : t = m := by omega
        simp only [hteq, le_refl, ↓reduceDIte, show ¬(m + 1 ≤ m) by omega]
        rw [hm]
        exact hwv

private theorem hasWalkLen_of_seq {G : LoopedGraph V} {m : ℕ} {γ : Fin (m + 1) → V}
    (hadj : ∀ (t : ℕ) (ht : t < m), G.Adj (γ ⟨t, by omega⟩) (γ ⟨t + 1, by omega⟩)) :
    ∀ (k : ℕ) (hk : k ≤ m), HasWalkLen G k (γ ⟨0, Nat.zero_lt_succ m⟩) (γ ⟨k, by omega⟩) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ⟨γ ⟨k, by omega⟩, ih (by omega), hadj k (by omega)⟩

private theorem exists_hasWalkLen_lt_two_mul [Fintype V] {G : LoopedGraph V} {s v : V} {m : ℕ}
    (hm : HasWalkLen G m s v) :
    ∃ m' : ℕ, m' < 2 * Fintype.card V ∧ decide (Odd m') = decide (Odd m) ∧
      HasWalkLen G m' s v := by
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases hlt : m < 2 * Fintype.card V
    · exact ⟨m, hlt, rfl, hm⟩
    · obtain ⟨γ, h0, hlast, hadj⟩ := hasWalkLen_to_seq hm
      let f : Fin (m + 1) → V × Bool := fun t => (γ t, decide (Odd t.val))
      have hcard : Fintype.card (V × Bool) < Fintype.card (Fin (m + 1)) := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        omega
      obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hab : ∃ a b : Fin (m + 1), a.val < b.val ∧ γ a = γ b ∧
          decide (Odd a.val) = decide (Odd b.val) := by
        have h1 : γ i = γ j := congrArg Prod.fst hfeq
        have h2 : decide (Odd i.val) = decide (Odd j.val) := congrArg Prod.snd hfeq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
        · exact ⟨i, j, hlt', h1, h2⟩
        · exact ⟨j, i, hgt', h1.symm, h2.symm⟩
      obtain ⟨a, b, hab_lt, hγab, hparab⟩ := hab
      let m₁ := m - (b.val - a.val)
      have hm₁_lt : m₁ < m := by omega
      have hpar_eq : decide (Odd m₁) = decide (Odd m) := by
        have hba_even : Even (b.val - a.val) := by
          simp only [decide_eq_decide] at hparab
          by_cases ha : Odd a.val
          · have hb : Odd b.val := hparab.1 ha
            rcases ha with ⟨ka, hka⟩
            rcases hb with ⟨kb, hkb⟩
            exact ⟨kb - ka, by omega⟩
          · have hna : Even a.val := Nat.not_odd_iff_even.1 ha
            have hnb : Even b.val := Nat.not_odd_iff_even.1 (fun hb => ha (hparab.2 hb))
            rcases hna with ⟨ka, hka⟩
            rcases hnb with ⟨kb, hkb⟩
            exact ⟨kb - ka, by omega⟩
        simp only [decide_eq_decide]
        rcases hba_even with ⟨k, hk⟩
        constructor
        · rintro ⟨r, hr⟩
          exact ⟨r + k, by omega⟩
        · rintro ⟨r, hr⟩
          exact ⟨r - k, by omega⟩
      let γ' : Fin (m₁ + 1) → V := fun t =>
        if ht : t.val ≤ a.val then γ ⟨t.val, by omega⟩
        else γ ⟨t.val + (b.val - a.val), by omega⟩
      have hadj' : ∀ (t : ℕ) (ht : t < m₁), G.Adj (γ' ⟨t, by omega⟩) (γ' ⟨t + 1, by omega⟩) := by
        intro t ht
        by_cases hta : t < a.val
        · have h1 : t ≤ a.val := by omega
          have h2 : t + 1 ≤ a.val := by omega
          simp only [γ', h1, h2, ↓reduceDIte]
          exact hadj t (by omega)
        · by_cases hteq : t = a.val
          · subst hteq
            have h1 : a.val ≤ a.val := le_refl _
            have h2 : ¬(a.val + 1 ≤ a.val) := by omega
            simp only [γ', h1, h2, ↓reduceDIte]
            have hidx : a.val + 1 + (b.val - a.val) = b.val + 1 := by omega
            have hγb : γ ⟨a.val, by omega⟩ = γ ⟨b.val, by omega⟩ := hγab
            rw [hγb]
            simpa only [hidx] using hadj b.val (by omega)
          · have h1 : ¬(t ≤ a.val) := by omega
            have h2 : ¬(t + 1 ≤ a.val) := by omega
            simp only [γ', h1, h2, ↓reduceDIte]
            have hidx : t + 1 + (b.val - a.val) = (t + (b.val - a.val)) + 1 := by omega
            simpa only [hidx] using hadj (t + (b.val - a.val)) (by omega)
      have hw₁ : HasWalkLen G m₁ s v := by
        have hseq := hasWalkLen_of_seq hadj' m₁ (le_refl m₁)
        have hstart : γ' ⟨0, Nat.zero_lt_succ m₁⟩ = s := by
          simp only [γ', Nat.zero_le, ↓reduceDIte]
          exact h0
        have hend : γ' ⟨m₁, Nat.lt_succ_self m₁⟩ = v := by
          by_cases hma : m₁ ≤ a.val
          · have hbm : b.val = m := by omega
            have hm₁a : m₁ = a.val := by omega
            simp only [γ', hma, ↓reduceDIte]
            calc
              γ ⟨m₁, by omega⟩ = γ a := by congr 1; exact Fin.ext hm₁a
              _ = γ b := hγab
              _ = γ ⟨m, Nat.lt_succ_self m⟩ := by congr 1; exact Fin.ext hbm
              _ = v := hlast
          · simp only [γ', hma, ↓reduceDIte]
            have hidx : m₁ + (b.val - a.val) = m := by omega
            simpa only [hidx] using hlast
        rwa [hstart, hend] at hseq
      obtain ⟨m', hm'_lt, hm'_par, hm'_walk⟩ := ih m₁ hm₁_lt hw₁
      exact ⟨m', hm'_lt, hm'_par.trans hpar_eq, hm'_walk⟩

private def ParityWalk (G : LoopedGraph V) (s : V) : ℕ → V → Bool → Prop
  | 0, v, b => v = s ∧ b = false
  | k + 1, v, b => ParityWalk G s k v b ∨ ∃ u : V, ParityWalk G s k u (!b) ∧ G.Adj u v

private theorem parityWalk_iff_exists_hasWalkLen_le {G : LoopedGraph V} {s : V} :
    ∀ {k : ℕ} {v : V} {b : Bool},
      ParityWalk G s k v b ↔ ∃ m ≤ k, decide (Odd m) = b ∧ HasWalkLen G m s v := by
  intro k
  induction k with
  | zero =>
    intro v b
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, le_refl 0, by simp, rfl⟩
    · rintro ⟨m, hm, hpar, hw⟩
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      rw [HasWalkLen] at hw
      exact ⟨hw.symm, by simpa using hpar.symm⟩
  | succ k ih =>
    intro v b
    constructor
    · rintro (h | ⟨u, hu, huv⟩)
      · obtain ⟨m, hm, hpar, hw⟩ := ih.1 h
        exact ⟨m, Nat.le_succ_of_le hm, hpar, hw⟩
      · obtain ⟨m, hm, hpar, hw⟩ := ih.1 hu
        refine ⟨m + 1, Nat.succ_le_succ hm, ?_, u, hw, huv⟩
        cases hb : b
        · simp only [hb, Bool.not_false] at hpar
          have hodd : Odd m := by simpa only [decide_eq_true_eq] using hpar
          have hev : ¬Odd (m + 1) := by
            rw [Nat.odd_add_one]
            exact not_not.2 hodd
          simp [hev]
        · simp only [hb, Bool.not_true] at hpar
          have hnot : ¬Odd m := by simpa only [decide_eq_false_iff_not] using hpar
          have hodd : Odd (m + 1) := by rwa [Nat.odd_add_one]
          simp [hodd]
    · rintro ⟨m, hm, hpar, hw⟩
      by_cases hmk : m ≤ k
      · exact Or.inl (ih.2 ⟨m, hmk, hpar, hw⟩)
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        obtain ⟨u, hu, huv⟩ := hw
        right
        refine ⟨u, ih.2 ⟨k, le_refl k, ?_, hu⟩, huv⟩
        cases hb : b
        · rw [hb] at hpar
          have hnot : ¬Odd (k + 1) := by simpa only [decide_eq_false_iff_not] using hpar
          rw [Nat.odd_add_one, not_not] at hnot
          simp [hnot]
        · rw [hb] at hpar
          have hodd : Odd (k + 1) := by simpa only [decide_eq_true_eq] using hpar
          rw [Nat.odd_add_one] at hodd
          simp [hodd]

private theorem getElem_distinctVertices_eq_vertexEquiv (G : Cslib.Complexity.Graph)
    (j : Fin G.distinctVertices.length) :
    G.distinctVertices[j.val] = (G.vertexEquiv j).1 := by
  rw [G.vertexEquiv_apply j, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
    Option.getD_some]

private theorem parityStep_iterate_spec (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) (k : ℕ) (j : Fin G.distinctVertices.length) :
    ((((parityStep G G.distinctVertices)^[k]
          (parityInit G.distinctVertices (G.vertexEquiv i).1))[j.val]'(by
            rw [length_parityStep_iterate]; exact j.isLt)).1 = true ↔
        ParityWalk (graphToLoopedGraph G) (G.vertexEquiv i) k (G.vertexEquiv j) false) ∧
    ((((parityStep G G.distinctVertices)^[k]
          (parityInit G.distinctVertices (G.vertexEquiv i).1))[j.val]'(by
            rw [length_parityStep_iterate]; exact j.isLt)).2 = true ↔
        ParityWalk (graphToLoopedGraph G) (G.vertexEquiv i) k (G.vertexEquiv j) true) := by
  induction k generalizing j with
  | zero =>
    have h0 : ((parityStep G G.distinctVertices)^[0]
          (parityInit G.distinctVertices (G.vertexEquiv i).1))[j.val]'(by
            rw [length_parityStep_iterate]; exact j.isLt) =
        (decide (G.distinctVertices[j.val] = (G.vertexEquiv i).1), false) := by
      simp [parityInit]
    rw [h0]
    simp only [decide_eq_true_eq, Bool.false_eq_true, ParityWalk, and_true]
    rw [getElem_distinctVertices_eq_vertexEquiv G j, ← Subtype.ext_iff]
    exact ⟨Iff.rfl, ⟨False.elim, fun h => Bool.false_ne_true h.2.symm⟩⟩
  | succ k ih =>
    let vs := G.distinctVertices
    let s := G.vertexEquiv i
    let st := (parityStep G vs)^[k] (parityInit vs s.1)
    have hlen : st.length = vs.length := length_parityStep_iterate G vs s.1 k
    have hstep_eq : (parityStep G vs)^[k + 1] (parityInit vs s.1) = parityStep G vs st :=
      Function.iterate_succ_apply' (parityStep G vs) k (parityInit vs s.1)
    have hzip_len : (vs.zip st).length = vs.length := by simp [hlen]
    have hmem_zip : ∀ up : ℕ × (Bool × Bool),
        up ∈ vs.zip st ↔ ∃ l : Fin vs.length,
          up = (vs[l.val], st[l.val]'(by rw [hlen]; exact l.isLt)) := by
      intro up
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hm' : m < vs.length := by rwa [hzip_len] at hm
        refine ⟨⟨m, hm'⟩, ?_⟩
        simp only [List.getElem_zip]
      · rintro ⟨l, rfl⟩
        refine ⟨l.val, by rw [hzip_len]; exact l.isLt, ?_⟩
        simp only [List.getElem_zip]
    have hget : ((parityStep G vs)^[k + 1] (parityInit vs s.1))[j.val]'(by
        rw [length_parityStep_iterate]; exact j.isLt) =
      ((st[j.val]'(by rw [hlen]; exact j.isLt)).1 ||
          (vs.zip st).any (fun up => up.2.2 && loopedAdjBool G up.1 vs[j.val]),
       (st[j.val]'(by rw [hlen]; exact j.isLt)).2 ||
          (vs.zip st).any (fun up => up.2.1 && loopedAdjBool G up.1 vs[j.val])) := by
      simp only [hstep_eq, parityStep, List.getElem_map, List.getElem_zip]
    rw [hget]
    dsimp only
    constructor
    · rw [Bool.or_eq_true, List.any_eq_true, (ih j).1]
      simp only [ParityWalk, Bool.not_false]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨up, hup, hcond⟩
        obtain ⟨l, rfl⟩ := (hmem_zip up).1 hup
        rw [Bool.and_eq_true, loopedAdjBool_eq_true_iff] at hcond
        refine ⟨G.vertexEquiv l, (ih l).2.1 hcond.1, ?_⟩
        change ((G.vertexEquiv l).1, (G.vertexEquiv j).1) ∈ G.edges ∨
          ((G.vertexEquiv j).1, (G.vertexEquiv l).1) ∈ G.edges
        rw [← getElem_distinctVertices_eq_vertexEquiv G l,
          ← getElem_distinctVertices_eq_vertexEquiv G j]
        exact hcond.2
      · rintro ⟨u, hu, huv⟩
        let l : Fin vs.length := G.vertexEquiv.symm u
        have hl : G.vertexEquiv l = u := G.vertexEquiv.apply_symm_apply u
        refine ⟨(vs[l.val], st[l.val]'(by rw [hlen]; exact l.isLt)),
          (hmem_zip _).2 ⟨l, rfl⟩, ?_⟩
        rw [Bool.and_eq_true, loopedAdjBool_eq_true_iff]
        refine ⟨(ih l).2.2 (hl.symm ▸ hu), ?_⟩
        change (vs[l.val], vs[j.val]) ∈ G.edges ∨ (vs[j.val], vs[l.val]) ∈ G.edges
        rw [getElem_distinctVertices_eq_vertexEquiv G l,
          getElem_distinctVertices_eq_vertexEquiv G j, hl]
        exact huv
    · rw [Bool.or_eq_true, List.any_eq_true, (ih j).2]
      simp only [ParityWalk, Bool.not_true]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨up, hup, hcond⟩
        obtain ⟨l, rfl⟩ := (hmem_zip up).1 hup
        rw [Bool.and_eq_true, loopedAdjBool_eq_true_iff] at hcond
        refine ⟨G.vertexEquiv l, (ih l).1.1 hcond.1, ?_⟩
        change ((G.vertexEquiv l).1, (G.vertexEquiv j).1) ∈ G.edges ∨
          ((G.vertexEquiv j).1, (G.vertexEquiv l).1) ∈ G.edges
        rw [← getElem_distinctVertices_eq_vertexEquiv G l,
          ← getElem_distinctVertices_eq_vertexEquiv G j]
        exact hcond.2
      · rintro ⟨u, hu, huv⟩
        let l : Fin vs.length := G.vertexEquiv.symm u
        have hl : G.vertexEquiv l = u := G.vertexEquiv.apply_symm_apply u
        refine ⟨(vs[l.val], st[l.val]'(by rw [hlen]; exact l.isLt)),
          (hmem_zip _).2 ⟨l, rfl⟩, ?_⟩
        rw [Bool.and_eq_true, loopedAdjBool_eq_true_iff]
        refine ⟨(ih l).1.2 (hl.symm ▸ hu), ?_⟩
        change (vs[l.val], vs[j.val]) ∈ G.edges ∨ (vs[j.val], vs[l.val]) ∈ G.edges
        rw [getElem_distinctVertices_eq_vertexEquiv G l,
          getElem_distinctVertices_eq_vertexEquiv G j, hl]
        exact huv

private theorem parityReach_spec (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    (((parityReach G G.distinctVertices (G.distinctVertices.getD i.val 0))[j.val]'(by
          unfold parityReach; rw [length_parityStep_iterate]; exact j.isLt)).1 = true ↔
        ∃ m : ℕ, Even m ∧
          HasWalkLen (graphToLoopedGraph G) m (G.vertexEquiv i) (G.vertexEquiv j)) ∧
    (((parityReach G G.distinctVertices (G.distinctVertices.getD i.val 0))[j.val]'(by
          unfold parityReach; rw [length_parityStep_iterate]; exact j.isLt)).2 = true ↔
        ∃ m : ℕ, Odd m ∧
          HasWalkLen (graphToLoopedGraph G) m (G.vertexEquiv i) (G.vertexEquiv j)) := by
  classical
  have : Fintype {v // v ∈ G.vertices} := Fintype.ofEquiv _ G.vertexEquiv
  have hcard : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
    rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin]
  have hgetD : G.distinctVertices.getD i.val 0 = (G.vertexEquiv i).1 :=
    (G.vertexEquiv_apply i).symm
  have hspec := parityStep_iterate_spec G i (2 * G.distinctVertices.length) j
  unfold parityReach
  simp only [hgetD]
  constructor
  · rw [hspec.1, parityWalk_iff_exists_hasWalkLen_le]
    constructor
    · rintro ⟨m, _, hpar, hw⟩
      exact ⟨m, Nat.not_odd_iff_even.1 (by simpa only [decide_eq_false_iff_not] using hpar), hw⟩
    · rintro ⟨m, hev, hw⟩
      obtain ⟨m', hm'_lt, hm'_par, hm'_walk⟩ := exists_hasWalkLen_lt_two_mul hw
      refine ⟨m', by omega, ?_, hm'_walk⟩
      rw [hm'_par]
      simp [Nat.not_odd_iff_even.2 hev]
  · rw [hspec.2, parityWalk_iff_exists_hasWalkLen_le]
    constructor
    · rintro ⟨m, _, hpar, hw⟩
      exact ⟨m, by simpa only [decide_eq_true_eq] using hpar, hw⟩
    · rintro ⟨m, hodd, hw⟩
      obtain ⟨m', hm'_lt, hm'_par, hm'_walk⟩ := exists_hasWalkLen_lt_two_mul hw
      refine ⟨m', by omega, ?_, hm'_walk⟩
      rw [hm'_par]
      simp [hodd]

private theorem list_countP_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length => p l[i.val] = true).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih]
    change (Finset.univ.filter fun i : Fin l.length => p l[i.val] = true).card +
        (if p a then 1 else 0) =
      (Finset.univ.filter fun i : Fin (l.length + 1) => p (a :: l)[i.val] = true).card
    rw [Fin.card_filter_univ_succ]
    cases hpa : p a <;> simp [hpa, Nat.add_comm]

private theorem evalGraph_component_eq [Finite W] {H : LoopedGraph W} {P : TractableProfile}
    (hP : H.HasTractableProfile P) (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    P.componentSum
        ((parityReach G G.distinctVertices (G.distinctVertices.getD i.val 0)).countP
          fun p => p.1 || p.2)
        ((parityReach G G.distinctVertices (G.distinctVertices.getD i.val 0)).countP
          fun p => p.1)
        ((parityReach G G.distinctVertices (G.distinctVertices.getD i.val 0)).countP
          fun p => p.2)
        ((parityReach G G.distinctVertices (G.distinctVertices.getD i.val 0)).all
          fun p => !(p.1 && p.2)) =
      homCount ((graphToLoopedGraph G).induce
        ((graphToLoopedGraph G).connectedComponentMk (G.vertexEquiv i)).supp) H := by
  classical
  let LG := graphToLoopedGraph G
  let vs := G.distinctVertices
  let s := G.vertexEquiv i
  let st := parityReach G vs (vs.getD i.val 0)
  let C := LG.connectedComponentMk s
  change P.componentSum (st.countP fun p => p.1 || p.2) (st.countP fun p => p.1)
      (st.countP fun p => p.2) (st.all fun p => !(p.1 && p.2)) =
    homCount (LG.induce C.supp) H
  have hst_len : st.length = vs.length := length_parityStep_iterate G vs _ _
  have hspec := parityReach_spec G i
  have hreach_iff : ∀ j : Fin vs.length,
      ((st[j.val]'(by rw [hst_len]; exact j.isLt)).1 ||
        (st[j.val]'(by rw [hst_len]; exact j.isLt)).2) = true ↔ G.vertexEquiv j ∈ C.supp := by
    intro j
    rw [Bool.or_eq_true, (hspec j).1, (hspec j).2]
    change (∃ m, Even m ∧ HasWalkLen LG m s (G.vertexEquiv j)) ∨
        (∃ m, Odd m ∧ HasWalkLen LG m s (G.vertexEquiv j)) ↔
      LG.connectedComponentMk (G.vertexEquiv j) = LG.connectedComponentMk s
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
    change _ ↔ LG.Reachable s (G.vertexEquiv j)
    rw [reachable_iff_exists_hasWalkLen]
    constructor
    · rintro (⟨m, _, hm⟩ | ⟨m, _, hm⟩) <;> exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩
      rcases Nat.even_or_odd m with h | h
      · exact Or.inl ⟨m, h, hm⟩
      · exact Or.inr ⟨m, h, hm⟩
  have hcomp_card : st.countP (fun p => p.1 || p.2) = Nat.card C.supp := by
    rw [list_countP_eq_card_fin]
    have : Fintype C.supp := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (j : Fin st.length) (hj : j ∈ _) =>
        (⟨G.vertexEquiv ⟨j.val, by rw [← hst_len]; exact j.isLt⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (hreach_iff ⟨j.val, by rw [← hst_len]; exact j.isLt⟩).1 hj⟩ : C.supp))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq => by
        have h1 : G.vertexEquiv ⟨j₁.val, by rw [← hst_len]; exact j₁.isLt⟩ =
            G.vertexEquiv ⟨j₂.val, by rw [← hst_len]; exact j₂.isLt⟩ := congrArg Subtype.val heq
        have h2 := G.vertexEquiv.injective h1
        exact Fin.ext (show j₁.val = j₂.val from congrArg (Fin.val : Fin vs.length → ℕ) h2))
      (fun ⟨u, hu⟩ _ => by
        let j : Fin vs.length := G.vertexEquiv.symm u
        have hj : G.vertexEquiv j = u := G.vertexEquiv.apply_symm_apply u
        refine ⟨⟨j.val, by rw [hst_len]; exact j.isLt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hreach_iff j).2 (hj.symm ▸ hu)
        · exact Subtype.ext hj)
  have hconn : (LG.induce C.supp).Connected := LG.connected_induce_component C
  have hP' := hP (LG.induce C.supp) hconn
  by_cases hbip_flag : st.all (fun p => !(p.1 && p.2)) = true
  · have hno_both : ∀ j : Fin vs.length,
        ¬((st[j.val]'(by rw [hst_len]; exact j.isLt)).1 = true ∧
          (st[j.val]'(by rw [hst_len]; exact j.isLt)).2 = true) := by
      intro j ⟨h1, h2⟩
      have hall := List.all_eq_true.1 hbip_flag _
        (List.getElem_mem (n := j.val) (by rw [hst_len]; exact j.isLt))
      simp [h1, h2] at hall
    let X : Set C.supp := {u | ∃ m : ℕ, Even m ∧ HasWalkLen LG m s u.1}
    let Y : Set C.supp := {u | ∃ m : ℕ, Odd m ∧ HasWalkLen LG m s u.1}
    have hXY : (LG.induce C.supp).IsBipartiteWith X Y := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro ⟨u, hu⟩ hX hY
        let j : Fin vs.length := G.vertexEquiv.symm u
        have hj : G.vertexEquiv j = u := G.vertexEquiv.apply_symm_apply u
        exact hno_both j ⟨(hspec j).1.2 (hj.symm ▸ hX), (hspec j).2.2 (hj.symm ▸ hY)⟩
      · ext ⟨u, hu⟩
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        have hreach : LG.Reachable s u := by
          have : LG.connectedComponentMk u = LG.connectedComponentMk s := hu
          rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm] at this
          exact this
        obtain ⟨m, hm⟩ := reachable_iff_exists_hasWalkLen.1 hreach
        rcases Nat.even_or_odd m with h | h
        · exact Or.inl ⟨m, h, hm⟩
        · exact Or.inr ⟨m, h, hm⟩
      · intro u v huv
        have hu_mem : u ∈ X ∪ Y := by
          have hreach : LG.Reachable s u.1 := by
            have : LG.connectedComponentMk u.1 = LG.connectedComponentMk s := u.2
            rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm] at this
            exact this
          obtain ⟨m, hm⟩ := reachable_iff_exists_hasWalkLen.1 hreach
          rcases Nat.even_or_odd m with h | h
          · exact Or.inl ⟨m, h, hm⟩
          · exact Or.inr ⟨m, h, hm⟩
        rcases hu_mem with ⟨m, hev, hm⟩ | ⟨m, hodd, hm⟩
        · exact Or.inl ⟨⟨m, hev, hm⟩, ⟨m + 1, hev.add_one, u.1, hm, huv⟩⟩
        · exact Or.inr ⟨⟨m, hodd, hm⟩, ⟨m + 1, hodd.add_one, u.1, hm, huv⟩⟩
    have hX_card : st.countP (fun p => p.1) = Nat.card X := by
      rw [list_countP_eq_card_fin]
      have : Fintype X := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun (j : Fin st.length) (hj : j ∈ _) =>
          let j' : Fin vs.length := ⟨j.val, by rw [← hst_len]; exact j.isLt⟩
          have hj1 : (st[j'.val]'(by rw [hst_len]; exact j'.isLt)).1 = true := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
          have hmemC : G.vertexEquiv j' ∈ C.supp := (hreach_iff j').1 (by simp [hj1])
          (⟨⟨G.vertexEquiv j', hmemC⟩, (hspec j').1.1 hj1⟩ : X))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq => by
          have h1 : G.vertexEquiv ⟨j₁.val, by rw [← hst_len]; exact j₁.isLt⟩ =
              G.vertexEquiv ⟨j₂.val, by rw [← hst_len]; exact j₂.isLt⟩ :=
            congrArg (fun x : X => x.1.1) heq
          exact Fin.ext (show j₁.val = j₂.val from
            congrArg (Fin.val : Fin vs.length → ℕ) (G.vertexEquiv.injective h1)))
        (fun ⟨⟨u, hu⟩, hX⟩ _ => by
          let j : Fin vs.length := G.vertexEquiv.symm u
          have hj : G.vertexEquiv j = u := G.vertexEquiv.apply_symm_apply u
          refine ⟨⟨j.val, by rw [hst_len]; exact j.isLt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hspec j).1.2 (hj.symm ▸ hX)
          · apply Subtype.ext
            apply Subtype.ext
            exact hj)
    have hY_card : st.countP (fun p => p.2) = Nat.card Y := by
      rw [list_countP_eq_card_fin]
      have : Fintype Y := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun (j : Fin st.length) (hj : j ∈ _) =>
          let j' : Fin vs.length := ⟨j.val, by rw [← hst_len]; exact j.isLt⟩
          have hj2 : (st[j'.val]'(by rw [hst_len]; exact j'.isLt)).2 = true := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
          have hmemC : G.vertexEquiv j' ∈ C.supp := (hreach_iff j').1 (by simp [hj2])
          (⟨⟨G.vertexEquiv j', hmemC⟩, (hspec j').2.1 hj2⟩ : Y))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq => by
          have h1 : G.vertexEquiv ⟨j₁.val, by rw [← hst_len]; exact j₁.isLt⟩ =
              G.vertexEquiv ⟨j₂.val, by rw [← hst_len]; exact j₂.isLt⟩ :=
            congrArg (fun x : Y => x.1.1) heq
          exact Fin.ext (show j₁.val = j₂.val from
            congrArg (Fin.val : Fin vs.length → ℕ) (G.vertexEquiv.injective h1)))
        (fun ⟨⟨u, hu⟩, hY⟩ _ => by
          let j : Fin vs.length := G.vertexEquiv.symm u
          have hj : G.vertexEquiv j = u := G.vertexEquiv.apply_symm_apply u
          refine ⟨⟨j.val, by rw [hst_len]; exact j.isLt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hspec j).2.2 (hj.symm ▸ hY)
          · apply Subtype.ext
            apply Subtype.ext
            exact hj)
    rw [hbip_flag, hcomp_card, hX_card, hY_card]
    exact (hP'.1 hXY).symm
  · have hflag_false : st.all (fun p => !(p.1 && p.2)) = false :=
      Bool.eq_false_iff.2 hbip_flag
    have hnbip : ¬(LG.induce C.supp).IsBipartite := by
      intro ⟨X, Y, hXY⟩
      have hbad : ∃ j : Fin vs.length,
          (st[j.val]'(by rw [hst_len]; exact j.isLt)).1 = true ∧
          (st[j.val]'(by rw [hst_len]; exact j.isLt)).2 = true := by
        have hnot_all : ¬∀ p ∈ st, !(p.1 && p.2) = true := fun hall =>
          hbip_flag (List.all_eq_true.2 hall)
        push Not at hnot_all
        obtain ⟨p, hp_mem, hp_bad⟩ := hnot_all
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp_mem
        have hk' : k < vs.length := by rwa [hst_len] at hk
        refine ⟨⟨k, hk'⟩, ?_⟩
        cases h1 : (st[k]'hk).1 <;> cases h2 : (st[k]'hk).2 <;> simp_all
      obtain ⟨j, hj1, hj2⟩ := hbad
      obtain ⟨m₁, hev, hw₁⟩ := (hspec j).1.1 hj1
      obtain ⟨m₂, hodd, hw₂⟩ := (hspec j).2.1 hj2
      have hsC : s ∈ C.supp := rfl
      have hwalk_side : ∀ (m : ℕ) (v : {v // v ∈ G.vertices}) (hv : v ∈ C.supp),
          HasWalkLen LG m s v →
          (Even m → (⟨s, hsC⟩ ∈ X ↔ ⟨v, hv⟩ ∈ X)) ∧
          (Odd m → (⟨s, hsC⟩ ∈ X ↔ ⟨v, hv⟩ ∈ Y)) := by
        intro m
        induction m with
        | zero =>
          intro v hv hw
          rw [HasWalkLen] at hw
          subst hw
          exact ⟨fun _ => Iff.rfl, fun h => False.elim (Nat.not_odd_zero h)⟩
        | succ m ih =>
          intro v hv ⟨w, hw_walk, hwv⟩
          have hwC : w ∈ C.supp := by
            have hsw : LG.Reachable s w := reachable_iff_exists_hasWalkLen.2 ⟨m, hw_walk⟩
            change LG.connectedComponentMk w = LG.connectedComponentMk s
            exact (SimpleGraph.ConnectedComponent.eq.2 hsw.symm)
          have hih := ih w hwC hw_walk
          have hstep := hXY.mem_of_adj (u := ⟨w, hwC⟩) (v := ⟨v, hv⟩) hwv
          have hdisj := hXY.disjoint
          constructor
          · intro hev'
            have hodd' : Odd m := by
              rw [Nat.even_add_one, Nat.not_even_iff_odd] at hev'
              exact hev'
            have h2 := hih.2 hodd'
            rcases hstep with ⟨hwX, hvY⟩ | ⟨hwY, hvX⟩
            · have hw_nY : ⟨w, hwC⟩ ∉ Y := Set.disjoint_left.mp hdisj hwX
              have hv_nX : ⟨v, hv⟩ ∉ X := Set.disjoint_right.mp hdisj hvY
              exact iff_of_false (fun h => hw_nY (h2.1 h)) hv_nX
            · exact iff_of_true (h2.2 hwY) hvX
          · intro hodd'
            have hev' : Even m := by
              rw [Nat.odd_add_one, Nat.not_odd_iff_even] at hodd'
              exact hodd'
            have h1 := hih.1 hev'
            rcases hstep with ⟨hwX, hvY⟩ | ⟨hwY, hvX⟩
            · exact iff_of_true (h1.2 hwX) hvY
            · have hw_nX : ⟨w, hwC⟩ ∉ X := Set.disjoint_right.mp hdisj hwY
              have hv_nY : ⟨v, hv⟩ ∉ Y := Set.disjoint_left.mp hdisj hvX
              exact iff_of_false (fun h => hw_nX (h1.1 h)) hv_nY
      have hjC : G.vertexEquiv j ∈ C.supp := (hreach_iff j).1 (by simp [hj1])
      have h1 := (hwalk_side m₁ (G.vertexEquiv j) hjC hw₁).1 hev
      have h2 := (hwalk_side m₂ (G.vertexEquiv j) hjC hw₂).2 hodd
      have hs_union : (⟨s, hsC⟩ : C.supp) ∈ X ∪ Y := by rw [hXY.union_eq]; trivial
      rcases hs_union with hsX | hsY
      · exact Set.disjoint_left.mp hXY.disjoint (h1.1 hsX) (h2.1 hsX)
      · have hs_nX : (⟨s, hsC⟩ : C.supp) ∉ X := Set.disjoint_right.mp hXY.disjoint hsY
        have hj_nX : (⟨G.vertexEquiv j, hjC⟩ : C.supp) ∉ X := fun h => hs_nX (h1.2 h)
        have hj_nY : (⟨G.vertexEquiv j, hjC⟩ : C.supp) ∉ Y := fun h => hs_nX (h2.2 h)
        have hj_union : (⟨G.vertexEquiv j, hjC⟩ : C.supp) ∈ X ∪ Y := by rw [hXY.union_eq]; trivial
        exact hj_union.elim hj_nX hj_nY
    rw [hflag_false, hcomp_card]
    have hcomp_eq : P.componentSum (Nat.card C.supp) (st.countP fun p => p.1)
        (st.countP fun p => p.2) false = P.componentSum (Nat.card C.supp) 0 0 false := by
      simp [TractableProfile.componentSum]
    rw [hcomp_eq]
    exact (hP'.2 hnbip).symm

/-- **Exactness of `TractableProfile.evalGraph`**: on every `Cslib.Complexity.Graph`, the
executable evaluator computes the exact homomorphism count `#Hom(graphToLoopedGraph G, H)` for
any tractable target `H` with profile `P`. -/
theorem TractableProfile.evalGraph_eq_homCount [Finite W] {H : LoopedGraph W}
    {P : TractableProfile} (hP : H.HasTractableProfile P) (G : Cslib.Complexity.Graph) :
    P.evalGraph G = homCount (graphToLoopedGraph G) H := by
  classical
  let LG := graphToLoopedGraph G
  let vs := G.distinctVertices
  have : Fintype LG.ConnectedComponent := Fintype.ofFinite _
  rw [homCount_eq_prod_components LG H]
  let term (i : Fin vs.length) : ℕ :=
    let st := parityReach G vs (vs.getD i.val 0)
    if (st.take i.val).any fun p => p.1 || p.2 then 1
    else P.componentSum
      (st.countP fun p => p.1 || p.2)
      (st.countP fun p => p.1)
      (st.countP fun p => p.2)
      (st.all fun p => !(p.1 && p.2))
  have hprod_range : P.evalGraph G = ∏ i : Fin vs.length, term i := by
    have hlist : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, Fin.prod_univ_castSucc]
        rfl
    exact hlist vs.length _
  rw [hprod_range]
  let isCanon (i : Fin vs.length) : Prop :=
    ∀ j : Fin vs.length,
      LG.connectedComponentMk (G.vertexEquiv j) = LG.connectedComponentMk (G.vertexEquiv i) →
        i.val ≤ j.val
  have hcanon_iff : ∀ i : Fin vs.length,
      ((parityReach G vs (vs.getD i.val 0)).take i.val).any (fun p => p.1 || p.2) = false ↔
        isCanon i := by
    intro i
    let st := parityReach G vs (vs.getD i.val 0)
    have hst_len : st.length = vs.length := length_parityStep_iterate G vs _ _
    have hspec := parityReach_spec G i
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    constructor
    · intro hno j hj
      by_contra hlt
      push Not at hlt
      apply hno
      have hj_lt : j.val < (st.take i.val).length := by
        rw [List.length_take, hst_len]
        omega
      refine ⟨(st.take i.val)[j.val]'hj_lt, List.getElem_mem hj_lt, ?_⟩
      rw [List.getElem_take]
      rw [Bool.or_eq_true, (hspec j).1, (hspec j).2]
      have hreach : LG.Reachable (G.vertexEquiv i) (G.vertexEquiv j) := by
        rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm] at hj
        exact hj
      obtain ⟨m, hm⟩ := reachable_iff_exists_hasWalkLen.1 hreach
      rcases Nat.even_or_odd m with h | h
      · exact Or.inl ⟨m, h, hm⟩
      · exact Or.inr ⟨m, h, hm⟩
    · rintro hc ⟨p, hp_mem, hp_true⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp_mem
      have hk_i : k < i.val := by
        rw [List.length_take, hst_len] at hk
        omega
      have hk_vs : k < vs.length := lt_trans hk_i i.isLt
      let j : Fin vs.length := ⟨k, hk_vs⟩
      rw [List.getElem_take] at hp_true
      rw [Bool.or_eq_true, (hspec j).1, (hspec j).2] at hp_true
      have hreach : LG.Reachable (G.vertexEquiv i) (G.vertexEquiv j) := by
        rw [reachable_iff_exists_hasWalkLen]
        rcases hp_true with ⟨m, _, hm⟩ | ⟨m, _, hm⟩ <;> exact ⟨m, hm⟩
      have hcomp : LG.connectedComponentMk (G.vertexEquiv j) =
          LG.connectedComponentMk (G.vertexEquiv i) :=
        SimpleGraph.ConnectedComponent.eq.2 hreach.symm
      have hle := hc j hcomp
      dsimp only [j] at hle
      omega
  have hprod_filter :
      ∏ i : Fin vs.length, term i =
        ∏ i ∈ Finset.univ.filter (fun i : Fin vs.length => isCanon i),
          homCount (LG.induce (LG.connectedComponentMk (G.vertexEquiv i)).supp) H := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin vs.length => isCanon i)]
    have hnot : ∏ i ∈ Finset.univ.filter (fun i : Fin vs.length => ¬isCanon i), term i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have htrue : ((parityReach G vs (vs.getD i.val 0)).take i.val).any
          (fun p => p.1 || p.2) = true := by
        cases h : ((parityReach G vs (vs.getD i.val 0)).take i.val).any (fun p => p.1 || p.2)
        · exact False.elim (hi ((hcanon_iff i).1 h))
        · rfl
      simp only [term, htrue, ↓reduceIte]
    rw [hnot, mul_one]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hfalse : ((parityReach G vs (vs.getD i.val 0)).take i.val).any
        (fun p => p.1 || p.2) = false := (hcanon_iff i).2 hi
    simp only [term, hfalse, Bool.false_eq_true, ↓reduceIte]
    exact evalGraph_component_eq hP G i
  rw [hprod_filter]
  refine Finset.prod_bij (fun i _ => LG.connectedComponentMk (G.vertexEquiv i))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 := hi₁ i₂ heq.symm
      have h2 := hi₂ i₁ heq
      exact Fin.ext (by omega))
    (fun C _ => by
      let S : Finset (Fin vs.length) :=
        Finset.univ.filter fun j => LG.connectedComponentMk (G.vertexEquiv j) = C
      have hS_ne : S.Nonempty := by
        obtain ⟨u, hu⟩ := C.nonempty_supp
        refine ⟨G.vertexEquiv.symm u, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact hu
      let i := S.min' hS_ne
      have hiS : i ∈ S := Finset.min'_mem S hS_ne
      have hiC : LG.connectedComponentMk (G.vertexEquiv i) = C := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hiS
      refine ⟨i, ?_, hiC⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj.trans hiC
      exact Finset.min'_le S j hjS)
    (fun _ _ => rfl)

private theorem computableInPolyTime_loopedAdjBool :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => loopedAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair Cslib.Complexity.encGraph encNat) encNat) encBool := by
  unfold loopedAdjBool
  fun_prop

private theorem computableInPolyTime_parityInit :
    ComputableInPolyTime
      (fun p : List ℕ × ℕ => parityInit p.1 p.2)
      (encPair (encList encNat) encNat) (encList (encPair encBool encBool)) := by
  unfold parityInit
  have hbody : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ => (decide (q.2 = q.1.2), false))
      (encPair (encPair (encList encNat) encNat) encNat) (encPair encBool encBool) := by
    fun_prop
  exact ComputableInPolyTime.mapWithInput (fst _ _) hbody

private theorem computableInPolyTime_parityStep :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool) =>
        parityStep p.1.1 p.1.2 p.2)
      (encPair (encPair Cslib.Complexity.encGraph (encList encNat))
        (encList (encPair encBool encBool)))
      (encList (encPair encBool encBool)) := by
  let encP := encPair Cslib.Complexity.encGraph (encList encNat)
  let encSt := encList (encPair encBool encBool)
  let encVP := encPair encNat (encPair encBool encBool)
  have hpaired : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool) => p.1.2.zip p.2)
      (encPair encP encSt) (encList encVP) := by
    fun_prop
  have hadjArg : ComputableInPolyTime
      (fun r : (((Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool)) ×
          (ℕ × (Bool × Bool))) × (ℕ × (Bool × Bool)) =>
        ((r.1.1.1.1, r.2.1), r.1.2.1))
      (encPair (encPair (encPair encP encSt) encVP) encVP)
      (encPair (encPair Cslib.Complexity.encGraph encNat) encNat) := by
    fun_prop
  have hadj : ComputableInPolyTime
      (fun r : (((Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool)) ×
          (ℕ × (Bool × Bool))) × (ℕ × (Bool × Bool)) =>
        loopedAdjBool r.1.1.1.1 r.2.1 r.1.2.1)
      (encPair (encPair (encPair encP encSt) encVP) encVP) encBool :=
    computableInPolyTime_loopedAdjBool.comp hadjArg
  have hany_odd : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool)) × (ℕ × (Bool × Bool)) =>
        (q.1.1.2.zip q.1.2).any fun up => up.2.2 && loopedAdjBool q.1.1.1 up.1 q.2.1)
      (encPair (encPair encP encSt) encVP) encBool :=
    ComputableInPolyTime.anyWithInput (hpaired.comp (fst _ _)) (by fun_prop)
  have hany_even : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool)) × (ℕ × (Bool × Bool)) =>
        (q.1.1.2.zip q.1.2).any fun up => up.2.1 && loopedAdjBool q.1.1.1 up.1 q.2.1)
      (encPair (encPair encP encSt) encVP) encBool :=
    ComputableInPolyTime.anyWithInput (hpaired.comp (fst _ _)) (by fun_prop)
  have hbody : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List (Bool × Bool)) × (ℕ × (Bool × Bool)) =>
        (q.2.2.1 || (q.1.1.2.zip q.1.2).any (fun up => up.2.2 && loopedAdjBool q.1.1.1 up.1 q.2.1),
         q.2.2.2 || (q.1.1.2.zip q.1.2).any (fun up => up.2.1 && loopedAdjBool q.1.1.1 up.1 q.2.1)))
      (encPair (encPair encP encSt) encVP) (encPair encBool encBool) := by
    fun_prop
  exact ComputableInPolyTime.mapWithInput hpaired hbody

private theorem length_encList_boolPair (st : List (Bool × Bool)) :
    (encList (encPair encBool encBool) st).length = 9 * st.length := by
  rw [length_encList]
  induction st with
  | nil => simp
  | cons p st ih =>
    simp only [List.map_cons, List.sum_cons, length_encPair, encBool_apply, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem computableInPolyTime_parityReach :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => parityReach p.1 p.1.distinctVertices p.2)
      (encPair Cslib.Complexity.encGraph encNat) (encList (encPair encBool encBool)) := by
  have hv := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hpar : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (p.1, p.1.distinctVertices))
      (encPair Cslib.Complexity.encGraph encNat)
      (encPair Cslib.Complexity.encGraph (encList encNat)) := by
    fun_prop
  have hcount : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => 2 * p.1.distinctVertices.length)
      (encPair Cslib.Complexity.encGraph encNat) encUnary := by
    fun_prop
  have hinitArg : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (p.1.distinctVertices, p.2))
      (encPair Cslib.Complexity.encGraph encNat) (encPair (encList encNat) encNat) := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => parityInit p.1.distinctVertices p.2)
      (encPair Cslib.Complexity.encGraph encNat) (encList (encPair encBool encBool)) :=
    computableInPolyTime_parityInit.comp hinitArg
  have hbound : PolyBounded
      (fun p : Cslib.Complexity.Graph × ℕ => (encPair Cslib.Complexity.encGraph encNat p).length)
      (fun p => 9 * p.1.distinctVertices.length) := by
    refine ⟨fun n => 9 * n, by fun_prop, fun p => ?_⟩
    have h1 : p.1.distinctVertices.length ≤ (Cslib.Complexity.encGraph p.1).length :=
      Cslib.Complexity.Graph.length_distinctVertices_le p.1
    have h2 : (Cslib.Complexity.encGraph p.1).length ≤
        (encPair Cslib.Complexity.encGraph encNat p).length := by
      rw [length_encPair]
      omega
    dsimp only
    omega
  refine ComputableInPolyTime.iterateWith
    (step := fun q st => parityStep q.1 q.2 st)
    hpar hcount hinit computableInPolyTime_parityStep hbound ?_
  intro p k _
  rw [length_encList_boolPair, length_parityStep_iterate]

private theorem computableInPolyTime_componentSum (P : TractableProfile) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool => P.componentSum q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encNat := by
  let encQ := encPair (encPair (encPair encUnary encUnary) encUnary) encBool
  have hrefl : ∀ R : List ℕ, ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool => (R.map fun r => r ^ q.1.1.1).sum) encQ encNat := by
    intro R
    induction R with
    | nil =>
      simpa only [List.map_nil, List.sum_nil] using ComputableInPolyTime.const 0
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpow : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × Bool => r ^ q.1.1.1) encQ encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const r) (by fun_prop)
      exact ComputableInPolyTime.binary_add' hpow ih
  have hbip : ∀ B : List (ℕ × ℕ), ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool =>
        (B.map fun ab => ab.1 ^ q.1.1.2 * ab.2 ^ q.1.2 + ab.2 ^ q.1.1.2 * ab.1 ^ q.1.2).sum)
      encQ encNat := by
    intro B
    induction B with
    | nil =>
      simpa only [List.map_nil, List.sum_nil] using ComputableInPolyTime.const 0
    | cons ab bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × Bool => ab.1 ^ q.1.1.2) encQ encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const ab.1) (by fun_prop)
      have h2 : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × Bool => ab.2 ^ q.1.2) encQ encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const ab.2) (by fun_prop)
      have h3 : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × Bool => ab.2 ^ q.1.1.2) encQ encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const ab.2) (by fun_prop)
      have h4 : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × Bool => ab.1 ^ q.1.2) encQ encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const ab.1) (by fun_prop)
      have hterm := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' h1 h2) (ComputableInPolyTime.binary_mul' h3 h4)
      exact ComputableInPolyTime.binary_add' hterm ih
  unfold TractableProfile.componentSum
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool =>
        if q.2 then
          (P.bipartiteSizes.map fun ab =>
            ab.1 ^ q.1.1.2 * ab.2 ^ q.1.2 + ab.2 ^ q.1.1.2 * ab.1 ^ q.1.2).sum
        else 0) encQ encNat :=
    ComputableInPolyTime.ite (snd _ _) (hbip P.bipartiteSizes) (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.binary_add' (hrefl P.reflexiveSizes) hcond

private def evalState (P : TractableProfile) (st : List (Bool × Bool)) (i : ℕ) : ℕ :=
  if (st.take i).any fun q => q.1 || q.2 then 1
  else P.componentSum
    (st.countP fun q => q.1 || q.2)
    (st.countP fun q => q.1)
    (st.countP fun q => q.2)
    (st.all fun q => !(q.1 && q.2))

private theorem computableInPolyTime_evalState (P : TractableProfile) :
    ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => evalState P p.1 p.2)
      (encPair (encList (encPair encBool encBool)) encUnary) encNat := by
  let encSt := encList (encPair encBool encBool)
  have htake : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => p.1.take p.2)
      (encPair encSt encUnary) encSt :=
    ComputableInPolyTime.listTakeWithInput (fst _ _) (snd _ _)
  have hskip : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => (p.1.take p.2).any fun q => q.1 || q.2)
      (encPair encSt encUnary) encBool :=
    ComputableInPolyTime.anyWithInput htake (by fun_prop)
  have hcompSize : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => p.1.countP fun q => q.1 || q.2)
      (encPair encSt encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (fst _ _) (by fun_prop)
  have hevenSize : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => p.1.countP fun q => q.1)
      (encPair encSt encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (fst _ _) (by fun_prop)
  have hoddSize : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => p.1.countP fun q => q.2)
      (encPair encSt encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (fst _ _) (by fun_prop)
  have hisBip : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ => p.1.all fun q => !(q.1 && q.2))
      (encPair encSt encUnary) encBool :=
    ComputableInPolyTime.allWithInput (fst _ _) (by fun_prop)
  have hval : ComputableInPolyTime
      (fun p : List (Bool × Bool) × ℕ =>
        P.componentSum
          (p.1.countP fun q => q.1 || q.2)
          (p.1.countP fun q => q.1)
          (p.1.countP fun q => q.2)
          (p.1.all fun q => !(q.1 && q.2)))
      (encPair encSt encUnary) encNat :=
    (computableInPolyTime_componentSum P).comp
      (((hcompSize.prod hevenSize).prod hoddSize).prod hisBip)
  exact ComputableInPolyTime.ite hskip (ComputableInPolyTime.const 1) hval

/-- **Polynomial-time computability of `TractableProfile.evalGraph`** for every fixed tractable
profile `P`. -/
theorem TractableProfile.computableInPolyTime_evalGraph (P : TractableProfile) :
    ComputableInPolyTime P.evalGraph Cslib.Complexity.encGraph encNat := by
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hrange : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      List.range G.distinctVertices.length) Cslib.Complexity.encGraph (encList encUnary) := by
    fun_prop
  have hgetArg : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (p.1.distinctVertices, p.2))
      (encPair Cslib.Complexity.encGraph encUnary) (encPair (encList encNat) encUnary) := by
    fun_prop
  have hget : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.getD p.2 0)
      (encPair Cslib.Complexity.encGraph encUnary) encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) 0).comp hgetArg
  have hst : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        parityReach p.1 p.1.distinctVertices (p.1.distinctVertices.getD p.2 0))
      (encPair Cslib.Complexity.encGraph encUnary) (encList (encPair encBool encBool)) :=
    computableInPolyTime_parityReach.comp ((fst _ _).prod hget)
  have hterm : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        evalState P (parityReach p.1 p.1.distinctVertices (p.1.distinctVertices.getD p.2 0)) p.2)
      (encPair Cslib.Complexity.encGraph encUnary) encNat :=
    (computableInPolyTime_evalState P).comp (hst.prod (snd _ _))
  have hlist : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).map fun i =>
          evalState P (parityReach G G.distinctVertices (G.distinctVertices.getD i 0)) i)
      Cslib.Complexity.encGraph (encList encNat) :=
    ComputableInPolyTime.mapWithInput hrange hterm
  have hprod := ComputableInPolyTime.binary_prod.comp hlist
  have heq : P.evalGraph = fun G : Cslib.Complexity.Graph =>
      ((List.range G.distinctVertices.length).map fun i =>
        evalState P (parityReach G G.distinctVertices (G.distinctVertices.getD i 0)) i).prod := by
    funext G
    rfl
  rw [heq]
  exact hprod

/-- **Polynomial-time computability of `#Hom(-, H)` on looped graphs** for every finite tractable
target graph `H`. -/
theorem computableInPolyTime_homCount_of_isTractableTarget [Finite W] {H : LoopedGraph W}
    (hH : H.IsTractableTarget) :
    ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => homCount (graphToLoopedGraph G) H)
      Cslib.Complexity.encGraph encNat := by
  obtain ⟨P, hP⟩ := exists_hasTractableProfile hH
  have heq : (fun G : Cslib.Complexity.Graph => homCount (graphToLoopedGraph G) H) =
      P.evalGraph := funext fun G => (P.evalGraph_eq_homCount hP G).symm
  rw [heq]
  exact P.computableInPolyTime_evalGraph

/-- **Polynomial-time computability of `#Hom(-, H)` on simple (unlooped) graphs** for every finite
tractable target graph `H`. -/
theorem computableInPolyTime_homCount_simple_of_isTractableTarget [Finite W] {H : LoopedGraph W}
    (hH : H.IsTractableTarget) :
    ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => homCount (ofSimpleGraph G.induced) H)
      Cslib.Complexity.encGraph encNat := by
  have hstrip : ComputableInPolyTime stripSelfLoops
      Cslib.Complexity.encGraph Cslib.Complexity.encGraph := by
    unfold stripSelfLoops
    have hfilt : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph => G.edges.filter fun e => decide (e.1 ≠ e.2))
        Cslib.Complexity.encGraph (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.filterWithInput (by fun_prop) (by fun_prop)
    fun_prop
  have heq : (fun G : Cslib.Complexity.Graph => homCount (ofSimpleGraph G.induced) H) =
      fun G => homCount (graphToLoopedGraph (stripSelfLoops G)) H :=
    funext fun G => congrArg (fun X => homCount X H) (graphToLoopedGraph_stripSelfLoops G).symm
  rw [heq]
  exact (computableInPolyTime_homCount_of_isTractableTarget hH).comp hstrip

end PolyTimeAlgorithm

/-! ### Closure properties and concrete non-vacuity examples -/

/-- Every complete reflexive graph is a tractable target. -/
theorem isTractableTarget_completeReflexive (W : Type*) :
    (completeReflexive W).IsTractableTarget :=
  isTractableTarget_of_isRectangular fun _ _ _ _ _ _ _ => trivial

/-- Every complete unlooped bipartite graph is a tractable target. -/
theorem isTractableTarget_completeBipartite (A B : Type*) :
    (completeBipartite A B).IsTractableTarget := by
  refine isTractableTarget_of_isRectangular fun u₀ u₁ w₀ w₁ h00 h01 h10 => ?_
  cases u₀ <;> cases u₁ <;> cases w₀ <;> cases w₁ <;>
    simp_all [completeBipartite]

/-- Tractable targets are closed under disjoint union. -/
theorem isTractableTarget_sum {H₁ : LoopedGraph U} {H₂ : LoopedGraph V}
    (h₁ : H₁.IsTractableTarget) (h₂ : H₂.IsTractableTarget) :
    (H₁.sum H₂).IsTractableTarget := by
  rw [isTractableTarget_iff_isRectangular] at h₁ h₂ ⊢
  intro u₀ u₁ w₀ w₁ h00 h01 h10
  cases u₀ <;> cases u₁ <;> cases w₀ <;> cases w₁
  · exact h₁ h00 h01 h10
  · exact False.elim h01
  · exact False.elim h00
  · exact False.elim h00
  · exact False.elim h10
  · exact False.elim h01
  · exact False.elim h00
  · exact False.elim h00
  · exact False.elim h00
  · exact False.elim h00
  · exact False.elim h01
  · exact False.elim h10
  · exact False.elim h00
  · exact False.elim h00
  · exact False.elim h01
  · exact h₂ h00 h01 h10

/-- A concrete mixed tractable target `K_2° ⊕ K_{2, 3}` combining a complete reflexive component
and a complete unlooped bipartite component. -/
theorem isTractableTarget_mixed_example :
    ((completeReflexive (Fin 2)).sum (completeBipartite (Fin 2) (Fin 3))).IsTractableTarget :=
  isTractableTarget_sum (isTractableTarget_completeReflexive _)
    (isTractableTarget_completeBipartite _ _)

/-- The hard-core target `H_IS` is not tractable and exhibits a `BisGadget`, `H_IS` obstruction,
and non-degenerate 2-walk block. -/
theorem not_isTractableTarget_hardCoreTarget : ¬hardCoreTarget.IsTractableTarget := by
  rw [isTractableTarget_iff_isRectangular, isRectangular_iff_isEmpty_bisGadget, not_isEmpty_iff]
  exact ⟨⟨false, true, false, true, by simp [hardCoreTarget], by simp [hardCoreTarget],
    by simp [hardCoreTarget], by simp [hardCoreTarget]⟩⟩

/-- The reflexive 3-vertex path `P_3°` is not tractable. -/
theorem not_isTractableTarget_reflexivePath3 : ¬reflexivePath3.IsTractableTarget := by
  rw [isTractableTarget_iff_isRectangular, isRectangular_iff_isEmpty_bisGadget, not_isEmpty_iff]
  exact ⟨⟨1, 0, 1, 2, by decide, by decide, by decide, by decide⟩⟩

/-- The unlooped triangle `K_3` is not tractable. -/
theorem not_isTractableTarget_triangle : ¬triangle.IsTractableTarget := by
  rw [isTractableTarget_iff_isRectangular, isRectangular_iff_isEmpty_bisGadget, not_isEmpty_iff]
  exact ⟨⟨0, 1, 2, 1, by decide, by decide, by decide, by decide⟩⟩

/-- The unlooped 4-vertex path `P_4` is not tractable. -/
theorem not_isTractableTarget_path4 : ¬path4.IsTractableTarget := by
  rw [isTractableTarget_iff_isRectangular, isRectangular_iff_isEmpty_bisGadget, not_isEmpty_iff]
  exact ⟨⟨2, 0, 1, 3, by decide, by decide, by decide, by decide⟩⟩

/-- Concrete non-vacuity witnesses for the 2-walk non-degeneracy condition on all four minimal
hard obstructions. -/
theorem hasNonDegenerateTwoWalkBlock_obstructions :
    hardCoreTarget.HasNonDegenerateTwoWalkBlock ∧
    reflexivePath3.HasNonDegenerateTwoWalkBlock ∧
    triangle.HasNonDegenerateTwoWalkBlock ∧
    path4.HasNonDegenerateTwoWalkBlock := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isTractableTarget_iff_not_hasNonDegenerateTwoWalkBlock _).not.1
      not_isTractableTarget_hardCoreTarget |> not_not.1
  · exact (isTractableTarget_iff_not_hasNonDegenerateTwoWalkBlock _).not.1
      not_isTractableTarget_reflexivePath3 |> not_not.1
  · exact (isTractableTarget_iff_not_hasNonDegenerateTwoWalkBlock _).not.1
      not_isTractableTarget_triangle |> not_not.1
  · exact (isTractableTarget_iff_not_hasNonDegenerateTwoWalkBlock _).not.1
      not_isTractableTarget_path4 |> not_not.1

/-- The single unlooped edge `K_2` on `Fin 2`. -/
@[expose] def edgeGraph : LoopedGraph (Fin 2) :=
  ofSimpleGraph (⊤ : SimpleGraph (Fin 2))

instance : DecidableRel edgeGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

private theorem connected_edgeGraph : edgeGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · rw [h]
  · exact SimpleGraph.Adj.reachable (by simp [edgeGraph, h])

private theorem isBipartiteWith_edgeGraph :
    edgeGraph.IsBipartiteWith ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) := by
  refine ⟨by simp, ?_, ?_⟩
  · ext x
    fin_cases x <;> simp
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [edgeGraph]

/-- `#Hom(K_2, K_k°) = k ^ 2`. -/
theorem homCount_edgeGraph_completeReflexive (k : ℕ) :
    homCount edgeGraph (completeReflexive (Fin k)) = k ^ 2 := by
  rw [homCount_of_isCompleteReflexive edgeGraph (fun _ _ => trivial),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

/-- `#Hom(K_2, K_{a, b}) = 2 * a * b`. -/
theorem homCount_edgeGraph_completeBipartite (a b : ℕ) :
    homCount edgeGraph (completeBipartite (Fin a) (Fin b)) = 2 * a * b := by
  have hbip : (completeBipartite (Fin a) (Fin b)).IsCompleteUnloopedBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, h⟩
      exact Sum.inr_ne_inl h
    · ext x
      cases x <;> simp
    · rintro (x | x) (y | y) <;> simp [completeBipartite]
  rw [homCount_of_isCompleteUnloopedBipartiteWith connected_edgeGraph isBipartiteWith_edgeGraph
    hbip]
  have hA : Nat.card (Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b)) = a := by
    rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective Sum.inl_injective,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hB : Nat.card (Set.range (Sum.inr : Fin b → Fin a ⊕ Fin b)) = b := by
    rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective Sum.inr_injective,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hX : Nat.card ({(0 : Fin 2)} : Set (Fin 2)) = 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  have hY : Nat.card ({(1 : Fin 2)} : Set (Fin 2)) = 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [hA, hB, hX, hY]
  ring

/-- `#Hom(K_3, K_{a, b}) = 0`: the triangle admits no homomorphism into any unlooped bipartite
graph. -/
theorem homCount_triangle_completeBipartite (a b : ℕ) :
    homCount triangle (completeBipartite (Fin a) (Fin b)) = 0 := by
  have hntri : ¬triangle.IsBipartite := by
    rw [isBipartite_iff_exists_twoColoring]
    rintro ⟨c, hc⟩
    have h01 : c 0 ≠ c 1 := hc (by decide)
    have h12 : c 1 ≠ c 2 := hc (by decide)
    have h02 : c 0 ≠ c 2 := hc (by decide)
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp_all
  have hbip : (completeBipartite (Fin a) (Fin b)).IsBipartite := by
    rw [isBipartite_iff_exists_twoColoring]
    refine ⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩
    rintro (x | x) (y | y) h <;> simp_all [completeBipartite]
  exact homCount_eq_zero_of_not_isBipartite hntri hbip

/-- `#Hom(K_2, K_2° ⊕ K_{2, 3}) = 2^2 + 2 * 2 * 3 = 16`. -/
theorem homCount_edgeGraph_mixed_example :
    homCount edgeGraph ((completeReflexive (Fin 2)).sum (completeBipartite (Fin 2) (Fin 3))) =
      16 := by
  rw [homCount_sum_right connected_edgeGraph, homCount_edgeGraph_completeReflexive,
    homCount_edgeGraph_completeBipartite]
  rfl

/-- `#Hom(K_2, H_IS) = 3` (matching the 3 independent sets of an edge). -/
theorem homCount_edgeGraph_hardCoreTarget : homCount edgeGraph hardCoreTarget = 3 := by
  rw [homCount_eq_card_filter]
  decide

/-- `#Hom(K_2, P_3°) = 7` (all `9` vertex pairs except `(0, 2)` and `(2, 0)`). -/
theorem homCount_edgeGraph_reflexivePath3 : homCount edgeGraph reflexivePath3 = 7 := by
  rw [homCount_eq_card_filter]
  decide

/-- `#Hom(K_2, K_3) = 6` (the `6` proper 3-colorings of an edge). -/
theorem homCount_edgeGraph_triangle : homCount edgeGraph triangle = 6 := by
  rw [homCount_eq_card_filter]
  decide

/-- Executable evaluation of `TractableProfile.evalGraph` on a 2-component graph consisting of an
unlooped edge `{0, 1}` and a looped isolated vertex `{2}` into `K_2° ⊕ K_{2, 3}`: the edge has
`2 ^ 2 + 2 * 2 * 3 = 16` homomorphisms and the looped vertex has `2 ^ 1 = 2` homomorphisms, giving
`16 * 2 = 32`. -/
theorem evalGraph_mixed_twoComponent_example :
    (TractableProfile.mk [2] [(2, 3)]).evalGraph
      ⟨[0, 1, 2], [(0, 1), (2, 2)]⟩ = 32 := by
  decide

end LoopedGraph

end Cslib.Complexity.Counting
