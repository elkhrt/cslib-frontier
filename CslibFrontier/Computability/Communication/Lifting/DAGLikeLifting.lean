/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DagProtocol
public import CslibFrontier.Computability.Communication.Lifting.ExponentLifting
public import CslibFrontier.Computability.Communication.Lifting.Simulation
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle-DAG Communication Protocols, Semantic Proof Systems, and Lifting

A *rectangle-DAG* (`Cslib.Communication.Lifting.RectangleDAG`) for a two-party search problem
`R : X → Y → O → Prop` is a topologically ordered directed acyclic graph of fan-out at most two
whose nodes are labelled by combinatorial rectangles `A j × B j`. The root rectangle covers the
input domain `U × V`, every internal node's rectangle is covered by the union of its two children's
rectangles, and every leaf rectangle is monochromatic for its output label.

This module develops three interacting parts of DAG-like communication and proof-complexity lifting:

1. **Rectangle-DAGs and DAG-like protocols.** Rectangle-DAGs are sound for search problems and
   bi-directionally equivalent to bounded-communication DAG-like protocols
   (`Cslib.Communication.DagProtocol`): a rectangle-DAG of size `s` induces a DAG-like protocol
   with `s` inner nodes and communication depth at most `4` (`RectangleDAG.toDagProtocol`), while
   a DAG-like protocol with `k` inner nodes and depth `d` yields a rectangle-DAG of size at most
   `(k * 2 ^ d + 1) * 2 ^ (d + 1)` (`RectangleDAG.exists_of_dagProtocol`). A rectangle-DAG of
   structural depth `h` also unfolds into a deterministic tree protocol of depth at most `2 * h`
   (`RectangleDAG.Solves.exists_protocol_of_depth`).

2. **Semantic Resolution and Cutting Planes via subcube and halfspace DAGs.**
   * Semantic Resolution refutations (`IsSemanticResRefutation`) over a variable bipartition
     `V₁ ⊕ V₂` are size- and width-preservingly equivalent both to syntactic Resolution refutations
     (`IsSemanticResRefutation.exists_isProof_width_le`) and to subcube rectangle-DAGs of bounded
     width (`RectangleDAG.IsSubcubeWidth`, `exists_subcubeRectangleDAG_iff_semanticResRefutation`).
   * Semantic Cutting Planes refutations (`IsSemanticCPRefutation`) over `V₁ ⊕ V₂` are
     size-preservingly equivalent to linear halfspace-DAGs (`HalfspaceDAG`, `HalfspaceDAG.IsLinear`,
     `exists_linearHalfspaceDAG_iff_semanticCPRefutation`). Every rectangle-DAG is a range-2
     halfspace-DAG (`RectangleDAG.toHalfspaceDAG`), and conversely every halfspace-DAG whose Alice
     function takes at most `r` values converts via monotone threshold peeling into a rectangle-DAG
     of size at most `s * r * (2 * r + 1) + 1` (`HalfspaceDAG.exists_rectangleDAG_of_range_le`),
     which specializes directly to bounded-coefficient semantic and syntactic Cutting Planes
     refutations.

3. **Query-to-communication lifting for rectangle-DAGs.**
   * **Certificate-width / clause-width lifting for general rectangle-DAGs:** if every answer of a
     search problem `R` on `n` bits requires fixing at least `k` coordinates
     (`HasCertificateWidth`), then every monochromatic rectangle of the index-lifted problem
     `lift R` is exponentially small in `k` (`card_mul_le_of_monochromatic_lift`), forcing every
     general rectangle-DAG solving `lift R` to have size at least `(m / τ) ^ k`
     (`pow_le_size_of_rectangleDAG_hasCertificateWidth`).
   * **Depth-bounded rectangle-DAG lifting:** lifting decision-tree depth bounds to depth bounds on
     general rectangle-DAGs for both the index gadget and low-discrepancy gadgets.
   * **Tree-like rectangle-DAG balancing and lifting:** every tree-like rectangle-DAG
     (`TreeRectangleDAG`) with `L` leaves converts by centroid decomposition into a deterministic
     tree protocol of even depth `2 * d` with `(3 / 2) ^ d ≤ L`
     (`TreeRectangleDAG.Solves.exists_protocol_balanced`). Composing this with deterministic lifting
     converts decision-tree depth bounds, Resolution clause-width lower bounds
     (`¬ φ.RefutableInWidth w`), and Duplicator existential pebble strategies into exponential
     tree-like rectangle-DAG size lower bounds for both the index gadget and low-discrepancy
     gadgets, matched by an explicit upper bound from decision trees.

## Main definitions

* `Cslib.Communication.Lifting.RectangleDAG`, `RectangleDAG.Solves`, `RectangleDAG.depth`:
  fan-out-2 rectangle-DAG protocols for two-party search problems.
* `Cslib.Communication.Lifting.TreeRectangleDAG`, `TreeRectangleDAG.Solves`:
  tree-like rectangle-DAG protocols.
* `Cslib.Communication.Lifting.cnfSearch`, `ineqSearch`, `splitSearch`:
  search problems associated with CNF formulas and linear inequality systems.
* `Cslib.Communication.Lifting.IsSemanticResDerivation`, `IsSemanticResRefutation`,
  `RectangleDAG.IsSubcubeWidth`: semantic Resolution and subcube rectangle-DAGs.
* `Cslib.Communication.Lifting.IsSemanticCPDerivation`, `IsSemanticCPRefutation`,
  `HalfspaceDAG`, `HalfspaceDAG.Solves`, `HalfspaceDAG.IsLinear`:
  semantic Cutting Planes and halfspace-DAGs.
* `Cslib.Communication.Lifting.HasCertificateWidth`: minimum certificate width of a search problem.

## Main results

* `Cslib.Communication.Lifting.RectangleDAG.toDagProtocol`,
  `RectangleDAG.exists_of_dagProtocol`: equivalence of rectangle-DAGs and `DagProtocol`.
* `Cslib.Communication.Lifting.semantic_clause_infer_iff`,
  `IsSemanticResRefutation.exists_isProof_width_le`,
  `exists_subcubeRectangleDAG_iff_semanticResRefutation`:
  equivalence of syntactic Resolution, semantic Resolution, and subcube rectangle-DAGs.
* `Cslib.Communication.Lifting.exists_linearHalfspaceDAG_iff_semanticCPRefutation`,
  `HalfspaceDAG.exists_rectangleDAG_of_range_le`,
  `IsSemanticCPRefutation.exists_rectangleDAG_of_abs_coeff_le`:
  equivalence of semantic Cutting Planes and linear halfspace-DAGs, and conversion of bounded-range
  halfspace-DAGs and bounded-coefficient Cutting Planes refutations to rectangle-DAGs.
* `Cslib.Communication.Lifting.pow_le_size_of_rectangleDAG_hasCertificateWidth`,
  `pow_le_size_of_rectangleDAG_cnf_width`:
  exponential size lower bounds for general rectangle-DAGs from certificate/clause width.
* `Cslib.Communication.Lifting.TreeRectangleDAG.Solves.exists_protocol_balanced`,
  `TreeRectangleDAG.exists_decisionTree_of_solves_lift`,
  `TreeRectangleDAG.pow_width_le_leafCount_of_solves_cnf`,
  `TreeRectangleDAG.pow_width_le_leafCount_of_duplicator`,
  `TreeRectangleDAG.exists_decisionTree_of_solves_discrepancy`:
  centroid balancing and query-to-communication lifting from decision-tree depth and Resolution
  width to tree-like rectangle-DAG size.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Communication Cslib.Logic.PL Probability

/-! ### Part 1: Rectangle-DAG Communication Protocols -/

section RectangleDAGDef

/-- A topologically ordered **rectangle-DAG** with `s` nodes between Alice, holding `x : X`, and
Bob, holding `y : Y`, with answers in `O`. Each node `j : Fin s` carries a combinatorial rectangle
`alice j × bob j` and is either an internal node pointing to two strictly earlier children
`u₁, u₂ : Fin j` or a leaf labelled by an answer `o : O`. -/
structure RectangleDAG (X Y O : Type*) (s : ℕ) where
  /-- Alice's side of the rectangle at node `j`. -/
  alice : Fin s → Set X
  /-- Bob's side of the rectangle at node `j`. -/
  bob : Fin s → Set Y
  /-- Either a pair of strictly earlier children (internal node) or an answer label (leaf). -/
  kind : (j : Fin s) → (Fin j × Fin j) ⊕ O
  /-- The designated root node of the DAG. -/
  root : Fin s

namespace RectangleDAG

variable {X Y O : Type*} {s : ℕ}

/-- A rectangle-DAG **solves** the search problem `R` on `U × V` when the root rectangle covers
`U × V`, every internal node's rectangle is covered by the union of its two children's rectangles,
and every leaf rectangle is monochromatic for its output label. -/
def Solves (G : RectangleDAG X Y O s) (R : X → Y → O → Prop) (U : Set X) (V : Set Y) : Prop :=
  (U ⊆ G.alice G.root ∧ V ⊆ G.bob G.root) ∧
    ∀ j : Fin s,
      match G.kind j with
      | .inl (u₁, u₂) =>
          ∀ x ∈ G.alice j, ∀ y ∈ G.bob j,
            (x ∈ G.alice (Fin.castLE j.isLt.le u₁) ∧ y ∈ G.bob (Fin.castLE j.isLt.le u₁)) ∨
            (x ∈ G.alice (Fin.castLE j.isLt.le u₂) ∧ y ∈ G.bob (Fin.castLE j.isLt.le u₂))
      | .inr o =>
          ∀ x ∈ G.alice j, ∀ y ∈ G.bob j, R x y o

/-- The longest path length from node `j` to a leaf in `G`. -/
def nodeDepth (G : RectangleDAG X Y O s) (j : Fin s) : ℕ :=
  match G.kind j with
  | .inr _ => 0
  | .inl (u₁, u₂) =>
      max (G.nodeDepth (Fin.castLE j.isLt.le u₁))
          (G.nodeDepth (Fin.castLE j.isLt.le u₂)) + 1
termination_by j.val
decreasing_by
  · exact u₁.isLt
  · exact u₂.isLt

/-- The structural depth of `G`: the longest path length from the root to a leaf. -/
def depth (G : RectangleDAG X Y O s) : ℕ :=
  G.nodeDepth G.root

/-- Soundness at any node: every pair in `alice j × bob j` reaches a leaf rectangle labelled by a
valid answer. -/
theorem Solves.exists_leaf {G : RectangleDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hG : G.Solves R U V) :
    ∀ (j : Fin s) {x : X} {y : Y}, x ∈ G.alice j → y ∈ G.bob j →
      ∃ ℓ : Fin s, ∃ o : O, G.kind ℓ = .inr o ∧ x ∈ G.alice ℓ ∧ y ∈ G.bob ℓ ∧ R x y o := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    intro x y hx hy
    have hj := hG.2 j
    cases hk : G.kind j with
    | inr o =>
      rw [hk] at hj
      exact ⟨j, o, hk, hx, hy, hj x hx y hy⟩
    | inl p =>
      rcases p with ⟨u₁, u₂⟩
      rw [hk] at hj
      rcases hj x hx y hy with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
      · exact ih (Fin.castLE j.isLt.le u₁) u₁.isLt hx₁ hy₁
      · exact ih (Fin.castLE j.isLt.le u₂) u₂.isLt hx₂ hy₂

/-- **Soundness of rectangle-DAGs**: every input pair in `U × V` admits a valid answer for `R`. -/
theorem Solves.solves_search {G : RectangleDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hG : G.Solves R U V) {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ V) :
    ∃ o : O, R x y o := by
  obtain ⟨_, o, -, -, -, ho⟩ := hG.exists_leaf G.root (hG.1.1 hx) (hG.1.2 hy)
  exact ⟨o, ho⟩

/-- Every input pair in `U × V` belongs to at least one leaf rectangle of a solving rectangle-DAG.
-/
theorem Solves.cover_by_leaves {G : RectangleDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hG : G.Solves R U V) {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ V) :
    ∃ ℓ : Fin s, ∃ o : O, G.kind ℓ = .inr o ∧ x ∈ G.alice ℓ ∧ y ∈ G.bob ℓ := by
  obtain ⟨ℓ, o, hℓ, hxa, hyb, -⟩ := hG.exists_leaf G.root (hG.1.1 hx) (hG.1.2 hy)
  exact ⟨ℓ, o, hℓ, hxa, hyb⟩

/-- A rectangle-DAG solving `R` on `U × V` solves every weaker relation on smaller domains. -/
theorem Solves.mono {G : RectangleDAG X Y O s} {R R' : X → Y → O → Prop}
    {U U' : Set X} {V V' : Set Y} (hG : G.Solves R U V)
    (hU : U' ⊆ U) (hV : V' ⊆ V) (hR : ∀ x y o, R x y o → R' x y o) :
    G.Solves R' U' V' := by
  refine ⟨⟨hU.trans hG.1.1, hV.trans hG.1.2⟩, fun j => ?_⟩
  have hj := hG.2 j
  cases hk : G.kind j with
  | inl p =>
    rw [hk] at hj
    exact hj
  | inr o =>
    rw [hk] at hj
    exact fun x hx y hy => hR x y o (hj x hx y hy)

/-! #### Equivalence with `Cslib.Communication.DagProtocol` and depth-bounded tree protocols -/

/-- The constant-depth tree protocol at node `j` of a rectangle-DAG: Alice and Bob first verify
membership in `alice j × bob j` (2 bits) and, at an internal node, verify membership in the first
child's rectangle (2 bits) to choose between the two children. -/
private noncomputable def stepProtocol (G : RectangleDAG X Y O s) (j : Fin s) :
    Protocol X Y (Option (Fin j ⊕ O)) :=
  letI : DecidablePred (· ∈ G.alice j) := Classical.decPred _
  letI : DecidablePred (· ∈ G.bob j) := Classical.decPred _
  .alice (fun x => decide (x ∈ G.alice j))
    (.output none)
    (.bob (fun y => decide (y ∈ G.bob j))
      (.output none)
      (match G.kind j with
      | .inr o => .output (some (.inr o))
      | .inl (u₁, u₂) =>
        letI : DecidablePred (· ∈ G.alice (Fin.castLE j.isLt.le u₁)) := Classical.decPred _
        letI : DecidablePred (· ∈ G.bob (Fin.castLE j.isLt.le u₁)) := Classical.decPred _
        .alice (fun x => decide (x ∈ G.alice (Fin.castLE j.isLt.le u₁)))
          (.output (some (.inl u₂)))
          (.bob (fun y => decide (y ∈ G.bob (Fin.castLE j.isLt.le u₁)))
            (.output (some (.inl u₂)))
            (.output (some (.inl u₁))))))

private theorem stepProtocol_depth_le (G : RectangleDAG X Y O s) (j : Fin s) :
    (stepProtocol G j).depth ≤ 4 := by
  unfold stepProtocol
  cases G.kind j with
  | inr o => simp [Protocol.depth]
  | inl p =>
    rcases p with ⟨u₁, u₂⟩
    simp [Protocol.depth]

private theorem stepProtocol_run_ne_none_iff (G : RectangleDAG X Y O s) (j : Fin s) (x : X)
    (y : Y) : (stepProtocol G j).run x y ≠ none ↔ x ∈ G.alice j ∧ y ∈ G.bob j := by
  unfold stepProtocol
  by_cases hx : x ∈ G.alice j
  · by_cases hy : y ∈ G.bob j
    · cases G.kind j with
      | inr o => simp [hx, hy]
      | inl p =>
        rcases p with ⟨u₁, u₂⟩
        by_cases hx₁ : x ∈ G.alice (Fin.castLE j.isLt.le u₁) <;>
          by_cases hy₁ : y ∈ G.bob (Fin.castLE j.isLt.le u₁) <;>
          simp [hx, hy, hx₁, hy₁]
    · simp [hx, hy]
  · simp [hx]

/-- Every rectangle-DAG of size `s` gives a `DagProtocol` with `s` inner nodes and communication
depth at most `4`. -/
noncomputable def toDagProtocol (G : RectangleDAG X Y O s) : DagProtocol X Y O s where
  step := stepProtocol G
  root := .inl G.root

/-- The induced `DagProtocol` has communication depth at most `4`. -/
theorem depth_toDagProtocol_le (G : RectangleDAG X Y O s) : G.toDagProtocol.depth ≤ 4 := by
  unfold DagProtocol.depth
  exact Finset.sup_le fun j _ => stepProtocol_depth_le G j

/-- A solving rectangle-DAG induces a solving `DagProtocol` on the same domain. -/
theorem Solves.toDagProtocol {G : RectangleDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hG : G.Solves R U V) : G.toDagProtocol.Solves R U V := by
  refine ⟨fun x hx y hy => ?_, fun j x _ y _ t ht => ?_⟩
  · simp only [RectangleDAG.toDagProtocol, DagProtocol.consistent_inl]
    exact (stepProtocol_run_ne_none_iff G G.root x y).2 ⟨hG.1.1 hx, hG.1.2 hy⟩
  · change (stepProtocol G j).run x y = some t at ht
    have hmem : x ∈ G.alice j ∧ y ∈ G.bob j :=
      (stepProtocol_run_ne_none_iff G j x y).1 (by simp [ht])
    have hj := hG.2 j
    unfold stepProtocol at ht
    cases hk : G.kind j with
    | inr o =>
      rw [hk] at hj ht
      simp only [Protocol.run_alice, hmem.1, decide_true, Bool.cond_true, Protocol.run_bob,
        hmem.2, Protocol.run_output, Option.some.injEq] at ht
      subst ht
      exact hj x hmem.1 y hmem.2
    | inl p =>
      rcases p with ⟨u₁, u₂⟩
      rw [hk] at hj ht
      simp only [Protocol.run_alice, hmem.1, decide_true, Bool.cond_true, Protocol.run_bob,
        hmem.2] at ht
      by_cases hx₁ : x ∈ G.alice (Fin.castLE j.isLt.le u₁)
      · by_cases hy₁ : y ∈ G.bob (Fin.castLE j.isLt.le u₁)
        · simp only [hx₁, decide_true, Bool.cond_true, hy₁, Protocol.run_output,
            Option.some.injEq] at ht
          subst ht
          simp only [DagProtocol.node_inl, DagProtocol.consistent_inl, RectangleDAG.toDagProtocol]
          exact (stepProtocol_run_ne_none_iff G _ x y).2 ⟨hx₁, hy₁⟩
        · simp only [hx₁, decide_true, Bool.cond_true, hy₁, decide_false, Bool.cond_false,
            Protocol.run_output, Option.some.injEq] at ht
          subst ht
          have h₂ : x ∈ G.alice (Fin.castLE j.isLt.le u₂) ∧
              y ∈ G.bob (Fin.castLE j.isLt.le u₂) :=
            (hj x hmem.1 y hmem.2).resolve_left fun h => hy₁ h.2
          simp only [DagProtocol.node_inl, DagProtocol.consistent_inl, RectangleDAG.toDagProtocol]
          exact (stepProtocol_run_ne_none_iff G _ x y).2 h₂
      · simp only [hx₁, decide_false, Bool.cond_false, Protocol.run_output,
          Option.some.injEq] at ht
        subst ht
        have h₂ : x ∈ G.alice (Fin.castLE j.isLt.le u₂) ∧
            y ∈ G.bob (Fin.castLE j.isLt.le u₂) :=
          (hj x hmem.1 y hmem.2).resolve_left fun h => hx₁ h.1
        simp only [DagProtocol.node_inl, DagProtocol.consistent_inl, RectangleDAG.toDagProtocol]
        exact (stepProtocol_run_ne_none_iff G _ x y).2 h₂

/-- Unfolding a rectangle-DAG from node `j` into a deterministic tree protocol of depth at most
`2 * nodeDepth j`. -/
private noncomputable def unfoldProtocol (G : RectangleDAG X Y O s) (j : Fin s) :
    Protocol X Y O :=
  match G.kind j with
  | .inr o => .output o
  | .inl (u₁, u₂) =>
    letI : DecidablePred (· ∈ G.alice (Fin.castLE j.isLt.le u₁)) := Classical.decPred _
    letI : DecidablePred (· ∈ G.bob (Fin.castLE j.isLt.le u₁)) := Classical.decPred _
    let p₁ := G.unfoldProtocol (Fin.castLE j.isLt.le u₁)
    let p₂ := G.unfoldProtocol (Fin.castLE j.isLt.le u₂)
    .alice (fun x => decide (x ∈ G.alice (Fin.castLE j.isLt.le u₁))) p₂
      (.bob (fun y => decide (y ∈ G.bob (Fin.castLE j.isLt.le u₁))) p₂ p₁)
termination_by j.val
decreasing_by
  · exact u₁.isLt
  · exact u₂.isLt

private theorem unfoldProtocol_depth_le (G : RectangleDAG X Y O s) (j : Fin s) :
    (unfoldProtocol G j).depth ≤ 2 * G.nodeDepth j := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rw [unfoldProtocol, nodeDepth]
    cases hk : G.kind j with
    | inr o => simp
    | inl p =>
      rcases p with ⟨u₁, u₂⟩
      have h₁ := ih (Fin.castLE j.isLt.le u₁) u₁.isLt
      have h₂ := ih (Fin.castLE j.isLt.le u₂) u₂.isLt
      simp only [Protocol.depth_alice, Protocol.depth_bob]
      omega

private theorem unfoldProtocol_solves {G : RectangleDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hG : G.Solves R U V) (j : Fin s) :
    (unfoldProtocol G j).Solves R (G.alice j) (G.bob j) := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    intro x hx y hy
    rw [unfoldProtocol]
    have hj := hG.2 j
    cases hk : G.kind j with
    | inr o =>
      rw [hk] at hj
      exact hj x hx y hy
    | inl p =>
      rcases p with ⟨u₁, u₂⟩
      rw [hk] at hj
      simp only [Protocol.run_alice, Protocol.run_bob]
      by_cases hx₁ : x ∈ G.alice (Fin.castLE j.isLt.le u₁)
      · by_cases hy₁ : y ∈ G.bob (Fin.castLE j.isLt.le u₁)
        · simp only [hx₁, decide_true, Bool.cond_true, hy₁]
          exact ih (Fin.castLE j.isLt.le u₁) u₁.isLt x hx₁ y hy₁
        · simp only [hx₁, decide_true, Bool.cond_true, hy₁, decide_false, Bool.cond_false]
          have h₂ := (hj x hx y hy).resolve_left fun h => hy₁ h.2
          exact ih (Fin.castLE j.isLt.le u₂) u₂.isLt x h₂.1 y h₂.2
      · simp only [hx₁, decide_false, Bool.cond_false]
        have h₂ := (hj x hx y hy).resolve_left fun h => hx₁ h.1
        exact ih (Fin.castLE j.isLt.le u₂) u₂.isLt x h₂.1 y h₂.2

/-- **Depth unfolding of rectangle-DAGs**: a rectangle-DAG of structural depth `h` solving `R` on
`U × V` gives a deterministic tree protocol solving `R` on `U × V` of depth at most `2 * h`. -/
theorem Solves.exists_protocol_of_depth {G : RectangleDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hG : G.Solves R U V) :
    ∃ p : Protocol X Y O, p.Solves R U V ∧ p.depth ≤ 2 * G.depth :=
  ⟨unfoldProtocol G G.root,
    (unfoldProtocol_solves hG G.root).mono hG.1.1 hG.1.2,
    unfoldProtocol_depth_le G G.root⟩

end RectangleDAG

/-! #### Internal DAG builder for incremental rectangle-DAG constructions -/

/-- An unrooted partial rectangle-DAG, used to build rectangle-DAGs incrementally by pushing nodes
in topological order. -/
private structure DAGState (X Y O : Type*) where
  size : ℕ
  alice : Fin size → Set X
  bob : Fin size → Set Y
  kind : (j : Fin size) → (Fin j × Fin j) ⊕ O

namespace DAGState

variable {X Y O : Type*}

/-- Every node currently in `st` satisfies its local rectangle covering or leaf invariant. -/
private def Valid (st : DAGState X Y O) (R : X → Y → O → Prop) : Prop :=
  ∀ j : Fin st.size,
    match st.kind j with
    | .inl (u₁, u₂) =>
        ∀ x ∈ st.alice j, ∀ y ∈ st.bob j,
          (x ∈ st.alice (Fin.castLE j.isLt.le u₁) ∧ y ∈ st.bob (Fin.castLE j.isLt.le u₁)) ∨
          (x ∈ st.alice (Fin.castLE j.isLt.le u₂) ∧ y ∈ st.bob (Fin.castLE j.isLt.le u₂))
    | .inr o =>
        ∀ x ∈ st.alice j, ∀ y ∈ st.bob j, R x y o

/-- Empty DAG state with zero nodes. -/
private def empty : DAGState X Y O where
  size := 0
  alice := Fin.elim0
  bob := Fin.elim0
  kind := fun j => Fin.elim0 j

@[simp] private theorem size_empty : (empty (X := X) (Y := Y) (O := O)).size = 0 := rfl

private theorem valid_empty (R : X → Y → O → Prop) :
    (empty (X := X) (Y := Y) (O := O)).Valid R :=
  fun j => Fin.elim0 j

/-- `st₂` extends `st₁` by appending nodes without altering existing rectangles. -/
private structure Extends (st₁ st₂ : DAGState X Y O) : Prop where
  le : st₁.size ≤ st₂.size
  alice_eq : ∀ i : Fin st₁.size, st₂.alice (Fin.castLE le i) = st₁.alice i
  bob_eq : ∀ i : Fin st₁.size, st₂.bob (Fin.castLE le i) = st₁.bob i

private theorem Extends.refl (st : DAGState X Y O) : Extends st st :=
  ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩

private theorem Extends.trans {st₁ st₂ st₃ : DAGState X Y O}
    (h₁ : Extends st₁ st₂) (h₂ : Extends st₂ st₃) : Extends st₁ st₃ :=
  ⟨h₁.le.trans h₂.le,
    fun i => (h₂.alice_eq (Fin.castLE h₁.le i)).trans (h₁.alice_eq i),
    fun i => (h₂.bob_eq (Fin.castLE h₁.le i)).trans (h₁.bob_eq i)⟩

/-- Push one new node `(A, B, k)` at index `st.size`. -/
private def push (st : DAGState X Y O) (A : Set X) (B : Set Y)
    (k : (Fin st.size × Fin st.size) ⊕ O) : DAGState X Y O where
  size := st.size + 1
  alice := Fin.lastCases A st.alice
  bob := Fin.lastCases B st.bob
  kind := Fin.lastCases k (fun j => st.kind j)

@[simp] private theorem size_push (st : DAGState X Y O) (A : Set X) (B : Set Y)
    (k : (Fin st.size × Fin st.size) ⊕ O) : (st.push A B k).size = st.size + 1 := rfl

private theorem extends_push (st : DAGState X Y O) (A : Set X) (B : Set Y)
    (k : (Fin st.size × Fin st.size) ⊕ O) : Extends st (st.push A B k) :=
  ⟨Nat.le_succ _,
    fun i => by
      change Fin.lastCases A st.alice i.castSucc = st.alice i
      exact Fin.lastCases_castSucc i,
    fun i => by
      change Fin.lastCases B st.bob i.castSucc = st.bob i
      exact Fin.lastCases_castSucc i⟩

private theorem alice_last_push (st : DAGState X Y O) (A : Set X) (B : Set Y)
    (k : (Fin st.size × Fin st.size) ⊕ O) :
    (st.push A B k).alice (Fin.last st.size) = A := by
  simp [push]

private theorem bob_last_push (st : DAGState X Y O) (A : Set X) (B : Set Y)
    (k : (Fin st.size × Fin st.size) ⊕ O) :
    (st.push A B k).bob (Fin.last st.size) = B := by
  simp [push]

/-- Pushing a valid leaf preserves `Valid`. -/
private theorem Valid.push_leaf {st : DAGState X Y O} {R : X → Y → O → Prop}
    (hst : st.Valid R) {A : Set X} {B : Set Y} {o : O}
    (ho : ∀ x ∈ A, ∀ y ∈ B, R x y o) : (st.push A B (.inr o)).Valid R := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [push, Fin.lastCases_last] using ho
  · have hi := hst i
    have hcast : ∀ (u : Fin i), Fin.castLE (Fin.castSucc i).isLt.le u =
        Fin.castSucc (Fin.castLE i.isLt.le u) := fun u => Fin.ext rfl
    cases hk : st.kind i with
    | inr o' =>
      rw [hk] at hi
      simpa only [push, Fin.lastCases_castSucc, hk] using hi
    | inl p =>
      rcases p with ⟨v₁, v₂⟩
      rw [hk] at hi
      simpa only [push, Fin.lastCases_castSucc, hk, hcast] using hi

/-- Pushing a valid internal node preserves `Valid`. -/
private theorem Valid.push_node {st : DAGState X Y O} {R : X → Y → O → Prop}
    (hst : st.Valid R) {A : Set X} {B : Set Y} {u₁ u₂ : Fin st.size}
    (hcov : ∀ x ∈ A, ∀ y ∈ B,
      (x ∈ st.alice u₁ ∧ y ∈ st.bob u₁) ∨ (x ∈ st.alice u₂ ∧ y ∈ st.bob u₂)) :
    (st.push A B (.inl (u₁, u₂))).Valid R := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hcast_last : ∀ (u : Fin st.size),
        Fin.castLE (Fin.last st.size).isLt.le u = Fin.castSucc u := fun u => Fin.ext rfl
    simpa only [push, Fin.lastCases_last, hcast_last, Fin.lastCases_castSucc] using hcov
  · have hi := hst i
    have hcast : ∀ (u : Fin i), Fin.castLE (Fin.castSucc i).isLt.le u =
        Fin.castSucc (Fin.castLE i.isLt.le u) := fun u => Fin.ext rfl
    cases hk : st.kind i with
    | inr o =>
      rw [hk] at hi
      simpa only [push, Fin.lastCases_castSucc, hk] using hi
    | inl p =>
      rcases p with ⟨v₁, v₂⟩
      rw [hk] at hi
      simpa only [push, Fin.lastCases_castSucc, hk, hcast] using hi

/-- Package a valid `DAGState` with a root node into a `RectangleDAG`. -/
private def toRectangleDAG (st : DAGState X Y O) (r : Fin st.size) :
    RectangleDAG X Y O st.size where
  alice := st.alice
  bob := st.bob
  kind := st.kind
  root := r

private theorem Valid.toRectangleDAG_solves {st : DAGState X Y O} {R : X → Y → O → Prop}
    (hst : st.Valid R) {U : Set X} {V : Set Y} {r : Fin st.size}
    (hU : U ⊆ st.alice r) (hV : V ⊆ st.bob r) :
    (st.toRectangleDAG r).Solves R U V := by
  refine ⟨⟨hU, hV⟩, fun j => ?_⟩
  have hj := hst j
  dsimp only [toRectangleDAG]
  cases hk : st.kind j with
  | inl p => rcases p with ⟨u₁, u₂⟩; rw [hk] at hj; exact hj
  | inr o => rw [hk] at hj; exact hj

/-- Convert a tree protocol on `A × B` whose non-`none` leaves either name an answer or an already
constructed node of `st` into an extended `DAGState` whose top node covers `A × B`, adding at most
`2 * p.leafCount - 1` nodes. -/
private theorem extend_of_protocol {R : X → Y → O → Prop} {k : ℕ} (o₀ : O)
    (st : DAGState X Y O) (hst : st.Valid R)
    (p : Protocol X Y (Option (Fin k ⊕ O))) (A : Set X) (B : Set Y)
    (hcons : ∀ x ∈ A, ∀ y ∈ B, p.run x y ≠ none)
    (hleaf_out : ∀ ℓ (o : O), p.leafOutput ℓ = some (.inr o) →
      ∀ x ∈ A ∩ p.leafAlice ℓ, ∀ y ∈ B ∩ p.leafBob ℓ, R x y o)
    (hleaf_in : ∀ ℓ (i : Fin k), p.leafOutput ℓ = some (.inl i) →
      ∃ idx : Fin st.size, A ∩ p.leafAlice ℓ ⊆ st.alice idx ∧ B ∩ p.leafBob ℓ ⊆ st.bob idx) :
    ∃ (st' : DAGState X Y O) (r : Fin st'.size),
      st'.Valid R ∧ Extends st st' ∧ st'.size ≤ st.size + (2 * p.leafCount - 1) ∧
      A ⊆ st'.alice r ∧ B ⊆ st'.bob r := by
  induction p generalizing st A B with
  | output z =>
    rcases z with _ | i | o
    · have hempty : ∀ x ∈ A, ∀ y ∈ B, R x y o₀ := fun x hx y hy =>
        absurd rfl (hcons x hx y hy)
      refine ⟨st.push A B (.inr o₀), Fin.last st.size, hst.push_leaf hempty,
        extends_push _ _ _ _, by simp [push],
        by simp [alice_last_push], by simp [bob_last_push]⟩
    · obtain ⟨idx, hA, hB⟩ := hleaf_in ⟨0, Nat.zero_lt_one⟩ i rfl
      refine ⟨st, idx, hst, Extends.refl st, by simp, ?_, ?_⟩
      · exact fun x hx => hA ⟨hx, Set.mem_univ x⟩
      · exact fun y hy => hB ⟨hy, Set.mem_univ y⟩
    · have ho : ∀ x ∈ A, ∀ y ∈ B, R x y o := fun x hx y hy =>
        hleaf_out ⟨0, Nat.zero_lt_one⟩ o rfl x ⟨hx, Set.mem_univ x⟩ y ⟨hy, Set.mem_univ y⟩
      refine ⟨st.push A B (.inr o), Fin.last st.size, hst.push_leaf ho,
        extends_push _ _ _ _, by simp [push],
        by simp [alice_last_push], by simp [bob_last_push]⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    let A₀ : Set X := A ∩ {x | send x = false}
    let A₁ : Set X := A ∩ {x | send x = true}
    obtain ⟨st₁, r₀, hst₁, hext₁, hsize₁, hA₀, hB₀⟩ := ih₀ st hst A₀ B
      (fun x hx y hy => by
        have h := hcons x hx.1 y hy
        have hs : send x = false := hx.2
        simp only [Protocol.run_alice, hs, Bool.cond_false] at h
        exact h)
      (fun ℓ o hℓ x hx y hy => hleaf_out (Fin.castAdd _ ℓ) o (by simpa using hℓ) x
        ⟨hx.1.1, by simp [hx.1.2, hx.2]⟩ y (by simpa using hy))
      (fun ℓ i hℓ => by
        obtain ⟨idx, hA, hB⟩ := hleaf_in (Fin.castAdd _ ℓ) i (by simpa using hℓ)
        exact ⟨idx, fun x hx => hA ⟨hx.1.1, by simp [hx.1.2, hx.2]⟩,
          fun y hy => hB (by simpa using hy)⟩)
    obtain ⟨st₂, r₁, hst₂, hext₂, hsize₂, hA₁, hB₁⟩ := ih₁ st₁ hst₁ A₁ B
      (fun x hx y hy => by
        have h := hcons x hx.1 y hy
        have hs : send x = true := hx.2
        simp only [Protocol.run_alice, hs, Bool.cond_true] at h
        exact h)
      (fun ℓ o hℓ x hx y hy => hleaf_out (Fin.natAdd _ ℓ) o (by simpa using hℓ) x
        ⟨hx.1.1, by simp [hx.1.2, hx.2]⟩ y (by simpa using hy))
      (fun ℓ i hℓ => by
        obtain ⟨idx, hA, hB⟩ := hleaf_in (Fin.natAdd _ ℓ) i (by simpa using hℓ)
        refine ⟨Fin.castLE hext₁.le idx, ?_, ?_⟩
        · rw [hext₁.alice_eq]
          exact fun x hx => hA ⟨hx.1.1, by simp [hx.1.2, hx.2]⟩
        · rw [hext₁.bob_eq]
          exact fun y hy => hB (by simpa using hy))
    let r₀' : Fin st₂.size := Fin.castLE hext₂.le r₀
    have hcov : ∀ x ∈ A, ∀ y ∈ B,
        (x ∈ st₂.alice r₀' ∧ y ∈ st₂.bob r₀') ∨ (x ∈ st₂.alice r₁ ∧ y ∈ st₂.bob r₁) := by
      intro x hx y hy
      cases hs : send x
      · left
        exact ⟨hext₂.alice_eq r₀ ▸ hA₀ ⟨hx, hs⟩, hext₂.bob_eq r₀ ▸ hB₀ hy⟩
      · right
        exact ⟨hA₁ ⟨hx, hs⟩, hB₁ hy⟩
    refine ⟨st₂.push A B (.inl (r₀', r₁)), Fin.last st₂.size, hst₂.push_node hcov,
      (hext₁.trans hext₂).trans (extends_push _ _ _ _), ?_,
      by simp [alice_last_push], by simp [bob_last_push]⟩
    have hp₀ := p₀.leafCount_pos
    have hp₁ := p₁.leafCount_pos
    simp only [size_push, Protocol.leafCount_alice]
    omega
  | bob send p₀ p₁ ih₀ ih₁ =>
    let B₀ : Set Y := B ∩ {y | send y = false}
    let B₁ : Set Y := B ∩ {y | send y = true}
    obtain ⟨st₁, r₀, hst₁, hext₁, hsize₁, hA₀, hB₀⟩ := ih₀ st hst A B₀
      (fun x hx y hy => by
        have h := hcons x hx y hy.1
        have hs : send y = false := hy.2
        simp only [Protocol.run_bob, hs, Bool.cond_false] at h
        exact h)
      (fun ℓ o hℓ x hx y hy => hleaf_out (Fin.castAdd _ ℓ) o (by simpa using hℓ) x
        (by simpa using hx) y ⟨hy.1.1, by simp [hy.1.2, hy.2]⟩)
      (fun ℓ i hℓ => by
        obtain ⟨idx, hA, hB⟩ := hleaf_in (Fin.castAdd _ ℓ) i (by simpa using hℓ)
        exact ⟨idx, fun x hx => hA (by simpa using hx),
          fun y hy => hB ⟨hy.1.1, by simp [hy.1.2, hy.2]⟩⟩)
    obtain ⟨st₂, r₁, hst₂, hext₂, hsize₂, hA₁, hB₁⟩ := ih₁ st₁ hst₁ A B₁
      (fun x hx y hy => by
        have h := hcons x hx y hy.1
        have hs : send y = true := hy.2
        simp only [Protocol.run_bob, hs, Bool.cond_true] at h
        exact h)
      (fun ℓ o hℓ x hx y hy => hleaf_out (Fin.natAdd _ ℓ) o (by simpa using hℓ) x
        (by simpa using hx) y ⟨hy.1.1, by simp [hy.1.2, hy.2]⟩)
      (fun ℓ i hℓ => by
        obtain ⟨idx, hA, hB⟩ := hleaf_in (Fin.natAdd _ ℓ) i (by simpa using hℓ)
        refine ⟨Fin.castLE hext₁.le idx, ?_, ?_⟩
        · rw [hext₁.alice_eq]
          exact fun x hx => hA (by simpa using hx)
        · rw [hext₁.bob_eq]
          exact fun y hy => hB ⟨hy.1.1, by simp [hy.1.2, hy.2]⟩)
    let r₀' : Fin st₂.size := Fin.castLE hext₂.le r₀
    have hcov : ∀ x ∈ A, ∀ y ∈ B,
        (x ∈ st₂.alice r₀' ∧ y ∈ st₂.bob r₀') ∨ (x ∈ st₂.alice r₁ ∧ y ∈ st₂.bob r₁) := by
      intro x hx y hy
      cases hs : send y
      · left
        exact ⟨hext₂.alice_eq r₀ ▸ hA₀ hx, hext₂.bob_eq r₀ ▸ hB₀ ⟨hy, hs⟩⟩
      · right
        exact ⟨hA₁ hx, hB₁ ⟨hy, hs⟩⟩
    refine ⟨st₂.push A B (.inl (r₀', r₁)), Fin.last st₂.size, hst₂.push_node hcov,
      (hext₁.trans hext₂).trans (extends_push _ _ _ _), ?_,
      by simp [alice_last_push], by simp [bob_last_push]⟩
    have hp₀ := p₀.leafCount_pos
    have hp₁ := p₁.leafCount_pos
    simp only [size_push, Protocol.leafCount_bob]
    omega

end DAGState

/-- **Rectangle-DAGs from DAG-like protocols**: a `DagProtocol` with `k` inner nodes and
communication depth `d` solving `R` on `U × V` gives a `RectangleDAG` solving `R` on `U × V` of
size at most `(k * 2 ^ d + 1) * 2 ^ (d + 1)`. -/
theorem RectangleDAG.exists_of_dagProtocol {X Y O : Type*} [Nonempty O] {k : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {U : Set X} {V : Set Y}
    (hP : P.Solves R U V) :
    ∃ (s : ℕ) (G : RectangleDAG X Y O s),
      G.Solves R U V ∧ s ≤ (k * 2 ^ P.depth + 1) * 2 ^ (P.depth + 1) := by
  classical
  obtain ⟨o₀⟩ := ‹Nonempty O›
  -- Build nodes for all leaves of inner nodes `< m`, in topological order.
  have hbuild : ∀ m ≤ k, ∃ st : DAGState X Y O, st.Valid R ∧
      st.size ≤ m * (2 ^ P.depth * 2 ^ (P.depth + 1)) ∧
      ∀ (j : Fin k), j.val < m →
        ∀ (ℓ : Fin (P.step j).leafCount) (i : Fin j),
          (P.step j).leafOutput ℓ = some (.inl i) →
          ∃ idx : Fin st.size,
            U ∩ (P.step j).leafAlice ℓ ⊆ st.alice idx ∧
            V ∩ (P.step j).leafBob ℓ ⊆ st.bob idx := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨DAGState.empty, DAGState.valid_empty R, by simp,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨st₀, hst₀, hsize₀, hcov₀⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin k := ⟨m, hm⟩
      -- Add one sub-DAG for each leaf `ℓ` of `P.step j` that points to an earlier inner node.
      have hleaves : ∀ (t : ℕ) (ht : t ≤ (P.step j).leafCount),
          ∃ st : DAGState X Y O, st.Valid R ∧ DAGState.Extends st₀ st ∧
            st.size ≤ st₀.size + t * 2 ^ (P.depth + 1) ∧
            ∀ (ℓ : Fin (P.step j).leafCount), ℓ.val < t →
              ∀ (i : Fin j), (P.step j).leafOutput ℓ = some (.inl i) →
                ∃ idx : Fin st.size,
                  U ∩ (P.step j).leafAlice ℓ ⊆ st.alice idx ∧
                  V ∩ (P.step j).leafBob ℓ ⊆ st.bob idx := by
        intro t
        induction t with
        | zero =>
          exact fun _ => ⟨st₀, hst₀, DAGState.Extends.refl st₀, by simp,
            fun ℓ hℓ => absurd hℓ (Nat.not_lt_zero _)⟩
        | succ t iht =>
          intro ht
          obtain ⟨st₁, hst₁, hext₁, hsize₁, hcov₁⟩ := iht (Nat.le_of_succ_le ht)
          let ℓ : Fin (P.step j).leafCount := ⟨t, ht⟩
          rcases hout : (P.step j).leafOutput ℓ with _ | i | o
          · refine ⟨st₁, hst₁, hext₁,
              hsize₁.trans (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _),
              fun ℓ' hℓ' i' hi' => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ' with hlt | heq
            · exact hcov₁ ℓ' hlt i' hi'
            · have : ℓ' = ℓ := Fin.ext heq
              subst this; simp [hout] at hi'
          · let i' : Fin k := Fin.castLE j.isLt.le i
            have hi'lt : i'.val < m := i.isLt
            have hcons : ∀ x ∈ U ∩ (P.step j).leafAlice ℓ, ∀ y ∈ V ∩ (P.step j).leafBob ℓ,
                (P.step i').run x y ≠ none := fun x hx y hy => by
              have hrun := (Protocol.run_eq_leafOutput hx.2 hy.2).trans hout
              simpa [DagProtocol.node_inl, DagProtocol.consistent_inl, i'] using
                hP.2 j x hx.1 y hy.1 (.inl i) hrun
            obtain ⟨st₂, r, hst₂, hext₂, hsize₂, hA, hB⟩ :=
              DAGState.extend_of_protocol o₀ st₁ hst₁ (P.step i')
                (U ∩ (P.step j).leafAlice ℓ) (V ∩ (P.step j).leafBob ℓ) hcons
                (fun ℓ₂ o₂ hℓ₂ x hx y hy => by
                  have hrun := (Protocol.run_eq_leafOutput hx.2 hy.2).trans hℓ₂
                  simpa [DagProtocol.node_inr, DagProtocol.consistent_inr] using
                    hP.2 i' x hx.1.1 y hy.1.1 (.inr o₂) hrun)
                (fun ℓ₂ i₂ hℓ₂ => by
                  obtain ⟨idx, hAi, hBi⟩ := hcov₀ i' hi'lt ℓ₂ i₂ hℓ₂
                  refine ⟨Fin.castLE hext₁.le idx, ?_, ?_⟩
                  · rw [hext₁.alice_eq]
                    exact fun x hx => hAi ⟨hx.1.1, hx.2⟩
                  · rw [hext₁.bob_eq]
                    exact fun y hy => hBi ⟨hy.1.1, hy.2⟩)
            have h2lc : 2 * (P.step i').leafCount ≤ 2 ^ (P.depth + 1) := by
              have h1 := (P.step i').leafCount_le_two_pow_depth
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (P.depth_step_le i')
              rw [pow_succ]; omega
            refine ⟨st₂, hst₂, hext₁.trans hext₂, ?_, fun ℓ' hℓ' i'' hi'' => ?_⟩
            · rw [Nat.succ_mul]; omega
            · rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ' with hlt | heq
              · obtain ⟨idx, hAi, hBi⟩ := hcov₁ ℓ' hlt i'' hi''
                exact ⟨Fin.castLE hext₂.le idx, hext₂.alice_eq idx ▸ hAi,
                  hext₂.bob_eq idx ▸ hBi⟩
              · have : ℓ' = ℓ := Fin.ext heq
                subst this
                exact ⟨r, hA, hB⟩
          · refine ⟨st₁, hst₁, hext₁,
              hsize₁.trans (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _),
              fun ℓ' hℓ' i' hi' => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ' with hlt | heq
            · exact hcov₁ ℓ' hlt i' hi'
            · have : ℓ' = ℓ := Fin.ext heq
              subst this; simp [hout] at hi'
      obtain ⟨st, hst, hext, hsize, hcovj⟩ := hleaves (P.step j).leafCount le_rfl
      refine ⟨st, hst, ?_, fun j' hj' ℓ i hi => ?_⟩
      · have h1 := (P.step j).leafCount_le_two_pow_depth
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (P.depth_step_le j)
        have h3 := Nat.mul_le_mul_right (2 ^ (P.depth + 1)) (h1.trans h2)
        rw [Nat.succ_mul]; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
        · obtain ⟨idx, hAi, hBi⟩ := hcov₀ j' hlt ℓ i hi
          exact ⟨Fin.castLE hext.le idx, hext.alice_eq idx ▸ hAi, hext.bob_eq idx ▸ hBi⟩
        · have : j' = j := Fin.ext heq
          subst this
          exact hcovj ℓ ℓ.isLt i hi
  obtain ⟨st, hst, hsize, hcov⟩ := hbuild k le_rfl
  rcases hroot : P.root with j | o
  · have hcons : ∀ x ∈ U, ∀ y ∈ V, (P.step j).run x y ≠ none := fun x hx y hy => by
      simpa [hroot, DagProtocol.consistent_inl] using hP.1 x hx y hy
    obtain ⟨st', r, hst', -, hsize', hU, hV⟩ :=
      DAGState.extend_of_protocol o₀ st hst (P.step j) U V hcons
        (fun ℓ o hℓ x hx y hy => by
          have hrun := (Protocol.run_eq_leafOutput hx.2 hy.2).trans hℓ
          simpa [DagProtocol.node_inr, DagProtocol.consistent_inr] using
            hP.2 j x hx.1 y hy.1 (.inr o) hrun)
        (fun ℓ i hℓ => hcov j j.isLt ℓ i hℓ)
    have h2lc : 2 * (P.step j).leafCount ≤ 2 ^ (P.depth + 1) := by
      have h1 := (P.step j).leafCount_le_two_pow_depth
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (P.depth_step_le j)
      rw [pow_succ]; omega
    refine ⟨st'.size, st'.toRectangleDAG r, hst'.toRectangleDAG_solves hU hV, ?_⟩
    rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    omega
  · have ho : ∀ x ∈ U, ∀ y ∈ V, R x y o := fun x hx y hy => by
      simpa [hroot, DagProtocol.consistent_inr] using hP.1 x hx y hy
    let st' := (DAGState.empty (X := X) (Y := Y) (O := O)).push U V (.inr o)
    refine ⟨st'.size, st'.toRectangleDAG (Fin.last _),
      (DAGState.valid_empty R).push_leaf ho |>.toRectangleDAG_solves
        (by rw [DAGState.alice_last_push]) (by rw [DAGState.bob_last_push]), ?_⟩
    have hpos : 1 ≤ (k * 2 ^ P.depth + 1) * 2 ^ (P.depth + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    exact hpos

end RectangleDAGDef

/-! ### Part 2: Semantic Resolution and Low-Width (Subcube) Rectangle-DAGs -/

section SemanticResolution

variable {V V₁ V₂ : Type*}

/-- The falsified-clause search problem of a CNF formula `φ`: given an assignment `σ`, find a
clause `c ∈ φ` falsified by `σ`. -/
def cnfSearch (φ : CNF V) (σ : V → Bool) (c : Clause V) : Prop :=
  c ∈ φ ∧ c.eval σ = false

/-- Splitting a single-party search problem on `V₁ ⊕ V₂` into a two-party search problem where Alice
holds an assignment to `V₁` and Bob holds an assignment to `V₂`. -/
def splitSearch {O : Type*} (R : (V₁ ⊕ V₂ → Bool) → O → Prop)
    (x : V₁ → Bool) (y : V₂ → Bool) (o : O) : Prop :=
  R (Sum.elim x y) o

/-- A **semantic Resolution derivation** of length `s` from a CNF `φ`: each line `C j` is
semantically implied by a clause of `φ`, is a tautology, or is semantically implied by two earlier
lines `C i₁` and `C i₂`. -/
def IsSemanticResDerivation (φ : CNF V) {s : ℕ} (C : Fin s → Clause V) : Prop :=
  ∀ j : Fin s,
    (∃ c ∈ φ, ∀ σ : V → Bool, c.eval σ = true → (C j).eval σ = true) ∨
    (∀ σ : V → Bool, (C j).eval σ = true) ∨
    ∃ i₁ i₂ : Fin s, i₁ < j ∧ i₂ < j ∧
      ∀ σ : V → Bool, (C i₁).eval σ = true → (C i₂).eval σ = true → (C j).eval σ = true

/-- A **semantic Resolution refutation** of `φ`: a semantic Resolution derivation containing the
empty clause. -/
def IsSemanticResRefutation (φ : CNF V) {s : ℕ} (C : Fin s → Clause V) : Prop :=
  IsSemanticResDerivation φ C ∧ ∃ r : Fin s, C r = []

/-- A clause that is false under every assignment is empty. -/
theorem Clause.eq_nil_of_forall_eval_false {c : Clause V} (h : ∀ σ : V → Bool, c.eval σ = false) :
    c = [] := by
  cases c with
  | nil => rfl
  | cons l cs =>
    have h1 := h (fun _ => l.2)
    have h2 : Clause.eval (fun _ => l.2) (l :: cs) = true :=
      (Clause.eval_eq_true_iff (fun _ => l.2) (l :: cs)).2 ⟨l, List.mem_cons_self, rfl⟩
    simp [h2] at h1

/-- Soundness of semantic Resolution refutations: a semantically refutable CNF is unsatisfiable. -/
theorem IsSemanticResRefutation.not_satisfiable {φ : CNF V} {s : ℕ} {C : Fin s → Clause V}
    (hC : IsSemanticResRefutation φ C) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have heval : ∀ j : Fin s, (C j).eval σ = true := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      rcases hC.1 j with ⟨c, hc, himp⟩ | htaut | ⟨i₁, i₂, h₁, h₂, himp⟩
      · exact himp σ ((CNF.eval_eq_true_iff σ φ).1 hσ c hc)
      · exact htaut σ
      · exact himp σ (ih i₁ h₁) (ih i₂ h₂)
  obtain ⟨r, hr⟩ := hC.2
  have h1 := heval r
  rw [hr, Clause.eval_nil] at h1
  exact Bool.false_ne_true h1

/-- Index into `ls.reverse` by `j : Fin ls.length`. -/
private def revGet {α : Type*} (ls : List α) (j : Fin ls.length) : α :=
  ls.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)

private theorem revGet_cons_last {α : Type*} (a : α) (ls : List α) (j : Fin (a :: ls).length)
    (hj : j.val = ls.length) : revGet (a :: ls) j = a := by
  unfold revGet
  simp only [List.reverse_cons]
  rw [List.getElem_append_right (by rw [List.length_reverse]; omega)]
  simp [hj]

private theorem revGet_cons_lt {α : Type*} (a : α) (ls : List α) (j : Fin (a :: ls).length)
    (hj : j.val < ls.length) : revGet (a :: ls) j = revGet ls ⟨j.val, hj⟩ := by
  unfold revGet
  simp only [List.reverse_cons]
  rw [List.getElem_append_left (by rw [List.length_reverse]; exact hj)]

/-- Every syntactic Resolution refutation induces a semantic Resolution refutation of the same size
and width. -/
theorem CNF.IsProof.exists_isSemanticResRefutation [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ C : Fin ls.length → Clause V,
      IsSemanticResRefutation φ C ∧
      ∀ j : Fin ls.length, ∃ c ∈ ls, C j = c := by
  have liftPrev : ∀ (e : Clause V) (ls' : List (Clause V)),
      IsSemanticResDerivation φ (revGet ls') →
      ∀ j : Fin (e :: ls').length, j.val < ls'.length →
        (∃ c ∈ φ, ∀ σ, c.eval σ = true → (revGet (e :: ls') j).eval σ = true) ∨
        (∀ σ, (revGet (e :: ls') j).eval σ = true) ∨
        ∃ i₁ i₂ : Fin (e :: ls').length, i₁ < j ∧ i₂ < j ∧
          ∀ σ, (revGet (e :: ls') i₁).eval σ = true →
               (revGet (e :: ls') i₂).eval σ = true →
               (revGet (e :: ls') j).eval σ = true := by
    intro e ls' ih j hjlt
    rw [revGet_cons_lt e ls' j hjlt]
    rcases ih ⟨j.val, hjlt⟩ with ⟨c₀, hc₀, himp⟩ | htaut | ⟨i₁, i₂, hi₁, hi₂, himp⟩
    · exact Or.inl ⟨c₀, hc₀, himp⟩
    · exact Or.inr (Or.inl htaut)
    · refine Or.inr (Or.inr ⟨⟨i₁.val, Nat.lt_succ_of_lt i₁.isLt⟩,
        ⟨i₂.val, Nat.lt_succ_of_lt i₂.isLt⟩, hi₁, hi₂, fun σ h₁ h₂ => ?_⟩)
      rw [revGet_cons_lt e ls' ⟨i₁.val, _⟩ i₁.isLt] at h₁
      rw [revGet_cons_lt e ls' ⟨i₂.val, _⟩ i₂.isLt] at h₂
      exact himp σ h₁ h₂
  have hderiv : ∀ (ls' : List (Clause V)), φ.IsProof ls' →
      IsSemanticResDerivation φ (revGet ls') := by
    intro ls' hp
    induction hp with
    | nil => intro j; exact Fin.elim0 j
    | @mem ls' c hp hc ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · rw [revGet_cons_last c ls' j hlast]
        exact Or.inl ⟨c, hc, fun _ hσ => hσ⟩
      · exact liftPrev c ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
    | @resolvent ls' c₁ c₂ v hp h₁ h₂ _ _ ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem (List.mem_reverse.2 h₁)
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem (List.mem_reverse.2 h₂)
        have hk₁' : k₁ < ls'.length := by simpa using hk₁
        have hk₂' : k₂ < ls'.length := by simpa using hk₂
        refine Or.inr (Or.inr ⟨⟨k₁, by simp; omega⟩, ⟨k₂, by simp; omega⟩,
          by change k₁ < j.val; omega, by change k₂ < j.val; omega, fun σ hσ₁ hσ₂ => ?_⟩)
        rw [revGet_cons_last _ ls' j hlast]
        rw [revGet_cons_lt _ ls' ⟨k₁, _⟩ hk₁'] at hσ₁
        rw [revGet_cons_lt _ ls' ⟨k₂, _⟩ hk₂'] at hσ₂
        have heq₁ : revGet ls' ⟨k₁, hk₁'⟩ = c₁ := hget₁
        have heq₂ : revGet ls' ⟨k₂, hk₂'⟩ = c₂ := hget₂
        rw [heq₁] at hσ₁
        rw [heq₂] at hσ₂
        exact Clause.eval_resolvent v hσ₁ hσ₂
      · exact liftPrev _ ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem (List.mem_reverse.2 hnil)
  have hr' : r < ls.length := by simpa using hr
  exact ⟨revGet ls, ⟨hderiv ls h, ⟨⟨r, hr'⟩, hget⟩⟩,
    fun j => ⟨revGet ls j, List.mem_reverse.1 (List.getElem_mem _), rfl⟩⟩

/-! #### Exact equivalence between semantic Resolution and syntactic Resolution -/

/-- A clause is tautological iff it contains some variable with both polarities. -/
private theorem clause_taut_iff (c : Clause V) :
    (∀ σ : V → Bool, c.eval σ = true) ↔ ∃ v : V, (v, true) ∈ c ∧ (v, false) ∈ c := by
  classical
  constructor
  · intro htaut
    by_contra h
    push Not at h
    let σ : V → Bool := fun v => decide ((v, false) ∈ c)
    have hfalse : c.eval σ = false := by
      refine (Clause.eval_eq_false_iff σ c).2 ?_
      rintro ⟨v, b⟩ hmem
      cases b
      · simp [σ, hmem]
      · have hnf : (v, false) ∉ c := h v hmem
        simp [σ, hnf]
    have htrue := htaut σ
    simp [hfalse] at htrue
  · rintro ⟨v, ht, hf⟩ σ
    rw [Clause.eval_eq_true_iff]
    cases hv : σ v
    · exact ⟨(v, false), hf, hv⟩
    · exact ⟨(v, true), ht, hv⟩

/-- A single clause semantically implies a non-tautological clause `c` iff every literal of the
premise belongs to `c`. -/
private theorem clause_imp_of_not_taut {c₁ c : Clause V}
    (hnt : ∀ v : V, ¬ ((v, true) ∈ c ∧ (v, false) ∈ c))
    (himp : ∀ σ : V → Bool, c₁.eval σ = true → c.eval σ = true) :
    ∀ l ∈ c₁, l ∈ c := by
  classical
  let σ₀ : V → Bool := fun v => decide ((v, false) ∈ c)
  have hσ₀ : c.eval σ₀ = false := by
    refine (Clause.eval_eq_false_iff σ₀ c).2 ?_
    rintro ⟨v, b⟩ hm
    cases b
    · simp [σ₀, hm]
    · have hnf : (v, false) ∉ c := fun h => hnt v ⟨hm, h⟩
      simp [σ₀, hnf]
  rintro ⟨v, b⟩ hmem
  by_contra hnot
  let σ : V → Bool := Function.update σ₀ v b
  have hsat₁ : c₁.eval σ = true :=
    (Clause.eval_eq_true_iff σ c₁).2 ⟨(v, b), hmem, by simp [σ]⟩
  have hfalse : c.eval σ = false := by
    refine (Clause.eval_eq_false_iff σ c).2 ?_
    rintro ⟨u, a⟩ hm
    dsimp only [σ]
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self]
      cases a <;> cases b <;> simp_all
    · rw [Function.update_of_ne huv]
      exact (Clause.eval_eq_false_iff σ₀ c).1 hσ₀ (u, a) hm
  have htrue := himp σ hsat₁
  simp [hfalse] at htrue

/-- **Characterization of binary semantic clause inference**: two clauses `c₁` and `c₂` semantically
imply a non-tautological clause `c` iff `c` weakens `c₁`, weakens `c₂`, or weakens a single
resolvent of `c₁` and `c₂`. -/
theorem semantic_clause_infer_iff [DecidableEq V] {c₁ c₂ c : Clause V}
    (hnt : ∀ v : V, ¬ ((v, true) ∈ c ∧ (v, false) ∈ c)) :
    (∀ σ : V → Bool, c₁.eval σ = true → c₂.eval σ = true → c.eval σ = true) ↔
      (∀ l ∈ c₁, l ∈ c) ∨ (∀ l ∈ c₂, l ∈ c) ∨
      ∃ v : V,
        ((v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧ ∀ l ∈ c₁.resolvent c₂ v, l ∈ c) ∨
        ((v, true) ∈ c₂ ∧ (v, false) ∈ c₁ ∧ ∀ l ∈ c₂.resolvent c₁ v, l ∈ c) := by
  constructor
  · intro himp
    let σ₀ : V → Bool := fun v => decide ((v, false) ∈ c)
    have hσ₀ : ∀ l ∈ c, σ₀ l.1 = !l.2 := by
      rintro ⟨v, b⟩ hm
      cases b
      · simp [σ₀, hm]
      · have hnf : (v, false) ∉ c := fun h => hnt v ⟨hm, h⟩
        simp [σ₀, hnf]
    by_cases hneg₁ : ∃ l ∈ c₁, (l.1, !l.2) ∈ c
    · obtain ⟨⟨v, b⟩, hmem₁, hnegc⟩ := hneg₁
      refine Or.inr (Or.inl (clause_imp_of_not_taut hnt fun σ hσ₂ => ?_))
      by_cases hc : c.eval σ = true
      · exact hc
      · have hcf : c.eval σ = false := Bool.eq_false_iff.2 hc
        have hvb : σ v = b := by
          have := (Clause.eval_eq_false_iff σ c).1 hcf (v, !b) hnegc
          simpa using this
        exact himp σ ((Clause.eval_eq_true_iff σ c₁).2 ⟨(v, b), hmem₁, hvb⟩) hσ₂
    by_cases hneg₂ : ∃ l ∈ c₂, (l.1, !l.2) ∈ c
    · obtain ⟨⟨v, b⟩, hmem₂, hnegc⟩ := hneg₂
      refine Or.inl (clause_imp_of_not_taut hnt fun σ hσ₁ => ?_)
      by_cases hc : c.eval σ = true
      · exact hc
      · have hcf : c.eval σ = false := Bool.eq_false_iff.2 hc
        have hvb : σ v = b := by
          have := (Clause.eval_eq_false_iff σ c).1 hcf (v, !b) hnegc
          simpa using this
        exact himp σ hσ₁ ((Clause.eval_eq_true_iff σ c₂).2 ⟨(v, b), hmem₂, hvb⟩)
    push Not at hneg₁ hneg₂
    by_cases hsub₁ : ∀ l ∈ c₁, l ∈ c
    · exact Or.inl hsub₁
    by_cases hsub₂ : ∀ l ∈ c₂, l ∈ c
    · exact Or.inr (Or.inl hsub₂)
    push Not at hsub₁ hsub₂
    obtain ⟨⟨v₀, b₀⟩, hl₁, hl₁not⟩ := hsub₁
    obtain ⟨l₂, hl₂, hl₂not⟩ := hsub₂
    have hcomp : ∀ a ∈ c₁, a ∉ c → ∀ b ∈ c₂, b ∉ c → b = (a.1, !a.2) := by
      rintro ⟨v₁, b₁⟩ ha₁ hanot ⟨v₂, b₂⟩ hb₂ hbnot
      by_contra hne
      let σ : V → Bool := Function.update (Function.update σ₀ v₁ b₁) v₂ b₂
      have hsat₁ : c₁.eval σ = true := by
        refine (Clause.eval_eq_true_iff σ c₁).2 ⟨(v₁, b₁), ha₁, ?_⟩
        dsimp only [σ]
        by_cases hv : v₁ = v₂
        · subst hv
          rw [Function.update_self]
          cases b₁ <;> cases b₂ <;> simp_all
        · rw [Function.update_of_ne hv, Function.update_self]
      have hsat₂ : c₂.eval σ = true :=
        (Clause.eval_eq_true_iff σ c₂).2 ⟨(v₂, b₂), hb₂, by simp [σ]⟩
      have hfalse : c.eval σ = false := by
        refine (Clause.eval_eq_false_iff σ c).2 ?_
        rintro ⟨u, a⟩ hm
        dsimp only [σ]
        by_cases hu₂ : u = v₂
        · subst hu₂
          rw [Function.update_self]
          cases a <;> cases b₂
          · exact absurd hm hbnot
          · rfl
          · rfl
          · exact absurd hm hbnot
        · rw [Function.update_of_ne hu₂]
          by_cases hu₁ : u = v₁
          · subst hu₁
            rw [Function.update_self]
            cases a <;> cases b₁
            · exact absurd hm hanot
            · rfl
            · rfl
            · exact absurd hm hanot
          · rw [Function.update_of_ne hu₁]
            exact hσ₀ (u, a) hm
      have htrue := himp σ hsat₁ hsat₂
      simp [hfalse] at htrue
    have hl₂eq : l₂ = (v₀, !b₀) := hcomp (v₀, b₀) hl₁ hl₁not l₂ hl₂ hl₂not
    refine Or.inr (Or.inr ⟨v₀, ?_⟩)
    cases b₀
    · right
      have hl₂' : (v₀, true) ∈ c₂ := by simpa [hl₂eq] using hl₂
      refine ⟨hl₂', hl₁, fun l hl => ?_⟩
      by_contra hlnot
      rcases Clause.mem_resolvent.1 hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
      · have heq := hcomp (v₀, false) hl₁ hl₁not l hm hlnot
        exact hne (by simpa using heq)
      · have heq := hcomp l hm hlnot l₂ hl₂ hl₂not
        rw [hl₂eq] at heq
        rcases l with ⟨vl, bl⟩
        simp only [Prod.mk.injEq, Bool.not_false] at heq
        obtain ⟨rfl, hbl⟩ := heq
        cases bl
        · exact hne rfl
        · simp at hbl
    · left
      have hl₂' : (v₀, false) ∈ c₂ := by simpa [hl₂eq] using hl₂
      refine ⟨hl₁, hl₂', fun l hl => ?_⟩
      by_contra hlnot
      rcases Clause.mem_resolvent.1 hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
      · have heq := hcomp l hm hlnot l₂ hl₂ hl₂not
        rw [hl₂eq] at heq
        rcases l with ⟨vl, bl⟩
        simp only [Prod.mk.injEq, Bool.not_true] at heq
        obtain ⟨rfl, hbl⟩ := heq
        cases bl
        · simp at hbl
        · exact hne rfl
      · have heq := hcomp (v₀, true) hl₁ hl₁not l hm hlnot
        exact hne (by simpa using heq)
  · rintro (hsub₁ | hsub₂ | ⟨v, ⟨_, _, hsub⟩ | ⟨_, _, hsub⟩⟩) σ hσ₁ hσ₂
    · obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ c₁).1 hσ₁
      exact (Clause.eval_eq_true_iff σ c).2 ⟨l, hsub₁ l hl, he⟩
    · obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ c₂).1 hσ₂
      exact (Clause.eval_eq_true_iff σ c).2 ⟨l, hsub₂ l hl, he⟩
    · obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ _).1 (Clause.eval_resolvent v hσ₁ hσ₂)
      exact (Clause.eval_eq_true_iff σ c).2 ⟨l, hsub l hl, he⟩
    · obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ _).1 (Clause.eval_resolvent v hσ₂ hσ₁)
      exact (Clause.eval_eq_true_iff σ c).2 ⟨l, hsub l hl, he⟩

/-- **Semantic Resolution equals syntactic Resolution in both size and width**: any semantic
Resolution refutation of `φ` of size `s` and width at most `w` yields a syntactic Resolution
refutation of `φ` with at most `s` lines, every line of width at most `w`. -/
theorem IsSemanticResRefutation.exists_isProof_width_le [DecidableEq V] {φ : CNF V} {s w : ℕ}
    {C : Fin s → Clause V} (hC : IsSemanticResRefutation φ C) (hw : ∀ j, (C j).width ≤ w) :
    ∃ ls : List (Clause V), φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, c.width ≤ w := by
  have hbuild : ∀ m ≤ s, ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ m ∧
      (∀ c ∈ ls, c.width ≤ w) ∧
      ∀ j : Fin s, j.val < m → (∀ v, ¬ ((v, true) ∈ C j ∧ (v, false) ∈ C j)) →
        ∃ d ∈ ls, ∀ l ∈ d, l ∈ C j := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨[], .nil, le_rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨ls, hls, hlen, hwl, hsub⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin s := ⟨m, hm⟩
      by_cases hnt : ∀ v, ¬ ((v, true) ∈ C j ∧ (v, false) ∈ C j)
      · rcases hC.1 j with ⟨c, hc, himp⟩ | htaut | ⟨i₁, i₂, hi₁, hi₂, himp⟩
        · have hcsub : ∀ l ∈ c, l ∈ C j := clause_imp_of_not_taut hnt himp
          have hcw : c.width ≤ w := (Clause.width_le_width hcsub).trans (hw j)
          refine ⟨c :: ls, hls.mem hc, by simp; omega, ?_, fun j' hj' hnt' => ?_⟩
          · intro d hd
            rcases List.mem_cons.1 hd with rfl | hd
            exacts [hcw, hwl d hd]
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
            · obtain ⟨d, hd, hds⟩ := hsub j' hlt hnt'
              exact ⟨d, List.mem_cons_of_mem _ hd, hds⟩
            · have : j' = j := Fin.ext heq; subst this
              exact ⟨c, List.mem_cons_self, hcsub⟩
        · exact absurd ((clause_taut_iff (C j)).1 htaut) fun ⟨v, h1, h2⟩ => hnt v ⟨h1, h2⟩
        · by_cases hnt₁ : ∀ v, ¬ ((v, true) ∈ C i₁ ∧ (v, false) ∈ C i₁)
          · by_cases hnt₂ : ∀ v, ¬ ((v, true) ∈ C i₂ ∧ (v, false) ∈ C i₂)
            · obtain ⟨d₁, hd₁, hsub₁⟩ := hsub i₁ hi₁ hnt₁
              obtain ⟨d₂, hd₂, hsub₂⟩ := hsub i₂ hi₂ hnt₂
              have himp_d : ∀ σ, d₁.eval σ = true → d₂.eval σ = true → (C j).eval σ = true :=
                fun σ h₁ h₂ => himp σ
                  ((Clause.eval_eq_true_iff σ (C i₁)).2
                    (let ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ d₁).1 h₁; ⟨l, hsub₁ l hl, he⟩))
                  ((Clause.eval_eq_true_iff σ (C i₂)).2
                    (let ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ d₂).1 h₂; ⟨l, hsub₂ l hl, he⟩))
              rcases (semantic_clause_infer_iff hnt).1 himp_d with
                h₁ | h₂ | ⟨v, ⟨hv₁, hv₂, hres⟩ | ⟨hv₂, hv₁, hres⟩⟩
              · refine ⟨ls, hls, by omega, hwl, fun j' hj' hnt' => ?_⟩
                rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
                · exact hsub j' hlt hnt'
                · have : j' = j := Fin.ext heq; subst this; exact ⟨d₁, hd₁, h₁⟩
              · refine ⟨ls, hls, by omega, hwl, fun j' hj' hnt' => ?_⟩
                rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
                · exact hsub j' hlt hnt'
                · have : j' = j := Fin.ext heq; subst this; exact ⟨d₂, hd₂, h₂⟩
              · have hrw : (d₁.resolvent d₂ v).width ≤ w :=
                  (Clause.width_le_width hres).trans (hw j)
                refine ⟨d₁.resolvent d₂ v :: ls, hls.resolvent v hd₁ hd₂ hv₁ hv₂,
                  by simp; omega, ?_, fun j' hj' hnt' => ?_⟩
                · intro d hd
                  rcases List.mem_cons.1 hd with rfl | hd
                  exacts [hrw, hwl d hd]
                · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
                  · obtain ⟨d, hd, hds⟩ := hsub j' hlt hnt'
                    exact ⟨d, List.mem_cons_of_mem _ hd, hds⟩
                  · have : j' = j := Fin.ext heq; subst this
                    exact ⟨d₁.resolvent d₂ v, List.mem_cons_self, hres⟩
              · have hrw : (d₂.resolvent d₁ v).width ≤ w :=
                  (Clause.width_le_width hres).trans (hw j)
                refine ⟨d₂.resolvent d₁ v :: ls, hls.resolvent v hd₂ hd₁ hv₂ hv₁,
                  by simp; omega, ?_, fun j' hj' hnt' => ?_⟩
                · intro d hd
                  rcases List.mem_cons.1 hd with rfl | hd
                  exacts [hrw, hwl d hd]
                · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
                  · obtain ⟨d, hd, hds⟩ := hsub j' hlt hnt'
                    exact ⟨d, List.mem_cons_of_mem _ hd, hds⟩
                  · have : j' = j := Fin.ext heq; subst this
                    exact ⟨d₂.resolvent d₁ v, List.mem_cons_self, hres⟩
            · -- `C i₂` is tautological, so `C i₁` alone implies `C j`.
              have ht₂ : ∀ σ, (C i₂).eval σ = true := by
                rw [clause_taut_iff]; push Not at hnt₂; exact hnt₂
              obtain ⟨d₁, hd₁, hsub₁⟩ := hsub i₁ hi₁ hnt₁
              have h₁ : ∀ l ∈ d₁, l ∈ C j := clause_imp_of_not_taut hnt fun σ hσ₁ =>
                himp σ ((Clause.eval_eq_true_iff σ (C i₁)).2
                  (let ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ d₁).1 hσ₁; ⟨l, hsub₁ l hl, he⟩))
                  (ht₂ σ)
              refine ⟨ls, hls, by omega, hwl, fun j' hj' hnt' => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
              · exact hsub j' hlt hnt'
              · have : j' = j := Fin.ext heq; subst this; exact ⟨d₁, hd₁, h₁⟩
          · -- `C i₁` is tautological, so `C i₂` alone implies `C j`.
            have ht₁ : ∀ σ, (C i₁).eval σ = true := by
              rw [clause_taut_iff]; push Not at hnt₁; exact hnt₁
            by_cases hnt₂ : ∀ v, ¬ ((v, true) ∈ C i₂ ∧ (v, false) ∈ C i₂)
            · obtain ⟨d₂, hd₂, hsub₂⟩ := hsub i₂ hi₂ hnt₂
              have h₂ : ∀ l ∈ d₂, l ∈ C j := clause_imp_of_not_taut hnt fun σ hσ₂ =>
                himp σ (ht₁ σ) ((Clause.eval_eq_true_iff σ (C i₂)).2
                  (let ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ d₂).1 hσ₂; ⟨l, hsub₂ l hl, he⟩))
              refine ⟨ls, hls, by omega, hwl, fun j' hj' hnt' => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
              · exact hsub j' hlt hnt'
              · have : j' = j := Fin.ext heq; subst this; exact ⟨d₂, hd₂, h₂⟩
            · have ht₂ : ∀ σ, (C i₂).eval σ = true := by
                rw [clause_taut_iff]; push Not at hnt₂; exact hnt₂
              exact absurd ((clause_taut_iff (C j)).1 fun σ => himp σ (ht₁ σ) (ht₂ σ))
                fun ⟨v, h1, h2⟩ => hnt v ⟨h1, h2⟩
      · -- `C j` is tautological; no syntactic line needed.
        refine ⟨ls, hls, by omega, hwl, fun j' hj' hnt' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
        · exact hsub j' hlt hnt'
        · have : j' = j := Fin.ext heq; subst this; exact absurd hnt' hnt
  obtain ⟨ls, hls, hlen, hwl, hsub⟩ := hbuild s le_rfl
  obtain ⟨r, hr⟩ := hC.2
  obtain ⟨d, hd, hds⟩ := hsub r r.isLt (by simp [hr])
  have hd_nil : d = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have := hds l hl; simp [hr] at this
  exact ⟨ls, hls, hd_nil ▸ hd, hlen, hwl⟩

/-! #### Subcube (low-width) rectangle-DAGs and equivalence with semantic Resolution -/

/-- A rectangle `A × B` on `(V₁ → Bool) × (V₂ → Bool)` is a **subcube of width at most `w`** if it
is empty or fixes at most `w` coordinates in total across `V₁` and `V₂`. -/
def IsSubcubeRect (w : ℕ) (A : Set (V₁ → Bool)) (B : Set (V₂ → Bool)) : Prop :=
  (A = ∅ ∨ B = ∅) ∨
    ∃ (I₁ : Finset V₁) (I₂ : Finset V₂) (a₁ : V₁ → Bool) (a₂ : V₂ → Bool),
      I₁.card + I₂.card ≤ w ∧
      A = {x | ∀ v ∈ I₁, x v = a₁ v} ∧
      B = {y | ∀ v ∈ I₂, y v = a₂ v}

/-- Every node rectangle of `G` is a subcube of width at most `w`. -/
def RectangleDAG.IsSubcubeWidth {O : Type*} {s : ℕ}
    (G : RectangleDAG (V₁ → Bool) (V₂ → Bool) O s) (w : ℕ) : Prop :=
  ∀ j : Fin s, IsSubcubeRect w (G.alice j) (G.bob j)

/-- The Alice-side falsifying subcube of a clause on `V₁ ⊕ V₂`. -/
private def clauseAlice (c : Clause (V₁ ⊕ V₂)) : Set (V₁ → Bool) :=
  {x | ∀ v b, (.inl v, b) ∈ c → x v = !b}

/-- The Bob-side falsifying subcube of a clause on `V₁ ⊕ V₂`. -/
private def clauseBob (c : Clause (V₁ ⊕ V₂)) : Set (V₂ → Bool) :=
  {y | ∀ v b, (.inr v, b) ∈ c → y v = !b}

private theorem clause_eval_false_iff_mem_rect (c : Clause (V₁ ⊕ V₂))
    (x : V₁ → Bool) (y : V₂ → Bool) :
    c.eval (Sum.elim x y) = false ↔ x ∈ clauseAlice c ∧ y ∈ clauseBob c := by
  rw [Clause.eval_eq_false_iff]
  constructor
  · intro h
    exact ⟨fun v b hm => h (.inl v, b) hm, fun v b hm => h (.inr v, b) hm⟩
  · rintro ⟨hx, hy⟩ ⟨v | v, b⟩ hm
    · exact hx v b hm
    · exact hy v b hm

private theorem sum_elim_comp (σ : V₁ ⊕ V₂ → Bool) :
    Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr) = σ :=
  funext fun | .inl _ => rfl | .inr _ => rfl

private theorem isSubcubeRect_clause [DecidableEq V₁] [DecidableEq V₂]
    (c : Clause (V₁ ⊕ V₂)) : IsSubcubeRect c.width (clauseAlice c) (clauseBob c) := by
  by_cases htaut : ∃ v : V₁ ⊕ V₂, (v, true) ∈ c ∧ (v, false) ∈ c
  · left
    rcases htaut with ⟨v | v, ht, hf⟩
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := hx v true ht
      have h2 := hx v false hf
      simp [h1] at h2
    · right
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      have h1 := hy v true ht
      have h2 := hy v false hf
      simp [h1] at h2
  · right
    push Not at htaut
    let J₁ : Finset V₁ :=
      c.toFinset.biUnion fun l => match l.1 with | .inl v => {v} | .inr _ => ∅
    let J₂ : Finset V₂ :=
      c.toFinset.biUnion fun l => match l.1 with | .inl _ => ∅ | .inr v => {v}
    have hmemJ₁ : ∀ v : V₁, v ∈ J₁ ↔ ∃ b : Bool, (Sum.inl v, b) ∈ c := by
      intro v
      simp only [J₁, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨⟨u | u, b⟩, hm, hv⟩
        · simp only [Finset.mem_singleton] at hv
          exact ⟨b, hv ▸ hm⟩
        · simp at hv
      · rintro ⟨b, hm⟩
        exact ⟨(Sum.inl v, b), hm, Finset.mem_singleton_self v⟩
    have hmemJ₂ : ∀ v : V₂, v ∈ J₂ ↔ ∃ b : Bool, (Sum.inr v, b) ∈ c := by
      intro v
      simp only [J₂, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨⟨u | u, b⟩, hm, hv⟩
        · simp at hv
        · simp only [Finset.mem_singleton] at hv
          exact ⟨b, hv ▸ hm⟩
      · rintro ⟨b, hm⟩
        exact ⟨(Sum.inr v, b), hm, Finset.mem_singleton_self v⟩
    let a₁ : V₁ → Bool := fun v => decide ((.inl v, false) ∈ c)
    let a₂ : V₂ → Bool := fun v => decide ((.inr v, false) ∈ c)
    have hcard : J₁.card + J₂.card ≤ c.width := by
      have hinj₁ : J₁.card ≤ (c.toFinset.filter (fun l => l.1.isLeft = true)).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => (Sum.inl v, decide ((Sum.inl v, true) ∈ c))) ?_ ?_
        · intro v hv
          obtain ⟨b, hm⟩ := (hmemJ₁ v).1 hv
          cases b
          · have hnt : (Sum.inl v, true) ∉ c := fun h => htaut (.inl v) h hm
            simp [hnt, hm]
          · simp [hm]
        · intro v₁ _ v₂ _ h
          exact Sum.inl.inj (Prod.mk.inj h).1
      have hinj₂ : J₂.card ≤ (c.toFinset.filter (fun l => ¬ l.1.isLeft = true)).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => (Sum.inr v, decide ((Sum.inr v, true) ∈ c))) ?_ ?_
        · intro v hv
          obtain ⟨b, hm⟩ := (hmemJ₂ v).1 hv
          cases b
          · have hnt : (Sum.inr v, true) ∉ c := fun h => htaut (.inr v) h hm
            simp [hnt, hm]
          · simp [hm]
        · intro v₁ _ v₂ _ h
          exact Sum.inr.inj (Prod.mk.inj h).1
      have hpart := Finset.card_filter_add_card_filter_not (s := c.toFinset)
        (p := fun l : Literal (V₁ ⊕ V₂) => l.1.isLeft = true)
      unfold Clause.width
      omega
    refine ⟨J₁, J₂, a₁, a₂, hcard, ?_, ?_⟩
    · ext x
      simp only [clauseAlice, Set.mem_ofPred_eq]
      constructor
      · intro hx v hv
        obtain ⟨b, hm⟩ := (hmemJ₁ v).1 hv
        cases b
        · simpa [a₁, hm] using hx v false hm
        · have hnf : (Sum.inl v, false) ∉ c := htaut (.inl v) hm
          simpa [a₁, hnf] using hx v true hm
      · intro hx v b hm
        have := hx v ((hmemJ₁ v).2 ⟨b, hm⟩)
        cases b
        · simpa [a₁, hm] using this
        · have hnf : (Sum.inl v, false) ∉ c := htaut (.inl v) hm
          simpa [a₁, hnf] using this
    · ext y
      simp only [clauseBob, Set.mem_ofPred_eq]
      constructor
      · intro hy v hv
        obtain ⟨b, hm⟩ := (hmemJ₂ v).1 hv
        cases b
        · simpa [a₂, hm] using hy v false hm
        · have hnf : (Sum.inr v, false) ∉ c := htaut (.inr v) hm
          simpa [a₂, hnf] using hy v true hm
      · intro hy v b hm
        have := hy v ((hmemJ₂ v).2 ⟨b, hm⟩)
        cases b
        · simpa [a₂, hm] using this
        · have hnf : (Sum.inr v, false) ∉ c := htaut (.inr v) hm
          simpa [a₂, hnf] using this

/-- **Exact equivalence between semantic Resolution and subcube rectangle-DAGs**: for any CNF `φ`
on `V₁ ⊕ V₂`, size `s`, and width `w`, `φ` has a semantic Resolution refutation of size `s` and
width at most `w` if and only if there is a subcube rectangle-DAG of size `s` and width at most
`w` solving `splitSearch (cnfSearch φ)` on all assignments. -/
theorem exists_subcubeRectangleDAG_iff_semanticResRefutation
    [DecidableEq V₁] [DecidableEq V₂] {φ : CNF (V₁ ⊕ V₂)} {s w : ℕ} :
    (∃ G : RectangleDAG (V₁ → Bool) (V₂ → Bool) (Clause (V₁ ⊕ V₂)) s,
        G.IsSubcubeWidth w ∧ G.Solves (splitSearch (cnfSearch φ)) Set.univ Set.univ) ↔
    (∃ C : Fin s → Clause (V₁ ⊕ V₂),
        IsSemanticResRefutation φ C ∧ ∀ j : Fin s, (C j).width ≤ w) := by
  classical
  constructor
  · rintro ⟨G, hsub, hsol⟩
    obtain ⟨ℓ₀, c₀, hℓ₀kind, hx₀, hy₀⟩ :=
      hsol.cover_by_leaves (x := fun _ => false) (Set.mem_univ _)
        (y := fun _ => false) (Set.mem_univ _)
    -- Helper: clause associated with a nonempty subcube `(I₁, I₂, a₁, a₂)`.
    let mkClause (I₁ : Finset V₁) (I₂ : Finset V₂) (a₁ : V₁ → Bool) (a₂ : V₂ → Bool) :
        Clause (V₁ ⊕ V₂) :=
      I₁.toList.map (fun v => (.inl v, !a₁ v)) ++ I₂.toList.map (fun v => (.inr v, !a₂ v))
    have hmk_eval : ∀ (I₁ : Finset V₁) (I₂ : Finset V₂) (a₁ : V₁ → Bool) (a₂ : V₂ → Bool)
        (x : V₁ → Bool) (y : V₂ → Bool),
        (mkClause I₁ I₂ a₁ a₂).eval (Sum.elim x y) = false ↔
          (∀ v ∈ I₁, x v = a₁ v) ∧ (∀ v ∈ I₂, y v = a₂ v) := by
      intro I₁ I₂ a₁ a₂ x y
      rw [Clause.eval_eq_false_iff]
      simp only [mkClause, List.mem_append, List.mem_map, Finset.mem_toList]
      constructor
      · intro h
        exact ⟨fun v hv => by simpa using h (.inl v, !a₁ v) (Or.inl ⟨v, hv, rfl⟩),
          fun v hv => by simpa using h (.inr v, !a₂ v) (Or.inr ⟨v, hv, rfl⟩)⟩
      · rintro ⟨h₁, h₂⟩ l (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · simpa using h₁ v hv
        · simpa using h₂ v hv
    have hmk_width : ∀ (I₁ : Finset V₁) (I₂ : Finset V₂) (a₁ : V₁ → Bool) (a₂ : V₂ → Bool),
        (mkClause I₁ I₂ a₁ a₂).width ≤ I₁.card + I₂.card := by
      intro I₁ I₂ a₁ a₂
      unfold Clause.width mkClause
      rw [List.toFinset_append]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · calc (I₁.toList.map (fun v => (Sum.inl v, !a₁ v))).toFinset.card
            ≤ (I₁.toList.map (fun v => (Sum.inl v, !a₁ v))).length := List.toFinset_card_le _
          _ = I₁.card := by simp
      · calc (I₂.toList.map (fun v => (Sum.inr v, !a₂ v))).toFinset.card
            ≤ (I₂.toList.map (fun v => (Sum.inr v, !a₂ v))).length := List.toFinset_card_le _
          _ = I₂.card := by simp
    -- For every nonempty node `j`, extract its subcube data.
    have hne_sub : ∀ j : Fin s, (G.alice j).Nonempty → (G.bob j).Nonempty →
        ∃ (I₁ : Finset V₁) (I₂ : Finset V₂) (a₁ : V₁ → Bool) (a₂ : V₂ → Bool),
          I₁.card + I₂.card ≤ w ∧
          G.alice j = {x | ∀ v ∈ I₁, x v = a₁ v} ∧
          G.bob j = {y | ∀ v ∈ I₂, y v = a₂ v} := fun j hA hB =>
      (hsub j).resolve_left fun h => by
        rcases h with h | h
        · exact hA.ne_empty h
        · exact hB.ne_empty h
    -- The nonempty leaf `ℓ₀` gives an axiom clause `c₀ ∈ φ` whose subcube clause has width `≤ w`
    -- and is implied by `c₀`.
    obtain ⟨I₁₀, I₂₀, a₁₀, a₂₀, hw₀, hA₀, hB₀⟩ := hne_sub ℓ₀ ⟨_, hx₀⟩ ⟨_, hy₀⟩
    let cDefault : Clause (V₁ ⊕ V₂) := mkClause I₁₀ I₂₀ a₁₀ a₂₀
    have hcDefault_w : cDefault.width ≤ w := (hmk_width _ _ _ _).trans hw₀
    have hcDefault_imp : ∀ σ : V₁ ⊕ V₂ → Bool, c₀.eval σ = true → cDefault.eval σ = true := by
      intro σ hσ
      by_contra hnf
      have hf : cDefault.eval σ = false := Bool.eq_false_iff.2 hnf
      let x : V₁ → Bool := σ ∘ Sum.inl
      let y : V₂ → Bool := σ ∘ Sum.inr
      have hxy : Sum.elim x y = σ := sum_elim_comp σ
      rw [← hxy] at hf hσ
      obtain ⟨hx, hy⟩ := (hmk_eval I₁₀ I₂₀ a₁₀ a₂₀ x y).1 hf
      have hℓ₀ := hsol.2 ℓ₀
      rw [hℓ₀kind] at hℓ₀
      have hbad := (hℓ₀ x (by rw [hA₀]; exact hx) y (by rw [hB₀]; exact hy)).2
      simp [hσ] at hbad
    have hc₀mem : c₀ ∈ φ := by
      have hℓ₀ := hsol.2 ℓ₀
      rw [hℓ₀kind] at hℓ₀
      exact (hℓ₀ _ hx₀ _ hy₀).1
    -- Define `C j` for each node `j : Fin s`.
    let C : Fin s → Clause (V₁ ⊕ V₂) := fun j =>
      if h : (G.alice j).Nonempty ∧ (G.bob j).Nonempty then
        let data := hne_sub j h.1 h.2
        let I₁ := data.choose
        let data₁ := data.choose_spec
        let I₂ := data₁.choose
        let data₂ := data₁.choose_spec
        let a₁ := data₂.choose
        let data₃ := data₂.choose_spec
        let a₂ := data₃.choose
        mkClause I₁ I₂ a₁ a₂
      else cDefault
    have hC_width : ∀ j : Fin s, (C j).width ≤ w := by
      intro j
      dsimp only [C]
      split_ifs with h
      · exact (hmk_width _ _ _ _).trans
          (hne_sub j h.1 h.2).choose_spec.choose_spec.choose_spec.choose_spec.1
      · exact hcDefault_w
    have hC_eval_false : ∀ j : Fin s, (G.alice j).Nonempty → (G.bob j).Nonempty →
        ∀ (x : V₁ → Bool) (y : V₂ → Bool),
          (C j).eval (Sum.elim x y) = false ↔ x ∈ G.alice j ∧ y ∈ G.bob j := by
      intro j hA hB x y
      dsimp only [C]
      split_ifs with h
      · set data := hne_sub j h.1 h.2
        have hspec := data.choose_spec.choose_spec.choose_spec.choose_spec
        rw [hmk_eval]
        exact and_congr (Set.ext_iff.1 hspec.2.1 x).symm (Set.ext_iff.1 hspec.2.2 y).symm
      · exact absurd ⟨hA, hB⟩ h
    have hC_deriv : IsSemanticResDerivation φ C := by
      intro j
      by_cases hne : (G.alice j).Nonempty ∧ (G.bob j).Nonempty
      · have hj := hsol.2 j
        cases hk : G.kind j with
        | inr c =>
          rw [hk] at hj
          obtain ⟨x₁, hx₁⟩ := hne.1
          obtain ⟨y₁, hy₁⟩ := hne.2
          refine Or.inl ⟨c, (hj x₁ hx₁ y₁ hy₁).1, fun σ hσ => ?_⟩
          by_contra hnf
          have hf : (C j).eval σ = false := Bool.eq_false_iff.2 hnf
          let x : V₁ → Bool := σ ∘ Sum.inl
          let y : V₂ → Bool := σ ∘ Sum.inr
          have hxy : Sum.elim x y = σ := sum_elim_comp σ
          rw [← hxy] at hf hσ
          obtain ⟨hx, hy⟩ := (hC_eval_false j hne.1 hne.2 x y).1 hf
          have hbad := (hj x hx y hy).2
          simp [hσ] at hbad
        | inl p =>
          rcases p with ⟨u₁, u₂⟩
          rw [hk] at hj
          let i₁ : Fin s := Fin.castLE j.isLt.le u₁
          let i₂ : Fin s := Fin.castLE j.isLt.le u₂
          refine Or.inr (Or.inr ⟨i₁, i₂, u₁.isLt, u₂.isLt, fun σ h₁ h₂ => ?_⟩)
          by_contra hnf
          have hf : (C j).eval σ = false := Bool.eq_false_iff.2 hnf
          let x : V₁ → Bool := σ ∘ Sum.inl
          let y : V₂ → Bool := σ ∘ Sum.inr
          have hxy : Sum.elim x y = σ := sum_elim_comp σ
          rw [← hxy] at hf h₁ h₂
          obtain ⟨hx, hy⟩ := (hC_eval_false j hne.1 hne.2 x y).1 hf
          rcases hj x hx y hy with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
          · have hf₁ := (hC_eval_false i₁ ⟨x, hx₁⟩ ⟨y, hy₁⟩ x y).2 ⟨hx₁, hy₁⟩
            simp [h₁] at hf₁
          · have hf₂ := (hC_eval_false i₂ ⟨x, hx₂⟩ ⟨y, hy₂⟩ x y).2 ⟨hx₂, hy₂⟩
            simp [h₂] at hf₂
      · refine Or.inl ⟨c₀, hc₀mem, fun σ hσ => ?_⟩
        dsimp only [C]
        simp only [hne, ↓reduceDIte]
        exact hcDefault_imp σ hσ
    -- At `G.root`, `G.alice G.root = univ` and `G.bob G.root = univ`, so `C G.root = []`.
    have hroot_nil : C G.root = [] := by
      refine Clause.eq_nil_of_forall_eval_false fun σ => ?_
      let x : V₁ → Bool := σ ∘ Sum.inl
      let y : V₂ → Bool := σ ∘ Sum.inr
      have hxy : Sum.elim x y = σ := sum_elim_comp σ
      rw [← hxy]
      exact (hC_eval_false G.root ⟨x, hsol.1.1 (Set.mem_univ x)⟩
        ⟨y, hsol.1.2 (Set.mem_univ y)⟩ x y).2 ⟨hsol.1.1 (Set.mem_univ x), hsol.1.2 (Set.mem_univ y)⟩
    exact ⟨C, ⟨hC_deriv, G.root, hroot_nil⟩, hC_width⟩
  · rintro ⟨C, hC, hw⟩
    -- Note `φ` must be nonempty because `φ` is unsatisfiable.
    have hφne : ∃ c ∈ φ, True := by
      by_contra h
      push Not at h
      have hsat : φ.Satisfiable :=
        ⟨fun _ => false, (CNF.eval_eq_true_iff _ φ).2 fun c hc => (h c hc).elim⟩
      exact hC.not_satisfiable hsat
    obtain ⟨c₀, hc₀, -⟩ := hφne
    obtain ⟨r, hr⟩ := hC.2
    let kind : (j : Fin s) → (Fin j × Fin j) ⊕ Clause (V₁ ⊕ V₂) := fun j =>
      if h₁ : ∃ c ∈ φ, ∀ σ : V₁ ⊕ V₂ → Bool, c.eval σ = true → (C j).eval σ = true then
        .inr h₁.choose
      else if h₂ : ∀ σ : V₁ ⊕ V₂ → Bool, (C j).eval σ = true then
        .inr c₀
      else if h₃ : ∃ i₁ i₂ : Fin s, i₁ < j ∧ i₂ < j ∧
          ∀ σ, (C i₁).eval σ = true → (C i₂).eval σ = true → (C j).eval σ = true then
        .inl (⟨h₃.choose.val, h₃.choose_spec.choose_spec.1⟩,
              ⟨h₃.choose_spec.choose.val, h₃.choose_spec.choose_spec.2.1⟩)
      else .inr c₀
    let G : RectangleDAG (V₁ → Bool) (V₂ → Bool) (Clause (V₁ ⊕ V₂)) s :=
      { alice := fun j => clauseAlice (C j)
        bob := fun j => clauseBob (C j)
        kind := kind
        root := r }
    refine ⟨G, fun j => ?_, ⟨⟨?_, ?_⟩, fun j => ?_⟩⟩
    · rcases isSubcubeRect_clause (C j) with hempty | ⟨I₁, I₂, a₁, a₂, hcard, hA, hB⟩
      · exact Or.inl hempty
      · exact Or.inr ⟨I₁, I₂, a₁, a₂, hcard.trans (hw j), hA, hB⟩
    · intro x _ v b hm; simp [G, hr] at hm
    · intro y _ v b hm; simp [G, hr] at hm
    · dsimp only [G, kind]
      split_ifs with h₁ h₂ h₃
      · intro x hx y hy
        obtain ⟨hc, himp⟩ := h₁.choose_spec
        refine ⟨hc, ?_⟩
        by_contra hnf
        have htrue : h₁.choose.eval (Sum.elim x y) = true := Bool.eq_true_of_not_eq_false hnf
        have hCj := himp (Sum.elim x y) htrue
        have hfalse := (clause_eval_false_iff_mem_rect (C j) x y).2 ⟨hx, hy⟩
        simp [hCj] at hfalse
      · intro x hx y hy
        have hCj := h₂ (Sum.elim x y)
        have hfalse := (clause_eval_false_iff_mem_rect (C j) x y).2 ⟨hx, hy⟩
        simp [hCj] at hfalse
      · intro x hx y hy
        have hfalse := (clause_eval_false_iff_mem_rect (C j) x y).2 ⟨hx, hy⟩
        have himp := h₃.choose_spec.choose_spec.2.2 (Sum.elim x y)
        by_cases h1 : (C h₃.choose).eval (Sum.elim x y) = false
        · exact Or.inl ((clause_eval_false_iff_mem_rect _ x y).1 h1)
        · by_cases h2 : (C h₃.choose_spec.choose).eval (Sum.elim x y) = false
          · exact Or.inr ((clause_eval_false_iff_mem_rect _ x y).1 h2)
          · have hCj := himp (Bool.eq_true_of_not_eq_false h1) (Bool.eq_true_of_not_eq_false h2)
            simp [hCj] at hfalse
      · exfalso
        rcases hC.1 j with h | h | h
        · exact h₁ h
        · exact h₂ h
        · exact h₃ h

end SemanticResolution

/-! ### Part 3: Semantic Cutting Planes and Halfspace-DAGs -/

section SemanticCuttingPlanes

variable {V V₁ V₂ X Y O : Type*}

/-- The falsified-inequality search problem of a system `Γ` of integer linear inequalities: given
a 0/1 assignment `σ`, find an inequality `I ∈ Γ` violated by `σ`. -/
def ineqSearch (Γ : Set (Ineq V)) (σ : V → Bool) (I : Ineq V) : Prop :=
  I ∈ Γ ∧ ¬ I.Holds σ

/-- A **semantic Cutting Planes derivation** of length `s` from a set `Γ` of integer linear
inequalities: each line `L j` is semantically implied over `{0, 1}^V` by an inequality in `Γ`,
holds for every 0/1 assignment, or is semantically implied by two earlier lines. -/
def IsSemanticCPDerivation (Γ : Set (Ineq V)) {s : ℕ} (L : Fin s → Ineq V) : Prop :=
  ∀ j : Fin s,
    (∃ I ∈ Γ, ∀ σ : V → Bool, I.Holds σ → (L j).Holds σ) ∨
    (∀ σ : V → Bool, (L j).Holds σ) ∨
    ∃ i₁ i₂ : Fin s, i₁ < j ∧ i₂ < j ∧
      ∀ σ : V → Bool, (L i₁).Holds σ → (L i₂).Holds σ → (L j).Holds σ

/-- A **semantic Cutting Planes refutation** of `Γ`: a semantic Cutting Planes derivation
containing an unsatisfiable inequality. -/
def IsSemanticCPRefutation (Γ : Set (Ineq V)) {s : ℕ} (L : Fin s → Ineq V) : Prop :=
  IsSemanticCPDerivation Γ L ∧ ∃ r : Fin s, ∀ σ : V → Bool, ¬ (L r).Holds σ

/-- Soundness of semantic Cutting Planes refutations. -/
theorem IsSemanticCPRefutation.not_exists_holds {Γ : Set (Ineq V)} {s : ℕ} {L : Fin s → Ineq V}
    (hL : IsSemanticCPRefutation Γ L) : ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ := by
  rintro ⟨σ, hσ⟩
  have hholds : ∀ j : Fin s, (L j).Holds σ := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      rcases hL.1 j with ⟨I, hI, himp⟩ | htaut | ⟨i₁, i₂, h₁, h₂, himp⟩
      · exact himp σ (hσ I hI)
      · exact htaut σ
      · exact himp σ (ih i₁ h₁) (ih i₂ h₂)
  obtain ⟨r, hr⟩ := hL.2
  exact hr σ (hholds r)

/-- Every syntactic Cutting Planes refutation induces a semantic Cutting Planes refutation of the
exact same size (using only lines from the syntactic proof). -/
theorem CuttingPlanes.IsProof.exists_isSemanticCPRefutation {Γ : Set (Ineq V)}
    {ls : List (Ineq V)} (h : CuttingPlanes.IsProof Γ ls) (hcontra : Ineq.contra ∈ ls) :
    ∃ L : Fin ls.length → Ineq V,
      IsSemanticCPRefutation Γ L ∧ ∀ j : Fin ls.length, L j ∈ ls := by
  have liftPrev : ∀ (E : Ineq V) (ls' : List (Ineq V)),
      IsSemanticCPDerivation Γ (revGet ls') →
      ∀ j : Fin (E :: ls').length, j.val < ls'.length →
        (∃ I ∈ Γ, ∀ σ, I.Holds σ → (revGet (E :: ls') j).Holds σ) ∨
        (∀ σ, (revGet (E :: ls') j).Holds σ) ∨
        ∃ i₁ i₂ : Fin (E :: ls').length, i₁ < j ∧ i₂ < j ∧
          ∀ σ, (revGet (E :: ls') i₁).Holds σ →
               (revGet (E :: ls') i₂).Holds σ →
               (revGet (E :: ls') j).Holds σ := by
    intro E ls' ih j hjlt
    rw [revGet_cons_lt E ls' j hjlt]
    rcases ih ⟨j.val, hjlt⟩ with ⟨I, hI, himp⟩ | htaut | ⟨i₁, i₂, hi₁, hi₂, himp⟩
    · exact Or.inl ⟨I, hI, himp⟩
    · exact Or.inr (Or.inl htaut)
    · refine Or.inr (Or.inr ⟨⟨i₁.val, Nat.lt_succ_of_lt i₁.isLt⟩,
        ⟨i₂.val, Nat.lt_succ_of_lt i₂.isLt⟩, hi₁, hi₂, fun σ h₁ h₂ => ?_⟩)
      rw [revGet_cons_lt E ls' ⟨i₁.val, _⟩ i₁.isLt] at h₁
      rw [revGet_cons_lt E ls' ⟨i₂.val, _⟩ i₂.isLt] at h₂
      exact himp σ h₁ h₂
  have hderiv : ∀ (ls' : List (Ineq V)), CuttingPlanes.IsProof Γ ls' →
      IsSemanticCPDerivation Γ (revGet ls') := by
    intro ls' hp
    induction hp with
    | nil => intro j; exact Fin.elim0 j
    | @hyp ls' I hp hI ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · rw [revGet_cons_last I ls' j hlast]
        exact Or.inl ⟨I, hI, fun _ hσ => hσ⟩
      · exact liftPrev I ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
    | @nonneg ls' hp v ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · rw [revGet_cons_last _ ls' j hlast]
        exact Or.inr (Or.inl fun σ => Ineq.holds_nonneg σ v)
      · exact liftPrev _ ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
    | @leOne ls' hp v ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · rw [revGet_cons_last _ ls' j hlast]
        exact Or.inr (Or.inl fun σ => Ineq.holds_leOne σ v)
      · exact liftPrev _ ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
    | @add ls' I J hp hI hJ ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem (List.mem_reverse.2 hI)
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem (List.mem_reverse.2 hJ)
        have hk₁' : k₁ < ls'.length := by simpa using hk₁
        have hk₂' : k₂ < ls'.length := by simpa using hk₂
        refine Or.inr (Or.inr ⟨⟨k₁, by simp; omega⟩, ⟨k₂, by simp; omega⟩,
          by change k₁ < j.val; omega, by change k₂ < j.val; omega, fun σ hσ₁ hσ₂ => ?_⟩)
        rw [revGet_cons_last _ ls' j hlast]
        rw [revGet_cons_lt _ ls' ⟨k₁, _⟩ hk₁'] at hσ₁
        rw [revGet_cons_lt _ ls' ⟨k₂, _⟩ hk₂'] at hσ₂
        have heq₁ : revGet ls' ⟨k₁, hk₁'⟩ = I := hget₁
        have heq₂ : revGet ls' ⟨k₂, hk₂'⟩ = J := hget₂
        rw [heq₁] at hσ₁; rw [heq₂] at hσ₂
        exact hσ₁.add hσ₂
      · exact liftPrev _ ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
    | @smul ls' I hp c _ hI ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem (List.mem_reverse.2 hI)
        have hk₁' : k₁ < ls'.length := by simpa using hk₁
        refine Or.inr (Or.inr ⟨⟨k₁, by simp; omega⟩, ⟨k₁, by simp; omega⟩,
          by change k₁ < j.val; omega, by change k₁ < j.val; omega, fun σ hσ₁ _ => ?_⟩)
        rw [revGet_cons_last _ ls' j hlast]
        rw [revGet_cons_lt _ ls' ⟨k₁, _⟩ hk₁'] at hσ₁
        have heq₁ : revGet ls' ⟨k₁, hk₁'⟩ = I := hget₁
        rw [heq₁] at hσ₁
        exact hσ₁.nsmul c
      · exact liftPrev _ ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
    | @div ls' I hp c _ hdvd hI ih =>
      intro j
      by_cases hlast : j.val = ls'.length
      · obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem (List.mem_reverse.2 hI)
        have hk₁' : k₁ < ls'.length := by simpa using hk₁
        refine Or.inr (Or.inr ⟨⟨k₁, by simp; omega⟩, ⟨k₁, by simp; omega⟩,
          by change k₁ < j.val; omega, by change k₁ < j.val; omega, fun σ hσ₁ _ => ?_⟩)
        rw [revGet_cons_last _ ls' j hlast]
        rw [revGet_cons_lt _ ls' ⟨k₁, _⟩ hk₁'] at hσ₁
        have heq₁ : revGet ls' ⟨k₁, hk₁'⟩ = I := hget₁
        rw [heq₁] at hσ₁
        exact hσ₁.div hdvd
      · exact liftPrev _ ls' ih j (by have := j.isLt; simp only [List.length_cons] at this; omega)
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem (List.mem_reverse.2 hcontra)
  have hr' : r < ls.length := by simpa using hr
  refine ⟨revGet ls, ⟨hderiv ls h, ⟨⟨r, hr'⟩, fun σ => ?_⟩⟩,
    fun j => List.mem_reverse.1 (List.getElem_mem _)⟩
  have hLr : revGet ls ⟨r, hr'⟩ = Ineq.contra := hget
  rw [hLr]
  exact Ineq.not_holds_contra σ

/-- A topologically ordered **halfspace-DAG** (triangle / threshold DAG) of size `s`: each node
`j : Fin s` carries the halfspace `{(x, y) | aliceVal j x + bobVal j y < thresh j}` and is either
an internal node covered by its two strictly earlier children or a monochromatic leaf. -/
structure HalfspaceDAG (X Y O : Type*) (s : ℕ) where
  /-- Alice's integer score at node `j`. -/
  aliceVal : Fin s → X → ℤ
  /-- Bob's integer score at node `j`. -/
  bobVal : Fin s → Y → ℤ
  /-- The strict upper threshold at node `j`. -/
  thresh : Fin s → ℤ
  /-- Either a pair of strictly earlier children or an output label. -/
  kind : (j : Fin s) → (Fin j × Fin j) ⊕ O
  /-- The root node of the DAG. -/
  root : Fin s

namespace HalfspaceDAG

variable {s : ℕ}

/-- Membership of `(x, y)` in the halfspace at node `j`. -/
def mem (H : HalfspaceDAG X Y O s) (j : Fin s) (x : X) (y : Y) : Prop :=
  H.aliceVal j x + H.bobVal j y < H.thresh j

/-- A halfspace-DAG **solves** `R` on `U × V` when the root halfspace covers `U × V`, every
internal node's halfspace is covered by the union of its two children's halfspaces, and every leaf
halfspace is monochromatic for its label. -/
def Solves (H : HalfspaceDAG X Y O s) (R : X → Y → O → Prop) (U : Set X) (V : Set Y) : Prop :=
  (∀ x ∈ U, ∀ y ∈ V, H.mem H.root x y) ∧
    ∀ j : Fin s,
      match H.kind j with
      | .inl (u₁, u₂) =>
          ∀ x y, H.mem j x y →
            H.mem (Fin.castLE j.isLt.le u₁) x y ∨ H.mem (Fin.castLE j.isLt.le u₂) x y
      | .inr o =>
          ∀ x y, H.mem j x y → R x y o

/-- Soundness of halfspace-DAGs: every pair in `U × V` reaches a monochromatic leaf. -/
theorem Solves.solves_search {H : HalfspaceDAG X Y O s} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hH : H.Solves R U V) {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ V) :
    ∃ o : O, R x y o := by
  have hgo : ∀ j : Fin s, H.mem j x y → ∃ o : O, R x y o := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      intro hmem
      have hj := hH.2 j
      cases hk : H.kind j with
      | inr o =>
        rw [hk] at hj
        exact ⟨o, hj x y hmem⟩
      | inl p =>
        rcases p with ⟨u₁, u₂⟩
        rw [hk] at hj
        rcases hj x y hmem with h₁ | h₂
        · exact ih (Fin.castLE j.isLt.le u₁) u₁.isLt h₁
        · exact ih (Fin.castLE j.isLt.le u₂) u₂.isLt h₂
  exact hgo H.root (hH.1 x hx y hy)

end HalfspaceDAG

/-- Alice's linear contribution to an inequality `I` on `V₁ ⊕ V₂`. -/
noncomputable def ineqLhsLeft (I : Ineq (V₁ ⊕ V₂)) (x : V₁ → Bool) : ℤ :=
  I.lhs (Sum.elim x fun _ => false)

/-- Bob's linear contribution to an inequality `I` on `V₁ ⊕ V₂`. -/
noncomputable def ineqLhsRight (I : Ineq (V₁ ⊕ V₂)) (y : V₂ → Bool) : ℤ :=
  I.lhs (Sum.elim (fun _ => false) y)

/-- The left-hand side of an inequality on `V₁ ⊕ V₂` splits additively into Alice's and Bob's
contributions. -/
theorem ineq_lhs_sum_elim (I : Ineq (V₁ ⊕ V₂)) (x : V₁ → Bool) (y : V₂ → Bool) :
    I.lhs (Sum.elim x y) = ineqLhsLeft I x + ineqLhsRight I y := by
  unfold ineqLhsLeft ineqLhsRight
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v with
  | inl u => simp
  | inr u => simp

/-- An assignment `(x, y)` violates `I` iff `ineqLhsLeft I x + ineqLhsRight I y < I.bound`. -/
theorem ineq_not_holds_sum_elim_iff (I : Ineq (V₁ ⊕ V₂)) (x : V₁ → Bool) (y : V₂ → Bool) :
    ¬ I.Holds (Sum.elim x y) ↔ ineqLhsLeft I x + ineqLhsRight I y < I.bound := by
  rw [Ineq.Holds, ineq_lhs_sum_elim, not_le]

/-- A halfspace-DAG on `(V₁ → Bool) × (V₂ → Bool)` is **linear** when every node's halfspace is
the falsified set of an integer linear inequality `I : Ineq (V₁ ⊕ V₂)`. -/
def HalfspaceDAG.IsLinear {s : ℕ} (H : HalfspaceDAG (V₁ → Bool) (V₂ → Bool) O s) : Prop :=
  ∀ j : Fin s, ∃ I : Ineq (V₁ ⊕ V₂),
    H.aliceVal j = ineqLhsLeft I ∧ H.bobVal j = ineqLhsRight I ∧ H.thresh j = I.bound

/-- **Exact equivalence between semantic Cutting Planes and linear halfspace-DAGs**: for any
system `Γ` of integer linear inequalities on `V₁ ⊕ V₂` and any size `s`, `Γ` has a semantic Cutting
Planes refutation of size `s` if and only if there is a linear halfspace-DAG of size `s` solving
`splitSearch (ineqSearch Γ)` on all assignments. -/
theorem exists_linearHalfspaceDAG_iff_semanticCPRefutation {Γ : Set (Ineq (V₁ ⊕ V₂))} {s : ℕ} :
    (∃ H : HalfspaceDAG (V₁ → Bool) (V₂ → Bool) (Ineq (V₁ ⊕ V₂)) s,
        H.IsLinear ∧ H.Solves (splitSearch (ineqSearch Γ)) Set.univ Set.univ) ↔
    (∃ L : Fin s → Ineq (V₁ ⊕ V₂), IsSemanticCPRefutation Γ L) := by
  classical
  constructor
  · rintro ⟨H, hlin, hsol⟩
    choose L hL using hlin
    have hmem_iff : ∀ j (x : V₁ → Bool) (y : V₂ → Bool),
        H.mem j x y ↔ ¬ (L j).Holds (Sum.elim x y) := by
      intro j x y
      obtain ⟨hA, hB, hT⟩ := hL j
      rw [HalfspaceDAG.mem, hA, hB, hT, ineq_not_holds_sum_elim_iff]
    refine ⟨L, fun j => ?_, H.root, fun σ => ?_⟩
    · have hj := hsol.2 j
      cases hk : H.kind j with
      | inr I =>
        rw [hk] at hj
        by_cases hne : ∃ x y, H.mem j x y
        · obtain ⟨x₀, y₀, hxy₀⟩ := hne
          refine Or.inl ⟨I, (hj x₀ y₀ hxy₀).1, fun σ hI => ?_⟩
          by_contra hnf
          let x : V₁ → Bool := σ ∘ Sum.inl
          let y : V₂ → Bool := σ ∘ Sum.inr
          have hxy : Sum.elim x y = σ := sum_elim_comp σ
          rw [← hxy] at hI hnf
          exact (hj x y ((hmem_iff j x y).2 hnf)).2 hI
        · push Not at hne
          refine Or.inr (Or.inl fun σ => ?_)
          let x : V₁ → Bool := σ ∘ Sum.inl
          let y : V₂ → Bool := σ ∘ Sum.inr
          have hxy : Sum.elim x y = σ := sum_elim_comp σ
          rw [← hxy]
          by_contra hnf
          exact hne x y ((hmem_iff j x y).2 hnf)
      | inl p =>
        rcases p with ⟨u₁, u₂⟩
        rw [hk] at hj
        refine Or.inr (Or.inr ⟨Fin.castLE j.isLt.le u₁, Fin.castLE j.isLt.le u₂,
          u₁.isLt, u₂.isLt, fun σ h₁ h₂ => ?_⟩)
        let x : V₁ → Bool := σ ∘ Sum.inl
        let y : V₂ → Bool := σ ∘ Sum.inr
        have hxy : Sum.elim x y = σ := sum_elim_comp σ
        rw [← hxy] at h₁ h₂ ⊢
        by_contra hnf
        rcases hj x y ((hmem_iff j x y).2 hnf) with hm₁ | hm₂
        · exact (hmem_iff _ x y).1 hm₁ h₁
        · exact (hmem_iff _ x y).1 hm₂ h₂
    · let x : V₁ → Bool := σ ∘ Sum.inl
      let y : V₂ → Bool := σ ∘ Sum.inr
      have hxy : Sum.elim x y = σ := sum_elim_comp σ
      rw [← hxy]
      exact (hmem_iff H.root x y).1 (hsol.1 x (Set.mem_univ x) y (Set.mem_univ y))
  · rintro ⟨L, hL⟩
    have hΓne : ∃ I ∈ Γ, True := by
      by_contra h
      push Not at h
      exact hL.not_exists_holds ⟨fun _ => false, fun I hI => (h I hI).elim⟩
    obtain ⟨I₀, -, -⟩ := hΓne
    obtain ⟨r, hr⟩ := hL.2
    let kind : (j : Fin s) → (Fin j × Fin j) ⊕ Ineq (V₁ ⊕ V₂) := fun j =>
      if h₁ : ∃ I ∈ Γ, ∀ σ, I.Holds σ → (L j).Holds σ then
        .inr h₁.choose
      else if h₂ : ∀ σ, (L j).Holds σ then
        .inr I₀
      else if h₃ : ∃ i₁ i₂ : Fin s, i₁ < j ∧ i₂ < j ∧
          ∀ σ, (L i₁).Holds σ → (L i₂).Holds σ → (L j).Holds σ then
        .inl (⟨h₃.choose.val, h₃.choose_spec.choose_spec.1⟩,
              ⟨h₃.choose_spec.choose.val, h₃.choose_spec.choose_spec.2.1⟩)
      else .inr I₀
    let H : HalfspaceDAG (V₁ → Bool) (V₂ → Bool) (Ineq (V₁ ⊕ V₂)) s :=
      { aliceVal := fun j => ineqLhsLeft (L j)
        bobVal := fun j => ineqLhsRight (L j)
        thresh := fun j => (L j).bound
        kind := kind
        root := r }
    refine ⟨H, fun j => ⟨L j, rfl, rfl, rfl⟩,
      ⟨fun x _ y _ => (ineq_not_holds_sum_elim_iff (L r) x y).1 (hr _), fun j => ?_⟩⟩
    dsimp only [H, kind]
    split_ifs with h₁ h₂ h₃
    · intro x y hmem
      obtain ⟨hI, himp⟩ := h₁.choose_spec
      exact ⟨hI, fun h => (ineq_not_holds_sum_elim_iff (L j) x y).2 hmem (himp _ h)⟩
    · intro x y hmem
      exact absurd (h₂ (Sum.elim x y)) ((ineq_not_holds_sum_elim_iff (L j) x y).2 hmem)
    · intro x y hmem
      have hnf := (ineq_not_holds_sum_elim_iff (L j) x y).2 hmem
      have himp := h₃.choose_spec.choose_spec.2.2 (Sum.elim x y)
      by_cases h1 : (L h₃.choose).Holds (Sum.elim x y)
      · right
        exact (ineq_not_holds_sum_elim_iff _ x y).1 fun h2 => hnf (himp h1 h2)
      · left
        exact (ineq_not_holds_sum_elim_iff _ x y).1 h1
    · exfalso
      rcases hL.1 j with h | h | h
      · exact h₁ h
      · exact h₂ h
      · exact h₃ h

/-- Every rectangle-DAG is a halfspace-DAG of the exact same size whose Alice and Bob functions
take values in `{0, 1}`. -/
noncomputable def RectangleDAG.toHalfspaceDAG {s : ℕ} (G : RectangleDAG X Y O s) :
    HalfspaceDAG X Y O s where
  aliceVal j x := by
    classical exact if x ∈ G.alice j then 0 else 1
  bobVal j y := by
    classical exact if y ∈ G.bob j then 0 else 1
  thresh _ := 1
  kind := G.kind
  root := G.root

theorem RectangleDAG.mem_toHalfspaceDAG_iff {s : ℕ} (G : RectangleDAG X Y O s) (j : Fin s)
    (x : X) (y : Y) : G.toHalfspaceDAG.mem j x y ↔ x ∈ G.alice j ∧ y ∈ G.bob j := by
  classical
  unfold HalfspaceDAG.mem RectangleDAG.toHalfspaceDAG
  by_cases hx : x ∈ G.alice j <;> by_cases hy : y ∈ G.bob j <;> simp [hx, hy]

theorem RectangleDAG.Solves.toHalfspaceDAG {s : ℕ} {G : RectangleDAG X Y O s}
    {R : X → Y → O → Prop} {U : Set X} {V : Set Y} (hG : G.Solves R U V) :
    G.toHalfspaceDAG.Solves R U V := by
  refine ⟨fun x hx y hy => (G.mem_toHalfspaceDAG_iff G.root x y).2 ⟨hG.1.1 hx, hG.1.2 hy⟩,
    fun j => ?_⟩
  have hj := hG.2 j
  change match G.kind j with
    | .inl (u₁, u₂) => ∀ x y, G.toHalfspaceDAG.mem j x y →
        G.toHalfspaceDAG.mem (Fin.castLE j.isLt.le u₁) x y ∨
        G.toHalfspaceDAG.mem (Fin.castLE j.isLt.le u₂) x y
    | .inr o => ∀ x y, G.toHalfspaceDAG.mem j x y → R x y o
  cases hk : G.kind j with
  | inr o =>
    rw [hk] at hj
    intro x y h
    obtain ⟨hx, hy⟩ := (G.mem_toHalfspaceDAG_iff j x y).1 h
    exact hj x hx y hy
  | inl p =>
    rcases p with ⟨u₁, u₂⟩
    rw [hk] at hj
    intro x y h
    obtain ⟨hx, hy⟩ := (G.mem_toHalfspaceDAG_iff j x y).1 h
    rcases hj x hx y hy with h₁ | h₂
    · exact Or.inl ((G.mem_toHalfspaceDAG_iff _ x y).2 h₁)
    · exact Or.inr ((G.mem_toHalfspaceDAG_iff _ x y).2 h₂)

/-! #### Monotone threshold decomposition: bounded-range halfspace-DAGs to rectangle-DAGs -/

/-- The canonical threshold rectangle `T(j, t) = {x | aliceVal j x ≤ t} × {y | bobVal j y <
thresh j - t}`, which always lies inside the halfspace at node `j`. -/
private def HalfspaceDAG.threshAlice {s : ℕ} (H : HalfspaceDAG X Y O s) (j : Fin s) (t : ℤ) :
    Set X :=
  {x | H.aliceVal j x ≤ t}

private def HalfspaceDAG.threshBob {s : ℕ} (H : HalfspaceDAG X Y O s) (j : Fin s) (t : ℤ) :
    Set Y :=
  {y | H.bobVal j y < H.thresh j - t}

private theorem HalfspaceDAG.thresh_subset_mem {s : ℕ} (H : HalfspaceDAG X Y O s)
    (j : Fin s) (t : ℤ) {x : X} {y : Y}
    (hx : x ∈ H.threshAlice j t) (hy : y ∈ H.threshBob j t) : H.mem j x y := by
  have hx' : H.aliceVal j x ≤ t := hx
  have hy' : H.bobVal j y < H.thresh j - t := hy
  unfold HalfspaceDAG.mem
  omega

/-- Any nonempty-Alice rectangle contained in the halfspace at node `u` fits inside a single
threshold rectangle `T(u, t)` for some `t ∈ S`. -/
private theorem HalfspaceDAG.exists_subset_thresh_of_nonempty {s : ℕ}
    (H : HalfspaceDAG X Y O s) (u : Fin s) (S : Finset ℤ)
    (hS : ∀ x, H.aliceVal u x ∈ S) {A : Set X} {B : Set Y} (hA : A.Nonempty)
    (hsub : ∀ x ∈ A, ∀ y ∈ B, H.mem u x y) :
    ∃ t ∈ S, A ⊆ H.threshAlice u t ∧ B ⊆ H.threshBob u t := by
  classical
  let M := S.filter fun t => ∃ x ∈ A, H.aliceVal u x = t
  obtain ⟨x₀, hx₀⟩ := hA
  have hMne : M.Nonempty := ⟨H.aliceVal u x₀, Finset.mem_filter.2 ⟨hS x₀, x₀, hx₀, rfl⟩⟩
  let t := M.max' hMne
  have htM : t ∈ M := Finset.max'_mem M hMne
  obtain ⟨htS, xStar, hxStarA, hxStarEq⟩ := Finset.mem_filter.1 htM
  refine ⟨t, htS, fun x hx => ?_, fun y hy => ?_⟩
  · exact Finset.le_max' M _ (Finset.mem_filter.2 ⟨hS x, x, hx, rfl⟩)
  · have hmem : H.aliceVal u xStar + H.bobVal u y < H.thresh u := hsub xStar hxStarA y hy
    change H.bobVal u y < H.thresh u - t
    omega

/-- Monotone threshold peeling: cover any rectangle `A × B ⊆ H_{u₁} ∪ H_{u₂}` with
`aliceVal u₁ '' A ⊆ K` using existing threshold nodes for `u₁` and `u₂`, adding at most
`2 * K.card` nodes to `st`. -/
private theorem HalfspaceDAG.peel_cover {s : ℕ} (H : HalfspaceDAG X Y O s)
    {R : X → Y → O → Prop} (o₀ : O) (u₁ u₂ : Fin s) (S₁ S₂ : Finset ℤ)
    (hS₂ : ∀ x, H.aliceVal u₂ x ∈ S₂)
    (st : DAGState X Y O) (hst : st.Valid R)
    (idx₁ : ∀ t ∈ S₁, Fin st.size)
    (hidx₁ : ∀ t (ht : t ∈ S₁),
      H.threshAlice u₁ t ⊆ st.alice (idx₁ t ht) ∧ H.threshBob u₁ t ⊆ st.bob (idx₁ t ht))
    (idx₂ : ∀ t ∈ S₂, Fin st.size)
    (hidx₂ : ∀ t (ht : t ∈ S₂),
      H.threshAlice u₂ t ⊆ st.alice (idx₂ t ht) ∧ H.threshBob u₂ t ⊆ st.bob (idx₂ t ht)) :
    ∀ (K : Finset ℤ), K ⊆ S₁ → ∀ (A : Set X) (B : Set Y),
      (∀ x ∈ A, H.aliceVal u₁ x ∈ K) →
      (∀ x ∈ A, ∀ y ∈ B, H.mem u₁ x y ∨ H.mem u₂ x y) →
      ∃ (st' : DAGState X Y O) (r : Fin st'.size),
        st'.Valid R ∧ DAGState.Extends st st' ∧
        st'.size ≤ st.size + (2 * K.card + 1) ∧
        A ⊆ st'.alice r ∧ B ⊆ st'.bob r := by
  classical
  intro K
  induction hcard : K.card using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    intro hKS₁ A B hAK hcov
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · -- `K = ∅` forces `A = ∅`, so `A × B` is an empty leaf.
      have hAe : ∀ x ∈ A, ∀ y ∈ B, R x y o₀ := fun x hx =>
        absurd (hAK x hx) (Finset.notMem_empty _)
      exact ⟨st.push A B (.inr o₀), Fin.last st.size, hst.push_leaf hAe,
        DAGState.extends_push _ _ _ _, by simp [DAGState.push],
        by simp [DAGState.alice_last_push], by simp [DAGState.bob_last_push]⟩
    · let tMax := K.max' hKne
      have htMaxK : tMax ∈ K := Finset.max'_mem K hKne
      have htMaxS₁ : tMax ∈ S₁ := hKS₁ htMaxK
      let K' := K.erase tMax
      have hK'card : K'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem htMaxK
      let B₁ : Set Y := B ∩ {y | H.bobVal u₁ y < H.thresh u₁ - tMax}
      let B₂ : Set Y := B ∩ {y | H.thresh u₁ - tMax ≤ H.bobVal u₁ y}
      let A_eq : Set X := A ∩ {x | H.aliceVal u₁ x = tMax}
      let A_lt : Set X := A ∩ {x | H.aliceVal u₁ x ≠ tMax}
      -- `A × B₁` is already contained in node `idx₁ tMax htMaxS₁`.
      have hAB₁ : A ⊆ st.alice (idx₁ tMax htMaxS₁) ∧ B₁ ⊆ st.bob (idx₁ tMax htMaxS₁) := by
        refine ⟨fun x hx => (hidx₁ tMax htMaxS₁).1 ?_, fun y hy => (hidx₁ tMax htMaxS₁).2 hy.2⟩
        exact Finset.le_max' K _ (hAK x hx)
      -- Recurse on `A_lt × B₂` with `K'`.
      have hAltK' : ∀ x ∈ A_lt, H.aliceVal u₁ x ∈ K' := fun x hx =>
        Finset.mem_erase.2 ⟨hx.2, hAK x hx.1⟩
      obtain ⟨st₁, r_lt, hst₁, hext₁, hsize₁, hAlt, hB₂lt⟩ :=
        ih K'.card hK'card K' rfl ((Finset.erase_subset _ _).trans hKS₁) A_lt B₂ hAltK'
          (fun x hx y hy => hcov x hx.1 y hy.1)
      -- Now handle `A_eq × B₂ ⊆ H_{u₂}`.
      have hAeq_sub : ∀ x ∈ A_eq, ∀ y ∈ B₂, H.mem u₂ x y := by
        intro x hx y hy
        rcases hcov x hx.1 y hy.1 with h₁ | h₂
        · exfalso
          unfold HalfspaceDAG.mem at h₁
          have hx' : H.aliceVal u₁ x = tMax := hx.2
          have hy' : H.thresh u₁ - tMax ≤ H.bobVal u₁ y := hy.2
          omega
        · exact h₂
      -- Obtain a node `r_mid` covering `A × B₂` in `st₂` with at most 1 extra node (or 0 if
      -- `A_eq` is empty, since then `A × B₂ = A_lt × B₂`!).
      have hmid : ∃ (st₂ : DAGState X Y O) (r_mid : Fin st₂.size),
          st₂.Valid R ∧ DAGState.Extends st st₂ ∧
          st₂.size ≤ st₁.size + 1 ∧ A ⊆ st₂.alice r_mid ∧ B₂ ⊆ st₂.bob r_mid := by
        by_cases hAeq : A_eq.Nonempty
        · obtain ⟨t₂, ht₂S₂, hAt₂, hBt₂⟩ :=
            H.exists_subset_thresh_of_nonempty u₂ S₂ hS₂ hAeq hAeq_sub
          let i₂' : Fin st₁.size := Fin.castLE hext₁.le (idx₂ t₂ ht₂S₂)
          have hcov_mid : ∀ x ∈ A, ∀ y ∈ B₂,
              (x ∈ st₁.alice i₂' ∧ y ∈ st₁.bob i₂') ∨
              (x ∈ st₁.alice r_lt ∧ y ∈ st₁.bob r_lt) := by
            intro x hx y hy
            by_cases hxeq : H.aliceVal u₁ x = tMax
            · left
              exact ⟨hext₁.alice_eq _ ▸ (hidx₂ t₂ ht₂S₂).1 (hAt₂ ⟨hx, hxeq⟩),
                hext₁.bob_eq _ ▸ (hidx₂ t₂ ht₂S₂).2 (hBt₂ hy)⟩
            · right
              exact ⟨hAlt ⟨hx, hxeq⟩, hB₂lt hy⟩
          exact ⟨st₁.push A B₂ (.inl (i₂', r_lt)), Fin.last st₁.size,
            hst₁.push_node hcov_mid, hext₁.trans (DAGState.extends_push _ _ _ _),
            by simp [DAGState.push],
            by simp [DAGState.alice_last_push], by simp [DAGState.bob_last_push]⟩
        · refine ⟨st₁, r_lt, hst₁, hext₁, Nat.le_succ _, fun x hx => ?_, hB₂lt⟩
          have hne : H.aliceVal u₁ x ≠ tMax := fun heq => hAeq ⟨x, hx, heq⟩
          exact hAlt ⟨hx, hne⟩
      obtain ⟨st₂, r_mid, hst₂, hext₂, hsize₂, hAmid, hB₂mid⟩ := hmid
      -- Combine `A × B₁` (at `idx₁ tMax htMaxS₁`) and `A × B₂` (at `r_mid`) into `A × B`.
      let i₁' : Fin st₂.size := Fin.castLE hext₂.le (idx₁ tMax htMaxS₁)
      have hcov_top : ∀ x ∈ A, ∀ y ∈ B,
          (x ∈ st₂.alice i₁' ∧ y ∈ st₂.bob i₁') ∨
          (x ∈ st₂.alice r_mid ∧ y ∈ st₂.bob r_mid) := by
        intro x hx y hy
        by_cases hlt : H.bobVal u₁ y < H.thresh u₁ - tMax
        · left
          exact ⟨hext₂.alice_eq _ ▸ hAB₁.1 hx, hext₂.bob_eq _ ▸ hAB₁.2 ⟨hy, hlt⟩⟩
        · right
          exact ⟨hAmid hx, hB₂mid ⟨hy, le_of_not_gt hlt⟩⟩
      refine ⟨st₂.push A B (.inl (i₁', r_mid)), Fin.last st₂.size,
        hst₂.push_node hcov_top, hext₂.trans (DAGState.extends_push _ _ _ _), ?_,
        by simp [DAGState.alice_last_push], by simp [DAGState.bob_last_push]⟩
      have hK'eq : K'.card + 1 = K.card := Finset.card_erase_add_one htMaxK
      rw [DAGState.size_push]
      omega

/-- **Bounded-range halfspace-DAGs to rectangle-DAGs**: if a halfspace-DAG `H` of size `s` solves
`R` on `U × V` and every node's Alice function `H.aliceVal j` takes values in a finite set of
cardinality at most `r`, then there is a `RectangleDAG` solving `R` on `U × V` of size at most
`s * r * (2 * r + 1) + 1` (in fact at most `s * r * (2 * r + 1)` when `U` is nonempty). -/
theorem HalfspaceDAG.exists_rectangleDAG_of_range_le [Nonempty O] {s r : ℕ}
    {H : HalfspaceDAG X Y O s} {R : X → Y → O → Prop} {U : Set X} {V : Set Y}
    (hH : H.Solves R U V) (S : Fin s → Finset ℤ)
    (hS : ∀ j x, H.aliceVal j x ∈ S j) (hr : ∀ j, (S j).card ≤ r) :
    ∃ (s' : ℕ) (G : RectangleDAG X Y O s'),
      G.Solves R U V ∧ s' ≤ s * r * (2 * r + 1) + 1 := by
  classical
  obtain ⟨o₀⟩ := ‹Nonempty O›
  have hbuild : ∀ m ≤ s, ∃ st : DAGState X Y O, st.Valid R ∧
      st.size ≤ m * (r * (2 * r + 1)) ∧
      ∀ (j : Fin s), j.val < m → ∀ t ∈ S j,
        ∃ idx : Fin st.size, H.threshAlice j t ⊆ st.alice idx ∧ H.threshBob j t ⊆ st.bob idx := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨DAGState.empty, DAGState.valid_empty R, by simp,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨st₀, hst₀, hsize₀, hcov₀⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin s := ⟨m, hm⟩
      -- Add nodes covering `T(j, t)` for every `t ∈ S j` by induction on a list of values `L`.
      have hlist : ∀ (L : List ℤ), (∀ t ∈ L, t ∈ S j) →
          ∃ st : DAGState X Y O, st.Valid R ∧ DAGState.Extends st₀ st ∧
            st.size ≤ st₀.size + L.length * (2 * r + 1) ∧
            ∀ t ∈ L, ∃ idx : Fin st.size,
              H.threshAlice j t ⊆ st.alice idx ∧ H.threshBob j t ⊆ st.bob idx := by
        intro L
        induction L with
        | nil =>
          exact fun _ => ⟨st₀, hst₀, DAGState.Extends.refl st₀, by simp,
            fun _ ht => absurd ht List.not_mem_nil⟩
        | cons t ts iht =>
          intro hL
          obtain ⟨st₁, hst₁, hext₁, hsize₁, hcov₁⟩ :=
            iht fun t' ht' => hL t' (List.mem_cons_of_mem _ ht')
          have hj := hH.2 j
          cases hk : H.kind j with
          | inr o =>
            rw [hk] at hj
            have ho : ∀ x ∈ H.threshAlice j t, ∀ y ∈ H.threshBob j t, R x y o :=
              fun x hx y hy => hj x y (H.thresh_subset_mem j t hx hy)
            refine ⟨st₁.push (H.threshAlice j t) (H.threshBob j t) (.inr o),
              Fin.last st₁.size |> fun _ => hst₁.push_leaf ho,
              hext₁.trans (DAGState.extends_push _ _ _ _), ?_, fun t' ht' => ?_⟩
            · rw [DAGState.size_push, List.length_cons, Nat.succ_mul]
              omega
            · rcases List.mem_cons.1 ht' with rfl | ht'
              · exact ⟨Fin.last st₁.size, by simp [DAGState.alice_last_push],
                  by simp [DAGState.bob_last_push]⟩
              · obtain ⟨idx, hA, hB⟩ := hcov₁ t' ht'
                exact ⟨Fin.castSucc idx,
                  (DAGState.extends_push _ _ _ _).alice_eq idx ▸ hA,
                  (DAGState.extends_push _ _ _ _).bob_eq idx ▸ hB⟩
          | inl p =>
            rcases p with ⟨u₁, u₂⟩
            rw [hk] at hj
            let i₁ : Fin s := Fin.castLE j.isLt.le u₁
            let i₂ : Fin s := Fin.castLE j.isLt.le u₂
            have hidx₁ : ∀ t₁ ∈ S i₁, ∃ idx : Fin st₁.size,
                H.threshAlice i₁ t₁ ⊆ st₁.alice idx ∧ H.threshBob i₁ t₁ ⊆ st₁.bob idx :=
              fun t₁ ht₁ =>
                let ⟨idx, hA, hB⟩ := hcov₀ i₁ u₁.isLt t₁ ht₁
                ⟨Fin.castLE hext₁.le idx, hext₁.alice_eq idx ▸ hA, hext₁.bob_eq idx ▸ hB⟩
            have hidx₂ : ∀ t₂ ∈ S i₂, ∃ idx : Fin st₁.size,
                H.threshAlice i₂ t₂ ⊆ st₁.alice idx ∧ H.threshBob i₂ t₂ ⊆ st₁.bob idx :=
              fun t₂ ht₂ =>
                let ⟨idx, hA, hB⟩ := hcov₀ i₂ u₂.isLt t₂ ht₂
                ⟨Fin.castLE hext₁.le idx, hext₁.alice_eq idx ▸ hA, hext₁.bob_eq idx ▸ hB⟩
            choose f₁ hf₁ using hidx₁
            choose f₂ hf₂ using hidx₂
            obtain ⟨st₂, r_t, hst₂, hext₂, hsize₂, hA, hB⟩ :=
              H.peel_cover o₀ i₁ i₂ (S i₁) (S i₂) (hS i₂) st₁ hst₁ f₁ hf₁ f₂ hf₂
                (S i₁) Finset.Subset.rfl (H.threshAlice j t) (H.threshBob j t)
                (fun x _ => hS i₁ x)
                (fun x hx y hy => hj x y (H.thresh_subset_mem j t hx hy))
            have hri₁ := hr i₁
            refine ⟨st₂, hst₂, hext₁.trans hext₂, ?_, fun t' ht' => ?_⟩
            · rw [List.length_cons, Nat.succ_mul]
              omega
            · rcases List.mem_cons.1 ht' with rfl | ht'
              · exact ⟨r_t, hA, hB⟩
              · obtain ⟨idx, hA', hB'⟩ := hcov₁ t' ht'
                exact ⟨Fin.castLE hext₂.le idx, hext₂.alice_eq idx ▸ hA',
                  hext₂.bob_eq idx ▸ hB'⟩
      obtain ⟨st, hst, hext, hsize, hcovj⟩ :=
        hlist (S j).toList (fun t ht => (Finset.mem_toList).1 ht)
      refine ⟨st, hst, ?_, fun j' hj' t ht => ?_⟩
      · have hlen : (S j).toList.length ≤ r := by simpa using hr j
        have hmul := Nat.mul_le_mul_right (2 * r + 1) hlen
        rw [Nat.succ_mul]
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
        · obtain ⟨idx, hA, hB⟩ := hcov₀ j' hlt t ht
          exact ⟨Fin.castLE hext.le idx, hext.alice_eq idx ▸ hA, hext.bob_eq idx ▸ hB⟩
        · have : j' = j := Fin.ext heq; subst this
          exact hcovj t (Finset.mem_toList.2 ht)
  obtain ⟨st, hst, hsize, hcov⟩ := hbuild s le_rfl
  by_cases hU : U.Nonempty
  · obtain ⟨t₀, ht₀, hA, hB⟩ :=
      H.exists_subset_thresh_of_nonempty H.root (S H.root) (hS H.root) hU hH.1
    obtain ⟨idx, hA', hB'⟩ := hcov H.root H.root.isLt t₀ ht₀
    refine ⟨st.size, st.toRectangleDAG idx,
      hst.toRectangleDAG_solves (hA.trans hA') (hB.trans hB'), ?_⟩
    rw [Nat.mul_assoc]; omega
  · have hempty : ∀ x ∈ U, ∀ y ∈ V, R x y o₀ := fun x hx => absurd ⟨x, hx⟩ hU
    let st' := st.push U V (.inr o₀)
    refine ⟨st'.size, st'.toRectangleDAG (Fin.last st.size),
      (hst.push_leaf hempty).toRectangleDAG_solves
        (by rw [DAGState.alice_last_push]) (by rw [DAGState.bob_last_push]), ?_⟩
    rw [DAGState.size_push, Nat.mul_assoc]; omega

/-- Bounding Alice's linear contribution `ineqLhsLeft` when Alice has `n₁` Boolean variables and
coefficients bounded by `M` in absolute value. -/
private theorem abs_lhsLeft_le {n₁ : ℕ} {I : Ineq (Fin n₁ ⊕ V₂)} {M : ℕ}
    (hM : ∀ i : Fin n₁, |I.coeff (.inl i)| ≤ M) (x : Fin n₁ → Bool) :
    |ineqLhsLeft I x| ≤ (M : ℤ) * n₁ := by
  classical
  unfold ineqLhsLeft
  rw [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  have hsub : I.coeff.support ⊆ Finset.univ.image Sum.inl ∪
      I.coeff.support.filter (fun v => v.isRight) := by
    intro v hv
    cases v with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | inr u => exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, rfl⟩)
  have hsum : ∑ v ∈ I.coeff.support, I.coeff v * (Sum.elim x (fun _ => false) v).toInt =
      ∑ i : Fin n₁, I.coeff (.inl i) * (x i).toInt := by
    rw [Finset.sum_subset (s₁ := I.coeff.support)
      (s₂ := Finset.univ.image Sum.inl ∪ I.coeff.support.filter (fun v => v.isRight)) hsub]
    · rw [Finset.sum_union]
      · have hright : ∑ v ∈ I.coeff.support.filter (fun v => v.isRight),
            I.coeff v * (Sum.elim x (fun _ => false) v).toInt = 0 :=
          Finset.sum_eq_zero fun v hv => by
            cases v with
            | inl _ => simp at hv
            | inr _ => simp
        rw [hright, add_zero, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        rfl
      · rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv₁
        simp at hv₂
    · intro v _ hnot
      rw [Finsupp.notMem_support_iff.1 hnot, zero_mul]
  rw [hsum]
  calc |∑ i : Fin n₁, I.coeff (.inl i) * (x i).toInt|
      ≤ ∑ i : Fin n₁, |I.coeff (.inl i) * (x i).toInt| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n₁, (M : ℤ) := Finset.sum_le_sum fun i _ => by
        cases x i <;> simp [hM i]
    _ = (M : ℤ) * n₁ := by simp [mul_comm]

/-- **Bounded-weight semantic Cutting Planes refutations give rectangle-DAGs**: if `Γ` over
`Fin n₁ ⊕ V₂` has a semantic Cutting Planes refutation of size `s` whose Alice-side coefficients
are bounded by `M` in absolute value, then `splitSearch (ineqSearch Γ)` has a `RectangleDAG` of
size at most `s * (2 * M * n₁ + 1) * (4 * M * n₁ + 3) + 1`. -/
theorem IsSemanticCPRefutation.exists_rectangleDAG_of_abs_coeff_le {n₁ s M : ℕ}
    {Γ : Set (Ineq (Fin n₁ ⊕ V₂))} {L : Fin s → Ineq (Fin n₁ ⊕ V₂)}
    (hL : IsSemanticCPRefutation Γ L)
    (hM : ∀ j (i : Fin n₁), |(L j).coeff (.inl i)| ≤ M) :
    ∃ (s' : ℕ) (G : RectangleDAG (Fin n₁ → Bool) (V₂ → Bool) (Ineq (Fin n₁ ⊕ V₂)) s'),
      G.Solves (splitSearch (ineqSearch Γ)) Set.univ Set.univ ∧
      s' ≤ s * (2 * M * n₁ + 1) * (4 * M * n₁ + 3) + 1 := by
  have : Nonempty (Ineq (Fin n₁ ⊕ V₂)) := ⟨Ineq.contra⟩
  classical
  have hΓne : ∃ I ∈ Γ, True := by
    by_contra h
    push Not at h
    exact hL.not_exists_holds ⟨fun _ => false, fun I hI => (h I hI).elim⟩
  obtain ⟨I₀, -, -⟩ := hΓne
  obtain ⟨r, hr⟩ := hL.2
  let kind : (j : Fin s) → (Fin j × Fin j) ⊕ Ineq (Fin n₁ ⊕ V₂) := fun j =>
    if h₁ : ∃ I ∈ Γ, ∀ σ, I.Holds σ → (L j).Holds σ then
      .inr h₁.choose
    else if h₂ : ∀ σ, (L j).Holds σ then
      .inr I₀
    else if h₃ : ∃ i₁ i₂ : Fin s, i₁ < j ∧ i₂ < j ∧
        ∀ σ, (L i₁).Holds σ → (L i₂).Holds σ → (L j).Holds σ then
      .inl (⟨h₃.choose.val, h₃.choose_spec.choose_spec.1⟩,
            ⟨h₃.choose_spec.choose.val, h₃.choose_spec.choose_spec.2.1⟩)
    else .inr I₀
  let H₀ : HalfspaceDAG (Fin n₁ → Bool) (V₂ → Bool) (Ineq (Fin n₁ ⊕ V₂)) s :=
    { aliceVal := fun j => ineqLhsLeft (L j)
      bobVal := fun j => ineqLhsRight (L j)
      thresh := fun j => (L j).bound
      kind := kind
      root := r }
  have hH₀ : H₀.Solves (splitSearch (ineqSearch Γ)) Set.univ Set.univ := by
    refine ⟨fun x _ y _ => (ineq_not_holds_sum_elim_iff (L r) x y).1 (hr _), fun j => ?_⟩
    dsimp only [H₀, kind]
    split_ifs with h₁ h₂ h₃
    · intro x y hmem
      obtain ⟨hI, himp⟩ := h₁.choose_spec
      exact ⟨hI, fun h => (ineq_not_holds_sum_elim_iff (L j) x y).2 hmem (himp _ h)⟩
    · intro x y hmem
      exact absurd (h₂ (Sum.elim x y)) ((ineq_not_holds_sum_elim_iff (L j) x y).2 hmem)
    · intro x y hmem
      have hnf := (ineq_not_holds_sum_elim_iff (L j) x y).2 hmem
      have himp := h₃.choose_spec.choose_spec.2.2 (Sum.elim x y)
      by_cases h1 : (L h₃.choose).Holds (Sum.elim x y)
      · right; exact (ineq_not_holds_sum_elim_iff _ x y).1 fun h2 => hnf (himp h1 h2)
      · left; exact (ineq_not_holds_sum_elim_iff _ x y).1 h1
    · exfalso
      rcases hL.1 j with h | h | h
      · exact h₁ h
      · exact h₂ h
      · exact h₃ h
  let bound : ℤ := (M : ℤ) * n₁
  let S : Fin s → Finset ℤ := fun _ => Finset.Icc (-bound) bound
  have hS : ∀ j x, H₀.aliceVal j x ∈ S j := fun j x => by
    simp only [S, Finset.mem_Icc, H₀]
    exact abs_le.1 (abs_lhsLeft_le (hM j) x)
  have hcard : ∀ j, (S j).card ≤ 2 * M * n₁ + 1 := fun j => by
    simp only [S, Int.card_Icc, bound]
    have h2 : (M : ℤ) * n₁ + 1 - -((M : ℤ) * n₁) = ((2 * M * n₁ + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h2, Int.toNat_natCast]
  obtain ⟨s', G, hG, hsize⟩ :=
    H₀.exists_rectangleDAG_of_range_le hH₀ S hS hcard
  refine ⟨s', G, hG, hsize.trans ?_⟩
  have harith : 2 * (2 * M * n₁ + 1) + 1 = 4 * M * n₁ + 3 := by ring
  rw [harith]

end SemanticCuttingPlanes

/-! ### Part 4: Query-to-Communication Lifting Inequalities for Rectangle-DAGs -/

section CertificateWidthLifting

variable {n m : ℕ} {O : Type*}

/-- A search problem `R` on `n` bits has **certificate width at least `k`** when no partial
assignment on fewer than `k` coordinates fixes a valid answer for `R`. -/
def HasCertificateWidth (R : (Fin n → Bool) → O → Prop) (k : ℕ) : Prop :=
  ∀ (o : O) (I : Finset (Fin n)) (β : Fin n → Bool),
    I.card < k → ∃ z : Fin n → Bool, (∀ i ∈ I, z i = β i) ∧ ¬ R z o

/-- If every clause of a CNF formula `φ` has width at least `k`, then `cnfSearch φ` has
certificate width at least `k`. -/
theorem hasCertificateWidth_cnfSearch_of_width_ge {φ : CNF (Fin n)} {k : ℕ}
    (hk : ∀ c ∈ φ, k ≤ c.width) : HasCertificateWidth (cnfSearch φ) k := by
  intro c I β hI
  by_cases hcφ : c ∈ φ
  · by_cases htaut : ∃ v : Fin n, (v, true) ∈ c ∧ (v, false) ∈ c
    · refine ⟨β, fun _ _ => rfl, fun h => ?_⟩
      have htrue := (clause_taut_iff c).2 htaut β
      simp [cnfSearch, htrue] at h
    · push Not at htaut
      -- Since `c` is non-tautological, its literals lie on `c.width ≥ k` distinct variables.
      let vars : Finset (Fin n) := c.toFinset.image Prod.fst
      have hvars_card : vars.card = c.width := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ (rfl : v₁ = v₂)
        have h₁' := List.mem_toFinset.1 h₁
        have h₂' := List.mem_toFinset.1 h₂
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd h₁' (htaut v₁ h₂')
        · exact absurd h₂' (htaut v₁ h₁')
        · rfl
      have hlt : I.card < vars.card := by
        have := hk c hcφ; omega
      obtain ⟨v, hv_vars, hv_notI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨⟨v', b⟩, hmem, rfl⟩ := Finset.mem_image.1 hv_vars
      refine ⟨Function.update β v' b, fun i hi => ?_, fun h => ?_⟩
      · exact Function.update_of_ne (fun heq => by subst heq; exact hv_notI hi) _ _
      · have htrue : c.eval (Function.update β v' b) = true :=
          (Clause.eval_eq_true_iff _ c).2 ⟨(v', b), List.mem_toFinset.1 hmem,
            Function.update_self v' b β⟩
        simp [cnfSearch, htrue] at h
  · exact ⟨β, fun _ _ => rfl, fun h => hcφ h.1⟩

/-- Pigeonhole over the `2 ^ #I` target Boolean patterns on `I`: for any finite set `B` of Bob's
inputs and any pointer vector `α`, some `β : Fin n → Bool` is allowed by at least a `2 ^ (-#I)`
fraction of `B`. -/
private theorem exists_allowing_card_ge (B : Finset (Fin n → Fin m → Bool))
    (I : Finset (Fin n)) (α : Fin n → Fin m) :
    ∃ β : Fin n → Bool, (#B : ℝ) ≤ 2 ^ I.card * #(allowing B I α β) := by
  classical
  let f : (Fin n → Fin m → Bool) → (I → Bool) := fun y i => y i (α i)
  have hcard_cod : (Fintype.card (I → Bool) : ℝ) = 2 ^ I.card := by
    simp [Fintype.card_pi]
  obtain ⟨g, -, hg⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := B) (t := (univ : Finset (I → Bool))) (f := f) (fun _ _ => mem_univ _) univ_nonempty
    (b := (#B : ℝ) / 2 ^ I.card) (by
      rw [nsmul_eq_mul, card_univ, hcard_cod, mul_div_cancel₀ _ (by positivity)])
  let β : Fin n → Bool := fun i => if hi : i ∈ I then g ⟨i, hi⟩ else false
  refine ⟨β, ?_⟩
  have hsub : B.filter (fun y => f y = g) ⊆ allowing B I α β := by
    intro y hy
    obtain ⟨hyB, hyf⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨hyB, fun i hi => ?_⟩
    have := congrFun hyf ⟨i, hi⟩
    simpa [f, β, hi] using this
  have hle : (#(B.filter fun y => f y = g) : ℝ) ≤ #(allowing B I α β) := by
    exact_mod_cast card_le_card hsub
  rw [div_le_iff₀ (by positivity)] at hg
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) I.card]

/-- **Exponential size bound on monochromatic rectangles of lifted search problems**: if `R` has
certificate width at least `k`, then every monochromatic rectangle `A × B` for `lift R` satisfies
`|A| * |B| ≤ (τ / m) ^ k * m ^ n * 2 ^ (n * m)` whenever `1 ≤ τ ≤ m`, `2 ^ D ≥ (m / τ) ^ k`, and
`16 * n * (D + k + 1) ≤ τ`. -/
theorem card_mul_le_of_monochromatic_lift {R : (Fin n → Bool) → O → Prop} {k D : ℕ} {τ : ℝ}
    (hR : HasCertificateWidth R k) (hτ1 : 1 ≤ τ) (hτm : τ ≤ m)
    (hDpow : ((m : ℝ) / τ) ^ k ≤ 2 ^ D) (hτD : 16 * (n : ℝ) * (D + k + 1) ≤ τ)
    {A : Finset (Fin n → Fin m)} {B : Finset (Fin n → Fin m → Bool)} {o : O}
    (hmono : ∀ x ∈ A, ∀ y ∈ B, lift R x y o) :
    (#A : ℝ) * #B ≤ (τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by
  have hτ : 0 < τ := by linarith
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hτ hτm
  have hAcard_le : (#A : ℝ) ≤ (m : ℝ) ^ n := by
    have : #A ≤ Fintype.card (Fin n → Fin m) := card_le_univ A
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      (show (#A : ℝ) ≤ (Fintype.card (Fin n → Fin m) : ℝ) by exact_mod_cast this)
  have hBcard_le : (#B : ℝ) ≤ (2 : ℝ) ^ (n * m) := by
    have h1 : #B ≤ Fintype.card (Fin n → Fin m → Bool) := card_le_univ B
    have hcard : Fintype.card (Fin n → Fin m → Bool) = 2 ^ (n * m) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, mul_comm]
    exact_mod_cast hcard ▸ h1
  by_cases hAne : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hAne, card_empty, Nat.cast_zero, zero_mul]
    positivity
  by_cases hBsmall : (2 : ℝ) ^ D * #B < (2 : ℝ) ^ (n * m)
  · -- Bob's side already has deficiency exceeding `D`.
    have hinv : (2 : ℝ) ^ (n * m) * ((τ / (m : ℝ)) ^ k) ≥ (#B : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ D * (τ / (m : ℝ)) ^ k := by
        calc (1 : ℝ) = ((m : ℝ) / τ) ^ k * (τ / (m : ℝ)) ^ k := by
              rw [← mul_pow, div_mul_div_cancel₀ hτ.ne', div_self hm_pos.ne', one_pow]
          _ ≤ 2 ^ D * (τ / (m : ℝ)) ^ k := by gcongr
      have h2 : (2 : ℝ) ^ D * #B * (τ / (m : ℝ)) ^ k ≤ (2 : ℝ) ^ (n * m) * (τ / (m : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hBsmall.le (by positivity)
      calc (#B : ℝ) = 1 * #B := (one_mul _).symm
        _ ≤ (2 ^ D * (τ / (m : ℝ)) ^ k) * #B := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 ^ D * #B * (τ / (m : ℝ)) ^ k := by ring
        _ ≤ (2 : ℝ) ^ (n * m) * (τ / (m : ℝ)) ^ k := h2
    calc (#A : ℝ) * #B ≤ (m : ℝ) ^ n * ((2 : ℝ) ^ (n * m) * (τ / (m : ℝ)) ^ k) :=
          mul_le_mul hAcard_le hinv (by positivity) (by positivity)
      _ = (τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by ring
  · push Not at hBsmall
    -- Density-restore `A` on `univ`.
    obtain ⟨I, α, -, hPne, hPA, hPfix, hPdense, hAcard⟩ :=
      exists_dense_agreeOn hτ (univ : Finset (Fin n)) hAne
    by_cases hIk : k ≤ I.card
    · -- At least `k` coordinates fixed on Alice's side: `|A| ≤ (τ / m)^k * m^n`.
      have hPfixed : ∀ x ∈ agreeOn A I α, ∀ x' ∈ agreeOn A I α, ∀ i ∈ I, x i = x' i :=
        fun x hx x' hx' i hi => (hPfix x hx i hi).trans (hPfix x' hx' i hi).symm
      have hPcard : (#(agreeOn A I α) : ℝ) ≤ (m : ℝ) ^ (#Iᶜ) := by
        exact_mod_cast card_le_pow_of_fixed hPfixed
      have hIcard_add : I.card + (#Iᶜ) = n := by
        have := card_add_card_compl I; simp only [Fintype.card_fin] at this; exact this
      have hτm_le1 : τ / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 hτm
      have hAle : (#A : ℝ) ≤ (τ / (m : ℝ)) ^ k * (m : ℝ) ^ n := by
        calc (#A : ℝ) ≤ #(agreeOn A I α) * τ ^ I.card := hAcard
          _ ≤ (m : ℝ) ^ (#Iᶜ) * τ ^ I.card := by gcongr
          _ = (τ / (m : ℝ)) ^ I.card * ((m : ℝ) ^ I.card * (m : ℝ) ^ (#Iᶜ)) := by
              rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hm_pos.ne'), mul_comm]
          _ = (τ / (m : ℝ)) ^ I.card * (m : ℝ) ^ n := by rw [← pow_add, hIcard_add]
          _ ≤ (τ / (m : ℝ)) ^ k * (m : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by positivity) hτm_le1 hIk) (by positivity)
      calc (#A : ℝ) * #B ≤ ((τ / (m : ℝ)) ^ k * (m : ℝ) ^ n) * (2 : ℝ) ^ (n * m) :=
            mul_le_mul hAle hBcard_le (by positivity) (by positivity)
        _ = (τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by ring
    · -- Fewer than `k` coordinates fixed: full-range lemma contradicts `HasCertificateWidth`.
      exfalso
      have hIlt : I.card < k := Nat.lt_of_not_ge hIk
      obtain ⟨β, hβ⟩ := exists_allowing_card_ge B I α
      obtain ⟨η, hη, hηcard⟩ := exists_fix_blocks B I α β
      let Y' := B.filter fun y => ∀ i ∈ I, y i = η i
      have hcardc : (#Iᶜ) + I.card = n := by
        have := card_add_card_compl I; simp only [Fintype.card_fin] at this; omega
      have hY'large : (2 : ℝ) ^ ((#Iᶜ) * m) ≤ 2 ^ (D + I.card) * #Y' := by
        have h1 : (2 : ℝ) ^ ((#Iᶜ) * m) * (2 : ℝ) ^ (m * I.card) = (2 : ℝ) ^ (n * m) := by
          rw [← pow_add, mul_comm m I.card, ← add_mul, hcardc]
        refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m * I.card))
        calc (2 : ℝ) ^ ((#Iᶜ) * m) * (2 : ℝ) ^ (m * I.card)
            = (2 : ℝ) ^ (n * m) := h1
          _ ≤ 2 ^ D * #B := hBsmall
          _ ≤ 2 ^ D * (2 ^ I.card * #(allowing B I α β)) := by gcongr
          _ ≤ 2 ^ D * (2 ^ I.card * (#Y' * 2 ^ (m * I.card))) := by gcongr
          _ = 2 ^ (D + I.card) * #Y' * 2 ^ (m * I.card) := by rw [pow_add]; ring
      obtain ⟨z, hzI, hnotR⟩ := hR o I β hIlt
      have hFcard : ((#Iᶜ : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
      have hIreal : (I.card : ℝ) ≤ k := by exact_mod_cast hIlt.le
      have hτstep : 16 * ((#Iᶜ : ℕ) : ℝ) * (((D + I.card : ℕ) : ℝ) + 1) ≤ τ := by
        push_cast
        exact (by gcongr : 16 * ((#Iᶜ : ℕ) : ℝ) * ((D : ℝ) + I.card + 1) ≤
          16 * (n : ℝ) * ((D : ℝ) + k + 1)).trans hτD
      have hPdense' : IsDense τ Iᶜ (agreeOn A I α) := by
        simpa only [compl_eq_univ_sdiff] using hPdense
      obtain ⟨x, hxP, y, hyY', hxy⟩ := exists_forall_eq_of_isDense (F := Iᶜ) (r := τ)
        (D := D + I.card) hτ hPne
        (fun x hx x' hx' i hi => by
          have hiI : i ∈ I := by simpa using hi
          exact (hPfix x hx i hiI).trans (hPfix x' hx' i hiI).symm)
        hPdense'
        (fun y hy y' hy' i hi => by
          have hiI : i ∈ I := by simpa using hi
          exact ((mem_filter.1 hy).2 i hiI).trans ((mem_filter.1 hy').2 i hiI).symm)
        hY'large hτstep (fun _ => z)
      have hind : ind x y = z := by
        funext i
        by_cases hi : i ∈ I
        · rw [ind_apply, (mem_filter.1 hyY').2 i hi, hPfix x hxP i hi, hη i hi, hzI i hi]
        · exact hxy i (mem_compl.2 hi)
      have hRxy := hmono x (hPA hxP) y (filter_subset _ _ hyY')
      rw [lift, hind] at hRxy
      exact hnotR hRxy

/-- **Exponential size lower bound for general rectangle-DAGs from certificate width**: if `R` has
certificate width at least `k`, then every rectangle-DAG of size `s` solving `lift R` on all inputs
satisfies `(m / τ) ^ k ≤ s`, whenever `1 ≤ τ ≤ m` and
`16 * n * (k * (Nat.log 2 m + 1) + k + 1) ≤ τ`. -/
theorem pow_le_size_of_rectangleDAG_hasCertificateWidth {R : (Fin n → Bool) → O → Prop}
    {k s : ℕ} {τ : ℝ}
    (hR : HasCertificateWidth R k) (hτ1 : 1 ≤ τ) (hτm : τ ≤ m)
    (hτn : 16 * (n : ℝ) * ((k * (Nat.log 2 m + 1) : ℕ) + k + 1) ≤ τ)
    {G : RectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) O s}
    (hG : G.Solves (lift R) Set.univ Set.univ) :
    ((m : ℝ) / τ) ^ k ≤ s := by
  classical
  have hτ : 0 < τ := by linarith
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hτ hτm
  let D : ℕ := k * (Nat.log 2 m + 1)
  have hDpow : ((m : ℝ) / τ) ^ k ≤ 2 ^ D := by
    have h1 : (m : ℝ) / τ ≤ m := div_le_self (Nat.cast_nonneg m) hτ1
    have h2 : (m : ℝ) ≤ 2 ^ (Nat.log 2 m + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) m).le
    calc ((m : ℝ) / τ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ ≤ (2 ^ (Nat.log 2 m + 1) : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg m) h2 k
      _ = 2 ^ D := by rw [← pow_mul, mul_comm]
  -- Every pair `(x, y)` lies in at least one leaf rectangle of `G`.
  let leafRect (j : Fin s) : Finset ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
    match G.kind j with
    | .inr _ => (univ.filter (· ∈ G.alice j)) ×ˢ (univ.filter (· ∈ G.bob j))
    | .inl _ => ∅
  have hcover : (univ : Finset ((Fin n → Fin m) × (Fin n → Fin m → Bool))) ⊆
      univ.biUnion leafRect := by
    intro ⟨x, y⟩ _
    obtain ⟨ℓ, o, hℓ, hxa, hyb⟩ := hG.cover_by_leaves (Set.mem_univ x) (Set.mem_univ y)
    refine mem_biUnion.2 ⟨ℓ, mem_univ ℓ, ?_⟩
    simp only [leafRect, hℓ, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨hxa, hyb⟩
  have hleaf_bound : ∀ j : Fin s,
      (#(leafRect j) : ℝ) ≤ (τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by
    intro j
    have hj := hG.2 j
    cases hk : G.kind j with
    | inl _ =>
      simp only [leafRect, hk, card_empty, Nat.cast_zero]
      positivity
    | inr o =>
      rw [hk] at hj
      simp only [leafRect, hk, card_product, Nat.cast_mul]
      exact card_mul_le_of_monochromatic_lift hR hτ1 hτm hDpow
        (by simpa only [D, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hτn)
        fun x hx y hy => hj x (mem_filter.1 hx).2 y (mem_filter.1 hy).2
  have htotal_card :
      (#(univ : Finset ((Fin n → Fin m) × (Fin n → Fin m → Bool))) : ℝ) =
        (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by
    have hc : Fintype.card ((Fin n → Fin m) × (Fin n → Fin m → Bool)) = m ^ n * 2 ^ (n * m) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm m n]
    rw [card_univ, hc]
    push_cast
    rfl
  have hsum : (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) ≤
      (s : ℝ) * ((τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m)) := by
    calc (m : ℝ) ^ n * (2 : ℝ) ^ (n * m)
        = #(univ : Finset ((Fin n → Fin m) × (Fin n → Fin m → Bool))) := htotal_card.symm
      _ ≤ #(univ.biUnion leafRect) := by exact_mod_cast card_le_card hcover
      _ ≤ ∑ j : Fin s, (#(leafRect j) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j : Fin s, ((τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m)) :=
          Finset.sum_le_sum fun j _ => hleaf_bound j
      _ = (s : ℝ) * ((τ / (m : ℝ)) ^ k * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m)) := by simp
  have hvol_pos : (0 : ℝ) < (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by positivity
  have h1 : (1 : ℝ) ≤ (s : ℝ) * (τ / (m : ℝ)) ^ k := by
    refine le_of_mul_le_mul_right ?_ hvol_pos
    simpa [mul_assoc, mul_left_comm, mul_comm] using hsum
  calc ((m : ℝ) / τ) ^ k = ((m : ℝ) / τ) ^ k * 1 := (mul_one _).symm
    _ ≤ ((m : ℝ) / τ) ^ k * ((s : ℝ) * (τ / (m : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (s : ℝ) * (((m : ℝ) / τ) ^ k * (τ / (m : ℝ)) ^ k) := by ring
    _ = s := by
        rw [← mul_pow, div_mul_div_cancel₀ hτ.ne', div_self hm_pos.ne', one_pow, mul_one]

/-- **Clause-width lifting for general rectangle-DAGs**: if every clause of a CNF `φ` has width at
least `k`, then every rectangle-DAG of size `s` solving `lift (cnfSearch φ)` satisfies
`(m / τ) ^ k ≤ s`. -/
theorem pow_le_size_of_rectangleDAG_cnf_width {φ : CNF (Fin n)} {k s : ℕ} {τ : ℝ}
    (hk : ∀ c ∈ φ, k ≤ c.width) (hτ1 : 1 ≤ τ) (hτm : τ ≤ m)
    (hτn : 16 * (n : ℝ) * ((k * (Nat.log 2 m + 1) : ℕ) + k + 1) ≤ τ)
    {G : RectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n)) s}
    (hG : G.Solves (lift (cnfSearch φ)) Set.univ Set.univ) :
    ((m : ℝ) / τ) ^ k ≤ s :=
  pow_le_size_of_rectangleDAG_hasCertificateWidth (hasCertificateWidth_cnfSearch_of_width_ge hk)
    hτ1 hτm hτn hG

/-! #### Depth-bounded general rectangle-DAG lifting -/

/-- **Index-gadget lifting for depth-bounded rectangle-DAGs**: a general rectangle-DAG of depth `h`
solving `lift R` yields a decision tree `t` solving `R` with `(m / τ) ^ t.depth ≤ 16 ^ h`. -/
theorem exists_decisionTree_of_rectangleDAG_depth {R : (Fin n → Bool) → O → Prop}
    {s : ℕ} {τ : ℝ} (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m)
    (hτn : 320 * n ^ 2 * (Nat.log 2 m + 1) ≤ τ)
    {G : RectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) O s}
    (hG : G.Solves (lift R) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ ((m : ℝ) / τ) ^ t.depth ≤ 16 ^ G.depth := by
  obtain ⟨p, hp, hdepth⟩ := hG.exists_protocol_of_depth
  obtain ⟨t, ht, hd⟩ := exists_decisionTree_of_solves hτ4 hτm hτn hp
  refine ⟨t, ht, hd.trans ?_⟩
  calc (4 : ℝ) ^ p.depth ≤ (4 : ℝ) ^ (2 * G.depth) :=
        pow_le_pow_right₀ (by norm_num) hdepth
    _ = 16 ^ G.depth := by rw [pow_mul]; norm_num

/-- **Low-discrepancy gadget lifting for depth-bounded rectangle-DAGs**: a general rectangle-DAG of
depth `h` solving `R` composed with any low-discrepancy gadget `g` yields a decision tree `t`
solving `R` with `m ^ t.depth ≤ 8 ^ (512 * k * h)`. -/
theorem exists_decisionTree_of_rectangleDAG_depth_discrepancy [NeZero m]
    {k s : ℕ} {η : ℝ} (hk : 1 ≤ k) (hη : 1 ≤ 2 * (k : ℝ) * η)
    (hn : 2 ≤ n) (hm : n ^ (2048 * k ^ 2) ≤ m)
    (g : Fin m → Fin m → Bool)
    (hdisc : discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (m : ℝ) ^ (-η))
    (R : (Fin n → Bool) → O → Prop)
    {G : RectangleDAG (Fin n → Fin m) (Fin n → Fin m) O s}
    (hG : G.Solves (fun x y o => R (fun i => g (x i) (y i)) o) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ (m : ℝ) ^ t.depth ≤ 8 ^ (512 * k * G.depth) := by
  obtain ⟨p, hp, hdepth⟩ := hG.exists_protocol_of_depth
  obtain ⟨t, ht, hd⟩ := exists_decisionTree_of_discrepancy_exponent hk hη hn hm g hdisc R p
    (fun x y => hp x (Set.mem_univ x) y (Set.mem_univ y))
  refine ⟨t, ht, hd.trans ?_⟩
  have hle : 256 * k * p.depth ≤ 512 * k * G.depth := by
    calc 256 * k * p.depth ≤ 256 * k * (2 * G.depth) := Nat.mul_le_mul_left _ hdepth
      _ = 512 * k * G.depth := by ring
  exact pow_le_pow_right₀ (by norm_num) hle

end CertificateWidthLifting

/-! ### Part 5: Tree-Like Rectangle-DAGs, Centroid Balancing, and Width Lifting -/

section TreeRectangleDAGSection

/-- A **tree-like rectangle-DAG**: a binary tree whose nodes carry combinatorial rectangles and
whose leaves carry output labels. -/
inductive TreeRectangleDAG (X Y O : Type*) where
  /-- A monochromatic leaf rectangle labelled by `out`. -/
  | leaf (alice : Set X) (bob : Set Y) (out : O)
  /-- An internal rectangle covered by its two child trees. -/
  | node (alice : Set X) (bob : Set Y) (left right : TreeRectangleDAG X Y O)

namespace TreeRectangleDAG

variable {X Y O : Type*}

/-- Alice's side of the root rectangle. -/
def rootAlice : TreeRectangleDAG X Y O → Set X
  | leaf A _ _ => A
  | node A _ _ _ => A

/-- Bob's side of the root rectangle. -/
def rootBob : TreeRectangleDAG X Y O → Set Y
  | leaf _ B _ => B
  | node _ B _ _ => B

/-- Number of structural leaves in a tree-like rectangle-DAG. -/
def leafCount : TreeRectangleDAG X Y O → ℕ
  | leaf _ _ _ => 1
  | node _ _ l r => l.leafCount + r.leafCount

/-- Total number of nodes (internal and leaf) in a tree-like rectangle-DAG. -/
def size : TreeRectangleDAG X Y O → ℕ
  | leaf _ _ _ => 1
  | node _ _ l r => l.size + r.size + 1

theorem leafCount_pos : (T : TreeRectangleDAG X Y O) → 0 < T.leafCount
  | leaf _ _ _ => Nat.zero_lt_one
  | node _ _ l _ => Nat.add_pos_left l.leafCount_pos _

theorem two_mul_leafCount_eq_size_add_one : (T : TreeRectangleDAG X Y O) →
    2 * T.leafCount = T.size + 1
  | leaf _ _ _ => rfl
  | node _ _ l r => by
    have hl := l.two_mul_leafCount_eq_size_add_one
    have hr := r.two_mul_leafCount_eq_size_add_one
    simp only [leafCount, size]; omega

/-- Validity of `T` restricted to a subset `S ⊆ X × Y` of input pairs. -/
def ValidOn (R : X → Y → O → Prop) (S : Set (X × Y)) : TreeRectangleDAG X Y O → Prop
  | leaf A B o => ∀ p ∈ S, p.1 ∈ A → p.2 ∈ B → R p.1 p.2 o
  | node A B l r =>
      l.ValidOn R S ∧ r.ValidOn R S ∧
        ∀ p ∈ S, p.1 ∈ A → p.2 ∈ B →
          (p.1 ∈ l.rootAlice ∧ p.2 ∈ l.rootBob) ∨ (p.1 ∈ r.rootAlice ∧ p.2 ∈ r.rootBob)

theorem ValidOn.mono {R : X → Y → O → Prop} {S S' : Set (X × Y)} (hS : S' ⊆ S) :
    {T : TreeRectangleDAG X Y O} → T.ValidOn R S → T.ValidOn R S'
  | leaf _ _ _, h => fun p hp => h p (hS hp)
  | node _ _ _ _, ⟨hl, hr, hcov⟩ => ⟨hl.mono hS, hr.mono hS, fun p hp => hcov p (hS hp)⟩

/-- A tree-like rectangle-DAG **solves** `R` on `U × V` when its root rectangle covers `U × V` and
it is valid on all inputs. -/
def Solves (T : TreeRectangleDAG X Y O) (R : X → Y → O → Prop) (U : Set X) (V : Set Y) : Prop :=
  (U ⊆ T.rootAlice ∧ V ⊆ T.rootBob) ∧ T.ValidOn R Set.univ

/-- Embed any tree-like rectangle-DAG into a `RectangleDAG` of the exact same node count. -/
private theorem extend_state {R : X → Y → O → Prop} :
    ∀ (T : TreeRectangleDAG X Y O) (st : DAGState X Y O), st.Valid R → T.ValidOn R Set.univ →
      ∃ (st' : DAGState X Y O) (r : Fin st'.size),
        st'.Valid R ∧ DAGState.Extends st st' ∧ st'.size = st.size + T.size ∧
        st'.alice r = T.rootAlice ∧ st'.bob r = T.rootBob
  | leaf A B o, st, hst, hT =>
    ⟨st.push A B (.inr o), Fin.last st.size,
      hst.push_leaf (fun x hx y hy => hT (x, y) (Set.mem_univ _) hx hy),
      DAGState.extends_push _ _ _ _, by simp [DAGState.push, size],
      DAGState.alice_last_push _ _ _ _, DAGState.bob_last_push _ _ _ _⟩
  | node A B l r, st, hst, ⟨hl, hr, hcov⟩ => by
    obtain ⟨st₁, rl, hst₁, hext₁, hs₁, hAl, hBl⟩ := extend_state l st hst hl
    obtain ⟨st₂, rr, hst₂, hext₂, hs₂, hAr, hBr⟩ := extend_state r st₁ hst₁ hr
    let rl' : Fin st₂.size := Fin.castLE hext₂.le rl
    have hcov' : ∀ x ∈ A, ∀ y ∈ B,
        (x ∈ st₂.alice rl' ∧ y ∈ st₂.bob rl') ∨ (x ∈ st₂.alice rr ∧ y ∈ st₂.bob rr) := by
      intro x hx y hy
      rcases hcov (x, y) (Set.mem_univ _) hx hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨by rw [hext₂.alice_eq, hAl]; exact h₁,
          by rw [hext₂.bob_eq, hBl]; exact h₂⟩
      · exact Or.inr ⟨hAr.symm ▸ h₁, hBr.symm ▸ h₂⟩
    refine ⟨st₂.push A B (.inl (rl', rr)), Fin.last st₂.size, hst₂.push_node hcov',
      (hext₁.trans hext₂).trans (DAGState.extends_push _ _ _ _), ?_,
      DAGState.alice_last_push _ _ _ _, DAGState.bob_last_push _ _ _ _⟩
    simp only [DAGState.push, size]; omega

private theorem solves_cast {s₁ s₂ : ℕ} (h : s₁ = s₂)
    {G : RectangleDAG X Y O s₁} {R : X → Y → O → Prop} {U : Set X} {V : Set Y}
    (hG : G.Solves R U V) : (h ▸ G).Solves R U V := by
  subst h; exact hG

/-- Every tree-like rectangle-DAG embeds into a `RectangleDAG` of the exact same size. -/
theorem Solves.exists_rectangleDAG {T : TreeRectangleDAG X Y O} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hT : T.Solves R U V) :
    ∃ G : RectangleDAG X Y O T.size, G.Solves R U V := by
  obtain ⟨st, r, hst, -, hsize, hA, hB⟩ :=
    extend_state T DAGState.empty (DAGState.valid_empty R) hT.2
  have hs : st.size = T.size := by simpa only [DAGState.size_empty, Nat.zero_add] using hsize
  have hsol : (st.toRectangleDAG r).Solves R U V :=
    hst.toRectangleDAG_solves (hA.symm ▸ hT.1.1) (hB.symm ▸ hT.1.2)
  exact ⟨hs ▸ st.toRectangleDAG r, solves_cast hs hsol⟩

/-- Convert any deterministic tree communication protocol into a tree-like rectangle-DAG with the
exact same leaf count. -/
def ofProtocol (A : Set X) (B : Set Y) : Protocol X Y O → TreeRectangleDAG X Y O
  | .output o => .leaf A B o
  | .alice send p₀ p₁ =>
      .node A B
        (ofProtocol (A ∩ {x | send x = false}) B p₀)
        (ofProtocol (A ∩ {x | send x = true}) B p₁)
  | .bob send p₀ p₁ =>
      .node A B
        (ofProtocol A (B ∩ {y | send y = false}) p₀)
        (ofProtocol A (B ∩ {y | send y = true}) p₁)

@[simp] theorem rootAlice_ofProtocol (A : Set X) (B : Set Y) (p : Protocol X Y O) :
    (ofProtocol A B p).rootAlice = A := by
  cases p <;> rfl

@[simp] theorem rootBob_ofProtocol (A : Set X) (B : Set Y) (p : Protocol X Y O) :
    (ofProtocol A B p).rootBob = B := by
  cases p <;> rfl

@[simp] theorem leafCount_ofProtocol (A : Set X) (B : Set Y) (p : Protocol X Y O) :
    (ofProtocol A B p).leafCount = p.leafCount := by
  induction p generalizing A B with
  | output => rfl
  | alice _ _ _ ih₀ ih₁ => simp [ofProtocol, leafCount, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [ofProtocol, leafCount, ih₀, ih₁]

theorem solves_ofProtocol {R : X → Y → O → Prop} {A : Set X} {B : Set Y}
    {p : Protocol X Y O} (hp : p.Solves R A B) :
    (ofProtocol A B p).Solves R A B := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  induction p generalizing A B with
  | output o =>
    intro ⟨x, y⟩ _ hx hy
    exact hp x hx y hy
  | alice send p₀ p₁ ih₀ ih₁ =>
    refine ⟨ih₀ (fun x hx y hy => by
        have h := hp x hx.1 y hy
        have hs : send x = false := hx.2
        simp only [Protocol.run_alice, hs, Bool.cond_false] at h
        exact h),
      ih₁ (fun x hx y hy => by
        have h := hp x hx.1 y hy
        have hs : send x = true := hx.2
        simp only [Protocol.run_alice, hs, Bool.cond_true] at h
        exact h),
      fun ⟨x, y⟩ _ hx hy => ?_⟩
    simp only [rootAlice_ofProtocol, rootBob_ofProtocol]
    cases hs : send x
    · exact Or.inl ⟨⟨hx, hs⟩, hy⟩
    · exact Or.inr ⟨⟨hx, hs⟩, hy⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    refine ⟨ih₀ (fun x hx y hy => by
        have h := hp x hx y hy.1
        have hs : send y = false := hy.2
        simp only [Protocol.run_bob, hs, Bool.cond_false] at h
        exact h),
      ih₁ (fun x hx y hy => by
        have h := hp x hx y hy.1
        have hs : send y = true := hy.2
        simp only [Protocol.run_bob, hs, Bool.cond_true] at h
        exact h),
      fun ⟨x, y⟩ _ hx hy => ?_⟩
    simp only [rootAlice_ofProtocol, rootBob_ofProtocol]
    cases hs : send y
    · exact Or.inl ⟨hx, ⟨hy, hs⟩⟩
    · exact Or.inr ⟨hx, ⟨hy, hs⟩⟩

/-- **Matching upper bound from decision trees**: a decision tree of depth `d` solving `R` yields a
tree-like rectangle-DAG solving `lift R` with at most `2 ^ (d * (Nat.clog 2 m + 1))` leaves. -/
theorem exists_of_decisionTree {n m : ℕ} {R : (Fin n → Bool) → O → Prop}
    {t : DecisionTree (Fin n) O} (ht : ∀ z, R z (t.eval z)) :
    ∃ T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) O,
      T.Solves (lift R) Set.univ Set.univ ∧
      T.leafCount ≤ 2 ^ (t.depth * (Nat.clog 2 m + 1)) := by
  let p := ofDecisionTree (m := m) t
  have hp : p.Solves (lift R) Set.univ Set.univ := fun x _ y _ => by
    simpa only [p, lift, run_ofDecisionTree] using ht (ind x y)
  refine ⟨ofProtocol Set.univ Set.univ p, solves_ofProtocol hp, ?_⟩
  rw [leafCount_ofProtocol]
  exact p.leafCount_le_two_pow_depth.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (depth_ofDecisionTree_le t))

/-! #### Centroid decomposition and balancing of tree-like rectangle-DAGs -/

/-- **Centroid extraction**: in any valid binary tree `T` with `3 * T.leafCount > 2 * N` and
`2 ≤ N`, there exists a strict subtree `T₁` (the centroid) and a residual tree `T₂` obtained by
contracting `T₁` out of `T` such that `N < 3 * T₁.leafCount`, `3 * T₁.leafCount ≤ 2 * N`,
`T₂.leafCount = T.leafCount - T₁.leafCount`, `T₁` is valid on `S`, and `T₂` is valid on
`S \ (T₁.rootAlice × T₁.rootBob)` while covering all pairs of `S \ (T₁.rootAlice × T₁.rootBob)` in
`T.rootAlice × T.rootBob`. -/
private theorem extract_centroid {R : X → Y → O → Prop} {S : Set (X × Y)} (N : ℕ) :
    ∀ (T : TreeRectangleDAG X Y O), T.ValidOn R S → 2 ≤ N → 2 * N < 3 * T.leafCount →
      ∃ (T₁ T₂ : TreeRectangleDAG X Y O),
        N < 3 * T₁.leafCount ∧ 3 * T₁.leafCount ≤ 2 * N ∧
        T₁.leafCount < T.leafCount ∧
        T₂.leafCount + T₁.leafCount = T.leafCount ∧
        T₁.ValidOn R S ∧
        T₂.ValidOn R (S ∩ {p | ¬ (p.1 ∈ T₁.rootAlice ∧ p.2 ∈ T₁.rootBob)}) ∧
        ∀ p ∈ S, ¬ (p.1 ∈ T₁.rootAlice ∧ p.2 ∈ T₁.rootBob) →
          p.1 ∈ T.rootAlice → p.2 ∈ T.rootBob →
          p.1 ∈ T₂.rootAlice ∧ p.2 ∈ T₂.rootBob
  | leaf _ _ _, _, hN, hgt => by simp [leafCount] at hgt; omega
  | node A B l r, ⟨hl, hr, hcov⟩, hN, hgt => by
    have hlc : (node A B l r).leafCount = l.leafCount + r.leafCount := rfl
    have hlpos := l.leafCount_pos
    have hrpos := r.leafCount_pos
    by_cases hll : 2 * N < 3 * l.leafCount
    · obtain ⟨T₁, l', h1, h2, hlt, hsum, hv₁, hv₂, hcover⟩ :=
        extract_centroid N l hl hN hll
      let S' := S ∩ {p | ¬ (p.1 ∈ T₁.rootAlice ∧ p.2 ∈ T₁.rootBob)}
      refine ⟨T₁, node A B l' r, h1, h2, by omega, by simp [leafCount]; omega,
        hv₁, ⟨hv₂, hr.mono Set.inter_subset_left, fun p hp hx hy => ?_⟩,
        fun _ _ _ hx hy => ⟨hx, hy⟩⟩
      rcases hcov p hp.1 hx hy with ⟨hxl, hyl⟩ | ⟨hxr, hyr⟩
      · exact Or.inl (hcover p hp.1 hp.2 hxl hyl)
      · exact Or.inr ⟨hxr, hyr⟩
    · by_cases hrr : 2 * N < 3 * r.leafCount
      · obtain ⟨T₁, r', h1, h2, hlt, hsum, hv₁, hv₂, hcover⟩ :=
          extract_centroid N r hr hN hrr
        let S' := S ∩ {p | ¬ (p.1 ∈ T₁.rootAlice ∧ p.2 ∈ T₁.rootBob)}
        refine ⟨T₁, node A B l r', h1, h2, by omega, by simp [leafCount]; omega,
          hv₁, ⟨hl.mono Set.inter_subset_left, hv₂, fun p hp hx hy => ?_⟩,
          fun _ _ _ hx hy => ⟨hx, hy⟩⟩
        rcases hcov p hp.1 hx hy with ⟨hxl, hyl⟩ | ⟨hxr, hyr⟩
        · exact Or.inl ⟨hxl, hyl⟩
        · exact Or.inr (hcover p hp.1 hp.2 hxr hyr)
      · -- Neither child exceeds `2 N / 3`, so the heavier child is our centroid!
        rcases le_total l.leafCount r.leafCount with hlr | hrl
        · refine ⟨r, l, by omega, by omega, by omega, rfl,
            hr, hl.mono Set.inter_subset_left, fun p hp hnot hx hy => ?_⟩
          exact (hcov p hp hx hy).resolve_right hnot
        · refine ⟨l, r, by omega, by omega, by omega, Nat.add_comm _ _,
            hl, hr.mono Set.inter_subset_left, fun p hp hnot hx hy => ?_⟩
          exact (hcov p hp hx hy).resolve_left hnot

/-- Balanced protocol construction on an arbitrary subset `S ⊆ X × Y`. -/
private theorem exists_protocol_balanced_on {R : X → Y → O → Prop} :
    ∀ (m : ℕ) (T : TreeRectangleDAG X Y O) (S : Set (X × Y)),
      T.leafCount = m → T.ValidOn R S →
      ∃ (p : Protocol X Y O) (d : ℕ),
        p.depth = 2 * d ∧
        (3 / 2 : ℝ) ^ d ≤ T.leafCount ∧
        ∀ pxy ∈ S, pxy.1 ∈ T.rootAlice → pxy.2 ∈ T.rootBob → R pxy.1 pxy.2 (p.run pxy.1 pxy.2) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T S hm hvalid
    cases T with
    | leaf A B o =>
      exact ⟨.output o, 0, rfl, by simp [leafCount], fun pxy hp hx hy => hvalid pxy hp hx hy⟩
    | node A B l r =>
      have hm2 : 2 ≤ m := by
        have := l.leafCount_pos; have := r.leafCount_pos
        simp only [leafCount] at hm; omega
      obtain ⟨T₁, T₂, h1, h2, hlt₁, hsum, hv₁, hv₂, hcov₂⟩ :=
        extract_centroid m (node A B l r) hvalid hm2 (by omega)
      have hlt₂ : T₂.leafCount < m := by
        have := T₁.leafCount_pos; omega
      obtain ⟨p₁, d₁, hd₁, hbound₁, hsol₁⟩ := ih T₁.leafCount (hm ▸ hlt₁) T₁ S rfl hv₁
      obtain ⟨p₂, d₂, hd₂, hbound₂, hsol₂⟩ :=
        ih T₂.leafCount hlt₂ T₂ (S ∩ {p | ¬ (p.1 ∈ T₁.rootAlice ∧ p.2 ∈ T₁.rootBob)}) rfl hv₂
      -- Test membership in `T₁.rootAlice × T₁.rootBob` in two bits (padding the `false` branch
      -- with a dummy Bob step so the protocol depth is exactly `2 * (max d₁ d₂ + 1)`).
      let p : Protocol X Y O :=
        .alice (fun x => decide (x ∈ T₁.rootAlice))
          (.bob (fun _ => false) p₂ p₂)
          (.bob (fun y => decide (y ∈ T₁.rootBob)) p₂ p₁)
      refine ⟨p, max d₁ d₂ + 1, ?_, ?_, ?_⟩
      · simp only [p, Protocol.depth_alice, Protocol.depth_bob, hd₁, hd₂]
        omega
      · have hle₁ : (T₁.leafCount : ℝ) ≤ (2 / 3 : ℝ) * m := by
          have : (3 : ℝ) * T₁.leafCount ≤ 2 * m := by exact_mod_cast h2
          linarith
        have hle₂ : (T₂.leafCount : ℝ) ≤ (2 / 3 : ℝ) * m := by
          have h2' : 3 * T₂.leafCount ≤ 2 * m := by omega
          have : (3 : ℝ) * T₂.leafCount ≤ 2 * m := by exact_mod_cast h2'
          linarith
        have hmax : (3 / 2 : ℝ) ^ max d₁ d₂ ≤ (2 / 3 : ℝ) * m := by
          rcases le_total d₁ d₂ with h | h
          · rw [max_eq_right h]; exact hbound₂.trans hle₂
          · rw [max_eq_left h]; exact hbound₁.trans hle₁
        rw [hm, pow_succ]
        nlinarith
      · intro ⟨x, y⟩ hp hx hy
        simp only [p, Protocol.run_alice, Protocol.run_bob]
        by_cases hx₁ : x ∈ T₁.rootAlice
        · by_cases hy₁ : y ∈ T₁.rootBob
          · simp only [hx₁, decide_true, Bool.cond_true, hy₁]
            exact hsol₁ (x, y) hp hx₁ hy₁
          · simp only [hx₁, decide_true, Bool.cond_true, hy₁, decide_false, Bool.cond_false]
            have hnot : ¬ (x ∈ T₁.rootAlice ∧ y ∈ T₁.rootBob) := fun h => hy₁ h.2
            obtain ⟨hx₂, hy₂⟩ := hcov₂ (x, y) hp hnot hx hy
            exact hsol₂ (x, y) ⟨hp, hnot⟩ hx₂ hy₂
        · simp only [hx₁, decide_false, Bool.cond_false]
          have hnot : ¬ (x ∈ T₁.rootAlice ∧ y ∈ T₁.rootBob) := fun h => hx₁ h.1
          obtain ⟨hx₂, hy₂⟩ := hcov₂ (x, y) hp hnot hx hy
          exact hsol₂ (x, y) ⟨hp, hnot⟩ hx₂ hy₂

/-- **Centroid balancing of tree-like rectangle-DAGs**: every tree-like rectangle-DAG solving `R`
on `U × V` gives a deterministic tree protocol solving `R` on `U × V` of even depth `2 * d` with
`(3 / 2) ^ d ≤ T.leafCount`. -/
theorem Solves.exists_protocol_balanced {T : TreeRectangleDAG X Y O} {R : X → Y → O → Prop}
    {U : Set X} {V : Set Y} (hT : T.Solves R U V) :
    ∃ (p : Protocol X Y O) (d : ℕ),
      p.Solves R U V ∧ p.depth = 2 * d ∧ (3 / 2 : ℝ) ^ d ≤ T.leafCount := by
  obtain ⟨p, d, hd, hbound, hsol⟩ := exists_protocol_balanced_on T.leafCount T Set.univ rfl hT.2
  exact ⟨p, d, fun x hx y hy => hsol (x, y) (Set.mem_univ _) (hT.1.1 hx) (hT.1.2 hy), hd, hbound⟩

/-! #### Query-to-communication lifting for tree-like rectangle-DAGs -/

/-- **Decision-tree lifting for tree-like rectangle-DAGs (index gadget)**: under the index-lifting
parameter regime, every tree-like rectangle-DAG solving `lift R` yields a decision tree `t` solving
`R` with `(m / τ) ^ t.depth ≤ T.leafCount ^ 7`. -/
theorem exists_decisionTree_of_solves_lift {n m : ℕ} {R : (Fin n → Bool) → O → Prop} {τ : ℝ}
    (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m) (hτn : 320 * n ^ 2 * (Nat.log 2 m + 1) ≤ τ)
    {T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hT : T.Solves (lift R) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ ((m : ℝ) / τ) ^ t.depth ≤ (T.leafCount : ℝ) ^ 7 := by
  obtain ⟨p, d, hp, hpd, hbound⟩ := hT.exists_protocol_balanced
  obtain ⟨t, ht, htd⟩ := exists_decisionTree_of_solves hτ4 hτm hτn hp
  refine ⟨t, ht, htd.trans ?_⟩
  rw [hpd]
  have h16 : (16 : ℝ) ≤ (3 / 2 : ℝ) ^ 7 := by norm_num
  calc (4 : ℝ) ^ (2 * d) = 16 ^ d := by rw [pow_mul]; norm_num
    _ ≤ ((3 / 2 : ℝ) ^ 7) ^ d := pow_le_pow_left₀ (by norm_num) h16 d
    _ = ((3 / 2 : ℝ) ^ d) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (T.leafCount : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hbound 7

/-- **Square-root specialization**: with `τ = √m`, every tree-like rectangle-DAG solving `lift R`
gives a decision tree `t` solving `R` with `m ^ t.depth ≤ T.leafCount ^ 14`. -/
theorem exists_decisionTree_of_solves_lift_sqrt {n m : ℕ} {R : (Fin n → Bool) → O → Prop}
    (hm : 16 ≤ m) (hmn : 320 * n ^ 2 * (Nat.log 2 m + 1) ≤ Real.sqrt m)
    {T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hT : T.Solves (lift R) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ (m : ℝ) ^ t.depth ≤ (T.leafCount : ℝ) ^ 14 := by
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have h4 : (4 : ℝ) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast show 4 ^ 2 ≤ m by omega)
  obtain ⟨t, ht, hd⟩ := exists_decisionTree_of_solves_lift h4 hsq.le hmn hT
  have hdiv : (m : ℝ) / Real.sqrt m = Real.sqrt m :=
    (div_eq_iff (by linarith only [h4] : Real.sqrt m ≠ 0)).mpr (sq (Real.sqrt m) ▸ hsq.symm)
  rw [hdiv] at hd
  refine ⟨t, ht, ?_⟩
  have hsq_pow := pow_le_pow_left₀ (by positivity) hd 2
  calc (m : ℝ) ^ t.depth = (Real.sqrt m ^ 2) ^ t.depth := by rw [hsq]
    _ = (Real.sqrt m ^ t.depth) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((T.leafCount : ℝ) ^ 7) ^ 2 := hsq_pow
    _ = (T.leafCount : ℝ) ^ 14 := by rw [← pow_mul]

/-- Any decision tree finding falsified clauses of a `k`-CNF `φ` that is not refutable in
Resolution width `w` has depth at least `w - k`. -/
private theorem width_sub_le_depth_of_findsFalsifiedClause {n k w : ℕ} {φ : CNF (Fin n)}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hnotw : ¬ φ.RefutableInWidth w)
    {t : DecisionTree (Fin n) (Clause (Fin n))} (ht : t.FindsFalsifiedClause φ) :
    w - k ≤ t.depth := by
  obtain ⟨d, hd⟩ := ht.exists_derivation
  have hleaf : t.leafCount ≤ 2 ^ t.depth := t.leafCount_le_two_pow_depth
  have hsize : d.size ≤ 2 ^ (t.depth + 1) := by rw [pow_succ]; omega
  have href : φ.RefutableInWidth (k + (t.depth + 1)) :=
    CNF.RefutableInWidth.of_derivation hk d rfl hsize
  by_contra hlt
  have hle : k + (t.depth + 1) ≤ w := by omega
  obtain ⟨ls, hp, hnil, hwl⟩ := href
  exact hnotw ⟨ls, hp, hnil, fun c hc => (hwl c hc).trans hle⟩

/-- **Resolution-width lifting for tree-like rectangle-DAGs (index gadget)**: if a `k`-CNF `φ` is
not refutable in Resolution width `w`, then every tree-like rectangle-DAG solving
`lift (cnfSearch φ)` satisfies `(m / τ) ^ (w - k) ≤ T.leafCount ^ 7`. -/
theorem pow_width_le_leafCount_of_solves_cnf {n m k w : ℕ} {φ : CNF (Fin n)} {τ : ℝ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hnotw : ¬ φ.RefutableInWidth w)
    (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m) (hτn : 320 * n ^ 2 * (Nat.log 2 m + 1) ≤ τ)
    {T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n))}
    (hT : T.Solves (lift (cnfSearch φ)) Set.univ Set.univ) :
    ((m : ℝ) / τ) ^ (w - k) ≤ (T.leafCount : ℝ) ^ 7 := by
  have hτ : 0 < τ := by linarith
  have hM : (1 : ℝ) ≤ (m : ℝ) / τ := (one_le_div hτ).2
    ((le_mul_of_one_le_left hτ.le (by linarith)).trans (sq τ ▸ hτm))
  obtain ⟨t, ht, hbound⟩ := exists_decisionTree_of_solves_lift hτ4 hτm hτn hT
  have hd : w - k ≤ t.depth := width_sub_le_depth_of_findsFalsifiedClause hk hnotw ht
  exact (pow_le_pow_right₀ hM hd).trans hbound

/-- **Duplicator-strategy lifting for tree-like rectangle-DAGs**: if Duplicator has a winning
strategy with `w + 1` pebbles on a `k`-CNF `φ`, then every tree-like rectangle-DAG solving
`lift (cnfSearch φ)` satisfies `(m / τ) ^ (w - k) ≤ T.leafCount ^ 7`. -/
theorem pow_width_le_leafCount_of_duplicator {n m k w : ℕ} {φ : CNF (Fin n)} {τ : ℝ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (S : φ.DuplicatorStrategy (w + 1))
    (hτ4 : 4 ≤ τ) (hτm : τ ^ 2 ≤ m) (hτn : 320 * n ^ 2 * (Nat.log 2 m + 1) ≤ τ)
    {T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n))}
    (hT : T.Solves (lift (cnfSearch φ)) Set.univ Set.univ) :
    ((m : ℝ) / τ) ^ (w - k) ≤ (T.leafCount : ℝ) ^ 7 :=
  pow_width_le_leafCount_of_solves_cnf hk S.not_refutableInWidth hτ4 hτm hτn hT

/-- **Low-discrepancy gadget lifting for tree-like rectangle-DAGs**: for any low-discrepancy gadget
`g`, every tree-like rectangle-DAG solving `R` composed with `g` yields a decision tree `t` solving
`R` with `m ^ t.depth ≤ T.leafCount ^ (2816 * k)`. -/
theorem exists_decisionTree_of_solves_discrepancy {n m k : ℕ} [NeZero m] {η : ℝ}
    (hk : 1 ≤ k) (hη : 1 ≤ 2 * (k : ℝ) * η) (hn : 2 ≤ n) (hm : n ^ (2048 * k ^ 2) ≤ m)
    (g : Fin m → Fin m → Bool)
    (hdisc : discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (m : ℝ) ^ (-η))
    (R : (Fin n → Bool) → O → Prop)
    {T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m) O}
    (hT : T.Solves (fun x y o => R (fun i => g (x i) (y i)) o) Set.univ Set.univ) :
    ∃ t : DecisionTree (Fin n) O,
      (∀ z, R z (t.eval z)) ∧ (m : ℝ) ^ t.depth ≤ (T.leafCount : ℝ) ^ (2816 * k) := by
  obtain ⟨p, d, hp, hpd, hbound⟩ := hT.exists_protocol_balanced
  obtain ⟨t, ht, htd⟩ := exists_decisionTree_of_discrepancy_exponent hk hη hn hm g hdisc R p
    (fun x y => hp x (Set.mem_univ x) y (Set.mem_univ y))
  refine ⟨t, ht, htd.trans ?_⟩
  rw [hpd]
  have h64 : (64 : ℝ) ≤ (3 / 2 : ℝ) ^ 11 := by norm_num
  calc (8 : ℝ) ^ (256 * k * (2 * d))
      = (64 : ℝ) ^ (256 * k * d) := by
        rw [show 256 * k * (2 * d) = 2 * (256 * k * d) by ring, pow_mul]; norm_num
    _ ≤ ((3 / 2 : ℝ) ^ 11) ^ (256 * k * d) := pow_le_pow_left₀ (by norm_num) h64 _
    _ = ((3 / 2 : ℝ) ^ d) ^ (2816 * k) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (T.leafCount : ℝ) ^ (2816 * k) := pow_le_pow_left₀ (by positivity) hbound _

/-- **Resolution-width lifting for tree-like rectangle-DAGs (low-discrepancy gadgets)**: if a
`k₀`-CNF `φ` is not refutable in Resolution width `w`, then every tree-like rectangle-DAG solving
`cnfSearch φ` composed with a low-discrepancy gadget `g` satisfies
`m ^ (w - k₀) ≤ T.leafCount ^ (2816 * k)`. -/
theorem pow_width_le_leafCount_of_solves_cnf_discrepancy {n m k k₀ w : ℕ} [NeZero m] {η : ℝ}
    {φ : CNF (Fin n)} (hk₀ : ∀ c ∈ φ, c.width ≤ k₀) (hnotw : ¬ φ.RefutableInWidth w)
    (hk : 1 ≤ k) (hη : 1 ≤ 2 * (k : ℝ) * η) (hn : 2 ≤ n) (hm : n ^ (2048 * k ^ 2) ≤ m)
    (g : Fin m → Fin m → Bool)
    (hdisc : discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (m : ℝ) ^ (-η))
    {T : TreeRectangleDAG (Fin n → Fin m) (Fin n → Fin m) (Clause (Fin n))}
    (hT : T.Solves (fun x y o => cnfSearch φ (fun i => g (x i) (y i)) o) Set.univ Set.univ) :
    (m : ℝ) ^ (w - k₀) ≤ (T.leafCount : ℝ) ^ (2816 * k) := by
  have hm1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact_mod_cast this
  obtain ⟨t, ht, hbound⟩ := exists_decisionTree_of_solves_discrepancy hk hη hn hm g hdisc
    (cnfSearch φ) hT
  have hd : w - k₀ ≤ t.depth := width_sub_le_depth_of_findsFalsifiedClause hk₀ hnotw ht
  exact (pow_le_pow_right₀ hm1 hd).trans hbound

end TreeRectangleDAG

end TreeRectangleDAGSection

/-! ### Part 6: Concrete Non-Vacuity Examples -/

section NonVacuityExamples

/-- The complete contradictory `n`-CNF over `Fin n`: all `2 ^ n` clauses of width `n`, one for
each assignment `σ : Fin n → Bool` (whose falsifying assignment is `σ`). -/
noncomputable def completeUnsatCNF (n : ℕ) : CNF (Fin n) :=
  (univ : Finset (Fin n → Bool)).toList.map fun σ =>
    (List.finRange n).map fun i => (i, !σ i)

/-- Every clause of `completeUnsatCNF n` has width `n`. -/
theorem width_mem_completeUnsatCNF {n : ℕ} {c : Clause (Fin n)} (hc : c ∈ completeUnsatCNF n) :
    c.width = n := by
  unfold completeUnsatCNF at hc
  obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hc
  unfold Clause.width
  have hinj : Function.Injective (fun i : Fin n => (i, !σ i)) :=
    fun _ _ h => (Prod.mk.inj h).1
  have hnodup : ((List.finRange n).map fun i => (i, !σ i)).Nodup :=
    (List.nodup_finRange n).map hinj
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_finRange]

/-- `completeUnsatCNF n` is unsatisfiable: every assignment falsifies its own clause. -/
theorem not_satisfiable_completeUnsatCNF (n : ℕ) : ¬ (completeUnsatCNF n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  let c : Clause (Fin n) := (List.finRange n).map fun i => (i, !σ i)
  have hc : c ∈ completeUnsatCNF n := by
    unfold completeUnsatCNF
    exact List.mem_map.2 ⟨σ, Finset.mem_toList.2 (Finset.mem_univ σ), rfl⟩
  have htrue := (CNF.eval_eq_true_iff σ _).1 hσ c hc
  obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff σ c).1 htrue
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  cases h : σ i <;> simp [h] at he

/-- **Non-vacuity of certificate-width lifting**: `completeUnsatCNF n` has certificate width `n`,
so every general `RectangleDAG` solving `lift (cnfSearch (completeUnsatCNF n))` has size at least
`(m / τ) ^ n`. -/
theorem pow_le_size_rectangleDAG_completeUnsatCNF {n m s : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτm : τ ≤ m)
    (hτn : 16 * (n : ℝ) * ((n * (Nat.log 2 m + 1) : ℕ) + n + 1) ≤ τ)
    {G : RectangleDAG (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n)) s}
    (hG : G.Solves (lift (cnfSearch (completeUnsatCNF n))) Set.univ Set.univ) :
    ((m : ℝ) / τ) ^ n ≤ s :=
  pow_le_size_of_rectangleDAG_cnf_width
    (fun _ hc => (width_mem_completeUnsatCNF hc).ge) hτ1 hτm hτn hG

/-- Concrete unsatisfiable 2-variable CNF split across `Fin 1 ⊕ Fin 1`:
`(x₀ ∨ y₀) ∧ (¬x₀) ∧ (¬y₀)`. -/
def exampleSplitCNF : CNF (Fin 1 ⊕ Fin 1) :=
  [[(.inl 0, true), (.inr 0, true)], [(.inl 0, false)], [(.inr 0, false)]]

/-- **Non-vacuity of semantic Resolution ↔ subcube rectangle-DAGs**: `exampleSplitCNF` admits a
5-node subcube rectangle-DAG of width `2` solving its split falsified-clause search problem, as
well as a 5-line semantic Cutting Planes refutation and linear halfspace-DAG. -/
theorem exists_exampleSplitCNF_subcubeRectangleDAG :
    ∃ G : RectangleDAG (Fin 1 → Bool) (Fin 1 → Bool) (Clause (Fin 1 ⊕ Fin 1)) 5,
      G.IsSubcubeWidth 2 ∧
      G.Solves (splitSearch (cnfSearch exampleSplitCNF)) Set.univ Set.univ := by
  let C : Fin 5 → Clause (Fin 1 ⊕ Fin 1)
    | 0 => [(.inl 0, true), (.inr 0, true)]
    | 1 => [(.inl 0, false)]
    | 2 => [(.inr 0, false)]
    | 3 => [(.inr 0, true)]
    | 4 => []
  have hderiv : IsSemanticResDerivation exampleSplitCNF C := by
    intro j
    fin_cases j
    · exact Or.inl ⟨[(.inl 0, true), (.inr 0, true)], by simp [exampleSplitCNF], fun _ h => h⟩
    · exact Or.inl ⟨[(.inl 0, false)], by simp [exampleSplitCNF], fun _ h => h⟩
    · exact Or.inl ⟨[(.inr 0, false)], by simp [exampleSplitCNF], fun _ h => h⟩
    · refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, fun σ h₀ h₁ => ?_⟩)
      simp only [C, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h₀ h₁ ⊢
      cases hx : σ (.inl 0) <;> cases hy : σ (.inr 0) <;> simp_all
    · refine Or.inr (Or.inr ⟨3, 2, by decide, by decide, fun σ h₃ h₂ => ?_⟩)
      simp only [C, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h₃ h₂ ⊢
      cases hy : σ (.inr 0) <;> simp_all
  have hw : ∀ j : Fin 5, (C j).width ≤ 2 := by
    intro j; fin_cases j <;> decide
  exact exists_subcubeRectangleDAG_iff_semanticResRefutation.2 ⟨C, ⟨hderiv, 4, rfl⟩, hw⟩

/-- **Non-vacuity of semantic Cutting Planes ↔ linear halfspace-DAGs**: translating
`exampleSplitCNF` to linear inequalities gives a 5-node linear halfspace-DAG and a bounded-size
rectangle-DAG solving its falsified-inequality search problem. -/
theorem exists_exampleSplitCNF_linearHalfspaceDAG :
    ∃ H : HalfspaceDAG (Fin 1 → Bool) (Fin 1 → Bool) (Ineq (Fin 1 ⊕ Fin 1)) 5,
      H.IsLinear ∧
      H.Solves (splitSearch (ineqSearch exampleSplitCNF.toIneqs)) Set.univ Set.univ := by
  let L : Fin 5 → Ineq (Fin 1 ⊕ Fin 1)
    | 0 => Clause.toIneq [(.inl 0, true), (.inr 0, true)]
    | 1 => Clause.toIneq [(.inl 0, false)]
    | 2 => Clause.toIneq [(.inr 0, false)]
    | 3 => Clause.toIneq [(.inr 0, true)]
    | 4 => Ineq.contra
  have hderiv : IsSemanticCPDerivation exampleSplitCNF.toIneqs L := by
    intro j
    fin_cases j
    · exact Or.inl ⟨L 0, CNF.toIneq_mem_toIneqs (by simp [exampleSplitCNF]), fun _ h => h⟩
    · exact Or.inl ⟨L 1, CNF.toIneq_mem_toIneqs (by simp [exampleSplitCNF]), fun _ h => h⟩
    · exact Or.inl ⟨L 2, CNF.toIneq_mem_toIneqs (by simp [exampleSplitCNF]), fun _ h => h⟩
    · refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, fun σ h₀ h₁ => ?_⟩)
      simp only [L, Clause.holds_toIneq_iff] at h₀ h₁ ⊢
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h₀ h₁ ⊢
      cases hx : σ (.inl 0) <;> cases hy : σ (.inr 0) <;> simp_all
    · refine Or.inr (Or.inr ⟨3, 2, by decide, by decide, fun σ h₃ h₂ => ?_⟩)
      simp only [L, Clause.holds_toIneq_iff] at h₃ h₂
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h₃ h₂
      cases hy : σ (.inr 0) <;> simp_all
  exact exists_linearHalfspaceDAG_iff_semanticCPRefutation.2
    ⟨L, ⟨hderiv, 4, Ineq.not_holds_contra⟩⟩

end NonVacuityExamples

end Cslib.Communication.Lifting
