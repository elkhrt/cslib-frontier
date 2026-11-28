/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.NFA
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Colored Walk Reductions, NFA State Padding, and Undirected Orientation Gadgets

This module formalizes reusable combinatorial and automata-theoretic equivalence gadgets between
nondeterministic finite automata (`NFA`) and directed/undirected colored-walk problems:

## Main definitions

* `CslibFrontier.Complexity.FineGrained.padNFA`: extends `M : NFA α (Fin n)` with `extra`
  unreachable non-accepting states in `Fin (n + extra)`.
* `CslibFrontier.Complexity.FineGrained.DirEdgeColoredGraph`: directed graph with edge-color
  relation `step : V → C → Set V` and recursive color-prescribed walk predicate `HasWalk`.
* `CslibFrontier.Complexity.FineGrained.DirNodeColoredGraph`: directed graph with vertex coloring
  `color : V → C` and recursive target-colored walk predicate `HasWalk`.
* `CslibFrontier.Complexity.FineGrained.undirEdgeGadgetRel`,
  `CslibFrontier.Complexity.FineGrained.undirGadgetAdj`,
  `CslibFrontier.Complexity.FineGrained.undirNodeGadgetColor`: the `6 * |V|`-vertex undirected
  `P = 4` orientation gadgets reducing directed `2`-node-colored walks to undirected `2`-edge- and
  `2`-node-colored walks without alphabet blow-up.

## Main results

* `CslibFrontier.Complexity.FineGrained.accepts_padNFA`: isolated state padding preserves
  `NFA.accepts` identically.
* `CslibFrontier.Complexity.FineGrained.mem_accepts_toNFA_iff`: exact equivalence between
  `DirEdgeColoredGraph.HasWalk` and `Mathlib` `NFA.accepts`.
* `CslibFrontier.Complexity.FineGrained.hasWalk_toEdgeColored_iff`: exact equivalence of the
  node-to-edge color reduction `c'(u, v) = c(v)`.
* `CslibFrontier.Complexity.FineGrained.undirEdgeGadget_claim`,
  `CslibFrontier.Complexity.FineGrained.undirNodeGadget_claim`: orientation-gadget uniqueness
  theorems showing that from `v_in`, the unique `5`-step undirected walk matching `col(c)` is the
  forward gadget path `(v_in, v_1, v_2, v_3, v_4, v_out)` and requires `c = color v`.
-/

public section

namespace CslibFrontier.Complexity.FineGrained

/-! ### Isolated-State Padding Invariance on `Mathlib` `NFA` -/

/-- Extend `M : NFA α (Fin n)` with `extra` unreachable, non-accepting states in `Fin (n + extra)`.
-/
def padNFA {α : Type*} {n : ℕ} (M : NFA α (Fin n)) (extra : ℕ) : NFA α (Fin (n + extra)) where
  step q a := { q' | ∃ (hq : q.1 < n) (hq' : q'.1 < n), ⟨q'.1, hq'⟩ ∈ M.step ⟨q.1, hq⟩ a }
  start := { q | ∃ hq : q.1 < n, ⟨q.1, hq⟩ ∈ M.start }
  accept := { q | ∃ hq : q.1 < n, ⟨q.1, hq⟩ ∈ M.accept }

private theorem stepSet_padNFA_image {α : Type*} {n : ℕ} (M : NFA α (Fin n)) (extra : ℕ)
    (S : Set (Fin n)) (a : α) :
    (padNFA M extra).stepSet ((Fin.castAdd extra) '' S) a =
      (Fin.castAdd extra) '' (M.stepSet S a) := by
  ext q'
  simp only [NFA.mem_stepSet, Set.mem_image, padNFA, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨q, hqS, rfl⟩, hq_lt, hq'_lt, hstep⟩
    exact ⟨⟨q'.1, hq'_lt⟩, ⟨q, hqS, hstep⟩, Fin.ext rfl⟩
  · rintro ⟨q'_orig, ⟨q, hqS, hstep⟩, rfl⟩
    exact ⟨Fin.castAdd extra q, ⟨q, hqS, rfl⟩, q.2, q'_orig.2, hstep⟩

private theorem evalFrom_padNFA_image {α : Type*} {n : ℕ} (M : NFA α (Fin n)) (extra : ℕ)
    (S : Set (Fin n)) (w : List α) :
    (padNFA M extra).evalFrom ((Fin.castAdd extra) '' S) w =
      (Fin.castAdd extra) '' (M.evalFrom S w) := by
  induction w generalizing S with
  | nil => rfl
  | cons a tl ih =>
    simp only [NFA.evalFrom_cons, stepSet_padNFA_image, ih]

/-- Padding an `NFA α (Fin n)` with `extra` isolated states leaves the accepted language unchanged.
-/
theorem accepts_padNFA {α : Type*} {n : ℕ} (M : NFA α (Fin n)) (extra : ℕ) :
    (padNFA M extra).accepts = M.accepts := by
  have hstart : (padNFA M extra).start = (Fin.castAdd extra) '' M.start := by
    ext q
    simp only [padNFA, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hq, hm⟩
      exact ⟨⟨q.1, hq⟩, hm, Fin.ext rfl⟩
    · rintro ⟨q0, hm, rfl⟩
      exact ⟨q0.2, hm⟩
  ext w
  simp only [NFA.mem_accepts, hstart, evalFrom_padNFA_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨hacc_lt, hacc⟩, q, hq_ev, heq⟩
    subst heq
    have hq_eq : (⟨(Fin.castAdd extra q).1, hacc_lt⟩ : Fin n) = q := Fin.ext rfl
    rw [hq_eq] at hacc
    exact ⟨q, hacc, hq_ev⟩
  · rintro ⟨q, hacc, hq_ev⟩
    exact ⟨Fin.castAdd extra q, ⟨q.2, hacc⟩, q, hq_ev, rfl⟩

/-! ### Directed Edge-Colored and Node-Colored Walk Equivalences -/

/-- Directed graph over vertex type `V` with labeled transitions `step : V → C → Set V`. -/
structure DirEdgeColoredGraph (V C : Type*) where
  /-- Adjacency relation: `v ∈ step u c` means there is a `c`-colored directed edge `u → v`. -/
  step : V → C → Set V

/-- Inductive `s`-`t` walk predicate in `G : DirEdgeColoredGraph V C` spelling `cs : List C`. -/
inductive DirEdgeColoredGraph.HasWalk {V C : Type*} (G : DirEdgeColoredGraph V C) :
    V → V → List C → Prop
  /-- Empty walk of length `0` from `u` to `u`. -/
  | nil (u : V) : G.HasWalk u u []
  /-- Prepend a `c`-colored directed edge `u → v` to a walk from `v` to `w`. -/
  | cons {u v w : V} {c : C} {cs : List C} :
      v ∈ G.step u c → G.HasWalk v w cs → G.HasWalk u w (c :: cs)

/-- Associated `NFA C V` with initial state `{s}` and accepting state `{t}`. -/
def DirEdgeColoredGraph.toNFA {V C : Type*} (G : DirEdgeColoredGraph V C) (s t : V) : NFA C V where
  step := G.step
  start := {s}
  accept := {t}

private theorem evalFrom_singleton_iff_hasWalk {V C : Type*} (G : DirEdgeColoredGraph V C)
    (s t : V) (w : List C) :
    t ∈ (G.toNFA s t).evalFrom {s} w ↔ G.HasWalk s t w := by
  induction w generalizing s with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff]
    exact ⟨fun h => h ▸ .nil t, fun h => by cases h; rfl⟩
  | cons c cs ih =>
    have hstep : (G.toNFA s t).stepSet {s} c = G.step s c := by
      ext v; simp [DirEdgeColoredGraph.toNFA]
    have heval_indep : ∀ (s₁ s₂ : V) (S : Set V) (u : List C),
        (G.toNFA s₁ t).evalFrom S u = (G.toNFA s₂ t).evalFrom S u := by
      intro _ _ S u
      induction u generalizing S with
      | nil => rfl
      | cons a tl ihtl =>
        simp only [NFA.evalFrom_cons]
        exact ihtl _
    rw [NFA.evalFrom_cons, hstep]
    constructor
    · intro ht
      have hmem : ∃ v, v ∈ G.step s c ∧ t ∈ (G.toNFA v t).evalFrom {v} cs := by
        have hunion : ∀ (S : Set V) (u : List C) (x : V),
            x ∈ (G.toNFA s t).evalFrom S u ↔ ∃ v ∈ S, x ∈ (G.toNFA s t).evalFrom {v} u := by
          intro S u
          induction u generalizing S with
          | nil => intro x; simp
          | cons a tl ihtl =>
            intro x
            rw [NFA.evalFrom_cons, ihtl]
            constructor
            · rintro ⟨w', hw', hx⟩
              rw [NFA.mem_stepSet] at hw'
              rcases hw' with ⟨v, hvS, hstep_vw⟩
              refine ⟨v, hvS, ?_⟩
              rw [NFA.evalFrom_cons, ihtl]
              exact ⟨w', by rw [NFA.mem_stepSet]; exact ⟨v, rfl, hstep_vw⟩, hx⟩
            · rintro ⟨v, hvS, hx⟩
              rw [NFA.evalFrom_cons, ihtl] at hx
              rcases hx with ⟨w', hw', hx'⟩
              rw [NFA.mem_stepSet] at hw'
              rcases hw' with ⟨u, hu, hstep_vw⟩
              simp only [Set.mem_singleton_iff] at hu
              rw [hu] at hstep_vw
              exact ⟨w', by rw [NFA.mem_stepSet]; exact ⟨v, hvS, hstep_vw⟩, hx'⟩
        obtain ⟨v, he, htv⟩ := (hunion _ cs t).mp ht
        exact ⟨v, he, by rwa [heval_indep v s]⟩
      rcases hmem with ⟨v, he, htv⟩
      exact .cons he ((ih v).mp htv)
    · intro hw
      cases hw with
      | cons he hrest =>
        rename_i v
        have htv := (ih v).mpr hrest
        rw [heval_indep v s] at htv
        have hmono : ∀ (S₁ S₂ : Set V), S₁ ⊆ S₂ → ∀ u : List C,
            (G.toNFA s t).evalFrom S₁ u ⊆ (G.toNFA s t).evalFrom S₂ u := by
          intro S₁ S₂ hsub u
          induction u generalizing S₁ S₂ with
          | nil => exact hsub
          | cons a tl ihtl =>
            refine ihtl _ _ fun x hx => ?_
            rw [NFA.mem_stepSet] at hx ⊢
            rcases hx with ⟨y, hy, hxy⟩
            exact ⟨y, hsub hy, hxy⟩
        exact hmono {v} (G.step s c)
          (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; exact he) cs htv

/-- Bijection between edge-colored walks from `s` to `t` in `G` and words accepted by `G.toNFA s t`.
-/
theorem mem_accepts_toNFA_iff {V C : Type*} (G : DirEdgeColoredGraph V C) (s t : V) (w : List C) :
    w ∈ (G.toNFA s t).accepts ↔ G.HasWalk s t w := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨q, hacc, hev⟩
    simp only [DirEdgeColoredGraph.toNFA, Set.mem_singleton_iff] at hacc
    subst hacc
    exact (evalFrom_singleton_iff_hasWalk G s q w).mp hev
  · intro hw
    exact ⟨t, rfl, (evalFrom_singleton_iff_hasWalk G s t w).mpr hw⟩

/-- Directed node-colored graph over `(V, C)`. -/
structure DirNodeColoredGraph (V C : Type*) where
  /-- Set of directed edges `(u, v)`. -/
  edges : Set (V × V)
  /-- Vertex coloring assigning each vertex a color in `C`. -/
  color : V → C

/-- Inductive `s`-`t` walk predicate in `G : DirNodeColoredGraph V C` with node-color sequence `cs`.
-/
inductive DirNodeColoredGraph.HasWalk {V C : Type*} (G : DirNodeColoredGraph V C) :
    V → V → List C → Prop
  /-- Empty walk of length `0` from `u` to `u`. -/
  | nil (u : V) : G.HasWalk u u []
  /-- Prepend a directed edge `(u, v)` recording the target color `G.color v`. -/
  | cons {u v w : V} {cs : List C} :
      (u, v) ∈ G.edges → G.HasWalk v w cs → G.HasWalk u w (G.color v :: cs)

/-- Canonical reduction from node-colored to edge-colored directed graphs (`c'(u, v) = c(v)`). -/
def DirNodeColoredGraph.toEdgeColored {V C : Type*} (G : DirNodeColoredGraph V C) :
    DirEdgeColoredGraph V C where
  step u c := { v | (u, v) ∈ G.edges ∧ G.color v = c }

/-- Exact equivalence of the node-to-edge color reduction `c'(u, v) = c(v)`. -/
theorem hasWalk_toEdgeColored_iff {V C : Type*} (G : DirNodeColoredGraph V C)
    (s t : V) (cs : List C) :
    G.toEdgeColored.HasWalk s t cs ↔ G.HasWalk s t cs := by
  constructor
  · intro h
    induction h with
    | nil u => exact .nil u
    | cons he _ ih =>
      rcases he with ⟨hadj, rfl⟩
      exact .cons hadj ih
  · intro h
    induction h with
    | nil u => exact .nil u
    | cons hadj _ ih => exact .cons ⟨hadj, rfl⟩ ih

/-! ### Undirected `P = 4` Orientation Gadgets -/

/-- Six gadget roles `{v_in, v_1, v_2, v_3, v_4, v_out}` per vertex in the `P = 4` undirected
orientation gadgets. -/
inductive GadgetRole where
  /-- Incoming gadget portal `v_in`. -/
  | vin
  /-- First internal path vertex `v_1`. -/
  | p1
  /-- Second internal path vertex `v_2`. -/
  | p2
  /-- Third internal path vertex `v_3`. -/
  | p3
  /-- Fourth internal path vertex `v_4`. -/
  | p4
  /-- Outgoing gadget portal `v_out`. -/
  | vout
  deriving DecidableEq, Repr

/-- Symmetric edge-colored undirected adjacency relation of the `P = 4` gadget reducing directed
`2`-node-colored walks to undirected `2`-edge-colored walks (`Bool` colors: `false` = 1, `true` = 2;
inter-gadget `{u_out, v_in}` has color `false`, internal path has colors
`(true, color v, color v, false, true)`). -/
def undirEdgeGadgetRel {V : Type*} (G : DirNodeColoredGraph V Bool) :
    V × GadgetRole → Bool → V × GadgetRole → Prop :=
  fun x col y =>
    -- Forward orientation
    (∃ u v, (u, v) ∈ G.edges ∧ col = false ∧
      ((x = (u, .vout) ∧ y = (v, .vin)) ∨ (x = (v, .vin) ∧ y = (u, .vout)))) ∨
    (∃ v, col = true ∧
      ((x = (v, .vin) ∧ y = (v, .p1)) ∨ (x = (v, .p1) ∧ y = (v, .vin)))) ∨
    (∃ v, col = G.color v ∧
      ((x = (v, .p1) ∧ y = (v, .p2)) ∨ (x = (v, .p2) ∧ y = (v, .p1)))) ∨
    (∃ v, col = G.color v ∧
      ((x = (v, .p2) ∧ y = (v, .p3)) ∨ (x = (v, .p3) ∧ y = (v, .p2)))) ∨
    (∃ v, col = false ∧
      ((x = (v, .p3) ∧ y = (v, .p4)) ∨ (x = (v, .p4) ∧ y = (v, .p3)))) ∨
    (∃ v, col = true ∧
      ((x = (v, .p4) ∧ y = (v, .vout)) ∨ (x = (v, .vout) ∧ y = (v, .p4))))

/-- Inductive `5`-step gadget walk check on `undirEdgeGadgetRel`. -/
def UndirEdgeWalk5 {V : Type*} (G : DirNodeColoredGraph V Bool)
    (z0 z1 z2 z3 z4 z5 : V × GadgetRole) (c : Bool) : Prop :=
  undirEdgeGadgetRel G z0 true z1 ∧
  undirEdgeGadgetRel G z1 c z2 ∧
  undirEdgeGadgetRel G z2 c z3 ∧
  undirEdgeGadgetRel G z3 false z4 ∧
  undirEdgeGadgetRel G z4 true z5

/-- Uniqueness of the `5`-step undirected edge-colored orientation gadget walk: starting at
`z0 = (v, .vin)`, a `5`-step undirected walk realizes edge-color sequence `(true, c, c, false,
true)` if and only if `c = G.color v` and `(z1, z2, z3, z4, z5) = ((v, .p1), (v, .p2), (v, .p3),
(v, .p4), (v, .vout))`. -/
theorem undirEdgeGadget_claim {V : Type*} (G : DirNodeColoredGraph V Bool)
    (v : V) (c : Bool) (z1 z2 z3 z4 z5 : V × GadgetRole) :
    UndirEdgeWalk5 G (v, .vin) z1 z2 z3 z4 z5 c ↔
      c = G.color v ∧
      z1 = (v, .p1) ∧ z2 = (v, .p2) ∧ z3 = (v, .p3) ∧ z4 = (v, .p4) ∧ z5 = (v, .vout) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    -- Step 1: from `(v, .vin)` with color `true`, only `(v, .p1)` is reachable
    have hz1 : z1 = (v, .p1) := by
      dsimp only [undirEdgeGadgetRel] at h1
      rcases h1 with ⟨_, _, _, hcol, _⟩ | ⟨v', _, hxy⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ |
          ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
      · cases hcol
      · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
        · injection h with hv _; subst hv; rfl
        · injection h with _ hr; cases hr
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · cases hcol
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
    subst hz1
    -- Split on `c : Bool` (`false` corresponds to color 1, `true` corresponds to color 2)
    cases c with
    | false =>
      -- Step 2: from `(v, .p1)` with color `false`, cannot go back to `.vin` (color `true`), so
      -- must go to `(v, .p2)` with `G.color v = false`!
      have hz2 : G.color v = false ∧ z2 = (v, .p2) := by
        dsimp only [undirEdgeGadgetRel] at h2
        rcases h2 with ⟨_, _, _, _, hxy⟩ | ⟨_, hcol, _⟩ | ⟨v', hcol, hxy⟩ | ⟨_, _, hxy⟩ |
            ⟨_, _, hxy⟩ | ⟨_, hcol, _⟩
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · cases hcol
        · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; exact ⟨hcol.symm, rfl⟩
          · injection h with _ hr; cases hr
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · cases hcol
      rcases hz2 with ⟨hcv, rfl⟩
      -- Step 3: from `(v, .p2)` with color `false`, `z3` is `(v, .p1)` or `(v, .p3)`
      have hz3 : z3 = (v, .p1) ∨ z3 = (v, .p3) := by
        dsimp only [undirEdgeGadgetRel] at h3
        rcases h3 with ⟨_, _, _, _, hxy⟩ | ⟨_, hcol, _⟩ | ⟨v', _, hxy⟩ | ⟨v', _, hxy⟩ |
            ⟨_, _, hxy⟩ | ⟨_, hcol, _⟩
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
          · injection h with _ hr; cases hr
          · injection h with hv _; subst hv; exact Or.inl rfl
        · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; exact Or.inr rfl
          · injection h with _ hr; cases hr
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · cases hcol
      rcases hz3 with rfl | rfl
      · -- If `z3 = (v, .p1)`, step 4 (color `false`) forces `z4 = (v, .p2)`, which has NO color
        -- `true` edge when `G.color v = false`!
        have hz4 : z4 = (v, .p2) := by
          dsimp only [undirEdgeGadgetRel] at h4
          rcases h4 with ⟨_, _, _, _, hxy⟩ | ⟨_, hcol, _⟩ | ⟨v', _, hxy⟩ | ⟨_, _, hxy⟩ |
              ⟨_, _, hxy⟩ | ⟨_, hcol, _⟩
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · cases hcol
          · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; rfl
            · injection h with _ hr; cases hr
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · cases hcol
        subst hz4
        exfalso
        dsimp only [undirEdgeGadgetRel] at h5
        rcases h5 with ⟨_, _, _, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨v', hcol, hxy⟩ | ⟨v', hcol, hxy⟩ |
            ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
          · injection h with _ hr; cases hr
          · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
          · injection h with _ hr; cases hr
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · -- `z3 = (v, .p3)`: step 4 (color `false`) gives `z4 ∈ {(v, .p2), (v, .p4)}`
        have hz4 : z4 = (v, .p2) ∨ z4 = (v, .p4) := by
          dsimp only [undirEdgeGadgetRel] at h4
          rcases h4 with ⟨_, _, _, _, hxy⟩ | ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨v', _, hxy⟩ |
              ⟨v', _, hxy⟩ | ⟨_, hcol, _⟩
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
            · injection h with _ hr; cases hr
            · injection h with hv _; subst hv; exact Or.inl rfl
          · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; exact Or.inr rfl
            · injection h with _ hr; cases hr
          · cases hcol
        rcases hz4 with rfl | rfl
        · exfalso
          dsimp only [undirEdgeGadgetRel] at h5
          rcases h5 with ⟨_, _, _, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨v', hcol, hxy⟩ | ⟨v', hcol, hxy⟩ |
              ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
          · cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
            · injection h with _ hr; cases hr
            · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
            · injection h with _ hr; cases hr
          · cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · -- From `z4 = (v, .p4)` with color `true`, only `(v, .vout)` has color `true`
          have hz5 : z5 = (v, .vout) := by
            dsimp only [undirEdgeGadgetRel] at h5
            rcases h5 with ⟨_, _, _, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ |
                ⟨_, hcol, _⟩ | ⟨v', _, hxy⟩
            · cases hcol
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · cases hcol
            · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
              · injection h with hv _; subst hv; rfl
              · injection h with _ hr; cases hr
          exact ⟨hcv.symm, rfl, rfl, rfl, rfl, hz5⟩
    | true =>
      -- Case `c = true`: step 2 from `(v, .p1)` with color `true` gives `z2 = (v, .vin)` or
      -- (`G.color v = true` and `z2 = (v, .p2)`)
      have hz2 : z2 = (v, .vin) ∨ (G.color v = true ∧ z2 = (v, .p2)) := by
        dsimp only [undirEdgeGadgetRel] at h2
        rcases h2 with ⟨_, _, _, hcol, _⟩ | ⟨v', _, hxy⟩ | ⟨v', hcol, hxy⟩ | ⟨_, _, hxy⟩ |
            ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
          · injection h with _ hr; cases hr
          · injection h with hv _; subst hv; exact Or.inl rfl
        · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; exact Or.inr ⟨hcol.symm, rfl⟩
          · injection h with _ hr; cases hr
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      -- Helper: from `(v, .p1)` in 2 remaining steps `(false, true)`, contradiction!
      have no_from_p1 : ¬ (undirEdgeGadgetRel G (v, .p1) false z4 ∧
          undirEdgeGadgetRel G z4 true z5) := by
        rintro ⟨ha, hb⟩
        have hz4_p2 : G.color v = false ∧ z4 = (v, .p2) := by
          dsimp only [undirEdgeGadgetRel] at ha
          rcases ha with ⟨_, _, _, _, hxy⟩ | ⟨_, hcol, _⟩ | ⟨v', hcol, hxy⟩ | ⟨_, _, hxy⟩ |
              ⟨_, _, hxy⟩ | ⟨_, hcol, _⟩
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · cases hcol
          · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; exact ⟨hcol.symm, rfl⟩
            · injection h with _ hr; cases hr
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · cases hcol
        rcases hz4_p2 with ⟨hcv, rfl⟩
        dsimp only [undirEdgeGadgetRel] at hb
        rcases hb with ⟨_, _, _, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨v', hcol, hxy⟩ | ⟨v', hcol, hxy⟩ |
            ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
          · injection h with _ hr; cases hr
          · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
          · injection h with _ hr; cases hr
        · cases hcol
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      rcases hz2 with rfl | ⟨hcv, rfl⟩
      · -- `z2 = (v, .vin)`: step 3 (color `true`) forces `z3 = (v, .p1)`, ruled out by `no_from_p1`
        have hz3_p1 : z3 = (v, .p1) := by
          dsimp only [undirEdgeGadgetRel] at h3
          rcases h3 with ⟨_, _, _, hcol, _⟩ | ⟨v', _, hxy⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ |
              ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
          · cases hcol
          · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; rfl
            · injection h with _ hr; cases hr
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        subst hz3_p1
        exact False.elim (no_from_p1 ⟨h4, h5⟩)
      · -- `G.color v = true` and `z2 = (v, .p2)`: step 3 gives `z3 = (v, .p1)` or `z3 = (v, .p3)`
        have hz3 : z3 = (v, .p1) ∨ z3 = (v, .p3) := by
          dsimp only [undirEdgeGadgetRel] at h3
          rcases h3 with ⟨_, _, _, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨v', _, hxy⟩ | ⟨v', _, hxy⟩ |
              ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩
          · cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
            · injection h with _ hr; cases hr
            · injection h with hv _; subst hv; exact Or.inl rfl
          · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; exact Or.inr rfl
            · injection h with _ hr; cases hr
          · cases hcol
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        rcases hz3 with rfl | rfl
        · exact False.elim (no_from_p1 ⟨h4, h5⟩)
        · -- `z3 = (v, .p3)` with `G.color v = true`: step 4 (color `false`) forces `z4 = (v, .p4)`!
          have hz4 : z4 = (v, .p4) := by
            dsimp only [undirEdgeGadgetRel] at h4
            rcases h4 with ⟨_, _, _, _, hxy⟩ | ⟨_, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨v', hcol, hxy⟩ |
                ⟨v', _, hxy⟩ | ⟨_, hcol, _⟩
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · cases hcol
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩
              · injection h with _ hr; cases hr
              · injection h with hv _; subst hv; rw [hcv] at hcol; cases hcol
            · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
              · injection h with hv _; subst hv; rfl
              · injection h with _ hr; cases hr
            · cases hcol
          subst hz4
          have hz5 : z5 = (v, .vout) := by
            dsimp only [undirEdgeGadgetRel] at h5
            rcases h5 with ⟨_, _, _, hcol, _⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ |
                ⟨_, hcol, _⟩ | ⟨v', _, hxy⟩
            · cases hcol
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · cases hcol
            · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
              · injection h with hv _; subst hv; rfl
              · injection h with _ hr; cases hr
          exact ⟨hcv.symm, rfl, rfl, rfl, rfl, hz5⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩))))

/-- Uncolored symmetric adjacency of the `P = 4` undirected gadget. -/
def undirGadgetAdj {V : Type*} (G : DirNodeColoredGraph V Bool)
    (x y : V × GadgetRole) : Prop :=
  (∃ u v, (u, v) ∈ G.edges ∧ ((x = (u, .vout) ∧ y = (v, .vin)) ∨ (x = (v, .vin) ∧
    y = (u, .vout)))) ∨
  (∃ v, (x = (v, .vin) ∧ y = (v, .p1)) ∨ (x = (v, .p1) ∧ y = (v, .vin))) ∨
  (∃ v, (x = (v, .p1) ∧ y = (v, .p2)) ∨ (x = (v, .p2) ∧ y = (v, .p1))) ∨
  (∃ v, (x = (v, .p2) ∧ y = (v, .p3)) ∨ (x = (v, .p3) ∧ y = (v, .p2))) ∨
  (∃ v, (x = (v, .p3) ∧ y = (v, .p4)) ∨ (x = (v, .p4) ∧ y = (v, .p3))) ∨
  (∃ v, (x = (v, .p4) ∧ y = (v, .vout)) ∨ (x = (v, .vout) ∧ y = (v, .p4)))

/-- Node coloring of the `P = 4` undirected node-colored gadget (`false` = 1, `true` = 2):
`(vin, p1, p2, p3, p4, vout) ↦ (false, true, G.color v, true, true, false)`. -/
def undirNodeGadgetColor {V : Type*} (G : DirNodeColoredGraph V Bool) :
    V × GadgetRole → Bool
  | (_, .vin) => false
  | (_, .p1) => true
  | (v, .p2) => G.color v
  | (_, .p3) => true
  | (_, .p4) => true
  | (_, .vout) => false

/-- `5`-step node-colored gadget walk check matching `(true, c, true, true, false)`. -/
def UndirNodeWalk5 {V : Type*} (G : DirNodeColoredGraph V Bool)
    (z0 z1 z2 z3 z4 z5 : V × GadgetRole) (c : Bool) : Prop :=
  (undirGadgetAdj G z0 z1 ∧ undirNodeGadgetColor G z1 = true) ∧
  (undirGadgetAdj G z1 z2 ∧ undirNodeGadgetColor G z2 = c) ∧
  (undirGadgetAdj G z2 z3 ∧ undirNodeGadgetColor G z3 = true) ∧
  (undirGadgetAdj G z3 z4 ∧ undirNodeGadgetColor G z4 = true) ∧
  (undirGadgetAdj G z4 z5 ∧ undirNodeGadgetColor G z5 = false)

/-- Uniqueness of the `5`-step undirected node-colored orientation gadget walk: starting at
`z0 = (v, .vin)`, a `5`-step undirected walk realizes node-color sequence `(true, c, true, true,
false)` if and only if `c = G.color v` and `(z1, z2, z3, z4, z5) = ((v, .p1), (v, .p2), (v, .p3),
(v, .p4), (v, .vout))`. -/
theorem undirNodeGadget_claim {V : Type*} (G : DirNodeColoredGraph V Bool)
    (v : V) (c : Bool) (z1 z2 z3 z4 z5 : V × GadgetRole) :
    UndirNodeWalk5 G (v, .vin) z1 z2 z3 z4 z5 c ↔
      c = G.color v ∧
      z1 = (v, .p1) ∧ z2 = (v, .p2) ∧ z3 = (v, .p3) ∧ z4 = (v, .p4) ∧ z5 = (v, .vout) := by
  constructor
  · rintro ⟨⟨ha1, hc1⟩, ⟨ha2, hc2⟩, ⟨ha3, hc3⟩, ⟨ha4, hc4⟩, ⟨ha5, hc5⟩⟩
    -- Step 1: only neighbor of `(v, .vin)` with node color `true` is `(v, .p1)`
    have hz1 : z1 = (v, .p1) := by
      dsimp only [undirGadgetAdj] at ha1
      rcases ha1 with ⟨u, v', _, hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
      · rcases hxy with ⟨h, _⟩ | ⟨_, rfl⟩
        · injection h with _ hr; cases hr
        · cases hc1
      · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
        · injection h with hv _; subst hv; rfl
        · injection h with _ hr; cases hr
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
    subst hz1
    -- Helper: `(v, .p2)` has NO neighbor of node color `false`!
    have no_false_from_p2 : ∀ w, undirGadgetAdj G (v, .p2) w →
      undirNodeGadgetColor G w ≠ false := by
      intro w hw hcf
      dsimp only [undirGadgetAdj] at hw
      rcases hw with ⟨_, _, _, hxy⟩ | ⟨_, hxy⟩ | ⟨v', hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
        · injection h with _ hr; cases hr
        · cases hcf
      · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
        · cases hcf
        · injection h with _ hr; cases hr
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
    -- Helper: from `(v, .p1)`, any neighbor of node color `true` is `(v, .p2)`!
    have p1_true_to_p2 : ∀ w, undirGadgetAdj G (v, .p1) w → undirNodeGadgetColor G w = true →
        w = (v, .p2) := by
      intro w hw hcw
      dsimp only [undirGadgetAdj] at hw
      rcases hw with ⟨_, _, _, hxy⟩ | ⟨v', hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨_, rfl⟩
        · injection h with _ hr; cases hr
        · cases hcw
      · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
        · injection h with hv _; subst hv; rfl
        · injection h with _ hr; cases hr
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
    -- Step 2: neighbors of `(v, .p1)` are `(v, .vin)` or `(v, .p2)`
    have hz2 : z2 = (v, .vin) ∨ (c = G.color v ∧ z2 = (v, .p2)) := by
      dsimp only [undirGadgetAdj] at ha2
      rcases ha2 with ⟨_, _, _, hxy⟩ | ⟨v', hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
        · injection h with _ hr; cases hr
        · injection h with hv _; subst hv; exact Or.inl rfl
      · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
        · injection h with hv _; subst hv
          exact Or.inr ⟨hc2.symm, rfl⟩
        · injection h with _ hr; cases hr
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
    rcases hz2 with rfl | ⟨hcv, rfl⟩
    · -- If `z2 = (v, .vin)`, step 3 (color `true`) forces `z3 = (v, .p1)`, step 4 (color `true`)
      -- forces `z4 = (v, .p2)`, contradicting `no_false_from_p2` at step 5!
      have hz3 : z3 = (v, .p1) := by
        dsimp only [undirGadgetAdj] at ha3
        rcases ha3 with ⟨_, _, _, hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
        · rcases hxy with ⟨h, _⟩ | ⟨_, rfl⟩
          · injection h with _ hr; cases hr
          · cases hc3
        · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; rfl
          · injection h with _ hr; cases hr
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      subst hz3
      have hz4 := p1_true_to_p2 z4 ha4 hc4
      subst hz4
      exact False.elim (no_false_from_p2 z5 ha5 hc5)
    · -- `c = G.color v` and `z2 = (v, .p2)`: step 3 gives `z3 = (v, .p1)` or `z3 = (v, .p3)`
      have hz3 : z3 = (v, .p1) ∨ z3 = (v, .p3) := by
        dsimp only [undirGadgetAdj] at ha3
        rcases ha3 with ⟨_, _, _, hxy⟩ | ⟨_, hxy⟩ | ⟨v', hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
          · injection h with _ hr; cases hr
          · injection h with hv _; subst hv; exact Or.inl rfl
        · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
          · injection h with hv _; subst hv; exact Or.inr rfl
          · injection h with _ hr; cases hr
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
      rcases hz3 with rfl | rfl
      · have hz4 := p1_true_to_p2 z4 ha4 hc4
        subst hz4
        exact False.elim (no_false_from_p2 z5 ha5 hc5)
      · -- `z3 = (v, .p3)`: step 4 gives `z4 = (v, .p2)` or `z4 = (v, .p4)`
        have hz4 : z4 = (v, .p2) ∨ z4 = (v, .p4) := by
          dsimp only [undirGadgetAdj] at ha4
          rcases ha4 with ⟨_, _, _, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨v', hxy⟩ | ⟨v', hxy⟩ | ⟨_, hxy⟩
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
          · rcases hxy with ⟨h, _⟩ | ⟨h, rfl⟩
            · injection h with _ hr; cases hr
            · injection h with hv _; subst hv; exact Or.inl rfl
          · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
            · injection h with hv _; subst hv; exact Or.inr rfl
            · injection h with _ hr; cases hr
          · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
        rcases hz4 with rfl | rfl
        · exact False.elim (no_false_from_p2 z5 ha5 hc5)
        · -- `z4 = (v, .p4)`: step 5 (color `false`) forces `z5 = (v, .vout)`!
          have hz5 : z5 = (v, .vout) := by
            dsimp only [undirGadgetAdj] at ha5
            rcases ha5 with ⟨_, _, _, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩ | ⟨v', hxy⟩
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> (injection h with _ hr; cases hr)
            · rcases hxy with ⟨h, _⟩ | ⟨_, rfl⟩
              · injection h with _ hr; cases hr
              · cases hc5
            · rcases hxy with ⟨h, rfl⟩ | ⟨h, _⟩
              · injection h with hv _; subst hv; rfl
              · injection h with _ hr; cases hr
          exact ⟨hcv, rfl, rfl, rfl, rfl, hz5⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨Or.inr (Or.inl ⟨v, Or.inl ⟨rfl, rfl⟩⟩), rfl⟩,
      ⟨Or.inr (Or.inr (Or.inl ⟨v, Or.inl ⟨rfl, rfl⟩⟩)), rfl⟩,
      ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨v, Or.inl ⟨rfl, rfl⟩⟩))), rfl⟩,
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, Or.inl ⟨rfl, rfl⟩⟩)))), rfl⟩,
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, Or.inl ⟨rfl, rfl⟩⟩)))), rfl⟩⟩

end CslibFrontier.Complexity.FineGrained

end
