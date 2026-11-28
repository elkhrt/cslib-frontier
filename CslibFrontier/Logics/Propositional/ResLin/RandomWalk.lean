/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CslibFrontier.Logics.Propositional.ResLin.Equidistribution

import CslibFrontier.Probability.PMF
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Decision-Tree Hardness and Random-Walk-with-Restarts Depth Lower Bounds

This module proves a general depth–size tradeoff for affine semantic DAGs and `Res(⊕)`
refutations of gadget-lifted CNFs `φ ∘ g`:

- **`(p, q)`-PDT-hardness** (`ClauseFalsifiedBy`, `NoFalsification`, `DownwardClosed`,
  `IsPDTHardSet`, `IsPDTHard`).
- **Affine-DAG simulation by parity decision trees** (`AffineDAG.simTree`).
- **Single-phase bottleneck lemma** (`get_next_node`): with constant probability, a random walk
  from a hard affine state either reaches a small-closure descendant of depth at least `q` or
  accumulates amortized closure exceeding `p`.
- **Random walk with restarts** (`random_walk_with_restart_official`,
  `random_walk_with_restart_resLin`): every `Res(⊕)` refutation (or affine DAG) of `φ ∘ g`
  satisfies `p * q / (2 * log₂ |Π|) ≤ depth(Π)`.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResLin

open Finset
open scoped BigOperators

private local instance instFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Partial Assignment Conditions and `(p, q)`-PDT Hardness -/

section PDTHardnessDefs

/-- A partial assignment `ρ` falsifies a propositional clause `c` if every literal `(v, b) ∈ c`
is fixed by `ρ` to `!b`. -/
@[expose]
def ClauseFalsifiedBy {ι : Type*} (c : Cslib.Logic.PL.Clause ι)
    (ρ : Cslib.BitString.PartialAssignment ι) : Prop :=
  ∀ l ∈ c, ρ l.1 = some (!l.2)

/-- No partial assignment in `P` falsifies any clause of `φ`. -/
@[expose]
def NoFalsification {ι : Type*} (φ : Cslib.Logic.PL.CNF ι)
    (P : Set (Cslib.BitString.PartialAssignment ι)) : Prop :=
  ∀ ρ ∈ P, ∀ c ∈ φ, ¬ ClauseFalsifiedBy c ρ

/-- `P` is downward closed if unfixing any subset of bits keeps an assignment in `P`. -/
@[expose]
def DownwardClosed {ι : Type*} (P : Set (Cslib.BitString.PartialAssignment ι)) : Prop :=
  ∀ ρ ∈ P, ∀ ρ' : Cslib.BitString.PartialAssignment ι, ρ.Extends ρ' → ρ' ∈ P

theorem empty_mem_of_downwardClosed {ι : Type*} {P : Set (Cslib.BitString.PartialAssignment ι)}
    (hne : P.Nonempty) (hdown : DownwardClosed P) :
    Cslib.BitString.PartialAssignment.empty ∈ P := by
  obtain ⟨ρ, hρ⟩ := hne
  exact hdown ρ hρ Cslib.BitString.PartialAssignment.empty (fun _ _ h ↦ by cases h)

theorem liftPartial_extends_of_subset {ι κ : Type*} [DecidableEq ι]
    (g : (κ → Bool) → Bool) {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) (x : ι × κ → ZMod 2) :
    (liftPartial g S₂ (restrictBlocks S₂ x)).Extends
      (liftPartial g S₁ (restrictBlocks S₁ x)) := by
  intro i b hb
  by_cases hi : i ∈ S₁
  · rw [liftPartial_of_mem _ _ hi] at hb
    rw [liftPartial_of_mem _ _ (hsub hi)]
    exact hb
  · rw [liftPartial_of_notMem _ _ hi] at hb
    cases hb

/-- **`(p, q)`-PDT-hard set of partial assignments** for a base CNF `φ` on `ι` and gadget `g` on
-- `κ`. -/
@[expose]
def IsPDTHardSet {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [DecidableEq κ]
    (φ : Cslib.Logic.PL.CNF ι) (g : (κ → Bool) → Bool)
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    (p q : ℕ) (P : Set (Cslib.BitString.PartialAssignment ι)) : Prop :=
  P.Nonempty ∧
  NoFalsification φ P ∧
  DownwardClosed P ∧
  ∀ (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)),
    #(amortizedClosureAffine A) ≤ p →
    ∀ (y : closureAffine A → κ → ZMod 2),
      IsExtendable A (closureAffine A) y →
      liftPartial g (closureAffine A) y ∈ P →
      ∃ μ : PMF (ι → Bool),
        (∀ z : ι → Bool, μ z ≠ 0 → (liftPartial g (closureAffine A) y).Agrees z) ∧
        ∀ (T : ParityDecisionTree (ι × κ) Unit),
          T.depth ≤ q →
          (1 / 3 : ℝ) ≤ condProb (liftedDist g hsurj μ)
            (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y)
            (fun x ↦
              let A' := T.pathAffine x ⊓ A ⊓ blockCylinder (closureAffine A) y
              liftPartial g (closureAffine A') (restrictBlocks (closureAffine A') x) ∈ P)

/-- A CNF `φ` is `(p, q)`-PDT-hard if it admits a `(p, q)`-PDT-hard set of partial assignments. -/
@[expose]
def IsPDTHard {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [DecidableEq κ]
    (φ : Cslib.Logic.PL.CNF ι) (g : (κ → Bool) → Bool)
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b) (p q : ℕ) : Prop :=
  ∃ P : Set (Cslib.BitString.PartialAssignment ι), IsPDTHardSet φ g hsurj p q P

end PDTHardnessDefs

/-! ### 2. Simulating an Affine DAG for `q` Query Steps -/

section DAGSimulation

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Follow weakening edges from `v` until reaching a query node or a leaf.
Terminates because `dag.topoRank` strictly decreases along every weakening edge. -/
def AffineDAG.skipWeaken {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) (v : dag.Node) : dag.Node :=
  match h : dag.kind v with
  | .weaken w =>
    have : dag.topoRank w < dag.topoRank v := (dag.weaken_sound v w h).2
    dag.skipWeaken w
  | _ => v
termination_by dag.topoRank v

theorem AffineDAG.skipWeaken_space_le {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) (v : dag.Node) :
    dag.space v ≤ dag.space (dag.skipWeaken v) := by
  unfold AffineDAG.skipWeaken
  split
  · next w h =>
    have : dag.topoRank w < dag.topoRank v := (dag.weaken_sound v w h).2
    exact (dag.weaken_sound v w h).1.trans (dag.skipWeaken_space_le w)
  · exact le_rfl
termination_by dag.topoRank v

theorem AffineDAG.skipWeaken_hasPath {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) (v : dag.Node) :
    dag.HasPathOfLength v (dag.skipWeaken v) 0 := by
  unfold AffineDAG.skipWeaken
  split
  · next w h =>
    have : dag.topoRank w < dag.topoRank v := (dag.weaken_sound v w h).2
    exact .weaken h (dag.skipWeaken_hasPath w)
  · exact .refl v
termination_by dag.topoRank v

theorem AffineDAG.skipWeaken_not_weaken {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) (v : dag.Node) (w : dag.Node) :
    dag.kind (dag.skipWeaken v) ≠ .weaken w := by
  unfold AffineDAG.skipWeaken
  split
  · next u h =>
    have : dag.topoRank u < dag.topoRank v := (dag.weaken_sound v u h).2
    exact dag.skipWeaken_not_weaken u w
  · next h => exact fun h' ↦ h w h'
termination_by dag.topoRank v

/-- Map leaf outputs of a parity decision tree. -/
def ParityDecisionTree.map {V α β : Type*} (f : α → β) :
    ParityDecisionTree V α → ParityDecisionTree V β
  | .leaf a => .leaf (f a)
  | .node ℓ t₀ t₁ => .node ℓ (ParityDecisionTree.map f t₀) (ParityDecisionTree.map f t₁)

private theorem simTree_map_depth {V α β : Type*} (f : α → β) (T : ParityDecisionTree V α) :
    (T.map f).depth = T.depth := by
  induction T with
  | leaf _ => simp [ParityDecisionTree.map, ParityDecisionTree.depth_leaf]
  | node _ _ _ ih₀ ih₁ =>
    simp [ParityDecisionTree.map, ParityDecisionTree.depth_node, ih₀, ih₁]

private theorem simTree_map_eval {V α β : Type*} [Fintype V] (f : α → β)
    (T : ParityDecisionTree V α) (x : V → ZMod 2) :
    (T.map f).eval x = f (T.eval x) := by
  induction T with
  | leaf _ => simp [ParityDecisionTree.map, ParityDecisionTree.eval_leaf]
  | node ℓ _ _ ih₀ ih₁ =>
    unfold ParityDecisionTree.map
    rw [ParityDecisionTree.eval_node, ParityDecisionTree.eval_node]
    split_ifs <;> [exact ih₀; exact ih₁]

private theorem simTree_map_pathAffine {V α β : Type*} [Fintype V] (f : α → β)
    (T : ParityDecisionTree V α) (x : V → ZMod 2) :
    (T.map f).pathAffine x = T.pathAffine x := by
  induction T with
  | leaf _ => simp [ParityDecisionTree.map, ParityDecisionTree.pathAffine_leaf]
  | node ℓ _ _ ih₀ ih₁ =>
    unfold ParityDecisionTree.map
    rw [ParityDecisionTree.pathAffine_node, ParityDecisionTree.pathAffine_node]
    split_ifs <;> [rw [ih₀]; rw [ih₁]]

/-- Parity decision tree simulating `dag` starting from node `v` for at most `q` query steps. Leaves
-- return `(endNode, stepsTaken)`. -/
def AffineDAG.simTree {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) : ℕ → dag.Node → ParityDecisionTree V (dag.Node × ℕ)
  | 0, v => .leaf (v, 0)
  | q + 1, v =>
    let u := dag.skipWeaken v
    match dag.kind u with
    | .query ℓ b w₀ w₁ =>
      if b = 0 then
        .node ℓ ((dag.simTree q w₀).map fun p ↦ (p.1, p.2 + 1))
          ((dag.simTree q w₁).map fun p ↦ (p.1, p.2 + 1))
      else
        .node ℓ ((dag.simTree q w₁).map fun p ↦ (p.1, p.2 + 1))
          ((dag.simTree q w₀).map fun p ↦ (p.1, p.2 + 1))
    | _ => .leaf (u, 0)

theorem AffineDAG.simTree_depth_le {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) (q : ℕ) (v : dag.Node) :
    (dag.simTree q v).depth ≤ q := by
  induction q generalizing v with
  | zero => simp [AffineDAG.simTree]
  | succ q ih =>
    unfold AffineDAG.simTree
    dsimp only
    cases dag.kind (dag.skipWeaken v) with
    | leaf _ => simp
    | weaken _ => simp
    | query ℓ b w₀ w₁ =>
      dsimp only
      split_ifs <;> simp only [ParityDecisionTree.depth_node, simTree_map_depth] <;>
        exact Nat.succ_le_succ (max_le (ih _) (ih _))

/-- Key simulation invariants for `dag.simTree q v` on any input `x`:
1. `T.pathAffine x ⊓ A_v ≤ A_{endNode}`;
2. there is a path from `v` to `endNode` of length `steps`;
3. either `steps = q` or `endNode` is a leaf. -/
theorem AffineDAG.simTree_spec {V : Type*} [Fintype V] {ψ : Cslib.Logic.PL.CNF V}
    (dag : AffineDAG ψ) (q : ℕ) (v : dag.Node) (x : V → ZMod 2) :
    let res := (dag.simTree q v).eval x
    ((dag.simTree q v).pathAffine x ⊓ dag.space v ≤ dag.space res.1) ∧
    dag.HasPathOfLength v res.1 res.2 ∧
    (res.2 = q ∨ ∃ c, dag.kind res.1 = .leaf c) := by
  induction q generalizing v with
  | zero =>
    simp only [AffineDAG.simTree, ParityDecisionTree.eval_leaf, ParityDecisionTree.pathAffine_leaf]
    exact ⟨inf_le_right, .refl v, Or.inl trivial⟩
  | succ q ih =>
    unfold AffineDAG.simTree
    dsimp only
    set u := dag.skipWeaken v
    have hvu : dag.space v ≤ dag.space u := dag.skipWeaken_space_le v
    have hpath_vu : dag.HasPathOfLength v u 0 := dag.skipWeaken_hasPath v
    cases hku : dag.kind u with
    | leaf c =>
      simp only [ParityDecisionTree.eval_leaf, ParityDecisionTree.pathAffine_leaf]
      exact ⟨inf_le_right.trans hvu, hpath_vu, Or.inr ⟨c, hku⟩⟩
    | weaken w =>
      exact absurd hku (dag.skipWeaken_not_weaken v w)
    | query ℓ b w₀ w₁ =>
      obtain ⟨hw₀, hw₁, -, -⟩ := dag.query_sound u ℓ b w₀ w₁ hku
      by_cases hb0 : b = 0
      · subst hb0
        simp only [↓reduceIte]
        have h1m0 : (1 : ZMod 2) - 0 = 1 := by decide
        rw [h1m0] at hw₁
        by_cases hx0 : ℓ ⬝ᵥ x = 0
        · obtain ⟨hsp, hpath, hlen⟩ := ih w₀
          simp only [ParityDecisionTree.eval_node, ParityDecisionTree.pathAffine_node, hx0,
            ↓reduceIte, simTree_map_eval, simTree_map_pathAffine]
          refine ⟨?_, ?_, ?_⟩
          · intro z ⟨⟨hzH, hzT⟩, hzv⟩
            apply hsp
            refine ⟨hzT, ?_⟩
            rw [hw₀]; exact ⟨hvu hzv, hzH⟩
          · have hq := AffineDAG.HasPathOfLength.query0 hku hpath
            simpa using hpath_vu.trans hq
          · rcases hlen with hq | ⟨c, hc⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨c, hc⟩
        · obtain ⟨hsp, hpath, hlen⟩ := ih w₁
          simp only [ParityDecisionTree.eval_node, ParityDecisionTree.pathAffine_node, hx0,
            ↓reduceIte, simTree_map_eval, simTree_map_pathAffine]
          refine ⟨?_, ?_, ?_⟩
          · intro z ⟨⟨hzH, hzT⟩, hzv⟩
            apply hsp
            refine ⟨hzT, ?_⟩
            rw [hw₁]; exact ⟨hvu hzv, hzH⟩
          · have hq := AffineDAG.HasPathOfLength.query1 hku hpath
            simpa using hpath_vu.trans hq
          · rcases hlen with hq | ⟨c, hc⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨c, hc⟩
      · have hb1 : b = 1 := (zmod2_eq_zero_or_one b).resolve_left hb0
        subst hb1
        have h1m1 : (1 : ZMod 2) - 1 = 0 := by decide
        rw [h1m1] at hw₁
        simp only [hb0, ↓reduceIte]
        by_cases hx0 : ℓ ⬝ᵥ x = 0
        · obtain ⟨hsp, hpath, hlen⟩ := ih w₁
          simp only [ParityDecisionTree.eval_node, ParityDecisionTree.pathAffine_node, hx0,
            ↓reduceIte, simTree_map_eval, simTree_map_pathAffine]
          refine ⟨?_, ?_, ?_⟩
          · intro z ⟨⟨hzH, hzT⟩, hzv⟩
            apply hsp
            refine ⟨hzT, ?_⟩
            rw [hw₁]; exact ⟨hvu hzv, hzH⟩
          · have hq := AffineDAG.HasPathOfLength.query1 hku hpath
            simpa using hpath_vu.trans hq
          · rcases hlen with hq | ⟨c, hc⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨c, hc⟩
        · obtain ⟨hsp, hpath, hlen⟩ := ih w₀
          simp only [ParityDecisionTree.eval_node, ParityDecisionTree.pathAffine_node, hx0,
            ↓reduceIte, simTree_map_eval, simTree_map_pathAffine]
          refine ⟨?_, ?_, ?_⟩
          · intro z ⟨⟨hzH, hzT⟩, hzv⟩
            apply hsp
            refine ⟨hzT, ?_⟩
            rw [hw₀]; exact ⟨hvu hzv, hzH⟩
          · have hq := AffineDAG.HasPathOfLength.query0 hku hpath
            simpa using hpath_vu.trans hq
          · rcases hlen with hq | ⟨c, hc⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨c, hc⟩

/-- If `2 ≤ |κ|` and an affine subspace `A` fixes all coordinates in block `i`,
then `i ∈ Cl(A)`. -/
theorem mem_closureAffine_of_block_fixed {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] (hκ : 2 ≤ Fintype.card κ)
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} {i : ι}
    (hfix : ∀ j : κ, Pi.single (i, j) (1 : ZMod 2) ∈ affineEquations A) :
    i ∈ closureAffine A := by
  rw [closureAffine_eq_closureSubspace]
  by_contra hi
  let W := affineEquations A
  let C := closureSubspace W
  have hiC : i ∉ C := hi
  -- Vectors supported on `{i}` form a `|κ|`-dim subspace of `W` disjoint from `supportedIn W C`.
  let U_i : Submodule (ZMod 2) (ι × κ → ZMod 2) := blockBasisSpan {i}
  have hUi_le : U_i ≤ supportedIn W (insert i C) := by
    intro w hw
    rw [mem_supportedIn]
    have hsupp := mem_blockBasisSpan_iff.mp hw
    have hw_exp : w = ∑ j : κ, w (i, j) • Pi.single (i, j) (1 : ZMod 2) := by
      ext ⟨i', j'⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi' : i' = i
      · subst hi'
        rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ j') h
      · rw [hsupp i' (by simp [hi']) j']
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (i', j') ≠ (i, j) := fun h ↦ hi' (Prod.mk.inj h).1
        simp [Pi.single_eq_of_ne hne]
    refine ⟨?_, fun i₂ hi₂ j₂ ↦ hsupp i₂ (fun h ↦ hi₂ (by
      rw [Finset.mem_singleton] at h; subst h; exact Finset.mem_insert_self _ _)) j₂⟩
    rw [hw_exp]
    exact Submodule.sum_mem W fun j _ ↦ W.smul_mem (w (i, j)) (hfix j)
  have hinf : supportedIn W C ⊓ U_i = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwC, hwUi⟩
    rw [Submodule.mem_bot]
    ext ⟨i', j'⟩
    by_cases heq : i' = i
    · subst heq; exact (mem_supportedIn.mp hwC).2 i' hiC j'
    · exact (mem_blockBasisSpan_iff.mp hwUi) i' (by simp [heq]) j'
  have hsup : supportedIn W C ⊔ U_i ≤ supportedIn W (insert i C) :=
    sup_le (supportedIn_mono le_rfl (Finset.subset_insert i C)) hUi_le
  have hdimUi : Module.finrank (ZMod 2) U_i = Fintype.card κ := by
    let e : U_i ≃ₗ[ZMod 2] (κ → ZMod 2) :=
      { toFun := fun w j ↦ w.1 (i, j)
        invFun := fun v ↦ ⟨fun p ↦ if p.1 = i then v p.2 else 0, by
          rw [mem_blockBasisSpan_iff]
          intro i' hi' j'
          have hne : i' ≠ i := by simpa using hi'
          simp [hne]⟩
        left_inv := fun w ↦ by
          ext ⟨i', j'⟩
          by_cases h : i' = i
          · subst h; simp
          · simp [h, (mem_blockBasisSpan_iff.mp w.2) i' (by simp [h]) j']
        right_inv := fun v ↦ by ext j; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (LinearEquiv.finrank_eq e).trans (Module.finrank_pi (ZMod 2))
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn W C) U_i
  rw [hinf, finrank_bot, add_zero, hdimUi] at hgr
  have hmono := Submodule.finrank_mono hsup
  have hdef_max := deficiency_closureSubspace W
  have hdef_le := deficiency_le_maxDeficiency W (insert i C)
  have hcard : #(insert i C) = #C + 1 := Finset.card_insert_of_notMem hiC
  simp only [deficiency_eq_sub] at hdef_max hdef_le
  dsimp only [C] at hgr hmono hdef_le hcard
  omega

/-- Any nonempty affine space contained in the falsifying set of a lifted clause `C' ∈ liftCNF g φ`
has closure containing all variables of the underlying base clause `c ∈ φ`, and thus its closure
assignment falsifies `c` (provided `2 ≤ |κ|`). -/
theorem leaf_falsifies_base_clause {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] (hκ : 2 ≤ Fintype.card κ)
    {φ : Cslib.Logic.PL.CNF ι} {g : (κ → Bool) → Bool}
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} {cLifted : Cslib.Logic.PL.Clause (ι × κ)}
    (hcLifted : cLifted ∈ liftCNF g φ)
    (hfals : ∀ x ∈ A, cLifted.eval (boolOfVec x) = false)
    {x : ι × κ → ZMod 2} (hx : x ∈ A) :
    ∃ c ∈ φ, ClauseFalsifiedBy c
      (liftPartial g (closureAffine A) (restrictBlocks (closureAffine A) x)) := by
  rw [mem_liftCNF_iff] at hcLifted
  obtain ⟨c, hcφ, hcLift⟩ := hcLifted
  obtain ⟨a, ha_bad, rfl⟩ := (mem_liftClause_iff g c cLifted).mp hcLift
  refine ⟨c, hcφ, fun l hl ↦ ?_⟩
  let vars : Finset ι := c.toFinset.image Prod.fst
  have hl_var : l.1 ∈ vars := Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
  -- Every `x' ∈ A` satisfies `x' (l.1, j) = boolToZMod2 (a ⟨l.1, hl_var⟩ j)` for all `j: κ`.
  have hfix_val : ∀ x' ∈ A, ∀ j : κ, x' (l.1, j) = boolToZMod2 (a ⟨l.1, hl_var⟩ j) := by
    intro x' hx' j
    have heval := hfals x' hx'
    have hnot : ¬ ∃ lit ∈ ((vars.attach ×ˢ (Finset.univ : Finset κ)).toList.map fun p ↦
        ((p.1.1, p.2), !a p.1 p.2)), boolOfVec x' lit.1 = lit.2 := by
      rw [← Cslib.Logic.PL.Clause.eval_eq_true_iff, heval]
      exact Bool.false_ne_true
    have hmem_lit : ((l.1, j), !a ⟨l.1, hl_var⟩ j) ∈
        ((vars.attach ×ˢ (Finset.univ : Finset κ)).toList.map fun p ↦
          ((p.1.1, p.2), !a p.1 p.2)) :=
      List.mem_map.mpr ⟨(⟨l.1, hl_var⟩, j),
        Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ j⟩),
        rfl⟩
    have hneq : boolOfVec x' (l.1, j) ≠ !a ⟨l.1, hl_var⟩ j := fun h ↦ hnot ⟨_, hmem_lit, h⟩
    have hbool : zmod2ToBool (x' (l.1, j)) = a ⟨l.1, hl_var⟩ j := by
      cases hz : zmod2ToBool (x' (l.1, j)) <;> cases ha' : a ⟨l.1, hl_var⟩ j <;>
        simp_all [boolOfVec_apply]
    have := congrArg boolToZMod2 hbool
    simpa using this
  -- Hence `Pi.single (l.1, j) 1 ∈ affineEquations A` for all `j: κ`, so `l.1 ∈ closureAffine A`.
  have hl_cl : l.1 ∈ closureAffine A := by
    apply mem_closureAffine_of_block_fixed hκ
    intro j
    rw [affineEquations_eq_dotOrth, mem_dotOrth]
    intro v hv
    have hvx : v + x ∈ A := by
      rw [← AffineSubspace.mk'_eq hx]
      exact AffineSubspace.vadd_mem_mk' x hv
    have h1 := hfix_val (v + x) hvx j
    have h2 := hfix_val x hx j
    have hv0 : v (l.1, j) = 0 := by
      have hadd : v (l.1, j) + x (l.1, j) = 0 + x (l.1, j) := by
        rw [← Pi.add_apply, h1, h2, zero_add]
      exact add_right_cancel hadd
    simpa [single_dotProduct] using hv0
  rw [liftPartial_of_mem g _ hl_cl]
  congr 1
  have hblock : (fun j : κ ↦ zmod2ToBool (restrictBlocks (closureAffine A) x ⟨l.1, hl_cl⟩ j)) =
      a ⟨l.1, hl_var⟩ := by
    ext j
    simp only [restrictBlocks_apply, hfix_val x hx j, zmod2ToBool_boolToZMod2]
  rw [hblock]
  exact ha_bad l hl

/-- Parseval lower bound: if `‖\hat{g}‖_∞ ≤ γ < 1 / 2`, then `2 ≤ Fintype.card κ`. -/
theorem two_le_card_of_fourier_lt_half {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ}
    (hg : HasFourierNormLe g γ) (hγ : γ < 1 / 2) :
    2 ≤ Fintype.card κ := by
  by_contra hlt
  have hle1 : Fintype.card κ ≤ 1 := by omega
  have hsum := Cslib.BitString.sum_fourierCoeff_sq_signVal g
  have hbound : ∑ S : Finset κ,
      Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (g x)) S ^ 2 ≤
      (2 : ℝ) ^ Fintype.card κ * γ ^ 2 := by
    calc ∑ S : Finset κ,
          Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (g x)) S ^ 2
        ≤ ∑ _S : Finset κ, γ ^ 2 := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg.abs_fourierCoeff_le S) 2
      _ = (2 : ℝ) ^ Fintype.card κ * γ ^ 2 := by
          simp [Finset.sum_const, Fintype.card_finset]
  have hpow : (2 : ℝ) ^ Fintype.card κ ≤ 2 := by
    have : (2 : ℝ) ^ Fintype.card κ ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hle1
    simpa using this
  have hγ_nn : 0 ≤ γ := le_trans (abs_nonneg _) (hg.abs_fourierCoeff_le ∅)
  have hγ2 : γ ^ 2 < 1 / 4 := by nlinarith
  nlinarith

/-- Any affine DAG refutation of `liftCNF g φ` has at least `3` vertices when `φ` admits a
nonempty downward-closed non-falsifying set `P` and `g` is surjective. -/
theorem three_le_size_of_noFalsification {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {φ : Cslib.Logic.PL.CNF ι} {g : (κ → Bool) → Bool}
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    {P : Set (Cslib.BitString.PartialAssignment ι)}
    (hne : P.Nonempty) (hnf : NoFalsification φ P) (hdown : DownwardClosed P)
    (dag : AffineDAG (liftCNF g φ)) :
    3 ≤ dag.size := by
  have hempty : Cslib.BitString.PartialAssignment.empty ∈ P :=
    empty_mem_of_downwardClosed hne hdown
  -- No leaf has `space v = ⊤` (every lifted clause has a satisfying input).
  have hnot_top_leaf : ∀ v c, dag.kind v = .leaf c → dag.space v ≠ ⊤ := by
    intro v c hkv htop
    obtain ⟨hc_mem, hfals⟩ := dag.leaf_sound v c hkv
    rw [mem_liftCNF_iff] at hc_mem
    obtain ⟨c₀, hc₀φ, hcLift⟩ := hc_mem
    have hnot_empty : ¬ ClauseFalsifiedBy c₀ Cslib.BitString.PartialAssignment.empty :=
      hnf _ hempty c₀ hc₀φ
    -- `c₀` must be nonempty, so it contains some literal `(i₀, b₀)`.
    have hc₀_ne : c₀ ≠ [] := fun h ↦ hnot_empty (by simp [ClauseFalsifiedBy, h])
    obtain ⟨⟨i₀, b₀⟩, hlit⟩ := List.exists_mem_of_ne_nil c₀ hc₀_ne
    -- Pick `x` with `g(x(i₀)) = b₀`; then `c₀.eval (G(x)) = true`, so `c.eval (boolOfVec x)`.
    obtain ⟨v₀, hv₀⟩ := hsurj b₀
    let x : ι × κ → ZMod 2 := fun p ↦ boolToZMod2 (v₀ p.2)
    have hsatisf : c.eval (boolOfVec x) = true := by
      have h1 : (liftClause g c₀).eval (boolOfVec x) = true := by
        rw [eval_liftClause_eq_true_iff, Cslib.Logic.PL.Clause.eval_eq_true_iff]
        refine ⟨(i₀, b₀), hlit, ?_⟩
        simpa [boolOfVec_apply, x] using hv₀
      exact (Cslib.Logic.PL.CNF.eval_eq_true_iff _ _).mp h1 c hcLift
    have hf := hfals x (by rw [htop]; trivial)
    rw [hsatisf] at hf
    exact Bool.noConfusion hf
  -- Follow weakening from `root` to `u = dag.skipWeaken dag.root`, which still has `space u = ⊤`.
  let u := dag.skipWeaken dag.root
  have hu_top : dag.space u = ⊤ := top_le_iff.mp (dag.root_space ▸ dag.skipWeaken_space_le dag.root)
  cases hku : dag.kind u with
  | leaf c => exact absurd hu_top (hnot_top_leaf u c hku)
  | weaken w => exact absurd hku (dag.skipWeaken_not_weaken dag.root w)
  | query ℓ b w₀ w₁ =>
    obtain ⟨hw₀, hw₁, hrk₀, hrk₁⟩ := dag.query_sound u ℓ b w₀ w₁ hku
    have hu_ne_w₀ : u ≠ w₀ := fun h ↦ by rw [h] at hrk₀; omega
    have hu_ne_w₁ : u ≠ w₁ := fun h ↦ by rw [h] at hrk₁; omega
    by_cases hw01 : w₀ = w₁
    · exfalso
      -- If `w₀ = w₁`, then `space w₀ = ⊤ ⊓ H(ℓ, b) = ⊤ ⊓ H(ℓ, 1 - b)`, impossible!
      have heq : affineHyperplane ℓ b = affineHyperplane ℓ (1 - b) := by
        have h1 : dag.space w₀ = affineHyperplane ℓ b := by rw [hw₀, hu_top, top_inf_eq]
        have h2 : dag.space w₁ = affineHyperplane ℓ (1 - b) := by rw [hw₁, hu_top, top_inf_eq]
        rw [← h1, hw01, h2]
      have h0 : (0 : ι × κ → ZMod 2) ∈ affineHyperplane ℓ b ↔
          (0 : ι × κ → ZMod 2) ∈ affineHyperplane ℓ (1 - b) := by rw [heq]
      simp only [mem_affineHyperplane, dotProduct_zero] at h0
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp at h0
    · have h3 : 3 ≤ ({u, w₀, w₁} : Finset dag.Node).card := by
        rw [Finset.card_insert_of_notMem (by simp [hu_ne_w₀, hu_ne_w₁]),
          Finset.card_insert_of_notMem (by simp [hw01]), Finset.card_singleton]
      rw [AffineDAG.size_eq_card]
      exact h3.trans (Finset.card_le_univ _)

end DAGSimulation

/-! ### 3. `Lemma get_next_node` and `Theorem random_walk_with_restart_official` -/

section RandomWalkMain

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [DecidableEq κ]

/-- Pure log arithmetic helper: if `4 ≤ s`, `0 < 1 - δ`, `δ ≤ 1 / 1000`, and
`1 / (3 * s) ≤ (((1 + δ) / (1 - δ))² / 2) ^ k`, then `(k: ℝ) ≤ 2 * Real.logb 2 s`. -/
private theorem nat_le_two_mul_logb_two_of_pow_ge {s k : ℕ} {δ : ℝ}
    (hs : 4 ≤ s) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hpow : (1 / (3 * (s : ℝ))) ≤ (((1 + δ) / (1 - δ)) ^ 2 / 2) ^ k) :
    (k : ℝ) ≤ 2 * Real.logb 2 (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1mδ : 0 < 1 - δ := by linarith
  have hfrac : (1 + δ) / (1 - δ) ≤ 1001 / 999 := by
    rw [div_le_div_iff₀ h1mδ (by norm_num)]; linarith
  have hβ_le : ((1 + δ) / (1 - δ)) ^ 2 / 2 ≤ 51 / 100 := by
    have hnn : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) h1mδ.le
    have hsq := pow_le_pow_left₀ hnn hfrac 2
    linarith
  have hpow' : (1 / (3 * (s : ℝ))) ≤ (51 / 100 : ℝ) ^ k :=
    hpow.trans (pow_le_pow_left₀ (by positivity) hβ_le k)
  -- Equivalently `(100 / 51)^k ≤ 3 * s`.
  have hinv : (100 / 51 : ℝ) ^ k ≤ 3 * (s : ℝ) := by
    have h1 : (51 / 100 : ℝ) ^ k = ((100 / 51 : ℝ) ^ k)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [h1, one_div] at hpow'
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp hpow'
  -- Since `s ≥ 4`, `log s ≥ 2 log 2` and `(100/51)^4 / 4 > 3`, so `k log(100/51) ≤ log(3 s)`
  -- implies `k ≤ 2 log₂ s`.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ratio : 0 < Real.log (100 / 51 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ineq : Real.log 3 ≤ 4 * Real.log (100 / 51 : ℝ) - 2 * Real.log 2 := by
    have hnum : (3 : ℝ) * 2 ^ 2 ≤ (100 / 51 : ℝ) ^ 4 := by norm_num
    have hlog := Real.log_le_log (by positivity) hnum
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogs : 2 * Real.log 2 ≤ Real.log (s : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (s : ℝ) := by
      have : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have h := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlog_main : (k : ℝ) * Real.log (100 / 51 : ℝ) ≤ Real.log 3 + Real.log (s : ℝ) := by
    have h := Real.log_le_log (by positivity) hinv
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hs_pos)] at h
    exact h
  have hcoef_pos : 0 < 2 * Real.log (100 / 51 : ℝ) - Real.log 2 := by
    have h1 : (2 : ℝ) ≤ (100 / 51 : ℝ) ^ 2 := by norm_num
    have h2 := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    have h3 : (2 : ℝ) < (100 / 51 : ℝ) ^ 2 := by norm_num
    have h4 := Real.log_lt_log (by norm_num) h3
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  have hkey : Real.log 3 * Real.log 2 ≤
      (2 * Real.log (100 / 51 : ℝ) - Real.log 2) * Real.log (s : ℝ) := by
    calc Real.log 3 * Real.log 2
        ≤ (4 * Real.log (100 / 51 : ℝ) - 2 * Real.log 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hlog_ineq hlog2.le
      _ = (2 * Real.log (100 / 51 : ℝ) - Real.log 2) * (2 * Real.log 2) := by ring
      _ ≤ (2 * Real.log (100 / 51 : ℝ) - Real.log 2) * Real.log (s : ℝ) :=
          mul_le_mul_of_nonneg_left hlogs hcoef_pos.le
  rw [Real.logb]
  have hmul : (k : ℝ) * Real.log (100 / 51 : ℝ) * Real.log 2 ≤
      2 * Real.log (s : ℝ) * Real.log (100 / 51 : ℝ) := by
    calc (k : ℝ) * Real.log (100 / 51 : ℝ) * Real.log 2
        ≤ (Real.log 3 + Real.log (s : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hlog_main hlog2.le
      _ = Real.log 3 * Real.log 2 + Real.log (s : ℝ) * Real.log 2 := by ring
      _ ≤ (2 * Real.log (100 / 51 : ℝ) - Real.log 2) * Real.log (s : ℝ) +
            Real.log (s : ℝ) * Real.log 2 := by linarith
      _ = 2 * Real.log (s : ℝ) * Real.log (100 / 51 : ℝ) := by ring
  rw [mul_div_assoc', le_div_iff₀ hlog2]
  exact le_of_mul_le_mul_right (by linarith) hlog_ratio

/-- Single-phase random-walk bottleneck:
if `P` is a `(p, q)`-PDT-hard set for `φ`, `dag` is an affine DAG refutation of `φ ∘ g` of size
`s`, `v` is a node with `|\hat{Cl}(A_v)| ≤ p`, and `y` is an extendable closure assignment for
`A_v` with `G(y) ∈ P`, then (provided `4 n γ ≤ 1 / 1000` and `0 < n`) there exists a node `w` in
`dag` such that:
1. there is a path from `v` to `w` of length `q`;
2. there exists an extendable closure assignment `y'` for `A_w` with `G(y') ∈ P`;
3. `|\hat{Cl}(A_w)| ≤ |\hat{Cl}(A_v)| + 2 * log₂(s)`. -/
theorem get_next_node {φ : Cslib.Logic.PL.CNF ι} {g : (κ → Bool) → Bool} {γ : ℝ}
    (hγ : 0 ≤ γ) (hg : HasFourierNormLe g γ)
    (hn : 0 < Fintype.card ι) (hsmall : 4 * (Fintype.card ι : ℝ) * γ ≤ 1 / 1000)
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    {p q : ℕ} {P : Set (Cslib.BitString.PartialAssignment ι)}
    (hP : IsPDTHardSet φ g hsurj p q P)
    (dag : AffineDAG (liftCNF g φ)) (v : dag.Node)
    (hv_clh : #(amortizedClosureAffine (dag.space v)) ≤ p)
    (y : closureAffine (dag.space v) → κ → ZMod 2)
    (hext : IsExtendable (dag.space v) (closureAffine (dag.space v)) y)
    (hyP : liftPartial g (closureAffine (dag.space v)) y ∈ P) :
    ∃ w : dag.Node,
      dag.HasPathOfLength v w q ∧
      (∃ y' : closureAffine (dag.space w) → κ → ZMod 2,
        IsExtendable (dag.space w) (closureAffine (dag.space w)) y' ∧
        liftPartial g (closureAffine (dag.space w)) y' ∈ P) ∧
      (#(amortizedClosureAffine (dag.space w)) : ℝ) ≤
        (#(amortizedClosureAffine (dag.space v)) : ℝ) + 2 * Real.logb 2 (dag.size : ℝ) := by
  classical
  obtain ⟨hPne, hnf, hdown, hhard⟩ := hP
  have hγ_lt : γ < 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    nlinarith
  have hκ2 : 2 ≤ Fintype.card κ := two_le_card_of_fourier_lt_half hg hγ_lt
  obtain ⟨μ, hμ_supp, hμ_hard⟩ := hhard (dag.space v) hv_clh y hext hyP
  -- Simulate `dag` from `v` for `q` query steps via `T:= dag.simTree q v`.
  let T := dag.simTree q v
  let Tunit : ParityDecisionTree (ι × κ) Unit := T.map (fun _ ↦ ())
  have hTdepth : Tunit.depth ≤ q := by
    rw [simTree_map_depth]; exact dag.simTree_depth_le q v
  have hTpath : ∀ x, Tunit.pathAffine x = T.pathAffine x := fun x ↦ simTree_map_pathAffine _ T x
  let ν : PMF (ι × κ → ZMod 2) := liftedDist g hsurj μ
  let E : (ι × κ → ZMod 2) → Prop := fun x ↦
    x ∈ dag.space v ∧ x ∈ blockCylinder (closureAffine (dag.space v)) y
  let GOOD : (ι × κ → ZMod 2) → Prop := fun x ↦
    let A' := T.pathAffine x ⊓ dag.space v ⊓ blockCylinder (closureAffine (dag.space v)) y
    liftPartial g (closureAffine A') (restrictBlocks (closureAffine A') x) ∈ P
  have hprob : (1 / 3 : ℝ) ≤ condProb ν E GOOD := by
    have h := hμ_hard Tunit hTdepth
    have heq : (fun x ↦
        let A' := Tunit.pathAffine x ⊓ dag.space v ⊓
          blockCylinder (closureAffine (dag.space v)) y
        liftPartial g (closureAffine A') (restrictBlocks (closureAffine A') x) ∈ P) = GOOD := by
      ext x
      dsimp only [GOOD]
      rw [hTpath x]
    simpa only [ν, E, heq] using h
  -- Note `Pr_ν[E] > 0` because `hprob: 1/3 ≤ condProb ν E GOOD`.
  have hE_mass_pos : 0 < ∑ x ∈ Finset.univ.filter E, (ν x).toReal := by
    by_contra hle
    have h0 : ∑ x ∈ Finset.univ.filter E, (ν x).toReal = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [condProb_eq_div] at hprob
    change (1 / 3 : ℝ) ≤ (∑ x ∈ Finset.univ.filter fun x ↦ E x ∧ GOOD x, (ν x).toReal) /
      (∑ x ∈ Finset.univ.filter E, (ν x).toReal) at hprob
    rw [h0, div_zero] at hprob
    linarith
  -- Partition `E ∧ GOOD` by `endNode x:= (T.eval x).1`.
  let endNode : (ι × κ → ZMod 2) → dag.Node := fun x ↦ (T.eval x).1
  let goodNodes : Finset dag.Node := Finset.univ.filter fun w ↦
    ∃ x : ι × κ → ZMod 2, E x ∧ GOOD x ∧ endNode x = w
  -- Every `w ∈ goodNodes` has a length-`q` path from `v` and an extendable assignment in `P`.
  have hgood_props : ∀ w ∈ goodNodes,
      dag.HasPathOfLength v w q ∧
      (∃ y' : closureAffine (dag.space w) → κ → ZMod 2,
        IsExtendable (dag.space w) (closureAffine (dag.space w)) y' ∧
        liftPartial g (closureAffine (dag.space w)) y' ∈ P) := by
    intro w hw
    obtain ⟨x, hxE, hxG, hxw⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨hsp, hpath, hlen⟩ := dag.simTree_spec q v x
    change T.pathAffine x ⊓ dag.space v ≤ dag.space (endNode x) at hsp
    change dag.HasPathOfLength v (endNode x) (T.eval x).2 at hpath
    change (T.eval x).2 = q ∨ ∃ c, dag.kind (endNode x) = .leaf c at hlen
    rw [hxw] at hsp hpath hlen
    let A' := T.pathAffine x ⊓ dag.space v ⊓ blockCylinder (closureAffine (dag.space v)) y
    have hA'_le : A' ≤ dag.space w := inf_le_left.trans hsp
    have hxA' : x ∈ A' := ⟨⟨T.mem_pathAffine x, hxE.1⟩, hxE.2⟩
    have hxAw : x ∈ dag.space w := hA'_le hxA'
    have hcl_sub : closureAffine (dag.space w) ⊆ closureAffine A' := closureAffine_mono hA'_le
    have hy'P : liftPartial g (closureAffine (dag.space w))
        (restrictBlocks (closureAffine (dag.space w)) x) ∈ P :=
      hdown _ hxG _ (liftPartial_extends_of_subset g hcl_sub x)
    have hsteps_eq : (T.eval x).2 = q := by
      rcases hlen with hq | ⟨c, hc⟩
      · exact hq
      · exfalso
        obtain ⟨hc_mem, hfals⟩ := dag.leaf_sound w c hc
        obtain ⟨c₀, hc₀φ, hc₀fals⟩ := leaf_falsifies_base_clause hκ2 hc_mem hfals hxAw
        exact hnf _ hy'P c₀ hc₀φ hc₀fals
    rw [hsteps_eq] at hpath
    refine ⟨hpath, restrictBlocks (closureAffine (dag.space w)) x, ?_, hy'P⟩
    exact isExtendable_iff_restrictAffine_nonempty.mpr
      ⟨restrictOutside (closureAffine (dag.space w)) x, by
        rw [SetLike.mem_coe, mem_restrictAffine,
          combineBlocks_restrictOutside (mem_blockCylinder_iff_restrictBlocks.mpr rfl)]
        exact hxAw⟩
  -- Pigeonhole over `goodNodes`: some `w ∈ goodNodes` captures mass `≥ (1 / (3 * s)) * Pr_ν[E]`.
  have hsum_good : (1 / 3 : ℝ) * (∑ x ∈ Finset.univ.filter E, (ν x).toReal) ≤
      ∑ w ∈ goodNodes, ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w),
        (ν x).toReal := by
    have h1 : (1 / 3 : ℝ) * (∑ x ∈ Finset.univ.filter E, (ν x).toReal) ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x), (ν x).toReal := by
      rw [condProb_eq_div] at hprob
      exact (le_div_iff₀ hE_mass_pos).mp hprob
    refine h1.trans_eq ?_
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodNodes]
      exact ⟨fun ⟨hE, hG⟩ ↦ ⟨endNode x, ⟨x, hE, hG, rfl⟩, hE, hG, rfl⟩,
        fun ⟨_, _, hE, hG, _⟩ ↦ ⟨hE, hG⟩⟩
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
  have hgood_ne : goodNodes.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_good
    linarith
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image goodNodes
    (fun w ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w), (ν x).toReal)
    hgood_ne
  have hs_ge3 : 3 ≤ dag.size := three_le_size_of_noFalsification hsurj hPne hnf hdown dag
  have hs_pos : (0 : ℝ) < (dag.size : ℝ) := by exact_mod_cast (show 0 < dag.size by omega)
  have hcard_le : (#goodNodes : ℝ) ≤ (dag.size : ℝ) := by
    rw [AffineDAG.size_eq_card]
    exact_mod_cast (Finset.card_le_univ goodNodes)
  have hw_mass : (1 / (3 * (dag.size : ℝ))) * (∑ x ∈ Finset.univ.filter E, (ν x).toReal) ≤
      ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w), (ν x).toReal := by
    have hsum_le : ∑ u ∈ goodNodes,
        ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = u), (ν x).toReal ≤
        (#goodNodes : ℝ) *
          ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w), (ν x).toReal := by
      calc _ ≤ ∑ _u ∈ goodNodes,
            ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w), (ν x).toReal :=
          Finset.sum_le_sum fun u hu ↦ hw_max u hu
        _ = (#goodNodes : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hw_nn :
        0 ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w), (ν x).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hbound : (1 / 3 : ℝ) * (∑ x ∈ Finset.univ.filter E, (ν x).toReal) ≤
        (dag.size : ℝ) * ∑ x ∈ Finset.univ.filter (fun x ↦ E x ∧ GOOD x ∧ endNode x = w),
          (ν x).toReal :=
      hsum_good.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le hw_nn))
    have : 1 / (3 * (dag.size : ℝ)) * (∑ x ∈ Finset.univ.filter E, (ν x).toReal) =
        ((1 / 3 : ℝ) * (∑ x ∈ Finset.univ.filter E, (ν x).toReal)) / (dag.size : ℝ) := by ring
    rw [this, div_le_iff₀ hs_pos]
    linarith
  -- Every `x` with `E x ∧ endNode x = w` lies in `B:= dag.space v ⊓ dag.space w`.
  let B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2) := dag.space v ⊓ dag.space w
  have hcond_ge : 1 / (3 * (dag.size : ℝ)) ≤ condProb ν E (· ∈ B) := by
    rw [condProb_eq_div]
    rw [le_div_iff₀ hE_mass_pos]
    refine hw_mass.trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ENNReal.toReal_nonneg))
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxE, _, hxw⟩ := hx.2
    have hsp := (dag.simTree_spec q v x).1
    change T.pathAffine x ⊓ dag.space v ≤ dag.space (endNode x) at hsp
    rw [hxw] at hsp
    exact ⟨Finset.mem_univ x, hxE, hxE.1, hsp ⟨T.mem_pathAffine x, hxE.1⟩⟩
  -- Apply `conditional_fooling_liftedDist` to `B ≤ dag.space v`!
  have hBA : B ≤ dag.space v := inf_le_left
  have hclh_mono : #(amortizedClosureAffine (dag.space v)) ≤ #(amortizedClosureAffine B) :=
    Finset.card_le_card (amortizedClosureAffine_mono hBA)
  let k : ℕ := #(amortizedClosureAffine B) - #(amortizedClosureAffine (dag.space v))
  have hClh_eq : #(amortizedClosureAffine B) = #(amortizedClosureAffine (dag.space v)) + k := by
    omega
  have hsmall_lt1 : 4 * (Fintype.card ι : ℝ) * γ < 1 := by linarith
  have hfool := conditional_fooling_liftedDist hγ hg hsmall_lt1 hsurj hBA hClh_eq (y := y) μ
  have hpow_ge : 1 / (3 * (dag.size : ℝ)) ≤
      (((1 + 4 * (Fintype.card ι : ℝ) * γ) / (1 - 4 * (Fintype.card ι : ℝ) * γ)) ^ 2 / 2) ^ k :=
    hcond_ge.trans hfool
  -- Bound `k ≤ 2 * log₂(s)` for both `s ≥ 4` and `s = 3`!
  have hk_bound : (k : ℝ) ≤ 2 * Real.logb 2 (dag.size : ℝ) := by
    by_cases hs4 : 4 ≤ dag.size
    · exact nat_le_two_mul_logb_two_of_pow_ge hs4 (by positivity) hsmall hpow_ge
    · -- `dag.size = 3`: directly `(1 / 9) ≤ (51 / 100)^k` forces `k ≤ 3`, while `2 * log₂ 3 > 3`!
      have hs3 : dag.size = 3 := by omega
      rw [hs3] at hpow_ge ⊢
      have hβ_le : ((1 + 4 * (Fintype.card ι : ℝ) * γ) /
          (1 - 4 * (Fintype.card ι : ℝ) * γ)) ^ 2 / 2 ≤ 51 / 100 := by
        set δ := 4 * (Fintype.card ι : ℝ) * γ
        have h1m : 0 < 1 - δ := by linarith
        have hfrac : (1 + δ) / (1 - δ) ≤ 1001 / 999 := by
          rw [div_le_div_iff₀ h1m (by norm_num)]; linarith
        have hsq := pow_le_pow_left₀ (div_nonneg (by positivity) h1m.le) hfrac 2
        linarith
      have hpow' : (1 / 9 : ℝ) ≤ (51 / 100 : ℝ) ^ k := by
        have := hpow_ge.trans (pow_le_pow_left₀ (by positivity) hβ_le k)
        norm_num at this ⊢; exact this
      have hk3 : k ≤ 3 := by
        by_contra h4
        have hk4 : 4 ≤ k := by omega
        have hle : (51 / 100 : ℝ) ^ k ≤ (51 / 100 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk4
        have hlt : (51 / 100 : ℝ) ^ 4 < 1 / 9 := by norm_num
        linarith
      have hlog3 : (3 : ℝ) ≤ 2 * Real.logb 2 3 := by
        rw [Real.logb, mul_div_assoc', le_div_iff₀ (Real.log_pos (by norm_num))]
        have hnum : (2 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 2 := by norm_num
        have hlog := Real.log_le_log (by positivity) hnum
        rw [Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog; linarith
      have hk3' : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      push_cast
      linarith
  have hclh_w_le : #(amortizedClosureAffine (dag.space w)) ≤ #(amortizedClosureAffine B) :=
    Finset.card_le_card (amortizedClosureAffine_mono inf_le_right)
  obtain ⟨hpath_w, hy'_w⟩ := hgood_props w hw_mem
  refine ⟨w, hpath_w, hy'_w, ?_⟩
  have hcast1 : (#(amortizedClosureAffine (dag.space w)) : ℝ) ≤
      (#(amortizedClosureAffine (dag.space v)) : ℝ) + (k : ℝ) := by
    have : #(amortizedClosureAffine (dag.space w)) ≤
        #(amortizedClosureAffine (dag.space v)) + k := by omega
    exact_mod_cast this
  linarith

/-- Random-walk-with-restarts depth lower bound for affine DAGs:
if `φ` has a `(p, q)`-PDT-hard set of partial assignments with respect to a gadget `g` satisfying
`‖\hat{g}‖_∞ ≤ γ` and `4 n γ ≤ 1 / 1000`, then every affine DAG refutation `dag` of `φ ∘ g` of size
`s` has depth at least `p * q / (2 * log₂ s)`. -/
theorem random_walk_with_restart_official {φ : Cslib.Logic.PL.CNF ι} {g : (κ → Bool) → Bool}
    {γ : ℝ} (hγ : 0 ≤ γ) (hg : HasFourierNormLe g γ)
    (hn : 0 < Fintype.card ι) (hsmall : 4 * (Fintype.card ι : ℝ) * γ ≤ 1 / 1000)
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    {p q : ℕ} (hhard : IsPDTHard φ g hsurj p q)
    (dag : AffineDAG (liftCNF g φ)) :
    ((p : ℝ) * (q : ℝ)) / (2 * Real.logb 2 (dag.size : ℝ)) ≤ (dag.depth : ℝ) := by
  obtain ⟨P, hP⟩ := hhard
  have hs3 : 3 ≤ dag.size := three_le_size_of_noFalsification hsurj hP.1 hP.2.1 hP.2.2.1 dag
  have hlog_pos : 0 < Real.logb 2 (dag.size : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < dag.size by omega))
  let L : ℝ := 2 * Real.logb 2 (dag.size : ℝ)
  have hL_pos : 0 < L := by positivity
  -- Inductively build nodes `v_j` with a length-`j * q` path from `dag.root` for all `j ≤ J + 1`.
  let J : ℕ := Nat.floor ((p : ℝ) / L)
  have hstep_ind : ∀ j : ℕ, j ≤ J + 1 →
      ∃ v : dag.Node,
        dag.HasPathOfLength dag.root v (j * q) ∧
        (#(amortizedClosureAffine (dag.space v)) : ℝ) ≤ (j : ℝ) * L ∧
        ∃ y : closureAffine (dag.space v) → κ → ZMod 2,
          IsExtendable (dag.space v) (closureAffine (dag.space v)) y ∧
          liftPartial g (closureAffine (dag.space v)) y ∈ P := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨dag.root, ?_, ?_, ?_⟩
      · simpa using AffineDAG.HasPathOfLength.refl (dag := dag) dag.root
      · simp [dag.root_space]
      · have hcl0 : closureAffine (dag.space dag.root) = ∅ := by
          rw [dag.root_space, closureAffine_top]
        let y0 : closureAffine (dag.space dag.root) → κ → ZMod 2 := fun i _ ↦
          False.elim (Finset.notMem_empty i.1 (hcl0 ▸ i.2))
        refine ⟨y0, ?_, ?_⟩
        · exact isExtendable_iff_restrictAffine_nonempty.mpr
            ⟨0, by
              rw [SetLike.mem_coe, mem_restrictAffine]
              exact Eq.mpr
                (congrArg (combineBlocks (closureAffine (dag.space dag.root)) y0 0 ∈ ·)
                  dag.root_space)
                trivial⟩
        · have hpar_empty : liftPartial g (closureAffine (dag.space dag.root)) y0 =
              Cslib.BitString.PartialAssignment.empty := by
            ext i
            rw [liftPartial_of_notMem _ _ (by rw [dag.root_space, closureAffine_top]; simp)]
            rfl
          rw [hpar_empty]
          exact empty_mem_of_downwardClosed hP.1 hP.2.2.1
    | succ j ih =>
      intro hj
      obtain ⟨v, hv_path, hv_clh, y, hext, hyP⟩ := ih (by omega)
      have hj_le_J : j ≤ J := by omega
      have hclh_le_p : #(amortizedClosureAffine (dag.space v)) ≤ p := by
        have h1 : (j : ℝ) ≤ (p : ℝ) / L :=
          (Nat.cast_le.mpr hj_le_J).trans (Nat.floor_le (by positivity))
        have h2 : (j : ℝ) * L ≤ (p : ℝ) := (le_div_iff₀ hL_pos).mp h1
        have h3 : (#(amortizedClosureAffine (dag.space v)) : ℝ) ≤ (p : ℝ) := hv_clh.trans h2
        exact_mod_cast h3
      obtain ⟨w, hpath_vw, hy'w, hw_clh⟩ :=
        get_next_node hγ hg hn hsmall hsurj hP dag v hclh_le_p y hext hyP
      refine ⟨w, ?_, ?_, hy'w⟩
      · have hcat := hv_path.trans hpath_vw
        simpa [Nat.succ_mul] using hcat
      · have hcast : ((j + 1 : ℕ) : ℝ) * L = (j : ℝ) * L + L := by push_cast; ring
        rw [hcast]
        linarith
  obtain ⟨v, hv_path, -, -⟩ := hstep_ind (J + 1) le_rfl
  have hdepth_ge : (J + 1) * q ≤ dag.depth :=
    (dag.le_nodeDepth_of_hasPath hv_path).trans (dag.nodeDepth_le_depth v)
  have hJ1 : (p : ℝ) / L < ((J + 1 : ℕ) : ℝ) := by
    simpa [J] using Nat.lt_floor_add_one ((p : ℝ) / L)
  have hmul : ((p : ℝ) * (q : ℝ)) / L ≤ (((J + 1) * q : ℕ) : ℝ) := by
    rw [mul_div_right_comm, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hJ1.le (Nat.cast_nonneg q)
  exact hmul.trans (Nat.cast_le.mpr hdepth_ge)

/-- `Res(⊕)` refutation form of `Theorem random_walk_with_restart_official`: any `Res(⊕)` refutation
-- of `φ ∘ g` of size
`s` has depth at least `p * q / (2 * log₂ s)`. -/
theorem random_walk_with_restart_resLin {φ : Cslib.Logic.PL.CNF ι} {g : (κ → Bool) → Bool}
    {γ : ℝ} (hγ : 0 ≤ γ) (hg : HasFourierNormLe g γ)
    (hn : 0 < Fintype.card ι) (hsmall : 4 * (Fintype.card ι : ℝ) * γ ≤ 1 / 1000)
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    {p q : ℕ} (hhard : IsPDTHard φ g hsurj p q)
    (dag : ResLinRefutation (liftCNF g φ)) :
    ((p : ℝ) * (q : ℝ)) / (2 * Real.logb 2 (dag.size : ℝ)) ≤ (dag.depth : ℝ) := by
  rw [ResLinRefutation.size_eq, ResLinRefutation.depth_eq]
  exact random_walk_with_restart_official hγ hg hn hsmall hsurj hhard dag.toAffineDAG

end RandomWalkMain

end CslibFrontier.Logics.Propositional.ResLin
