/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.ProofComplexity.MonotoneRealCircuit
public import CslibFrontier.Computability.ProofComplexity.RealCommunication
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Boolean.Spira
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Lifting.Simulation
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Feasible Interpolation, Monotone Spira Balancing, and Lifting

This module establishes core bridges between propositional proof complexity and monotone circuit
complexity under standard Lean axioms:

* Exact depth and size correspondence between tree-like resolution refutations and decision trees.
* Karchmer-Wigderson and monotone Karchmer-Wigderson equivalences for partial Boolean functions.
* Monotone Spira balancing: every monotone formula with `L` leaves has an equivalent monotone
  formula of depth at most `4 * ceil(log2 L)`.
* Unsatisfiability certificates and feasible interpolation for tree-like resolution, DAG-like
  resolution, and syntactic or semantic cutting planes.
* Index-lifted CNF formulas and query-to-communication lifting lower bounds for monotone formula
  size and real communication protocols.

## Main definitions

* `CslibFrontier.ProofComplexity.derivationDepth`, `minDecisionTreeDepth`, `minResolutionWidth`:
  quantitative complexity measures on resolution derivations and decision trees.
* `CslibFrontier.ProofComplexity.unsatCert`: partial monotone unsatisfiability certificate function
  for a variable bipartition of an unsatisfiable CNF formula.
* `CslibFrontier.ProofComplexity.LiftVar`, `CslibFrontier.ProofComplexity.liftCNF`: index-lifted
  CNF formulas.

## Main results

* `CslibFrontier.ProofComplexity.treeRes_iff_decisionTree`: depth and size equivalence between
  tree-like resolution refutations and decision trees.
* `CslibFrontier.ProofComplexity.kw_partial_iff`, `CslibFrontier.ProofComplexity.mkw_partial_iff`:
  Karchmer-Wigderson and monotone Karchmer-Wigderson theorems for partial Boolean functions.
* `CslibFrontier.ProofComplexity.exists_monotoneFormula_depthWith_le_four_mul_clog`: monotone Spira
  balancing.
* `CslibFrontier.ProofComplexity.feasibleInterpolation_formula_depth`,
  `feasibleInterpolation_resolution_circuit`, `feasibleInterpolation_cuttingPlanes_realCircuit`,
  `feasibleInterpolation_semanticCP_realCircuit`: feasible interpolation theorems.
* `CslibFrontier.ProofComplexity.det_lifting_monotoneFormula_size`,
  `realProtocol_lifting_searchRel`: deterministic and real lifting lower bounds.
-/

public section

namespace CslibFrontier.ProofComplexity

open Cslib Cslib.Circuits Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL

/-! ### 1. Tree-like resolution depth and size versus decision trees -/

/-- Structural depth (longest root-to-leaf path) of a tree-like resolution derivation. -/
@[expose] def derivationDepth {V : Type*} [DecidableEq V] {φ : CNF V} :
    {c : Clause V} → φ.Derivation c → ℕ
  | _, .mem _ => 0
  | _, .resolvent _ d₁ d₂ _ _ => max (derivationDepth d₁) (derivationDepth d₂) + 1

/-- Depth of an axiom-clause derivation is `0`. -/
@[simp] theorem derivationDepth_mem {V : Type*} [DecidableEq V] {φ : CNF V} {c : Clause V}
    (hc : c ∈ φ) : derivationDepth (.mem hc) = 0 := rfl

/-- Depth of a resolvent derivation is `1 + max` of its premise depths. -/
@[simp] theorem derivationDepth_resolvent {V : Type*} [DecidableEq V] {φ : CNF V}
    {c₁ c₂ : Clause V} (v : V) (d₁ : φ.Derivation c₁) (d₂ : φ.Derivation c₂)
    (h₁ : (v, true) ∈ c₁) (h₂ : (v, false) ∈ c₂) :
    derivationDepth (.resolvent v d₁ d₂ h₁ h₂) =
      max (derivationDepth d₁) (derivationDepth d₂) + 1 := rfl

/-- The decision tree of a tree-like derivation has the same depth as the derivation. -/
theorem depth_toDecisionTree_eq {V : Type*} [DecidableEq V] {φ : CNF V} {c : Clause V}
    (d : φ.Derivation c) : d.toDecisionTree.depth = derivationDepth d := by
  induction d with
  | mem _ => rfl
  | resolvent _ _ _ _ _ ih₁ ih₂ =>
    simp [CNF.Derivation.toDecisionTree, ih₁, ih₂]

/-- Total number of nodes (leaves plus internal query nodes) in a binary decision tree. -/
@[expose] def dtTotalSize {ι β : Type*} : DecisionTree ι β → ℕ
  | .leaf _ => 1
  | .node _ t₀ t₁ => dtTotalSize t₀ + dtTotalSize t₁ + 1

/-- Total node count of a leaf decision tree is `1`. -/
@[simp] theorem dtTotalSize_leaf {ι β : Type*} (o : β) :
    dtTotalSize (.leaf o : DecisionTree ι β) = 1 := rfl

/-- Total node count of a branching node is the sum of its subtrees plus `1`. -/
@[simp] theorem dtTotalSize_node {ι β : Type*} (v : ι) (t₀ t₁ : DecisionTree ι β) :
    dtTotalSize (.node v t₀ t₁) = dtTotalSize t₀ + dtTotalSize t₁ + 1 := rfl

/-- Total node count of a binary decision tree equals `2 * leafCount - 1`. -/
theorem dtTotalSize_add_one_eq_two_mul_leafCount {ι β : Type*} (t : DecisionTree ι β) :
    dtTotalSize t + 1 = 2 * t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ t₀ t₁ ih₀ ih₁ =>
    simp only [dtTotalSize, DecisionTree.leafCount]
    omega

/-- The decision tree of a tree-like derivation has the exact same node count as the derivation. -/
theorem dtTotalSize_toDecisionTree_eq {V : Type*} [DecidableEq V] {φ : CNF V} {c : Clause V}
    (d : φ.Derivation c) : dtTotalSize d.toDecisionTree = d.size := by
  have h1 := dtTotalSize_add_one_eq_two_mul_leafCount d.toDecisionTree
  have h2 := d.two_mul_leafCount_toDecisionTree
  omega

private theorem exists_derivation_size_depth_aux {V : Type*} [DecidableEq V] (φ : CNF V) :
    ∀ (t : DecisionTree V (Clause V)) (π : List (Literal V)),
      (∀ v, (v, true) ∈ π → (v, false) ∉ π) →
      (∀ σ : V → Bool, (∀ l ∈ π, σ l.1 = l.2) → t.eval σ ∈ φ ∧ Clause.eval σ (t.eval σ) = false) →
      ∃ (c : Clause V) (d : φ.Derivation c), (∀ l ∈ c, (l.1, !l.2) ∈ π) ∧
        d.size ≤ dtTotalSize t ∧ derivationDepth d ≤ t.depth
  | .leaf c, π, hπ, ht => by
    classical
    let σ₀ : V → Bool := fun x => decide ((x, true) ∈ π)
    have hσ₀ : ∀ l ∈ π, σ₀ l.1 = l.2 := by
      rintro ⟨x, _ | _⟩ hl
      · simpa [σ₀] using fun h => hπ x h hl
      · simpa [σ₀] using hl
    refine ⟨c, .mem (ht σ₀ hσ₀).1, fun ⟨u, a⟩ hl => ?_, le_rfl, le_rfl⟩
    by_contra hna
    have hext : ∀ l ∈ π, Function.update σ₀ u a l.1 = l.2 := by
      rintro ⟨x, a'⟩ hl'
      by_cases hxu : x = u
      · subst hxu
        rw [Function.update_self]
        cases a <;> cases a' <;> simp_all
      · rw [Function.update_of_ne hxu]
        exact hσ₀ _ hl'
    have := (clause_eval_eq_false_iff _ c).1 (ht _ hext).2 _ hl
    simp at this
  | .node u t₀ t₁, π, hπ, ht => by
    by_cases hu₁ : (u, true) ∈ π
    · obtain ⟨c, d, hc, hs, hd⟩ := exists_derivation_size_depth_aux φ t₁ π hπ fun σ hσ => by
        simpa [DecisionTree.eval, hσ _ hu₁] using ht σ hσ
      exact ⟨c, d, hc, by simp only [dtTotalSize]; omega, by simp only [DecisionTree.depth]; omega⟩
    by_cases hu₀ : (u, false) ∈ π
    · obtain ⟨c, d, hc, hs, hd⟩ := exists_derivation_size_depth_aux φ t₀ π hπ fun σ hσ => by
        simpa [DecisionTree.eval, hσ _ hu₀] using ht σ hσ
      exact ⟨c, d, hc, by simp only [dtTotalSize]; omega, by simp only [DecisionTree.depth]; omega⟩
    have hπ' (s : Bool) (hs : (u, !s) ∉ π) :
        ∀ v, (v, true) ∈ (u, s) :: π → (v, false) ∉ (u, s) :: π := by
      intro v hv hv'
      rcases List.mem_cons.1 hv with h | h <;> rcases List.mem_cons.1 hv' with h' | h'
      · cases h.trans h'.symm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hs h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'; exact hs h
      · exact hπ v h h'
    obtain ⟨c₀, d₀, hc₀, hs₀, hd₀⟩ := exists_derivation_size_depth_aux φ t₀ ((u, false) :: π)
      (hπ' false hu₁) fun σ hσ => by
        have hσu : σ u = false := hσ _ List.mem_cons_self
        simpa [DecisionTree.eval, hσu] using ht σ fun l hl => hσ l (List.mem_cons_of_mem _ hl)
    obtain ⟨c₁, d₁, hc₁, hs₁, hd₁⟩ := exists_derivation_size_depth_aux φ t₁ ((u, true) :: π)
      (hπ' true hu₀) fun σ hσ => by
        have hσu : σ u = true := hσ _ List.mem_cons_self
        simpa [DecisionTree.eval, hσu] using ht σ fun l hl => hσ l (List.mem_cons_of_mem _ hl)
    have hc₀' : ∀ l ∈ c₀, l ≠ (u, true) → (l.1, !l.2) ∈ π := fun l hl hne =>
      Literal.negate_mem_of_mem_cons (s := false) (hc₀ l hl) hne
    have hc₁' : ∀ l ∈ c₁, l ≠ (u, false) → (l.1, !l.2) ∈ π := fun l hl hne =>
      Literal.negate_mem_of_mem_cons (s := true) (hc₁ l hl) hne
    by_cases hv₀ : (u, true) ∈ c₀
    · by_cases hv₁ : (u, false) ∈ c₁
      · refine ⟨_, .resolvent u d₀ d₁ hv₀ hv₁, fun l hl => ?_, ?_, ?_⟩
        · rcases Clause.mem_resolvent.1 hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
          exacts [hc₀' l hl hne, hc₁' l hl hne]
        · simp only [CNF.Derivation.size_resolvent, dtTotalSize]; omega
        · simp only [derivationDepth, DecisionTree.depth]; omega
      · exact ⟨c₁, d₁, fun l hl => hc₁' l hl fun h => hv₁ (h ▸ hl),
          by simp only [dtTotalSize]; omega, by simp only [DecisionTree.depth]; omega⟩
    · exact ⟨c₀, d₀, fun l hl => hc₀' l hl fun h => hv₀ (h ▸ hl),
        by simp only [dtTotalSize]; omega, by simp only [DecisionTree.depth]; omega⟩

private theorem dtTotalSize_map {V O₁ O₂ : Type*} (f : O₁ → O₂) (t : DecisionTree V O₁) :
    dtTotalSize (t.map f) = dtTotalSize t := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih0 ih1 => simp [DecisionTree.map, dtTotalSize, ih0, ih1]

/-- **Tree-like resolution versus decision trees.** A CNF formula `φ` has a tree-like resolution
refutation of size at most `s` and depth at most `D` iff there is a decision tree of total size at
most `s` and depth at most `D` solving `Search(φ)`. -/
theorem treeRes_iff_decisionTree {V : Type*} [DecidableEq V] (φ : CNF V) (s D : ℕ) :
    (∃ d : φ.Derivation [], d.size ≤ s ∧ derivationDepth d ≤ D) ↔
    (∃ t : DecisionTree V (Fin φ.length),
      (∀ σ, searchRel φ σ (t.eval σ)) ∧ dtTotalSize t ≤ s ∧ t.depth ≤ D) := by
  classical
  constructor
  · rintro ⟨d, hs, hd⟩
    by_cases hne : 0 < φ.length
    · let idxOf : Clause V → Fin φ.length := fun c =>
        if h : ∃ i : Fin φ.length, φ[i] = c then h.choose else ⟨0, hne⟩
      let t := d.toDecisionTree.map idxOf
      have htsize : dtTotalSize t = dtTotalSize d.toDecisionTree := dtTotalSize_map idxOf _
      refine ⟨t, fun σ => ?_, by rw [htsize, dtTotalSize_toDecisionTree_eq]; exact hs,
        by simp [t, depth_toDecisionTree_eq, hd]⟩
      obtain ⟨hmem, hfalse⟩ := d.findsFalsifiedClause_toDecisionTree σ
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hmem
      have hex : ∃ i : Fin φ.length, φ[i] = d.toDecisionTree.eval σ := ⟨⟨idx, hidx⟩, hEq⟩
      rw [searchRel_iff]
      have hteval : t.eval σ = hex.choose := by
        simp only [t, DecisionTree.eval_map, idxOf, hex, ↓reduceDIte]
      rw [hteval, hex.choose_spec]
      exact hfalse
    · have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have ⟨hmem, _⟩ := d.findsFalsifiedClause_toDecisionTree (fun _ => false)
      simp [hnil] at hmem
  · rintro ⟨t, hsol, hs, hd⟩
    let t' : DecisionTree V (Clause V) := t.map fun i => φ[i]
    have htsize : dtTotalSize t' = dtTotalSize t := dtTotalSize_map (fun i => φ[i]) t
    have hfinds : ∀ σ, t'.eval σ ∈ φ ∧ Clause.eval σ (t'.eval σ) = false := fun σ => by
      simp only [t', DecisionTree.eval_map]
      exact ⟨List.getElem_mem _, hsol σ⟩
    obtain ⟨c, d, hc, hds, hdd⟩ := exists_derivation_size_depth_aux φ t' [] (by simp) fun σ _ =>
      hfinds σ
    obtain rfl : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc l hl
    exact ⟨d, hds.trans (htsize.le.trans hs), hdd.trans (by simpa [t'] using hd)⟩

/-- Minimum decision tree depth solving `Search(φ)` (equivalently, minimum tree-like resolution
refutation depth of `φ`). -/
noncomputable def minDecisionTreeDepth {V : Type*} (φ : CNF V) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree V (Fin φ.length),
    (∀ σ, searchRel φ σ (t.eval σ)) ∧ t.depth ≤ d}

/-- Any decision tree solving `Search(φ)` has depth at least `minDecisionTreeDepth φ`. -/
theorem minDecisionTreeDepth_le {V : Type*} {φ : CNF V} {t : DecisionTree V (Fin φ.length)}
    (ht : ∀ σ, searchRel φ σ (t.eval σ)) :
    minDecisionTreeDepth φ ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Any tree-like resolution refutation of `φ` has depth at least `minDecisionTreeDepth φ`. -/
theorem minDecisionTreeDepth_le_derivationDepth {V : Type*} [DecidableEq V] {φ : CNF V}
    (d : φ.Derivation []) :
    minDecisionTreeDepth φ ≤ derivationDepth d := by
  obtain ⟨t, hsol, -, hd⟩ := (treeRes_iff_decisionTree φ d.size (derivationDepth d)).1
    ⟨d, le_rfl, le_rfl⟩
  exact (minDecisionTreeDepth_le hsol).trans hd

/-- For any unsatisfiable CNF formula `φ` over a finite variable type `V`, there exists a decision
tree solving `Search(φ)` of depth exactly `minDecisionTreeDepth φ`. -/
theorem exists_decisionTree_eq_minDecisionTreeDepth {V : Type*} [Finite V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) :
    ∃ t : DecisionTree V (Fin φ.length),
      (∀ σ, searchRel φ σ (t.eval σ)) ∧ t.depth = minDecisionTreeDepth φ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have htot : ∀ σ : V → Bool, ∃ i : Fin φ.length, searchRel φ σ i := fun σ => by
    have hnot : ¬ φ.eval σ = true := fun h => hunsat ⟨σ, h⟩
    rw [CNF.eval_eq_true_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc, hcf⟩ := hnot
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨idx, hidx⟩, Bool.eq_false_iff.2 hcf⟩
  choose f hf using htot
  obtain ⟨t₀, ht₀, -⟩ := DecisionTree.exists_computes f
  have hne : {d : ℕ | ∃ t : DecisionTree V (Fin φ.length),
      (∀ σ, searchRel φ σ (t.eval σ)) ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, fun σ => by rw [ht₀ σ]; exact hf σ, le_rfl⟩
  obtain ⟨t, htsol, htle⟩ := Nat.sInf_mem hne
  exact ⟨t, htsol, le_antisymm htle (minDecisionTreeDepth_le htsol)⟩

/-- Minimum resolution refutation width `w(φ)` of a CNF formula `φ`. -/
noncomputable def minResolutionWidth {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf {w : ℕ | φ.RefutableInWidth w}

/-- Any resolution refutation of `φ` of width `w` satisfies `minResolutionWidth φ ≤ w`. -/
theorem minResolutionWidth_le {V : Type*} [DecidableEq V] {φ : CNF V} {w : ℕ}
    (h : φ.RefutableInWidth w) :
    minResolutionWidth φ ≤ w :=
  Nat.sInf_le h

/-- If every resolution refutation of `φ` has width at least `w₀`, and `φ` is unsatisfiable, then
`w₀ ≤ minResolutionWidth φ`. -/
theorem le_minResolutionWidth_of_unsat {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) {w₀ : ℕ}
    (hw : ∀ w, φ.RefutableInWidth w → w₀ ≤ w) :
    w₀ ≤ minResolutionWidth φ := by
  obtain ⟨s, ls, hp, hnil, -⟩ := (CNF.exists_refutableInSize_iff_not_satisfiable (φ := φ)).2 hunsat
  have hne : {w : ℕ | φ.RefutableInWidth w}.Nonempty := by
    refine ⟨(ls.map Clause.width).foldr max 0, ls, hp, hnil, fun c hc => ?_⟩
    clear hp hnil
    induction ls with
    | nil => simp at hc
    | cons a as ih =>
      rcases List.mem_cons.1 hc with rfl | hc'
      · simp
      · exact (ih hc').trans (le_max_right _ _)
  exact le_csInf hne hw

/-! ### 2. Partial-function Karchmer–Wigderson theorems and Monotone Spira balancing -/

/-- **Karchmer–Wigderson theorem for partial Boolean functions**.
For `n ≥ 1`, a partial Boolean function `f : {0, 1}ⁿ → {0, 1, *}` is computed by a De Morgan
formula of binary-gate depth at most `d` iff there is a depth-`d` deterministic communication
protocol solving `KW(f)`. -/
theorem kw_partial_iff {n : ℕ} [NeZero n] (f : PartialBoolFn n) (d : ℕ) :
    (∃ F : Formula Boolean.signature n,
      f.ComputedByFormula Boolean.interpretation F ∧ F.depthWith Boolean.binaryCost ≤ d) ↔
    (∃ p : KWProtocol (Fin n), p.Solves DiffersAt f.oneSet f.zeroSet ∧ p.depth ≤ d) := by
  constructor
  · rintro ⟨F, hF, hd⟩
    refine ⟨F.kwProtocol true, fun x hx y hy => ?_, (F.depth_kwProtocol_le true).trans hd⟩
    exact F.differsAt_run_kwProtocol true (hF x true hx) (hF y false hy)
  · rintro ⟨p, hp, hd⟩
    refine ⟨p.kwFormula f.oneSet f.zeroSet, fun x b hfb => ?_,
      (p.depthWith_kwFormula_le _ _).trans hd⟩
    cases b with
    | true => exact Protocol.eval_kwFormula_of_mem_left hp hfb
    | false => exact Protocol.eval_kwFormula_of_mem_right hp hfb

/-- **Monotone Karchmer–Wigderson theorem for partial Boolean functions**.
For `n ≥ 1`, a partial Boolean function `f : {0, 1}ⁿ → {0, 1, *}` is computed by a monotone Boolean
formula of binary-gate depth at most `d` iff there is a depth-`d` deterministic communication
protocol solving `mKW(f)`. -/
theorem mkw_partial_iff {n : ℕ} [NeZero n] (f : PartialBoolFn n) (d : ℕ) :
    (∃ F : Formula Monotone.signature n,
      f.ComputedByFormula Monotone.interpretation F ∧ F.depthWith Monotone.binaryCost ≤ d) ↔
    (∃ p : KWProtocol (Fin n), p.Solves ExceedsAt f.oneSet f.zeroSet ∧ p.depth ≤ d) := by
  constructor
  · rintro ⟨F, hF, hd⟩
    refine ⟨F.monotoneKWProtocol, fun x hx y hy => ?_, F.depth_monotoneKWProtocol_le.trans hd⟩
    exact F.exceedsAt_run_monotoneKWProtocol (hF x true hx) (hF y false hy)
  · rintro ⟨p, hp, hd⟩
    refine ⟨p.monotoneKWFormula f.oneSet f.zeroSet, fun x b hfb => ?_,
      (p.depthWith_monotoneKWFormula_le _ _).trans hd⟩
    cases b with
    | true => exact Protocol.eval_monotoneKWFormula_of_mem_left hp hfb
    | false => exact Protocol.eval_monotoneKWFormula_of_mem_right hp hfb

private theorem monotone_arity_le_two (op : Monotone.Op) : Monotone.signature.Arity op ≤ 2 := by
  cases op <;> simp

private theorem exists_monotone_depthWith_eq_zero {n : ℕ} (F : Formula Monotone.signature n)
    (hF : F.leafSize ≤ 1) :
    ∃ G : Formula Monotone.signature n,
      (∀ x, G.eval Monotone.interpretation x = F.eval Monotone.interpretation x) ∧
      G.depthWith Monotone.binaryCost = 0 := by
  induction F with
  | input i => exact ⟨.input i, fun _ => rfl, rfl⟩
  | gate op args ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hF with h₀ | h₁
    · exact ⟨Monotone.const ((Formula.gate op args).eval Monotone.interpretation fun _ => false),
        fun x => Formula.eval_eq_of_leafSize_eq_zero h₀ Monotone.interpretation (fun _ => false) x,
        by simp [Monotone.binaryCost]⟩
    · rw [Formula.leafSize_gate] at h₁
      obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁ ▸ one_ne_zero)
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ b)] at h₁
      have hrest : ∑ k ∈ Finset.univ \ {b}, (args k).leafSize = 0 := by omega
      obtain ⟨G, hG, hd⟩ := ih b (by omega)
      let g : Bool → Bool := fun v => Monotone.interpretation op
        (Function.update (fun j => (args j).eval Monotone.interpretation fun _ => false) b v)
      have hg_mono : Monotone g := fun v₁ v₂ hv =>
        Monotone.interpretation_mono op fun j => by
          by_cases hj : j = b
          · subst hj; simpa using hv
          · simp [Function.update_of_ne hj]
      have hpost : ∃ G' : Formula Monotone.signature n,
          (∀ x, G'.eval Monotone.interpretation x = g (G.eval Monotone.interpretation x)) ∧
          G'.depthWith Monotone.binaryCost = 0 := by
        cases h0 : g false with
        | true =>
          have h1 : g true = true := by
            have hle := hg_mono (Bool.false_le true)
            rw [h0] at hle
            exact Bool.eq_true_of_true_le hle
          exact ⟨Monotone.const true, fun x => by cases G.eval Monotone.interpretation x <;>
            simp [h0, h1], by simp [Monotone.binaryCost]⟩
        | false =>
          cases h1 : g true with
          | false =>
            exact ⟨Monotone.const false, fun x => by cases G.eval Monotone.interpretation x <;>
              simp [h0, h1], by simp [Monotone.binaryCost]⟩
          | true =>
            exact ⟨G, fun x => by cases G.eval Monotone.interpretation x <;> simp [h0, h1], hd⟩
      obtain ⟨G', hG', hG'd⟩ := hpost
      refine ⟨G', fun x => ?_, hG'd⟩
      rw [hG', hG, Formula.eval_gate]
      dsimp only [g]
      congr 1 with j : 1
      by_cases hj : j = b
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        exact Formula.eval_eq_of_leafSize_eq_zero
          (Finset.sum_eq_zero_iff.1 hrest j (by simp [hj])) Monotone.interpretation _ x

private theorem exists_monotone_depthWith_le_two_mul {n : ℕ} (k : ℕ)
    (F : Formula Monotone.signature n) (hF : 2 ^ k * F.leafSize ≤ 3 ^ k) :
    ∃ G : Formula Monotone.signature n,
      (∀ x, G.eval Monotone.interpretation x = F.eval Monotone.interpretation x) ∧
      G.depthWith Monotone.binaryCost ≤ 2 * k := by
  induction k generalizing F with
  | zero =>
    exact (exists_monotone_depthWith_eq_zero F (by simpa using hF)).imp fun _ ⟨hG, hd⟩ => ⟨hG,
      hd.le⟩
  | succ k ih =>
    by_cases hL : F.leafSize ≤ 1
    · exact (exists_monotone_depthWith_eq_zero F hL).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
    obtain ⟨G, C, hC, h₁, h₂, hls⟩ := Formula.exists_split monotone_arity_le_two
      (L := F.leafSize) (by omega) F (by omega)
    have shrink (m : ℕ) (hm : 3 * m ≤ 2 * F.leafSize) : 2 ^ k * m ≤ 3 ^ k := by
      refine Nat.le_of_mul_le_mul_left (c := 3) ?_ (by decide)
      calc 3 * (2 ^ k * m) = 2 ^ k * (3 * m) := by ring
        _ ≤ 2 ^ k * (2 * F.leafSize) := Nat.mul_le_mul_left _ hm
        _ ≤ 3 * 3 ^ k := by simpa only [pow_succ', mul_assoc, mul_left_comm] using hF
    have hfill (c : Bool) : 2 ^ k * (C.substLast (Monotone.const c)).leafSize ≤ 3 ^ k := by
      refine shrink _ ?_
      have h0 := hls (Monotone.const c)
      have hlc : (Monotone.const c : Formula Monotone.signature n).leafSize = 0 := by
        simp [Monotone.const, Formula.leafSize_gate]
      rw [hlc] at h0
      omega
    obtain ⟨G', hG', hGd⟩ := ih G (shrink _ h₂)
    obtain ⟨C₁, hC₁, hC₁d⟩ := ih _ (hfill true)
    obtain ⟨C₀, hC₀, hC₀d⟩ := ih _ (hfill false)
    refine ⟨Monotone.or (Monotone.and G' C₁) C₀, fun x => ?_, ?_⟩
    · rw [← hC]
      simp only [Monotone.eval_or, Monotone.eval_and, hG', hC₁, hC₀, Formula.eval_substLast,
        Monotone.eval_const]
      have hmono_C : C.eval Monotone.interpretation (Fin.snoc x false) ≤
          C.eval Monotone.interpretation (Fin.snoc x true) :=
        Monotone.monotone_eval C fun j => by
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
      cases hGx : G.eval Monotone.interpretation x with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        cases h0 : C.eval Monotone.interpretation (Fin.snoc x false) with
        | false => simp
        | true =>
          rw [h0] at hmono_C
          have h1 : C.eval Monotone.interpretation (Fin.snoc x true) = true :=
            Bool.eq_true_of_true_le hmono_C
          simp [h1]
    · simp only [Monotone.depthWith_or, Monotone.depthWith_and, Monotone.binaryCost]
      omega

/-- **Monotone Spira's theorem.** Every monotone Boolean formula with `L` leaves has an equivalent
monotone Boolean formula of binary-gate depth at most `4 ⌈log₂ L⌉`. -/
theorem exists_monotoneFormula_depthWith_le_four_mul_clog {n : ℕ}
    (F : Formula Monotone.signature n) :
    ∃ G : Formula Monotone.signature n,
      (∀ x, G.eval Monotone.interpretation x = F.eval Monotone.interpretation x) ∧
      G.depthWith Monotone.binaryCost ≤ 4 * Nat.clog 2 F.leafSize := by
  set j := Nat.clog 2 F.leafSize
  refine (exists_monotone_depthWith_le_two_mul (2 * j) F ?_).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
  calc 2 ^ (2 * j) * F.leafSize ≤ 2 ^ (2 * j) * 2 ^ j :=
        Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 8 ^ j := by rw [← pow_add, show 2 * j + j = 3 * j by ring, pow_mul]; rfl
    _ ≤ 9 ^ j := Nat.pow_le_pow_left (by decide) j
    _ = 3 ^ (2 * j) := by rw [pow_mul]; rfl

/-! ### 3. Unsatisfiability certificates and feasible interpolation -/

/-- The subclause of `c` containing only literals whose variables satisfy `isX v = side`. -/
@[expose] def subclauseSide {V : Type*} (isX : V → Bool) (side : Bool) (c : Clause V) : Clause V :=
  c.filter fun l => isX l.1 == side

/-- Combine an `X`-assignment and a `Y`-assignment along a bipartition `isX : V → Bool`. -/
@[expose] def combineXY {V : Type*} (isX : V → Bool) (x y : V → Bool) : V → Bool :=
  fun v => if isX v then x v else y v

/-- `combineXY` agrees with `x` on `X`-variables. -/
@[simp] theorem combineXY_of_true {V : Type*} {isX : V → Bool} {x y : V → Bool} {v : V}
    (hv : isX v = true) : combineXY isX x y v = x v := by
  simp [combineXY, hv]

/-- `combineXY` agrees with `y` on `Y`-variables. -/
@[simp] theorem combineXY_of_false {V : Type*} {isX : V → Bool} {x y : V → Bool} {v : V}
    (hv : isX v = false) : combineXY isX x y v = y v := by
  simp [combineXY, hv]

/-- A clause holds under `combineXY isX x y` iff its `X`-part holds under `x` or its `Y`-part holds
under `y`. -/
theorem eval_combineXY_eq_true_iff {V : Type*} (isX : V → Bool) (x y : V → Bool) (c : Clause V) :
    Clause.eval (combineXY isX x y) c = true ↔
      Clause.eval x (subclauseSide isX true c) = true ∨
      Clause.eval y (subclauseSide isX false c) = true := by
  simp only [Clause.eval_eq_true_iff, subclauseSide, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨l, hl, hσ⟩
    cases hx : isX l.1 with
    | true => exact Or.inl ⟨l, ⟨hl, hx⟩, by simpa [hx] using hσ⟩
    | false => exact Or.inr ⟨l, ⟨hl, hx⟩, by simpa [hx] using hσ⟩
  · rintro (⟨l, ⟨hl, hx⟩, hσ⟩ | ⟨l, ⟨hl, hx⟩, hσ⟩)
    · exact ⟨l, hl, by simpa [hx] using hσ⟩
    · exact ⟨l, hl, by simpa [hx] using hσ⟩

/-- **Unsatisfiability certificate**: for a CNF formula `φ` with `m` clauses
and a variable bipartition `isX : V → Bool`, `unsatCert φ isX : {0, 1}^m → {0, 1, *}` outputs
`1` if `⋀_{i : z_i = 0} C_i^X` is satisfiable, `0` if `⋀_{i : z_i = 1} C_i^Y` is satisfiable,
and `*` (`none`) otherwise. -/
noncomputable def unsatCert {V : Type*} (φ : CNF V) (isX : V → Bool) : PartialBoolFn φ.length :=
  fun z =>
    @ite _ (∃ x : V → Bool, ∀ i : Fin φ.length, z i = false →
        Clause.eval x (subclauseSide isX true φ[i]) = true) (Classical.propDecidable _)
      (some true)
      (@ite _ (∃ y : V → Bool, ∀ i : Fin φ.length, z i = true →
          Clause.eval y (subclauseSide isX false φ[i]) = true) (Classical.propDecidable _)
        (some false)
        none)

/-- Characterization of `1`-inputs of `unsatCert φ isX`. -/
theorem unsatCert_eq_some_true_iff {V : Type*} (φ : CNF V) (isX : V → Bool)
    (z : Fin φ.length → Bool) :
    unsatCert φ isX z = some true ↔
      ∃ x : V → Bool, ∀ i : Fin φ.length, z i = false →
        Clause.eval x (subclauseSide isX true φ[i]) = true := by
  classical
  unfold unsatCert
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h1⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h1⟩

/-- For an unsatisfiable CNF `φ`, the `1`- and `0`-conditions of `unsatCert φ isX` are mutually
exclusive, so `unsatCert φ isX z = some false` iff `⋀_{i : z_i = 1} C_i^Y` is satisfiable. -/
theorem unsatCert_eq_some_false_iff {V : Type*} {φ : CNF V} (hunsat : ¬ φ.Satisfiable)
    (isX : V → Bool) (z : Fin φ.length → Bool) :
    unsatCert φ isX z = some false ↔
      ∃ y : V → Bool, ∀ i : Fin φ.length, z i = true →
        Clause.eval y (subclauseSide isX false φ[i]) = true := by
  classical
  unfold unsatCert
  split_ifs with h1 h2
  · refine ⟨fun h => (by cases h), fun h => False.elim ?_⟩
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h
    refine hunsat ⟨combineXY isX x y, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    rw [eval_combineXY_eq_true_iff]
    cases hz : z ⟨idx, hidx⟩ with
    | false => exact Or.inl (hx ⟨idx, hidx⟩ hz)
    | true => exact Or.inr (hy ⟨idx, hidx⟩ hz)
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h h2⟩

/-- `unsatCert φ isX` is always a partial monotone Boolean function. -/
theorem isMonotone_unsatCert {V : Type*} (φ : CNF V) (isX : V → Bool) :
    (unsatCert φ isX).IsMonotone := by
  intro z₁ z₂ hle hz₁ hz₂
  obtain ⟨x, hx⟩ := (unsatCert_eq_some_true_iff φ isX z₁).1 hz₁
  have hz₂t : unsatCert φ isX z₂ = some true :=
    (unsatCert_eq_some_true_iff φ isX z₂).2 ⟨x, fun i hi => by
      have h1 : z₁ i = false := by
        have := hle i; rw [hi] at this
        cases h : z₁ i
        · rfl
        · rw [h] at this; exact absurd (Bool.le_iff_imp.1 this rfl) Bool.false_ne_true
      exact hx i h1⟩
  rw [hz₂t] at hz₂
  cases hz₂

/-- Canonical `1`-input vector of `unsatCert φ isX` induced by an `X`-assignment `x`. -/
@[expose] def certOneVec {V : Type*} (φ : CNF V) (isX : V → Bool) (x : V → Bool) :
    Fin φ.length → Bool :=
  fun i => !(Clause.eval x (subclauseSide isX true φ[i]))

/-- Canonical `0`-input vector of `unsatCert φ isX` induced by a `Y`-assignment `y`. -/
@[expose] def certZeroVec {V : Type*} (φ : CNF V) (isX : V → Bool) (y : V → Bool) :
    Fin φ.length → Bool :=
  fun i => Clause.eval y (subclauseSide isX false φ[i])

theorem unsatCert_certOneVec {V : Type*} (φ : CNF V) (isX : V → Bool) (x : V → Bool) :
    unsatCert φ isX (certOneVec φ isX x) = some true :=
  (unsatCert_eq_some_true_iff φ isX _).2 ⟨x, fun i hi => by
    simpa [certOneVec] using hi⟩

theorem unsatCert_certZeroVec {V : Type*} {φ : CNF V} (hunsat : ¬ φ.Satisfiable)
    (isX : V → Bool) (y : V → Bool) :
    unsatCert φ isX (certZeroVec φ isX y) = some false :=
  (unsatCert_eq_some_false_iff hunsat isX _).2 ⟨y, fun i hi => by
    simpa [certZeroVec] using hi⟩

/-- Any coordinate solving `mKW(unsatCert φ isX)` on `(certOneVec x, certZeroVec y)` is a clause of
`φ` falsified by `combineXY isX x y`. -/
theorem searchRel_of_exceedsAt_certVec {V : Type*} (φ : CNF V) (isX : V → Bool)
    (x y : V → Bool) {i : Fin φ.length}
    (h : ExceedsAt (certOneVec φ isX x) (certZeroVec φ isX y) i) :
    searchRel φ (combineXY isX x y) i := by
  obtain ⟨h1, h2⟩ := h
  simp only [certOneVec, Bool.not_eq_true'] at h1
  simp only [certZeroVec] at h2
  rw [searchRel_iff, Bool.eq_false_iff, ne_eq, eval_combineXY_eq_true_iff]
  rintro (ht | ht)
  · rw [h1] at ht; cases ht
  · rw [h2] at ht; cases ht

private def protocolPullback {X₁ Y₁ X₂ Y₂ O₁ O₂ : Type*}
    (gA : X₁ → X₂) (gB : Y₁ → Y₂) (hOut : O₂ → O₁) :
    Protocol X₂ Y₂ O₂ → Protocol X₁ Y₁ O₁
  | .output o => .output (hOut o)
  | .alice s p₀ p₁ =>
      .alice (fun x => s (gA x)) (protocolPullback gA gB hOut p₀) (protocolPullback gA gB hOut p₁)
  | .bob s p₀ p₁ =>
      .bob (fun y => s (gB y)) (protocolPullback gA gB hOut p₀) (protocolPullback gA gB hOut p₁)

private theorem run_protocolPullback {X₁ Y₁ X₂ Y₂ O₁ O₂ : Type*}
    (gA : X₁ → X₂) (gB : Y₁ → Y₂) (hOut : O₂ → O₁) (p : Protocol X₂ Y₂ O₂) (x : X₁) (y : Y₁) :
    (protocolPullback gA gB hOut p).run x y = hOut (p.run (gA x) (gB y)) := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ => cases h : s (gA x) <;> simp [protocolPullback, h, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ => cases h : s (gB y) <;> simp [protocolPullback, h, ih₀, ih₁]

private theorem depth_protocolPullback {X₁ Y₁ X₂ Y₂ O₁ O₂ : Type*}
    (gA : X₁ → X₂) (gB : Y₁ → Y₂) (hOut : O₂ → O₁) (p : Protocol X₂ Y₂ O₂) :
    (protocolPullback gA gB hOut p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [protocolPullback, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [protocolPullback, ih₀, ih₁]

private def decisionTreeToProtocol {V O : Type*} (isX : V → Bool) :
    DecisionTree V O → Protocol (V → Bool) (V → Bool) O
  | .leaf o => .output o
  | .node v t₀ t₁ =>
    if isX v then
      .alice (fun x => x v) (decisionTreeToProtocol isX t₀) (decisionTreeToProtocol isX t₁)
    else
      .bob (fun y => y v) (decisionTreeToProtocol isX t₀) (decisionTreeToProtocol isX t₁)

private theorem run_decisionTreeToProtocol {V O : Type*} (isX : V → Bool) (t : DecisionTree V O)
    (x y : V → Bool) :
    (decisionTreeToProtocol isX t).run x y = t.eval (combineXY isX x y) := by
  induction t with
  | leaf o => rfl
  | node v t₀ t₁ ih₀ ih₁ =>
    dsimp only [decisionTreeToProtocol]
    split_ifs with hv
    · cases hx : x v <;> simp [combineXY, hv, hx, ih₀, ih₁]
    · cases hy : y v <;> simp [combineXY, hv, hy, ih₀, ih₁]

private theorem depth_decisionTreeToProtocol {V O : Type*} (isX : V → Bool) (t : DecisionTree V O) :
    (decisionTreeToProtocol isX t).depth = t.depth := by
  induction t with
  | leaf o => rfl
  | node v t₀ t₁ ih₀ ih₁ =>
    dsimp only [decisionTreeToProtocol]
    split_ifs <;> simp [ih₀, ih₁]

private theorem length_pos_of_not_satisfiable {V : Type*} {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) : 0 < φ.length := by
  by_contra h0
  have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact hunsat ⟨fun _ => false, by simp [hnil]⟩

/-- **Feasible interpolation for tree-like resolution (monotone formula depth).**
If an unsatisfiable CNF formula `φ` has a tree-like resolution refutation of depth at most `d`,
then for any variable partition `isX`, there is a monotone Boolean formula of binary-gate depth at
most `d` computing `unsatCert φ isX`. -/
theorem feasibleInterpolation_formula_depth {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (isX : V → Bool) {D : ℕ}
    (hd : ∃ d : φ.Derivation [], derivationDepth d ≤ D) :
    ∃ F : Formula Monotone.signature φ.length,
      (unsatCert φ isX).ComputedByFormula Monotone.interpretation F ∧
      F.depthWith Monotone.binaryCost ≤ D := by
  classical
  have hφne : 0 < φ.length := length_pos_of_not_satisfiable hunsat
  have : NeZero φ.length := ⟨by omega⟩
  obtain ⟨d, hdd⟩ := hd
  obtain ⟨t, hsol, -, htd⟩ := (treeRes_iff_decisionTree φ d.size D).1 ⟨d, le_rfl, hdd⟩
  let f := unsatCert φ isX
  let witX : (Fin φ.length → Bool) → V → Bool := fun u =>
    if h : u ∈ f.oneSet then ((unsatCert_eq_some_true_iff φ isX u).1 h).choose else fun _ => false
  let witY : (Fin φ.length → Bool) → V → Bool := fun v =>
    if h : v ∈ f.zeroSet then ((unsatCert_eq_some_false_iff hunsat isX v).1 h).choose
    else fun _ => false
  let p0 := decisionTreeToProtocol isX t
  refine (mkw_partial_iff f D).2 ⟨protocolPullback witX witY id p0, fun u hu v hv => ?_, ?_⟩
  · rw [run_protocolPullback, id_eq, run_decisionTreeToProtocol]
    set i := t.eval (combineXY isX (witX u) (witY v))
    have hfalse : Clause.eval (combineXY isX (witX u) (witY v)) φ[i] = false := hsol _
    have hboth : ¬ (Clause.eval (witX u) (subclauseSide isX true φ[i]) = true ∨
        Clause.eval (witY v) (subclauseSide isX false φ[i]) = true) := by
      rw [← eval_combineXY_eq_true_iff, hfalse]; decide
    have h1 : u i = true := by
      by_contra hne
      have hu' : u i = false := Bool.eq_false_iff.2 hne
      have hspec := ((unsatCert_eq_some_true_iff φ isX u).1 hu).choose_spec
      have hsat : Clause.eval (witX u) (subclauseSide isX true φ[i]) = true := by
        simp only [witX, hu, ↓reduceDIte]
        exact hspec i hu'
      exact hboth (Or.inl hsat)
    have h2 : v i = false := by
      by_contra hne
      have hv' : v i = true := Bool.eq_true_of_not_eq_false hne
      have hspec := ((unsatCert_eq_some_false_iff hunsat isX v).1 hv).choose_spec
      have hsat : Clause.eval (witY v) (subclauseSide isX false φ[i]) = true := by
        simp only [witY, hv, ↓reduceDIte]
        exact hspec i hv'
      exact hboth (Or.inr hsat)
    exact ⟨h1, h2⟩
  · rw [depth_protocolPullback, depth_decisionTreeToProtocol]
    exact htd

/-- **Feasible interpolation for DAG-like resolution (monotone Boolean circuits).**
If an unsatisfiable CNF formula `φ` has a resolution refutation of size at most `s`, then for any
variable partition `isX`, there is a monotone Boolean circuit of node size at most `s` computing
`unsatCert φ isX`. -/
theorem feasibleInterpolation_resolution_circuit {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (isX : V → Bool) {s : ℕ} (hs : φ.RefutableInSize s) :
    ∃ C : Circuit Monotone.signature φ.length 1,
      (unsatCert φ isX).ComputedByCircuit Monotone.interpretation C ∧ circuitNodeSize C ≤ s := by
  classical
  have hφne : 0 < φ.length := length_pos_of_not_satisfiable hunsat
  have : NeZero φ.length := ⟨by omega⟩
  obtain ⟨D, hDs⟩ := (resolution_iff_conjunctionDag φ s).1 hs
  let f := unsatCert φ isX
  let witX : f.OneType → V → Bool := fun u => ((unsatCert_eq_some_true_iff φ isX u.1).1 u.2).choose
  let witY : f.ZeroType → V → Bool := fun v =>
    ((unsatCert_eq_some_false_iff hunsat isX v.1).1 v.2).choose
  let g : f.OneType × f.ZeroType → (V → Bool) := fun p => combineXY isX (witX p.1) (witY p.2)
  obtain ⟨DR, hDRsize⟩ := D.comap (S' := f.mkwRel) (F' := rectangleFamily f.OneType f.ZeroType)
    g id
    (fun h hh => by
      obtain ⟨lits, hlits⟩ := hh
      refine ⟨fun u => (lits.filter fun l => isX l.1).all (Literal.eval (witX u)),
              fun v => (lits.filter fun l => !(isX l.1)).all (Literal.eval (witY v)),
              fun u v => ?_⟩
      dsimp only
      rw [hlits (g (u, v))]
      clear hlits
      induction lits with
      | nil => rfl
      | cons l ls ih =>
        cases hx : isX l.1 with
        | true =>
          simp only [List.all_cons, List.filter_cons, hx, ↓reduceIte, Bool.not_true,
            Bool.false_eq_true, Bool.and_assoc]
          rw [ih]
          congr 1
          simp [g, hx, Literal.eval]
        | false =>
          simp only [List.all_cons, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false]
          rw [ih]
          have heq : Literal.eval (g (u, v)) l = Literal.eval (witY v) l := by
            simp [g, hx, Literal.eval]
          rw [heq]
          cases Literal.eval (witY v) l <;> cases (ls.filter fun l => isX l.1).all _ <;>
            cases (ls.filter fun l => !(isX l.1)).all _ <;> rfl)
    (fun p i hfalse => by
      have hboth : ¬ (Clause.eval (witX p.1) (subclauseSide isX true φ[i]) = true ∨
          Clause.eval (witY p.2) (subclauseSide isX false φ[i]) = true) := by
        rw [← eval_combineXY_eq_true_iff]
        change ¬ Clause.eval (g p) φ[i] = true
        rw [hfalse]; decide
      have h1 : p.1.1 i = true := by
        by_contra hne
        have hspec := ((unsatCert_eq_some_true_iff φ isX p.1.1).1 p.1.2).choose_spec
        exact hboth (Or.inl (hspec i (Bool.eq_false_iff.2 hne)))
      have h2 : p.2.1 i = false := by
        by_contra hne
        have hspec := ((unsatCert_eq_some_false_iff hunsat isX p.2.1).1 p.2.2).choose_spec
        exact hboth (Or.inr (hspec i (Bool.eq_true_of_not_eq_false hne)))
      exact ⟨h1, h2⟩)
  exact (monotoneCircuit_iff_rectangleDag f s).2 ⟨DR, hDRsize.le.trans hDs⟩

/-- **Feasible interpolation for semantic and syntactic cutting planes (monotone real circuits).**
If an unsatisfiable CNF formula `φ` has a semantic cutting planes refutation of length at most `s`,
then for any variable partition `isX`, there is a monotone real circuit of node size at most `s`
computing `unsatCert φ isX`. -/
theorem feasibleInterpolation_semanticCP_realCircuit {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (isX : V → Bool) {s : ℕ}
    (hs : SemanticCP.RefutableInSize (φ.toIneqs ∪ boxIneqs V) s) :
    ∃ C : Circuit monotoneRealSignature φ.length 1,
      (unsatCert φ isX).ComputedByRealCircuit C ∧ circuitNodeSize C ≤ s := by
  classical
  have hφne : 0 < φ.length := length_pos_of_not_satisfiable hunsat
  have : NeZero φ.length := ⟨by omega⟩
  obtain ⟨D, hDs⟩ := (semanticCP_iff_halfspaceDag hunsat s).1 hs
  let f := unsatCert φ isX
  let witX : f.OneType → V → Bool := fun u => ((unsatCert_eq_some_true_iff φ isX u.1).1 u.2).choose
  let witY : f.ZeroType → V → Bool := fun v =>
    ((unsatCert_eq_some_false_iff hunsat isX v.1).1 v.2).choose
  let g : f.OneType × f.ZeroType → (V → Bool) := fun p => combineXY isX (witX p.1) (witY p.2)
  obtain ⟨DT, hDTsize⟩ := D.comap (S' := f.mkwRel) (F' := triangleFamily f.OneType f.ZeroType)
    g id
    (fun h hh => by
      obtain ⟨I, hI⟩ := hh
      let lhsX : f.OneType → ℤ := fun u =>
        I.coeff.sum fun v a => if isX v then a * (witX u v).toInt else 0
      let lhsY : f.ZeroType → ℤ := fun y =>
        I.coeff.sum fun v a => if isX v then 0 else a * (witY y v).toInt
      have hsplit : ∀ u y, I.lhs (g (u, y)) = lhsX u + lhsY y := by
        intro u y
        rw [Ineq.lhs_eq_finsuppSum]
        simp only [lhsX, lhsY, Finsupp.sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        cases hx : isX v <;> simp [g, hx]
      intro u₁ y₁ u₂ y₂ h1 h2
      have h1' : lhsX u₁ + lhsY y₁ < I.bound := by
        have := (hI (g (u₁, y₁))).1 h1
        rw [Ineq.Holds, hsplit] at this; omega
      have h2' : lhsX u₂ + lhsY y₂ < I.bound := by
        have := (hI (g (u₂, y₂))).1 h2
        rw [Ineq.Holds, hsplit] at this; omega
      rcases le_total (lhsX u₁) (lhsX u₂) with hle | hle
      · left
        exact (hI (g (u₁, y₂))).2 (by rw [Ineq.Holds, hsplit]; omega)
      · right
        exact (hI (g (u₂, y₁))).2 (by rw [Ineq.Holds, hsplit]; omega))
    (fun p i hfalse => by
      have hboth : ¬ (Clause.eval (witX p.1) (subclauseSide isX true φ[i]) = true ∨
          Clause.eval (witY p.2) (subclauseSide isX false φ[i]) = true) := by
        rw [← eval_combineXY_eq_true_iff]
        change ¬ Clause.eval (g p) φ[i] = true
        rw [hfalse]; decide
      have h1 : p.1.1 i = true := by
        by_contra hne
        have hspec := ((unsatCert_eq_some_true_iff φ isX p.1.1).1 p.1.2).choose_spec
        exact hboth (Or.inl (hspec i (Bool.eq_false_iff.2 hne)))
      have h2 : p.2.1 i = false := by
        by_contra hne
        have hspec := ((unsatCert_eq_some_false_iff hunsat isX p.2.1).1 p.2.2).choose_spec
        exact hboth (Or.inr (hspec i (Bool.eq_true_of_not_eq_false hne)))
      exact ⟨h1, h2⟩)
  exact (monotoneRealCircuit_iff_triangleDag f s).2 ⟨DT, hDTsize.le.trans hDs⟩

/-- Syntactic cutting planes corollary of `feasibleInterpolation_semanticCP_realCircuit`. -/
theorem feasibleInterpolation_cuttingPlanes_realCircuit {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (isX : V → Bool) {s : ℕ}
    (hs : CuttingPlanes.RefutableInSize φ.toIneqs s) :
    ∃ C : Circuit monotoneRealSignature φ.length 1,
      (unsatCert φ isX).ComputedByRealCircuit C ∧ circuitNodeSize C ≤ s :=
  feasibleInterpolation_semanticCP_realCircuit hunsat isX
    (cuttingPlanes_refutableInSize_to_semanticCP hs)

/-! ### 4. Index-lifted CNF formulas and deterministic lifting for monotone formulas -/

/-- Variable type of the index-lifted CNF formula `F ∘ IND_m`:
`Sum.inl (i, j)` is Alice's one-hot pointer bit `x_{i, j}` and `Sum.inr (i, j)` is Bob's table
entry `y_{i, j}`. -/
abbrev LiftVar (n m : ℕ) : Type := Sum (Fin n × Fin m) (Fin n × Fin m)

/-- All functions `Fin k → Fin m`, listed explicitly. -/
def allFinTuples : (k m : ℕ) → List (Fin k → Fin m)
  | 0, _ => [Fin.elim0]
  | k + 1, m =>
    (List.finRange m).flatMap fun a =>
      (allFinTuples k m).map fun f => Fin.cons a f

theorem mem_allFinTuples {k m : ℕ} (p : Fin k → Fin m) : p ∈ allFinTuples k m := by
  induction k with
  | zero =>
    simp only [allFinTuples, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allFinTuples, List.mem_flatMap, List.mem_map]
    refine ⟨p 0, List.mem_finRange _, fun i => p i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

/-- Pointer-existence clauses `⋁_{j ∈ [m]} x_{i, j}` for `i ∈ [n]`. -/
@[expose] def pointerClauses (n m : ℕ) : CNF (LiftVar n m) :=
  (List.finRange n).map fun i => (List.finRange m).map fun j => (Sum.inl (i, j), true)

/-- There are `n` pointer-existence clauses. -/
@[simp] theorem length_pointerClauses (n m : ℕ) : (pointerClauses n m).length = n := by
  simp [pointerClauses]

/-- The single lifted clause of `c` at pointer tuple `p : Fin c.length → Fin m`. -/
@[expose] def liftClauseAt {n m : ℕ} (c : Clause (Fin n)) (p : Fin c.length → Fin m) :
    Clause (LiftVar n m) :=
  (List.finRange c.length).map (fun r => (Sum.inl ((c[r]).1, p r), false)) ++
  (List.finRange c.length).map (fun r => (Sum.inr ((c[r]).1, p r), (c[r]).2))

/-- All lifted clauses arising from a single clause `c` of `φ`. -/
@[expose] def liftClause {n m : ℕ} (c : Clause (Fin n)) : CNF (LiftVar n m) :=
  (allFinTuples c.length m).map (liftClauseAt c)

/-- **Index-lifted CNF formula** `φ ∘ IND_m`: the pointer-existence clauses for Alice's one-hot
pointers together with the lifted clauses of `φ`. -/
@[expose] def liftCNF {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) : CNF (LiftVar n m) :=
  pointerClauses n m ++ φ.flatMap (liftClause (m := m))

/-- Length of `liftCNF φ m`. -/
@[simp] theorem length_liftCNF {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    (liftCNF φ m).length = n + (φ.flatMap (liftClause (m := m))).length := by
  simp [liftCNF]

/-- Alice's one-hot assignment of `LiftVar n m` for a pointer vector `α : Fin n → Fin m`. -/
@[expose] def liftAliceAssign {n m : ℕ} (α : Fin n → Fin m) : LiftVar n m → Bool
  | Sum.inl (i, j) => decide (α i = j)
  | Sum.inr _ => false

/-- Bob's truth-table assignment of `LiftVar n m` for `β : Fin n → Fin m → Bool`. -/
@[expose] def liftBobAssign {n m : ℕ} (β : Fin n → Fin m → Bool) : LiftVar n m → Bool
  | Sum.inl _ => false
  | Sum.inr (i, j) => β i j

/-- If `φ` is unsatisfiable, then `liftCNF φ m` is unsatisfiable. -/
theorem not_satisfiable_liftCNF {n m : ℕ} {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) :
    ¬ (liftCNF φ m).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hptr : ∀ i : Fin n, ∃ j : Fin m, σ (Sum.inl (i, j)) = true := by
    intro i
    have hc : ((List.finRange m).map fun j => (Sum.inl (i, j), true)) ∈ liftCNF φ m := by
      simp only [liftCNF, List.mem_append, pointerClauses, List.mem_map]
      exact Or.inl ⟨i, List.mem_finRange _, rfl⟩
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).1 (hσ _ hc)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨j, hσl⟩
  choose α hα using hptr
  let z : Fin n → Bool := fun i => σ (Sum.inr (i, α i))
  have hnotz : ¬ φ.eval z = true := fun h => hunsat ⟨z, h⟩
  rw [CNF.eval_eq_true_iff] at hnotz
  push Not at hnotz
  obtain ⟨c, hcφ, hcf⟩ := hnotz
  let p : Fin c.length → Fin m := fun r => α (c[r]).1
  have hlc : liftClauseAt c p ∈ liftCNF φ m := by
    simp only [liftCNF, List.mem_append, List.mem_flatMap, liftClause, List.mem_map]
    exact Or.inr ⟨c, hcφ, p, mem_allFinTuples p, rfl⟩
  obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).1 (hσ _ hlc)
  simp only [liftClauseAt, List.mem_append, List.mem_map] at hl
  rcases hl with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
  · have h1 := hα (c[r]).1
    simp only [p] at hσl
    rw [h1] at hσl
    cases hσl
  · exact hcf ((Clause.eval_eq_true_iff z c).2 ⟨c[r], List.getElem_mem _, hσl⟩)

/-- Map any clause index of `liftCNF φ m` back to the corresponding clause index of `φ` (or `0` for
pointer-existence clauses). -/
noncomputable def liftClauseToOrig {n m : ℕ} {φ : CNF (Fin n)} (hφne : 0 < φ.length)
    (idx : Fin (liftCNF φ m).length) : Fin φ.length :=
  @dite _ (∃ (k : Fin φ.length) (p : Fin φ[k].length → Fin m),
      (liftCNF φ m)[idx] = liftClauseAt φ[k] p) (Classical.propDecidable _)
    (fun h => h.choose)
    (fun _ => ⟨0, hφne⟩)

/-- Every clause of `liftCNF φ m` falsified by `(liftAliceAssign α, liftBobAssign β)` is a lifted
clause whose original clause in `φ` is falsified by `ind α β`. -/
theorem searchRel_liftClauseToOrig {n m : ℕ} {φ : CNF (Fin n)} (hφne : 0 < φ.length)
    (α : Fin n → Fin m) (β : Fin n → Fin m → Bool) {idx : Fin (liftCNF φ m).length}
    (hfalse : searchRel (liftCNF φ m)
      (combineXY Sum.isLeft (liftAliceAssign α) (liftBobAssign β)) idx) :
    lift (searchRel φ) α β (liftClauseToOrig hφne idx) := by
  classical
  have hmem : (liftCNF φ m)[idx] ∈ liftCNF φ m := List.getElem_mem _
  have hmem' : (liftCNF φ m)[idx] ∈ pointerClauses n m ∨
      (liftCNF φ m)[idx] ∈ φ.flatMap (liftClause (m := m)) := List.mem_append.1 hmem
  rcases hmem' with hptr | hcl
  · exfalso
    rcases List.mem_map.1 hptr with ⟨i, -, hEq⟩
    have htrue : Clause.eval (combineXY Sum.isLeft (liftAliceAssign α) (liftBobAssign β))
        (liftCNF φ m)[idx] = true := by
      rw [← hEq, Clause.eval_eq_true_iff]
      exact ⟨(Sum.inl (i, α i), true), List.mem_map.2 ⟨α i, List.mem_finRange _, rfl⟩,
        by simp [combineXY, liftAliceAssign]⟩
    rw [searchRel_iff] at hfalse
    rw [htrue] at hfalse; cases hfalse
  · rcases List.mem_flatMap.1 hcl with ⟨c, hcφ, hp_mem⟩
    rcases List.mem_map.1 hp_mem with ⟨p, -, hEq⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcφ
    have hex : ∃ (k' : Fin φ.length) (p' : Fin φ[k'].length → Fin m),
        (liftCNF φ m)[idx] = liftClauseAt φ[k'] p' := ⟨⟨k, hk⟩, p, hEq.symm⟩
    simp only [liftClauseToOrig, hex, ↓reduceDIte]
    set k' := hex.choose
    obtain ⟨p', hp'⟩ := hex.choose_spec
    rw [lift, searchRel_iff, clause_eval_eq_false_iff]
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hnot := (clause_eval_eq_false_iff _ _).1 hfalse
    have hp_eq : p' ⟨r, hr⟩ = α (φ[k'][r]).1 := by
      have hm1 : (Sum.inl ((φ[k'][r]).1, p' ⟨r, hr⟩), false) ∈ liftClauseAt φ[k'] p' :=
        List.mem_append_left _ (List.mem_map.2 ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩)
      have h1 := hnot _ (hp'.symm ▸ hm1)
      simp only [combineXY, Sum.isLeft_inl, ↓reduceIte, liftAliceAssign, ne_eq,
        decide_eq_false_iff_not, not_not] at h1
      exact h1.symm
    have hm2 : (Sum.inr ((φ[k'][r]).1, p' ⟨r, hr⟩), (φ[k'][r]).2) ∈ liftClauseAt φ[k'] p' :=
      List.mem_append_right _ (List.mem_map.2 ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩)
    have h2 := hnot _ (hp'.symm ▸ hm2)
    simpa [combineXY, liftBobAssign, hp_eq, ind] using h2

/-- Any deterministic protocol of depth `d` solving `mKW(unsatCert (liftCNF φ m) Sum.isLeft)` yields
a deterministic protocol of depth `d` solving `lift (searchRel φ)`. -/
theorem exists_protocol_lift_of_mkw_unsatCert {n m : ℕ} {φ : CNF (Fin n)}
    (hunsat : ¬ φ.Satisfiable) {p : KWProtocol (Fin (liftCNF φ m).length)}
    (hp : p.Solves ExceedsAt (unsatCert (liftCNF φ m) Sum.isLeft).oneSet
      (unsatCert (liftCNF φ m) Sum.isLeft).zeroSet) :
    ∃ q : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Fin φ.length),
      q.Solves (lift (searchRel φ)) Set.univ Set.univ ∧ q.depth = p.depth := by
  have hφne : 0 < φ.length := length_pos_of_not_satisfiable hunsat
  have hlift_unsat : ¬ (liftCNF φ m).Satisfiable := not_satisfiable_liftCNF hunsat
  let mapA : (Fin n → Fin m) → Fin (liftCNF φ m).length → Bool := fun α =>
    certOneVec (liftCNF φ m) Sum.isLeft (liftAliceAssign α)
  let mapB : (Fin n → Fin m → Bool) → Fin (liftCNF φ m).length → Bool := fun β =>
    certZeroVec (liftCNF φ m) Sum.isLeft (liftBobAssign β)
  refine ⟨protocolPullback mapA mapB (liftClauseToOrig hφne) p, fun α _ β _ => ?_,
    depth_protocolPullback mapA mapB (liftClauseToOrig hφne) p⟩
  rw [run_protocolPullback]
  have hex : ExceedsAt (mapA α) (mapB β) (p.run (mapA α) (mapB β)) :=
    hp (mapA α) (unsatCert_certOneVec _ _ _) (mapB β) (unsatCert_certZeroVec hlift_unsat _ _)
  exact searchRel_liftClauseToOrig hφne α β
    (searchRel_of_exceedsAt_certVec (liftCNF φ m) Sum.isLeft _ _ hex)

private theorem add_one_pow_four_le_two_pow : ∀ k : ℕ, 20 ≤ k → (k + 1) ^ 4 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
      have h1 : (k + 2) ^ 4 = (k + 1) ^ 4 + 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 +
          4 * (k + 1) + 1 := by ring
      have h21 : 21 * (k + 1) ^ 3 ≤ (k + 1) ^ 4 := by
        calc 21 * (k + 1) ^ 3 ≤ (k + 1) * (k + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = (k + 1) ^ 4 := by ring
      have h2 : 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 + 4 * (k + 1) + 1 ≤ 21 * (k + 1) ^ 3 := by
        have ha : (k + 1) ^ 2 ≤ (k + 1) ^ 3 :=
          Nat.pow_le_pow_right (by omega) (by decide)
        have hb : k + 1 ≤ (k + 1) ^ 3 := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < k + 1) (by decide : 1 ≤ 3)
        have hc : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
      omega
    calc (k + 1 + 1) ^ 4 ≤ 2 * (k + 1) ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- Arithmetic threshold for deterministic and real communication lifting:
for all `n ≥ 2` and `m ≥ n ^ 43`, `384 * n ^ 2 * (Nat.log 2 m + 1) ≤ √m`. -/
theorem lifting_gadget_threshold {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 43 ≤ m) :
    384 * (n : ℝ) ^ 2 * (Nat.log 2 m + 1) ≤ Real.sqrt m := by
  have hm2 : 2 ^ 43 ≤ m := (Nat.pow_le_pow_left hn 43).trans hm
  have hlog_ge : 20 ≤ Nat.log 2 m := by
    have : 2 ^ 20 ≤ m := (by norm_num : 2 ^ 20 ≤ 2 ^ 43).trans hm2
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 this
  have hlog4_nat : (Nat.log 2 m + 1) ^ 4 ≤ m :=
    (add_one_pow_four_le_two_pow _ hlog_ge).trans (Nat.pow_log_le_self 2 (by omega))
  have hcoeff_nat : 384 ^ 4 * n ^ 8 ≤ m := by
    have h1 : 384 ^ 4 ≤ 2 ^ 35 := by norm_num
    have h2 : 2 ^ 35 ≤ n ^ 35 := Nat.pow_le_pow_left hn 35
    calc 384 ^ 4 * n ^ 8 ≤ n ^ 35 * n ^ 8 := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = n ^ 43 := by rw [← pow_add]
      _ ≤ m := hm
  have hpow4 : (384 * (n : ℝ) ^ 2 * (Nat.log 2 m + 1)) ^ 4 ≤ (Real.sqrt m) ^ 4 := by
    have hsq : (Real.sqrt m) ^ 4 = (m : ℝ) ^ 2 := by
      calc (Real.sqrt m) ^ 4 = ((Real.sqrt m) ^ 2) ^ 2 := by ring
        _ = (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [hsq]
    have hA : (384 : ℝ) ^ 4 * (n : ℝ) ^ 8 ≤ m := by exact_mod_cast hcoeff_nat
    have hB : ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 4 ≤ m := by exact_mod_cast hlog4_nat
    calc (384 * (n : ℝ) ^ 2 * (Nat.log 2 m + 1)) ^ 4
        = (384 ^ 4 * (n : ℝ) ^ 8) * ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 4 := by push_cast; ring
      _ ≤ (m : ℝ) * m := mul_le_mul hA hB (by positivity) (by positivity)
      _ = (m : ℝ) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.sqrt_nonneg _) hpow4

/-- **Deterministic lifting for monotone formulas**.
For any unsatisfiable CNF formula `φ` on `n ≥ 2` variables and any gadget size `m ≥ n ^ 43`,
every monotone Boolean formula computing `unsatCert (liftCNF φ m) Sum.isLeft` has at least
`n ^ (minDecisionTreeDepth φ)` leaves. -/
theorem det_lifting_monotoneFormula_size {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 43 ≤ m)
    {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable)
    {F : Formula Monotone.signature (liftCNF φ m).length}
    (hF : (unsatCert (liftCNF φ m) Sum.isLeft).ComputedByFormula Monotone.interpretation F) :
    n ^ minDecisionTreeDepth φ ≤ F.leafSize := by
  have hm16 : 16 ≤ m :=
    (by norm_num : 16 ≤ 2 ^ 43).trans ((Nat.pow_le_pow_left hn 43).trans hm)
  have hm0 : 0 < m := by omega
  have hφne : 0 < φ.length := by
    by_contra h0
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hunsat ⟨fun _ => false, by simp [hnil]⟩
  have hlift_ne : 0 < (liftCNF φ m).length := by
    have hptr_pos : 0 < (pointerClauses n m).length := by simp [pointerClauses]; omega
    simp only [liftCNF, List.length_append]; omega
  have : NeZero (liftCNF φ m).length := ⟨by omega⟩
  have hlift_unsat : ¬ (liftCNF φ m).Satisfiable := not_satisfiable_liftCNF hunsat
  -- `F` cannot be constant because `unsatCert (liftCNF φ m) Sum.isLeft` has both `1`- and
  -- `0`-inputs
  have hLpos : 1 ≤ F.leafSize := by
    by_contra h0
    have hL0 : F.leafSize = 0 := by omega
    let x₀ := certOneVec (liftCNF φ m) Sum.isLeft (liftAliceAssign fun _ => ⟨0, hm0⟩)
    let y₀ := certZeroVec (liftCNF φ m) Sum.isLeft (liftBobAssign fun _ _ => false)
    have h1 := hF x₀ true (unsatCert_certOneVec _ _ _)
    have h2 := hF y₀ false (unsatCert_certZeroVec hlift_unsat _ _)
    have heq := Formula.eval_eq_of_leafSize_eq_zero hL0 Monotone.interpretation x₀ y₀
    rw [h1, h2] at heq
    cases heq
  cases hD : minDecisionTreeDepth φ with
  | zero => simpa using hLpos
  | succ D' =>
    obtain ⟨G, hGeq, hGdep⟩ := exists_monotoneFormula_depthWith_le_four_mul_clog F
    have hGcomp : (unsatCert (liftCNF φ m) Sum.isLeft).ComputedByFormula
        Monotone.interpretation G := fun x b h => (hGeq x).trans (hF x b h)
    obtain ⟨p, hp, hpd⟩ := (mkw_partial_iff (unsatCert (liftCNF φ m) Sum.isLeft) _).1
      ⟨G, hGcomp, hGdep⟩
    obtain ⟨q, hq, hqd⟩ := exists_protocol_lift_of_mkw_unsatCert hunsat hp
    have hthr : 320 * (n : ℝ) ^ 2 * (Nat.log 2 m + 1) ≤ Real.sqrt m := by
      have h := lifting_gadget_threshold hn hm
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (Nat.log 2 m + 1) := by positivity
      linarith
    obtain ⟨t, htsol, htbound⟩ := Cslib.Communication.Lifting.depth_mul_logb_le hm16 hthr hq
    have hDle : D' + 1 ≤ t.depth := hD ▸ minDecisionTreeDepth_le htsol
    have hlogm_pos : (0 : ℝ) < Real.logb 2 m :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m))
    -- `43 * (D' + 1) * log₂ n ≤ (D' + 1) * log₂ m ≤ 16 * Nat.clog 2 F.leafSize`
    have hlogn_le : (43 : ℝ) * Real.logb 2 n ≤ Real.logb 2 m := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hm_ge : ((n : ℝ) ^ 43) ≤ m := by exact_mod_cast hm
      calc (43 : ℝ) * Real.logb 2 n = Real.logb 2 ((n : ℝ) ^ 43) := by
            rw [Real.logb_pow]; norm_num
        _ ≤ Real.logb 2 m := Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_ge
    have hchain : (43 : ℝ) * (D' + 1 : ℕ) * Real.logb 2 n ≤ 16 * (Nat.clog 2 F.leafSize : ℝ) := by
      have h1 : ((D' + 1 : ℕ) : ℝ) * Real.logb 2 m ≤ (t.depth : ℝ) * Real.logb 2 m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hDle) hlogm_pos.le
      have h2 : (4 : ℝ) * (q.depth : ℝ) ≤ 16 * (Nat.clog 2 F.leafSize : ℝ) := by
        have hqle : q.depth ≤ 4 * Nat.clog 2 F.leafSize := hqd.le.trans hpd
        have hqle' : (q.depth : ℝ) ≤ 4 * (Nat.clog 2 F.leafSize : ℝ) := by exact_mod_cast hqle
        linarith
      calc (43 : ℝ) * (D' + 1 : ℕ) * Real.logb 2 n
          = ((D' + 1 : ℕ) : ℝ) * (43 * Real.logb 2 n) := by ring
        _ ≤ ((D' + 1 : ℕ) : ℝ) * Real.logb 2 m := by gcongr
        _ ≤ (t.depth : ℝ) * Real.logb 2 m := h1
        _ ≤ 4 * (q.depth : ℝ) := htbound
        _ ≤ 16 * (Nat.clog 2 F.leafSize : ℝ) := h2
    -- Note `2 ^ (Nat.clog 2 L) ≤ 2 * L` for all `L ≥ 1`
    have hclog_le : (2 : ℝ) ^ (Nat.clog 2 F.leafSize) ≤ 2 * (F.leafSize : ℝ) := by
      cases hc : Nat.clog 2 F.leafSize with
      | zero =>
        have : (1 : ℝ) ≤ F.leafSize := by exact_mod_cast hLpos
        simp; linarith
      | succ c =>
        have hlt : 2 ^ c < F.leafSize := (Nat.lt_clog_iff_pow_lt (by decide)).1 (by omega)
        have hlt' : (2 : ℝ) ^ c ≤ F.leafSize := by exact_mod_cast hlt.le
        rw [pow_succ']
        linarith
    -- Now `2 * n ^ (D' + 1) ≤ (n ^ (D' + 1)) ^ 2` (since `n ≥ 2`), and
    -- `32 * (D' + 1) * log₂ n ≤ 43 * (D' + 1) * log₂ n ≤ 16 * clog`,
    -- so `2 * (D' + 1) * log₂ n ≤ clog`, giving `(n ^ (D' + 1)) ^ 2 ≤ 2 ^ clog ≤ 2 * F.leafSize`!
    have hlogn_nn : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have htwo_le : (2 : ℝ) * ((D' + 1 : ℕ) : ℝ) * Real.logb 2 n ≤ (Nat.clog 2 F.leafSize : ℝ) := by
      have : (32 : ℝ) * (D' + 1 : ℕ) * Real.logb 2 n ≤ 43 * (D' + 1 : ℕ) * Real.logb 2 n := by
        nlinarith [hlogn_nn]
      linarith
    have hpow_le : ((n : ℝ) ^ (D' + 1)) ^ 2 ≤ (2 : ℝ) ^ (Nat.clog 2 F.leafSize) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog_eq : Real.logb 2 (((n : ℝ) ^ (D' + 1)) ^ 2) =
          2 * ((D' + 1 : ℕ) : ℝ) * Real.logb 2 n := by
        rw [← pow_mul, Real.logb_pow]; push_cast; ring
      have hr : Real.logb 2 (((n : ℝ) ^ (D' + 1)) ^ 2) ≤
          Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 F.leafSize)) := by
        rw [hlog_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        exact htwo_le
      exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).1 hr
    have h2n : 2 * (n : ℝ) ^ (D' + 1) ≤ ((n : ℝ) ^ (D' + 1)) ^ 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) ^ (D' + 1) := by
        have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        calc (2 : ℝ) ≤ n := h1
          _ = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ (D' + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)
      nlinarith
    have hreal : (n : ℝ) ^ (D' + 1) ≤ F.leafSize := by linarith
    exact_mod_cast hreal

/-- Corollary of real communication lifting (`RealCommunication.lean`):
any real communication protocol solving `lift (searchRel φ)` for `n ≥ 2` and `m ≥ n ^ 43` has
depth at least `(minDecisionTreeDepth φ * log₂ m) / 4`. -/
theorem realProtocol_lifting_searchRel {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 43 ≤ m)
    {φ : CNF (Fin n)} {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Fin φ.length)}
    (hp : p.Solves (lift (searchRel φ)) Set.univ Set.univ) :
    (minDecisionTreeDepth φ : ℝ) * Real.logb 2 m ≤ 4 * (p.depth : ℝ) := by
  have hm16 : 16 ≤ m :=
    (by norm_num : 16 ≤ 2 ^ 43).trans ((Nat.pow_le_pow_left hn 43).trans hm)
  obtain ⟨t, htsol, htbound⟩ :=
    realProtocol_depth_mul_logb_le hm16 (lifting_gadget_threshold hn hm) hp
  have hlogm_nn : 0 ≤ Real.logb 2 m :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  have hDle : (minDecisionTreeDepth φ : ℝ) ≤ t.depth := by
    exact_mod_cast minDecisionTreeDepth_le htsol
  exact (mul_le_mul_of_nonneg_right hDle hlogm_nn).trans htbound

end CslibFrontier.ProofComplexity
