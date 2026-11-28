/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost
import CslibFrontier.Probability.Minimax.Value

/-!
# Yao's minimax theorem for zero-error expected query complexity

For any total function `f : (ι → Bool) → β` on a finite coordinate domain `ι` and any finitely
supported input distribution `ν : StdSimplex ℝ (ι → Bool)`, the *distributional zero-error
expected query complexity* `D̄^ν_0(f)` (`QueryComplexity.distributionalZeroErrorComplexity`) is the
infimum of `t.distributionalCost ν` over deterministic decision trees `t` computing `f`.

The easy direction `D̄^ν_0(f) ≤ R₀(f)` follows immediately from averaging over the random coins
(`RandomizedDecisionTree.Computes.exists_distributionalCost_le`). Conversely, pruning repeated
queries along every root-to-leaf path reduces the space of zero-error deterministic trees to a
finite family of depth at most `card ι` whose leaves lie in `Set.range f`, even when the codomain
`β` is infinite. Applying von Neumann's finite minimax theorem (`Probability.exists_isMinimaxValue`)
yields a saddle point `(μ*, ν*)` attaining `R₀(f) = D̄^{ν*}_0(f) = sup_ν D̄^ν_0(f)`.

## Main definitions

* `Cslib.QueryComplexity.distributionalZeroErrorComplexity`: the minimum expected query cost of a
  deterministic decision tree computing `f` against an input distribution `ν`.

## Main results

* `Cslib.QueryComplexity.distributionalZeroErrorComplexity_le_zeroErrorComplexity`:
  `D̄^ν_0(f) ≤ R₀(f)` for every input distribution `ν`.
* `Cslib.QueryComplexity.exists_zeroError_saddlePoint`:
  existence of an optimal zero-error randomized decision tree `μ*` and a hard input distribution
  `ν*` attaining `R₀(f) = D̄^{ν*}_0(f)`.
* `Cslib.QueryComplexity.zeroErrorComplexity_eq_iSup_distributionalZeroErrorComplexity`:
  Yao's minimax identity `R₀(f) = ⨆ ν, D̄^ν_0(f)`.
-/

public section

namespace Cslib

open Convexity Finset

section PruneAndFinite

variable {ι β : Type*}

/-- Remove redundant queries along every root-to-leaf path, tracking previously queried coordinates
in `seen`. -/
private def pruneAux [DecidableEq ι] (seen : ι → Option Bool) :
    DecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    match seen i with
    | some false => pruneAux seen t₀
    | some true => pruneAux seen t₁
    | none =>
      .node i
        (pruneAux (Function.update seen i (some false)) t₀)
        (pruneAux (Function.update seen i (some true)) t₁)

private theorem eval_pruneAux [DecidableEq ι] (t : DecisionTree ι β) (seen : ι → Option Bool)
    {x : ι → Bool} (h : ∀ j b, seen j = some b → x j = b) :
    (pruneAux seen t).eval x = t.eval x := by
  induction t generalizing seen with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux]
    cases hs : seen i with
    | none =>
      simp only [DecisionTree.eval_node]
      cases hxi : x i
      · simp only [Bool.cond_false]
        exact ih₀ (Function.update seen i (some false)) fun j b hj => by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
          · rw [Function.update_of_ne hji] at hj; exact h j b hj
      · simp only [Bool.cond_true]
        exact ih₁ (Function.update seen i (some true)) fun j b hj => by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
          · rw [Function.update_of_ne hji] at hj; exact h j b hj
    | some b =>
      have hxi : x i = b := h i b hs
      cases b
      · simp only [DecisionTree.eval_node, hxi, Bool.cond_false]
        exact ih₀ seen h
      · simp only [DecisionTree.eval_node, hxi, Bool.cond_true]
        exact ih₁ seen h

private theorem cost_pruneAux_le [DecidableEq ι] (t : DecisionTree ι β) (seen : ι → Option Bool)
    {x : ι → Bool} (h : ∀ j b, seen j = some b → x j = b) :
    (pruneAux seen t).cost x ≤ t.cost x := by
  induction t generalizing seen with
  | leaf b => simp [pruneAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux]
    cases hs : seen i with
    | none =>
      simp only [DecisionTree.cost_node]
      cases hxi : x i
      · simp only [Bool.cond_false]
        exact Nat.add_le_add_right
          (ih₀ (Function.update seen i (some false)) fun j b hj => by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
            · rw [Function.update_of_ne hji] at hj; exact h j b hj) 1
      · simp only [Bool.cond_true]
        exact Nat.add_le_add_right
          (ih₁ (Function.update seen i (some true)) fun j b hj => by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
            · rw [Function.update_of_ne hji] at hj; exact h j b hj) 1
    | some b =>
      have hxi : x i = b := h i b hs
      cases b
      · simp only [DecisionTree.cost_node, hxi, Bool.cond_false]
        exact (ih₀ seen h).trans (Nat.le_succ _)
      · simp only [DecisionTree.cost_node, hxi, Bool.cond_true]
        exact (ih₁ seen h).trans (Nat.le_succ _)

private theorem depth_pruneAux_le [Fintype ι] [DecidableEq ι] (t : DecisionTree ι β)
    (seen : ι → Option Bool) :
    (pruneAux seen t).depth ≤ (Finset.univ.filter fun j : ι => seen j = none).card := by
  induction t generalizing seen with
  | leaf b => simp [pruneAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux]
    cases hs : seen i with
    | none =>
      have hsub : ∀ b : Bool,
          (Finset.univ.filter fun j : ι => Function.update seen i (some b) j = none) =
            (Finset.univ.filter fun j : ι => seen j = none).erase i := fun b => by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have himem : i ∈ Finset.univ.filter fun j : ι => seen j = none :=
        mem_filter.mpr ⟨mem_univ i, hs⟩
      have h0 := ih₀ (Function.update seen i (some false))
      have h1 := ih₁ (Function.update seen i (some true))
      rw [hsub false, card_erase_of_mem himem] at h0
      rw [hsub true, card_erase_of_mem himem] at h1
      have hpos : 0 < (Finset.univ.filter fun j : ι => seen j = none).card :=
        card_pos.mpr ⟨i, himem⟩
      simp only [DecisionTree.depth_node]
      omega
    | some b =>
      cases b
      · exact ih₀ seen
      · exact ih₁ seen

/-- Every leaf value of `t` satisfies `P`. -/
private def AllLeaves (P : β → Prop) : DecisionTree ι β → Prop
  | .leaf b => P b
  | .node _ t₀ t₁ => AllLeaves P t₀ ∧ AllLeaves P t₁

private theorem allLeaves_mono {u : DecisionTree ι β} {P Q : β → Prop}
    (hpq : ∀ b, P b → Q b) (h : AllLeaves P u) : AllLeaves Q u := by
  induction u with
  | leaf _ => exact hpq _ h
  | node _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩

private theorem allLeaves_pruneAux [DecidableEq ι] (t : DecisionTree ι β) (seen : ι → Option Bool) :
    AllLeaves (fun b => ∃ x : ι → Bool, (∀ j c, seen j = some c → x j = c) ∧ t.eval x = b)
      (pruneAux seen t) := by
  induction t generalizing seen with
  | leaf b =>
    exact ⟨fun j => (seen j).getD false, fun j c hj => by simp [hj], rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux]
    cases hs : seen i with
    | none =>
      refine ⟨?_, ?_⟩
      · refine allLeaves_mono (fun b ⟨x, hx, hev⟩ => ⟨x, fun j c hj => ?_, ?_⟩)
          (ih₀ (Function.update seen i (some false)))
        · refine hx j c ?_
          have hji : j ≠ i := fun h => by subst h; rw [hs] at hj; cases hj
          rw [Function.update_of_ne hji]; exact hj
        · have hxi : x i = false := hx i false (by simp)
          simp [DecisionTree.eval_node, hxi, hev]
      · refine allLeaves_mono (fun b ⟨x, hx, hev⟩ => ⟨x, fun j c hj => ?_, ?_⟩)
          (ih₁ (Function.update seen i (some true)))
        · refine hx j c ?_
          have hji : j ≠ i := fun h => by subst h; rw [hs] at hj; cases hj
          rw [Function.update_of_ne hji]; exact hj
        · have hxi : x i = true := hx i true (by simp)
          simp [DecisionTree.eval_node, hxi, hev]
    | some c =>
      cases c
      · exact allLeaves_mono (fun b ⟨x, hx, hev⟩ =>
          ⟨x, hx, by simp [DecisionTree.eval_node, hx i false hs, hev]⟩) (ih₀ seen)
      · exact allLeaves_mono (fun b ⟨x, hx, hev⟩ =>
          ⟨x, hx, by simp [DecisionTree.eval_node, hx i true hs, hev]⟩) (ih₁ seen)

/-- Lift a tree whose leaves satisfy `P` to a tree valued in `{b // P b}`. -/
private def liftLeaves {P : β → Prop} : (t : DecisionTree ι β) → AllLeaves P t →
    DecisionTree ι {b // P b}
  | .leaf b, h => .leaf ⟨b, h⟩
  | .node i t₀ t₁, ⟨h₀, h₁⟩ => .node i (liftLeaves t₀ h₀) (liftLeaves t₁ h₁)

private theorem map_liftLeaves {P : β → Prop} (t : DecisionTree ι β) (h : AllLeaves P t) :
    (liftLeaves t h).map Subtype.val = t := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [liftLeaves, DecisionTree.map, ih₀ h.1, ih₁ h.2]

private theorem depth_liftLeaves {P : β → Prop} (t : DecisionTree ι β) (h : AllLeaves P t) :
    (liftLeaves t h).depth = t.depth := by
  rw [← DecisionTree.depth_map Subtype.val, map_liftLeaves]

/-- There are finitely many decision trees of depth at most `d` over finite `ι` and `γ`. -/
private theorem finite_decisionTree_depth_le {γ : Type*} [Finite ι] [Finite γ] :
    ∀ d : ℕ, Finite {t : DecisionTree ι γ // t.depth ≤ d}
  | 0 => by
    refine Finite.of_injective (fun t : {t : DecisionTree ι γ // t.depth ≤ 0} =>
      match h : t.1 with
      | .leaf b => b
      | .node _ _ _ => absurd (h ▸ t.2) (by simp)) ?_
    intro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    cases t₁ with
    | leaf b₁ =>
      cases t₂ with
      | leaf b₂ => simp only at heq; subst heq; rfl
      | node _ _ _ => simp at h₂
    | node _ _ _ => simp at h₁
  | d + 1 => by
    have : Finite {t : DecisionTree ι γ // t.depth ≤ d} := finite_decisionTree_depth_le d
    let enc : {t : DecisionTree ι γ // t.depth ≤ d + 1} →
        γ ⊕ (ι × {t : DecisionTree ι γ // t.depth ≤ d} × {t : DecisionTree ι γ // t.depth ≤ d}) :=
      fun ⟨t, ht⟩ =>
        match t, ht with
        | .leaf b, _ => Sum.inl b
        | .node i t₀ t₁, ht =>
          Sum.inr (i, ⟨t₀, by simp only [DecisionTree.depth_node] at ht; omega⟩,
            ⟨t₁, by simp only [DecisionTree.depth_node] at ht; omega⟩)
    refine Finite.of_injective enc ?_
    intro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
    cases t₁ <;> cases t₂ <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Subtype.mk.injEq, reduceCtorEq] at heq
    · subst heq; rfl
    · obtain ⟨rfl, rfl, rfl⟩ := heq; rfl

end PruneAndFinite

namespace QueryComplexity

open RandomizedDecisionTree

variable {ι β : Type*}

/-- The distributional zero-error expected query complexity `D̄^ν_0(f)`: the minimum expected
number of queries under input distribution `ν` among deterministic decision trees that compute `f`
on every input. -/
noncomputable def distributionalZeroErrorComplexity (f : (ι → Bool) → β)
    (ν : StdSimplex ℝ (ι → Bool)) : ℝ :=
  sInf {c | ∃ t : DecisionTree ι β, t.Computes f ∧ t.distributionalCost ν = c}

private theorem distributionalZeroErrorComplexity_bddBelow (f : (ι → Bool) → β)
    (ν : StdSimplex ℝ (ι → Bool)) :
    BddBelow {c | ∃ t : DecisionTree ι β, t.Computes f ∧ t.distributionalCost ν = c} :=
  ⟨0, fun _ ⟨t, _, hc⟩ => hc ▸ t.distributionalCost_nonneg ν⟩

/-- Any deterministic decision tree computing `f` bounds `D̄^ν_0(f)` by its distributional cost. -/
theorem distributionalZeroErrorComplexity_le {f : (ι → Bool) → β}
    {ν : StdSimplex ℝ (ι → Bool)} {t : DecisionTree ι β} (ht : t.Computes f) :
    distributionalZeroErrorComplexity f ν ≤ t.distributionalCost ν :=
  csInf_le (distributionalZeroErrorComplexity_bddBelow f ν) ⟨t, ht, rfl⟩

/-- Distributional zero-error expected query complexity is nonnegative. -/
theorem distributionalZeroErrorComplexity_nonneg (f : (ι → Bool) → β)
    (ν : StdSimplex ℝ (ι → Bool)) :
    0 ≤ distributionalZeroErrorComplexity f ν :=
  Real.sInf_nonneg fun _ ⟨t, _, hc⟩ => hc ▸ t.distributionalCost_nonneg ν

variable [Finite ι]

private theorem distributionalZeroErrorComplexity_nonempty (f : (ι → Bool) → β)
    (ν : StdSimplex ℝ (ι → Bool)) :
    {c | ∃ t : DecisionTree ι β, t.Computes f ∧ t.distributionalCost ν = c}.Nonempty := by
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact ⟨t.distributionalCost ν, t, ht, rfl⟩

/-- A lower bound on the distributional cost of every correct deterministic tree bounds
`D̄^ν_0(f)`. -/
theorem le_distributionalZeroErrorComplexity {f : (ι → Bool) → β}
    {ν : StdSimplex ℝ (ι → Bool)} {c : ℝ}
    (hc : ∀ t : DecisionTree ι β, t.Computes f → c ≤ t.distributionalCost ν) :
    c ≤ distributionalZeroErrorComplexity f ν :=
  le_csInf (distributionalZeroErrorComplexity_nonempty f ν) fun _ ⟨t, ht, h⟩ => h ▸ hc t ht

/-- The easy direction of Yao's minimax principle for zero-error expected query complexity:
`D̄^ν_0(f) ≤ R₀(f)` for every input distribution `ν`. -/
theorem distributionalZeroErrorComplexity_le_zeroErrorComplexity (f : (ι → Bool) → β)
    (ν : StdSimplex ℝ (ι → Bool)) :
    distributionalZeroErrorComplexity f ν ≤ zeroErrorComplexity f := by
  refine le_zeroErrorComplexity fun μ c hμ hc => ?_
  obtain ⟨t, ht, hle⟩ := hμ.exists_distributionalCost_le ν hc
  exact (distributionalZeroErrorComplexity_le ht).trans hle

/-- **Zero-error Yao saddle point:** for every function `f : (ι → Bool) → β` on a finite coordinate
domain `ι` (with arbitrary codomain `β`), there exist a zero-error randomized decision tree `μ*`
and an input distribution `ν*` attaining the common minimax value
`R₀(f) = D̄^{ν*}_0(f)`. -/
theorem exists_zeroError_saddlePoint (f : (ι → Bool) → β) :
    ∃ (μ : RandomizedDecisionTree ι β) (ν : StdSimplex ℝ (ι → Bool)),
      μ.Computes 0 f ∧
      (∀ x, μ.expectedCost x ≤ distributionalZeroErrorComplexity f ν) ∧
      zeroErrorComplexity f = distributionalZeroErrorComplexity f ν := by
  classical
  have := Fintype.ofFinite ι
  have : Finite (Set.range f) := Set.finite_range f
  let T₀ := {t : {t : DecisionTree ι (Set.range f) // t.depth ≤ Fintype.card ι} //
    (t.1.map Subtype.val).Computes f}
  have : Finite T₀ := by
    have := finite_decisionTree_depth_le (ι := ι) (γ := Set.range f) (Fintype.card ι)
    exact Subtype.finite
  have := Fintype.ofFinite T₀
  obtain ⟨t₀, ht₀, _⟩ := DecisionTree.exists_computes f
  let p₀ := pruneAux (fun _ => none) t₀
  have hp₀_comp : p₀.Computes f := fun x =>
    (eval_pruneAux t₀ (fun _ => none) (fun _ _ h => by cases h)).trans (ht₀ x)
  have hp₀_leaves : AllLeaves (· ∈ Set.range f) p₀ :=
    allLeaves_mono (fun _ ⟨x, _, hev⟩ => ⟨x, (ht₀ x).symm.trans hev⟩)
      (allLeaves_pruneAux t₀ (fun _ => none))
  have hp₀_depth : p₀.depth ≤ Fintype.card ι := by
    simpa [p₀] using depth_pruneAux_le t₀ (fun _ => none)
  have : Nonempty T₀ :=
    ⟨⟨⟨liftLeaves p₀ hp₀_leaves, by rwa [depth_liftLeaves]⟩, by
      rwa [map_liftLeaves]⟩⟩
  let M : T₀ → (ι → Bool) → ℝ := fun t x => ((t.1.1.map Subtype.val).cost x : ℝ)
  obtain ⟨v, ⟨p, hp⟩, ν, hν⟩ := Probability.exists_isMinimaxValue M
  let μstar : RandomizedDecisionTree ι β := p.map fun t : T₀ => t.1.1.map Subtype.val
  have hμstar_comp : μstar.Computes 0 f := by
    rw [computes_zero_iff]
    intro t ht
    obtain ⟨t', _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact t'.2
  have hμstar_cost : ∀ x, μstar.expectedCost x ≤ v := by
    intro x
    dsimp only [μstar]
    rw [expectedCost_map, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    exact hp x
  have hv_le : v ≤ distributionalZeroErrorComplexity f ν := by
    refine le_distributionalZeroErrorComplexity fun t ht => ?_
    let pt := pruneAux (fun _ => none) t
    have hpt_leaves : AllLeaves (· ∈ Set.range f) pt :=
      allLeaves_mono (fun _ ⟨x, _, hev⟩ => ⟨x, (ht x).symm.trans hev⟩)
        (allLeaves_pruneAux t (fun _ => none))
    have hpt_comp : pt.Computes f := fun x =>
      (eval_pruneAux t (fun _ => none) (fun _ _ h => by cases h)).trans (ht x)
    have hpt_depth : pt.depth ≤ Fintype.card ι := by
      simpa [pt] using depth_pruneAux_le t (fun _ => none)
    let t' : T₀ := ⟨⟨liftLeaves pt hpt_leaves, by rwa [depth_liftLeaves]⟩,
      by rwa [map_liftLeaves]⟩
    have hv_t' : v ≤ pt.distributionalCost ν := by
      have h := hν t'
      rw [DecisionTree.distributionalCost_eq_sum, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      simpa only [M, t', map_liftLeaves] using h
    exact hv_t'.trans (DecisionTree.distributionalCost_mono
      (fun x => cost_pruneAux_le t (fun _ => none) (fun _ _ h => by cases h)) ν)
  have hR_le_v : zeroErrorComplexity f ≤ v := zeroErrorComplexity_le hμstar_comp hμstar_cost
  have hD_le_R : distributionalZeroErrorComplexity f ν ≤ zeroErrorComplexity f :=
    distributionalZeroErrorComplexity_le_zeroErrorComplexity f ν
  have heq : v = distributionalZeroErrorComplexity f ν := le_antisymm hv_le (hD_le_R.trans hR_le_v)
  exact ⟨μstar, ν, hμstar_comp, fun x => (hμstar_cost x).trans heq.le,
    le_antisymm (hR_le_v.trans heq.le) hD_le_R⟩

/-- **Yao's minimax theorem for zero-error expected query complexity:**
`R₀(f) = ⨆ ν : StdSimplex ℝ (ι → Bool), D̄^ν_0(f)` for every function `f : (ι → Bool) → β` on a
finite coordinate domain `ι`. -/
theorem zeroErrorComplexity_eq_iSup_distributionalZeroErrorComplexity (f : (ι → Bool) → β) :
    zeroErrorComplexity f =
      ⨆ ν : StdSimplex ℝ (ι → Bool), distributionalZeroErrorComplexity f ν := by
  have hbdd : BddAbove (Set.range fun ν : StdSimplex ℝ (ι → Bool) =>
      distributionalZeroErrorComplexity f ν) :=
    ⟨zeroErrorComplexity f, fun _ ⟨ν, hν⟩ =>
      hν ▸ distributionalZeroErrorComplexity_le_zeroErrorComplexity f ν⟩
  obtain ⟨_, ν, _, _, heq⟩ := exists_zeroError_saddlePoint f
  exact le_antisymm (heq.le.trans (le_ciSup hbdd ν))
    (ciSup_le fun ν' => distributionalZeroErrorComplexity_le_zeroErrorComplexity f ν')

end QueryComplexity

end Cslib
