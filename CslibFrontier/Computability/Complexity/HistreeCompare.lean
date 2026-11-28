/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.HistreeOrder
import Mathlib.Tactic.Linarith

/-!
# Fast `O(m)`-Query Comparator for Post-Order GGM History Trees

This module defines the `O(m)`-query algorithmic comparator `compareHistree` on succinct
partially-assigned GGM history trees (`CslibFrontier.Complexity.HistreeWit`) and proves its exact
equivalence with the exponential-length post-order node-rank preorder `histreeSpecLT`, all under
standard Lean axioms.

Given two valid witnesses `π₁` and `π₂` with halting nodes `u₁ ≤_{post} u₂`, `compareOrdered`
scans shared active left siblings up to `d = lcpLen u₁ u₂`, walks once along `u₁` below `d` while
generating `π₂`'s labels via `F`, checks the two children of `u₁`, and descends from the first
disagreeing maximal subtree root to the first collision or disagreeing leaf (`descendDisagree`),
evaluating `F` at most `4m` times in total.

## Main definitions

* `CslibFrontier.Complexity.descendStep`, `CslibFrontier.Complexity.descendDisagree`: downward
  descent from a disagreeing subtree root to the exact first post-order disagreement.
* `CslibFrontier.Complexity.findFirstActiveDiffAux`, `CslibFrontier.Complexity.findFirstActiveDiff`:
  common-prefix scan over shared active left-sibling labels.
* `CslibFrontier.Complexity.walkDisagreeAux`: single downward walk along `π₁.node` comparing left
  siblings against `π₂`.
* `CslibFrontier.Complexity.compareOrdered`, `CslibFrontier.Complexity.compareHistree`: `O(m)`-query
  comparator on `HistreeWit`.

## Main results

* `CslibFrontier.Complexity.compareHistree_spec`,
  `CslibFrontier.Complexity.compareHistree_eq_lt_iff`,
  `CslibFrontier.Complexity.compareHistree_eq_gt_iff`,
  `CslibFrontier.Complexity.compareHistree_eq_eq_iff`: exact equivalence between `compareHistree`
  and `histreeSpecLT`.
* `CslibFrontier.Complexity.compareHistree_swap`: antisymmetry of `compareHistree`.
* `CslibFrontier.Complexity.compareHistree_canonWit_ne_gt`: `canonWit m F` is a global minimum of
  `compareHistree`, and any tied witness carries the same canonical avoiding child pair.

-/

namespace CslibFrontier.Complexity

public section

/-! ### Fast `O(m)`-query algorithmic comparator `compareHistree` -/

/-- One step of descending from a disagreeing subtree root `(v, x₁, x₂)` toward the first
post-order disagreement inside that subtree. `done = some true` means `π₁ < π₂`; `some false`
means `π₂ < π₁`. -/
@[expose] def descendStep (m : ℕ) (F : List Bool → List Bool)
    (st : List Bool × List Bool × List Bool × Option Bool) :
    List Bool × List Bool × List Bool × Option Bool :=
  let v := st.1
  let x₁ := st.2.1
  let x₂ := st.2.2.1
  let done := st.2.2.2
  match done with
  | some _ => st
  | none =>
    if v.length < m then
      let out₁ := F x₁
      let out₂ := F x₂
      let l₁ := out₁.take m
      let r₁ := out₁.drop m
      let l₂ := out₂.take m
      let r₂ := out₂.drop m
      if l₁ ≠ l₂ then (v ++ [false], l₁, l₂, none)
      else if r₁ ≠ r₂ then (v ++ [true], r₁, r₂, none)
      else (v, x₁, x₂, some (lexLT x₁ x₂))
    else st

/-- Resolve a disagreement `a₁ ≠ a₂` at subtree root `r` (`r.length ≤ m`) in at most `m - r.length`
descent steps plus at most one leaf target evaluation. Returns `true` iff `π₁ < π₂`. -/
@[expose] def descendDisagree (m : ℕ) (F : List Bool → List Bool)
    (r a₁ a₂ : List Bool) : Bool :=
  let st := (descendStep m F)^[m - r.length] (r, a₁, a₂, none)
  match st.2.2.2 with
  | some b => b
  | none =>
    let t := diagLeaf m F st.1
    if st.2.1 = t then true
    else if st.2.2.1 = t then false
    else lexLT st.2.1 st.2.2.1

/-- Pass 1: find the first index `i < d` where `u[i] = true` and `zs₁[i] ≠ zs₂[i]`. -/
@[expose] def findFirstActiveDiffAux (u : List Bool) (zs₁ zs₂ : List (List Bool)) :
    ℕ → ℕ → Option (ℕ × List Bool × List Bool)
  | _, 0 => none
  | i, k + 1 =>
    if u.getD i false && decide (zs₁.getD i [] ≠ zs₂.getD i []) then
      some (i, zs₁.getD i [], zs₂.getD i [])
    else
      findFirstActiveDiffAux u zs₁ zs₂ (i + 1) k

/-- First disagreeing active left-sibling index `< d`. -/
@[expose] def findFirstActiveDiff (u : List Bool) (d : ℕ) (zs₁ zs₂ : List (List Bool)) :
    Option (ℕ × List Bool × List Bool) :=
  findFirstActiveDiffAux u zs₁ zs₂ 0 d

/-- Pass 2: walk from depth `i` for `rem` steps along `u₁`, generating `π₂`'s labels via `F` from
`c` and recording the first disagreeing active left sibling of `π₁`. -/
@[expose] def walkDisagreeAux (m : ℕ) (F : List Bool → List Bool)
    (u₁ : List Bool) (zs₁ : List (List Bool)) :
    ℕ → ℕ → List Bool → Option (List Bool × List Bool × List Bool) →
    List Bool × Option (List Bool × List Bool × List Bool)
  | _, 0, c, found => (c, found)
  | i, rem + 1, c, found =>
    match found with
    | some _ => (c, found)
    | none =>
      let out := F c
      let c₀ := out.take m
      let c₁ := out.drop m
      if u₁.getD i false then
        let z := zs₁.getD i []
        if z ≠ c₀ then
          walkDisagreeAux m F u₁ zs₁ (i + 1) rem c₁ (some (u₁.take i ++ [false], z, c₀))
        else
          walkDisagreeAux m F u₁ zs₁ (i + 1) rem c₁ none
      else
        walkDisagreeAux m F u₁ zs₁ (i + 1) rem c₀ none

/-- Ordered comparison for `π₁.node ≤_{post} π₂.node` (i.e., `postOrderLT π₂.node π₁.node = false`).
Returns `.lt` (`π₁ < π₂`), `.eq`, or `.gt` (`π₂ < π₁`). -/
@[expose] def compareOrdered (m : ℕ) (F : List Bool → List Bool)
    (π₁ π₂ : HistreeWit) : Ordering :=
  let d := lcpLen π₁.node π₂.node
  match findFirstActiveDiff π₁.node d π₁.leftLabels π₂.leftLabels with
  | some (i, a₁, a₂) =>
    if descendDisagree m F (π₁.node.take i ++ [false]) a₁ a₂ then .lt else .gt
  | none =>
    if π₁.node = π₂.node then
      if π₁.leftChild ≠ π₂.leftChild then
        if descendDisagree m F (π₁.node ++ [false]) π₁.leftChild π₂.leftChild then .lt else .gt
      else if π₁.rightChild ≠ π₂.rightChild then
        if descendDisagree m F (π₁.node ++ [true]) π₁.rightChild π₂.rightChild then .lt else .gt
      else .eq
    else
      if d = π₂.node.length && π₁.node.getD d false &&
          decide (π₁.leftLabels.getD d [] ≠ π₂.leftChild) then
        if descendDisagree m F (π₁.node.take d ++ [false])
            (π₁.leftLabels.getD d []) π₂.leftChild then .lt else .gt
      else
        let cInit :=
          if d = π₂.node.length then
            if π₁.node.getD d false then π₂.rightChild else π₂.leftChild
          else
            π₂.leftLabels.getD d []
        let res := walkDisagreeAux m F π₁.node π₁.leftLabels
          (d + 1) (π₁.node.length - (d + 1)) cInit none
        match res.2 with
        | some (r, a₁, a₂) => if descendDisagree m F r a₁ a₂ then .lt else .gt
        | none =>
          let out := F res.1
          let c₀ := out.take m
          let c₁ := out.drop m
          if π₁.leftChild ≠ c₀ then
            if descendDisagree m F (π₁.node ++ [false]) π₁.leftChild c₀ then .lt else .gt
          else if π₁.rightChild ≠ c₁ then
            if descendDisagree m F (π₁.node ++ [true]) π₁.rightChild c₁ then .lt else .gt
          else .gt

/-- Algorithmic `O(m)`-query comparator on succinct `HistreeWit`s. -/
@[expose] def compareHistree (m : ℕ) (F : List Bool → List Bool)
    (π₁ π₂ : HistreeWit) : Ordering :=
  if postOrderLT π₂.node π₁.node then
    (compareOrdered m F π₂ π₁).swap
  else
    compareOrdered m F π₁ π₂

@[simp] theorem findFirstActiveDiff_zero (u : List Bool) (zs₁ zs₂ : List (List Bool)) :
    findFirstActiveDiff u 0 zs₁ zs₂ = none := rfl

@[simp] theorem walkDisagreeAux_zero (m : ℕ) (F : List Bool → List Bool)
    (u₁ : List Bool) (zs₁ : List (List Bool)) (i : ℕ) (c : List Bool)
    (found : Option (List Bool × List Bool × List Bool)) :
    walkDisagreeAux m F u₁ zs₁ i 0 c found = (c, found) := rfl

@[simp] theorem descendStep_some (m : ℕ) (F : List Bool → List Bool)
    (v x₁ x₂ : List Bool) (b : Bool) :
    descendStep m F (v, x₁, x₂, some b) = (v, x₁, x₂, some b) := rfl

/-- Public specification of `findFirstActiveDiff`: returns the smallest index `j < d` where
`u.getD j false = true` and `zs₁.getD j [] ≠ zs₂.getD j []`, or `none` if no such index exists. -/
theorem findFirstActiveDiff_spec (u : List Bool) (d : ℕ) (zs₁ zs₂ : List (List Bool)) :
    match findFirstActiveDiff u d zs₁ zs₂ with
    | some (j, a₁, a₂) =>
      j < d ∧ u.getD j false = true ∧ a₁ = zs₁.getD j [] ∧ a₂ = zs₂.getD j [] ∧ a₁ ≠ a₂ ∧
      ∀ t, t < j → u.getD t false = true → zs₁.getD t [] = zs₂.getD t []
    | none =>
      ∀ t, t < d → u.getD t false = true → zs₁.getD t [] = zs₂.getD t [] := by
  have h : ∀ k i,
      match findFirstActiveDiffAux u zs₁ zs₂ i k with
      | some (j, a₁, a₂) =>
        i ≤ j ∧ j < i + k ∧ u.getD j false = true ∧
        a₁ = zs₁.getD j [] ∧ a₂ = zs₂.getD j [] ∧ a₁ ≠ a₂ ∧
        ∀ t, i ≤ t → t < j → u.getD t false = true → zs₁.getD t [] = zs₂.getD t []
      | none =>
        ∀ t, i ≤ t → t < i + k → u.getD t false = true → zs₁.getD t [] = zs₂.getD t [] := by
    intro k
    induction k with
    | zero => intro i t ht1 ht2; omega
    | succ k ih =>
      intro i
      simp only [findFirstActiveDiffAux]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨le_rfl, by omega, hcond.1, rfl, rfl, hcond.2, fun t h1 h2 => by omega⟩
      · have hrec := ih (i + 1)
        cases hres : findFirstActiveDiffAux u zs₁ zs₂ (i + 1) k with
        | some val =>
          rcases val with ⟨j, a₁, a₂⟩
          rw [hres] at hrec
          rcases hrec with ⟨hj1, hj2, hju, ha1, ha2, hne, hall⟩
          refine ⟨by omega, by omega, hju, ha1, ha2, hne, fun t ht1 ht2 htu => ?_⟩
          by_cases hti : t = i
          · subst hti
            simp only [htu, Bool.true_and, decide_eq_true_eq, not_not] at hcond
            exact hcond
          · exact hall t (by omega) ht2 htu
        | none =>
          rw [hres] at hrec
          intro t ht1 ht2 htu
          by_cases hti : t = i
          · subst hti
            simp only [htu, Bool.true_and, decide_eq_true_eq, not_not] at hcond
            exact hcond
          · exact hrec t (by omega) (by omega) htu
  have h0 := h d 0
  dsimp only [findFirstActiveDiff]
  cases hres : findFirstActiveDiffAux u zs₁ zs₂ 0 d with
  | some val =>
    rcases val with ⟨j, a₁, a₂⟩
    rw [hres] at h0
    exact ⟨by omega, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
      fun t ht htu => h0.2.2.2.2.2.2 t (Nat.zero_le t) ht htu⟩
  | none =>
    rw [hres] at h0
    exact fun t ht htu => h0 t (Nat.zero_le t) (by omega) htu

/-! ### Proof of exact equivalence between `compareHistree` and `histreeSpecLT` -/

private lemma nodeRank_eq_on_subtree_of_evalNode_eq {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} {r x : List Bool}
    (h1 : evalNode m F π₁ r = some x) (h2 : evalNode m F π₂ r = some x)
    (p : List Bool) :
    nodeRank m F π₁ (r ++ p) = nodeRank m F π₂ (r ++ p) :=
  nodeRank_eq_of_evalNode_eq (by rw [evalNode_ggmWalk h1 p, evalNode_ggmWalk h2 p])

private lemma postOrderLT_outside_or_subtree {r v : List Bool}
    (h : postOrderLT v r = true) :
    (∃ p, v = r ++ p ∧ p ≠ []) ∨
    (∃ d : ℕ, ∃ hv : d < v.length, ∃ hr : d < r.length,
      d = lcpLen v r ∧ v[d]'hv = false ∧ r[d]'hr = true) := by
  rcases (postOrderLT_iff_prefix_or_diff v r).mp h with ⟨hd, hlen⟩ | ⟨hv, hr, hv0, hr1⟩
  · left
    have htake := take_lcpLen_eq v r
    rw [hd, List.take_length] at htake
    refine ⟨v.drop r.length, ?_, ?_⟩
    · have htd := List.take_append_drop r.length v
      rw [htake] at htd
      exact htd.symm
    · intro hnil; have := List.drop_eq_nil_iff.mp hnil; omega
  · exact Or.inr ⟨lcpLen v r, hv, hr, rfl, hv0, hr1⟩

/-- Every node `v <_{post} r ++ p` either lies strictly outside `r` or equals `r ++ q` with
`q <_{post} p`. -/
private lemma postOrderLT_append_cases {r p v : List Bool}
    (h : postOrderLT v (r ++ p) = true) :
    (postOrderLT v r = true ∧ ¬ r <+: v) ∨ ∃ q, v = r ++ q ∧ postOrderLT q p = true := by
  by_cases hpref : r <+: v
  · rcases hpref with ⟨q, rfl⟩
    right
    refine ⟨q, rfl, ?_⟩
    induction r with
    | nil => simpa using h
    | cons a r ih => exact ih (by simpa only [List.cons_append, postOrderLT_cons_cons_self] using h)
  · left
    refine ⟨?_, hpref⟩
    rcases postOrderLT_outside_or_subtree h with ⟨q, rfl, _⟩ | ⟨d, hv, hrp, hd, hv0, hrp1⟩
    · exact absurd ⟨p ++ q, by simp [List.append_assoc]⟩ hpref
    · have hd_lt_r : d < r.length := by
        by_contra hge
        have hle : r.length ≤ d := not_lt.mp hge
        have htake := take_lcpLen_eq v (r ++ p)
        have htake_r : v.take r.length = (r ++ p).take r.length := by
          have := congrArg (List.take r.length) htake
          simp only [List.take_take,
            Nat.min_eq_left (by omega : r.length ≤ lcpLen v (r ++ p))] at this
          exact this
        rw [List.take_left] at htake_r
        have htd := List.take_append_drop r.length v
        rw [htake_r] at htd
        exact hpref ⟨v.drop r.length, htd⟩
      have hlcp_r : lcpLen v r = d := by
        have : lcpLen (r ++ p) v = lcpLen r v := by
          have hl : lcpLen r v < r.length := by
            by_contra hge
            have hle : r.length ≤ lcpLen r v := not_lt.mp hge
            have htake := take_lcpLen_eq r v
            have htake_r := congrArg (List.take r.length) htake
            simp only [List.take_take, Nat.min_eq_left hle, List.take_length] at htake_r
            have htd := List.take_append_drop r.length v
            rw [← htake_r] at htd
            exact hpref ⟨v.drop r.length, htd⟩
          exact lcpLen_append_left_of_lt hl
        rw [lcpLen_comm, ← this, lcpLen_comm, ← hd]
      rw [postOrderLT_iff_prefix_or_diff]
      right
      have hr1 : r[d]'hd_lt_r = true := by
        have hge : (r ++ p)[d]'hrp = r[d]'hd_lt_r := List.getElem_append_left hd_lt_r
        rwa [hge] at hrp1
      exact ⟨by rwa [hlcp_r], by rwa [hlcp_r], by simpa [hlcp_r] using hv0,
        by simpa [hlcp_r] using hr1⟩

private lemma descendDisagree_spec {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit}
    {r a₁ a₂ : List Bool} (hr : r.length ≤ m)
    (he1 : evalNode m F π₁ r = some a₁) (he2 : evalNode m F π₂ r = some a₂) (hne : a₁ ≠ a₂)
    (hpre_out : ∀ v : List Bool, v.length ≤ m → postOrderLT v r = true → ¬ r <+: v →
      nodeRank m F π₁ v = nodeRank m F π₂ v) :
    (descendDisagree m F r a₁ a₂ = true → histreeSpecLT m F π₁ π₂) ∧
    (descendDisagree m F r a₁ a₂ = false → histreeSpecLT m F π₂ π₁) := by
  have hinv : ∀ k ≤ m - r.length,
      let st := (descendStep m F)^[k] (r, a₁, a₂, none)
      match st.2.2.2 with
      | some b => (b = true → histreeSpecLT m F π₁ π₂) ∧ (b = false → histreeSpecLT m F π₂ π₁)
      | none =>
        st.1.length = r.length + k ∧
        evalNode m F π₁ st.1 = some st.2.1 ∧
        evalNode m F π₂ st.1 = some st.2.2.1 ∧
        st.2.1 ≠ st.2.2.1 ∧
        ∀ v : List Bool, v.length ≤ m → postOrderLT v st.1 = true → ¬ st.1 <+: v →
          nodeRank m F π₁ v = nodeRank m F π₂ v := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp, he1, he2, hne, hpre_out⟩
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      have ihk := ih (by omega)
      rcases hst : (descendStep m F)^[k] (r, a₁, a₂, none) with ⟨v, x₁, x₂, done⟩
      rw [hst] at ihk
      dsimp only at ihk
      cases done with
      | some b => exact ihk
      | none =>
        rcases ihk with ⟨hvlen, hv1, hv2, hvne, hvpre⟩
        have hvlt : v.length < m := by omega
        simp only [descendStep, hvlt, ↓reduceIte]
        set l₁ := (F x₁).take m
        set r₁ := (F x₁).drop m
        set l₂ := (F x₂).take m
        set r₂ := (F x₂).drop m
        have hl1 : evalNode m F π₁ (v ++ [false]) = some l₁ := evalNode_append_bool hv1 false
        have hl2 : evalNode m F π₂ (v ++ [false]) = some l₂ := evalNode_append_bool hv2 false
        have hr1 : evalNode m F π₁ (v ++ [true]) = some r₁ := evalNode_append_bool hv1 true
        have hr2 : evalNode m F π₂ (v ++ [true]) = some r₂ := evalNode_append_bool hv2 true
        split_ifs with hL hR
        · refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
            hl1, hl2, hL, fun w hw hlt hnp => ?_⟩
          rcases postOrderLT_append_cases hlt with ⟨h1', h2'⟩ | ⟨q, rfl, hq⟩
          · exact hvpre w hw h1' h2'
          · exfalso
            cases q with
            | nil => simp at hq
            | cons c q' =>
              cases c
              · exact hnp ⟨q', by simp⟩
              · simp at hq
        · push Not at hL
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
            hr1, hr2, hR, fun w hw hlt hnp => ?_⟩
          rcases postOrderLT_append_cases hlt with ⟨h1', h2'⟩ | ⟨q, rfl, hq⟩
          · exact hvpre w hw h1' h2'
          · cases q with
            | nil => simp at hq
            | cons c q' =>
              cases c
              · have heq_app : v ++ false :: q' = (v ++ [false]) ++ q' := by simp
                rw [heq_app]
                exact nodeRank_eq_on_subtree_of_evalNode_eq hl1 (hL ▸ hl2) q'
              · exact absurd ⟨q', by simp⟩ hnp
        · push Not at hL hR
          have hpre_v : ∀ w : List Bool, w.length ≤ m → postOrderLT w v = true →
              nodeRank m F π₁ w = nodeRank m F π₂ w := by
            intro w hw hlt
            by_cases hpref : v <+: w
            · rcases hpref with ⟨q, rfl⟩
              cases q with
              | nil => simp at hlt
              | cons c q' =>
                cases c
                · have : v ++ false :: q' = (v ++ [false]) ++ q' := by simp
                  rw [this]
                  exact nodeRank_eq_on_subtree_of_evalNode_eq hl1 (hL ▸ hl2) q'
                · have : v ++ true :: q' = (v ++ [true]) ++ q' := by simp
                  rw [this]
                  exact nodeRank_eq_on_subtree_of_evalNode_eq hr1 (hR ▸ hr2) q'
            · exact hvpre w hw hlt hpref
          have hv_ne_m : v.length ≠ m := ne_of_lt hvlt
          constructor
          · intro hlex
            exact ⟨v, hvlt.le, hpre_v, nodeRankLT_of_internal_some_some hv_ne_m hv1 hv2 hlex⟩
          · intro hlex
            rcases lexLT_trichotomy x₁ x₂ with hlt' | heq' | hgt'
            · rw [hlt'] at hlex; simp at hlex
            · exact absurd heq' hvne
            · exact ⟨v, hvlt.le, fun w hw hlt => (hpre_v w hw hlt).symm,
                nodeRankLT_of_internal_some_some hv_ne_m hv2 hv1 hgt'⟩
  have hfinal := hinv (m - r.length) le_rfl
  unfold descendDisagree
  rcases hst : (descendStep m F)^[m - r.length] (r, a₁, a₂, none) with ⟨v, x₁, x₂, done⟩
  rw [hst] at hfinal
  dsimp only at hfinal
  dsimp only
  cases done with
  | some b => exact hfinal
  | none =>
    rcases hfinal with ⟨hvlen, hv1, hv2, hvne, hvpre⟩
    have hveq : v.length = m := by omega
    have hpre_v : ∀ w : List Bool, w.length ≤ m → postOrderLT w v = true →
        nodeRank m F π₁ w = nodeRank m F π₂ w := by
      intro w hw hlt
      apply hvpre w hw hlt
      rintro ⟨q, rfl⟩
      cases q with
      | nil => simp at hlt
      | cons _ _ => simp at hw; omega
    set t := diagLeaf m F v
    constructor
    · intro hb
      by_cases h1t : x₁ = t
      · have h2ne : x₂ ≠ t := fun h => hvne (h1t.trans h.symm)
        exact ⟨v, hveq.le, hpre_v, nodeRankLT_of_leaf_match_mismatch hveq hv1 hv2 h1t h2ne⟩
      · by_cases h2t : x₂ = t
        · simp [t, h1t, h2t] at hb
        · simp only [t, h1t, h2t, ↓reduceIte] at hb
          exact ⟨v, hveq.le, hpre_v,
            nodeRankLT_of_leaf_mismatch_mismatch hveq hv1 hv2 h1t h2t hb⟩
    · intro hb
      by_cases h1t : x₁ = t
      · simp [t, h1t] at hb
      · by_cases h2t : x₂ = t
        · exact ⟨v, hveq.le, fun w hw hlt => (hpre_v w hw hlt).symm,
            nodeRankLT_of_leaf_match_mismatch hveq hv2 hv1 h2t h1t⟩
        · simp only [t, h1t, h2t, ↓reduceIte] at hb
          rcases lexLT_trichotomy x₁ x₂ with hlt' | heq' | hgt'
          · rw [hlt'] at hb; simp at hb
          · exact absurd heq' hvne
          · exact ⟨v, hveq.le, fun w hw hlt => (hpre_v w hw hlt).symm,
              nodeRankLT_of_leaf_mismatch_mismatch hveq hv2 hv1 h2t h1t hgt'⟩

private lemma findFirstActiveDiffAux_spec (u : List Bool) (zs₁ zs₂ : List (List Bool)) :
    ∀ k i,
      match findFirstActiveDiffAux u zs₁ zs₂ i k with
      | some (j, a₁, a₂) =>
        i ≤ j ∧ j < i + k ∧ u.getD j false = true ∧
        a₁ = zs₁.getD j [] ∧ a₂ = zs₂.getD j [] ∧ a₁ ≠ a₂ ∧
        ∀ t, i ≤ t → t < j → u.getD t false = true → zs₁.getD t [] = zs₂.getD t []
      | none =>
        ∀ t, i ≤ t → t < i + k → u.getD t false = true → zs₁.getD t [] = zs₂.getD t [] := by
  intro k
  induction k with
  | zero =>
    intro i; simp only [findFirstActiveDiffAux]; intro t h1 h2; omega
  | succ k ih =>
    intro i
    simp only [findFirstActiveDiffAux]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨le_rfl, by omega, hcond.1, rfl, rfl, hcond.2, fun t h1 h2 => by omega⟩
    · have hrec := ih (i + 1)
      have hcur : u.getD i false = true → zs₁.getD i [] = zs₂.getD i [] := by
        intro hu
        by_contra hne
        exact hcond (by simp only [hu, hne, ne_eq, not_false_eq_true, decide_true, Bool.and_self])
      cases hres : findFirstActiveDiffAux u zs₁ zs₂ (i + 1) k with
      | none =>
        rw [hres] at hrec
        intro t ht1 ht2 hut
        by_cases hti : t = i
        · subst hti; exact hcur hut
        · exact hrec t (by omega) (by omega) hut
      | some val =>
        rcases val with ⟨j, a₁, a₂⟩
        rw [hres] at hrec
        rcases hrec with ⟨hj1, hj2, hju, ha1, ha2, hne, hall⟩
        refine ⟨by omega, by omega, hju, ha1, ha2, hne, fun t ht1 ht2 hut => ?_⟩
        by_cases hti : t = i
        · subst hti; exact hcur hut
        · exact hall t (by omega) ht2 hut

private lemma walkDisagreeAux_spec {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit} :
    ∀ rem i c,
      i + rem ≤ π₁.node.length →
      evalNode m F π₂ (π₁.node.take i) = some c →
      match (walkDisagreeAux m F π₁.node π₁.leftLabels i rem c none).2 with
      | some (r, a₁, a₂) =>
        ∃ j, i ≤ j ∧ j < i + rem ∧ ∃ hj : j < π₁.node.length,
          π₁.node[j]'hj = true ∧ r = π₁.node.take j ++ [false] ∧
          a₁ = π₁.leftLabels.getD j [] ∧ evalNode m F π₂ r = some a₂ ∧ a₁ ≠ a₂ ∧
          ∀ t, i ≤ t → t < j → ∀ ht : t < π₁.node.length, π₁.node[t]'ht = true →
            evalNode m F π₂ (π₁.node.take t ++ [false]) = some (π₁.leftLabels.getD t [])
      | none =>
        evalNode m F π₂ (π₁.node.take (i + rem)) =
          some (walkDisagreeAux m F π₁.node π₁.leftLabels i rem c none).1 ∧
        ∀ t, i ≤ t → t < i + rem → ∀ ht : t < π₁.node.length, π₁.node[t]'ht = true →
          evalNode m F π₂ (π₁.node.take t ++ [false]) = some (π₁.leftLabels.getD t []) := by
  intro rem
  induction rem with
  | zero =>
    intro i c _ hc
    simp only [walkDisagreeAux, Nat.add_zero]
    exact ⟨hc, fun t h1 h2 => by omega⟩
  | succ rem ih =>
    intro i c hrem hc
    have hilt : i < π₁.node.length := by omega
    have hget : π₁.node.getD i false = π₁.node[i]'hilt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
    have hc0 : evalNode m F π₂ (π₁.node.take i ++ [false]) = some ((F c).take m) :=
      evalNode_append_bool hc false
    have hc1 : evalNode m F π₂ (π₁.node.take i ++ [true]) = some ((F c).drop m) :=
      evalNode_append_bool hc true
    have htake_succ : π₁.node.take (i + 1) = π₁.node.take i ++ [π₁.node[i]'hilt] :=
      List.take_succ_eq_append_getElem hilt
    have hwalk_some : ∀ k a b p,
        (walkDisagreeAux m F π₁.node π₁.leftLabels a k b (some p)).2 = some p := by
      intro k; cases k <;> simp [walkDisagreeAux]
    simp only [walkDisagreeAux, hget]
    cases hbit : π₁.node[i]'hilt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnext : evalNode m F π₂ (π₁.node.take (i + 1)) = some ((F c).take m) := by
        rw [htake_succ, hbit]; exact hc0
      have hrec := ih (i + 1) ((F c).take m) (by omega) hnext
      cases hres :
          (walkDisagreeAux m F π₁.node π₁.leftLabels (i + 1) rem ((F c).take m) none).2 with
      | none =>
        rw [hres] at hrec
        refine ⟨by simpa [show i + (rem + 1) = i + 1 + rem by omega] using hrec.1,
          fun t ht1 ht2 ht htb => ?_⟩
        by_cases hti : t = i
        · subst hti; rw [hbit] at htb; exact Bool.noConfusion htb
        · exact hrec.2 t (by omega) (by omega) ht htb
      | some val =>
        rcases val with ⟨r, a₁, a₂⟩
        rw [hres] at hrec
        rcases hrec with ⟨j, hj1, hj2, hj, hjb, hr, ha1, hev2, hne, hall⟩
        refine ⟨j, by omega, by omega, hj, hjb, hr, ha1, hev2, hne, fun t ht1 ht2 ht htb => ?_⟩
        by_cases hti : t = i
        · subst hti; rw [hbit] at htb; exact Bool.noConfusion htb
        · exact hall t (by omega) ht2 ht htb
    · simp only [↓reduceIte]
      by_cases hne : π₁.leftLabels.getD i [] ≠ (F c).take m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
        rw [hwalk_some rem (i + 1) ((F c).drop m)
          (π₁.node.take i ++ [false], π₁.leftLabels.getD i [], (F c).take m)]
        exact ⟨i, le_rfl, by omega, hilt, hbit, rfl, rfl, hc0, hne, fun t h1 h2 => by omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
        push Not at hne
        have hnext : evalNode m F π₂ (π₁.node.take (i + 1)) = some ((F c).drop m) := by
          rw [htake_succ, hbit]; exact hc1
        have hrec := ih (i + 1) ((F c).drop m) (by omega) hnext
        cases hres :
            (walkDisagreeAux m F π₁.node π₁.leftLabels (i + 1) rem ((F c).drop m) none).2 with
        | none =>
          rw [hres] at hrec
          refine ⟨by simpa [show i + (rem + 1) = i + 1 + rem by omega] using hrec.1,
            fun t ht1 ht2 ht htb => ?_⟩
          by_cases hti : t = i
          · subst hti; rw [hc0, hne]
          · exact hrec.2 t (by omega) (by omega) ht htb
        | some val =>
          rcases val with ⟨r, a₁, a₂⟩
          rw [hres] at hrec
          rcases hrec with ⟨j, hj1, hj2, hj, hjb, hr, ha1, hev2, hne', hall⟩
          refine ⟨j, by omega, by omega, hj, hjb, hr, ha1, hev2, hne', fun t ht1 ht2 ht htb => ?_⟩
          by_cases hti : t = i
          · subst hti; rw [hc0, hne]
          · exact hall t (by omega) ht2 ht htb

private lemma node_lt_partition {u v : List Bool} (hlt : postOrderLT v u = true) :
    (∃ t : ℕ, ∃ ht : t < u.length, u[t]'ht = true ∧ (u.take t ++ [false]) <+: v) ∨
    (u ++ [false]) <+: v ∨ (u ++ [true]) <+: v := by
  rcases (postOrderLT_iff_prefix_or_diff v u).mp hlt with ⟨hd, hlen⟩ | ⟨hv, hu, hv0, hu1⟩
  · right
    have htake := take_lcpLen_eq v u
    rw [hd, List.take_length] at htake
    cases hdrop : v.drop u.length with
    | nil =>
      have := List.drop_eq_nil_iff.mp hdrop; omega
    | cons b rest =>
      have hveq : v = (u ++ [b]) ++ rest := by
        have := List.take_append_drop u.length v
        rw [htake, hdrop] at this; simpa [List.append_assoc] using this.symm
      cases b
      · left; exact ⟨rest, hveq.symm⟩
      · right; exact ⟨rest, hveq.symm⟩
  · left
    set t := lcpLen v u
    have htake := take_lcpLen_eq v u
    refine ⟨t, hu, hu1, v.drop (t + 1), ?_⟩
    have h1 : v.take (t + 1) = v.take t ++ [v[t]'hv] := List.take_succ_eq_append_getElem hv
    have h2 := List.take_append_drop (t + 1) v
    rw [h1, htake, hv0] at h2
    exact h2

private lemma outside_leftSibling_lt {u v : List Bool} {j : ℕ} (hj : j < u.length)
    (hlt : postOrderLT v (u.take j ++ [false]) = true)
    (hnp : ¬ (u.take j ++ [false]) <+: v) :
    ∃ t : ℕ, ∃ ht : t < j, u[t]'(ht.trans hj) = true ∧ (u.take t ++ [false]) <+: v := by
  rcases postOrderLT_outside_or_subtree hlt with ⟨p, rfl, _⟩ | ⟨t, hv, hr, hd, hv0, hr1⟩
  · exact absurd ⟨p, rfl⟩ hnp
  · have hlenr : (u.take j ++ [false]).length = j + 1 := by simp; omega
    have htj : t < j := by
      by_contra hge
      have hteq : t = j := by omega
      have hge' : (u.take j).length ≤ t := by simp; omega
      have hget : (u.take j ++ [false])[t]'hr = false := by
        subst hteq
        rw [List.getElem_append_right hge']
        simp [Nat.min_eq_left hj.le]
      rw [hget] at hr1; exact Bool.noConfusion hr1
    have hut : u[t]'(htj.trans hj) = true := by
      have hget : (u.take j ++ [false])[t]'hr = u[t]'(htj.trans hj) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      rwa [hget] at hr1
    have htake := take_lcpLen_eq v (u.take j ++ [false])
    rw [← hd] at htake
    have htake_u : (u.take j ++ [false]).take t = u.take t := by
      rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left htj.le]
    rw [htake_u] at htake
    refine ⟨t, htj, hut, v.drop (t + 1), ?_⟩
    have h1 : v.take (t + 1) = v.take t ++ [v[t]'hv] := List.take_succ_eq_append_getElem hv
    have h2 := List.take_append_drop (t + 1) v
    rw [h1, htake, hv0] at h2
    exact h2

private lemma outside_leftChild_lt {u v : List Bool}
    (hlt : postOrderLT v (u ++ [false]) = true) (hnp : ¬ (u ++ [false]) <+: v) :
    ∃ t : ℕ, ∃ ht : t < u.length, u[t]'ht = true ∧ (u.take t ++ [false]) <+: v := by
  rcases postOrderLT_outside_or_subtree hlt with ⟨p, rfl, _⟩ | ⟨t, hv, hr, hd, hv0, hr1⟩
  · exact absurd ⟨p, rfl⟩ hnp
  · have htu : t < u.length := by
      by_contra hge
      have hteq : t = u.length := by simp at hr; omega
      have hget : (u ++ [false])[t]'hr = false := by
        subst hteq; rw [List.getElem_append_right le_rfl]; simp
      rw [hget] at hr1; exact Bool.noConfusion hr1
    have hut : u[t]'htu = true := by
      rwa [List.getElem_append_left htu] at hr1
    have htake := take_lcpLen_eq v (u ++ [false])
    rw [← hd, List.take_append_of_le_length htu.le] at htake
    refine ⟨t, htu, hut, v.drop (t + 1), ?_⟩
    have h1 : v.take (t + 1) = v.take t ++ [v[t]'hv] := List.take_succ_eq_append_getElem hv
    have h2 := List.take_append_drop (t + 1) v
    rw [h1, htake, hv0] at h2
    exact h2

private lemma outside_rightChild_lt {u v : List Bool}
    (hlt : postOrderLT v (u ++ [true]) = true) (hnp : ¬ (u ++ [true]) <+: v) :
    (u ++ [false]) <+: v ∨
    ∃ t : ℕ, ∃ ht : t < u.length, u[t]'ht = true ∧ (u.take t ++ [false]) <+: v := by
  rcases postOrderLT_outside_or_subtree hlt with ⟨p, rfl, _⟩ | ⟨t, hv, hr, hd, hv0, hr1⟩
  · exact absurd ⟨p, rfl⟩ hnp
  · by_cases htu : t < u.length
    · right
      have hut : u[t]'htu = true := by
        rwa [List.getElem_append_left htu] at hr1
      have htake := take_lcpLen_eq v (u ++ [true])
      rw [← hd, List.take_append_of_le_length htu.le] at htake
      refine ⟨t, htu, hut, v.drop (t + 1), ?_⟩
      have h1 : v.take (t + 1) = v.take t ++ [v[t]'hv] := List.take_succ_eq_append_getElem hv
      have h2 := List.take_append_drop (t + 1) v
      rw [h1, htake, hv0] at h2
      exact h2
    · left
      have hteq : t = u.length := by simp at hr; omega
      have htake := take_lcpLen_eq v (u ++ [true])
      rw [← hd, hteq, List.take_left] at htake
      refine ⟨v.drop (u.length + 1), ?_⟩
      have h1 : v.take (u.length + 1) = v.take u.length ++ [v[u.length]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have h2 := List.take_append_drop (u.length + 1) v
      rw [h1, htake, show v[u.length]'(by omega) = false by simpa [hteq] using hv0] at h2
      exact h2

private lemma compareOrdered_spec {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m)
    (hle : postOrderLT π₂.node π₁.node = false) :
    match compareOrdered m F π₁ π₂ with
    | .lt => histreeSpecLT m F π₁ π₂
    | .gt => histreeSpecLT m F π₂ π₁
    | .eq => ∀ w : List Bool, w.length ≤ m → nodeRank m F π₁ w = nodeRank m F π₂ w := by
  dsimp only [compareOrdered, findFirstActiveDiff]
  set d := lcpLen π₁.node π₂.node
  have hd1 : d ≤ π₁.node.length := lcpLen_le_left π₁.node π₂.node
  have hd2 : d ≤ π₂.node.length := lcpLen_le_right π₁.node π₂.node
  have htake_d : π₁.node.take d = π₂.node.take d := take_lcpLen_eq π₁.node π₂.node
  have hgetD_eq : ∀ (l : List Bool) (i : ℕ) (hi : i < l.length), l.getD i false = l[i]'hi :=
    fun l i hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hsib_common : ∀ t (ht : t < d), π₁.node[t]'(ht.trans_le hd1) = true →
      π₁.node.take t = π₂.node.take t ∧
      π₂.node[t]'(ht.trans_le hd2) = true ∧
      evalNode m F π₁ (π₁.node.take t ++ [false]) = some (π₁.leftLabels.getD t []) ∧
      evalNode m F π₂ (π₁.node.take t ++ [false]) = some (π₂.leftLabels.getD t []) := by
    intro t ht hbit1
    have htk : π₁.node.take t = π₂.node.take t := by
      have := congrArg (List.take t) htake_d
      simpa [List.take_take, Nat.min_eq_left ht.le] using this
    have hbit2 : π₂.node[t]'(ht.trans_le hd2) = true := by
      have hget := congrArg (fun l => l.getD t false) htake_d
      rw [hgetD_eq _ t (by simp; omega), hgetD_eq _ t (by simp; omega),
        List.getElem_take, List.getElem_take, hbit1] at hget
      exact hget.symm
    exact ⟨htk, hbit2, evalNode_leftSibling (ht.trans_le hd1) hbit1, by
      rw [htk]; exact evalNode_leftSibling (ht.trans_le hd2) hbit2⟩
  have hpass1 := findFirstActiveDiffAux_spec π₁.node π₁.leftLabels π₂.leftLabels d 0
  cases h1res : findFirstActiveDiffAux π₁.node π₁.leftLabels π₂.leftLabels 0 d with
  | some val =>
    rcases val with ⟨i, a₁, a₂⟩
    rw [h1res] at hpass1
    rcases hpass1 with ⟨_, hid, hiu, ha1, ha2, hne, hall⟩
    have hi1 : i < π₁.node.length := (by omega : i < d).trans_le hd1
    have hibit : π₁.node[i]'hi1 = true := by rwa [hgetD_eq _ i hi1] at hiu
    have hsc := hsib_common i (by omega) hibit
    have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
      (r := π₁.node.take i ++ [false]) (a₁ := a₁) (a₂ := a₂) (by simp; have := h1.1; omega)
      (by rw [ha1]; exact hsc.2.2.1) (by rw [ha2]; exact hsc.2.2.2) hne (fun v _ hlt hnp => by
        obtain ⟨t, hti, htb, ⟨q, rfl⟩⟩ := outside_leftSibling_lt hi1 hlt hnp
        have hst := hsib_common t (hti.trans (by omega)) htb
        have heq_z := hall t (Nat.zero_le t) hti (by rwa [hgetD_eq _ t (hti.trans hi1)])
        exact nodeRank_eq_on_subtree_of_evalNode_eq hst.2.2.1 (heq_z ▸ hst.2.2.2) q)
    rcases Bool.eq_false_or_eq_true
        (descendDisagree m F (π₁.node.take i ++ [false]) a₁ a₂) with hdb | hdb
    · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
    · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
  | none =>
    rw [h1res] at hpass1
    have hagree_d : ∀ t (ht : t < d), π₁.node[t]'(ht.trans_le hd1) = true →
        evalNode m F π₁ (π₁.node.take t ++ [false]) =
          evalNode m F π₂ (π₁.node.take t ++ [false]) := by
      intro t ht htb
      have hst := hsib_common t ht htb
      have heq_z := hpass1 t (Nat.zero_le t) (by omega)
        (by rwa [hgetD_eq _ t (ht.trans_le hd1)])
      rw [hst.2.2.1, hst.2.2.2, heq_z]
    by_cases hnode_eq : π₁.node = π₂.node
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnode_eq)]
      have hd_full : d = π₂.node.length := by simp [d, hnode_eq]
      have hagree_sib : ∀ t (ht : t < π₂.node.length), π₂.node[t]'ht = true →
          ∀ q, nodeRank m F π₁ (π₂.node.take t ++ [false] ++ q) =
            nodeRank m F π₂ (π₂.node.take t ++ [false] ++ q) := by
        intro t ht htb q
        have h1' : evalNode m F π₁ (π₂.node.take t ++ [false]) =
            evalNode m F π₂ (π₂.node.take t ++ [false]) := by
          simpa [hnode_eq] using hagree_d t (by omega) (by simpa [hnode_eq] using htb)
        rw [evalNode_leftSibling ht htb] at h1'
        exact nodeRank_eq_on_subtree_of_evalNode_eq h1' (evalNode_leftSibling ht htb) q
      by_cases hlc : π₁.leftChild ≠ π₂.leftChild
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlc)]
        have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
          (r := π₂.node ++ [false]) (a₁ := π₁.leftChild) (a₂ := π₂.leftChild)
          (by simp; have := h2.1; omega)
          (by rw [← hnode_eq]; exact evalNode_leftChild m F π₁)
          (evalNode_leftChild m F π₂) hlc (fun v _ hlt hnp => by
            obtain ⟨t, ht, htb, ⟨q, rfl⟩⟩ := outside_leftChild_lt hlt hnp
            exact hagree_sib t ht htb q)
        rw [hnode_eq]
        rcases Bool.eq_false_or_eq_true
            (descendDisagree m F (π₂.node ++ [false]) π₁.leftChild π₂.leftChild) with hdb | hdb
        · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
        · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlc)]
        push Not at hlc
        by_cases hrc : π₁.rightChild ≠ π₂.rightChild
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hrc)]
          have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
            (r := π₂.node ++ [true]) (a₁ := π₁.rightChild) (a₂ := π₂.rightChild)
            (by simp; have := h2.1; omega)
            (by rw [← hnode_eq]; exact evalNode_rightChild m F π₁)
            (evalNode_rightChild m F π₂) hrc (fun v _ hlt hnp => by
              rcases outside_rightChild_lt hlt hnp with ⟨q, rfl⟩ | ⟨t, ht, htb, ⟨q, rfl⟩⟩
              · exact nodeRank_eq_on_subtree_of_evalNode_eq
                  (by rw [← hnode_eq, evalNode_leftChild, hlc])
                  (evalNode_leftChild m F π₂) q
              · exact hagree_sib t ht htb q)
          rw [hnode_eq]
          rcases Bool.eq_false_or_eq_true
              (descendDisagree m F (π₂.node ++ [true]) π₁.rightChild π₂.rightChild) with hdb | hdb
          · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
          · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hrc)]
          push Not at hrc
          intro w _
          by_cases hlt : postOrderLT w π₂.node = true
          · rcases node_lt_partition hlt with ⟨t, ht, htb, ⟨q, rfl⟩⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
            · exact hagree_sib t ht htb q
            · exact nodeRank_eq_on_subtree_of_evalNode_eq
                (by rw [← hnode_eq, evalNode_leftChild, hlc])
                (evalNode_leftChild m F π₂) q
            · exact nodeRank_eq_on_subtree_of_evalNode_eq
                (by rw [← hnode_eq, evalNode_rightChild, hrc])
                (evalNode_rightChild m F π₂) q
          · have hf : postOrderLT w π₂.node = false := Bool.eq_false_iff.mpr hlt
            exact nodeRank_eq_of_evalNode_eq
              (by rw [evalNode_of_not_lt (by rwa [hnode_eq]), evalNode_of_not_lt hf])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnode_eq)]
      have hlt12 : postOrderLT π₁.node π₂.node = true := by
        rcases postOrderLT_trichotomy π₁.node π₂.node with h | h | h
        · exact h
        · exact absurd h hnode_eq
        · rw [h] at hle; exact Bool.noConfusion hle
      have hdiv : (d = π₂.node.length ∧ π₂.node.length < π₁.node.length) ∨
          ∃ (hu : d < π₁.node.length) (hv : d < π₂.node.length),
            π₁.node[d]'hu = false ∧ π₂.node[d]'hv = true :=
        (postOrderLT_iff_prefix_or_diff π₁.node π₂.node).mp hlt12
      have hd_lt1 : d < π₁.node.length := by
        rcases hdiv with ⟨hd, hlen⟩ | ⟨hu, _, _, _⟩ <;> omega
      have hget_d : π₁.node.getD d false = π₁.node[d]'hd_lt1 := hgetD_eq _ d hd_lt1
      by_cases hmid : d = π₂.node.length ∧ π₁.node[d]'hd_lt1 = true ∧
          π₁.leftLabels.getD d [] ≠ π₂.leftChild
      · rcases hmid with ⟨hd2eq, hbitd, hne_mid⟩
        have hcond_t : (decide (d = π₂.node.length) && π₁.node.getD d false &&
            decide (π₁.leftLabels.getD d [] ≠ π₂.leftChild)) = true := by
          rw [hget_d, hbitd, decide_eq_true hd2eq, decide_eq_true hne_mid]
          rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
        have hev2_d : evalNode m F π₂ (π₁.node.take d ++ [false]) = some π₂.leftChild := by
          rw [htake_d, hd2eq, List.take_length, evalNode_leftChild]
        have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
          (r := π₁.node.take d ++ [false]) (a₁ := π₁.leftLabels.getD d []) (a₂ := π₂.leftChild)
          (by simp; have := h1.1; omega)
          (evalNode_leftSibling hd_lt1 hbitd) hev2_d hne_mid (fun v _ hlt hnp => by
            obtain ⟨t, htd, htb, ⟨q, rfl⟩⟩ := outside_leftSibling_lt hd_lt1 hlt hnp
            have hst := hsib_common t htd htb
            have heq_z := hpass1 t (Nat.zero_le t) (by omega)
              (by rwa [hgetD_eq _ t (htd.trans hd_lt1)])
            exact nodeRank_eq_on_subtree_of_evalNode_eq hst.2.2.1 (heq_z ▸ hst.2.2.2) q)
        rcases Bool.eq_false_or_eq_true (descendDisagree m F (π₁.node.take d ++ [false])
            (π₁.leftLabels.getD d []) π₂.leftChild) with hdb | hdb
        · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
        · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
      · have hcond_f : (decide (d = π₂.node.length) && π₁.node.getD d false &&
            decide (π₁.leftLabels.getD d [] ≠ π₂.leftChild)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, hget_d]
          by_contra h
          push Not at h
          rcases h with ⟨⟨h1', h2'⟩, h3'⟩
          exact hmid ⟨h1', Bool.eq_true_of_not_eq_false h2', h3'⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hcond_f]; exact Bool.false_ne_true))]
        set cInit := if d = π₂.node.length then
          if π₁.node.getD d false then π₂.rightChild else π₂.leftChild
          else π₂.leftLabels.getD d []
        have hcInit : evalNode m F π₂ (π₁.node.take (d + 1)) = some cInit := by
          have htk : π₁.node.take (d + 1) = π₁.node.take d ++ [π₁.node[d]'hd_lt1] :=
            List.take_succ_eq_append_getElem hd_lt1
          rw [htk, htake_d]
          dsimp only [cInit]
          rw [hget_d]
          rcases hdiv with ⟨hd2eq, _⟩ | ⟨_, hv, hu0, hv1⟩
          · cases hbit : π₁.node[d]'hd_lt1
            · simp only [hd2eq, ↓reduceIte, Bool.false_eq_true, List.take_length]
              exact evalNode_leftChild m F π₂
            · simp only [hd2eq, ↓reduceIte, List.take_length]
              exact evalNode_rightChild m F π₂
          · have hne2 : d ≠ π₂.node.length := ne_of_lt hv
            simp only [hne2, ↓reduceIte]
            rw [hu0]
            exact evalNode_leftSibling hv hv1
        have hagree_le_d : ∀ t (ht : t ≤ d) (ht1 : t < π₁.node.length),
            π₁.node[t]'ht1 = true →
            evalNode m F π₂ (π₁.node.take t ++ [false]) = some (π₁.leftLabels.getD t []) := by
          intro t ht ht1 htb
          by_cases hlt_t : t < d
          · have hst := hsib_common t hlt_t htb
            have heq_z := hpass1 t (Nat.zero_le t) (by omega) (by rwa [hgetD_eq _ t ht1])
            rw [hst.2.2.2, ← heq_z]
          · have hteq : t = d := by omega
            subst hteq
            rcases hdiv with ⟨hd2eq, _⟩ | ⟨_, _, hu0, _⟩
            · have heq_mid : π₁.leftLabels.getD d [] = π₂.leftChild := by
                by_contra hne_mid; exact hmid ⟨hd2eq, htb, hne_mid⟩
              rw [heq_mid, htake_d, hd2eq, List.take_length, evalNode_leftChild]
            · rw [hu0] at htb; exact Bool.noConfusion htb
        have hwalk := walkDisagreeAux_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
          (π₁.node.length - (d + 1)) (d + 1) cInit (by omega) hcInit
        set res := walkDisagreeAux m F π₁.node π₁.leftLabels
          (d + 1) (π₁.node.length - (d + 1)) cInit none
        cases hres2 : res.2 with
        | some val =>
          rcases val with ⟨r, a₁, a₂⟩
          rw [hres2] at hwalk
          rcases hwalk with ⟨j, hj1, _, hj, hjb, hr_eq, ha1, hev2_r, hne_r, hall_w⟩
          have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
            (r := r) (a₁ := a₁) (a₂ := a₂) (by rw [hr_eq]; simp; have := h1.1; omega)
            (by rw [hr_eq, ha1]; exact evalNode_leftSibling hj hjb) hev2_r hne_r
            (fun v _ hlt hnp => by
              rw [hr_eq] at hlt hnp
              obtain ⟨t, htj, htb, ⟨q, rfl⟩⟩ := outside_leftSibling_lt hj hlt hnp
              have ht1 : t < π₁.node.length := htj.trans hj
              have hev2_t : evalNode m F π₂ (π₁.node.take t ++ [false]) =
                  some (π₁.leftLabels.getD t []) := by
                by_cases htd : t ≤ d
                · exact hagree_le_d t htd ht1 htb
                · exact hall_w t (by omega) htj ht1 htb
              exact nodeRank_eq_on_subtree_of_evalNode_eq
                (evalNode_leftSibling ht1 htb) hev2_t q)
          rcases Bool.eq_false_or_eq_true (descendDisagree m F r a₁ a₂) with hdb | hdb
          · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
          · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
        | none =>
          rw [hres2] at hwalk
          rcases hwalk with ⟨hfinal_c, hall_w⟩
          have hev2_u1 : evalNode m F π₂ π₁.node = some res.1 := by
            have heq_len : d + 1 + (π₁.node.length - (d + 1)) = π₁.node.length := by omega
            rw [heq_len, List.take_length] at hfinal_c
            exact hfinal_c
          have hagree_all_sib : ∀ t (ht : t < π₁.node.length), π₁.node[t]'ht = true →
              ∀ q, nodeRank m F π₁ (π₁.node.take t ++ [false] ++ q) =
                nodeRank m F π₂ (π₁.node.take t ++ [false] ++ q) := by
            intro t ht htb q
            have hev2_t : evalNode m F π₂ (π₁.node.take t ++ [false]) =
                some (π₁.leftLabels.getD t []) := by
              by_cases htd : t ≤ d
              · exact hagree_le_d t htd ht htb
              · exact hall_w t (by omega) (by omega) ht htb
            exact nodeRank_eq_on_subtree_of_evalNode_eq (evalNode_leftSibling ht htb) hev2_t q
          set c₀ := (F res.1).take m
          set c₁ := (F res.1).drop m
          have hc0 : evalNode m F π₂ (π₁.node ++ [false]) = some c₀ :=
            evalNode_append_bool hev2_u1 false
          have hc1 : evalNode m F π₂ (π₁.node ++ [true]) = some c₁ :=
            evalNode_append_bool hev2_u1 true
          by_cases hlc : π₁.leftChild ≠ c₀
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlc)]
            have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
              (r := π₁.node ++ [false]) (a₁ := π₁.leftChild) (a₂ := c₀)
              (by simp; have := h1.1; omega)
              (evalNode_leftChild m F π₁) hc0 hlc (fun v _ hlt hnp => by
                obtain ⟨t, ht, htb, ⟨q, rfl⟩⟩ := outside_leftChild_lt hlt hnp
                exact hagree_all_sib t ht htb q)
            rcases Bool.eq_false_or_eq_true
                (descendDisagree m F (π₁.node ++ [false]) π₁.leftChild c₀) with hdb | hdb
            · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
            · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlc)]
            push Not at hlc
            by_cases hrc : π₁.rightChild ≠ c₁
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hrc)]
              have hdesc := descendDisagree_spec (m := m) (F := F) (π₁ := π₁) (π₂ := π₂)
                (r := π₁.node ++ [true]) (a₁ := π₁.rightChild) (a₂ := c₁)
                (by simp; have := h1.1; omega)
                (evalNode_rightChild m F π₁) hc1 hrc (fun v _ hlt hnp => by
                  rcases outside_rightChild_lt hlt hnp with ⟨q, rfl⟩ | ⟨t, ht, htb, ⟨q, rfl⟩⟩
                  · exact nodeRank_eq_on_subtree_of_evalNode_eq
                      (evalNode_leftChild m F π₁) (hlc ▸ hc0) q
                  · exact hagree_all_sib t ht htb q)
              rcases Bool.eq_false_or_eq_true
                  (descendDisagree m F (π₁.node ++ [true]) π₁.rightChild c₁) with hdb | hdb
              · simp only [hdb, ↓reduceIte]; exact hdesc.1 hdb
              · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hdesc.2 hdb
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hrc)]
              push Not at hrc
              refine ⟨π₁.node, h1.1.le, fun v _ hlt => ?_, ?_⟩
              · rcases node_lt_partition hlt with ⟨t, ht, htb, ⟨q, rfl⟩⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
                · exact (hagree_all_sib t ht htb q).symm
                · exact (nodeRank_eq_on_subtree_of_evalNode_eq
                    (evalNode_leftChild m F π₁) (hlc ▸ hc0) q).symm
                · exact (nodeRank_eq_on_subtree_of_evalNode_eq
                    (evalNode_rightChild m F π₁) (hrc ▸ hc1) q).symm
              · have hu1_ne : π₁.node.length ≠ m := ne_of_lt h1.1
                exact nodeRankLT_of_internal_some_none hu1_ne hev2_u1
                  (evalNode_of_not_lt (postOrderLT_self _))

/-- **Exact specification of `compareHistree`**: for any two valid witnesses, `compareHistree`
agrees identically with the exponential post-order node-rank comparison `histreeSpecLT`. -/
theorem compareHistree_spec {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) :
    match compareHistree m F π₁ π₂ with
    | .lt => histreeSpecLT m F π₁ π₂
    | .gt => histreeSpecLT m F π₂ π₁
    | .eq => ∀ w : List Bool, w.length ≤ m → nodeRank m F π₁ w = nodeRank m F π₂ w := by
  unfold compareHistree
  split_ifs with hlt
  · have hspec := compareOrdered_spec (m := m) (F := F) h2 h1 (postOrderLT_asymm hlt)
    cases hord : compareOrdered m F π₂ π₁ <;> rw [hord] at hspec <;> simp only [Ordering.swap]
    · exact hspec
    · intro w hw; exact (hspec w hw).symm
    · exact hspec
  · exact compareOrdered_spec (m := m) (F := F) h1 h2 (Bool.eq_false_iff.mpr hlt)

theorem compareHistree_eq_lt_iff {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) :
    compareHistree m F π₁ π₂ = .lt ↔ histreeSpecLT m F π₁ π₂ := by
  have hs := compareHistree_spec (m := m) (F := F) h1 h2
  cases h : compareHistree m F π₁ π₂ <;> rw [h] at hs <;> dsimp only at hs
  · simp [hs]
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨w, hw, _, hlt⟩
    rw [hs w hw] at hlt; simp at hlt
  · simp only [reduceCtorEq, false_iff]
    exact histreeSpecLT_asymm hs

theorem compareHistree_eq_gt_iff {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) :
    compareHistree m F π₁ π₂ = .gt ↔ histreeSpecLT m F π₂ π₁ := by
  have hs := compareHistree_spec (m := m) (F := F) h1 h2
  cases h : compareHistree m F π₁ π₂ <;> rw [h] at hs <;> dsimp only at hs
  · simp only [reduceCtorEq, false_iff]
    exact histreeSpecLT_asymm hs
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨w, hw, _, hlt⟩
    rw [hs w hw] at hlt; simp at hlt
  · simp [hs]

theorem compareHistree_eq_eq_iff {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) :
    compareHistree m F π₁ π₂ = .eq ↔
      ∀ w : List Bool, w.length ≤ m → nodeRank m F π₁ w = nodeRank m F π₂ w := by
  have hs := compareHistree_spec (m := m) (F := F) h1 h2
  cases h : compareHistree m F π₁ π₂ <;> rw [h] at hs <;> dsimp only at hs
  · simp only [reduceCtorEq, false_iff]
    intro hall
    rcases hs with ⟨w, hw, _, hlt⟩
    rw [hall w hw] at hlt; simp at hlt
  · exact ⟨fun _ => hs, fun _ => rfl⟩
  · simp only [reduceCtorEq, false_iff]
    intro hall
    rcases hs with ⟨w, hw, _, hlt⟩
    rw [hall w hw] at hlt; simp at hlt

/-- `compareHistree` is antisymmetric (`swap` under reversing arguments). -/
theorem compareHistree_swap {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) :
    compareHistree m F π₂ π₁ = (compareHistree m F π₁ π₂).swap := by
  cases h : compareHistree m F π₁ π₂
  · exact (compareHistree_eq_gt_iff h2 h1).mpr ((compareHistree_eq_lt_iff h1 h2).mp h)
  · exact (compareHistree_eq_eq_iff h2 h1).mpr fun w hw =>
      ((compareHistree_eq_eq_iff h1 h2).mp h w hw).symm
  · exact (compareHistree_eq_lt_iff h2 h1).mpr ((compareHistree_eq_gt_iff h1 h2).mp h)

/-- **Canonical global minimality under `compareHistree`**: for every valid witness `π`,
`compareHistree m F (canonWit m F) π ≠ .gt`, and equality forces `π` to carry the exact same
canonical avoiding child pair `(canonWit.leftChild, canonWit.rightChild)`. -/
theorem compareHistree_canonWit_ne_gt {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {π : HistreeWit} (hπ : π.Valid m) :
    compareHistree m F (canonWit m F) π ≠ .gt ∧
    (compareHistree m F π (canonWit m F) ≠ .gt →
      π.leftChild = (canonWit m F).leftChild ∧ π.rightChild = (canonWit m F).rightChild) := by
  have hc := canonWit_valid hm hF
  have hnot := not_histreeSpecLT_canonWit hm hF hπ
  refine ⟨fun hgt => hnot ((compareHistree_eq_gt_iff hc hπ).mp hgt), fun hne => ?_⟩
  cases h : compareHistree m F π (canonWit m F)
  · exact absurd ((compareHistree_eq_lt_iff hπ hc).mp h) hnot
  · have hall := (compareHistree_eq_eq_iff hπ hc).mp h
    have hch := children_eq_of_nodeRank_eq hπ hc hall
    exact ⟨hch.2.1, hch.2.2⟩
  · exact absurd h hne

end

end CslibFrontier.Complexity
