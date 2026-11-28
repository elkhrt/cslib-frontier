/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Two-Layer Cube-Stack Games and Probabilistic Substack Selection

Formalizes the coupled two-layer cube-stack removal game, the probabilistic substack selection
lemma proved via finite-PMF Hoeffding concentration (`Cslib.Probability.PMF.pi_sum_ge_mean_add`),
and the greedy removal walk maintaining at least two accessible colors across `Ω(m l)` steps.

## Main definitions

* `TwoLayerCubesConfig`, `TwoLayerCubesConfig.IsMatched`, `TwoLayerCubesConfig.colorCount`,
  `TwoLayerCubesConfig.GivesAccess`, `TwoLayerCubesConfig.accessibleColors`,
  `TwoLayerCubesConfig.pop`, `IsTwoLayerWalk`.
* `substack`, `substackDist`: independent uniform distribution over consecutive length-`l`
  substacks.

## Main results

* `prob_lemma`, `exists_good_substacks`: with positive probability, every label occurs in fewer
  than `m / 10` independently chosen consecutive length-`l` substacks.
* `twoLayerCubes_greedy_walk`: greedy removal walk maintaining at least two accessible colors
  for `((m + 1) / 2) * (l - 1) - t + 1` consecutive steps.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-! ### Coupled two-layer cube configurations -/

/-- A configuration in the Second Cubes Problem: `m` left stacks whose cubes carry labels in
`Fin a` (identifying second-layer comparators) and `a` right stacks whose cubes carry colors in
`Color` (identifying third-layer comparators). The head of each list is the top cube of that
stack. -/
@[ext]
structure TwoLayerCubesConfig (m a : ℕ) (Color : Type*) where
 /-- The `m` left stacks of labeled cubes. -/
  left : Fin m → List (Fin a)
 /-- The `a` right stacks of colored cubes. -/
  right : Fin a → List Color

/-- Matching invariant: for every label `i: Fin a`, the height of the `i`-th right stack equals
the total number of `i`-labeled cubes across all left stacks. -/
def TwoLayerCubesConfig.IsMatched {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) : Prop :=
  ∀ i : Fin a, (cfg.right i).length = ∑ j : Fin m, (cfg.left j).count i

theorem TwoLayerCubesConfig.isMatched_iff {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) :
    cfg.IsMatched ↔ ∀ i : Fin a, (cfg.right i).length = ∑ j : Fin m, (cfg.left j).count i := by
  rfl

/-- Total number of right cubes having color `c`. -/
def TwoLayerCubesConfig.colorCount {m a : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : TwoLayerCubesConfig m a Color) (c : Color) : ℕ :=
  ∑ i : Fin a, (cfg.right i).count c

theorem TwoLayerCubesConfig.colorCount_eq_sum {m a : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : TwoLayerCubesConfig m a Color) (c : Color) :
    cfg.colorCount c = ∑ i : Fin a, (cfg.right i).count c := by
  rfl

/-- Left stack `j` gives access to color `c` via right stack `i` when `i` is the top label of left
stack `j` and `c` is the top color of right stack `i`. -/
def TwoLayerCubesConfig.GivesAccess {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) (j : Fin m) (i : Fin a) (c : Color) : Prop :=
  (cfg.left j).head? = some i ∧ (cfg.right i).head? = some c

theorem TwoLayerCubesConfig.givesAccess_iff {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) (j : Fin m) (i : Fin a) (c : Color) :
    cfg.GivesAccess j i c ↔ (cfg.left j).head? = some i ∧ (cfg.right i).head? = some c := by
  rfl

/-- The finite set of colors currently accessible from the top cubes of the left stacks. -/
def TwoLayerCubesConfig.accessibleColors {m a : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : TwoLayerCubesConfig m a Color) : Finset Color :=
  Finset.univ.biUnion fun j : Fin m ↦
    match (cfg.left j).head? with
    | none => ∅
    | some i =>
      match (cfg.right i).head? with
      | none => ∅
      | some c => {c}

theorem TwoLayerCubesConfig.mem_accessibleColors_iff {m a : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : TwoLayerCubesConfig m a Color) (c : Color) :
    c ∈ cfg.accessibleColors ↔ ∃ j : Fin m, ∃ i : Fin a, cfg.GivesAccess j i c := by
  simp only [accessibleColors, GivesAccess, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hlj : (cfg.left j).head? with
    | none => simp [hlj] at hj
    | some i =>
      simp only [hlj] at hj
      cases hri : (cfg.right i).head? with
      | none => simp [hri] at hj
      | some c' =>
        simp only [hri, Finset.mem_singleton] at hj
        subst hj
        exact ⟨j, i, hlj, hri⟩
  · rintro ⟨j, i, hlj, hri⟩
    exact ⟨j, by simp [hlj, hri]⟩

/-- Remove the top cube of left stack `j`; if its label is `i`, simultaneously remove the top cube
of right stack `i`. -/
def TwoLayerCubesConfig.pop {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) (j : Fin m) : TwoLayerCubesConfig m a Color :=
  match cfg.left j with
  | [] => cfg
  | i :: rest =>
    { left := Function.update cfg.left j rest
      right := Function.update cfg.right i (cfg.right i).tail }

theorem TwoLayerCubesConfig.pop_left_eq {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) (j : Fin m) :
    (cfg.pop j).left = Function.update cfg.left j (cfg.left j).tail := by
  unfold pop
  cases h : cfg.left j with
  | nil =>
    funext k
    by_cases hk : k = j
    · subst hk; simp [h]
    · simp [Function.update_of_ne hk]
  | cons i rest => rfl

theorem TwoLayerCubesConfig.pop_right_of_cons {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) {j : Fin m} {i : Fin a} {rest : List (Fin a)}
    (h : cfg.left j = i :: rest) :
    (cfg.pop j).right = Function.update cfg.right i (cfg.right i).tail := by
  unfold pop
  rw [h]

theorem TwoLayerCubesConfig.right_ne_nil_of_head {m a : ℕ} {Color : Type*}
    {cfg : TwoLayerCubesConfig m a Color} (hM : cfg.IsMatched) {j : Fin m} {i : Fin a}
    (hl : (cfg.left j).head? = some i) : cfg.right i ≠ [] := by
  have hlen := hM i
  have hmem : i ∈ cfg.left j := List.mem_of_head? hl
  have hpos : 0 < (cfg.left j).count i := List.count_pos_iff.mpr hmem
  have hle : (cfg.left j).count i ≤ ∑ k : Fin m, (cfg.left k).count i :=
    Finset.single_le_sum (f := fun k : Fin m ↦ (cfg.left k).count i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  intro hnil
  rw [hnil, List.length_nil] at hlen
  omega

theorem TwoLayerCubesConfig.pop_isMatched {m a : ℕ} {Color : Type*}
    {cfg : TwoLayerCubesConfig m a Color} (hM : cfg.IsMatched) (j : Fin m) :
    (cfg.pop j).IsMatched := by
  cases hl : cfg.left j with
  | nil =>
    have hpop : cfg.pop j = cfg := by unfold pop; rw [hl]
    rw [hpop]
    exact hM
  | cons i rest =>
    intro i'
    have hleft := cfg.pop_left_eq j
    have hright := cfg.pop_right_of_cons hl
    rw [hleft, hright]
    have hsum_upd :
        ∑ k : Fin m, (Function.update cfg.left j (cfg.left j).tail k).count i' +
            (cfg.left j).count i' =
          (∑ k : Fin m, (cfg.left k).count i') + (cfg.left j).tail.count i' := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k : Fin m ↦ (Function.update cfg.left j (cfg.left j).tail k).count i')
        (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun k : Fin m ↦ (cfg.left k).count i') (Finset.mem_univ j)
      have herase :
          ∑ k ∈ Finset.univ.erase j,
              (Function.update cfg.left j (cfg.left j).tail k).count i' =
            ∑ k ∈ Finset.univ.erase j, (cfg.left k).count i' :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [Function.update_self, herase] at h1
      omega
    have hM' := hM i'
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self]
      have hne : cfg.right i' ≠ [] :=
        TwoLayerCubesConfig.right_ne_nil_of_head hM (j := j) (by simp [hl])
      have htail_len : (cfg.right i').tail.length + 1 = (cfg.right i').length := by
        cases hr : cfg.right i' with
        | nil => exact absurd hr hne
        | cons _ _ => simp
      have hcount_cons : (cfg.left j).count i' = rest.count i' + 1 := by
        rw [hl, List.count_cons, beq_self_eq_true]; simp
      have htail_eq : (cfg.left j).tail = rest := by rw [hl]; rfl
      rw [htail_eq] at hsum_upd ⊢
      omega
    · rw [Function.update_of_ne hi]
      have hcount_cons : (cfg.left j).count i' = rest.count i' := by
        rw [hl, List.count_cons, beq_false_of_ne (Ne.symm hi)]; simp
      have htail_eq : (cfg.left j).tail = rest := by rw [hl]; rfl
      rw [htail_eq] at hsum_upd ⊢
      omega

theorem TwoLayerCubesConfig.colorCount_pop_le {m a : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : TwoLayerCubesConfig m a Color) (j : Fin m) (c : Color) :
    (cfg.pop j).colorCount c ≤ cfg.colorCount c := by
  cases hl : cfg.left j with
  | nil =>
    have hpop : cfg.pop j = cfg := by unfold pop; rw [hl]
    rw [hpop]
  | cons i rest =>
    unfold colorCount
    rw [cfg.pop_right_of_cons hl]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      cases cfg.right k with
      | nil => simp
      | cons a tl => simp [List.count_cons]
    · rw [Function.update_of_ne hk]

theorem TwoLayerCubesConfig.colorCount_pop_eq_sub_one {m a : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : TwoLayerCubesConfig m a Color) {j : Fin m} {i : Fin a} {c : Color}
    (hl : (cfg.left j).head? = some i) (hr : (cfg.right i).head? = some c) :
    (cfg.pop j).colorCount c + 1 = cfg.colorCount c := by
  cases hlj : cfg.left j with
  | nil => simp [hlj] at hl
  | cons i' rest =>
    simp only [hlj, List.head?_cons, Option.some.injEq] at hl
    subst hl
    cases hri : cfg.right i' with
    | nil => simp [hri] at hr
    | cons c' rtail =>
      simp only [hri, List.head?_cons, Option.some.injEq] at hr
      subst hr
      unfold colorCount
      rw [cfg.pop_right_of_cons hlj]
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k : Fin a ↦ (Function.update cfg.right i' (cfg.right i').tail k).count c')
        (Finset.mem_univ i')
      have h2 := Finset.add_sum_erase Finset.univ
        (fun k : Fin a ↦ (cfg.right k).count c') (Finset.mem_univ i')
      have herase :
          ∑ k ∈ Finset.univ.erase i',
              (Function.update cfg.right i' (cfg.right i').tail k).count c' =
            ∑ k ∈ Finset.univ.erase i', (cfg.right k).count c' :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      have hhd : (Function.update cfg.right i' (cfg.right i').tail i').count c' =
          rtail.count c' := by
        rw [Function.update_self, hri]
        rfl
      have hhd2 : (cfg.right i').count c' = rtail.count c' + 1 := by
        rw [hri, List.count_cons, beq_self_eq_true]
        simp
      rw [hhd, herase] at h1
      rw [hhd2] at h2
      omega

/-- A valid sequence of `L` single-cube removals in the Second Cubes Problem. -/
def IsTwoLayerWalk {m a L : ℕ} {Color : Type*}
    (w : Fin (L + 1) → TwoLayerCubesConfig m a Color) : Prop :=
  ∀ t : ℕ, ∀ ht : t < L,
    ∃ j : Fin m, (w ⟨t, by omega⟩).left j ≠ [] ∧
      w ⟨t + 1, by omega⟩ = (w ⟨t, by omega⟩).pop j

theorem isTwoLayerWalk_iff {m a L : ℕ} {Color : Type*}
    (w : Fin (L + 1) → TwoLayerCubesConfig m a Color) :
    IsTwoLayerWalk w ↔
      ∀ t : ℕ, ∀ ht : t < L,
        ∃ j : Fin m, (w ⟨t, by omega⟩).left j ≠ [] ∧
          w ⟨t + 1, by omega⟩ = (w ⟨t, by omega⟩).pop j := by
  rfl

/-- Concatenate two compatible two-layer cube walks. -/
theorem concat_twoLayerWalk {m a L₁ L₂ : ℕ} {Color : Type*}
    {w₁ : Fin (L₁ + 1) → TwoLayerCubesConfig m a Color}
    {w₂ : Fin (L₂ + 1) → TwoLayerCubesConfig m a Color}
    (hw₁ : IsTwoLayerWalk w₁) (hw₂ : IsTwoLayerWalk w₂)
    (hmatch : w₁ (Fin.last L₁) = w₂ 0) :
    ∃ w : Fin (L₁ + L₂ + 1) → TwoLayerCubesConfig m a Color,
      IsTwoLayerWalk w ∧ w 0 = w₁ 0 ∧ w (Fin.last (L₁ + L₂)) = w₂ (Fin.last L₂) ∧
      (∀ t : Fin (L₁ + 1), w ⟨t.val, by omega⟩ = w₁ t) ∧
      (∀ t : Fin (L₂ + 1), w ⟨L₁ + t.val, by omega⟩ = w₂ t) := by
  let w : Fin (L₁ + L₂ + 1) → TwoLayerCubesConfig m a Color := fun t ↦
    if h : t.val ≤ L₁ then w₁ ⟨t.val, Nat.lt_succ_of_le h⟩ else w₂ ⟨t.val - L₁, by omega⟩
  have hw_le : ∀ t : Fin (L₁ + 1), w ⟨t.val, by omega⟩ = w₁ t := fun t ↦ by
    simp only [w, Nat.le_of_lt_succ t.isLt, ↓reduceDIte]
  have hw_ge : ∀ t : Fin (L₂ + 1), w ⟨L₁ + t.val, by omega⟩ = w₂ t := fun t ↦ by
    rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
    · have ht : t = 0 := Fin.ext ht0
      subst ht
      simp only [w, Fin.val_zero, Nat.add_zero, le_refl, ↓reduceDIte]
      exact hmatch
    · have hnot : ¬(L₁ + t.val ≤ L₁) := by omega
      simp only [w, hnot, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  refine ⟨w, ?_, ?_, ?_, hw_le, hw_ge⟩
  · intro t ht
    by_cases ht1 : t < L₁
    · obtain ⟨j, hj, hstep⟩ := hw₁ t ht1
      refine ⟨j, ?_, ?_⟩
      · simpa [hw_le ⟨t, by omega⟩] using hj
      · rw [hw_le ⟨t + 1, by omega⟩, hw_le ⟨t, by omega⟩]
        exact hstep
    · obtain ⟨j, hj, hstep⟩ := hw₂ (t - L₁) (by omega)
      have h1 : (⟨t, by omega⟩ : Fin (L₁ + L₂ + 1)) = ⟨L₁ + (t - L₁), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨t + 1, by omega⟩ : Fin (L₁ + L₂ + 1)) = ⟨L₁ + (t - L₁ + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1, h2, hw_ge ⟨t - L₁, by omega⟩, hw_ge ⟨t - L₁ + 1, by omega⟩]
      exact ⟨j, hj, hstep⟩
  · exact hw_le 0
  · have hlast : (Fin.last (L₁ + L₂) : Fin (L₁ + L₂ + 1)) = ⟨L₁ + (Fin.last L₂).val, by omega⟩ :=
      Fin.ext (by simp)
    rw [hlast, hw_ge]

private theorem pop_iter_twoLayerWalk {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) (j : Fin m) (r : ℕ) (hr : r ≤ (cfg.left j).length) :
    ∃ w : Fin (r + 1) → TwoLayerCubesConfig m a Color,
      IsTwoLayerWalk w ∧ w 0 = cfg ∧
      (w (Fin.last r)).left = Function.update cfg.left j ((cfg.left j).drop r) := by
  induction r generalizing cfg with
  | zero =>
    refine ⟨fun _ ↦ cfg, fun _ ht ↦ absurd ht (by omega), rfl, ?_⟩
    simp
  | succ r ih =>
    have hne : cfg.left j ≠ [] := by
      intro h; rw [h] at hr; simp at hr
    have hlen_pop : r ≤ ((cfg.pop j).left j).length := by
      rw [cfg.pop_left_eq, Function.update_self, List.length_tail]
      omega
    obtain ⟨w', hw', hw'0, hw'end⟩ := ih (cfg.pop j) hlen_pop
    let w : Fin (r + 2) → TwoLayerCubesConfig m a Color := Fin.cons cfg w'
    refine ⟨w, ?_, rfl, ?_⟩
    · intro t ht
      rcases t with _ | t
      · exact ⟨j, hne, by change w' 0 = cfg.pop j; exact hw'0⟩
      · exact hw' t (by omega)
    · rw [← Fin.succ_last]
      change (w' (Fin.last r)).left = Function.update cfg.left j ((cfg.left j).drop (r + 1))
      rw [hw'end, cfg.pop_left_eq, Function.update_idem, Function.update_self]
      congr 1
      cases hl : cfg.left j with
      | nil => exact absurd hl hne
      | cons hd tl => simp

/-- Remove the top `d j` cubes from each left stack `j: Fin m`, obtaining a walk to a matched
configuration whose `j`-th left stack is `(cfg.left j).drop (d j)`. -/
theorem drop_prefix_twoLayerWalk {m a : ℕ} {Color : Type*}
    (cfg : TwoLayerCubesConfig m a Color) (d : Fin m → ℕ)
    (hd : ∀ j : Fin m, d j ≤ (cfg.left j).length) :
    ∃ L : ℕ, ∃ w : Fin (L + 1) → TwoLayerCubesConfig m a Color,
      IsTwoLayerWalk w ∧ w 0 = cfg ∧
      (∀ j : Fin m, (w (Fin.last L)).left j = (cfg.left j).drop (d j)) := by
  have hrec : ∀ k : ℕ, k ≤ m →
      ∃ L : ℕ, ∃ w : Fin (L + 1) → TwoLayerCubesConfig m a Color,
        IsTwoLayerWalk w ∧ w 0 = cfg ∧
        (∀ j : Fin m, (w (Fin.last L)).left j =
          if j.val < k then (cfg.left j).drop (d j) else cfg.left j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun _ ↦ cfg, fun _ ht ↦ absurd ht (by omega), rfl, fun j ↦ ?_⟩
      simp
    | succ k ih =>
      intro hk
      obtain ⟨L₁, w₁, hw₁, hw₁0, hleft₁⟩ := ih (by omega)
      let j₀ : Fin m := ⟨k, hk⟩
      have hj₀_eq : (w₁ (Fin.last L₁)).left j₀ = cfg.left j₀ := by
        have := hleft₁ j₀
        simp only [j₀, lt_irrefl, ↓reduceIte] at this
        exact this
      have hdj₀ : d j₀ ≤ ((w₁ (Fin.last L₁)).left j₀).length := by
        rw [hj₀_eq]; exact hd j₀
      obtain ⟨w₂, hw₂, hw₂0, hw₂end⟩ := pop_iter_twoLayerWalk (w₁ (Fin.last L₁)) j₀ (d j₀) hdj₀
      obtain ⟨w, hw, hw0, hwend, _, _⟩ := concat_twoLayerWalk hw₁ hw₂ hw₂0.symm
      refine ⟨L₁ + d j₀, w, hw, hw0.trans hw₁0, fun j ↦ ?_⟩
      rw [hwend, hw₂end]
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self, hj₀_eq]
        simp [j₀]
      · rw [Function.update_of_ne hj, hleft₁ j]
        have hne_val : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hge' : ¬(j.val < k + 1) := by omega
          simp [hlt, hge']
  obtain ⟨L, w, hw, hw0, hleft⟩ := hrec m le_rfl
  exact ⟨L, w, hw, hw0, fun j ↦ by simpa [j.isLt] using hleft j⟩

/-! ### Probabilistic substack selection -/

/-- The consecutive length-`l` substack of left stack `j` starting at offset `u j`. -/
def substack {m a : ℕ} (left : Fin m → List (Fin a)) (l : ℕ)
    (u : ∀ j : Fin m, Fin ((left j).length - l + 1)) (j : Fin m) : List (Fin a) :=
  ((left j).drop (u j).val).take l

theorem substack_eq {m a : ℕ} (left : Fin m → List (Fin a)) (l : ℕ)
    (u : ∀ j : Fin m, Fin ((left j).length - l + 1)) (j : Fin m) :
    substack left l u j = ((left j).drop (u j).val).take l := by
  rfl

/-- The independent uniform probability distribution choosing a consecutive length-`l` substack
in each of the `m` left stacks. -/
noncomputable def substackDist {m a : ℕ} (left : Fin m → List (Fin a)) (l : ℕ) :
    PMF (∀ j : Fin m, Fin ((left j).length - l + 1)) :=
  Cslib.Probability.PMF.pi fun j : Fin m ↦
    Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1))

private theorem list_count_eq_card_filter_fin {α : Type*} [DecidableEq α]
    (L : List α) (x : α) :
    L.count x = (Finset.univ.filter fun p : Fin L.length ↦ L[p] = x).card := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.count_cons, ih]
    have hsplit :
        (Finset.univ.filter fun p : Fin (hd :: tl).length ↦ (hd :: tl)[p] = x).card =
          (if hd = x then 1 else 0) +
            (Finset.univ.filter fun p : Fin tl.length ↦ tl[p] = x).card := by
      let S := Finset.univ.filter fun p : Fin (hd :: tl).length ↦ (hd :: tl)[p] = x
      let T := Finset.univ.filter fun p : Fin tl.length ↦ tl[p] = x
      have hcard_tail : (S.erase 0).card = T.card := by
        refine Finset.card_bij (fun p hp ↦ p.pred (Finset.mem_erase.mp hp).1) ?_ ?_ ?_
        · intro p hp
          have hp_ne : p ≠ 0 := (Finset.mem_erase.mp hp).1
          have hp_mem : p ∈ S := (Finset.mem_erase.mp hp).2
          rw [Finset.mem_filter] at hp_mem ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hsucc : (p.pred hp_ne).succ = p := Fin.succ_pred p hp_ne
          have hget' : (hd :: tl)[(p.pred hp_ne).succ] = x := by
            simpa only [hsucc] using hp_mem.2
          simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] using hget'
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : (p₁.pred (Finset.mem_erase.mp hp₁).1).succ = p₁ := Fin.succ_pred _ _
          have h2 : (p₂.pred (Finset.mem_erase.mp hp₂).1).succ = p₂ := Fin.succ_pred _ _
          rw [← h1, ← h2, h]
        · intro q hq
          rw [Finset.mem_filter] at hq
          refine ⟨q.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero q,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hq.2⟩⟩, Fin.pred_succ q⟩
      by_cases h0 : hd = x
      · have h0mem : (0 : Fin (hd :: tl).length) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h0]⟩
        rw [ite_eq_left h0, ← Finset.card_erase_add_one h0mem, hcard_tail, add_comm]
      · have h0not : (0 : Fin (hd :: tl).length) ∉ S := by
          simp [S, h0]
        rw [ite_eq_right h0, zero_add, ← hcard_tail, Finset.erase_eq_of_notMem h0not]
    rw [hsplit]
    by_cases h : hd = x
    · subst h; simp [add_comm]
    · simp [h, beq_false_of_ne h]

private theorem card_substacks_containing_le {α : Type*} [DecidableEq α]
    (L : List α) (l : ℕ) (hl : l ≤ L.length) (x : α) :
    (Finset.univ.filter fun u : Fin (L.length - l + 1) ↦
      x ∈ (L.drop u.val).take l).card ≤ l * L.count x := by
  have h1 :
      (Finset.univ.filter fun u : Fin (L.length - l + 1) ↦
        x ∈ (L.drop u.val).take l).card ≤
      ∑ u : Fin (L.length - l + 1), ((L.drop u.val).take l).count x := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    split_ifs with hx
    · exact List.count_pos_iff.mpr hx
    · exact Nat.zero_le _
  have h2 :
      ∀ u : Fin (L.length - l + 1),
        ((L.drop u.val).take l).count x =
          (Finset.univ.filter fun p : Fin L.length ↦
            u.val ≤ p.val ∧ p.val < u.val + l ∧ L[p] = x).card := by
    intro u
    rw [list_count_eq_card_filter_fin]
    have hlen : ((L.drop u.val).take l).length = l := by
      rw [List.length_take, List.length_drop]
      omega
    refine Finset.card_bij
      (fun k _ ↦ (⟨u.val + k.val, by have := k.isLt; omega⟩ : Fin L.length)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      have hklt := k.isLt
      refine ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_⟩
      have hget := hk.2
      simpa [List.getElem_take, List.getElem_drop] using hget
    · intro k₁ _ k₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨⟨p.val - u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsub : u.val + (p.val - u.val) = p.val := by omega
        simpa [List.getElem_take, List.getElem_drop, hsub] using hp.2.2.2
      · exact Fin.ext (by dsimp only; omega)
  have h3 :
      ∑ u : Fin (L.length - l + 1), ((L.drop u.val).take l).count x ≤ l * L.count x := by
    simp_rw [h2, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ p : Fin L.length,
        (∑ u : Fin (L.length - l + 1),
          if u.val ≤ p.val ∧ p.val < u.val + l ∧ L[p] = x then 1 else 0) ≤
        if L[p] = x then l else 0 := by
      intro p
      by_cases hp : L[p] = x
      · rw [ite_eq_left hp]
        have hsimp :
            (∑ u : Fin (L.length - l + 1),
              if u.val ≤ p.val ∧ p.val < u.val + l ∧ L[p] = x then 1 else 0) =
            (Finset.univ.filter fun u : Fin (L.length - l + 1) ↦
              u.val ≤ p.val ∧ p.val < u.val + l).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [hp]
        rw [hsimp]
        have hinj :
            (Finset.univ.filter fun u : Fin (L.length - l + 1) ↦
              u.val ≤ p.val ∧ p.val < u.val + l).card ≤ (Finset.range l).card := by
          refine Finset.card_le_card_of_injOn (fun u ↦ p.val - u.val) ?_ ?_
          · intro u hu
            rw [Finset.mem_coe, Finset.mem_filter] at hu
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
          · intro u₁ hu₁ u₂ hu₂ heq
            rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
            dsimp only at heq
            exact Fin.ext (by omega)
        simpa using hinj
      · rw [ite_eq_right hp]
        have hzero : ∀ u : Fin (L.length - l + 1),
            (if u.val ≤ p.val ∧ p.val < u.val + l ∧ L[p] = x then 1 else 0) = 0 := fun u ↦
          ite_eq_right fun h ↦ hp h.2.2
        rw [Finset.sum_eq_zero fun u _ ↦ hzero u]
    calc ∑ p : Fin L.length,
            ∑ u : Fin (L.length - l + 1),
              (if u.val ≤ p.val ∧ p.val < u.val + l ∧ L[p] = x then 1 else 0)
        ≤ ∑ p : Fin L.length, if L[p] = x then l else 0 :=
          Finset.sum_le_sum fun p _ ↦ hinner p
      _ = l * (Finset.univ.filter fun p : Fin L.length ↦ L[p] = x).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = l * L.count x := by rw [list_count_eq_card_filter_fin]
  exact h1.trans h3

private theorem outerMeasure_biUnion_toReal_le {α β : Type*}
    (μ : PMF α) (s : Finset β) (f : β → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hunion]
    have hle := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) (f a) (⋃ i ∈ s, f i)
    have hreal := ENNReal.toReal_le_add hle
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
    linarith

/-- Probabilistic substack selection: choose a random consecutive substack of
length `l` uniformly and independently in each of the `m` left stacks. Under the quantitative
quantitative regime (`2 * l ≤ t`, `30 * l < m`, and `n * exp(-2 l² / m) < 1`), with strictly
positive probability every label `i: Fin a` appears in fewer than `m / 10` chosen substacks. -/
theorem prob_lemma {m a t l : ℕ} (left : Fin m → List (Fin a))
    (ht_pos : 0 < t) (hl_pos : 0 < l) (h2l_le_t : 2 * l ≤ t)
    (hlen_ge : ∀ j : Fin m, t ≤ (left j).length)
    (hcount_le : ∀ i : Fin a, ∑ j : Fin m, (left j).count i ≤ t)
    (h30l_lt_m : 30 * l < m)
    (hexp_lt : ((∑ j : Fin m, (left j).length : ℕ) : ℝ) *
      Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) < 1) :
    0 < ((substackDist left l).toOuterMeasure
      {u | ∀ i : Fin a,
        ((Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card : ℝ) <
          (m : ℝ) / 10}).toReal := by
  classical
  let μ := substackDist left l
  let good : Set (∀ j : Fin m, Fin ((left j).length - l + 1)) :=
    {u | ∀ i : Fin a,
      ((Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card : ℝ) < (m : ℝ) / 10}
  let bad : Fin a → Set (∀ j : Fin m, Fin ((left j).length - l + 1)) := fun i ↦
    {u | (m : ℝ) / 10 ≤
      ((Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card : ℝ)}
  let active : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ ∃ j : Fin m, i ∈ left j
  have hcompl_sub : goodᶜ ⊆ ⋃ i ∈ active, bad i := by
    intro u hu
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hu
    obtain ⟨i, hi⟩ := hu
    have hm_pos : (0 : ℝ) < (m : ℝ) / 10 := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hcard_pos : 0 < (Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card := by
      by_contra h0
      have hcard0 : (Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card = 0 := by
        omega
      rw [hcard0, Nat.cast_zero] at hi
      linarith
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter] at hj
    have hi_in_left : i ∈ left j :=
      List.mem_of_mem_drop (List.mem_of_mem_take hj.2)
    have hi_act : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hi_in_left⟩
    exact Set.mem_biUnion hi_act hi
  have hbad_le : ∀ i : Fin a,
      (μ.toOuterMeasure (bad i)).toReal ≤ Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
    intro i
    let score : ∀ j : Fin m, Fin ((left j).length - l + 1) → ℝ := fun j uj ↦
      if i ∈ ((left j).drop uj.val).take l then 1 else 0
    have hscore_sum : ∀ u : ∀ j : Fin m, Fin ((left j).length - l + 1),
        ∑ j : Fin m, score j (u j) =
          ((Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card : ℝ) := by
      intro u
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp [score, substack]
    have hmean_j : ∀ j : Fin m,
        ∑ uj : Fin ((left j).length - l + 1),
            (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal *
              score j uj ≤
          2 * (l : ℝ) * ((left j).count i : ℝ) / (t : ℝ) := by
      intro j
      have hcard_pos : 0 < (left j).length - l + 1 := Nat.succ_pos _
      have hcardR_pos : (0 : ℝ) < (((left j).length - l + 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr hcard_pos
      have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hl_le_len : l ≤ (left j).length := by
        have := hlen_ge j; omega
      have hsum_eq :
          ∑ uj : Fin ((left j).length - l + 1),
              (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal *
                score j uj =
            ((Finset.univ.filter fun uj : Fin ((left j).length - l + 1) ↦
                i ∈ ((left j).drop uj.val).take l).card : ℝ) /
              (((left j).length - l + 1 : ℕ) : ℝ) := by
        have hunif : ∀ uj : Fin ((left j).length - l + 1),
            (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal =
              (((left j).length - l + 1 : ℕ) : ℝ)⁻¹ := by
          intro uj
          rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
        simp_rw [hunif, ← Finset.mul_sum]
        have hsum_ind :
            ∑ uj : Fin ((left j).length - l + 1), score j uj =
              ((Finset.univ.filter fun uj : Fin ((left j).length - l + 1) ↦
                i ∈ ((left j).drop uj.val).take l).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          simp [score]
        rw [hsum_ind, div_eq_inv_mul]
      rw [hsum_eq]
      have hcnt :
          ((Finset.univ.filter fun uj : Fin ((left j).length - l + 1) ↦
              i ∈ ((left j).drop uj.val).take l).card : ℝ) ≤
            (l : ℝ) * ((left j).count i : ℝ) := by
        exact_mod_cast card_substacks_containing_le (left j) l hl_le_len i
      have hdenom : (t : ℝ) ≤ 2 * (((left j).length - l + 1 : ℕ) : ℝ) := by
        have hlenj := hlen_ge j
        have hnat : t ≤ 2 * ((left j).length - l + 1) := by omega
        exact_mod_cast hnat
      rw [div_le_div_iff₀ hcardR_pos htR_pos]
      calc ((Finset.univ.filter fun uj : Fin ((left j).length - l + 1) ↦
              i ∈ ((left j).drop uj.val).take l).card : ℝ) * (t : ℝ)
          ≤ ((l : ℝ) * ((left j).count i : ℝ)) * (t : ℝ) := by gcongr
        _ ≤ ((l : ℝ) * ((left j).count i : ℝ)) * (2 * (((left j).length - l + 1 : ℕ) : ℝ)) := by
            gcongr
        _ = 2 * (l : ℝ) * ((left j).count i : ℝ) * (((left j).length - l + 1 : ℕ) : ℝ) := by ring
    have hmean_le :
        ∑ j : Fin m, ∑ uj : Fin ((left j).length - l + 1),
            (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal *
              score j uj ≤
          2 * (l : ℝ) := by
      have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      calc ∑ j : Fin m, ∑ uj : Fin ((left j).length - l + 1),
              (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal *
                score j uj
          ≤ ∑ j : Fin m, 2 * (l : ℝ) * ((left j).count i : ℝ) / (t : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hmean_j j
        _ = 2 * (l : ℝ) * ((∑ j : Fin m, (left j).count i : ℕ) : ℝ) / (t : ℝ) := by
            rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
        _ ≤ 2 * (l : ℝ) * (t : ℝ) / (t : ℝ) := by
            have hcR : ((∑ j : Fin m, (left j).count i : ℕ) : ℝ) ≤ (t : ℝ) := by
              exact_mod_cast hcount_le i
            gcongr
        _ = 2 * (l : ℝ) := by field_simp
    have hbad_sub :
        bad i ⊆ {u | (∑ j : Fin m, ∑ uj : Fin ((left j).length - l + 1),
            (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal *
              score j uj) +
              (l : ℝ) ≤ ∑ j : Fin m, score j (u j)} := by
      intro u hu
      simp only [bad, Set.mem_ofPred_eq] at hu ⊢
      rw [hscore_sum u]
      have h3l : 3 * (l : ℝ) ≤ (m : ℝ) / 10 := by
        have hnat : (30 * l : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt h30l_lt_m
        linarith
      linarith
    have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add
      (fun j : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1))) score
      (bound := 1) (ε := (l : ℝ)) zero_le_one
      (fun j uj _ ↦ by dsimp only [score]; split_ifs <;> simp)
      (Nat.cast_nonneg l)
    have hmono :
        (μ.toOuterMeasure (bad i)).toReal ≤
          (μ.toOuterMeasure {u | (∑ j : Fin m, ∑ uj : Fin ((left j).length - l + 1),
            (Cslib.Probability.PMF.uniformOfFintype (Fin ((left j).length - l + 1)) uj).toReal *
              score j uj) +
              (l : ℝ) ≤ ∑ j : Fin m, score j (u j)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
        (MeasureTheory.measure_mono hbad_sub)
    refine hmono.trans ?_
    simpa [μ, substackDist] using hhoeff
  have hactive_le : active.card ≤ ∑ j : Fin m, (left j).length := by
    have h1 : active.card ≤ ∑ i ∈ active, ∑ j : Fin m, (left j).count i := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      exact (Nat.succ_le_of_lt (List.count_pos_iff.mpr hj)).trans
        (Finset.single_le_sum (f := fun k : Fin m ↦ (left k).count i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have h2 : ∑ i ∈ active, ∑ j : Fin m, (left j).count i ≤
        ∑ i : Fin a, ∑ j : Fin m, (left j).count i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ active)
    have h3 : ∑ i : Fin a, ∑ j : Fin m, (left j).count i = ∑ j : Fin m, (left j).length := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlen_list : ∀ L : List (Fin a), ∑ i : Fin a, L.count i = L.length := by
        intro L
        induction L with
        | nil => simp
        | cons x tl ih =>
          simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
          have h1sum : ∑ i : Fin a, (if x == i then 1 else 0) = 1 := by
            have : ∑ i : Fin a, (if x == i then 1 else 0) =
                ∑ i : Fin a, (if i = x then 1 else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by
                by_cases h : i = x
                · subst h; simp
                · simp [beq_false_of_ne (Ne.symm h), h]
            rw [this, Finset.sum_ite_eq']
            simp
          omega
      exact hlen_list (left j)
    omega
  have hcompl_lt : (μ.toOuterMeasure goodᶜ).toReal < 1 := by
    have hmono : (μ.toOuterMeasure goodᶜ).toReal ≤
        (μ.toOuterMeasure (⋃ i ∈ active, bad i)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
        (MeasureTheory.measure_mono hcompl_sub)
    calc (μ.toOuterMeasure goodᶜ).toReal
        ≤ (μ.toOuterMeasure (⋃ i ∈ active, bad i)).toReal := hmono
      _ ≤ ∑ i ∈ active, (μ.toOuterMeasure (bad i)).toReal :=
          outerMeasure_biUnion_toReal_le μ active bad
      _ ≤ ∑ _i ∈ active, Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hbad_le i
      _ = (active.card : ℝ) * Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((∑ j : Fin m, (left j).length : ℕ) : ℝ) *
            Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
          have haR : (active.card : ℝ) ≤ ((∑ j : Fin m, (left j).length : ℕ) : ℝ) := by
            exact_mod_cast hactive_le
          gcongr
      _ < 1 := hexp_lt
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ good
  linarith

/-- Existence of good substacks: there exists a choice of consecutive length-`l` substacks in which
every label `i: Fin a` appears in strictly fewer than `m / 10` substacks. -/
theorem exists_good_substacks {m a t l : ℕ} (left : Fin m → List (Fin a))
    (ht_pos : 0 < t) (hl_pos : 0 < l) (h2l_le_t : 2 * l ≤ t)
    (hlen_ge : ∀ j : Fin m, t ≤ (left j).length)
    (hcount_le : ∀ i : Fin a, ∑ j : Fin m, (left j).count i ≤ t)
    (h30l_lt_m : 30 * l < m)
    (hexp_lt : ((∑ j : Fin m, (left j).length : ℕ) : ℝ) *
      Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) < 1) :
    ∃ u : ∀ j : Fin m, Fin ((left j).length - l + 1),
      ∀ i : Fin a,
        10 * (Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card < m := by
  have hpos := prob_lemma left ht_pos hl_pos h2l_le_t hlen_ge hcount_le h30l_lt_m hexp_lt
  obtain ⟨u, hu, _⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
  refine ⟨u, fun i ↦ ?_⟩
  have hi : ((Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card : ℝ) <
      (m : ℝ) / 10 := hu i
  have hR : ((10 * (Finset.univ.filter fun j : Fin m ↦ i ∈ substack left l u j).card : ℕ) : ℝ) <
      (m : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hR

/-! ### Greedy removal algorithm -/

private theorem pop_accessibleColors_erase_subset {m a : ℕ} {Color : Type*} [DecidableEq Color]
    {cfg : TwoLayerCubesConfig m a Color} {j : Fin m} {i : Fin a} {c₀ : Color}
    (hl : (cfg.left j).head? = some i) (hr : (cfg.right i).head? = some c₀) :
    cfg.accessibleColors.erase c₀ ⊆ (cfg.pop j).accessibleColors := by
  intro c hc
  obtain ⟨hc_ne, hc_mem⟩ := Finset.mem_erase.mp hc
  rw [cfg.mem_accessibleColors_iff] at hc_mem
  rw [(cfg.pop j).mem_accessibleColors_iff]
  obtain ⟨j', i', hlj', hri'⟩ := hc_mem
  cases hlj_eq : cfg.left j with
  | nil => simp [hlj_eq] at hl
  | cons i₁ rest =>
    simp only [hlj_eq, List.head?_cons, Option.some.injEq] at hl
    subst hl
    have hi'_ne : i' ≠ i₁ := by
      intro heq
      subst heq
      rw [hr] at hri'
      exact hc_ne (Option.some.inj hri').symm
    have hj'_ne : j' ≠ j := by
      intro heq
      subst heq
      rw [hlj_eq] at hlj'
      simp only [List.head?_cons, Option.some.injEq] at hlj'
      exact hi'_ne hlj'.symm
    refine ⟨j', i', ?_, ?_⟩
    · rw [cfg.pop_left_eq, Function.update_of_ne hj'_ne]
      exact hlj'
    · rw [cfg.pop_right_of_cons hlj_eq, Function.update_of_ne hi'_ne]
      exact hri'

private theorem pop_accessibleColors_subset_of_avoid {m a : ℕ} {Color : Type*} [DecidableEq Color]
    {cfg : TwoLayerCubesConfig m a Color} {j : Fin m} {i : Fin a}
    (hl : (cfg.left j).head? = some i) {i₁ i₂ : Fin a}
    (hcover : ∀ c ∈ cfg.accessibleColors,
      ∃ j' : Fin m, ∃ i' : Fin a, (i' = i₁ ∨ i' = i₂) ∧ cfg.GivesAccess j' i' c)
    (hne1 : i ≠ i₁) (hne2 : i ≠ i₂) :
    cfg.accessibleColors ⊆ (cfg.pop j).accessibleColors := by
  intro c hc
  obtain ⟨j', i', hi'_or, hlj', hri'⟩ := hcover c hc
  cases hlj_eq : cfg.left j with
  | nil => simp [hlj_eq] at hl
  | cons i₀ rest =>
    simp only [hlj_eq, List.head?_cons, Option.some.injEq] at hl
    subst hl
    have hi'_ne : i' ≠ i₀ := by
      rcases hi'_or with rfl | rfl
      · exact hne1.symm
      · exact hne2.symm
    have hj'_ne : j' ≠ j := by
      intro heq
      subst heq
      rw [hlj_eq] at hlj'
      simp only [List.head?_cons, Option.some.injEq] at hlj'
      exact hi'_ne hlj'.symm
    rw [(cfg.pop j).mem_accessibleColors_iff]
    refine ⟨j', i', ?_, ?_⟩
    · rw [cfg.pop_left_eq, Function.update_of_ne hj'_ne]
      exact hlj'
    · rw [cfg.pop_right_of_cons hlj_eq, Function.update_of_ne hi'_ne]
      exact hri'

private theorem exists_two_label_cover {m a : ℕ} {Color : Type*} [DecidableEq Color]
    {cfg : TwoLayerCubesConfig m a Color} (hne : cfg.accessibleColors.Nonempty)
    (hle : cfg.accessibleColors.card ≤ 2) :
    ∃ i₁ i₂ : Fin a, ∀ c ∈ cfg.accessibleColors,
      ∃ j' : Fin m, ∃ i' : Fin a, (i' = i₁ ∨ i' = i₂) ∧ cfg.GivesAccess j' i' c := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have h1 : cfg.accessibleColors.card = 1 := by
      have := Finset.card_pos.mpr hne; omega
    obtain ⟨c₁, hc₁⟩ := Finset.card_eq_one.mp h1
    have hc₁_mem : c₁ ∈ cfg.accessibleColors := by rw [hc₁]; simp
    obtain ⟨j₁, i₁, hacc₁⟩ := (cfg.mem_accessibleColors_iff c₁).mp hc₁_mem
    refine ⟨i₁, i₁, fun c hc ↦ ?_⟩
    rw [hc₁, Finset.mem_singleton] at hc
    subst hc
    exact ⟨j₁, i₁, Or.inl rfl, hacc₁⟩
  · obtain ⟨c₁, c₂, hne12, hpair⟩ := Finset.card_eq_two.mp heq
    have hc₁_mem : c₁ ∈ cfg.accessibleColors := by rw [hpair]; simp
    have hc₂_mem : c₂ ∈ cfg.accessibleColors := by rw [hpair]; simp
    obtain ⟨j₁, i₁, hacc₁⟩ := (cfg.mem_accessibleColors_iff c₁).mp hc₁_mem
    obtain ⟨j₂, i₂, hacc₂⟩ := (cfg.mem_accessibleColors_iff c₂).mp hc₂_mem
    refine ⟨i₁, i₂, fun c hc ↦ ?_⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨j₁, i₁, Or.inl rfl, hacc₁⟩
    · exact ⟨j₂, i₂, Or.inr rfl, hacc₂⟩

private theorem accessibleColors_nonempty_of_left_nonempty {m a : ℕ} {Color : Type*}
    [DecidableEq Color] {cfg : TwoLayerCubesConfig m a Color} (hm : 0 < m)
    (hM : cfg.IsMatched) (hleft : ∀ j : Fin m, cfg.left j ≠ []) :
    cfg.accessibleColors.Nonempty := by
  let j0 : Fin m := ⟨0, hm⟩
  cases hlj : cfg.left j0 with
  | nil => exact absurd hlj (hleft j0)
  | cons i rest =>
    have hhead : (cfg.left j0).head? = some i := by simp [hlj]
    have hri_ne : cfg.right i ≠ [] := TwoLayerCubesConfig.right_ne_nil_of_head hM hhead
    cases hri : cfg.right i with
    | nil => exact absurd hri hri_ne
    | cons c rtail =>
      exact ⟨c, (cfg.mem_accessibleColors_iff c).mpr ⟨j0, i, hhead, by simp [hri]⟩⟩

/-- **Greedy removal solution to the Second Cubes Problem**:
Given a matched two-layer configuration with every color appearing at most `t` times and a good
substack choice `u` (each label in `< m / 10` length-`l` substacks), there exists a valid walk of
length `L` and a starting index `s ≤ L` such that `L - s + 1 ≥ ((m + 1) / 2) * (l - 1) - t + 1`
(specifically, there is a sub-segment of `T - t + 1` consecutive states with
`T ≥ ((m + 1) / 2) * (l - 1)`) where every state has at least `2` accessible colors. -/
theorem twoLayerCubes_greedy_walk {m a t l : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg₀ : TwoLayerCubesConfig m a Color)
    (hm : 0 < m) (hl : 2 ≤ l) (hM₀ : cfg₀.IsMatched)
    (hcol₀ : ∀ c : Color, cfg₀.colorCount c ≤ t)
    (hlen : ∀ j : Fin m, l ≤ (cfg₀.left j).length)
    (u : ∀ j : Fin m, Fin ((cfg₀.left j).length - l + 1))
    (hgood : ∀ i : Fin a,
      10 * (Finset.univ.filter fun j : Fin m ↦ i ∈ substack cfg₀.left l u j).card < m) :
    ∃ L T s : ℕ, ∃ w : Fin (L + 1) → TwoLayerCubesConfig m a Color,
      IsTwoLayerWalk w ∧ w 0 = cfg₀ ∧
      ((m + 1) / 2) * (l - 1) ≤ T ∧
      ∃ hsT : s + T ≤ L,
      (∀ r : ℕ, ∀ hr : r ≤ T, t ≤ r → 2 ≤ (w ⟨s + r, by omega⟩).accessibleColors.card) := by
 -- Phase 1: strip the top `u j` cubes above each chosen substack.
  have hd_le : ∀ j : Fin m, (u j).val ≤ (cfg₀.left j).length := fun j ↦ by
    have := (u j).isLt; have := hlen j; omega
  obtain ⟨L₁, w₁, hw₁, hw₁0, hw₁_left⟩ := drop_prefix_twoLayerWalk cfg₀ (fun j ↦ (u j).val) hd_le
  let cfg₁ := w₁ (Fin.last L₁)
  have hwalk_invar : ∀ {K : ℕ} {w : Fin (K + 1) → TwoLayerCubesConfig m a Color},
      IsTwoLayerWalk w → (w 0).IsMatched →
      (∀ k : Fin (K + 1), (w k).IsMatched ∧ ∀ c, (w k).colorCount c ≤ (w 0).colorCount c) := by
    intro K w hw hMinit k
    induction k using Fin.induction with
    | zero => exact ⟨hMinit, fun _ ↦ le_rfl⟩
    | succ k ih =>
      obtain ⟨j, _, hstep⟩ := hw k.val k.isLt
      have hsucc : k.succ = ⟨k.val + 1, by omega⟩ := Fin.ext rfl
      have hcast : k.castSucc = ⟨k.val, by omega⟩ := Fin.ext rfl
      rw [hsucc, hstep, ← hcast]
      exact ⟨TwoLayerCubesConfig.pop_isMatched ih.1 j,
        fun c ↦ (TwoLayerCubesConfig.colorCount_pop_le _ j c).trans (ih.2 c)⟩
  have hM₁ : cfg₁.IsMatched := (hwalk_invar hw₁ (hw₁0.symm ▸ hM₀) (Fin.last L₁)).1
  have hcol₁ : ∀ c : Color, cfg₁.colorCount c ≤ t := fun c ↦
    ((hwalk_invar hw₁ (hw₁0.symm ▸ hM₀) (Fin.last L₁)).2 c).trans (by rw [hw₁0]; exact hcol₀ c)
 -- Phase 2: greedy removal inside the substacks, keeping `popped j ≤ l - 1`.
  let GoodStep (c_cur c_next : TwoLayerCubesConfig m a Color) : Prop :=
    (2 ≤ c_cur.accessibleColors.card → 2 ≤ c_next.accessibleColors.card) ∧
    (∀ c : Color, c_cur.accessibleColors = {c} →
      c ∈ c_next.accessibleColors ∧ c_next.colorCount c + 1 = c_cur.colorCount c)
  have hgreedy :
      ∀ rem : ℕ, ∀ (cfg : TwoLayerCubesConfig m a Color) (popped : Fin m → ℕ),
        (∀ j : Fin m, popped j ≤ l - 1) →
        m * (l - 1) - ∑ j : Fin m, popped j = rem →
        cfg.IsMatched →
        (∀ j : Fin m, cfg.left j = (cfg₁.left j).drop (popped j)) →
        ∃ T : ℕ, ∃ w₂ : Fin (T + 1) → TwoLayerCubesConfig m a Color,
          IsTwoLayerWalk w₂ ∧ w₂ 0 = cfg ∧
          ((m + 1) / 2) * (l - 1) ≤ (∑ j : Fin m, popped j) + T ∧
          (∀ r : ℕ, ∀ hr : r < T, GoodStep (w₂ ⟨r, by omega⟩) (w₂ ⟨r + 1, by omega⟩)) ∧
          (∀ r : Fin (T + 1), 1 ≤ (w₂ r).accessibleColors.card) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro cfg popped hpop_le hrem hM hleft_eq
      have hnonempty : ∀ j : Fin m, cfg.left j ≠ [] := by
        intro j
        rw [hleft_eq j, hw₁_left j, List.drop_drop]
        intro hnil
        have hlen_nil := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at hlen_nil
        have h1 := (u j).isLt
        have h2 := hpop_le j
        have h3 := hlen j
        omega
      have hacc_ne : cfg.accessibleColors.Nonempty :=
        accessibleColors_nonempty_of_left_nonempty hm hM hnonempty
      have hacc_pos : 1 ≤ cfg.accessibleColors.card := Finset.card_pos.mpr hacc_ne
      let E : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ popped j = l - 1
      let N : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ popped j < l - 1
      have hEN : E.card + N.card = m := by
        have hdisj : Disjoint E N := by
          rw [Finset.disjoint_left]
          intro j hjE hjN
          rw [Finset.mem_filter] at hjE hjN
          omega
        have hunion : E ∪ N = Finset.univ := by
          ext j
          simp only [E, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := hpop_le j
          omega
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      by_cases hdone : m ≤ 2 * E.card
      · have hE_ge : (m + 1) / 2 ≤ E.card := by omega
        have hsum_ge : ((m + 1) / 2) * (l - 1) ≤ ∑ j : Fin m, popped j := by
          calc ((m + 1) / 2) * (l - 1)
              ≤ E.card * (l - 1) := Nat.mul_le_mul_right _ hE_ge
            _ = ∑ _j ∈ E, (l - 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ = ∑ j ∈ E, popped j :=
                Finset.sum_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2).symm
            _ ≤ ∑ j : Fin m, popped j := Finset.sum_le_sum_of_subset (Finset.subset_univ E)
        exact ⟨0, fun _ ↦ cfg, fun _ ht ↦ absurd ht (by omega), rfl, by omega,
          fun _ ht ↦ absurd ht (by omega), fun _ ↦ hacc_pos⟩
      · -- Fewer than `m / 2` substacks are exhausted, so a valid greedy move exists!
        have h2N : m ≤ 2 * N.card := by omega
        have htop_mem_sub : ∀ j : Fin m, ∀ i : Fin a,
            (cfg.left j).head? = some i → i ∈ substack cfg₀.left l u j := by
          intro j i hi
          rw [hleft_eq j, hw₁_left j] at hi
          have hp_lt : popped j < l := by have := hpop_le j; omega
          have hlen_drop : l ≤ ((cfg₀.left j).drop (u j).val).length := by
            rw [List.length_drop]; have := (u j).isLt; have := hlen j; omega
          have hget : ((cfg₀.left j).drop (u j).val)[popped j]'(by omega) = i := by
            rw [List.head?_drop] at hi
            have hlt' : popped j < ((cfg₀.left j).drop (u j).val).length := by omega
            simp only [List.getElem?_eq_getElem hlt', Option.some.injEq] at hi
            exact hi
          unfold substack
          have htake_len : popped j < (((cfg₀.left j).drop (u j).val).take l).length := by
            rw [List.length_take]; omega
          have hget_take : (((cfg₀.left j).drop (u j).val).take l)[popped j]'htake_len = i := by
            rw [List.getElem_take]
            exact hget
          rw [← hget_take]
          exact List.getElem_mem htake_len
        have hstep_exists : ∃ j : Fin m, popped j < l - 1 ∧ GoodStep cfg (cfg.pop j) := by
          by_cases hge3 : 3 ≤ cfg.accessibleColors.card
          · have hN_pos : 0 < N.card := by omega
            obtain ⟨j, hjN⟩ := Finset.card_pos.mp hN_pos
            have hj_lt : popped j < l - 1 := (Finset.mem_filter.mp hjN).2
            cases hlj : cfg.left j with
            | nil => exact absurd hlj (hnonempty j)
            | cons i rest =>
              have hhead : (cfg.left j).head? = some i := by simp [hlj]
              have hri_ne : cfg.right i ≠ [] := TwoLayerCubesConfig.right_ne_nil_of_head hM hhead
              cases hri : cfg.right i with
              | nil => exact absurd hri hri_ne
              | cons c₀ rtail =>
                have hsub := pop_accessibleColors_erase_subset (c₀ := c₀) hhead (by simp [hri])
                refine ⟨j, hj_lt, fun _ ↦ ?_, fun c hc ↦ ?_⟩
                · have h1 := Finset.card_le_card hsub
                  have h2 : cfg.accessibleColors.card - 1 ≤ (cfg.accessibleColors.erase c₀).card :=
                    Finset.pred_card_le_card_erase
                  omega
                · rw [hc, Finset.card_singleton] at hge3
                  omega
          · have hle2 : cfg.accessibleColors.card ≤ 2 := by omega
            obtain ⟨i₁, i₂, hcover⟩ := exists_two_label_cover hacc_ne hle2
            let B₁ := Finset.univ.filter fun j : Fin m ↦ i₁ ∈ substack cfg₀.left l u j
            let B₂ := Finset.univ.filter fun j : Fin m ↦ i₂ ∈ substack cfg₀.left l u j
            have hB_lt : (B₁ ∪ B₂).card < N.card := by
              have h1 : 10 * B₁.card < m := hgood i₁
              have h2 : 10 * B₂.card < m := hgood i₂
              have h3 := Finset.card_union_le B₁ B₂
              omega
            obtain ⟨j, hjN, hjNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
            have hj_lt : popped j < l - 1 := (Finset.mem_filter.mp hjN).2
            cases hlj : cfg.left j with
            | nil => exact absurd hlj (hnonempty j)
            | cons i rest =>
              have hhead : (cfg.left j).head? = some i := by simp [hlj]
              have hi_in : i ∈ substack cfg₀.left l u j := htop_mem_sub j i hhead
              have hne1 : i ≠ i₁ := by
                intro heq; subst heq
                exact hjNot (Finset.mem_union_left B₂
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_in⟩))
              have hne2 : i ≠ i₂ := by
                intro heq; subst heq
                exact hjNot (Finset.mem_union_right B₁
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_in⟩))
              have hsub := pop_accessibleColors_subset_of_avoid hhead hcover hne1 hne2
              refine ⟨j, hj_lt, fun h2 ↦ h2.trans (Finset.card_le_card hsub), fun c hc ↦ ?_⟩
              have hri_ne : cfg.right i ≠ [] := TwoLayerCubesConfig.right_ne_nil_of_head hM hhead
              cases hri : cfg.right i with
              | nil => exact absurd hri hri_ne
              | cons c_pop rtail =>
                have hcpop_mem : c_pop ∈ cfg.accessibleColors :=
                  (cfg.mem_accessibleColors_iff c_pop).mpr ⟨j, i, hhead, by simp [hri]⟩
                rw [hc, Finset.mem_singleton] at hcpop_mem
                subst hcpop_mem
                refine ⟨hsub (by rw [hc]; simp),
                  cfg.colorCount_pop_eq_sub_one hhead (by simp [hri])⟩
        obtain ⟨j, hj_lt, hgood_step⟩ := hstep_exists
        let popped' := Function.update popped j (popped j + 1)
        have hpop'_le : ∀ k : Fin m, popped' k ≤ l - 1 := by
          intro k
          by_cases hk : k = j
          · subst hk; simp [popped']; omega
          · dsimp only [popped']; rw [Function.update_of_ne hk]; exact hpop_le k
        have hsum_upd : ∑ k : Fin m, popped' k = (∑ k : Fin m, popped k) + 1 := by
          have h1 := Finset.add_sum_erase Finset.univ popped' (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ popped (Finset.mem_univ j)
          have herase : ∑ k ∈ Finset.univ.erase j, popped' k =
              ∑ k ∈ Finset.univ.erase j, popped k :=
            Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
          have hself : popped' j = popped j + 1 := by simp [popped']
          rw [hself, herase] at h1
          omega
        have hsum_le_max : ∑ k : Fin m, popped' k ≤ m * (l - 1) := by
          calc ∑ k : Fin m, popped' k
              ≤ ∑ _k : Fin m, (l - 1) := Finset.sum_le_sum fun k _ ↦ hpop'_le k
            _ = m * (l - 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hrem' : m * (l - 1) - ∑ k : Fin m, popped' k < rem := by omega
        have hleft'_eq : ∀ k : Fin m, (cfg.pop j).left k = (cfg₁.left k).drop (popped' k) := by
          intro k
          rw [cfg.pop_left_eq]
          by_cases hk : k = j
          · subst hk
            simp only [popped', Function.update_self, hleft_eq k]
            rw [← List.drop_one, List.drop_drop, add_comm]
          · simp only [popped', Function.update_of_ne hk, hleft_eq k]
        obtain ⟨T', w', hw', hw'0, hT'_ge, hgood', hpos'⟩ :=
          ih (m * (l - 1) - ∑ k : Fin m, popped' k) hrem' (cfg.pop j) popped' hpop'_le rfl
            (TwoLayerCubesConfig.pop_isMatched hM j) hleft'_eq
        let w : Fin (T' + 2) → TwoLayerCubesConfig m a Color := Fin.cons cfg w'
        refine ⟨T' + 1, w, ?_, rfl, by omega, ?_, ?_⟩
        · intro r hr
          rcases r with _ | r
          · exact ⟨j, hnonempty j, by change w' 0 = cfg.pop j; exact hw'0⟩
          · exact hw' r (by omega)
        · intro r hr
          rcases r with _ | r
          · change GoodStep cfg (w' 0)
            rw [hw'0]
            exact hgood_step
          · exact hgood' r (by omega)
        · intro r
          refine Fin.cases hacc_pos (fun k ↦ hpos' k) r
  obtain ⟨T, w₂, hw₂, hw₂0, hT_ge, hgood₂, hpos₂⟩ :=
    hgreedy (m * (l - 1)) cfg₁ (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) (by simp) hM₁
      (fun j ↦ by simp)
  simp only [Finset.sum_const_zero, zero_add] at hT_ge
 -- Show that `|S r| ≥ 2` for every `r` with `t ≤ r ≤ T`.
  have hge2_stays : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ T),
      2 ≤ (w₂ ⟨a, by omega⟩).accessibleColors.card →
      2 ≤ (w₂ ⟨b, by omega⟩).accessibleColors.card := by
    intro a b hab hb ha
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ha
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact ha
      · exact (hgood₂ b (by omega)).1 (ih (by omega) (by omega) ha)
  have hge2_after_t : ∀ r : ℕ, ∀ hr : r ≤ T, t ≤ r →
      2 ≤ (w₂ ⟨r, by omega⟩).accessibleColors.card := by
    intro r hr htr
    by_contra hlt2
    have hcard_one : ∀ (k : ℕ) (hk : k ≤ r), (w₂ ⟨k, by omega⟩).accessibleColors.card = 1 := by
      intro k hk
      have hge1 := hpos₂ ⟨k, by omega⟩
      have hlt : ¬(2 ≤ (w₂ ⟨k, by omega⟩).accessibleColors.card) := fun h2 ↦
        hlt2 (hge2_stays k r hk hr h2)
      omega
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (hcard_one 0 (Nat.zero_le r))
    have hdec : ∀ (k : ℕ) (hk : k ≤ r),
        (w₂ ⟨k, by omega⟩).accessibleColors = {c₀} ∧
        (w₂ ⟨k, by omega⟩).colorCount c₀ + k = (w₂ 0).colorCount c₀ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨hc₀, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨hSk, hck⟩ := ih (by omega)
        obtain ⟨hc_mem, hcc_step⟩ := (hgood₂ k (by omega)).2 c₀ hSk
        have hSk1_card := hcard_one (k + 1) hk
        obtain ⟨c₁, hc₁⟩ := Finset.card_eq_one.mp hSk1_card
        rw [hc₁, Finset.mem_singleton] at hc_mem
        subst hc_mem
        exact ⟨hc₁, by omega⟩
    obtain ⟨hSr, hcr⟩ := hdec r le_rfl
    have hc₀_mem : c₀ ∈ (w₂ ⟨r, by omega⟩).accessibleColors := by rw [hSr]; simp
    obtain ⟨j, i, _, hri⟩ := ((w₂ ⟨r, by omega⟩).mem_accessibleColors_iff c₀).mp hc₀_mem
    have hpos_cnt : 1 ≤ (w₂ ⟨r, by omega⟩).colorCount c₀ := by
      have hmem_r : c₀ ∈ (w₂ ⟨r, by omega⟩).right i := List.mem_of_head? hri
      exact (Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem_r)).trans
        (Finset.single_le_sum (f := fun k : Fin a ↦ ((w₂ ⟨r, by omega⟩).right k).count c₀)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hle_t : (w₂ 0).colorCount c₀ ≤ t := by rw [hw₂0]; exact hcol₁ c₀
    omega
  obtain ⟨w, hw, hw0, _, _, hw_ge⟩ := concat_twoLayerWalk hw₁ hw₂ hw₂0.symm
  refine ⟨L₁ + T, T, L₁, w, hw, hw0.trans hw₁0, hT_ge, le_rfl, fun r hr htr ↦ ?_⟩
  rw [hw_ge ⟨r, by omega⟩]
  exact hge2_after_t r hr htr

end CslibFrontier.Computability.Circuit.SortingNetwork
