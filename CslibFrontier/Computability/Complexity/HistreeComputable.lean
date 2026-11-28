/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Complexity.HistreeWalk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.LinearWordOps

/-!
# Multi-Tape History-Tree Comparator and Length-Doubling Avoidance Algorithm

This module assembles the unconditionally length-clamped multi-tape Turing machine realization
`compareHistreeClamped` of the `O(m)`-query history-tree comparator `compareHistree`, proves its
exact equivalence with `compareHistree` on valid witnesses and its `O((m + 1) * (T + 1))` time and
`O(T + |π₁| + |π₂| + 1)` space bounds, and derives the unified total-order and single-valued `FS₂P`
algorithm for length-doubling range avoidance (`m → 2m`, `m ≥ 1`), all under standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.encOrdering`: fixed 2-bit encoding of `Ordering`.
* `CslibFrontier.Complexity.compareOrderedClamped`: length-clamped ordered comparator on
  `HistreeWit`.
* `CslibFrontier.Complexity.compareHistreeClamped`: length-clamped symmetric comparator on
  `HistreeWit`.

## Main results

* `CslibFrontier.Complexity.compareHistreeClamped_eq`: on valid witnesses, `compareHistreeClamped`
  agrees identically with `compareHistree`.
* `CslibFrontier.Complexity.computableInO_compareHistreeClamped`: `compareHistreeClamped` runs in
  time `O((m + 1) * (T + 1) + |enc π₁| + |enc π₂| + 1)` and space `O(T + |enc π₁| + |enc π₂| + 1)`.
* `CslibFrontier.Complexity.avoid_double_order_and_fs2p_of_computableInO`: unified `O((m + 1) * (T +
  1))` total-order (`IsTotalOrderOnLen`) and single-valued `FS₂P` algorithm for uniform
  length-doubling generators `F n : {0, 1}^{m n} → {0, 1}^{2 * m n}` (`m n ≥ 1`).

-/

namespace CslibFrontier.Complexity

open Cslib Turing Turing.MultiTapeTM

public section

/-! ### Fixed 2-bit encoding of `Ordering` -/

/-- Canonical 2-bit encoding of `Ordering`. -/
@[expose] def encOrdering : Ordering ↪ List Bool where
  toFun
    | .lt => [false, false]
    | .eq => [false, true]
    | .gt => [true, false]
  inj' a b h := by cases a <;> cases b <;> simp_all

@[simp] theorem length_encOrdering (o : Ordering) : (encOrdering o).length = 2 := by
  cases o <;> rfl

/-! ### Clamped comparator `compareOrderedClamped` and `compareHistreeClamped` -/

/-- Length-clamped strict-ancestor / off-path branch of `compareOrderedClamped`. -/
@[expose] def compareStrictClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (π₁ π₂ : HistreeWit) : Ordering :=
  let u₁ := π₁.node.take (m n)
  let u₂ := π₂.node.take (m n)
  let d := lcpLen u₁ u₂
  let zs₁ := π₁.leftLabels.take (m n)
  let zs₂ := π₂.leftLabels.take (m n)
  let z1d := (zs₁.drop d).headD []
  let z2d := (zs₂.drop d).headD []
  if decide (d = u₂.length) && u₁.getD d false && decide (z1d ≠ π₂.leftChild) then
    if descendDisagreeClamped m F n (u₁.take d ++ [false]) z1d π₂.leftChild then .lt else .gt
  else
    let cInit :=
      if d = u₂.length then
        if u₁.getD d false then π₂.rightChild else π₂.leftChild
      else z2d
    let res := walkDisagreeClamped m F n u₁ d zs₁ cInit
    match res.2 with
    | some (r, a₁, a₂) =>
      if descendDisagreeClamped m F n r a₁ a₂ then .lt else .gt
    | none =>
      let out := F n (res.1.take (m n))
      let c₀ := out.take (m n)
      let c₁ := (out.drop (m n)).take (m n)
      if π₁.leftChild ≠ c₀ then
        if descendDisagreeClamped m F n (u₁ ++ [false]) π₁.leftChild c₀ then .lt else .gt
      else if π₁.rightChild ≠ c₁ then
        if descendDisagreeClamped m F n (u₁ ++ [true]) π₁.rightChild c₁ then .lt else .gt
      else .gt

/-- Length-clamped ordered comparator on `HistreeWit`. -/
@[expose] def compareOrderedClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (π₁ π₂ : HistreeWit) : Ordering :=
  let u₁ := π₁.node.take (m n)
  let u₂ := π₂.node.take (m n)
  let d := lcpLen u₁ u₂
  let zs₁ := π₁.leftLabels.take (m n)
  let zs₂ := π₂.leftLabels.take (m n)
  match findFirstActiveDiffFast u₁ d zs₁ zs₂ with
  | some (i, a₁, a₂) =>
    if descendDisagreeClamped m F n (u₁.take i ++ [false]) a₁ a₂ then .lt else .gt
  | none =>
    if u₁ = u₂ then
      if π₁.leftChild ≠ π₂.leftChild then
        if descendDisagreeClamped m F n (u₁ ++ [false]) π₁.leftChild π₂.leftChild then .lt else .gt
      else if π₁.rightChild ≠ π₂.rightChild then
        if descendDisagreeClamped m F n (u₁ ++ [true]) π₁.rightChild π₂.rightChild then .lt else .gt
      else .eq
    else compareStrictClamped m F n π₁ π₂

/-- Length-clamped symmetric comparator on `HistreeWit`. -/
@[expose] def compareHistreeClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (π₁ π₂ : HistreeWit) : Ordering :=
  if postOrderLT (π₂.node.take (m n)) (π₁.node.take (m n)) then
    (compareOrderedClamped m F n π₂ π₁).swap
  else
    compareOrderedClamped m F n π₁ π₂

/-! ### Exact equivalence with `compareHistree` on valid witnesses -/

private lemma headD_drop_eq_getD {α : Type*} (l : List α) (k : ℕ) (d : α) :
    (l.drop k).headD d = l.getD k d := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    cases hd : l.drop k with
    | nil => have := congrArg List.length hd; simp at this; omega
    | cons a rest =>
      have h0 : (l.drop k)[0]? = some (l[k]'hk) := by
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk]
      rw [hd] at h0; simpa using h0
  · rw [List.drop_of_length_le (not_lt.mp hk), List.headD_nil,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hk), Option.getD_none]

private lemma length_getD_leftLabels {m : ℕ} {π : HistreeWit} (h : π.Valid m)
    {i : ℕ} (hi : i < m) : (π.leftLabels.getD i []).length = m := by
  have hi' : i < π.leftLabels.length := by rw [h.2.1]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact h.2.2.1 _ (List.getElem_mem hi')

private lemma walkDisagreeAux_lens {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m)
    {u₁ : List Bool} {zs₁ : List (List Bool)}
    (hu : u₁.length < m) (hzlen : zs₁.length = m) (hz : ∀ z ∈ zs₁, z.length = m) :
    ∀ rem i c, i + rem ≤ u₁.length → c.length = m →
      let res := walkDisagreeAux m F u₁ zs₁ i rem c none
      res.1.length = m ∧
      match res.2 with
      | none => True
      | some (r, a₁, a₂) => r.length ≤ m ∧ a₁.length = m ∧ a₂.length = m := by
  intro rem
  induction rem with
  | zero =>
    intro i c _ hc
    rw [walkDisagreeAux_zero]
    exact ⟨hc, trivial⟩
  | succ rem ih =>
    intro i c hrem hc
    have hFlen : (F c).length = 2 * m := hF c hc
    have hc0 : ((F c).take m).length = m := by simp [hFlen]; omega
    have hc1 : ((F c).drop m).length = m := by simp [hFlen]; omega
    have hilt : i < u₁.length := by omega
    have him : i < m := hilt.trans hu
    have hzi : (zs₁.getD i []).length = m := by
      have hi' : i < zs₁.length := by rw [hzlen]; exact him
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hz _ (List.getElem_mem hi')
    have hsome : ∀ (k a : ℕ) (b : List Bool) (p : List Bool × List Bool × List Bool),
        walkDisagreeAux m F u₁ zs₁ a k b (some p) = (b, some p) := by
      intro k; cases k <;> intro _ _ _ <;> rfl
    change let res := (let out := F c
      let c₀ := out.take m
      let c₁ := out.drop m
      if u₁.getD i false = true then
        let z := zs₁.getD i []
        if z ≠ c₀ then
          walkDisagreeAux m F u₁ zs₁ (i + 1) rem c₁ (some (u₁.take i ++ [false], z, c₀))
        else walkDisagreeAux m F u₁ zs₁ (i + 1) rem c₁ none
      else walkDisagreeAux m F u₁ zs₁ (i + 1) rem c₀ none)
      res.1.length = m ∧
      match res.2 with
      | none => True
      | some (r, a₁, a₂) => r.length ≤ m ∧ a₁.length = m ∧ a₂.length = m
    dsimp only
    cases u₁.getD i false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) ((F c).take m) (by omega) hc0
    · simp only [↓reduceIte]
      by_cases hne : zs₁.getD i [] ≠ (F c).take m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hne), hsome]
        have hlen : (u₁.take i ++ [false]).length ≤ m := by
          simp only [List.length_append, List.length_singleton]
          have := List.length_take_le' i u₁; omega
        exact ⟨hc1, hlen, hzi, hc0⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
        exact ih (i + 1) ((F c).drop m) (by omega) hc1

private lemma compareOrderedClamped_eq {m : ℕ → ℕ} {F : ℕ → List Bool → List Bool} {n : ℕ}
    (hF : ∀ x, x.length = m n → (F n x).length = 2 * m n)
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid (m n)) (h2 : π₂.Valid (m n))
    (hle : postOrderLT π₂.node π₁.node = false) :
    compareOrderedClamped m F n π₁ π₂ = compareOrdered (m n) (F n) π₁ π₂ := by
  have hu1 : π₁.node.take (m n) = π₁.node := List.take_of_length_le h1.1.le
  have hu2 : π₂.node.take (m n) = π₂.node := List.take_of_length_le h2.1.le
  have hzs1 : π₁.leftLabels.take (m n) = π₁.leftLabels := List.take_of_length_le h1.2.1.le
  have hzs2 : π₂.leftLabels.take (m n) = π₂.leftLabels := List.take_of_length_le h2.2.1.le
  set d := lcpLen π₁.node π₂.node
  have hd1 : d ≤ π₁.node.length := lcpLen_le_left π₁.node π₂.node
  have hd2 : d ≤ π₂.node.length := lcpLen_le_right π₁.node π₂.node
  have hfast : findFirstActiveDiffFast π₁.node d π₁.leftLabels π₂.leftLabels =
      findFirstActiveDiff π₁.node d π₁.leftLabels π₂.leftLabels :=
    findFirstActiveDiffFast_eq hd1 (hd1.trans (h1.1.le.trans h1.2.1.symm.le))
      (hd2.trans (h2.1.le.trans h2.2.1.symm.le))
  unfold compareOrderedClamped
  dsimp only
  rw [hu1, hu2, hzs1, hzs2, hfast]
  change (match findFirstActiveDiff π₁.node d π₁.leftLabels π₂.leftLabels with
    | some (i, a₁, a₂) =>
      if descendDisagreeClamped m F n (π₁.node.take i ++ [false]) a₁ a₂ then Ordering.lt
      else Ordering.gt
    | none =>
      if π₁.node = π₂.node then
        if π₁.leftChild ≠ π₂.leftChild then
          if descendDisagreeClamped m F n (π₁.node ++ [false]) π₁.leftChild π₂.leftChild then
            Ordering.lt
          else Ordering.gt
        else if π₁.rightChild ≠ π₂.rightChild then
          if descendDisagreeClamped m F n (π₁.node ++ [true]) π₁.rightChild π₂.rightChild then
            Ordering.lt
          else Ordering.gt
        else Ordering.eq
      else compareStrictClamped m F n π₁ π₂) =
    (match findFirstActiveDiff π₁.node d π₁.leftLabels π₂.leftLabels with
    | some (i, a₁, a₂) =>
      if descendDisagree (m n) (F n) (π₁.node.take i ++ [false]) a₁ a₂ then Ordering.lt
      else Ordering.gt
    | none =>
      if π₁.node = π₂.node then
        if π₁.leftChild ≠ π₂.leftChild then
          if descendDisagree (m n) (F n) (π₁.node ++ [false]) π₁.leftChild π₂.leftChild then
            Ordering.lt
          else Ordering.gt
        else if π₁.rightChild ≠ π₂.rightChild then
          if descendDisagree (m n) (F n) (π₁.node ++ [true]) π₁.rightChild π₂.rightChild then
            Ordering.lt
          else Ordering.gt
        else Ordering.eq
      else
        if d = π₂.node.length && π₁.node.getD d false &&
            decide (π₁.leftLabels.getD d [] ≠ π₂.leftChild) then
          if descendDisagree (m n) (F n) (π₁.node.take d ++ [false])
              (π₁.leftLabels.getD d []) π₂.leftChild then .lt else .gt
        else
          let cInit :=
            if d = π₂.node.length then
              if π₁.node.getD d false then π₂.rightChild else π₂.leftChild
            else π₂.leftLabels.getD d []
          let res := walkDisagreeAux (m n) (F n) π₁.node π₁.leftLabels
            (d + 1) (π₁.node.length - (d + 1)) cInit none
          match res.2 with
          | some (r, a₁, a₂) => if descendDisagree (m n) (F n) r a₁ a₂ then .lt else .gt
          | none =>
            let out := F n res.1
            let c₀ := out.take (m n)
            let c₁ := out.drop (m n)
            if π₁.leftChild ≠ c₀ then
              if descendDisagree (m n) (F n) (π₁.node ++ [false]) π₁.leftChild c₀ then .lt else .gt
            else if π₁.rightChild ≠ c₁ then
              if descendDisagree (m n) (F n) (π₁.node ++ [true]) π₁.rightChild c₁ then .lt else .gt
            else .gt)
  have hspec := findFirstActiveDiff_spec π₁.node d π₁.leftLabels π₂.leftLabels
  cases hp1 : findFirstActiveDiff π₁.node d π₁.leftLabels π₂.leftLabels with
  | some val =>
    rcases val with ⟨i, a₁, a₂⟩
    dsimp only
    rw [hp1] at hspec
    rcases hspec with ⟨hid, _, ha1, ha2, _, _⟩
    have him : i < m n := by have := h1.1; omega
    have hr : (π₁.node.take i ++ [false]).length ≤ m n := by
      simp only [List.length_append, List.length_singleton]
      have := List.length_take_le i π₁.node; omega
    rw [descendDisagreeClamped_eq hF hr (ha1 ▸ length_getD_leftLabels h1 him)
      (ha2 ▸ length_getD_leftLabels h2 him)]
  | none =>
    by_cases hne : π₁.node = π₂.node
    · simp only [hne, ↓reduceIte]
      have hr0 : (π₂.node ++ [false]).length ≤ m n := by simp; have := h2.1; omega
      have hr1 : (π₂.node ++ [true]).length ≤ m n := by simp; have := h2.1; omega
      rw [descendDisagreeClamped_eq hF hr0 h1.2.2.2.1 h2.2.2.2.1,
        descendDisagreeClamped_eq hF hr1 h1.2.2.2.2 h2.2.2.2.2]
    · simp only [hne, ↓reduceIte]
      have hlt12 : postOrderLT π₁.node π₂.node = true := by
        rcases postOrderLT_trichotomy π₁.node π₂.node with h | h | h
        · exact h
        · exact absurd h hne
        · rw [h] at hle; exact Bool.noConfusion hle
      have hdiv := (postOrderLT_iff_prefix_or_diff π₁.node π₂.node).mp hlt12
      have hd_lt1 : d < π₁.node.length := by
        rcases hdiv with ⟨hd, hlen⟩ | ⟨hu, _, _, _⟩ <;> omega
      have hdm : d < m n := hd_lt1.trans h1.1
      unfold compareStrictClamped
      dsimp only
      rw [hu1, hu2, hzs1, hzs2, headD_drop_eq_getD, headD_drop_eq_getD]
      have hd_def : lcpLen π₁.node π₂.node = d := rfl
      simp only [hd_def]
      by_cases hmid : (decide (d = π₂.node.length) && π₁.node.getD d false &&
          decide (π₁.leftLabels.getD d [] ≠ π₂.leftChild)) = true
      · simp only [hmid, ↓reduceIte]
        have hr : (π₁.node.take d ++ [false]).length ≤ m n := by
          simp only [List.length_append, List.length_singleton]
          have := List.length_take_le d π₁.node; omega
        rw [descendDisagreeClamped_eq hF hr (length_getD_leftLabels h1 hdm) h2.2.2.2.1]
      · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
        set cInit := if d = π₂.node.length then
          if π₁.node.getD d false then π₂.rightChild else π₂.leftChild
          else π₂.leftLabels.getD d []
        have hcInit : cInit.length = m n := by
          dsimp only [cInit]
          split_ifs
          · exact h2.2.2.2.2
          · exact h2.2.2.2.1
          · exact length_getD_leftLabels h2 hdm
        rw [walkDisagreeClamped_eq hF h1.1 hd_lt1 h1.2.1 h1.2.2.1 hcInit]
        have hwlens := walkDisagreeAux_lens hF h1.1 h1.2.1 h1.2.2.1
          (π₁.node.length - (d + 1)) (d + 1) cInit (by omega) hcInit
        dsimp only at hwlens
        set res := walkDisagreeAux (m n) (F n) π₁.node π₁.leftLabels
          (d + 1) (π₁.node.length - (d + 1)) cInit none
        cases hres2 : res.2 with
        | some val =>
          rcases val with ⟨r, a₁, a₂⟩
          rw [hres2] at hwlens
          rcases hwlens.2 with ⟨hr, ha1, ha2⟩
          dsimp only
          rw [descendDisagreeClamped_eq hF hr ha1 ha2]
        | none =>
          have hres1 : res.1.length = m n := hwlens.1
          have hFout : (F n res.1).length = 2 * m n := hF res.1 hres1
          have hc0 : ((F n res.1).take (m n)).length = m n := by simp [hFout]; omega
          have hc1 : ((F n res.1).drop (m n)).length = m n := by simp [hFout]; omega
          have hr0 : (π₁.node ++ [false]).length ≤ m n := by simp; have := h1.1; omega
          have hr1 : (π₁.node ++ [true]).length ≤ m n := by simp; have := h1.1; omega
          dsimp only
          rw [List.take_of_length_le hres1.le, List.take_of_length_le hc1.le,
            descendDisagreeClamped_eq hF hr0 h1.2.2.2.1 hc0,
            descendDisagreeClamped_eq hF hr1 h1.2.2.2.2 hc1]

/-- On valid witnesses (`π₁.Valid (m n)` and `π₂.Valid (m n)`), `compareHistreeClamped` agrees
identically with `compareHistree`. -/
theorem compareHistreeClamped_eq {m : ℕ → ℕ} {F : ℕ → List Bool → List Bool} {n : ℕ}
    (hF : ∀ x, x.length = m n → (F n x).length = 2 * m n)
    {π₁ π₂ : HistreeWit} (h1 : π₁.Valid (m n)) (h2 : π₂.Valid (m n)) :
    compareHistreeClamped m F n π₁ π₂ = compareHistree (m n) (F n) π₁ π₂ := by
  have hu1 : π₁.node.take (m n) = π₁.node := List.take_of_length_le h1.1.le
  have hu2 : π₂.node.take (m n) = π₂.node := List.take_of_length_le h2.1.le
  unfold compareHistreeClamped
  change (if postOrderLT (π₂.node.take (m n)) (π₁.node.take (m n)) = true then
      (compareOrderedClamped m F n π₂ π₁).swap else compareOrderedClamped m F n π₁ π₂) =
    if postOrderLT π₂.node π₁.node = true then
      (compareOrdered (m n) (F n) π₂ π₁).swap else compareOrdered (m n) (F n) π₁ π₂
  rw [hu1, hu2]
  split_ifs with hlt
  · rw [compareOrderedClamped_eq hF h2 h1 (postOrderLT_asymm hlt)]
  · rw [compareOrderedClamped_eq hF h1 h2 (Bool.eq_false_iff.mpr hlt)]

/-! ### Multi-tape complexity of `compareHistreeClamped` -/

private theorem computableInO_swapOrdering :
    ComputableInO Ordering.swap encOrdering encOrdering (fun _ => 1) (fun _ => 1) := by
  have hid : ComputableInO (fun o : Ordering => encOrdering o) encOrdering encBits
      (fun o => (encOrdering o).length) (fun o => (encOrdering o).length) :=
    (ComputableInO.id' (encMid := encOrdering)).of_enc_eq (g := fun o => encOrdering o)
      (encC := encBits) fun _ => rfl
  have hlt := computableInO_eqWords_linear.comp
    (hid.prod (ComputableInO.constZero (encIn := encOrdering) (encMid := encBits) [false, false]))
  have hgt := computableInO_eqWords_linear.comp
    (hid.prod (ComputableInO.constZero (encIn := encOrdering) (encMid := encBits) [true, false]))
  have hsw := hlt.ite (ComputableInO.constZero (encIn := encOrdering) (encMid := encOrdering) .gt)
    (hgt.ite (ComputableInO.constZero (encIn := encOrdering) (encMid := encOrdering) .lt)
      (ComputableInO.constZero (encIn := encOrdering) (encMid := encOrdering) .eq))
  refine (hsw.of_enc_eq fun o => by cases o <;> rfl).mono 64 (fun o => ?_) (fun o => ?_) <;>
    · simp only [Function.comp_apply, length_encOrdering, List.length_cons, List.length_nil]
      split_ifs <;> omega

private theorem computableInO_boolToOrd :
    ComputableInO (fun b : Bool => if b then Ordering.lt else Ordering.gt) encBool encOrdering
      (fun _ => 1) (fun _ => 1) := by
  have h := (ComputableInO.id' (encMid := encBool)).ite
    (ComputableInO.constZero (encIn := encBool) (encMid := encOrdering) Ordering.lt)
    (ComputableInO.constZero (encIn := encBool) (encMid := encOrdering) Ordering.gt)
  refine (h.of_enc_eq fun _ => rfl).mono 8 (fun b => ?_) (fun b => ?_) <;>
    · simp only [encBool_apply, List.length_singleton]; split_ifs <;> omega

private lemma length_encList_take_le_hc (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.take k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with
    | zero => simp [encList_nil]
    | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      exact Nat.add_le_add_left (ih k) _

private lemma length_encList_drop_le_hc (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.drop k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

private lemma length_headD_le_encList_hc (l : List (List Bool)) :
    (l.headD []).length ≤ (encList encBits l).length := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.headD_cons, encList_cons, List.length_append, length_frame, encBits_apply]; omega

private lemma computableInO_witFields {α : Type} {encA : α ↪ List Bool}
    {f : α → HistreeWit} {T S : α → ℕ}
    (hf : ComputableInO f encA encHistreeWit T S) :
    ComputableInO (fun a => (f a).node) encA encBits
      (fun a => T a + (encHistreeWit (f a)).length)
      (fun a => S a + (encHistreeWit (f a)).length) ∧
    ComputableInO (fun a => (f a).leftLabels) encA (encList encBits)
      (fun a => T a + 2 * (encHistreeWit (f a)).length)
      (fun a => S a + 2 * (encHistreeWit (f a)).length) ∧
    ComputableInO (fun a => (f a).leftChild) encA encBits
      (fun a => T a + 3 * (encHistreeWit (f a)).length)
      (fun a => S a + 3 * (encHistreeWit (f a)).length) ∧
    ComputableInO (fun a => (f a).rightChild) encA encBits
      (fun a => T a + 3 * (encHistreeWit (f a)).length)
      (fun a => S a + 3 * (encHistreeWit (f a)).length) := by
  let encP := encPair encBits (encPair (encList encBits) (encPair encBits encBits))
  have hpair : ComputableInO
      (fun a => ((f a).node, ((f a).leftLabels, ((f a).leftChild, (f a).rightChild))))
      encA encP T S :=
    hf.of_enc_eq fun _ => rfl
  have hu := (ComputableInO.fst encBits (encPair (encList encBits) (encPair encBits encBits))).comp
    hpair
  have hr1 := (ComputableInO.snd encBits (encPair (encList encBits) (encPair encBits encBits))).comp
    hpair
  have hzs := (ComputableInO.fst (encList encBits) (encPair encBits encBits)).comp hr1
  have hr2 := (ComputableInO.snd (encList encBits) (encPair encBits encBits)).comp hr1
  have hlc := (ComputableInO.fst encBits encBits).comp hr2
  have hrc := (ComputableInO.snd encBits encBits).comp hr2
  refine ⟨hu.mono 1 (fun a => ?_) (fun a => ?_),
    hzs.mono 2 (fun a => ?_) (fun a => ?_),
    hlc.mono 2 (fun a => ?_) (fun a => ?_),
    hrc.mono 2 (fun a => ?_) (fun a => ?_)⟩ <;>
    · simp only [Function.comp_apply, length_encHistreeWit, length_encPair, encBits_apply]
      omega

private lemma computableInO_m_unary {m T : ℕ → ℕ}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1)) :
    ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
  refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
    · have := hm_le n; have := length_encNat_le_self (m n); omega

private lemma computableInO_compareInputs {m T : ℕ → ℕ}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1)) :
    let encIn := encPair encUnary (encPair encHistreeWit encHistreeWit)
    let B : ℕ × HistreeWit × HistreeWit → ℕ := fun q =>
      T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1
    ComputableInO (fun q : ℕ × HistreeWit × HistreeWit => q.1) encIn encUnary B B ∧
    ComputableInO (fun q : ℕ × HistreeWit × HistreeWit => m q.1) encIn encUnary B B ∧
    ComputableInO (fun q : ℕ × HistreeWit × HistreeWit => q.2.1) encIn encHistreeWit B B ∧
    ComputableInO (fun q : ℕ × HistreeWit × HistreeWit => q.2.2) encIn encHistreeWit B B := by
  have hm_u := computableInO_m_unary hm_le hm_comp
  have hn := ComputableInO.fst encUnary (encPair encHistreeWit encHistreeWit)
  have hpp := ComputableInO.snd encUnary (encPair encHistreeWit encHistreeWit)
  have hp1 := (ComputableInO.fst encHistreeWit encHistreeWit).comp hpp
  have hp2 := (ComputableInO.snd encHistreeWit encHistreeWit).comp hpp
  refine ⟨hn.mono 8 (fun q => ?_) (fun q => ?_), (hm_u.comp hn).mono 8 (fun q => ?_) (fun q => ?_),
    hp1.mono 8 (fun q => ?_) (fun q => ?_), hp2.mono 8 (fun q => ?_) (fun q => ?_)⟩ <;>
    · simp only [length_encPair, encUnary_apply, List.length_replicate]
      have := hm_le q.1; omega

private theorem computableInO_compareStrictClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun q : ℕ × HistreeWit × HistreeWit => compareStrictClamped m F q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encHistreeWit encHistreeWit)) encOrdering
      (fun q => (m q.1 + 1) * (T q.1 + 1) +
        (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1)
      (fun q => T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1) := by
  let encIn := encPair encUnary (encPair encHistreeWit encHistreeWit)
  let BT : ℕ × HistreeWit × HistreeWit → ℕ := fun q =>
    (m q.1 + 1) * (T q.1 + 1) + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1
  let BS : ℕ × HistreeWit × HistreeWit → ℕ := fun q =>
    T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1
  obtain ⟨CF, hCF⟩ := hF.length_le
  rcases computableInO_compareInputs hm_le hm_comp with ⟨hn, hmu, hp1, hp2⟩
  rcases computableInO_witFields hp1 with ⟨hu1r, hzs1r, hlc1, hrc1⟩
  rcases computableInO_witFields hp2 with ⟨hu2r, hzs2r, hlc2, hrc2⟩
  have hu1 := computableInO_takeBits.comp (hu1r.prod hmu)
  have hu2 := computableInO_takeBits.comp (hu2r.prod hmu)
  have hd := computableInO_lcpLen.comp (hu1.prod hu2)
  have hzs1 := ComputableInO.take' hzs1r hmu
  have hzs2 := ComputableInO.take' hzs2r hmu
  have hz1d := (ComputableInO.headD' (enc := encBits) []).comp_linear (ComputableInO.drop' hzs1 hd)
  have hz2d := (ComputableInO.headD' (enc := encBits) []).comp_linear (ComputableInO.drop' hzs2 hd)
  have heq_du2 := (computableInO_eq_linear encNat).comp
    ((ComputableInO.unaryToNat.comp hd).prod
      (ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hu2)))
  have hbit := computableInO_getDBits.comp (hu1.prod hd)
  have hne_z1l2 := ComputableInO.not' (computableInO_eqWords_linear.comp (hz1d.prod hlc2))
  have hcond_mid_raw := ComputableInO.and' (ComputableInO.and' heq_du2 hbit) hne_z1l2
  have hdesc := computableInO_descendDisagreeClamped hm_le hm_comp hF
  have hr_mid := ComputableInO.bitsAppend' (computableInO_takeBits.comp (hu1.prod hd))
    (ComputableInO.constZero (encIn := encIn) (encMid := encBits) [false])
  have hbr_mid_raw := computableInO_boolToOrd.comp
    (hdesc.comp (hn.prod (hr_mid.prod (hz1d.prod hlc2))))
  have hcInit_raw := heq_du2.ite (hbit.ite hrc2 hlc2) hz2d
  -- Common bounds helper for input pieces
  have hbase : ∀ q : ℕ × HistreeWit × HistreeWit,
      q.1 + m q.1 ≤ T q.1 ∧ T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) ∧
      (q.2.1.node.take (m q.1)).length ≤ m q.1 ∧ (q.2.2.node.take (m q.1)).length ≤ m q.1 ∧
      lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) ≤ m q.1 ∧
      (encList encBits (q.2.1.leftLabels.take (m q.1))).length ≤ (encHistreeWit q.2.1).length ∧
      (encList encBits (q.2.2.leftLabels.take (m q.1))).length ≤ (encHistreeWit q.2.2).length ∧
      (((q.2.1.leftLabels.take (m q.1)).drop
        (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).headD []).length ≤
        (encHistreeWit q.2.1).length ∧
      (((q.2.2.leftLabels.take (m q.1)).drop
        (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).headD []).length ≤
        (encHistreeWit q.2.2).length ∧
      q.2.1.leftChild.length + q.2.1.rightChild.length ≤ (encHistreeWit q.2.1).length ∧
      q.2.2.leftChild.length + q.2.2.rightChild.length ≤ (encHistreeWit q.2.2).length := fun q => by
    have h1 := hm_le q.1
    have h2 : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hu1_le : (q.2.1.node.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
    have hu2_le : (q.2.2.node.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
    have hd_le : lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) ≤ m q.1 :=
      (lcpLen_le_left _ _).trans hu1_le
    have hw1 := length_encHistreeWit q.2.1
    have hw2 := length_encHistreeWit q.2.2
    have hzs1_e : (encList encBits (q.2.1.leftLabels.take (m q.1))).length ≤
        (encList encBits q.2.1.leftLabels).length := length_encList_take_le_hc _ _
    have hzs2_e : (encList encBits (q.2.2.leftLabels.take (m q.1))).length ≤
        (encList encBits q.2.2.leftLabels).length := length_encList_take_le_hc _ _
    have hz1d_le := (length_headD_le_encList_hc
      ((q.2.1.leftLabels.take (m q.1)).drop
        (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1))))).trans
      ((length_encList_drop_le_hc (q.2.1.leftLabels.take (m q.1))
        (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).trans hzs1_e)
    have hz2d_le := (length_headD_le_encList_hc
      ((q.2.2.leftLabels.take (m q.1)).drop
        (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1))))).trans
      ((length_encList_drop_le_hc (q.2.2.leftLabels.take (m q.1))
        (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).trans hzs2_e)
    exact ⟨h1, h2, hu1_le, hu2_le, hd_le, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  have hcond_mid := by
    refine hcond_mid_raw.mono (T' := BS) (S' := BS) 256 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
        have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
        rcases hbase q with ⟨h1, _, _, hu2, hd, hzs1, _, hz1d, _, _, hlc2⟩
        have := (length_encNat_le_self _).trans hd
        have := (length_encNat_le_self _).trans hu2
        have := (length_encList_drop_le_hc (q.2.1.leftLabels.take (m q.1))
          (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).trans hzs1
        dsimp only [BS]; omega
  have hbr_mid := hbr_mid_raw.mono (T' := BT) (S' := BS) 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      List.length_append, List.length_singleton, encIn]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, h2, hu1, _, hd, hzs1, _, hz1d, _, _, hlc2⟩
    have := (List.length_take_le' (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))
      (q.2.1.node.take (m q.1))).trans hu1
    have := (length_encList_drop_le_hc (q.2.1.leftLabels.take (m q.1))
      (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).trans hzs1
    dsimp only [BT]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      List.length_append, List.length_singleton]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, _, hu1, _, hd, hzs1, _, hz1d, _, _, hlc2⟩
    have := (List.length_take_le' (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))
      (q.2.1.node.take (m q.1))).trans hu1
    have := (length_encList_drop_le_hc (q.2.1.leftLabels.take (m q.1))
      (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).trans hzs1
    dsimp only [BS]; omega)
  have hcInit := by
    refine hcInit_raw.mono (T' := BS) (S' := BS) 256 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
        have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
        rcases hbase q with ⟨h1, _, _, hu2, hd, _, hzs2, _, hz2d, _, hlc2⟩
        have := (length_encNat_le_self _).trans hd
        have := (length_encNat_le_self _).trans hu2
        have := (length_encList_drop_le_hc (q.2.2.leftLabels.take (m q.1))
          (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))).trans hzs2
        dsimp only [BS]; split_ifs <;> omega
  have hwalk_raw := (computableInO_walkDisagreeClamped hm_le hm_comp hF).comp
    (hn.prod (hu1.prod (hd.prod (hzs1.prod hcInit))))
  have hc_le_all : ∀ q : ℕ × HistreeWit × HistreeWit,
      (if decide (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) =
          (q.2.2.node.take (m q.1)).length) = true then
        if (q.2.1.node.take (m q.1)).getD (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1))) false = true then q.2.2.rightChild else q.2.2.leftChild
      else ((q.2.2.leftLabels.take (m q.1)).drop (lcpLen (q.2.1.node.take (m q.1))
        (q.2.2.node.take (m q.1)))).headD []).length ≤ (encHistreeWit q.2.2).length := fun q => by
    rcases hbase q with ⟨_, _, _, _, _, _, _, _, hz2d, _, hlc2⟩; split_ifs <;> omega
  have hwalk := hwalk_raw.mono (T' := BT) (S' := BS) 512 (fun q => by
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, h2, hu1, _, hd, hzs1, _, _, _, _, _⟩
    have hc_le := hc_le_all q; dsimp only [BT, BS] at hc_le ⊢; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, _, hu1, _, hd, hzs1, _, _, _, _, _⟩
    have hc_le := hc_le_all q; dsimp only [BS] at hc_le ⊢; omega)
  have hw1 := (ComputableInO.fst encBits
    (encOption (encPair encBits (encPair encBits encBits)))).comp hwalk
  have hw2 := (ComputableInO.snd encBits
    (encOption (encPair encBits (encPair encBits encBits)))).comp hwalk
  have hgot := hw2.optionGetD ([], [], [])
  have hgr := (ComputableInO.fst encBits (encPair encBits encBits)).comp hgot
  have hga := (ComputableInO.snd encBits (encPair encBits encBits)).comp hgot
  have hga1 := (ComputableInO.fst encBits encBits).comp hga
  have hga2 := (ComputableInO.snd encBits encBits).comp hga
  have hbr_some_raw := computableInO_boolToOrd.comp
    (hdesc.comp (hn.prod (hgr.prod (hga1.prod hga2))))
  have hout := hF.comp (hn.prod (computableInO_takeBits.comp (hw1.prod hmu)))
  have hc0 := computableInO_takeBits.comp (hout.prod hmu)
  have hc1 := computableInO_takeBits.comp ((computableInO_dropBits.comp (hout.prod hmu)).prod hmu)
  have hne0_raw := ComputableInO.not' (computableInO_eqWords_linear.comp (hlc1.prod hc0))
  have hne1_raw := ComputableInO.not' (computableInO_eqWords_linear.comp (hrc1.prod hc1))
  have hu1f := ComputableInO.bitsAppend' hu1
    (ComputableInO.constZero (encIn := encIn) (encMid := encBits) [false])
  have hu1t := ComputableInO.bitsAppend' hu1
    (ComputableInO.constZero (encIn := encIn) (encMid := encBits) [true])
  have hbr_c0_raw := computableInO_boolToOrd.comp (hdesc.comp (hn.prod (hu1f.prod (hlc1.prod hc0))))
  have hbr_c1_raw := computableInO_boolToOrd.comp (hdesc.comp (hn.prod (hu1t.prod (hrc1.prod hc1))))
  -- Common walk-output bounds
  let resOf (q : ℕ × HistreeWit × HistreeWit) :=
    let u1 := q.2.1.node.take (m q.1)
    let u2 := q.2.2.node.take (m q.1)
    let d := lcpLen u1 u2
    let zs1 := q.2.1.leftLabels.take (m q.1)
    let zs2 := q.2.2.leftLabels.take (m q.1)
    let cInit := if decide (d = u2.length) = true then
      if u1.getD d false = true then q.2.2.rightChild else q.2.2.leftChild
      else (zs2.drop d).headD []
    walkDisagreeClamped m F q.1 u1 d zs1 cInit
  have hres_bd : ∀ q : ℕ × HistreeWit × HistreeWit,
      (resOf q).1.length ≤ m q.1 ∧
      (encOption (encPair encBits (encPair encBits encBits)) (resOf q).2).length ≤ 8 * m q.1 + 10 ∧
      ((resOf q).2.getD ([], [], [])).1.length ≤ m q.1 + 1 ∧
      ((resOf q).2.getD ([], [], [])).2.1.length ≤ m q.1 ∧
      ((resOf q).2.getD ([], [], [])).2.2.length ≤ m q.1 ∧
      (F q.1 ((resOf q).1.take (m q.1))).length ≤ CF * (2 * BS q) := fun q => by
    have hinv := walkDisagreeClamped_lens m F q.1 (q.2.1.node.take (m q.1))
      (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))
      (q.2.1.leftLabels.take (m q.1))
      (if decide (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) =
          (q.2.2.node.take (m q.1)).length) = true then
        if (q.2.1.node.take (m q.1)).getD (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1))) false = true then q.2.2.rightChild else q.2.2.leftChild
        else ((q.2.2.leftLabels.take (m q.1)).drop (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1)))).headD [])
    refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_⟩
    · have h2 := hinv.2
      cases hEq : (resOf q).2 with
      | none => simp [encOption_none]
      | some val =>
        rw [hEq] at h2; rcases val with ⟨r, a1, a2⟩; rcases h2 with ⟨hr, ha1, ha2⟩
        simp only [encOption_some, List.length_cons, length_encPair, encBits_apply]; omega
    · have h2 := hinv.2; cases hEq : (resOf q).2 with
      | none => simp
      | some val => rw [hEq] at h2; exact h2.1
    · have h2 := hinv.2; cases hEq : (resOf q).2 with
      | none => simp
      | some val => rw [hEq] at h2; exact h2.2.1
    · have h2 := hinv.2; cases hEq : (resOf q).2 with
      | none => simp
      | some val => rw [hEq] at h2; exact h2.2.2
    · have h1 := hCF (q.1, (resOf q).1.take (m q.1))
      have h2 : ((resOf q).1.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
      have hmT := hm_le q.1
      simp only [encBits_apply] at h1
      exact h1.trans (Nat.mul_le_mul_left CF (by dsimp [BS]; omega))
  have hbr_some := hbr_some_raw.mono (T' := BT) (S' := BS) 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, h2, _, _, _, _, _, _, _, _, _⟩
    rcases hres_bd q with ⟨hr1, hr2, hg1, hg2, hg3, _⟩
    dsimp only [BT, BS, resOf] at hr1 hr2 hg1 hg2 hg3 ⊢; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, _, _, _, _, _, _, _, _, _, _⟩
    rcases hres_bd q with ⟨hr1, hr2, hg1, hg2, hg3, _⟩
    dsimp only [BS, resOf] at hr1 hr2 hg1 hg2 hg3 ⊢; omega)
  have hF_bd : ∀ q : ℕ × HistreeWit × HistreeWit,
      ((resOf q).1.take (m q.1)).length ≤ m q.1 ∧
      ((F q.1 ((resOf q).1.take (m q.1))).take (m q.1)).length ≤ m q.1 ∧
      ((F q.1 ((resOf q).1.take (m q.1))).drop (m q.1)).length ≤
        (F q.1 ((resOf q).1.take (m q.1))).length ∧
      (((F q.1 ((resOf q).1.take (m q.1))).drop (m q.1)).take (m q.1)).length ≤ m q.1 := fun q =>
    ⟨List.length_take_le _ _, List.length_take_le _ _, by simp, List.length_take_le _ _⟩
  let BT' : ℕ × HistreeWit × HistreeWit → ℕ := fun q => CF * (2 * BS q) + BT q
  let BS' : ℕ × HistreeWit × HistreeWit → ℕ := fun q => CF * (2 * BS q) + BS q
  have hne0 := hne0_raw.mono (T' := BT') (S' := BS') 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, h2, _, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, hf2, _, _⟩
    dsimp only [BT', BT, BS, resOf] at hr1 hr2 hFo hf1 hf2 ⊢; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, _, _, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, hf2, _, _⟩
    dsimp only [BS', BS, resOf] at hr1 hr2 hFo hf1 hf2 ⊢; omega)
  have hne1 := hne1_raw.mono (T' := BT') (S' := BS') 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, h2, _, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, _, hf3, hf4⟩
    dsimp only [BT', BT, BS, resOf] at hr1 hr2 hFo hf1 hf3 hf4 ⊢; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, _, _, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, _, hf3, hf4⟩
    dsimp only [BS', BS, resOf] at hr1 hr2 hFo hf1 hf3 hf4 ⊢; omega)
  have hbr_c0 := hbr_c0_raw.mono (T' := BT') (S' := BS') 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, List.length_append, List.length_singleton, encIn]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, h2, hu1, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, hf2, _, _⟩
    dsimp only [BT', BT, BS, resOf] at hr1 hr2 hFo hf1 hf2 ⊢; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply,
      List.length_append, List.length_singleton]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, _, hu1, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, hf2, _, _⟩
    dsimp only [BS', BS, resOf] at hr1 hr2 hFo hf1 hf2 ⊢; omega)
  have hbr_c1 := hbr_c1_raw.mono (T' := BT') (S' := BS') 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, List.length_append, List.length_singleton, encIn]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, h2, hu1, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, _, hf3, hf4⟩
    dsimp only [BT', BT, BS, resOf] at hr1 hr2 hFo hf1 hf3 hf4 ⊢; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply,
      List.length_append, List.length_singleton]
    have hw1 := length_encHistreeWit q.2.1; have hw2 := length_encHistreeWit q.2.2
    rcases hbase q with ⟨h1, _, hu1, _, _, _, _, _, _, hlc1, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, hFo⟩; rcases hF_bd q with ⟨hf1, _, hf3, hf4⟩
    dsimp only [BS', BS, resOf] at hr1 hr2 hFo hf1 hf3 hf4 ⊢; omega)
  have hbr_none := hne0.ite hbr_c0
    (hne1.ite hbr_c1 (ComputableInO.constZero (encIn := encIn) (encMid := encOrdering) .gt))
  have hbr_walk := hw2.optionIsSome.ite hbr_some hbr_none
  have hall := hcond_mid.ite hbr_mid hbr_walk
  have hne_eq : ∀ u v : List Bool, (!decide (u = v)) = decide (u ≠ v) := fun u v => by
    by_cases h : u = v <;> simp [h]
  refine (hall.of_enc_eq fun q => by
    congr 1; dsimp only [Function.comp_apply, compareStrictClamped]
    simp only [hne_eq, decide_eq_true_eq]
    by_cases hmid : (decide (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) =
        (q.2.2.node.take (m q.1)).length) &&
        (q.2.1.node.take (m q.1)).getD (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1))) false &&
        decide (((q.2.1.leftLabels.take (m q.1)).drop (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1)))).headD [] ≠ q.2.2.leftChild)) = true
    · simp only [hmid, ↓reduceIte]
    · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
      have hwa : ∀ (o : Option (List Bool × List Bool × List Bool)) (e : Ordering),
          (if o.isSome = true then
            if descendDisagreeClamped m F q.1 (o.getD ([], [], [])).1 (o.getD ([], [], [])).2.1
                (o.getD ([], [], [])).2.2 = true then Ordering.lt else Ordering.gt else e) =
          match o with
          | some (r, a₁, a₂) => if descendDisagreeClamped m F q.1 r a₁ a₂ = true then .lt else .gt
          | none => e := fun o _ => by cases o <;> rfl
      exact (hwa _ _).symm).mono (64 * CF + 64) (fun q => ?_) (fun q => ?_)
  · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, encIn]
    rcases hbase q with ⟨h1, h2, _, _, _, _, _, _, _, _, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, _⟩; dsimp only [resOf] at hr1 hr2
    set rg := walkDisagreeClamped m F q.1 (q.2.1.node.take (m q.1))
      (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))
      (q.2.1.leftLabels.take (m q.1))
      (if decide (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) =
          (q.2.2.node.take (m q.1)).length) = true then
        if (q.2.1.node.take (m q.1)).getD (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1))) false = true then q.2.2.rightChild else q.2.2.leftChild
      else ((q.2.2.leftLabels.take (m q.1)).drop (lcpLen (q.2.1.node.take (m q.1))
        (q.2.2.node.take (m q.1)))).headD [])
    clear_value rg
    have hBS_le : BS q ≤ BT q := by dsimp only [BS, BT]; omega
    have hmul_CF : CF * (2 * BS q) ≤ CF * (2 * BT q) := Nat.mul_le_mul_left CF (by omega)
    rw [show (64 * CF + 64) * (BT q + 1) =
        32 * (CF * (2 * BT q)) + 64 * CF + 64 * BT q + 64 by ring]
    have hBT_ge : T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length ≤ BT q := by
      dsimp only [BT]; omega
    dsimp only [BT']; split_ifs <;> omega
  · simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase q with ⟨h1, _, _, _, _, _, _, _, _, _, _⟩
    rcases hres_bd q with ⟨hr1, hr2, _, _, _, _⟩; dsimp only [resOf] at hr1 hr2
    set rg := walkDisagreeClamped m F q.1 (q.2.1.node.take (m q.1))
      (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)))
      (q.2.1.leftLabels.take (m q.1))
      (if decide (lcpLen (q.2.1.node.take (m q.1)) (q.2.2.node.take (m q.1)) =
          (q.2.2.node.take (m q.1)).length) = true then
        if (q.2.1.node.take (m q.1)).getD (lcpLen (q.2.1.node.take (m q.1))
          (q.2.2.node.take (m q.1))) false = true then q.2.2.rightChild else q.2.2.leftChild
      else ((q.2.2.leftLabels.take (m q.1)).drop (lcpLen (q.2.1.node.take (m q.1))
        (q.2.2.node.take (m q.1)))).headD [])
    clear_value rg
    rw [show (64 * CF + 64) * (BS q + 1) =
        32 * (CF * (2 * BS q)) + 64 * CF + 64 * BS q + 64 by ring]
    have hBS_ge : T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length ≤ BS q := by
      dsimp only [BS]; omega
    dsimp only [BS']; split_ifs <;> omega

private theorem computableInO_compareOrderedClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun q : ℕ × HistreeWit × HistreeWit => compareOrderedClamped m F q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encHistreeWit encHistreeWit)) encOrdering
      (fun q => (m q.1 + 1) * (T q.1 + 1) +
        (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1)
      (fun q => T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1) := by
  let encIn := encPair encUnary (encPair encHistreeWit encHistreeWit)
  rcases computableInO_compareInputs hm_le hm_comp with ⟨hn, hmu, hp1, hp2⟩
  rcases computableInO_witFields hp1 with ⟨hu1r, hzs1r, hlc1, hrc1⟩
  rcases computableInO_witFields hp2 with ⟨hu2r, hzs2r, hlc2, hrc2⟩
  have hu1 := computableInO_takeBits.comp (hu1r.prod hmu)
  have hu2 := computableInO_takeBits.comp (hu2r.prod hmu)
  have hd := computableInO_lcpLen.comp (hu1.prod hu2)
  have hzs1 := ComputableInO.take' hzs1r hmu
  have hzs2 := ComputableInO.take' hzs2r hmu
  have hp1_diff := computableInO_findFirstActiveDiffFast.comp (hu1.prod (hd.prod (hzs1.prod hzs2)))
  have hgot := hp1_diff.optionGetD (0, [], [])
  have hgi := (ComputableInO.fst encUnary (encPair encBits encBits)).comp hgot
  have hga := (ComputableInO.snd encUnary (encPair encBits encBits)).comp hgot
  have hga1 := (ComputableInO.fst encBits encBits).comp hga
  have hga2 := (ComputableInO.snd encBits encBits).comp hga
  have hdesc := computableInO_descendDisagreeClamped hm_le hm_comp hF
  have hr_p1 := ComputableInO.bitsAppend' (computableInO_takeBits.comp (hu1.prod hgi))
    (ComputableInO.constZero (encIn := encIn) (encMid := encBits) [false])
  have hbr_p1 := computableInO_boolToOrd.comp (hdesc.comp (hn.prod (hr_p1.prod (hga1.prod hga2))))
  have heq_u := computableInO_eqWords_linear.comp (hu1.prod hu2)
  have hne_lc := ComputableInO.not' (computableInO_eqWords_linear.comp (hlc1.prod hlc2))
  have hne_rc := ComputableInO.not' (computableInO_eqWords_linear.comp (hrc1.prod hrc2))
  have hu1f := ComputableInO.bitsAppend' hu1
    (ComputableInO.constZero (encIn := encIn) (encMid := encBits) [false])
  have hu1t := ComputableInO.bitsAppend' hu1
    (ComputableInO.constZero (encIn := encIn) (encMid := encBits) [true])
  have hbr_lc := computableInO_boolToOrd.comp (hdesc.comp (hn.prod (hu1f.prod (hlc1.prod hlc2))))
  have hbr_rc := computableInO_boolToOrd.comp (hdesc.comp (hn.prod (hu1t.prod (hrc1.prod hrc2))))
  have hbr_eq := hne_lc.ite hbr_lc
    (hne_rc.ite hbr_rc (ComputableInO.constZero (encIn := encIn) (encMid := encOrdering) .eq))
  have hstrict := computableInO_compareStrictClamped hm_le hm_comp hF
  have hall := hp1_diff.optionIsSome.ite hbr_p1 (heq_u.ite hbr_eq hstrict)
  have hne_eq : ∀ u v : List Bool, (!decide (u = v)) = decide (u ≠ v) := fun u v => by
    by_cases h : u = v <;> simp [h]
  have hopt_aux : ∀ (n : ℕ) (u : List Bool) (p : Option (ℕ × List Bool × List Bool)) (e : Ordering),
      (if p.isSome = true then
        if descendDisagreeClamped m F n (u.take (p.getD (0, [], [])).1 ++ [false])
            (p.getD (0, [], [])).2.1 (p.getD (0, [], [])).2.2 = true
        then Ordering.lt else Ordering.gt
      else e) =
      match p with
      | some (i, a₁, a₂) =>
        if descendDisagreeClamped m F n (u.take i ++ [false]) a₁ a₂ = true then .lt else .gt
      | none => e := fun _ _ p _ => by cases p <;> rfl
  have hp1_bd : ∀ q : ℕ × HistreeWit × HistreeWit,
      let u1 := q.2.1.node.take (m q.1)
      let d := lcpLen u1 (q.2.2.node.take (m q.1))
      let zs1 := q.2.1.leftLabels.take (m q.1)
      let zs2 := q.2.2.leftLabels.take (m q.1)
      let p1 := findFirstActiveDiffFast u1 d zs1 zs2
      (encOption (encPair encUnary (encPair encBits encBits)) p1).length ≤
        4 * m q.1 + 2 * (encList encBits zs1).length + (encList encBits zs2).length + 16 ∧
      (p1.getD (0, [], [])).1 ≤ m q.1 ∧
      (p1.getD (0, [], [])).2.1.length ≤ (encList encBits zs1).length ∧
      (p1.getD (0, [], [])).2.2.length ≤ (encList encBits zs2).length := fun q => by
    intro u1 d zs1 zs2 p1
    have hd_le : d ≤ m q.1 := (lcpLen_le_left u1 _).trans (List.length_take_le _ _)
    exact findFirstActiveDiffFast_bounds u1 d zs1 zs2 (m q.1) hd_le
  refine (hall.of_enc_eq fun q => by
    congr 1; dsimp only [Function.comp_apply, compareOrderedClamped]
    simp only [hne_eq, decide_eq_true_eq]
    exact (hopt_aux q.1 (q.2.1.node.take (m q.1)) _ _).symm).mono 2048 (fun q => ?_) (fun q => ?_)
  · clear * - hm_le hp1_bd encIn q
    simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, List.length_append, List.length_singleton, encIn]
    have hmT := hm_le q.1
    have hTle : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hw1_len := length_encHistreeWit q.2.1; have hw2_len := length_encHistreeWit q.2.2
    set u1 := q.2.1.node.take (m q.1); set u2 := q.2.2.node.take (m q.1)
    set d := lcpLen u1 u2
    set zs1 := q.2.1.leftLabels.take (m q.1); set zs2 := q.2.2.leftLabels.take (m q.1)
    have hu1_le : u1.length ≤ m q.1 := List.length_take_le _ _
    have hu2_le : u2.length ≤ m q.1 := List.length_take_le _ _
    have hd_le : d ≤ m q.1 := (lcpLen_le_left u1 u2).trans hu1_le
    have hzs1_l : zs1.length ≤ m q.1 := List.length_take_le _ _
    have hzs2_l : zs2.length ≤ m q.1 := List.length_take_le _ _
    have hzs1_e := length_encList_take_le_hc q.2.1.leftLabels (m q.1)
    have hzs2_e := length_encList_take_le_hc q.2.2.leftLabels (m q.1)
    have hquad : (zs1.length + zs2.length) * (d + 1) ≤ 2 * ((m q.1 + 1) * (T q.1 + 1)) := by
      calc (zs1.length + zs2.length) * (d + 1)
          ≤ (2 * m q.1) * (m q.1 + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (2 * (T q.1 + 1)) * (m q.1 + 1) := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * ((m q.1 + 1) * (T q.1 + 1)) := by ring
    rcases hp1_bd q with ⟨hp1_e, hp1_1, hp1_21, hp1_22⟩
    have hgi_t : (u1.take ((findFirstActiveDiffFast u1 d zs1 zs2).getD (0, [], [])).1).length ≤
        m q.1 := (List.length_take_le' _ _).trans hu1_le
    dsimp only [u1, u2, d, zs1, zs2] at hu1_le hu2_le hd_le hzs1_l hzs2_l hquad hgi_t ⊢
    split_ifs <;> omega
  · clear * - hm_le hp1_bd q
    simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, List.length_append, List.length_singleton]
    have hmT := hm_le q.1
    have hw1_len := length_encHistreeWit q.2.1; have hw2_len := length_encHistreeWit q.2.2
    set u1 := q.2.1.node.take (m q.1); set u2 := q.2.2.node.take (m q.1)
    set d := lcpLen u1 u2
    set zs1 := q.2.1.leftLabels.take (m q.1); set zs2 := q.2.2.leftLabels.take (m q.1)
    have hu1_le : u1.length ≤ m q.1 := List.length_take_le _ _
    have hu2_le : u2.length ≤ m q.1 := List.length_take_le _ _
    have hd_le : d ≤ m q.1 := (lcpLen_le_left u1 u2).trans hu1_le
    have hzs1_e := length_encList_take_le_hc q.2.1.leftLabels (m q.1)
    have hzs2_e := length_encList_take_le_hc q.2.2.leftLabels (m q.1)
    rcases hp1_bd q with ⟨hp1_e, hp1_1, hp1_21, hp1_22⟩
    have hgi_t : (u1.take ((findFirstActiveDiffFast u1 d zs1 zs2).getD (0, [], [])).1).length ≤
        m q.1 := (List.length_take_le' _ _).trans hu1_le
    dsimp only [u1, u2, d, zs1, zs2] at hu1_le hu2_le hd_le hgi_t ⊢
    split_ifs <;> omega

/-- **`O((m + 1) * (T + 1))` multi-tape computability of `compareHistreeClamped`**. -/
theorem computableInO_compareHistreeClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun q : ℕ × HistreeWit × HistreeWit => compareHistreeClamped m F q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encHistreeWit encHistreeWit)) encOrdering
      (fun q => (m q.1 + 1) * (T q.1 + 1) +
        (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1)
      (fun q => T q.1 + (encHistreeWit q.2.1).length + (encHistreeWit q.2.2).length + 1) := by
  rcases computableInO_compareInputs hm_le hm_comp with ⟨hn, hmu, hp1, hp2⟩
  rcases computableInO_witFields hp1 with ⟨hu1r, _, _, _⟩
  rcases computableInO_witFields hp2 with ⟨hu2r, _, _, _⟩
  have hu1 := computableInO_takeBits.comp (hu1r.prod hmu)
  have hu2 := computableInO_takeBits.comp (hu2r.prod hmu)
  have hcond := computableInO_postOrderLT.comp (hu2.prod hu1)
  have hord := computableInO_compareOrderedClamped hm_le hm_comp hF
  have hsw := computableInO_swapOrdering.comp (hord.comp (hn.prod (hp2.prod hp1)))
  have hall := hcond.ite hsw hord
  refine (hall.of_enc_eq fun _ => rfl).mono 256 (fun q => ?_) (fun q => ?_) <;>
    · simp only [Function.comp_apply]
      have hmT := hm_le q.1
      have hTle : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hw1_len := length_encHistreeWit q.2.1
      have hw2_len := length_encHistreeWit q.2.2
      have h1 : (q.2.1.node.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
      have h2 : (q.2.2.node.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
      split_ifs <;> omega

/-! ### Unified `O((m + 1) * (T + 1))` total-order and `FS₂P` theorem for `m → 2m` -/

private lemma compareHistree_trans_lt_eq {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ π₃ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) (h3 : π₃.Valid m) :
    (compareHistree m F π₁ π₂ = .lt → compareHistree m F π₂ π₃ = .lt →
      compareHistree m F π₁ π₃ = .lt) ∧
    (compareHistree m F π₁ π₂ = .lt → compareHistree m F π₂ π₃ = .eq →
      compareHistree m F π₁ π₃ = .lt) ∧
    (compareHistree m F π₁ π₂ = .eq → compareHistree m F π₂ π₃ = .lt →
      compareHistree m F π₁ π₃ = .lt) ∧
    (compareHistree m F π₁ π₂ = .eq → compareHistree m F π₂ π₃ = .eq →
      compareHistree m F π₁ π₃ = .eq) := by
  refine ⟨fun h12 h23 => (compareHistree_eq_lt_iff h1 h3).mpr
      (histreeSpecLT_trans ((compareHistree_eq_lt_iff h1 h2).mp h12)
        ((compareHistree_eq_lt_iff h2 h3).mp h23)),
    fun h12 h23 => ?_, fun h12 h23 => ?_, fun h12 h23 => ?_⟩
  · apply (compareHistree_eq_lt_iff h1 h3).mpr
    rcases (compareHistree_eq_lt_iff h1 h2).mp h12 with ⟨w, hw, hpre, hlt⟩
    have heq := (compareHistree_eq_eq_iff h2 h3).mp h23
    exact ⟨w, hw, fun v hv hvl => (hpre v hv hvl).trans (heq v hv), heq w hw ▸ hlt⟩
  · apply (compareHistree_eq_lt_iff h1 h3).mpr
    rcases (compareHistree_eq_lt_iff h2 h3).mp h23 with ⟨w, hw, hpre, hlt⟩
    have heq := (compareHistree_eq_eq_iff h1 h2).mp h12
    exact ⟨w, hw, fun v hv hvl => (heq v hv).trans (hpre v hv hvl), heq w hw ▸ hlt⟩
  · apply (compareHistree_eq_eq_iff h1 h3).mpr
    intro w hw
    exact ((compareHistree_eq_eq_iff h1 h2).mp h12 w hw).trans
      ((compareHistree_eq_eq_iff h2 h3).mp h23 w hw)

/-- **Unified `O((m + 1) * (T + 1))` total-order and single-valued `FS₂P` Range Avoidance theorem
for length-doubling generators (`m → 2m`, `m ≥ 1`)**.

Given any uniform length-doubling generator `F n : {0, 1}^{m n} → {0, 1}^{2 * m n}` (`m n ≥ 1`)
computable in time and space `O(T n + |x| + 1)` with `n + m n ≤ T n` and `m` computable in
`O(T n + 1)`, there exist witness length `ℓ n = histreeWitLen (m n) = O((m n + 1) * (T n + 1))`,
a binary comparator `R`, and a single-valued `FS₂P` verifier `V` both computable in time and space
`O((m |x| + 1) * (T |x| + 1) + |x| + |w₁| + |w₂| + 1)` such that for every `n`:
1. `R (1^n, ·, ·)` defines a total order on `{0, 1}^{ℓ n}` whose global minimum decodes to a valid
   history-tree witness carrying the canonical avoiding string `y_n = canonWit.leftChild ++
   canonWit.rightChild`.
2. `V` is a single-valued `FS₂P` verifier on `1^n` outputting `y_n`, and `AvoidsMap (m n)
   (2 * m n) (F n) y_n`. -/
theorem avoid_double_order_and_fs2p_of_computableInO
    {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_pos : ∀ n, 1 ≤ m n)
    (hF_len : ∀ n (x : List Bool), x.length = m n → (F n x).length = 2 * m n)
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ∃ (R : List Bool × List Bool × List Bool → Bool)
      (V : List Bool × List Bool × List Bool → Option (List Bool)),
      (∀ n, histreeWitLen (m n) ≤ 18 * ((m n + 1) * (T n + 1)) + 18) ∧
      ComputableInO R encTripleBits encBool
        (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      ComputableInO V encTripleBits (encOption encBits)
        (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      ∀ n,
        let y := (canonWit (m n) (F n)).leftChild ++ (canonWit (m n) (F n)).rightChild
        AvoidsMap (m n) (2 * m n) (F n) y ∧
        IsSingleValuedFS2P (histreeWitLen (m n)) V (List.replicate n true) y ∧
        IsTotalOrderOnLen (histreeWitLen (m n)) (fun u v => R (List.replicate n true, u, v)) ∧
        ∃ minW : List Bool, minW.length = histreeWitLen (m n) ∧
          (∀ u : List Bool, u.length = histreeWitLen (m n) →
            R (List.replicate n true, minW, u) = true) ∧
          ∃ πMin : HistreeWit, decodeHistreeWit (m n) minW = some πMin ∧
            πMin.leftChild ++ πMin.rightChild = y := by
  let R : List Bool × List Bool × List Bool → Bool := fun q =>
    let n := q.1.length
    match decodeHistreeWit (m n) q.2.1, decodeHistreeWit (m n) q.2.2 with
    | some π₁, some π₂ =>
      match compareHistreeClamped m F n π₁ π₂ with
      | .lt => true
      | .gt => false
      | .eq => lexLE q.2.1 q.2.2
    | some _, none => true
    | none, some _ => false
    | none, none => lexLE q.2.1 q.2.2
  let V : List Bool × List Bool × List Bool → Option (List Bool) := fun q =>
    let n := q.1.length
    match decodeHistreeWit (m n) q.2.1 with
    | none => none
    | some π₁ =>
      match decodeHistreeWit (m n) q.2.2 with
      | none => some (π₁.leftChild ++ π₁.rightChild)
      | some π₂ =>
        if compareHistreeClamped m F n π₁ π₂ ≠ .gt then
          some (π₁.leftChild ++ π₁.rightChild)
        else none
  have hlenU : ComputableInO (fun l : List Bool => l.length) encBits encUnary
      List.length List.length :=
    ComputableInO.of_bounds ComputableInTimeAndSpace.length_bits 8
      (fun _ => by omega) (fun _ => Nat.zero_le _)
      (fun l => by simp [encUnary_apply]; omega)
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hww := ComputableInO.snd encBits (encPair encBits encBits)
  have hw1 := (ComputableInO.fst encBits encBits).comp hww
  have hw2 := (ComputableInO.snd encBits encBits).comp hww
  have hn := hlenU.comp hx
  have hm := hm_comp.comp hn
  have hd1 := computableInO_decodeHistreeWit.comp (hm.prod hw1)
  have hd2 := computableInO_decodeHistreeWit.comp (hm.prod hw2)
  let dummyWit : HistreeWit := ⟨[], [], [], []⟩
  have hp1 := hd1.optionGetD dummyWit
  have hp2 := hd2.optionGetD dummyWit
  have hcmp := (computableInO_compareHistreeClamped hm_le hm_comp hF).comp
    (hn.prod (hp1.prod hp2))
  have hcmp_raw : ComputableInO
      (fun q : List Bool × List Bool × List Bool =>
        encOrdering (compareHistreeClamped m F q.1.length
          ((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit)
          ((decodeHistreeWit (m q.1.length) q.2.2).getD dummyWit)))
      encTripleBits encBits _ _ :=
    hcmp.of_enc_eq fun _ => rfl
  have hisLt := computableInO_eqWords_linear.comp
    (hcmp_raw.prod (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBits)
      [false, false]))
  have hisGt := computableInO_eqWords_linear.comp
    (hcmp_raw.prod (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBits)
      [true, false]))
  have hlex := computableInO_lexLE.comp (hw1.prod hw2)
  have hR_both := hisLt.ite (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBool)
    true) (hisGt.ite (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBool) false)
      hlex)
  have hR_raw := hd1.optionIsSome.ite
    (hd2.optionIsSome.ite hR_both
      (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBool) true))
    (hd2.optionIsSome.ite
      (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBool) false) hlex)
  have hencWit_bound : ∀ (n : ℕ) (w : List Bool),
      (encHistreeWit ((decodeHistreeWit (m n) w).getD dummyWit)).length ≤
        16 * ((m n + 1) * (T n + 1)) + 16 := by
    intro n w
    cases hEq : decodeHistreeWit (m n) w with
    | none =>
      simp only [Option.getD_none, dummyWit, length_encHistreeWit, List.length_nil, encList_nil]
      omega
    | some π =>
      have hv := decodeHistreeWit_valid hEq
      have hl := length_encHistreeWit_le hv
      have hmT := hm_le n
      simp only [Option.getD_some]
      nlinarith
  have hdec_enc_bound : ∀ (n : ℕ) (w : List Bool),
      (encOption encHistreeWit (decodeHistreeWit (m n) w)).length ≤
        16 * ((m n + 1) * (T n + 1)) + 18 := by
    intro n w
    cases hEq : decodeHistreeWit (m n) w with
    | none => simp [encOption_none]
    | some π =>
      have hl := length_encHistreeWit_le (decodeHistreeWit_valid hEq)
      have hmT := hm_le n
      simp only [encOption_some, List.length_cons]
      nlinarith
  have hR_eq : ∀ q,
      (if (decodeHistreeWit (m q.1.length) q.2.1).isSome = true then
        if (decodeHistreeWit (m q.1.length) q.2.2).isSome = true then
          if decide (encOrdering (compareHistreeClamped m F q.1.length
              ((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit)
              ((decodeHistreeWit (m q.1.length) q.2.2).getD dummyWit)) = [false, false]) = true
          then true
          else if decide (encOrdering (compareHistreeClamped m F q.1.length
              ((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit)
              ((decodeHistreeWit (m q.1.length) q.2.2).getD dummyWit)) = [true, false]) = true
          then false else lexLE q.2.1 q.2.2
        else true
      else if (decodeHistreeWit (m q.1.length) q.2.2).isSome = true then false
      else lexLE q.2.1 q.2.2) = R q := by
    intro q
    dsimp only [R]
    cases h1 : decodeHistreeWit (m q.1.length) q.2.1 with
    | none =>
      cases h2 : decodeHistreeWit (m q.1.length) q.2.2 <;>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
    | some π₁ =>
      cases h2 : decodeHistreeWit (m q.1.length) q.2.2 with
      | none =>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      | some π₂ =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
        have hord_R : ∀ (o : Ordering) (b : Bool),
            (if decide (encOrdering o = [false, false]) = true then true
              else if decide (encOrdering o = [true, false]) = true then false else b) =
              match o with | .lt => true | .gt => false | .eq => b := fun o _ => by
          cases o <;> rfl
        exact hord_R _ _
  have hR_comp : ComputableInO R encTripleBits encBool
      (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
        q.1.length + q.2.1.length + q.2.2.length + 1)
      (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
        q.1.length + q.2.1.length + q.2.2.length + 1) := by
    refine (hR_raw.of_enc_eq fun q => congrArg encBool (hR_eq q).symm).mono 1024
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply,
          length_encOrdering, List.length_cons, List.length_nil]
        have hmT := hm_le q.1.length
        have hTle : T q.1.length + 1 ≤ (m q.1.length + 1) * (T q.1.length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have hnm : (encNat (m q.1.length)).length ≤ T q.1.length :=
          (length_encNat_le_self _).trans (by omega)
        have hmul_m : m q.1.length * ((encNat (m q.1.length)).length + 1) ≤
            (m q.1.length + 1) * (T q.1.length + 1) := Nat.mul_le_mul (by omega) (by omega)
        have he1 := hencWit_bound q.1.length q.2.1
        have he2 := hencWit_bound q.1.length q.2.2
        have ho1 := hdec_enc_bound q.1.length q.2.1
        have ho2 := hdec_enc_bound q.1.length q.2.2
        split_ifs <;> omega
  rcases computableInO_witFields hp1 with ⟨_, _, hlc1, hrc1⟩
  have hpair_out := ComputableInO.some'.comp_linear (ComputableInO.bitsAppend' hlc1 hrc1)
  have hnone_out := ComputableInO.constZero (encIn := encTripleBits) (encMid := encOption encBits)
    (none : Option (List Bool))
  have hV_raw := hd1.optionIsSome.ite
    (hd2.optionIsSome.ite ((ComputableInO.not' hisGt).ite hpair_out hnone_out) hpair_out)
    hnone_out
  have hV_eq : ∀ q,
      (if (decodeHistreeWit (m q.1.length) q.2.1).isSome = true then
        if (decodeHistreeWit (m q.1.length) q.2.2).isSome = true then
          if (!decide (encOrdering (compareHistreeClamped m F q.1.length
              ((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit)
              ((decodeHistreeWit (m q.1.length) q.2.2).getD dummyWit)) = [true, false])) = true
          then some (((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit).leftChild ++
            ((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit).rightChild)
          else none
        else some (((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit).leftChild ++
          ((decodeHistreeWit (m q.1.length) q.2.1).getD dummyWit).rightChild)
      else none) = V q := by
    intro q
    dsimp only [V]
    cases h1 : decodeHistreeWit (m q.1.length) q.2.1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some π₁ =>
      cases h2 : decodeHistreeWit (m q.1.length) q.2.2 with
      | none =>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          Option.getD_some]
      | some π₂ =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
        have hord_V : ∀ (o : Ordering) (y : List Bool),
            (if (!decide (encOrdering o = [true, false])) = true then some y else none) =
              if o ≠ .gt then some y else none := fun o _ => by
          cases o <;> rfl
        exact hord_V _ _
  have hV_comp : ComputableInO V encTripleBits (encOption encBits)
      (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
        q.1.length + q.2.1.length + q.2.2.length + 1)
      (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
        q.1.length + q.2.1.length + q.2.2.length + 1) := by
    refine (hV_raw.of_enc_eq fun q => congrArg (encOption encBits) (hV_eq q).symm).mono 1024
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply,
          length_encOrdering, List.length_cons, List.length_nil]
        have hmT := hm_le q.1.length
        have hTle : T q.1.length + 1 ≤ (m q.1.length + 1) * (T q.1.length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have hnm : (encNat (m q.1.length)).length ≤ T q.1.length :=
          (length_encNat_le_self _).trans (by omega)
        have hmul_m : m q.1.length * ((encNat (m q.1.length)).length + 1) ≤
            (m q.1.length + 1) * (T q.1.length + 1) := Nat.mul_le_mul (by omega) (by omega)
        have he1 := hencWit_bound q.1.length q.2.1
        have he2 := hencWit_bound q.1.length q.2.2
        have ho1 := hdec_enc_bound q.1.length q.2.1
        have ho2 := hdec_enc_bound q.1.length q.2.2
        split_ifs <;> omega
  refine ⟨R, V, fun n => ?_, hR_comp, hV_comp, fun n => ?_⟩
  · have hmT := hm_le n
    have h1 := histreeWitLen_le_mul_sq (m n)
    nlinarith
  · set y := (canonWit (m n) (F n)).leftChild ++ (canonWit (m n) (F n)).rightChild
    have hFn := hF_len n
    have hmp := hm_pos n
    have hc_val := canonWit_valid hmp hFn
    have hav : AvoidsMap (m n) (2 * m n) (F n) y := canonWit_avoids hmp hFn
    set wStar := encodeHistreeWit (m n) (canonWit (m n) (F n))
    have hwStar_len : wStar.length = histreeWitLen (m n) := length_encodeHistreeWit hc_val
    have hwStar_dec : decodeHistreeWit (m n) wStar = some (canonWit (m n) (F n)) :=
      decodeHistreeWit_encodeHistreeWit hc_val
    have hfs2p : IsSingleValuedFS2P (histreeWitLen (m n)) V (List.replicate n true) y := by
      refine ⟨⟨wStar, hwStar_len, fun w₂ _ => ?_⟩, ⟨wStar, hwStar_len, fun w₁ _ => ?_⟩⟩
      · dsimp only [V]
        rw [List.length_replicate, hwStar_dec]
        cases h2 : decodeHistreeWit (m n) w₂ with
        | none => rfl
        | some π₂ =>
          have hv2 := decodeHistreeWit_valid h2
          dsimp only
          rw [compareHistreeClamped_eq hFn hc_val hv2]
          have hne := (compareHistree_canonWit_ne_gt hmp hFn hv2).1
          simp [hne, y]
      · dsimp only [V]
        rw [List.length_replicate, hwStar_dec]
        cases h1 : decodeHistreeWit (m n) w₁ with
        | none => exact Or.inr rfl
        | some π₁ =>
          have hv1 := decodeHistreeWit_valid h1
          dsimp only
          rw [compareHistreeClamped_eq hFn hv1 hc_val]
          by_cases hgt : compareHistree (m n) (F n) π₁ (canonWit (m n) (F n)) = .gt
          · right; simp [hgt]
          · left
            have hch := (compareHistree_canonWit_ne_gt hmp hFn hv1).2 hgt
            simp [hgt, hch.1, hch.2, y]
    have hord : IsTotalOrderOnLen (histreeWitLen (m n))
        (fun u v => R (List.replicate n true, u, v)) := by
      refine ⟨fun u _ => ?_, fun u v _ _ huv hvu => ?_, fun u v w _ _ _ huv hvw => ?_,
        fun u v _ _ => ?_⟩
      · dsimp only [R]; rw [List.length_replicate]
        cases h1 : decodeHistreeWit (m n) u with
        | none => simp
        | some π =>
          have hv := decodeHistreeWit_valid h1
          dsimp only
          rw [compareHistreeClamped_eq hFn hv hv,
            (compareHistree_eq_eq_iff hv hv).mpr fun _ _ => rfl]
          simp
      · dsimp only [R] at huv hvu; rw [List.length_replicate] at huv hvu
        cases h1 : decodeHistreeWit (m n) u with
        | none =>
          cases h2 : decodeHistreeWit (m n) v with
          | none =>
            rw [h1, h2] at huv hvu; exact lexLE_antisymm huv hvu
          | some _ => rw [h1, h2] at huv; exact Bool.noConfusion huv
        | some π₁ =>
          cases h2 : decodeHistreeWit (m n) v with
          | none => rw [h1, h2] at hvu; exact Bool.noConfusion hvu
          | some π₂ =>
            have hv1 := decodeHistreeWit_valid h1
            have hv2 := decodeHistreeWit_valid h2
            rw [h1, h2] at huv hvu
            dsimp only at huv hvu
            rw [compareHistreeClamped_eq hFn hv1 hv2] at huv
            rw [compareHistreeClamped_eq hFn hv2 hv1, compareHistree_swap hv1 hv2] at hvu
            cases hc : compareHistree (m n) (F n) π₁ π₂ <;> rw [hc] at huv hvu
            · exact Bool.noConfusion hvu
            · exact lexLE_antisymm huv hvu
            · exact Bool.noConfusion huv
      · dsimp only [R] at huv hvw ⊢; rw [List.length_replicate] at huv hvw ⊢
        cases h1 : decodeHistreeWit (m n) u with
        | none =>
          cases h2 : decodeHistreeWit (m n) v with
          | none =>
            cases h3 : decodeHistreeWit (m n) w with
            | none =>
              rw [h1, h2] at huv; rw [h2, h3] at hvw
              exact lexLE_trans huv hvw
            | some _ => rw [h2, h3] at hvw; exact Bool.noConfusion hvw
          | some _ => rw [h1, h2] at huv; exact Bool.noConfusion huv
        | some π₁ =>
          cases h3 : decodeHistreeWit (m n) w with
          | none => rfl
          | some π₃ =>
            cases h2 : decodeHistreeWit (m n) v with
            | none => rw [h2, h3] at hvw; exact Bool.noConfusion hvw
            | some π₂ =>
              have hv1 := decodeHistreeWit_valid h1
              have hv2 := decodeHistreeWit_valid h2
              have hv3 := decodeHistreeWit_valid h3
              rw [h1, h2] at huv; rw [h2, h3] at hvw
              dsimp only at huv hvw ⊢
              rw [compareHistreeClamped_eq hFn hv1 hv2] at huv
              rw [compareHistreeClamped_eq hFn hv2 hv3] at hvw
              rw [compareHistreeClamped_eq hFn hv1 hv3]
              have htr := compareHistree_trans_lt_eq (m := m n) (F := F n) hv1 hv2 hv3
              cases h12 : compareHistree (m n) (F n) π₁ π₂ <;> rw [h12] at huv
              · cases h23 : compareHistree (m n) (F n) π₂ π₃ <;> rw [h23] at hvw
                · rw [htr.1 h12 h23]
                · rw [htr.2.1 h12 h23]
                · exact Bool.noConfusion hvw
              · cases h23 : compareHistree (m n) (F n) π₂ π₃ <;> rw [h23] at hvw
                · rw [htr.2.2.1 h12 h23]
                · rw [htr.2.2.2 h12 h23]; exact lexLE_trans huv hvw
                · exact Bool.noConfusion hvw
              · exact Bool.noConfusion huv
      · dsimp only [R]; rw [List.length_replicate]
        cases h1 : decodeHistreeWit (m n) u with
        | none =>
          cases h2 : decodeHistreeWit (m n) v with
          | none => exact lexLE_total u v
          | some _ => exact Or.inr rfl
        | some π₁ =>
          cases h2 : decodeHistreeWit (m n) v with
          | none => exact Or.inl rfl
          | some π₂ =>
            have hv1 := decodeHistreeWit_valid h1
            have hv2 := decodeHistreeWit_valid h2
            dsimp only
            rw [compareHistreeClamped_eq hFn hv1 hv2, compareHistreeClamped_eq hFn hv2 hv1,
              compareHistree_swap hv1 hv2]
            cases compareHistree (m n) (F n) π₁ π₂
            · exact Or.inl rfl
            · exact lexLE_total u v
            · exact Or.inr rfl
    -- Construct the global minimum `minW` of `R (1^n, ·, ·)` on `{0, 1}^{histreeWitLen (m n)}`.
    let S : Finset (Fin (histreeWitLen (m n)) → Bool) :=
      Finset.univ.filter fun f =>
        ∃ π, decodeHistreeWit (m n) (List.ofFn f) = some π ∧
          compareHistree (m n) (F n) π (canonWit (m n) (F n)) = .eq
    have hSne : S.Nonempty := by
      let f0 : Fin (histreeWitLen (m n)) → Bool := fun i => wStar[i.val]'(by omega)
      refine ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, canonWit (m n) (F n), ?_,
        (compareHistree_eq_eq_iff hc_val hc_val).mpr fun _ _ => rfl⟩⟩
      have hof : List.ofFn f0 = wStar := by
        refine List.ext_getElem (by simp [hwStar_len]) fun i hi1 hi2 => by simp [f0]
      rw [hof, hwStar_dec]
    obtain ⟨fMin, hfMin, hmin⟩ := Finset.exists_min_image S (fun f => msbNat (List.ofFn f)) hSne
    set minW := List.ofFn fMin
    obtain ⟨πMin, hπMin_dec, hπMin_eq⟩ := (Finset.mem_filter.mp hfMin).2
    have hπMin_val := decodeHistreeWit_valid hπMin_dec
    have hπMin_ch := (compareHistree_canonWit_ne_gt hmp hFn hπMin_val).2 (by rw [hπMin_eq]; decide)
    refine ⟨hav, hfs2p, hord, minW, by simp [minW], fun u hu => ?_, πMin, hπMin_dec,
      by rw [hπMin_ch.1, hπMin_ch.2]⟩
    dsimp only [R]; rw [List.length_replicate, hπMin_dec]
    cases hu_dec : decodeHistreeWit (m n) u with
    | none => rfl
    | some πu =>
      have hvu := decodeHistreeWit_valid hu_dec
      dsimp only
      rw [compareHistreeClamped_eq hFn hπMin_val hvu]
      have htr := compareHistree_trans_lt_eq (m := m n) (F := F n) hπMin_val hc_val hvu
      have hne_gt := (compareHistree_canonWit_ne_gt hmp hFn hvu).1
      cases hc_u : compareHistree (m n) (F n) (canonWit (m n) (F n)) πu with
      | lt => rw [htr.2.2.1 hπMin_eq hc_u]
      | gt => exact absurd hc_u hne_gt
      | eq =>
        rw [htr.2.2.2 hπMin_eq hc_u]
        let fu : Fin (histreeWitLen (m n)) → Bool := fun i => u[i.val]'(by omega)
        have hfu_eq : List.ofFn fu = u :=
          List.ext_getElem (by simp [hu]) fun i hi1 hi2 => by simp [fu]
        have hfu_mem : fu ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, πu, by
          rw [hfu_eq]; exact hu_dec,
          by rw [compareHistree_swap hc_val hvu, hc_u]; rfl⟩
        have hle_msb : msbNat minW ≤ msbNat u := by
          simpa [minW, hfu_eq] using hmin fu hfu_mem
        exact lexLE_of_msbNat_le (by simp [minW, hu]) hle_msb

end

end CslibFrontier.Complexity
