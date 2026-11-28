/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Colored Cube-Stack Games for Depth-3 Sorting Networks

Formalizes the single-layer colored cube-stack removal game used to construct long growing
branches with two simultaneously accessible distinct colors for depth-3 sorting network lower
bounds.

## Main definitions

* `CubeConfig`, `totalCubes`, `colorCount`, `IsNonMonochromatic`, `HasTwoTopColors`, `CondA`,
  `CondB`, `IsTerminal`, `popStack`, `IsCubeWalk`.

## Main results

* `cubes_first_step`: reaching a configuration satisfying `CondA` or `CondB` in at most
  `⌊⌈n / 2⌉ / 2⌋ - 1` removals.
* `cubes_second_step`: extending any `CondA ∨ CondB` configuration to at most
  `⌊m / 2⌋ + 1` remaining cubes while maintaining two distinct top colors throughout.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-- A configuration of colored cubes in `s` vertical stacks; the head of each list is the top cube
of that stack. -/
abbrev CubeConfig (s : ℕ) (Color : Type*) : Type _ := Fin s → List Color

/-- Total number of cubes across all stacks. -/
def totalCubes {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) : ℕ :=
  ∑ j : Fin s, (cfg j).length

/-- Number of cubes of color `c` across all stacks. -/
def colorCount {s : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : CubeConfig s Color) (c : Color) : ℕ :=
  ∑ j : Fin s, (cfg j).count c

/-- A stack is *non-monochromatic* if it contains two cubes of different colors. -/
def IsNonMonochromatic {Color : Type*} (l : List Color) : Prop :=
  ∃ c₁ ∈ l, ∃ c₂ ∈ l, c₁ ≠ c₂

/-- A configuration has *2 top cubes of different colors*. -/
def HasTwoTopColors {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) : Prop :=
  ∃ j₁ j₂ : Fin s, ∃ c₁ c₂ : Color,
    (cfg j₁).head? = some c₁ ∧ (cfg j₂).head? = some c₂ ∧ c₁ ≠ c₂

/-- Condition `(A)`: there exist 2 monochromatic stacks of different
colors. -/
def CondA {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) : Prop :=
  ∃ j₁ j₂ : Fin s, ∃ c₁ c₂ : Color,
    c₁ ≠ c₂ ∧ cfg j₁ ≠ [] ∧ (∀ x ∈ cfg j₁, x = c₁) ∧ cfg j₂ ≠ [] ∧ (∀ x ∈ cfg j₂, x = c₂)

/-- Condition `(B)`: there exist 2 top cubes of different colors,
at least 3 nonempty stacks, and at least 2 non-monochromatic stacks. -/
def CondB {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) : Prop :=
  HasTwoTopColors cfg ∧
    (∃ j₁ j₂ j₃ : Fin s, j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      cfg j₁ ≠ [] ∧ cfg j₂ ≠ [] ∧ cfg j₃ ≠ []) ∧
    (∃ k₁ k₂ : Fin s, k₁ ≠ k₂ ∧ IsNonMonochromatic (cfg k₁) ∧ IsNonMonochromatic (cfg k₂))

/-- Terminal configuration in the second-phase cube-stack reduction. -/
def IsTerminal {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) : Prop :=
  totalCubes cfg ≤ 2 ∨
    ∃ j₀ j₁ j₂ : Fin s, ∃ c : Color,
      j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ ∧
      (∀ j : Fin s, j ≠ j₀ → j ≠ j₁ → j ≠ j₂ → cfg j = []) ∧
      cfg j₀ = [c] ∧
      (∃ t₁ : Color, t₁ ≠ c ∧ ∃ r₁ : List Color, r₁ ≠ [] ∧ (∀ x ∈ r₁, x = c) ∧
        cfg j₁ = t₁ :: r₁) ∧
      (∃ t₂ : Color, t₂ ≠ c ∧ ∃ r₂ : List Color, r₂ ≠ [] ∧ (∀ x ∈ r₂, x = c) ∧
        cfg j₂ = t₂ :: r₂)

/-- Remove the top cube from stack `j`. -/
def popStack {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) (j : Fin s) : CubeConfig s Color :=
  Function.update cfg j (cfg j).tail

/-- A valid sequence of `L` top-cube removals from `cfgs 0` to `cfgs (Fin.last L)`. -/
def IsCubeWalk {s L : ℕ} {Color : Type*} (cfgs : Fin (L + 1) → CubeConfig s Color) : Prop :=
  ∀ (t : ℕ) (ht : t < L),
    ∃ j : Fin s,
      cfgs ⟨t, by omega⟩ j ≠ [] ∧
      cfgs ⟨t + 1, by omega⟩ = popStack (cfgs ⟨t, by omega⟩) j

theorem hasTwoTopColors_iff {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) :
    HasTwoTopColors cfg ↔
      ∃ j₁ j₂ : Fin s, ∃ c₁ c₂ : Color,
        (cfg j₁).head? = some c₁ ∧ (cfg j₂).head? = some c₂ ∧ c₁ ≠ c₂ := by
  rfl

theorem isCubeWalk_iff {s L : ℕ} {Color : Type*} (cfgs : Fin (L + 1) → CubeConfig s Color) :
    IsCubeWalk cfgs ↔
      ∀ (t : ℕ) (ht : t < L),
        ∃ j : Fin s,
          cfgs ⟨t, by omega⟩ j ≠ [] ∧
          cfgs ⟨t + 1, by omega⟩ = popStack (cfgs ⟨t, by omega⟩) j := by
  rfl

theorem totalCubes_eq_sum {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) :
    totalCubes cfg = ∑ j : Fin s, (cfg j).length := by
  rfl

theorem colorCount_eq_sum {s : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : CubeConfig s Color) (c : Color) :
    colorCount cfg c = ∑ j : Fin s, (cfg j).count c := by
  rfl

theorem popStack_apply_self {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color) (j : Fin s) :
    popStack cfg j j = (cfg j).tail := by
  simp [popStack]

theorem popStack_apply_ne {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color)
    {j k : Fin s} (hkj : k ≠ j) : popStack cfg j k = cfg k := by
  simp [popStack, hkj]

theorem hasTwoTopColors_of_condA {s : ℕ} {Color : Type*} {cfg : CubeConfig s Color}
    (hA : CondA cfg) : HasTwoTopColors cfg := by
  obtain ⟨j₁, j₂, c₁, c₂, hne, h1ne, h1all, h2ne, h2all⟩ := hA
  cases h1 : cfg j₁ with
  | nil => exact absurd h1 h1ne
  | cons a₁ t₁ =>
    cases h2 : cfg j₂ with
    | nil => exact absurd h2 h2ne
    | cons a₂ t₂ =>
      have ha₁ : a₁ = c₁ := h1all a₁ (by simp [h1])
      have ha₂ : a₂ = c₂ := h2all a₂ (by simp [h2])
      exact ⟨j₁, j₂, c₁, c₂, by simp [h1, ha₁], by simp [h2, ha₂], hne⟩

theorem totalCubes_popStack {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color)
    {j : Fin s} (hj : cfg j ≠ []) :
    totalCubes (popStack cfg j) + 1 = totalCubes cfg := by
  unfold totalCubes popStack
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun k ↦ (cfg k).length) (Finset.mem_univ j)]
  have hsum :
      ∑ x ∈ Finset.univ.erase j, (Function.update cfg j (cfg j).tail x).length =
        ∑ x ∈ Finset.univ.erase j, (cfg x).length :=
    Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [Function.update_self, hsum]
  cases h : cfg j with
  | nil => exact absurd h hj
  | cons a tl => simp; omega

theorem colorCount_popStack_le {s : ℕ} {Color : Type*} [DecidableEq Color]
    (cfg : CubeConfig s Color) (j : Fin s) (c : Color) :
    colorCount (popStack cfg j) c ≤ colorCount cfg c := by
  unfold colorCount popStack
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self]
    cases cfg k with
    | nil => simp
    | cons a tl => simp [List.count_cons]
  · rw [Function.update_of_ne hkj]

theorem totalCubes_cubeWalk {s L : ℕ} {Color : Type*}
    {cfgs : Fin (L + 1) → CubeConfig s Color} (hw : IsCubeWalk cfgs) :
    totalCubes (cfgs (Fin.last L)) + L = totalCubes (cfgs 0) := by
  have hrec : ∀ t : ℕ, ∀ ht : t ≤ L,
      totalCubes (cfgs ⟨t, Nat.lt_succ_of_le ht⟩) + t = totalCubes (cfgs 0) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      obtain ⟨j, hj, hpop⟩ := hw t (by omega)
      have hstep := totalCubes_popStack (cfgs ⟨t, by omega⟩) hj
      rw [← hpop] at hstep
      have hprev := ih (by omega)
      omega
  simpa [Fin.last] using hrec L le_rfl

private theorem popStack_iter_walk {s : ℕ} {Color : Type*} (cfg : CubeConfig s Color)
    (j : Fin s) (r : ℕ) (hr : r ≤ (cfg j).length) :
    ∃ cfgs : Fin (r + 1) → CubeConfig s Color,
      IsCubeWalk cfgs ∧
      cfgs 0 = cfg ∧
      cfgs (Fin.last r) = Function.update cfg j ((cfg j).drop r) ∧
      (∀ t : Fin (r + 1), ∀ k : Fin s, k ≠ j → cfgs t k = cfg k) ∧
      (∀ t : Fin (r + 1), cfgs t j = (cfg j).drop t.val) := by
  let cfgs : Fin (r + 1) → CubeConfig s Color :=
    fun t ↦ Function.update cfg j ((cfg j).drop t.val)
  refine ⟨cfgs, ?_, ?_, rfl, ?_, ?_⟩
  · intro t ht
    refine ⟨j, ?_, ?_⟩
    · simp only [cfgs, Function.update_self]
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at hlen
      omega
    · funext k
      by_cases hkj : k = j
      · subst hkj
        simp only [cfgs, popStack, Function.update_self]
        rw [List.tail_drop]
      · simp [cfgs, popStack, hkj]
  · funext k
    by_cases hkj : k = j
    · subst hkj; simp [cfgs]
    · simp [cfgs, hkj]
  · intro t k hkj
    simp [cfgs, hkj]
  · intro t
    simp [cfgs]

/-- Concatenate two cube walks sharing a junction configuration. -/
theorem concat_cubeWalk {s L₁ L₂ : ℕ} {Color : Type*}
    {w₁ : Fin (L₁ + 1) → CubeConfig s Color} {w₂ : Fin (L₂ + 1) → CubeConfig s Color}
    (hw₁ : IsCubeWalk w₁) (hw₂ : IsCubeWalk w₂) (hjoin : w₁ (Fin.last L₁) = w₂ 0) :
    ∃ w : Fin (L₁ + L₂ + 1) → CubeConfig s Color,
      IsCubeWalk w ∧
      w 0 = w₁ 0 ∧
      w (Fin.last (L₁ + L₂)) = w₂ (Fin.last L₂) ∧
      (∀ t : Fin (L₁ + 1), w ⟨t.val, by omega⟩ = w₁ t) ∧
      (∀ t : Fin (L₂ + 1), w ⟨L₁ + t.val, by omega⟩ = w₂ t) := by
  let w : Fin (L₁ + L₂ + 1) → CubeConfig s Color := fun t ↦
    if h : t.val ≤ L₁ then w₁ ⟨t.val, Nat.lt_succ_of_le h⟩
    else w₂ ⟨t.val - L₁, by omega⟩
  have hw_le : ∀ (t : Fin (L₁ + L₂ + 1)) (ht : t.val ≤ L₁),
      w t = w₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := fun t ht ↦ by simp [w, ht]
  have hw_ge : ∀ t : Fin (L₂ + 1), w ⟨L₁ + t.val, by omega⟩ = w₂ t := by
    intro t
    by_cases ht0 : t.val = 0
    · have ht : t = 0 := Fin.ext ht0
      subst ht
      simp only [Fin.val_zero, add_zero]
      rw [hw_le _ le_rfl]
      exact hjoin
    · simp only [w, show ¬(L₁ + t.val ≤ L₁) by omega, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  refine ⟨w, ?_, ?_, ?_, fun t ↦ hw_le ⟨t.val, by omega⟩ (Nat.le_of_lt_succ t.isLt), hw_ge⟩
  · intro t ht
    by_cases ht1 : t < L₁
    · obtain ⟨j, hj, hpop⟩ := hw₁ t ht1
      refine ⟨j, ?_, ?_⟩
      · rw [hw_le ⟨t, by omega⟩ (by dsimp only; omega)]; exact hj
      · rw [hw_le ⟨t + 1, by omega⟩ (by dsimp only; omega),
          hw_le ⟨t, by omega⟩ (by dsimp only; omega)]
        exact hpop
    · obtain ⟨j, hj, hpop⟩ := hw₂ (t - L₁) (by omega)
      have hidx1 : (⟨t, by omega⟩ : Fin (L₁ + L₂ + 1)) = ⟨L₁ + (t - L₁), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx2 : (⟨t + 1, by omega⟩ : Fin (L₁ + L₂ + 1)) = ⟨L₁ + (t - L₁ + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      refine ⟨j, ?_, ?_⟩
      · rw [hidx1, hw_ge ⟨t - L₁, by omega⟩]; exact hj
      · rw [hidx2, hw_ge ⟨t - L₁ + 1, by omega⟩, hidx1, hw_ge ⟨t - L₁, by omega⟩]
        exact hpop
  · rw [hw_le 0 (Nat.zero_le L₁)]; rfl
  · have hlast : (Fin.last (L₁ + L₂) : Fin (L₁ + L₂ + 1)) = ⟨L₁ + (Fin.last L₂).val, by omega⟩ :=
      Fin.ext (by simp)
    rw [hlast, hw_ge]

private theorem exists_highest_diff {Color : Type*}
    {l : List Color} {c : Color} (hhead : l.head? = some c) (hnon : IsNonMonochromatic l) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ hd_lt : d < l.length,
      (∀ i : ℕ, ∀ hi : i < d, l[i]'(lt_trans hi hd_lt) = c) ∧
      ∃ c' : Color, c' ≠ c ∧ (l.drop d).head? = some c' := by
  have hex : ∃ i : ℕ, ∃ hi : i < l.length, l[i] ≠ c := by
    obtain ⟨c₁, h1, c₂, h2, hne⟩ := hnon
    have hdiff : ∃ x ∈ l, x ≠ c := by
      by_cases h1c : c₁ = c
      · exact ⟨c₂, h2, fun h2c ↦ hne (h1c.trans h2c.symm)⟩
      · exact ⟨c₁, h1, h1c⟩
    obtain ⟨x, hx, hxne⟩ := hdiff
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, hxne⟩
  classical
  let d := Nat.find hex
  obtain ⟨hd_lt, hd_ne⟩ := Nat.find_spec hex
  have hbefore : ∀ i : ℕ, ∀ hi : i < d, l[i]'(lt_trans hi hd_lt) = c := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi ⟨lt_trans hi hd_lt, hne⟩
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    cases l with
    | nil => simp at hd_lt
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hget : (a :: tl)[d]'hd_lt = a := by simp [hd0]
      exact hd_ne (hget.trans hhead)
  refine ⟨d, hd_pos, hd_lt, hbefore, l[d], hd_ne, ?_⟩
  rw [List.head?_drop]
  simp

private theorem count_ge_of_prefix_eq {Color : Type*} [DecidableEq Color]
    (l : List Color) (c : Color) (d : ℕ) (hd : d ≤ l.length)
    (hpref : ∀ i : ℕ, ∀ hi : i < d, l[i]'(lt_of_lt_of_le hi hd) = c) :
    d ≤ l.count c := by
  have htake : l.take d = List.replicate d c := by
    apply List.ext_getElem
    · simp [hd]
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_replicate]
      rw [List.length_replicate] at h2
      exact hpref i h2
  have h1 : d = (l.take d).count c := by rw [htake, List.count_replicate_self]
  have h2 : (l.take d).count c ≤ l.count c := by
    have hsplit : l = l.take d ++ l.drop d := (List.take_append_drop d l).symm
    conv_rhs => rw [hsplit, List.count_append]
    omega
  omega

/-- First-phase cube-stack reduction: from any initial configuration
on `n ≥ 3` cubes with `m = ⌈n / 2⌉` where every stack has `< m` cubes and every color appears
`< m` times, at most `⌊m / 2⌋ - 1` removals reach a configuration satisfying `(A)` or `(B)`. -/
theorem cubes_first_step {s n : ℕ} {Color : Type*} [DecidableEq Color]
    (hn : 3 ≤ n) (cfg : CubeConfig s Color)
    (htot : totalCubes cfg = n)
    (hstacks : ∀ j : Fin s, (cfg j).length < (n + 1) / 2)
    (hcolors : ∀ c : Color, colorCount cfg c < (n + 1) / 2) :
    ∃ r ≤ ((n + 1) / 2) / 2 - 1,
      ∃ cfgs : Fin (r + 1) → CubeConfig s Color,
        IsCubeWalk cfgs ∧ cfgs 0 = cfg ∧
          (CondA (cfgs (Fin.last r)) ∨ CondB (cfgs (Fin.last r))) := by
  classical
  set m := (n + 1) / 2
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  by_cases hA : CondA cfg
  · exact ⟨0, by omega, fun _ ↦ cfg, fun _ ht ↦ absurd ht (by omega), rfl, Or.inl hA⟩
  let nonEmpty : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ cfg j ≠ []
  have h3nonEmpty : 3 ≤ nonEmpty.card := by
    by_contra hlt
    have hle2 : nonEmpty.card ≤ 2 := by omega
    have hsum : n ≤ nonEmpty.card * (m - 1) := by
      rw [← htot, totalCubes]
      have hsub : ∑ j : Fin s, (cfg j).length = ∑ j ∈ nonEmpty, (cfg j).length := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [nonEmpty, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [hj]
      rw [hsub]
      calc ∑ j ∈ nonEmpty, (cfg j).length
          ≤ ∑ _j ∈ nonEmpty, (m - 1) := Finset.sum_le_sum fun j _ ↦ by have := hstacks j; omega
        _ = nonEmpty.card * (m - 1) := by simp [Finset.sum_const]
    have : nonEmpty.card * (m - 1) ≤ 2 * (m - 1) := Nat.mul_le_mul_right _ hle2
    omega
  let nonMono : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ IsNonMonochromatic (cfg j)
  have h2nonMono : 2 ≤ nonMono.card := by
    by_contra hlt
    have hle1 : nonMono.card ≤ 1 := by omega
    let mono : Finset (Fin s) := nonEmpty \ nonMono
    have hsub_nm : nonMono ⊆ nonEmpty := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨c₁, h1, _⟩ := hj.2
      intro hnil; rw [hnil] at h1; exact absurd h1 (by simp)
    have hmono_card : 2 ≤ mono.card := by
      have hsdiff : mono.card = nonEmpty.card - nonMono.card := by
        dsimp [mono]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_nm]
      omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < mono.card)
    have hj0_ne : cfg j0 ≠ [] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj0).1).2
    have hj0_mono : ∀ x ∈ cfg j0, ∀ y ∈ cfg j0, x = y := by
      intro x hx y hy
      by_contra hne
      exact (Finset.mem_sdiff.mp hj0).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, hne⟩)
    cases hcfg0 : cfg j0 with
    | nil => exact absurd hcfg0 hj0_ne
    | cons c0 tl0 =>
      have hc0_j0 : ∀ x ∈ cfg j0, x = c0 := fun x hx ↦ hj0_mono x hx c0 (by simp [hcfg0])
      have hall_mono_c0 : ∀ j ∈ mono, ∀ x ∈ cfg j, x = c0 := by
        intro j hj
        have hj_ne : cfg j ≠ [] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        have hj_m : ∀ x ∈ cfg j, ∀ y ∈ cfg j, x = y := by
          intro x hx y hy
          by_contra hne
          exact (Finset.mem_sdiff.mp hj).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, hne⟩)
        cases hcfgj : cfg j with
        | nil => exact absurd hcfgj hj_ne
        | cons cj tlj =>
          have hcj : ∀ x ∈ cfg j, x = cj := fun x hx ↦ hj_m x hx cj (by simp [hcfgj])
          have heq_c : cj = c0 := by
            by_contra hne
            exact hA ⟨j, j0, cj, c0, hne, hj_ne, hcj, hj0_ne, hc0_j0⟩
          intro x hx
          exact (hcj x (hcfgj.symm ▸ hx)).trans heq_c
      have hmono_cubes : ∑ j ∈ mono, (cfg j).length ≤ colorCount cfg c0 := by
        unfold colorCount
        calc ∑ j ∈ mono, (cfg j).length
            = ∑ j ∈ mono, (cfg j).count c0 :=
              Finset.sum_congr rfl fun j hj ↦
                (List.count_eq_length.mpr fun x hx ↦ (hall_mono_c0 j hj x hx).symm).symm
          _ ≤ ∑ j : Fin s, (cfg j).count c0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hnonMono_cubes : ∑ j ∈ nonMono, (cfg j).length ≤ m - 1 := by
        calc ∑ j ∈ nonMono, (cfg j).length
            ≤ ∑ _j ∈ nonMono, (m - 1) := Finset.sum_le_sum fun j _ ↦ by have := hstacks j; omega
          _ = nonMono.card * (m - 1) := by simp [Finset.sum_const]
          _ ≤ 1 * (m - 1) := Nat.mul_le_mul_right _ hle1
          _ = m - 1 := one_mul _
      have htot_split :
          ∑ j ∈ mono, (cfg j).length + ∑ j ∈ nonMono, (cfg j).length = n := by
        rw [Finset.sum_sdiff hsub_nm, ← htot, totalCubes]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [nonEmpty, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [hj]
      have hc0_lt := hcolors c0
      omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hk_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < nonMono.card)
  have h3_exist : ∃ j₃ ∈ nonEmpty, j₃ ≠ k₁ ∧ j₃ ≠ k₂ := by
    have hcard_erase : 0 < ((nonEmpty.erase k₁).erase k₂).card := by
      have h1 : (nonEmpty.erase k₁).card ≥ nonEmpty.card - 1 := Finset.pred_card_le_card_erase
      have h2 : ((nonEmpty.erase k₁).erase k₂).card ≥ (nonEmpty.erase k₁).card - 1 :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp hcard_erase
    rw [Finset.mem_erase, Finset.mem_erase] at hj₃
    exact ⟨j₃, hj₃.2.2, hj₃.2.1, hj₃.1⟩
  obtain ⟨j₃, hj₃, hj₃_k1, hj₃_k2⟩ := h3_exist
  have hk₁_nm : IsNonMonochromatic (cfg k₁) := (Finset.mem_filter.mp hk₁).2
  have hk₂_nm : IsNonMonochromatic (cfg k₂) := (Finset.mem_filter.mp hk₂).2
  have hk₁_ne : cfg k₁ ≠ [] := by
    obtain ⟨c, hc, _⟩ := hk₁_nm; intro h; rw [h] at hc; exact absurd hc (by simp)
  have hk₂_ne : cfg k₂ ≠ [] := by
    obtain ⟨c, hc, _⟩ := hk₂_nm; intro h; rw [h] at hc; exact absurd hc (by simp)
  have hj₃_ne : cfg j₃ ≠ [] := (Finset.mem_filter.mp hj₃).2
  by_cases htop : HasTwoTopColors cfg
  · refine ⟨0, by omega, fun _ ↦ cfg, fun _ ht ↦ absurd ht (by omega), rfl, Or.inr ?_⟩
    exact ⟨htop, ⟨k₁, k₂, j₃, hk_ne, hj₃_k1.symm, hj₃_k2.symm, hk₁_ne, hk₂_ne, hj₃_ne⟩,
      ⟨k₁, k₂, hk_ne, hk₁_nm, hk₂_nm⟩⟩
  cases hj3_list : cfg j₃ with
  | nil => exact absurd hj3_list hj₃_ne
  | cons c_top tl₃ =>
    have hall_top : ∀ j : Fin s, cfg j ≠ [] → (cfg j).head? = some c_top := by
      intro j hj
      cases hl : cfg j with
      | nil => exact absurd hl hj
      | cons c tl =>
        simp only [List.head?_cons, Option.some.injEq]
        by_contra hne
        exact htop ⟨j, j₃, c, c_top, by simp [hl], by simp [hj3_list], hne⟩
    obtain ⟨d₁, hd₁_pos, hd₁_lt, hd₁_pref, c₁', hc₁'_ne, hc₁'_top⟩ :=
      exists_highest_diff (hall_top k₁ hk₁_ne) hk₁_nm
    obtain ⟨d₂, hd₂_pos, hd₂_lt, hd₂_pref, c₂', hc₂'_ne, hc₂'_top⟩ :=
      exists_highest_diff (hall_top k₂ hk₂_ne) hk₂_nm
    have hc_k1 : d₁ ≤ (cfg k₁).count c_top := count_ge_of_prefix_eq _ c_top d₁ hd₁_lt.le hd₁_pref
    have hc_k2 : d₂ ≤ (cfg k₂).count c_top := count_ge_of_prefix_eq _ c_top d₂ hd₂_lt.le hd₂_pref
    have hc_j3 : 1 ≤ (cfg j₃).count c_top := by simp [hj3_list]
    have hsum_top : d₁ + d₂ + 1 ≤ colorCount cfg c_top := by
      unfold colorCount
      have hsub : ({k₁, k₂, j₃} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin s ↦ (cfg j).count c_top) hsub
      have h3sum : ∑ j ∈ ({k₁, k₂, j₃} : Finset (Fin s)), (cfg j).count c_top =
          (cfg k₁).count c_top + (cfg k₂).count c_top + (cfg j₃).count c_top := by
        rw [Finset.sum_insert (by simp [hk_ne, hj₃_k1.symm]),
          Finset.sum_insert (by simp [hj₃_k2.symm]), Finset.sum_singleton]
        omega
      omega
    have hd_sum : d₁ + d₂ ≤ m - 2 := by have := hcolors c_top; omega
    have hchoice :
        ∃ k_sel k_oth : Fin s, ∃ d : ℕ, ∃ c' : Color,
          k_sel ≠ k_oth ∧ k_sel ≠ j₃ ∧ k_oth ≠ j₃ ∧
          d ≤ m / 2 - 1 ∧ d < (cfg k_sel).length ∧
          IsNonMonochromatic (cfg k_oth) ∧
          c' ≠ c_top ∧ ((cfg k_sel).drop d).head? = some c' := by
      by_cases hle : d₁ ≤ d₂
      · exact ⟨k₁, k₂, d₁, c₁', hk_ne, hj₃_k1.symm, hj₃_k2.symm, by omega, hd₁_lt, hk₂_nm,
          hc₁'_ne, hc₁'_top⟩
      · exact ⟨k₂, k₁, d₂, c₂', hk_ne.symm, hj₃_k2.symm, hj₃_k1.symm, by omega, hd₂_lt, hk₁_nm,
          hc₂'_ne, hc₂'_top⟩
    obtain ⟨k_sel, k_oth, d, c', hso, hs3, ho3, hd_le, hd_lt, hoth_nm, hc'_ne, hc'_top⟩ := hchoice
    obtain ⟨cfgs, hwalk, hstart, _, hother, hsel⟩ :=
      popStack_iter_walk cfg k_sel d hd_lt.le
    refine ⟨d, hd_le, cfgs, hwalk, hstart, ?_⟩
    set cfg' := cfgs (Fin.last d)
    have hcfg'_sel : cfg' k_sel = (cfg k_sel).drop d := by simpa [cfg'] using hsel (Fin.last d)
    have hcfg'_oth : cfg' k_oth = cfg k_oth := hother (Fin.last d) k_oth hso.symm
    have hcfg'_j3 : cfg' j₃ = cfg j₃ := hother (Fin.last d) j₃ hs3.symm
    have htop' : HasTwoTopColors cfg' :=
      ⟨k_sel, j₃, c', c_top, by rw [hcfg'_sel]; exact hc'_top,
        by rw [hcfg'_j3, hj3_list]; rfl, hc'_ne⟩
    have hsel_ne : cfg' k_sel ≠ [] := by
      intro hnil; rw [hcfg'_sel] at hnil; rw [hnil] at hc'_top; simp at hc'_top
    have hoth_ne : cfg' k_oth ≠ [] := by
      rw [hcfg'_oth]
      obtain ⟨x, hx, _⟩ := hoth_nm; intro h; rw [h] at hx; simp at hx
    have hj3_ne' : cfg' j₃ ≠ [] := by rw [hcfg'_j3]; exact hj₃_ne
    by_cases hB2 : ∃ u₁ u₂ : Fin s, u₁ ≠ u₂ ∧ IsNonMonochromatic (cfg' u₁) ∧
        IsNonMonochromatic (cfg' u₂)
    · exact Or.inr ⟨htop', ⟨k_sel, k_oth, j₃, hso, hs3, ho3, hsel_ne, hoth_ne, hj3_ne'⟩, hB2⟩
    · have hsel_mono : ∀ x ∈ cfg' k_sel, x = c' := by
        have hnot_nm : ¬IsNonMonochromatic (cfg' k_sel) := fun hnm ↦
          hB2 ⟨k_sel, k_oth, hso, hnm, by rwa [hcfg'_oth]⟩
        cases hl : cfg' k_sel with
        | nil => exact absurd hl hsel_ne
        | cons a tl =>
          have ha : a = c' := by
            have := hc'_top; rw [← hcfg'_sel, hl] at this; simpa using this
          intro x hx
          by_contra hne
          exact hnot_nm ⟨x, hl.symm ▸ hx, a, by simp [hl], ha ▸ hne⟩
      have hj3_mono : ∀ x ∈ cfg' j₃, x = c_top := by
        have hnot_nm : ¬IsNonMonochromatic (cfg' j₃) := fun hnm ↦
          hB2 ⟨j₃, k_oth, ho3.symm, hnm, by rwa [hcfg'_oth]⟩
        intro x hx
        by_contra hne
        exact hnot_nm ⟨x, hx, c_top, by simp [hcfg'_j3, hj3_list], hne⟩
      exact Or.inl ⟨k_sel, j₃, c', c_top, hc'_ne, hsel_ne, hsel_mono, hj3_ne', hj3_mono⟩

/-- If no single pop from `cfg` preserves `CondA ∨ CondB`, then `cfg` is terminal
. -/
private theorem isTerminal_of_stuck {s : ℕ} {Color : Type*}
    {cfg : CubeConfig s Color} (hAB : CondA cfg ∨ CondB cfg)
    (hstuck : ∀ j : Fin s, cfg j ≠ [] → ¬(CondA (popStack cfg j) ∨ CondB (popStack cfg j))) :
    IsTerminal cfg := by
  classical
  by_cases hA : CondA cfg
  · obtain ⟨j₁, j₂, c₁, c₂, hne, h1ne, h1all, h2ne, h2all⟩ := hA
    have hj12 : j₁ ≠ j₂ := by
      intro h; subst h
      cases hl : cfg j₁ with
      | nil => exact absurd hl h1ne
      | cons a tl =>
        exact hne ((h1all a (by simp [hl])).symm.trans (h2all a (by simp [hl])))
    have h1len : (cfg j₁).length = 1 := by
      cases hl : cfg j₁ with
      | nil => exact absurd hl h1ne
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          exfalso
          apply hstuck j₁ h1ne
          left
          refine ⟨j₁, j₂, c₁, c₂, hne, ?_, ?_, ?_, ?_⟩
          · simp [popStack, hl]
          · intro x hx; simp only [popStack, Function.update_self, hl, List.tail_cons] at hx
            exact h1all x (by simp [hl, hx])
          · simpa [popStack, hj12.symm] using h2ne
          · intro x hx; rw [popStack, Function.update_of_ne hj12.symm] at hx
            exact h2all x hx
    have h2len : (cfg j₂).length = 1 := by
      cases hl : cfg j₂ with
      | nil => exact absurd hl h2ne
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
          exfalso
          apply hstuck j₂ h2ne
          left
          refine ⟨j₁, j₂, c₁, c₂, hne, ?_, ?_, ?_, ?_⟩
          · simpa [popStack, hj12] using h1ne
          · intro x hx; rw [popStack, Function.update_of_ne hj12] at hx
            exact h1all x hx
          · simp [popStack, hl]
          · intro x hx; simp only [popStack, Function.update_self, hl, List.tail_cons] at hx
            exact h2all x (by simp [hl, hx])
    have hother_nil : ∀ j : Fin s, j ≠ j₁ → j ≠ j₂ → cfg j = [] := by
      intro j hj1 hj2
      by_contra hjne
      apply hstuck j hjne
      left
      refine ⟨j₁, j₂, c₁, c₂, hne, ?_, ?_, ?_, ?_⟩
      · simpa [popStack, hj1.symm] using h1ne
      · intro x hx; rw [popStack, Function.update_of_ne hj1.symm] at hx; exact h1all x hx
      · simpa [popStack, hj2.symm] using h2ne
      · intro x hx; rw [popStack, Function.update_of_ne hj2.symm] at hx; exact h2all x hx
    left
    unfold totalCubes
    have hsum :
        ∑ j : Fin s, (cfg j).length = ∑ j ∈ ({j₁, j₂} : Finset (Fin s)), (cfg j).length := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hother_nil j hj.1 hj.2]
    rw [hsum, Finset.sum_pair hj12, h1len, h2len]
  · have hB : CondB cfg := hAB.resolve_left hA
    obtain ⟨htop, ⟨u₁, u₂, u₃, hu12, hu13, hu23, hu1ne, hu2ne, hu3ne⟩,
      ⟨k₁, k₂, hk12, hk1nm, hk2nm⟩⟩ := hB
    have hno_third_nm : ∀ k : Fin s, k ≠ k₁ → k ≠ k₂ → ¬IsNonMonochromatic (cfg k) := by
      intro k hk1 hk2 hknm
      obtain ⟨a, b, ca, cb, ha, hb, hcab⟩ := htop
      have hd_ex : ∃ d ∈ ({k₁, k₂, k} : Finset (Fin s)), d ≠ a ∧ d ≠ b := by
        have h3 : ({k₁, k₂, k} : Finset (Fin s)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hk12, hk1.symm]), Finset.card_pair hk2.symm]
        have hpos : 0 < ((({k₁, k₂, k} : Finset (Fin s)).erase a).erase b).card := by
          have h1 := Finset.pred_card_le_card_erase (s := ({k₁, k₂, k} : Finset (Fin s))) (a := a)
          have h2 := Finset.pred_card_le_card_erase
            (s := ({k₁, k₂, k} : Finset (Fin s)).erase a) (a := b)
          omega
        obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Finset.mem_erase] at hd
        exact ⟨d, hd.2.2, hd.2.1, hd.1⟩
      obtain ⟨d, hd_mem, hda, hdb⟩ := hd_ex
      have hd_nm : IsNonMonochromatic (cfg d) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with rfl | rfl | rfl <;> assumption
      have hd_ne : cfg d ≠ [] := by
        obtain ⟨x, hx, _⟩ := hd_nm; intro h; rw [h] at hx; simp at hx
      have hd_tail_ne : (cfg d).tail ≠ [] := by
        obtain ⟨c₁, h1, c₂, h2, hne⟩ := hd_nm
        cases hl : cfg d with
        | nil => exact absurd hl hd_ne
        | cons x tl =>
          cases tl with
          | nil =>
            rw [hl] at h1 h2
            simp only [List.mem_singleton] at h1 h2
            exact absurd (h1.trans h2.symm) hne
          | cons y tl' => simp
      apply hstuck d hd_ne
      right
      refine ⟨⟨a, b, ca, cb, by rwa [popStack, Function.update_of_ne hda.symm],
        by rwa [popStack, Function.update_of_ne hdb.symm], hcab⟩, ?_, ?_⟩
      · refine ⟨k₁, k₂, k, hk12, hk1.symm, hk2.symm, ?_, ?_, ?_⟩
        · by_cases h : k₁ = d
          · subst h; simpa [popStack] using hd_tail_ne
          · rw [popStack, Function.update_of_ne h]
            obtain ⟨x, hx, _⟩ := hk1nm; intro h0; rw [h0] at hx; simp at hx
        · by_cases h : k₂ = d
          · subst h; simpa [popStack] using hd_tail_ne
          · rw [popStack, Function.update_of_ne h]
            obtain ⟨x, hx, _⟩ := hk2nm; intro h0; rw [h0] at hx; simp at hx
        · by_cases h : k = d
          · subst h; simpa [popStack] using hd_tail_ne
          · rw [popStack, Function.update_of_ne h]
            obtain ⟨x, hx, _⟩ := hknm; intro h0; rw [h0] at hx; simp at hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with rfl | rfl | rfl
        · exact ⟨k₂, k, hk2.symm, by rwa [popStack, Function.update_of_ne hk12.symm],
            by rwa [popStack, Function.update_of_ne hk1]⟩
        · exact ⟨k₁, k, hk1.symm, by rwa [popStack, Function.update_of_ne hk12],
            by rwa [popStack, Function.update_of_ne hk2]⟩
        · exact ⟨k₁, k₂, hk12, by rwa [popStack, Function.update_of_ne hk1.symm],
            by rwa [popStack, Function.update_of_ne hk2.symm]⟩
    have hex_mono : ∃ j₀ : Fin s, j₀ ≠ k₁ ∧ j₀ ≠ k₂ ∧ cfg j₀ ≠ [] := by
      have h3 : ({u₁, u₂, u₃} : Finset (Fin s)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
      have hpos : 0 < ((({u₁, u₂, u₃} : Finset (Fin s)).erase k₁).erase k₂).card := by
        have h1 := Finset.pred_card_le_card_erase (s := ({u₁, u₂, u₃} : Finset (Fin s))) (a := k₁)
        have h2 := Finset.pred_card_le_card_erase
          (s := ({u₁, u₂, u₃} : Finset (Fin s)).erase k₁) (a := k₂)
        omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_erase] at hj₀
      refine ⟨j₀, hj₀.2.1, hj₀.1, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj₀
      rcases hj₀.2.2 with rfl | rfl | rfl <;> assumption
    obtain ⟨j₀, hj0k1, hj0k2, hj0ne⟩ := hex_mono
    have hj0_nm : ¬IsNonMonochromatic (cfg j₀) := hno_third_nm j₀ hj0k1 hj0k2
    cases hj0l : cfg j₀ with
    | nil => exact absurd hj0l hj0ne
    | cons c tl0 =>
      have hj0_all : ∀ x ∈ cfg j₀, x = c := fun x hx ↦ by
        by_contra hne; exact hj0_nm ⟨x, hx, c, by simp [hj0l], hne⟩
      have hall_other_c : ∀ j : Fin s, j ≠ k₁ → j ≠ k₂ → cfg j ≠ [] → ∀ x ∈ cfg j, x = c := by
        intro j hjk1 hjk2 hjne
        have hjnm : ¬IsNonMonochromatic (cfg j) := hno_third_nm j hjk1 hjk2
        cases hjl : cfg j with
        | nil => exact absurd hjl hjne
        | cons cj tlj =>
          have hcj : ∀ x ∈ cfg j, x = cj := fun x hx ↦ by
            by_contra hne; exact hjnm ⟨x, hx, cj, by simp [hjl], hne⟩
          have heq : cj = c := by
            by_contra hne
            exact hA ⟨j, j₀, cj, c, hne, hjne, hcj, hj0ne, hj0_all⟩
          intro x hx
          exact (hcj x (hjl.symm ▸ hx)).trans heq
      have hno_pop_mono : ∀ j j' : Fin s, j ≠ k₁ → j ≠ k₂ → j' ≠ k₁ → j' ≠ k₂ →
          cfg j ≠ [] → popStack cfg j j' ≠ [] → False := by
        intro j j' hjk1 hjk2 hj'k1 hj'k2 hjne hj'ne
        apply hstuck j hjne
        right
        have htop_pop : HasTwoTopColors (popStack cfg j) := by
          obtain ⟨a, b, ca, cb, ha, hb, hcab⟩ := htop
          have htop_j' : (popStack cfg j j').head? = some c := by
            cases hpop : popStack cfg j j' with
            | nil => exact absurd hpop hj'ne
            | cons x tl =>
              simp only [List.head?_cons, Option.some.injEq]
              by_cases hjj' : j' = j
              · subst hjj'
                simp only [popStack, Function.update_self] at hpop
                have hmem : x ∈ cfg j' := List.mem_of_mem_tail (by rw [hpop]; simp)
                exact hall_other_c j' hjk1 hjk2 hjne x hmem
              · rw [popStack, Function.update_of_ne hjj'] at hpop
                exact hall_other_c j' hj'k1 hj'k2 (by rw [hpop]; simp) x (by simp [hpop])
          by_cases haj : a = j
          · subst haj
            have hca : ca = c := by
              cases hl : cfg a with
              | nil => rw [hl] at ha; simp at ha
              | cons x tl =>
                rw [hl] at ha; simp only [List.head?_cons, Option.some.injEq] at ha
                rw [← ha]; exact hall_other_c a hjk1 hjk2 hjne x (by simp [hl])
            have hba : b ≠ a := by
              intro h; subst h; rw [ha] at hb; exact hcab (Option.some.inj hb)
            exact ⟨j', b, c, cb, htop_j', by rwa [popStack, Function.update_of_ne hba], hca ▸ hcab⟩
          · by_cases hbj : b = j
            · subst hbj
              have hcb : cb = c := by
                cases hl : cfg b with
                | nil => rw [hl] at hb; simp at hb
                | cons x tl =>
                  rw [hl] at hb; simp only [List.head?_cons, Option.some.injEq] at hb
                  rw [← hb]; exact hall_other_c b hjk1 hjk2 hjne x (by simp [hl])
              exact ⟨a, j', ca, c, by rwa [popStack, Function.update_of_ne haj], htop_j',
                hcb ▸ hcab⟩
            · exact ⟨a, b, ca, cb, by rwa [popStack, Function.update_of_ne haj],
                by rwa [popStack, Function.update_of_ne hbj], hcab⟩
        refine ⟨htop_pop, ⟨j', k₁, k₂, hj'k1, hj'k2, hk12, hj'ne, ?_, ?_⟩,
          ⟨k₁, k₂, hk12, by rwa [popStack, Function.update_of_ne hjk1.symm],
            by rwa [popStack, Function.update_of_ne hjk2.symm]⟩⟩
        · rw [popStack, Function.update_of_ne hjk1.symm]
          obtain ⟨x, hx, _⟩ := hk1nm; intro h0; rw [h0] at hx; simp at hx
        · rw [popStack, Function.update_of_ne hjk2.symm]
          obtain ⟨x, hx, _⟩ := hk2nm; intro h0; rw [h0] at hx; simp at hx
      have htl0 : tl0 = [] := by
        cases tl0 with
        | nil => rfl
        | cons x tl' =>
          exfalso
          exact hno_pop_mono j₀ j₀ hj0k1 hj0k2 hj0k1 hj0k2 hj0ne (by simp [popStack, hj0l])
      have hj0_eq : cfg j₀ = [c] := by rw [hj0l, htl0]
      have hother_empty : ∀ j : Fin s, j ≠ j₀ → j ≠ k₁ → j ≠ k₂ → cfg j = [] := by
        intro j hjj0 hjk1 hjk2
        by_contra hjne
        exact hno_pop_mono j j₀ hjk1 hjk2 hj0k1 hj0k2 hjne
          (by rw [popStack, Function.update_of_ne hjj0.symm]; exact hj0ne)
      have hshape : ∀ ka kb : Fin s,
          ka ≠ kb → ka ≠ j₀ → kb ≠ j₀ →
          IsNonMonochromatic (cfg ka) → IsNonMonochromatic (cfg kb) →
          (∃ ta, ta ≠ c ∧ (cfg ka).head? = some ta) →
          ∃ tb : Color, tb ≠ c ∧ ∃ rb : List Color, rb ≠ [] ∧ (∀ x ∈ rb, x = c) ∧
            cfg kb = tb :: rb := by
        intro ka kb hkab kaj0 kbj0 hkanm hkbnm ⟨ta, hta_ne, hta_head⟩
        have hkb_ne : cfg kb ≠ [] := by
          obtain ⟨x, hx, _⟩ := hkbnm; intro h; rw [h] at hx; simp at hx
        have hka_ne : cfg ka ≠ [] := by
          obtain ⟨x, hx, _⟩ := hkanm; intro h; rw [h] at hx; simp at hx
        cases hkbl : cfg kb with
        | nil => exact absurd hkbl hkb_ne
        | cons tb rb =>
          have hrb_ne : rb ≠ [] := by
            intro hnil; subst hnil
            obtain ⟨c₁, h1, c₂, h2, hne⟩ := hkbnm
            rw [hkbl] at h1 h2; simp only [List.mem_singleton] at h1 h2
            exact hne (h1.trans h2.symm)
          have hrb_not_nm : ¬IsNonMonochromatic rb := by
            intro hrb_nm
            apply hstuck kb hkb_ne
            right
            refine ⟨⟨j₀, ka, c, ta,
              by rw [popStack, Function.update_of_ne kbj0.symm, hj0_eq]; rfl,
              by rwa [popStack, Function.update_of_ne hkab], hta_ne.symm⟩,
              ⟨j₀, ka, kb, kaj0.symm, kbj0.symm, hkab,
                by rw [popStack, Function.update_of_ne kbj0.symm]; exact hj0ne,
                by rw [popStack, Function.update_of_ne hkab]; exact hka_ne,
                by simp [popStack, hkbl, hrb_ne]⟩,
              ⟨ka, kb, hkab, by rwa [popStack, Function.update_of_ne hkab],
                by simpa [popStack, hkbl] using hrb_nm⟩⟩
          have hrb_all_c : ∀ x ∈ rb, x = c := by
            cases hrbl : rb with
            | nil => exact absurd hrbl hrb_ne
            | cons r0 rrest =>
              have hr0_all : ∀ x ∈ rb, x = r0 := fun x hx ↦ by
                by_contra hne; exact hrb_not_nm ⟨x, hx, r0, by simp [hrbl], hne⟩
              have hr0_c : r0 = c := by
                by_contra hne
                apply hstuck kb hkb_ne
                left
                refine ⟨kb, j₀, r0, c, hne,
                  by simp [popStack, hkbl, hrb_ne],
                  by intro x hx; simp only [popStack, Function.update_self, hkbl, List.tail_cons]
                       at hx; exact hr0_all x hx,
                  by rw [popStack, Function.update_of_ne kbj0.symm]; exact hj0ne,
                  by intro x hx; rw [popStack, Function.update_of_ne kbj0.symm] at hx
                     exact hj0_all x hx⟩
              intro x hx
              exact (hr0_all x (hrbl.symm ▸ hx)).trans hr0_c
          have htb_ne : tb ≠ c := by
            intro htb_c
            obtain ⟨c₁, h1, c₂, h2, hne⟩ := hkbnm
            rw [hkbl] at h1 h2
            have hc1 : c₁ = c := by
              rcases List.mem_cons.mp h1 with rfl | h1'
              · exact htb_c
              · exact hrb_all_c c₁ h1'
            have hc2 : c₂ = c := by
              rcases List.mem_cons.mp h2 with rfl | h2'
              · exact htb_c
              · exact hrb_all_c c₂ h2'
            exact hne (hc1.trans hc2.symm)
          exact ⟨tb, htb_ne, rb, hrb_ne, hrb_all_c, rfl⟩
      have hex_top_ne : (∃ t₁, t₁ ≠ c ∧ (cfg k₁).head? = some t₁) ∨
          (∃ t₂, t₂ ≠ c ∧ (cfg k₂).head? = some t₂) := by
        obtain ⟨a, b, ca, cb, ha, hb, hcab⟩ := htop
        have hfind : ∃ u : Fin s, ∃ cu : Color, cu ≠ c ∧ (cfg u).head? = some cu := by
          by_cases hca : ca = c
          · exact ⟨b, cb, fun hcb ↦ hcab (hca.trans hcb.symm), hb⟩
          · exact ⟨a, ca, hca, ha⟩
        obtain ⟨u, cu, hcu, hu⟩ := hfind
        by_cases huk1 : u = k₁
        · left; exact ⟨cu, hcu, huk1 ▸ hu⟩
        · by_cases huk2 : u = k₂
          · right; exact ⟨cu, hcu, huk2 ▸ hu⟩
          · exfalso
            by_cases huj0 : u = j₀
            · subst huj0; rw [hj0_eq] at hu
              simp only [List.head?_cons, Option.some.injEq] at hu
              exact hcu hu.symm
            · rw [hother_empty u huj0 huk1 huk2] at hu; simp at hu
      right
      rcases hex_top_ne with h1top | h2top
      · obtain ⟨t₂, ht2_ne, r₂, hr2_ne, hr2_c, hk2_eq⟩ :=
          hshape k₁ k₂ hk12 hj0k1.symm hj0k2.symm hk1nm hk2nm h1top
        obtain ⟨t₁, ht1_ne, r₁, hr1_ne, hr1_c, hk1_eq⟩ :=
          hshape k₂ k₁ hk12.symm hj0k2.symm hj0k1.symm hk2nm hk1nm
            ⟨t₂, ht2_ne, by simp [hk2_eq]⟩
        exact ⟨j₀, k₁, k₂, c, hj0k1, hj0k2, hk12, hother_empty, hj0_eq,
          ⟨t₁, ht1_ne, r₁, hr1_ne, hr1_c, hk1_eq⟩, ⟨t₂, ht2_ne, r₂, hr2_ne, hr2_c, hk2_eq⟩⟩
      · obtain ⟨t₁, ht1_ne, r₁, hr1_ne, hr1_c, hk1_eq⟩ :=
          hshape k₂ k₁ hk12.symm hj0k2.symm hj0k1.symm hk2nm hk1nm h2top
        obtain ⟨t₂, ht2_ne, r₂, hr2_ne, hr2_c, hk2_eq⟩ :=
          hshape k₁ k₂ hk12 hj0k1.symm hj0k2.symm hk1nm hk2nm
            ⟨t₁, ht1_ne, by simp [hk1_eq]⟩
        exact ⟨j₀, k₁, k₂, c, hj0k1, hj0k2, hk12, hother_empty, hj0_eq,
          ⟨t₁, ht1_ne, r₁, hr1_ne, hr1_c, hk1_eq⟩, ⟨t₂, ht2_ne, r₂, hr2_ne, hr2_c, hk2_eq⟩⟩

/-- Second-phase cube-stack reduction: from any configuration satisfying
`(A)` or `(B)` where each color appears `< m` times (`m ≥ 2`), there exists a sequence of removals
such that (a) at most `⌊m / 2⌋ + 1` cubes remain at the end, and (b) every configuration along the
sequence has 2 top cubes of different colors. -/
theorem cubes_second_step {s m : ℕ} {Color : Type*} [DecidableEq Color]
    (hm : 2 ≤ m) (cfg : CubeConfig s Color)
    (hcolors : ∀ c : Color, colorCount cfg c < m)
    (hAB : CondA cfg ∨ CondB cfg) :
    ∃ r : ℕ, ∃ cfgs : Fin (r + 1) → CubeConfig s Color,
      IsCubeWalk cfgs ∧
      cfgs 0 = cfg ∧
      totalCubes (cfgs (Fin.last r)) ≤ m / 2 + 1 ∧
      ∀ t : Fin (r + 1), HasTwoTopColors (cfgs t) := by
  classical
  have hreach : ∀ N : ℕ, ∀ c0 : CubeConfig s Color,
      totalCubes c0 = N →
      (∀ c : Color, colorCount c0 c < m) →
      (CondA c0 ∨ CondB c0) →
      ∃ r₁ : ℕ, ∃ w₁ : Fin (r₁ + 1) → CubeConfig s Color,
        IsCubeWalk w₁ ∧ w₁ 0 = c0 ∧
        IsTerminal (w₁ (Fin.last r₁)) ∧
        (∀ c : Color, colorCount (w₁ (Fin.last r₁)) c < m) ∧
        (∀ t : Fin (r₁ + 1), HasTwoTopColors (w₁ t)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro c0 htot hcol h0
      have h0top : HasTwoTopColors c0 := by
        rcases h0 with hA | hB
        · exact hasTwoTopColors_of_condA hA
        · exact hB.1
      by_cases hstep : ∃ j : Fin s, c0 j ≠ [] ∧ (CondA (popStack c0 j) ∨ CondB (popStack c0 j))
      · obtain ⟨j, hj, hnext⟩ := hstep
        have hlt : totalCubes (popStack c0 j) < N := by
          have := totalCubes_popStack c0 hj; omega
        have hcol' : ∀ c : Color, colorCount (popStack c0 j) c < m := fun c ↦
          lt_of_le_of_lt (colorCount_popStack_le c0 j c) (hcol c)
        obtain ⟨r', w', hw', hw'0, hterm', hcol_end, htop'⟩ :=
          ih (totalCubes (popStack c0 j)) hlt (popStack c0 j) rfl hcol' hnext
        let w : Fin (r' + 2) → CubeConfig s Color := Fin.cons c0 w'
        refine ⟨r' + 1, w, ?_, rfl, ?_, ?_, ?_⟩
        · intro t ht
          rcases t with _ | t
          · refine ⟨j, hj, ?_⟩
            change w' 0 = popStack c0 j
            exact hw'0
          · exact hw' t (by omega)
        · rw [← Fin.succ_last]
          simpa [w] using hterm'
        · rw [← Fin.succ_last]
          simpa [w] using hcol_end
        · intro t
          refine Fin.cases h0top (fun k ↦ htop' k) t
      · push Not at hstep
        exact ⟨0, fun _ ↦ c0, fun _ ht ↦ absurd ht (by omega), rfl,
          isTerminal_of_stuck h0 (fun j hj h ↦ h.elim (hstep j hj).1 (hstep j hj).2),
          hcol, fun _ ↦ h0top⟩
  obtain ⟨r₁, w₁, hw₁, hw₁0, hterm, hcol_term, htop₁⟩ := hreach (totalCubes cfg) cfg rfl hcolors hAB
  set cfgt := w₁ (Fin.last r₁)
  rcases hterm with hle2 | ⟨j₀, j₁, j₂, c, hj01, hj02, hj12, hother, hj0_eq,
      ⟨t₁, ht1_ne, r₁l, hr1_ne, hr1_c, hj1_eq⟩,
      ⟨t₂, ht2_ne, r₂l, hr2_ne, hr2_c, hj2_eq⟩⟩
  · exact ⟨r₁, w₁, hw₁, hw₁0, by change totalCubes cfgt ≤ m / 2 + 1; omega, htop₁⟩
  · have hcount_c : 1 + r₁l.length + r₂l.length ≤ colorCount cfgt c := by
      unfold colorCount
      have hsub : ({j₀, j₁, j₂} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin s ↦ (cfgt j).count c) hsub
      have h3sum : ∑ j ∈ ({j₀, j₁, j₂} : Finset (Fin s)), (cfgt j).count c =
          (cfgt j₀).count c + (cfgt j₁).count c + (cfgt j₂).count c := by
        rw [Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_insert (by simp [hj12]),
          Finset.sum_singleton]
        omega
      have hc0 : (cfgt j₀).count c = 1 := by simp [hj0_eq]
      have hc1 : (cfgt j₁).count c = r₁l.length := by
        rw [hj1_eq, List.count_cons, beq_false_of_ne ht1_ne]
        simpa using List.count_eq_length.mpr (fun x hx ↦ (hr1_c x hx).symm)
      have hc2 : (cfgt j₂).count c = r₂l.length := by
        rw [hj2_eq, List.count_cons, beq_false_of_ne ht2_ne]
        simpa using List.count_eq_length.mpr (fun x hx ↦ (hr2_c x hx).symm)
      omega
    have hlt_m := hcol_term c
    have hpick :
        ∃ k_keep k_drop : Fin s, ∃ tk : Color,
          k_keep ≠ k_drop ∧ k_keep ≠ j₀ ∧ k_drop ≠ j₀ ∧
          tk ≠ c ∧ (cfgt k_keep).head? = some tk ∧
          (cfgt k_keep).length ≤ m / 2 ∧
          (∀ j : Fin s, j ≠ j₀ → j ≠ k_keep → j ≠ k_drop → cfgt j = []) := by
      by_cases hle : r₁l.length ≤ r₂l.length
      · exact ⟨j₁, j₂, t₁, hj12, hj01.symm, hj02.symm, ht1_ne, by simp [hj1_eq],
          by simp [hj1_eq]; omega, hother⟩
      · refine ⟨j₂, j₁, t₂, hj12.symm, hj02.symm, hj01.symm, ht2_ne, by simp [hj2_eq],
          by simp [hj2_eq]; omega, fun j hj0 hj2 hj1 ↦ hother j hj0 hj1 hj2⟩
    obtain ⟨k_keep, k_drop, tk, hkd, hkj0, hdj0, htk_ne, htk_head, hkeep_le, hother'⟩ := hpick
    obtain ⟨w₂, hw₂, hw₂0, hw₂end, hw₂other, _⟩ :=
      popStack_iter_walk cfgt k_drop (cfgt k_drop).length le_rfl
    obtain ⟨w, hw, hw0, hwend, hw_le, hw_ge⟩ := concat_cubeWalk hw₁ hw₂ hw₂0.symm
    refine ⟨r₁ + (cfgt k_drop).length, w, hw, hw0.trans hw₁0, ?_, ?_⟩
    · rw [hwend, hw₂end]
      unfold totalCubes
      have hsum :
          ∑ j : Fin s,
              (Function.update cfgt k_drop ((cfgt k_drop).drop (cfgt k_drop).length) j).length =
            ∑ j ∈ ({j₀, k_keep} : Finset (Fin s)),
              (Function.update cfgt k_drop ((cfgt k_drop).drop (cfgt k_drop).length) j).length := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        by_cases hjd : j = k_drop
        · subst hjd; simp
        · rw [Function.update_of_ne hjd, hother' j hj.1 hj.2 hjd]; simp
      rw [hsum, Finset.sum_pair hkj0.symm,
        Function.update_of_ne hdj0.symm, Function.update_of_ne hkd, hj0_eq]
      simp only [List.length_singleton]
      omega
    · intro t
      by_cases ht : t.val ≤ r₁
      · have hwt : w t = w₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := hw_le ⟨t.val, Nat.lt_succ_of_le ht⟩
        rw [hwt]
        exact htop₁ ⟨t.val, Nat.lt_succ_of_le ht⟩
      · have ht' : t = ⟨r₁ + (t.val - r₁), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ht', hw_ge ⟨t.val - r₁, by omega⟩]
        exact ⟨j₀, k_keep, c, tk,
          by rw [hw₂other _ j₀ hdj0.symm, hj0_eq]; rfl,
          by rw [hw₂other _ k_keep hkd]; exact htk_head, htk_ne.symm⟩

end CslibFrontier.Computability.Circuit.SortingNetwork
