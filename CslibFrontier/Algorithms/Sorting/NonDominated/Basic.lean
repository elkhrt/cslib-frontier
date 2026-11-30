/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases

/-!
# Pareto Dominance, Non-Dominated Sorting, and Ordinal Rank Matrices

This module develops the order-theoretic foundations of multi-objective Pareto dominance,
non-dominated front decomposition (Pareto ranking), and dominance-preserving permutation
matrices (ordinal rank matrices) over arbitrary partially and linearly ordered objective spaces.

## Main definitions

* `CslibFrontier.Algorithms.Sorting.NonDominated.StrongParetoDom`: strict coordinatewise
  dominance `∀ k, y k < z k`.
* `CslibFrontier.Algorithms.Sorting.NonDominated.ParetoDom`: Pareto dominance
  `(∀ k, y k ≤ z k) ∧ y ≠ z`.
* `CslibFrontier.Algorithms.Sorting.NonDominated.IsParetoFront`: mutual non-dominance of a
  subset of solutions.
* `CslibFrontier.Algorithms.Sorting.NonDominated.IsParetoOptimal`: non-existence of a
  dominating solution in the population.
* `CslibFrontier.Algorithms.Sorting.NonDominated.paretoRank`: 0-indexed Pareto front rank,
  defined as longest-chain height in the finite dominance poset.
* `CslibFrontier.Algorithms.Sorting.NonDominated.IsValidPermMatrix`: specification of a family
  of coordinate-sorting permutations that preserve Pareto dominance.
* `CslibFrontier.Algorithms.Sorting.NonDominated.ordRankMatrix`: inverse permutation matrix
  mapping each objective and solution to its ordinal rank.

## Main results

* `paretoDom_isStrictOrder`: Pareto dominance is a strict partial order over any `PartialOrder`.
* `paretoRank_eq_zero_iff`: a solution has rank `0` iff it is Pareto optimal.
* `paretoFront_of_paretoRank`: each rank level set is a Pareto front.
* `paretoRank_unique`: axiomatic uniqueness of the Pareto front rank assignment.
* `exists_validPermMatrix`: every finite multi-objective population over a `LinearOrder` admits
  a dominance-preserving coordinate-sorting permutation matrix (constructed by lexicographic
  base ordering and iterated stable sorting).
* `ordRank_lt_iff_paretoDom_of_injective` and `ordRank_lt_and_ne_iff_paretoDom`: exact
  characterization of Pareto dominance in terms of strict coordinatewise ordinal-rank dominance.
* `stability_necessary_counterexample`: coordinatewise sorting without tie-breaking stability
  does not preserve Pareto dominance.
-/

@[expose] public section

namespace CslibFrontier.Algorithms.Sorting.NonDominated

/-! ### Pareto Dominance and Non-Dominated Front Decomposition -/

/-- Strong Pareto dominance: every objective coordinate of `y` is strictly smaller than `z`. -/
def StrongParetoDom {α : Type*} [LT α] {M : ℕ} (y z : Fin M → α) : Prop :=
  ∀ k : Fin M, y k < z k

/-- Pareto dominance: `y` is coordinatewise at most `z` and `y ≠ z`. -/
def ParetoDom {α : Type*} [LE α] {M : ℕ} (y z : Fin M → α) : Prop :=
  (∀ k : Fin M, y k ≤ z k) ∧ y ≠ z

/-- Coordinatewise non-strict partial order `∀ k, y k ≤ z k`. -/
def CoordLE {α : Type*} [LE α] {M : ℕ} (y z : Fin M → α) : Prop :=
  ∀ k : Fin M, y k ≤ z k

/-- Mutual non-dominance: neither `y` dominates `z` nor `z` dominates `y`. -/
def MutuallyNonDom {α : Type*} [LE α] {M : ℕ} (y z : Fin M → α) : Prop :=
  ¬ ParetoDom y z ∧ ¬ ParetoDom z y

/-- A subset `F` of solutions is a Pareto front if its elements are mutually non-dominated. -/
def IsParetoFront {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (F : Finset (Fin N)) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, MutuallyNonDom (S i) (S j)

/-- A solution `i` is Pareto optimal in `S` if no solution in `S` dominates it. -/
def IsParetoOptimal {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) : Prop :=
  ∀ j : Fin N, ¬ ParetoDom (S j) (S i)

/-- Strong Pareto dominance is irreflexive when `0 < M`. -/
theorem strongParetoDom_irrefl {α : Type*} [Preorder α] {M : ℕ} (hM : 0 < M) (y : Fin M → α) :
    ¬ StrongParetoDom y y := by
  intro h
  exact lt_irrefl (y ⟨0, hM⟩) (h ⟨0, hM⟩)

/-- Strong Pareto dominance is transitive. -/
theorem strongParetoDom_trans {α : Type*} [Preorder α] {M : ℕ} {x y z : Fin M → α}
    (hxy : StrongParetoDom x y) (hyz : StrongParetoDom y z) :
    StrongParetoDom x z :=
  fun k => lt_trans (hxy k) (hyz k)

/-- Strong Pareto dominance is a strict partial order when `0 < M`. -/
theorem strongParetoDom_isStrictOrder {α : Type*} [Preorder α] {M : ℕ} (hM : 0 < M) :
    IsStrictOrder (Fin M → α) StrongParetoDom where
  irrefl := strongParetoDom_irrefl hM
  trans _ _ _ := strongParetoDom_trans

/-- Pareto dominance is irreflexive. -/
theorem paretoDom_irrefl {α : Type*} [LE α] {M : ℕ} (y : Fin M → α) : ¬ ParetoDom y y :=
  fun h => h.2 rfl

/-- Pareto dominance is transitive over any partial order. -/
theorem paretoDom_trans {α : Type*} [PartialOrder α] {M : ℕ} {x y z : Fin M → α}
    (hxy : ParetoDom x y) (hyz : ParetoDom y z) : ParetoDom x z := by
  refine ⟨fun k => le_trans (hxy.1 k) (hyz.1 k), fun hxz => hyz.2 ?_⟩
  ext k
  exact le_antisymm (hyz.1 k) (hxz ▸ hxy.1 k)

/-- Pareto dominance is a strict partial order over any partial order. -/
theorem paretoDom_isStrictOrder {α : Type*} [PartialOrder α] {M : ℕ} :
    IsStrictOrder (Fin M → α) ParetoDom where
  irrefl := paretoDom_irrefl
  trans _ _ _ := paretoDom_trans

/-- Coordinatewise `≤` is a partial order over any partial order. -/
theorem coordLE_isPartialOrder {α : Type*} [PartialOrder α] {M : ℕ} :
    IsPartialOrder (Fin M → α) CoordLE where
  refl _ _ := le_rfl
  trans _ _ _ h₁ h₂ k := le_trans (h₁ k) (h₂ k)
  antisymm _ _ h₁ h₂ := funext fun k => le_antisymm (h₁ k) (h₂ k)

/-- Strong Pareto dominance implies Pareto dominance when `0 < M`. -/
theorem strongParetoDom_imp_paretoDom {α : Type*} [Preorder α] {M : ℕ} (hM : 0 < M)
    {y z : Fin M → α} (h : StrongParetoDom y z) : ParetoDom y z := by
  refine ⟨fun k => le_of_lt (h k), fun heq => ?_⟩
  have h0 := h ⟨0, hM⟩
  rw [heq] at h0
  exact lt_irrefl _ h0

/-- Over a partial order, Pareto dominance is equivalent to coordinatewise `≤` together with
strict inequality in at least one coordinate. -/
theorem paretoDom_iff_coordLE_and_exists_lt {α : Type*} [PartialOrder α] {M : ℕ}
    {y z : Fin M → α} :
    ParetoDom y z ↔ CoordLE y z ∧ ∃ k : Fin M, y k < z k := by
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨hle, ?_⟩
    by_contra hall
    push Not at hall
    apply hne
    ext k
    by_contra hne_k
    exact hall k (lt_of_le_of_ne (hle k) hne_k)
  · rintro ⟨hle, k, hlt⟩
    exact ⟨hle, fun heq => lt_irrefl (y k) (heq ▸ hlt)⟩

/-- Predecessor set `{ j | ParetoDom (S j) (S i) }` of `i` in population `S`. -/
noncomputable def predSet {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) : Finset (Fin N) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun j => ParetoDom (S j) (S i))

/-- Membership characterization of `predSet`. -/
lemma mem_predSet_iff {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} :
    j ∈ predSet S i ↔ ParetoDom (S j) (S i) := by
  unfold predSet
  simp

/-- Strict dominance implies strict inclusion of predecessor sets. -/
lemma predSet_ssubset_of_paretoDom {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} (h : ParetoDom (S j) (S i)) :
    predSet S j ⊂ predSet S i := by
  refine ⟨fun u hu => ?_, fun hsub => ?_⟩
  · rw [mem_predSet_iff] at hu ⊢
    exact paretoDom_trans hu h
  · have hj : j ∈ predSet S i := (mem_predSet_iff S).mpr h
    have hj' : j ∈ predSet S j := hsub hj
    rw [mem_predSet_iff] at hj'
    exact paretoDom_irrefl (S j) hj'

/-- Cardinality of the predecessor set strictly decreases along `ParetoDom`. -/
lemma predSet_card_lt_of_paretoDom {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} (h : ParetoDom (S j) (S i)) :
    (predSet S j).card < (predSet S i).card :=
  Finset.card_lt_card (predSet_ssubset_of_paretoDom S h)

/-- Ground-truth 0-indexed Pareto domination rank: `0` for Pareto-optimal solutions, and
`1 + max { paretoRank S j | ParetoDom (S j) (S i) }` otherwise. -/
noncomputable def paretoRank {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) : ℕ :=
  (predSet S i).sup (fun j =>
    if h : j ∈ predSet S i then
      have : (predSet S j).card < (predSet S i).card :=
        predSet_card_lt_of_paretoDom S ((mem_predSet_iff S).mp h)
      paretoRank S j + 1
    else 0)
termination_by (predSet S i).card

/-- Unfolding equation for `paretoRank`. -/
lemma paretoRank_eq_sup {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) :
    paretoRank S i = (predSet S i).sup (fun j => paretoRank S j + 1) := by
  rw [paretoRank]
  exact Finset.sup_congr rfl fun j hj => dite_eq_left hj

/-- A solution has `paretoRank S i = 0` iff it is Pareto optimal. -/
theorem paretoRank_eq_zero_iff {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) :
    paretoRank S i = 0 ↔ IsParetoOptimal S i := by
  rw [paretoRank_eq_sup]
  constructor
  · intro h j hj
    have hmem : j ∈ predSet S i := (mem_predSet_iff S).mpr hj
    have hle : paretoRank S j + 1 ≤ (predSet S i).sup (fun k => paretoRank S k + 1) :=
      Finset.le_sup (f := fun k => paretoRank S k + 1) hmem
    omega
  · intro h
    have hempty : predSet S i = ∅ := by
      ext j
      simp [mem_predSet_iff, h j]
    rw [hempty, Finset.sup_empty]
    rfl

/-- If `S j` dominates `S i`, then `paretoRank S j < paretoRank S i`. -/
theorem paretoRank_lt_of_paretoDom {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} (h : ParetoDom (S j) (S i)) :
    paretoRank S j < paretoRank S i := by
  rw [paretoRank_eq_sup S i]
  have hj : j ∈ predSet S i := (mem_predSet_iff S).mpr h
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun k => paretoRank S k + 1) hj)

/-- If `paretoRank S i = r + 1`, there exists a dominating solution `j` with
`paretoRank S j = r`. -/
theorem exists_pred_of_paretoRank_succ {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i : Fin N} {r : ℕ} (h : paretoRank S i = r + 1) :
    ∃ j : Fin N, ParetoDom (S j) (S i) ∧ paretoRank S j = r := by
  have hne : (predSet S i).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : paretoRank S i = 0 := by
      rw [paretoRank_eq_sup, h_empty, Finset.sup_empty]
      rfl
    omega
  obtain ⟨j, hj_mem, hj_sup⟩ :=
    Finset.exists_mem_eq_sup (predSet S i) hne (fun j => paretoRank S j + 1)
  rw [← paretoRank_eq_sup, h] at hj_sup
  exact ⟨j, (mem_predSet_iff S).mp hj_mem, by omega⟩

/-- Every rank level set `{ i | paretoRank S i = r }` is a Pareto front. -/
theorem paretoFront_of_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (r : ℕ) :
    IsParetoFront S (Finset.univ.filter (fun i => paretoRank S i = r)) := by
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hlt := paretoRank_lt_of_paretoDom S h
    omega
  · have hlt := paretoRank_lt_of_paretoDom S h
    omega

/-- Axiomatic uniqueness of Pareto ranking: any rank assignment `f : Fin N → ℕ` that strictly
increases along `ParetoDom` and witnesses a rank-`r` dominator for every rank-`(r + 1)`
solution must equal `paretoRank S`. -/
theorem paretoRank_unique {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (f : Fin N → ℕ)
    (hmono : ∀ i j : Fin N, ParetoDom (S j) (S i) → f j < f i)
    (hpred : ∀ (i : Fin N) (r : ℕ), f i = r + 1 →
      ∃ j : Fin N, ParetoDom (S j) (S i) ∧ f j = r) :
    f = paretoRank S := by
  funext i
  suffices h : ∀ (c : ℕ) (x : Fin N), (predSet S x).card = c → f x = paretoRank S x from
    h (predSet S i).card i rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro x hcx
    apply le_antisymm
    · cases hfx : f x with
      | zero => exact Nat.zero_le _
      | succ r =>
        obtain ⟨j, hdom, hfj⟩ := hpred x r hfx
        have hcard : (predSet S j).card < c := hcx ▸ predSet_card_lt_of_paretoDom S hdom
        have heq : f j = paretoRank S j := ih (predSet S j).card hcard j rfl
        have hlt : paretoRank S j < paretoRank S x := paretoRank_lt_of_paretoDom S hdom
        omega
    · rw [paretoRank_eq_sup]
      refine Finset.sup_le fun j hj => ?_
      have hdom : ParetoDom (S j) (S x) := (mem_predSet_iff S).mp hj
      have hcard : (predSet S j).card < c := hcx ▸ predSet_card_lt_of_paretoDom S hdom
      have heq : f j = paretoRank S j := ih (predSet S j).card hcard j rfl
      have hlt : f j < f x := hmono x j hdom
      omega

/-! ### Stable Sorting and Ordinal Rank Matrices -/

/-- Lexicographical strict order on `Fin M → α`. -/
def lexLT {α : Type*} [LT α] {M : ℕ} (y z : Fin M → α) : Prop :=
  ∃ k : Fin M, (∀ l : Fin M, l < k → y l = z l) ∧ y k < z k

/-- Column-`k` strict total order induced by an initial lexicographic sort followed by
iterative stable sorts on objectives `1, ..., M - 1`:
for `k = 0`, lexicographic order with index tie-breaking;
for `k > 0`, comparison on objective `k` with ties broken by column `k - 1`. -/
def colOrderLT {α : Type*} [LT α] {N M : ℕ} (S : Fin N → Fin M → α) :
    ℕ → Fin N → Fin N → Prop
  | 0, i, j => lexLT (S i) (S j) ∨ (S i = S j ∧ i < j)
  | k + 1, i, j =>
      if hk : k + 1 < M then
        S i ⟨k + 1, hk⟩ < S j ⟨k + 1, hk⟩ ∨
          (S i ⟨k + 1, hk⟩ = S j ⟨k + 1, hk⟩ ∧ colOrderLT S k i j)
      else i < j

/-- `colOrderLT` is irreflexive for every `k`. -/
lemma colOrderLT_irrefl {α : Type*} [Preorder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (k : ℕ) (i : Fin N) :
    ¬ colOrderLT S k i i := by
  induction k with
  | zero =>
    simp only [colOrderLT, lexLT]
    rintro (⟨_, _, hl⟩ | ⟨_, hi⟩)
    · exact lt_irrefl _ hl
    · exact lt_irrefl _ hi
  | succ k ih =>
    simp only [colOrderLT]
    split_ifs
    · rintro (h | ⟨_, h⟩)
      · exact lt_irrefl _ h
      · exact ih h
    · exact lt_irrefl _

/-- `colOrderLT` is transitive for every `k`. -/
lemma colOrderLT_trans {α : Type*} [Preorder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (k : ℕ) {a b c : Fin N}
    (hab : colOrderLT S k a b) (hbc : colOrderLT S k b c) :
    colOrderLT S k a c := by
  induction k with
  | zero =>
    rcases hab with ⟨m₁, hm₁_eq, hm₁_lt⟩ | ⟨hab_eq, hab_lt⟩ <;>
    rcases hbc with ⟨m₂, hm₂_eq, hm₂_lt⟩ | ⟨hbc_eq, hbc_lt⟩
    · left
      rcases lt_trichotomy m₁ m₂ with h | rfl | h
      · exact ⟨m₁, fun l hl => (hm₁_eq l hl).trans (hm₂_eq l (lt_trans hl h)),
          hm₂_eq m₁ h ▸ hm₁_lt⟩
      · exact ⟨m₁, fun l hl => (hm₁_eq l hl).trans (hm₂_eq l hl), lt_trans hm₁_lt hm₂_lt⟩
      · exact ⟨m₂, fun l hl => (hm₁_eq l (lt_trans hl h)).trans (hm₂_eq l hl),
          hm₁_eq m₂ h ▸ hm₂_lt⟩
    · left
      exact ⟨m₁, fun l hl => hbc_eq ▸ hm₁_eq l hl, hbc_eq ▸ hm₁_lt⟩
    · left
      exact ⟨m₂, fun l hl => hab_eq ▸ hm₂_eq l hl, hab_eq ▸ hm₂_lt⟩
    · right
      exact ⟨hab_eq.trans hbc_eq, lt_trans hab_lt hbc_lt⟩
  | succ k ih =>
    by_cases hk : k + 1 < M
    · simp only [colOrderLT, dite_eq_left hk] at hab hbc ⊢
      rcases hab with hab_lt | ⟨hab_eq, hab_rec⟩ <;>
      rcases hbc with hbc_lt | ⟨hbc_eq, hbc_rec⟩
      · exact Or.inl (lt_trans hab_lt hbc_lt)
      · exact Or.inl (hbc_eq ▸ hab_lt)
      · exact Or.inl (hab_eq ▸ hbc_lt)
      · exact Or.inr ⟨hab_eq.trans hbc_eq, ih hab_rec hbc_rec⟩
    · simp only [colOrderLT, dite_eq_right hk] at hab hbc ⊢
      exact lt_trans hab hbc

/-- `colOrderLT` is trichotomous for every `k` over any linear order. -/
lemma colOrderLT_trichotomous {α : Type*} [LinearOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (k : ℕ) (i j : Fin N) :
    colOrderLT S k i j ∨ i = j ∨ colOrderLT S k j i := by
  induction k with
  | zero =>
    simp only [colOrderLT]
    by_cases h_eq : S i = S j
    · rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl (Or.inr ⟨h_eq, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨h_eq.symm, h⟩))
    · have hex : ∃ l : ℕ, ∃ hl : l < M, S i ⟨l, hl⟩ ≠ S j ⟨l, hl⟩ := by
        by_contra h
        push Not at h
        exact h_eq (funext fun ⟨l, hl⟩ => h l hl)
      classical
      let l₀ := Nat.find hex
      obtain ⟨hl₀, hne⟩ := Nat.find_spec hex
      have hmin : ∀ l : Fin M, l < ⟨l₀, hl₀⟩ → S i l = S j l := fun ⟨l, hl⟩ hlt => by
        by_contra hne'
        exact Nat.find_min hex hlt ⟨hl, hne'⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inl ⟨⟨l₀, hl₀⟩, hmin, hlt⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨l₀, hl₀⟩, fun l hl => (hmin l hl).symm, hgt⟩))
  | succ k ih =>
    simp only [colOrderLT]
    split_ifs with hk
    · rcases lt_trichotomy (S i ⟨k + 1, hk⟩) (S j ⟨k + 1, hk⟩) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases ih with h | h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h⟩))
      · exact Or.inr (Or.inr (Or.inl hgt))
    · rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

/-- `colOrderLT` respects non-decreasing order on objective `k`. -/
lemma colOrderLT_sorted {α : Type*} [Preorder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {k : ℕ} (hk : k < M) {i j : Fin N}
    (h : colOrderLT S k i j) :
    S i ⟨k, hk⟩ ≤ S j ⟨k, hk⟩ := by
  cases k with
  | zero =>
    rcases h with ⟨l, hl_eq, hl_lt⟩ | ⟨heq, _⟩
    · rcases Nat.eq_zero_or_pos l.val with h0 | hpos
      · have hl0 : l = ⟨0, hk⟩ := Fin.ext h0
        rw [← hl0]
        exact le_of_lt hl_lt
      · exact le_of_eq (hl_eq ⟨0, hk⟩ hpos)
    · rw [heq]
  | succ k' =>
    simp only [colOrderLT, dite_eq_left hk] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- `colOrderLT` preserves `ParetoDom` at every objective `k < M`. -/
lemma colOrderLT_dom_pres {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {k : ℕ} (hk : k < M) {i j : Fin N}
    (h : ParetoDom (S i) (S j)) :
    colOrderLT S k i j := by
  induction k with
  | zero =>
    left
    classical
    have hne : ∃ m : Fin M, S i m ≠ S j m := by
      by_contra h_all
      push Not at h_all
      exact h.2 (funext h_all)
    let s : Finset (Fin M) := Finset.univ.filter (fun m => S i m ≠ S j m)
    have hs : s.Nonempty := by
      obtain ⟨m, hm⟩ := hne
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
    refine ⟨s.min' hs, fun l hl => ?_, ?_⟩
    · by_contra hne_l
      have hl_mem : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne_l⟩
      exact absurd (s.min'_le l hl_mem) (not_le_of_gt hl)
    · have hm_mem : s.min' hs ∈ s := s.min'_mem hs
      rw [Finset.mem_filter] at hm_mem
      exact lt_of_le_of_ne (h.1 (s.min' hs)) hm_mem.2
  | succ k ih =>
    simp only [colOrderLT, dite_eq_left hk]
    rcases lt_or_eq_of_le (h.1 ⟨k + 1, hk⟩) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, ih (Nat.lt_of_succ_lt hk)⟩

/-- Any irreflexive, transitive, trichotomous relation on `Fin N` induces a sorting permutation
whose inverse is order-preserving (mapping each element to the number of strictly smaller
elements). -/
theorem perm_of_strictLinearOrder {N : ℕ} (lt : Fin N → Fin N → Prop)
    (hirr : ∀ i, ¬ lt i i)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htri : ∀ i j, lt i j ∨ i = j ∨ lt j i) :
    ∃ p : Equiv.Perm (Fin N), ∀ i j : Fin N, p.symm i < p.symm j ↔ lt i j := by
  classical
  let S : Fin N → Finset (Fin N) := fun i => Finset.univ.filter (fun x => lt x i)
  have hcard : ∀ i : Fin N, (S i).card < N := fun i => by
    have hss : S i ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hi : i ∈ S i := heq.symm ▸ Finset.mem_univ i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hirr i hi
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  let f : Fin N → Fin N := fun i => ⟨(S i).card, hcard i⟩
  have hmono : ∀ i j : Fin N, lt i j → f i < f j := fun i j hij => by
    have hss : S i ⊂ S j := by
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact htrans x i j hx hij
      · have hi : i ∈ S j := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hij
        have hi' := hsub hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact hirr i hi'
    exact Finset.card_lt_card hss
  have hinj : Function.Injective f := fun i j hij => by
    rcases htri i j with h | rfl | h
    · exact absurd hij (ne_of_lt (hmono i j h))
    · rfl
    · exact absurd hij.symm (ne_of_lt (hmono j i h))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective f hbij
  refine ⟨e.symm, fun i j => ?_⟩
  change f i < f j ↔ lt i j
  constructor
  · intro hlt
    rcases htri i j with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (not_lt_of_gt (hmono j i h))
  · exact hmono i j

/-- A valid permutation matrix `P` for population `S`: each column `P k` sorts solutions
non-decreasingly with respect to objective `k`, and preserves the strict Pareto dominance
order `ParetoDom (S i) (S j) → (P k).symm i < (P k).symm j`. -/
structure IsValidPermMatrix {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N)) : Prop where
  sorted : ∀ (k : Fin M) (t₁ t₂ : Fin N), t₁ < t₂ → S (P k t₁) k ≤ S (P k t₂) k
  dom_pres : ∀ (k : Fin M) (i j : Fin N),
    ParetoDom (S i) (S j) → (P k).symm i < (P k).symm j

/-- Ordinal rank matrix associated with permutation family `P`:
`ordRankMatrix P k i = (P k).symm i` is the 0-indexed position of solution `i` in column `k`. -/
def ordRankMatrix {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N)) : Fin M → Fin N → Fin N :=
  fun k => (P k).symm

/-- Cancellation identity `ordRankMatrix P k (P k t) = t`. -/
@[simp]
lemma ordRank_apply_perm {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N))
    (k : Fin M) (t : Fin N) :
    ordRankMatrix P k (P k t) = t :=
  (P k).symm_apply_apply t

/-- Inverse cancellation identity `P k (ordRankMatrix P k i) = i`. -/
@[simp]
lemma perm_apply_ordRank {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N))
    (k : Fin M) (i : Fin N) :
    P k (ordRankMatrix P k i) = i :=
  (P k).apply_symm_apply i

/-- Every finite population over a linear order admits a valid permutation matrix, constructed
by lexicographic sorting on objective `0` and iterative stable sorting on objectives
`1, ..., M - 1`. -/
theorem exists_validPermMatrix {α : Type*} [LinearOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) :
    ∃ P : Fin M → Equiv.Perm (Fin N), IsValidPermMatrix S P := by
  have hex : ∀ k : Fin M, ∃ p : Equiv.Perm (Fin N),
      ∀ i j : Fin N, p.symm i < p.symm j ↔ colOrderLT S k.val i j :=
    fun k => perm_of_strictLinearOrder (colOrderLT S k.val)
      (colOrderLT_irrefl S k.val)
      (fun _ _ _ => colOrderLT_trans S k.val)
      (colOrderLT_trichotomous S k.val)
  choose P hP using hex
  refine ⟨P, ?_, ?_⟩
  · intro k t₁ t₂ ht
    have hlt : (P k).symm (P k t₁) < (P k).symm (P k t₂) := by
      simpa using ht
    exact colOrderLT_sorted S k.isLt ((hP k (P k t₁) (P k t₂)).mp hlt)
  · intro k i j hdom
    exact (hP k i j).mpr (colOrderLT_dom_pres S k.isLt hdom)

/-- In any valid permutation matrix, the first element `P k 0` of every column is Pareto
optimal. -/
theorem leftmost_non_dominated {α : Type*} [LE α] {N M : ℕ} (hN : 0 < N)
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) (k : Fin M) :
    IsParetoOptimal S (P k ⟨0, hN⟩) := by
  intro j hj
  have hlt := hP.dom_pres k j (P k ⟨0, hN⟩) hj
  rw [(P k).symm_apply_apply ⟨0, hN⟩] at hlt
  exact Nat.not_lt_zero _ hlt

/-- For every objective `k` and positions `t₁ < t₂`, `S (P k t₂)` does not dominate
`S (P k t₁)`. -/
theorem earlier_not_dominated_by_later {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) (k : Fin M) {t₁ t₂ : Fin N} (ht : t₁ < t₂) :
    ¬ ParetoDom (S (P k t₂)) (S (P k t₁)) := by
  intro h
  have hlt := hP.dom_pres k (P k t₂) (P k t₁) h
  simp only [Equiv.symm_apply_apply] at hlt
  exact lt_asymm ht hlt

/-- If `S i` dominates `S j`, then `ordRankMatrix P k i < ordRankMatrix P k j` for all `k`. -/
theorem paretoDom_imp_ordRank_lt {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N} (h : ParetoDom (S i) (S j)) :
    ∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j :=
  fun k => hP.dom_pres k i j h

/-- If `ordRankMatrix P k j < ordRankMatrix P k i` for some `k`, then `S i` does not
dominate `S j`. -/
theorem ordRank_gt_imp_not_paretoDom {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N}
    (h : ∃ k : Fin M, ordRankMatrix P k j < ordRankMatrix P k i) :
    ¬ ParetoDom (S i) (S j) := by
  obtain ⟨k, hk⟩ := h
  intro hdom
  exact lt_asymm hk (paretoDom_imp_ordRank_lt S P hP hdom k)

/-- If the ordinal ranks of `i` and `j` cross between two objectives, then `S i` and `S j`
are mutually non-dominated. -/
theorem ordRank_cross_imp_mutuallyNonDom {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N}
    (h₁ : ∃ k : Fin M, ordRankMatrix P k j < ordRankMatrix P k i)
    (h₂ : ∃ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) :
    MutuallyNonDom (S i) (S j) :=
  ⟨ordRank_gt_imp_not_paretoDom S P hP h₁, ordRank_gt_imp_not_paretoDom S P hP h₂⟩

/-- If `ordRankMatrix P k i < ordRankMatrix P k j` for all `k`, then `CoordLE (S i) (S j)`. -/
lemma ordRank_lt_imp_coordLE {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N}
    (h : ∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) :
    CoordLE (S i) (S j) := by
  intro k
  have hk := hP.sorted k ((P k).symm i) ((P k).symm j) (h k)
  simpa only [Equiv.apply_symm_apply] using hk

/-- When `0 < M` and `S` has distinct objective vectors, Pareto dominance is equivalent to
strict coordinatewise ordinal-rank dominance. -/
theorem ordRank_lt_iff_paretoDom_of_injective {α : Type*} [LE α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (i j : Fin N) :
    ParetoDom (S i) (S j) ↔ ∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j := by
  refine ⟨paretoDom_imp_ordRank_lt S P hP,
    fun h => ⟨ordRank_lt_imp_coordLE S P hP h, fun heq => ?_⟩⟩
  have hij : i = j := hS heq
  subst hij
  exact lt_irrefl _ (h ⟨0, hM⟩)

/-- Even with duplicate objective vectors, `ParetoDom (S i) (S j)` holds iff `i` has strictly
smaller ordinal rank than `j` in every objective and `S i ≠ S j`. -/
theorem ordRank_lt_and_ne_iff_paretoDom {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) (i j : Fin N) :
    ParetoDom (S i) (S j) ↔
      (∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) ∧ S i ≠ S j := by
  constructor
  · intro h
    exact ⟨paretoDom_imp_ordRank_lt S P hP h, h.2⟩
  · rintro ⟨h_lt, h_ne⟩
    exact ⟨ordRank_lt_imp_coordLE S P hP h_lt, h_ne⟩

/-- Sorting non-decreasingly on each objective alone (without tie-breaking stability) is not
sufficient to preserve Pareto dominance: there exist `S : Fin 2 → Fin 2 → ℕ` and
coordinate-sorting permutations `P` such that `ParetoDom (S 0) (S 1)` holds yet
`ordRankMatrix P 0 1 < ordRankMatrix P 0 0`. -/
theorem stability_necessary_counterexample :
    ∃ (S : Fin 2 → Fin 2 → ℕ) (P : Fin 2 → Equiv.Perm (Fin 2)),
      (∀ (k : Fin 2) (t₁ t₂ : Fin 2), t₁ < t₂ → S (P k t₁) k ≤ S (P k t₂) k) ∧
      ParetoDom (S 0) (S 1) ∧
      ordRankMatrix P 0 1 < ordRankMatrix P 0 0 := by
  refine ⟨fun i k => if i = 1 ∧ k = 1 then 1 else 0,
    fun k => if k = 0 then Equiv.swap 0 1 else Equiv.refl _, ?_, ?_, ?_⟩
  · intro k t₁ t₂ ht
    fin_cases k <;> fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
  · refine ⟨fun k => ?_, fun h => ?_⟩
    · fin_cases k <;> decide
    · have h1 := congr_fun h 1
      simp at h1
  · simp [ordRankMatrix]

end CslibFrontier.Algorithms.Sorting.NonDominated
