/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Algorithms.Sorting.NonDominated.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Ring

/-!
# Ordinal-Rank Non-Dominated Sorting Algorithms and Complexity Bounds

This module formalizes two rank-based non-dominated sorting algorithms operating on an ordinal
rank matrix (a dominance-preserving family of coordinate-sorting permutations), proves their
exact correctness and functional equivalence against `paretoRank`, and establishes exact
rank-update accounting and iteration complexity bounds.

## Main definitions

* `CslibFrontier.Algorithms.Sorting.NonDominated.kDomSet`, `domSetIntersect`: per-objective
  and intersected same-rank ordinal dominance sets.
* `CslibFrontier.Algorithms.Sorting.NonDominated.argmaxOrdRank`: objective coordinate
  maximizing the ordinal rank of a given solution.
* `CslibFrontier.Algorithms.Sorting.NonDominated.PrefixMaxInv`: prefix-maximum dynamic
  programming invariant along any dominance-respecting topological order.
* `CslibFrontier.Algorithms.Sorting.NonDominated.rankOrdinal`, `rankOrdinalDupSafe`:
  ordinal-rank non-dominated sorting (for distinct objective vectors and with duplicate-safe
  tie checking, respectively).
* `CslibFrontier.Algorithms.Sorting.NonDominated.rankIntersect`: set-intersection
  non-dominated sorting maintaining explicit rank level sets.
* `CslibFrontier.Algorithms.Sorting.NonDominated.rankOrdTotalIters`, `rankOrdTotalUpdates`:
  inner-loop iteration count and cumulative rank-increment count of `rankOrdinal`.

## Main results

* `domSetIntersect_eq_true_domSet`: intersection of per-objective ordinal dominance sets
  equals the true same-rank Pareto dominance set for injective populations.
* `argmaxOrdRank_minimizes_successors`: choosing the objective of maximum ordinal rank
  minimizes the cardinality of the candidate successor set.
* `rankOrdinal_eq_paretoRank`, `rankOrdinalDupSafe_eq_paretoRank`: exact correctness of
  ordinal-rank non-dominated sorting over any partial order.
* `rankIntersect_eq_paretoRank`, `rankIntersect_eq_rankOrdinal`: exact correctness of
  intersection-based non-dominated sorting and functional equivalence with `rankOrdinal`.
* `rankOrdinal_totalUpdates_eq_sum_ranks`: the total number of rank increments performed by
  `rankOrdinal` equals `∑ j, paretoRank S j`.
* `rankOrdinal_totalIters_le`, `rankOrdinal_totalIters_eq_of_all_eq`: tight worst-case
  upper bound `N * (N - 1) / 2` on inner-loop iterations, attained when all coordinate
  permutations coincide.
* `rankOrdinal_worstCase_singleFront_multiObj`: `N ^ 2 / 4` upper bound on inner-loop
  iterations whenever two objective permutations are reverses of one another.
-/

@[expose] public section

namespace CslibFrontier.Algorithms.Sorting.NonDominated

/-! ### Dominance Sets and Optimal Pivot Objective Selection -/

/-- Objective-`k` dominance set at provisional `rank`:
solutions `j` with `rank i = rank j` and `ordRankMatrix P k i < ordRankMatrix P k j`. -/
def kDomSet {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ)
    (k : Fin M) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => rank i = rank j ∧ ordRankMatrix P k i < ordRankMatrix P k j)

/-- Intersection of per-objective dominance sets across all objectives `k : Fin M`. -/
def domSetIntersect {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    (fun k => kDomSet P rank k i)

/-- Under distinctness of objective vectors, `domSetIntersect` equals the true same-rank
Pareto dominance set `{ j | rank i = rank j ∧ ParetoDom (S i) (S j) }`. -/
theorem domSetIntersect_eq_true_domSet {α : Type*} [LE α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (rank : Fin N → ℕ) (i j : Fin N) :
    j ∈ domSetIntersect hM P rank i ↔ rank i = rank j ∧ ParetoDom (S i) (S j) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  unfold domSetIntersect kDomSet
  erw [Finset.mem_inf']
  simp only [Finset.mem_univ, Finset.mem_filter, true_and, forall_and, forall_const,
    ordRank_lt_iff_paretoDom_of_injective hM S hS P hP i j]

/-- Objective coordinate `k` maximizing `ordRankMatrix P k i` over `k : Fin M`. -/
def argmaxOrdRank {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (i : Fin N) : Fin M :=
  Fin.foldl M (fun best k =>
    if ordRankMatrix P best i < ordRankMatrix P k i then k else best) ⟨0, hM⟩

/-- `argmaxOrdRank` achieves the maximum ordinal rank across all objectives `k`. -/
lemma le_ordRank_argmaxOrdRank {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) (k : Fin M) :
    ordRankMatrix P k i ≤ ordRankMatrix P (argmaxOrdRank hM P i) i := by
  let step : Fin M → Fin M → Fin M := fun best k =>
    if ordRankMatrix P best i < ordRankMatrix P k i then k else best
  have hstep : ∀ a b : Fin M,
      ordRankMatrix P a i ≤ ordRankMatrix P (step a b) i ∧
      ordRankMatrix P b i ≤ ordRankMatrix P (step a b) i := by
    intro a b
    dsimp [step]
    split_ifs with h
    · exact ⟨le_of_lt h, le_rfl⟩
    · exact ⟨le_rfl, not_lt.mp h⟩
  have hinv : ∀ (m : ℕ) (hm : m ≤ M) (init : Fin M),
      ordRankMatrix P init i ≤
        ordRankMatrix P (Fin.foldl m (fun best (j : Fin m) =>
          step best ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) init) i ∧
      ∀ l : Fin M, l.val < m →
        ordRankMatrix P l i ≤
          ordRankMatrix P (Fin.foldl m (fun best (j : Fin m) =>
            step best ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) init) i := by
    intro m
    induction m with
    | zero =>
      intro hm init
      rw [Fin.foldl_zero]
      exact ⟨le_rfl, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm init
      rw [Fin.foldl_succ_last]
      obtain ⟨hinit, hl⟩ := ih (Nat.le_of_succ_le hm) init
      obtain ⟨hs1, hs2⟩ := hstep _ ⟨m, hm⟩
      refine ⟨le_trans hinit hs1, fun l hlm => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlm) with heq | hlt
      · have hle : l = ⟨m, hm⟩ := Fin.ext heq
        rw [hle]
        exact hs2
      · exact le_trans (hl l hlt) hs1
  exact (hinv M le_rfl ⟨0, hM⟩).2 k k.isLt

/-- Cardinality of successors `{ j | π.symm i < π.symm j }` equals `N - 1 - (π.symm i).val`. -/
lemma card_filter_ordRank_gt {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (Finset.univ.filter (fun j => π.symm i < π.symm j)).card = N - 1 - (π.symm i).val := by
  set a : Fin N := π.symm i
  have h1 : (Finset.univ.filter (fun j => a < π.symm j)).card =
      (Finset.univ.filter (fun x : Fin N => a < x)).card := by
    refine Finset.card_bij (fun j _ => π.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact π.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨π x, by simp [hx], by simp⟩
  have h2 : (Finset.univ.filter (fun x : Fin N => ¬ a < x)).card = a.val + 1 := by
    rw [← Finset.card_range (a.val + 1)]
    refine Finset.card_bij (fun (x : Fin N) _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le hx
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨k, lt_of_le_of_lt (Nat.le_of_lt_succ hk) a.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact Nat.le_of_lt_succ hk
  have h_disj : Disjoint (Finset.univ.filter (fun x : Fin N => a < x))
      (Finset.univ.filter (fun x : Fin N => ¬ a < x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hx2 hx1
  have h_union : Finset.univ.filter (fun x : Fin N => a < x) ∪
      Finset.univ.filter (fun x : Fin N => ¬ a < x) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em (a < x))
  have h_sum : (Finset.univ.filter (fun x : Fin N => a < x)).card +
      (Finset.univ.filter (fun x : Fin N => ¬ a < x)).card = N := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.card_univ, Fintype.card_fin]
  omega

/-- Choosing `k = argmaxOrdRank hM P i` minimizes the cardinality of the candidate successor
set `{ j | ordRankMatrix P k i < ordRankMatrix P k j }` across all objectives `k`. -/
theorem argmaxOrdRank_minimizes_successors {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) (k : Fin M) :
    (Finset.univ.filter (fun j =>
      ordRankMatrix P (argmaxOrdRank hM P i) i <
      ordRankMatrix P (argmaxOrdRank hM P i) j)).card ≤
    (Finset.univ.filter (fun j => ordRankMatrix P k i < ordRankMatrix P k j)).card := by
  have h : (ordRankMatrix P k i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val :=
    le_ordRank_argmaxOrdRank hM P i k
  simp only [ordRankMatrix] at h ⊢
  erw [card_filter_ordRank_gt (P (argmaxOrdRank hM P i)) i, card_filter_ordRank_gt (P k) i]
  exact Nat.sub_le_sub_left h (N - 1)

/-! ### Prefix-Max Topological Dynamic Programming Invariant -/

/-- General loop-invariant induction principle for `Fin.foldl N`. -/
lemma fin_foldl_invariant {N : ℕ} {β : Type*} (Inv : ℕ → β → Prop)
    (step : β → Fin N → β) (init : β)
    (h0 : Inv 0 init)
    (hstep : ∀ t : Fin N, ∀ a : β, Inv t.val a → Inv (t.val + 1) (step a t)) :
    Inv N (Fin.foldl N step init) := by
  induction N with
  | zero =>
    rw [Fin.foldl_zero]
    exact h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hstep (Fin.last n) _ (ih (fun a i => step a i.castSucc)
      (fun t a ht => hstep t.castSucc a ht))

/-- Prefix-max loop invariant for topological rank-based non-dominated sorting:
after processing the first `t` elements of dominance-preserving order `ord`,
`rank x` equals `max { paretoRank S (ord s) + 1 | s < t ∧ ParetoDom (S (ord s)) (S x) }`
(or `0` when the set is empty). -/
noncomputable def PrefixMaxInv {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) (t : ℕ) (rank : Fin N → ℕ) : Prop :=
  letI := Classical.propDecidable
  ∀ x : Fin N, rank x =
    (Finset.univ.filter (fun s : Fin N => s.val < t ∧ ParetoDom (S (ord s)) (S x))).sup
      (fun s => paretoRank S (ord s) + 1)

/-- At `t = 0`, the zero-initialized rank array satisfies `PrefixMaxInv`. -/
lemma prefixMaxInv_zero {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) :
    PrefixMaxInv S ord 0 (fun _ => 0) := by
  intro x
  simp

/-- At `t = N`, `PrefixMaxInv` implies `rank = paretoRank S`. -/
lemma prefixMaxInv_finish {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord N rank) :
    rank = paretoRank S := by
  let := Classical.propDecidable
  funext x
  rw [hinv x, paretoRank_eq_sup]
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.le_sup (f := fun j => paretoRank S j + 1) ((mem_predSet_iff S).mpr hs.2)
  · apply Finset.sup_le
    intro j hj
    rw [mem_predSet_iff] at hj
    have hs : ord.symm j ∈
        Finset.univ.filter (fun s : Fin N => s.val < N ∧ ParetoDom (S (ord s)) (S x)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply, true_and]
      exact ⟨(ord.symm j).isLt, hj⟩
    have hle := Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) hs
    simpa only [Equiv.apply_symm_apply] using hle

/-- Under `PrefixMaxInv` along any topological order `ord` of `ParetoDom`, at step `t` with
`i = ord t`, we have `rank i = paretoRank S i` and `rank i ≤ rank j` for every `j` dominated
by `i`. -/
lemma prefixMaxInv_step_bounds {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    (htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) → ord.symm a < ord.symm b)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t.val rank) :
    rank (ord t) = paretoRank S (ord t) ∧
    (∀ j : Fin N, ParetoDom (S (ord t)) (S j) → rank (ord t) ≤ rank j) := by
  let := Classical.propDecidable
  have hrank : rank (ord t) = paretoRank S (ord t) := by
    apply le_antisymm
    · rw [hinv (ord t), paretoRank_eq_sup]
      refine Finset.sup_le fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.le_sup (f := fun j => paretoRank S j + 1) ((mem_predSet_iff S).mpr hs.2)
    · rw [paretoRank_eq_sup, hinv (ord t)]
      refine Finset.sup_le fun j hj => ?_
      have hdom : ParetoDom (S j) (S (ord t)) := (mem_predSet_iff S).mp hj
      have hlt : (ord.symm j).val < t.val := by
        have := htopo j (ord t) hdom
        rwa [ord.symm_apply_apply] at this
      have hmem : ord.symm j ∈ Finset.univ.filter (fun s : Fin N =>
          s.val < t.val ∧ ParetoDom (S (ord s)) (S (ord t))) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord.apply_symm_apply]
        exact ⟨hlt, hdom⟩
      simpa [ord.apply_symm_apply] using
        Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) hmem
  refine ⟨hrank, fun j hj => ?_⟩
  rw [hrank]
  cases h : paretoRank S (ord t) with
  | zero => exact Nat.zero_le _
  | succ r =>
    obtain ⟨u, hu_dom, hu_rank⟩ := exists_pred_of_paretoRank_succ S h
    have huj : ParetoDom (S u) (S j) := paretoDom_trans hu_dom hj
    have hlt : (ord.symm u).val < t.val := by
      have := htopo u (ord t) hu_dom
      rwa [ord.symm_apply_apply] at this
    have hmem : ord.symm u ∈ Finset.univ.filter (fun s : Fin N =>
        s.val < t.val ∧ ParetoDom (S (ord s)) (S j)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ord.apply_symm_apply]
      exact ⟨hlt, huj⟩
    rw [hinv j]
    have hle := Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) hmem
    simpa [ord.apply_symm_apply, hu_rank] using hle

open Classical in
/-- Incrementing `rank j` whenever `ParetoDom (S (ord t)) (S j)` and `rank (ord t) = rank j`
preserves `PrefixMaxInv` from `t` to `t + 1`. -/
lemma prefixMaxInv_step_update {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    (htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) → ord.symm a < ord.symm b)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t.val rank) :
    PrefixMaxInv S ord (t.val + 1)
      (fun j => if ParetoDom (S (ord t)) (S j) ∧ rank (ord t) = rank j
                then rank j + 1 else rank j) := by
  let := Classical.propDecidable
  intro x
  obtain ⟨hrank_t, hle⟩ := prefixMaxInv_step_bounds S ord htopo t hinv
  by_cases hdom : ParetoDom (S (ord t)) (S x)
  · have hfilter :
        Finset.univ.filter (fun s : Fin N => s.val < t.val + 1 ∧ ParetoDom (S (ord s)) (S x)) =
        insert t (Finset.univ.filter (fun s : Fin N => s.val < t.val
            ∧ ParetoDom (S (ord s)) (S x))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hs_lt, hs_dom⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs_lt with h | h
        · exact Or.inr ⟨h, hs_dom⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨hs_lt, hs_dom⟩)
        · exact ⟨Nat.lt_succ_self _, hdom⟩
        · exact ⟨Nat.lt_succ_of_lt hs_lt, hs_dom⟩
    rw [hfilter, Finset.sup_insert, ← hinv x, ← hrank_t]
    simp only [hdom, true_and]
    have h1 := hle x hdom
    split_ifs with heq
    · rw [heq, max_eq_left (Nat.le_succ _)]
    · rw [max_eq_right (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 heq))]
  · have hfilter :
        Finset.univ.filter (fun s : Fin N => s.val < t.val + 1 ∧ ParetoDom (S (ord s)) (S x)) =
        Finset.univ.filter (fun s : Fin N => s.val < t.val ∧ ParetoDom (S (ord s)) (S x)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs_lt, hs_dom⟩
        refine ⟨?_, hs_dom⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs_lt with h | h
        · exact h
        · exfalso; apply hdom; rw [← Fin.ext h]; exact hs_dom
      · rintro ⟨hs_lt, hs_dom⟩
        exact ⟨Nat.lt_succ_of_lt hs_lt, hs_dom⟩
    rw [hfilter, ← hinv x]
    simp [hdom]

/-! ### Ordinal-Rank Non-Dominated Sorting -/

/-- One outer-loop step of ordinal-rank non-dominated sorting for `i = P 0 t`:
selects `k = argmaxOrdRank hM P i` and increments `rank j` for every `j` with
`ordRankMatrix P k i < ordRankMatrix P k j`, `rank i = rank j`, and
`∀ l, ordRankMatrix P l i < ordRankMatrix P l j`. -/
def rankOrdStep {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let i := P ⟨0, hM⟩ t
  let k := argmaxOrdRank hM P i
  fun j =>
    if ordRankMatrix P k i < ordRankMatrix P k j ∧
       rank i = rank j ∧
       (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j)
    then rank j + 1
    else rank j

/-- Ordinal-rank non-dominated sorting: iterates `rankOrdStep` over `t = 0, ..., N - 1`
starting from the all-zero rank assignment. -/
def rankOrdinal {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (rankOrdStep hM P) (fun _ => 0)

/-- Duplicate-safe step of ordinal-rank non-dominated sorting, adding the inequality test
`S i ≠ S j` to handle duplicate objective vectors. -/
def rankOrdStepDupSafe {α : Type*} [DecidableEq α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let i := P ⟨0, hM⟩ t
  let k := argmaxOrdRank hM P i
  fun j =>
    if ordRankMatrix P k i < ordRankMatrix P k j ∧
       rank i = rank j ∧
       (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) ∧
       S i ≠ S j
    then rank j + 1
    else rank j

/-- Duplicate-safe ordinal-rank non-dominated sorting. -/
def rankOrdinalDupSafe {α : Type*} [DecidableEq α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (rankOrdStepDupSafe hM S P) (fun _ => 0)

/-- `rankOrdStep` preserves `PrefixMaxInv` when `S` is injective and `P` is valid. -/
lemma rankOrdStep_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S (P ⟨0, hM⟩) t.val rank) :
    PrefixMaxInv S (P ⟨0, hM⟩) (t.val + 1) (rankOrdStep hM P rank t) := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨0, hM⟩).symm a < (P ⟨0, hM⟩).symm b := fun a b hab =>
    (ordRank_lt_iff_paretoDom_of_injective hM S hS P hP a b).mp hab ⟨0, hM⟩
  have heq : rankOrdStep hM P rank t =
      (fun j => if ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
                then rank j + 1 else rank j) := by
    ext j
    simp only [rankOrdStep]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso
      exact h₂ ⟨(ordRank_lt_iff_paretoDom_of_injective hM S hS P hP _ j).mpr h₁.2.2, h₁.2.1⟩
    · exfalso
      have hlt := (ordRank_lt_iff_paretoDom_of_injective hM S hS P hP _ j).mp h₂.1
      exact h₁ ⟨hlt _, h₂.2, hlt⟩
    · rfl
  rw [heq]
  exact prefixMaxInv_step_update S (P ⟨0, hM⟩) htopo t hinv

/-- `rankOrdStepDupSafe` preserves `PrefixMaxInv` even when `S` has duplicate vectors. -/
lemma rankOrdStepDupSafe_preserves_inv {α : Type*} [PartialOrder α] [DecidableEq α] {N M : ℕ}
    (hM : 0 < M) (S : Fin N → Fin M → α)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S (P ⟨0, hM⟩) t.val rank) :
    PrefixMaxInv S (P ⟨0, hM⟩) (t.val + 1) (rankOrdStepDupSafe hM S P rank t) := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨0, hM⟩).symm a < (P ⟨0, hM⟩).symm b := fun a b hab =>
    ((ordRank_lt_and_ne_iff_paretoDom S P hP a b).mp hab).1 ⟨0, hM⟩
  have heq : rankOrdStepDupSafe hM S P rank t =
      (fun j => if ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
                then rank j + 1 else rank j) := by
    funext j
    dsimp only [rankOrdStepDupSafe]
    have hiff : (ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t) <
          ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j ∧
        rank (P ⟨0, hM⟩ t) = rank j ∧
        (∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j) ∧
        S (P ⟨0, hM⟩ t) ≠ S j) ↔
        (ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j) := by
      constructor
      · intro h1
        exact ⟨(ordRank_lt_and_ne_iff_paretoDom S P hP (P ⟨0, hM⟩ t) j).mpr ⟨h1.2.2.1, h1.2.2.2⟩,
          h1.2.1⟩
      · intro h2
        have hdom := (ordRank_lt_and_ne_iff_paretoDom S P hP (P ⟨0, hM⟩ t) j).mp h2.1
        exact ⟨hdom.1 (argmaxOrdRank hM P (P ⟨0, hM⟩ t)), h2.2, hdom.1, hdom.2⟩
    by_cases h : ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  rw [heq]
  exact prefixMaxInv_step_update S (P ⟨0, hM⟩) htopo t hinv

/-- Correctness of `rankOrdinal`: for any population `S` with distinct objective vectors over
a partial order and any valid permutation matrix `P`, `rankOrdinal hM P = paretoRank S`. -/
theorem rankOrdinal_eq_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdinal hM P = paretoRank S :=
  prefixMaxInv_finish S (P ⟨0, hM⟩)
    (fin_foldl_invariant (PrefixMaxInv S (P ⟨0, hM⟩)) (rankOrdStep hM P) (fun _ => 0)
      (prefixMaxInv_zero S _) (fun t _ h => rankOrdStep_preserves_inv hM S hS P hP t h))

/-- Correctness of `rankOrdinalDupSafe` even when `S` contains duplicate objective vectors. -/
theorem rankOrdinalDupSafe_eq_paretoRank {α : Type*} [PartialOrder α] [DecidableEq α] {N M : ℕ}
    (hM : 0 < M) (S : Fin N → Fin M → α)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdinalDupSafe hM S P = paretoRank S :=
  prefixMaxInv_finish S (P ⟨0, hM⟩)
    (fin_foldl_invariant (PrefixMaxInv S (P ⟨0, hM⟩)) (rankOrdStepDupSafe hM S P) (fun _ => 0)
      (prefixMaxInv_zero S _) (fun t _ h => rankOrdStepDupSafe_preserves_inv hM S P hP t h))

/-! ### Intersection-Based Non-Dominated Sorting -/

/-- Level set of solution indices currently assigned rank `r`. -/
def rankSet {N : ℕ} (rank : Fin N → ℕ) (r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun j => rank j = r)

/-- Prefix-objective ordinal dominance set intersecting `{ j | r_k(i) < r_k(j) }` over
objectives `k = 0, ..., M - 2`. -/
def bitsetDomPrefix {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j =>
    ∀ k : Fin M, k.val + 1 < M → ordRankMatrix P k i < ordRankMatrix P k j)

/-- Dominance set `v` computed at step `t` of intersection-based non-dominated sorting along
the final column `P (M - 1)`. -/
def rankIntDomSet {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Finset (Fin N) :=
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  let i := P lastK t
  bitsetDomPrefix P i ∩
    Finset.univ.filter (fun j => ordRankMatrix P lastK i < ordRankMatrix P lastK j) ∩
    rankSet rank (rank i)

/-- One rank-update step of intersection-based non-dominated sorting along `P (M - 1)`:
increments the rank of every solution in `rankIntDomSet hM P rank t`. -/
def rankIntStep {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let v := rankIntDomSet hM P rank t
  fun j => if j ∈ v then rank j + 1 else rank j

/-- Intersection-based non-dominated sorting (0-indexed ranks). -/
def rankIntersect {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (rankIntStep hM P) (fun _ => 0)

/-- Membership characterization of the intersection dominance set:
`j ∈ v ↔ (∀ k, ordRankMatrix P k i < ordRankMatrix P k j) ∧ rank i = rank j`. -/
lemma mem_rankInt_domSet_iff {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ) (i j : Fin N) :
    j ∈ (bitsetDomPrefix P i ∩
      Finset.univ.filter (fun j =>
        ordRankMatrix P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ i <
          ordRankMatrix P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ j) ∩
      rankSet rank (rank i)) ↔
      (∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) ∧ rank i = rank j := by
  simp only [Finset.mem_inter, bitsetDomPrefix, rankSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun k => ?_, h3.symm⟩
    by_cases hk : k.val + 1 < M
    · exact h1 k hk
    · have hk_eq : k = ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ :=
        Fin.ext (by dsimp; have := k.isLt; omega)
      rw [hk_eq]
      exact h2
  · rintro ⟨h, h3⟩
    exact ⟨⟨fun k _ => h k, h ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩⟩, h3.symm⟩

/-- `rankIntStep` updates the rank level sets `K(r)` and `K(r + 1)` as `K(r) \ v` and
`K(r + 1) ∪ v`, where `r = rank (P (M - 1) t)` and `v = rankIntDomSet hM P rank t`. -/
theorem rankSet_after_rankIntStep {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ) (t : Fin N) :
    rankSet (rankIntStep hM P rank t) (rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t)) =
      rankSet rank (rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t)) \
        rankIntDomSet hM P rank t ∧
    rankSet (rankIntStep hM P rank t) (rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t) + 1) =
      rankSet rank (rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t) + 1) ∪
        rankIntDomSet hM P rank t := by
  refine ⟨Finset.ext fun j => ?_, Finset.ext fun j => ?_⟩
  · simp only [rankSet, rankIntStep, rankIntDomSet, Finset.inter_assoc, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_and]
    split_ifs with hj
    · have hji : rank j = rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t) := hj.2.2
      exact ⟨fun h => by omega, fun h => absurd hji (h.2 hj.1 hj.2.1)⟩
    · tauto
  · simp only [rankSet, rankIntStep, rankIntDomSet, Finset.inter_assoc, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs with hj
    · have hji : rank j = rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t) := hj.2.2
      exact ⟨fun _ => Or.inr hj, fun _ => by omega⟩
    · tauto

/-- `rankIntStep` preserves `PrefixMaxInv` along `P (M - 1)`. -/
lemma rankIntStep_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (t : Fin N) {rank : Fin N → ℕ}
    (hinv : PrefixMaxInv S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) t.val rank) :
    PrefixMaxInv S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) (t.val + 1)
      (rankIntStep hM P rank t) := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).symm a <
        (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).symm b := fun a b hab =>
    (ordRank_lt_iff_paretoDom_of_injective hM S hS P hP a b).mp hab
      ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  have heq : rankIntStep hM P rank t =
      (fun j => if ParetoDom (S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t)) (S j) ∧
                   rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t) = rank j
                then rank j + 1 else rank j) := by
    ext j
    dsimp only [rankIntStep, rankIntDomSet]
    refine if_congr ?_ rfl rfl
    rw [mem_rankInt_domSet_iff hM P rank _ j,
      ordRank_lt_iff_paretoDom_of_injective hM S hS P hP]
  rw [heq]
  exact prefixMaxInv_step_update S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) htopo t hinv

/-- Correctness of `rankIntersect`: for any population `S` with distinct objective vectors
over a partial order and any valid permutation matrix `P`, `rankIntersect hM P = paretoRank S`. -/
theorem rankIntersect_eq_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankIntersect hM P = paretoRank S := by
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  exact prefixMaxInv_finish S (P lastK)
    (fin_foldl_invariant (PrefixMaxInv S (P lastK)) (rankIntStep hM P) (fun _ => 0)
      (prefixMaxInv_zero S _) (fun t _ h => rankIntStep_preserves_inv hM S hS P hP t h))

/-- Functional equivalence of `rankIntersect` and `rankOrdinal`. -/
theorem rankIntersect_eq_rankOrdinal {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankIntersect hM P = rankOrdinal hM P := by
  rw [rankIntersect_eq_paretoRank hM S hS P hP, rankOrdinal_eq_paretoRank hM S hS P hP]

/-! ### Exact Rank-Update Accounting and Iteration Complexity Bounds -/

/-- Number of inner-loop iterations of `rankOrdinal` at outer step `t`: the number of
successors of `i = P 0 t` in column `argmaxOrdRank hM P i`. -/
def rankOrdInnerIters {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (t : Fin N) : ℕ :=
  let i := P ⟨0, hM⟩ t
  let k := argmaxOrdRank hM P i
  N - 1 - (ordRankMatrix P k i).val

/-- Total number of inner-loop iterations performed by `rankOrdinal`. -/
def rankOrdTotalIters {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : ℕ :=
  ∑ t : Fin N, rankOrdInnerIters hM P t

/-- Instrumented step of `rankOrdinal` tracking both the rank assignment and the cumulative
count of rank increments. -/
def rankOrdStepWithCount {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (st : (Fin N → ℕ) × ℕ) (t : Fin N) : (Fin N → ℕ) × ℕ :=
  let i := P ⟨0, hM⟩ t
  let k := argmaxOrdRank hM P i
  let updated := Finset.univ.filter (fun j =>
    ordRankMatrix P k i < ordRankMatrix P k j ∧
    st.1 i = st.1 j ∧
    (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j))
  (rankOrdStep hM P st.1 t, st.2 + updated.card)

/-- Total number of rank increments performed during `rankOrdinal`. -/
def rankOrdTotalUpdates {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : ℕ :=
  (Fin.foldl N (rankOrdStepWithCount hM P) (fun _ => 0, 0)).2

/-- `rankOrdStepWithCount` preserves `PrefixMaxInv` together with `count = ∑ j, rank j`. -/
lemma rankOrdStepWithCount_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (t : Fin N) (st : (Fin N → ℕ) × ℕ)
    (hinv : PrefixMaxInv S (P ⟨0, hM⟩) t.val st.1 ∧ st.2 = ∑ j : Fin N, st.1 j) :
    PrefixMaxInv S (P ⟨0, hM⟩) (t.val + 1) (rankOrdStepWithCount hM P st t).1 ∧
    (rankOrdStepWithCount hM P st t).2 = ∑ j : Fin N, (rankOrdStepWithCount hM P st t).1 j := by
  refine ⟨rankOrdStep_preserves_inv hM S hS P hP t hinv.1, ?_⟩
  dsimp only [rankOrdStepWithCount, rankOrdStep]
  rw [hinv.2, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

/-- Exact rank-update accounting: the total number of rank increments performed by
`rankOrdinal` equals the sum of all final Pareto ranks `∑ j, paretoRank S j`. -/
theorem rankOrdinal_totalUpdates_eq_sum_ranks {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdTotalUpdates hM P = ∑ j : Fin N, paretoRank S j := by
  have hinv := fin_foldl_invariant
    (fun k (st : (Fin N → ℕ) × ℕ) =>
      PrefixMaxInv S (P ⟨0, hM⟩) k st.1 ∧ st.2 = ∑ j : Fin N, st.1 j)
    (rankOrdStepWithCount hM P) (fun _ => 0, 0)
    ⟨prefixMaxInv_zero S _, by simp⟩
    (fun t _ h => rankOrdStepWithCount_preserves_inv hM S hS P hP t _ h)
  rw [rankOrdTotalUpdates, hinv.2, prefixMaxInv_finish S (P ⟨0, hM⟩) hinv.1]

/-- Two-step recurrence for the symmetric triangle sum `∑ i < N, min i (N - 1 - i)`. -/
lemma rankOrdinal_worstCase_singleFront_step2 (N : ℕ) :
    ∑ i ∈ Finset.range (N + 2), min i (N + 1 - i) =
      N + ∑ i ∈ Finset.range N, min i (N - 1 - i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : min (N + 1) (N + 1 - (N + 1)) = 0 := by omega
  have h1 : min 0 (N + 1 - 0) = 0 := by omega
  rw [h0, h1, add_zero, add_zero]
  have h : ∑ i ∈ Finset.range N, min (i + 1) (N + 1 - (i + 1)) =
      ∑ i ∈ Finset.range N, (min i (N - 1 - i) + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    add_comm]

/-- Single-front bound: `∑ i ∈ Finset.range N, min i (N - 1 - i) ≤ N ^ 2 / 4`. -/
theorem rankOrdinal_worstCase_singleFront (N : ℕ) :
    ∑ i ∈ Finset.range N, min i (N - 1 - i) ≤ N ^ 2 / 4 := by
  match N with
  | 0 => simp
  | 1 => simp
  | N + 2 =>
    have h1 : N + 2 - 1 = N + 1 := rfl
    rw [h1, rankOrdinal_worstCase_singleFront_step2]
    have ih := rankOrdinal_worstCase_singleFront N
    have hsq : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
    omega

/-- Multi-objective single-front bound: for `M ≥ 2`, if the first two objective permutations
are `Equiv.refl _` and `Fin.revPerm`, then additional objectives cannot increase
`rankOrdTotalIters`, so `rankOrdTotalIters ≤ N ^ 2 / 4`. -/
theorem rankOrdinal_worstCase_singleFront_multiObj {N M : ℕ} (hM2 : 2 ≤ M)
    (P : Fin M → Equiv.Perm (Fin N))
    (h0 : P ⟨0, by omega⟩ = Equiv.refl _)
    (h1 : P ⟨1, by omega⟩ = Fin.revPerm) :
    rankOrdTotalIters (by omega : 0 < M) P ≤ N ^ 2 / 4 := by
  have hM : 0 < M := by omega
  have h1M : 1 < M := by omega
  have hsum : rankOrdTotalIters hM P ≤ ∑ i ∈ Finset.range N, min i (N - 1 - i) := by
    rw [rankOrdTotalIters, ← Fin.sum_univ_eq_sum_range (fun i => min i (N - 1 - i))]
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [rankOrdInnerIters]
    have ht0 : P ⟨0, hM⟩ t = t := by
      rw [h0]
      rfl
    rw [ht0]
    have hk0 : (ordRankMatrix P ⟨0, hM⟩ t).val ≤
        (ordRankMatrix P (argmaxOrdRank hM P t) t).val :=
      le_ordRank_argmaxOrdRank hM P t ⟨0, hM⟩
    have hk1 : (ordRankMatrix P ⟨1, h1M⟩ t).val ≤
        (ordRankMatrix P (argmaxOrdRank hM P t) t).val :=
      le_ordRank_argmaxOrdRank hM P t ⟨1, h1M⟩
    have hr0 : (ordRankMatrix P ⟨0, hM⟩ t).val = t.val := by
      simp [ordRankMatrix, h0]
    have hr1 : (ordRankMatrix P ⟨1, h1M⟩ t).val = N - 1 - t.val := by
      simp [ordRankMatrix, h1, Fin.val_rev]
      omega
    rw [hr0] at hk0
    rw [hr1] at hk1
    apply le_min <;> omega
  exact le_trans hsum (rankOrdinal_worstCase_singleFront N)

/-- Closed form for the triangular sum `∑ i ∈ Finset.range N, (N - 1 - i) = N * (N - 1) / 2`. -/
theorem rankOrdinal_worstCase_allDistinct (N : ℕ) :
    ∑ i ∈ Finset.range N, (N - 1 - i) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have h1 : (∑ i ∈ Finset.range N, (N + 1 - 1 - (i + 1))) =
        ∑ i ∈ Finset.range N, (N - 1 - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      omega
    rw [h1, ih]
    have h2 : (N + 1) * (N + 1 - 1) = N * (N - 1) + 2 * N := by
      cases N with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [h2, Nat.add_mul_div_left _ _ (by norm_num)]
    omega

/-- Upper bound on a single outer step's inner-loop iterations: at most `N - 1 - t.val`. -/
lemma rankOrdInnerIters_le_sub {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (t : Fin N) :
    rankOrdInnerIters hM P t ≤ N - 1 - t.val := by
  unfold rankOrdInnerIters
  have h := le_ordRank_argmaxOrdRank hM P (P ⟨0, hM⟩ t) ⟨0, hM⟩
  simp only [ordRankMatrix, Equiv.symm_apply_apply] at h
  exact Nat.sub_le_sub_left h (N - 1)

/-- General worst-case upper bound: for any permutation matrix `P`,
`rankOrdTotalIters hM P ≤ N * (N - 1) / 2`. -/
theorem rankOrdinal_totalIters_le {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) :
    rankOrdTotalIters hM P ≤ N * (N - 1) / 2 := by
  unfold rankOrdTotalIters
  calc ∑ t : Fin N, rankOrdInnerIters hM P t
      ≤ ∑ t : Fin N, (N - 1 - t.val) :=
        Finset.sum_le_sum fun t _ => rankOrdInnerIters_le_sub hM P t
    _ = ∑ i ∈ Finset.range N, (N - 1 - i) := by rw [Fin.sum_univ_eq_sum_range]
    _ = N * (N - 1) / 2 := rankOrdinal_worstCase_allDistinct N

/-- Tightness of the worst-case bound: when all objective permutations coincide (as in an
all-distinct-fronts chain), `rankOrdTotalIters hM P = N * (N - 1) / 2`. -/
theorem rankOrdinal_totalIters_eq_of_all_eq {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N))
    (hall : ∀ k : Fin M, P k = P ⟨0, hM⟩) :
    rankOrdTotalIters hM P = N * (N - 1) / 2 := by
  unfold rankOrdTotalIters
  have hterm : ∀ t : Fin N, rankOrdInnerIters hM P t = N - 1 - t.val := fun t => by
    simp only [rankOrdInnerIters, ordRankMatrix, hall (argmaxOrdRank hM P (P ⟨0, hM⟩ t)),
      Equiv.symm_apply_apply]
  calc ∑ t : Fin N, rankOrdInnerIters hM P t
      = ∑ t : Fin N, (N - 1 - t.val) := Finset.sum_congr rfl fun t _ => hterm t
    _ = ∑ i ∈ Finset.range N, (N - 1 - i) := by rw [Fin.sum_univ_eq_sum_range]
    _ = N * (N - 1) / 2 := rankOrdinal_worstCase_allDistinct N

end CslibFrontier.Algorithms.Sorting.NonDominated
