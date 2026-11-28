/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Generalized-Arity Sorting Networks

Defines comparator layers (partitions of `Fin n` into disjoint comparators), generalized-arity
comparator networks of depth `d` and arity `k`, evaluation on totally ordered arrays, the
sorting property, and the minimal arity `minArity d n` required to sort `n` elements in depth `d`.

## Main definitions

* `ComparatorLayer`: a partition of `Fin n` into disjoint comparators.
* `ComparatorNetwork`: a depth-`d` sequence of comparator layers on `n` wires.
* `applyLayer`, `ComparatorNetwork.evalArray`, `ComparatorNetwork.eval`: network evaluation.
* `ComparatorNetwork.IsSorting`: sorting predicate on all totally ordered inputs.
* `minArity`: minimal arity of a depth-`d` sorting network on `n` wires.
* `ComparatorNetwork.restrictLast`, `ComparatorNetwork.replaceFirstLayer`: wire restriction and
  first-layer coarsening.

## Main results

* `ComparatorNetwork.isSorting_iff_bool`, `ComparatorNetwork.isSorting_iff_zero_one`: the
  Zero-One Principle for generalized-arity sorting networks.
* `ComparatorNetwork.exists_restrict_of_le`: monotonicity of minimal sorting arity in `n`.
* `ComparatorNetwork.replaceFirstLayer_isSorting`: coarsening the first layer preserves sorting.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-- A layer of comparators on `n` wires is a partition of `Fin n` into nonempty subsets
(comparators). -/
abbrev ComparatorLayer (n : ℕ) : Type :=
  Finpartition (Finset.univ : Finset (Fin n))

/-- The arity of a comparator layer is the maximum cardinality of its comparators. -/
def layerArity {n : ℕ} (P : ComparatorLayer n) : ℕ :=
  P.parts.sup Finset.card

/-- A depth-`d` comparator network on `n` wires consists of `d` layers of comparators. -/
@[ext]
structure ComparatorNetwork (n d : ℕ) : Type where
 /-- The `d` comparator layers, indexed `0,..., d - 1`. -/
  layers : Fin d → ComparatorLayer n

/-- The arity of a comparator network is the maximum comparator size across all layers. -/
def ComparatorNetwork.arity {n d : ℕ} (N : ComparatorNetwork n d) : ℕ :=
  Finset.univ.sup fun a : Fin d ↦ layerArity (N.layers a)

/-- Build a comparator layer from an arbitrary labeling `f: Fin n → ι` by grouping wires with
equal labels. -/
def layerOfFun {n : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin n → ι) : ComparatorLayer n :=
  Finpartition.ofSetoid (Setoid.ker f)

theorem mem_part_layerOfFun_iff {n : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin n → ι) (i j : Fin n) :
    j ∈ (layerOfFun f).part i ↔ f j = f i := by
  have h := Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f) (a := i) (b := j)
  change j ∈ (layerOfFun f).part i ↔ f i = f j at h
  exact h.trans eq_comm

theorem part_layerOfFun_eq_filter {n : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin n → ι) (i : Fin n) :
    (layerOfFun f).part i = Finset.univ.filter (fun j : Fin n ↦ f j = f i) := by
  ext j
  simp [mem_part_layerOfFun_iff]

theorem card_le_layerArity {n : ℕ} {P : ComparatorLayer n} {I : Finset (Fin n)}
    (hI : I ∈ P.parts) : I.card ≤ layerArity P :=
  Finset.le_sup (f := Finset.card) hI

theorem layerArity_le_iff {n : ℕ} {P : ComparatorLayer n} {k : ℕ} :
    layerArity P ≤ k ↔ ∀ I ∈ P.parts, I.card ≤ k :=
  Finset.sup_le_iff

theorem layerArity_le_n {n : ℕ} (P : ComparatorLayer n) : layerArity P ≤ n := by
  rw [layerArity_le_iff]
  intro I _
  calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
    _ = n := Fintype.card_fin n

theorem ComparatorNetwork.layerArity_le_arity {n d : ℕ} (N : ComparatorNetwork n d) (a : Fin d) :
    layerArity (N.layers a) ≤ N.arity :=
  Finset.le_sup (f := fun a : Fin d ↦ layerArity (N.layers a)) (Finset.mem_univ a)

theorem ComparatorNetwork.card_le_arity {n d : ℕ} {N : ComparatorNetwork n d} {a : Fin d}
    {I : Finset (Fin n)} (hI : I ∈ (N.layers a).parts) : I.card ≤ N.arity :=
  (card_le_layerArity hI).trans (N.layerArity_le_arity a)

theorem ComparatorNetwork.arity_le_iff {n d k : ℕ} {N : ComparatorNetwork n d} :
    N.arity ≤ k ↔ ∀ a : Fin d, ∀ I ∈ (N.layers a).parts, I.card ≤ k := by
  simp only [ComparatorNetwork.arity, Finset.sup_le_iff, Finset.mem_univ, forall_const,
    layerArity_le_iff]

theorem ComparatorNetwork.arity_le_n {n d : ℕ} (N : ComparatorNetwork n d) : N.arity ≤ n := by
  rw [N.arity_le_iff]
  intro a I hI
  exact (card_le_layerArity hI).trans (layerArity_le_n (N.layers a))

theorem ComparatorNetwork.arity_pos_of_pos {n d : ℕ} (N : ComparatorNetwork n d)
    (hn : 0 < n) (hd : 0 < d) : 0 < N.arity := by
  let a : Fin d := ⟨0, hd⟩
  let i : Fin n := ⟨0, hn⟩
  have hmem : (N.layers a).part i ∈ (N.layers a).parts :=
    (N.layers a).part_mem.mpr (Finset.mem_univ i)
  have hne : ((N.layers a).part i).Nonempty := (N.layers a).nonempty_of_mem_parts hmem
  exact hne.card_pos.trans_le (N.card_le_arity hmem)

/-- Applying a comparator layer `P` to an array `v: Fin n → α` sorts the entries within each
comparator `I ∈ P.parts` into non-decreasing order and writes them back to the cells of `I`. -/
noncomputable def applyLayer {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) (v : Fin n → α) (i : Fin n) : α :=
  let I := P.part i
  let e := I.orderIsoOfFin rfl
  let w : Fin I.card → α := fun j ↦ v (e j)
  w (Tuple.sort w (e.symm ⟨i, P.mem_part_self.mpr (Finset.mem_univ i)⟩))

theorem applyLayer_eq_sort_on_part {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) (v : Fin n → α) {I : Finset (Fin n)} (hI : I ∈ P.parts)
    {i : Fin n} (hi : i ∈ I) :
    applyLayer P v i =
      (fun j : Fin I.card ↦ v (I.orderIsoOfFin rfl j))
        (Tuple.sort (fun j : Fin I.card ↦ v (I.orderIsoOfFin rfl j))
          ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)) := by
  have hpart : P.part i = I := P.part_eq_of_mem hI hi
  unfold applyLayer
  dsimp only
  cases hpart
  rfl

theorem applyLayer_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (P : ComparatorLayer n) {g : α → β} (hg : Monotone g) (v : Fin n → α) :
    g ∘ applyLayer P v = applyLayer P (g ∘ v) := by
  funext i
  dsimp only [Function.comp_apply, applyLayer]
  set I := P.part i
  set e := I.orderIsoOfFin rfl
  set w : Fin I.card → α := fun j ↦ v (e j)
  have hmono : Monotone ((g ∘ w) ∘ Tuple.sort w) := hg.comp (Tuple.monotone_sort w)
  have heq : (g ∘ w) ∘ Tuple.sort w = (g ∘ w) ∘ Tuple.sort (g ∘ w) :=
    (Tuple.comp_sort_eq_comp_iff_monotone (f := g ∘ w) (σ := Tuple.sort w)).mpr hmono
  exact congrFun heq (e.symm ⟨i, P.mem_part_self.mpr (Finset.mem_univ i)⟩)

theorem applyLayer_monotoneOn_part {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) (v : Fin n → α) {I : Finset (Fin n)} (hI : I ∈ P.parts)
    {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≤ j) :
    applyLayer P v i ≤ applyLayer P v j := by
  rw [applyLayer_eq_sort_on_part P v hI hi, applyLayer_eq_sort_on_part P v hI hj]
  set e := I.orderIsoOfFin rfl
  set w : Fin I.card → α := fun k ↦ v (e k)
  have hle : e.symm ⟨i, hi⟩ ≤ e.symm ⟨j, hj⟩ := e.symm.monotone hij
  exact Tuple.monotone_sort w hle

theorem applyLayer_eq_self_of_monotoneOn {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) {v : Fin n → α}
    (hv : ∀ I ∈ P.parts, ∀ i ∈ I, ∀ j ∈ I, i ≤ j → v i ≤ v j) :
    applyLayer P v = v := by
  funext i
  have hI : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
  have hi : i ∈ P.part i := P.mem_part_self.mpr (Finset.mem_univ i)
  rw [applyLayer_eq_sort_on_part P v hI hi]
  set I := P.part i
  set e := I.orderIsoOfFin rfl
  set w : Fin I.card → α := fun k ↦ v (e k)
  have hw : Monotone w := fun a b hab ↦
    hv I hI (e a).1 (e a).2 (e b).1 (e b).2 (e.monotone hab)
  have hsort : Tuple.sort w = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr hw
  change w (Tuple.sort w (e.symm ⟨i, hi⟩)) = v i
  rw [hsort]
  exact congrArg v (congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩))

theorem applyLayer_eq_self_of_monotone {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) {v : Fin n → α} (hv : Monotone v) :
    applyLayer P v = v :=
  applyLayer_eq_self_of_monotoneOn P fun _ _ _ _ _ _ hij ↦ hv hij

theorem applyLayer_congr_on_part {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) {v w : Fin n → α} {i : Fin n}
    (h : ∀ j ∈ P.part i, v j = w j) :
    applyLayer P v i = applyLayer P w i := by
  have hI : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
  have hi : i ∈ P.part i := P.mem_part_self.mpr (Finset.mem_univ i)
  rw [applyLayer_eq_sort_on_part P v hI hi, applyLayer_eq_sort_on_part P w hI hi]
  have hfun :
      (fun k : Fin (P.part i).card ↦ v ((P.part i).orderIsoOfFin rfl k)) =
      (fun k : Fin (P.part i).card ↦ w ((P.part i).orderIsoOfFin rfl k)) := by
    funext k
    exact h _ ((P.part i).orderIsoOfFin rfl k).2
  rw [hfun]

/-- For a monotone binary tuple `s: Fin m → Bool`, entry `j` is `false` iff `j.val` is strictly
less than the number of `false` entries in `s`. -/
theorem monotone_bool_eq_false_iff {m : ℕ} {s : Fin m → Bool} (hs : Monotone s) (j : Fin m) :
    s j = false ↔ j.val < (Finset.univ.filter fun k : Fin m ↦ s k = false).card := by
  set F := Finset.univ.filter fun k : Fin m ↦ s k = false
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ F := by
      intro k hk
      rw [Finset.mem_Iic] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      have hle : s k ≤ false := (hs hk).trans_eq hj
      cases hsk : s k
      · rfl
      · rw [hsk] at hle; exact absurd hle (by decide)
    have hcard : (Finset.Iic j).card ≤ F.card := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hne
    have hj : s j = true := by cases h : s j <;> simp_all
    have hsub : F ⊆ Finset.Iio j := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Iio]
      by_contra hge
      have hle : j ≤ k := not_lt.mp hge
      have hbad : true ≤ false := hj ▸ hk.2 ▸ hs hle
      exact absurd hbad (by decide)
    have hcard : F.card ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

theorem applyLayer_bool_eq_false_iff {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    {I : Finset (Fin n)} (hI : I ∈ P.parts) (j : Fin I.card) :
    applyLayer P v (I.orderIsoOfFin rfl j) = false ↔
      j.val < (I.filter fun x ↦ v x = false).card := by
  set e := I.orderIsoOfFin rfl
  set w : Fin I.card → Bool := fun k ↦ v (e k)
  have hact : applyLayer P v (e j) = (w ∘ Tuple.sort w) j := by
    rw [applyLayer_eq_sort_on_part P v hI (e j).2]
    change w (Tuple.sort w (e.symm ⟨(e j).1, (e j).2⟩)) = w (Tuple.sort w j)
    rw [Subtype.coe_eta, e.symm_apply_apply]
  rw [hact, monotone_bool_eq_false_iff (Tuple.monotone_sort w) j]
  suffices hcard :
      (Finset.univ.filter fun k : Fin I.card ↦ (w ∘ Tuple.sort w) k = false).card =
        (I.filter fun x ↦ v x = false).card by
    rw [hcard]
  have h1 :
      (Finset.univ.filter fun k : Fin I.card ↦ (w ∘ Tuple.sort w) k = false).card =
        (Finset.univ.filter fun k : Fin I.card ↦ w k = false).card := by
    refine Finset.card_bij (fun k _ ↦ Tuple.sort w k) ?_ ?_ ?_
    · intro k hk
      simpa [Function.comp_apply] using hk
    · intro k₁ _ k₂ _ h
      exact (Tuple.sort w).injective h
    · intro k hk
      refine ⟨(Tuple.sort w).symm k, ?_, by simp⟩
      simpa [Function.comp_apply] using hk
  rw [h1]
  refine Finset.card_bij (fun k _ ↦ (e k).1) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨(e k).2, hk.2⟩
  · intro k₁ _ k₂ _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨e.symm ⟨x, hx.1⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change v (e (e.symm ⟨x, hx.1⟩)).1 = false
    rw [e.apply_symm_apply]
    exact hx.2

theorem applyLayer_bool_eq_true_iff {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    {I : Finset (Fin n)} (hI : I ∈ P.parts) (j : Fin I.card) :
    applyLayer P v (I.orderIsoOfFin rfl j) = true ↔
      (I.filter fun x ↦ v x = false).card ≤ j.val := by
  have h := applyLayer_bool_eq_false_iff P v hI j
  cases hval : applyLayer P v (I.orderIsoOfFin rfl j) <;> simp_all

private theorem orderIsoOfFin_symm_val_eq_card_lt {n : ℕ} (I : Finset (Fin n))
    {i : Fin n} (hi : i ∈ I) :
    ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩).val = (I.filter fun x ↦ x < i).card := by
  set e := I.orderIsoOfFin rfl
  set k := e.symm ⟨i, hi⟩
  have hek : (e k).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  rw [← Fin.card_Iio k]
  refine Finset.card_bij (fun a _ ↦ (e a).1) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Iio] at ha
    rw [Finset.mem_filter]
    exact ⟨(e a).2, hek ▸ e.strictMono ha⟩
  · intro a _ b _ h
    exact e.injective (Subtype.ext h)
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨e.symm ⟨y, hy.1⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.1⟩)⟩
    rw [Finset.mem_Iio]
    have hlt_sub : (⟨y, hy.1⟩ : I) < e k := Subtype.mk_lt_mk.mpr (hek.symm ▸ hy.2)
    have hlt_e : e (e.symm ⟨y, hy.1⟩) < e k := by rwa [e.apply_symm_apply]
    exact e.strictMono.lt_iff_lt.mp hlt_e

/-- Rank characterization of `applyLayer` on binary inputs: wire `i` outputs `false` iff the
number of wires strictly less than `i` in its comparator is strictly less than the number of
`false` inputs to that comparator. -/
theorem applyLayer_bool_eq_false_iff_rank {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    (i : Fin n) :
    applyLayer P v i = false ↔
      ((P.part i).filter fun x ↦ x < i).card < ((P.part i).filter fun x ↦ v x = false).card := by
  have hI : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
  have hi : i ∈ P.part i := P.mem_part_self.mpr (Finset.mem_univ i)
  set I := P.part i
  set e := I.orderIsoOfFin rfl
  set k := e.symm ⟨i, hi⟩
  have hek : (e k).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  rw [← hek, applyLayer_bool_eq_false_iff P v hI k, hek]
  rw [orderIsoOfFin_symm_val_eq_card_lt I hi]

theorem applyLayer_bool_eq_true_iff_rank {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    (i : Fin n) :
    applyLayer P v i = true ↔
      ((P.part i).filter fun x ↦ v x = false).card ≤ ((P.part i).filter fun x ↦ x < i).card := by
  have h := applyLayer_bool_eq_false_iff_rank P v i
  cases hval : applyLayer P v i <;> simp_all

theorem applyLayer_bool_monotone {n : ℕ} (P : ComparatorLayer n) :
    Monotone (applyLayer P : (Fin n → Bool) → Fin n → Bool) := by
  intro v w hvw i
  have hsub : ((P.part i).filter fun x ↦ w x = false) ⊆
      ((P.part i).filter fun x ↦ v x = false) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hle : v x ≤ false := (hvw x).trans_eq hx.2
    cases hvx : v x
    · rfl
    · rw [hvx] at hle; exact absurd hle (by decide)
  have hcard := Finset.card_le_card hsub
  cases hv : applyLayer P v i
  · simp
  · rw [applyLayer_bool_eq_true_iff_rank] at hv
    have hw : applyLayer P w i = true :=
      (applyLayer_bool_eq_true_iff_rank P w i).mpr (hcard.trans hv)
    rw [hw]

theorem applyLayer_bool_card_false_part {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    {I : Finset (Fin n)} (hI : I ∈ P.parts) :
    (I.filter fun x ↦ applyLayer P v x = false).card =
      (I.filter fun x ↦ v x = false).card := by
  set z := (I.filter fun x ↦ v x = false).card
  have hz : z ≤ I.card := Finset.card_filter_le I _
  set e := I.orderIsoOfFin rfl
  have h1 : (I.filter fun x ↦ applyLayer P v x = false).card =
      (Finset.univ.filter fun j : Fin I.card ↦ j.val < z).card := by
    refine Finset.card_bij (fun x hx ↦ e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (e (e.symm ⟨x, hx.1⟩)).1 = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
      rw [← applyLayer_bool_eq_false_iff P v hI, heq]
      exact hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      have h' := congrArg (fun k ↦ (e k).1) h
      have h1' : (e (e.symm ⟨x₁, (Finset.mem_filter.mp hx₁).1⟩)).1 = x₁ :=
        congrArg Subtype.val (e.apply_symm_apply _)
      have h2' : (e (e.symm ⟨x₂, (Finset.mem_filter.mp hx₂).1⟩)).1 = x₂ :=
        congrArg Subtype.val (e.apply_symm_apply _)
      rw [h1', h2'] at h'
      exact h'
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨(e j).1, ?_, by rw [Subtype.coe_eta, e.symm_apply_apply]⟩
      rw [Finset.mem_filter]
      exact ⟨(e j).2, (applyLayer_bool_eq_false_iff P v hI j).mpr hj.2⟩
  rw [h1]
  have h2 : (Finset.univ.filter fun j : Fin I.card ↦ j.val < z).card = (Finset.range z).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, hk.trans_le hz⟩, by simp [hk], rfl⟩
  rw [h2, Finset.card_range]

theorem applyLayer_bool_card_true_part {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    {I : Finset (Fin n)} (hI : I ∈ P.parts) :
    (I.filter fun x ↦ applyLayer P v x = true).card =
      (I.filter fun x ↦ v x = true).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := I) (p := fun x ↦ applyLayer P v x = false)
  have h2 := Finset.card_filter_add_card_filter_not (s := I) (p := fun x ↦ v x = false)
  have hf1 : (I.filter fun x ↦ ¬applyLayer P v x = false) =
      (I.filter fun x ↦ applyLayer P v x = true) :=
    Finset.filter_congr fun x _ ↦ by cases applyLayer P v x <;> simp
  have hf2 : (I.filter fun x ↦ ¬v x = false) = (I.filter fun x ↦ v x = true) :=
    Finset.filter_congr fun x _ ↦ by cases v x <;> simp
  rw [hf1] at h1
  rw [hf2] at h2
  have hf := applyLayer_bool_card_false_part P v hI
  omega

theorem applyLayer_bool_card_false {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool) :
    (Finset.univ.filter fun x ↦ applyLayer P v x = false).card =
      (Finset.univ.filter fun x ↦ v x = false).card := by
  have hdecomp : ∀ f : Fin n → Bool,
      (Finset.univ.filter fun x ↦ f x = false).card =
        ∑ I ∈ P.parts, (I.filter fun x ↦ f x = false).card := by
    intro f
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        exact ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x),
          P.mem_part_self.mpr (Finset.mem_univ x), hx⟩
      · rintro ⟨_, _, _, hx⟩
        exact hx
    · intro I hI J hJ hne
      exact Finset.disjoint_filter_filter (P.disjoint hI hJ hne)
  rw [hdecomp, hdecomp]
  exact Finset.sum_congr rfl fun I hI ↦ applyLayer_bool_card_false_part P v hI

/-- Flipping a single `false` input wire `j` to `true` flips uniquely the largest-index
`false`-output wire `b` of comparator `P.part j` from `false` to `true`. -/
theorem applyLayer_bool_update_true {n : ℕ} (P : ComparatorLayer n) (v : Fin n → Bool)
    {j : Fin n} (hj : v j = false) :
    ∃ b ∈ P.part j,
      applyLayer P v b = false ∧
      (∀ x ∈ P.part j, applyLayer P v x = false → x ≤ b) ∧
      applyLayer P (Function.update v j true) = Function.update (applyLayer P v) b true := by
  set I := P.part j
  have hI : I ∈ P.parts := P.part_mem.mpr (Finset.mem_univ j)
  have hjI : j ∈ I := P.mem_part_self.mpr (Finset.mem_univ j)
  set z := (I.filter fun x ↦ v x = false).card
  have hz_pos : 0 < z := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI, hj⟩⟩
  have hz_le : z ≤ I.card := Finset.card_filter_le I _
  set e := I.orderIsoOfFin rfl
  let idx : Fin I.card := ⟨z - 1, by omega⟩
  refine ⟨(e idx).1, (e idx).2, ?_, ?_, ?_⟩
  · exact (applyLayer_bool_eq_false_iff P v hI idx).mpr (by dsimp [idx]; omega)
  · intro x hx hvx
    set k := e.symm ⟨x, hx⟩
    have hkx : (e k).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rw [← hkx] at hvx ⊢
    have hklt : k.val < z := (applyLayer_bool_eq_false_iff P v hI k).mp hvx
    have hkle : k ≤ idx := Fin.le_def.mpr (by change k.val ≤ z - 1; omega)
    exact e.monotone hkle
  · have hfilter : (I.filter fun x ↦ Function.update v j true x = false) =
        (I.filter fun x ↦ v x = false).erase j := by
      ext x
      by_cases hxj : x = j
      · subst hxj; simp
      · simp [hxj]
    have hcard_upd :
        (I.filter fun x ↦ Function.update v j true x = false).card = z - 1 := by
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hjI, hj⟩)]
    funext x
    by_cases hxI : x ∈ I
    · set k := e.symm ⟨x, hxI⟩
      have hkx : (e k).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxI⟩)
      by_cases hxe : x = (e idx).1
      · subst hxe
        simp only [Function.update_self]
        rw [applyLayer_bool_eq_true_iff P (Function.update v j true) hI idx, hcard_upd]
      · rw [Function.update_of_ne hxe]
        have hkne : k ≠ idx := by
          intro h
          apply hxe
          rw [← hkx, h]
        have hkval : k.val ≠ z - 1 := fun h ↦ hkne (Fin.ext h)
        rw [← hkx]
        cases h1 : applyLayer P v (e k)
        · have hlt : k.val < z := (applyLayer_bool_eq_false_iff P v hI k).mp h1
          exact (applyLayer_bool_eq_false_iff P (Function.update v j true) hI k).mpr
            (by rw [hcard_upd]; omega)
        · have hge : z ≤ k.val := (applyLayer_bool_eq_true_iff P v hI k).mp h1
          exact (applyLayer_bool_eq_true_iff P (Function.update v j true) hI k).mpr
            (by rw [hcard_upd]; omega)
    · have hne : x ≠ (e idx).1 := fun h ↦ hxI (h ▸ (e idx).2)
      rw [Function.update_of_ne hne]
      apply applyLayer_congr_on_part
      intro y hy
      have hyj : y ≠ j := by
        intro h
        subst h
        have heq : P.part x = I :=
          P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ x)) hI hy hjI
        exact hxI (heq ▸ P.mem_part_self.mpr (Finset.mem_univ x))
      exact Function.update_of_ne hyj true v

/-- Inductively evaluate the `d + 1` arrays of a depth-`d` comparator network on an input array
`v: Fin n → α`. Array `0` is `v`, and array `a + 1` applies layer `a` to array `a`. -/
noncomputable def ComparatorNetwork.evalArray {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) (v : Fin n → α) : Fin (d + 1) → Fin n → α :=
  Fin.induction v (fun a prev ↦ applyLayer (N.layers a) prev)

/-- Output array (array `d`) of a comparator network on input `v`. -/
noncomputable def ComparatorNetwork.eval {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) (v : Fin n → α) : Fin n → α :=
  N.evalArray v (Fin.last d)

@[simp]
theorem ComparatorNetwork.evalArray_zero {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) (v : Fin n → α) :
    N.evalArray v 0 = v := by
  simp [ComparatorNetwork.evalArray]

@[simp]
theorem ComparatorNetwork.evalArray_succ {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) (v : Fin n → α) (a : Fin d) :
    N.evalArray v a.succ = applyLayer (N.layers a) (N.evalArray v a.castSucc) := by
  simp [ComparatorNetwork.evalArray]

theorem ComparatorNetwork.eval_eq_evalArray_last {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) (v : Fin n → α) :
    N.eval v = N.evalArray v (Fin.last d) := by
  rfl

theorem ComparatorNetwork.evalArray_comp_monotone {n d : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β]
    (N : ComparatorNetwork n d) {g : α → β} (hg : Monotone g) (v : Fin n → α)
    (a : Fin (d + 1)) :
    g ∘ N.evalArray v a = N.evalArray (g ∘ v) a := by
  refine Fin.induction ?_ ?_ a
  · simp
  · intro i ih
    rw [evalArray_succ, evalArray_succ, applyLayer_comp_monotone _ hg, ih]

theorem ComparatorNetwork.eval_comp_monotone {n d : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β]
    (N : ComparatorNetwork n d) {g : α → β} (hg : Monotone g) (v : Fin n → α) :
    g ∘ N.eval v = N.eval (g ∘ v) :=
  N.evalArray_comp_monotone hg v (Fin.last d)

theorem ComparatorNetwork.evalArray_bool_monotone {n d : ℕ}
    (N : ComparatorNetwork n d) (a : Fin (d + 1)) :
    Monotone (fun x : Fin n → Bool ↦ N.evalArray x a) := by
  refine Fin.induction ?_ ?_ a
  · intro x y hxy; simpa using hxy
  · intro i ih x y hxy
    dsimp only
    rw [evalArray_succ, evalArray_succ]
    exact applyLayer_bool_monotone (N.layers i) (ih hxy)

theorem ComparatorNetwork.evalArray_bool_card_false {n d : ℕ}
    (N : ComparatorNetwork n d) (x : Fin n → Bool) (a : Fin (d + 1)) :
    (Finset.univ.filter fun b ↦ N.evalArray x a b = false).card =
      (Finset.univ.filter fun b ↦ x b = false).card := by
  refine Fin.induction ?_ ?_ a
  · simp
  · intro i ih
    rw [evalArray_succ, applyLayer_bool_card_false, ih]

/-- A network is *sorting* if it sorts every integer sequence `Fin n → ℤ` in non-decreasing
order. -/
def ComparatorNetwork.IsSorting {n d : ℕ} (N : ComparatorNetwork n d) : Prop :=
  ∀ v : Fin n → ℤ, Monotone (N.eval v)

theorem ComparatorNetwork.isSorting_iff {n d : ℕ} (N : ComparatorNetwork n d) :
    N.IsSorting ↔ ∀ v : Fin n → ℤ, Monotone (N.eval v) := by
  rfl

/-- **Zero-one principle** (arbitrary linear order): if a comparator network sorts every binary
input `Fin n → Bool`, then it sorts every input over any linearly ordered type `α`. -/
theorem ComparatorNetwork.monotone_eval_of_bool {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) (h : ∀ x : Fin n → Bool, Monotone (N.eval x))
    (v : Fin n → α) : Monotone (N.eval v) := by
  intro i j hij
  by_contra hnot
  have hlt : N.eval v j < N.eval v i := not_le.mp hnot
  let thr : α → Bool := fun y ↦ decide (N.eval v i ≤ y)
  have hthr : Monotone thr := by
    intro a b hab
    dsimp only [thr]
    by_cases ha : N.eval v i ≤ a
    · simp [ha, ha.trans hab]
    · simp [ha]
  have hmono : Monotone (N.eval (thr ∘ v)) := h (thr ∘ v)
  have hcomm := N.eval_comp_monotone hthr v
  have hstep : thr (N.eval v i) ≤ thr (N.eval v j) := by
    have := hmono hij
    rw [← hcomm] at this
    exact this
  have hi1 : thr (N.eval v i) = true := by simp [thr]
  have hj0 : thr (N.eval v j) = false := by simp [thr, not_le.mpr hlt]
  rw [hi1, hj0] at hstep
  exact absurd hstep (by decide)

/-- **Zero-one principle**: a network sorts all integer
sequences iff it sorts all binary sequences `Fin n → Bool`. -/
theorem ComparatorNetwork.isSorting_iff_bool {n d : ℕ} (N : ComparatorNetwork n d) :
    N.IsSorting ↔ ∀ x : Fin n → Bool, Monotone (N.eval x) := by
  constructor
  · intro h x
    let emb : Bool → ℤ := fun b ↦ if b then 1 else 0
    have hemb : StrictMono emb := by
      intro a b hab
      cases a <;> cases b
      · exact absurd hab (by decide)
      · simp [emb]
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    have hmono : Monotone (N.eval (emb ∘ x)) := h (emb ∘ x)
    rw [← N.eval_comp_monotone hemb.monotone x] at hmono
    intro i j hij
    exact hemb.le_iff_le.mp (hmono hij)
  · intro h v
    exact N.monotone_eval_of_bool h v

/-- **Zero-one principle**: a network sorts all
integer sequences iff it sorts all `{0, 1}`-valued integer sequences. -/
theorem ComparatorNetwork.isSorting_iff_zero_one {n d : ℕ} (N : ComparatorNetwork n d) :
    N.IsSorting ↔ ∀ v : Fin n → ℤ, (∀ i, v i = 0 ∨ v i = 1) → Monotone (N.eval v) := by
  constructor
  · intro h v _
    exact h v
  · intro h
    rw [N.isSorting_iff_bool]
    intro x
    let emb : Bool → ℤ := fun b ↦ if b then 1 else 0
    have hemb : StrictMono emb := by
      intro a b hab
      cases a <;> cases b
      · exact absurd hab (by decide)
      · simp [emb]
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    have h01 : ∀ i, (emb ∘ x) i = 0 ∨ (emb ∘ x) i = 1 := by
      intro i
      cases x i <;> simp [emb]
    have hmono := h (emb ∘ x) h01
    rw [← N.eval_comp_monotone hemb.monotone x] at hmono
    intro i j hij
    exact hemb.le_iff_le.mp (hmono hij)

/-- The trivial depth-`d` sorting network on `n` wires whose every layer is the single full
comparator `⊤` (arity `n`). -/
def trivialSortingNetwork (n d : ℕ) : ComparatorNetwork n d where
  layers := fun _ ↦ ⊤

theorem trivialSortingNetwork_isSorting {n d : ℕ} (hd : 0 < d) :
    (trivialSortingNetwork n d).IsSorting := by
  rw [ComparatorNetwork.isSorting_iff_bool]
  intro x
  cases d with
  | zero => exact absurd hd (by omega)
  | succ d' =>
    have hstep :
        ∀ a : Fin (d' + 1), Monotone ((trivialSortingNetwork n (d' + 1)).evalArray x a.succ) := by
      intro a
      refine Fin.induction ?_ ?_ a
      · intro i j hij
        rw [ComparatorNetwork.evalArray_succ]
        have hpart : (⊤ : ComparatorLayer n).part i = Finset.univ := by
          have hmem := (⊤ : ComparatorLayer n).part_mem.mpr (Finset.mem_univ i)
          exact Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hmem)
        have htop : (Finset.univ : Finset (Fin n)) ∈ (⊤ : ComparatorLayer n).parts := by
          convert (⊤ : ComparatorLayer n).part_mem.mpr (Finset.mem_univ i)
          exact hpart.symm
        exact applyLayer_monotoneOn_part ⊤ _ htop (Finset.mem_univ i) (Finset.mem_univ j) hij
      · intro k ih
        rw [ComparatorNetwork.evalArray_succ, ← Fin.succ_castSucc,
          applyLayer_eq_self_of_monotone _ ih]
        exact ih
    exact hstep (Fin.last d')

theorem exists_sorting_network {n d : ℕ} (hd : 0 < d) :
    ∃ k, ∃ N : ComparatorNetwork n d, N.IsSorting ∧ N.arity ≤ k :=
  ⟨n, trivialSortingNetwork n d, trivialSortingNetwork_isSorting hd,
    (trivialSortingNetwork n d).arity_le_n⟩

/-- The minimal arity `k` for which a depth-`d` sorting network on `n` inputs exists (defined for
positive depth `d ≥ 1`, and returning `0` when `d = 0`). -/
noncomputable def minArity (d n : ℕ) : ℕ := by
  classical
  exact if hd : 0 < d then Nat.find (exists_sorting_network (n := n) hd) else 0

theorem minArity_spec {d n : ℕ} (hd : 0 < d) :
    ∃ N : ComparatorNetwork n d, N.IsSorting ∧ N.arity ≤ minArity d n := by
  classical
  simp only [minArity, hd, ↓reduceDIte]
  exact Nat.find_spec (exists_sorting_network (n := n) hd)

theorem minArity_le_of_isSorting {d n : ℕ} (hd : 0 < d) {N : ComparatorNetwork n d}
    (hN : N.IsSorting) : minArity d n ≤ N.arity := by
  classical
  simp only [minArity, hd, ↓reduceDIte]
  exact Nat.find_min' (exists_sorting_network (n := n) hd) ⟨N, hN, le_rfl⟩

theorem minArity_eq_iff {d n k : ℕ} (hd : 0 < d) :
    minArity d n = k ↔
      (∃ N : ComparatorNetwork n d, N.IsSorting ∧ N.arity ≤ k) ∧
      (∀ N : ComparatorNetwork n d, N.IsSorting → k ≤ N.arity) := by
  constructor
  · rintro rfl
    exact ⟨minArity_spec hd, fun N hN ↦ minArity_le_of_isSorting hd hN⟩
  · rintro ⟨⟨N, hN, hNk⟩, hlb⟩
    have h1 : minArity d n ≤ k := (minArity_le_of_isSorting hd hN).trans hNk
    obtain ⟨M, hM, hMk⟩ := minArity_spec hd
    have h2 : k ≤ minArity d n := (hlb M hM).trans hMk
    omega

/-! ### Restricting wires and coarsening the first layer -/

/-- Restrict a comparator layer on `n + 1` wires to `n` wires by removing wire `Fin.last n`. -/
noncomputable def restrictLayerLast {n : ℕ} (P : ComparatorLayer (n + 1)) : ComparatorLayer n := by
  classical
  exact layerOfFun fun i : Fin n ↦ P.part i.castSucc

theorem part_restrictLayerLast {n : ℕ} (P : ComparatorLayer (n + 1)) (i : Fin n) :
    (restrictLayerLast P).part i =
      Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ P.part i.castSucc) := by
  classical
  ext j
  simp only [restrictLayerLast, mem_part_layerOfFun_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact (P.mem_part_iff_part_eq_part (Finset.mem_univ j.castSucc)
    (Finset.mem_univ i.castSucc)).symm

theorem layerArity_restrictLayerLast_le {n : ℕ} (P : ComparatorLayer (n + 1)) :
    layerArity (restrictLayerLast P) ≤ layerArity P := by
  rw [layerArity_le_iff]
  intro I hI
  obtain ⟨i, hi⟩ := (restrictLayerLast P).nonempty_of_mem_parts hI
  have hpart : I = (restrictLayerLast P).part i :=
    ((restrictLayerLast P).part_eq_of_mem hI hi).symm
  rw [hpart, part_restrictLayerLast]
  have hcard :
      (Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ P.part i.castSucc).card ≤
        (P.part i.castSucc).card := by
    refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro a _ b _ h
      exact Fin.castSucc_injective n h
  exact hcard.trans (card_le_layerArity (P.part_mem.mpr (Finset.mem_univ i.castSucc)))

/-- Restrict a depth-`d` network on `n + 1` wires to `n` wires by fixing the last wire to `1`
and dropping it from its comparators. -/
noncomputable def ComparatorNetwork.restrictLast {n d : ℕ}
    (N : ComparatorNetwork (n + 1) d) : ComparatorNetwork n d where
  layers := fun a ↦ restrictLayerLast (N.layers a)

theorem ComparatorNetwork.arity_restrictLast_le {n d : ℕ} (N : ComparatorNetwork (n + 1) d) :
    N.restrictLast.arity ≤ N.arity := by
  rw [N.restrictLast.arity_le_iff]
  intro a I hI
  exact (card_le_layerArity hI).trans
    ((layerArity_restrictLayerLast_le (N.layers a)).trans (N.layerArity_le_arity a))

private theorem applyLayer_snoc_true {n : ℕ} (P : ComparatorLayer (n + 1)) (v : Fin n → Bool) :
    applyLayer P (Fin.snoc v true : Fin (n + 1) → Bool) =
      Fin.snoc (applyLayer (restrictLayerLast P) v) true := by
  let v' : Fin (n + 1) → Bool := Fin.snoc v true
  funext x
  refine Fin.lastCases ?_ ?_ x
  · simp only [Fin.snoc_last]
    set I := P.part (Fin.last n)
    have hlast_mem : Fin.last n ∈ I := P.mem_part_self.mpr (Finset.mem_univ _)
    rw [applyLayer_bool_eq_true_iff_rank]
    have hsub : (I.filter fun y ↦ v' y = false) ⊆ I.filter fun y ↦ y < Fin.last n := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, lt_of_le_of_ne (Fin.le_last y) ?_⟩
      intro heq
      subst heq
      have : v' (Fin.last n) = true := by simp [v']
      rw [this] at hy
      exact absurd hy.2 (by decide)
    exact Finset.card_le_card hsub
  · intro i
    simp only [Fin.snoc_castSucc]
    set I := P.part i.castSucc
    set J := (restrictLayerLast P).part i
    have hJeq : J = Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ I) :=
      part_restrictLayerLast P i
    have hrank : (I.filter fun y ↦ y < i.castSucc).card = (J.filter fun j ↦ j < i).card := by
      refine Finset.card_bij
        (fun y hy ↦ (⟨y.val, by have := (Finset.mem_filter.mp hy).2; omega⟩ : Fin n)) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        have hcast : (⟨y.val, by have := hy.2; omega⟩ : Fin n).castSucc = y := Fin.ext rfl
        rw [hJeq, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hcast.symm ▸ hy.1⟩, hy.2⟩
      · intro y₁ _ y₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [hJeq, Finset.mem_filter] at hj
        exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨hj.1.2, hj.2⟩, Fin.ext rfl⟩
    have hz_eq : (I.filter fun y ↦ v' y = false).card = (J.filter fun j ↦ v j = false).card := by
      refine Finset.card_bij
        (fun y hy ↦ (⟨y.val, by
          have hne : y ≠ Fin.last n := by
            intro h; subst h
            have h1 : v' (Fin.last n) = true := by simp [v']
            have h2 := (Finset.mem_filter.mp hy).2
            rw [h1] at h2
            exact absurd h2 (by decide)
          exact lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) (fun h ↦ hne (Fin.ext h))⟩ : Fin n))
        ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        have hylt : y.val < n := by
          have hne : y ≠ Fin.last n := by
            intro h; subst h
            have h1 : v' (Fin.last n) = true := by simp [v']
            rw [h1] at hy
            exact absurd hy.2 (by decide)
          exact lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) (fun h ↦ hne (Fin.ext h))
        have hcast : (⟨y.val, hylt⟩ : Fin n).castSucc = y := Fin.ext rfl
        rw [hJeq, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hcast.symm ▸ hy.1⟩, ?_⟩
        have hsnoc : v' (⟨y.val, hylt⟩ : Fin n).castSucc = v ⟨y.val, hylt⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ Bool) true v ⟨y.val, hylt⟩
        rw [← hsnoc, hcast]
        exact hy.2
      · intro y₁ _ y₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [hJeq, Finset.mem_filter] at hj
        refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨hj.1.2, ?_⟩, Fin.ext rfl⟩
        simpa [v'] using hj.2
    cases hval : applyLayer (restrictLayerLast P) v i
    · rw [applyLayer_bool_eq_false_iff_rank] at hval
      exact (applyLayer_bool_eq_false_iff_rank P v' i.castSucc).mpr
        (by rw [hrank, hz_eq]; exact hval)
    · rw [applyLayer_bool_eq_true_iff_rank] at hval
      exact (applyLayer_bool_eq_true_iff_rank P v' i.castSucc).mpr
        (by rw [hrank, hz_eq]; exact hval)

theorem ComparatorNetwork.restrictLast_isSorting {n d : ℕ} {N : ComparatorNetwork (n + 1) d}
    (hN : N.IsSorting) : N.restrictLast.IsSorting := by
  rw [ComparatorNetwork.isSorting_iff_bool] at hN ⊢
  intro x
  have harray : ∀ a : Fin (d + 1),
      N.evalArray (Fin.snoc x true : Fin (n + 1) → Bool) a =
        Fin.snoc (N.restrictLast.evalArray x a) true := by
    intro a
    refine Fin.induction ?_ ?_ a
    · simp
    · intro k ih
      rw [evalArray_succ, evalArray_succ, ih]
      exact applyLayer_snoc_true (N.layers k) _
  have hmono := hN (Fin.snoc x true : Fin (n + 1) → Bool)
  rw [ComparatorNetwork.eval_eq_evalArray_last, harray (Fin.last d)] at hmono
  intro i j hij
  have hstep := hmono (show i.castSucc ≤ j.castSucc from hij)
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hstep
  exact hstep

/-- Restrict a depth-`d` network from `m` wires to `n ≤ m` wires without increasing arity. -/
theorem ComparatorNetwork.exists_restrict_of_le {n m d : ℕ} (hnm : n ≤ m)
    (N : ComparatorNetwork m d) (hN : N.IsSorting) :
    ∃ M : ComparatorNetwork n d, M.IsSorting ∧ M.arity ≤ N.arity := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn
    exact ⟨N, hN, le_rfl⟩
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact ⟨N, hN, le_rfl⟩
    · obtain ⟨M, hM, hMar⟩ := ih (Nat.le_of_lt_succ hlt) N.restrictLast
        (ComparatorNetwork.restrictLast_isSorting hN)
      exact ⟨M, hM, hMar.trans N.arity_restrictLast_le⟩

/-- Replace the first layer of a sorting network by a coarser comparator layer `P`. -/
def ComparatorNetwork.replaceFirstLayer {n d : ℕ} (N : ComparatorNetwork n (d + 1))
    (P : ComparatorLayer n) : ComparatorNetwork n (d + 1) where
  layers := Fin.cons P (fun a : Fin d ↦ N.layers a.succ)

@[simp]
theorem ComparatorNetwork.replaceFirstLayer_layers_zero {n d : ℕ}
    (N : ComparatorNetwork n (d + 1)) (P : ComparatorLayer n) :
    (N.replaceFirstLayer P).layers 0 = P := by
  simp [ComparatorNetwork.replaceFirstLayer]

@[simp]
theorem ComparatorNetwork.replaceFirstLayer_layers_succ {n d : ℕ}
    (N : ComparatorNetwork n (d + 1)) (P : ComparatorLayer n) (a : Fin d) :
    (N.replaceFirstLayer P).layers a.succ = N.layers a.succ := by
  simp [ComparatorNetwork.replaceFirstLayer]

/-- Coarsening the first layer of a sorting network preserves the sorting property
. -/
theorem ComparatorNetwork.replaceFirstLayer_isSorting {n d : ℕ}
    {N : ComparatorNetwork n (d + 1)} (hN : N.IsSorting)
    {P : ComparatorLayer n} (hP : N.layers 0 ≤ P) :
    (N.replaceFirstLayer P).IsSorting := by
  intro v
  let y := applyLayer P v
  have hy_fix : applyLayer (N.layers 0) y = y := by
    apply applyLayer_eq_self_of_monotoneOn
    intro I hI i hi j hj hij
    obtain ⟨J, hJ, hIJ⟩ := hP hI
    exact applyLayer_monotoneOn_part P v hJ (hIJ hi) (hIJ hj) hij
  have heq : ∀ a : Fin (d + 1),
      (N.replaceFirstLayer P).evalArray v a.succ = N.evalArray y a.succ := by
    intro a
    refine Fin.induction ?_ ?_ a
    · rw [evalArray_succ, evalArray_succ, Fin.castSucc_zero, evalArray_zero, evalArray_zero,
        replaceFirstLayer_layers_zero]
      exact hy_fix.symm
    · intro k ih
      rw [evalArray_succ, evalArray_succ, ← Fin.succ_castSucc, ih,
        replaceFirstLayer_layers_succ]
  have hlast : (N.replaceFirstLayer P).eval v = N.eval y := by
    rw [ComparatorNetwork.eval_eq_evalArray_last, ComparatorNetwork.eval_eq_evalArray_last]
    have hsucc : Fin.last (d + 1) = (Fin.last d).succ := (Fin.succ_last d).symm
    rw [hsucc]
    exact heq (Fin.last d)
  rw [hlast]
  exact hN y

end CslibFrontier.Computability.Circuit.SortingNetwork
