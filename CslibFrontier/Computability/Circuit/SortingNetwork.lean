module

public import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Multi-Way Sorting Networks and the Zero-One Principle

This module defines multi-way (`k`-ary) comparator layers and depth-`d` sorting networks on `n`
wires, and establishes the zero-one principle along with monotonicity, value-preservation, and
wire-restriction lemmas.

## Main definitions

* `CslibFrontier.Computability.Circuit.ComparatorLayer`: a partition of
  `Finset.univ : Finset (Fin n)` into nonempty comparator subsets.
* `CslibFrontier.Computability.Circuit.layerArity`: the maximum cardinality of a comparator
  subset in a layer.
* `CslibFrontier.Computability.Circuit.SortingNetwork`: a depth-`d` network on `n` wires
  consisting of `d` comparator layers.
* `CslibFrontier.Computability.Circuit.SortingNetwork.arity`: the maximum comparator cardinality
  over all layers.
* `CslibFrontier.Computability.Circuit.sortSubset` and
  `CslibFrontier.Computability.Circuit.applyLayer`: sorting an array within a single comparator
  subset or across an entire layer.
* `CslibFrontier.Computability.Circuit.SortingNetwork.evalAt` and
  `CslibFrontier.Computability.Circuit.SortingNetwork.output`: evaluation of a network at each
  level.
* `CslibFrontier.Computability.Circuit.SortingNetwork.SortsOn` and
  `CslibFrontier.Computability.Circuit.SortingNetwork.Sorts`: sorting correctness on an arbitrary
  linear order and on `ℤ`.
* `CslibFrontier.Computability.Circuit.SortingNetwork.restrictLastWire`: restricting an
  `(n + 1)`-wire sorting network to `n` wires by fixing the last wire to `true`.

## Main results

* `CslibFrontier.Computability.Circuit.SortingNetwork.sortsOn_iff_bool`: a network sorts every
  linear order iff it sorts Boolean inputs.
* `CslibFrontier.Computability.Circuit.SortingNetwork.zero_one_principle`: a network sorts all
  integer inputs iff it sorts all Boolean inputs.
* `CslibFrontier.Computability.Circuit.SortingNetwork.sorts_restrictLastWire`: wire restriction
  preserves sorting correctness without increasing arity.
-/

public section

namespace CslibFrontier.Computability.Circuit

/-- A layer of comparators on `n` wires is a partition of `Finset.univ : Finset (Fin n)` into
nonempty comparator subsets. -/
abbrev ComparatorLayer (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- The arity of a comparator layer is the maximum cardinality of its parts (`0` if `n = 0`). -/
@[expose]
def layerArity {n : ℕ} (P : ComparatorLayer n) : ℕ :=
  P.parts.sup Finset.card

theorem layerArity_le_iff {n k : ℕ} {P : ComparatorLayer n} :
    layerArity P ≤ k ↔ ∀ I ∈ P.parts, I.card ≤ k :=
  Finset.sup_le_iff

theorem card_le_layerArity {n : ℕ} {P : ComparatorLayer n} {I : Finset (Fin n)} (hI : I ∈ P.parts) :
    I.card ≤ layerArity P :=
  Finset.le_sup hI

theorem le_layerArity_iff {n k : ℕ} {P : ComparatorLayer n} (hk : 0 < k) :
    k ≤ layerArity P ↔ ∃ I ∈ P.parts, k ≤ I.card := by
  rw [layerArity]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hlt : P.parts.sup Finset.card ≤ k - 1 :=
      Finset.sup_le fun I hI => Nat.le_sub_one_of_lt (hnone I hI)
    omega
  · rintro ⟨I, hI, hIk⟩
    exact hIk.trans (Finset.le_sup hI)

theorem layerArity_pos {n : ℕ} (hn : 0 < n) (P : ComparatorLayer n) : 0 < layerArity P := by
  obtain ⟨I, hI, _⟩ := P.exists_mem (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hcard : 1 ≤ I.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hI)
  exact (le_layerArity_iff Nat.one_pos).mpr ⟨I, hI, hcard⟩

/-- A depth-`d` comparator network with `n` input wires. -/
@[ext]
structure SortingNetwork (n d : ℕ) where
  /-- The sequence of `d` comparator layers. -/
  layers : Fin d → ComparatorLayer n

/-- The arity of a sorting network is the maximum size of a comparator across all layers. -/
@[expose]
def SortingNetwork.arity {n d : ℕ} (N : SortingNetwork n d) : ℕ :=
  Finset.univ.sup fun a => layerArity (N.layers a)

theorem SortingNetwork.layerArity_le_arity {n d : ℕ} (N : SortingNetwork n d) (a : Fin d) :
    layerArity (N.layers a) ≤ N.arity :=
  Finset.le_sup (f := fun x => layerArity (N.layers x)) (Finset.mem_univ a)

theorem SortingNetwork.arity_le_iff {n d k : ℕ} {N : SortingNetwork n d} :
    N.arity ≤ k ↔ ∀ a : Fin d, ∀ I ∈ (N.layers a).parts, I.card ≤ k := by
  simp only [SortingNetwork.arity, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    layerArity_le_iff]

theorem SortingNetwork.le_arity_iff {n d k : ℕ} {N : SortingNetwork n d} (hk : 0 < k) :
    k ≤ N.arity ↔ ∃ a : Fin d, ∃ I ∈ (N.layers a).parts, k ≤ I.card := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hle : N.arity ≤ k - 1 :=
      SortingNetwork.arity_le_iff.mpr fun a I hI => Nat.le_sub_one_of_lt (hnone a I hI)
    omega
  · rintro ⟨a, I, hI, hIk⟩
    exact hIk.trans ((Finset.le_sup hI).trans (N.layerArity_le_arity a))

theorem SortingNetwork.arity_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (N : SortingNetwork n d) :
    0 < N.arity :=
  (layerArity_pos hn (N.layers ⟨0, hd⟩)).trans_le (N.layerArity_le_arity ⟨0, hd⟩)

section SortSubset

private lemma card_filter_lt_lt {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) :
    (I.filter (· < i)).card < I.card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨i, hi, by simp⟩

private lemma length_sort_map_mergeSort {n : ℕ} {α : Type*} [LinearOrder α]
    (I : Finset (Fin n)) (v : Fin n → α) :
    (((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·)).length = I.card := by
  rw [List.length_mergeSort, List.length_map, Finset.length_sort]

/-- Sort the entries of `v` on the index subset `I`, leaving coordinates outside `I` unchanged. -/
noncomputable def sortSubset {n : ℕ} {α : Type*} [LinearOrder α]
    (I : Finset (Fin n)) (v : Fin n → α) (i : Fin n) : α :=
  if hi : i ∈ I then
    let sorted := ((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·)
    sorted[(I.filter (· < i)).card]'(by
      rw [length_sort_map_mergeSort]
      exact card_filter_lt_lt hi)
  else
    v i

theorem sortSubset_of_notMem {n : ℕ} {α : Type*} [LinearOrder α]
    {I : Finset (Fin n)} {v : Fin n → α} {i : Fin n} (hi : i ∉ I) :
    sortSubset I v i = v i :=
  dite_eq_right fun h => absurd h hi

private lemma idxOf_sort_eq_card_filter_lt {n : ℕ} {I : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I) :
    (I.sort (· ≤ ·)).idxOf i = (I.filter (· < i)).card := by
  have hle_sort : (I.sort (· ≤ ·)).SortedLE := (I.pairwise_sort (· ≤ ·)).sortedLE
  have hlt_sort : (I.sort (· ≤ ·)).SortedLT :=
    hle_sort.sortedLT_of_nodup (I.sort_nodup (· ≤ ·))
  have hmem : i ∈ I.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
  obtain ⟨k₀, hk₀, hk₀eq⟩ := List.getElem_of_mem hmem
  have hsub_lt : I.filter (· < i) = ((I.sort (· ≤ ·)).take k₀).toFinset := by
    ext j
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hjI, hjlt⟩
      obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hjI)
      have hr_lt : r < k₀ := by
        by_contra hnot
        have hle : (I.sort (· ≤ ·))[k₀]'hk₀ ≤ (I.sort (· ≤ ·))[r]'hr :=
          hle_sort.monotone_get (Fin.mk_le_mk.mpr (not_lt.mp hnot))
        rw [hk₀eq, hr_eq] at hle
        exact not_le.mpr hjlt hle
      exact ⟨r, lt_min hr_lt hr, hr_eq⟩
    · rintro ⟨r, hr_lt, hr_eq⟩
      have hr : r < (I.sort (· ≤ ·)).length := lt_of_lt_of_le hr_lt (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · rw [← hr_eq]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)
      · rw [← hr_eq, ← hk₀eq]
        exact hlt_sort.strictMono_get (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hr_lt (min_le_left _ _)))
  have hcard : (I.filter (· < i)).card = k₀ := by
    rw [hsub_lt]
    have hnd : ((I.sort (· ≤ ·)).take k₀).Nodup := (I.sort_nodup (· ≤ ·)).take
    rw [List.toFinset_card_of_nodup hnd, List.length_take_of_le hk₀.le]
  rw [hcard]
  exact hk₀eq ▸ List.Nodup.idxOf_getElem (I.sort_nodup (· ≤ ·)) k₀ hk₀

private lemma sortSubset_map_sort_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (I : Finset (Fin n)) (v : Fin n → α) :
    (I.sort (· ≤ ·)).map (sortSubset I v) = ((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·) := by
  apply List.ext_getElem
  · rw [List.length_map, Finset.length_sort, length_sort_map_mergeSort]
  · intro r hr₁ hr₂
    rw [List.getElem_map]
    have hlen : r < (I.sort (· ≤ ·)).length := by simpa [List.length_map] using hr₁
    have hmem : (I.sort (· ≤ ·))[r]'hlen ∈ I :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
    have hidx : (I.filter (· < (I.sort (· ≤ ·))[r]'hlen)).card = r := by
      rw [← idxOf_sort_eq_card_filter_lt hmem]
      exact List.Nodup.idxOf_getElem (I.sort_nodup (· ≤ ·)) r hlen
    simp only [sortSubset, hidx]
    split_ifs
    · rfl
    · contradiction

theorem sortSubset_monotoneOn {n : ℕ} {α : Type*} [LinearOrder α]
    (I : Finset (Fin n)) (v : Fin n → α) :
    MonotoneOn (sortSubset I v) I := by
  intro i₁ hi₁ i₂ hi₂ hle
  simp only [sortSubset]
  split_ifs <;> try contradiction
  have hsub : (I.filter (· < i₁)).card ≤ (I.filter (· < i₂)).card :=
    Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 hle⟩
  exact (List.sortedLE_mergeSort (l := (I.sort (· ≤ ·)).map v)).getElem_le_getElem_of_le hsub

theorem sortSubset_map_val {n : ℕ} {α : Type*} [LinearOrder α]
    (I : Finset (Fin n)) (v : Fin n → α) :
    I.val.map (sortSubset I v) = I.val.map v := by
  have hperm : ((I.sort (· ≤ ·)).map (sortSubset I v)).Perm ((I.sort (· ≤ ·)).map v) := by
    rw [sortSubset_map_sort_eq]
    exact List.mergeSort_perm _ _
  have hmul : ((I.sort (· ≤ ·)).map (sortSubset I v) : Multiset α) =
      ((I.sort (· ≤ ·)).map v : Multiset α) := Multiset.coe_eq_coe.mpr hperm
  simpa only [← Multiset.map_coe, Finset.sort_eq] using hmul

theorem sortSubset_count_eq {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    (I : Finset (Fin n)) (v : Fin n → α) (x : α) :
    (I.filter fun j => sortSubset I v j = x).card = (I.filter fun j => v j = x).card := by
  have h := congrArg (Multiset.count x) (sortSubset_map_val I v)
  simp only [Multiset.count_map] at h
  simpa only [Finset.card_def, Finset.filter_val, eq_comm] using h

theorem sortSubset_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Finset (Fin n)) (v : Fin n → α) {φ : α → β} (hφ : Monotone φ) (i : Fin n) :
    sortSubset I (φ ∘ v) i = φ (sortSubset I v i) := by
  by_cases hi : i ∈ I
  · simp only [sortSubset]
    split_ifs
    have hsorted : (((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·)).map φ =
        ((I.sort (· ≤ ·)).map (φ ∘ v)).mergeSort (· ≤ ·) := by
      apply List.Perm.eq_of_sortedLE
      · exact (List.pairwise_map.mpr
          (List.sortedLE_mergeSort.pairwise.imp fun h => hφ h)).sortedLE
      · exact List.sortedLE_mergeSort
      · rw [← List.map_map]
        exact ((List.mergeSort_perm _ _).map φ).trans (List.mergeSort_perm _ _).symm
    have hlen : (I.filter (· < i)).card <
        (((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·)).length := by
      rw [length_sort_map_mergeSort]
      exact card_filter_lt_lt hi
    have hlen' : (I.filter (· < i)).card <
        (((I.sort (· ≤ ·)).map (φ ∘ v)).mergeSort (· ≤ ·)).length := by
      rw [length_sort_map_mergeSort]
      exact card_filter_lt_lt hi
    have hget := congrArg (fun l => l[(I.filter (· < i)).card]?) hsorted
    rw [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlen'] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    exact hget.symm
  · simp only [sortSubset_of_notMem hi, Function.comp_apply]

theorem sortSubset_eq_self_of_monotoneOn {n : ℕ} {α : Type*} [LinearOrder α]
    {I : Finset (Fin n)} {v : Fin n → α} (hv : MonotoneOn v I) (i : Fin n) :
    sortSubset I v i = v i := by
  by_cases hi : i ∈ I
  · have hpair : ((I.sort (· ≤ ·)).map v).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      refine (I.pairwise_sort (· ≤ ·)).imp_of_mem fun ha hb hab => ?_
      exact hv ((Finset.mem_sort (· ≤ ·)).mp ha) ((Finset.mem_sort (· ≤ ·)).mp hb) hab
    have hms : ((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·) = (I.sort (· ≤ ·)).map v :=
      List.mergeSort_eq_self (r := (· ≤ ·)) (l := (I.sort (· ≤ ·)).map v) hpair
    have hidx : (I.filter (· < i)).card < (I.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      exact card_filter_lt_lt hi
    simp only [sortSubset]
    split_ifs
    have h1 : (((I.sort (· ≤ ·)).map v).mergeSort (· ≤ ·))[(I.filter (· < i)).card]'(by
        rw [length_sort_map_mergeSort]; exact card_filter_lt_lt hi) =
        ((I.sort (· ≤ ·)).map v)[(I.filter (· < i)).card]'(by
          rw [List.length_map]; exact hidx) :=
      List.getElem_of_eq hms _
    rw [h1, List.getElem_map]
    congr 1
    simp only [← idxOf_sort_eq_card_filter_lt hi, List.getElem_idxOf]
  · exact sortSubset_of_notMem hi

private lemma bool_mergeSort_eq_replicate {l : List Bool} :
    l.mergeSort (· ≤ ·) = List.replicate (l.count false) false ++
      List.replicate (l.count true) true := by
  apply List.Perm.eq_of_sortedLE
  · exact List.sortedLE_mergeSort
  · rw [List.sortedLE_iff_pairwise, List.pairwise_append]
    refine ⟨(List.sortedLE_replicate _).pairwise, (List.sortedLE_replicate _).pairwise, ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at ha hb
    rw [ha.2, hb.2]
    decide
  · refine (List.mergeSort_perm _ _).trans ?_
    rw [List.perm_iff_count]
    intro b
    cases b <;> simp [List.count_append, List.count_replicate]

theorem sortSubset_bool_eq_true_iff {n : ℕ} (I : Finset (Fin n)) (b : Fin n → Bool)
    {i : Fin n} (hi : i ∈ I) :
    sortSubset I b i = true ↔ (I.filter fun j => b j = false).card ≤ (I.filter (· < i)).card := by
  have hcount : ((I.sort (· ≤ ·)).map b).count false = (I.filter fun j => b j = false).card := by
    have h1 := congrArg (Multiset.count false)
      (congrArg (Multiset.map b) (Finset.sort_eq I (· ≤ ·)))
    simp only [Multiset.map_coe, Multiset.coe_count, Multiset.count_map] at h1
    simpa only [Finset.card_def, Finset.filter_val, eq_comm] using h1
  have hlen : ((I.sort (· ≤ ·)).map b).length =
      ((I.sort (· ≤ ·)).map b).count false + ((I.sort (· ≤ ·)).map b).count true := by
    have := List.length_eq_countP_add_countP (p := fun x : Bool => x == false)
      (l := (I.sort (· ≤ ·)).map b)
    simpa [List.count_eq_countP] using this
  have hperm_len : (((I.sort (· ≤ ·)).map b).mergeSort (· ≤ ·)).length = I.card :=
    length_sort_map_mergeSort I b
  have hms := bool_mergeSort_eq_replicate (l := (I.sort (· ≤ ·)).map b)
  rw [hcount] at hms
  set c₀ := (I.filter fun j => b j = false).card
  set c₁ := ((I.sort (· ≤ ·)).map b).count true
  set r := (I.filter (· < i)).card
  have hrlt : r < I.card := card_filter_lt_lt hi
  have hlenI : c₀ + c₁ = I.card := by
    rw [← hcount, ← hlen, List.length_map, Finset.length_sort]
  have hget_eq : sortSubset I b i =
      (List.replicate c₀ false ++ List.replicate c₁ true)[r]'(by
        rw [List.length_append, List.length_replicate, List.length_replicate, hlenI]
        exact hrlt) := by
    simp only [sortSubset]
    split_ifs
    exact List.getElem_of_eq hms (by rw [hperm_len]; exact hrlt)
  rw [hget_eq]
  by_cases hcr : c₀ ≤ r
  · rw [List.getElem_append_right (by simpa [List.length_replicate] using hcr)]
    simp [List.getElem_replicate, hcr]
  · have hr' : r < c₀ := not_le.mp hcr
    rw [List.getElem_append_left (by simpa [List.length_replicate] using hr')]
    simp [List.getElem_replicate, hcr]

theorem sortSubset_bool_eq_false_iff {n : ℕ} (I : Finset (Fin n)) (b : Fin n → Bool)
    {i : Fin n} (hi : i ∈ I) :
    sortSubset I b i = false ↔ (I.filter (· < i)).card < (I.filter fun j => b j = false).card := by
  rw [← Bool.not_eq_true, sortSubset_bool_eq_true_iff I b hi, not_le]

theorem sortSubset_mono {n : ℕ} {α : Type*} [LinearOrder α]
    (I : Finset (Fin n)) {v w : Fin n → α} (hvw : v ≤ w) :
    sortSubset I v ≤ sortSubset I w := by
  intro i
  by_cases hi : i ∈ I
  · let φ : α → Bool := fun x => decide (sortSubset I v i ≤ x)
    have hφ : Monotone φ := fun a b hab => by
      simp only [φ]
      by_cases ha : sortSubset I v i ≤ a
      · simp [ha, ha.trans hab]
      · simp [ha]
    have h1 : sortSubset I (φ ∘ v) i = true := by
      rw [sortSubset_comp_monotone I v hφ i]
      simp [φ]
    have hle_bool : φ ∘ v ≤ φ ∘ w := fun j => hφ (hvw j)
    have hsub : (I.filter fun j => (φ ∘ w) j = false).card ≤
        (I.filter fun j => (φ ∘ v) j = false).card := by
      refine Finset.card_le_card fun j hj => ?_
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hjw := hle_bool j
      rw [hj.2] at hjw
      cases hfv : (φ ∘ v) j
      · rfl
      · rw [hfv] at hjw
        exact absurd hjw (not_le_of_gt (by decide : (false : Bool) < true))
    have h2 : sortSubset I (φ ∘ w) i = true := by
      rw [sortSubset_bool_eq_true_iff I (φ ∘ w) hi]
      rw [sortSubset_bool_eq_true_iff I (φ ∘ v) hi] at h1
      exact hsub.trans h1
    rw [sortSubset_comp_monotone I w hφ i] at h2
    simpa [φ] using h2
  · simp only [sortSubset_of_notMem hi]
    exact hvw i

end SortSubset

section LayerAndEval

/-- Apply a comparator layer `P` to an array `v` by sorting each comparator part of `P`. -/
noncomputable def applyLayer {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) (v : Fin n → α) (i : Fin n) : α :=
  sortSubset (P.part i) v i

theorem applyLayer_eq_sortSubset {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) (v : Fin n → α) {I : Finset (Fin n)} (hI : I ∈ P.parts)
    {i : Fin n} (hi : i ∈ I) :
    applyLayer P v i = sortSubset I v i := by
  rw [applyLayer, P.part_eq_of_mem hI hi]

theorem applyLayer_monotoneOn {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) (v : Fin n → α) {I : Finset (Fin n)} (hI : I ∈ P.parts) :
    MonotoneOn (applyLayer P v) I := by
  intro i₁ hi₁ i₂ hi₂ hle
  rw [applyLayer_eq_sortSubset P v hI hi₁, applyLayer_eq_sortSubset P v hI hi₂]
  exact sortSubset_monotoneOn I v hi₁ hi₂ hle

theorem applyLayer_count_part_eq {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    (P : ComparatorLayer n) (v : Fin n → α) {I : Finset (Fin n)} (hI : I ∈ P.parts) (x : α) :
    (I.filter fun j => applyLayer P v j = x).card = (I.filter fun j => v j = x).card := by
  have hcongr : I.filter (fun j => applyLayer P v j = x) =
      I.filter (fun j => sortSubset I v j = x) :=
    Finset.filter_congr fun j hj => by rw [applyLayer_eq_sortSubset P v hI hj]
  rw [hcongr]
  exact sortSubset_count_eq I v x

theorem applyLayer_count_eq {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    (P : ComparatorLayer n) (v : Fin n → α) (x : α) :
    (Finset.univ.filter fun j => applyLayer P v j = x).card =
      (Finset.univ.filter fun j => v j = x).card := by
  have hpart (f : Fin n → α) : (Finset.univ.filter fun j => f j = x).card =
      ∑ I ∈ P.parts, (I.filter fun j => f j = x).card := by
    have huniv : (Finset.univ : Finset (Fin n)).filter (fun j => f j = x) =
        P.parts.biUnion (fun I => I.filter fun j => f j = x) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hj
        obtain ⟨I, hI, hjI⟩ := P.exists_mem (Finset.mem_univ j)
        exact ⟨I, hI, hjI, hj⟩
      · rintro ⟨I, _, _, hj⟩
        exact hj
    rw [huniv, Finset.card_biUnion]
    intro I hI J hJ hIJ
    exact Finset.disjoint_left.mpr fun j hjI hjJ =>
      Finset.disjoint_left.mp (P.disjoint hI hJ hIJ)
        (Finset.mem_filter.mp hjI).1 (Finset.mem_filter.mp hjJ).1
  rw [hpart (applyLayer P v), hpart v]
  exact Finset.sum_congr rfl fun I hI => applyLayer_count_part_eq P v hI x

theorem applyLayer_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (P : ComparatorLayer n) (v : Fin n → α) {φ : α → β} (hφ : Monotone φ) (i : Fin n) :
    applyLayer P (φ ∘ v) i = φ (applyLayer P v i) :=
  sortSubset_comp_monotone (P.part i) v hφ i

theorem applyLayer_mono {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) {v w : Fin n → α} (hvw : v ≤ w) :
    applyLayer P v ≤ applyLayer P w :=
  fun i => sortSubset_mono (P.part i) hvw i

theorem applyLayer_eq_self_of_monotoneOn {n : ℕ} {α : Type*} [LinearOrder α]
    {P : ComparatorLayer n} {v : Fin n → α} (hv : ∀ I ∈ P.parts, MonotoneOn v I) :
    applyLayer P v = v := by
  ext i
  exact sortSubset_eq_self_of_monotoneOn (hv (P.part i) (P.part_mem.mpr (Finset.mem_univ i))) i

theorem applyLayer_bool_eq_true_iff {n : ℕ} (P : ComparatorLayer n) (b : Fin n → Bool)
    {I : Finset (Fin n)} (hI : I ∈ P.parts) {i : Fin n} (hi : i ∈ I) :
    applyLayer P b i = true ↔ (I.filter fun j => b j = false).card ≤ (I.filter (· < i)).card := by
  rw [applyLayer_eq_sortSubset P b hI hi]
  exact sortSubset_bool_eq_true_iff I b hi

theorem applyLayer_bool_eq_false_iff {n : ℕ} (P : ComparatorLayer n) (b : Fin n → Bool)
    {I : Finset (Fin n)} (hI : I ∈ P.parts) {i : Fin n} (hi : i ∈ I) :
    applyLayer P b i = false ↔ (I.filter (· < i)).card < (I.filter fun j => b j = false).card := by
  rw [applyLayer_eq_sortSubset P b hI hi]
  exact sortSubset_bool_eq_false_iff I b hi

/-- Evaluate `N` through the first `a` layers on input `v`. -/
noncomputable def SortingNetwork.evalLayer {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) (v : Fin n → α) : ℕ → Fin n → α
  | 0 => v
  | a + 1 =>
    if h : a < d then applyLayer (N.layers ⟨a, h⟩) (N.evalLayer v a)
    else N.evalLayer v a

/-- The array of values at level `a : Fin (d + 1)` when running `N` on input `v`. -/
noncomputable def SortingNetwork.evalAt {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) (v : Fin n → α) (a : Fin (d + 1)) : Fin n → α :=
  N.evalLayer v a.val

/-- The output array of `N` on input `v` (level `d`). -/
noncomputable def SortingNetwork.output {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) (v : Fin n → α) : Fin n → α :=
  N.evalAt v (Fin.last d)

theorem SortingNetwork.output_eq_evalAt {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) (v : Fin n → α) :
    N.output v = N.evalAt v (Fin.last d) := by
  unfold SortingNetwork.output
  rfl

@[simp]
theorem SortingNetwork.evalAt_zero {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) (v : Fin n → α) :
    N.evalAt v 0 = v := by
  simp [SortingNetwork.evalAt, SortingNetwork.evalLayer]

theorem SortingNetwork.evalAt_succ {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) (v : Fin n → α) (a : Fin d) :
    N.evalAt v a.succ = applyLayer (N.layers a) (N.evalAt v a.castSucc) := by
  simp only [SortingNetwork.evalAt, Fin.val_succ, Fin.val_castSucc, SortingNetwork.evalLayer]
  split_ifs with h
  · rfl
  · exact absurd a.isLt h

theorem SortingNetwork.evalAt_comp_monotone {n d : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (N : SortingNetwork n d) (v : Fin n → α) {φ : α → β} (hφ : Monotone φ) (a : Fin (d + 1)) :
    N.evalAt (φ ∘ v) a = φ ∘ N.evalAt v a := by
  induction a using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [N.evalAt_succ, N.evalAt_succ, ih]
    ext k
    exact applyLayer_comp_monotone (N.layers i) (N.evalAt v i.castSucc) hφ k

theorem SortingNetwork.output_comp_monotone {n d : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (N : SortingNetwork n d) (v : Fin n → α) {φ : α → β} (hφ : Monotone φ) :
    N.output (φ ∘ v) = φ ∘ N.output v :=
  N.evalAt_comp_monotone v hφ (Fin.last d)

theorem SortingNetwork.evalAt_mono {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) {v w : Fin n → α} (hvw : v ≤ w) (a : Fin (d + 1)) :
    N.evalAt v a ≤ N.evalAt w a := by
  induction a using Fin.induction with
  | zero => simpa using hvw
  | succ i ih =>
    rw [N.evalAt_succ, N.evalAt_succ]
    exact applyLayer_mono (N.layers i) ih

theorem SortingNetwork.output_mono {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : SortingNetwork n d) {v w : Fin n → α} (hvw : v ≤ w) :
    N.output v ≤ N.output w :=
  N.evalAt_mono hvw (Fin.last d)

theorem SortingNetwork.evalAt_count_eq {n d : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    (N : SortingNetwork n d) (v : Fin n → α) (a : Fin (d + 1)) (x : α) :
    (Finset.univ.filter fun j => N.evalAt v a j = x).card =
      (Finset.univ.filter fun j => v j = x).card := by
  induction a using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [N.evalAt_succ, applyLayer_count_eq, ih]

/-- A network `N` sorts on `α` if for every input `v : Fin n → α`, `N.output v` is monotone. -/
@[expose]
def SortingNetwork.SortsOn {n d : ℕ} (N : SortingNetwork n d) (α : Type*) [LinearOrder α] : Prop :=
  ∀ v : Fin n → α, Monotone (N.output v)

/-- A network `N` is sorting if it sorts all integer input arrays. -/
@[expose]
def SortingNetwork.Sorts {n d : ℕ} (N : SortingNetwork n d) : Prop :=
  N.SortsOn ℤ

theorem SortingNetwork.sortsOn_of_bool {n d : ℕ} {N : SortingNetwork n d}
    (h : N.SortsOn Bool) (α : Type*) [LinearOrder α] : N.SortsOn α := by
  intro v i₁ i₂ hle
  by_contra hnot
  have hlt : N.output v i₂ < N.output v i₁ := lt_of_not_ge hnot
  let φ : α → Bool := fun x => decide (N.output v i₁ ≤ x)
  have hφ : Monotone φ := fun a b hab => by
    simp only [φ]
    by_cases ha : N.output v i₁ ≤ a
    · simp [ha, ha.trans hab]
    · simp [ha]
  have hmono := h (φ ∘ v) hle
  rw [N.output_comp_monotone v hφ] at hmono
  simp only [Function.comp_apply, φ] at hmono
  have h1 : decide (N.output v i₁ ≤ N.output v i₁) = true := decide_eq_true le_rfl
  have h2 : decide (N.output v i₁ ≤ N.output v i₂) = false := decide_eq_false (not_le.mpr hlt)
  rw [h1, h2] at hmono
  contradiction

theorem SortingNetwork.sortsOn_iff_bool {n d : ℕ} {N : SortingNetwork n d} :
    (∀ (α : Type) [LinearOrder α], N.SortsOn α) ↔ N.SortsOn Bool :=
  ⟨fun h => h Bool, fun h α _ => N.sortsOn_of_bool h α⟩

/-- **Zero-one principle**: A network with `n` inputs sorts all integer sequences in
non-decreasing order if and only if it sorts all `{false, true}` Boolean sequences. -/
theorem SortingNetwork.zero_one_principle {n d : ℕ} {N : SortingNetwork n d} :
    N.Sorts ↔ N.SortsOn Bool := by
  constructor
  · intro h b i₁ i₂ hle
    let φ : Bool → ℤ := fun x => if x then 1 else 0
    have hφ : Monotone φ := by decide
    have hmono := h (φ ∘ b) hle
    rw [N.output_comp_monotone b hφ] at hmono
    cases h1 : N.output b i₁ <;> cases h2 : N.output b i₂ <;> simp_all [φ]
  · intro h
    exact N.sortsOn_of_bool h ℤ

/-- Integer `{0, 1}`-valued formulation of the zero-one principle. -/
theorem SortingNetwork.zero_one_principle_int {n d : ℕ} {N : SortingNetwork n d} :
    N.Sorts ↔ ∀ v : Fin n → ℤ, (∀ i, v i = 0 ∨ v i = 1) → Monotone (N.output v) := by
  constructor
  · intro h v _
    exact h v
  · intro h
    rw [N.zero_one_principle]
    intro b
    let φ : Bool → ℤ := fun x => if x then 1 else 0
    have hφ : Monotone φ := by decide
    have hmono := h (φ ∘ b) fun i => by cases b i <;> simp [φ]
    rw [N.output_comp_monotone b hφ] at hmono
    intro i₁ i₂ hle
    have := hmono hle
    cases h1 : N.output b i₁ <;> cases h2 : N.output b i₂ <;> simp_all [φ]

end LayerAndEval

section RestrictLastWire

/-- Restrict a comparator layer on `n + 1` wires to `n` wires by removing `Fin.last n`. -/
def restrictLayer {n : ℕ} (P : ComparatorLayer (n + 1)) : ComparatorLayer n where
  parts := (P.parts.image fun I => Finset.univ.filter fun j : Fin n => j.castSucc ∈ I).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨⟨IA, hIA, rfl⟩, _⟩ := hA
    obtain ⟨⟨IB, hIB, rfl⟩, _⟩ := hB
    rw [Function.onFun, Finset.disjoint_left]
    intro i hiA hiB
    simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    have heq := P.eq_of_mem_parts hIA hIB hiA hiB
    exact hAB (by rw [heq])
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      iff_true]
    obtain ⟨I, hI, hiI⟩ := P.exists_mem (Finset.mem_univ i.castSucc)
    refine ⟨Finset.univ.filter fun j : Fin n => j.castSucc ∈ I, ?_, ?_⟩
    · refine ⟨Finset.Nonempty.ne_empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩⟩,
        I, hI, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩
  bot_notMem := Finset.notMem_erase _ _

theorem restrictLayer_part {n : ℕ} (P : ComparatorLayer (n + 1)) (i : Fin n) :
    (restrictLayer P).part i =
      Finset.univ.filter (fun j : Fin n => j.castSucc ∈ P.part i.castSucc) := by
  have hmem : Finset.univ.filter (fun j : Fin n => j.castSucc ∈ P.part i.castSucc) ∈
      (restrictLayer P).parts := by
    rw [restrictLayer, Finset.mem_erase, Finset.mem_image]
    refine ⟨Finset.Nonempty.ne_empty ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, P.mem_part (Finset.mem_univ _)⟩⟩,
      P.part i.castSucc, P.part_mem.mpr (Finset.mem_univ _), rfl⟩
  exact (restrictLayer P).part_eq_of_mem hmem
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.mem_part (Finset.mem_univ _)⟩)

theorem layerArity_restrictLayer_le {n : ℕ} (P : ComparatorLayer (n + 1)) :
    layerArity (restrictLayer P) ≤ layerArity P := by
  rw [layerArity_le_iff]
  intro J hJ
  rw [restrictLayer, Finset.mem_erase, Finset.mem_image] at hJ
  obtain ⟨_, I, hI, rfl⟩ := hJ
  have hle : (Finset.univ.filter fun j : Fin n => j.castSucc ∈ I).card ≤ I.card :=
    Finset.card_le_card_of_injOn Fin.castSucc
      (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.castSuccEmb.injective h)
  exact hle.trans (Finset.le_sup hI)

/-- Restrict an `(n + 1)`-wire sorting network to `n` wires by fixing the last wire to `true`. -/
def SortingNetwork.restrictLastWire {n d : ℕ} (N : SortingNetwork (n + 1) d) :
    SortingNetwork n d where
  layers a := restrictLayer (N.layers a)

theorem SortingNetwork.arity_restrictLastWire_le {n d : ℕ} (N : SortingNetwork (n + 1) d) :
    N.restrictLastWire.arity ≤ N.arity := by
  rw [SortingNetwork.arity_le_iff]
  intro a J hJ
  have h1 : J.card ≤ layerArity (restrictLayer (N.layers a)) := Finset.le_sup hJ
  exact h1.trans ((layerArity_restrictLayer_le (N.layers a)).trans (N.layerArity_le_arity a))

private lemma applyLayer_lastCases_last {n : ℕ} (P : ComparatorLayer (n + 1)) (b : Fin n → Bool) :
    applyLayer P (Fin.lastCases true b) (Fin.last n) = true := by
  have hI : P.part (Fin.last n) ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
  have hmem : Fin.last n ∈ P.part (Fin.last n) := P.mem_part (Finset.mem_univ _)
  rw [applyLayer_bool_eq_true_iff P _ hI hmem]
  have hsub : (P.part (Fin.last n)).filter (fun j => Fin.lastCases true b j = false) ⊆
      (P.part (Fin.last n)).filter (· < Fin.last n) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_cases hlt : j.val < n
    · exact hlt
    · have hj_last : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj_last
      simp at hj
  exact Finset.card_le_card hsub

private lemma applyLayer_lastCases_castSucc {n : ℕ} (P : ComparatorLayer (n + 1))
    (b : Fin n → Bool) (i : Fin n) :
    applyLayer P (Fin.lastCases true b) i.castSucc = applyLayer (restrictLayer P) b i := by
  have hI : P.part i.castSucc ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
  have hmemI : i.castSucc ∈ P.part i.castSucc := P.mem_part (Finset.mem_univ _)
  have hJ : (restrictLayer P).part i ∈ (restrictLayer P).parts :=
    (restrictLayer P).part_mem.mpr (Finset.mem_univ _)
  have hmemJ : i ∈ (restrictLayer P).part i := (restrictLayer P).mem_part (Finset.mem_univ _)
  apply Bool.eq_iff_iff.mpr
  rw [applyLayer_bool_eq_true_iff P _ hI hmemI,
    applyLayer_bool_eq_true_iff (restrictLayer P) _ hJ hmemJ]
  have hcard1 : ((P.part i.castSucc).filter fun j => Fin.lastCases true b j = false).card =
      (((restrictLayer P).part i).filter fun j => b j = false).card := by
    rw [restrictLayer_part]
    refine Finset.card_bij (fun j hj => ⟨j.val, by
      rw [Finset.mem_filter] at hj
      by_cases hlt : j.val < n
      · exact hlt
      · have hj_last : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hj_last
        simp at hj⟩) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      have hlt : j.val < n := by
        by_cases h : j.val < n
        · exact h
        · have hj_last : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hj_last
          simp at hj
      have hcast : (⟨j.val, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hj.1⟩, ?_⟩
      have hval := hj.2
      rw [← hcast, Fin.lastCases_castSucc] at hval
      exact hval
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨hj.1.2, ?_⟩, Fin.ext rfl⟩
      simpa using hj.2
  have hcard2 : ((P.part i.castSucc).filter (· < i.castSucc)).card =
      (((restrictLayer P).part i).filter (· < i)).card := by
    rw [restrictLayer_part]
    refine Finset.card_bij (fun j hj => ⟨j.val,
      lt_trans (Finset.mem_filter.mp hj).2 i.isLt⟩) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      have hcast : (⟨j.val, lt_trans hj.2 i.isLt⟩ : Fin n).castSucc = j := Fin.ext rfl
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hj.1⟩, hj.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨hj.1.2, hj.2⟩, Fin.ext rfl⟩
  rw [hcard1, hcard2]

theorem SortingNetwork.evalAt_restrictLastWire {n d : ℕ} (N : SortingNetwork (n + 1) d)
    (b : Fin n → Bool) (a : Fin (d + 1)) :
    N.evalAt (Fin.lastCases true b) a = Fin.lastCases true (N.restrictLastWire.evalAt b a) := by
  induction a using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [N.evalAt_succ, N.restrictLastWire.evalAt_succ, ih]
    ext j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact applyLayer_lastCases_last (N.layers i) _
    | cast k =>
      rw [Fin.lastCases_castSucc]
      exact applyLayer_lastCases_castSucc (N.layers i) _ k

theorem SortingNetwork.sorts_restrictLastWire {n d : ℕ} {N : SortingNetwork (n + 1) d}
    (hN : N.Sorts) : N.restrictLastWire.Sorts := by
  rw [SortingNetwork.zero_one_principle] at hN ⊢
  intro b i₁ i₂ hle
  have hmono := hN (Fin.lastCases true b) (Fin.castSucc_le_castSucc_iff.mpr hle)
  have hev := N.evalAt_restrictLastWire b (Fin.last d)
  change N.output (Fin.lastCases true b) i₁.castSucc ≤
    N.output (Fin.lastCases true b) i₂.castSucc at hmono
  simp only [SortingNetwork.output, hev, Fin.lastCases_castSucc] at hmono
  exact hmono

end RestrictLastWire

end CslibFrontier.Computability.Circuit
