/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SortingNetwork.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.SortingNetwork.ColumnSort
import CslibFrontier.Computability.Circuit.SortingNetwork.LowerBounds
import CslibFrontier.Computability.Circuit.SortingNetwork.TwoLayerCubes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `Θ(n^{2/3})` Minimal Arity Bounds for Depth-4 Sorting Networks

Combines comparator-layer coarsening, the coupled two-layer cube-stack game, the growing-branch
criterion, and 4-layer ColumnSort to establish that the minimal arity of a depth-4 sorting
network on `n` wires is `Θ(n^{2/3})`.

## Main results

* `exists_coarsen_between_t_and_3t`: merging small parts of a comparator layer into parts of
  size in `[t, 3 t]`.
* `depth4_lower_bound_large`, `depth4_lower_bound`: universal constant `c > 0` with
  `c * n^{2/3} ≤ N.arity` for every depth-4 sorting network `N`.
* `minArity_depth4_bounds`, `minArity_depth4_isTheta`: tight `minArity 4 n = Θ(n^{2/3})`
  characterization.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-! ### Coarsening the first layer -/

private noncomputable def mergeTwoParts {n : ℕ} (P : ComparatorLayer n)
    (A B : Finset (Fin n)) : ComparatorLayer n := by
  classical
  exact layerOfFun fun i : Fin n ↦ if P.part i = A ∨ P.part i = B then A ∪ B else P.part i

private theorem le_mergeTwoParts {n : ℕ} (P : ComparatorLayer n) (A B : Finset (Fin n)) :
    P ≤ mergeTwoParts P A B := by
  classical
  intro C hC
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hC
  refine ⟨(mergeTwoParts P A B).part i, (mergeTwoParts P A B).part_mem.mpr (Finset.mem_univ i), ?_⟩
  intro j hj
  rw [mergeTwoParts, mem_part_layerOfFun_iff]
  have hpi : P.part i = C := P.part_eq_of_mem hC hi
  have hpj : P.part j = C := P.part_eq_of_mem hC hj
  rw [hpi, hpj]

private theorem mergeTwoParts_parts {n : ℕ} (P : ComparatorLayer n)
    {A B : Finset (Fin n)} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (_hAB : A ≠ B) :
    (mergeTwoParts P A B).parts = insert (A ∪ B) ((P.parts.erase A).erase B) := by
  classical
  let f : Fin n → Finset (Fin n) := fun i ↦ if P.part i = A ∨ P.part i = B then A ∪ B else P.part i
  have hf_ne_union : ∀ C ∈ P.parts, C ≠ A → C ≠ B → C ≠ A ∪ B := by
    intro C hC hCA _ heq
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hA
    have haC : a ∈ C := by rw [heq]; exact Finset.mem_union_left B ha
    exact hCA (P.eq_of_mem_parts hC hA haC ha)
  have hpart_union : ∀ i ∈ A ∪ B, (mergeTwoParts P A B).part i = A ∪ B := by
    intro i hi
    have hfi : f i = A ∪ B := by
      dsimp only [f]
      rcases Finset.mem_union.mp hi with hiA | hiB
      · simp [P.part_eq_of_mem hA hiA]
      · simp [P.part_eq_of_mem hB hiB]
    ext j
    rw [mergeTwoParts, mem_part_layerOfFun_iff]
    change f j = f i ↔ j ∈ A ∪ B
    rw [hfi]
    constructor
    · intro hfj
      dsimp only [f] at hfj
      split_ifs at hfj with hor
      · rcases hor with h1 | h2
        · exact Finset.mem_union_left B (h1 ▸ P.mem_part_self.mpr (Finset.mem_univ j))
        · exact Finset.mem_union_right A (h2 ▸ P.mem_part_self.mpr (Finset.mem_univ j))
      · push Not at hor
        exact absurd hfj (hf_ne_union _ (P.part_mem.mpr (Finset.mem_univ j)) hor.1 hor.2)
    · intro hj
      dsimp only [f]
      rcases Finset.mem_union.mp hj with hjA | hjB
      · simp [P.part_eq_of_mem hA hjA]
      · simp [P.part_eq_of_mem hB hjB]
  have hpart_other : ∀ i : Fin n, i ∉ A ∪ B → (mergeTwoParts P A B).part i = P.part i := by
    intro i hi
    have hneA : P.part i ≠ A := fun h ↦
      hi (Finset.mem_union_left B (h ▸ P.mem_part_self.mpr (Finset.mem_univ i)))
    have hneB : P.part i ≠ B := fun h ↦
      hi (Finset.mem_union_right A (h ▸ P.mem_part_self.mpr (Finset.mem_univ i)))
    have hfi : f i = P.part i := by simp [f, hneA, hneB]
    ext j
    rw [mergeTwoParts, mem_part_layerOfFun_iff]
    change f j = f i ↔ j ∈ P.part i
    rw [hfi]
    constructor
    · intro hfj
      dsimp only [f] at hfj
      split_ifs at hfj with hor
      · exact absurd hfj.symm (hf_ne_union _ (P.part_mem.mpr (Finset.mem_univ i)) hneA hneB)
      · exact (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mpr hfj
    · intro hj
      have hpj : P.part j = P.part i :=
        (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mp hj
      simp [f, hpj, hneA, hneB]
  ext D
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hD
    obtain ⟨i, hi⟩ := (mergeTwoParts P A B).nonempty_of_mem_parts hD
    have hDeq : D = (mergeTwoParts P A B).part i :=
      ((mergeTwoParts P A B).part_eq_of_mem hD hi).symm
    by_cases hiAB : i ∈ A ∪ B
    · exact Or.inl (hDeq.trans (hpart_union i hiAB))
    · right
      rw [hDeq, hpart_other i hiAB]
      have hneA : P.part i ≠ A := fun h ↦
        hiAB (Finset.mem_union_left B (h ▸ P.mem_part_self.mpr (Finset.mem_univ i)))
      have hneB : P.part i ≠ B := fun h ↦
        hiAB (Finset.mem_union_right A (h ▸ P.mem_part_self.mpr (Finset.mem_univ i)))
      exact ⟨hneB, hneA, P.part_mem.mpr (Finset.mem_univ i)⟩
  · rintro (rfl | ⟨hDB, hDA, hD⟩)
    · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hA
      rw [← hpart_union a (Finset.mem_union_left B ha)]
      exact (mergeTwoParts P A B).part_mem.mpr (Finset.mem_univ a)
    · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hD
      have hiAB : i ∉ A ∪ B := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hiA | hiB
        · exact hDA (P.eq_of_mem_parts hD hA hi hiA)
        · exact hDB (P.eq_of_mem_parts hD hB hi hiB)
      have hpi : P.part i = D := P.part_eq_of_mem hD hi
      rw [← hpi, ← hpart_other i hiAB]
      exact (mergeTwoParts P A B).part_mem.mpr (Finset.mem_univ i)

private theorem mergeTwoParts_card_parts {n : ℕ} (P : ComparatorLayer n)
    {A B : Finset (Fin n)} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    (mergeTwoParts P A B).parts.card + 1 = P.parts.card := by
  classical
  rw [mergeTwoParts_parts P hA hB hAB]
  have hnotmem : A ∪ B ∉ (P.parts.erase A).erase B := by
    intro hmem
    simp only [Finset.mem_erase] at hmem
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hA
    exact hmem.2.1 (P.eq_of_mem_parts hmem.2.2 hA (Finset.mem_union_left B ha) ha)
  rw [Finset.card_insert_of_notMem hnotmem]
  have hB_in : B ∈ P.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have h1 := Finset.card_erase_add_one hB_in
  have h2 := Finset.card_erase_add_one hA
  omega

/-- **First-layer comparator merging**: Given a comparator layer on `n`
wires whose parts all have size at most `t` (with `0 < t` and `2 * t ≤ n`), there exists a coarser
layer `Q ≥ P` whose parts all have size between `t` and `3 * t`. -/
theorem exists_coarsen_between_t_and_3t {n t : ℕ} (P : ComparatorLayer n)
    (ht_pos : 0 < t) (h2t : 2 * t ≤ n) (hle : ∀ C ∈ P.parts, C.card ≤ t) :
    ∃ Q : ComparatorLayer n, P ≤ Q ∧ ∀ C ∈ Q.parts, t ≤ C.card ∧ C.card ≤ 3 * t := by
  classical
 -- Phase 1: repeatedly merge pairs of parts of size `< t`, keeping all parts `< 2 * t`.
  have hphase1 : ∀ k : ℕ, ∀ P₀ : ComparatorLayer n,
      P₀.parts.card = k → (∀ C ∈ P₀.parts, C.card < 2 * t) →
      ∃ P₁ : ComparatorLayer n, P₀ ≤ P₁ ∧
        (∀ C ∈ P₁.parts, C.card < 2 * t) ∧
        (P₁.parts.filter fun C ↦ C.card < t).card ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P₀ hk hlt2t
      let small := P₀.parts.filter fun C ↦ C.card < t
      by_cases h1 : small.card ≤ 1
      · exact ⟨P₀, le_rfl, hlt2t, h1⟩
      · obtain ⟨A, hA_s, B, hB_s, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < small.card)
        rw [Finset.mem_filter] at hA_s hB_s
        let P' := mergeTwoParts P₀ A B
        have hcard' : P'.parts.card < k := by
          have := mergeTwoParts_card_parts P₀ hA_s.1 hB_s.1 hAB
          change (mergeTwoParts P₀ A B).parts.card < k
          omega
        have hlt2t' : ∀ C ∈ P'.parts, C.card < 2 * t := by
          intro C hC
          rw [mergeTwoParts_parts P₀ hA_s.1 hB_s.1 hAB, Finset.mem_insert,
            Finset.mem_erase, Finset.mem_erase] at hC
          rcases hC with rfl | ⟨_, _, hC0⟩
          · have hdisj : Disjoint A B := P₀.supIndep.pairwiseDisjoint hA_s.1 hB_s.1 hAB
            rw [Finset.card_union_of_disjoint hdisj]
            omega
          · exact hlt2t C hC0
        obtain ⟨P₁, hP'P₁, h1_2t, h1_sm⟩ := ih P'.parts.card hcard' P' rfl hlt2t'
        exact ⟨P₁, (le_mergeTwoParts P₀ A B).trans hP'P₁, h1_2t, h1_sm⟩
  obtain ⟨P₁, hPP₁, hP₁_2t, hP₁_sm⟩ :=
    hphase1 P.parts.card P rfl (fun C hC ↦ by have := hle C hC; omega)
  let small := P₁.parts.filter fun C ↦ C.card < t
  by_cases hemp : small = ∅
  · refine ⟨P₁, hPP₁, fun C hC ↦ ?_⟩
    have hnot : C ∉ small := by rw [hemp]; simp
    have hge : t ≤ C.card := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hC, not_le.mp hlt⟩)
    exact ⟨hge, by have := hP₁_2t C hC; omega⟩
  · obtain ⟨A, hA_s⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    rw [Finset.mem_filter] at hA_s
 -- There must exist another part `B ≠ A` since `n ≥ 2 * t > A.card`.
    have hexB : ∃ B ∈ P₁.parts, B ≠ A := by
      by_contra hno
      push Not at hno
      have hparts_eq : P₁.parts = {A} := by
        ext C
        simp only [Finset.mem_singleton]
        exact ⟨fun hC ↦ hno C hC, fun hC ↦ hC ▸ hA_s.1⟩
      have hsum := P₁.sum_card_parts
      rw [hparts_eq, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    obtain ⟨B, hB, hBA⟩ := hexB
    have hB_ge : t ≤ B.card := by
      by_contra hlt
      have hB_s : B ∈ small := Finset.mem_filter.mpr ⟨hB, not_le.mp hlt⟩
      exact hBA (Finset.card_le_one.mp hP₁_sm B hB_s A (Finset.mem_filter.mpr hA_s))
    refine ⟨mergeTwoParts P₁ A B, hPP₁.trans (le_mergeTwoParts P₁ A B), fun C hC ↦ ?_⟩
    rw [mergeTwoParts_parts P₁ hA_s.1 hB hBA.symm, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_erase] at hC
    rcases hC with rfl | ⟨_, hCA, hC₁⟩
    · have hdisj : Disjoint A B := P₁.supIndep.pairwiseDisjoint hA_s.1 hB hBA.symm
      rw [Finset.card_union_of_disjoint hdisj]
      have hB2 := hP₁_2t B hB
      omega
    · have hC_ge : t ≤ C.card := by
        by_contra hlt
        have hC_s : C ∈ small := Finset.mem_filter.mpr ⟨hC₁, not_le.mp hlt⟩
        exact hCA (Finset.card_le_one.mp hP₁_sm C hC_s A (Finset.mem_filter.mpr hA_s))
      have hC2 := hP₁_2t C hC₁
      omega

/-! ### Helper for reverse-sorted erasure of a maximum element -/

private theorem reverse_sort_eq_cons_erase {n : ℕ} (S : Finset (Fin n)) {bmax : Fin n}
    (hbmax : bmax ∈ S) (hmax : ∀ x ∈ S, x ≤ bmax) :
    (S.sort (· ≤ ·)).reverse = bmax :: ((S.erase bmax).sort (· ≤ ·)).reverse := by
  have hsort_eq : S.sort (· ≤ ·) = (S.erase bmax).sort (· ≤ ·) ++ [bmax] := by
    have hperm : (S.sort (· ≤ ·)).Perm ((S.erase bmax).sort (· ≤ ·) ++ [bmax]) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
      · intro x
        simp only [Finset.mem_sort, List.mem_append, List.mem_singleton, Finset.mem_erase]
        by_cases hxb : x = bmax
        · subst hxb; simp [hbmax]
        · simp [hxb]
      · rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [Finset.mem_sort, Finset.mem_erase] at hx
        simp only [List.mem_singleton] at hy
        subst hy; exact hx.1
    have hpair : ((S.erase bmax).sort (· ≤ ·) ++ [bmax]).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      simp only [Finset.mem_sort, Finset.mem_erase] at hx
      simp only [List.mem_singleton] at hy
      subst hy; exact hmax x hx.2
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hpair hperm
  rw [hsort_eq, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem reverse_sort_head?_eq {n : ℕ} (S : Finset (Fin n)) {bmax : Fin n}
    (hbmax : bmax ∈ S) (hmax : ∀ x ∈ S, x ≤ bmax) :
    ((S.sort (· ≤ ·)).reverse).head? = some bmax := by
  rw [reverse_sort_eq_cons_erase S hbmax hmax, List.head?_cons]

/-! ### Depth-4 lower bound -/

private theorem evalArray_all_false {n d : ℕ} (N : ComparatorNetwork n d)
    (a : Fin (d + 1)) (b : Fin n) : N.evalArray (fun _ ↦ false) a b = false := by
  induction a using Fin.induction generalizing b with
  | zero => simp
  | succ k ih =>
    rw [ComparatorNetwork.evalArray_succ, applyLayer_bool_eq_false_iff_rank]
    have hall :
        (((N.layers k).part b).filter fun x ↦ N.evalArray (fun _ ↦ false) k.castSucc x = false) =
          (N.layers k).part b :=
      Finset.filter_true_of_mem fun x _ ↦ ih x
    rw [hall]
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hm : b ∈ ((N.layers k).part b).filter fun x ↦ x < b := by
      rw [heq]; exact (N.layers k).mem_part_self.mpr (Finset.mem_univ b)
    exact lt_irrefl b (Finset.mem_filter.mp hm).2

private theorem depth4_last_layer_contradiction {n t l : ℕ}
    (N : ComparatorNetwork n 4) (hN : N.IsSorting)
    (ht_pos : 0 < t) (hl_ge2 : 2 ≤ l) (h2t_le_n : 2 * t ≤ n) (h2l_le_t : 2 * l ≤ t)
    (h0_le : layerArity (N.layers 0) ≤ t)
    (h1_le : layerArity (N.layers 1) ≤ t)
    (h2_le : layerArity (N.layers 2) ≤ t)
    (h3_le : layerArity (N.layers 3) ≤ t)
    (h30l : ∀ m : ℕ, n ≤ 3 * t * m → 30 * l < m)
    (hexp : ∀ m : ℕ, 0 < m → t * m ≤ n → (n : ℝ) * Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) < 1)
    (h2t_T : ∀ m : ℕ, n ≤ 3 * t * m → 2 * t ≤ ((m + 1) / 2) * (l - 1)) :
    False := by
  classical
 -- Step 1: Coarsen layer 0 so every part has size in `[t, 3 * t]`.
  obtain ⟨Q, hQ_ge, hQ_bounds⟩ :=
    exists_coarsen_between_t_and_3t (N.layers 0) ht_pos h2t_le_n
      (fun C hC ↦ (card_le_layerArity hC).trans h0_le)
  let N' := N.replaceFirstLayer Q
  have hN' : N'.IsSorting := N.replaceFirstLayer_isSorting hN hQ_ge
  let P0 := N'.layers 0
  let P1 := N'.layers 1
  let P2 := N'.layers 2
  have hP0_eq : P0 = Q := N.replaceFirstLayer_layers_zero Q
  have hP1_eq : P1 = N.layers 1 := N.replaceFirstLayer_layers_succ Q 0
  have hP2_eq : P2 = N.layers 2 := N.replaceFirstLayer_layers_succ Q 1
  have hP3_eq : N'.layers 3 = N.layers 3 := N.replaceFirstLayer_layers_succ Q 2
  have h1eval : ∀ x : Fin n → Bool, N'.evalArray x 1 = applyLayer P0 x := fun x ↦ by
    change N'.evalArray x (0 : Fin 4).succ = applyLayer P0 x
    rw [ComparatorNetwork.evalArray_succ, Fin.castSucc_zero, ComparatorNetwork.evalArray_zero]
  have h2eval : ∀ x : Fin n → Bool, N'.evalArray x 2 = applyLayer P1 (N'.evalArray x 1) :=
    fun x ↦ by
      change N'.evalArray x (1 : Fin 4).succ = applyLayer P1 (N'.evalArray x (1 : Fin 4).castSucc)
      exact N'.evalArray_succ x 1
  let m := P0.parts.card
  let a := P1.parts.card
  let eP0 : Fin m ≃ P0.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe P0.parts)).symm
  let eP1 : Fin a ≃ P1.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe P1.parts)).symm
  let labelOf : Fin n → Fin a := fun b ↦
    eP1.symm ⟨P1.part b, P1.part_mem.mpr (Finset.mem_univ b)⟩
  let colorOf : Fin n → Finset (Fin n) := fun b ↦ P2.part b
  have hlabelOf_iff : ∀ (b : Fin n) (i : Fin a), labelOf b = i ↔ b ∈ (eP1 i).1 := by
    intro b i
    constructor
    · intro h
      have h1 : (⟨P1.part b, P1.part_mem.mpr (Finset.mem_univ b)⟩ : P1.parts) = eP1 i :=
        eP1.symm.injective (by simpa [labelOf] using h)
      have h2 : P1.part b = (eP1 i).1 := congrArg Subtype.val h1
      rw [← h2]
      exact P1.mem_part_self.mpr (Finset.mem_univ b)
    · intro hb
      have h2 : P1.part b = (eP1 i).1 := P1.part_eq_of_mem (eP1 i).2 hb
      have h1 : (⟨P1.part b, P1.part_mem.mpr (Finset.mem_univ b)⟩ : P1.parts) = eP1 i :=
        Subtype.ext h2
      dsimp only [labelOf]
      rw [h1, eP1.symm_apply_apply]
 -- Define the coupled two-layer configuration for any Boolean input `x`.
  let cfgOf : (Fin n → Bool) → TwoLayerCubesConfig m a (Finset (Fin n)) := fun x ↦
    { left := fun j ↦
        (((eP0 j).1.filter fun b ↦ N'.evalArray x 1 b = false).sort (· ≤ ·)).reverse.map labelOf
      right := fun i ↦
        (((eP1 i).1.filter fun b ↦ N'.evalArray x 2 b = false).sort (· ≤ ·)).reverse.map colorOf }
  let cfg₀ := cfgOf (fun _ ↦ false)
  have hcfg₀_left_eq : ∀ j : Fin m,
      cfg₀.left j = ((eP0 j).1.sort (· ≤ ·)).reverse.map labelOf := by
    intro j
    dsimp only [cfg₀, cfgOf]
    have hfilt : ((eP0 j).1.filter fun b ↦ N'.evalArray (fun _ ↦ false) 1 b = false) =
        (eP0 j).1 := Finset.filter_true_of_mem fun b _ ↦ evalArray_all_false N' 1 b
    rw [hfilt]
  have hcfg₀_right_eq : ∀ i : Fin a,
      cfg₀.right i = ((eP1 i).1.sort (· ≤ ·)).reverse.map colorOf := by
    intro i
    dsimp only [cfg₀, cfgOf]
    have hfilt : ((eP1 i).1.filter fun b ↦ N'.evalArray (fun _ ↦ false) 2 b = false) =
        (eP1 i).1 := Finset.filter_true_of_mem fun b _ ↦ evalArray_all_false N' 2 b
    rw [hfilt]
  have hleft_len : ∀ j : Fin m, (cfg₀.left j).length = (eP0 j).1.card := by
    intro j
    rw [hcfg₀_left_eq j, List.length_map, List.length_reverse, Finset.length_sort]
  have hright_len : ∀ i : Fin a, (cfg₀.right i).length = (eP1 i).1.card := by
    intro i
    rw [hcfg₀_right_eq i, List.length_map, List.length_reverse, Finset.length_sort]
  have hlen_bounds : ∀ j : Fin m, t ≤ (cfg₀.left j).length ∧ (cfg₀.left j).length ≤ 3 * t := by
    intro j
    rw [hleft_len j]
    exact hQ_bounds (eP0 j).1 (hP0_eq ▸ (eP0 j).2)
  have hsum_left : ∑ j : Fin m, (cfg₀.left j).length = n := by
    simp_rw [hleft_len]
    have hbij : ∑ j : Fin m, (eP0 j).1.card = ∑ C ∈ P0.parts, C.card := by
      rw [← Finset.sum_attach P0.parts (fun C ↦ C.card)]
      exact Fintype.sum_equiv eP0 (fun j ↦ (eP0 j).1.card) (fun C ↦ C.1.card) (fun _ ↦ rfl)
    rw [hbij, P0.sum_card_parts, Finset.card_univ, Fintype.card_fin]
  have hm_bounds : t * m ≤ n ∧ n ≤ 3 * t * m := by
    constructor
    · calc t * m = ∑ _j : Fin m, t := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin m, (cfg₀.left j).length := Finset.sum_le_sum fun j _ ↦ (hlen_bounds j).1
        _ = n := hsum_left
    · calc n = ∑ j : Fin m, (cfg₀.left j).length := hsum_left.symm
        _ ≤ ∑ _j : Fin m, (3 * t) := Finset.sum_le_sum fun j _ ↦ (hlen_bounds j).2
        _ = 3 * t * m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hcount_list_map : ∀ {β : Type} [DecidableEq β] (S : Finset (Fin n)) (f : Fin n → β) (y : β),
      ((S.sort (· ≤ ·)).reverse.map f).count y = (S.filter fun b ↦ f b = y).card := by
    intro β _ S f y
    rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_reverse,
      List.length_reverse]
    have hperm : ((S.sort (· ≤ ·)).filter fun b ↦ decide (f b = y)).Perm
        ((S.filter fun b ↦ f b = y).sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup ((Finset.sort_nodup S (· ≤ ·)).filter _)
        (Finset.sort_nodup _ (· ≤ ·))]
      intro b
      simp
    have hlen_eq : ((S.sort (· ≤ ·)).filter fun b ↦ decide (f b = y)).length =
        (S.filter fun b ↦ f b = y).card := by
      rw [hperm.length_eq, Finset.length_sort]
    convert hlen_eq using 2
    congr 1
  have hM₀ : cfg₀.IsMatched := by
    rw [TwoLayerCubesConfig.isMatched_iff]
    intro i
    rw [hright_len i]
    have hsum_cnt : ∑ j : Fin m, (cfg₀.left j).count i =
        ∑ C ∈ P0.parts, (C.filter fun b ↦ labelOf b = i).card := by
      have hstep : ∀ j : Fin m, (cfg₀.left j).count i =
          ((eP0 j).1.filter fun b ↦ labelOf b = i).card := fun j ↦ by
        rw [hcfg₀_left_eq j]
        exact hcount_list_map (eP0 j).1 labelOf i
      simp_rw [hstep]
      rw [← Finset.sum_attach P0.parts (fun C ↦ (C.filter fun b ↦ labelOf b = i).card)]
      exact Fintype.sum_equiv eP0 _ _ (fun _ ↦ rfl)
    rw [hsum_cnt]
    have hbi : (eP1 i).1 = P0.parts.biUnion fun C ↦ C.filter fun b ↦ labelOf b = i := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hb
        exact ⟨P0.part b, P0.part_mem.mpr (Finset.mem_univ b),
          P0.mem_part_self.mpr (Finset.mem_univ b), (hlabelOf_iff b i).mpr hb⟩
      · rintro ⟨_, _, _, hlab⟩
        exact (hlabelOf_iff b i).mp hlab
    rw [hbi, Finset.card_biUnion]
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rw [Finset.mem_filter] at hb₁ hb₂
    exact hne (P0.eq_of_mem_parts hC₁ hC₂ hb₁.1 hb₂.1)
  have hcount_le : ∀ i : Fin a, ∑ j : Fin m, (cfg₀.left j).count i ≤ t := by
    intro i
    rw [← (TwoLayerCubesConfig.isMatched_iff _).mp hM₀ i, hright_len i]
    exact (card_le_layerArity (eP1 i).2).trans (hP1_eq ▸ h1_le)
  have hcol₀ : ∀ D : Finset (Fin n), cfg₀.colorCount D ≤ t := by
    intro D
    rw [TwoLayerCubesConfig.colorCount_eq_sum]
    have hstep : ∀ i : Fin a, (cfg₀.right i).count D =
        ((eP1 i).1.filter fun b ↦ colorOf b = D).card := fun i ↦ by
      rw [hcfg₀_right_eq i]
      exact hcount_list_map (eP1 i).1 colorOf D
    simp_rw [hstep]
    have hbij : ∑ i : Fin a, ((eP1 i).1.filter fun b ↦ colorOf b = D).card =
        ∑ C ∈ P1.parts, (C.filter fun b ↦ colorOf b = D).card := by
      rw [← Finset.sum_attach P1.parts (fun C ↦ (C.filter fun b ↦ colorOf b = D).card)]
      exact Fintype.sum_equiv eP1 _ _ (fun _ ↦ rfl)
    rw [hbij]
    have hbi : (Finset.univ.filter fun b : Fin n ↦ colorOf b = D) =
        P1.parts.biUnion fun C ↦ C.filter fun b ↦ colorOf b = D := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨P1.part b, P1.part_mem.mpr (Finset.mem_univ b),
        P1.mem_part_self.mpr (Finset.mem_univ b), h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
    rw [← Finset.card_biUnion, ← hbi]
    · by_cases hD : D ∈ P2.parts
      · have hsub : (Finset.univ.filter fun b : Fin n ↦ colorOf b = D) ⊆ D := by
          intro b hb
          rw [Finset.mem_filter] at hb
          have : P2.part b = D := hb.2
          rw [← this]
          exact P2.mem_part_self.mpr (Finset.mem_univ b)
        exact (Finset.card_le_card hsub).trans ((card_le_layerArity hD).trans (hP2_eq ▸ h2_le))
      · have hemp : (Finset.univ.filter fun b : Fin n ↦ colorOf b = D) = ∅ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro heq
          exact hD (heq ▸ P2.part_mem.mpr (Finset.mem_univ b))
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le t
    · intro C₁ hC₁ C₂ hC₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      rw [Finset.mem_filter] at hb₁ hb₂
      exact hne (P1.eq_of_mem_parts hC₁ hC₂ hb₁.1 hb₂.1)
 -- Step 2: Apply `exists_good_substacks` and `twoLayerCubes_greedy_walk`.
  have h30l_m : 30 * l < m := h30l m hm_bounds.2
  have hm_pos : 0 < m := by omega
  have hexp_m : ((∑ j : Fin m, (cfg₀.left j).length : ℕ) : ℝ) *
      Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) < 1 := by
    rw [hsum_left]
    exact hexp m hm_pos hm_bounds.1
  obtain ⟨u, hgood⟩ := exists_good_substacks cfg₀.left ht_pos (by omega) h2l_le_t
    (fun j ↦ (hlen_bounds j).1) hcount_le h30l_m hexp_m
  obtain ⟨L, T, s, w, hw, hw0, hT_ge, hsT_le, hge2⟩ :=
    twoLayerCubes_greedy_walk cfg₀ hm_pos hl_ge2 hM₀ hcol₀
      (fun j ↦ by have := (hlen_bounds j).1; omega) u hgood
  have h2t_le_T : 2 * t ≤ T := (h2t_T m hm_bounds.2).trans hT_ge
 -- Step 3: Lift the walk `w` to a growing branch on `N'`.
  have hlift_step : ∀ (x : Fin n → Bool) (j : Fin m), (cfgOf x).left j ≠ [] →
      ∃ u_in : Fin n, x u_in = false ∧ cfgOf (Function.update x u_in true) = (cfgOf x).pop j := by
    intro x j hne
    set S1 := (eP0 j).1.filter fun b ↦ N'.evalArray x 1 b = false
    have hS1_ne : S1.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne
      change ((S1.sort (· ≤ ·)).reverse.map labelOf) = []
      rw [hemp]; simp
    have hcard_in : 0 < ((eP0 j).1.filter fun b ↦ x b = false).card := by
      have heq_c := applyLayer_bool_card_false_part P0 x (eP0 j).2
      have hfeq : S1 = ((eP0 j).1.filter fun b ↦ applyLayer P0 x b = false) := by
        ext b; simp [S1, h1eval]
      rw [← hfeq] at heq_c
      rw [← heq_c]
      exact Finset.card_pos.mpr hS1_ne
    obtain ⟨u_in, hu_mem⟩ := Finset.card_pos.mp hcard_in
    rw [Finset.mem_filter] at hu_mem
    obtain ⟨bmax, hbmax_part, hbmax0, hbmax_max, hbmax_upd⟩ :=
      applyLayer_bool_update_true P0 x hu_mem.2
    rw [P0.part_eq_of_mem (eP0 j).2 hu_mem.1] at hbmax_part hbmax_max
    let x' := Function.update x u_in true
    have h1new : N'.evalArray x' 1 = Function.update (N'.evalArray x 1) bmax true := by
      funext b
      rw [h1eval, hbmax_upd]
      by_cases hbb : b = bmax
      · subst hbb; simp
      · simp [hbb, h1eval]
    have hbmax_S1 : bmax ∈ S1 :=
      Finset.mem_filter.mpr ⟨hbmax_part, by rw [h1eval]; exact hbmax0⟩
    have hbmax_ge1 : ∀ b ∈ S1, b ≤ bmax := fun b hb ↦ by
      rw [Finset.mem_filter] at hb
      exact hbmax_max b hb.1 (by rw [← h1eval]; exact hb.2)
    have hrev1 : (S1.sort (· ≤ ·)).reverse = bmax :: ((S1.erase bmax).sort (· ≤ ·)).reverse :=
      reverse_sort_eq_cons_erase S1 hbmax_S1 hbmax_ge1
    let i_top := labelOf bmax
    have hleft_cons : (cfgOf x).left j =
        i_top :: (((S1.erase bmax).sort (· ≤ ·)).reverse.map labelOf) := by
      change ((S1.sort (· ≤ ·)).reverse.map labelOf) = _
      rw [hrev1, List.map_cons]
 -- Now propagate the single 0 → 1 flip at `bmax` across layer 1 (`P1`).
    have hbmax_in_1 : N'.evalArray x 1 bmax = false := by rw [h1eval]; exact hbmax0
    obtain ⟨cmax, hcmax_part, hcmax0, hcmax_max, hcmax_upd⟩ :=
      applyLayer_bool_update_true P1 (N'.evalArray x 1) hbmax_in_1
    have hpart_bmax : P1.part bmax = (eP1 i_top).1 :=
      P1.part_eq_of_mem (eP1 i_top).2 ((hlabelOf_iff bmax i_top).mp rfl)
    rw [hpart_bmax] at hcmax_part hcmax_max
    have h2new : N'.evalArray x' 2 = Function.update (N'.evalArray x 2) cmax true := by
      funext c
      rw [h2eval, h1new, hcmax_upd]
      by_cases hcc : c = cmax
      · subst hcc; simp
      · simp [hcc, h2eval]
    refine ⟨u_in, hu_mem.2, TwoLayerCubesConfig.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)⟩
    · rw [TwoLayerCubesConfig.pop_left_eq]
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self, hleft_cons, List.tail_cons]
        have hS1_new : ((eP0 k).1.filter fun b ↦ N'.evalArray x' 1 b = false) = S1.erase bmax := by
          ext b
          simp only [S1, Finset.mem_filter, Finset.mem_erase, h1new]
          by_cases hbb : b = bmax
          · subst hbb; simp
          · simp [hbb]
        change (((eP0 k).1.filter fun b ↦ N'.evalArray x' 1 b = false).sort (· ≤ ·)).reverse.map
          labelOf = _
        rw [hS1_new]
      · rw [Function.update_of_ne hkj]
        have hS1_same :
            ((eP0 k).1.filter fun b ↦ N'.evalArray x' 1 b = false) =
              ((eP0 k).1.filter fun b ↦ N'.evalArray x 1 b = false) := by
          ext b
          simp only [Finset.mem_filter, h1new]
          by_cases hbk : b ∈ (eP0 k).1
          · have hne_b : b ≠ bmax := by
              intro heq; subst heq
              exact hkj (eP0.injective (Subtype.ext
                (P0.eq_of_mem_parts (eP0 k).2 (eP0 j).2 hbk hbmax_part)))
            simp [hbk, hne_b]
          · simp [hbk]
        change (((eP0 k).1.filter fun b ↦ N'.evalArray x' 1 b = false).sort (· ≤ ·)).reverse.map
          labelOf = _
        rw [hS1_same]
    · rw [TwoLayerCubesConfig.pop_right_of_cons _ hleft_cons]
      by_cases hki : k = i_top
      · subst hki
        rw [Function.update_self]
        set S2 := (eP1 i_top).1.filter fun c ↦ N'.evalArray x 2 c = false
        have hcmax_S2 : cmax ∈ S2 :=
          Finset.mem_filter.mpr ⟨hcmax_part, by rw [h2eval]; exact hcmax0⟩
        have hcmax_ge2 : ∀ c ∈ S2, c ≤ cmax := fun c hc ↦ by
          rw [Finset.mem_filter] at hc
          exact hcmax_max c hc.1 (by rw [← h2eval]; exact hc.2)
        have hrev2 : (S2.sort (· ≤ ·)).reverse =
            cmax :: ((S2.erase cmax).sort (· ≤ ·)).reverse :=
          reverse_sort_eq_cons_erase S2 hcmax_S2 hcmax_ge2
        have hS2_new :
            ((eP1 i_top).1.filter fun c ↦ N'.evalArray x' 2 c = false) = S2.erase cmax := by
          ext c
          simp only [S2, Finset.mem_filter, Finset.mem_erase, h2new]
          by_cases hcc : c = cmax
          · subst hcc; simp
          · simp [hcc]
        change (((eP1 i_top).1.filter fun c ↦ N'.evalArray x' 2 c = false).sort
          (· ≤ ·)).reverse.map colorOf = (((S2.sort (· ≤ ·)).reverse.map colorOf)).tail
        rw [hS2_new, hrev2, List.map_cons, List.tail_cons]
      · rw [Function.update_of_ne hki]
        have hS2_same :
            ((eP1 k).1.filter fun c ↦ N'.evalArray x' 2 c = false) =
              ((eP1 k).1.filter fun c ↦ N'.evalArray x 2 c = false) := by
          ext c
          simp only [Finset.mem_filter, h2new]
          by_cases hck : c ∈ (eP1 k).1
          · have hne_c : c ≠ cmax := by
              intro heq; subst heq
              exact hki (eP1.injective (Subtype.ext
                (P1.eq_of_mem_parts (eP1 k).2 (eP1 i_top).2 hck hcmax_part)))
            simp [hck, hne_c]
          · simp [hck]
        change (((eP1 k).1.filter fun c ↦ N'.evalArray x' 2 c = false).sort (· ≤ ·)).reverse.map
          colorOf = _
        rw [hS2_same]
  have hlift : ∃ xs : Fin (L + 1) → Fin n → Bool,
      IsGrowingBranch xs ∧ ∀ r : Fin (L + 1), cfgOf (xs r) = w r := by
    have hrec : ∀ K : ℕ, ∀ walk : Fin (K + 1) → TwoLayerCubesConfig m a (Finset (Fin n)),
        IsTwoLayerWalk walk → walk 0 = cfg₀ →
        ∃ xs : Fin (K + 1) → Fin n → Bool,
          IsGrowingBranch xs ∧ ∀ r : Fin (K + 1), cfgOf (xs r) = walk r := by
      intro K
      induction K with
      | zero =>
        intro walk _ hw0'
        refine ⟨fun _ _ ↦ false, (isGrowingBranch_iff _).mpr fun _ h ↦ absurd h (by omega), ?_⟩
        intro r
        have hr0 : r = 0 := Fin.ext (by omega)
        subst hr0
        exact hw0'.symm
      | succ K ih =>
        intro walk hwalk hw0'
        have hpref : IsTwoLayerWalk (fun r : Fin (K + 1) ↦ walk r.castSucc) :=
          (isTwoLayerWalk_iff _).mpr fun r hr ↦ (isTwoLayerWalk_iff walk).mp hwalk r (by omega)
        obtain ⟨xs_prev, hbr_prev, hinv_prev⟩ := ih (fun r ↦ walk r.castSucc) hpref hw0'
        obtain ⟨j, hjne, hpop⟩ := (isTwoLayerWalk_iff walk).mp hwalk K (Nat.lt_succ_self K)
        let x_last := xs_prev (Fin.last K)
        have hne_x : (cfgOf x_last).left j ≠ [] := by
          rw [hinv_prev (Fin.last K)]; exact hjne
        obtain ⟨u_in, hu0, hcfg_upd⟩ := hlift_step x_last j hne_x
        let x_new := Function.update x_last u_in true
        let xs : Fin (K + 2) → Fin n → Bool := Fin.snoc xs_prev x_new
        refine ⟨xs, ?_, ?_⟩
        · rw [isGrowingBranch_iff]
          intro r hr
          by_cases hrK : r < K
          · obtain ⟨q, hq0, hqupd⟩ := (isGrowingBranch_iff xs_prev).mp hbr_prev r (by omega)
            have h1 : xs ⟨r, by omega⟩ = xs_prev ⟨r, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev ⟨r, by omega⟩
            have h2 : xs ⟨r + 1, by omega⟩ = xs_prev ⟨r + 1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev ⟨r + 1, by omega⟩
            exact ⟨q, h1 ▸ hq0, by rw [h1, h2]; exact hqupd⟩
          · have h1 : xs ⟨r, by omega⟩ = x_last := by
              have hidx : (⟨r, by omega⟩ : Fin (K + 2)) = (Fin.last K).castSucc :=
                Fin.ext (by simp; omega)
              rw [hidx]
              exact Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev (Fin.last K)
            have h2 : xs ⟨r + 1, by omega⟩ = x_new := by
              have hidx : (⟨r + 1, by omega⟩ : Fin (K + 2)) = Fin.last (K + 1) :=
                Fin.ext (by simp; omega)
              rw [hidx]
              exact Fin.snoc_last (α := fun _ ↦ Fin n → Bool) x_new xs_prev
            exact ⟨u_in, h1 ▸ hu0, by rw [h1, h2]⟩
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · have hxs_last : xs (Fin.last (K + 1)) = x_new :=
              Fin.snoc_last (α := fun _ ↦ Fin n → Bool) x_new xs_prev
            rw [hxs_last, hcfg_upd, hinv_prev (Fin.last K)]
            exact hpop.symm
          · intro r'
            have hxs_r : xs r'.castSucc = xs_prev r' :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev r'
            rw [hxs_r]
            exact hinv_prev r'
    exact hrec L w hw hw0
  obtain ⟨xs, hbranch_full, hinv⟩ := hlift
 -- Step 4: Extract a growing branch of length `k - 1 = t` (`k = t + 1`) on
 -- indices `s + t.. s + 2t - 1`.
  let k_target := t + 1
  let ys : Fin (k_target - 1) → Fin n → Bool := fun r ↦ xs ⟨s + t + r.val, by omega⟩
  have hbranch_ys : IsGrowingBranch ys := by
    rw [isGrowingBranch_iff]
    intro r hr
    obtain ⟨q, hq0, hqupd⟩ := (isGrowingBranch_iff xs).mp hbranch_full (s + t + r) (by omega)
    refine ⟨q, hq0, ?_⟩
    have hidx : (⟨s + t + (r + 1), by omega⟩ : Fin (L + 1)) = ⟨s + t + r + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    change xs ⟨s + t + (r + 1), by omega⟩ = Function.update (xs ⟨s + t + r, by omega⟩) q true
    rw [hidx]
    exact hqupd
  have hacc_of_color : ∀ (x : Fin n → Bool) (D : Finset (Fin n)),
      D ∈ (cfgOf x).accessibleColors →
      D ∈ P2.parts ∧ ∃ d' ∈ D, N'.HasAccess x (Fin.last 3).castSucc d' := by
    intro x D hD
    obtain ⟨j, i, hacc_g⟩ := ((cfgOf x).mem_accessibleColors_iff D).mp hD
    obtain ⟨hlj, hri⟩ := (TwoLayerCubesConfig.givesAccess_iff _ _ _ _).mp hacc_g
    set S1 := (eP0 j).1.filter fun b ↦ N'.evalArray x 1 b = false
    have hS1_ne : S1.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      change ((S1.sort (· ≤ ·)).reverse.map labelOf).head? = some i at hlj
      rw [hemp] at hlj; simp at hlj
    have hcard_in : 0 < ((eP0 j).1.filter fun b ↦ x b = false).card := by
      have heq_c := applyLayer_bool_card_false_part P0 x (eP0 j).2
      have hfeq : S1 = ((eP0 j).1.filter fun b ↦ applyLayer P0 x b = false) := by
        ext b; simp [S1, h1eval]
      rw [← hfeq] at heq_c
      rw [← heq_c]
      exact Finset.card_pos.mpr hS1_ne
    obtain ⟨u_in, hu_mem⟩ := Finset.card_pos.mp hcard_in
    rw [Finset.mem_filter] at hu_mem
    obtain ⟨bmax, hbmax_part, hbmax0, hbmax_max, hbmax_upd⟩ :=
      applyLayer_bool_update_true P0 x hu_mem.2
    rw [P0.part_eq_of_mem (eP0 j).2 hu_mem.1] at hbmax_part hbmax_max
    have hbmax_S1 : bmax ∈ S1 :=
      Finset.mem_filter.mpr ⟨hbmax_part, by rw [h1eval]; exact hbmax0⟩
    have hbmax_ge1 : ∀ b ∈ S1, b ≤ bmax := fun b hb ↦ by
      rw [Finset.mem_filter] at hb
      exact hbmax_max b hb.1 (by rw [← h1eval]; exact hb.2)
    have hhead1 : ((S1.sort (· ≤ ·)).reverse).head? = some bmax :=
      reverse_sort_head?_eq S1 hbmax_S1 hbmax_ge1
    have hlab_bmax : labelOf bmax = i := by
      change ((S1.sort (· ≤ ·)).reverse.map labelOf).head? = some i at hlj
      rw [List.head?_map, hhead1] at hlj
      simpa using hlj
    have hbmax_in_1 : N'.evalArray x 1 bmax = false := by rw [h1eval]; exact hbmax0
    obtain ⟨cmax, hcmax_part, hcmax0, hcmax_max, hcmax_upd⟩ :=
      applyLayer_bool_update_true P1 (N'.evalArray x 1) hbmax_in_1
    have hpart_bmax : P1.part bmax = (eP1 i).1 :=
      P1.part_eq_of_mem (eP1 i).2 ((hlabelOf_iff bmax i).mp hlab_bmax)
    rw [hpart_bmax] at hcmax_part hcmax_max
    set S2 := (eP1 i).1.filter fun c ↦ N'.evalArray x 2 c = false
    have hcmax_S2 : cmax ∈ S2 :=
      Finset.mem_filter.mpr ⟨hcmax_part, by rw [h2eval]; exact hcmax0⟩
    have hcmax_ge2 : ∀ c ∈ S2, c ≤ cmax := fun c hc ↦ by
      rw [Finset.mem_filter] at hc
      exact hcmax_max c hc.1 (by rw [← h2eval]; exact hc.2)
    have hhead2 : ((S2.sort (· ≤ ·)).reverse).head? = some cmax :=
      reverse_sort_head?_eq S2 hcmax_S2 hcmax_ge2
    have hcol_cmax : P2.part cmax = D := by
      change ((S2.sort (· ≤ ·)).reverse.map colorOf).head? = some D at hri
      rw [List.head?_map, hhead2] at hri
      simpa [colorOf] using hri
    have hD_mem : D ∈ P2.parts := hcol_cmax ▸ P2.part_mem.mpr (Finset.mem_univ cmax)
    have h1new : N'.evalArray (Function.update x u_in true) 1 =
        Function.update (N'.evalArray x 1) bmax true := by
      funext b
      rw [h1eval, hbmax_upd]
      by_cases hbb : b = bmax
      · subst hbb; simp
      · simp [hbb, h1eval]
    have hacc2 : N'.HasAccess x (2 : Fin 4).castSucc cmax := by
      rw [ComparatorNetwork.hasAccess_iff]
      have h2eq : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
      rw [h2eq, h2eval]
      refine ⟨hcmax0, u_in, hu_mem.2, ?_⟩
      rw [h2eval, h1new, hcmax_upd, Function.update_self]
    obtain ⟨d', hd'_part, hd'_acc⟩ := N'.hasAccess_succ_of_hasAccess hacc2
    have h3eq : (2 : Fin 4).succ = (Fin.last 3).castSucc := rfl
    exact ⟨hD_mem, d', hcol_cmax ▸ hd'_part, h3eq ▸ hd'_acc⟩
  have hacc_ys : ∀ r : Fin (k_target - 1),
      ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧
        N'.HasAccess (ys r) (Fin.last 3).castSucc b₁ ∧
        N'.HasAccess (ys r) (Fin.last 3).castSucc b₂ := by
    intro r
    have hge2_r : 2 ≤ (cfgOf (ys r)).accessibleColors.card := by
      have hr_eq : (⟨s + t + r.val, by omega⟩ : Fin (L + 1)) =
          ⟨s + (t + r.val), by omega⟩ := Fin.ext (by dsimp only; omega)
      change 2 ≤ (cfgOf (xs ⟨s + t + r.val, by omega⟩)).accessibleColors.card
      rw [hinv, hr_eq]
      exact hge2 (t + r.val) (by omega) (by omega)
    obtain ⟨D₁, hD₁, D₂, hD₂, hD_ne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (cfgOf (ys r)).accessibleColors.card)
    obtain ⟨hD₁_mem, d₁, hd₁_D, hacc1⟩ := hacc_of_color (ys r) D₁ hD₁
    obtain ⟨hD₂_mem, d₂, hd₂_D, hacc2⟩ := hacc_of_color (ys r) D₂ hD₂
    have hd_ne : d₁ ≠ d₂ := fun h ↦
      hD_ne (P2.eq_of_mem_parts hD₁_mem hD₂_mem hd₁_D (h ▸ hd₂_D))
    exact ⟨d₁, d₂, hd_ne, hacc1, hacc2⟩
  obtain ⟨C, hC_mem, hC_card⟩ :=
    N'.last_layer_arity_ge_of_growing_branch hN' (by omega : 2 ≤ k_target) hbranch_ys hacc_ys
  have hC_in_N : C ∈ (N.layers 3).parts := by
    have h3 : Fin.last 3 = (3 : Fin 4) := rfl
    rw [h3, hP3_eq] at hC_mem
    exact hC_mem
  have hC_le : C.card ≤ t := (card_le_layerArity hC_in_N).trans h3_le
  omega

private theorem exp_ge_pow4_div {x : ℝ} (hx : 0 ≤ x) :
    (x / 4) ^ 4 ≤ Real.exp x := by
  have h1 : x / 4 ≤ 1 + x / 4 := by linarith
  have h2 : 1 + x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h3 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
  have h4 : (Real.exp (x / 4)) ^ 4 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

/-- Concrete lower bound for large `n ≥ (10 ^ 12) ^ 3`: every depth-4 sorting network on `n`
wires has arity strictly greater than `⌊n^{1/3}⌋² / 100`. -/
theorem depth4_lower_bound_large {n : ℕ} (hn : (10 ^ 12) ^ 3 ≤ n)
    (N : ComparatorNetwork n 4) (hN : N.IsSorting) :
    (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3))) ^ 2 / 100 < N.arity := by
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  let l : ℕ := Nat.floor x
  let t : ℕ := l ^ 2 / 100
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hx_cube : x ^ 3 = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hl_ge : 10 ^ 12 ≤ l := by
    rw [Nat.le_floor_iff hx_nonneg]
    have hpow : ((10 ^ 12 : ℕ) : ℝ) ^ 3 ≤ x ^ 3 := by
      rw [hx_cube]
      exact_mod_cast hn
    by_contra hlt
    have hlt' : x < ((10 ^ 12 : ℕ) : ℝ) := not_le.mp hlt
    have hlt3 : x ^ 3 < ((10 ^ 12 : ℕ) : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt' hx_nonneg (by decide)
    linarith
  have hl_cube_le : l ^ 3 ≤ n := by
    have h1 : (l : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have h2 : (l : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg l) h1 3
    rw [hx_cube] at h2
    exact_mod_cast h2
  have hn_lt_succ_cube : n < (l + 1) ^ 3 := by
    have h1 : x < (l : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : x ^ 3 < ((l : ℝ) + 1) ^ 3 := pow_lt_pow_left₀ h1 hx_nonneg (by decide)
    rw [hx_cube] at h2
    exact_mod_cast h2
  have hn_le_2cube : n ≤ 2 * l ^ 3 := by
    have h1 : (l + 1) ^ 3 = l ^ 3 + 3 * l ^ 2 + 3 * l + 1 := by ring
    have h2 : 3 * l ^ 2 + 3 * l + 1 ≤ l ^ 3 := by nlinarith
    omega
  have ht_pos : 0 < t := by
    change 0 < l ^ 2 / 100
    have : 100 ≤ l ^ 2 := by nlinarith
    omega
  have hl_ge2 : 2 ≤ l := by omega
  have h2t_le_n : 2 * t ≤ n := by
    have h1 : 2 * t ≤ l ^ 2 := by dsimp only [t]; omega
    have h2 : l ^ 2 ≤ l ^ 3 := by nlinarith
    omega
  have h2l_le_t : 2 * l ≤ t := by
    have : 200 * l ≤ l ^ 2 := by nlinarith
    dsimp only [t]
    omega
  have h100t_le : 100 * t ≤ l ^ 2 := Nat.mul_div_le (l ^ 2) 100
  have h100t_ge : l ^ 2 ≤ 100 * t + 99 := by dsimp only [t]; omega
  have h200t_ge : l ^ 2 ≤ 200 * t := by
    have : 100 ≤ l ^ 2 := by nlinarith
    omega
  by_contra hle
  have har : N.arity ≤ t := not_lt.mp hle
  refine depth4_last_layer_contradiction N hN ht_pos hl_ge2 h2t_le_n h2l_le_t
    ((N.layerArity_le_arity 0).trans har) ((N.layerArity_le_arity 1).trans har)
    ((N.layerArity_le_arity 2).trans har) ((N.layerArity_le_arity 3).trans har)
    ?_ ?_ ?_
  · intro m hm
    have h1 : l ^ 3 ≤ 3 * t * m := hl_cube_le.trans hm
    have h2 : 100 * l ^ 3 ≤ 3 * (100 * t) * m := by linarith
    have h3 : 3 * (100 * t) * m ≤ 3 * l ^ 2 * m := by nlinarith
    have h4 : 100 * l ≤ 3 * m := by nlinarith
    omega
  · intro m hm_pos hm
    have hm_le_400l : m ≤ 400 * l := by
      have h1 : l ^ 2 * m ≤ 200 * (t * m) := by nlinarith
      have h2 : 200 * (t * m) ≤ 200 * n := by omega
      have h3 : 200 * n ≤ 400 * l ^ 3 := by omega
      nlinarith
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hE_ge : (l : ℝ) / 200 ≤ 2 * (l : ℝ) ^ 2 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hmR_pos]
      have hmR : (m : ℝ) ≤ 400 * (l : ℝ) := by exact_mod_cast hm_le_400l
      have hlR : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      nlinarith
    have hE_nonneg : 0 ≤ 2 * (l : ℝ) ^ 2 / (m : ℝ) := by positivity
    have hexp_ge : ((l : ℝ) / 800) ^ 4 ≤ Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
      have hdiv : (l : ℝ) / 800 ≤ (2 * (l : ℝ) ^ 2 / (m : ℝ)) / 4 := by linarith
      exact (pow_le_pow_left₀ (by positivity) hdiv 4).trans (exp_ge_pow4_div hE_nonneg)
    have hn_lt_exp : (n : ℝ) < Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
      have hlR : (10 : ℝ) ^ 12 ≤ (l : ℝ) := by exact_mod_cast hl_ge
      have hnR : (n : ℝ) ≤ 2 * (l : ℝ) ^ 3 := by exact_mod_cast hn_le_2cube
      have hstrict : 2 * (l : ℝ) ^ 3 < ((l : ℝ) / 800) ^ 4 := by
        have hcoeff : (2 : ℝ) * 800 ^ 4 < (l : ℝ) := by norm_num at *; linarith
        have hpow3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := by positivity
        have hmul : 2 * 800 ^ 4 * (l : ℝ) ^ 3 < (l : ℝ) * (l : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_right hcoeff hpow3_pos
        have hrhs : ((l : ℝ) / 800) ^ 4 = (l : ℝ) * (l : ℝ) ^ 3 / 800 ^ 4 := by ring
        rw [hrhs]
        linarith
      linarith
    have hneg : Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) =
        (Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hneg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hn_lt_exp
  · intro m hm
    have h1 : l ^ 3 ≤ 3 * t * m := hl_cube_le.trans hm
    have h2 : 100 * l ^ 3 ≤ 3 * (100 * t) * m := by linarith
    have h3 : 3 * (100 * t) * m ≤ 3 * l ^ 2 * m := by nlinarith
    have h4 : 100 * l ≤ 3 * m := by nlinarith
    have h5 : 16 * l ≤ (m + 1) / 2 := by omega
    have h6 : l / 2 ≤ l - 1 := by omega
    have h7 : 16 * l * (l / 2) ≤ ((m + 1) / 2) * (l - 1) := Nat.mul_le_mul h5 h6
    have h8 : 4 * l ^ 2 ≤ 16 * l * (l / 2) := by
      have hdiv2 : l ≤ 2 * (l / 2) + 1 := by omega
      nlinarith
    have h9 : 2 * t ≤ l ^ 2 := by dsimp only [t]; omega
    omega

/-- **Depth-4 Lower Bound**: There exists a universal constant
`c > 0` such that every depth-4 sorting network on `n` inputs has arity at least `c * n^{2/3}`. -/
theorem depth4_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (N : ComparatorNetwork n 4),
      N.IsSorting → c * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N.arity : ℝ) := by
  refine ⟨1 / (10 : ℝ) ^ 24, by positivity, fun n N hN ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hpow : ((0 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [hpow, mul_zero]
    exact Nat.cast_nonneg _
  · by_cases hbig : (10 ^ 12) ^ 3 ≤ n
    · have hlt := depth4_lower_bound_large hbig N hN
      let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
      let l : ℕ := Nat.floor x
      have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hx_cube : x ^ 3 = (n : ℝ) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      have hl_ge : 10 ^ 12 ≤ l := by
        rw [Nat.le_floor_iff hx_nonneg]
        have hpow : ((10 ^ 12 : ℕ) : ℝ) ^ 3 ≤ x ^ 3 := by
          rw [hx_cube]; exact_mod_cast hbig
        by_contra h
        exact absurd (pow_lt_pow_left₀ (not_le.mp h) hx_nonneg (by decide)) (not_lt.mpr hpow)
      have hx_le : x ≤ 2 * (l : ℝ) := by
        have h1 : x < (l : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
        linarith
      have hpow23 : (n : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      have hx2_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 * (l : ℝ) ^ 2 := by
        rw [hpow23]
        nlinarith [hx_nonneg]
      have hlt_nat : l ^ 2 / 100 + 1 ≤ N.arity := hlt
      have hdiv_ge : (l : ℝ) ^ 2 / 100 ≤ (N.arity : ℝ) := by
        have h1 : l ^ 2 ≤ 100 * (l ^ 2 / 100 + 1) := by omega
        have h2 : (l : ℝ) ^ 2 ≤ 100 * (N.arity : ℝ) := by
          have h1' : l ^ 2 ≤ 100 * N.arity := h1.trans (Nat.mul_le_mul_left 100 hlt_nat)
          exact_mod_cast h1'
        linarith
      have hc_le : 1 / (10 : ℝ) ^ 24 ≤ 1 / 400 := by norm_num
      calc 1 / (10 : ℝ) ^ 24 * (n : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (1 / 400) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
              have : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
              gcongr
        _ ≤ (1 / 400) * (4 * (l : ℝ) ^ 2) := by gcongr
        _ = (l : ℝ) ^ 2 / 100 := by ring
        _ ≤ (N.arity : ℝ) := hdiv_ge
    · have hpos_ar : 1 ≤ N.arity := N.arity_pos_of_pos (by omega) (by decide)
      have hn_le : (n : ℝ) ≤ ((10 : ℝ) ^ 12) ^ 3 := by
        have : n ≤ (10 ^ 12) ^ 3 := Nat.le_of_lt (not_le.mp hbig)
        exact_mod_cast this
      have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (10 : ℝ) ^ 24 := by
        calc (n : ℝ) ^ ((2 : ℝ) / 3)
            ≤ (((10 : ℝ) ^ 12) ^ 3) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
          _ = (10 : ℝ) ^ 24 := by
              rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
      have h1 : 1 / (10 : ℝ) ^ 24 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 1 := by
        calc 1 / (10 : ℝ) ^ 24 * (n : ℝ) ^ ((2 : ℝ) / 3)
            ≤ 1 / (10 : ℝ) ^ 24 * (10 : ℝ) ^ 24 := by gcongr
          _ = 1 := by norm_num
      have h2 : (1 : ℝ) ≤ (N.arity : ℝ) := by exact_mod_cast hpos_ar
      linarith

/-- Explicit constant bounds for depth-4 sorting networks: there exist positive
constants `c₁, c₂ > 0` such that for every `n: ℕ`,
`c₁ * n^{2/3} ≤ minArity 4 n ≤ c₂ * n^{2/3}`. -/
theorem minArity_depth4_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ,
      c₁ * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (minArity 4 n : ℝ) ∧
      (minArity 4 n : ℝ) ≤ c₂ * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨c₁, hc₁, hlb⟩ := depth4_lower_bound
  refine ⟨c₁, 8, hc₁, by norm_num, fun n ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨N, hN, hNar⟩ := minArity_spec (d := 4) (n := n) (by decide)
    have hNarR : (N.arity : ℝ) ≤ (minArity 4 n : ℝ) := by exact_mod_cast hNar
    exact (hlb n N hN).trans hNarR
  · obtain ⟨N, hN, hNar⟩ := depth4_upper_bound n
    have hmin_le : (minArity 4 n : ℝ) ≤ (N.arity : ℝ) := by
      exact_mod_cast minArity_le_of_isSorting (d := 4) (by decide) hN
    exact hmin_le.trans hNar

/-- Tight asymptotic bound: the minimal arity `k` of a depth-4 sorting
network on `n` inputs satisfies `k = Θ(n^{2/3})` as `n → ∞`. -/
theorem minArity_depth4_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ ↦ (minArity 4 n : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨c₁, c₂, hc₁, _, hbounds⟩ := minArity_depth4_bounds
  constructor
  · refine Asymptotics.IsBigO.of_bound c₂ ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact (hbounds n).2
  · refine Asymptotics.IsBigO.of_bound c₁⁻¹ ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have h1 := (hbounds n).1
    rw [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm]
    exact h1

end CslibFrontier.Computability.Circuit.SortingNetwork
