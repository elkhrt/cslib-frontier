/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SortingNetwork.Depth3Cubes
public import CslibFrontier.Computability.Circuit.SortingNetwork.LowerBounds
public import CslibFrontier.Init

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Exact Minimal Arity for Depth-3 Sorting Networks

Determines the exact minimal arity of depth-3 sorting networks on `n` wires: `⌈n / 2⌉` for all
`n ≠ 2`, and `2` for `n = 2` (uniformly `max 2 ⌈n / 2⌉` for all `n ≥ 2`).

## Main definitions

* `depth3NetworkEven`: explicit depth-3 sorting network on `2 h` wires of arity at most
  `max h 2`.

## Main results

* `depth3_upper_bound`: existence of a depth-3 sorting network on `n` wires of arity `⌈n / 2⌉`
  (or `2` when `n = 2`).
* `depth3_lower_bound`: every depth-3 sorting network on `n ≥ 3` wires has arity at least
  `⌈n / 2⌉`.
* `minArity_depth3`, `minArity_depth3_two`, `minArity_depth3_ge_two`: exact minimal arity
  formulas for depth-3 sorting networks.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-! ### Small-arity impossibility and the `n = 2` boundary -/

/-- Any sorting network on `n ≥ 2` wires (of any depth `d`) must have arity at least `2`, since a
network of arity at most `1` computes the identity function. -/
theorem ComparatorNetwork.two_le_arity_of_two_le {n d : ℕ}
    (N : ComparatorNetwork n d) (hN : N.IsSorting) (hn : 2 ≤ n) : 2 ≤ N.arity := by
  by_contra hlt
  have hle1 : N.arity ≤ 1 := by omega
  have hlayer_id : ∀ (a : Fin d) (v : Fin n → Bool), applyLayer (N.layers a) v = v := by
    intro a v
    apply applyLayer_eq_self_of_monotoneOn
    intro I hI i hi j hj _
    have hcard : I.card ≤ 1 := (N.card_le_arity hI).trans hle1
    have heq : i = j := Finset.card_le_one.mp hcard i hi j hj
    rw [heq]
  have heval_id : ∀ (v : Fin n → Bool) (a : Fin (d + 1)), N.evalArray v a = v := by
    intro v a
    refine Fin.induction ?_ ?_ a
    · simp
    · intro k ih
      rw [ComparatorNetwork.evalArray_succ, ih, hlayer_id]
  let x : Fin n → Bool := fun i ↦ decide (i.val = 0)
  have hmono := (N.isSorting_iff_bool.mp hN) x
  rw [ComparatorNetwork.eval_eq_evalArray_last, heval_id] at hmono
  have hle := hmono (Fin.le_def.mpr (by decide : (0 : ℕ) ≤ 1) :
    (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)
  have h0 : x ⟨0, by omega⟩ = true := by simp [x]
  have h1 : x ⟨1, by omega⟩ = false := by simp [x]
  rw [h0, h1] at hle
  exact absurd hle (by decide)

/-- Counterexample at `n = 2` to the unqualified `k = ⌈n / 2⌉` formula:
no depth-3 sorting network on `2` inputs has arity `⌈2 / 2⌉ = 1`. -/
theorem not_exists_depth3_sorting_two_arity_one :
    ¬∃ N : ComparatorNetwork 2 3, N.IsSorting ∧ N.arity ≤ (2 + 1) / 2 := by
  rintro ⟨N, hN, hle⟩
  have hge := N.two_le_arity_of_two_le hN le_rfl
  omega

/-- Exact minimal arity for depth 3 on `n = 2` inputs is `2`. -/
theorem minArity_depth3_two : minArity 3 2 = 2 := by
  rw [minArity_eq_iff (by decide)]
  refine ⟨⟨trivialSortingNetwork 2 3, trivialSortingNetwork_isSorting (by decide),
    (trivialSortingNetwork 2 3).arity_le_n⟩, fun N hN ↦ N.two_le_arity_of_two_le hN le_rfl⟩

/-! ### Depth-3 Upper Bound: Modified Odd-Even Mergesort -/

/-- Explicit depth-3 sorting network on `2 * h` wires:
1. Sort row 0 (`k % 2 = 0`) and row 1 (`k % 2 = 1`) (arity `h`).
2. Sort diagonal sets `T₀` (`(k / 2 + k % 2) % 2 = 0`) and `T₁` (`= 1`) (arity `h`).
3. Sort every 2-element column `k / 2` (arity `2`). -/
def depth3NetworkEven (h : ℕ) : ComparatorNetwork (2 * h) 3 where
  layers
    | ⟨0, _⟩ => layerOfFun fun k : Fin (2 * h) ↦ k.val % 2
    | ⟨1, _⟩ => layerOfFun fun k : Fin (2 * h) ↦ (k.val / 2 + k.val % 2) % 2
    | ⟨2, _⟩ => layerOfFun fun k : Fin (2 * h) ↦ k.val / 2

private theorem card_layerOfFun_le {n m : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin n → ι) (g : Fin n → Fin m)
    (hinj : ∀ x y : Fin n, f x = f y → g x = g y → x = y) :
    layerArity (layerOfFun f) ≤ m := by
  rw [layerArity_le_iff]
  intro I hI
  obtain ⟨i, hi⟩ := (layerOfFun f).nonempty_of_mem_parts hI
  have hpart : I = (layerOfFun f).part i := ((layerOfFun f).part_eq_of_mem hI hi).symm
  rw [hpart, part_layerOfFun_eq_filter]
  have hcard :
      (Finset.univ.filter fun j : Fin n ↦ f j = f i).card ≤
        (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x hx y hy hg
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact hinj x y (hx.2.trans hy.2.symm) hg
  simpa using hcard

theorem depth3NetworkEven_arity_le (h : ℕ) :
    (depth3NetworkEven h).arity ≤ max h 2 := by
  rw [ComparatorNetwork.arity_le_iff]
  intro a I hI
  refine (card_le_layerArity hI).trans ?_
  fin_cases a
  · refine (card_layerOfFun_le (fun k : Fin (2 * h) ↦ k.val % 2)
      (fun k : Fin (2 * h) ↦ ⟨k.val / 2, by omega⟩) ?_).trans (le_max_left h 2)
    intro x y hmod hdiv
    have hd : x.val / 2 = y.val / 2 := congrArg Fin.val hdiv
    exact Fin.ext (by omega)
  · refine (card_layerOfFun_le (fun k : Fin (2 * h) ↦ (k.val / 2 + k.val % 2) % 2)
      (fun k : Fin (2 * h) ↦ ⟨k.val / 2, by omega⟩) ?_).trans (le_max_left h 2)
    intro x y hdiag hdiv
    have hd : x.val / 2 = y.val / 2 := congrArg Fin.val hdiv
    exact Fin.ext (by omega)
  · refine (card_layerOfFun_le (fun k : Fin (2 * h) ↦ k.val / 2)
      (fun k : Fin (2 * h) ↦ ⟨k.val % 2, by omega⟩) ?_).trans (le_max_right h 2)
    intro x y hdiv hmod
    have hm : x.val % 2 = y.val % 2 := congrArg Fin.val hmod
    exact Fin.ext (by omega)

private theorem rank_row_layer {h : ℕ} (k : Fin (2 * h)) :
    (((layerOfFun fun x : Fin (2 * h) ↦ x.val % 2).part k).filter fun x ↦ x < k).card =
      k.val / 2 := by
  rw [part_layerOfFun_eq_filter]
  conv_rhs => rw [← Finset.card_range (k.val / 2)]
  refine Finset.card_bij (fun x _ ↦ x.val / 2) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    rw [Finset.mem_range]
    have hm : x.val % 2 = k.val % 2 := hx.1.2
    have hlt : x.val < k.val := hx.2
    omega
  · intro x₁ hx₁ x₂ hx₂ hd
    rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_range] at hm
    let x : Fin (2 * h) := ⟨2 * m + k.val % 2, by omega⟩
    refine ⟨x, ?_, by change (2 * m + k.val % 2) / 2 = m; omega⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by change (2 * m + k.val % 2) % 2 = k.val % 2; omega⟩,
      by change 2 * m + k.val % 2 < k.val; omega⟩

private theorem rank_diag_layer {h : ℕ} (k : Fin (2 * h)) :
    (((layerOfFun fun x : Fin (2 * h) ↦ (x.val / 2 + x.val % 2) % 2).part k).filter
      fun x ↦ x < k).card = k.val / 2 := by
  rw [part_layerOfFun_eq_filter]
  conv_rhs => rw [← Finset.card_range (k.val / 2)]
  refine Finset.card_bij (fun x _ ↦ x.val / 2) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    rw [Finset.mem_range]
    have hd : (x.val / 2 + x.val % 2) % 2 = (k.val / 2 + k.val % 2) % 2 := hx.1.2
    have hlt : x.val < k.val := hx.2
    omega
  · intro x₁ hx₁ x₂ hx₂ hd
    rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    have h1 : (x₁.val / 2 + x₁.val % 2) % 2 = (x₂.val / 2 + x₂.val % 2) % 2 :=
      hx₁.1.2.trans hx₂.1.2.symm
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_range] at hm
    let p := (k.val / 2 + k.val % 2) % 2
    let r := (m + p) % 2
    let x : Fin (2 * h) := ⟨2 * m + r, by omega⟩
    refine ⟨x, ?_, by change (2 * m + r) / 2 = m; omega⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, by change 2 * m + r < k.val; omega⟩
    change ((2 * m + r) / 2 + (2 * m + r) % 2) % 2 = (k.val / 2 + k.val % 2) % 2
    dsimp [r, p]
    omega

private theorem card_range_even_odd (z : ℕ) :
    ((Finset.range z).filter fun i ↦ i % 2 = 0).card = (z + 1) / 2 ∧
    ((Finset.range z).filter fun i ↦ i % 2 = 1).card = z / 2 := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases he : z % 2 = 0
    · have hne1 : z % 2 ≠ 1 := by omega
      rw [ite_eq_left he, ite_eq_right hne1, Finset.card_insert_of_notMem (by simp)]
      omega
    · have ho : z % 2 = 1 := by omega
      rw [ite_eq_right he, ite_eq_left ho, Finset.card_insert_of_notMem (by simp)]
      omega

theorem depth3NetworkEven_isSorting (h : ℕ) : (depth3NetworkEven h).IsSorting := by
  rw [ComparatorNetwork.isSorting_iff_bool]
  intro v
  let L0 : ComparatorLayer (2 * h) := layerOfFun fun k : Fin (2 * h) ↦ k.val % 2
  let L1 : ComparatorLayer (2 * h) :=
    layerOfFun fun k : Fin (2 * h) ↦ (k.val / 2 + k.val % 2) % 2
  let L2 : ComparatorLayer (2 * h) := layerOfFun fun k : Fin (2 * h) ↦ k.val / 2
  let v1 := applyLayer L0 v
  let v2 := applyLayer L1 v1
  let v3 := applyLayer L2 v2
  have heval : (depth3NetworkEven h).eval v = v3 := by
    rw [ComparatorNetwork.eval_eq_evalArray_last]
    have h3 : (Fin.last 3 : Fin 4) = (2 : Fin 3).succ := rfl
    have h2 : (2 : Fin 3).castSucc = (1 : Fin 3).succ := rfl
    have h1 : (1 : Fin 3).castSucc = (0 : Fin 3).succ := rfl
    rw [h3, ComparatorNetwork.evalArray_succ, h2, ComparatorNetwork.evalArray_succ,
      h1, ComparatorNetwork.evalArray_succ, Fin.castSucc_zero, ComparatorNetwork.evalArray_zero]
    rfl
  rw [heval]
  let z0 := (Finset.univ.filter fun x : Fin (2 * h) ↦ x.val % 2 = 0 ∧ v x = false).card
  let z1 := (Finset.univ.filter fun x : Fin (2 * h) ↦ x.val % 2 = 1 ∧ v x = false).card
  have hz0_le : z0 ≤ h := by
    have : z0 ≤ (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_le_card_of_injOn (fun x : Fin (2 * h) ↦ ⟨x.val / 2, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro x hx y hy hd
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      have hdv : x.val / 2 = y.val / 2 := congrArg Fin.val hd
      exact Fin.ext (by omega)
    simpa using this
  have hz1_le : z1 ≤ h := by
    have : z1 ≤ (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_le_card_of_injOn (fun x : Fin (2 * h) ↦ ⟨x.val / 2, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro x hx y hy hd
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      have hdv : x.val / 2 = y.val / 2 := congrArg Fin.val hd
      exact Fin.ext (by omega)
    simpa using this
  have hv1_iff : ∀ k : Fin (2 * h),
      v1 k = false ↔ k.val / 2 < if k.val % 2 = 0 then z0 else z1 := by
    intro k
    rw [show v1 k = applyLayer L0 v k from rfl, applyLayer_bool_eq_false_iff_rank,
      rank_row_layer k, part_layerOfFun_eq_filter]
    by_cases hk : k.val % 2 = 0
    · rw [ite_eq_left hk]
      suffices hfilt :
          ((Finset.univ.filter fun j : Fin (2 * h) ↦ j.val % 2 = k.val % 2).filter
            fun x ↦ v x = false) =
          (Finset.univ.filter fun x : Fin (2 * h) ↦ x.val % 2 = 0 ∧ v x = false) by
        rw [hfilt]
      ext x; simp [hk]
    · have hk1 : k.val % 2 = 1 := by omega
      rw [ite_eq_right hk]
      suffices hfilt :
          ((Finset.univ.filter fun j : Fin (2 * h) ↦ j.val % 2 = k.val % 2).filter
            fun x ↦ v x = false) =
          (Finset.univ.filter fun x : Fin (2 * h) ↦ x.val % 2 = 1 ∧ v x = false) by
        rw [hfilt]
      ext x; simp [hk1]
  let Z0 := (Finset.univ.filter fun x : Fin (2 * h) ↦
    (x.val / 2 + x.val % 2) % 2 = 0 ∧ v1 x = false).card
  let Z1 := (Finset.univ.filter fun x : Fin (2 * h) ↦
    (x.val / 2 + x.val % 2) % 2 = 1 ∧ v1 x = false).card
  have hZ_calc : ∀ p : ℕ, p < 2 →
      (Finset.univ.filter fun x : Fin (2 * h) ↦
        (x.val / 2 + x.val % 2) % 2 = p ∧ v1 x = false).card =
      ((Finset.range z0).filter fun i ↦ i % 2 = p).card +
      ((Finset.range z1).filter fun i ↦ i % 2 = 1 - p).card := by
    intro p hp
    have hsplit :
        (Finset.univ.filter fun x : Fin (2 * h) ↦
          (x.val / 2 + x.val % 2) % 2 = p ∧ v1 x = false) =
        (Finset.univ.filter fun x : Fin (2 * h) ↦
          x.val % 2 = 0 ∧ (x.val / 2 + x.val % 2) % 2 = p ∧ v1 x = false) ∪
        (Finset.univ.filter fun x : Fin (2 * h) ↦
          x.val % 2 = 1 ∧ (x.val / 2 + x.val % 2) % 2 = p ∧ v1 x = false) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hx0 : x.val % 2 = 0
      · simp [hx0]
      · have hx1 : x.val % 2 = 1 := by omega
        simp [hx1]
    rw [hsplit, Finset.card_union_of_disjoint]
    · congr 1
      · refine Finset.card_bij (fun x _ ↦ x.val / 2) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          rw [Finset.mem_range]
          have hlt := (hv1_iff x).mp hx.2.2.2
          simp only [hx.2.1, ↓reduceIte] at hlt
          exact ⟨hlt, by omega⟩
        · intro x₁ hx₁ x₂ hx₂ hd
          rw [Finset.mem_filter] at hx₁ hx₂
          exact Fin.ext (by omega)
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          let x : Fin (2 * h) := ⟨2 * i, by omega⟩
          refine ⟨x, ?_, by change 2 * i / 2 = i; omega⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by change (2 * i) % 2 = 0; omega,
            by change ((2 * i) / 2 + (2 * i) % 2) % 2 = p; omega, ?_⟩
          rw [hv1_iff]
          have h0 : x.val % 2 = 0 := by change (2 * i) % 2 = 0; omega
          simp only [h0, ↓reduceIte]
          change 2 * i / 2 < z0
          omega
      · refine Finset.card_bij (fun x _ ↦ x.val / 2) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          rw [Finset.mem_range]
          have hlt := (hv1_iff x).mp hx.2.2.2
          have hne0 : ¬(x.val % 2 = 0) := by omega
          simp only [hne0, ↓reduceIte] at hlt
          exact ⟨hlt, by omega⟩
        · intro x₁ hx₁ x₂ hx₂ hd
          rw [Finset.mem_filter] at hx₁ hx₂
          exact Fin.ext (by omega)
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          let x : Fin (2 * h) := ⟨2 * i + 1, by omega⟩
          refine ⟨x, ?_, by change (2 * i + 1) / 2 = i; omega⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by change (2 * i + 1) % 2 = 1; omega,
            by change ((2 * i + 1) / 2 + (2 * i + 1) % 2) % 2 = p; omega, ?_⟩
          rw [hv1_iff]
          have hne0 : ¬(x.val % 2 = 0) := by change ¬((2 * i + 1) % 2 = 0); omega
          simp only [hne0, ↓reduceIte]
          change (2 * i + 1) / 2 < z1
          omega
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      omega
  have hZ0 : Z0 = (z0 + 1) / 2 + z1 / 2 := by
    have h := hZ_calc 0 (by decide)
    rw [(card_range_even_odd z0).1, (card_range_even_odd z1).2] at h
    exact h
  have hZ1 : Z1 = z0 / 2 + (z1 + 1) / 2 := by
    have h := hZ_calc 1 (by decide)
    rw [(card_range_even_odd z0).2, (card_range_even_odd z1).1] at h
    exact h
  have hv2_iff : ∀ k : Fin (2 * h),
      v2 k = false ↔ k.val / 2 < if (k.val / 2 + k.val % 2) % 2 = 0 then Z0 else Z1 := by
    intro k
    rw [show v2 k = applyLayer L1 v1 k from rfl, applyLayer_bool_eq_false_iff_rank,
      rank_diag_layer k, part_layerOfFun_eq_filter]
    by_cases hk : (k.val / 2 + k.val % 2) % 2 = 0
    · rw [ite_eq_left hk]
      suffices hfilt :
          ((Finset.univ.filter fun j : Fin (2 * h) ↦
              (j.val / 2 + j.val % 2) % 2 = (k.val / 2 + k.val % 2) % 2).filter
            fun x ↦ v1 x = false) =
          (Finset.univ.filter fun x : Fin (2 * h) ↦
            (x.val / 2 + x.val % 2) % 2 = 0 ∧ v1 x = false) by
        rw [hfilt]
      ext x; simp [hk]
    · have hk1 : (k.val / 2 + k.val % 2) % 2 = 1 := by omega
      rw [ite_eq_right hk]
      suffices hfilt :
          ((Finset.univ.filter fun j : Fin (2 * h) ↦
              (j.val / 2 + j.val % 2) % 2 = (k.val / 2 + k.val % 2) % 2).filter
            fun x ↦ v1 x = false) =
          (Finset.univ.filter fun x : Fin (2 * h) ↦
            (x.val / 2 + x.val % 2) % 2 = 1 ∧ v1 x = false) by
        rw [hfilt]
      ext x; simp [hk1]
  let b := min Z0 Z1
  have hZ0_le : Z0 ≤ b + 1 := by omega
  have hZ1_le : Z1 ≤ b + 1 := by omega
  have hv2_lo : ∀ k : Fin (2 * h), k.val / 2 < b → v2 k = false := by
    intro k hk
    rw [hv2_iff]
    split_ifs <;> omega
  have hv2_hi : ∀ k : Fin (2 * h), b < k.val / 2 → v2 k = true := by
    intro k hk
    by_contra hne
    have hf : v2 k = false := by cases h2 : v2 k <;> simp_all
    rw [hv2_iff] at hf
    split_ifs at hf <;> omega
  have hv3_lo : ∀ k : Fin (2 * h), k.val / 2 < b → v3 k = false := by
    intro k hk
    rw [show v3 k = applyLayer L2 v2 k from rfl, applyLayer_bool_eq_false_iff_rank]
    have hall : ((L2.part k).filter fun x ↦ v2 x = false) = L2.part k :=
      Finset.filter_true_of_mem fun x hx ↦ by
        rw [mem_part_layerOfFun_iff] at hx
        exact hv2_lo x (hx.symm ▸ hk)
    rw [hall]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : k ∈ (L2.part k).filter fun x ↦ x < k := by
      rw [heq]; exact L2.mem_part_self.mpr (Finset.mem_univ k)
    exact lt_irrefl k (Finset.mem_filter.mp hmem).2
  have hv3_hi : ∀ k : Fin (2 * h), b < k.val / 2 → v3 k = true := by
    intro k hk
    rw [show v3 k = applyLayer L2 v2 k from rfl, applyLayer_bool_eq_true_iff_rank]
    have hempty : ((L2.part k).filter fun x ↦ v2 x = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      rw [mem_part_layerOfFun_iff] at hx
      rw [hv2_hi x (hx.symm ▸ hk)]
      decide
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  intro i j hij
  rcases lt_trichotomy (i.val / 2) b with hi_lt | hi_eq | hi_gt
  · rw [hv3_lo i hi_lt]; simp
  · rcases lt_trichotomy (j.val / 2) b with hj_lt | hj_eq | hj_gt
    · have : i.val / 2 ≤ j.val / 2 := Nat.div_le_div_right hij
      omega
    · have hpart : L2.part i ∈ L2.parts := L2.part_mem.mpr (Finset.mem_univ i)
      have hj_mem : j ∈ L2.part i := (mem_part_layerOfFun_iff _ i j).mpr (hj_eq.trans hi_eq.symm)
      exact applyLayer_monotoneOn_part L2 v2 hpart
        (L2.mem_part_self.mpr (Finset.mem_univ i)) hj_mem hij
    · rw [hv3_hi j hj_gt]; simp
  · have hj_gt : b < j.val / 2 := lt_of_lt_of_le hi_gt (Nat.div_le_div_right hij)
    rw [hv3_hi i hi_gt, hv3_hi j hj_gt]

/-- **Depth-3 Upper Bound**: For every `n ≠ 2`, there exists a depth-3
sorting network on `n` inputs of arity at most `⌈n / 2⌉` (and for `n = 2`, of arity `2`). -/
theorem depth3_upper_bound (n : ℕ) :
    ∃ N : ComparatorNetwork n 3, N.IsSorting ∧ N.arity ≤ if n = 2 then 2 else (n + 1) / 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨trivialSortingNetwork 0 3, trivialSortingNetwork_isSorting (by decide),
      (trivialSortingNetwork 0 3).arity_le_n⟩
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨trivialSortingNetwork 1 3, trivialSortingNetwork_isSorting (by decide),
      (trivialSortingNetwork 1 3).arity_le_n⟩
  by_cases hn2 : n = 2
  · subst hn2
    exact ⟨trivialSortingNetwork 2 3, trivialSortingNetwork_isSorting (by decide),
      (trivialSortingNetwork 2 3).arity_le_n⟩
  let h := (n + 1) / 2
  have hn_le : n ≤ 2 * h := by dsimp [h]; omega
  obtain ⟨M, hM, hMar⟩ := ComparatorNetwork.exists_restrict_of_le hn_le
    (depth3NetworkEven h) (depth3NetworkEven_isSorting h)
  refine ⟨M, hM, ?_⟩
  simp only [hn2, ↓reduceIte]
  have h1 := hMar.trans (depth3NetworkEven_arity_le h)
  dsimp [h] at h1 ⊢
  omega

/-! ### Depth-3 Lower Bound Reduction -/

private theorem list_count_map_eq_card_filter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (hl : l.Nodup) (f : α → β) (y : β) :
    (l.map f).count y = (l.toFinset.filter fun x ↦ f x = y).card := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.count_cons, List.toFinset_cons, Finset.filter_insert]
    have ha_not : a ∉ tl.toFinset := by simpa using hl.1
    by_cases hfa : f a = y
    · simp only [hfa, beq_self_eq_true, ↓reduceIte,
        Finset.card_insert_of_notMem (fun h ↦ ha_not (Finset.mem_filter.mp h).1)]
      rw [ih hl.2]
    · have hbeq : (f a == y) = false := beq_false_of_ne hfa
      simp only [hbeq, hfa, ↓reduceIte]
      exact ih hl.2

/-- **Depth-3 Last-Layer Lower Bound**: If `n ≥ 3` and a depth-3 sorting
network on `n` inputs has layers 1 and 2 of arity strictly less than `⌈n / 2⌉`, then its third
layer contains a comparator of arity at least `⌊n / 2⌋ + 2`. -/
theorem depth3_last_layer_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (N : ComparatorNetwork n 3) (hN : N.IsSorting)
    (h0 : layerArity (N.layers 0) < (n + 1) / 2)
    (h1 : layerArity (N.layers 1) < (n + 1) / 2) :
    ∃ C ∈ (N.layers 2).parts, n / 2 + 2 ≤ C.card := by
  classical
  set m := (n + 1) / 2
  set P0 := N.layers 0
  set P1 := N.layers 1
  set s := P0.parts.card
  let eP : Fin s ≃ P0.parts := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let wires0 : Fin s → List (Fin n) := fun j ↦ ((eP j).1.sort (· ≤ ·)).reverse
  let colorOf : Fin n → Finset (Fin n) := fun b ↦ P1.part b
  let cfg0 : CubeConfig s (Finset (Fin n)) := fun j ↦ (wires0 j).map colorOf
  have hwires_len : ∀ j : Fin s, (wires0 j).length = (eP j).1.card := fun j ↦ by
    simp [wires0]
  have htot0 : totalCubes cfg0 = n := by
    rw [totalCubes_eq_sum]
    have h1' : ∑ j : Fin s, (cfg0 j).length = ∑ C ∈ P0.parts, C.card := by
      calc ∑ j : Fin s, (cfg0 j).length
          = ∑ j : Fin s, (eP j).1.card := Finset.sum_congr rfl fun j _ ↦ by
              simp [cfg0, hwires_len]
        _ = ∑ C : P0.parts, C.1.card := Fintype.sum_equiv eP _ (fun C : P0.parts ↦ C.1.card)
              (fun _ ↦ rfl)
        _ = ∑ C ∈ P0.parts, C.card := Finset.sum_coe_sort P0.parts Finset.card
    rw [h1', P0.sum_card_parts, Finset.card_univ, Fintype.card_fin]
  have hstacks0 : ∀ j : Fin s, (cfg0 j).length < m := by
    intro j
    rw [show (cfg0 j).length = (eP j).1.card by simp [cfg0, hwires_len]]
    exact (card_le_layerArity (eP j).2).trans_lt h0
  have hcolors0 : ∀ D : Finset (Fin n), colorCount cfg0 D < m := by
    intro D
    by_cases hD : D ∈ P1.parts
    · have hcount_eq : colorCount cfg0 D = D.card := by
        rw [colorCount_eq_sum]
        have hpart_count : ∀ j : Fin s,
            (cfg0 j).count D = ((eP j).1.filter fun x ↦ P1.part x = D).card := by
          intro j
          have hnodup : (wires0 j).Nodup := by simp [wires0, Finset.sort_nodup]
          rw [show cfg0 j = (wires0 j).map colorOf from rfl,
            list_count_map_eq_card_filter _ hnodup colorOf D]
          congr 1
          ext x
          simp [wires0, colorOf]
        calc ∑ j : Fin s, (cfg0 j).count D
            = ∑ j : Fin s, ((eP j).1.filter fun x ↦ P1.part x = D).card :=
              Finset.sum_congr rfl fun j _ ↦ hpart_count j
          _ = ∑ C : P0.parts, (C.1.filter fun x ↦ P1.part x = D).card :=
              Fintype.sum_equiv eP _ (fun C : P0.parts ↦ (C.1.filter fun x ↦ P1.part x = D).card)
                (fun _ ↦ rfl)
          _ = ∑ C ∈ P0.parts, (C.filter fun x ↦ P1.part x = D).card :=
              Finset.sum_coe_sort P0.parts (fun C ↦ (C.filter fun x ↦ P1.part x = D).card)
          _ = (P0.parts.biUnion fun C ↦ C.filter fun x ↦ P1.part x = D).card := by
              symm
              exact Finset.card_biUnion fun A hA B hB hne ↦
                Finset.disjoint_filter_filter (P0.disjoint hA hB hne)
          _ = D.card := by
              congr 1
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · rintro ⟨_, _, _, hx⟩
                exact (P1.part_eq_iff_mem hD).mp hx
              · intro hx
                exact ⟨P0.part x, P0.part_mem.mpr (Finset.mem_univ x),
                  P0.mem_part_self.mpr (Finset.mem_univ x), (P1.part_eq_iff_mem hD).mpr hx⟩
      exact hcount_eq ▸ (card_le_layerArity hD).trans_lt h1
    · have hzero : colorCount cfg0 D = 0 := by
        rw [colorCount_eq_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [List.count_eq_zero]
        intro hmem
        obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
        exact hD (hx ▸ P1.part_mem.mpr (Finset.mem_univ x))
      rw [hzero]
      omega
  obtain ⟨r₁, hr₁_le, w₁, hw₁, hw₁0, hAB⟩ := cubes_first_step hn cfg0 htot0 hstacks0 hcolors0
  have hcol_mid : ∀ D : Finset (Fin n), colorCount (w₁ (Fin.last r₁)) D < m := by
    have hmono : ∀ t : Fin (r₁ + 1), ∀ D, colorCount (w₁ t) D ≤ colorCount (w₁ 0) D := by
      intro t
      refine Fin.induction (fun _ ↦ le_rfl) (fun k ih D ↦ ?_) t
      obtain ⟨j, _, hpop⟩ := (isCubeWalk_iff w₁).mp hw₁ k.val k.isLt
      have hstep : w₁ k.succ = popStack (w₁ k.castSucc) j := hpop
      rw [hstep]
      exact (colorCount_popStack_le _ j D).trans (ih D)
    intro D
    exact lt_of_le_of_lt (hmono (Fin.last r₁) D) (hw₁0.symm ▸ hcolors0 D)
  obtain ⟨r₂, w₂, hw₂, hw₂0, hr₂_rem, htop₂⟩ :=
    cubes_second_step (by dsimp [m]; omega) (w₁ (Fin.last r₁)) hcol_mid hAB
  obtain ⟨w, hw, hw0, _, _, hw_ge⟩ := concat_cubeWalk hw₁ hw₂ hw₂0.symm
  have hr₂_ge : n / 2 + 1 ≤ r₂ + 1 := by
    have h1 := totalCubes_cubeWalk hw₁
    have h2 := totalCubes_cubeWalk hw₂
    rw [hw₁0, htot0] at h1
    rw [hw₂0] at h2
    omega
  have h1eval : ∀ (x : Fin n → Bool) (b : Fin n),
      N.evalArray x 1 b = applyLayer P0 x b := by
    intro x b
    have h1s : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    rw [h1s, ComparatorNetwork.evalArray_succ, Fin.castSucc_zero, ComparatorNetwork.evalArray_zero]
  have hlift :
      ∃ xs : Fin (r₁ + r₂ + 1) → Fin n → Bool,
        IsGrowingBranch xs ∧
        ∀ t : Fin (r₁ + r₂ + 1), ∀ j : Fin s,
          (((eP j).1.filter fun b ↦ N.evalArray (xs t) 1 b = false).sort (· ≤ ·)).reverse.map
            colorOf = w t j := by
    have hrec : ∀ L : ℕ, ∀ walk : Fin (L + 1) → CubeConfig s (Finset (Fin n)),
        IsCubeWalk walk → walk 0 = cfg0 →
        ∃ xs : Fin (L + 1) → Fin n → Bool,
          IsGrowingBranch xs ∧
          ∀ t : Fin (L + 1), ∀ j : Fin s,
            (((eP j).1.filter fun b ↦ N.evalArray (xs t) 1 b = false).sort (· ≤ ·)).reverse.map
              colorOf = walk t j := by
      intro L
      induction L with
      | zero =>
        intro walk _ hw0'
        refine ⟨fun _ _ ↦ false, (isGrowingBranch_iff _).mpr fun _ ht ↦ absurd ht (by omega),
          fun t j ↦ ?_⟩
        have ht0 : t = 0 := Fin.ext (by omega)
        subst ht0
        rw [hw0']
        have h1eq : ∀ b : Fin n, N.evalArray (fun _ ↦ false) 1 b = false := by
          intro b
          rw [h1eval, applyLayer_bool_eq_false_iff_rank]
          have hall : ((P0.part b).filter fun x : Fin n ↦ (false : Bool) = false) = P0.part b := by
            simp
          rw [hall]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
          intro heq
          have hm' : b ∈ (P0.part b).filter fun x ↦ x < b := by
            rw [heq]; exact P0.mem_part_self.mpr (Finset.mem_univ b)
          exact lt_irrefl b (Finset.mem_filter.mp hm').2
        have hfilt :
            ((eP j).1.filter fun b ↦ N.evalArray (fun _ ↦ false) 1 b = false) = (eP j).1 :=
          Finset.filter_true_of_mem fun b _ ↦ h1eq b
        rw [hfilt]
      | succ L ih =>
        intro walk hwalk hw0'
        have hpref : IsCubeWalk (fun t : Fin (L + 1) ↦ walk t.castSucc) :=
          (isCubeWalk_iff _).mpr fun t ht ↦ (isCubeWalk_iff walk).mp hwalk t (by omega)
        obtain ⟨xs_prev, hbr_prev, hinv_prev⟩ := ih (fun t ↦ walk t.castSucc) hpref hw0'
        obtain ⟨j, hjne, hpop⟩ := (isCubeWalk_iff walk).mp hwalk L (Nat.lt_succ_self L)
        let x_last := xs_prev (Fin.last L)
        have hinv_j :
            (((eP j).1.filter fun b ↦ N.evalArray x_last 1 b = false).sort (· ≤ ·)).reverse.map
              colorOf = walk ⟨L, by omega⟩ j :=
          hinv_prev (Fin.last L) j
        have hfilt_ne : ((eP j).1.filter fun b ↦ N.evalArray x_last 1 b = false).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hinv_j
          simp only [Finset.sort_empty, List.reverse_nil, List.map_nil] at hinv_j
          exact hjne hinv_j.symm
        have hcard_in_pos : 0 < ((eP j).1.filter fun u ↦ x_last u = false).card := by
          have heq_card := applyLayer_bool_card_false_part P0 x_last (eP j).2
          have hfilt_eq : ((eP j).1.filter fun b ↦ N.evalArray x_last 1 b = false) =
              ((eP j).1.filter fun b ↦ applyLayer P0 x_last b = false) := by
            ext b; simp [h1eval]
          rw [← hfilt_eq] at heq_card
          rw [← heq_card]
          exact Finset.card_pos.mpr hfilt_ne
        obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hcard_in_pos
        rw [Finset.mem_filter] at hu_mem
        obtain ⟨hu_part, hu0⟩ := hu_mem
        obtain ⟨bmax, hbmax_part, hbmax0, hbmax_max, hbmax_upd⟩ :=
          applyLayer_bool_update_true P0 x_last hu0
        have hpart_u : P0.part u = (eP j).1 := P0.part_eq_of_mem (eP j).2 hu_part
        rw [hpart_u] at hbmax_part hbmax_max
        let x_new := Function.update x_last u true
        let xs : Fin (L + 2) → Fin n → Bool := Fin.snoc xs_prev x_new
        refine ⟨xs, ?_, ?_⟩
        · rw [isGrowingBranch_iff]
          intro t ht
          by_cases htL : t < L
          · obtain ⟨q, hq0, hqupd⟩ := (isGrowingBranch_iff xs_prev).mp hbr_prev t (by omega)
            have h1 : xs ⟨t, by omega⟩ = xs_prev ⟨t, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev ⟨t, by omega⟩
            have h2 : xs ⟨t + 1, by omega⟩ = xs_prev ⟨t + 1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev ⟨t + 1, by omega⟩
            exact ⟨q, h1 ▸ hq0, by rw [h1, h2]; exact hqupd⟩
          · have h1 : xs ⟨t, by omega⟩ = x_last := by
              have hidx : (⟨t, by omega⟩ : Fin (L + 2)) = (Fin.last L).castSucc :=
                Fin.ext (by simp; omega)
              rw [hidx]
              exact Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev (Fin.last L)
            have h2 : xs ⟨t + 1, by omega⟩ = x_new := by
              have hidx : (⟨t + 1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) :=
                Fin.ext (by simp; omega)
              rw [hidx]
              exact Fin.snoc_last (α := fun _ ↦ Fin n → Bool) x_new xs_prev
            exact ⟨u, h1 ▸ hu0, by rw [h1, h2]⟩
        · intro t k
          refine Fin.lastCases ?_ ?_ t
          · have hxs_last : xs (Fin.last (L + 1)) = x_new :=
              Fin.snoc_last (α := fun _ ↦ Fin n → Bool) x_new xs_prev
            rw [hxs_last]
            have hwalk_last : walk (Fin.last (L + 1)) = popStack (walk (Fin.last L).castSucc) j :=
              hpop
            rw [hwalk_last]
            have h1new : N.evalArray x_new 1 =
                Function.update (N.evalArray x_last 1) bmax true := by
              funext b
              rw [h1eval, hbmax_upd]
              by_cases hbb : b = bmax
              · subst hbb; simp
              · simp [hbb, h1eval]
            by_cases hkj : k = j
            · subst hkj
              rw [popStack_apply_self, ← hinv_prev (Fin.last L) k]
              set S := (eP k).1.filter fun b ↦ N.evalArray x_last 1 b = false
              have hS_new :
                  ((eP k).1.filter fun b ↦ N.evalArray x_new 1 b = false) = S.erase bmax := by
                ext b
                simp only [S, Finset.mem_filter, Finset.mem_erase, h1new]
                by_cases hbb : b = bmax
                · subst hbb; simp
                · simp [hbb]
              rw [hS_new, ← List.map_tail]
              congr 1
              have hbmax_S : bmax ∈ S :=
                Finset.mem_filter.mpr ⟨hbmax_part, by rw [h1eval]; exact hbmax0⟩
              have hbmax_ge : ∀ x ∈ S, x ≤ bmax := fun x hx ↦ by
                rw [Finset.mem_filter] at hx
                exact hbmax_max x hx.1 (by rw [← h1eval]; exact hx.2)
              have hrev_cons :
                  (S.sort (· ≤ ·)).reverse = bmax :: ((S.erase bmax).sort (· ≤ ·)).reverse := by
                have hsort_eq : S.sort (· ≤ ·) = (S.erase bmax).sort (· ≤ ·) ++ [bmax] := by
                  have hperm : (S.sort (· ≤ ·)).Perm ((S.erase bmax).sort (· ≤ ·) ++ [bmax]) := by
                    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
                    · intro x
                      simp only [Finset.mem_sort, List.mem_append, List.mem_singleton,
                        Finset.mem_erase]
                      by_cases hxb : x = bmax
                      · subst hxb; simp [hbmax_S]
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
                    subst hy; exact hbmax_ge x hx.2
                  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
                    (Finset.pairwise_sort _ _) hpair hperm
                rw [hsort_eq, List.reverse_append, List.reverse_singleton, List.singleton_append]
              rw [hrev_cons, List.tail_cons]
            · rw [popStack_apply_ne _ hkj, ← hinv_prev (Fin.last L) k]
              have hS_same :
                  ((eP k).1.filter fun b ↦ N.evalArray x_new 1 b = false) =
                    ((eP k).1.filter fun b ↦ N.evalArray x_last 1 b = false) := by
                ext b
                simp only [Finset.mem_filter, h1new]
                by_cases hbk : b ∈ (eP k).1
                · have hne : b ≠ bmax := by
                    intro heq; subst heq
                    exact hkj (eP.injective (Subtype.ext
                      (P0.eq_of_mem_parts (eP k).2 (eP j).2 hbk hbmax_part)))
                  simp [hbk, hne]
                · simp [hbk]
              rw [hS_same]
          · intro t'
            have hxs_t : xs t'.castSucc = xs_prev t' :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin n → Bool) x_new xs_prev t'
            rw [hxs_t]
            exact hinv_prev t' k
    exact hrec (r₁ + r₂) w hw (hw0.trans hw₁0)
  obtain ⟨xs, hbranch_full, hinv⟩ := hlift
  let k_target := n / 2 + 2
  let ys : Fin (k_target - 1) → Fin n → Bool := fun t ↦ xs ⟨r₁ + t.val, by omega⟩
  have hbranch_ys : IsGrowingBranch ys := by
    rw [isGrowingBranch_iff]
    intro t ht
    obtain ⟨j, hj0, hupd⟩ := (isGrowingBranch_iff xs).mp hbranch_full (r₁ + t) (by omega)
    refine ⟨j, hj0, ?_⟩
    have hidx : (⟨r₁ + (t + 1), by omega⟩ : Fin (r₁ + r₂ + 1)) = ⟨r₁ + t + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    change xs ⟨r₁ + (t + 1), by omega⟩ = Function.update (xs ⟨r₁ + t, by omega⟩) j true
    rw [hidx]
    exact hupd
  have hacc_ys : ∀ t : Fin (k_target - 1),
      ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧
        N.HasAccess (ys t) (Fin.last 2).castSucc b₁ ∧
        N.HasAccess (ys t) (Fin.last 2).castSucc b₂ := by
    intro t
    have ht_w : w ⟨r₁ + t.val, by omega⟩ = w₂ ⟨t.val, by omega⟩ := hw_ge ⟨t.val, by omega⟩
    have htop_t : HasTwoTopColors (w ⟨r₁ + t.val, by omega⟩) :=
      ht_w.symm ▸ htop₂ ⟨t.val, by omega⟩
    obtain ⟨j₁, j₂, D₁, D₂, hhead1, hhead2, hD_ne⟩ := (hasTwoTopColors_iff _).mp htop_t
    have hget_acc : ∀ (j : Fin s) (D : Finset (Fin n)),
        (w ⟨r₁ + t.val, by omega⟩ j).head? = some D →
        ∃ b ∈ D, N.HasAccess (ys t) (Fin.last 2).castSucc b := by
      intro j D hhead
      have hinv_j := hinv ⟨r₁ + t.val, by omega⟩ j
      set S := (eP j).1.filter fun b ↦ N.evalArray (ys t) 1 b = false
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        change ((S.sort (· ≤ ·)).reverse.map colorOf) = w ⟨r₁ + t.val, by omega⟩ j at hinv_j
        rw [hemp, Finset.sort_empty, List.reverse_nil, List.map_nil] at hinv_j
        rw [← hinv_j] at hhead
        simp at hhead
      have hcard_in : 0 < ((eP j).1.filter fun u ↦ ys t u = false).card := by
        have heq_c := applyLayer_bool_card_false_part P0 (ys t) (eP j).2
        have hfeq : S = ((eP j).1.filter fun b ↦ applyLayer P0 (ys t) b = false) := by
          ext b; simp [S, h1eval]
        rw [← hfeq] at heq_c
        rw [← heq_c]
        exact Finset.card_pos.mpr hS_ne
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_in
      rw [Finset.mem_filter] at hu
      obtain ⟨bmax, hbmax_part, hbmax0, hbmax_max, hbmax_upd⟩ :=
        applyLayer_bool_update_true P0 (ys t) hu.2
      rw [P0.part_eq_of_mem (eP j).2 hu.1] at hbmax_part hbmax_max
      have hbmax_head : ((S.sort (· ≤ ·)).reverse).head? = some bmax := by
        have hbmax_S : bmax ∈ S :=
          Finset.mem_filter.mpr ⟨hbmax_part, by rw [h1eval]; exact hbmax0⟩
        cases hrev : (S.sort (· ≤ ·)).reverse with
        | nil =>
          have hnil : S.sort (· ≤ ·) = [] := by simpa using congrArg List.reverse hrev
          have hmem : bmax ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr hbmax_S
          rw [hnil] at hmem; simp at hmem
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq]
          have ha_S : a ∈ S := (Finset.mem_sort _).mp (by
            have : a ∈ (S.sort (· ≤ ·)).reverse := by rw [hrev]; simp
            exact List.mem_reverse.mp this)
          have hle1 : a ≤ bmax := by
            rw [Finset.mem_filter] at ha_S
            exact hbmax_max a ha_S.1 (by rw [← h1eval]; exact ha_S.2)
          have hle2 : bmax ≤ a := by
            have hdesc : ((S.sort (· ≤ ·)).reverse).Pairwise (· ≥ ·) :=
              List.pairwise_reverse.mpr (Finset.pairwise_sort S (· ≤ ·))
            rw [hrev] at hdesc
            have hb_mem : bmax ∈ a :: tl := by
              rw [← hrev, List.mem_reverse, Finset.mem_sort]
              exact hbmax_S
            rcases List.mem_cons.mp hb_mem with rfl | htl
            · exact le_rfl
            · exact (List.pairwise_cons.mp hdesc).1 bmax htl
          exact le_antisymm hle1 hle2
      have hcolor_bmax : P1.part bmax = D := by
        have hm : ((S.sort (· ≤ ·)).reverse.map colorOf).head? = some D := by
          change ((S.sort (· ≤ ·)).reverse.map colorOf) = w ⟨r₁ + t.val, by omega⟩ j at hinv_j
          rw [hinv_j]; exact hhead
        rw [List.head?_map, hbmax_head] at hm
        simpa [colorOf] using hm
      have hacc1 : N.HasAccess (ys t) (1 : Fin 3).castSucc bmax := by
        rw [ComparatorNetwork.hasAccess_iff]
        have h1eq : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
        rw [h1eq, h1eval]
        refine ⟨hbmax0, u, hu.2, ?_⟩
        rw [h1eval, hbmax_upd, Function.update_self]
      obtain ⟨b', hb'_part, hb'_acc⟩ := N.hasAccess_succ_of_hasAccess hacc1
      have hb'_D : b' ∈ D := hcolor_bmax ▸ hb'_part
      have h2eq : (1 : Fin 3).succ = (Fin.last 2).castSucc := rfl
      exact ⟨b', hb'_D, h2eq ▸ hb'_acc⟩
    obtain ⟨b₁, hb₁D, hacc1⟩ := hget_acc j₁ D₁ hhead1
    obtain ⟨b₂, hb₂D, hacc2⟩ := hget_acc j₂ D₂ hhead2
    have hD1_mem : D₁ ∈ P1.parts := by
      have hinv1 := hinv ⟨r₁ + t.val, by omega⟩ j₁
      have hmem : D₁ ∈ w ⟨r₁ + t.val, by omega⟩ j₁ := List.mem_of_head? hhead1
      rw [← hinv1] at hmem
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
      exact hx ▸ P1.part_mem.mpr (Finset.mem_univ x)
    have hD2_mem : D₂ ∈ P1.parts := by
      have hinv2 := hinv ⟨r₁ + t.val, by omega⟩ j₂
      have hmem : D₂ ∈ w ⟨r₁ + t.val, by omega⟩ j₂ := List.mem_of_head? hhead2
      rw [← hinv2] at hmem
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
      exact hx ▸ P1.part_mem.mpr (Finset.mem_univ x)
    have hb_ne : b₁ ≠ b₂ := fun h ↦ hD_ne (P1.eq_of_mem_parts hD1_mem hD2_mem hb₁D (h ▸ hb₂D))
    exact ⟨b₁, b₂, hb_ne, hacc1, hacc2⟩
  exact N.last_layer_arity_ge_of_growing_branch hN (by omega) hbranch_ys hacc_ys

/-- **Depth-3 Lower Bound**: For all `n ≥ 3`, every depth-3 sorting
network on `n` inputs has arity at least `⌈n / 2⌉`. -/
theorem depth3_lower_bound {n : ℕ} (hn : 3 ≤ n) (N : ComparatorNetwork n 3) (hN : N.IsSorting) :
    (n + 1) / 2 ≤ N.arity := by
  by_contra hlt
  have hlt' : N.arity < (n + 1) / 2 := not_le.mp hlt
  have h0 : layerArity (N.layers 0) < (n + 1) / 2 := (N.layerArity_le_arity 0).trans_lt hlt'
  have h1 : layerArity (N.layers 1) < (n + 1) / 2 := (N.layerArity_le_arity 1).trans_lt hlt'
  obtain ⟨C, hC_mem, hC_card⟩ := depth3_last_layer_lower_bound hn N hN h0 h1
  have hC_le : C.card ≤ N.arity := N.card_le_arity hC_mem
  omega

/-- Exact minimal arity of a depth-3 sorting network: for every `n ≠ 2`, the minimal
arity of a depth-3 sorting network on `n` inputs is `⌈n / 2⌉`. -/
theorem minArity_depth3 {n : ℕ} (hn : n ≠ 2) : minArity 3 n = (n + 1) / 2 := by
  rw [minArity_eq_iff (by decide)]
  constructor
  · obtain ⟨N, hN, hNar⟩ := depth3_upper_bound n
    simp only [hn, ↓reduceIte] at hNar
    exact ⟨N, hN, hNar⟩
  · intro N hN
    rcases n with _ | _ | _ | n'
    · omega
    · exact N.arity_pos_of_pos (by decide) (by decide)
    · exact absurd rfl hn
    · exact depth3_lower_bound (by omega) N hN

/-- Unified exact formula for the minimal arity of a depth-3 sorting network for all `n ≥ 2`:
`minArity 3 n = max 2 ⌈n / 2⌉`. -/
theorem minArity_depth3_ge_two {n : ℕ} (hn : 2 ≤ n) :
    minArity 3 n = max 2 ((n + 1) / 2) := by
  by_cases h2 : n = 2
  · subst h2; simpa using minArity_depth3_two
  · rw [minArity_depth3 h2]
    omega

end CslibFrontier.Computability.Circuit.SortingNetwork
