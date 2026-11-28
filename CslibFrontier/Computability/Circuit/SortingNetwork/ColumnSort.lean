/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SortingNetwork.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Layer ColumnSort Sorting Networks

Constructs the 4-layer ColumnSort network on `2 s³` wires of arity at most `2 s²` and derives
the explicit depth-4 sorting network arity upper bound `8 n^{2/3}` for all `n`.

## Main definitions

* `columnSortNetwork`: 4-layer ColumnSort network on `s * (2 * (s * s))` wires.

## Main results

* `columnSortNetwork_arity_le`: every comparator in `columnSortNetwork s` has size at most
  `2 * s²`.
* `columnSortNetwork_isSorting`: `columnSortNetwork s` sorts every input array.
* `depth4_upper_bound`: for every `n`, there exists a depth-4 sorting network on `n` wires of
  arity at most `8 * n^{2/3}`.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-- Explicit depth-4 ColumnSort comparator network on `s * (2 * (s * s))` wires:
1. Sort contiguous column blocks of size `r = 2 * s ^ 2`.
2. Sort residue classes modulo `s` (size `r`).
3. Sort contiguous column blocks of size `r`.
4. Sort half-column-shifted blocks of size at most `r`. -/
def columnSortNetwork (s : ℕ) : ComparatorNetwork (s * (2 * (s * s))) 4 where
  layers
    | ⟨0, _⟩ => layerOfFun fun k : Fin (s * (2 * (s * s))) ↦ k.val / (2 * (s * s))
    | ⟨1, _⟩ => layerOfFun fun k : Fin (s * (2 * (s * s))) ↦ k.val % s
    | ⟨2, _⟩ => layerOfFun fun k : Fin (s * (2 * (s * s))) ↦ k.val / (2 * (s * s))
    | ⟨3, _⟩ => layerOfFun fun k : Fin (s * (2 * (s * s))) ↦ (k.val + s * s) / (2 * (s * s))

private theorem card_part_layerOfFun_le {n m : ℕ} {ι : Type*} [DecidableEq ι]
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

theorem columnSortNetwork_arity_le (s : ℕ) :
    (columnSortNetwork s).arity ≤ 2 * (s * s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (columnSortNetwork 0).arity_le_n.trans (by simp)
  set h := s * s
  set r := 2 * h
  have hr : 0 < r := by positivity
  rw [ComparatorNetwork.arity_le_iff]
  intro a I hI
  refine (card_le_layerArity hI).trans ?_
  fin_cases a
  · -- Layer 0: blocks `k / r`
    refine card_part_layerOfFun_le (fun k : Fin (s * r) ↦ k.val / r)
      (fun k : Fin (s * r) ↦ ⟨k.val % r, Nat.mod_lt _ hr⟩) ?_
    intro x y hdiv hmod
    have hm : x.val % r = y.val % r := congrArg Fin.val hmod
    exact Fin.ext (by
      rw [← Nat.div_add_mod x.val r, ← Nat.div_add_mod y.val r, hdiv, hm])
  · -- Layer 1: residue classes `k % s`
    refine card_part_layerOfFun_le (fun k : Fin (s * r) ↦ k.val % s)
      (fun k : Fin (s * r) ↦ ⟨k.val / s, Nat.div_lt_of_lt_mul k.isLt⟩) ?_
    intro x y hmod hdiv
    have hd : x.val / s = y.val / s := congrArg Fin.val hdiv
    exact Fin.ext (by
      rw [← Nat.div_add_mod x.val s, ← Nat.div_add_mod y.val s, hmod, hd])
  · -- Layer 2: blocks `k / r`
    refine card_part_layerOfFun_le (fun k : Fin (s * r) ↦ k.val / r)
      (fun k : Fin (s * r) ↦ ⟨k.val % r, Nat.mod_lt _ hr⟩) ?_
    intro x y hdiv hmod
    have hm : x.val % r = y.val % r := congrArg Fin.val hmod
    exact Fin.ext (by
      rw [← Nat.div_add_mod x.val r, ← Nat.div_add_mod y.val r, hdiv, hm])
  · -- Layer 3: shifted blocks `(k + h) / r`
    refine card_part_layerOfFun_le (fun k : Fin (s * r) ↦ (k.val + h) / r)
      (fun k : Fin (s * r) ↦ ⟨(k.val + h) % r, Nat.mod_lt _ hr⟩) ?_
    intro x y hdiv hmod
    have hm : (x.val + h) % r = (y.val + h) % r := congrArg Fin.val hmod
    exact Fin.ext (by
      have hadd : x.val + h = y.val + h := by
        rw [← Nat.div_add_mod (x.val + h) r, ← Nat.div_add_mod (y.val + h) r, hdiv, hm]
      omega)

private theorem card_filter_mod_range_bounds {z s c' : ℕ} (hs : 0 < s) (hc' : c' < s) :
    z / s ≤ ((Finset.range z).filter fun i ↦ i % s = c').card ∧
    ((Finset.range z).filter fun i ↦ i % s = c').card ≤ z / s + 1 := by
  constructor
  · rw [← Finset.card_range (z / s)]
    refine Finset.card_le_card_of_injOn (fun u ↦ u * s + c') ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_range] at hu
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      refine ⟨?_, ?_⟩
      · have h1 : (u + 1) * s ≤ (z / s) * s := Nat.mul_le_mul_right s hu
        have h2 : (z / s) * s ≤ z := Nat.div_mul_le_self z s
        nlinarith
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
    · intro u₁ _ u₂ _ heq
      dsimp only at heq
      have hmul : u₁ * s = u₂ * s := by omega
      exact Nat.eq_of_mul_eq_mul_right hs hmul
  · rw [← Finset.card_range (z / s + 1)]
    refine Finset.card_le_card_of_injOn (fun i ↦ i / s) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi.1.le)
    · intro i₁ hi₁ i₂ hi₂ hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
      dsimp only at hdiv
      rw [← Nat.div_add_mod i₁ s, ← Nat.div_add_mod i₂ s, hdiv, hi₁.2, hi₂.2]

private theorem rank_div_layer {s r : ℕ} (hr : 0 < r) (k : Fin (s * r)) :
    (((layerOfFun fun x : Fin (s * r) ↦ x.val / r).part k).filter fun x ↦ x < k).card =
      k.val % r := by
  rw [part_layerOfFun_eq_filter]
  rw [← Finset.card_range (k.val % r)]
  refine Finset.card_bij (fun x _ ↦ x.val % r) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    rw [Finset.mem_range]
    have hdiv : x.val / r = k.val / r := hx.1.2
    have hlt : x.val < k.val := hx.2
    rw [← Nat.div_add_mod x.val r, ← Nat.div_add_mod k.val r, hdiv] at hlt
    omega
  · intro x₁ hx₁ x₂ hx₂ hmod
    rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    have hdiv : x₁.val / r = x₂.val / r := hx₁.1.2.trans hx₂.1.2.symm
    exact Fin.ext (by
      rw [← Nat.div_add_mod x₁.val r, ← Nat.div_add_mod x₂.val r, hdiv, hmod])
  · intro m hm
    rw [Finset.mem_range] at hm
    have hlt_k : r * (k.val / r) + m < k.val := by
      have hk_eq := Nat.div_add_mod k.val r
      omega
    let x : Fin (s * r) := ⟨r * (k.val / r) + m, lt_trans hlt_k k.isLt⟩
    have hm_lt_r : m < r := lt_trans hm (Nat.mod_lt _ hr)
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, hlt_k⟩
      change (r * (k.val / r) + m) / r = k.val / r
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hm_lt_r, add_zero]
    · change (r * (k.val / r) + m) % r = m
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt_r]

private theorem rank_mod_layer {s r : ℕ} (hs : 0 < s) (k : Fin (s * r)) :
    (((layerOfFun fun x : Fin (s * r) ↦ x.val % s).part k).filter fun x ↦ x < k).card =
      k.val / s := by
  rw [part_layerOfFun_eq_filter]
  rw [← Finset.card_range (k.val / s)]
  refine Finset.card_bij (fun x _ ↦ x.val / s) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    rw [Finset.mem_range]
    have hmod : x.val % s = k.val % s := hx.1.2
    have hlt : x.val < k.val := hx.2
    have hx_eq := Nat.div_add_mod x.val s
    have hk_eq := Nat.div_add_mod k.val s
    nlinarith
  · intro x₁ hx₁ x₂ hx₂ hdiv
    rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    have hmod : x₁.val % s = x₂.val % s := hx₁.1.2.trans hx₂.1.2.symm
    exact Fin.ext (by
      rw [← Nat.div_add_mod x₁.val s, ← Nat.div_add_mod x₂.val s, hdiv, hmod])
  · intro m hm
    rw [Finset.mem_range] at hm
    have hlt_k : s * m + k.val % s < k.val := by
      have hk_eq := Nat.div_add_mod k.val s
      nlinarith
    let x : Fin (s * r) := ⟨s * m + k.val % s, lt_trans hlt_k k.isLt⟩
    have hmod_lt : k.val % s < s := Nat.mod_lt _ hs
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, hlt_k⟩
      change (s * m + k.val % s) % s = k.val % s
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    · change (s * m + k.val % s) / s = m
      rw [Nat.mul_add_div hs, Nat.div_eq_of_lt hmod_lt, add_zero]

private theorem applyLayer_eq_false_of_all_false {n : ℕ} (P : ComparatorLayer n)
    (v : Fin n → Bool) (k : Fin n) (hall : ∀ x ∈ P.part k, v x = false) :
    applyLayer P v k = false := by
  rw [applyLayer_bool_eq_false_iff_rank]
  have hfilt : ((P.part k).filter fun x ↦ v x = false) = P.part k :=
    Finset.filter_true_of_mem hall
  rw [hfilt]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hk : k ∈ (P.part k).filter fun x ↦ x < k := by
    rw [heq]; exact P.mem_part_self.mpr (Finset.mem_univ k)
  exact lt_irrefl k (Finset.mem_filter.mp hk).2

private theorem applyLayer_eq_true_of_all_true {n : ℕ} (P : ComparatorLayer n)
    (v : Fin n → Bool) (k : Fin n) (hall : ∀ x ∈ P.part k, v x = true) :
    applyLayer P v k = true := by
  rw [applyLayer_bool_eq_true_iff_rank]
  have hfilt : ((P.part k).filter fun x ↦ v x = false) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    rw [hall x hx]
    decide
  rw [hfilt, Finset.card_empty]
  exact Nat.zero_le _

/-- Monotonicity criterion for a block-partitioned layer: if `v` is `false` on every block `< b`
and `true` on every block `> b`, then sorting each block yields a globally monotone array. -/
private theorem monotone_applyLayer_of_single_dirty_block {n : ℕ}
    (f : Fin n → ℕ) (hf : Monotone f) (b : ℕ) (v : Fin n → Bool)
    (hlo : ∀ k : Fin n, f k < b → v k = false)
    (hhi : ∀ k : Fin n, b < f k → v k = true) :
    Monotone (applyLayer (layerOfFun f) v) := by
  have hval_lo : ∀ k : Fin n, f k < b → applyLayer (layerOfFun f) v k = false := by
    intro k hk
    apply applyLayer_eq_false_of_all_false
    intro x hx
    rw [mem_part_layerOfFun_iff] at hx
    exact hlo x (hx.symm ▸ hk)
  have hval_hi : ∀ k : Fin n, b < f k → applyLayer (layerOfFun f) v k = true := by
    intro k hk
    apply applyLayer_eq_true_of_all_true
    intro x hx
    rw [mem_part_layerOfFun_iff] at hx
    exact hhi x (hx.symm ▸ hk)
  intro i j hij
  rcases lt_trichotomy (f i) b with hi_lt | hi_eq | hi_gt
  · rw [hval_lo i hi_lt]; simp
  · rcases lt_trichotomy (f j) b with hj_lt | hj_eq | hj_gt
    · have := hf hij; omega
    · have hpart : (layerOfFun f).part i ∈ (layerOfFun f).parts :=
        (layerOfFun f).part_mem.mpr (Finset.mem_univ i)
      have hj_mem : j ∈ (layerOfFun f).part i :=
        (mem_part_layerOfFun_iff f i j).mpr (hj_eq.trans hi_eq.symm)
      exact applyLayer_monotoneOn_part (layerOfFun f) v hpart
        ((layerOfFun f).mem_part_self.mpr (Finset.mem_univ i)) hj_mem hij
    · rw [hval_hi j hj_gt]; simp
  · have hj_gt : b < f j := lt_of_lt_of_le hi_gt (hf hij)
    rw [hval_hi i hi_gt, hval_hi j hj_gt]

/-- Leighton's ColumnSort network sorts every integer sequence. -/
theorem columnSortNetwork_isSorting (s : ℕ) : (columnSortNetwork s).IsSorting := by
  rw [ComparatorNetwork.isSorting_iff_bool]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · intro v i; exact Fin.elim0 i
  let h := s * s
  let r := 2 * h
  have hr : 0 < r := by positivity
  intro v
  let L0 : ComparatorLayer (s * r) := layerOfFun fun k : Fin (s * r) ↦ k.val / r
  let L1 : ComparatorLayer (s * r) := layerOfFun fun k : Fin (s * r) ↦ k.val % s
  let L3 : ComparatorLayer (s * r) := layerOfFun fun k : Fin (s * r) ↦ (k.val + h) / r
  let v1 := applyLayer L0 v
  let v2 := applyLayer L1 v1
  let v3 := applyLayer L0 v2
  let v4 := applyLayer L3 v3
  have heval : (columnSortNetwork s).eval v = v4 := by
    rw [ComparatorNetwork.eval_eq_evalArray_last]
    have h4 : (Fin.last 4 : Fin 5) = (3 : Fin 4).succ := rfl
    have h3 : (3 : Fin 4).castSucc = (2 : Fin 4).succ := rfl
    have h2 : (2 : Fin 4).castSucc = (1 : Fin 4).succ := rfl
    have h1 : (1 : Fin 4).castSucc = (0 : Fin 4).succ := rfl
    rw [h4, ComparatorNetwork.evalArray_succ, h3, ComparatorNetwork.evalArray_succ,
      h2, ComparatorNetwork.evalArray_succ, h1, ComparatorNetwork.evalArray_succ,
      Fin.castSucc_zero, ComparatorNetwork.evalArray_zero]
    rfl
  rw [heval]
 -- Step 1: characterize `v1` using block zero counts `z c`.
  let z : Fin s → ℕ := fun c ↦
    (Finset.univ.filter fun x : Fin (s * r) ↦ x.val / r = c.val ∧ v x = false).card
  have hz_le_r : ∀ c : Fin s, z c ≤ r := by
    intro c
    have hcard : z c ≤ (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_le_card_of_injOn (fun x : Fin (s * r) ↦ ⟨x.val % r, Nat.mod_lt _ hr⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro x hx y hy hmod
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      have hm : x.val % r = y.val % r := congrArg Fin.val hmod
      have hdiv : x.val / r = y.val / r := hx.2.1.trans hy.2.1.symm
      exact Fin.ext (by
        rw [← Nat.div_add_mod x.val r, ← Nat.div_add_mod y.val r, hdiv, hm])
    simpa using hcard
  have hv1_iff : ∀ k : Fin (s * r),
      v1 k = false ↔ k.val % r < z ⟨k.val / r, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩ := by
    intro k
    rw [show v1 k = applyLayer L0 v k from rfl, applyLayer_bool_eq_false_iff_rank,
      rank_div_layer hr k, part_layerOfFun_eq_filter]
    suffices hfilt :
        ((Finset.univ.filter fun j : Fin (s * r) ↦ j.val / r = k.val / r).filter
          fun x ↦ v x = false) =
        (Finset.univ.filter fun x : Fin (s * r) ↦ x.val / r = k.val / r ∧ v x = false) by
      rw [hfilt]
    ext x
    simp
 -- Step 2: characterize `v2` and bound residue-class zero counts `Z c'`.
  let Z : Fin s → ℕ := fun c' ↦
    (Finset.univ.filter fun x : Fin (s * r) ↦ x.val % s = c'.val ∧ v1 x = false).card
  have hv2_iff : ∀ k : Fin (s * r),
      v2 k = false ↔ k.val / s < Z ⟨k.val % s, Nat.mod_lt _ hs⟩ := by
    intro k
    rw [show v2 k = applyLayer L1 v1 k from rfl, applyLayer_bool_eq_false_iff_rank,
      rank_mod_layer hs k, part_layerOfFun_eq_filter]
    suffices hfilt :
        ((Finset.univ.filter fun j : Fin (s * r) ↦ j.val % s = k.val % s).filter
          fun x ↦ v1 x = false) =
        (Finset.univ.filter fun x : Fin (s * r) ↦ x.val % s = k.val % s ∧ v1 x = false) by
      rw [hfilt]
    ext x
    simp
 -- Decompose `Z c'` across blocks `c: Fin s`.
  let Q : ℕ := ∑ c : Fin s, z c / s
  have hZ_bounds : ∀ c' : Fin s, Q ≤ Z c' ∧ Z c' ≤ Q + s := by
    intro c'
    have hsplit : Z c' = ∑ c : Fin s,
        ((Finset.range (z c)).filter fun i ↦ i % s = c'.val).card := by
      have hbi :
          (Finset.univ.filter fun x : Fin (s * r) ↦ x.val % s = c'.val ∧ v1 x = false) =
            Finset.univ.biUnion fun c : Fin s ↦
              Finset.univ.filter fun x : Fin (s * r) ↦
                x.val / r = c.val ∧ x.val % s = c'.val ∧ v1 x = false := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hx
          exact ⟨⟨x.val / r, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩, rfl, hx⟩
        · rintro ⟨_, _, hx⟩
          exact hx
      change (Finset.univ.filter fun x : Fin (s * r) ↦ x.val % s = c'.val ∧ v1 x = false).card = _
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        refine Finset.card_bij (fun x _ ↦ x.val % r) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_filter, Finset.mem_range]
          have hdiv : x.val / r = c.val := hx.2.1
          have hlt : x.val % r < z c := by
            have hiff := (hv1_iff x).mp hx.2.2.2
            have heq : (⟨x.val / r, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩ : Fin s) = c :=
              Fin.ext hdiv
            rwa [heq] at hiff
          have hmod_eq : (x.val % r) % s = x.val % s := by
            have hdiv_s : s ∣ r := ⟨2 * s, by dsimp [r, h]; ring⟩
            exact Nat.mod_mod_of_dvd x.val hdiv_s
          exact ⟨hlt, hmod_eq.trans hx.2.2.1⟩
        · intro x₁ hx₁ x₂ hx₂ hm
          rw [Finset.mem_filter] at hx₁ hx₂
          have hdiv : x₁.val / r = x₂.val / r := hx₁.2.1.trans hx₂.2.1.symm
          exact Fin.ext (by
            rw [← Nat.div_add_mod x₁.val r, ← Nat.div_add_mod x₂.val r, hdiv, hm])
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          have hi_lt_r : i < r := lt_of_lt_of_le hi.1 (hz_le_r c)
          have hbound : c.val * r + i < s * r := by
            have hc1 : c.val + 1 ≤ s := c.isLt
            have hmul : (c.val + 1) * r ≤ s * r := Nat.mul_le_mul_right r hc1
            linarith
          let x : Fin (s * r) := ⟨c.val * r + i, hbound⟩
          have hx_div : x.val / r = c.val := by
            change (c.val * r + i) / r = c.val
            rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hi_lt_r, add_zero]
          have hx_mod_r : x.val % r = i := by
            change (c.val * r + i) % r = i
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt_r]
          have hx_mod_s : x.val % s = c'.val := by
            have hdiv_s : s ∣ r := ⟨2 * s, by dsimp [r, h]; ring⟩
            have h1 : (x.val % r) % s = x.val % s := Nat.mod_mod_of_dvd x.val hdiv_s
            rw [← h1, hx_mod_r]
            exact hi.2
          refine ⟨x, ?_, hx_mod_r⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hx_div, hx_mod_s, ?_⟩
          rw [hv1_iff]
          have heq : (⟨x.val / r, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩ : Fin s) = c :=
            Fin.ext hx_div
          rw [heq, hx_mod_r]
          exact hi.1
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hne (Fin.ext (hx₁.2.1.symm.trans hx₂.2.1))
    rw [hsplit]
    constructor
    · exact Finset.sum_le_sum fun c _ ↦ (card_filter_mod_range_bounds hs c'.isLt).1
    · calc ∑ c : Fin s, ((Finset.range (z c)).filter fun i ↦ i % s = c'.val).card
          ≤ ∑ c : Fin s, (z c / s + 1) :=
            Finset.sum_le_sum fun c _ ↦ (card_filter_mod_range_bounds hs c'.isLt).2
        _ = Q + s := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
 -- Step 3: derive dirty interval `[L, L + h)` for `v2`.
  set L := Q * s
  have hv2_lo : ∀ k : Fin (s * r), k.val < L → v2 k = false := by
    intro k hk
    rw [hv2_iff]
    have hdiv_lt : k.val / s < Q := Nat.div_lt_of_lt_mul (by dsimp [L] at hk; linarith)
    exact lt_of_lt_of_le hdiv_lt (hZ_bounds ⟨k.val % s, Nat.mod_lt _ hs⟩).1
  have hv2_hi : ∀ k : Fin (s * r), L + h ≤ k.val → v2 k = true := by
    intro k hk
    by_contra hne
    have hf : v2 k = false := by cases h2 : v2 k <;> simp_all
    rw [hv2_iff] at hf
    have hle_div : Q + s ≤ k.val / s := by
      have hmul : (Q + s) * s ≤ k.val := by dsimp [L, h] at hk ⊢; linarith
      exact (Nat.le_div_iff_mul_le hs).mpr hmul
    have hZle := (hZ_bounds ⟨k.val % s, Nat.mod_lt _ hs⟩).2
    omega
 -- Step 4: case split on `L % r ≤ h` vs `h < L % r`.
  let c0 := L / r
  by_cases hmod : L % r ≤ h
  · -- Case 1: `[L, L + h)` lies inside block `c0`, so Layer 2 already sorts globally!
    have hv3_mono : Monotone v3 := by
      refine monotone_applyLayer_of_single_dirty_block (fun k : Fin (s * r) ↦ k.val / r)
        (fun a b hab ↦ Nat.div_le_div_right hab) c0 v2 ?_ ?_
      · intro k hk
        apply hv2_lo
        have h1 : k.val < c0 * r := (Nat.div_lt_iff_lt_mul hr).mp hk
        have h2 : c0 * r ≤ L := Nat.div_mul_le_self L r
        omega
      · intro k hk
        apply hv2_hi
        have h1 : (c0 + 1) * r ≤ k.val := (Nat.le_div_iff_mul_le hr).mp hk
        have h2 : r * c0 + L % r = L := Nat.div_add_mod L r
        have h3 : r = 2 * h := rfl
        nlinarith
    have hv4_eq : v4 = v3 := applyLayer_eq_self_of_monotone L3 hv3_mono
    rw [hv4_eq]
    exact hv3_mono
  · -- Case 2: `h < L % r`, so after Layer 2 the dirty interval is `[c0*r + h, (c0+1)*r + h)`,
 -- which is a single shifted block `c0 + 1` of Layer 3!
    have hL_gt : c0 * r + h < L := by
      have h1 : r * c0 + L % r = L := Nat.div_add_mod L r
      nlinarith
    have hLh_lt : L + h < (c0 + 1) * r + h := by
      have h1 : r * c0 + L % r = L := Nat.div_add_mod L r
      have h2 := Nat.mod_lt L hr
      nlinarith
    have hv3_lo : ∀ k : Fin (s * r), (k.val + h) / r < c0 + 1 → v3 k = false := by
      intro k hk
      have hk_lt : k.val < c0 * r + h := by
        have h1 : k.val + h < (c0 + 1) * r := (Nat.div_lt_iff_lt_mul hr).mp hk
        have h2 : r = 2 * h := rfl
        nlinarith
      by_cases hkc : k.val / r < c0
      · apply applyLayer_eq_false_of_all_false
        intro x hx
        rw [mem_part_layerOfFun_iff] at hx
        apply hv2_lo
        have h1 : x.val < c0 * r := (Nat.div_lt_iff_lt_mul hr).mp (hx.symm ▸ hkc)
        omega
      · have hkeq : k.val / r = c0 := by
          have h1 : k.val < (c0 + 1) * r := by
            have h2 : r = 2 * h := rfl; nlinarith
          have h2 : k.val / r < c0 + 1 := (Nat.div_lt_iff_lt_mul hr).mpr h1
          omega
        rw [show v3 k = applyLayer L0 v2 k from rfl, applyLayer_bool_eq_false_iff_rank,
          rank_div_layer hr k]
        have hk_mod : k.val % r < h := by
          have h1 := Nat.div_add_mod k.val r
          nlinarith
 -- Show `(L0.part k).filter (v2 · = false)` has at least `h` elements:
 -- `c0 * r + m` for `m < h`.
        have hc0_lt_s : c0 < s := by
          rw [← hkeq]
          exact Nat.div_lt_of_lt_mul (by linarith [k.isLt])
        have hcard_ge : h ≤ ((L0.part k).filter fun x ↦ v2 x = false).card := by
          have hcard_range : (Finset.univ : Finset (Fin h)).card = h := by simp
          rw [← hcard_range]
          refine Finset.card_le_card_of_injOn (fun m : Fin h ↦ ⟨c0 * r + m.val, by
            have hc1 : c0 + 1 ≤ s := hc0_lt_s
            have hmul : (c0 + 1) * r ≤ s * r := Nat.mul_le_mul_right r hc1
            have : r = 2 * h := rfl
            nlinarith [m.isLt]⟩) ?_ ?_
          · intro m _
            rw [Finset.mem_coe, Finset.mem_filter, mem_part_layerOfFun_iff]
            have hm_lt_r : m.val < r := by have := m.isLt; omega
            refine ⟨?_, hv2_lo _ (by change c0 * r + m.val < L; have := m.isLt; omega)⟩
            change (c0 * r + m.val) / r = k.val / r
            rw [hkeq, Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hm_lt_r, add_zero]
          · intro m₁ _ m₂ _ heq
            have hv := congrArg Fin.val heq
            dsimp only at hv
            exact Fin.ext (by omega)
        omega
    have hv3_hi : ∀ k : Fin (s * r), c0 + 1 < (k.val + h) / r → v3 k = true := by
      intro k hk
      have hk_ge : (c0 + 1) * r + h ≤ k.val := by
        have h1 : (c0 + 2) * r ≤ k.val + h := (Nat.le_div_iff_mul_le hr).mp hk
        have h2 : r = 2 * h := rfl
        nlinarith
      by_cases hkc : c0 + 1 < k.val / r
      · apply applyLayer_eq_true_of_all_true
        intro x hx
        rw [mem_part_layerOfFun_iff] at hx
        apply hv2_hi
        have h1 : (c0 + 2) * r ≤ x.val := (Nat.le_div_iff_mul_le hr).mp (hx.symm ▸ hkc)
        have h2 : r = 2 * h := rfl
        nlinarith
      · have hkeq : k.val / r = c0 + 1 := by
          have h1 : (c0 + 1) * r ≤ k.val := by omega
          have h2 : c0 + 1 ≤ k.val / r := (Nat.le_div_iff_mul_le hr).mpr h1
          omega
        rw [show v3 k = applyLayer L0 v2 k from rfl, applyLayer_bool_eq_true_iff_rank,
          rank_div_layer hr k]
        have hk_mod : h ≤ k.val % r := by
          have h1 := Nat.div_add_mod k.val r
          nlinarith
 -- Every `false` entry `x ∈ L0.part k` must satisfy `x.val < L + h < (c0+1)*r + h`, hence
 -- `x.val % r < h`, so there are at most `h` of them.
        have hcard_le : ((L0.part k).filter fun x ↦ v2 x = false).card ≤ h := by
          rw [← Finset.card_range h]
          refine Finset.card_le_card_of_injOn (fun x : Fin (s * r) ↦ x.val % r) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter, mem_part_layerOfFun_iff] at hx
            rw [Finset.mem_coe, Finset.mem_range]
            have hx_lt : x.val < L + h := by
              by_contra hge
              have ht := hv2_hi x (not_lt.mp hge)
              rw [ht] at hx
              exact absurd hx.2 (by decide)
            have hdiv : x.val / r = c0 + 1 := hx.1.trans hkeq
            have h1 := Nat.div_add_mod x.val r
            nlinarith
          · intro x₁ hx₁ x₂ hx₂ hmod_eq
            rw [Finset.mem_coe, Finset.mem_filter, mem_part_layerOfFun_iff] at hx₁ hx₂
            dsimp only at hmod_eq
            have hdiv : x₁.val / r = x₂.val / r := hx₁.1.trans hx₂.1.symm
            exact Fin.ext (by
              rw [← Nat.div_add_mod x₁.val r, ← Nat.div_add_mod x₂.val r, hdiv, hmod_eq])
        omega
    exact monotone_applyLayer_of_single_dirty_block
      (fun k : Fin (s * r) ↦ (k.val + h) / r)
      (fun a b hab ↦ Nat.div_le_div_right (Nat.add_le_add_right hab h))
      (c0 + 1) v3 hv3_lo hv3_hi

/-- **Depth-4 Upper Bound**: For every `n: ℕ`, there exists a depth-4
sorting network on `n` inputs of arity at most `8 * n ^ (2 / 3)`. -/
theorem depth4_upper_bound (n : ℕ) :
    ∃ N : ComparatorNetwork n 4, N.IsSorting ∧ (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨trivialSortingNetwork 0 4, trivialSortingNetwork_isSorting (by decide), ?_⟩
    have h0 : (trivialSortingNetwork 0 4).arity = 0 :=
      Nat.eq_zero_of_le_zero (trivialSortingNetwork 0 4).arity_le_n
    rw [h0]
    simp only [Nat.cast_zero]
    positivity
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.one_le_rpow hn1 (by norm_num)
  let s : ℕ := Nat.floor x + 1
  have hs_gt : x < (s : ℝ) := by
    simpa [s] using Nat.lt_floor_add_one x
  have hs_le : (s : ℝ) ≤ 2 * x := by
    have hf : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hcast : (s : ℝ) = (Nat.floor x : ℝ) + 1 := by simp [s]
    linarith
  have hn_le : n ≤ s * (2 * (s * s)) := by
    have hn_lt_cube : (n : ℝ) < (s : ℝ) ^ 3 := by
      have hxcube : x ^ 3 = (n : ℝ) := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      rw [← hxcube]
      exact pow_lt_pow_left₀ hs_gt (by linarith) (by decide)
    have hn_lt_nat : n < s ^ 3 := by exact_mod_cast hn_lt_cube
    have hcube : s ^ 3 ≤ s * (2 * (s * s)) := by
      have : s ^ 3 = s * (s * s) := by ring
      linarith
    omega
  obtain ⟨M, hM, hMar⟩ := ComparatorNetwork.exists_restrict_of_le hn_le
    (columnSortNetwork s) (columnSortNetwork_isSorting s)
  refine ⟨M, hM, ?_⟩
  have hMar_le : (M.arity : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by
    have hnat : M.arity ≤ 2 * (s * s) := hMar.trans (columnSortNetwork_arity_le s)
    have hR : (M.arity : ℝ) ≤ (2 * (s * s) : ℕ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hx_sq : x ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hs_sq : (s : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  linarith

end CslibFrontier.Computability.Circuit.SortingNetwork
