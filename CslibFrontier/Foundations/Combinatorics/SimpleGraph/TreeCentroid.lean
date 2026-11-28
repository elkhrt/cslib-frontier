module

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bin Packing, Weighted Tree Centroids, and Two-Weight Forest Separators

Combinatorial partitioning and separator theorems for finite weighted sets, trees, and forests.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.treeBranch`: vertices on one side of a tree
  edge after deleting that edge.

## Main results

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.greedy_two_bin_packing`: 1D `(2/3, 2/3)`
  two-bin packing for nonnegative weights at most `2 W / 3`.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.two_weight_bin_packing`: simultaneous 2D
  `(2/3, 2/3)` two-bin packing for two weight functions bounded by `1/6` of their totals.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.exists_tree_centroid`: every finite weighted
  tree admits a centroid whose incident branches each carry at most half the total weight.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.forest_two_weight_separator`: every finite
  forest with a distinguished vertex subset admits a separator of size at most `16` balancing both
  total vertex count and subset vertex count within a `2/3` factor.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

open Finset

/-! ### 1. Bin-Packing Lemmas -/

private lemma sum_Ico_drop_bot (f : ℕ → ℝ) {a b : ℕ} (h : a < b) :
    ∑ k ∈ Finset.Ico a b, f k = f a + ∑ k ∈ Finset.Ico (a + 1) b, f k := by
  have heq : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]

private lemma sum_Ico_add_top (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  have heq : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_Ico_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ico a b, f k) + (∑ k ∈ Finset.Ico b c, f k) =
      ∑ k ∈ Finset.Ico a c, f k := by
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  have hunion : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  rw [← Finset.sum_union hdisj, hunion]

/-- **1D greedy 2-bin packing**: if nonnegative weights `a : ι → ℝ` sum to at most `W` and each
item has weight at most `2 * W / 3`, then `ι` partitions into two parts each of weight at most
`2 * W / 3`. -/
theorem greedy_two_bin_packing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (W : ℝ) (hsum : ∑ i, a i ≤ W)
    (hle : ∀ i, a i ≤ 2 * W / 3) :
    ∃ S : Finset ι, (∑ i ∈ S, a i) ≤ 2 * W / 3 ∧
      (∑ i ∈ Finset.univ \ S, a i) ≤ 2 * W / 3 := by
  classical
  have hW0 : 0 ≤ W := le_trans (Finset.sum_nonneg fun i _ => ha i) hsum
  let valid : Finset (Finset ι) :=
    Finset.univ.filter fun S => (∑ i ∈ S, a i) ≤ 2 * W / 3
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [Finset.sum_empty]
    linarith
  obtain ⟨S, hS_mem, hS_max⟩ := valid.exists_max_image Finset.card hvalid_ne
  have hS_le : (∑ i ∈ S, a i) ≤ 2 * W / 3 := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS_le, ?_⟩
  by_contra hgt
  push Not at hgt
  have hcompl_ne : (Finset.univ \ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hgt
    linarith
  obtain ⟨j, hj⟩ := hcompl_ne
  have hj_notS : j ∉ S := (Finset.mem_sdiff.mp hj).2
  have hadd_gt : 2 * W / 3 < ∑ i ∈ insert j S, a i := by
    by_contra hadd_le
    push Not at hadd_le
    have hmem : insert j S ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd_le⟩
    have hcard := hS_max (insert j S) hmem
    rw [Finset.card_insert_of_notMem hj_notS] at hcard
    omega
  rw [Finset.sum_insert hj_notS] at hadd_gt
  have hsplit : (∑ i ∈ S, a i) + (∑ i ∈ Finset.univ \ S, a i) = ∑ i, a i := by
    rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ S)
  by_cases hja : a j ≤ W / 3
  · linarith
  · push Not at hja
    by_cases hother : ∃ k ∈ (Finset.univ \ S).erase j, True
    · obtain ⟨k, hk, _⟩ := hother
      have hk_ne : k ≠ j := Finset.ne_of_mem_erase hk
      have hk_in : k ∈ Finset.univ \ S := Finset.mem_of_mem_erase hk
      have hk_notS : k ∉ S := (Finset.mem_sdiff.mp hk_in).2
      have hk_gt : 2 * W / 3 < a k + ∑ i ∈ S, a i := by
        by_contra hk_le
        push Not at hk_le
        have hmem : insert k S ∈ valid := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [Finset.sum_insert hk_notS]⟩
        have hcard := hS_max (insert k S) hmem
        rw [Finset.card_insert_of_notMem hk_notS] at hcard
        omega
      have hpair_sub : ({j, k} : Finset ι) ⊆ Finset.univ \ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hpair_le : a j + a k ≤ ∑ i ∈ Finset.univ \ S, a i := by
        calc a j + a k = ∑ i ∈ ({j, k} : Finset ι), a i :=
              (Finset.sum_pair hk_ne.symm).symm
          _ ≤ ∑ i ∈ Finset.univ \ S, a i :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun i _ _ => ha i
      linarith
    · push Not at hother
      have heq : Finset.univ \ S = {j} := by
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hkj
          exact hother k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
        · rintro rfl; exact hj
      rw [heq, Finset.sum_singleton] at hgt
      linarith [hle j]

/-- **2D simultaneous bin-packing via discrete necklace walk**: if nonnegative weights `x, y`
on a finite index set `ι` each sum to at most `1` and satisfy `x i ≤ 1 / 6` and `y i ≤ 1 / 6`
for every `i`, then `ι` partitions into `(S, univ \ S)` with both weights `≤ 2 / 3` on both
sides. -/
theorem two_weight_bin_packing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hxsum : ∑ i, x i ≤ 1) (hysum : ∑ i, y i ≤ 1)
    (hxle : ∀ i, x i ≤ 1 / 6) (hyle : ∀ i, y i ≤ 1 / 6) :
    ∃ S : Finset ι,
      (∑ i ∈ S, x i) ≤ 2 / 3 ∧ (∑ i ∈ Finset.univ \ S, x i) ≤ 2 / 3 ∧
      (∑ i ∈ S, y i) ≤ 2 / 3 ∧ (∑ i ∈ Finset.univ \ S, y i) ≤ 2 / 3 := by
  classical
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let xv (k : ℕ) : ℝ := if h : k < m then x (e ⟨k, h⟩) else 0
  let yv (k : ℕ) : ℝ := if h : k < m then y (e ⟨k, h⟩) else 0
  have hxv0 (k : ℕ) : 0 ≤ xv k := by dsimp only [xv]; split_ifs <;> [exact hx0 _; rfl]
  have hyv0 (k : ℕ) : 0 ≤ yv k := by dsimp only [yv]; split_ifs <;> [exact hy0 _; rfl]
  have hxv_le (k : ℕ) : xv k ≤ 1 / 6 := by
    dsimp only [xv]; split_ifs <;> [exact hxle _; norm_num]
  have hyv_le (k : ℕ) : yv k ≤ 1 / 6 := by
    dsimp only [yv]; split_ifs <;> [exact hyle _; norm_num]
  let X : ℝ := ∑ k ∈ Finset.range m, xv k
  let Y : ℝ := ∑ k ∈ Finset.range m, yv k
  have hX_eq : X = ∑ i, x i := by
    rw [← Equiv.sum_comp e]
    change ∑ k ∈ Finset.range m, xv k = ∑ i : Fin m, x (e i)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [xv, dite_eq_left k.isLt, Fin.eta]
  have hY_eq : Y = ∑ i, y i := by
    rw [← Equiv.sum_comp e]
    change ∑ k ∈ Finset.range m, yv k = ∑ i : Fin m, y (e i)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [yv, dite_eq_left k.isLt, Fin.eta]
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => hxv0 k
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun k _ => hyv0 k
  have hX1 : X ≤ 1 := hX_eq ▸ hxsum
  have hY1 : Y ≤ 1 := hY_eq ▸ hysum
  let iv (l r : ℕ) : Finset ℕ := Finset.Ico l r
  let sx (l r : ℕ) : ℝ := ∑ k ∈ iv l r, xv k
  let sy (l r : ℕ) : ℝ := ∑ k ∈ iv l r, yv k
  have hexL : ∃ L ≤ m, X / 2 ≤ sx 0 L := by
    refine ⟨m, le_rfl, ?_⟩
    have : iv 0 m = Finset.range m := Nat.Ico_zero_eq_range m
    change X / 2 ≤ ∑ k ∈ iv 0 m, xv k
    rw [this]
    change X / 2 ≤ X
    linarith
  let L : ℕ := Nat.find hexL
  have hL_le : L ≤ m := (Nat.find_spec hexL).1
  have hL_ge : X / 2 ≤ sx 0 L := (Nat.find_spec hexL).2
  have hL_ub : sx 0 L ≤ X / 2 + 1 / 6 := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · have : sx 0 L = 0 := by simp [sx, iv, h0]
      linarith
    · have hprev : ¬ (L - 1 ≤ m ∧ X / 2 ≤ sx 0 (L - 1)) :=
        Nat.find_min hexL (Nat.sub_lt hpos Nat.one_pos)
      have hlt : sx 0 (L - 1) < X / 2 := by
        by_contra hge; push Not at hge; exact hprev ⟨by omega, hge⟩
      have hsplit : sx 0 L = sx 0 (L - 1) + xv (L - 1) := by
        change ∑ k ∈ Finset.Ico 0 L, xv k = (∑ k ∈ Finset.Ico 0 (L - 1), xv k) + xv (L - 1)
        have : L = (L - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [sum_Ico_add_top xv (Nat.zero_le _)]
      linarith [hxv_le (L - 1)]
  let step : ℕ × ℕ → ℕ × ℕ := fun p =>
    if X / 2 ≤ sx p.1 p.2 ∧ p.1 < L then (p.1 + 1, p.2)
    else if p.2 < m then (p.1, p.2 + 1)
    else (p.1 + 1, p.2)
  let walk (t : ℕ) : ℕ × ℕ := step^[t] (0, L)
  have hwalk_inv : ∀ t ≤ m,
      (walk t).1 ≤ L ∧ L ≤ (walk t).2 ∧ (walk t).2 ≤ m ∧
      (walk t).1 + (walk t).2 = L + t ∧
      X / 2 - 1 / 6 ≤ sx (walk t).1 (walk t).2 ∧
      sx (walk t).1 (walk t).2 ≤ X / 2 + 1 / 6 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Nat.zero_le L, le_rfl, hL_le, by simp [walk], ?_, ?_⟩
      · change X / 2 - 1 / 6 ≤ sx 0 L; linarith
      · exact hL_ub
    | succ t ih =>
      intro ht
      obtain ⟨hl1, hr1, hr2, hsum_t, hsx_lo, hsx_hi⟩ := ih (by omega)
      have hstep_eq : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t (0, L)
      rw [hstep_eq]
      dsimp only [step]
      split_ifs with h1 h2
      · have hle_lr : (walk t).1 < (walk t).2 := lt_of_lt_of_le h1.2 hr1
        have hdrop : sx (walk t).1 (walk t).2 = xv (walk t).1 + sx ((walk t).1 + 1) (walk t).2 :=
          sum_Ico_drop_bot xv hle_lr
        exact ⟨by omega, hr1, hr2, by omega, by linarith [hxv_le (walk t).1],
          by linarith [hxv0 (walk t).1]⟩
      · have hle_lr : (walk t).1 ≤ (walk t).2 := le_trans hl1 hr1
        have hadd : sx (walk t).1 ((walk t).2 + 1) = sx (walk t).1 (walk t).2 + xv (walk t).2 :=
          sum_Ico_add_top xv hle_lr
        have hlt_x : sx (walk t).1 (walk t).2 < X / 2 ∨ ¬ (walk t).1 < L := by
          by_contra hc; push Not at hc; exact h1 ⟨hc.1, hc.2⟩
        have hsub_ub : sx (walk t).1 ((walk t).2 + 1) ≤ X / 2 + 1 / 6 := by
          rcases hlt_x with hlt | hgeL
          · linarith [hxv_le (walk t).2]
          · have hlL : (walk t).1 = L := by omega
            have hle_Lm : sx L ((walk t).2 + 1) ≤ sx L m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
                fun k _ _ => hxv0 k
            have hLm : sx 0 L + sx L m = X := by
              change (∑ k ∈ Finset.Ico 0 L, xv k) + (∑ k ∈ Finset.Ico L m, xv k) =
                ∑ k ∈ Finset.range m, xv k
              rw [sum_Ico_split xv (Nat.zero_le L) hL_le, Nat.Ico_zero_eq_range]
            rw [hlL]; linarith
        exact ⟨hl1, by omega, by omega, by omega, by linarith [hxv0 (walk t).2], hsub_ub⟩
      · have hrm : (walk t).2 = m := by omega
        have hl_lt : (walk t).1 < L := by omega
        have hlt_x : sx (walk t).1 m < X / 2 := by
          by_contra hge; push Not at hge; exact h1 ⟨hrm ▸ hge, hl_lt⟩
        have hle_lr : (walk t).1 < m := lt_of_lt_of_le hl_lt hL_le
        have hdrop : sx (walk t).1 m = xv (walk t).1 + sx ((walk t).1 + 1) m :=
          sum_Ico_drop_bot xv hle_lr
        have hge_Lm : sx L m ≤ sx ((walk t).1 + 1) m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
            fun k _ _ => hxv0 k
        have hLm : sx 0 L + sx L m = X := by
          change (∑ k ∈ Finset.Ico 0 L, xv k) + (∑ k ∈ Finset.Ico L m, xv k) =
            ∑ k ∈ Finset.range m, xv k
          rw [sum_Ico_split xv (Nat.zero_le L) hL_le, Nat.Ico_zero_eq_range]
        rw [hrm]
        exact ⟨by omega, by omega, le_rfl, by omega, by linarith, by linarith [hxv0 (walk t).1]⟩
  have hwalk_end : walk m = (L, m) := by
    obtain ⟨hl1, hr1, hr2, hsum_m, _, _⟩ := hwalk_inv m le_rfl
    exact Prod.ext (by omega) (by omega)
  have hsy_sum : sy (walk 0).1 (walk 0).2 + sy (walk m).1 (walk m).2 = Y := by
    rw [hwalk_end]
    change (∑ k ∈ Finset.Ico 0 L, yv k) + (∑ k ∈ Finset.Ico L m, yv k) =
      ∑ k ∈ Finset.range m, yv k
    rw [sum_Ico_split yv (Nat.zero_le L) hL_le, Nat.Ico_zero_eq_range]
  have hsy_step : ∀ t < m, |sy (walk (t + 1)).1 (walk (t + 1)).2 -
      sy (walk t).1 (walk t).2| ≤ 1 / 6 := by
    intro t ht
    obtain ⟨hl1, hr1, hr2, _, _, _⟩ := hwalk_inv t (le_of_lt ht)
    have hstep_eq : walk (t + 1) = step (walk t) := Function.iterate_succ_apply' step t (0, L)
    rw [hstep_eq]
    dsimp only [step]
    split_ifs with h1 h2
    · have hle_lr : (walk t).1 < (walk t).2 := lt_of_lt_of_le h1.2 hr1
      have hdrop : sy (walk t).1 (walk t).2 = yv (walk t).1 + sy ((walk t).1 + 1) (walk t).2 :=
        sum_Ico_drop_bot yv hle_lr
      rw [abs_le]; constructor <;> linarith [hyv0 (walk t).1, hyv_le (walk t).1]
    · have hle_lr : (walk t).1 ≤ (walk t).2 := le_trans hl1 hr1
      have hadd : sy (walk t).1 ((walk t).2 + 1) = sy (walk t).1 (walk t).2 + yv (walk t).2 :=
        sum_Ico_add_top yv hle_lr
      rw [abs_le]; constructor <;> linarith [hyv0 (walk t).2, hyv_le (walk t).2]
    · have hrm : (walk t).2 = m := by omega
      have hsum_t := (hwalk_inv t (le_of_lt ht)).2.2.2.1
      have hl_lt : (walk t).1 < L := by omega
      have hle_lr : (walk t).1 < (walk t).2 := lt_of_lt_of_le hl_lt hr1
      have hdrop : sy (walk t).1 (walk t).2 = yv (walk t).1 + sy ((walk t).1 + 1) (walk t).2 :=
        sum_Ico_drop_bot yv hle_lr
      rw [abs_le]; constructor <;> linarith [hyv0 (walk t).1, hyv_le (walk t).1]
  have hex_t : ∃ t ≤ m, Y / 2 - 1 / 6 ≤ sy (walk t).1 (walk t).2 ∧
      sy (walk t).1 (walk t).2 ≤ Y / 2 + 1 / 6 := by
    let f (t : ℕ) : ℝ := sy (walk t).1 (walk t).2
    by_cases h0 : f 0 ≤ Y / 2
    · have hm : Y / 2 ≤ f m := by dsimp only [f]; linarith
      let t := Nat.find (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, Y / 2 ≤ f k)
      have ht_le : t ≤ m := (Nat.find_spec (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, Y / 2 ≤ f k)).1
      have ht_ge : Y / 2 ≤ f t := (Nat.find_spec (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, Y / 2 ≤ f k)).2
      refine ⟨t, ht_le, by linarith, ?_⟩
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0]; linarith
      · have hprev : ¬ (t - 1 ≤ m ∧ Y / 2 ≤ f (t - 1)) :=
          Nat.find_min (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, Y / 2 ≤ f k) (Nat.sub_lt htpos Nat.one_pos)
        have hlt : f (t - 1) < Y / 2 := by
          by_contra hge; push Not at hge; exact hprev ⟨by omega, hge⟩
        have hst := (abs_le.mp (hsy_step (t - 1) (by omega))).2
        have hteq : (t - 1) + 1 = t := by omega
        rw [hteq] at hst
        dsimp only [f] at hlt ⊢; linarith
    · push Not at h0
      have hm : f m ≤ Y / 2 := by dsimp only [f]; linarith
      let t := Nat.find (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, f k ≤ Y / 2)
      have ht_le : t ≤ m := (Nat.find_spec (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, f k ≤ Y / 2)).1
      have ht_le' : f t ≤ Y / 2 := (Nat.find_spec (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, f k ≤ Y / 2)).2
      refine ⟨t, ht_le, ?_, by linarith⟩
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0] at ht_le'; linarith
      · have hprev : ¬ (t - 1 ≤ m ∧ f (t - 1) ≤ Y / 2) :=
          Nat.find_min (⟨m, le_rfl, hm⟩ : ∃ k ≤ m, f k ≤ Y / 2) (Nat.sub_lt htpos Nat.one_pos)
        have hgt : Y / 2 < f (t - 1) := by
          by_contra hle; push Not at hle; exact hprev ⟨by omega, hle⟩
        have hst := (abs_le.mp (hsy_step (t - 1) (by omega))).1
        have hteq : (t - 1) + 1 = t := by omega
        rw [hteq] at hst
        dsimp only [f] at hgt ⊢; linarith
  obtain ⟨t, ht_le, hsy_lo, hsy_hi⟩ := hex_t
  obtain ⟨_, _, hr2, _, hsx_lo, hsx_hi⟩ := hwalk_inv t ht_le
  let S : Finset ι := Finset.univ.filter fun i => (e.symm i).val ∈ iv (walk t).1 (walk t).2
  have hsum_S (g : ι → ℝ) :
      (∑ i ∈ S, g i) = ∑ k ∈ iv (walk t).1 (walk t).2, if h : k < m then g (e ⟨k, h⟩) else 0 := by
    refine Finset.sum_bij (fun i _ => (e.symm i).val) ?_ ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a _ b _ hab; exact e.symm.injective (Fin.ext hab)
    · intro k hk
      have hklt : k < m := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hr2
      refine ⟨e ⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hk
      · simp
    · intro i _
      simp only [dite_eq_left (e.symm i).isLt, Fin.eta, Equiv.apply_symm_apply]
  have hSx : (∑ i ∈ S, x i) = sx (walk t).1 (walk t).2 := hsum_S x
  have hSy : (∑ i ∈ S, y i) = sy (walk t).1 (walk t).2 := hsum_S y
  have hCx : (∑ i ∈ Finset.univ \ S, x i) = X - sx (walk t).1 (walk t).2 := by
    have hsplit : (∑ i ∈ Finset.univ \ S, x i) + (∑ i ∈ S, x i) = ∑ i, x i :=
      Finset.sum_sdiff (Finset.subset_univ S)
    linarith
  have hCy : (∑ i ∈ Finset.univ \ S, y i) = Y - sy (walk t).1 (walk t).2 := by
    have hsplit : (∑ i ∈ Finset.univ \ S, y i) + (∑ i ∈ S, y i) = ∑ i, y i :=
      Finset.sum_sdiff (Finset.subset_univ S)
    linarith
  exact ⟨S, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. Weighted Tree Centroid -/

/-- Branch of a tree `T` on the `u`-side of an edge `{c, u}`. -/
noncomputable def treeBranch {V : Type*} [Fintype V] (T : SimpleGraph V) (c u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun x => (T.deleteEdges {s(c, u)}).Reachable u x

lemma mem_treeBranch_iff {V : Type*} [Fintype V] (T : SimpleGraph V)
    (c u x : V) : x ∈ treeBranch T c u ↔ (T.deleteEdges {s(c, u)}).Reachable u x := by
  classical
  simp [treeBranch]

lemma treeBranch_self {V : Type*} [Fintype V] (T : SimpleGraph V)
    (c u : V) : u ∈ treeBranch T c u :=
  (mem_treeBranch_iff T c u u).mpr (SimpleGraph.Reachable.refl u)

private lemma not_mem_treeBranch_of_adj {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsAcyclic) {c u : V} (hcu : T.Adj c u) :
    c ∉ treeBranch T c u := by
  classical
  intro hc
  rw [mem_treeBranch_iff] at hc
  obtain ⟨w⟩ := hc
  let p := w.toPath
  have hle : T.deleteEdges {s(c, u)} ≤ T := SimpleGraph.deleteEdges_le _
  have hp1 : (p.1.mapLe hle).IsPath := p.2.mapLe hle
  have hp2 : (SimpleGraph.Walk.cons hcu.symm SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [T.ne_of_adj hcu.symm])
  have heq : p.1.mapLe hle = SimpleGraph.Walk.cons hcu.symm SimpleGraph.Walk.nil :=
    congrArg Subtype.val ((SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT u c).elim
      ⟨_, hp1⟩ ⟨_, hp2⟩)
  have hmap_edges : ∀ {a b} (q : (T.deleteEdges {s(c, u)}).Walk a b),
      (q.mapLe hle).edges = q.edges := by
    intro a b q
    induction q with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hmem : s(u, c) ∈ p.1.edges := by
    rw [← hmap_edges, heq]; simp
  have hsub := SimpleGraph.Walk.edges_subset_edgeSet w
    (SimpleGraph.Walk.edges_toPath_subset_edges w hmem)
  rw [SimpleGraph.edgeSet_deleteEdges] at hsub
  exact hsub.2 (Set.mem_singleton_iff.mpr Sym2.eq_swap)

lemma treeBranch_partition {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {c u : V} (hcu : T.Adj c u) :
    Disjoint (treeBranch T c u) (treeBranch T u c) ∧
      treeBranch T c u ∪ treeBranch T u c = Finset.univ := by
  have hsym : T.deleteEdges {s(u, c)} = T.deleteEdges {s(c, u)} := by
    rw [Sym2.eq_swap]
  constructor
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_treeBranch_iff] at h1 h2
    rw [hsym] at h2
    exact not_mem_treeBranch_of_adj hT.isAcyclic hcu
      ((mem_treeBranch_iff T c u c).mpr (h1.trans h2.symm))
  · ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_treeBranch_iff, hsym]
    obtain ⟨w⟩ := hT.1 u x
    let p := w.toPath
    by_cases hmem : s(c, u) ∈ p.1.edges
    · have hreach_of_mem : ∀ {a b : V} (q : T.Walk a b), q.IsPath → s(c, u) ∈ q.edges →
          (T.deleteEdges {s(c, u)}).Reachable u b ∨ (T.deleteEdges {s(c, u)}).Reachable c b := by
        intro a b q
        induction q with
        | nil => intro _ hm; simp at hm
        | @cons a d b had q' ih =>
          intro hq hm
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
          rcases hm with he | hm'
          · have hno : s(c, u) ∉ q'.edges := by
              have hnd := hq.edges_nodup
              rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              rw [he]; exact hnd.1
            have hdel : (T.deleteEdges {s(c, u)}).Reachable d b :=
              ⟨q'.transfer (T.deleteEdges {s(c, u)}) fun e he' => by
                rw [SimpleGraph.edgeSet_deleteEdges]
                exact ⟨SimpleGraph.Walk.edges_subset_edgeSet q' he', fun h => hno (h ▸ he')⟩⟩
            rcases Sym2.eq_iff.mp he.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inl hdel
            · exact Or.inr hdel
          · exact ih hq.of_cons hm'
      exact hreach_of_mem p.1 p.2 hmem
    · left
      exact ⟨p.1.transfer (T.deleteEdges {s(c, u)}) fun e he => by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 he, fun h => hmem (h ▸ he)⟩⟩

private lemma treeBranch_subset_of_adj {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsAcyclic) {c u z : V} (hcu : T.Adj c u) (huz : T.Adj u z)
    (hzc : z ≠ c) :
    treeBranch T u z ⊂ treeBranch T c u := by
  classical
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [mem_treeBranch_iff] at hx ⊢
    have he_ne : s(u, z) ≠ s(c, u) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact T.ne_of_adj hcu h1.symm
      · exact hzc h2
    have hstep : (T.deleteEdges {s(c, u)}).Adj u z := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huz, he_ne⟩
    obtain ⟨w⟩ := hx
    let p := w.toPath
    have hno_cu : s(c, u) ∉ p.1.edges := by
      intro hm
      have hreach_u : (T.deleteEdges {s(u, z)}).Reachable z u := by
        have hmem_e : s(u, c) ∈ w.edges := by
          simpa [Sym2.eq_swap] using SimpleGraph.Walk.edges_toPath_subset_edges w hm
        have hu_mem : u ∈ w.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges w hmem_e
        exact ⟨w.takeUntil u hu_mem⟩
      exact not_mem_treeBranch_of_adj hT huz ((mem_treeBranch_iff T u z u).mpr hreach_u)
    have hzx : (T.deleteEdges {s(c, u)}).Reachable z x :=
      ⟨p.1.transfer (T.deleteEdges {s(c, u)}) fun e he => by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)
          (SimpleGraph.Walk.edges_subset_edgeSet p.1 he), fun h => hno_cu (h ▸ he)⟩⟩
    exact (SimpleGraph.Adj.reachable hstep).trans hzx
  · intro heq
    have hu : u ∈ treeBranch T c u := treeBranch_self T c u
    rw [← heq] at hu
    exact not_mem_treeBranch_of_adj hT huz hu

lemma treeBranch_disjoint_of_ne {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {c u₁ u₂ : V} (h1 : T.Adj c u₁) (h2 : T.Adj c u₂)
    (hne : u₁ ≠ u₂) : Disjoint (treeBranch T c u₁) (treeBranch T c u₂) := by
  classical
  have hsub : treeBranch T c u₂ ⊆ treeBranch T u₁ c :=
    (treeBranch_subset_of_adj hT.isAcyclic h1.symm h2 hne.symm).subset
  exact Disjoint.mono_right hsub (treeBranch_partition hT h1).1

/-- **Weighted tree centroid**: every finite tree `T` with nonnegative vertex weights summing to
at most `W` has a vertex `c` whose every incident branch `treeBranch T c u` has total weight at
most `W / 2`. -/
theorem exists_tree_centroid {V : Type*} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) (hT : T.IsTree) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (W : ℝ) (hW : ∑ v, w v ≤ W) :
    ∃ c : V, ∀ u : V, T.Adj c u → (∑ x ∈ treeBranch T c u, w x) ≤ W / 2 := by
  classical
  let heavy (v : V) : Finset V :=
    Finset.univ.filter fun u => T.Adj v u ∧ W / 2 < ∑ x ∈ treeBranch T v u, w x
  have hheavy_card (v : V) : (heavy v).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hgt
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    have hdisj := treeBranch_disjoint_of_ne hT h1.1 h2.1 hne
    have hsum_le : (∑ x ∈ treeBranch T v u₁, w x) + (∑ x ∈ treeBranch T v u₂, w x) ≤
        ∑ x, w x := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg hw
    linarith
  let score (v : V) : ℕ := ∑ u ∈ heavy v, (treeBranch T v u).card
  obtain ⟨c, _, hc_min⟩ := Finset.univ.exists_min_image score Finset.univ_nonempty
  refine ⟨c, fun u hcu => ?_⟩
  by_contra hgt
  push Not at hgt
  have hu_heavy : u ∈ heavy c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, hgt⟩
  have hheavy_c : heavy c = {u} := by
    have hle1 := hheavy_card c
    have hsub : {u} ⊆ heavy c := Finset.singleton_subset_iff.mpr hu_heavy
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle1)).symm
  have hscore_c : score c = (treeBranch T c u).card := by simp [score, hheavy_c]
  have hc_not_heavy : c ∉ heavy u := by
    intro hc'
    have hgt' := (Finset.mem_filter.mp hc').2.2
    obtain ⟨hdisj, hunion⟩ := treeBranch_partition hT hcu
    have htot : (∑ x ∈ treeBranch T c u, w x) + (∑ x ∈ treeBranch T u c, w x) = ∑ x, w x := by
      rw [← Finset.sum_union hdisj, hunion]
    linarith
  have hscore_u_lt : score u < score c := by
    by_cases hemp : heavy u = ∅
    · rw [show score u = 0 by simp [score, hemp], hscore_c]
      exact Finset.card_pos.mpr ⟨u, treeBranch_self T c u⟩
    · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hheavy_u : heavy u = {z} := by
        have hle1 := hheavy_card u
        have hsub : {z} ⊆ heavy u := Finset.singleton_subset_iff.mpr hz
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle1)).symm
      have hscore_u : score u = (treeBranch T u z).card := by simp [score, hheavy_u]
      have hzc : z ≠ c := fun h => hc_not_heavy (h ▸ hz)
      have huz : T.Adj u z := (Finset.mem_filter.mp hz).2.1
      rw [hscore_u, hscore_c]
      exact Finset.card_lt_card (treeBranch_subset_of_adj hT.isAcyclic hcu huz hzc)
  exact not_lt.mpr (hc_min u (Finset.mem_univ u)) hscore_u_lt

/-! ### 3. Two-Weight Forest Separator -/

/-- Helper: first step of any path between distinct vertices `a ≠ b` produces a neighbor `u` of `a`
such that `b` lies in the `u`-branch avoiding edge `s(a, u)`. -/
private lemma exists_first_step_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hne : a ≠ b) :
    ∃ u : V, G.Adj a u ∧ (G.deleteEdges {s(a, u)}).Reachable u b := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hau q =>
    have hno : s(a, u) ∉ q.edges := by
      have hnd := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    exact ⟨u, hau, ⟨q.transfer _ fun e he => by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨SimpleGraph.Walk.edges_subset_edgeSet q he, fun h => hno (h ▸ he)⟩⟩⟩

/-- Component of a vertex `v ∉ C` inside `F \ C`, as a `Finset V`. -/
private noncomputable def compAfterCut {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (C : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (hv : v ∉ C) (hx : x ∉ C), (F.induce {y : V | y ∉ C}).Reachable ⟨v, hv⟩ ⟨x, hx⟩

private lemma mem_compAfterCut_iff {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (C : Finset V) (v x : V) :
    x ∈ compAfterCut F C v ↔
      ∃ (hv : v ∉ C) (hx : x ∉ C), (F.induce {y : V | y ∉ C}).Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
  classical
  simp [compAfterCut]

/-- Helper: deleting a centroid from each connected component of a forest `F` with weight `> t`
removes at most `k` vertices (whenever `1 ≤ (k + 1) * t`) and ensures every remaining component
has weight `≤ max t (M / 2)`. -/
private lemma cut_forest_components_halve {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hW : ∑ v, w v ≤ 1) (t M : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ ((k + 1 : ℕ) : ℝ) * t)
    (hM : ∀ v : V, (∑ x ∈ compAfterCut F ∅ v, w x) ≤ M) :
    ∃ C : Finset V, C.card ≤ k ∧
      ∀ v : V, v ∉ C → (∑ x ∈ compAfterCut F C v, w x) ≤ max t (M / 2) := by
  classical
  let K := F.ConnectedComponent
  let _ : Fintype K := Fintype.ofFinite K
  let compSet (c : K) : Finset V := Finset.univ.filter fun x => F.connectedComponentMk x = c
  let big : Finset K := Finset.univ.filter fun c => t < ∑ x ∈ compSet c, w x
  have hbig_card : big.card ≤ k := by
    by_contra hgt
    push Not at hgt
    have hge : k + 1 ≤ big.card := hgt
    have hdisj : (big : Set K).PairwiseDisjoint compSet := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hsum_big : (big.card : ℝ) * t < ∑ c ∈ big, ∑ x ∈ compSet c, w x := by
      have hne_big : big.Nonempty := Finset.card_pos.mp (by omega)
      calc (big.card : ℝ) * t = ∑ _c ∈ big, t := by simp [mul_comm]
        _ < ∑ c ∈ big, ∑ x ∈ compSet c, w x :=
            Finset.sum_lt_sum_of_nonempty hne_big fun c hc => (Finset.mem_filter.mp hc).2
    have hle1 : (∑ c ∈ big, ∑ x ∈ compSet c, w x) ≤ ∑ x, w x := by
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg hw
    have hk_le : ((k + 1 : ℕ) : ℝ) * t ≤ (big.card : ℝ) * t := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (big.card : ℝ) := by exact_mod_cast hge
      nlinarith
    linarith
  have hcen_ex : ∀ c : K, c ∈ big →
      ∃ r : c.supp, ∀ u : c.supp, c.toSimpleGraph.Adj r u →
        (∑ x ∈ treeBranch c.toSimpleGraph r u, w x.val) ≤ M / 2 := by
    intro c _
    have hne_c : Nonempty c.supp := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact ⟨⟨v, hv⟩⟩
    have htree : c.toSimpleGraph.IsTree := by
      refine ⟨c.connected_toSimpleGraph, ?_⟩
      intro x p hp
      exact hF (p.map (SimpleGraph.Embedding.induce (G := F) c.supp).toHom)
        (hp.map (SimpleGraph.Embedding.induce (G := F) c.supp).injective)
    have hsum_c : ∑ x : c.supp, w x.val ≤ M := by
      obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
      have hbi : (∑ x : c.supp, w x.val) = ∑ x ∈ compAfterCut F ∅ v₀, w x := by
        refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
        · intro x _
          rw [mem_compAfterCut_iff]
          refine ⟨Finset.notMem_empty _, Finset.notMem_empty _, ?_⟩
          obtain ⟨w0⟩ := SimpleGraph.ConnectedComponent.exact (hv₀.trans x.property.symm)
          let emb : F →g F.induce {y : V | y ∉ (∅ : Finset V)} :=
            { toFun := fun z => ⟨z, Finset.notMem_empty _⟩, map_rel' := id }
          exact ⟨w0.map emb⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro x hx
          obtain ⟨_, _, hrx⟩ := (mem_compAfterCut_iff F ∅ v₀ x).mp hx
          obtain ⟨wx⟩ := hrx
          have hwx : F.Reachable v₀ x :=
            ⟨wx.map (SimpleGraph.Embedding.induce (G := F) _).toHom⟩
          have hxc : x ∈ c.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact (SimpleGraph.ConnectedComponent.sound hwx).symm.trans hv₀
          exact ⟨⟨x, hxc⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbi]
      exact hM v₀
    exact exists_tree_centroid c.toSimpleGraph htree (fun x => w x.val) (fun x => hw x.val) M hsum_c
  choose cen hcen_bound using hcen_ex
  let C : Finset V := big.attach.image fun p => (cen p.1 p.2).val
  have hC_card : C.card ≤ k :=
    Finset.card_image_le.trans (by simpa using hbig_card)
  refine ⟨C, hC_card, fun v hv => ?_⟩
  let c : K := F.connectedComponentMk v
  by_cases hcbig : c ∈ big
  · let r : c.supp := cen c hcbig
    have hr_in_C : r.val ∈ C :=
      Finset.mem_image.mpr ⟨⟨c, hcbig⟩, Finset.mem_attach _ _, rfl⟩
    have hv_in_c : v ∈ c.supp := rfl
    have hvr : r ≠ ⟨v, hv_in_c⟩ := fun h => hv (by
      have h' : r.val = v := congrArg Subtype.val h
      rwa [← h'])
    obtain ⟨w_rv⟩ := c.connected_toSimpleGraph r ⟨v, hv_in_c⟩
    obtain ⟨u_sub, hru_adj, huv_reach⟩ := exists_first_step_of_ne w_rv.toPath.1 w_rv.toPath.2 hvr
    have hmap_del : ∀ {a b : {y : V // y ∉ C}} (q : (F.induce {y : V | y ∉ C}).Walk a b)
        (ha : a.val ∈ c.supp),
        ∃ hb : b.val ∈ c.supp,
          (c.toSimpleGraph.deleteEdges {s(r, u_sub)}).Reachable
            ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
      | @cons a d b had q' ih =>
        intro ha
        have had' : F.Adj a.val d.val := had
        have hd : d.val ∈ c.supp :=
          (SimpleGraph.ConnectedComponent.sound had'.reachable).symm.trans ha
        obtain ⟨hb, hdb⟩ := ih hd
        have hne_a : a.val ≠ r.val := fun h => a.property (h ▸ hr_in_C)
        have hne_d : d.val ≠ r.val := fun h => d.property (h ▸ hr_in_C)
        have hstep : (c.toSimpleGraph.deleteEdges {s(r, u_sub)}).Adj ⟨a.val, ha⟩ ⟨d.val, hd⟩ := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨had, fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne_a (congrArg Subtype.val h1)
          · exact hne_d (congrArg Subtype.val h2)
        exact ⟨hb, (SimpleGraph.Adj.reachable hstep).trans hdb⟩
    have hsub : compAfterCut F C v ⊆ (treeBranch c.toSimpleGraph r u_sub).image Subtype.val := by
      intro x hx
      obtain ⟨_, hxC, ⟨wx⟩⟩ := (mem_compAfterCut_iff F C v x).mp hx
      obtain ⟨hxc, hvx⟩ := hmap_del wx hv_in_c
      exact Finset.mem_image.mpr
        ⟨⟨x, hxc⟩, (mem_treeBranch_iff _ _ _ _).mpr (huv_reach.trans hvx), rfl⟩
    have hsum_img : (∑ x ∈ (treeBranch c.toSimpleGraph r u_sub).image Subtype.val, w x) =
        ∑ x ∈ treeBranch c.toSimpleGraph r u_sub, w x.val :=
      Finset.sum_image fun _ _ _ _ h => Subtype.ext h
    calc ∑ x ∈ compAfterCut F C v, w x
        ≤ ∑ x ∈ (treeBranch c.toSimpleGraph r u_sub).image Subtype.val, w x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x
      _ = ∑ x ∈ treeBranch c.toSimpleGraph r u_sub, w x.val := hsum_img
      _ ≤ M / 2 := hcen_bound c hcbig u_sub hru_adj
      _ ≤ max t (M / 2) := le_max_right _ _
  · have hle_t : (∑ x ∈ compSet c, w x) ≤ t := by
      by_contra hgt; push Not at hgt
      exact hcbig (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hsub : compAfterCut F C v ⊆ compSet c := by
      intro x hx
      obtain ⟨_, _, ⟨wx⟩⟩ := (mem_compAfterCut_iff F C v x).mp hx
      have hwx_F : F.Reachable v x := ⟨wx.map (SimpleGraph.Embedding.induce (G := F) _).toHom⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.sound hwx_F).symm⟩
    calc ∑ x ∈ compAfterCut F C v, w x
        ≤ ∑ x ∈ compSet c, w x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x
      _ ≤ t := hle_t
      _ ≤ max t (M / 2) := le_max_left _ _

/-- Helper: deleting at most `8` vertices from a forest `F` reduces every remaining connected
component's weight (under any normalized nonnegative weight `w`) to at most `1 / 6`. -/
private lemma exists_forest_cut_le_one_sixth {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hW : ∑ v, w v ≤ 1) :
    ∃ C : Finset V, C.card ≤ 8 ∧
      ∀ v : V, v ∉ C → (∑ x ∈ compAfterCut F C v, w x) ≤ 1 / 6 := by
  classical
  have hM0 : ∀ v : V, (∑ x ∈ compAfterCut F ∅ v, w x) ≤ 1 := fun _ =>
    (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
  obtain ⟨C₁, hC₁_card, hC₁_bd⟩ := cut_forest_components_halve F hF w hw hW (1 / 2) 1
    (by norm_num) 1 (by norm_num) hM0
  let V₁ := {y : V // y ∉ C₁}
  let F₁ : SimpleGraph V₁ := F.induce {y : V | y ∉ C₁}
  have hF₁ : F₁.IsAcyclic := fun _ p hp =>
    hF (p.map (SimpleGraph.Embedding.induce (G := F) {y : V | y ∉ C₁}).toHom)
      (hp.map (SimpleGraph.Embedding.induce (G := F) {y : V | y ∉ C₁}).injective)
  have hW₁ : ∑ x : V₁, w x.val ≤ 1 := by
    have hbi : (∑ x : V₁, w x.val) = ∑ x ∈ Finset.univ.filter (fun y : V => y ∉ C₁), w x :=
      Finset.sum_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbi]
    exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
  have hM₁ : ∀ v : V₁, (∑ x ∈ compAfterCut F₁ ∅ v, w x.val) ≤ 1 / 2 := by
    intro v
    have hbi : (∑ x ∈ compAfterCut F₁ ∅ v, w x.val) = ∑ x ∈ compAfterCut F C₁ v.val, w x := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨_, _, ⟨wx⟩⟩ := (mem_compAfterCut_iff F₁ ∅ v x).mp hx
        rw [mem_compAfterCut_iff]
        exact ⟨v.property, x.property, ⟨wx.map (SimpleGraph.Embedding.induce (G := F₁) _).toHom⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx
        obtain ⟨_, hx1, ⟨wx⟩⟩ := (mem_compAfterCut_iff F C₁ v.val x).mp hx
        refine ⟨⟨x, hx1⟩, (mem_compAfterCut_iff F₁ ∅ v ⟨x, hx1⟩).mpr
          ⟨Finset.notMem_empty _, Finset.notMem_empty _, ?_⟩, rfl⟩
        let emb : F₁ →g F₁.induce {y : V₁ | y ∉ (∅ : Finset V₁)} :=
          { toFun := fun z => ⟨z, Finset.notMem_empty _⟩, map_rel' := id }
        exact ⟨wx.map emb⟩
      · intro _ _; rfl
    rw [hbi]
    have h1 := hC₁_bd v.val v.property
    have hmax : max (1 / 2 : ℝ) ((1 : ℝ) / 2) = 1 / 2 := by norm_num
    rwa [hmax] at h1
  obtain ⟨C₂', hC₂'_card, hC₂'_bd⟩ := cut_forest_components_halve F₁ hF₁ (fun x => w x.val)
    (fun x => hw x.val) hW₁ (1 / 3) (1 / 2) (by norm_num) 2 (by norm_num) hM₁
  let V₂ := {y : V₁ // y ∉ C₂'}
  let F₂ : SimpleGraph V₂ := F₁.induce {y : V₁ | y ∉ C₂'}
  have hF₂ : F₂.IsAcyclic := fun _ p hp =>
    hF₁ (p.map (SimpleGraph.Embedding.induce (G := F₁) {y : V₁ | y ∉ C₂'}).toHom)
      (hp.map (SimpleGraph.Embedding.induce (G := F₁) {y : V₁ | y ∉ C₂'}).injective)
  have hW₂ : ∑ x : V₂, w x.val.val ≤ 1 := by
    have hbi : (∑ x : V₂, w x.val.val) =
        ∑ x ∈ Finset.univ.filter (fun y : V₁ => y ∉ C₂'), w x.val :=
      Finset.sum_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbi]
    exact (Finset.sum_le_univ_sum_of_nonneg fun (x : V₁) => hw x.val).trans hW₁
  have hM₂ : ∀ v : V₂, (∑ x ∈ compAfterCut F₂ ∅ v, w x.val.val) ≤ 1 / 3 := by
    intro v
    have hbi : (∑ x ∈ compAfterCut F₂ ∅ v, w x.val.val) =
        ∑ x ∈ compAfterCut F₁ C₂' v.val, w x.val := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨_, _, ⟨wx⟩⟩ := (mem_compAfterCut_iff F₂ ∅ v x).mp hx
        rw [mem_compAfterCut_iff]
        exact ⟨v.property, x.property, ⟨wx.map (SimpleGraph.Embedding.induce (G := F₂) _).toHom⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx
        obtain ⟨_, hx2, ⟨wx⟩⟩ := (mem_compAfterCut_iff F₁ C₂' v.val x).mp hx
        refine ⟨⟨x, hx2⟩, (mem_compAfterCut_iff F₂ ∅ v ⟨x, hx2⟩).mpr
          ⟨Finset.notMem_empty _, Finset.notMem_empty _, ?_⟩, rfl⟩
        let emb : F₂ →g F₂.induce {y : V₂ | y ∉ (∅ : Finset V₂)} :=
          { toFun := fun z => ⟨z, Finset.notMem_empty _⟩, map_rel' := id }
        exact ⟨wx.map emb⟩
      · intro _ _; rfl
    rw [hbi]
    have h2 := hC₂'_bd v.val v.property
    have hmax : max (1 / 3 : ℝ) ((1 / 2 : ℝ) / 2) = 1 / 3 := by norm_num
    rwa [hmax] at h2
  obtain ⟨C₃'', hC₃''_card, hC₃''_bd⟩ := cut_forest_components_halve F₂ hF₂
    (fun x => w x.val.val) (fun x => hw x.val.val) hW₂ (1 / 6) (1 / 3)
    (by norm_num) 5 (by norm_num) hM₂
  let C₂ : Finset V := C₂'.image Subtype.val
  let C₃ : Finset V := C₃''.image (fun x => x.val.val)
  let C : Finset V := C₁ ∪ C₂ ∪ C₃
  have hC_card : C.card ≤ 8 := by
    have h1 : C.card ≤ (C₁ ∪ C₂).card + C₃.card := Finset.card_union_le (C₁ ∪ C₂) C₃
    have h2 : (C₁ ∪ C₂).card ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
    have hc2 : C₂.card ≤ 2 := Finset.card_image_le.trans hC₂'_card
    have hc3 : C₃.card ≤ 5 := Finset.card_image_le.trans hC₃''_card
    omega
  refine ⟨C, hC_card, fun v hv => ?_⟩
  have hv1 : v ∉ C₁ := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hv2 : (⟨v, hv1⟩ : V₁) ∉ C₂' := fun h =>
    hv (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)))
  have hv3 : (⟨⟨v, hv1⟩, hv2⟩ : V₂) ∉ C₃'' := fun h =>
    hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
  have hbd := hC₃''_bd ⟨⟨v, hv1⟩, hv2⟩ hv3
  have hmax : max (1 / 6 : ℝ) ((1 / 3 : ℝ) / 2) = 1 / 6 := by norm_num
  rw [hmax] at hbd
  have hbi : (∑ x ∈ compAfterCut F C v, w x) =
      ∑ x ∈ compAfterCut F₂ C₃'' ⟨⟨v, hv1⟩, hv2⟩, w x.val.val := by
    symm
    refine Finset.sum_bij (fun x _ => x.val.val) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hx3, ⟨wx⟩⟩ := (mem_compAfterCut_iff F₂ C₃'' ⟨⟨v, hv1⟩, hv2⟩ x).mp hx
      have hxC : x.val.val ∉ C := by
        intro hmem
        simp only [C, Finset.mem_union] at hmem
        rcases hmem with (h1 | h2) | h3
        · exact x.val.property h1
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
          exact x.property (Subtype.ext hyx ▸ hy)
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h3
          exact hx3 (Subtype.ext (Subtype.ext hyx) ▸ hy)
      rw [mem_compAfterCut_iff]
      refine ⟨hv, hxC, ?_⟩
      let emb' : (F₂.induce {y : V₂ | y ∉ C₃''}) →g (F.induce {y : V | y ∉ C}) :=
        { toFun := fun z => ⟨z.val.val.val, by
            intro hmem
            simp only [C, Finset.mem_union] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact z.val.val.property h1
            · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
              exact z.val.property (Subtype.ext hyx ▸ hy)
            · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h3
              exact z.property (Subtype.ext (Subtype.ext hyx) ▸ hy)⟩
          map_rel' := id }
      exact ⟨wx.map emb'⟩
    · intro a _ b _ hab; exact Subtype.ext (Subtype.ext hab)
    · intro x hx
      obtain ⟨_, hxC, ⟨wx⟩⟩ := (mem_compAfterCut_iff F C v x).mp hx
      have hx1 : x ∉ C₁ := fun h => hxC (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hx2 : (⟨x, hx1⟩ : V₁) ∉ C₂' := fun h =>
        hxC (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)))
      have hx3 : (⟨⟨x, hx1⟩, hx2⟩ : V₂) ∉ C₃'' := fun h =>
        hxC (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
      refine ⟨⟨⟨x, hx1⟩, hx2⟩, (mem_compAfterCut_iff F₂ C₃'' _ _).mpr ⟨hv3, hx3, ?_⟩, rfl⟩
      let emb : (F.induce {y : V | y ∉ C}) →g (F₂.induce {y : V₂ | y ∉ C₃''}) :=
        { toFun := fun z =>
            have hz1 : z.val ∉ C₁ := fun h =>
              z.property (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            have hz2 : (⟨z.val, hz1⟩ : V₁) ∉ C₂' := fun h =>
              z.property (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)))
            have hz3 : (⟨⟨z.val, hz1⟩, hz2⟩ : V₂) ∉ C₃'' := fun h =>
              z.property (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
            ⟨⟨⟨z.val, hz1⟩, hz2⟩, hz3⟩
          map_rel' := id }
      exact ⟨wx.map emb⟩
    · intro _ _; rfl
  rw [hbi]; exact hbd

/-- **Two-weight forest separator** (with explicit constant `16`): for any finite forest `F`
on `V` and any subset `V' ⊆ V`, there is a
partition `(A, B, C)` of `V` with `|C| ≤ 16`, `|A|, |B| ≤ 2|V|/3`, `|V' ∩ A|, |V' ∩ B| ≤ 2|V'|/3`,
and no edge between `A` and `B`. -/
theorem forest_two_weight_separator {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (V' : Finset V) :
    ∃ A B C : Finset V,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = Finset.univ ∧
      C.card ≤ 16 ∧
      (A.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
      (B.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
      ((V' ∩ A).card : ℝ) ≤ 2 * (V'.card : ℝ) / 3 ∧
      ((V' ∩ B).card : ℝ) ≤ 2 * (V'.card : ℝ) / 3 ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ F.Adj a b := by
  classical
  let w₁ (v : V) : ℝ := if Fintype.card V = 0 then 0 else 1 / (Fintype.card V : ℝ)
  let w₂ (v : V) : ℝ := if V'.card = 0 then 0 else if v ∈ V' then 1 / (V'.card : ℝ) else 0
  have hw₁0 (v : V) : 0 ≤ w₁ v := by dsimp only [w₁]; split_ifs <;> positivity
  have hw₂0 (v : V) : 0 ≤ w₂ v := by dsimp only [w₂]; split_ifs <;> positivity
  have hW₁ : ∑ v : V, w₁ v ≤ 1 := by
    by_cases h0 : Fintype.card V = 0
    · simp [w₁, h0]
    · have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      simp only [w₁, h0, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_one_div_cancel hpos]
  have hW₂ : ∑ v : V, w₂ v ≤ 1 := by
    by_cases h0 : V'.card = 0
    · simp [w₂, h0]
    · have hpos : (V'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      simp only [w₂, h0, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      rw [mul_one_div_cancel hpos]
  obtain ⟨C₁, hC₁_card, hC₁_bd⟩ := exists_forest_cut_le_one_sixth F hF w₁ hw₁0 hW₁
  let V₁ := {y : V // y ∉ C₁}
  let F₁ : SimpleGraph V₁ := F.induce {y : V | y ∉ C₁}
  have hF₁ : F₁.IsAcyclic := fun _ p hp =>
    hF (p.map (SimpleGraph.Embedding.induce (G := F) {y : V | y ∉ C₁}).toHom)
      (hp.map (SimpleGraph.Embedding.induce (G := F) {y : V | y ∉ C₁}).injective)
  have hW₂' : ∑ x : V₁, w₂ x.val ≤ 1 := by
    have hbi : (∑ x : V₁, w₂ x.val) = ∑ x ∈ Finset.univ.filter (fun y : V => y ∉ C₁), w₂ x :=
      Finset.sum_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbi]
    exact (Finset.sum_le_univ_sum_of_nonneg hw₂0).trans hW₂
  obtain ⟨C₂', hC₂'_card, hC₂'_bd⟩ := exists_forest_cut_le_one_sixth F₁ hF₁
    (fun x => w₂ x.val) (fun x => hw₂0 x.val) hW₂'
  let C : Finset V := C₁ ∪ C₂'.image Subtype.val
  have hC_card : C.card ≤ 16 :=
    (Finset.card_union_le _ _).trans (by
      have := Finset.card_image_le (f := Subtype.val) (s := C₂'); omega)
  let G' : SimpleGraph {y : V // y ∉ C} := F.induce {y : V | y ∉ C}
  let K := G'.ConnectedComponent
  let _ : Fintype K := Fintype.ofFinite K
  let compV (k : K) : Finset V :=
    Finset.univ.filter fun v => ∃ hv : v ∉ C, G'.connectedComponentMk ⟨v, hv⟩ = k
  let xk (k : K) : ℝ := ∑ v ∈ compV k, w₁ v
  let yk (k : K) : ℝ := ∑ v ∈ compV k, w₂ v
  have hdisjK : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint compV := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨_, hk1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hk2⟩ := (Finset.mem_filter.mp h2).2
    exact hne (hk1.symm.trans hk2)
  have hxk0 (k : K) : 0 ≤ xk k := Finset.sum_nonneg fun v _ => hw₁0 v
  have hyk0 (k : K) : 0 ≤ yk k := Finset.sum_nonneg fun v _ => hw₂0 v
  have hxk_sum : ∑ k : K, xk k ≤ 1 := by
    rw [← Finset.sum_biUnion hdisjK]
    exact (Finset.sum_le_univ_sum_of_nonneg hw₁0).trans hW₁
  have hyk_sum : ∑ k : K, yk k ≤ 1 := by
    rw [← Finset.sum_biUnion hdisjK]
    exact (Finset.sum_le_univ_sum_of_nonneg hw₂0).trans hW₂
  have hxk_le (k : K) : xk k ≤ 1 / 6 := by
    obtain ⟨v, hv⟩ := k.nonempty_supp
    have hv1 : v.val ∉ C₁ := fun h => v.property (Finset.mem_union_left _ h)
    have hsub : compV k ⊆ compAfterCut F C₁ v.val := by
      intro x hx
      obtain ⟨hxC, hxk⟩ := (Finset.mem_filter.mp hx).2
      have hx1 : x ∉ C₁ := fun h => hxC (Finset.mem_union_left _ h)
      rw [mem_compAfterCut_iff]
      refine ⟨hv1, hx1, ?_⟩
      obtain ⟨wpath⟩ := SimpleGraph.ConnectedComponent.exact (hv.trans hxk.symm)
      let emb : G' →g F₁ :=
        { toFun := fun z => ⟨z.val, fun h => z.property (Finset.mem_union_left _ h)⟩
          map_rel' := id }
      exact ⟨wpath.map emb⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw₁0 x).trans
      (hC₁_bd v.val hv1)
  have hyk_le (k : K) : yk k ≤ 1 / 6 := by
    obtain ⟨v, hv⟩ := k.nonempty_supp
    have hv1 : v.val ∉ C₁ := fun h => v.property (Finset.mem_union_left _ h)
    have hv2 : (⟨v.val, hv1⟩ : V₁) ∉ C₂' := fun h =>
      v.property (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
    have hbd := hC₂'_bd ⟨v.val, hv1⟩ hv2
    have hsub : compV k ⊆ (compAfterCut F₁ C₂' ⟨v.val, hv1⟩).image Subtype.val := by
      intro x hx
      obtain ⟨hxC, hxk⟩ := (Finset.mem_filter.mp hx).2
      have hx1 : x ∉ C₁ := fun h => hxC (Finset.mem_union_left _ h)
      have hx2 : (⟨x, hx1⟩ : V₁) ∉ C₂' := fun h =>
        hxC (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
      refine Finset.mem_image.mpr
        ⟨⟨x, hx1⟩, (mem_compAfterCut_iff F₁ C₂' _ _).mpr ⟨hv2, hx2, ?_⟩, rfl⟩
      obtain ⟨wpath⟩ := SimpleGraph.ConnectedComponent.exact (hv.trans hxk.symm)
      let emb : G' →g (F₁.induce {y : V₁ | y ∉ C₂'}) :=
        { toFun := fun z =>
            have hz1 : z.val ∉ C₁ := fun h => z.property (Finset.mem_union_left _ h)
            have hz2 : (⟨z.val, hz1⟩ : V₁) ∉ C₂' := fun h =>
              z.property (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
            ⟨⟨z.val, hz1⟩, hz2⟩
          map_rel' := id }
      exact ⟨wpath.map emb⟩
    have hsum_img : (∑ x ∈ (compAfterCut F₁ C₂' ⟨v.val, hv1⟩).image Subtype.val, w₂ x) =
        ∑ x ∈ compAfterCut F₁ C₂' ⟨v.val, hv1⟩, w₂ x.val :=
      Finset.sum_image fun _ _ _ _ h => Subtype.ext h
    calc yk k ≤ ∑ x ∈ (compAfterCut F₁ C₂' ⟨v.val, hv1⟩).image Subtype.val, w₂ x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw₂0 x
      _ = ∑ x ∈ compAfterCut F₁ C₂' ⟨v.val, hv1⟩, w₂ x.val := hsum_img
      _ ≤ 1 / 6 := hbd
  obtain ⟨S, hSx, hCx, hSy, hCy⟩ :=
    two_weight_bin_packing xk yk hxk0 hyk0 hxk_sum hyk_sum hxk_le hyk_le
  let A : Finset V := S.biUnion compV
  let B : Finset V := (Finset.univ \ S).biUnion compV
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨k₁, hk₁, hv1⟩ := Finset.mem_biUnion.mp hvA
    obtain ⟨k₂, hk₂, hv2⟩ := Finset.mem_biUnion.mp hvB
    have hne : k₁ ≠ k₂ := fun h => (Finset.mem_sdiff.mp hk₂).2 (h ▸ hk₁)
    exact Finset.disjoint_left.mp (hdisjK (Finset.mem_univ _) (Finset.mem_univ _) hne) hv1 hv2
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro v hvA hvC
    obtain ⟨_, _, hv1⟩ := Finset.mem_biUnion.mp hvA
    exact (Finset.mem_filter.mp hv1).2.1 hvC
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro v hvB hvC
    obtain ⟨_, _, hv1⟩ := Finset.mem_biUnion.mp hvB
    exact (Finset.mem_filter.mp hv1).2.1 hvC
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvC : v ∈ C
    · exact Or.inr hvC
    · left
      let k := G'.connectedComponentMk ⟨v, hvC⟩
      have hvk : v ∈ compV k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC, rfl⟩
      by_cases hkS : k ∈ S
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨k, hkS, hvk⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkS⟩, hvk⟩)
  have hcard_bound (T : Finset K) (hTx : (∑ k ∈ T, xk k) ≤ 2 / 3)
      (hTy : (∑ k ∈ T, yk k) ≤ 2 / 3) :
      ((T.biUnion compV).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
      ((V' ∩ T.biUnion compV).card : ℝ) ≤ 2 * (V'.card : ℝ) / 3 := by
    have hdisjT : (T : Set K).PairwiseDisjoint compV := fun k₁ _ k₂ _ hne =>
      hdisjK (Finset.mem_univ _) (Finset.mem_univ _) hne
    have hsum1 : ∑ v ∈ T.biUnion compV, w₁ v = ∑ k ∈ T, xk k := Finset.sum_biUnion hdisjT
    have hsum2 : ∑ v ∈ T.biUnion compV, w₂ v = ∑ k ∈ T, yk k := Finset.sum_biUnion hdisjT
    constructor
    · by_cases h0 : Fintype.card V = 0
      · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
        simp [Finset.eq_empty_of_isEmpty]
      · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have h1 : ((T.biUnion compV).card : ℝ) / (Fintype.card V : ℝ) ≤ 2 / 3 := by
          have heq : ∑ v ∈ T.biUnion compV, w₁ v =
              ((T.biUnion compV).card : ℝ) / (Fintype.card V : ℝ) := by
            simp only [w₁, h0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          linarith
        have hmul := (div_le_iff₀ hpos).mp h1
        linarith
    · by_cases h0 : V'.card = 0
      · have hE : V' = ∅ := Finset.card_eq_zero.mp h0
        simp [hE]
      · have hpos : (0 : ℝ) < (V'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have h2 : ((V' ∩ T.biUnion compV).card : ℝ) / (V'.card : ℝ) ≤ 2 / 3 := by
          have heq : ∑ v ∈ T.biUnion compV, w₂ v =
              ((V' ∩ T.biUnion compV).card : ℝ) / (V'.card : ℝ) := by
            simp only [w₂, h0, ↓reduceIte, Finset.sum_ite_mem, Finset.inter_comm,
              Finset.sum_const, nsmul_eq_mul, mul_one_div]
          linarith
        have hmul := (div_le_iff₀ hpos).mp h2
        linarith
  obtain ⟨hA1, hA2⟩ := hcard_bound S hSx hSy
  obtain ⟨hB1, hB2⟩ := hcard_bound (Finset.univ \ S) hCx hCy
  refine ⟨A, B, C, hAB, hAC, hBC, hunion, hC_card, hA1, hB1, hA2, hB2, ?_⟩
  intro a ha b hb hab
  obtain ⟨k₁, hk₁, ha1⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨k₂, hk₂, hb2⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨haC, ha_eq⟩ := (Finset.mem_filter.mp ha1).2
  obtain ⟨hbC, hb_eq⟩ := (Finset.mem_filter.mp hb2).2
  have hsame : k₁ = k₂ := by
    rw [← ha_eq, ← hb_eq]
    exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := G') hab)
  exact (Finset.mem_sdiff.mp hk₂).2 (hsame ▸ hk₁)

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
