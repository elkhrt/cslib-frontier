module

public import CslibFrontier.Computability.DecisionTree.Fourier

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Top-level Fourier `ℓ₁` weight of decision trees

Every bounded real function computed by a decision tree of depth at most `t` has total `ℓ₁` Fourier
weight at degree `t` bounded by one:
`∑_{|S| = t} |f̂(S)| ≤ 1`.

While the full `ℓ₁` spectral norm over all Fourier levels can grow up to `2 ^ t`, restricting to
the top degree `t` eliminates the exponential factor completely. The proof proceeds by induction
on the depth bound `t`, combining the node recurrence for decision-tree Fourier coefficients with
vanishing of Fourier coefficients above the subtree depth.

## Main results

* `CslibFrontier.DecisionTree.sum_abs_fourierCoeff_level_le`: for any decision tree of depth at
  most `t` and any `[-1, 1]`-bounded leaf evaluation map `g`, the sum of `|f̂(S)|` over sets `S`
  of cardinality `t` is at most `1`.
* `CslibFrontier.DecisionTree.sum_abs_fourierCoeff_signVal_level_le`: specialization to Boolean
  decision trees evaluated in `{±1}` via `signVal`.
-/

public section

namespace CslibFrontier.DecisionTree

open Finset Cslib Cslib.BitString Cslib.DecisionTree
open scoped BigOperators

/-- **Top-level `ℓ₁` Fourier weight bound for decision trees**:
for any decision tree `T` of depth at most `t` and any real-valued leaf map `g : β → ℝ` bounded
by `1` in absolute value, `∑_{|S| = t} |fourierCoeff (fun x ↦ g (T.eval x)) S| ≤ 1`. -/
theorem sum_abs_fourierCoeff_level_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) :
    ∀ {t : ℕ} (T : DecisionTree ι β), T.depth ≤ t →
      (∑ S : Finset ι with #S = t, |fourierCoeff (fun x ↦ g (T.eval x)) S|) ≤ 1
  | t, .leaf b, _ => by
    simp only [DecisionTree.eval_leaf]
    by_cases ht : t = 0
    · subst ht
      have hfilt : (univ.filter (fun S : Finset ι ↦ #S = 0)) = {∅} := by
        ext S
        simp [card_eq_zero]
      rw [hfilt, sum_singleton, fourierCoeff_const, ite_eq_left rfl]
      exact hg b
    · have hzero : ∀ S ∈ univ.filter (fun S : Finset ι ↦ #S = t),
          |fourierCoeff (fun _ : ι → Bool ↦ g b) S| = 0 := by
        intro S hS
        have hne : S ≠ ∅ := by
          intro h0
          have hc := (mem_filter.mp hS).2
          rw [h0, card_empty] at hc
          exact ht hc.symm
        simp [fourierCoeff_const, hne]
      rw [sum_eq_zero hzero]
      norm_num
  | 0, .node _ _ _, hdepth => by
    simp at hdepth
  | d + 1, .node i t₀ t₁, hdepth => by
    have ht₀ : t₀.depth ≤ d := by
      simp only [DecisionTree.depth_node] at hdepth
      exact le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hdepth)
    have ht₁ : t₁.depth ≤ d := by
      simp only [DecisionTree.depth_node] at hdepth
      exact le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hdepth)
    have hcoeff : ∀ S : Finset ι, #S = d + 1 →
        |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀ t₁).eval x)) S| ≤
          if i ∈ S then
            (1 / 2 : ℝ) * (|fourierCoeff (fun x ↦ g (t₀.eval x)) (S.erase i)| +
              |fourierCoeff (fun x ↦ g (t₁.eval x)) (S.erase i)|)
          else 0 := by
      intro S hScard
      rw [fourierCoeff_eval_node]
      have h0S : fourierCoeff (fun x ↦ g (t₀.eval x)) S = 0 :=
        fourierCoeff_eq_zero_of_depth_lt g t₀ (by omega)
      have h1S : fourierCoeff (fun x ↦ g (t₁.eval x)) S = 0 :=
        fourierCoeff_eq_zero_of_depth_lt g t₁ (by omega)
      rw [h0S, h1S, add_zero, zero_div, zero_add]
      by_cases hi : i ∈ S
      · have hsd : symmDiff {i} S = S.erase i := by
          ext u
          by_cases hu : u = i
          · subst hu; simp [Finset.mem_symmDiff, hi]
          · simp [Finset.mem_symmDiff, hu]
        rw [ite_eq_left hi, hsd, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_inv_mul, one_div]
        gcongr
        exact abs_sub _ _
      · have hsd : symmDiff {i} S = insert i S := by
          ext u
          by_cases hu : u = i
          · subst hu; simp [Finset.mem_symmDiff, hi]
          · simp [Finset.mem_symmDiff, hu]
        have hgt : t₀.depth < #(insert i S) := by rw [card_insert_of_notMem hi]; omega
        have hgt₁ : t₁.depth < #(insert i S) := by rw [card_insert_of_notMem hi]; omega
        rw [ite_eq_right hi, hsd, fourierCoeff_eq_zero_of_depth_lt g t₀ hgt,
          fourierCoeff_eq_zero_of_depth_lt g t₁ hgt₁]
        simp
    let dom := (univ.filter (fun S : Finset ι ↦ #S = d + 1)).filter (fun S ↦ i ∈ S)
    have hinj : Set.InjOn (fun S : Finset ι ↦ S.erase i) (dom : Set (Finset ι)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      dsimp only at hEq
      rw [← insert_erase (mem_filter.mp hS₁).2, ← insert_erase (mem_filter.mp hS₂).2, hEq]
    have hsub : dom.image (fun S ↦ S.erase i) ⊆ univ.filter (fun U : Finset ι ↦ #U = d) := by
      intro U hU
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
      have hS' := mem_filter.mp hS
      have hcard := (mem_filter.mp hS'.1).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [card_erase_of_mem hS'.2]; omega⟩
    have hsum_le :
        (∑ S : Finset ι with #S = d + 1,
          |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀ t₁).eval x)) S|) ≤
        (1 / 2 : ℝ) *
          ((∑ U : Finset ι with #U = d, |fourierCoeff (fun x ↦ g (t₀.eval x)) U|) +
           (∑ U : Finset ι with #U = d, |fourierCoeff (fun x ↦ g (t₁.eval x)) U|)) := by
      calc (∑ S : Finset ι with #S = d + 1,
            |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀ t₁).eval x)) S|)
          ≤ ∑ S : Finset ι with #S = d + 1,
              if i ∈ S then
                (1 / 2 : ℝ) * (|fourierCoeff (fun x ↦ g (t₀.eval x)) (S.erase i)| +
                  |fourierCoeff (fun x ↦ g (t₁.eval x)) (S.erase i)|)
              else 0 := sum_le_sum fun S hS ↦ hcoeff S (mem_filter.mp hS).2
        _ = ∑ S ∈ dom,
              (1 / 2 : ℝ) * (|fourierCoeff (fun x ↦ g (t₀.eval x)) (S.erase i)| +
                |fourierCoeff (fun x ↦ g (t₁.eval x)) (S.erase i)|) := by
            rw [← sum_filter]
        _ = ∑ U ∈ dom.image (fun S ↦ S.erase i),
              (1 / 2 : ℝ) * (|fourierCoeff (fun x ↦ g (t₀.eval x)) U| +
                |fourierCoeff (fun x ↦ g (t₁.eval x)) U|) :=
            (sum_image
              (f := fun U ↦ (1 / 2 : ℝ) * (|fourierCoeff (fun x ↦ g (t₀.eval x)) U| +
                |fourierCoeff (fun x ↦ g (t₁.eval x)) U|)) hinj).symm
        _ ≤ ∑ U : Finset ι with #U = d,
              (1 / 2 : ℝ) * (|fourierCoeff (fun x ↦ g (t₀.eval x)) U| +
                |fourierCoeff (fun x ↦ g (t₁.eval x)) U|) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (1 / 2 : ℝ) *
              ((∑ U : Finset ι with #U = d, |fourierCoeff (fun x ↦ g (t₀.eval x)) U|) +
               (∑ U : Finset ι with #U = d, |fourierCoeff (fun x ↦ g (t₁.eval x)) U|)) := by
            rw [← mul_sum, sum_add_distrib]
    have ih₀ := sum_abs_fourierCoeff_level_le g hg t₀ ht₀
    have ih₁ := sum_abs_fourierCoeff_level_le g hg t₁ ht₁
    linarith

/-- Specialization of `sum_abs_fourierCoeff_level_le` to `{±1}`-valued Boolean decision trees. -/
theorem sum_abs_fourierCoeff_signVal_level_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (T : DecisionTree ι Bool) (hT : T.depth ≤ t) :
    (∑ S : Finset ι with #S = t, |fourierCoeff (fun x ↦ signVal (T.eval x)) S|) ≤ 1 :=
  sum_abs_fourierCoeff_level_le signVal (fun b ↦ by rw [abs_signVal]) T hT

end CslibFrontier.DecisionTree
