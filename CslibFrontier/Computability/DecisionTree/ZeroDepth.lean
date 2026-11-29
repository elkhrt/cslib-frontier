module

public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Foundations.Data.BitString.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Zero-Branch Depth and Leaf-Count Bounds for Decision Trees

Defines the asymmetric `0`-depth `zeroDepth` of a binary decision tree (the maximum number of
`false`-edges along any root-to-leaf path) and establishes its stability under query pruning as
well as the combinatorial binomial-sum upper bound on leaf count in terms of `zeroDepth` and
standard depth.
-/

public section

namespace CslibFrontier.DecisionTree

open Finset Cslib Cslib.BitString

/-- Maximum number of `false`-branches along any root-to-leaf path of a decision tree. -/
def zeroDepth {ι β : Type*} : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ ifFalse ifTrue => max (zeroDepth ifFalse + 1) (zeroDepth ifTrue)

@[simp]
theorem zeroDepth_leaf {ι β : Type*} (b : β) :
    zeroDepth (DecisionTree.leaf b : DecisionTree ι β) = 0 := by
  rfl

@[simp]
theorem zeroDepth_node {ι β : Type*} (i : ι) (ifFalse ifTrue : DecisionTree ι β) :
    zeroDepth (DecisionTree.node i ifFalse ifTrue) =
      max (zeroDepth ifFalse + 1) (zeroDepth ifTrue) := by
  rfl

/-- Pruning repeated queries never increases the `0`-depth of a decision tree. -/
theorem zeroDepth_prune_le {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (ρ : PartialAssignment ι) : zeroDepth (t.prune ρ) ≤ zeroDepth t := by
  induction t generalizing ρ with
  | leaf b => simp [DecisionTree.prune]
  | node i left right ihl ihr =>
    simp only [DecisionTree.prune]
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        exact (ihl ρ).trans (by simp only [zeroDepth_node]; omega)
      | true =>
        exact (ihr ρ).trans (by simp only [zeroDepth_node]; omega)
    | none =>
      simp only [zeroDepth_node]
      have hl := ihl (Function.update ρ i (some false))
      have hr := ihr (Function.update ρ i (some true))
      omega

/-- Any binary decision tree with `0`-depth at most `d` and depth at most `p` has at most
`∑ k ∈ range (d + 1), p.choose k` leaves. -/
theorem leafCount_le_sum_choose_zeroDepth {ι β : Type*} (t : DecisionTree ι β) {d p : ℕ}
    (hz : zeroDepth t ≤ d) (hd : t.depth ≤ p) :
    t.leafCount ≤ ∑ k ∈ range (d + 1), p.choose k := by
  induction t generalizing d p with
  | leaf =>
    rw [Finset.sum_range_succ']
    simp [DecisionTree.leafCount]
  | node i l r ihl ihr =>
    simp only [zeroDepth_node, DecisionTree.depth_node] at hz hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hl := ihl (d := d') (p := p') (by omega) (by omega)
    have hr := ihr (d := d' + 1) (p := p') (by omega) (by omega)
    have hsum :
        (∑ k ∈ range (d' + 1 + 1), p'.choose k) + (∑ k ∈ range (d' + 1), p'.choose k) =
          ∑ k ∈ range (d' + 1 + 1), (p' + 1).choose k := by
      simpa only [BitString.ballSize] using (BitString.ballSize_succ_succ p' d').symm
    change l.leafCount + r.leafCount ≤ _
    omega

/-- Binomial partial sum bound: for `p ≥ 2` and any `d`,
`∑ k ∈ range (d + 1), p.choose k ≤ p ^ (d + 1)`. -/
theorem sum_choose_le_pow {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    ∑ k ∈ range (d + 1), p.choose k ≤ p ^ (d + 1) := by
  have hgeom : (p - 1) * ∑ k ∈ range (d + 1), p ^ k + 1 = p ^ (d + 1) := by
    induction d with
    | zero => simp; omega
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ' p (m + 1)]
      have hsub : (p - 1) * p ^ (m + 1) + p ^ (m + 1) = p * p ^ (m + 1) := by
        have hp1 : 1 ≤ p := by omega
        calc (p - 1) * p ^ (m + 1) + p ^ (m + 1)
            = (p - 1 + 1) * p ^ (m + 1) := by ring
          _ = p * p ^ (m + 1) := by rw [Nat.sub_add_cancel hp1]
      omega
  have hterm : ∀ k ∈ range (d + 1), p.choose k ≤ p ^ k := by
    intro k _
    have hmul : p.descFactorial k = k.factorial * p.choose k :=
      Nat.descFactorial_eq_factorial_mul_choose p k
    have hdesc : p.descFactorial k ≤ p ^ k := Nat.descFactorial_le_pow p k
    have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
    have hle : p.choose k ≤ k.factorial * p.choose k := Nat.le_mul_of_pos_left _ hfac
    exact hle.trans (hmul.symm.le.trans hdesc)
  have hsum_le : ∑ k ∈ range (d + 1), p.choose k ≤ ∑ k ∈ range (d + 1), p ^ k :=
    Finset.sum_le_sum hterm
  have hmul_le : ∑ k ∈ range (d + 1), p ^ k ≤ (p - 1) * ∑ k ∈ range (d + 1), p ^ k :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- On a finite coordinate domain of cardinality `p ≥ 2`, pruning a decision tree `t` yields a
tree with at most `p ^ (zeroDepth t + 1)` leaves. -/
theorem leafCount_prune_le_pow {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (t : DecisionTree ι β) :
    (t.prune PartialAssignment.empty).leafCount ≤ Fintype.card ι ^ (zeroDepth t + 1) :=
  (leafCount_le_sum_choose_zeroDepth (t.prune PartialAssignment.empty)
    (zeroDepth_prune_le t _) (DecisionTree.depth_prune_empty_le_card t)).trans
    (sum_choose_le_pow hcard (zeroDepth t))

end CslibFrontier.DecisionTree
