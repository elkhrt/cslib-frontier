module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AverageCase
import CslibFrontier.Probability.Minimax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Aborting Query Complexity Equivalence and Yao Minimax Principle

This module establishes the quantitative equivalence between average-case randomized query
complexity and aborting randomized query complexity (`abort_average_equiv`), together with a
minimax principle relating aborting randomized query complexity to distributional aborting query
complexity (`yao_minimax_abort`).

## Main definitions

* `treeTruncate`: depth truncation of a decision tree, aborting (`none`) on paths exceeding a
  query budget.
* `repeatUntilSome`: sequential repetition of aborting decision trees until a non-aborting output
  is obtained.

## Main results

* `abort_average_equiv`: two-sided equivalence between `avgRandQueryComplexity` and
  `abortRandComplexity`.
* `yao_minimax_abort`: minimax equivalence between worst-case aborting randomized complexity and
  supremum distributional aborting complexity via LP duality.
-/

public section
namespace CslibFrontier.Computability.QueryComplexity

open Cslib Convexity Finset
open scoped NNReal BigOperators

/-! ### Result : Aborting vs. Average Query Complexity -/

section AbortAverage

variable {ι β : Type*}

/-- Truncate a decision tree at depth `d`: any path attempting more than `d` queries aborts
(`none`), while paths completing within `d` queries output `some (t.eval x)`. -/
def treeTruncate : ℕ → DecisionTree ι β → DecisionTree ι (Option β)
  | _, .leaf b => .leaf (some b)
  | 0, .node _ _ _ => .leaf none
  | d + 1, .node i t₀ t₁ => .node i (treeTruncate d t₀) (treeTruncate d t₁)

/-- `treeTruncate d t` has structural depth at most `d`. -/
theorem depth_treeTruncate_le (d : ℕ) (t : DecisionTree ι β) :
    (treeTruncate d t).depth ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [treeTruncate]
  | succ d ih =>
    cases t with
    | leaf b => simp [treeTruncate]
    | node i t₀ t₁ =>
      simp only [treeTruncate, DecisionTree.depth_node]
      have h0 := ih t₀
      have h1 := ih t₁
      omega

/-- If `t` makes at most `d` queries on `x`, `treeTruncate d t` outputs `some (t.eval x)`. -/
theorem eval_treeTruncate_of_cost_le (d : ℕ) (t : DecisionTree ι β) (x : ι → Bool)
    (h : t.cost x ≤ d) : (treeTruncate d t).eval x = some (t.eval x) := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ => simp [DecisionTree.cost_node] at h
  | succ d ih =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ =>
      cases hx : x i <;> simp only [treeTruncate, DecisionTree.eval_node,
        DecisionTree.cost_node, hx, Bool.cond_false, Bool.cond_true] at h ⊢
      · exact ih t₀ (by omega)
      · exact ih t₁ (by omega)

/-- If `t` makes more than `d` queries on `x`, `treeTruncate d t` aborts (`none`). -/
theorem eval_treeTruncate_of_cost_gt (d : ℕ) (t : DecisionTree ι β) (x : ι → Bool)
    (h : d < t.cost x) : (treeTruncate d t).eval x = none := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf b => simp at h
    | node i t₀ t₁ => rfl
  | succ d ih =>
    cases t with
    | leaf b => simp at h
    | node i t₀ t₁ =>
      cases hx : x i <;> simp only [treeTruncate, DecisionTree.eval_node,
        DecisionTree.cost_node, hx, Bool.cond_false, Bool.cond_true] at h ⊢
      · exact ih t₀ (by omega)
      · exact ih t₁ (by omega)

/-- First inequality of Result :
`δ · R_{δ,ε}(f) ≤ R̄_ε(f)` for every `0 ≤ ε` and `0 < δ`. -/
theorem mul_abortRandComplexity_le_avgRandQueryComplexity [Finite ι] {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (f : (ι → Bool) → β) :
    δ * (abortRandComplexity δ ε f : ℝ) ≤ avgRandQueryComplexity ε f := by
  classical
  refine le_avgRandQueryComplexity hε fun μ q hμ hq => ?_
  have hq0 : 0 ≤ q := RandomizedDecisionTree.expectedCost_nonneg.trans (hq fun _ => false)
  let d : ℕ := Nat.floor (q / δ)
  have hd_le : (d : ℝ) ≤ q / δ := Nat.floor_le (div_nonneg hq0 hδ.le)
  have hd_gt : q / δ < (d : ℝ) + 1 := Nat.lt_floor_add_one (q / δ)
  let μ' : RandomizedDecisionTree ι (Option β) := μ.map (treeTruncate d)
  have hcomp : AbortComputes μ' δ ε f := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [abortProb_eq_sum, sum_simplexMap]
      have hmarkov : ((d : ℝ) + 1) * (μ.weights.sum fun t w =>
          w * if (treeTruncate d t).eval x = none then 1 else 0) ≤ μ.expectedCost x := by
        rw [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [← mul_assoc, mul_comm ((d : ℝ) + 1), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
        by_cases hgt : d < t.cost x
        · rw [eval_treeTruncate_of_cost_gt d t x hgt]
          simp only [↓reduceIte, mul_one]
          exact_mod_cast hgt
        · push Not at hgt
          rw [eval_treeTruncate_of_cost_le d t x hgt]
          simp only [reduceCtorEq, ↓reduceIte, mul_zero]
          exact Nat.cast_nonneg _
      have hqlt : q < δ * ((d : ℝ) + 1) := by linarith [(div_lt_iff₀ hδ).mp hd_gt]
      have hle := hmarkov.trans (hq x)
      nlinarith
    · rw [abortErrProb_eq_sum, sum_simplexMap]
      refine le_trans ?_ (hμ x)
      rw [RandomizedDecisionTree.errorProb_eq_sum]
      refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
      by_cases hgt : d < t.cost x
      · rw [eval_treeTruncate_of_cost_gt d t x hgt]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        split_ifs <;> norm_num
      · push Not at hgt
        rw [eval_treeTruncate_of_cost_le d t x hgt]
        by_cases heq : t.eval x = f x <;> simp [heq]
  have hdepth : μ'.depth ≤ d := by
    refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_
    obtain ⟨s, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact depth_treeTruncate_le d s
  have hR : (abortRandComplexity δ ε f : ℝ) ≤ d := by
    exact_mod_cast (abortRandComplexity_le_depth hcomp).trans hdepth
  calc δ * (abortRandComplexity δ ε f : ℝ) ≤ δ * d := mul_le_mul_of_nonneg_left hR hδ.le
    _ ≤ δ * (q / δ) := mul_le_mul_of_nonneg_left hd_le hδ.le
    _ = q := mul_div_cancel₀ q hδ.ne'

/-- Run up to `M` aborting decision trees in sequence, returning the first non-`none` output and
falling back to `fallback` if all `M` runs abort. -/
def repeatUntilSome :
    {M : ℕ} → (Fin M → DecisionTree ι (Option β)) → DecisionTree ι β → DecisionTree ι β
  | 0, _, fallback => fallback
  | _ + 1, ts, fallback =>
      treeBind (ts 0) fun
        | some b => .leaf b
        | none => repeatUntilSome (Fin.tail ts) fallback

/-- Evaluation of `repeatUntilSome` in the successor case. -/
theorem eval_repeatUntilSome_succ {M : ℕ} (ts : Fin (M + 1) → DecisionTree ι (Option β))
    (fallback : DecisionTree ι β) (x : ι → Bool) :
    (repeatUntilSome ts fallback).eval x =
      match (ts 0).eval x with
      | some b => b
      | none => (repeatUntilSome (Fin.tail ts) fallback).eval x := by
  rw [repeatUntilSome, eval_treeBind]
  cases (ts 0).eval x <;> rfl

/-- Executed query cost of `repeatUntilSome` in the successor case. -/
theorem cost_repeatUntilSome_succ {M : ℕ} (ts : Fin (M + 1) → DecisionTree ι (Option β))
    (fallback : DecisionTree ι β) (x : ι → Bool) :
    (repeatUntilSome ts fallback).cost x =
      (ts 0).cost x +
        match (ts 0).eval x with
        | some _ => 0
        | none => (repeatUntilSome (Fin.tail ts) fallback).cost x := by
  rw [repeatUntilSome, cost_treeBind]
  cases (ts 0).eval x <;> rfl

/-- Second inequality of Result :
`R̄_ε(f) ≤ (1 / (1 - δ)) · R_{δ, (1-δ)ε}(f)` for `0 ≤ ε` and `0 < δ < 1`. -/
theorem avgRandQueryComplexity_le_div_mul_abortRandComplexity [Finite ι] {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 ≤ ε) (f : (ι → Bool) → β) :
    avgRandQueryComplexity ε f ≤
      (1 / (1 - δ)) * (abortRandComplexity δ ((1 - δ) * ε) f : ℝ) := by
  let := Fintype.ofFinite ι
  have h1δ : 0 < 1 - δ := by linarith
  obtain ⟨μ, hμ, hμd⟩ := exists_abortComputes_depth_eq hδ0.le (mul_nonneg h1δ.le hε) f
  obtain ⟨tFall, htFall, hdFall⟩ := DecisionTree.exists_computes f
  let q : ℕ := abortRandComplexity δ ((1 - δ) * ε) f
  let ν : ℕ → RandomizedDecisionTree ι β := fun M =>
    (simplexIid μ M).map fun ts => repeatUntilSome ts tFall
  have hν_err : ∀ M : ℕ, (ν M).Computes ε f := by
    intro M
    induction M with
    | zero =>
      intro x
      classical
      rw [RandomizedDecisionTree.errorProb_eq_sum]
      simp [ν, simplexIid_zero, repeatUntilSome, htFall x, hε]
    | succ M ih =>
      intro x
      classical
      rw [RandomizedDecisionTree.errorProb_eq_sum]
      change ((simplexIid μ (M + 1)).map fun ts => repeatUntilSome ts tFall).weights.sum _ ≤ ε
      rw [sum_simplexMap, simplexIid_succ, sum_simplexMap, sum_simplexProd]
      have hstep : ∀ (t : DecisionTree ι (Option β))
          (ts : Fin M → DecisionTree ι (Option β)),
          (if (repeatUntilSome (Fin.cons t ts) tFall).eval x = f x then (0 : ℝ) else 1) =
            (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then 1 else 0) +
              (if t.eval x = none then 1 else 0) *
                (if (repeatUntilSome ts tFall).eval x = f x then 0 else 1) := by
        intro t ts
        rw [eval_repeatUntilSome_succ]
        simp only [Fin.cons_zero, Fin.tail_cons]
        cases ht : t.eval x with
        | none => simp
        | some b =>
          by_cases hb : b = f x <;> simp [hb]
      simp_rw [hstep, mul_add]
      have hinner : ∀ t : DecisionTree ι (Option β),
          ((simplexIid μ M).weights.sum fun ts u =>
            u * (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then (1 : ℝ) else 0) +
              u * ((if t.eval x = none then 1 else 0) *
                (if (repeatUntilSome ts tFall).eval x = f x then 0 else 1))) =
            (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then 1 else 0) +
              (if t.eval x = none then 1 else 0) * (ν M).errorProb f x := fun t => by
        rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          show ∑ y ∈ (simplexIid μ M).weights.support, (simplexIid μ M).weights y = 1 from
            (simplexIid μ M).total, one_mul]
        congr 1
        have hmul : ∀ ts : Fin M → DecisionTree ι (Option β),
            (simplexIid μ M).weights ts * ((if t.eval x = none then (1 : ℝ) else 0) *
              (if (repeatUntilSome ts tFall).eval x = f x then 0 else 1)) =
            (if t.eval x = none then 1 else 0) * ((simplexIid μ M).weights ts *
              if (repeatUntilSome ts tFall).eval x = f x then 0 else 1) := fun ts => by ring
        simp_rw [hmul, ← Finset.mul_sum]
        congr 1
        rw [RandomizedDecisionTree.errorProb_eq_sum]
        exact (sum_simplexMap (simplexIid μ M) (fun ts => repeatUntilSome ts tFall)
          (fun t => if t.eval x = f x then (0 : ℝ) else 1)).symm
      simp_rw [hinner, mul_add]
      have hsum : (μ.weights.sum fun t w =>
          w * (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then (1 : ℝ) else 0) +
            w * ((if t.eval x = none then 1 else 0) * (ν M).errorProb f x)) =
          abortErrProb μ f x + abortProb μ x * (ν M).errorProb f x := by
        rw [Finsupp.sum, Finset.sum_add_distrib, abortErrProb_eq_sum, abortProb_eq_sum]
        congr 1
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rfl
      rw [hsum]
      calc abortErrProb μ f x + abortProb μ x * (ν M).errorProb f x
          ≤ (1 - δ) * ε + δ * ε :=
            add_le_add (hμ.2 x) (mul_le_mul (hμ.1 x) (ih x)
              RandomizedDecisionTree.errorProb_nonneg hδ0.le)
        _ = ε := by ring
  have hν_cost : ∀ M : ℕ, ∀ x : ι → Bool,
      (ν M).expectedCost x ≤ (1 / (1 - δ)) * (q : ℝ) + δ ^ M * (Fintype.card ι : ℝ) := by
    intro M
    induction M with
    | zero =>
      intro x
      rw [RandomizedDecisionTree.expectedCost_map, simplexIid_zero]
      simp only [StdSimplex.weights_single, pow_zero, one_mul, repeatUntilSome]
      rw [Finsupp.sum_single_index (zero_mul _), one_mul]
      have h1 : (tFall.cost x : ℝ) ≤ Fintype.card ι :=
        Nat.cast_le.mpr ((tFall.cost_le_depth x).trans hdFall)
      have h2 : (0 : ℝ) ≤ (1 / (1 - δ)) * (q : ℝ) := by positivity
      linarith
    | succ M ih =>
      intro x
      classical
      rw [RandomizedDecisionTree.expectedCost_map, simplexIid_succ, sum_simplexMap, sum_simplexProd]
      have hstep : ∀ (t : DecisionTree ι (Option β))
          (ts : Fin M → DecisionTree ι (Option β)),
          ((repeatUntilSome (Fin.cons t ts) tFall).cost x : ℝ) =
            (t.cost x : ℝ) + (if t.eval x = none then (1 : ℝ) else 0) *
              ((repeatUntilSome ts tFall).cost x : ℝ) := by
        intro t ts
        rw [cost_repeatUntilSome_succ]
        simp only [Fin.cons_zero, Fin.tail_cons]
        cases t.eval x <;> simp
      simp_rw [hstep, mul_add]
      have hinner : ∀ t : DecisionTree ι (Option β),
          ((simplexIid μ M).weights.sum fun ts u =>
            u * (t.cost x : ℝ) + u * ((if t.eval x = none then 1 else 0) *
              ((repeatUntilSome ts tFall).cost x : ℝ))) =
            (t.cost x : ℝ) +
              (if t.eval x = none then 1 else 0) * (ν M).expectedCost x := fun t => by
        rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          show ∑ y ∈ (simplexIid μ M).weights.support, (simplexIid μ M).weights y = 1 from
            (simplexIid μ M).total, one_mul]
        congr 1
        have hmul : ∀ ts : Fin M → DecisionTree ι (Option β),
            (simplexIid μ M).weights ts * ((if t.eval x = none then (1 : ℝ) else 0) *
              ((repeatUntilSome ts tFall).cost x : ℝ)) =
            (if t.eval x = none then 1 else 0) * ((simplexIid μ M).weights ts *
              ((repeatUntilSome ts tFall).cost x : ℝ)) := fun ts => by ring
        simp_rw [hmul, ← Finset.mul_sum]
        congr 1
        exact (RandomizedDecisionTree.expectedCost_map (simplexIid μ M)
          (fun ts => repeatUntilSome ts tFall) x).symm
      simp_rw [hinner, mul_add]
      have hsum : (μ.weights.sum fun t w =>
          w * (t.cost x : ℝ) + w * ((if t.eval x = none then 1 else 0) * (ν M).expectedCost x)) =
          μ.expectedCost x + abortProb μ x * (ν M).expectedCost x := by
        rw [RandomizedDecisionTree.expectedCost_eq_sum μ x, abortProb_eq_sum]
        simp only [Finsupp.sum, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum]
      have hμc : μ.expectedCost x ≤ (q : ℝ) := by
        have := μ.expectedCost_le_depth (x := x)
        rwa [hμd] at this
      calc μ.expectedCost x + abortProb μ x * (ν M).expectedCost x
          ≤ (q : ℝ) + δ * ((1 / (1 - δ)) * (q : ℝ) + δ ^ M * (Fintype.card ι : ℝ)) :=
            add_le_add hμc (mul_le_mul (hμ.1 x) (ih x)
              RandomizedDecisionTree.expectedCost_nonneg hδ0.le)
        _ = (1 / (1 - δ)) * (q : ℝ) + δ ^ (M + 1) * (Fintype.card ι : ℝ) := by
            rw [pow_succ]; field_simp; ring
  have hbound : ∀ M : ℕ, avgRandQueryComplexity ε f ≤
      (1 / (1 - δ)) * (q : ℝ) + δ ^ M * (Fintype.card ι : ℝ) := fun M =>
    avgRandQueryComplexity_le (hν_err M) (hν_cost M)
  by_contra hlt
  push Not at hlt
  set gap : ℝ := avgRandQueryComplexity ε f - (1 / (1 - δ)) * (q : ℝ) with hgap_def
  have hgap : 0 < gap := sub_pos.mpr hlt
  have htend : Filter.Tendsto (fun M : ℕ => δ ^ M * (Fintype.card ι : ℝ))
      Filter.atTop (nhds (0 * (Fintype.card ι : ℝ))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).mul_const _
  rw [zero_mul] at htend
  obtain ⟨M, hM⟩ := (tendsto_order.mp htend).2 gap hgap |>.exists
  linarith [hbound M]

/-- **Result **: for every `f`, `0 ≤ ε`, and `0 < δ < 1`,
`δ · R_{δ,ε}(f) ≤ R̄_ε(f) ≤ (1 / (1 - δ)) · R_{δ,(1-δ)ε}(f)`. -/
theorem abort_average_equiv [Finite ι] {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 ≤ ε)
    (f : (ι → Bool) → β) :
    δ * (abortRandComplexity δ ε f : ℝ) ≤ avgRandQueryComplexity ε f ∧
      avgRandQueryComplexity ε f ≤
        (1 / (1 - δ)) * (abortRandComplexity δ ((1 - δ) * ε) f : ℝ) :=
  ⟨mul_abortRandComplexity_le_avgRandQueryComplexity hδ0 hε f,
    avgRandQueryComplexity_le_div_mul_abortRandComplexity hδ0 hδ1 hε f⟩

end AbortAverage

/-! ### Result : Yao's Minimax Principle for Aborting Algorithms -/

section YaoAbort

variable {ι β : Type*}

/-- Strict Markov inequality on `StdSimplex`: if `E_μ[g] ≤ c` with `g ≥ 0` and `α > 0`, then the
total weight of points with `g a > c / α` is strictly less than `α`. -/
theorem sum_weights_gt_lt_of_sum_mul_le {γ : Type*} (μ : StdSimplex ℝ γ)
    {g : γ → ℝ} (hg : ∀ a, 0 ≤ g a) {c α : ℝ} (hα : 0 < α)
    (hmean : (μ.weights.sum fun a w => w * g a) ≤ c) :
    (∑ a ∈ μ.weights.support with c / α < g a, μ.weights a) < α := by
  classical
  set S := μ.weights.support.filter fun a => c / α < g a
  by_cases hS : S.Nonempty
  · have hlt : (∑ a ∈ S, μ.weights a * (c / α)) < ∑ a ∈ S, μ.weights a * g a :=
      Finset.sum_lt_sum_of_nonempty hS fun a ha => by
        have hmem := Finset.mem_filter.mp ha
        have hw : 0 < μ.weights a :=
          (μ.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.mp hmem.1)
        exact mul_lt_mul_of_pos_left hmem.2 hw
    have hle : ∑ a ∈ S, μ.weights a * g a ≤ μ.weights.sum fun a w => w * g a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
        mul_nonneg (μ.weights_nonneg a) (hg a)
    rw [← Finset.sum_mul] at hlt
    have hprod : (∑ a ∈ S, μ.weights a) * (c / α) < c := lt_of_lt_of_le hlt (hle.trans hmean)
    have hc : 0 ≤ c :=
      (Finset.sum_nonneg fun a _ => mul_nonneg (μ.weights_nonneg a) (hg a)).trans hmean
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp only [zero_div, mul_zero, lt_self_iff_false] at hprod
    · have hdivpos : 0 < c / α := div_pos hcpos hα
      have : (∑ a ∈ S, μ.weights a) * (c / α) < α * (c / α) := by
        rwa [mul_div_cancel₀ _ hα.ne']
      exact lt_of_mul_lt_mul_right this hdivpos.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact hα

/-- First inequality of Result : for every distribution `ν` and `α, β_c > 0`
with `α + β_c ≤ 1`, `D^ν_{δ/α, ε/β_c}(f) ≤ R_{δ,ε}(f)`. -/
theorem abortDistComplexity_le_abortRandComplexity [Finite ι] {α βc δ ε : ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hsum : α + βc ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    abortDistComplexity (δ / α) (ε / βc) ν f ≤ abortRandComplexity δ ε f := by
  classical
  obtain ⟨μ, hμ, hμd⟩ := exists_abortComputes_depth_eq hδ hε f
  have hmean_abort : (μ.weights.sum fun t w => w * distAbortProb t ν) ≤ δ := by
    have heq : (μ.weights.sum fun t w => w * distAbortProb t ν) =
        ν.weights.sum fun x u => u * abortProb μ x := by
      simp_rw [distAbortProb_eq_sum, abortProb_eq_sum, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [heq]
    exact StdSimplex.sum_mul_le_of_forall_le fun x _ => hμ.1 x
  have hmean_err : (μ.weights.sum fun t w => w * distAbortErrProb t ν f) ≤ ε := by
    have heq : (μ.weights.sum fun t w => w * distAbortErrProb t ν f) =
        ν.weights.sum fun x u => u * abortErrProb μ f x := by
      simp_rw [distAbortErrProb_eq_sum, abortErrProb_eq_sum, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [heq]
    exact StdSimplex.sum_mul_le_of_forall_le fun x _ => hμ.2 x
  have hbad1 := sum_weights_gt_lt_of_sum_mul_le μ (fun t => distAbortProb_nonneg t ν) hα hmean_abort
  have hbad2 := sum_weights_gt_lt_of_sum_mul_le μ (fun t => distAbortErrProb_nonneg t ν f)
    hβc hmean_err
  have hex : ∃ t ∈ μ.weights.support, distAbortProb t ν ≤ δ / α ∧
      distAbortErrProb t ν f ≤ ε / βc := by
    by_contra hall
    push Not at hall
    have hcover : μ.weights.support ⊆
        (μ.weights.support.filter fun t => δ / α < distAbortProb t ν) ∪
          (μ.weights.support.filter fun t => ε / βc < distAbortErrProb t ν f) := by
      intro t ht
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : δ / α < distAbortProb t ν
      · exact Or.inl ⟨ht, h1⟩
      · push Not at h1
        exact Or.inr ⟨ht, hall t ht h1⟩
    have h1 : (1 : ℝ) ≤ ∑ t ∈
        (μ.weights.support.filter fun t => δ / α < distAbortProb t ν) ∪
          (μ.weights.support.filter fun t => ε / βc < distAbortErrProb t ν f), μ.weights t := by
      rw [← μ.total]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcover fun t _ _ => μ.weights_nonneg t
    have h2 : ∑ t ∈ (μ.weights.support.filter fun t => δ / α < distAbortProb t ν) ∪
          (μ.weights.support.filter fun t => ε / βc < distAbortErrProb t ν f), μ.weights t ≤
        (∑ t ∈ μ.weights.support.filter fun t => δ / α < distAbortProb t ν, μ.weights t) +
          (∑ t ∈ μ.weights.support.filter fun t => ε / βc < distAbortErrProb t ν f,
            μ.weights t) := by
      have hui := Finset.sum_union_inter
        (s₁ := μ.weights.support.filter fun t => δ / α < distAbortProb t ν)
        (s₂ := μ.weights.support.filter fun t => ε / βc < distAbortErrProb t ν f)
        (f := fun t => μ.weights t)
      have hinter : 0 ≤ ∑ t ∈ (μ.weights.support.filter fun t => δ / α < distAbortProb t ν) ∩
          (μ.weights.support.filter fun t => ε / βc < distAbortErrProb t ν f), μ.weights t :=
        Finset.sum_nonneg fun t _ => μ.weights_nonneg t
      linarith
    linarith
  obtain ⟨t, ht, ha, he⟩ := hex
  exact (abortDistComplexity_le_depth ha he).trans
    ((RandomizedDecisionTree.depth_le_depth ht).trans_eq hμd)

private theorem eval_ne_none_of_distAbortProb_le_zero
    {t : DecisionTree ι (Option β)} {ν : StdSimplex ℝ (ι → Bool)}
    (ha : distAbortProb t ν ≤ 0) {x : ι → Bool} (hx : 0 < ν.weights x) :
    t.eval x ≠ none := by
  intro heq
  rw [distAbortProb_eq_sum, Finsupp.sum] at ha
  have hxmem : x ∈ ν.weights.support := Finsupp.mem_support_iff.mpr hx.ne'
  have hsingle : ν.weights x * (if t.eval x = none then (1 : ℝ) else 0) ≤
      ∑ y ∈ ν.weights.support, ν.weights y * if t.eval y = none then (1 : ℝ) else 0 :=
    Finset.single_le_sum
      (f := fun y : ι → Bool => ν.weights y * if t.eval y = none then (1 : ℝ) else 0)
      (fun y _ => mul_nonneg (ν.weights_nonneg y) (by split_ifs <;> norm_num))
      hxmem
  have hle : ν.weights x * (if t.eval x = none then (1 : ℝ) else 0) ≤ 0 := hsingle.trans ha
  simp only [heq, ↓reduceIte, mul_one] at hle
  linarith

private theorem eval_eq_none_or_some_of_distAbortErrProb_le_zero
    {t : DecisionTree ι (Option β)} {ν : StdSimplex ℝ (ι → Bool)} {f : (ι → Bool) → β}
    (he : distAbortErrProb t ν f ≤ 0) {x : ι → Bool} (hx : 0 < ν.weights x) :
    t.eval x = none ∨ t.eval x = some (f x) := by
  classical
  by_contra hbad
  push Not at hbad
  rw [distAbortErrProb_eq_sum, Finsupp.sum] at he
  have hxmem : x ∈ ν.weights.support := Finsupp.mem_support_iff.mpr hx.ne'
  have hsingle : ν.weights x * (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then (1 : ℝ) else 0) ≤
      ∑ y ∈ ν.weights.support,
        ν.weights y * if t.eval y ≠ none ∧ t.eval y ≠ some (f y) then (1 : ℝ) else 0 :=
    Finset.single_le_sum
      (f := fun y : ι → Bool =>
        ν.weights y * if t.eval y ≠ none ∧ t.eval y ≠ some (f y) then (1 : ℝ) else 0)
      (fun y _ => mul_nonneg (ν.weights_nonneg y) (by split_ifs <;> norm_num))
      hxmem
  have hle : ν.weights x * (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then (1 : ℝ) else 0) ≤ 0 :=
    hsingle.trans he
  simp only [hbad.1, hbad.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one] at hle
  linarith

/-- Second inequality of Result : if every input distribution `ν` admits
`D^ν_{αδ, β_c ε}(f) ≤ c`, then `R_{δ,ε}(f) ≤ c`. -/
theorem abortRandComplexity_le_of_forall_abortDistComplexity_le [Finite ι] {α βc δ ε : ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hsum : α + βc ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {c : ℕ} (f : (ι → Bool) → β)
    (h : ∀ ν : StdSimplex ℝ (ι → Bool), abortDistComplexity (α * δ) (βc * ε) ν f ≤ c) :
    abortRandComplexity δ ε f ≤ c := by
  classical
  let := Fintype.ofFinite ι
  have htree : ∀ ν : StdSimplex ℝ (ι → Bool), ∃ t : DecisionTree ι (Option β),
      t.depth ≤ c ∧ distAbortProb t ν ≤ α * δ ∧ distAbortErrProb t ν f ≤ βc * ε := fun ν => by
    obtain ⟨t, ha, he, hd⟩ := exists_distAbort_depth_eq (mul_nonneg hα.le hδ)
      (mul_nonneg hβc.le hε) ν f
    exact ⟨t, hd.trans_le (h ν), ha, he⟩
  rcases eq_or_lt_of_le hδ with rfl | hδpos
  · rcases eq_or_lt_of_le hε with rfl | hεpos
    · obtain ⟨t, htc, ha, he⟩ := htree (uniformSimplex (ι → Bool))
      have hunif_pos : ∀ x : ι → Bool, 0 < (uniformSimplex (ι → Bool)).weights x := fun x => by
        rw [weights_uniformSimplex]
        exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have ha0 : ∀ x, t.eval x ≠ none := fun x =>
        eval_ne_none_of_distAbortProb_le_zero (by simpa using ha) (hunif_pos x)
      have he0 : ∀ x, t.eval x = some (f x) := fun x =>
        (eval_eq_none_or_some_of_distAbortErrProb_le_zero (by simpa using he)
          (hunif_pos x)).resolve_left (ha0 x)
      refine (abortRandComplexity_le_depth (μ := StdSimplex.single t)
        ⟨fun x => ?_, fun x => ?_⟩).trans (by simpa using htc)
      · rw [abortProb_eq_sum]; simp [ha0 x]
      · rw [abortErrProb_eq_sum]; simp [he0 x]
    · have hβc1 : βc < 1 := by linarith
      have h1βc : 0 < 1 - βc := by linarith
      have hna : ∀ ν : StdSimplex ℝ (ι → Bool), ∃ t : DecisionTree ι (Option β),
          t.depth ≤ c ∧ (∀ x, t.eval x ≠ none) ∧ distAbortErrProb t ν f ≤ ε := fun ν => by
        let ν' := mixSimplex βc (1 - βc) hβc.le h1βc.le (by ring) ν (uniformSimplex (ι → Bool))
        obtain ⟨t, htc, ha, he⟩ := htree ν'
        have hcardpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        have hν'_pos : ∀ x : ι → Bool, 0 < ν'.weights x := fun x => by
          rw [weights_mixSimplex, weights_uniformSimplex]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hβc.le (ν.weights_nonneg x))
            (mul_pos h1βc hcardpos)
        have ha0 : ∀ x, t.eval x ≠ none := fun x =>
          eval_ne_none_of_distAbortProb_le_zero (by simpa using ha) (hν'_pos x)
        have hle : βc * distAbortErrProb t ν f ≤ distAbortErrProb t ν' f := by
          rw [distAbortErrProb_eq_sum, distAbortErrProb_eq_sum,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [weights_mixSimplex, add_mul, mul_assoc]
          have : 0 ≤ (1 - βc) * (uniformSimplex (ι → Bool)).weights x *
              (if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then (1 : ℝ) else 0) :=
            mul_nonneg (mul_nonneg h1βc.le ((uniformSimplex _).weights_nonneg x))
              (by split_ifs <;> norm_num)
          linarith
        exact ⟨t, htc, ha0, le_of_mul_le_mul_left (hle.trans he) hβc⟩
      let A := {t : DecisionTree ι (Option β) // t.depth ≤ c ∧ ∀ x, t.eval x ≠ none}
      obtain ⟨t₀, ht₀c, ht₀a, -⟩ := hna (uniformSimplex (ι → Bool))
      have hAne : Nonempty A := ⟨⟨t₀, ht₀c, ht₀a⟩⟩
      let r : A → Set (ι → Bool) := fun a => {x | a.1.eval x ≠ some (f x)}
      have hRfin : Fintype (Set.range r) := Fintype.ofFinite _
      have hRne : Nonempty (Set.range r) := ⟨⟨r ⟨t₀, ht₀c, ht₀a⟩, _, rfl⟩⟩
      let rep : Set.range r → A := fun s => s.2.choose
      obtain ⟨p, hp⟩ := StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le
        (fun (s : Set.range r) (x : ι → Bool) => if x ∈ s.1 then (1 : ℝ) else 0) (c := ε)
        fun q => by
          obtain ⟨t, htc, hta, hte⟩ := hna q
          refine ⟨⟨r ⟨t, htc, hta⟩, ⟨t, htc, hta⟩, rfl⟩, ?_⟩
          rw [distAbortErrProb_eq_sum, Finsupp.sum_fintype _ _ fun _ => zero_mul _] at hte
          refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) hte
          simp [r, hta x]
      let μ : RandomizedDecisionTree ι (Option β) := p.map (fun s => (rep s).1)
      have hcomp : AbortComputes μ 0 ε f := by
        refine ⟨fun x => ?_, fun x => ?_⟩
        · rw [abortProb_eq_sum, sum_simplexMap]
          have : ∀ s : Set.range r, ((rep s).1.eval x = none) = False := fun s =>
            eq_false ((rep s).2.2 x)
          simp [this]
        · rw [abortErrProb_eq_sum, sum_simplexMap, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
          refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ => ?_) (hp x)
          have hmem : x ∈ s.1 ↔ (rep s).1.eval x ≠ some (f x) := by
            rw [← s.2.choose_spec]; rfl
          simp [hmem, (rep s).2.2 x]
      have hdep : μ.depth ≤ c := by
        refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_
        obtain ⟨s, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
        exact (rep s).2.1
      exact (abortRandComplexity_le_depth hcomp).trans hdep
  · rcases eq_or_lt_of_le hε with rfl | hεpos
    · have hα1 : α < 1 := by linarith
      have h1α : 0 < 1 - α := by linarith
      have hne : ∀ ν : StdSimplex ℝ (ι → Bool), ∃ t : DecisionTree ι (Option β),
          t.depth ≤ c ∧ (∀ x, t.eval x = none ∨ t.eval x = some (f x)) ∧
            distAbortProb t ν ≤ δ := fun ν => by
        let ν' := mixSimplex α (1 - α) hα.le h1α.le (by ring) ν (uniformSimplex (ι → Bool))
        obtain ⟨t, htc, ha, he⟩ := htree ν'
        have hcardpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        have hν'_pos : ∀ x : ι → Bool, 0 < ν'.weights x := fun x => by
          rw [weights_mixSimplex, weights_uniformSimplex]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hα.le (ν.weights_nonneg x))
            (mul_pos h1α hcardpos)
        have he0 : ∀ x, t.eval x = none ∨ t.eval x = some (f x) := fun x =>
          eval_eq_none_or_some_of_distAbortErrProb_le_zero (by simpa using he) (hν'_pos x)
        have hle : α * distAbortProb t ν ≤ distAbortProb t ν' := by
          rw [distAbortProb_eq_sum, distAbortProb_eq_sum,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [weights_mixSimplex, add_mul, mul_assoc]
          have : 0 ≤ (1 - α) * (uniformSimplex (ι → Bool)).weights x *
              (if t.eval x = none then (1 : ℝ) else 0) :=
            mul_nonneg (mul_nonneg h1α.le ((uniformSimplex _).weights_nonneg x))
              (by split_ifs <;> norm_num)
          linarith
        exact ⟨t, htc, he0, le_of_mul_le_mul_left (hle.trans ha) hα⟩
      let A := {t : DecisionTree ι (Option β) //
        t.depth ≤ c ∧ ∀ x, t.eval x = none ∨ t.eval x = some (f x)}
      obtain ⟨t₀, ht₀c, ht₀e, -⟩ := hne (uniformSimplex (ι → Bool))
      have hAne : Nonempty A := ⟨⟨t₀, ht₀c, ht₀e⟩⟩
      let r : A → Set (ι → Bool) := fun a => {x | a.1.eval x = none}
      have hRfin : Fintype (Set.range r) := Fintype.ofFinite _
      have hRne : Nonempty (Set.range r) := ⟨⟨r ⟨t₀, ht₀c, ht₀e⟩, _, rfl⟩⟩
      let rep : Set.range r → A := fun s => s.2.choose
      obtain ⟨p, hp⟩ := StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le
        (fun (s : Set.range r) (x : ι → Bool) => if x ∈ s.1 then (1 : ℝ) else 0) (c := δ)
        fun q => by
          obtain ⟨t, htc, hte, hta⟩ := hne q
          refine ⟨⟨r ⟨t, htc, hte⟩, ⟨t, htc, hte⟩, rfl⟩, ?_⟩
          rw [distAbortProb_eq_sum, Finsupp.sum_fintype _ _ fun _ => zero_mul _] at hta
          refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) hta
          simp [r]
      let μ : RandomizedDecisionTree ι (Option β) := p.map (fun s => (rep s).1)
      have hcomp : AbortComputes μ δ 0 f := by
        refine ⟨fun x => ?_, fun x => ?_⟩
        · rw [abortProb_eq_sum, sum_simplexMap, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
          refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ => ?_) (hp x)
          have hmem : x ∈ s.1 ↔ (rep s).1.eval x = none := by
            rw [← s.2.choose_spec]; rfl
          simp [hmem]
        · rw [abortErrProb_eq_sum, sum_simplexMap]
          have : ∀ s : Set.range r,
              ((rep s).1.eval x ≠ none ∧ (rep s).1.eval x ≠ some (f x)) = False := fun s =>
            eq_false fun ⟨h1, h2⟩ => ((rep s).2.2 x).elim h1 h2
          simp [this]
      have hdep : μ.depth ≤ c := by
        refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_
        obtain ⟨s, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
        exact (rep s).2.1
      exact (abortRandComplexity_le_depth hcomp).trans hdep
    · let A := {t : DecisionTree ι (Option β) // t.depth ≤ c}
      obtain ⟨t₀, ht₀c, -, -⟩ := htree (uniformSimplex (ι → Bool))
      have hAne : Nonempty A := ⟨⟨t₀, ht₀c⟩⟩
      let r : A → Set (ι → Bool) × Set (ι → Bool) := fun a =>
        ({x | a.1.eval x = none}, {x | a.1.eval x ≠ none ∧ a.1.eval x ≠ some (f x)})
      have hRfin : Fintype (Set.range r) := Fintype.ofFinite _
      have hRne : Nonempty (Set.range r) := ⟨⟨r ⟨t₀, ht₀c⟩, _, rfl⟩⟩
      let rep : Set.range r → A := fun s => s.2.choose
      let M : Set.range r → (ι → Bool) → ℝ := fun s x =>
        ε * (if x ∈ s.1.1 then 1 else 0) + δ * (if x ∈ s.1.2 then 1 else 0)
      obtain ⟨p, hp⟩ := StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le M (c := δ * ε)
        fun q => by
          obtain ⟨t, htc, ha, he⟩ := htree q
          refine ⟨⟨r ⟨t, htc⟩, ⟨t, htc⟩, rfl⟩, ?_⟩
          have hsumM : ∑ x, q.weights x * M ⟨r ⟨t, htc⟩, ⟨t, htc⟩, rfl⟩ x =
              ε * distAbortProb t q + δ * distAbortErrProb t q f := by
            rw [distAbortProb_eq_sum, distAbortErrProb_eq_sum,
              Finsupp.sum_fintype _ _ fun _ => zero_mul _,
              Finsupp.sum_fintype _ _ fun _ => zero_mul _, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [M, r, Set.mem_ofPred_eq]
            by_cases h1 : t.eval x = none <;> by_cases h2 : t.eval x = some (f x) <;>
              simp [h1, h2] <;> ring
          rw [hsumM]
          have h1 : ε * distAbortProb t q + δ * distAbortErrProb t q f ≤
              ε * (α * δ) + δ * (βc * ε) :=
            add_le_add (mul_le_mul_of_nonneg_left ha hεpos.le)
              (mul_le_mul_of_nonneg_left he hδpos.le)
          have h2 : ε * (α * δ) + δ * (βc * ε) = (α + βc) * (δ * ε) := by ring
          have h3 : (α + βc) * (δ * ε) ≤ 1 * (δ * ε) :=
            mul_le_mul_of_nonneg_right hsum (mul_nonneg hδpos.le hεpos.le)
          linarith
      let μ : RandomizedDecisionTree ι (Option β) := p.map (fun s => (rep s).1)
      have hloss : ∀ x, ε * abortProb μ x + δ * abortErrProb μ f x ≤ δ * ε := fun x => by
        have heq : ε * abortProb μ x + δ * abortErrProb μ f x = ∑ s, p.weights s * M s x := by
          rw [abortProb_eq_sum, abortErrProb_eq_sum, sum_simplexMap, sum_simplexMap,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have h1 : x ∈ s.1.1 ↔ (rep s).1.eval x = none := by
            have := congrArg Prod.fst s.2.choose_spec
            rw [← this]; rfl
          have h2 : x ∈ s.1.2 ↔ (rep s).1.eval x ≠ none ∧ (rep s).1.eval x ≠ some (f x) := by
            have := congrArg Prod.snd s.2.choose_spec
            rw [← this]; rfl
          simp only [M, h1, h2]
          ring
        rw [heq]
        exact hp x
      have hcomp : AbortComputes μ δ ε f := by
        refine ⟨fun x => ?_, fun x => ?_⟩
        · have h1 := hloss x
          have h2 : 0 ≤ δ * abortErrProb μ f x := mul_nonneg hδpos.le (abortErrProb_nonneg μ f x)
          have h3 : ε * abortProb μ x ≤ ε * δ := by linarith
          exact le_of_mul_le_mul_left h3 hεpos
        · have h1 := hloss x
          have h2 : 0 ≤ ε * abortProb μ x := mul_nonneg hεpos.le (abortProb_nonneg μ x)
          have h3 : δ * abortErrProb μ f x ≤ δ * ε := by linarith
          exact le_of_mul_le_mul_left h3 hδpos
      have hdep : μ.depth ≤ c := by
        refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_
        obtain ⟨s, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
        exact (rep s).2
      exact (abortRandComplexity_le_depth hcomp).trans hdep

/-- **Result **: Yao's minimax principle for algorithms that can abort:
`⨆ μ, D^μ_{δ/α, ε/β_c}(f) ≤ R_{δ,ε}(f) ≤ ⨆ μ, D^μ_{αδ, β_c ε}(f)`. -/
theorem yao_minimax_abort [Finite ι] {α βc δ ε : ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hsum : α + βc ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (f : (ι → Bool) → β) :
    (⨆ ν : StdSimplex ℝ (ι → Bool), abortDistComplexity (δ / α) (ε / βc) ν f) ≤
      abortRandComplexity δ ε f ∧
    abortRandComplexity δ ε f ≤
      (⨆ ν : StdSimplex ℝ (ι → Bool), abortDistComplexity (α * δ) (βc * ε) ν f) := by
  let := Fintype.ofFinite ι
  have hbdd : BddAbove (Set.range fun ν : StdSimplex ℝ (ι → Bool) =>
      abortDistComplexity (α * δ) (βc * ε) ν f) :=
    ⟨Fintype.card ι, by
      rintro _ ⟨ν, rfl⟩
      exact abortDistComplexity_le_card (mul_nonneg hα.le hδ) (mul_nonneg hβc.le hε) ν f⟩
  refine ⟨ciSup_le fun ν => abortDistComplexity_le_abortRandComplexity hα hβc hsum hδ hε ν f, ?_⟩
  exact abortRandComplexity_le_of_forall_abortDistComplexity_le hα hβc hsum hδ hε f fun ν =>
    le_ciSup hbdd ν

end YaoAbort

end CslibFrontier.Computability.QueryComplexity
