/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Restriction
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.DecisionTree.Fourier
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Growth Bounds for Decision Trees and Constant-Depth Unbounded Fan-In Circuits

This module defines the level-`k` Fourier growth `L_{1,k}(f) = ∑_{|S|=k} |f̂(S)|` and total
Fourier `ℓ₁`-norm `‖f̂‖₁ = ∑_S |f̂(S)|` on Boolean functions, proves restriction monotonicity of
the Fourier `ℓ₁`-norm, and establishes upper bounds on Fourier growth for decision trees and
unbounded fan-in constant-depth Boolean circuits (`AC⁰`):

## Main definitions

* `CslibFrontier.Circuits.Boolean.fourierGrowth`: level-`k` Fourier growth
  `∑_{|S|=k} |fourierCoeff f S|`.
* `CslibFrontier.Circuits.Boolean.fourierL1`: total Fourier `ℓ₁`-norm
  `∑_S |fourierCoeff f S|`.

## Main results

* `CslibFrontier.Circuits.Boolean.fourierL1_fill_le`: applying a partial assignment never
  increases the Fourier `ℓ₁`-norm (`‖f̂_{|ρ}‖₁ ≤ ‖f̂‖₁`).
* `CslibFrontier.Circuits.Boolean.fourierGrowth_decisionTree_le`: every decision tree `t` of depth
  at most `d` composed with any `[-1, 1]`-bounded output map satisfies `L_{1,k} ≤ C(d, k)` for all
  `k : ℕ`.
* `CslibFrontier.Circuits.Boolean.fourierGrowth_two_le_card`: Cauchy–Schwarz / Parseval universal
  bound `L_{1,2}(h) ≤ |ι|` for every `[-1, 1]`-bounded function `h : (ι → Bool) → ℝ`.
* `CslibFrontier.Circuits.Boolean.fourierGrowth_two_le_of_computes`: level-2 Fourier growth bound
  for unbounded fan-in Boolean circuits (`AC⁰`) via the Håstad switching lemma.
* `CslibFrontier.Circuits.Boolean.fourierGrowth_two_restrict_le_of_computes`: restriction-closed
  level-2 Fourier growth bound for unbounded fan-in Boolean circuits.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ## Fourier Growth and Restriction Monotonicity -/

/-- The level-`k` Fourier growth `L_{1,k}(f) = ∑_{|S|=k} |f̂(S)|`. -/
@[expose]
noncomputable def fourierGrowth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k), |fourierCoeff f S|

/-- The total Fourier `ℓ₁`-norm `‖f̂‖₁ = ∑_S |f̂(S)|`. -/
@[expose]
noncomputable def fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, |fourierCoeff f S|

/-- Level-`k` Fourier growth is nonnegative. -/
theorem fourierGrowth_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ fourierGrowth k f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Level-`k` Fourier growth is bounded above by the total Fourier `ℓ₁`-norm. -/
theorem fourierGrowth_le_fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → ℝ) : fourierGrowth k f ≤ fourierL1 f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

private lemma abs_chi_real {ι : Type*} (S : Finset ι) (z : ι → Bool) :
    |chi ℝ S z| = 1 := by
  rw [chi_eq_neg_one_pow_parityOn]
  simp

/-- Restricting coordinates by a partial assignment `ρ` never increases the Fourier `ℓ₁`-norm:
`‖f̂_{|ρ}‖₁ ≤ ‖f̂‖₁`. -/
theorem fourierL1_fill_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (ρ : PartialAssignment ι) :
    fourierL1 (fun x ↦ f (ρ.fill x)) ≤ fourierL1 f := by
  let free : Finset ι := Finset.univ.filter fun i ↦ (ρ i).isNone
  let fixed : ι → Bool := fun i ↦ (ρ i).getD false
  have hfn : (fun x ↦ f (ρ.fill x)) = fun x ↦ f (free.piecewise x fixed) := by
    funext x
    congr 1
    funext i
    simp only [PartialAssignment.fill, Finset.piecewise, Finset.mem_filter, Finset.mem_univ,
      true_and, free, fixed]
    cases ρ i <;> simp
  rw [fourierL1, fourierL1, hfn]
  calc ∑ T : Finset ι, |fourierCoeff (fun x ↦ f (free.piecewise x fixed)) T|
      = ∑ T : Finset ι,
          |∑ U with U ∩ free = T, fourierCoeff f U * chi ℝ (U \ free) fixed| := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [fourierCoeff_piecewise]
    _ ≤ ∑ T : Finset ι, ∑ U with U ∩ free = T, |fourierCoeff f U| := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun U _ ↦ ?_
        rw [abs_mul, abs_chi_real, mul_one]
    _ = ∑ U : Finset ι, |fourierCoeff f U| := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        simp

/-! ## Decision-Tree Fourier Growth (`L_{1,k}`) -/

private def fixBit {ι β : Type*} [DecidableEq ι] (i : ι) (b : Bool) :
    DecisionTree ι β → DecisionTree ι β
  | .leaf v => .leaf v
  | .node j t₀ t₁ =>
    if j = i then
      if b then fixBit i b t₁ else fixBit i b t₀
    else
      .node j (fixBit i b t₀) (fixBit i b t₁)

private lemma depth_fixBit_le {ι β : Type*} [DecidableEq ι] (i : ι) (b : Bool)
    (t : DecisionTree ι β) : (fixBit i b t).depth ≤ t.depth := by
  induction t with
  | leaf v => simp [fixBit]
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [fixBit, DecisionTree.depth_node]
    split_ifs
    · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
    · simp only [DecisionTree.depth_node]
      exact Nat.succ_le_succ (max_le_max ih₀ ih₁)

private lemma eval_fixBit {ι β : Type*} [DecidableEq ι] (i : ι) (b : Bool)
    (t : DecisionTree ι β) (x : ι → Bool) :
    (fixBit i b t).eval x = t.eval (Function.update x i b) := by
  induction t with
  | leaf v => simp [fixBit]
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [fixBit, DecisionTree.eval_node]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Function.update_self]
      cases b <;> simp [ih₀, ih₁]
    · simp only [hji, ↓reduceIte, DecisionTree.eval_node, Function.update_of_ne hji]
      cases x j <;> simp [ih₀, ih₁]

private lemma eval_fixBit_update {ι β : Type*} [DecidableEq ι] (i : ι) (b c : Bool)
    (t : DecisionTree ι β) (x : ι → Bool) :
    (fixBit i b t).eval (Function.update x i c) = (fixBit i b t).eval x := by
  rw [eval_fixBit, eval_fixBit, Function.update_idem]

private lemma fourierCoeff_eq_zero_of_indep_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {i : ι} (hind : ∀ x c, f (Function.update x i c) = f x)
    {S : Finset ι} (hi : i ∈ S) : fourierCoeff f S = 0 := by
  let flip : (ι → Bool) → (ι → Bool) := fun x ↦ Function.update x i (!x i)
  have hinv : Function.Involutive flip := fun x ↦ by
    funext j
    by_cases hji : j = i
    · subst hji; simp [flip]
    · simp [flip, hji]
  have hchi : ∀ x : ι → Bool, chi ℝ S (flip x) = -chi ℝ S x := by
    intro x
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
    have hrest : ∏ j ∈ S.erase i, signVal (flip x j) = ∏ j ∈ S.erase i, signVal (x j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flip, hne]
    have hi_sign : signVal (flip x i) = -signVal (x i) := by
      simp only [flip, Function.update_self]
      cases x i <;> simp [signVal]
    rw [hrest, hi_sign, neg_mul]
  have hsum : ∑ x : ι → Bool, f x * chi ℝ S x = -∑ x : ι → Bool, f x * chi ℝ S x := by
    conv_lhs => rw [← hinv.bijective.sum_comp (fun x ↦ f x * chi ℝ S x)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hind x (!x i), hchi x]
    ring
  rw [fourierCoeff, Finset.expect_eq_sum_div_card]
  have h0 : ∑ x : ι → Bool, f x * chi ℝ S x = 0 := by linarith
  rw [h0, zero_div]

/-- **Decision-tree `L_{1,k}` Fourier growth bound**: for every decision tree `t` of depth at most
`d`, every `g : β → ℝ` bounded by `|g b| ≤ 1`, and every level `k : ℕ`,
`fourierGrowth k (g ∘ t.eval) ≤ C(d, k)`. -/
theorem fourierGrowth_decisionTree_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) :
    ∀ (d : ℕ) (t : DecisionTree ι β), t.depth ≤ d → ∀ k : ℕ,
      fourierGrowth k (fun x ↦ g (t.eval x)) ≤ (d.choose k : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro t hd k
    cases t with
    | leaf v =>
      cases k with
      | zero =>
        unfold fourierGrowth
        have hf : Finset.univ.filter (fun S : Finset ι ↦ S.card = 0) = {∅} := by
          ext S; simp
        rw [hf, Finset.sum_singleton, fourierCoeff_empty]
        have hconst : (fun x : ι → Bool ↦ g ((DecisionTree.leaf v).eval x)) = fun _ ↦ g v := rfl
        rw [hconst, Finset.expect_const Finset.univ_nonempty]
        simpa using hg v
      | succ k =>
        unfold fourierGrowth
        rw [Finset.sum_eq_zero]
        · simp
        · intro S hS
          have hcard : S.card = k + 1 := (Finset.mem_filter.mp hS).2
          have h0 := DecisionTree.fourierCoeff_eq_zero_of_depth_lt g (.leaf v)
            (S := S) (by simp [hcard])
          rw [h0, abs_zero]
    | node i t₀ t₁ =>
      simp only [DecisionTree.depth_node] at hd
      omega
  | succ d ih =>
    intro t hd k
    cases t with
    | leaf v =>
      have h0 := ih (.leaf v) (by simp) k
      have hmono : (d.choose k : ℝ) ≤ ((d + 1).choose k : ℝ) := by
        exact_mod_cast Nat.choose_le_choose k (Nat.le_succ d)
      exact h0.trans hmono
    | node i t₀ t₁ =>
      simp only [DecisionTree.depth_node] at hd
      let t₀' := fixBit i false t₀
      let t₁' := fixBit i true t₁
      have hd₀ : t₀'.depth ≤ d := (depth_fixBit_le i false t₀).trans (by omega)
      have hd₁ : t₁'.depth ≤ d := (depth_fixBit_le i true t₁).trans (by omega)
      have heval_eq : (fun x : ι → Bool ↦ g ((DecisionTree.node i t₀ t₁).eval x)) =
          fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x) := by
        funext x
        simp only [DecisionTree.eval_node]
        cases hxi : x i
        · simp only [Bool.cond_false]
          congr 1
          rw [eval_fixBit]
          have hupd : Function.update x i false = x := by
            funext j; by_cases hji : j = i
            · subst hji; simp [hxi]
            · simp [hji]
          rw [hupd]
        · simp only [Bool.cond_true]
          congr 1
          rw [eval_fixBit]
          have hupd : Function.update x i true = x := by
            funext j; by_cases hji : j = i
            · subst hji; simp [hxi]
            · simp [hji]
          rw [hupd]
      have hind₀ : ∀ S : Finset ι, i ∈ S → fourierCoeff (fun x ↦ g (t₀'.eval x)) S = 0 :=
        fun S hiS ↦ fourierCoeff_eq_zero_of_indep_coord
          (fun x c ↦ congrArg g (eval_fixBit_update i false c t₀ x)) hiS
      have hind₁ : ∀ S : Finset ι, i ∈ S → fourierCoeff (fun x ↦ g (t₁'.eval x)) S = 0 :=
        fun S hiS ↦ fourierCoeff_eq_zero_of_indep_coord
          (fun x c ↦ congrArg g (eval_fixBit_update i true c t₁ x)) hiS
      have hnotmem_bound : ∀ S : Finset ι, i ∉ S →
          |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x)) S| ≤
            (|fourierCoeff (fun x ↦ g (t₀'.eval x)) S| +
              |fourierCoeff (fun x ↦ g (t₁'.eval x)) S|) / 2 := by
        intro S hiS
        rw [DecisionTree.fourierCoeff_eval_node]
        have hi_sym : i ∈ symmDiff ({i} : Finset ι) S := by
          rw [Finset.mem_symmDiff]
          left
          exact ⟨Finset.mem_singleton_self i, hiS⟩
        rw [hind₀ _ hi_sym, hind₁ _ hi_sym, sub_self, zero_div, add_zero, abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      have hmem_bound : ∀ S : Finset ι, i ∈ S →
          |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x)) S| ≤
            (|fourierCoeff (fun x ↦ g (t₀'.eval x)) (S.erase i)| +
              |fourierCoeff (fun x ↦ g (t₁'.eval x)) (S.erase i)|) / 2 := by
        intro S hiS
        rw [DecisionTree.fourierCoeff_eval_node, hind₀ _ hiS, hind₁ _ hiS, add_zero, zero_div,
          zero_add]
        have hsym : symmDiff ({i} : Finset ι) S = S.erase i := by
          ext j
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hji : j = i
          · subst hji; simp [hiS]
          · simp [hji]
        rw [hsym, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      rw [heval_eq]
      cases k with
      | zero =>
        unfold fourierGrowth
        have hf : Finset.univ.filter (fun S : Finset ι ↦ S.card = 0) = {∅} := by
          ext S; simp
        rw [hf, Finset.sum_singleton]
        have h0 := hnotmem_bound ∅ (Finset.notMem_empty i)
        have hle₀ := ih t₀' hd₀ 0
        have hle₁ := ih t₁' hd₁ 0
        unfold fourierGrowth at hle₀ hle₁
        rw [hf, Finset.sum_singleton] at hle₀ hle₁
        simp only [Nat.choose_zero_right, Nat.cast_one] at hle₀ hle₁ ⊢
        linarith
      | succ k =>
        unfold fourierGrowth
        let A := Finset.univ.filter (fun S : Finset ι ↦ S.card = k + 1)
        rw [← Finset.sum_filter_add_sum_filter_not A (fun S ↦ i ∈ S)]
        have hpart1 :
            ∑ S ∈ A.filter (fun S ↦ i ∈ S),
                |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x)) S| ≤
              (d.choose k : ℝ) := by
          calc ∑ S ∈ A.filter (fun S ↦ i ∈ S),
                |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x)) S|
              ≤ ∑ S ∈ A.filter (fun S ↦ i ∈ S),
                  (|fourierCoeff (fun x ↦ g (t₀'.eval x)) (S.erase i)| +
                    |fourierCoeff (fun x ↦ g (t₁'.eval x)) (S.erase i)|) / 2 :=
                Finset.sum_le_sum fun S hS ↦ hmem_bound S (Finset.mem_filter.mp hS).2
            _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.card = k),
                  (|fourierCoeff (fun x ↦ g (t₀'.eval x)) T| +
                    |fourierCoeff (fun x ↦ g (t₁'.eval x)) T|) / 2 := by
                refine Finset.sum_le_sum_of_injOn (fun S ↦ S.erase i) ?_ ?_
                  (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
                · intro S₁ hS₁ S₂ hS₂ hEq
                  dsimp only at hEq
                  have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
                  have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
                  rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq]
                · intro T hT
                  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
                  rw [Finset.mem_filter] at hS ⊢
                  have hcard : S.card = k + 1 := (Finset.mem_filter.mp hS.1).2
                  refine ⟨Finset.mem_univ _, ?_⟩
                  rw [Finset.card_erase_of_mem hS.2, hcard]
                  simp
            _ = (fourierGrowth k (fun x ↦ g (t₀'.eval x)) +
                  fourierGrowth k (fun x ↦ g (t₁'.eval x))) / 2 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]
                rfl
            _ ≤ ((d.choose k : ℝ) + (d.choose k : ℝ)) / 2 := by
                gcongr
                · exact ih t₀' hd₀ k
                · exact ih t₁' hd₁ k
            _ = (d.choose k : ℝ) := by ring
        have hpart2 :
            ∑ S ∈ A.filter (fun S ↦ ¬ i ∈ S),
                |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x)) S| ≤
              (d.choose (k + 1) : ℝ) := by
          calc ∑ S ∈ A.filter (fun S ↦ ¬ i ∈ S),
                |fourierCoeff (fun x ↦ g ((DecisionTree.node i t₀' t₁').eval x)) S|
              ≤ ∑ S ∈ A.filter (fun S ↦ ¬ i ∈ S),
                  (|fourierCoeff (fun x ↦ g (t₀'.eval x)) S| +
                    |fourierCoeff (fun x ↦ g (t₁'.eval x)) S|) / 2 :=
                Finset.sum_le_sum fun S hS ↦ hnotmem_bound S (Finset.mem_filter.mp hS).2
            _ ≤ ∑ S ∈ A,
                  (|fourierCoeff (fun x ↦ g (t₀'.eval x)) S| +
                    |fourierCoeff (fun x ↦ g (t₁'.eval x)) S|) / 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ by positivity
            _ = (fourierGrowth (k + 1) (fun x ↦ g (t₀'.eval x)) +
                  fourierGrowth (k + 1) (fun x ↦ g (t₁'.eval x))) / 2 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]
                rfl
            _ ≤ ((d.choose (k + 1) : ℝ) + (d.choose (k + 1) : ℝ)) / 2 := by
                gcongr
                · exact ih t₀' hd₀ (k + 1)
                · exact ih t₁' hd₁ (k + 1)
            _ = (d.choose (k + 1) : ℝ) := by ring
        have hpascal : ((d + 1).choose (k + 1) : ℝ) =
            (d.choose k : ℝ) + (d.choose (k + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ d k
        linarith

/-! ## Level-2 Fourier Growth Bound for Unbounded Fan-In Circuits -/

/-- Universal Cauchy–Schwarz and Parseval bound: any function `h` bounded by `|h x| ≤ 1` on
`ι → Bool` satisfies `L_{1,2}(h) ≤ |ι|`. -/
theorem fourierGrowth_two_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : (ι → Bool) → ℝ} (hh : ∀ x, |h x| ≤ 1) :
    fourierGrowth 2 h ≤ (Fintype.card ι : ℝ) := by
  let S₂ := Finset.univ.filter (fun S : Finset ι ↦ S.card = 2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₂ (fun _ ↦ (1 : ℝ)) (fun S ↦ |fourierCoeff h S|)
  have hcard : S₂.card = (Fintype.card ι).choose 2 := by
    have hpow : S₂ = (Finset.univ : Finset ι).powersetCard 2 := by
      ext S; simp [S₂, Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ]
  have hchoose_le : ((Fintype.card ι).choose 2 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have hnat : (Fintype.card ι).choose 2 ≤ Fintype.card ι * Fintype.card ι := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    exact_mod_cast (by simpa [sq] using hnat)
  have hparseval : ∑ S ∈ S₂, |fourierCoeff h S| ^ 2 ≤ 1 := by
    simp_rw [sq_abs]
    exact sum_fourierCoeff_sq_le_one_of_abs_le_one hh S₂
  have hsq : fourierGrowth 2 h ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have h1 : fourierGrowth 2 h ^ 2 ≤ (S₂.card : ℝ) * ∑ S ∈ S₂, |fourierCoeff h S| ^ 2 := by
      simpa [fourierGrowth, S₂] using hcs
    calc fourierGrowth 2 h ^ 2
        ≤ (S₂.card : ℝ) * ∑ S ∈ S₂, |fourierCoeff h S| ^ 2 := h1
      _ ≤ ((Fintype.card ι).choose 2 : ℝ) * 1 := by
          rw [hcard]; exact mul_le_mul_of_nonneg_left hparseval (by positivity)
      _ ≤ (Fintype.card ι : ℝ) ^ 2 := by rw [mul_one]; exact hchoose_le
  have hnn : 0 ≤ fourierGrowth 2 h := fourierGrowth_nonneg 2 h
  nlinarith

private lemma fourierCoeff_expect_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ 𝔼 z, h x z) S = 𝔼 z, fourierCoeff (fun x ↦ h x z) S := by
  unfold fourierCoeff
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]

private lemma abs_expect_le_expect_abs {α : Type*} (s : Finset α) (f : α → ℝ) :
    |𝔼 a ∈ s, f a| ≤ 𝔼 a ∈ s, |f a| := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
    abs_of_nonneg (a := (s.card : ℝ)) (Nat.cast_nonneg s.card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private lemma card_powersetCard_containing_two {M ℓ : ℕ} {S : Finset (Fin M)}
    (hS : S.card = 2) (hℓ2 : 2 ≤ ℓ) :
    (((Finset.univ : Finset (Fin M)).powersetCard ℓ).filter (fun J ↦ S ⊆ J)).card =
      (M - 2).choose (ℓ - 2) := by
  have hbij : ((Finset.univ : Finset (Fin M)).powersetCard ℓ).filter (fun J ↦ S ⊆ J) =
      ((Finset.univ \ S).powersetCard (ℓ - 2)).image (fun K ↦ K ∪ S) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hJcard, hSJ⟩
      refine ⟨J \ S, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hSJ⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hSJ, hJcard, hS]
    · rintro ⟨K, ⟨hKsub, hKcard⟩, rfl⟩
      have hdisj : Disjoint K S := by
        rw [Finset.disjoint_left]
        intro x hxK
        exact (Finset.mem_sdiff.mp (hKsub hxK)).2
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hKcard, hS]
      omega
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hS]
  · intro K₁ hK₁ K₂ hK₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hK₁ hK₂
    have hd₁ : Disjoint K₁ S := Finset.disjoint_left.mpr fun x hx ↦
      (Finset.mem_sdiff.mp (hK₁.1 hx)).2
    have hd₂ : Disjoint K₂ S := Finset.disjoint_left.mpr fun x hx ↦
      (Finset.mem_sdiff.mp (hK₂.1 hx)).2
    calc K₁ = (K₁ ∪ S) \ S := (Finset.union_sdiff_cancel_right hd₁).symm
      _ = (K₂ ∪ S) \ S := by rw [hEq]
      _ = K₂ := Finset.union_sdiff_cancel_right hd₂

private lemma choose_two_ratio_identity (M ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓM : ℓ ≤ M) :
    M * (M - 1) * (M - 2).choose (ℓ - 2) = ℓ * (ℓ - 1) * M.choose ℓ := by
  have h1 : M * (M - 1).choose (ℓ - 1) = ℓ * M.choose ℓ := by
    have := Nat.add_one_mul_choose_eq (M - 1) (ℓ - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
    simpa [mul_comm] using this
  have h2 : (M - 1) * (M - 2).choose (ℓ - 2) = (ℓ - 1) * (M - 1).choose (ℓ - 1) := by
    have := Nat.add_one_mul_choose_eq (M - 2) (ℓ - 2)
    rw [show M - 2 + 1 = M - 1 by omega, show ℓ - 2 + 1 = ℓ - 1 by omega] at this
    simpa [mul_comm] using this
  calc M * (M - 1) * (M - 2).choose (ℓ - 2)
      = M * ((M - 1) * (M - 2).choose (ℓ - 2)) := by ring
    _ = M * ((ℓ - 1) * (M - 1).choose (ℓ - 1)) := by rw [h2]
    _ = (ℓ - 1) * (M * (M - 1).choose (ℓ - 1)) := by ring
    _ = (ℓ - 1) * (ℓ * M.choose ℓ) := by rw [h1]
    _ = ℓ * (ℓ - 1) * M.choose ℓ := by ring

/-- **Level-2 Fourier growth bound for unbounded fan-in Boolean circuits (`AC⁰`)**: for any
unbounded fan-in Boolean circuit `C` on `M` inputs computing `f` and any `s ≥ 2`,
`L_{1,2}(1_f) ≤ 8 · ((16 s + 1)^{C.depth})² · (s² + M · C.size / 2^s)`. -/
theorem fourierGrowth_two_le_of_computes {M : ℕ} {f : BooleanFunction M}
    {C : Circuit Unbounded.signature M 1} (hC : C.Computes Unbounded.interpretation (single f))
    {s : ℕ} (hs : 2 ≤ s) :
    fourierGrowth 2 (fun x ↦ if f x then (1 : ℝ) else 0) ≤
      8 * ((16 * s + 1) ^ C.depth : ℝ) ^ 2 *
        ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s) := by
  let g : (Fin M → Bool) → ℝ := fun x ↦ if f x then 1 else 0
  have hg1 : ∀ x, |g x| ≤ 1 := fun x ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  set q : ℕ := (16 * s + 1) ^ C.depth
  have hq_cast : (q : ℝ) = ((16 * s + 1 : ℝ) ^ C.depth) := by
    simp only [q, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hq_pos : 0 < q := Nat.pow_pos (by omega)
  by_cases hM_small : M < s * q
  · have htriv : fourierGrowth 2 g ≤ (M : ℝ) := by
      simpa using fourierGrowth_two_le_card hg1
    have hM_le : (M : ℝ) ≤ (s : ℝ) * (q : ℝ) := by exact_mod_cast hM_small.le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hterm_nn : 0 ≤ (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s := by positivity
    have hsq_ge : (s : ℝ) * (q : ℝ) ≤ 8 * ((q : ℝ) ^ 2) * (s : ℝ) ^ 2 := by
      have h1 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
      have h2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      nlinarith
    rw [← hq_cast]
    calc fourierGrowth 2 g ≤ (M : ℝ) := htriv
      _ ≤ (s : ℝ) * (q : ℝ) := hM_le
      _ ≤ 8 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := hsq_ge
      _ ≤ 8 * (q : ℝ) ^ 2 * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s) := by
          nlinarith
  · push Not at hM_small
    set ℓ : ℕ := M / q
    have hsℓ : s ≤ ℓ := (Nat.le_div_iff_mul_le hq_pos).2 hM_small
    have hℓ2 : 2 ≤ ℓ := hs.trans hsℓ
    have hℓM : ℓ ≤ M := Nat.div_le_self M q
    set P := (Finset.univ : Finset (Fin M)).powersetCard ℓ
    set N := M.choose ℓ
    have hN_pos : 0 < N := Nat.choose_pos hℓM
    set bad := (PartialAssignment.withFree (Fin M) ℓ).filter fun ρ ↦ ¬ Shallow s ρ f
    have hbad : 2 ^ s * bad.card ≤ C.size * (PartialAssignment.withFree (Fin M) ℓ).card := by
      have h := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
        (p := C.program) hs hM_small C.depth le_rfl
      refine (Nat.mul_le_mul_left _ (Finset.card_le_card fun ρ hρ ↦ ?_)).trans
        (h.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))))
      obtain ⟨hρW, hdeep⟩ := Finset.mem_filter.1 hρ
      refine Finset.mem_filter.2 ⟨hρW, ?_⟩
      rw [show f = _ from funext fun x ↦ (congrFun (hC x) 0).symm] at hdeep
      by_contra hall
      push Not at hall
      exact hdeep (Unbounded.shallow_output hs hall)
    have hite : ∀ (J : Finset (Fin M)) (z : BitString M),
        fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) ≤
          (s : ℝ) ^ 2 + if Shallow s (PartialAssignment.outside J z) f then 0 else (M : ℝ) := by
      intro J z
      split_ifs with hsh
      · obtain ⟨t, ht, hd⟩ := hsh.exists_tree
        have hfun : (fun x ↦ g (J.piecewise x z)) = fun x ↦ (if t.eval x then (1 : ℝ) else 0) :=
          funext fun x ↦ by
            simp only [g]
            rw [← PartialAssignment.fill_outside, ← ht]
        rw [hfun, add_zero]
        have hdt := fourierGrowth_decisionTree_le (fun b : Bool ↦ if b then (1 : ℝ) else 0)
          (fun b ↦ by cases b <;> norm_num) t.depth t le_rfl 2
        have hchoose : (t.depth.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 := by
          have hnat : t.depth.choose 2 ≤ s * s := by
            rw [Nat.choose_two_right]
            have : t.depth ≤ s := hd.le
            exact (Nat.div_le_self _ 2).trans
              (Nat.mul_le_mul this ((Nat.sub_le _ 1).trans this))
          exact_mod_cast (by simpa [sq] using hnat)
        exact hdt.trans hchoose
      · have htriv : fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) ≤ (M : ℝ) := by
          simpa using fourierGrowth_two_le_card (h := fun x ↦ g (J.piecewise x z))
            (fun x ↦ hg1 _)
        linarith [sq_nonneg (s : ℝ)]
    have hlower :
        ((M - 2).choose (ℓ - 2) : ℝ) * fourierGrowth 2 g ≤
          ∑ J ∈ P, 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) := by
      have hperJ : ∀ J ∈ P,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) ↦ S.card = 2),
              (if S ⊆ J then |fourierCoeff g S| else 0) ≤
            𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) := by
        intro J _
        unfold fourierGrowth
        rw [Finset.expect_sum_comm]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        split_ifs with hSJ
        · have hce := fourierCoeff_expect_piecewise g J S
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hSJ h, fourierCoeff_expect_comm] at hce
          rw [← hce]
          exact abs_expect_le_expect_abs Finset.univ
            (fun z : BitString M ↦ fourierCoeff (fun x ↦ g (J.piecewise x z)) S)
        · exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
      calc ((M - 2).choose (ℓ - 2) : ℝ) * fourierGrowth 2 g
          = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) ↦ S.card = 2),
              ((P.filter (fun J ↦ S ⊆ J)).card : ℝ) * |fourierCoeff g S| := by
            unfold fourierGrowth
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [card_powersetCard_containing_two (Finset.mem_filter.mp hS).2 hℓ2]
        _ = ∑ J ∈ P, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) ↦ S.card = 2),
              (if S ⊆ J then |fourierCoeff g S| else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ J ∈ P, 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) :=
            Finset.sum_le_sum hperJ
    have hupper :
        ∑ J ∈ P, 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) ≤
          (N : ℝ) * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s) := by
      have hsum_ite :
          ∑ J ∈ P, 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) ≤
            (N : ℝ) * (s : ℝ) ^ 2 +
              (M : ℝ) * ((2 : ℝ) ^ ℓ * (bad.card : ℝ) / (2 : ℝ) ^ M) := by
        have hstep : ∀ J ∈ P,
            𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z)) ≤
              (s : ℝ) ^ 2 +
                (M : ℝ) * (((Finset.univ.filter fun z : BitString M ↦
                  ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ) / (2 : ℝ) ^ M) := by
          intro J _
          calc 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z))
              ≤ 𝔼 z : BitString M, ((s : ℝ) ^ 2 +
                  if Shallow s (PartialAssignment.outside J z) f then 0 else (M : ℝ)) :=
                Finset.expect_le_expect fun z _ ↦ hite J z
            _ = (s : ℝ) ^ 2 +
                  𝔼 z : BitString M,
                    (if Shallow s (PartialAssignment.outside J z) f then (0 : ℝ) else (M : ℝ)) := by
                rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
            _ = _ := by
                congr 1
                rw [Finset.expect_eq_sum_div_card, Finset.sum_ite, Finset.sum_const_zero, zero_add,
                  Finset.sum_const, nsmul_eq_mul]
                simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
                push_cast
                ring
        calc ∑ J ∈ P, 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z))
            ≤ ∑ J ∈ P, ((s : ℝ) ^ 2 +
                (M : ℝ) * (((Finset.univ.filter fun z : BitString M ↦
                  ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ) / (2 : ℝ) ^ M)) :=
              Finset.sum_le_sum hstep
          _ = (N : ℝ) * (s : ℝ) ^ 2 +
                (M : ℝ) * ((∑ J ∈ P, ((Finset.univ.filter fun z : BitString M ↦
                  ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ)) / (2 : ℝ) ^ M) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.sum_div]
              have hPcard : P.card = N := by simp [P, N]
              rw [hPcard, nsmul_eq_mul]
          _ = (N : ℝ) * (s : ℝ) ^ 2 +
                (M : ℝ) * ((2 : ℝ) ^ ℓ * (bad.card : ℝ) / (2 : ℝ) ^ M) := by
              congr 2
              congr 1
              exact_mod_cast PartialAssignment.sum_card_filter_outside
                (fun ρ ↦ ¬ Shallow s ρ f) ℓ
      have hbad_div : (2 : ℝ) ^ ℓ * (bad.card : ℝ) / (2 : ℝ) ^ M ≤
          (N : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s := by
        have hbadR : (2 : ℝ) ^ s * (bad.card : ℝ) ≤
            (C.size : ℝ) * ((N : ℝ) * (2 : ℝ) ^ (M - ℓ)) := by
          rw [PartialAssignment.card_withFree, Fintype.card_fin] at hbad
          exact_mod_cast hbad
        have h2M : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (M - ℓ) = (2 : ℝ) ^ M := by
          rw [← pow_add, Nat.add_sub_cancel' hℓM]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (2 : ℝ) ^ ℓ * (bad.card : ℝ) * (2 : ℝ) ^ s
            = (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ s * (bad.card : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ ℓ * ((C.size : ℝ) * ((N : ℝ) * (2 : ℝ) ^ (M - ℓ))) :=
              mul_le_mul_of_nonneg_left hbadR (by positivity)
          _ = (N : ℝ) * (C.size : ℝ) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (M - ℓ)) := by ring
          _ = (N : ℝ) * (C.size : ℝ) * (2 : ℝ) ^ M := by rw [h2M]
      calc ∑ J ∈ P, 𝔼 z : BitString M, fourierGrowth 2 (fun x ↦ g (J.piecewise x z))
          ≤ (N : ℝ) * (s : ℝ) ^ 2 + (M : ℝ) * ((2 : ℝ) ^ ℓ * (bad.card : ℝ) / (2 : ℝ) ^ M) :=
            hsum_ite
        _ ≤ (N : ℝ) * (s : ℝ) ^ 2 + (M : ℝ) * ((N : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s) := by
            gcongr
        _ = (N : ℝ) * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s) := by ring
    have hcomb := hlower.trans hupper
    have hratio_nat : M * (M - 1) ≤ 8 * q ^ 2 * (ℓ * (ℓ - 1)) := by
      have hM_lt : M < q * (ℓ + 1) := Nat.lt_mul_div_succ M hq_pos
      have hM_le2 : M ≤ 2 * q * ℓ := by
        have : ℓ + 1 ≤ 2 * ℓ := by omega
        calc M ≤ q * (ℓ + 1) := hM_lt.le
          _ ≤ q * (2 * ℓ) := Nat.mul_le_mul_left q this
          _ = 2 * q * ℓ := by ring
      have hℓ_sub : ℓ ≤ 2 * (ℓ - 1) := by omega
      calc M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (Nat.sub_le M 1)
        _ ≤ (2 * q * ℓ) * (2 * q * ℓ) := Nat.mul_le_mul hM_le2 hM_le2
        _ = 4 * q ^ 2 * (ℓ * ℓ) := by ring
        _ ≤ 4 * q ^ 2 * (ℓ * (2 * (ℓ - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left ℓ hℓ_sub)
        _ = 8 * q ^ 2 * (ℓ * (ℓ - 1)) := by ring
    have hchoose_id : ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) * ((M - 2).choose (ℓ - 2) : ℝ) =
        ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) * (N : ℝ) := by
      exact_mod_cast choose_two_ratio_identity M ℓ hℓ2 hℓM
    have hM1_pos : (0 : ℝ) < (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
      have : 0 < M * (M - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by
      have : 0 < ℓ * (ℓ - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hratioR : (M : ℝ) * ((M - 1 : ℕ) : ℝ) ≤
        8 * (q : ℝ) ^ 2 * ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hratio_nat
    have hkey : ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) * (N : ℝ) * fourierGrowth 2 g ≤
        ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) *
          ((N : ℝ) * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s)) := by
      rw [← hchoose_id, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcomb hM1_pos.le
    have hkey2 : ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (N : ℝ)) * fourierGrowth 2 g ≤
        ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (N : ℝ)) *
          (8 * (q : ℝ) ^ 2 * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s)) := by
      calc ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (N : ℝ)) * fourierGrowth 2 g
          ≤ ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) *
              ((N : ℝ) * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s)) := hkey
        _ ≤ (8 * (q : ℝ) ^ 2 * ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ))) *
              ((N : ℝ) * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_right hratioR (by positivity)
        _ = ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (N : ℝ)) *
              (8 * (q : ℝ) ^ 2 * ((s : ℝ) ^ 2 + (M : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ s)) := by ring
    rw [← hq_cast]
    exact le_of_mul_le_mul_left hkey2 (mul_pos hℓ1_pos hNR_pos)

/-- Restriction-closed level-2 Fourier growth bound for unbounded fan-in Boolean circuits:
composing `C` with `Unbounded.restrictCircuit ρ` increases depth by at most `1` and size by `2`. -/
theorem fourierGrowth_two_restrict_le_of_computes {M : ℕ} {f : BooleanFunction M}
    {C : Circuit Unbounded.signature M 1} (hC : C.Computes Unbounded.interpretation (single f))
    (ρ : PartialAssignment (Fin M)) {s : ℕ} (hs : 2 ≤ s) :
    fourierGrowth 2 (fun x ↦ if f (ρ.fill x) then (1 : ℝ) else 0) ≤
      8 * ((16 * s + 1) ^ (C.depth + 1) : ℝ) ^ 2 *
        ((s : ℝ) ^ 2 + (M : ℝ) * ((C.size + 2 : ℕ) : ℝ) / (2 : ℝ) ^ s) := by
  let C' : Circuit Unbounded.signature M 1 := C.comp (Unbounded.restrictCircuit ρ)
  have hC' : C'.Computes Unbounded.interpretation (single (fun x ↦ f (ρ.fill x))) := by
    intro x
    funext j
    fin_cases j
    simp only [C', Circuit.eval_comp, Unbounded.eval_restrictCircuit, single]
    have hx := congrFun (hC (ρ.fill x)) ⟨0, Nat.zero_lt_one⟩
    simp only [single] at hx
    exact hx
  have hbound := fourierGrowth_two_le_of_computes hC' hs
  have hsize : C'.size = C.size + 2 := by
    rw [Circuit.size_comp, Unbounded.size_restrictCircuit, add_comm]
  have hdepth : C'.depth ≤ C.depth + 1 :=
    (Circuit.depth_comp_le C (Unbounded.restrictCircuit ρ)).trans
      (Nat.add_le_add_left (Unbounded.depth_restrictCircuit_le ρ) _)
  have hpow_le : ((16 * s + 1) ^ C'.depth : ℝ) ≤ ((16 * s + 1) ^ (C.depth + 1) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 16 * s + 1) hdepth
  rw [hsize] at hbound
  refine hbound.trans ?_
  gcongr

end CslibFrontier.Circuits.Boolean
