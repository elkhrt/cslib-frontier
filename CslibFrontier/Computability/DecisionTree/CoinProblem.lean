/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Coin Problem Bounds for Decision Trees and Bounded-Width CNFs

This module develops product-Bernoulli coin-problem inequalities for Boolean decision trees and
bounded-width conjunctive normal form (CNF) formulas over finite cubes:

1. **Decision-tree likelihood-ratio bound** (`bernoulliProb_decisionTree_le`): For any decision
   tree `t` over a finite Boolean domain and `p ∈ [1/2, 1]`,
   `Pr_{Ber(p)}[t = true] ≤ (2 p)^{depth(t)} * Pr_{Ber(1/2)}[t = true]`.
2. **Bounded-width CNF coin-problem bound** (`bernoulliProb_cnf_le`): For any `q`-CNF `Φ` (set of
   clauses of width at most `q`) and `p ∈ [1/2, 7/10]`,
   `Pr_{Ber(p)}[Φ] ≤ (Pr_{Ber(1/2)}[Φ])^{8^{-q}}`.
3. **Decision-tree to `q`-CNF translation** (`decisionTree_to_cnf`): Every depth-`q` decision tree
   is equivalent to a `q`-CNF.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Cslib Finset

/-! ### Product Bernoulli Measure on Finite Boolean Cubes -/

/-- Product Bernoulli(`p`) weight of a Boolean assignment `x : ι → Bool`. -/
@[expose] def bernoulliWeight {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p else 1 - p

/-- Characterization of `bernoulliWeight`. -/
theorem bernoulliWeight_eq {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) :
    bernoulliWeight p x = ∏ i : ι, if x i then p else 1 - p := rfl

/-- Product Bernoulli(`p`) probability of a predicate `E` on `ι → Bool`. -/
@[expose] noncomputable def bernoulliProb {ι : Type*} [Fintype ι] (p : ℝ)
    (E : (ι → Bool) → Prop) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred E := Classical.decPred E
  ∑ x : ι → Bool, if E x then bernoulliWeight p x else 0

/-- Characterization of `bernoulliProb` for any decidable instance on `E`. -/
theorem bernoulliProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (E : (ι → Bool) → Prop) [DecidablePred E] :
    bernoulliProb p E = ∑ x : ι → Bool, if E x then bernoulliWeight p x else 0 := by
  unfold bernoulliProb
  refine Finset.sum_congr (by ext x; simp) fun x _ => ?_
  by_cases h : E x <;> simp [h]

theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ι → Bool) : 0 ≤ bernoulliWeight p x := by
  unfold bernoulliWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases x i <;> simp <;> linarith

theorem sum_bernoulliWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ x : ι → Bool, bernoulliWeight p x = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp

theorem bernoulliProb_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : (ι → Bool) → Prop) : 0 ≤ bernoulliProb p E := by
  classical
  unfold bernoulliProb
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact bernoulliWeight_nonneg hp0 hp1 x
  · exact le_rfl

theorem bernoulliProb_le_one {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : (ι → Bool) → Prop) : bernoulliProb p E ≤ 1 := by
  classical
  unfold bernoulliProb
  calc ∑ x : ι → Bool, (if E x then bernoulliWeight p x else 0)
      ≤ ∑ x : ι → Bool, bernoulliWeight p x := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact le_rfl
        · exact bernoulliWeight_nonneg hp0 hp1 x
    _ = 1 := sum_bernoulliWeight_eq_one p

theorem bernoulliProb_mono {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : (ι → Bool) → Prop} (h : ∀ x, E₁ x → E₂ x) :
    bernoulliProb p E₁ ≤ bernoulliProb p E₂ := by
  classical
  unfold bernoulliProb
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : E₁ x
  · simp [h1, h x h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact bernoulliWeight_nonneg hp0 hp1 x
    · exact le_rfl

theorem bernoulliProb_congr {ι : Type*} [Fintype ι] (p : ℝ) {E₁ E₂ : (ι → Bool) → Prop}
    (h : ∀ x, E₁ x ↔ E₂ x) : bernoulliProb p E₁ = bernoulliProb p E₂ := by
  classical
  unfold bernoulliProb
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [h x]

theorem bernoulliProb_true {ι : Type*} [Fintype ι] (p : ℝ) :
    bernoulliProb p (fun _ : ι → Bool => True) = 1 := by
  classical
  unfold bernoulliProb
  simpa using sum_bernoulliWeight_eq_one (ι := ι) p

theorem bernoulliProb_false {ι : Type*} [Fintype ι] (p : ℝ) :
    bernoulliProb p (fun _ : ι → Bool => False) = 0 := by
  classical
  unfold bernoulliProb
  simp

theorem bernoulliProb_half_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : (ι → Bool) → Prop) [DecidablePred E] :
    bernoulliProb (1 / 2) E =
      ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ (Fintype.card ι) := by
  have hw : ∀ x : ι → Bool, bernoulliWeight (1 / 2 : ℝ) x = (1 / 2 : ℝ) ^ Fintype.card ι := by
    intro x
    unfold bernoulliWeight
    have hbit : ∀ i : ι, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
      intro i; cases x i <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => hbit i, Finset.prod_const, Finset.card_univ]
  unfold bernoulliProb
  trans (∑ _x ∈ Finset.univ.filter E, (1 / 2 : ℝ) ^ Fintype.card ι)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp) fun x _ => ?_
    by_cases hEx : E x
    · simp only [hEx, ↓reduceIte]
      exact hw x
    · simp [hEx]
  · rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv]

/-- Union bound over a finite family of events. -/
theorem bernoulliProb_exists_le_sum {ι α : Type*} [Fintype ι] [Fintype α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : α → (ι → Bool) → Prop) :
    bernoulliProb p (fun x => ∃ a : α, E a x) ≤ ∑ a : α, bernoulliProb p (E a) := by
  classical
  unfold bernoulliProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hex : ∃ a : α, E a x
  · obtain ⟨a₀, ha₀⟩ := hex
    simp only [show ∃ a : α, E a x from ⟨a₀, ha₀⟩, ↓reduceIte]
    have hmem : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
    have hle := Finset.single_le_sum
      (f := fun a : α => if E a x then bernoulliWeight p x else 0)
      (fun a _ => by by_cases h : E a x <;> simp [h, bernoulliWeight_nonneg hp0 hp1 x]) hmem
    simpa [ha₀] using hle
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases h : E a x <;> simp [h, bernoulliWeight_nonneg hp0 hp1 x]

/-- Bijective reindexing of coordinates preserves `bernoulliProb`. -/
theorem bernoulliProb_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (p : ℝ)
    (E : (κ → Bool) → Prop) :
    bernoulliProb p E = bernoulliProb p (fun x : ι → Bool => E (x ∘ e.symm)) := by
  classical
  unfold bernoulliProb
  let equivFun : (ι → Bool) ≃ (κ → Bool) :=
    { toFun := fun x => x ∘ e.symm
      invFun := fun y => y ∘ e
      left_inv := fun x => by funext i; simp
      right_inv := fun y => by funext k; simp }
  rw [← Equiv.sum_comp equivFun]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : bernoulliWeight p (x ∘ e.symm) = bernoulliWeight p x := by
    unfold bernoulliWeight
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  simp only [equivFun, Equiv.coe_fn_mk, hw]

/-! ### Conditional Bernoulli Probability and Decision-Tree Likelihood Ratio -/

private def agreesPartial {ι : Type*} (ρ : ι → Option Bool) (x : ι → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

private def condWeight {ι : Type*} [Fintype ι] (p : ℝ)
    (ρ : ι → Option Bool) (x : ι → Bool) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => ρ i = none), if x i then p else 1 - p

private noncomputable def condProb {ι : Type*} [Fintype ι] (p : ℝ)
    (ρ : ι → Option Bool) (E : (ι → Bool) → Prop) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidablePred (agreesPartial ρ) := Classical.decPred (agreesPartial ρ)
  let _ : DecidablePred E := Classical.decPred E
  ∑ x ∈ Finset.univ.filter (agreesPartial ρ), if E x then condWeight p ρ x else 0

private theorem sum_condWeight_eq_one {ι : Type*} [Fintype ι] (p : ℝ) (ρ : ι → Option Bool) :
    condProb p ρ (fun _ => True) = 1 := by
  classical
  unfold condProb condWeight
  let F : Finset ι := Finset.univ.filter (fun i => ρ i = none)
  let S : Finset (ι → Bool) := Finset.univ.filter (agreesPartial ρ)
  let mkFun : ({ i : ι // i ∈ F } → Bool) → (ι → Bool) := fun y i =>
    if h : ρ i = none then y ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
    else (ρ i).get (Option.isSome_iff_ne_none.mpr h)
  let e : { x : ι → Bool // x ∈ S } ≃ ({ i : ι // i ∈ F } → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨mkFun y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i b h => by simp [mkFun, h]⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        by_cases h : ρ i = none
        · simp [mkFun, h]
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
          have hag : agreesPartial ρ x.1 := (Finset.mem_filter.mp x.2).2
          simp [mkFun, hb, (hag i b hb).symm]
      right_inv := fun y => by
        funext ⟨i, hi⟩
        have hnone : ρ i = none := (Finset.mem_filter.mp hi).2
        simp [mkFun, hnone] }
  simp only [↓reduceIte]
  have h0 :
      (∑ x ∈ Finset.univ.filter (agreesPartial ρ),
        ∏ i ∈ Finset.univ.filter (fun i => ρ i = none), if x i then p else 1 - p) =
      ∑ x ∈ S, ∏ i ∈ F, if x i then p else 1 - p :=
    Finset.sum_congr (by ext x; simp [S]) fun x _ =>
      Finset.prod_congr (by ext i; simp [F]) fun _ _ => rfl
  rw [h0, ← Finset.sum_coe_sort S, ← Equiv.sum_comp e.symm]
  have hprod : ∑ y : { i : ι // i ∈ F } → Bool,
      ∏ i ∈ F, (if (e.symm y).1 i then p else 1 - p) =
      ∑ y : { i : ι // i ∈ F } → Bool, ∏ i : { i : ι // i ∈ F }, (if y i then p else 1 - p) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_coe_sort F]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnone : ρ i.1 = none := (Finset.mem_filter.mp i.2).2
    simp [e, mkFun, hnone]
  rw [hprod]
  exact sum_bernoulliWeight_eq_one p

private theorem condProb_split {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (ρ : ι → Option Bool) {i : ι} (hnone : ρ i = none) (E : (ι → Bool) → Prop) :
    condProb p ρ E =
      (1 - p) * condProb p (Function.update ρ i (some false)) E +
      p * condProb p (Function.update ρ i (some true)) E := by
  classical
  unfold condProb
  have hpart : Finset.univ.filter (agreesPartial ρ) =
      (Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = false) ∪
      (Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = true) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    cases x i <;> simp
  have hdisj : Disjoint
      ((Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = false))
      ((Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = true)) := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have hf := (Finset.mem_filter.mp h0).2
    have ht := (Finset.mem_filter.mp h1).2
    rw [hf] at ht
    exact Bool.noConfusion ht
  have hset_eq : ∀ b : Bool,
      (Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = b) =
        Finset.univ.filter (agreesPartial (Function.update ρ i (some b))) := by
    intro b
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agreesPartial]
    constructor
    · rintro ⟨hag, hxb⟩ j c hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq] at hj
        rw [hxb, hj]
      · rw [Function.update_of_ne hji] at hj
        exact hag j c hj
    · intro hag
      refine ⟨fun j c hj => ?_, hag i b (by simp)⟩
      by_cases hji : j = i
      · subst hji; rw [hnone] at hj; cases hj
      · exact hag j c (by rwa [Function.update_of_ne hji])
  have hw_eq : ∀ (b : Bool) (x : ι → Bool), x i = b →
      condWeight p ρ x =
        (if b then p else 1 - p) * condWeight p (Function.update ρ i (some b)) x := by
    intro b x hxb
    unfold condWeight
    have hi_mem : i ∈ Finset.univ.filter (fun j => ρ j = none) := by simp [hnone]
    have herase : (Finset.univ.filter (fun j => ρ j = none)).erase i =
        Finset.univ.filter (fun j => Function.update ρ i (some b) j = none) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [← Finset.mul_prod_erase _ _ hi_mem, herase, hxb]
  have hsplit_sum :
      ∑ x ∈ Finset.univ.filter (agreesPartial ρ), (if E x then condWeight p ρ x else 0) =
      ∑ x ∈ (Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = false),
        (if E x then condWeight p ρ x else 0) +
      ∑ x ∈ (Finset.univ.filter (agreesPartial ρ)).filter (fun x => x i = true),
        (if E x then condWeight p ρ x else 0) := by
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  trans (∑ x ∈ Finset.univ.filter (agreesPartial ρ), (if E x then condWeight p ρ x else 0))
  · exact Finset.sum_congr (by ext x; simp) fun x _ => by by_cases hE : E x <;> simp [hE]
  rw [hsplit_sum]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext x; rw [hset_eq false]; simp) fun x hx => ?_
    have hxf : x i = false := (Finset.mem_filter.mp hx).2 i false (by simp)
    by_cases hE : E x
    · simp only [hE, ↓reduceIte]
      simpa using hw_eq false x hxf
    · simp [hE]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext x; rw [hset_eq true]; simp) fun x hx => ?_
    have hxt : x i = true := (Finset.mem_filter.mp hx).2 i true (by simp)
    by_cases hE : E x
    · simp only [hE, ↓reduceIte]
      simpa using hw_eq true x hxt
    · simp [hE]

private theorem condProb_congr_on {ι : Type*} [Fintype ι] (p : ℝ) (ρ : ι → Option Bool)
    {E₁ E₂ : (ι → Bool) → Prop} (h : ∀ x, agreesPartial ρ x → (E₁ x ↔ E₂ x)) :
    condProb p ρ E₁ = condProb p ρ E₂ := by
  classical
  unfold condProb
  refine Finset.sum_congr rfl fun x hx => ?_
  have hag : agreesPartial ρ x := (Finset.mem_filter.mp hx).2
  simp [h x hag]

private theorem condProb_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : ι → Option Bool) (E : (ι → Bool) → Prop) : 0 ≤ condProb p ρ E := by
  classical
  unfold condProb condWeight
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · refine Finset.prod_nonneg fun i _ => ?_
    cases x i <;> simp <;> linarith
  · exact le_rfl

private theorem condProb_decisionTree_le {ι : Type*} [Fintype ι]
    (t : DecisionTree ι Bool) (ρ : ι → Option Bool) {p : ℝ}
    (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) :
    condProb p ρ (fun x => t.eval x = true) ≤
      (2 * p) ^ t.depth * condProb (1 / 2) ρ (fun x => t.eval x = true) := by
  classical
  have hp0 : 0 ≤ p := by linarith
  have h2p_ge1 : (1 : ℝ) ≤ 2 * p := by linarith
  induction t generalizing ρ with
  | leaf b =>
    cases b with
    | false =>
      have h0 : ∀ q : ℝ, condProb q ρ
          (fun x => (DecisionTree.leaf false : DecisionTree ι Bool).eval x = true) = 0 := by
        intro q; unfold condProb; simp
      rw [h0 p, h0 (1 / 2), mul_zero]
    | true =>
      have h1 : ∀ q : ℝ, condProb q ρ
          (fun x => (DecisionTree.leaf true : DecisionTree ι Bool).eval x = true) = 1 := by
        intro q
        simpa using sum_condWeight_eq_one q ρ
      rw [h1 p, h1 (1 / 2), DecisionTree.depth_leaf, pow_zero, mul_one]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        have heq : ∀ q : ℝ,
            condProb q ρ (fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
              condProb q ρ (fun x => t₀.eval x = true) := by
          intro q
          refine condProb_congr_on q ρ fun x hx => ?_
          simp [hx i false hρ]
        rw [heq p, heq (1 / 2)]
        have hdepth : t₀.depth ≤ (DecisionTree.node i t₀ t₁).depth := by
          simp only [DecisionTree.depth_node]; omega
        calc condProb p ρ (fun x => t₀.eval x = true)
            ≤ (2 * p) ^ t₀.depth * condProb (1 / 2) ρ (fun x => t₀.eval x = true) := ih₀ ρ
          _ ≤ (2 * p) ^ (DecisionTree.node i t₀ t₁).depth *
                condProb (1 / 2) ρ (fun x => t₀.eval x = true) := by
              refine mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ h2p_ge1 hdepth)
                (condProb_nonneg (by norm_num) (by norm_num) ρ _)
      | true =>
        have heq : ∀ q : ℝ,
            condProb q ρ (fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
              condProb q ρ (fun x => t₁.eval x = true) := by
          intro q
          refine condProb_congr_on q ρ fun x hx => ?_
          simp [hx i true hρ]
        rw [heq p, heq (1 / 2)]
        have hdepth : t₁.depth ≤ (DecisionTree.node i t₀ t₁).depth := by
          simp only [DecisionTree.depth_node]; omega
        calc condProb p ρ (fun x => t₁.eval x = true)
            ≤ (2 * p) ^ t₁.depth * condProb (1 / 2) ρ (fun x => t₁.eval x = true) := ih₁ ρ
          _ ≤ (2 * p) ^ (DecisionTree.node i t₀ t₁).depth *
                condProb (1 / 2) ρ (fun x => t₁.eval x = true) := by
              refine mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ h2p_ge1 hdepth)
                (condProb_nonneg (by norm_num) (by norm_num) ρ _)
    | none =>
      rw [condProb_split p ρ hρ, condProb_split (1 / 2) ρ hρ]
      have heq₀ : ∀ q : ℝ,
          condProb q (Function.update ρ i (some false))
              (fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
            condProb q (Function.update ρ i (some false)) (fun x => t₀.eval x = true) := by
        intro q
        refine condProb_congr_on q _ fun x hx => ?_
        simp [hx i false (by simp)]
      have heq₁ : ∀ q : ℝ,
          condProb q (Function.update ρ i (some true))
              (fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
            condProb q (Function.update ρ i (some true)) (fun x => t₁.eval x = true) := by
        intro q
        refine condProb_congr_on q _ fun x hx => ?_
        simp [hx i true (by simp)]
      rw [heq₀ p, heq₁ p, heq₀ (1 / 2), heq₁ (1 / 2)]
      set d := max t₀.depth t₁.depth
      have h0 : condProb p (Function.update ρ i (some false)) (fun x => t₀.eval x = true) ≤
          (2 * p) ^ d *
            condProb (1 / 2) (Function.update ρ i (some false)) (fun x => t₀.eval x = true) :=
        (ih₀ _).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h2p_ge1 (le_max_left _ _))
          (condProb_nonneg (by norm_num) (by norm_num) _ _))
      have h1 : condProb p (Function.update ρ i (some true)) (fun x => t₁.eval x = true) ≤
          (2 * p) ^ d *
            condProb (1 / 2) (Function.update ρ i (some true)) (fun x => t₁.eval x = true) :=
        (ih₁ _).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h2p_ge1 (le_max_right _ _))
          (condProb_nonneg (by norm_num) (by norm_num) _ _))
      have h1p_le_p : 1 - p ≤ p := by linarith
      have hnn0 : 0 ≤ condProb p (Function.update ρ i (some false))
          (fun x => t₀.eval x = true) := condProb_nonneg hp0 hp_hi _ _
      simp only [DecisionTree.depth_node, pow_succ]
      calc (1 - p) * condProb p (Function.update ρ i (some false)) (fun x => t₀.eval x = true) +
            p * condProb p (Function.update ρ i (some true)) (fun x => t₁.eval x = true)
          ≤ p * condProb p (Function.update ρ i (some false)) (fun x => t₀.eval x = true) +
            p * condProb p (Function.update ρ i (some true)) (fun x => t₁.eval x = true) := by
              nlinarith
        _ ≤ p * ((2 * p) ^ d * condProb (1 / 2) (Function.update ρ i (some false))
              (fun x => t₀.eval x = true)) +
            p * ((2 * p) ^ d * condProb (1 / 2) (Function.update ρ i (some true))
              (fun x => t₁.eval x = true)) := by
              gcongr
        _ = (2 * p) ^ d * (2 * p) *
              ((1 - 1 / 2) * condProb (1 / 2) (Function.update ρ i (some false))
                (fun x => t₀.eval x = true) +
              (1 / 2) * condProb (1 / 2) (Function.update ρ i (some true))
                (fun x => t₁.eval x = true)) := by ring

/-- **Decision-tree likelihood-ratio bound.** For any decision tree `t` and `p ∈ [1/2, 1]`,
`Pr_{Ber(p)}[t = true] ≤ (2 * p) ^ t.depth * Pr_{Ber(1/2)}[t = true]`. -/
theorem bernoulliProb_decisionTree_le {ι : Type*} [Fintype ι]
    (t : DecisionTree ι Bool) {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) :
    bernoulliProb p (fun x => t.eval x = true) ≤
      (2 * p) ^ t.depth * bernoulliProb (1 / 2) (fun x => t.eval x = true) := by
  have heq : ∀ q : ℝ, condProb q (fun _ : ι => none) (fun x => t.eval x = true) =
      bernoulliProb q (fun x => t.eval x = true) := by
    intro q
    classical
    unfold condProb condWeight bernoulliProb bernoulliWeight
    dsimp only
    have hnone : Finset.univ.filter (fun _ : ι => (none : Option Bool) = none) = Finset.univ := by
      simp
    refine Finset.sum_congr (by ext x; simp [agreesPartial]) fun x _ => ?_
    rw [hnone]
  rw [← heq p, ← heq (1 / 2)]
  exact condProb_decisionTree_le t (fun _ => none) hp_lo hp_hi

/-! ### Bounded-Width CNFs and Coin-Problem Inequality -/

/-- A non-tautological clause represented by its unique falsifying partial assignment
`c : ι → Option Bool`. An assignment `x` satisfies `c` iff it disagrees with `c` on some
coordinate in its support. -/
abbrev ClauseSpec (ι : Type*) : Type _ := ι → Option Bool

/-- The coordinates appearing in a clause `c`. -/
@[expose] def clauseSupp {ι : Type*} [Fintype ι] (c : ClauseSpec ι) : Finset ι :=
  Finset.univ.filter (fun i => (c i).isSome)

/-- `x` satisfies clause `c` iff `x` disagrees with the forbidden partial assignment `c`. -/
@[expose] def ClauseSatisfied {ι : Type*} (c : ClauseSpec ι) (x : ι → Bool) : Prop :=
  ∃ i b, c i = some b ∧ x i ≠ b

/-- `x` satisfies a CNF `Φ` iff it satisfies every clause in `Φ`. -/
@[expose] def CNFSatisfied {ι : Type*} (Φ : Finset (ClauseSpec ι)) (x : ι → Bool) : Prop :=
  ∀ c ∈ Φ, ClauseSatisfied c x

private theorem prod_rpow_eq {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

private theorem single_clause_holder_factor_le_one {w q : ℕ} (hw1 : 1 ≤ w) (hwq : w ≤ q)
    {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 2 / 5) :
    (((1 + x) ^ ((1 - (8 : ℝ) ^ (-(q : ℤ)))⁻¹) +
      (1 - x) ^ ((1 - (8 : ℝ) ^ (-(q : ℤ)))⁻¹)) / 2) ^ w -
      (2 : ℝ) ^ (-(w : ℤ)) * (1 - x) ^ ((w : ℝ) * (1 - (8 : ℝ) ^ (-(q : ℤ)))⁻¹) ≤ 1 := by
  have hq1 : 1 ≤ q := le_trans hw1 hwq
  set γ : ℝ := (8 : ℝ) ^ (-(q : ℤ))
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_eighth : γ ≤ 1 / 8 := by
    have h1 : (8 : ℝ) ^ (-(q : ℤ)) ≤ (8 : ℝ) ^ (-(1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa [γ] using h1
  have h1mγ_pos : 0 < 1 - γ := by linarith
  set θ : ℝ := (1 - γ)⁻¹
  set α : ℝ := θ - 1
  have hθ_ge1 : 1 ≤ θ := by
    rw [one_le_inv₀ h1mγ_pos]; linarith
  have hθ_le : θ ≤ 8 / 7 := by
    rw [inv_le_comm₀ h1mγ_pos (by norm_num : (0 : ℝ) < 8 / 7)]
    linarith
  have hα_nonneg : 0 ≤ α := by linarith
  have hα_le_one : α ≤ 1 := by linarith
  have hα_eq : α = γ / (1 - γ) := by
    simp only [α, θ]
    field_simp [h1mγ_pos.ne']
    ring
  have hα_le : α ≤ (8 / 7 : ℝ) * γ := by
    rw [hα_eq, div_le_iff₀ h1mγ_pos]
    nlinarith
  have hbernoulli : ∀ y : ℝ, 0 ≤ y → y ^ α ≤ 1 + α * (y - 1) := by
    intro y hy
    have h := Real.geom_mean_le_arith_mean2_weighted hα_nonneg (sub_nonneg.mpr hα_le_one)
      hy (by norm_num : (0 : ℝ) ≤ 1) (add_sub_cancel α 1)
    rw [Real.one_rpow, mul_one] at h
    linarith
  have h1px_pow : (1 + x) ^ θ ≤ (1 + x) * (1 + α * x) := by
    have hθ_split : θ = 1 + α := by ring
    rw [hθ_split, Real.rpow_add (by linarith), Real.rpow_one]
    have hb := hbernoulli (1 + x) (by linarith)
    nlinarith
  have h1mx_pow : (1 - x) ^ θ ≤ (1 - x) * (1 - α * x) := by
    have hθ_split : θ = 1 + α := by ring
    rw [hθ_split, Real.rpow_add (by linarith), Real.rpow_one]
    have hb := hbernoulli (1 - x) (by linarith)
    nlinarith
  have havg : ((1 + x) ^ θ + (1 - x) ^ θ) / 2 ≤ 1 + α * x ^ 2 := by nlinarith
  have hq_le_2q : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have h4q_eq : (2 : ℝ) ^ q * γ = (4 : ℝ) ^ (-(q : ℤ)) := by
    simp only [γ, zpow_neg, zpow_natCast]
    have h8 : (8 : ℝ) ^ q = (2 : ℝ) ^ q * (4 : ℝ) ^ q := by rw [← mul_pow]; norm_num
    rw [h8, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ q ≠ 0), one_mul]
  have hwαx : (w : ℝ) * α * x ^ 2 ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(q : ℤ)) := by
    have hw_r : (w : ℝ) ≤ (q : ℝ) := by exact_mod_cast hwq
    have hx2 : x ^ 2 ≤ 4 / 25 := by nlinarith
    calc (w : ℝ) * α * x ^ 2
        ≤ (q : ℝ) * ((8 / 7 : ℝ) * γ) * (4 / 25 : ℝ) := by gcongr
      _ = (32 / 175 : ℝ) * ((q : ℝ) * γ) := by ring
      _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ q * γ) := by
            have h1 : (q : ℝ) * γ ≤ (2 : ℝ) ^ q * γ :=
              mul_le_mul_of_nonneg_right hq_le_2q hγ_pos.le
            nlinarith
      _ = (1 / 4 : ℝ) * (4 : ℝ) ^ (-(q : ℤ)) := by rw [h4q_eq]
  have h4q_le1 : (4 : ℝ) ^ (-(q : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hlhs : (((1 + x) ^ θ + (1 - x) ^ θ) / 2) ^ w ≤ 1 + (4 : ℝ) ^ (-(q : ℤ)) := by
    have havg_nn : 0 ≤ ((1 + x) ^ θ + (1 - x) ^ θ) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
        (by norm_num)
    have h1 : (((1 + x) ^ θ + (1 - x) ^ θ) / 2) ^ w ≤ (1 + α * x ^ 2) ^ w :=
      pow_le_pow_left₀ havg_nn havg w
    have h2 : (1 + α * x ^ 2) ^ w ≤ Real.exp ((w : ℝ) * α * x ^ 2) := by
      calc (1 + α * x ^ 2) ^ w ≤ (Real.exp (α * x ^ 2)) ^ w :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α * x ^ 2)]) w
        _ = Real.exp ((w : ℝ) * (α * x ^ 2)) := (Real.exp_nat_mul _ w).symm
        _ = Real.exp ((w : ℝ) * α * x ^ 2) := by ring_nf
    have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp u ≤ 1 + 2 * u := by
      intro u hu0 hu1
      have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hpos : 0 < 1 - u := by linarith
      have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos u) hpos, ← Real.exp_neg]
        exact hneg
      refine hinv.trans ?_
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    have hu_le : (w : ℝ) * α * x ^ 2 ≤ 1 / 2 := by linarith
    have h3 : Real.exp ((w : ℝ) * α * x ^ 2) ≤ 1 + 2 * ((w : ℝ) * α * x ^ 2) :=
      hexp_lin _ (by positivity) hu_le
    have h4q_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (-(q : ℤ)) := by positivity
    linarith
  have h1mx_θ : (1 / 2 : ℝ) ≤ (1 - x) ^ θ := by
    have h35 : (3 / 5 : ℝ) ≤ 1 - x := by linarith
    have h1 : (3 / 5 : ℝ) ^ (8 / 7 : ℝ) ≤ (1 - x) ^ (8 / 7 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h35 (by norm_num)
    have h2 : (1 - x) ^ (8 / 7 : ℝ) ≤ (1 - x) ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hθ_le
    have h3 : (1 / 2 : ℝ) ≤ (3 / 5 : ℝ) ^ (8 / 7 : ℝ) := by
      have hpow7 : ((1 / 2 : ℝ) ^ (7 : ℝ)) ≤ ((3 / 5 : ℝ) ^ (8 / 7 : ℝ)) ^ (7 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have hinv := Real.rpow_le_rpow (by positivity) hpow7 (by norm_num : (0 : ℝ) ≤ (1 / 7 : ℝ))
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at hinv
      simpa using hinv
    linarith
  have hrhs : (4 : ℝ) ^ (-(q : ℤ)) ≤ (2 : ℝ) ^ (-(w : ℤ)) * (1 - x) ^ ((w : ℝ) * θ) := by
    have h4w : (4 : ℝ) ^ (-(q : ℤ)) ≤ (4 : ℝ) ^ (-(w : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine h4w.trans ?_
    have hwθ : (1 - x) ^ ((w : ℝ) * θ) = ((1 - x) ^ θ) ^ w := by
      rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
    rw [hwθ]
    have hpow : (1 / 2 : ℝ) ^ w ≤ ((1 - x) ^ θ) ^ w :=
      pow_le_pow_left₀ (by norm_num) h1mx_θ w
    calc (4 : ℝ) ^ (-(w : ℤ))
        = (2 : ℝ) ^ (-(w : ℤ)) * (1 / 2 : ℝ) ^ w := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div, inv_pow, ← mul_inv,
            ← mul_pow]
          norm_num
      _ ≤ (2 : ℝ) ^ (-(w : ℤ)) * ((1 - x) ^ θ) ^ w :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

/-- Single-clause Hölder factor bound for an arbitrary clause of width `1 ≤ w ≤ q`. -/
private theorem single_clause_holder_sum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (c : ClauseSpec ι) (hc1 : 1 ≤ (clauseSupp c).card) (hcq : (clauseSupp c).card ≤ q)
    {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 7 / 10) :
    let γ : ℝ := (8 : ℝ) ^ (-(q : ℤ))
    let θ : ℝ := (1 - γ)⁻¹
    let S : Finset ({ i : ι // i ∈ clauseSupp c } → Bool) :=
      Finset.univ.filter (fun α => ∃ i : { i : ι // i ∈ clauseSupp c }, c i.1 ≠ some (α i))
    ∑ α ∈ S,
        bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) ≤ 1 := by
  intro γ θ S
  set w : ℕ := (clauseSupp c).card
  set x : ℝ := 2 * p - 1
  have hx0 : 0 ≤ x := by linarith
  have hx_hi : x ≤ 2 / 5 := by linarith
  have h1mx : 1 - x = 2 * (1 - p) := by ring
  have h1px : 1 + x = 2 * p := by ring
  have hq1 : 1 ≤ q := le_trans hc1 hcq
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 8 := by
    have h1 : (8 : ℝ) ^ (-(q : ℤ)) ≤ (8 : ℝ) ^ (-(1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa [γ] using h1
  have hθ_pos : 0 < θ := inv_pos.mpr (by linarith)
  have hterm_eq : ∀ α : { i : ι // i ∈ clauseSupp c } → Bool,
      bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) =
        ∏ i : { i : ι // i ∈ clauseSupp c },
          ((if α i then 1 + x else 1 - x) ^ θ / 2) := by
    intro α
    unfold bernoulliWeight
    rw [prod_rpow_eq _ _ _ (fun i _ => by cases α i <;> simp <;> linarith),
      prod_rpow_eq _ _ _ (fun i _ => by cases α i <;> norm_num),
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases α i with
    | true =>
      simp only [↓reduceIte]
      have hhalf : (1 / 2 : ℝ) ^ (θ - 1) = (2 : ℝ) ^ (1 - θ) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      rw [h1px, Real.mul_rpow (by norm_num) (by linarith), hhalf, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num)]
      have h2eq : (2 : ℝ) ^ θ * p ^ θ / 2 = p ^ θ * (2 : ℝ) ^ (-(1 - θ)) := by
        rw [div_eq_mul_inv, mul_comm ((2 : ℝ) ^ θ), mul_assoc]
        congr 1
        rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      exact h2eq.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : (1 - 1 / 2 : ℝ) ^ (θ - 1) = (2 : ℝ) ^ (1 - θ) := by
        have : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
        rw [this, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      rw [h1mx, Real.mul_rpow (by norm_num) (by linarith), hhalf, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num)]
      have h2eq : (2 : ℝ) ^ θ * (1 - p) ^ θ / 2 = (1 - p) ^ θ * (2 : ℝ) ^ (-(1 - θ)) := by
        rw [div_eq_mul_inv, mul_comm ((2 : ℝ) ^ θ), mul_assoc]
        congr 1
        rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      exact h2eq.symm
  let αstar : { i : ι // i ∈ clauseSupp c } → Bool := fun i =>
    (c i.1).get ((Finset.mem_filter.mp i.2).2)
  have hαstar_eq : ∀ i : { i : ι // i ∈ clauseSupp c }, c i.1 = some (αstar i) := by
    intro i
    exact (Option.some_get ((Finset.mem_filter.mp i.2).2)).symm
  have hS_eq : S = Finset.univ.erase αstar := by
    ext α
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true]
    constructor
    · rintro ⟨i, hi⟩ hEq
      apply hi
      rw [hEq, ← hαstar_eq i]
    · intro hne
      have hex : ∃ i, α i ≠ αstar i := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, fun h => hi ?_⟩
      rw [hαstar_eq i] at h
      exact (Option.some.inj h).symm
  have htotal : ∑ α : { i : ι // i ∈ clauseSupp c } → Bool,
      bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) =
      (((1 + x) ^ θ + (1 - x) ^ θ) / 2) ^ w := by
    simp_rw [hterm_eq]
    rw [← Fintype.prod_sum
      (fun (_ : { i : ι // i ∈ clauseSupp c }) (b : Bool) => (if b then 1 + x else 1 - x) ^ θ / 2)]
    have hbit : ∀ _i : { i : ι // i ∈ clauseSupp c },
        ∑ b : Bool, (if b then 1 + x else 1 - x) ^ θ / 2 =
          ((1 + x) ^ θ + (1 - x) ^ θ) / 2 := by
      intro _
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [Finset.prod_congr rfl fun i _ => hbit i, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  have hstar_ge : (2 : ℝ) ^ (-(w : ℤ)) * (1 - x) ^ ((w : ℝ) * θ) ≤
      bernoulliWeight p αstar ^ θ / bernoulliWeight (1 / 2) αstar ^ (θ - 1) := by
    rw [hterm_eq αstar]
    have hprod : ∏ _i : { i : ι // i ∈ clauseSupp c }, ((1 - x) ^ θ / 2) ≤
        ∏ i : { i : ι // i ∈ clauseSupp c }, ((if αstar i then 1 + x else 1 - x) ^ θ / 2) := by
      have hgen : ∀ (s : Finset { i : ι // i ∈ clauseSupp c }),
          ∏ _i ∈ s, ((1 - x) ^ θ / 2) ≤
            ∏ i ∈ s, ((if αstar i then 1 + x else 1 - x) ^ θ / 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_nn : 0 ≤ (1 - x) ^ θ / 2 :=
            div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
          have ha_le : (1 - x) ^ θ / 2 ≤ (if αstar a then 1 + x else 1 - x) ^ θ / 2 := by
            cases αstar a
            · simp
            · simp only [↓reduceIte]
              have hpow : (1 - x) ^ θ ≤ (1 + x) ^ θ :=
                Real.rpow_le_rpow (by linarith) (by linarith) hθ_pos.le
              linarith
          have hs_nn : 0 ≤ ∏ _i ∈ s, ((1 - x) ^ θ / 2) :=
            Finset.prod_nonneg fun _ _ => ha_nn
          exact mul_le_mul ha_le ih hs_nn (ha_nn.trans ha_le)
      exact hgen Finset.univ
    refine le_trans ?_ hprod
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    change (2 : ℝ) ^ (-(w : ℤ)) * (1 - x) ^ ((w : ℝ) * θ) ≤ ((1 - x) ^ θ / 2) ^ w
    rw [div_pow, div_eq_mul_inv, mul_comm, zpow_neg, zpow_natCast,
      mul_comm (w : ℝ) θ, Real.rpow_mul (by linarith), Real.rpow_natCast]
  rw [hS_eq]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun α => bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1))
    (Finset.mem_univ αstar)
  have hsub_le : ∑ α ∈ Finset.univ.erase αstar,
      bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) ≤
      (((1 + x) ^ θ + (1 - x) ^ θ) / 2) ^ w - (2 : ℝ) ^ (-(w : ℤ)) * (1 - x) ^ ((w : ℝ) * θ) := by
    linarith
  exact hsub_le.trans (single_clause_holder_factor_le_one hc1 hcq hx0 hx_hi)

/-- **Bounded-width CNF coin-problem inequality.** For any `q`-CNF `Φ` over a finite variable set
and any `p ∈ [1/2, 7/10]`,
`Pr_{Ber(p)}[Φ] ≤ (Pr_{Ber(1/2)}[Φ]) ^ (8 ^ (-q))`. -/
theorem bernoulliProb_cnf_le {ι : Type*} [Fintype ι]
    (q : ℕ) (Φ : Finset (ClauseSpec ι)) (hwidth : ∀ c ∈ Φ, (clauseSupp c).card ≤ q)
    {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 7 / 10) :
    bernoulliProb p (CNFSatisfied Φ) ≤
      (bernoulliProb (1 / 2) (CNFSatisfied Φ)) ^ ((8 : ℝ) ^ (-(q : ℤ))) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  induction q generalizing ι with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Real.rpow_one]
    by_cases hΦ : Φ = ∅
    · subst hΦ
      have ht : ∀ x : ι → Bool, CNFSatisfied ∅ x ↔ True := fun _ => by simp [CNFSatisfied]
      rw [bernoulliProb_congr p ht, bernoulliProb_congr (1 / 2) ht,
        bernoulliProb_true, bernoulliProb_true]
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hΦ
      have hsupp0 : clauseSupp c = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hwidth c hc))
      have hf : ∀ x : ι → Bool, CNFSatisfied Φ x ↔ False := by
        intro x
        simp only [iff_false]
        intro hsat
        obtain ⟨i, b, hib, _⟩ := hsat c hc
        have hi : i ∈ clauseSupp c := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hib]⟩
        rw [hsupp0] at hi
        exact Finset.notMem_empty i hi
      rw [bernoulliProb_congr p hf, bernoulliProb_congr (1 / 2) hf,
        bernoulliProb_false, bernoulliProb_false]
  | succ q ih =>
    classical
    set γ : ℝ := (8 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))
    set γ_prev : ℝ := (8 : ℝ) ^ (-(q : ℤ))
    have hγ_pos : 0 < γ := by positivity
    have hγ_le_prev : γ ≤ γ_prev := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hγ_lt_one : γ < 1 := by
      calc γ ≤ (8 : ℝ) ^ (-(1 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
        _ < 1 := by norm_num
    by_cases hempty : ∃ c ∈ Φ, clauseSupp c = ∅
    · obtain ⟨c, hc, hsupp0⟩ := hempty
      have hf : ∀ x : ι → Bool, CNFSatisfied Φ x ↔ False := by
        intro x
        simp only [iff_false]
        intro hsat
        obtain ⟨i, b, hib, _⟩ := hsat c hc
        have hi : i ∈ clauseSupp c := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hib]⟩
        rw [hsupp0] at hi
        exact Finset.notMem_empty i hi
      rw [bernoulliProb_congr p hf, bernoulliProb_congr (1 / 2) hf,
        bernoulliProb_false, bernoulliProb_false, Real.zero_rpow hγ_pos.ne']
    push Not at hempty
    let disjointSubsets : Finset (Finset (ClauseSpec ι)) :=
      Φ.powerset.filter (fun M => ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ →
        Disjoint (clauseSupp c₁) (clauseSupp c₂))
    have hne : disjointSubsets.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.empty_mem_powerset Φ, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image disjointSubsets Finset.card hne
    have hM_sub : M ⊆ Φ := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
    have hM_disj : ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ → Disjoint (clauseSupp c₁) (clauseSupp c₂) :=
      (Finset.mem_filter.mp hM_mem).2
    let V : Finset ι := M.biUnion clauseSupp
    have hhit : ∀ c ∈ Φ, (clauseSupp c ∩ V).Nonempty := by
      intro c hc
      by_contra hdisj_cV
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj_cV
      have hc_notM : c ∉ M := by
        intro hcM
        obtain ⟨i, hi⟩ := hempty c hc
        have hiV : i ∈ V := Finset.mem_biUnion.mpr ⟨c, hcM, hi⟩
        have : i ∈ clauseSupp c ∩ V := Finset.mem_inter.mpr ⟨hi, hiV⟩
        rw [hdisj_cV] at this
        exact Finset.notMem_empty i this
      have hins_mem : insert c M ∈ disjointSubsets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hc hM_sub), ?_⟩
        intro c₁ hc₁ c₂ hc₂ hne12
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁M <;>
        rcases Finset.mem_insert.mp hc₂ with rfl | hc₂M
        · exact absurd rfl hne12
        · rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have hiV : i ∈ V := Finset.mem_biUnion.mpr ⟨c₂, hc₂M, hi₂⟩
          have : i ∈ clauseSupp c₁ ∩ V := Finset.mem_inter.mpr ⟨hi₁, hiV⟩
          rw [hdisj_cV] at this
          exact Finset.notMem_empty i this
        · rw [Finset.disjoint_right]
          intro i hi₂ hi₁
          have hiV : i ∈ V := Finset.mem_biUnion.mpr ⟨c₁, hc₁M, hi₁⟩
          have : i ∈ clauseSupp c₂ ∩ V := Finset.mem_inter.mpr ⟨hi₂, hiV⟩
          rw [hdisj_cV] at this
          exact Finset.notMem_empty i this
        · exact hM_disj c₁ hc₁M c₂ hc₂M hne12
      have hcard_le := hM_max (insert c M) hins_mem
      rw [Finset.card_insert_of_notMem hc_notM] at hcard_le
      omega
    let combine : ({ i : ι // i ∈ V } → Bool) → ({ i : ι // i ∈ Vᶜ } → Bool) → (ι → Bool) :=
      fun α β i => if hi : i ∈ V then α ⟨i, hi⟩ else β ⟨i, Finset.mem_compl.mpr hi⟩
    let splitEquiv : (ι → Bool) ≃ ({ i : ι // i ∈ V } → Bool) × ({ i : ι // i ∈ Vᶜ } → Bool) :=
      { toFun := fun x => (fun i => x i.1, fun i => x i.1)
        invFun := fun p => combine p.1 p.2
        left_inv := fun x => by funext i; by_cases hi : i ∈ V <;> simp [combine, hi]
        right_inv := fun p => by
          ext i
          · simp [combine, i.2]
          · have hnot : i.1 ∉ V := Finset.mem_compl.mp i.2
            simp [combine, hnot] }
    have hw_split : ∀ (r : ℝ) (α : { i : ι // i ∈ V } → Bool) (β : { i : ι // i ∈ Vᶜ } → Bool),
        bernoulliWeight r (combine α β) = bernoulliWeight r α * bernoulliWeight r β := by
      intro r α β
      unfold bernoulliWeight
      have hpart : (Finset.univ : Finset ι) = V ∪ Vᶜ := (Finset.union_compl V).symm
      rw [hpart, Finset.prod_union disjoint_compl_right]
      congr 1
      · rw [← Finset.prod_coe_sort V]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [combine, i.2]
      · rw [← Finset.prod_coe_sort Vᶜ]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hnot : i.1 ∉ V := Finset.mem_compl.mp i.2
        simp [combine, hnot]
    let SM : Finset ({ i : ι // i ∈ V } → Bool) :=
      Finset.univ.filter (fun α => ∀ c ∈ M, ∃ i : { i : ι // i ∈ V }, ∃ b, c i.1 = some b ∧ α i ≠ b)
    let restrictClause (c : ClauseSpec ι) : ClauseSpec { i : ι // i ∈ Vᶜ } := fun j => c j.1
    let restrictCNF (α : { i : ι // i ∈ V } → Bool) : Finset (ClauseSpec { i : ι // i ∈ Vᶜ }) :=
      (Φ.filter (fun c => ¬ ∃ i : { i : ι // i ∈ V }, ∃ b, c i.1 = some b ∧ α i ≠ b)).image
        restrictClause
    have hrestrict_width : ∀ (α : { i : ι // i ∈ V } → Bool),
        ∀ c' ∈ restrictCNF α, (clauseSupp c').card ≤ q := by
      intro α c' hc'
      obtain ⟨c, hc_filt, rfl⟩ := Finset.mem_image.mp hc'
      have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc_filt).1
      obtain ⟨i₀, hi₀⟩ := hhit c hcΦ
      obtain ⟨hi₀_supp, hi₀_V⟩ := Finset.mem_inter.mp hi₀
      have hcard_lt : (clauseSupp (restrictClause c)).card < (clauseSupp c).card := by
        have hmap_sub : (clauseSupp (restrictClause c)).image Subtype.val ⊆
            (clauseSupp c).erase i₀ := by
          intro j hj
          obtain ⟨⟨j, hjVc⟩, hj_supp, rfl⟩ := Finset.mem_image.mp hj
          have hj_notV : j ∉ V := Finset.mem_compl.mp hjVc
          refine Finset.mem_erase.mpr
            ⟨fun hji => hj_notV (by dsimp only at hji; rw [hji]; exact hi₀_V), ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj_supp).2⟩
        have h1 : (clauseSupp (restrictClause c)).card =
            ((clauseSupp (restrictClause c)).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        rw [h1]
        have h2 := Finset.card_le_card hmap_sub
        rw [Finset.card_erase_of_mem hi₀_supp] at h2
        have h3 : 1 ≤ (clauseSupp c).card := Finset.one_le_card.mpr ⟨i₀, hi₀_supp⟩
        omega
      have hle := hwidth c hcΦ
      omega
    have hsat_split : ∀ (α : { i : ι // i ∈ V } → Bool) (β : { i : ι // i ∈ Vᶜ } → Bool),
        CNFSatisfied Φ (combine α β) ↔ α ∈ SM ∧ CNFSatisfied (restrictCNF α) β := by
      intro α β
      constructor
      · intro hsat
        refine ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ α, fun c hcM => ?_⟩
          obtain ⟨i, b, hib, hne⟩ := hsat c (hM_sub hcM)
          have hiV : i ∈ V := Finset.mem_biUnion.mpr
            ⟨c, hcM, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hib]⟩⟩
          refine ⟨⟨i, hiV⟩, b, hib, ?_⟩
          simpa [combine, hiV] using hne
        · intro c' hc'
          obtain ⟨c, hc_filt, rfl⟩ := Finset.mem_image.mp hc'
          obtain ⟨hcΦ, hnotV⟩ := Finset.mem_filter.mp hc_filt
          obtain ⟨i, b, hib, hne⟩ := hsat c hcΦ
          by_cases hiV : i ∈ V
          · exfalso
            exact hnotV ⟨⟨i, hiV⟩, b, hib, by simpa [combine, hiV] using hne⟩
          · refine ⟨⟨i, Finset.mem_compl.mpr hiV⟩, b, hib, ?_⟩
            simpa [combine, hiV] using hne
      · rintro ⟨hαM, hsatR⟩ c hcΦ
        by_cases hVsat : ∃ i : { i : ι // i ∈ V }, ∃ b, c i.1 = some b ∧ α i ≠ b
        · obtain ⟨⟨i, hiV⟩, b, hib, hne⟩ := hVsat
          exact ⟨i, b, hib, by simpa [combine, hiV] using hne⟩
        · have hc' : restrictClause c ∈ restrictCNF α :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hcΦ, hVsat⟩)
          obtain ⟨⟨i, hiVc⟩, b, hib, hne⟩ := hsatR _ hc'
          have hi_notV : i ∉ V := Finset.mem_compl.mp hiVc
          exact ⟨i, b, hib, by simpa [combine, hi_notV] using hne⟩
    have hprob_eq : ∀ r : ℝ, bernoulliProb r (CNFSatisfied Φ) =
        ∑ α ∈ SM, bernoulliWeight r α * bernoulliProb r (CNFSatisfied (restrictCNF α)) := by
      intro r
      unfold bernoulliProb
      have hreidx :
          (∑ x : ι → Bool, if CNFSatisfied Φ x then bernoulliWeight r x else 0) =
          ∑ p : ({ i : ι // i ∈ V } → Bool) × ({ i : ι // i ∈ Vᶜ } → Bool),
            if CNFSatisfied Φ (combine p.1 p.2) then bernoulliWeight r (combine p.1 p.2) else 0 :=
        Fintype.sum_equiv splitEquiv _ _ fun x => by
          have hcb : combine (splitEquiv x).1 (splitEquiv x).2 = x := splitEquiv.left_inv x
          simp [hcb]
      rw [hreidx, Fintype.sum_prod_type]
      simp_rw [hw_split, hsat_split]
      have hfilter_zero :
          (∑ α : { i : ι // i ∈ V } → Bool,
            ∑ β : { i : ι // i ∈ Vᶜ } → Bool,
              if α ∈ SM ∧ CNFSatisfied (restrictCNF α) β then
                bernoulliWeight r α * bernoulliWeight r β
              else 0) =
          ∑ α ∈ SM, ∑ β : { i : ι // i ∈ Vᶜ } → Bool,
            if CNFSatisfied (restrictCNF α) β then
              bernoulliWeight r α * bernoulliWeight r β
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα : α ∈ SM
        · simp only [hα, true_and]
          have hα' := (Finset.mem_filter.mp hα).2
          split_ifs
          rfl
        · simp only [hα, false_and, ↓reduceIte, Finset.sum_const_zero]
          have hα' : ¬ ∀ c ∈ M, ∃ i : { i : ι // i ∈ V }, ∃ b, c i.1 = some b ∧ α i ≠ b :=
            fun h => hα (Finset.mem_filter.mpr ⟨Finset.mem_univ α, h⟩)
          split_ifs
          rfl
      rw [hfilter_zero]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by ext β; simp) fun β _ => ?_
      split_ifs <;> ring
    have hIH_step : ∀ α ∈ SM,
        bernoulliProb p (CNFSatisfied (restrictCNF α)) ≤
          (bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ := by
      intro α _
      have h1 := ih (restrictCNF α) (hrestrict_width α)
      refine h1.trans ?_
      set u := bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))
      have hu0 : 0 ≤ u := bernoulliProb_nonneg (by norm_num) (by norm_num) _
      have hu1 : u ≤ 1 := bernoulliProb_le_one (by norm_num) (by norm_num) _
      by_cases hu_zero : u = 0
      · rw [hu_zero, Real.zero_rpow (by positivity), Real.zero_rpow hγ_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hu0 (Ne.symm hu_zero)) hu1 hγ_le_prev
    set θ : ℝ := (1 - γ)⁻¹
    have hholder :
        ∑ α ∈ SM, bernoulliWeight p α *
            (bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ ≤
          (∑ α ∈ SM, bernoulliWeight (1 / 2) α *
              bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ *
          (∑ α ∈ SM, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1)) ^ (1 - γ) := by
      have hconj : Real.HolderConjugate γ⁻¹ (1 - γ)⁻¹ := by
        rw [Real.holderConjugate_iff]
        refine ⟨by rw [one_lt_inv₀ hγ_pos]; exact hγ_lt_one, ?_⟩
        rw [inv_inv, inv_inv]; ring
      let f : ({ i : ι // i ∈ V } → Bool) → ℝ := fun α =>
        (bernoulliWeight (1 / 2) α * bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ
      let g : ({ i : ι // i ∈ V } → Bool) → ℝ := fun α =>
        bernoulliWeight p α / bernoulliWeight (1 / 2) α ^ γ
      have hf_nn : ∀ α ∈ SM, 0 ≤ f α := fun α _ =>
        Real.rpow_nonneg (mul_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) α)
          (bernoulliProb_nonneg (by norm_num) (by norm_num) _)) _
      have hg_nn : ∀ α ∈ SM, 0 ≤ g α := fun α _ =>
        div_nonneg (bernoulliWeight_nonneg hp0 hp1 α)
          (Real.rpow_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) α) _)
      have hwhalf_pos : ∀ α : { i : ι // i ∈ V } → Bool, 0 < bernoulliWeight (1 / 2) α := by
        intro α
        unfold bernoulliWeight
        refine Finset.prod_pos fun i _ => ?_
        cases α i <;> norm_num
      have hprod_eq : ∀ α ∈ SM, f α * g α =
          bernoulliWeight p α * (bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ := by
        intro α _
        simp only [f, g]
        rw [Real.mul_rpow (hwhalf_pos α).le (bernoulliProb_nonneg (by norm_num) (by norm_num) _)]
        have hpos : (bernoulliWeight (1 / 2) α) ^ γ ≠ 0 :=
          (Real.rpow_pos_of_pos (hwhalf_pos α) γ).ne'
        field_simp [hpos]
      have hfp : ∀ α ∈ SM, f α ^ γ⁻¹ =
          bernoulliWeight (1 / 2) α * bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α)) := by
        intro α _
        simp only [f]
        rw [← Real.rpow_mul (mul_nonneg (hwhalf_pos α).le
          (bernoulliProb_nonneg (by norm_num) (by norm_num) _)),
          mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one]
      have hgq : ∀ α ∈ SM, g α ^ θ =
          bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) := by
        intro α _
        simp only [g]
        rw [Real.div_rpow (bernoulliWeight_nonneg hp0 hp1 α)
          (Real.rpow_nonneg (hwhalf_pos α).le γ) θ,
          ← Real.rpow_mul (hwhalf_pos α).le]
        congr 2
        simp only [θ]
        have h1m : 1 - γ ≠ 0 := by linarith
        field_simp [h1m]
        ring
      have hH := Real.inner_le_Lp_mul_Lq SM f g hconj
      have hH' : ∑ α ∈ SM, f α * g α ≤
          (∑ α ∈ SM, f α ^ γ⁻¹) ^ γ * (∑ α ∈ SM, g α ^ θ) ^ (1 - γ) := by
        have hsum1 : ∑ i ∈ SM, |f i| ^ γ⁻¹ = ∑ α ∈ SM, f α ^ γ⁻¹ :=
          Finset.sum_congr rfl fun α hα => by rw [abs_of_nonneg (hf_nn α hα)]
        have hsum2 : ∑ i ∈ SM, |g i| ^ (1 - γ)⁻¹ = ∑ α ∈ SM, g α ^ θ :=
          Finset.sum_congr rfl fun α hα => by rw [abs_of_nonneg (hg_nn α hα)]
        rw [hsum1, hsum2, one_div, inv_inv, one_div, inv_inv] at hH
        exact hH
      calc ∑ α ∈ SM, bernoulliWeight p α *
              (bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ
          = ∑ α ∈ SM, f α * g α := Finset.sum_congr rfl fun α hα => (hprod_eq α hα).symm
        _ ≤ (∑ α ∈ SM, f α ^ γ⁻¹) ^ γ * (∑ α ∈ SM, g α ^ θ) ^ (1 - γ) := hH'
        _ = (∑ α ∈ SM, bernoulliWeight (1 / 2) α *
              bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ *
            (∑ α ∈ SM, bernoulliWeight p α ^ θ /
              bernoulliWeight (1 / 2) α ^ (θ - 1)) ^ (1 - γ) := by
          congr 2
          · exact Finset.sum_congr rfl hfp
          · exact Finset.sum_congr rfl hgq
    have hfactor_le_one :
        ∑ α ∈ SM, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) ≤ 1 := by
      have hdisj_biUnion : ∀ i : { i : ι // i ∈ V }, ∃! c : { c : ClauseSpec ι // c ∈ M },
          i.1 ∈ clauseSupp c.1 := by
        intro ⟨i, hiV⟩
        obtain ⟨c, hcM, hic⟩ := Finset.mem_biUnion.mp hiV
        refine ⟨⟨c, hcM⟩, hic, ?_⟩
        rintro ⟨c', hc'M⟩ hic'
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (hM_disj c' hc'M c hcM hne) hic' hic
      let owner : { i : ι // i ∈ V } → { c : ClauseSpec ι // c ∈ M } :=
        fun i => Classical.choose (hdisj_biUnion i)
      have howner_mem : ∀ i : { i : ι // i ∈ V }, i.1 ∈ clauseSupp (owner i).1 :=
        fun i => (Classical.choose_spec (hdisj_biUnion i)).1
      have howner_uniq : ∀ (i : { i : ι // i ∈ V }) (c : { c : ClauseSpec ι // c ∈ M }),
          i.1 ∈ clauseSupp c.1 → owner i = c :=
        fun i c hc => ((Classical.choose_spec (hdisj_biUnion i)).2 c hc).symm
      have hbeta_eq : ∀ (β : ∀ c : { c : ClauseSpec ι // c ∈ M },
            { i : ι // i ∈ clauseSupp c.1 } → Bool)
            {c₁ c₂ : { c : ClauseSpec ι // c ∈ M }} (hc : c₁ = c₂)
            (i : ι) (hi₁ : i ∈ clauseSupp c₁.1) (hi₂ : i ∈ clauseSupp c₂.1),
          β c₁ ⟨i, hi₁⟩ = β c₂ ⟨i, hi₂⟩ := by
        intro β c₁ c₂ hc; subst hc; intro i hi₁ hi₂; rfl
      let prodEquiv : ({ i : ι // i ∈ V } → Bool) ≃
          (∀ c : { c : ClauseSpec ι // c ∈ M }, { i : ι // i ∈ clauseSupp c.1 } → Bool) :=
        { toFun := fun α c i => α ⟨i.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, i.2⟩⟩
          invFun := fun β i => β (owner i) ⟨i.1, howner_mem i⟩
          left_inv := fun α => by funext i; rfl
          right_inv := fun β => by
            funext c i
            exact hbeta_eq β (howner_uniq ⟨i.1, Finset.mem_biUnion.mpr ⟨c.1, c.2, i.2⟩⟩ c i.2)
              i.1 _ i.2 }
      let Sc (c : { c : ClauseSpec ι // c ∈ M }) :
          Finset ({ i : ι // i ∈ clauseSupp c.1 } → Bool) :=
        Finset.univ.filter (fun α => ∃ i : { i : ι // i ∈ clauseSupp c.1 }, c.1 i.1 ≠ some (α i))
      have hSM_iff : ∀ β : ∀ c : { c : ClauseSpec ι // c ∈ M },
            { i : ι // i ∈ clauseSupp c.1 } → Bool,
          prodEquiv.symm β ∈ SM ↔ ∀ c, β c ∈ Sc c := by
        intro β
        simp only [SM, Sc, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h c
          obtain ⟨⟨i, hiV⟩, b, hib, hne⟩ := h c.1 c.2
          have hic : i ∈ clauseSupp c.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hib]⟩
          refine ⟨⟨i, hic⟩, ?_⟩
          have hval : prodEquiv.symm β ⟨i, hiV⟩ = β c ⟨i, hic⟩ :=
            hbeta_eq β (howner_uniq ⟨i, hiV⟩ c hic) i _ hic
          rw [← hval, hib]
          exact fun hEq => hne (Option.some.inj hEq).symm
        · intro h c hcM
          obtain ⟨⟨i, hic⟩, hne⟩ := h ⟨c, hcM⟩
          have hiV : i ∈ V := Finset.mem_biUnion.mpr ⟨c, hcM, hic⟩
          have hsome : (c i).isSome := (Finset.mem_filter.mp hic).2
          obtain ⟨b, hib⟩ := Option.isSome_iff_exists.mp hsome
          refine ⟨⟨i, hiV⟩, b, hib, ?_⟩
          have hval : prodEquiv.symm β ⟨i, hiV⟩ = β ⟨c, hcM⟩ ⟨i, hic⟩ :=
            hbeta_eq β (howner_uniq ⟨i, hiV⟩ ⟨c, hcM⟩ hic) i _ hic
          rw [hval]
          intro hEq
          exact hne (by simpa [hib] using congrArg some hEq.symm)
      have hw_factor : ∀ (r : ℝ)
          (β : ∀ c : { c : ClauseSpec ι // c ∈ M }, { i : ι // i ∈ clauseSupp c.1 } → Bool),
          bernoulliWeight r (prodEquiv.symm β) =
            ∏ c : { c : ClauseSpec ι // c ∈ M }, bernoulliWeight r (β c) := by
        intro r β
        unfold bernoulliWeight
        have hbi : (∏ i : { i : ι // i ∈ V }, if prodEquiv.symm β i then r else 1 - r) =
            ∏ i ∈ V, if hi : i ∈ V then
              (if prodEquiv.symm β ⟨i, hi⟩ then r else 1 - r) else 1 := by
          rw [← Finset.prod_coe_sort V]
          refine Finset.prod_congr rfl fun i _ => by simp [i.2]
        rw [hbi, Finset.prod_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hM_disj c₁ hc₁ c₂ hc₂ hne),
          ← Finset.prod_coe_sort M]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [← Finset.prod_coe_sort (clauseSupp c.1)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hiV : i.1 ∈ V := Finset.mem_biUnion.mpr ⟨c.1, c.2, i.2⟩
        have hval : prodEquiv.symm β ⟨i.1, hiV⟩ = β c i :=
          hbeta_eq β (howner_uniq ⟨i.1, hiV⟩ c i.2) i.1 _ i.2
        simp [hiV, hval]
      have hsum_eq_prod :
          ∑ α ∈ SM, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) =
          ∏ c : { c : ClauseSpec ι // c ∈ M },
            ∑ α ∈ Sc c, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) := by
        rw [Finset.sum_filter, ← Equiv.sum_comp prodEquiv.symm]
        have hcongr : ∀ β : ∀ c : { c : ClauseSpec ι // c ∈ M },
              { i : ι // i ∈ clauseSupp c.1 } → Bool,
            (if ∀ c ∈ M, ∃ i : { i : ι // i ∈ V },
                ∃ b, c i.1 = some b ∧ prodEquiv.symm β i ≠ b then
              bernoulliWeight p (prodEquiv.symm β) ^ θ /
                bernoulliWeight (1 / 2) (prodEquiv.symm β) ^ (θ - 1)
            else 0) =
            ∏ c : { c : ClauseSpec ι // c ∈ M },
              if β c ∈ Sc c then
                bernoulliWeight p (β c) ^ θ / bernoulliWeight (1 / 2) (β c) ^ (θ - 1)
              else 0 := by
          intro β
          have hiff := hSM_iff β
          simp only [SM, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          by_cases hall : ∀ c, β c ∈ Sc c
          · have hlhs : ∀ c ∈ M, ∃ i : { i : ι // i ∈ V },
                ∃ b, c i.1 = some b ∧ prodEquiv.symm β i ≠ b := hiff.mpr hall
            split_ifs
            rw [hw_factor p β, hw_factor (1 / 2) β,
              prod_rpow_eq _ _ _ (fun c _ => bernoulliWeight_nonneg hp0 hp1 (β c)),
              prod_rpow_eq _ _ _
                (fun c _ => bernoulliWeight_nonneg (by norm_num) (by norm_num) (β c)),
              ← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun c _ => by simp [hall c]
          · have hlhs : ¬ ∀ c ∈ M, ∃ i : { i : ι // i ∈ V },
                ∃ b, c i.1 = some b ∧ prodEquiv.symm β i ≠ b := fun h => hall (hiff.mp h)
            split_ifs
            push Not at hall
            obtain ⟨c₀, hc₀⟩ := hall
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [hc₀])
        simp_rw [hcongr]
        rw [← Fintype.prod_sum
          (fun (c : { c : ClauseSpec ι // c ∈ M }) (α : { i : ι // i ∈ clauseSupp c.1 } → Bool) =>
            if α ∈ Sc c then
              bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1)
            else 0)]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext α; simp) fun _ _ => rfl
      rw [hsum_eq_prod]
      have hterm_le_one : ∀ c : { c : ClauseSpec ι // c ∈ M },
          ∑ α ∈ Sc c, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) ≤ 1 := by
        intro c
        have hc1 : 1 ≤ (clauseSupp c.1).card := Finset.one_le_card.mpr (hempty c.1 (hM_sub c.2))
        have hcq : (clauseSupp c.1).card ≤ q + 1 := hwidth c.1 (hM_sub c.2)
        exact single_clause_holder_sum_le_one c.1 hc1 hcq hp_lo hp_hi
      have hterm_nn : ∀ c : { c : ClauseSpec ι // c ∈ M },
          0 ≤ ∑ α ∈ Sc c, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) := by
        intro c
        exact Finset.sum_nonneg fun α _ =>
          div_nonneg (Real.rpow_nonneg (bernoulliWeight_nonneg hp0 hp1 α) _)
            (Real.rpow_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) α) _)
      have hprod_le_one : ∀ (s : Finset { c : ClauseSpec ι // c ∈ M }),
          ∏ c ∈ s, ∑ α ∈ Sc c,
            bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert c s hc ih =>
          rw [Finset.prod_insert hc]
          have h1 := hterm_nn c
          have h2 := hterm_le_one c
          have h3 : 0 ≤ ∏ c' ∈ s, ∑ α ∈ Sc c',
              bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1) :=
            Finset.prod_nonneg fun c' _ => hterm_nn c'
          nlinarith
      exact hprod_le_one Finset.univ
    rw [hprob_eq p, hprob_eq (1 / 2)]
    calc ∑ α ∈ SM, bernoulliWeight p α * bernoulliProb p (CNFSatisfied (restrictCNF α))
        ≤ ∑ α ∈ SM, bernoulliWeight p α *
            (bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ :=
          Finset.sum_le_sum fun α hα =>
            mul_le_mul_of_nonneg_left (hIH_step α hα) (bernoulliWeight_nonneg hp0 hp1 α)
      _ ≤ (∑ α ∈ SM, bernoulliWeight (1 / 2) α *
            bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ *
          (∑ α ∈ SM, bernoulliWeight p α ^ θ / bernoulliWeight (1 / 2) α ^ (θ - 1)) ^ (1 - γ) :=
          hholder
      _ ≤ (∑ α ∈ SM, bernoulliWeight (1 / 2) α *
            bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ * (1 : ℝ) ^ (1 - γ) := by
          have hsum_nn : 0 ≤ ∑ α ∈ SM, bernoulliWeight p α ^ θ /
              bernoulliWeight (1 / 2) α ^ (θ - 1) :=
            Finset.sum_nonneg fun α _ =>
              div_nonneg (Real.rpow_nonneg (bernoulliWeight_nonneg hp0 hp1 α) _)
                (Real.rpow_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) α) _)
          have hfirst_nn : 0 ≤ (∑ α ∈ SM, bernoulliWeight (1 / 2) α *
              bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ :=
            Real.rpow_nonneg (Finset.sum_nonneg fun α _ =>
              mul_nonneg (bernoulliWeight_nonneg (by norm_num) (by norm_num) α)
                (bernoulliProb_nonneg (by norm_num) (by norm_num) _)) _
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hsum_nn hfactor_le_one (by linarith)) hfirst_nn
      _ = (∑ α ∈ SM, bernoulliWeight (1 / 2) α *
            bernoulliProb (1 / 2) (CNFSatisfied (restrictCNF α))) ^ γ := by
          rw [Real.one_rpow, mul_one]

/-! ### Converting Decision Trees to Bounded-Width CNFs -/

/-- Auxiliary conversion of a decision tree into the finite set of clauses (forbidden partial
assignments) corresponding to its `false`-leaves, recording previously queried variables in `ρ`. -/
@[expose] def dtToCNFAux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    DecisionTree ι Bool → ClauseSpec ι → Finset (ClauseSpec ι)
  | .leaf true, _ => ∅
  | .leaf false, ρ => {ρ}
  | .node i t₀ t₁, ρ =>
    match ρ i with
    | some false => dtToCNFAux t₀ ρ
    | some true => dtToCNFAux t₁ ρ
    | none =>
      dtToCNFAux t₀ (Function.update ρ i (some false)) ∪
        dtToCNFAux t₁ (Function.update ρ i (some true))

/-- Conversion of a decision tree `t` to a CNF `Finset (ClauseSpec ι)` computing `t`. -/
@[expose] def dtToCNF {ι : Type*} [Fintype ι] [DecidableEq ι] (t : DecisionTree ι Bool) :
    Finset (ClauseSpec ι) :=
  dtToCNFAux t (fun _ => none)

private theorem dtToCNFAux_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : DecisionTree ι Bool) (ρ : ClauseSpec ι) :
    (∀ c ∈ dtToCNFAux t ρ, (clauseSupp c).card ≤ (clauseSupp ρ).card + t.depth) ∧
    (∀ x : ι → Bool, agreesPartial ρ x → (t.eval x = true ↔ CNFSatisfied (dtToCNFAux t ρ) x)) := by
  classical
  induction t generalizing ρ with
  | leaf b =>
    cases b with
    | true =>
      exact ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ => by simp [dtToCNFAux, CNFSatisfied]⟩
    | false =>
      refine ⟨fun c hc => ?_, fun x hx => ?_⟩
      · rw [dtToCNFAux, Finset.mem_singleton] at hc
        subst hc; simp
      · simp only [DecisionTree.eval_leaf, Bool.false_eq_true, false_iff, dtToCNFAux, CNFSatisfied,
          Finset.mem_singleton, forall_eq, ClauseSatisfied, not_exists, not_and, not_not]
        exact fun i b hib => hx i b hib
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        obtain ⟨hw, hev⟩ := ih₀ ρ
        refine ⟨fun c hc => ?_, fun x hx => ?_⟩
        · have hc' : c ∈ dtToCNFAux t₀ ρ := by simpa [dtToCNFAux, hρ] using hc
          exact (hw c hc').trans (by simp only [DecisionTree.depth_node]; omega)
        · have hxi : x i = false := hx i false hρ
          simpa [dtToCNFAux, hρ, hxi] using hev x hx
      | true =>
        obtain ⟨hw, hev⟩ := ih₁ ρ
        refine ⟨fun c hc => ?_, fun x hx => ?_⟩
        · have hc' : c ∈ dtToCNFAux t₁ ρ := by simpa [dtToCNFAux, hρ] using hc
          exact (hw c hc').trans (by simp only [DecisionTree.depth_node]; omega)
        · have hxi : x i = true := hx i true hρ
          simpa [dtToCNFAux, hρ, hxi] using hev x hx
    | none =>
      let ρ₀ := Function.update ρ i (some false)
      let ρ₁ := Function.update ρ i (some true)
      obtain ⟨hw₀, hev₀⟩ := ih₀ ρ₀
      obtain ⟨hw₁, hev₁⟩ := ih₁ ρ₁
      have hsupp_upd : ∀ b : Bool,
          (clauseSupp (Function.update ρ i (some b))).card = (clauseSupp ρ).card + 1 := by
        intro b
        have hnot : i ∉ clauseSupp ρ := by simp [clauseSupp, hρ]
        have heq : clauseSupp (Function.update ρ i (some b)) = insert i (clauseSupp ρ) := by
          ext j
          simp only [clauseSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [heq, Finset.card_insert_of_notMem hnot]
      have hsat_other : ∀ (b : Bool) (c : ClauseSpec ι) (x : ι → Bool),
          c ∈ dtToCNFAux (if b then t₁ else t₀) (Function.update ρ i (some b)) →
          x i ≠ b → ClauseSatisfied c x := by
        intro b c x hc hne
        have hkeep : ∀ (u : DecisionTree ι Bool) (σ : ClauseSpec ι) (c' : ClauseSpec ι),
            σ i = some b → c' ∈ dtToCNFAux u σ → c' i = some b := by
          intro u
          induction u with
          | leaf b' =>
            intro σ c' hσ hc'
            cases b' with
            | true => simp [dtToCNFAux] at hc'
            | false =>
              simp only [dtToCNFAux, Finset.mem_singleton] at hc'
              rwa [hc']
          | node j u₀ u₁ ihu₀ ihu₁ =>
            intro σ c' hσ hc'
            simp only [dtToCNFAux] at hc'
            cases hσj : σ j with
            | some b'' =>
              cases b'' with
              | false => exact ihu₀ σ c' hσ (by simpa [hσj] using hc')
              | true => exact ihu₁ σ c' hσ (by simpa [hσj] using hc')
            | none =>
              have hji : j ≠ i := fun h => by rw [h, hσ] at hσj; cases hσj
              rw [hσj] at hc'
              rcases Finset.mem_union.mp hc' with hc' | hc'
              · exact ihu₀ _ c' (by rwa [Function.update_of_ne hji.symm]) hc'
              · exact ihu₁ _ c' (by rwa [Function.update_of_ne hji.symm]) hc'
        exact ⟨i, b, hkeep _ _ c (by simp) hc, hne⟩
      refine ⟨fun c hc => ?_, fun x hx => ?_⟩
      · simp only [dtToCNFAux, hρ] at hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h1 := hw₀ c hc
          rw [hsupp_upd false] at h1
          exact h1.trans (by simp only [DecisionTree.depth_node]; omega)
        · have h1 := hw₁ c hc
          rw [hsupp_upd true] at h1
          exact h1.trans (by simp only [DecisionTree.depth_node]; omega)
      · have hupd_ag : ∀ b : Bool, x i = b → agreesPartial (Function.update ρ i (some b)) x := by
          intro b hxb j c hj
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [hxb, hj]
          · rw [Function.update_of_ne hji] at hj; exact hx j c hj
        cases hxi : x i with
        | false =>
          have h0 := hev₀ x (hupd_ag false hxi)
          simp only [DecisionTree.eval_node, hxi, Bool.cond_false, dtToCNFAux, hρ, CNFSatisfied]
          rw [h0]
          constructor
          · intro h c hc
            rcases Finset.mem_union.mp hc with hc | hc
            · exact h c hc
            · exact hsat_other true c x (by simpa using hc) (by simp [hxi])
          · intro h c hc
            exact h c (Finset.mem_union_left _ hc)
        | true =>
          have h1 := hev₁ x (hupd_ag true hxi)
          simp only [DecisionTree.eval_node, hxi, Bool.cond_true, dtToCNFAux, hρ, CNFSatisfied]
          rw [h1]
          constructor
          · intro h c hc
            rcases Finset.mem_union.mp hc with hc | hc
            · exact hsat_other false c x (by simpa using hc) (by simp [hxi])
            · exact h c hc
          · intro h c hc
            exact h c (Finset.mem_union_right _ hc)

/-- Every decision tree `t` is equivalent to a CNF `dtToCNF t` of clause width at most `t.depth`. -/
theorem decisionTree_to_cnf {ι : Type*} [Fintype ι] [DecidableEq ι] (t : DecisionTree ι Bool) :
    (∀ c ∈ dtToCNF t, (clauseSupp c).card ≤ t.depth) ∧
    (∀ x : ι → Bool, t.eval x = true ↔ CNFSatisfied (dtToCNF t) x) := by
  obtain ⟨hw, hev⟩ := dtToCNFAux_spec t (fun _ => none)
  have hsupp0 : (clauseSupp (fun _ : ι => none)).card = 0 := by simp [clauseSupp]
  refine ⟨fun c hc => by simpa [dtToCNF, hsupp0] using hw c hc,
    fun x => hev x (fun _ _ h => by cases h)⟩

end CslibFrontier.Computability.DecisionTree
