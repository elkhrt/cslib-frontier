/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.IIDSwitching
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Computability.DecisionTree.Basic
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coin-Problem Bounds for Constant-Depth Circuits via I.I.D. Switching

This module derives depth-3 (`OR ∘ AND ∘ OR`) and depth-4 (`OR ∘ AND ∘ OR ∘ AND`)
coin-problem distinguishing lower bounds from the i.i.d. switching lemma and coupling
theorem in `CslibFrontier.Computability.DecisionTree.IIDSwitching`:

* `coinProblem_or_cnf_le`: distinguishing advantage at least `1/4` against `BSC_{1/2 - γ}` vs.
  `BSC_{1/2}` by a disjunction of `L` width-`w` CNFs implies
  `1 ≤ 128 * γ * ((16 * w + 1) * (16 * (Nat.clog 2 L + 8) + 1))`.
* `coinProblem_or_and_dnf_le`: analogous lower bound for depth-4 `OR ∘ AND ∘ DNF` circuits.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Cslib Cslib.BitString Cslib.Logic.PL Finset
open scoped unitInterval

private theorem pmf_bind_apply_toReal {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b)

private theorem pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    ((p.map f) b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  · intro a _; split_ifs <;> simp [PMF.apply_ne_top]

/-- **Depth-3 (`OR` of `L` width-`w` CNFs) coin-problem lower bound**: if `f : BitString n → Bool`
is a disjunction over `j : Fin L` (`L ≥ 1`) of functions `g j` whose negations are `w`-DNFs
with distinct variables per term (for example, conjunctions of depth-`w` decision trees), and
`f` distinguishes `BSC_{1/2 - γ}` from `BSC_{1/2}` by at least `1/4`, then
`1 ≤ 128 * γ * ((16 * w + 1) * (16 * (Nat.clog 2 L + 8) + 1))`. -/
theorem coinProblem_or_cnf_le {n L w : ℕ} (_hL : 1 ≤ L)
    (f : BitString n → Bool) (dnfNeg : Fin L → DNF (Fin n))
    (hw : ∀ j, ∀ t ∈ dnfNeg j, t.length ≤ w ∧ (t.map Prod.fst).Nodup)
    (hf : ∀ z, f z = decide (∃ j : Fin L, DNF.eval z (dnfNeg j) = false))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hadv : (1 / 4 : ℝ) ≤
      |((Cslib.BitString.bscNoise (ι := Fin n)
          ⟨1 / 2 - γ, by linarith, by linarith⟩).toOuterMeasure {z | f z = true}).toReal -
        ((Cslib.BitString.bscNoise (ι := Fin n) ⟨1 / 2, by norm_num⟩).toOuterMeasure
          {z | f z = true}).toReal|) :
    1 ≤ 128 * γ * ((16 * (w : ℝ) + 1) * (16 * ((Nat.clog 2 L + 8 : ℕ) : ℝ) + 1)) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have hconst (z : BitString n) : f z = f (fun _ => false) := by
      have hd (j : Fin L) : DNF.eval z (dnfNeg j) = DNF.eval (fun _ => false) (dnfNeg j) := by
        rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
        refine exists_congr fun t => and_congr_right fun ht => ?_
        have hnil : t = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hw j t ht).1)
        subst hnil; simp
      simp [hf, hd]
    have hprob_eq (p0 : I) :
        ((Cslib.BitString.bscNoise (ι := Fin n) p0).toOuterMeasure {z | f z = true}).toReal =
          if f (fun _ => false) = true then 1 else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      split_ifs with hf0
      · calc _ = ∑ x, (Cslib.BitString.bscNoise (ι := Fin n) p0 x).toReal :=
              Finset.sum_congr rfl fun z _ => by simp [hconst z, hf0]
          _ = 1 := Cslib.Probability.PMF.sum_toReal _
      · calc _ = ∑ _x : BitString n, (0 : ℝ) :=
              Finset.sum_congr rfl fun z _ => by simp [hconst z, hf0]
          _ = 0 := Finset.sum_const_zero
    rw [hprob_eq, hprob_eq] at hadv
    split_ifs at hadv <;> norm_num at hadv
  let s1 : ℕ := Nat.clog 2 L + 8
  have hwR : (0 : ℝ) < w := by exact_mod_cast hwpos
  have hs1R : (0 : ℝ) < s1 := by dsimp [s1]; positivity
  let p1 : I := ⟨1 / (16 * (w : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  let p2 : I := ⟨1 / (16 * (s1 : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  let p : I := p1 * p2
  have hp_pos : 0 < (p : ℝ) := mul_pos (by dsimp [p1]; positivity) (by dsimp [p2]; positivity)
  have hp1_lt : (p1 : ℝ) < 1 := by dsimp [p1]; rw [div_lt_one (by positivity)]; linarith
  have hp2_lt : (p2 : ℝ) < 1 := by dsimp [p2]; rw [div_lt_one (by positivity)]; linarith
  by_cases hbig : (p : ℝ) < 2 * γ
  · have hp_eq : (p : ℝ) = 1 / ((16 * (w : ℝ) + 1) * (16 * (s1 : ℝ) + 1)) := by
      dsimp [p, p1, p2]
      rw [one_div, one_div, one_div, ← mul_inv]
    rw [hp_eq, div_lt_iff₀ (by positivity)] at hbig
    linarith
  · push Not at hbig
    have hfail1 : ∀ j : Fin L,
        ((iidRestrictPMF n p1).toOuterMeasure
          {ρ₁ | s1 ≤ DecisionTree.complexity fun x =>
            DNF.eval (ρ₁.fill x) (dnfNeg j)}).toReal ≤ (1 / 2 : ℝ) ^ s1 := by
      intro j
      refine (iid_switching_le (dnfNeg j) (fun t ht => (hw j t ht).1)
        (fun t ht => (hw j t ht).2) p1 hp1_lt).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ s1
      dsimp [p1]
      rw [show 1 - 1 / (16 * (w : ℝ) + 1) = (16 * (w : ℝ)) / (16 * (w : ℝ) + 1) by
        field_simp; ring]
      field_simp
      linarith
    have hs1_pow : (L : ℝ) * (1 / 2 : ℝ) ^ s1 ≤ 1 / 256 := by
      have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 L := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) L
      calc (L : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 L + 8)
          ≤ (2 : ℝ) ^ Nat.clog 2 L * ((1 / 2 : ℝ) ^ Nat.clog 2 L * (1 / 2 : ℝ) ^ 8) := by
            rw [pow_add]; gcongr
        _ = (1 / 2 : ℝ) ^ 8 := by
            rw [← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
        _ = 1 / 256 := by norm_num
    let good1 (ρ₁ : PartialAssignment (Fin n)) : Prop :=
      ∀ j : Fin L, DecisionTree.complexity (fun x => DNF.eval (ρ₁.fill x) (dnfNeg j)) < s1
    have hgood1_fail : ((iidRestrictPMF n p1).toOuterMeasure {ρ₁ | ¬good1 ρ₁}).toReal ≤
      1 / 256 := by
      have hsub : {ρ₁ : PartialAssignment (Fin n) | ¬good1 ρ₁} ⊆
          ⋃ j : Fin L, {ρ₁ | s1 ≤
            DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x) (dnfNeg j)} := by
        intro ρ₁ hρ₁
        simp only [Set.mem_ofPred_eq, good1, not_forall, not_lt] at hρ₁
        obtain ⟨j, hj⟩ := hρ₁
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      calc _ ≤ ∑ ρ₁ : PartialAssignment (Fin n), ∑ j : Fin L,
              if s1 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x) (dnfNeg j)
              then (iidRestrictPMF n p1 ρ₁).toReal else 0 := by
            refine Finset.sum_le_sum fun ρ₁ _ => ?_
            by_cases hρ₁ : ρ₁ ∈ {ρ₁ | ¬good1 ρ₁}
            · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.1 (hsub hρ₁)
              exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                (Finset.mem_univ j₀)).trans_eq' (by split_ifs <;> first | rfl | contradiction)
            · simp only [hρ₁, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ = ∑ j : Fin L, ((iidRestrictPMF n p1).toOuterMeasure
              {ρ₁ | s1 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x)
                (dnfNeg j)}).toReal := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
        _ ≤ ∑ _j : Fin L, (1 / 2 : ℝ) ^ s1 := Finset.sum_le_sum fun j _ => hfail1 j
        _ = (L : ℝ) * (1 / 2 : ℝ) ^ s1 := by simp
        _ ≤ 1 / 256 := hs1_pow
    have hfail2 : ∀ ρ₁, good1 ρ₁ →
        ((iidRestrictPMF n p2).toOuterMeasure
          {ρ₂ | 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))}).toReal ≤
          (1 / 2 : ℝ) ^ 8 := by
      intro ρ₁ hρ₁
      have htrees : ∀ j : Fin L, ∃ t : DecisionTree (Fin n) Bool,
          (∀ y, t.eval y = !(DNF.eval (ρ₁.fill y) (dnfNeg j))) ∧ t.depth < s1 := by
        intro j
        obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity
          (fun y => DNF.eval (ρ₁.fill y) (dnfNeg j))
        refine ⟨t.map not, fun y => by simp [ht y], by rw [DecisionTree.depth_map, hd]; exact hρ₁ j⟩
      choose t ht hd using htrees
      let F1 : DNF (Fin n) := (List.ofFn fun j => (t j).toDNF).flatten
      have hF1_eval : ∀ y, DNF.eval y F1 = f (ρ₁.fill y) := by
        intro y
        rw [hf, Bool.eq_iff_iff, decide_eq_true_iff, DNF.eval_eq_true_iff]
        simp only [F1, List.mem_flatten, List.mem_ofFn]
        constructor
        · rintro ⟨u, ⟨_, ⟨j, rfl⟩, hu⟩, huy⟩
          refine ⟨j, ?_⟩
          have hev : (t j).eval y = true := by
            rw [← DecisionTree.eval_toDNF, DNF.eval_eq_true_iff]
            exact ⟨u, hu, huy⟩
          rw [ht j y, Bool.not_eq_true'] at hev
          exact hev
        · rintro ⟨j, hj⟩
          have hev : DNF.eval y (t j).toDNF = true := by
            rw [DecisionTree.eval_toDNF, ht j y, hj]; rfl
          obtain ⟨u, hu, huy⟩ := (DNF.eval_eq_true_iff _ _).1 hev
          exact ⟨u, ⟨_, ⟨j, rfl⟩, hu⟩, huy⟩
      have hF1_len : ∀ u ∈ F1, u.length ≤ s1 := by
        intro u hu
        obtain ⟨_, hl, hu'⟩ := List.mem_flatten.1 hu
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
        exact (DecisionTree.length_le_depth_of_mem_toDNF hu').trans (hd j).le
      have hF1_nd : ∀ u ∈ F1, (u.map Prod.fst).Nodup := by
        intro u hu
        obtain ⟨_, hl, hu'⟩ := List.mem_flatten.1 hu
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
        exact DecisionTree.nodup_of_mem_toDNF hu'
      have hset : {ρ₂ : PartialAssignment (Fin n) |
            8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))} =
          {ρ₂ | 8 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₂.fill x) F1} := by
        ext ρ₂
        simp [hF1_eval]
      rw [hset]
      refine (iid_switching_le F1 hF1_len hF1_nd p2 hp2_lt).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ 8
      dsimp [p2]
      rw [show 1 - 1 / (16 * (s1 : ℝ) + 1) = (16 * (s1 : ℝ)) / (16 * (s1 : ℝ) + 1) by
        field_simp; ring]
      field_simp
      linarith
    have hfail_tot : ((iidRestrictPMF n p).toOuterMeasure
        {ρ | 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x)}).toReal ≤ 1 / 128 := by
      have hcomp := iidRestrictPMF_bind_compose n p1 p2
      change ((iidRestrictPMF n (p1 * p2)).toOuterMeasure
        {ρ | 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x)}).toReal ≤ 1 / 128
      rw [← hcomp, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [pmf_bind_apply_toReal, pmf_map_apply_toReal, Set.mem_ofPred_eq]
      have hswap : (∑ ρ : PartialAssignment (Fin n),
          if 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x) then
            ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
              ∑ ρ₂ : PartialAssignment (Fin n),
                (if ρ = composeAssign ρ₁ ρ₂ then (iidRestrictPMF n p2 ρ₂).toReal else 0)
          else 0) =
          ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
            ∑ ρ₂ : PartialAssignment (Fin n),
              if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
              then (iidRestrictPMF n p2 ρ₂).toReal else 0 := by
        have hm1 (ρ : PartialAssignment (Fin n)) :
            (if 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x) then
              ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
                ∑ ρ₂ : PartialAssignment (Fin n),
                  (if ρ = composeAssign ρ₁ ρ₂ then (iidRestrictPMF n p2 ρ₂).toReal else 0)
            else 0) =
            ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
              ∑ ρ₂ : PartialAssignment (Fin n),
                if ρ = composeAssign ρ₁ ρ₂ then
                  (if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
                  then (iidRestrictPMF n p2 ρ₂).toReal else 0) else 0 := by
          split_ifs with h
          · refine Finset.sum_congr rfl fun ρ₁ _ => congrArg _ ?_
            refine Finset.sum_congr rfl fun ρ₂ _ => ?_
            by_cases hρ : ρ = composeAssign ρ₁ ρ₂
            · have hf_eq : (fun x => f (ρ.fill x)) = (fun x => f (ρ₁.fill (ρ₂.fill x))) :=
                funext fun x => by rw [hρ, fill_composeAssign]
              simp only [hρ, ↓reduceIte]
              rw [← hf_eq]
              simp only [h, ↓reduceIte]
            · simp only [hρ, ↓reduceIte]
          · refine (Finset.sum_eq_zero fun ρ₁ _ => mul_eq_zero.2 (Or.inr
              (Finset.sum_eq_zero fun ρ₂ _ => ?_))).symm
            by_cases hρ : ρ = composeAssign ρ₁ ρ₂
            · have hf_eq : (fun x => f (ρ.fill x)) = (fun x => f (ρ₁.fill (ρ₂.fill x))) :=
                funext fun x => by rw [hρ, fill_composeAssign]
              simp only [hρ, ↓reduceIte]
              rw [← hf_eq]
              simp only [h, ↓reduceIte]
            · simp only [hρ, ↓reduceIte]
        calc _ = ∑ ρ : PartialAssignment (Fin n), ∑ ρ₁ : PartialAssignment (Fin n),
              (iidRestrictPMF n p1 ρ₁).toReal * ∑ ρ₂ : PartialAssignment (Fin n),
                if ρ = composeAssign ρ₁ ρ₂ then
                  (if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
                  then (iidRestrictPMF n p2 ρ₂).toReal else 0) else 0 :=
            Finset.sum_congr rfl fun ρ _ => hm1 ρ
          _ = ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
                ∑ ρ₂ : PartialAssignment (Fin n),
                  if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
                  then (iidRestrictPMF n p2 ρ₂).toReal else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun ρ₂ _ => by simp
      rw [Finset.sum_congr rfl fun ρ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl), hswap]
      have hbound : (∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
          ∑ ρ₂ : PartialAssignment (Fin n),
            if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
            then (iidRestrictPMF n p2 ρ₂).toReal else 0) ≤
          (∑ ρ₁ : PartialAssignment (Fin n),
            if ¬good1 ρ₁ then (iidRestrictPMF n p1 ρ₁).toReal else 0) +
          (∑ ρ₁ : PartialAssignment (Fin n),
            (iidRestrictPMF n p1 ρ₁).toReal * (1 / 256 : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ρ₁ _ => ?_
        by_cases hg : good1 ρ₁
        · simp only [hg, not_true_eq_false, ↓reduceIte, zero_add]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hf2 := hfail2 ρ₁ hg
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hf2
          refine (Finset.sum_le_sum fun ρ₂ _ => ?_).trans (hf2.trans (by norm_num))
          by_cases hρ₂ : 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
          · simp only [Set.mem_ofPred_eq, hρ₂, ↓reduceIte, le_rfl]
          · simp only [Set.mem_ofPred_eq, hρ₂, ↓reduceIte, le_rfl]
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          have hsum2 : (∑ ρ₂ : PartialAssignment (Fin n),
              if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill x))
              then (iidRestrictPMF n p2 ρ₂).toReal else 0) ≤ 1 := by
            calc _ ≤ ∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal :=
                  Finset.sum_le_sum fun ρ₂ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
              _ = 1 := Cslib.Probability.PMF.sum_toReal _
          nlinarith [ENNReal.toReal_nonneg (a := iidRestrictPMF n p1 ρ₁)]
      refine hbound.trans ?_
      have hgood1' : (∑ ρ₁ : PartialAssignment (Fin n),
          if ¬good1 ρ₁ then (iidRestrictPMF n p1 ρ₁).toReal else 0) ≤ 1 / 256 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hgood1_fail
        convert hgood1_fail
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      linarith
    have hcoin := coin_distinguish_le_of_iidRestrict f p hp_pos hγ0.le hbig hfail_tot
    have hgap : (1 / 4 : ℝ) ≤ 1 / 128 + 8 * (γ / (p : ℝ)) := hadv.trans hcoin
    have hp_eq : (p : ℝ) = 1 / ((16 * (w : ℝ) + 1) * (16 * (s1 : ℝ) + 1)) := by
      dsimp [p, p1, p2]
      rw [one_div, one_div, one_div, ← mul_inv]
    rw [hp_eq, div_div_eq_mul_div, div_one] at hgap
    linarith

/-- **Depth-4 (`OR` of `M` `AND`s of `m` width-`w` DNFs) coin-problem lower bound**:
if `f : BitString n → Bool` is `∃ a : Fin M, ∀ u : Fin m, DNF.eval z (dnfs a u) = true`
(where `M ≥ 1` and each `dnfs a u` is a `w`-DNF with distinct variables per term), and `f`
distinguishes `BSC_{1/2 - γ}` from `BSC_{1/2}` by at least `1/4`, then
`1 ≤ 128 * γ *
  ((16 * w + 1) * (16 * (Nat.clog 2 (M * m) + 8) + 1) * (16 * (Nat.clog 2 M + 8) + 1))`.
-/
theorem coinProblem_or_and_dnf_le {n M m w : ℕ} (_hM : 1 ≤ M) (_hm : 1 ≤ m)
    (f : BitString n → Bool) (dnfs : Fin M → Fin m → DNF (Fin n))
    (hw : ∀ a u, ∀ t ∈ dnfs a u, t.length ≤ w ∧ (t.map Prod.fst).Nodup)
    (hf : ∀ z, f z = decide (∃ a : Fin M, ∀ u : Fin m, DNF.eval z (dnfs a u) = true))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hadv : (1 / 4 : ℝ) ≤
      |((Cslib.BitString.bscNoise (ι := Fin n)
          ⟨1 / 2 - γ, by linarith, by linarith⟩).toOuterMeasure {z | f z = true}).toReal -
        ((Cslib.BitString.bscNoise (ι := Fin n) ⟨1 / 2, by norm_num⟩).toOuterMeasure
          {z | f z = true}).toReal|) :
    1 ≤ 128 * γ *
      ((16 * (w : ℝ) + 1) *
        (16 * ((Nat.clog 2 (M * m) + 8 : ℕ) : ℝ) + 1) *
        (16 * ((Nat.clog 2 M + 8 : ℕ) : ℝ) + 1)) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have hconst (z : BitString n) : f z = f (fun _ => false) := by
      have hd (a : Fin M) (u : Fin m) :
          DNF.eval z (dnfs a u) = DNF.eval (fun _ => false) (dnfs a u) := by
        rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
        refine exists_congr fun t => and_congr_right fun ht => ?_
        have hnil : t = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hw a u t ht).1)
        subst hnil; simp
      simp [hf, hd]
    have hprob_eq (p0 : I) :
        ((Cslib.BitString.bscNoise (ι := Fin n) p0).toOuterMeasure {z | f z = true}).toReal =
          if f (fun _ => false) = true then 1 else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      split_ifs with hf0
      · calc _ = ∑ x, (Cslib.BitString.bscNoise (ι := Fin n) p0 x).toReal :=
              Finset.sum_congr rfl fun z _ => by simp [hconst z, hf0]
          _ = 1 := Cslib.Probability.PMF.sum_toReal _
      · calc _ = ∑ _x : BitString n, (0 : ℝ) :=
              Finset.sum_congr rfl fun z _ => by simp [hconst z, hf0]
          _ = 0 := Finset.sum_const_zero
    rw [hprob_eq, hprob_eq] at hadv
    split_ifs at hadv <;> norm_num at hadv
  let s1 : ℕ := Nat.clog 2 (M * m) + 8
  let s2 : ℕ := Nat.clog 2 M + 8
  have hwR : (0 : ℝ) < w := by exact_mod_cast hwpos
  have hs1R : (0 : ℝ) < s1 := by dsimp [s1]; positivity
  have hs2R : (0 : ℝ) < s2 := by dsimp [s2]; positivity
  let p1 : I := ⟨1 / (16 * (w : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  let p2 : I := ⟨1 / (16 * (s1 : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  let p3 : I := ⟨1 / (16 * (s2 : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  let p : I := p1 * (p2 * p3)
  have hp_pos : 0 < (p : ℝ) := by
    dsimp [p, p1, p2, p3]; positivity
  have hp1_lt : (p1 : ℝ) < 1 := by dsimp [p1]; rw [div_lt_one (by positivity)]; linarith
  have hp2_lt : (p2 : ℝ) < 1 := by dsimp [p2]; rw [div_lt_one (by positivity)]; linarith
  have hp3_lt : (p3 : ℝ) < 1 := by dsimp [p3]; rw [div_lt_one (by positivity)]; linarith
  by_cases hbig : (p : ℝ) < 2 * γ
  · have hp_eq : (p : ℝ) =
        1 / ((16 * (w : ℝ) + 1) * (16 * (s1 : ℝ) + 1) * (16 * (s2 : ℝ) + 1)) := by
      dsimp [p, p1, p2, p3]
      rw [one_div, one_div, one_div, one_div, ← mul_inv, ← mul_inv]
      ring
    rw [hp_eq, div_lt_iff₀ (by positivity)] at hbig
    linarith
  · push Not at hbig
    let good1 (ρ₁ : PartialAssignment (Fin n)) : Prop :=
      ∀ (a : Fin M) (u : Fin m),
        DecisionTree.complexity (fun x => DNF.eval (ρ₁.fill x) (dnfs a u)) < s1
    have hfail1 : ∀ a u,
        ((iidRestrictPMF n p1).toOuterMeasure
          {ρ₁ | s1 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x) (dnfs a u)}).toReal ≤
          (1 / 2 : ℝ) ^ s1 := by
      intro a u
      refine (iid_switching_le (dnfs a u) (fun t ht => (hw a u t ht).1)
        (fun t ht => (hw a u t ht).2) p1 hp1_lt).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ s1
      dsimp [p1]
      rw [show 1 - 1 / (16 * (w : ℝ) + 1) = (16 * (w : ℝ)) / (16 * (w : ℝ) + 1) by
        field_simp; ring]
      field_simp
      linarith
    have hs1_pow : ((M * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s1 ≤ 1 / 256 := by
      have hle : ((M * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (M * m) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) (M * m)
      calc ((M * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 (M * m) + 8)
          ≤ (2 : ℝ) ^ Nat.clog 2 (M * m) * ((1 / 2 : ℝ) ^ Nat.clog 2 (M * m) * (1 / 2 : ℝ) ^ 8)
            := by
            rw [pow_add]; gcongr
        _ = (1 / 2 : ℝ) ^ 8 := by
            rw [← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
        _ = 1 / 256 := by norm_num
    have hgood1_fail : ((iidRestrictPMF n p1).toOuterMeasure {ρ₁ | ¬good1 ρ₁}).toReal ≤
      1 / 256 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      calc _ ≤ ∑ ρ₁ : PartialAssignment (Fin n), ∑ a : Fin M, ∑ u : Fin m,
              if s1 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x) (dnfs a u)
              then (iidRestrictPMF n p1 ρ₁).toReal else 0 := by
            refine Finset.sum_le_sum fun ρ₁ _ => ?_
            by_cases hρ₁ : ρ₁ ∈ {ρ₁ | ¬good1 ρ₁}
            · have hρ₁' : ¬good1 ρ₁ := hρ₁
              simp only [good1, not_forall, not_lt] at hρ₁'
              obtain ⟨a₀, u₀, hau⟩ := hρ₁'
              calc _ = if s1 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x) (dnfs a₀ u₀)
                    then (iidRestrictPMF n p1 ρ₁).toReal else 0 := by
                    split_ifs; rfl
                _ ≤ ∑ u : Fin m, if s1 ≤ DecisionTree.complexity
                      fun x => DNF.eval (ρ₁.fill x) (dnfs a₀ u)
                    then (iidRestrictPMF n p1 ρ₁).toReal else 0 :=
                    Finset.single_le_sum (f := fun u => if s1 ≤ DecisionTree.complexity
                      fun x => DNF.eval (ρ₁.fill x) (dnfs a₀ u)
                      then (iidRestrictPMF n p1 ρ₁).toReal else 0)
                      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ u₀)
                _ ≤ ∑ a : Fin M, ∑ u : Fin m, if s1 ≤ DecisionTree.complexity
                      fun x => DNF.eval (ρ₁.fill x) (dnfs a u)
                    then (iidRestrictPMF n p1 ρ₁).toReal else 0 :=
                    Finset.single_le_sum (f := fun a => ∑ u : Fin m, if s1 ≤ DecisionTree.complexity
                      fun x => DNF.eval (ρ₁.fill x) (dnfs a u)
                      then (iidRestrictPMF n p1 ρ₁).toReal else 0)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                      (Finset.mem_univ a₀)
            · simp only [hρ₁, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                split_ifs <;> positivity
        _ = ∑ a : Fin M, ∑ u : Fin m, ((iidRestrictPMF n p1).toOuterMeasure
              {ρ₁ | s1 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₁.fill x)
                (dnfs a u)}).toReal := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
        _ ≤ ∑ _a : Fin M, ∑ _u : Fin m, (1 / 2 : ℝ) ^ s1 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun u _ => hfail1 a u
        _ = ((M * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s1 := by
            simp [Nat.cast_mul]; ring
        _ ≤ 1 / 256 := hs1_pow
    let innerGate (ρ₁ : PartialAssignment (Fin n)) (a : Fin M) (y : BitString n) : Bool :=
      decide (∀ u : Fin m, DNF.eval (ρ₁.fill y) (dnfs a u) = true)
    let good2 (ρ₁ ρ₂ : PartialAssignment (Fin n)) : Prop :=
      ∀ a : Fin M, DecisionTree.complexity (fun x => innerGate ρ₁ a (ρ₂.fill x)) < s2
    have hgood2_fail : ∀ ρ₁, good1 ρ₁ →
        ((iidRestrictPMF n p2).toOuterMeasure {ρ₂ | ¬good2 ρ₁ ρ₂}).toReal ≤ 1 / 256 := by
      intro ρ₁ hρ₁
      have hfail_a : ∀ a : Fin M,
          ((iidRestrictPMF n p2).toOuterMeasure
            {ρ₂ | s2 ≤ DecisionTree.complexity fun x => innerGate ρ₁ a (ρ₂.fill x)}).toReal ≤
            (1 / 2 : ℝ) ^ s2 := by
        intro a
        have htrees : ∀ u : Fin m, ∃ t : DecisionTree (Fin n) Bool,
            (∀ y, t.eval y = !(DNF.eval (ρ₁.fill y) (dnfs a u))) ∧ t.depth < s1 := by
          intro u
          obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity
            (fun y => DNF.eval (ρ₁.fill y) (dnfs a u))
          refine ⟨t.map not, fun y => by simp [ht y],
            (by rw [DecisionTree.depth_map, hd]; exact hρ₁ a u)⟩
        choose t ht hd using htrees
        let Fa : DNF (Fin n) := (List.ofFn fun u => (t u).toDNF).flatten
        have hFa_eval : ∀ y, DNF.eval y Fa = !(innerGate ρ₁ a y) := by
          intro y
          rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
          simp only [Fa, List.mem_flatten, List.mem_ofFn, innerGate, Bool.not_eq_true',
            decide_eq_false_iff_not, not_forall, Bool.not_eq_true]
          constructor
          · rintro ⟨v, ⟨_, ⟨u, rfl⟩, hv⟩, hvy⟩
            refine ⟨u, ?_⟩
            have hev : (t u).eval y = true := by
              rw [← DecisionTree.eval_toDNF, DNF.eval_eq_true_iff]
              exact ⟨v, hv, hvy⟩
            rw [ht u y, Bool.not_eq_true'] at hev
            simp [hev]
          · rintro ⟨u, hu⟩
            have hev : DNF.eval y (t u).toDNF = true := by
              rw [DecisionTree.eval_toDNF, ht u y]
              cases hval : DNF.eval (ρ₁.fill y) (dnfs a u) <;> simp_all
            obtain ⟨v, hv, hvy⟩ := (DNF.eval_eq_true_iff _ _).1 hev
            exact ⟨v, ⟨_, ⟨u, rfl⟩, hv⟩, hvy⟩
        have hFa_len : ∀ v ∈ Fa, v.length ≤ s1 := by
          intro v hv
          obtain ⟨_, hl, hv'⟩ := List.mem_flatten.1 hv
          obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hl
          exact (DecisionTree.length_le_depth_of_mem_toDNF hv').trans (hd u).le
        have hFa_nd : ∀ v ∈ Fa, (v.map Prod.fst).Nodup := by
          intro v hv
          obtain ⟨_, hl, hv'⟩ := List.mem_flatten.1 hv
          obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hl
          exact DecisionTree.nodup_of_mem_toDNF hv'
        have hset : {ρ₂ : PartialAssignment (Fin n) |
              s2 ≤ DecisionTree.complexity fun x => innerGate ρ₁ a (ρ₂.fill x)} =
            {ρ₂ | s2 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₂.fill x) Fa} := by
          ext ρ₂
          have hcomp : (fun x => DNF.eval (ρ₂.fill x) Fa) =
              fun x => !(innerGate ρ₁ a (ρ₂.fill x)) := funext fun x => hFa_eval _
          simp only [Set.mem_ofPred_eq, hcomp, DecisionTree.complexity_not]
        rw [hset]
        refine (iid_switching_le Fa hFa_len hFa_nd p2 hp2_lt).trans ?_
        refine pow_le_pow_left₀ (by positivity) ?_ s2
        dsimp [p2]
        rw [show 1 - 1 / (16 * (s1 : ℝ) + 1) = (16 * (s1 : ℝ)) / (16 * (s1 : ℝ) + 1) by
          field_simp; ring]
        field_simp
        linarith
      have hs2_pow : (M : ℝ) * (1 / 2 : ℝ) ^ s2 ≤ 1 / 256 := by
        have hle : (M : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 M := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) M
        calc (M : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 M + 8)
            ≤ (2 : ℝ) ^ Nat.clog 2 M * ((1 / 2 : ℝ) ^ Nat.clog 2 M * (1 / 2 : ℝ) ^ 8) := by
              rw [pow_add]; gcongr
          _ = (1 / 2 : ℝ) ^ 8 := by
              rw [← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
          _ = 1 / 256 := by norm_num
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      calc _ ≤ ∑ ρ₂ : PartialAssignment (Fin n), ∑ a : Fin M,
              if s2 ≤ DecisionTree.complexity fun x => innerGate ρ₁ a (ρ₂.fill x)
              then (iidRestrictPMF n p2 ρ₂).toReal else 0 := by
            refine Finset.sum_le_sum fun ρ₂ _ => ?_
            by_cases hρ₂ : ρ₂ ∈ {ρ₂ | ¬good2 ρ₁ ρ₂}
            · have hρ₂' : ¬good2 ρ₁ ρ₂ := hρ₂
              simp only [good2, not_forall, not_lt] at hρ₂'
              obtain ⟨a₀, ha₀⟩ := hρ₂'
              exact (Finset.single_le_sum (f := fun a => if s2 ≤ DecisionTree.complexity
                fun x => innerGate ρ₁ a (ρ₂.fill x) then (iidRestrictPMF n p2 ρ₂).toReal else 0)
                (fun _ _ => by split_ifs <;> positivity)
                (Finset.mem_univ a₀)).trans_eq'
                (by simp only [hρ₂, ha₀, ↓reduceIte])
            · simp only [hρ₂, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ = ∑ a : Fin M, ((iidRestrictPMF n p2).toOuterMeasure
              {ρ₂ | s2 ≤ DecisionTree.complexity fun x => innerGate ρ₁ a (ρ₂.fill x)}).toReal := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun ρ₂ _ => ?_
            simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
        _ ≤ ∑ _a : Fin M, (1 / 2 : ℝ) ^ s2 := Finset.sum_le_sum fun a _ => hfail_a a
        _ = (M : ℝ) * (1 / 2 : ℝ) ^ s2 := by simp
        _ ≤ 1 / 256 := hs2_pow
    have hfail3 : ∀ ρ₁ ρ₂, good2 ρ₁ ρ₂ →
        ((iidRestrictPMF n p3).toOuterMeasure
          {ρ₃ | 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))}).toReal ≤
          1 / 256 := by
      intro ρ₁ ρ₂ hρ₂
      have htrees : ∀ a : Fin M, ∃ t : DecisionTree (Fin n) Bool,
          (∀ y, t.eval y = innerGate ρ₁ a (ρ₂.fill y)) ∧ t.depth < s2 := by
        intro a
        obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity
          (fun y => innerGate ρ₁ a (ρ₂.fill y))
        exact ⟨t, ht, hd ▸ hρ₂ a⟩
      choose t ht hd using htrees
      let F2 : DNF (Fin n) := (List.ofFn fun a => (t a).toDNF).flatten
      have hF2_eval : ∀ y, DNF.eval y F2 = f (ρ₁.fill (ρ₂.fill y)) := by
        intro y
        rw [hf, Bool.eq_iff_iff, decide_eq_true_iff, DNF.eval_eq_true_iff]
        simp only [F2, List.mem_flatten, List.mem_ofFn]
        constructor
        · rintro ⟨v, ⟨_, ⟨a, rfl⟩, hv⟩, hvy⟩
          have hev : (t a).eval y = true := by
            rw [← DecisionTree.eval_toDNF, DNF.eval_eq_true_iff]
            exact ⟨v, hv, hvy⟩
          rw [ht a y] at hev
          exact ⟨a, by simpa [innerGate] using hev⟩
        · rintro ⟨a, ha⟩
          have hev : DNF.eval y (t a).toDNF = true := by
            rw [DecisionTree.eval_toDNF, ht a y]
            simpa [innerGate] using ha
          obtain ⟨v, hv, hvy⟩ := (DNF.eval_eq_true_iff _ _).1 hev
          exact ⟨v, ⟨_, ⟨a, rfl⟩, hv⟩, hvy⟩
      have hF2_len : ∀ v ∈ F2, v.length ≤ s2 := by
        intro v hv
        obtain ⟨_, hl, hv'⟩ := List.mem_flatten.1 hv
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hl
        exact (DecisionTree.length_le_depth_of_mem_toDNF hv').trans (hd a).le
      have hF2_nd : ∀ v ∈ F2, (v.map Prod.fst).Nodup := by
        intro v hv
        obtain ⟨_, hl, hv'⟩ := List.mem_flatten.1 hv
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hl
        exact DecisionTree.nodup_of_mem_toDNF hv'
      have hset : {ρ₃ : PartialAssignment (Fin n) |
            8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))} =
          {ρ₃ | 8 ≤ DecisionTree.complexity fun x => DNF.eval (ρ₃.fill x) F2} := by
        ext ρ₃; simp [hF2_eval]
      rw [hset]
      have hbase : 8 * (p3 : ℝ) * (s2 : ℝ) / (1 - (p3 : ℝ)) ≤ (1 / 2 : ℝ) := by
        dsimp [p3]
        rw [show 1 - 1 / (16 * (s2 : ℝ) + 1) = (16 * (s2 : ℝ)) / (16 * (s2 : ℝ) + 1) by
          field_simp; ring]
        field_simp
        linarith
      exact ((iid_switching_le F2 hF2_len hF2_nd p3 hp3_lt).trans
        (pow_le_pow_left₀ (by positivity) hbase 8)).trans (by norm_num)
    have hfail_tot : ((iidRestrictPMF n p).toOuterMeasure
        {ρ | 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x)}).toReal ≤ 3 / 256 := by
      have hcomp23 := iidRestrictPMF_bind_compose n p2 p3
      have hcomp123 := iidRestrictPMF_bind_compose n p1 (p2 * p3)
      have hsplit23 (g : PartialAssignment (Fin n) → ℝ) :
          (∑ ρ23 : PartialAssignment (Fin n),
            (iidRestrictPMF n (p2 * p3) ρ23).toReal * g ρ23) =
          ∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
            ∑ ρ₃ : PartialAssignment (Fin n), (iidRestrictPMF n p3 ρ₃).toReal *
              g (composeAssign ρ₂ ρ₃) := by
        rw [← hcomp23]
        simp only [pmf_bind_apply_toReal, pmf_map_apply_toReal]
        have hm (ρ23 : PartialAssignment (Fin n)) :
            (∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
              ∑ ρ₃ : PartialAssignment (Fin n),
                (if ρ23 = composeAssign ρ₂ ρ₃
                then (iidRestrictPMF n p3 ρ₃).toReal else 0)) * g ρ23 =
            ∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
              ∑ ρ₃ : PartialAssignment (Fin n),
                if ρ23 = composeAssign ρ₂ ρ₃
                then (iidRestrictPMF n p3 ρ₃).toReal * g (composeAssign ρ₂ ρ₃) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ₂ _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun ρ₃ _ => ?_
          split_ifs with hρ
          · subst hρ; rfl
          · simp
        simp_rw [hm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ₂ _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ρ₃ _ => by simp
      have hsplit123 :
          ((iidRestrictPMF n (p1 * (p2 * p3))).toOuterMeasure
            {ρ | 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x)}).toReal =
          ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
            ∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
              ∑ ρ₃ : PartialAssignment (Fin n),
                if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))
                then (iidRestrictPMF n p3 ρ₃).toReal else 0 := by
        rw [← hcomp123, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        simp only [pmf_bind_apply_toReal, pmf_map_apply_toReal, Set.mem_ofPred_eq]
        have hm (ρ : PartialAssignment (Fin n)) :
            (if 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x) then
              ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
                ∑ ρ23 : PartialAssignment (Fin n),
                  if ρ = composeAssign ρ₁ ρ23
                  then (iidRestrictPMF n (p2 * p3) ρ23).toReal else 0
            else 0) =
            ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
              ∑ ρ23 : PartialAssignment (Fin n),
                if ρ = composeAssign ρ₁ ρ23 then
                  (iidRestrictPMF n (p2 * p3) ρ23).toReal *
                    (if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ23.fill x)) then 1 else 0)
                else 0 := by
          split_ifs with h
          · refine Finset.sum_congr rfl fun ρ₁ _ => congrArg _ ?_
            refine Finset.sum_congr rfl fun ρ23 _ => ?_
            by_cases hρ : ρ = composeAssign ρ₁ ρ23
            · have hf_eq : (fun x => f (ρ.fill x)) = (fun x => f (ρ₁.fill (ρ23.fill x))) :=
                funext fun x => by rw [hρ, fill_composeAssign]
              simp only [hρ, ↓reduceIte]
              rw [← hf_eq]
              simp only [h, ↓reduceIte, mul_one]
            · simp only [hρ, ↓reduceIte]
          · refine (Finset.sum_eq_zero fun ρ₁ _ => mul_eq_zero.2 (Or.inr
              (Finset.sum_eq_zero fun ρ23 _ => ?_))).symm
            by_cases hρ : ρ = composeAssign ρ₁ ρ23
            · have hf_eq : (fun x => f (ρ.fill x)) = (fun x => f (ρ₁.fill (ρ23.fill x))) :=
                funext fun x => by rw [hρ, fill_composeAssign]
              simp only [hρ, ↓reduceIte]
              rw [← hf_eq]
              simp only [h, ↓reduceIte, mul_zero]
            · simp only [hρ, ↓reduceIte]
        calc _ = ∑ ρ : PartialAssignment (Fin n), ∑ ρ₁ : PartialAssignment (Fin n),
              (iidRestrictPMF n p1 ρ₁).toReal * ∑ ρ23 : PartialAssignment (Fin n),
                if ρ = composeAssign ρ₁ ρ23 then
                  (iidRestrictPMF n (p2 * p3) ρ23).toReal *
                    (if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ23.fill x)) then 1 else 0)
                else 0 := Finset.sum_congr rfl fun ρ _ => hm ρ
          _ = ∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
                ∑ ρ23 : PartialAssignment (Fin n), (iidRestrictPMF n (p2 * p3) ρ23).toReal *
                  (if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ23.fill x)) then 1 else 0)
                    := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ρ₁ _ => ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun ρ23 _ => by simp
          _ = _ := by
              refine Finset.sum_congr rfl fun ρ₁ _ => congrArg _ ?_
              rw [hsplit23 (fun ρ23 =>
                if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ23.fill x)) then 1 else 0)]
              refine Finset.sum_congr rfl fun ρ₂ _ => congrArg _ ?_
              refine Finset.sum_congr rfl fun ρ₃ _ => by
                simp only [fill_composeAssign]; split_ifs <;> simp
      change ((iidRestrictPMF n (p1 * (p2 * p3))).toOuterMeasure
        {ρ | 8 ≤ DecisionTree.complexity fun x => f (ρ.fill x)}).toReal ≤ 3 / 256
      rw [hsplit123]
      have hinner (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : good1 ρ₁) :
          (∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
            ∑ ρ₃ : PartialAssignment (Fin n),
              if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))
              then (iidRestrictPMF n p3 ρ₃).toReal else 0) ≤ 2 / 256 := by
        have hle : (∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
            ∑ ρ₃ : PartialAssignment (Fin n),
              if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))
              then (iidRestrictPMF n p3 ρ₃).toReal else 0) ≤
            (∑ ρ₂ : PartialAssignment (Fin n),
              if ¬good2 ρ₁ ρ₂ then (iidRestrictPMF n p2 ρ₂).toReal else 0) +
            (∑ ρ₂ : PartialAssignment (Fin n),
              (iidRestrictPMF n p2 ρ₂).toReal * (1 / 256 : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ρ₂ _ => ?_
          by_cases hg2 : good2 ρ₁ ρ₂
          · simp only [hg2, not_true_eq_false, ↓reduceIte, zero_add]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hf3 := hfail3 ρ₁ ρ₂ hg2
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hf3
            convert hf3
          · simp only [hg2, not_false_eq_true, ↓reduceIte]
            have hsum3 : (∑ ρ₃ : PartialAssignment (Fin n),
                if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))
                then (iidRestrictPMF n p3 ρ₃).toReal else 0) ≤ 1 := by
              calc _ ≤ ∑ ρ₃, (iidRestrictPMF n p3 ρ₃).toReal :=
                    Finset.sum_le_sum fun ρ₃ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
                _ = 1 := Cslib.Probability.PMF.sum_toReal _
            nlinarith [ENNReal.toReal_nonneg (a := iidRestrictPMF n p2 ρ₂)]
        refine hle.trans ?_
        have hgood2' : (∑ ρ₂ : PartialAssignment (Fin n),
            if ¬good2 ρ₁ ρ₂ then (iidRestrictPMF n p2 ρ₂).toReal else 0) ≤ 1 / 256 := by
          have hg2 := hgood2_fail ρ₁ hρ₁
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hg2
          convert hg2
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        linarith
      have houter : (∑ ρ₁ : PartialAssignment (Fin n), (iidRestrictPMF n p1 ρ₁).toReal *
          ∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
            ∑ ρ₃ : PartialAssignment (Fin n),
              if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))
              then (iidRestrictPMF n p3 ρ₃).toReal else 0) ≤
          (∑ ρ₁ : PartialAssignment (Fin n),
            if ¬good1 ρ₁ then (iidRestrictPMF n p1 ρ₁).toReal else 0) +
          (∑ ρ₁ : PartialAssignment (Fin n),
            (iidRestrictPMF n p1 ρ₁).toReal * (2 / 256 : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ρ₁ _ => ?_
        by_cases hg1 : good1 ρ₁
        · simp only [hg1, not_true_eq_false, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hinner ρ₁ hg1) ENNReal.toReal_nonneg
        · simp only [hg1, not_false_eq_true, ↓reduceIte]
          have hsum23 : (∑ ρ₂ : PartialAssignment (Fin n), (iidRestrictPMF n p2 ρ₂).toReal *
              ∑ ρ₃ : PartialAssignment (Fin n),
                if 8 ≤ DecisionTree.complexity fun x => f (ρ₁.fill (ρ₂.fill (ρ₃.fill x)))
                then (iidRestrictPMF n p3 ρ₃).toReal else 0) ≤ 1 := by
            calc _ ≤ ∑ ρ₂, (iidRestrictPMF n p2 ρ₂).toReal *
                  ∑ ρ₃, (iidRestrictPMF n p3 ρ₃).toReal := by
                  refine Finset.sum_le_sum fun ρ₂ _ => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun ρ₃ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg])
                    ENNReal.toReal_nonneg
              _ = 1 := by
                  simp_rw [Cslib.Probability.PMF.sum_toReal, mul_one]
                  exact Cslib.Probability.PMF.sum_toReal _
          nlinarith [ENNReal.toReal_nonneg (a := iidRestrictPMF n p1 ρ₁)]
      refine houter.trans ?_
      have hgood1' : (∑ ρ₁ : PartialAssignment (Fin n),
          if ¬good1 ρ₁ then (iidRestrictPMF n p1 ρ₁).toReal else 0) ≤ 1 / 256 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hgood1_fail
        convert hgood1_fail
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      linarith
    have hcoin := coin_distinguish_le_of_iidRestrict f p hp_pos hγ0.le hbig hfail_tot
    have hgap : (1 / 4 : ℝ) ≤ 3 / 256 + 8 * (γ / (p : ℝ)) := hadv.trans hcoin
    have hp_eq : (p : ℝ) =
        1 / ((16 * (w : ℝ) + 1) * (16 * (s1 : ℝ) + 1) * (16 * (s2 : ℝ) + 1)) := by
      dsimp [p, p1, p2, p3]
      rw [one_div, one_div, one_div, one_div, ← mul_inv, ← mul_inv]
      ring
    rw [hp_eq, div_div_eq_mul_div, div_one] at hgap
    linarith

end CslibFrontier.Computability.DecisionTree
