/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-Biased Talagrand Inequality and Friedgut–Kalai Sharp Threshold Theorem

This module proves the `p`-biased Talagrand variance inequality and the Friedgut–Kalai sharp
threshold theorem for transitive-symmetric monotone Boolean functions unconditionally under
standard Lean axioms, by reducing `p`-biased product measures to the uniform Talagrand inequality
(`Cslib.BitString.expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log`) via an explicit
dyadic monotone coupling of total influence at most `2`, followed by density of dyadic rationals
and Margulis–Russo integration.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib.BitString Real Set
open scoped BigOperators

/-! ### `p`-Biased Influence and Dyadic Coupling -/

section PBiasedTalagrand

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `p`-biased influence of coordinate `i` on a Boolean function `f : (ι → Bool) → Bool`. -/
@[expose] def pInfluence (p : ℝ) (i : ι) (f : (ι → Bool) → Bool) : ℝ :=
  bernoulliAverage p fun x =>
    if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0

theorem pInfluence_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ι) (f : (ι → Bool) → Bool) :
    0 ≤ pInfluence p i f := by
  have h0 : (0 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (0 : ℝ)) :=
    (bernoulliAverage_const p 0).symm
  rw [pInfluence]
  conv_lhs => rw [h0]
  exact bernoulliAverage_mono hp0 hp1 fun x => by split_ifs <;> norm_num

theorem pInfluence_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ι) (f : (ι → Bool) → Bool) :
    pInfluence p i f ≤ 1 := by
  have h1 : (1 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (1 : ℝ)) :=
    (bernoulliAverage_const p 1).symm
  rw [pInfluence]
  conv_rhs => rw [h1]
  exact bernoulliAverage_mono hp0 hp1 fun x => by split_ifs <;> norm_num

private theorem continuous_bernoulliAverage (g : (ι → Bool) → ℝ) :
    Continuous fun p : ℝ => bernoulliAverage p g := by
  unfold bernoulliAverage bernoulliWeight
  have hprod : ∀ x : ι → Bool, ∀ s : Finset ι,
      Continuous fun p : ℝ => ∏ i ∈ s, if x i = true then p else 1 - p := by
    intro x s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
    | @insert a s ha ih =>
      have hfac : Continuous fun p : ℝ => if x a = true then p else 1 - p := by
        cases x a
        · exact ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub continuous_id).congr
            fun p => by simp
        · exact continuous_id.congr fun p => by simp
      exact (hfac.mul ih).congr fun p => by simp [Finset.prod_insert ha]
  have hsum : ∀ t : Finset (ι → Bool),
      Continuous fun p : ℝ =>
        ∑ x ∈ t, (∏ i : ι, if x i = true then p else 1 - p) * g x := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
    | @insert a t ha ih =>
      exact (((hprod a Finset.univ).mul (continuous_const : Continuous fun _ : ℝ => g a)).add
        ih).congr fun p => by simp [Finset.sum_insert ha]
  exact hsum Finset.univ

theorem pInfluence_continuous (i : ι) (f : (ι → Bool) → Bool) :
    Continuous fun p : ℝ => pInfluence p i f :=
  continuous_bernoulliAverage _

theorem pInfluence_apply_of_mem_aut {f : (ι → Bool) → Bool} {σ : Equiv.Perm ι}
    (hσ : σ ∈ aut f) (p : ℝ) (i : ι) :
    pInfluence p (σ i) f = pInfluence p i f := by
  unfold pInfluence
  have hperm := bernoulliAverage_reindex σ.symm p (fun x =>
    if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0)
  rw [← hperm]
  congr 1
  ext x
  have hupd : ∀ b : Bool,
      f (Function.update (fun j => x (σ j)) i b) = f (Function.update x (σ i) b) := by
    intro b
    have h1 : Function.update (fun j => x (σ j)) i b =
      fun j => Function.update x (σ i) b (σ j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have hσj : σ j ≠ σ i := fun h => hj (σ.injective h)
        simp [hj, hσj]
    rw [h1]
    exact (mem_aut.mp hσ) (Function.update x (σ i) b)
  simp only [Equiv.symm_symm, hupd true, hupd false]

/-- Dyadic coupling `φ_{k, a} : (Fin k → Bool) → Bool` representing a Bernoulli random variable
with parameter `a / 2^k` and total uniform influence at most `2`. -/
private def dyadicCoupling : (k : ℕ) → ℕ → (Fin k → Bool) → Bool
  | 0, a, _ => decide (1 ≤ a)
  | k + 1, a, x =>
    if a ≤ 2 ^ k then
      x 0 && dyadicCoupling k a (Fin.tail x)
    else
      x 0 || dyadicCoupling k (a - 2 ^ k) (Fin.tail x)

private theorem expect_bitVal_dyadicCoupling : ∀ (k a : ℕ), a ≤ 2 ^ k →
    𝔼 x : Fin k → Bool, bitVal ℝ (dyadicCoupling k a x) = (a : ℝ) / ((2 : ℝ) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have ha01 : a = 0 ∨ a = 1 := by simp at ha; omega
    rcases ha01 with rfl | rfl <;> simp [dyadicCoupling, bitVal]
  | succ k ih =>
    intro a ha
    have havg : ∀ g : (Fin (k + 1) → Bool) → ℝ,
        𝔼 x : Fin (k + 1) → Bool, g x =
          (1 / 2 : ℝ) * (𝔼 y : Fin k → Bool, g (Fin.cons false y)) +
          (1 / 2 : ℝ) * (𝔼 y : Fin k → Bool, g (Fin.cons true y)) := by
      intro g
      rw [← bernoulliAverage_one_half, bernoulliAverage_cons, bernoulliAverage_one_half,
        bernoulliAverage_one_half]
      ring
    rw [havg]
    by_cases hle : a ≤ 2 ^ k
    · have h0 : ∀ y : Fin k → Bool,
          bitVal ℝ (dyadicCoupling (k + 1) a (Fin.cons false y)) = 0 := fun y => by
        simp [dyadicCoupling, hle, bitVal]
      have h1 : ∀ y : Fin k → Bool,
          bitVal ℝ (dyadicCoupling (k + 1) a (Fin.cons true y)) =
            bitVal ℝ (dyadicCoupling k a y) := fun y => by
        simp [dyadicCoupling, hle]
      simp_rw [h0, h1, Finset.expect_const_zero, mul_zero, zero_add, ih a hle, pow_succ]
      ring
    · push Not at hle
      have hsub_le : a - 2 ^ k ≤ 2 ^ k := by rw [pow_succ] at ha; omega
      have h0 : ∀ y : Fin k → Bool,
          bitVal ℝ (dyadicCoupling (k + 1) a (Fin.cons false y)) =
            bitVal ℝ (dyadicCoupling k (a - 2 ^ k) y) := fun y => by
        simp [dyadicCoupling, not_le.mpr hle]
      have h1 : ∀ y : Fin k → Bool,
          bitVal ℝ (dyadicCoupling (k + 1) a (Fin.cons true y)) = 1 := fun y => by
        simp [dyadicCoupling, not_le.mpr hle, bitVal]
      simp_rw [h0, h1, ih (a -
        2 ^ k) hsub_le, Finset.expect_const (by simp : (Finset.univ : Finset (Fin k →
          Bool)).Nonempty)]
      have hsub_cast : ((a - 2 ^ k : ℕ) : ℝ) = (a : ℝ) - (2 : ℝ) ^ k := by
        rw [Nat.cast_sub hle.le, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsub_cast, pow_succ]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
      ring

private theorem sum_influence_dyadicCoupling_le_two : ∀ (k a : ℕ), a ≤ 2 ^ k →
    ∑ j : Fin k, influence j (fun x => signVal (dyadicCoupling k a x)) ≤ 2 := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    rw [Fin.sum_univ_succ]
    have h0_le : influence (0 : Fin (k + 1)) (fun x => signVal (dyadicCoupling (k + 1) a x)) ≤
      1 := by
      rw [influence_signVal]
      refine (Finset.expect_le_expect fun x _ => ?_).trans_eq
        (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
      split_ifs <;> norm_num
    have htail_inf : ∀ j : Fin k,
        influence j.succ (fun x => signVal (dyadicCoupling (k + 1) a x)) =
          (1 / 2 : ℝ) * influence j (fun y => signVal (dyadicCoupling k
            (if a ≤ 2 ^ k then a else a - 2 ^ k) y)) := by
      intro j
      rw [influence_signVal, influence_signVal, ← bernoulliAverage_one_half, bernoulliAverage_cons,
        bernoulliAverage_one_half, bernoulliAverage_one_half]
      have hupd_cons : ∀ (b : Bool) (y : Fin k → Bool),
          Function.update (Fin.cons (α := fun _ => Bool) b y) j.succ
              (!((Fin.cons (α := fun _ => Bool) b y) j.succ)) =
            Fin.cons b (Function.update y j (!(y j))) := by
        intro b y; ext r; cases r using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        | succ r' => by_cases hr : r' = j <;> simp [hr]
      by_cases hle : a ≤ 2 ^ k
      · have hf : ∀ y : Fin k → Bool,
            dyadicCoupling (k + 1) a
                (Function.update (Fin.cons (α := fun _ => Bool) false y) j.succ
                  (!((Fin.cons (α := fun _ => Bool) false y) j.succ))) =
              dyadicCoupling (k + 1) a (Fin.cons false y) := fun y => by
          rw [hupd_cons false y]; simp [dyadicCoupling, hle]
        have ht : ∀ y : Fin k → Bool,
            (if dyadicCoupling (k + 1) a
                (Function.update (Fin.cons (α := fun _ => Bool) true y) j.succ
                  (!((Fin.cons (α := fun _ => Bool) true y) j.succ))) =
              dyadicCoupling (k + 1) a (Fin.cons true y) then (0 : ℝ) else 1) =
            (if dyadicCoupling k a (Function.update y j (!(y j))) =
              dyadicCoupling k a y then (0 : ℝ) else 1) := fun y => by
          rw [hupd_cons true y]; simp [dyadicCoupling, hle]
        simp only [hf, ↓reduceIte, Finset.expect_const_zero, mul_zero, zero_add, ht, hle]
      · have ht : ∀ y : Fin k → Bool,
            dyadicCoupling (k + 1) a
                (Function.update (Fin.cons (α := fun _ => Bool) true y) j.succ
                  (!((Fin.cons (α := fun _ => Bool) true y) j.succ))) =
              dyadicCoupling (k + 1) a (Fin.cons true y) := fun y => by
          rw [hupd_cons true y]; simp [dyadicCoupling, hle]
        have hf : ∀ y : Fin k → Bool,
            (if dyadicCoupling (k + 1) a
                (Function.update (Fin.cons (α := fun _ => Bool) false y) j.succ
                  (!((Fin.cons (α := fun _ => Bool) false y) j.succ))) =
              dyadicCoupling (k + 1) a (Fin.cons false y) then (0 : ℝ) else 1) =
            (if dyadicCoupling k (a - 2 ^ k) (Function.update y j (!(y j))) =
              dyadicCoupling k (a - 2 ^ k) y then (0 : ℝ) else 1) := fun y => by
          rw [hupd_cons false y]; simp [dyadicCoupling, hle]
        simp only [ht, ↓reduceIte, Finset.expect_const_zero, mul_zero, add_zero, hf, hle]
        ring
    simp_rw [htail_inf, ← Finset.mul_sum]
    have ha' : (if a ≤ 2 ^ k then a else a - 2 ^ k) ≤ 2 ^ k := by
      split_ifs with hle
      · exact hle
      · rw [pow_succ] at ha; omega
    have hih := ih (if a ≤ 2 ^ k then a else a - 2 ^ k) ha'
    linarith

/-- Uniform expectation of `g (fun i => dyadicCoupling k a (x i))` equals
`bernoulliAverage (a / 2^k) g`. -/
private theorem expect_comp_dyadicCoupling (k a : ℕ) (ha : a ≤ 2 ^ k) (g : (ι → Bool) → ℝ) :
    𝔼 x : ι × Fin k → Bool, g (fun i => dyadicCoupling k a (fun j => x (i, j))) =
      bernoulliAverage ((a : ℝ) / ((2 : ℝ) ^ k)) g := by
  -- Use `Equiv.curry` to view `ι × Fin k → Bool` as `ι → (Fin k → Bool)` and expand
  -- `bernoulliAverage`.
  have hcur : 𝔼 x : ι × Fin k → Bool, g (fun i => dyadicCoupling k a (fun j => x (i, j))) =
      𝔼 y : ι → Fin k → Bool, g (fun i => dyadicCoupling k a (y i)) := by
    refine Fintype.expect_equiv (Equiv.curry ι (Fin k) Bool) _ _ fun _ => rfl
  rw [hcur, bernoulliAverage]
  -- Group by the output vector `b : ι → Bool`.
  have hpart : ∀ y : ι → Fin k → Bool,
      g (fun i => dyadicCoupling k a (y i)) =
        ∑ b : ι → Bool, g b * ∏ i : ι, (if dyadicCoupling k a (y i) = b i then (1 : ℝ) else 0) := by
    intro y
    rw [Finset.sum_eq_single (fun i => dyadicCoupling k a (y i))]
    · simp
    · intro b _ hb
      have ⟨i, hi⟩ : ∃ i, dyadicCoupling k a (y i) ≠ b i := by
        by_contra hall; push Not at hall; exact hb (funext hall).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hpart, Finset.expect_sum_comm, ← Finset.mul_expect]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  congr 1
  -- Product of expectations over independent coordinates `i : ι`.
  have hprod_exp : 𝔼 y : ι → Fin k → Bool,
      (∏ i : ι, if dyadicCoupling k a (y i) = b i then (1 : ℝ) else 0) =
      ∏ i : ι, 𝔼 z : Fin k → Bool, if dyadicCoupling k a z = b i then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp_rw [Fintype.expect_eq_sum_div_card]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow, Fintype.prod_sum]
  rw [hprod_exp, bernoulliWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : b i
  · have hcomp : ∀ z : Fin k → Bool,
        (if dyadicCoupling k a z = false then (1 : ℝ) else 0) =
          1 - bitVal ℝ (dyadicCoupling k a z) := fun z => by
      cases dyadicCoupling k a z <;> simp [bitVal]
    simp_rw [hcomp]
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
      expect_bitVal_dyadicCoupling k a ha]
    simp
  · have hcomp : ∀ z : Fin k → Bool,
        (if dyadicCoupling k a z = true then (1 : ℝ) else 0) =
          bitVal ℝ (dyadicCoupling k a z) := fun z => by
      cases dyadicCoupling k a z <;> simp [bitVal]
    simp_rw [hcomp, expect_bitVal_dyadicCoupling k a ha]
    simp

/-- Influence of coordinate `(i, j)` in the dyadically coupled function equals the product of
influences `I_j(φ_{k,a}) * pInfluence (a/2^k) i f`. -/
private theorem influence_comp_dyadicCoupling (k a : ℕ) (ha : a ≤ 2 ^ k)
    (f : (ι → Bool) → Bool) (i : ι) (j : Fin k) :
    influence (i, j) (fun x : ι × Fin k → Bool =>
        signVal (f (fun r => dyadicCoupling k a (fun t => x (r, t))))) =
      influence j (fun z => signVal (dyadicCoupling k a z)) *
        pInfluence ((a : ℝ) / ((2 : ℝ) ^ k)) i f := by
  let φ := dyadicCoupling k a
  rw [influence_signVal, influence_signVal]
  -- Curry `ι × Fin k → Bool` into `(Fin k → Bool) × ({r : ι // r ≠ i} → Fin k → Bool)`.
  let e : (ι × Fin k → Bool) ≃ (Fin k → Bool) × ({r : ι // r ≠ i} → Fin k → Bool) :=
    { toFun := fun x => (fun t => x (i, t), fun r t => x (r.1, t))
      invFun := fun p rt => if h : rt.1 = i then p.1 rt.2 else p.2 ⟨rt.1, h⟩ rt.2
      left_inv := fun x => by
        ext ⟨r, t⟩; by_cases h : r = i
        · subst h; simp
        · simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i r t; simp [r.2] }
  have hexp : 𝔼 x : ι × Fin k → Bool,
        (if f (fun r => φ (fun t => Function.update x (i, j) (!(x (i, j))) (r, t))) =
            f (fun r => φ (fun t => x (r, t))) then (0 : ℝ) else 1) =
      𝔼 p : (Fin k → Bool) × ({r : ι // r ≠ i} → Fin k → Bool),
        (if φ (Function.update p.1 j (!(p.1 j))) = φ p.1 then (0 : ℝ) else 1) *
        (if f (Function.update (fun r => if h : r = i then false else φ (p.2 ⟨r, h⟩)) i true) ≠
            f (Function.update (fun r => if h : r = i then false else φ (p.2 ⟨r, h⟩)) i false)
          then (1 : ℝ) else 0) := by
    refine Fintype.expect_equiv e _ _ fun x => ?_
    set y : ι → Bool := fun r => φ (fun t => x (r, t))
    set y' : ι → Bool := fun r => φ (fun t => Function.update x (i, j) (!(x (i, j))) (r, t))
    have hy'_eq : y' =
      Function.update y i (φ (Function.update (fun t => x (i, t)) j (!(x (i, j))))) := by
      ext r
      by_cases hr : r = i
      · subst hr
        simp only [y', Function.update_self]
        congr 1; ext t
        by_cases ht : t = j
        · subst ht; simp
        · have hne : (r, t) ≠ (r, j) := fun h => ht (congrArg Prod.snd h)
          simp [ht, hne]
      · simp only [y', y, Function.update_of_ne hr]
        congr 1; ext t
        have hne : (r, t) ≠ (i, j) := fun h => hr (congrArg Prod.fst h)
        simp [hne]
    have hupd_base : ∀ b : Bool,
        Function.update (fun r => if h : r = i then false else φ ((e x).2 ⟨r, h⟩)) i b =
          Function.update y i b := by
      intro b; ext r
      by_cases hr : r = i
      · subst hr; simp
      · simp [e, y, hr]
    rw [hy'_eq, hupd_base true, hupd_base false]
    have hφ1 : (e x).1 = fun t => x (i, t) := rfl
    rw [hφ1]
    cases hb1 : φ (fun t => x (i, t)) <;>
      cases hb2 : φ (Function.update (fun t => x (i, t)) j (!(x (i, j))))
    · have : y = Function.update y i false := by
        ext r; by_cases hr : r = i
        · subst hr; simp [y, hb1]
        · rw [Function.update_of_ne hr]
      simp [← this]
    · have : y = Function.update y i false := by
        ext r; by_cases hr : r = i
        · subst hr; simp [y, hb1]
        · rw [Function.update_of_ne hr]
      rw [this]; by_cases hEq : f (Function.update y i true) = f (Function.update y i false) <;>
        simp [hEq]
    · have : y = Function.update y i true := by
        ext r; by_cases hr : r = i
        · subst hr; simp [y, hb1]
        · rw [Function.update_of_ne hr]
      rw [this]
      by_cases hEq : f (Function.update y i true) = f (Function.update y i false)
      · simp [hEq]
      · simp [hEq, Ne.symm hEq]
    · have : y = Function.update y i true := by
        ext r; by_cases hr : r = i
        · subst hr; simp [y, hb1]
        · rw [Function.update_of_ne hr]
      simp [← this]
  rw [hexp]
  -- Split the product expectation on `(Fin k → Bool) × ({r // r ≠ i} → Fin k → Bool)`.
  have hprod :
      𝔼 p : (Fin k → Bool) × ({r : ι // r ≠ i} → Fin k → Bool),
        (if φ (Function.update p.1 j !p.1 j) = φ p.1 then (0 : ℝ) else 1) *
        (if f (Function.update (fun r => if h : r = i then false else φ (p.2 ⟨r, h⟩)) i true) ≠
            f (Function.update (fun r => if h : r = i then false else φ (p.2 ⟨r, h⟩)) i false)
          then (1 : ℝ) else 0) =
      (𝔼 z : Fin k → Bool, if φ (Function.update z j !z j) = φ z then (0 : ℝ) else 1) *
      (𝔼 w : {r : ι // r ≠ i} → Fin k → Bool,
        if f (Function.update (fun r => if h : r = i then false else φ (w ⟨r, h⟩)) i true) ≠
           f (Function.update (fun r => if h : r = i then false else φ (w ⟨r, h⟩)) i false)
        then (1 : ℝ) else 0) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
      div_mul_div_comm]
    congr 1
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
  rw [hprod]
  congr 1
  -- The second factor does not depend on coordinate `i`, so it equals `pInfluence (a/2^k) i f`.
  have hsecond : 𝔼 w : {r : ι // r ≠ i} → Fin k → Bool,
        (if f (Function.update (fun r => if h : r = i then false else φ (w ⟨r, h⟩)) i true) ≠
            f (Function.update (fun r => if h : r = i then false else φ (w ⟨r, h⟩)) i false)
          then (1 : ℝ) else 0) =
      𝔼 x : ι × Fin k → Bool,
        (if f (Function.update (fun r => φ (fun t => x (r, t))) i true) ≠
            f (Function.update (fun r => φ (fun t => x (r, t))) i false)
          then (1 : ℝ) else 0) := by
    have hrhs : 𝔼 x : ι × Fin k → Bool,
        (if f (Function.update (fun r => φ (fun t => x (r, t))) i true) ≠
            f (Function.update (fun r => φ (fun t => x (r, t))) i false)
          then (1 : ℝ) else 0) =
        𝔼 p : (Fin k → Bool) × ({r : ι // r ≠ i} → Fin k → Bool),
          (if f (Function.update (fun r => if h : r = i then false else φ (p.2 ⟨r, h⟩)) i true) ≠
              f (Function.update (fun r => if h : r = i then false else φ (p.2 ⟨r, h⟩)) i false)
            then (1 : ℝ) else 0) := by
      refine Fintype.expect_equiv e _ _ fun x => ?_
      have hupd : ∀ b : Bool,
          Function.update (fun r => if h : r = i then false else φ ((e x).2 ⟨r, h⟩)) i b =
            Function.update (fun r => φ (fun t => x (r, t))) i b := by
        intro b; ext r; by_cases hr : r = i
        · subst hr; simp
        · simp [e, hr]
      simp only [hupd true, hupd false]
    rw [hrhs, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
      Nat.cast_mul, Fintype.sum_prod_type]
    have hsum_eq :
        ∑ a : Fin k → Bool, ∑ w : {r : ι // r ≠ i} → Fin k → Bool,
          (if f (Function.update
                (fun r => if h : r = i then false else φ ((a, w).2 ⟨r, h⟩)) i true) ≠
              f (Function.update
                (fun r => if h : r = i then false else φ ((a, w).2 ⟨r, h⟩)) i false)
            then (1 : ℝ) else 0) =
        (Fintype.card (Fin k → Bool) : ℝ) *
          ∑ w : {r : ι // r ≠ i} → Fin k → Bool,
            (if f (Function.update (fun r => if h : r = i then false else φ (w ⟨r, h⟩)) i true) ≠
                f (Function.update (fun r => if h : r = i then false else φ (w ⟨r, h⟩)) i false)
              then (1 : ℝ) else 0) := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    rw [hsum_eq]
    have hpos : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  rw [hsecond]
  exact expect_comp_dyadicCoupling k a ha fun y =>
    if f (Function.update y i true) ≠ f (Function.update y i false) then (1 : ℝ) else 0

/-- Helper: `t / (1 + log (t⁻¹))` is nondecreasing on `[0, 1]` and submultiplicative in a factor
`c ∈ [0, 1]`. -/
private theorem mul_div_one_add_log_inv_le {c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (c * t) / (1 + Real.log (c * t)⁻¹) ≤ c * (t / (1 + Real.log t⁻¹)) := by
  by_cases hct : c * t = 0
  · rw [hct, zero_div]
    have hden : 0 ≤ 1 + Real.log t⁻¹ := by
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp
      · have h1 : 1 ≤ t⁻¹ := one_le_inv₀ htpos |>.mpr ht1
        linarith [Real.log_nonneg h1]
    positivity
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (fun h => hct (by rw [← h, zero_mul]))
  have htpos : 0 < t := lt_of_le_of_ne ht0 (fun h => hct (by rw [← h, mul_zero]))
  have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ htpos).mpr ht1
  have hlogt : 0 ≤ Real.log t⁻¹ := Real.log_nonneg h1
  have hle_inv : t⁻¹ ≤ (c * t)⁻¹ := by
    rw [inv_le_inv₀ htpos (mul_pos hcpos htpos)]
    nlinarith
  have hlog_le : Real.log t⁻¹ ≤ Real.log (c * t)⁻¹ := Real.log_le_log (by positivity) hle_inv
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- **`p`-Biased Talagrand Variance Inequality**: for every Boolean function `f : (ι → Bool) → Bool`
and every `p ∈ [0, 1]`,
`4 μ_p(f) (1 - μ_p(f)) ≤ 14 ∑_i I_i^{(p)}(f) / (1 + log (I_i^{(p)}(f)⁻¹))`,
where `μ_p(f) = bernoulliAverage p (fun x => bitVal ℝ (f x))`. -/
theorem four_mul_bernoulliAverage_mul_one_sub_le_talagrand (f : (ι → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let μ := bernoulliAverage p fun x => bitVal ℝ (f x)
    4 * μ * (1 - μ) ≤
      14 * ∑ i : ι, pInfluence p i f / (1 + Real.log (pInfluence p i f)⁻¹) := by
  -- First prove the inequality at every dyadic rational `p = a / 2^k` (`a ≤ 2^k`).
  have hdyadic : ∀ (k a : ℕ), a ≤ 2 ^ k →
      let q : ℝ := (a : ℝ) / ((2 : ℝ) ^ k)
      let μ := bernoulliAverage q fun x => bitVal ℝ (f x)
      4 * μ * (1 - μ) ≤
        14 * ∑ i : ι, pInfluence q i f / (1 + Real.log (pInfluence q i f)⁻¹) := by
    intro k a ha q μ
    let F : (ι × Fin k → Bool) → Bool :=
      fun x => f (fun i => dyadicCoupling k a (fun j => x (i, j)))
    have htal := expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log F
    -- Identify the variance of `signVal ∘ F` with `4 μ (1 - μ)`.
    have hmean : 𝔼 x : ι × Fin k → Bool, signVal (F x) = 1 - 2 * μ := by
      have hpt : ∀ x, signVal (F x) = 1 - 2 * bitVal ℝ (F x) := fun x =>
        signVal_eq_one_sub_two_mul_bitVal (F x)
      simp_rw [hpt]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, expect_comp_dyadicCoupling k a ha (fun y => bitVal ℝ (f y))]
    have hvar : 𝔼 x : ι × Fin k → Bool, (signVal (F x) - 𝔼 y, signVal (F y)) ^ 2 =
        4 * μ * (1 - μ) := by
      have hsq : ∀ x, (signVal (F x) - (1 - 2 * μ)) ^ 2 =
          1 - 2 * (1 - 2 * μ) * signVal (F x) + (1 - 2 * μ) ^ 2 := fun x => by
        have hs : signVal (F x) ^ 2 = 1 := by cases F x <;> simp [signVal]
        nlinarith
      simp_rw [hmean, hsq]
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
        Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, hmean]
      ring
    rw [hvar] at htal
    refine htal.trans ?_
    rw [Fintype.sum_prod_type]
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      simp only [q]
      rw [div_le_one (by positivity)]
      exact_mod_cast ha
    calc 7 * ∑ i : ι, ∑ j : Fin k,
          influence (i, j) (fun x => signVal (F x)) /
            (1 + Real.log (influence (i, j) (fun x => signVal (F x)))⁻¹)
        ≤ 7 * ∑ i : ι, ∑ j : Fin k,
          influence j (fun z => signVal (dyadicCoupling k a z)) *
            (pInfluence q i f / (1 + Real.log (pInfluence q i f)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          rw [influence_comp_dyadicCoupling k a ha f i j]
          have hj0 : 0 ≤ influence j (fun z => signVal (dyadicCoupling k a z)) :=
            influence_nonneg _ _
          have hj1 : influence j (fun z => signVal (dyadicCoupling k a z)) ≤ 1 := by
            rw [influence_signVal]
            refine (Finset.expect_le_expect fun z _ => ?_).trans_eq
              (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
            split_ifs <;> norm_num
          exact mul_div_one_add_log_inv_le hj0 hj1 (pInfluence_nonneg hq0 hq1 i f)
            (pInfluence_le_one hq0 hq1 i f)
      _ = 7 * ∑ i : ι, (∑ j : Fin k, influence j (fun z => signVal (dyadicCoupling k a z))) *
            (pInfluence q i f / (1 + Real.log (pInfluence q i f)⁻¹)) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ 7 * ∑ i : ι, 2 * (pInfluence q i f / (1 + Real.log (pInfluence q i f)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          have hterm_nn : 0 ≤ pInfluence q i f / (1 + Real.log (pInfluence q i f)⁻¹) := by
            have ht0 := pInfluence_nonneg hq0 hq1 i f
            have ht1 := pInfluence_le_one hq0 hq1 i f
            rcases eq_or_lt_of_le ht0 with h0 | hpos
            · rw [← h0, zero_div]
            · have hden : 0 ≤ 1 + Real.log (pInfluence q i f)⁻¹ := by
                linarith [Real.log_nonneg ((one_le_inv₀ hpos).mpr ht1)]
              exact div_nonneg ht0 hden
          exact mul_le_mul_of_nonneg_right (sum_influence_dyadicCoupling_le_two k a ha) hterm_nn
      _ = 14 * ∑ i : ι, pInfluence q i f / (1 + Real.log (pInfluence q i f)⁻¹) := by
          rw [← Finset.mul_sum]; ring
  -- Extend from dyadic rationals to all `p ∈ [0, 1]` by continuity.
  let φ_psi : ℝ → ℝ := fun t => t / (1 + Real.log t⁻¹)
  have hcont_psi : ContinuousOn φ_psi (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · -- Continuity at `0⁺`: `0 ≤ t / (1 + log t⁻¹) ≤ t` on `[0, 1]`.
      rw [ContinuousWithinAt, show φ_psi 0 = 0 by simp [φ_psi]]
      refine squeeze_zero_norm' (a := fun s : ℝ => s) ?_
        (continuousWithinAt_id : Filter.Tendsto (fun s : ℝ => s) (nhdsWithin 0 (Icc 0 1)) (nhds 0))
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · simp [φ_psi]
      · have hlog : 0 ≤ Real.log s⁻¹ := Real.log_nonneg ((one_le_inv₀ hspos).mpr hs.2)
        have hnn : 0 ≤ φ_psi s := div_nonneg hs.1 (by linarith)
        rw [Real.norm_of_nonneg hnn]
        exact div_le_self hs.1 (by linarith)
    · have hden : 1 + Real.log t⁻¹ ≠ 0 := by
        linarith [Real.log_nonneg ((one_le_inv₀ htpos).mpr ht.2)]
      exact (continuousWithinAt_id.div
        (continuousWithinAt_const.add
          ((continuousAt_id.inv₀ htpos.ne').log (inv_ne_zero htpos.ne')).continuousWithinAt)
        hden)
  let LHS : ℝ → ℝ := fun q =>
    4 * (bernoulliAverage q fun x => bitVal ℝ (f x)) *
      (1 - bernoulliAverage q fun x => bitVal ℝ (f x))
  let RHS : ℝ → ℝ := fun q =>
    14 * ∑ i : ι, φ_psi (pInfluence q i f)
  have hLHS_cont : ContinuousOn LHS (Icc 0 1) := by
    have hb : Continuous fun q : ℝ => bernoulliAverage q fun x => bitVal ℝ (f x) :=
      continuous_bernoulliAverage _
    exact (((continuous_const.mul hb).mul (continuous_const.sub hb))).continuousOn
  have hRHS_cont : ContinuousOn RHS (Icc 0 1) := by
    have hsum : ∀ s : Finset ι, ContinuousOn (fun q => ∑ i ∈ s, φ_psi (pInfluence q i f))
        (Icc 0 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1))
      | @insert a s ha ih =>
        have hterm : ContinuousOn (fun q => φ_psi (pInfluence q a f)) (Icc 0 1) :=
          hcont_psi.comp (pInfluence_continuous a f).continuousOn
            (fun q hq => ⟨pInfluence_nonneg hq.1 hq.2 a f, pInfluence_le_one hq.1 hq.2 a f⟩)
        exact (hterm.add ih).congr fun q _ => by simp [Finset.sum_insert ha]
    exact ContinuousOn.mul continuousOn_const (hsum Finset.univ)
  -- Approximate `p` by `q_k = ⌊p * 2^k⌋ / 2^k ∈ [0, 1]`.
  let qseq : ℕ → ℝ := fun k => (Nat.floor (p * (2 : ℝ) ^ k) : ℝ) / ((2 : ℝ) ^ k)
  have hqseq_mem : ∀ k : ℕ, qseq k ∈ Icc (0 : ℝ) 1 := fun k => by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hqseq_tend : Filter.Tendsto qseq Filter.atTop (nhdsWithin p (Icc 0 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hqseq_mem⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨k, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hfl1 : (Nat.floor (p * (2 : ℝ) ^ n) : ℝ) ≤ p * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
    have hfl2 : p * (2 : ℝ) ^ n < (Nat.floor (p * (2 : ℝ) ^ n) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hinv : (1 : ℝ) / ((2 : ℝ) ^ n) < ε := by
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      rw [one_div_pow] at hpow
      linarith
    constructor
    · have : p - 1 / ((2 : ℝ) ^ n) < qseq n := by
        simp only [qseq]
        rw [sub_div' h2n_pos.ne', div_lt_div_iff_of_pos_right h2n_pos]
        linarith
      linarith
    · have : qseq n ≤ p := by
        simp only [qseq]
        rw [div_le_iff₀ h2n_pos]
        exact hfl1
      linarith
  have hle_seq : ∀ k : ℕ, LHS (qseq k) ≤ RHS (qseq k) := fun k => by
    have hfl_le : Nat.floor (p * (2 : ℝ) ^ k) ≤ 2 ^ k := by
      refine Nat.floor_le_of_le ?_
      have : p * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hp1 (by positivity)
      simpa using this
    exact hdyadic k (Nat.floor (p * (2 : ℝ) ^ k)) hfl_le
  exact le_of_tendsto_of_tendsto' ((hLHS_cont p ⟨hp0, hp1⟩).tendsto.comp hqseq_tend)
    ((hRHS_cont p ⟨hp0, hp1⟩).tendsto.comp hqseq_tend) hle_seq

/-! ### Friedgut–Kalai Sharp Threshold Theorem -/

/-- For a transitive-symmetric Boolean function on `N ≥ 2` variables, total `p`-influence is at
least `(log N / 7) * μ_p(f) * (1 - μ_p(f))`. -/
theorem totalPInfluence_ge_of_isPretransitive (f : (ι → Bool) → Bool)
    (htrans : MulAction.IsPretransitive (aut f) ι) (hcard : 2 ≤ Fintype.card ι)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let μ := bernoulliAverage p fun x => bitVal ℝ (f x)
    (Real.log (Fintype.card ι : ℝ) / 7) * (μ * (1 - μ)) ≤ ∑ i : ι, pInfluence p i f := by
  intro μ
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_ge2 : 2 ≤ N := by simp only [N]; exact_mod_cast hcard
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  -- All coordinates have the same `p`-influence `q = pInfluence p i₀ f`.
  set q : ℝ := pInfluence p i₀ f
  have hall : ∀ i : ι, pInfluence p i f = q := by
    intro i
    obtain ⟨⟨σ, hσ⟩, hσeq⟩ := MulAction.exists_smul_eq (aut f) i₀ i
    have hσi : σ i₀ = i := hσeq
    rw [← hσi, pInfluence_apply_of_mem_aut hσ]
  have hsum_eq : ∑ i : ι, pInfluence p i f = N * q := by
    simp_rw [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [hsum_eq]
  have hμ0 : 0 ≤ μ := by
    have h0 : (0 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (0 : ℝ)) :=
      (bernoulliAverage_const p 0).symm
    conv_lhs => rw [h0]
    exact bernoulliAverage_mono hp0 hp1 fun x => by cases f x <;> simp [bitVal]
  have hμ1 : μ ≤ 1 := by
    have h1 : (1 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (1 : ℝ)) :=
      (bernoulliAverage_const p 1).symm
    conv_rhs => rw [h1]
    exact bernoulliAverage_mono hp0 hp1 fun x => by cases f x <;> simp [bitVal]
  have htal := four_mul_bernoulliAverage_mul_one_sub_le_talagrand f hp0 hp1
  simp_rw [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htal
  by_cases hq_small : q ≤ N ^ (-(1 : ℝ) / 2)
  · by_cases hq0 : q = 0
    · rw [hq0, zero_div, mul_zero, mul_zero] at htal
      rw [hq0, mul_zero]
      have hvar0 : μ * (1 - μ) ≤ 0 := by linarith
      nlinarith
    · have hqpos : 0 < q := lt_of_le_of_ne (pInfluence_nonneg hp0 hp1 i₀ f) (Ne.symm hq0)
      have hinv_ge : N ^ ((1 : ℝ) / 2) ≤ q⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hqpos, ← Real.rpow_neg hN_pos.le]
        rwa [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
      have hlog_ge : Real.log N / 2 ≤ 1 + Real.log q⁻¹ := by
        have h1 := Real.log_le_log (by positivity) hinv_ge
        rw [Real.log_rpow hN_pos] at h1
        linarith
      have hdiv_le : q / (1 + Real.log q⁻¹) ≤ q / (Real.log N / 2) :=
        div_le_div_of_nonneg_left hqpos.le (by positivity) hlog_ge
      have hbound : 4 * μ * (1 - μ) ≤ 14 * (N * (q / (Real.log N / 2))) :=
        htal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_le hN_pos.le)
          (by norm_num))
      have hrew : 14 * (N * (q / (Real.log N / 2))) = 28 * (N * q) / Real.log N := by
        field_simp [hlogN_pos.ne']
        ring
      rw [hrew, le_div_iff₀ hlogN_pos] at hbound
      have : Real.log N / 7 * (μ * (1 - μ)) ≤ N * q := by linarith
      exact this
  · push Not at hq_small
    -- `N * q > √N`, while `(log N / 7) * μ (1 - μ) ≤ log N / 28 ≤ √N`.
    have hNq_ge : √N ≤ N * q := by
      have h1 : N * N ^ (-(1 : ℝ) / 2) = √N := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => lhs; rw [← Real.rpow_one N]
        rw [← Real.rpow_add hN_pos]
        congr 1; norm_num
      nlinarith
    have hlog_le_sqrt : Real.log N ≤ 2 * √N := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      have h2 : Real.log N = 2 * Real.log (√N) := by
        rw [show (2 : ℝ) * Real.log (√N) = ((2 : ℕ) : ℝ) * Real.log (√N) by norm_num,
          ← Real.log_pow, Real.sq_sqrt hN_pos.le]
      linarith
    have hvar_le : μ * (1 - μ) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
    calc Real.log N / 7 * (μ * (1 - μ))
        ≤ (2 * √N) / 7 * (1 / 4) := by
          exact mul_le_mul (div_le_div_of_nonneg_right hlog_le_sqrt (by norm_num)) hvar_le
            (mul_nonneg hμ0 (by linarith)) (by positivity)
      _ ≤ √N := by linarith [Real.sqrt_nonneg N]
      _ ≤ N * q := hNq_ge

/-- **Friedgut–Kalai Sharp Threshold Theorem (log-odds form)**: for a monotone,
transitive-symmetric Boolean function `f : (ι → Bool) → Bool` on `N ≥ 2` variables and any
`0 ≤ p₁ ≤ p₂ ≤ 1`:
- if `μ_{p₂}(f) ≤ 1 / 2`, then `μ_{p₁}(f) ≤ N^{-(p₂ - p₁) / 7}`;
- if `1 / 2 ≤ μ_{p₁}(f)`, then `1 - μ_{p₂}(f) ≤ N^{-(p₂ - p₁) / 7}`. -/
theorem friedgutKalai_sharp_threshold (f : (ι → Bool) → Bool)
    (hmono : Monotone f) (htrans : MulAction.IsPretransitive (aut f) ι)
    (hcard : 2 ≤ Fintype.card ι) {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    let μ := fun p => bernoulliAverage p fun x => bitVal ℝ (f x)
    let N : ℝ := (Fintype.card ι : ℝ)
    (μ p₂ ≤ 1 / 2 → μ p₁ ≤ N ^ (-(p₂ - p₁) / 7)) ∧
    (1 / 2 ≤ μ p₁ → 1 - μ p₂ ≤ N ^ (-(p₂ - p₁) / 7)) := by
  intro μ N
  have hN_ge2 : 2 ≤ N := by simp only [N]; exact_mod_cast hcard
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hμ_deriv : ∀ p : ℝ, HasDerivAt μ (∑ i : ι, pInfluence p i f) p := fun p => by
    simpa [μ, pInfluence] using hasDerivAt_bernoulliAverage_bitVal_of_monotone hmono p
  have hμ_mono : MonotoneOn μ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun p _ => (hμ_deriv p).continuousAt.continuousWithinAt)
      (fun p _ => (hμ_deriv p).differentiableAt.differentiableWithinAt) ?_
    intro p hp
    rw [interior_Icc] at hp
    rw [(hμ_deriv p).deriv]
    exact Finset.sum_nonneg fun i _ => pInfluence_nonneg hp.1.le hp.2.le i f
  have hμ_bounds : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ μ p ∧ μ p ≤ 1 := fun p hp => by
    constructor
    · have h0 : (0 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (0 : ℝ)) :=
        (bernoulliAverage_const p 0).symm
      conv_lhs => rw [h0]
      exact bernoulliAverage_mono hp.1 hp.2 fun x => by cases f x <;> simp [bitVal]
    · have h1 : (1 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (1 : ℝ)) :=
        (bernoulliAverage_const p 1).symm
      conv_rhs => rw [h1]
      exact bernoulliAverage_mono hp.1 hp.2 fun x => by cases f x <;> simp [bitVal]
  -- Core log-odds inequality when `0 < μ p₁` and `μ p₂ < 1`.
  have hlogodds : 0 < μ p₁ → μ p₂ < 1 →
      Real.log (μ p₂ / (1 - μ p₂)) - Real.log (μ p₁ / (1 - μ p₁)) ≥
        (Real.log N / 7) * (p₂ - p₁) := by
    intro hpos1 hlt1
    have hstrict : ∀ p ∈ Icc p₁ p₂, 0 < μ p ∧ μ p < 1 := fun p hp =>
      ⟨lt_of_lt_of_le hpos1 (hμ_mono ⟨hp₁, hp₁₂.trans hp₂⟩ ⟨hp₁.trans hp.1, hp.2.trans hp₂⟩ hp.1),
       lt_of_le_of_lt (hμ_mono ⟨hp₁.trans hp.1, hp.2.trans hp₂⟩ ⟨hp₁.trans hp₁₂, hp₂⟩ hp.2) hlt1⟩
    let L : ℝ → ℝ := fun p => Real.log (μ p / (1 - μ p)) - (Real.log N / 7) * p
    have hL_deriv : ∀ p ∈ Icc p₁ p₂,
        HasDerivAt L ((∑ i : ι, pInfluence p i f) / (μ p * (1 - μ p)) - Real.log N / 7) p := by
      intro p hp
      have hμp := hstrict p hp
      have h1m : 0 < 1 - μ p := by linarith
      have h1m_d : HasDerivAt (fun x => 1 - μ x) (-(∑ i : ι, pInfluence p i f)) p := by
        have h := (hasDerivAt_const p (1 : ℝ)).sub (hμ_deriv p)
        rw [zero_sub] at h
        exact h
      have hd1 := (hμ_deriv p).div h1m_d h1m.ne'
      have hquot_pos : 0 < μ p / (1 - μ p) := div_pos hμp.1 h1m
      have hdlog := hd1.log hquot_pos.ne'
      have hdlin : HasDerivAt (fun x => (Real.log N / 7) * x) (Real.log N / 7) p := by
        have h := (hasDerivAt_id p).const_mul (Real.log N / 7)
        rw [mul_one] at h
        exact h
      have hsub : HasDerivAt L _ p :=
        (hdlog.sub hdlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      refine hsub.congr_deriv ?_
      have hμne : μ p ≠ 0 := hμp.1.ne'
      simp only [Pi.div_apply]
      field_simp [hμne, h1m.ne']
      ring
    have hL_mono : MonotoneOn L (Icc p₁ p₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p₁ p₂)
        (fun p hp => (hL_deriv p hp).continuousAt.continuousWithinAt)
        (fun p hp => (hL_deriv p (interior_subset hp)).differentiableAt.differentiableWithinAt) ?_
      intro p hp
      rw [interior_Icc] at hp
      have hp' : p ∈ Icc p₁ p₂ := ⟨hp.1.le, hp.2.le⟩
      rw [(hL_deriv p hp').deriv, sub_nonneg,
        le_div_iff₀ (mul_pos (hstrict p hp').1 (by linarith [(hstrict p hp').2]))]
      exact totalPInfluence_ge_of_isPretransitive f htrans hcard (hp₁.trans hp'.1) (hp'.2.trans hp₂)
    have hstep := hL_mono ⟨le_rfl, hp₁₂⟩ ⟨hp₁₂, le_rfl⟩ hp₁₂
    simp only [L] at hstep
    linarith
  constructor
  · intro hμ2_le
    rcases eq_or_lt_of_le (hμ_bounds p₁ ⟨hp₁, hp₁₂.trans hp₂⟩).1 with h0 | hpos1
    · rw [← h0]; positivity
    · have hlt1 : μ p₂ < 1 := by linarith
      have hlo := hlogodds hpos1 hlt1
      have hlog2_le : Real.log (μ p₂ / (1 - μ p₂)) ≤ 0 := by
        refine Real.log_nonpos (div_nonneg (hμ_bounds p₂ ⟨hp₁.trans hp₁₂, hp₂⟩).1 (by linarith)) ?_
        rw [div_le_one (by linarith)]; linarith
      have hlog1 : Real.log (μ p₁ / (1 - μ p₁)) ≤ -(Real.log N / 7) * (p₂ - p₁) := by linarith
      have hexp := Real.exp_le_exp.mpr hlog1
      have h1m_pos : 0 < 1 - μ p₁ := by
        have hle := hμ_mono ⟨hp₁, hp₁₂.trans hp₂⟩ ⟨hp₁.trans hp₁₂, hp₂⟩ hp₁₂
        linarith
      rw [Real.exp_log (div_pos hpos1 h1m_pos)] at hexp
      have hrpow : Real.exp (-(Real.log N / 7) * (p₂ - p₁)) = N ^ (-(p₂ - p₁) / 7) := by
        rw [Real.rpow_def_of_pos hN_pos]
        congr 1; ring
      rw [hrpow] at hexp
      have h1m_le : 1 - μ p₁ ≤ 1 := by linarith
      calc μ p₁ ≤ μ p₁ / (1 - μ p₁) := le_div_self hpos1.le h1m_pos h1m_le
        _ ≤ N ^ (-(p₂ - p₁) / 7) := hexp
  · intro hμ1_ge
    rcases eq_or_lt_of_le (hμ_bounds p₂ ⟨hp₁.trans hp₁₂, hp₂⟩).2 with h1 | hlt1
    · rw [h1, sub_self]; positivity
    · have hpos1 : 0 < μ p₁ := by linarith
      have hlo := hlogodds hpos1 hlt1
      have hlog1_ge : 0 ≤ Real.log (μ p₁ / (1 - μ p₁)) := by
        refine Real.log_nonneg ?_
        have h1m : 0 < 1 - μ p₁ := by
          have hle := hμ_mono ⟨hp₁, hp₁₂.trans hp₂⟩ ⟨hp₁.trans hp₁₂, hp₂⟩ hp₁₂
          linarith
        rw [one_le_div h1m]; linarith
      have hlog2 : (Real.log N / 7) * (p₂ - p₁) ≤ Real.log (μ p₂ / (1 - μ p₂)) := by linarith
      have hlog2' : Real.log ((1 - μ p₂) / μ p₂) ≤ -(Real.log N / 7) * (p₂ - p₁) := by
        have hpos2 : 0 < μ p₂ :=
          lt_of_lt_of_le hpos1 (hμ_mono ⟨hp₁, hp₁₂.trans hp₂⟩ ⟨hp₁.trans hp₁₂, hp₂⟩ hp₁₂)
        rw [Real.log_div (by linarith) hpos2.ne', Real.log_div hpos2.ne' (by linarith)] at *
        linarith
      have hexp := Real.exp_le_exp.mpr hlog2'
      have hpos2 : 0 < μ p₂ :=
        lt_of_lt_of_le hpos1 (hμ_mono ⟨hp₁, hp₁₂.trans hp₂⟩ ⟨hp₁.trans hp₁₂, hp₂⟩ hp₁₂)
      rw [Real.exp_log (div_pos (by linarith) hpos2)] at hexp
      have hrpow : Real.exp (-(Real.log N / 7) * (p₂ - p₁)) = N ^ (-(p₂ - p₁) / 7) := by
        rw [Real.rpow_def_of_pos hN_pos]
        congr 1; ring
      rw [hrpow] at hexp
      have hμ2_le1 : μ p₂ ≤ 1 := hlt1.le
      calc 1 - μ p₂ ≤ (1 - μ p₂) / μ p₂ := le_div_self (by linarith) hpos2 hμ2_le1
        _ ≤ N ^ (-(p₂ - p₁) / 7) := hexp

/-- **Threshold-from-Area corollary**: if a monotone, transitive-symmetric Boolean function `f` on
`N ≥ 2` variables has integral `∫_0^1 μ_p(f) dp = 1 - ε`, then for every `η ∈ [0, 1]` and `δ > 0`
with `η ≤ ε - δ`, `μ_η(f) ≤ e * N^{-δ / 7}`. -/
theorem bernoulliAverage_le_exp_mul_rpow_of_integral (f : (ι → Bool) → Bool)
    (hmono : Monotone f) (htrans : MulAction.IsPretransitive (aut f) ι)
    (hcard : 2 ≤ Fintype.card ι) {ε η δ : ℝ}
    (hint : ∫ p in (0 : ℝ)..1, bernoulliAverage p (fun x => bitVal ℝ (f x)) = 1 - ε)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hgap : η ≤ ε - δ) :
    bernoulliAverage η (fun x => bitVal ℝ (f x)) ≤
      Real.exp 1 * ((Fintype.card ι : ℝ) ^ (-δ / 7)) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_ge2 : 2 ≤ N := by simp only [N]; exact_mod_cast hcard
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  set μ : ℝ → ℝ := fun p => bernoulliAverage p fun x => bitVal ℝ (f x)
  have hμ_le1 : ∀ p ∈ Icc (0 : ℝ) 1, μ p ≤ 1 := fun p hp => by
    have h1 : (1 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (1 : ℝ)) :=
      (bernoulliAverage_const p 1).symm
    conv_rhs => rw [h1]
    exact bernoulliAverage_mono hp.1 hp.2 fun x => by cases f x <;> simp [bitVal]
  have hμ_nonneg : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ μ p := fun p hp => by
    have h0 : (0 : ℝ) = bernoulliAverage p (fun _ : ι → Bool => (0 : ℝ)) :=
      (bernoulliAverage_const p 0).symm
    conv_lhs => rw [h0]
    exact bernoulliAverage_mono hp.1 hp.2 fun x => by cases f x <;> simp [bitVal]
  have hμ_cont : Continuous μ := continuous_bernoulliAverage _
  -- Define `p₂ = ε - 7 / log N`. If `η ≥ p₂`, then `e * N^{-δ/7} ≥ 1 ≥ μ η` trivially!
  set p₂ : ℝ := ε - 7 / Real.log N
  by_cases htriv : p₂ ≤ η
  · have hδ_le : δ ≤ 7 / Real.log N := by linarith
    have hexp_ge : 1 ≤ Real.exp 1 * (N ^ (-δ / 7)) := by
      rw [Real.rpow_def_of_pos hN_pos, ← Real.exp_add, Real.one_le_exp_iff]
      have h1 : Real.log N * (-δ / 7) ≥ -1 := by
        have hmul := mul_le_mul_of_nonneg_left hδ_le hlogN_pos.le
        have hsimp : Real.log N * (7 / Real.log N) = 7 := by field_simp [hlogN_pos.ne']
        linarith
      linarith
    exact (hμ_le1 η ⟨hη0, hη1⟩).trans hexp_ge
  push Not at htriv
  -- Now `0 ≤ η < p₂` and we show `μ p₂ ≤ 1 / 2` (if `p₂ ≤ 1`, else `ε > 1` impossible).
  have hε_le1 : ε ≤ 1 := by
    have h0 : 0 ≤ ∫ p in (0 : ℝ)..1, μ p :=
      intervalIntegral.integral_nonneg zero_le_one fun p hp => hμ_nonneg p hp
    linarith
  have hp2_lt1 : p₂ < 1 := by
    have : 0 < 7 / Real.log N := div_pos (by norm_num) hlogN_pos
    linarith
  have hp2_pos : 0 ≤ p₂ := hη0.trans htriv.le
  have hμp2_le : μ p₂ ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    -- Since `μ p₂ > 1 / 2`, for all `p ∈ [p₂, 1]`, `μ p ≥ 1 - N^{-(p - p₂)/7}`.
    have hlow : ∀ p ∈ Icc p₂ 1, 1 - N ^ (-(p - p₂) / 7) ≤ μ p := fun p hp => by
      have h := (friedgutKalai_sharp_threshold f hmono htrans hcard hp2_pos hp.1 hp.2).2 hgt.le
      linarith
    have hint_ge : ∫ p in p₂..1, (1 - N ^ (-(p - p₂) / 7)) ≤ ∫ p in (0 : ℝ)..1, μ p := by
      have hsplit : ∫ p in (0 : ℝ)..1, μ p = (∫ p in (0 : ℝ)..p₂, μ p) + ∫ p in p₂..1, μ p :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hμ_cont.intervalIntegrable 0 p₂) (hμ_cont.intervalIntegrable p₂ 1)).symm
      have hfirst : 0 ≤ ∫ p in (0 : ℝ)..p₂, μ p :=
        intervalIntegral.integral_nonneg hp2_pos fun p hp =>
          hμ_nonneg p ⟨hp.1, hp.2.trans hp2_lt1.le⟩
      have hsecond : ∫ p in p₂..1, (1 - N ^ (-(p - p₂) / 7)) ≤ ∫ p in p₂..1, μ p := by
        refine intervalIntegral.integral_mono_on hp2_lt1.le ?_ (hμ_cont.intervalIntegrable p₂ 1)
          hlow
        have hcont_r : Continuous fun p : ℝ => 1 - N ^ (-(p - p₂) / 7) := by
          refine continuous_const.sub
            (Continuous.rpow continuous_const ?_ (fun _ => Or.inl hN_pos.ne'))
          fun_prop
        exact hcont_r.intervalIntegrable p₂ 1
      linarith
    -- Compute `∫_{p₂}^1 (1 - N^{-(p - p₂)/7}) dp = (1 - p₂) - (7 / log N) (1 - N^{-(1 - p₂)/7})`.
    have heval : ∫ p in p₂..1, (1 - N ^ (-(p - p₂) / 7)) =
        (1 - p₂) - (7 / Real.log N) * (1 - N ^ (-(1 - p₂) / 7)) := by
      let F : ℝ → ℝ := fun p => p + (7 / Real.log N) * Real.exp (-(Real.log N / 7) * (p - p₂))
      have hF_deriv : ∀ p : ℝ, HasDerivAt F (1 - N ^ (-(p - p₂) / 7)) p := by
        intro p
        have hd1 : HasDerivAt (fun x : ℝ => -(Real.log N / 7) * (x -
          p₂)) (-(Real.log N / 7)) p := by
          simpa using ((hasDerivAt_id p).sub (hasDerivAt_const p p₂)).const_mul (-(Real.log N / 7))
        have hd2 := hd1.exp.const_mul (7 / Real.log N)
        have hd : HasDerivAt F _ p := (hasDerivAt_id p).add hd2
        refine hd.congr_deriv ?_
        rw [Real.rpow_def_of_pos hN_pos]
        have hsimp : (7 / Real.log N) * (Real.exp (-(Real.log N / 7) * (p - p₂)) *
            -(Real.log N / 7)) = -Real.exp (Real.log N * (-(p - p₂) / 7)) := by
          have hex : -(Real.log N / 7) * (p - p₂) = Real.log N * (-(p - p₂) / 7) := by ring
          rw [hex]
          field_simp [hlogN_pos.ne']
        linarith
      have hcont_g : Continuous fun p : ℝ => 1 - N ^ (-(p - p₂) / 7) := by
        refine continuous_const.sub
          (Continuous.rpow continuous_const ?_ (fun _ => Or.inl hN_pos.ne'))
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hF_deriv p)
        (hcont_g.intervalIntegrable p₂ 1)]
      simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hex : Real.exp (-(Real.log N / 7) * (1 - p₂)) = N ^ (-(1 - p₂) / 7) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
      rw [hex]; ring
    rw [heval, hint] at hint_ge
    have hpow_pos : 0 < N ^ (-(1 - p₂) / 7) := Real.rpow_pos_of_pos hN_pos _
    have hstrict : (7 / Real.log N) * (1 - N ^ (-(1 - p₂) / 7)) < 7 / Real.log N := by
      nlinarith [div_pos (show (0 : ℝ) < 7 by norm_num) hlogN_pos]
    simp only [p₂] at hint_ge hstrict
    linarith
  -- Apply Friedgut–Kalai on `[η, p₂]`!
  have hfk := (friedgutKalai_sharp_threshold f hmono htrans hcard hη0 htriv.le hp2_lt1.le).1 hμp2_le
  refine hfk.trans ?_
  have hexp_eq : N ^ (-(p₂ - η) / 7) = Real.exp 1 * (N ^ (-(ε - η) / 7)) := by
    rw [Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
    congr 1
    simp only [p₂]
    field_simp [hlogN_pos.ne']
    ring
  rw [hexp_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg 1)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith)

end PBiasedTalagrand

end CslibFrontier.Foundations.BooleanAnalysis
