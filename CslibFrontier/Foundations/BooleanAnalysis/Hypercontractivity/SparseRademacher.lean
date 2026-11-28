/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector-Valued Hypercontractivity for Sparse Rademacher Variables

This module formalizes the sharp vector-valued hypercontractive inequality for multilinear
functions of independent `p`-sparse Rademacher random variables (`±1` each with probability `p / 2`
and `0` with probability `1 - p`), proved unconditionally under standard Lean axioms.

## Main definitions

* `RademacherSign`: ternary sign alphabet `{-1, 0, +1}` with real embedding `toReal`.
* `sparseWeight`: single-coordinate `p`-sparse Rademacher probability mass.
* `sparseExpect`: expectation over independent `p`-sparse Rademacher coordinates.
* `vecNormSq`: squared Euclidean norm of a finite-dimensional real vector.
* `evalNoise`: evaluation of a vector-valued multilinear polynomial with noise parameter `ρ`.

## Main results

* `scalar_one_coord`: sharp scalar one-coordinate moment inequality for `p`-sparse Rademacher
  variables at even moment `2q`.
* `vec_one_coord`: vector-valued one-coordinate moment inequality over `κ → ℝ`.
* `multilinear_vec`: multi-coordinate vector-valued hypercontractive inequality bounding
  `𝔼[‖T_ρ P(z)‖₂^{2q}]` by a weighted sum of `L²` norms of multilinear derivatives.
-/

public section

namespace CslibFrontier.BooleanAnalysis.SparseRademacher

open Finset
open scoped BigOperators

/-- Ternary Rademacher alphabet representing `{-1, 0, +1}`. -/
inductive RademacherSign : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

instance instFintypeRademacherSign : Fintype RademacherSign where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

/-- Real value associated to a `RademacherSign` (`-1`, `0`, or `+1`). -/
@[expose] def RademacherSign.toReal : RademacherSign → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

@[simp] theorem RademacherSign.toReal_neg : RademacherSign.neg.toReal = -1 := rfl
@[simp] theorem RademacherSign.toReal_zero : RademacherSign.zero.toReal = 0 := rfl
@[simp] theorem RademacherSign.toReal_pos : RademacherSign.pos.toReal = 1 := rfl

/-- Single-coordinate `p`-sparse Rademacher weight: `Pr[±1] = p / 2`, `Pr[0] = 1 - p`. -/
@[expose] noncomputable def sparseWeight (p : ℝ) : RademacherSign → ℝ
  | .neg => p / 2
  | .zero => 1 - p
  | .pos => p / 2

theorem sparseWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : RademacherSign) :
    0 ≤ sparseWeight p l := by
  cases l <;> simp only [sparseWeight] <;> linarith

theorem sum_sparseWeight (p : ℝ) : ∑ l : RademacherSign, sparseWeight p l = 1 := by
  have huniv : (univ : Finset RademacherSign) = {.neg, .zero, .pos} := rfl
  rw [huniv]
  simp only [sum_insert, mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    sum_singleton, sparseWeight]
  ring

/-- Product expectation over independent `p`-sparse Rademacher coordinates `{z_i}_{i ∈ ι}`. -/
noncomputable def sparseExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (F : (ι → RademacherSign) → ℝ) : ℝ :=
  ∑ z : ι → RademacherSign, (∏ e : ι, sparseWeight p (z e)) * F z

theorem sparseExpect_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {F : (ι → RademacherSign) → ℝ} (hF : ∀ z, 0 ≤ F z) :
    0 ≤ sparseExpect p F := by
  refine sum_nonneg fun z _ => mul_nonneg ?_ (hF z)
  exact prod_nonneg fun e _ => sparseWeight_nonneg hp0 hp1 (z e)

theorem sparseExpect_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {F G : (ι → RademacherSign) → ℝ} (hFG : ∀ z, F z ≤ G z) :
    sparseExpect p F ≤ sparseExpect p G := by
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hFG z) ?_
  exact prod_nonneg fun e _ => sparseWeight_nonneg hp0 hp1 (z e)

theorem sparseExpect_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (F G : (ι → RademacherSign) → ℝ) :
    sparseExpect p (fun z => F z + G z) = sparseExpect p F + sparseExpect p G := by
  simp only [sparseExpect, mul_add, sum_add_distrib]

theorem sparseExpect_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (p c : ℝ)
    (F : (ι → RademacherSign) → ℝ) :
    sparseExpect p (fun z => c * F z) = c * sparseExpect p F := by
  simp only [sparseExpect, Finset.mul_sum]
  refine sum_congr rfl fun z _ => by ring

theorem sparseExpect_prod_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (g : ι → RademacherSign → ℝ) :
    sparseExpect p (fun z => ∏ i : ι, g i (z i)) =
      ∏ i : ι, ∑ l : RademacherSign, sparseWeight p l * g i l := by
  simp only [sparseExpect]
  have hterm (z : ι → RademacherSign) :
      (∏ i : ι, sparseWeight p (z i)) * (∏ i : ι, g i (z i)) =
        ∏ i : ι, (sparseWeight p (z i) * g i (z i)) :=
    (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  exact (Fintype.prod_sum (fun i l => sparseWeight p l * g i l)).symm

theorem sparseExpect_fin_succ {N : ℕ} (p : ℝ) (F : (Fin (N + 1) → RademacherSign) → ℝ) :
    sparseExpect p F =
      sparseExpect p fun z' : Fin N → RademacherSign =>
        ∑ l : RademacherSign, sparseWeight p l * F (Fin.cons l z') := by
  simp only [sparseExpect]
  let eqv : (Fin (N + 1) → RademacherSign) ≃ RademacherSign × (Fin N → RademacherSign) :=
    { toFun := fun z => (z 0, Fin.tail z)
      invFun := fun q => Fin.cons q.1 q.2
      left_inv := fun z => Fin.cons_self_tail z
      right_inv := fun ⟨l, z'⟩ => Prod.ext rfl rfl }
  have heq := Fintype.sum_equiv eqv
    (fun z => (∏ i : Fin (N + 1), sparseWeight p (z i)) * F z)
    (fun q : RademacherSign × (Fin N → RademacherSign) =>
      sparseWeight p q.1 * (∏ i : Fin N, sparseWeight p (q.2 i)) * F (Fin.cons q.1 q.2))
    fun z => by
      simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.tail, Fin.cons_self_tail]
  rw [heq, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z' _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => by ring

theorem sparseExpect_fin_zero (p : ℝ) (F : (Fin 0 → RademacherSign) → ℝ) :
    sparseExpect p F = F Fin.elim0 := by
  simp only [sparseExpect]
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, prod_empty, one_mul]
  congr 1

private theorem choose_two_mul_le (q k : ℕ) (hk : 1 ≤ k) (hkq : k ≤ q) :
    (2 * q).choose (2 * k) ≤ 2 * q ^ 2 * (2 * q - 2).choose (2 * k - 2) := by
  have h1 : 2 * k * (2 * q).choose (2 * k) = 2 * q * (2 * q - 1).choose (2 * k - 1) := by
    have := Nat.add_one_mul_choose_eq (2 * q - 1) (2 * k - 1)
    have hq1 : 2 * q - 1 + 1 = 2 * q := by omega
    have hk1 : 2 * k - 1 + 1 = 2 * k := by omega
    rw [hq1, hk1] at this
    linarith
  have h2 : (2 * k - 1) * (2 * q - 1).choose (2 * k - 1) =
      (2 * q - 1) * (2 * q - 2).choose (2 * k - 2) := by
    have := Nat.add_one_mul_choose_eq (2 * q - 2) (2 * k - 2)
    have hq2 : 2 * q - 2 + 1 = 2 * q - 1 := by omega
    have hk2 : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rw [hq2, hk2] at this
    linarith
  have hmul : (2 * k) * (2 * k - 1) * (2 * q).choose (2 * k) =
      (2 * q) * (2 * q - 1) * (2 * q - 2).choose (2 * k - 2) := by
    calc (2 * k) * (2 * k - 1) * (2 * q).choose (2 * k)
        = (2 * k - 1) * (2 * k * (2 * q).choose (2 * k)) := by ring
      _ = (2 * k - 1) * (2 * q * (2 * q - 1).choose (2 * k - 1)) := by rw [h1]
      _ = (2 * q) * ((2 * k - 1) * (2 * q - 1).choose (2 * k - 1)) := by ring
      _ = (2 * q) * (2 * q - 1) * (2 * q - 2).choose (2 * k - 2) := by rw [h2]; ring
  have hden : 2 ≤ (2 * k) * (2 * k - 1) := by
    have hk' : 1 ≤ 2 * k - 1 := by omega
    nlinarith
  have hnum : (2 * q) * (2 * q - 1) ≤ 4 * q ^ 2 := by
    have : 2 * q - 1 ≤ 2 * q := Nat.sub_le _ _
    nlinarith
  have hstep : 2 * (2 * q).choose (2 * k) ≤ 4 * q ^ 2 * (2 * q - 2).choose (2 * k - 2) := by
    calc 2 * (2 * q).choose (2 * k)
        ≤ (2 * k) * (2 * k - 1) * (2 * q).choose (2 * k) := Nat.mul_le_mul_right _ hden
      _ = (2 * q) * (2 * q - 1) * (2 * q - 2).choose (2 * k - 2) := hmul
      _ ≤ 4 * q ^ 2 * (2 * q - 2).choose (2 * k - 2) := Nat.mul_le_mul_right _ hnum
  have htwo : 4 * q ^ 2 * (2 * q - 2).choose (2 * k - 2) =
      2 * (2 * q ^ 2 * (2 * q - 2).choose (2 * k - 2)) := by ring
  omega

/-- Sharp scalar one-coordinate hypercontractive inequality for a `p`-sparse Rademacher variable:
for `p > 0`, `q ≥ 1`, `ρ ∈ (0, 1 / (3 √(2q)))`, and `c = 1 + 4(q-1) / ln(1/(ρ√(2q)))`,
`𝔼_z[(a + ρ b z)^{2q}] ≤ (a² + p b²)^q + (ρ c)^{2q} p b^{2q}` for all `a, b ≥ 0`. -/
theorem scalar_one_coord {p ρ : ℝ} {q : ℕ} (hp0 : 0 < p) (hq : 1 ≤ q)
    (hρ0 : 0 < ρ) (hρ_hi : ρ < 1 / (3 * Real.sqrt (2 * (q : ℝ))))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let c : ℝ := 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ)))
    (1 - p) * a ^ (2 * q) + (p / 2) * ((a + ρ * b) ^ (2 * q) + (a - ρ * b) ^ (2 * q)) ≤
      (a ^ 2 + p * b ^ 2) ^ q + (ρ * c) ^ (2 * q) * p * b ^ (2 * q) := by
  intro c
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  set t : ℝ := ρ * Real.sqrt (2 * (q : ℝ)) with ht_def
  have ht0 : 0 < t := mul_pos hρ0 (Real.sqrt_pos.mpr h2q_pos)
  have ht_lt : t < 1 / 3 := by
    rw [ht_def]
    have hsq : 0 < Real.sqrt (2 * (q : ℝ)) := Real.sqrt_pos.mpr h2q_pos
    have hmul := mul_lt_mul_of_pos_right hρ_hi hsq
    have hrhs : 1 / (3 * Real.sqrt (2 * (q : ℝ))) * Real.sqrt (2 * (q : ℝ)) = 1 / 3 := by
      field_simp
    linarith
  have hinv_t : ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
    rw [ht_def, mul_inv, Real.rpow_neg h2q_pos.le, ← Real.sqrt_eq_rpow]
  have hlog_pos : 0 < Real.log (t⁻¹) :=
    Real.log_pos ((one_lt_inv₀ ht0).mpr (by linarith))
  have hc_ge1 : 1 ≤ c := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have : 0 ≤ 4 * ((q : ℝ) - 1) / Real.log (t⁻¹) := by positivity
    simp only [c, hinv_t]; linarith
  by_cases hb0 : b = 0
  · subst hb0
    simp only [mul_zero, add_zero, sub_zero, zero_pow (by omega : 2 * q ≠ 0),
      zero_pow two_ne_zero]
    rw [← pow_mul]
    linarith
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hq1 : q = 1
  · subst hq1
    have hρ1 : ρ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h3 : (1 : ℝ) ≤ 3 * Real.sqrt (2 * (1 : ℝ)) := by simp; linarith
      have : 1 / (3 * Real.sqrt (2 * (1 : ℝ))) ≤ 1 := div_le_one_of_le₀ h3 (by positivity)
      linarith
    have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
    have hextra : 0 ≤ (ρ * c) ^ 2 * p * b ^ 2 := by positivity
    have hdiff : (a ^ 2 + p * b ^ 2) ^ 1 -
        ((1 - p) * a ^ 2 + p / 2 * ((a + ρ * b) ^ 2 + (a - ρ * b) ^ 2)) =
        p * b ^ 2 * (1 - ρ ^ 2) := by ring
    have : 0 ≤ p * b ^ 2 * (1 - ρ ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hq2 : 2 ≤ q := by omega
  have hbin_lb : a ^ (2 * q) + (q : ℝ) * p * a ^ (2 * q - 2) * b ^ 2 ≤ (a ^ 2 + p * b ^ 2) ^ q := by
    rw [add_comm (a ^ 2) (p * b ^ 2), add_pow]
    have h0mem : 0 ∈ range (q + 1) := mem_range.mpr (by omega)
    have h1mem : 1 ∈ range (q + 1) := mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ range (q + 1) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => (p * b ^ 2) ^ i * (a ^ 2) ^ (q - i) * (q.choose i : ℝ))
      hsub fun i _ _ => by positivity
    rw [sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
    have hpow0 : (a ^ 2) ^ q = a ^ (2 * q) := by rw [← pow_mul]
    have hpow1 : (a ^ 2) ^ (q - 1) = a ^ (2 * q - 2) := by
      rw [← pow_mul]; congr 1; omega
    simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.sub_zero,
      Nat.cast_one, one_mul, mul_one, hpow0, hpow1] at hle
    linarith
  set v : ℝ := a / (ρ * b) with hv_def
  have hρb_pos : 0 < ρ * b := mul_pos hρ0 hb_pos
  have hv0 : 0 ≤ v := div_nonneg ha hρb_pos.le
  have ha_eq : a = v * (ρ * b) := (div_mul_cancel₀ a hρb_pos.ne').symm
  suffices hdim : ((v + 1) ^ (2 * q) + (v - 1) ^ (2 * q)) / 2 - v ^ (2 * q) ≤
      ((q : ℝ) / ρ ^ 2) * v ^ (2 * q - 2) + c ^ (2 * q) by
    have hscaled := mul_le_mul_of_nonneg_left hdim (show 0 ≤ p * (ρ * b) ^ (2 * q) by positivity)
    have hlhs_eq : (1 - p) * a ^ (2 * q) +
        (p / 2) * ((a + ρ * b) ^ (2 * q) + (a - ρ * b) ^ (2 * q)) - a ^ (2 * q) =
        p * (ρ * b) ^ (2 * q) *
          (((v + 1) ^ (2 * q) + (v - 1) ^ (2 * q)) / 2 - v ^ (2 * q)) := by
      rw [ha_eq]
      have h1 : (v * (ρ * b) + ρ * b) ^ (2 * q) = (ρ * b) ^ (2 * q) * (v + 1) ^ (2 * q) := by
        rw [← mul_pow]; congr 1; ring
      have h2 : (v * (ρ * b) - ρ * b) ^ (2 * q) = (ρ * b) ^ (2 * q) * (v - 1) ^ (2 * q) := by
        rw [← mul_pow]; congr 1; ring
      have h3 : (v * (ρ * b)) ^ (2 * q) = (ρ * b) ^ (2 * q) * v ^ (2 * q) := by
        rw [mul_pow]; ring
      rw [h1, h2, h3]; ring
    have hrhs_eq : p * (ρ * b) ^ (2 * q) * (((q : ℝ) / ρ ^ 2) * v ^ (2 * q - 2) + c ^ (2 * q)) =
        (q : ℝ) * p * a ^ (2 * q - 2) * b ^ 2 + (ρ * c) ^ (2 * q) * p * b ^ (2 * q) := by
      have hpow_split : (ρ * b) ^ (2 * q) = (ρ * b) ^ (2 * q - 2) * (ρ ^ 2 * b ^ 2) := by
        have h2q : 2 * q = (2 * q - 2) + 2 := by omega
        conv_lhs => rw [h2q, pow_add]
        rw [mul_pow ρ b 2]
      have ha_pow : a ^ (2 * q - 2) = v ^ (2 * q - 2) * (ρ * b) ^ (2 * q - 2) := by
        rw [ha_eq, mul_pow]
      rw [ha_pow, mul_add]
      congr 1
      · rw [hpow_split]; field_simp
      · rw [mul_pow, mul_pow]; ring
    linarith
  by_cases hvc : v ≤ c - 1
  · have hv1 : v + 1 ≤ c := by linarith
    have hv2 : |v - 1| ≤ c := by rw [abs_le]; constructor <;> linarith
    have hp1 : (v + 1) ^ (2 * q) ≤ c ^ (2 * q) := pow_le_pow_left₀ (by linarith) hv1 _
    have hp2 : (v - 1) ^ (2 * q) ≤ c ^ (2 * q) := by
      have hev : Even (2 * q) := even_two_mul q
      rw [← hev.pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hv2 _
    have hnonneg1 : 0 ≤ v ^ (2 * q) := pow_nonneg hv0 _
    have hnonneg2 : 0 ≤ (q : ℝ) / ρ ^ 2 * v ^ (2 * q - 2) := by positivity
    linarith
  · push Not at hvc
    have hcm1_pos : 0 < c - 1 := by
      simp only [c, hinv_t]
      have : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      have : 0 < 4 * ((q : ℝ) - 1) / Real.log (t⁻¹) := by positivity
      linarith
    have hv_pos : 0 < v := hcm1_pos.trans hvc
    have hbin_even : ((v + 1) ^ (2 * q) + (v - 1) ^ (2 * q)) / 2 - v ^ (2 * q) =
        ∑ k ∈ Icc 1 q, ((2 * q).choose (2 * k) : ℝ) * v ^ (2 * q - 2 * k) := by
      have hexp : (v + 1) ^ (2 * q) + (v - 1) ^ (2 * q) =
          ∑ j ∈ range (2 * q + 1),
            ((2 * q).choose j : ℝ) * v ^ (2 * q - j) * (1 + (-1 : ℝ) ^ j) := by
        rw [add_comm v 1, add_pow, show v - 1 = (-1) + v by ring, add_pow, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => by simp only [one_pow]; ring
      have heven_sum : ∑ j ∈ range (2 * q + 1),
            ((2 * q).choose j : ℝ) * v ^ (2 * q - j) * (1 + (-1 : ℝ) ^ j) =
          2 * ∑ k ∈ range (q + 1), ((2 * q).choose (2 * k) : ℝ) * v ^ (2 * q - 2 * k) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter_of_ne (p := fun j => Even j) fun j _ hne => by
          by_contra hodd
          have ho : Odd j := Nat.not_even_iff_odd.mp hodd
          apply hne; rw [ho.neg_one_pow]; ring]
        symm
        refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
        · intro k hk; exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hk; omega),
            even_two_mul k⟩
        · intro _ _ _ _ h; omega
        · intro j hj
          rcases mem_filter.mp hj with ⟨hjr, ⟨k, hk⟩⟩
          exact ⟨k, mem_range.mpr (by have := mem_range.mp hjr; omega), by omega⟩
        · intro k _; rw [(even_two_mul k).neg_one_pow]; ring
      rw [hexp, heven_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have hsplit : range (q + 1) = insert 0 (Icc 1 q) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp)]
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
      ring
    have hsum_le : ∑ k ∈ Icc 1 q, ((2 * q).choose (2 * k) : ℝ) * v ^ (2 * q - 2 * k) ≤
        2 * (q : ℝ) ^ 2 * v ^ (2 * q - 2) * (1 + v⁻¹) ^ (2 * q - 2) := by
      have h1 : ∑ k ∈ Icc 1 q, ((2 * q).choose (2 * k) : ℝ) * v ^ (2 * q - 2 * k) ≤
          2 * (q : ℝ) ^ 2 * v ^ (2 * q - 2) *
            ∑ k ∈ Icc 1 q, (((2 * q - 2).choose (2 * k - 2) : ℝ) * (v⁻¹) ^ (2 * k - 2)) := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun k hk => ?_
        rcases mem_Icc.mp hk with ⟨hk1, hkq⟩
        have hc_le : ((2 * q).choose (2 * k) : ℝ) ≤
            2 * (q : ℝ) ^ 2 * ((2 * q - 2).choose (2 * k - 2) : ℝ) := by
          exact_mod_cast choose_two_mul_le q k hk1 hkq
        have hv_eq : v ^ (2 * q - 2) * (v⁻¹) ^ (2 * k - 2) = v ^ (2 * q - 2 * k) := by
          have hexp : 2 * q - 2 = (2 * q - 2 * k) + (2 * k - 2) := by omega
          rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hv_pos.ne', one_pow, mul_one]
        calc ((2 * q).choose (2 * k) : ℝ) * v ^ (2 * q - 2 * k)
            ≤ (2 * (q : ℝ) ^ 2 * ((2 * q - 2).choose (2 * k - 2) : ℝ)) * v ^ (2 * q - 2 * k) :=
              mul_le_mul_of_nonneg_right hc_le (pow_nonneg hv0 _)
          _ = 2 * (q : ℝ) ^ 2 * v ^ (2 * q - 2) *
                (((2 * q - 2).choose (2 * k - 2) : ℝ) * (v⁻¹) ^ (2 * k - 2)) := by
              rw [← hv_eq]; ring
      have h2 : ∑ k ∈ Icc 1 q, (((2 * q - 2).choose (2 * k - 2) : ℝ) * (v⁻¹) ^ (2 * k - 2)) ≤
          (1 + v⁻¹) ^ (2 * q - 2) := by
        rw [show 1 + v⁻¹ = v⁻¹ + 1 by ring, add_pow]
        have himg : (Icc 1 q).image (fun k => 2 * k - 2) ⊆ range (2 * q - 1) := by
          intro j hj
          rcases mem_image.mp hj with ⟨k, hk, rfl⟩
          rw [mem_range]; have := mem_Icc.mp hk; omega
        have hsum_img : ∑ k ∈ Icc 1 q,
            (((2 * q - 2).choose (2 * k - 2) : ℝ) * (v⁻¹) ^ (2 * k - 2)) =
            ∑ j ∈ (Icc 1 q).image (fun k => 2 * k - 2),
              ((2 * q - 2).choose j : ℝ) * (v⁻¹) ^ j := by
          symm
          refine Finset.sum_image fun a ha b hb h => ?_
          have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
        rw [hsum_img]
        have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j => ((2 * q - 2).choose j : ℝ) * (v⁻¹) ^ j) himg fun j _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr hv0) _)
        have heq_range : range (2 * q - 2 + 1) = range (2 * q - 1) := by congr 1; omega
        rw [heq_range]
        refine hsub_le.trans (le_of_eq (sum_congr rfl fun j _ => by
          rw [one_pow, mul_one, mul_comm]))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hexp_bd : (1 + v⁻¹) ^ (2 * q - 2) ≤ t⁻¹ ^ 2 := by
      have h1 : (1 + v⁻¹) ^ (2 * q - 2) ≤ Real.exp (((2 * q - 2 : ℕ) : ℝ) * v⁻¹) := by
        calc (1 + v⁻¹) ^ (2 * q - 2)
            ≤ (Real.exp v⁻¹) ^ (2 * q - 2) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp v⁻¹]) _
          _ = Real.exp (((2 * q - 2 : ℕ) : ℝ) * v⁻¹) := (Real.exp_nat_mul v⁻¹ _).symm
      have h2 : ((2 * q - 2 : ℕ) : ℝ) * v⁻¹ ≤ Real.log (t⁻¹) := by
        have hcast : ((2 * q - 2 : ℕ) : ℝ) = 2 * ((q : ℝ) - 1) := by
          have : (2 * q - 2 : ℕ) + 2 = 2 * q := by omega
          have hR : ((2 * q - 2 : ℕ) : ℝ) + 2 = 2 * (q : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast, ← div_eq_mul_inv, div_le_iff₀ hv_pos]
        have hvc' : 4 * ((q : ℝ) - 1) / Real.log (t⁻¹) < v := by
          simp only [c, hinv_t] at hvc; linarith
        have := (div_lt_iff₀ hlog_pos).mp hvc'
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hq_ge : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
        nlinarith
      have h3 : Real.exp (((2 * q - 2 : ℕ) : ℝ) * v⁻¹) ≤ t⁻¹ := by
        calc Real.exp (((2 * q - 2 : ℕ) : ℝ) * v⁻¹)
            ≤ Real.exp (Real.log (t⁻¹)) := Real.exp_le_exp.mpr h2
          _ = t⁻¹ := Real.exp_log (inv_pos.mpr ht0)
      have h4 : t⁻¹ ≤ t⁻¹ ^ 2 := by
        have ht1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr (by linarith)
        nlinarith
      exact h1.trans (h3.trans h4)
    have hcoeff_eq : 2 * (q : ℝ) ^ 2 * t⁻¹ ^ 2 = (q : ℝ) / ρ ^ 2 := by
      rw [ht_def, inv_pow, mul_pow, Real.sq_sqrt h2q_pos.le]
      field_simp
    rw [hbin_even]
    calc ∑ k ∈ Icc 1 q, ((2 * q).choose (2 * k) : ℝ) * v ^ (2 * q - 2 * k)
        ≤ 2 * (q : ℝ) ^ 2 * v ^ (2 * q - 2) * (1 + v⁻¹) ^ (2 * q - 2) := hsum_le
      _ ≤ 2 * (q : ℝ) ^ 2 * v ^ (2 * q - 2) * t⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = ((q : ℝ) / ρ ^ 2) * v ^ (2 * q - 2) := by rw [← hcoeff_eq]; ring
      _ ≤ ((q : ℝ) / ρ ^ 2) * v ^ (2 * q - 2) + c ^ (2 * q) := by
          linarith [pow_nonneg (show 0 ≤ c by linarith) (2 * q)]

/-- Euclidean squared norm of a finite real vector. -/
def vecNormSq {κ : Type*} [Fintype κ] (x : κ → ℝ) : ℝ :=
  ∑ i : κ, x i ^ 2

theorem vecNormSq_nonneg {κ : Type*} [Fintype κ] (x : κ → ℝ) : 0 ≤ vecNormSq x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- One-coordinate vector-valued sparse-Rademacher hypercontractivity on `κ → ℝ`. -/
theorem vec_one_coord {κ : Type*} [Fintype κ] {p ρ : ℝ} {q : ℕ}
    (hp0 : 0 < p) (hq : 1 ≤ q) (hρ0 : 0 < ρ)
    (hρ_hi : ρ < 1 / (3 * Real.sqrt (2 * (q : ℝ)))) (a b : κ → ℝ) :
    let c : ℝ := 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ)))
    ∑ l : RademacherSign,
        sparseWeight p l * (vecNormSq (fun i => a i + ρ * l.toReal * b i)) ^ q ≤
      (vecNormSq a + p * vecNormSq b) ^ q + (ρ * c) ^ (2 * q) * p * (vecNormSq b) ^ q := by
  intro c
  have huniv : (univ : Finset RademacherSign) = {.neg, .zero, .pos} := rfl
  rw [huniv]
  simp only [sum_insert, mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    sum_singleton, sparseWeight, RademacherSign.toReal_neg, RademacherSign.toReal_zero,
    RademacherSign.toReal_pos, mul_zero, zero_mul, add_zero, mul_one, mul_neg, neg_mul]
  set A : ℝ := vecNormSq a + ρ ^ 2 * vecNormSq b
  set B : ℝ := 2 * ρ * ∑ i : κ, a i * b i
  set na : ℝ := Real.sqrt (vecNormSq a)
  set nb : ℝ := Real.sqrt (vecNormSq b)
  set C : ℝ := 2 * ρ * na * nb
  have hA0 : 0 ≤ A :=
    add_nonneg (vecNormSq_nonneg a) (mul_nonneg (sq_nonneg ρ) (vecNormSq_nonneg b))
  have hC0 : 0 ≤ C := by positivity
  have hna2 : na ^ 2 = vecNormSq a := Real.sq_sqrt (vecNormSq_nonneg a)
  have hnb2 : nb ^ 2 = vecNormSq b := Real.sq_sqrt (vecNormSq_nonneg b)
  have hcs : |B| ≤ C := by
    have hsq : (∑ i : κ, a i * b i) ^ 2 ≤ vecNormSq a * vecNormSq b :=
      Finset.sum_mul_sq_le_sq_mul_sq univ a b
    have habs : |∑ i : κ, a i * b i| ≤ na * nb := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (vecNormSq_nonneg a)]
      exact Real.sqrt_le_sqrt hsq
    calc |B| = 2 * ρ * |∑ i : κ, a i * b i| := by
            rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hρ0)]
      _ ≤ 2 * ρ * (na * nb) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = C := by ring
  have hplus : vecNormSq (fun i => a i + ρ * b i) = A + B := by
    simp only [vecNormSq, A, B]
    have : ∀ i : κ, (a i + ρ * b i) ^ 2 = a i ^ 2 + ρ ^ 2 * b i ^ 2 + 2 * ρ * (a i * b i) :=
      fun i => by ring
    simp_rw [this, sum_add_distrib, ← Finset.mul_sum]
  have hminus : vecNormSq (fun i => a i + -(ρ * b i)) = A - B := by
    simp only [vecNormSq, A, B]
    have : ∀ i : κ, (a i + -(ρ * b i)) ^ 2 = a i ^ 2 + ρ ^ 2 * b i ^ 2 - 2 * ρ * (a i * b i) :=
      fun i => by ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]
  have hsymm : (A + B) ^ q + (A - B) ^ q ≤ (A + C) ^ q + (A - C) ^ q := by
    rw [add_pow, show A - B = A + (-B) by ring, add_pow,
      add_pow, show A - C = A + (-C) by ring, add_pow, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hL : A ^ j * B ^ (q - j) * (q.choose j : ℝ) +
        A ^ j * (-B) ^ (q - j) * (q.choose j : ℝ) =
        A ^ j * (q.choose j : ℝ) * (B ^ (q - j) + (-B) ^ (q - j)) := by ring
    have hR : A ^ j * C ^ (q - j) * (q.choose j : ℝ) +
        A ^ j * (-C) ^ (q - j) * (q.choose j : ℝ) =
        A ^ j * (q.choose j : ℝ) * (C ^ (q - j) + (-C) ^ (q - j)) := by ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases he : Even (q - j)
    · rw [he.neg_pow, he.neg_pow, ← he.pow_abs B, ← he.pow_abs C]
      have hcs' : |B| ≤ |C| := by rwa [abs_of_nonneg hC0]
      have := pow_le_pow_left₀ (abs_nonneg B) hcs' (q - j)
      linarith
    · have ho : Odd (q - j) := Nat.not_even_iff_odd.mp he
      rw [ho.neg_pow, ho.neg_pow]
      linarith
  have hAC1 : (A + C) ^ q = (na + ρ * nb) ^ (2 * q) := by
    rw [pow_mul]
    congr 1
    calc A + C = na ^ 2 + ρ ^ 2 * nb ^ 2 + 2 * ρ * na * nb := by rw [hna2, hnb2]
      _ = (na + ρ * nb) ^ 2 := by ring
  have hAC2 : (A - C) ^ q = (na - ρ * nb) ^ (2 * q) := by
    rw [pow_mul]
    congr 1
    calc A - C = na ^ 2 + ρ ^ 2 * nb ^ 2 - 2 * ρ * na * nb := by rw [hna2, hnb2]
      _ = (na - ρ * nb) ^ 2 := by ring
  have hscalar := scalar_one_coord hp0 hq hρ0 hρ_hi
    (Real.sqrt_nonneg (vecNormSq a)) (Real.sqrt_nonneg (vecNormSq b))
  have hna2q : na ^ (2 * q) = (vecNormSq a) ^ q := by rw [pow_mul, hna2]
  have hnb2q : nb ^ (2 * q) = (vecNormSq b) ^ q := by rw [pow_mul, hnb2]
  rw [hplus, hminus]
  calc (p / 2) * (A - B) ^ q + ((1 - p) * (vecNormSq a) ^ q + (p / 2) * (A + B) ^ q)
      = (1 - p) * (vecNormSq a) ^ q + (p / 2) * ((A + B) ^ q + (A - B) ^ q) := by ring
    _ ≤ (1 - p) * (vecNormSq a) ^ q + (p / 2) * ((A + C) ^ q + (A - C) ^ q) := by
        linarith [mul_le_mul_of_nonneg_left hsymm (show 0 ≤ p / 2 by positivity)]
    _ = (1 - p) * na ^ (2 * q) +
          (p / 2) * ((na + ρ * nb) ^ (2 * q) + (na - ρ * nb) ^ (2 * q)) := by
        rw [hna2q, hAC1, hAC2]
    _ ≤ (na ^ 2 + p * nb ^ 2) ^ q + (ρ * c) ^ (2 * q) * p * nb ^ (2 * q) := hscalar
    _ = (vecNormSq a + p * vecNormSq b) ^ q + (ρ * c) ^ (2 * q) * p * (vecNormSq b) ^ q := by
        rw [hna2, hnb2, hnb2q]

/-- Evaluation of a vector-valued multilinear polynomial `P : Finset (Fin N) → κ → ℝ` with noise
parameter `ρ` at `z : Fin N → RademacherSign`. -/
def evalNoise {N : ℕ} {κ : Type*} (ρ : ℝ) (P : Finset (Fin N) → κ → ℝ)
    (z : Fin N → RademacherSign) (k : κ) : ℝ :=
  ∑ S : Finset (Fin N), P S k * ρ ^ S.card * ∏ i ∈ S, (z i).toReal

/-- Vector-valued sharp hypercontractivity for multilinear functions of `N` independent `p`-sparse
Rademacher variables. -/
theorem multilinear_vec (N : ℕ) :
    ∀ {κ : Type} [Fintype κ] {p ρ : ℝ} {q : ℕ},
      0 < p → p ≤ 1 → 1 ≤ q → 0 < ρ → ρ < 1 / (3 * Real.sqrt (2 * (q : ℝ))) →
      ∀ (P : Finset (Fin N) → κ → ℝ),
        let c : ℝ := 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ)))
        sparseExpect p (fun z => (vecNormSq (evalNoise ρ P z)) ^ q) ≤
          ∑ S : Finset (Fin N),
            (ρ * c) ^ (2 * q * S.card) * p ^ S.card *
              (∑ T ∈ univ.filter (S ⊆ ·), p ^ (T.card - S.card) * vecNormSq (P T)) ^ q := by
  induction N with
  | zero =>
    intro κ _ p ρ q _ _ _ _ _ P c
    rw [sparseExpect_fin_zero]
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [mem_univ, mem_singleton, true_iff]
      ext i; exact i.elim0
    have heval : evalNoise ρ P Fin.elim0 = P ∅ := by
      funext k
      simp only [evalNoise, huniv, sum_singleton, card_empty, pow_zero, mul_one, prod_empty]
    have hdef : (default : Finset (Fin 0)) = ∅ := rfl
    simp [heval, hdef]
  | succ N ih =>
    intro κ _ p ρ q hp0 hp1 hq hρ0 hρ_hi P c
    let emb : Fin N ↪ Fin (N + 1) := Fin.succEmb N
    let pre : Finset (Fin (N + 1)) → Finset (Fin N) := fun T => univ.filter fun j => j.succ ∈ T
    have hemb_apply (j : Fin N) : emb j = j.succ := rfl
    have hpre_map_not0 (T : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∉ T) :
        (pre T).map emb = T := by
      ext x
      simp only [mem_map, pre, mem_filter, mem_univ, true_and, hemb_apply]
      refine Fin.cases ?_ (fun j => ?_) x
      · constructor
        · rintro ⟨j, _, hj⟩; exact absurd hj (Fin.succ_ne_zero j)
        · intro hx; exact absurd hx h0
      · constructor
        · rintro ⟨j', hj', heq⟩; exact Fin.succ_injective N heq ▸ hj'
        · intro hj; exact ⟨j, hj, rfl⟩
    have hpre_map_mem0 (T : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∈ T) :
        insert 0 ((pre T).map emb) = T := by
      ext x
      simp only [mem_insert, mem_map, pre, mem_filter, mem_univ, true_and, hemb_apply]
      refine Fin.cases ?_ (fun j => ?_) x
      · simp [h0]
      · constructor
        · rintro (h0' | ⟨j', hj', heq⟩)
          · exact absurd h0' (Fin.succ_ne_zero j)
          · exact Fin.succ_injective N heq ▸ hj'
        · intro hj; exact Or.inr ⟨j, hj, rfl⟩
    let A : Finset (Fin N) → κ → ℝ := fun S => P (S.map emb)
    let B : Finset (Fin N) → κ → ℝ := fun S => P (insert 0 (S.map emb))
    let F : Finset (Fin N) → (κ ⊕ κ) → ℝ := fun S =>
      Sum.elim (A S) (fun k => Real.sqrt p * B S k)
    have h0_not_map (S : Finset (Fin N)) : (0 : Fin (N + 1)) ∉ S.map emb := by
      simp [emb]
    have heval_split (l : RademacherSign) (z' : Fin N → RademacherSign) (k : κ) :
        evalNoise ρ P (Fin.cons l z') k =
          evalNoise ρ A z' k + ρ * l.toReal * evalNoise ρ B z' k := by
      simp only [evalNoise]
      have hpart : (univ : Finset (Finset (Fin (N + 1)))) =
          (univ.filter fun T : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∉ T) ∪
          (univ.filter fun T : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∈ T) := by
        ext T; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; tauto
      have hdisj : Disjoint
          (univ.filter fun T : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∉ T)
          (univ.filter fun T : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∈ T) := by
        rw [Finset.disjoint_left]; intro T h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      conv_lhs => arg 1; rw [hpart]
      rw [sum_union hdisj]
      congr 1
      · symm
        refine Finset.sum_bij (fun S _ => S.map emb) ?_ ?_ ?_ ?_
        · intro S _; exact mem_filter.mpr ⟨mem_univ _, h0_not_map S⟩
        · intro S₁ _ S₂ _ h; exact Finset.map_injective emb h
        · intro T hT
          exact ⟨pre T, mem_univ _, hpre_map_not0 T (mem_filter.mp hT).2⟩
        · intro S _
          simp only [A, card_map, prod_map, hemb_apply, Fin.cons_succ]
      · rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun S _ => insert 0 (S.map emb)) ?_ ?_ ?_ ?_
        · intro S _; exact mem_filter.mpr ⟨mem_univ _, mem_insert_self 0 _⟩
        · intro S₁ _ S₂ _ h
          have h' : S₁.map emb = S₂.map emb := by
            have := congrArg (fun T => T.erase 0) h
            simpa only [erase_insert (h0_not_map S₁), erase_insert (h0_not_map S₂)] using this
          exact Finset.map_injective emb h'
        · intro T hT
          exact ⟨pre T, mem_univ _, hpre_map_mem0 T (mem_filter.mp hT).2⟩
        · intro S _
          simp only [B, card_insert_of_notMem (h0_not_map S), prod_insert (h0_not_map S),
            card_map, prod_map, hemb_apply, Fin.cons_zero, Fin.cons_succ, pow_succ]
          ring
    have hnormF (z' : Fin N → RademacherSign) :
        vecNormSq (evalNoise ρ F z') =
          vecNormSq (evalNoise ρ A z') + p * vecNormSq (evalNoise ρ B z') := by
      simp only [vecNormSq, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl fun k _ => by simp [evalNoise, F]
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have hlin : evalNoise ρ F z' (Sum.inr k) = Real.sqrt p * evalNoise ρ B z' k := by
          simp only [evalNoise, F, Sum.elim_inr, Finset.mul_sum]
          refine sum_congr rfl fun S _ => by ring
        rw [hlin, mul_pow, Real.sq_sqrt hp0.le]
    have hstep1 : sparseExpect p (fun z => (vecNormSq (evalNoise ρ P z)) ^ q) ≤
        sparseExpect p (fun z' => (vecNormSq (evalNoise ρ F z')) ^ q) +
          (ρ * c) ^ (2 * q) * p * sparseExpect p (fun z' => (vecNormSq (evalNoise ρ B z')) ^ q)
            := by
      rw [sparseExpect_fin_succ, ← sparseExpect_mul_left, ← sparseExpect_add]
      refine sparseExpect_mono hp0.le hp1 fun z' => ?_
      have hcoord := vec_one_coord hp0 hq hρ0 hρ_hi (evalNoise ρ A z') (evalNoise ρ B z')
      rw [← hnormF z'] at hcoord
      refine le_trans (le_of_eq ?_) hcoord
      refine sum_congr rfl fun l _ => ?_
      congr 3
      funext k
      exact heval_split l z' k
    have hihF := ih hp0 hp1 hq hρ0 hρ_hi F
    have hihB := ih hp0 hp1 hq hρ0 hρ_hi B
    have hcomb : sparseExpect p (fun z => (vecNormSq (evalNoise ρ P z)) ^ q) ≤
        (∑ S' : Finset (Fin N), (ρ * c) ^ (2 * q * S'.card) * p ^ S'.card *
          (∑ T' ∈ univ.filter (S' ⊆ ·), p ^ (T'.card - S'.card) * vecNormSq (F T')) ^ q) +
        (ρ * c) ^ (2 * q) * p *
          (∑ S' : Finset (Fin N), (ρ * c) ^ (2 * q * S'.card) * p ^ S'.card *
            (∑ T' ∈ univ.filter (S' ⊆ ·), p ^ (T'.card - S'.card) * vecNormSq (B T')) ^ q) := by
      have hB_sc := mul_le_mul_of_nonneg_left hihB
        (show 0 ≤ (ρ * c) ^ (2 * q) * p by
          have : 0 ≤ (ρ * c) ^ (2 * q) := (even_two_mul q).pow_nonneg _
          exact mul_nonneg this hp0.le)
      linarith
    refine hcomb.trans (le_of_eq ?_)
    have hpartS : (univ : Finset (Finset (Fin (N + 1)))) =
        (univ.filter fun S : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∉ S) ∪
        (univ.filter fun S : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∈ S) := by
      ext S; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; tauto
    have hdisjS : Disjoint
        (univ.filter fun S : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∉ S)
        (univ.filter fun S : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∈ S) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    conv_rhs => arg 1; rw [hpartS]
    rw [sum_union hdisjS]
    congr 1
    · refine Finset.sum_bij (fun S' _ => S'.map emb) ?_ ?_ ?_ ?_
      · intro S' _; exact mem_filter.mpr ⟨mem_univ _, h0_not_map S'⟩
      · intro S₁ _ S₂ _ h; exact Finset.map_injective emb h
      · intro S hS
        exact ⟨pre S, mem_univ _, hpre_map_not0 S (mem_filter.mp hS).2⟩
      · intro S' _
        rw [card_map]
        congr 2
        have hFsq (T' : Finset (Fin N)) :
            vecNormSq (F T') = vecNormSq (A T') + p * vecNormSq (B T') := by
          simp only [vecNormSq, Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr]
          congr 1
          rw [Finset.mul_sum]
          refine sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt hp0.le]
        simp_rw [hFsq, mul_add, sum_add_distrib]
        have hpartT : (univ.filter fun T : Finset (Fin (N + 1)) => S'.map emb ⊆ T) =
            (univ.filter fun T : Finset (Fin (N + 1)) => S'.map emb ⊆ T ∧ (0 : Fin (N + 1)) ∉ T) ∪
            (univ.filter fun T : Finset (Fin (N + 1)) => S'.map emb ⊆ T ∧
              (0 : Fin (N + 1)) ∈ T) := by
          ext T; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
        have hdisjT : Disjoint
            (univ.filter fun T : Finset (Fin (N + 1)) => S'.map emb ⊆ T ∧ (0 : Fin (N + 1)) ∉ T)
            (univ.filter fun T : Finset (Fin (N + 1)) => S'.map emb ⊆ T ∧
              (0 : Fin (N + 1)) ∈ T) := by
          rw [Finset.disjoint_left]; intro T h1 h2
          exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
        conv_rhs => arg 1; rw [hpartT]
        rw [sum_union hdisjT]
        congr 1
        · refine Finset.sum_bij (fun T' _ => T'.map emb) ?_ ?_ ?_ ?_
          · intro T' hT'
            exact mem_filter.mpr ⟨mem_univ _,
              Finset.map_subset_map.mpr (mem_filter.mp hT').2, h0_not_map T'⟩
          · intro _ _ _ _ h; exact Finset.map_injective emb h
          · intro T hT
            rcases mem_filter.mp hT with ⟨_, hST, h0T⟩
            refine ⟨pre T, mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩, hpre_map_not0 T h0T⟩
            exact mem_filter.mpr ⟨mem_univ _, hST (mem_map.mpr ⟨j, hj, rfl⟩)⟩
          · intro T' _; simp only [A, card_map]
        · refine Finset.sum_bij (fun T' _ => insert 0 (T'.map emb)) ?_ ?_ ?_ ?_
          · intro T' hT'
            exact mem_filter.mpr ⟨mem_univ _,
              (Finset.map_subset_map.mpr (mem_filter.mp hT').2).trans (subset_insert 0 _),
              mem_insert_self 0 _⟩
          · intro T₁ _ T₂ _ h
            have h' : T₁.map emb = T₂.map emb := by
              have := congrArg (fun T => T.erase 0) h
              simpa only [erase_insert (h0_not_map T₁), erase_insert (h0_not_map T₂)] using this
            exact Finset.map_injective emb h'
          · intro T hT
            rcases mem_filter.mp hT with ⟨_, hST, h0T⟩
            refine ⟨pre T, mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩, hpre_map_mem0 T h0T⟩
            exact mem_filter.mpr ⟨mem_univ _, hST (mem_map.mpr ⟨j, hj, rfl⟩)⟩
          · intro T' hT'
            have hle : S'.card ≤ T'.card := card_le_card (mem_filter.mp hT').2
            rw [card_insert_of_notMem (h0_not_map T'), card_map,
              show T'.card + 1 - S'.card = (T'.card - S'.card) + 1 by omega, pow_succ]
            simp only [B]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S' _ => insert 0 (S'.map emb)) ?_ ?_ ?_ ?_
      · intro S' _; exact mem_filter.mpr ⟨mem_univ _, mem_insert_self 0 _⟩
      · intro S₁ _ S₂ _ h
        have h' : S₁.map emb = S₂.map emb := by
          have := congrArg (fun T => T.erase 0) h
          simpa only [erase_insert (h0_not_map S₁), erase_insert (h0_not_map S₂)] using this
        exact Finset.map_injective emb h'
      · intro S hS
        exact ⟨pre S, mem_univ _, hpre_map_mem0 S (mem_filter.mp hS).2⟩
      · intro S' _
        have hcard : (insert 0 (S'.map emb)).card = S'.card + 1 := by
          rw [card_insert_of_notMem (h0_not_map S'), card_map]
        have hsum_B :
            ∑ T' ∈ univ.filter (S' ⊆ ·), p ^ (T'.card - S'.card) * vecNormSq (B T') =
              ∑ T ∈ univ.filter (insert 0 (S'.map emb) ⊆ ·),
                p ^ (T.card - (insert 0 (S'.map emb)).card) * vecNormSq (P T) := by
          refine Finset.sum_bij (fun T' _ => insert 0 (T'.map emb)) ?_ ?_ ?_ ?_
          · intro T' hT'
            exact mem_filter.mpr ⟨mem_univ _,
              insert_subset_insert 0 (Finset.map_subset_map.mpr (mem_filter.mp hT').2)⟩
          · intro T₁ _ T₂ _ h
            have h' : T₁.map emb = T₂.map emb := by
              have := congrArg (fun T => T.erase 0) h
              simpa only [erase_insert (h0_not_map T₁), erase_insert (h0_not_map T₂)] using this
            exact Finset.map_injective emb h'
          · intro T hT
            have hsub := (mem_filter.mp hT).2
            have h0T : (0 : Fin (N + 1)) ∈ T := hsub (mem_insert_self 0 _)
            refine ⟨pre T, mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩, hpre_map_mem0 T h0T⟩
            exact mem_filter.mpr ⟨mem_univ _,
              hsub (mem_insert_of_mem (mem_map.mpr ⟨j, hj, rfl⟩))⟩
          · intro T' _
            rw [card_insert_of_notMem (h0_not_map T'), card_map, hcard, Nat.add_sub_add_right]
        rw [hsum_B, hcard, mul_add, pow_add, pow_succ]
        ring

end CslibFrontier.BooleanAnalysis.SparseRademacher
