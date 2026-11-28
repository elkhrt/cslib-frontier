/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement

/-!
# Weak polynomial representations modulo composite integers and Davenport zero-sum bounds

A function `f : {0, 1}^n → ZMod m` *weakly represents* a Boolean function `g : {0, 1}^n → Bool`
modulo `m` when the images of `g⁻¹(false)` and `g⁻¹(true)` under `f` are disjoint
(`WeaklyRepresents`). The minimal polynomial degree of a weak representation modulo `m` is the
*weak degree* `weakDegree g m`.

This module develops three foundational tools for analyzing weak representations and zero sets of
low-degree polynomials modulo composite integers:

* **Weak representation and weak degree**: characterization via disjoint images
  (`weaklyRepresents_iff_disjoint_images`), specialization to the `n`-bit Boolean OR function
  `Cslib.threshold n 1` (`weaklyRepresents_threshold_one_iff`), and existence and minimality of
  `weakDegree`.
* **Fourier zero-counting identities on the Boolean cube**: exact representation of the zero
  density of any `f : {0, 1}^n → ZMod m` as an average of additive-character expectations
  (`card_zeros_eq_expect_stdAddChar`, `card_zeros_eq_one_div_add_expect_stdAddChar`), together
  with the factor-splitting identity for a modulus factorization `m = m₁ * m₂`
  (`card_zeros_split_factor`).
* **Davenport constant and Boolean zero-sum counting**: the Davenport constant `davenportConst G`
  of a finite abelian group `G`, the logarithmic upper bound in terms of group exponent and order
  via iterative character annihilation (`davenportConst_le_log`, `davenportConst_le_logb`), and
  Hamming-ball covering lower bounds on the number of Boolean zero-sum solutions
  (`card_zeroSumSolns_mul_ball_ge`, `card_zeroSumSolns_ge`).

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.WeaklyRepresents`
* `CslibFrontier.Foundations.BooleanAnalysis.weakDegree`
* `CslibFrontier.Foundations.BooleanAnalysis.HasNontrivialZeroSum`
* `CslibFrontier.Foundations.BooleanAnalysis.davenportConst`
* `CslibFrontier.Foundations.BooleanAnalysis.zeroSumSolns`

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.weaklyRepresents_iff_disjoint_images`
* `CslibFrontier.Foundations.BooleanAnalysis.weaklyRepresents_threshold_one_iff`
* `CslibFrontier.Foundations.BooleanAnalysis.card_zeros_eq_expect_stdAddChar`
* `CslibFrontier.Foundations.BooleanAnalysis.card_zeros_split_factor`
* `CslibFrontier.Foundations.BooleanAnalysis.davenportConst_le_log`
* `CslibFrontier.Foundations.BooleanAnalysis.davenportConst_le_logb`
* `CslibFrontier.Foundations.BooleanAnalysis.card_zeroSumSolns_mul_ball_ge`
* `CslibFrontier.Foundations.BooleanAnalysis.card_zeroSumSolns_ge`
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset
open scoped BigOperators

/-! ### 1. Weak polynomial representation and weak degree modulo `m` -/

/-- A function `f : {0, 1}^n → ZMod m` weakly represents a Boolean function `g` modulo `m` if there
exists a subset `A ⊆ ZMod m` such that `g x = false ↔ f x ∈ A` for all `x ∈ {0, 1}^n`. -/
@[expose] def WeaklyRepresents {n m : ℕ} (f : Cslib.BitString n → ZMod m)
    (g : Cslib.BooleanFunction n) : Prop :=
  ∃ A : Set (ZMod m), ∀ x : Cslib.BitString n, g x = false ↔ f x ∈ A

theorem weaklyRepresents_iff_disjoint_images {n m : ℕ} (f : Cslib.BitString n → ZMod m)
    (g : Cslib.BooleanFunction n) :
    WeaklyRepresents f g ↔
      ∀ x y : Cslib.BitString n, g x = false → g y = true → f x ≠ f y := by
  constructor
  · rintro ⟨A, hA⟩ x y hx hy hxy
    have h1 : f x ∈ A := (hA x).mp hx
    have h2 : f y ∉ A := by
      intro hmem
      have := (hA y).mpr hmem
      simp [hy] at this
    exact h2 (hxy ▸ h1)
  · intro h
    refine ⟨{a : ZMod m | ∃ x : Cslib.BitString n, g x = false ∧ f x = a}, fun x => ?_⟩
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hfy⟩
      by_contra hgx
      have hgt : g x = true := by cases hgx' : g x <;> simp_all
      exact h y x hy hgt hfy

theorem weaklyRepresents_threshold_one_iff {n m : ℕ} (f : Cslib.BitString n → ZMod m) :
    WeaklyRepresents f (Cslib.threshold n 1) ↔
      ∀ x : Cslib.BitString n, (∃ i, x i = true) → f x ≠ f (fun _ => false) := by
  rw [weaklyRepresents_iff_disjoint_images]
  have h0 : Cslib.threshold n 1 (fun _ => false) = false := by
    simp [Cslib.threshold_one_right]
  constructor
  · intro h x hx
    have hxt : Cslib.threshold n 1 x = true := by
      simp [Cslib.threshold_one_right, hx]
    exact (h (fun _ => false) x h0 hxt).symm
  · intro h x y hx hy
    have hxf : x = fun _ => false := by
      funext i
      by_contra hxi
      have hxtrue : x i = true := by cases hxi' : x i <;> simp_all
      have : Cslib.threshold n 1 x = true := by
        rw [Cslib.threshold_one_right, decide_eq_true_iff]
        exact ⟨i, hxtrue⟩
      simp [hx] at this
    have hyt : ∃ i, y i = true := by
      simpa [Cslib.threshold_one_right] using hy
    subst hxf
    exact (h y hyt).symm

/-- Every Boolean function on `n` bits is weakly represented modulo `m ≥ 2` by a polynomial of
degree at most `n`. -/
theorem exists_weaklyRepresents_lowDegree {n m : ℕ} (hm : 2 ≤ m) (g : Cslib.BooleanFunction n) :
    ∃ d : ℕ, ∃ f : Cslib.BitString n → ZMod m,
      f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d ∧ WeaklyRepresents f g := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨n, fun x => Cslib.BitString.bitVal (ZMod m) (g x), ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      Cslib.BitString.mem_lowDegree_self (R := ZMod m) (ι := Fin n)
        (fun x => Cslib.BitString.bitVal (ZMod m) (g x))
  · refine ⟨{0}, fun x => ?_⟩
    cases hgx : g x <;> simp [Cslib.BitString.bitVal, hgx]

/-- The weak degree of a Boolean function `g` modulo `m`: the least degree `d` of a polynomial
`f ∈ lowDegree (ZMod m) (Fin n) d` weakly representing `g` (taking `0` if none exists). -/
noncomputable def weakDegree {n : ℕ} (g : Cslib.BooleanFunction n) (m : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ d, ∃ f : Cslib.BitString n → ZMod m,
        f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d ∧ WeaklyRepresents f g
      then Nat.find h else 0

theorem weakDegree_le_of_weaklyRepresents {n m d : ℕ} {g : Cslib.BooleanFunction n}
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d) (hrep : WeaklyRepresents f g) :
    weakDegree g m ≤ d := by
  classical
  have hex : ∃ d', ∃ f' : Cslib.BitString n → ZMod m,
      f' ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d' ∧ WeaklyRepresents f' g :=
    ⟨d, f, hf, hrep⟩
  unfold weakDegree
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨f, hf, hrep⟩

theorem exists_weaklyRepresents_of_two_le {n m : ℕ} (hm : 2 ≤ m) (g : Cslib.BooleanFunction n) :
    ∃ f : Cslib.BitString n → ZMod m,
      f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) (weakDegree g m) ∧ WeaklyRepresents f g := by
  classical
  have hex := exists_weaklyRepresents_lowDegree hm g
  unfold weakDegree
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-! ### 2. Fourier zero-counting identities on `{0, 1}^n` -/

private lemma stdAddChar_ne_one_of_ne_zero {m : ℕ} [NeZero m] {y : ZMod m} (hy : y ≠ 0) :
    ZMod.stdAddChar y ≠ (1 : ℂ) := by
  intro h1
  have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h0 =>
    hy (by rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero])
  have hylt : y.val < m := ZMod.val_lt y
  have hcoe : y = ((y.val : ℤ) : ZMod m) := by simp
  rw [hcoe, ZMod.stdAddChar_coe, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdiv : ((y.val : ℤ) : ℂ) / (m : ℂ) = (k : ℂ) := by
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((y.val : ℤ) : ℂ) / (m : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      linear_combination hk
    exact mul_left_cancel₀ h2piI hmul
  have hmul_c : ((y.val : ℤ) : ℂ) = ((k * (m : ℤ) : ℤ) : ℂ) := by
    push_cast
    exact (div_eq_iff hm0).mp hdiv
  have hmul_z : (y.val : ℤ) = k * (m : ℤ) := Int.cast_injective hmul_c
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hk_pos : 1 ≤ k := by nlinarith
  have hy_ge : (m : ℤ) ≤ (y.val : ℤ) := by nlinarith
  have hy_lt_z : (y.val : ℤ) < (m : ℤ) := by exact_mod_cast hylt
  omega

private lemma sum_stdAddChar_mul_eq_ite {m : ℕ} [NeZero m] (y : ZMod m) :
    (∑ j : ZMod m, ZMod.stdAddChar (j * y)) = if y = 0 then (m : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy; simp [ZMod.card]
  · simp only [hy, ↓reduceIte]
    have hne1 : ZMod.stdAddChar y ≠ (1 : ℂ) := stdAddChar_ne_one_of_ne_zero hy
    have hshift : ZMod.stdAddChar y * ∑ j : ZMod m, ZMod.stdAddChar (j * y) =
        ∑ j : ZMod m, ZMod.stdAddChar (j * y) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : ZMod m,
          ZMod.stdAddChar y * ZMod.stdAddChar (j * y) = ZMod.stdAddChar ((j + 1) * y) := fun j => by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun _ => rfl)
    have hmul0 : (ZMod.stdAddChar y - 1) * ∑ j : ZMod m, ZMod.stdAddChar (j * y) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

/-- Fourier zero-counting identity on the Boolean cube:
`(1 / 2^n) * #{x | f x = 0} = (1 / m) * ∑_{j : ZMod m} 𝔼_x e_m(j * f(x))`. -/
theorem card_zeros_eq_expect_stdAddChar {n m : ℕ} (hm : 1 ≤ m)
    (f : Cslib.BitString n → ZMod m) :
    have : NeZero m := ⟨by omega⟩
    (((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℂ) / ((2 : ℂ) ^ n)) =
      (1 / (m : ℂ)) * ∑ j : ZMod m, 𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n : (Fintype.card (Cslib.BitString n) : ℂ) = (2 : ℂ) ^ n := by
    have hcard : Fintype.card (Cslib.BitString n) = 2 ^ n := by
      change Fintype.card (Fin n → Bool) = 2 ^ n
      simp [Fintype.card_bool, Fintype.card_fin]
    simp [hcard]
  simp_rw [Fintype.expect_eq_sum_div_card, h2n, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Cslib.BitString n,
      (∑ j : ZMod m, ZMod.stdAddChar (j * f x)) = if f x = 0 then (m : ℂ) else 0 :=
    fun x => sum_stdAddChar_mul_eq_ite (f x)
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp [hm0]

/-- Split `j = 0` form of the Boolean-cube zero-counting identity. -/
theorem card_zeros_eq_one_div_add_expect_stdAddChar {n m : ℕ} (hm : 1 ≤ m)
    (f : Cslib.BitString n → ZMod m) :
    have : NeZero m := ⟨by omega⟩
    (((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℂ) / ((2 : ℂ) ^ n)) =
      (1 / (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.erase (0 : ZMod m),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x) := by
  have : NeZero m := ⟨by omega⟩
  rw [card_zeros_eq_expect_stdAddChar hm f,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod m))]
  have h0 : (𝔼 x : Cslib.BitString n, ZMod.stdAddChar ((0 : ZMod m) * f x)) = 1 := by
    simp [AddChar.map_zero_eq_one]
  rw [h0, mul_add, mul_one]

private lemma stdAddChar_mul_factor {m m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hm : m = m₁ * m₂) (k : ZMod m₂) (y : ZMod m) :
    have : NeZero m := ⟨by rw [hm]; positivity⟩
    have : NeZero m₂ := ⟨by omega⟩
    ZMod.stdAddChar (((m₁ * k.val : ℕ) : ZMod m) * y) =
      ZMod.stdAddChar (k * ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) y) := by
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  have : NeZero m₂ := ⟨by omega⟩
  dsimp only
  have hL : ((m₁ * k.val : ℕ) : ZMod m) * y = (((m₁ * k.val * y.val : ℕ) : ℤ) : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; ring
  have hR : k * ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) y =
      (((k.val * y.val : ℕ) : ℤ) : ZMod m₂) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k, ← ZMod.natCast_zmod_val y]
    rw [map_natCast]; push_cast; ring
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hm₁0 : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm₂0 : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) = (m₁ : ℂ) * (m₂ : ℂ) := by exact_mod_cast hm
  push_cast
  rw [hmC]
  field_simp [hm₁0, hm₂0]

/-- Factor-splitting zero-counting identity for a modulus factorization `m = m₁ * m₂`:
separating frequencies divisible by `m₁` yields the zero count modulo `m₂`. -/
theorem card_zeros_split_factor {n m m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hm : m = m₁ * m₂) (f : Cslib.BitString n → ZMod m) :
    have : NeZero m := ⟨by rw [hm]; positivity⟩
    have : NeZero m₂ := ⟨by omega⟩
    (((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℂ) / ((2 : ℂ) ^ n)) =
      ((1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) +
      (1 / ((m₁ : ℂ) * (2 : ℂ) ^ n)) *
        ((Finset.univ.filter fun x : Cslib.BitString n =>
          ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (f x) = 0).card : ℂ) := by
  classical
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  have : NeZero m₂ := ⟨by omega⟩
  rw [card_zeros_eq_expect_stdAddChar (by rw [hm]; nlinarith) f]
  have hsplit_sum : (∑ j : ZMod m, 𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) =
      (∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) +
      ∑ j ∈ Finset.univ.filter (fun j : ZMod m => m₁ ∣ j.val),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ZMod m => m₁ ∣ j.val) _).symm
  rw [hsplit_sum, mul_add]
  congr 1
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : ZMod m => m₁ ∣ j.val),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) =
      ∑ k : ZMod m₂, 𝔼 x : Cslib.BitString n,
        ZMod.stdAddChar (k * ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (f x)) := by
    refine (Finset.sum_bij (fun (k : ZMod m₂) _ => ((m₁ * k.val : ℕ) : ZMod m)) ?_ ?_ ?_ ?_).symm
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : m₁ * k.val < m := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) (by omega)
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right m₁ k.val
    · intro k₁ _ k₂ _ heq
      have hlt₁ : m₁ * k₁.val < m := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k₁) (by omega)
      have hlt₂ : m₁ * k₂.val < m := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k₂) (by omega)
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have hkval : k₁.val = k₂.val := Nat.eq_of_mul_eq_mul_left (by omega) hval
      rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hkval]
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨q, hq⟩
      have hqlt : q < m₂ := by
        have hjlt : j.val < m₁ * m₂ := hm ▸ ZMod.val_lt j
        rw [hq] at hjlt
        exact Nat.lt_of_mul_lt_mul_left hjlt
      refine ⟨(q : ZMod m₂), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
    · intro k _
      refine Finset.expect_congr rfl fun x _ => (stdAddChar_mul_factor hm₁ hm₂ hm k (f x)).symm
  rw [hbij]
  have hct₂ := card_zeros_eq_expect_stdAddChar hm₂
    (fun x => ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (f x))
  have hm₁0 : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm₂0 : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfact : (1 / (m : ℂ)) = (1 / (m₁ : ℂ)) * (1 / (m₂ : ℂ)) := by
    rw [hm]; push_cast; field_simp [hm₁0, hm₂0]
  rw [hfact, mul_assoc, ← hct₂]
  field_simp [hm₁0, h2n0]

/-! ### 3. Davenport constant and Boolean zero-sum solution lower bounds -/

/-- A sequence `g : Fin n → G` has a nontrivial Boolean zero-sum solution. -/
@[expose] def HasNontrivialZeroSum {G : Type*} [AddCommGroup G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ x : Cslib.BitString n, (∃ i, x i = true) ∧ (∑ i : Fin n, if x i then g i else 0) = 0

private lemma exists_davenportBound (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ d : ℕ, ∀ n : ℕ, d < n → ∀ g : Fin n → G, HasNontrivialZeroSum g := by
  classical
  have := Fintype.ofFinite G
  refine ⟨Fintype.card G, fun n hn g => ?_⟩
  let pref : Fin (n + 1) → G := fun k => ∑ i : Fin n, if (i : ℕ) < k then g i else 0
  have hcard : Fintype.card G < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
  · have hba : (b : ℕ) < (a : ℕ) := by omega
    exact this b a hab.symm hpref.symm hba
  let x : Cslib.BitString n := fun i => decide ((a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ))
  refine ⟨x, ⟨⟨a, by omega⟩, by simp [x, hlt]⟩, ?_⟩
  have hsplit : pref b = pref a + ∑ i : Fin n, if x i then g i else 0 := by
    simp only [pref, x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hia : (i : ℕ) < a
    · have hib : (i : ℕ) < b := lt_trans hia hlt
      simp [hia, hib, Nat.not_le_of_gt hia]
    · by_cases hib : (i : ℕ) < b
      · have hmem : (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < b := by omega
        simp [hia, hib, hmem]
      · simp [hia, hib]
  have : pref a + ∑ i : Fin n, (if x i then g i else 0) = pref a + 0 := by
    rw [← hsplit, hpref, add_zero]
  exact add_left_cancel this

/-- The Davenport constant `d(G)` of a finite abelian group `G`: the minimal `d` such that every
sequence of length `n > d` in `G` admits a nonempty zero-sum subsequence (`d(ZMod m) = m - 1`). -/
noncomputable def davenportConst (G : Type*) [AddCommGroup G] [Finite G] : ℕ :=
  by
    classical
    exact Nat.find (exists_davenportBound G)

theorem hasNontrivialZeroSum_of_davenportConst_lt {G : Type*} [AddCommGroup G] [Finite G]
    {n : ℕ} (hn : davenportConst G < n) (g : Fin n → G) : HasNontrivialZeroSum g := by
  classical
  exact Nat.find_spec (exists_davenportBound G) n hn g

theorem davenportConst_le {G : Type*} [AddCommGroup G] [Finite G] {d : ℕ}
    (hd : ∀ n : ℕ, d < n → ∀ g : Fin n → G, HasNontrivialZeroSum g) :
    davenportConst G ≤ d := by
  classical
  exact Nat.find_min' (exists_davenportBound G) hd

private lemma addChar_map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, AddChar.map_add_eq_mul, ih, Finset.prod_cons]

private noncomputable def davenportPotential (m x : ℕ) : ℝ :=
  if x ≤ m then (x : ℝ) else (m : ℝ) + (m : ℝ) * Real.log ((x : ℝ) / (m : ℝ))

private lemma davenportPotential_mono {m : ℕ} (hm : 1 ≤ m) {x y : ℕ} (hxy : x ≤ y) :
    davenportPotential m x ≤ davenportPotential m y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  unfold davenportPotential
  split_ifs with hx hy hy
  · exact_mod_cast hxy
  · have hxm : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hx
    have hmy : (m : ℝ) ≤ (y : ℝ) := by exact_mod_cast (le_of_not_ge hy)
    have hlog : 0 ≤ Real.log ((y : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr hmy)
    nlinarith
  · omega
  · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hdiv : (x : ℝ) / (m : ℝ) ≤ (y : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hxy) hm_pos.le
    have hlog := Real.log_le_log (div_pos hx_pos hm_pos) hdiv
    nlinarith

private lemma davenportPotential_step {m x : ℕ} (hm : 2 ≤ m) (hx : 1 ≤ x) :
    davenportPotential m (x - (x + m - 1) / m) ≤ davenportPotential m x - 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set q := (x + m - 1) / m with hq_def
  have hq_ge1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hq_mul_ge : x ≤ m * q := by
    have hdiv := Nat.div_add_mod (x + m - 1) m
    rw [← hq_def] at hdiv
    have hmod : (x + m - 1) % m ≤ m - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))
    omega
  by_cases hxm : x ≤ m
  · have hq1 : q = 1 := by
      have hle : q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hx1 : x - 1 ≤ m := by omega
    rw [hq1]
    unfold davenportPotential
    simp only [hx1, hxm, ↓reduceIte, Nat.cast_sub hx, Nat.cast_one, le_refl]
  · have hxgt : m < x := lt_of_not_ge hxm
    by_cases hxm1 : x = m + 1
    · have hq2 : q = 2 := by
        rw [hq_def, hxm1, show m + 1 + m - 1 = 2 * m by omega,
          Nat.mul_div_cancel _ (by omega)]
      have hx' : x - q = m - 1 := by omega
      have hm1 : m - 1 ≤ m := Nat.sub_le m 1
      rw [hx']
      unfold davenportPotential
      simp only [hm1, hxm, ↓reduceIte]
      have hlog : 0 ≤ Real.log ((x : ℝ) / (m : ℝ)) :=
        Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hxgt.le))
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      nlinarith
    · have hxge : m + 2 ≤ x := by omega
      have hq_upper : m * (q - 1) ≤ x - 1 := by
        have hle : m * q ≤ x + m - 1 := Nat.mul_div_le (x + m - 1) m
        have hsub : m * (q - 1) = m * q - m := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hx'ge : m ≤ x - q := by
        by_cases hq2 : q = 2
        · omega
        · have hq3 : 3 ≤ q := by omega
          have ha : 2 * m ≤ m * (q - 1) := by
            rw [mul_comm 2 m]
            exact Nat.mul_le_mul_left m (by omega)
          have hb : 2 * (q - 1) ≤ m * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
          have h5 : m + (q - 1) ≤ m * (q - 1) := by omega
          omega
      have hx'eq : davenportPotential m (x - q) =
          (m : ℝ) + (m : ℝ) * Real.log (((x - q : ℕ) : ℝ) / (m : ℝ)) := by
        unfold davenportPotential
        by_cases hlt : x - q ≤ m
        · have heq : x - q = m := le_antisymm hlt hx'ge
          rw [heq]
          simp only [le_refl, ↓reduceIte, div_self hm_pos.ne', Real.log_one, mul_zero, add_zero]
        · simp only [hlt, ↓reduceIte]
      rw [hx'eq]
      unfold davenportPotential
      simp only [hxm, ↓reduceIte]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hx'_pos : (0 : ℝ) < ((x - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x - q)
      have hq_le_x : q ≤ x := by omega
      have hratio : ((x - q : ℕ) : ℝ) / (x : ℝ) ≤ 1 - 1 / (m : ℝ) := by
        rw [Nat.cast_sub hq_le_x, sub_div, div_self hx_pos.ne']
        have h1 : 1 / (m : ℝ) ≤ (q : ℝ) / (x : ℝ) := by
          rw [div_le_div_iff₀ hm_pos hx_pos, one_mul]
          have hmul_comm : x ≤ q * m := by simpa [mul_comm] using hq_mul_ge
          exact_mod_cast hmul_comm
        linarith
      have hlog_step : Real.log (((x - q : ℕ) : ℝ) / (m : ℝ)) -
          Real.log ((x : ℝ) / (m : ℝ)) ≤ -1 / (m : ℝ) := by
        rw [← Real.log_div (div_pos hx'_pos hm_pos).ne' (div_pos hx_pos hm_pos).ne',
          div_div_div_cancel_right₀ hm_pos.ne']
        have hpos : (0 : ℝ) < ((x - q : ℕ) : ℝ) / (x : ℝ) := div_pos hx'_pos hx_pos
        have hpos2 : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
          have : (1 : ℝ) / (m : ℝ) < 1 :=
            (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : 1 < m))
          linarith
        calc
          Real.log (((x - q : ℕ) : ℝ) / (x : ℝ))
              ≤ Real.log (1 - 1 / (m : ℝ)) := Real.log_le_log hpos hratio
          _ ≤ (1 - 1 / (m : ℝ)) - 1 := Real.log_le_sub_one_of_pos hpos2
          _ = -1 / (m : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hlog_step hm_pos.le
      have hm_cancel : (m : ℝ) * (-1 / (m : ℝ)) = -1 := by field_simp [hm_pos.ne']
      rw [hm_cancel] at hmul
      linarith

private lemma exists_rootsOfUnity_finset {m : ℕ} (hm : 1 ≤ m) :
    ∃ U : Finset ℂ, U.card ≤ m ∧ (∀ z : ℂ, z ^ m = 1 → z ∈ U) ∧ ∀ z ∈ U, z ≠ 0 := by
  classical
  let P : Polynomial ℂ := Polynomial.X ^ m - 1
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun Q : Polynomial ℂ => Q.coeff m) h0
    have h1 : P.coeff m = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, show m ≠ 0 by omega]
    rw [h1, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg : P.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le m
    · simp
  refine ⟨P.roots.toFinset, ?_, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
  · intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, hz]
  · intro z hz h0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def] at hz
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, h0, zero_pow (by omega : m ≠ 0), zero_sub, neg_eq_zero,
      one_ne_zero] at hz

private lemma exists_kill_step {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (g : G) (hg : m • g = 0) (X : Finset (AddChar G ℂ)) (hX : X.Nonempty) :
    ∃ (lam : ℂ) (X' : Finset (AddChar G ℂ)),
      X' ⊆ X ∧
      (∀ ψ ∈ X, ψ ∉ X' → 1 + lam * ψ g = 0) ∧
      X'.card ≤ X.card - (X.card + m - 1) / m := by
  classical
  obtain ⟨U, hUcard, hUmem, hUne⟩ := exists_rootsOfUnity_finset hm
  have hmap : ∀ ψ ∈ X, ψ g ∈ U := fun ψ _ => hUmem (ψ g) (by
    rw [← AddChar.map_nsmul_eq_pow, hg, AddChar.map_zero_eq_one])
  have hex : ∃ ζ ∈ U, (X.card + m - 1) / m ≤ (X.filter fun ψ => ψ g = ζ).card := by
    by_contra hnone
    push Not at hnone
    have hsum : X.card = ∑ ζ ∈ U, (X.filter fun ψ => ψ g = ζ).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ψ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨ψ g, hmap ψ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
    have hXpos : 1 ≤ X.card := hX.card_pos
    have hq_pos : 1 ≤ (X.card + m - 1) / m := Nat.div_pos (by omega) (by omega)
    have hlt : ∑ ζ ∈ U, (X.filter fun ψ => ψ g = ζ).card ≤
        U.card * ((X.card + m - 1) / m - 1) := by
      calc
        ∑ ζ ∈ U, (X.filter fun ψ => ψ g = ζ).card
            ≤ ∑ _ζ ∈ U, ((X.card + m - 1) / m - 1) :=
          Finset.sum_le_sum fun ζ hζ => Nat.le_sub_one_of_lt (hnone ζ hζ)
        _ = U.card * ((X.card + m - 1) / m - 1) := by simp
    have hle2 : U.card * ((X.card + m - 1) / m - 1) ≤ m * ((X.card + m - 1) / m - 1) :=
      Nat.mul_le_mul_right _ hUcard
    have hle3 : m * ((X.card + m - 1) / m - 1) < X.card := by
      have hmul : m * ((X.card + m - 1) / m) ≤ X.card + m - 1 := Nat.mul_div_le _ _
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hmq : m ≤ m * ((X.card + m - 1) / m) := Nat.le_mul_of_pos_right m hq_pos
      omega
    omega
  obtain ⟨ζ, hζU, hfib⟩ := hex
  have hζne : ζ ≠ 0 := hUne ζ hζU
  let killed := X.filter fun ψ => ψ g = ζ
  refine ⟨-ζ⁻¹, X \ killed, Finset.sdiff_subset, ?_, ?_⟩
  · intro ψ hψX hψnot
    have hψk : ψ ∈ killed := by
      by_contra hnot
      exact hψnot (Finset.mem_sdiff.mpr ⟨hψX, hnot⟩)
    have hval : ψ g = ζ := (Finset.mem_filter.mp hψk).2
    rw [hval]
    field_simp [hζne]
    ring
  · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    exact Nat.sub_le_sub_left hfib X.card

private lemma addMonoid_exponent_dvd_card (G : Type*) [AddCommGroup G] [Fintype G] :
    AddMonoid.exponent G ∣ Fintype.card G :=
  AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun _ => card_nsmul_eq_zero

/-- Logarithmic upper bound on the Davenport constant of a nontrivial finite abelian group `G`
of exponent `m`: `d(G) ≤ (m - 1) + m * log(|G| / m)`. -/
theorem davenportConst_le_log (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    let m := AddMonoid.exponent G
    (davenportConst G : ℝ) ≤ (m - 1 : ℝ) + (m : ℝ) * Real.log ((Fintype.card G : ℝ) / (m : ℝ)) := by
  classical
  intro m
  have hcard_dvd : m ∣ Fintype.card G := addMonoid_exponent_dvd_card G
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hcard_dvd Fintype.card_pos
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    have hx : m • (x - y) = 0 := AddMonoid.exponent_nsmul_eq_zero (x - y)
    rw [hm1, one_nsmul, sub_eq_zero] at hx
    exact hxy hx
  have hm_le_card : m ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos hcard_dvd
  set B : ℝ := (m - 1 : ℝ) + (m : ℝ) * Real.log ((Fintype.card G : ℝ) / (m : ℝ))
  have hB_nonneg : 0 ≤ B := by
    have hlog : 0 ≤ Real.log ((Fintype.card G : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hm_le_card))
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  suffices hbound : ∀ n : ℕ, ∀ g : Fin n → G, ¬ HasNontrivialZeroSum g → (n : ℝ) ≤ B by
    by_contra hgt
    push Not at hgt
    have hd_pos : 0 < davenportConst G := by
      have : (0 : ℝ) < (davenportConst G : ℝ) := lt_of_le_of_lt hB_nonneg hgt
      exact_mod_cast this
    have hnot_prev : ¬ (∀ n : ℕ, davenportConst G - 1 < n →
        ∀ g : Fin n → G, HasNontrivialZeroSum g) := fun h => by
      have := davenportConst_le h
      omega
    push Not at hnot_prev
    obtain ⟨n, hn, g, hno⟩ := hnot_prev
    have hn_le : (n : ℝ) ≤ B := hbound n g hno
    have hdg_le_n : davenportConst G ≤ n := by omega
    have : (davenportConst G : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdg_le_n
    linarith
  intro n g hno
  have hstep : ∀ k : ℕ, ∃ (X : Finset (AddChar G ℂ)) (lam : Fin k → ℂ),
      (∀ ψ : AddChar G ℂ, ψ ∉ X →
        ∃ (i : Fin k) (hi : i.1 < n), 1 + lam i * ψ (g ⟨i.1, hi⟩) = 0) ∧
      (k ≤ n → davenportPotential m X.card ≤ davenportPotential m (Fintype.card G) - (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Finset.univ, Fin.elim0, fun ψ h => (h (Finset.mem_univ ψ)).elim, fun _ => ?_⟩
      simp [AddChar.card_eq]
    | succ k ih =>
      obtain ⟨X, lam, hkill, hpot⟩ := ih
      by_cases hkn : k < n
      · by_cases hXne : X.Nonempty
        · obtain ⟨lamk, X', hsub, hkill', hcard'⟩ :=
            exists_kill_step (by omega : 1 ≤ m) (g ⟨k, hkn⟩)
              (AddMonoid.exponent_nsmul_eq_zero _) X hXne
          refine ⟨X', Fin.snoc lam lamk, ?_, fun hle => ?_⟩
          · intro ψ hnot
            by_cases hψX : ψ ∈ X
            · refine ⟨Fin.last k, hkn, ?_⟩
              simpa [Fin.snoc_last] using hkill' ψ hψX hnot
            · obtain ⟨i, hin, hi⟩ := hkill ψ hψX
              refine ⟨i.castSucc, hin, ?_⟩
              simpa [Fin.snoc_castSucc] using hi
          · have hpot_k := hpot (by omega)
            have hstep1 := davenportPotential_mono (by omega : 1 ≤ m) hcard'
            have hstep2 := davenportPotential_step hm_ge2 hXne.card_pos
            push_cast
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hXne
          refine ⟨∅, Fin.snoc lam 0, ?_, fun hle => ?_⟩
          · intro ψ _
            obtain ⟨i, hin, hi⟩ := hkill ψ (by simp [hXne])
            exact ⟨i.castSucc, hin, by simpa [Fin.snoc_castSucc] using hi⟩
          · exfalso
            have hprod0 : ∀ ψ : AddChar G ℂ,
                ∏ i : Fin k, (1 + lam i * ψ (g ⟨i.1, lt_trans i.2 hkn⟩)) = 0 := fun ψ => by
              obtain ⟨i, _, hi⟩ := hkill ψ (by simp [hXne])
              exact Finset.prod_eq_zero (Finset.mem_univ i) hi
            have hsum0 : ∑ ψ : AddChar G ℂ,
                ∏ i : Fin k, (1 + lam i * ψ (g ⟨i.1, lt_trans i.2 hkn⟩)) = 0 :=
              Finset.sum_eq_zero fun ψ _ => hprod0 ψ
            have hexpand : ∀ ψ : AddChar G ℂ,
                ∏ i : Fin k, (1 + lam i * ψ (g ⟨i.1, lt_trans i.2 hkn⟩)) =
                  ∑ S : Finset (Fin k), (∏ i ∈ S, lam i) *
                    ψ (∑ i ∈ S, g ⟨i.1, lt_trans i.2 hkn⟩) := fun ψ => by
              rw [Finset.prod_one_add]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.prod_mul_distrib, addChar_map_sum_eq_prod]
            simp_rw [hexpand] at hsum0
            rw [Finset.sum_comm] at hsum0
            have hterm : ∀ S : Finset (Fin k),
                ∑ ψ : AddChar G ℂ, (∏ i ∈ S, lam i) * ψ (∑ i ∈ S, g ⟨i.1, lt_trans i.2 hkn⟩) =
                  if S = ∅ then (Fintype.card G : ℂ) else 0 := fun S => by
              rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
              by_cases hS : S = ∅
              · subst hS; simp
              · have hne : ∑ i ∈ S, g ⟨i.1, lt_trans i.2 hkn⟩ ≠ 0 := by
                  intro hzero
                  apply hno
                  let x : Cslib.BitString n := fun j =>
                    decide (∃ i ∈ S, (i : ℕ) = j.1)
                  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
                  refine ⟨x, ⟨⟨i0.1, lt_trans i0.2 hkn⟩, by
                    simp only [x, decide_eq_true_eq]; exact ⟨i0, hi0, rfl⟩⟩, ?_⟩
                  have hsub : (Finset.univ.filter fun j : Fin n => x j = true) =
                      S.image (fun i : Fin k => (⟨i.1, lt_trans i.2 hkn⟩ : Fin n)) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, x,
                      decide_eq_true_eq]
                    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, Fin.ext h⟩,
                      fun ⟨i, hi, h⟩ => ⟨i, hi, congrArg Fin.val h⟩⟩
                  rw [← Finset.sum_filter, hsub, Finset.sum_image]
                  · exact hzero
                  · intro a _ b _ hab
                    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
                simp [hS, hne]
            simp_rw [hterm] at hsum0
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
            exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum0
      · refine ⟨X, Fin.snoc lam 0, ?_, fun hle => by omega⟩
        intro ψ hnot
        obtain ⟨i, hin, hi⟩ := hkill ψ hnot
        exact ⟨i.castSucc, hin, by simpa [Fin.snoc_castSucc] using hi⟩
  obtain ⟨X, lam, hkill, hpot⟩ := hstep n
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hprod0 : ∀ ψ : AddChar G ℂ, ∏ i : Fin n, (1 + lam i * ψ (g i)) = 0 := fun ψ => by
      obtain ⟨i, _, hi⟩ := hkill ψ (by simp [hemp])
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hsum0 : ∑ ψ : AddChar G ℂ, ∏ i : Fin n, (1 + lam i * ψ (g i)) = 0 :=
      Finset.sum_eq_zero fun ψ _ => hprod0 ψ
    have hexpand : ∀ ψ : AddChar G ℂ,
        ∏ i : Fin n, (1 + lam i * ψ (g i)) =
          ∑ S : Finset (Fin n), (∏ i ∈ S, lam i) * ψ (∑ i ∈ S, g i) := fun ψ => by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, addChar_map_sum_eq_prod]
    simp_rw [hexpand] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hterm : ∀ S : Finset (Fin n),
        ∑ ψ : AddChar G ℂ, (∏ i ∈ S, lam i) * ψ (∑ i ∈ S, g i) =
          if S = ∅ then (Fintype.card G : ℂ) else 0 := fun S => by
      rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
      by_cases hS : S = ∅
      · subst hS; simp
      · have hne : ∑ i ∈ S, g i ≠ 0 := by
          intro hzero
          apply hno
          obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          refine ⟨fun i => decide (i ∈ S), ⟨i0, by simp [hi0]⟩, ?_⟩
          simpa [← Finset.sum_filter] using hzero
        simp [hS, hne]
    simp_rw [hterm] at hsum0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum0
  have h1 : (1 : ℝ) ≤ davenportPotential m X.card := by
    have hmono := davenportPotential_mono (by omega : 1 ≤ m) hXne.card_pos
    simpa [davenportPotential, show 1 ≤ m by omega] using hmono
  have hpot_n := hpot le_rfl
  have hpot_G : davenportPotential m (Fintype.card G) =
      (m : ℝ) + (m : ℝ) * Real.log ((Fintype.card G : ℝ) / (m : ℝ)) := by
    unfold davenportPotential
    by_cases heq : Fintype.card G ≤ m
    · have hcardm : Fintype.card G = m := le_antisymm heq hm_le_card
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [hcardm]
      simp only [le_refl, ↓reduceIte, div_self hm_ne, Real.log_one, mul_zero, add_zero]
    · simp only [heq, ↓reduceIte]
  rw [hpot_G] at hpot_n
  linarith

/-- Base-2 logarithmic upper bound on the Davenport constant of a nontrivial finite abelian group
`G` of exponent `m`: `d(G) ≤ (m - 1) + m * log₂(|G| / m)`. -/
theorem davenportConst_le_logb (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    let m := AddMonoid.exponent G
    (davenportConst G : ℝ) ≤
      (m - 1 : ℝ) + (m : ℝ) * Real.logb 2 ((Fintype.card G : ℝ) / (m : ℝ)) := by
  intro m
  have hlog := davenportConst_le_log G
  have hcard_dvd : m ∣ Fintype.card G := addMonoid_exponent_dvd_card G
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hcard_dvd Fintype.card_pos
  have hm_le : m ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos hcard_dvd
  have hlog_nonneg : 0 ≤ Real.log ((Fintype.card G : ℝ) / (m : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hm_le))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hle_logb : Real.log ((Fintype.card G : ℝ) / (m : ℝ)) ≤
      Real.logb 2 ((Fintype.card G : ℝ) / (m : ℝ)) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  nlinarith

/-- The set of Boolean solutions `x ∈ {0, 1}^n` to `∑ᵢ xᵢ gᵢ = 0` in an abelian group `G`. -/
@[expose] def zeroSumSolns {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (g : Fin n → G) :
    Finset (Cslib.BitString n) :=
  Finset.univ.filter fun x => (∑ i : Fin n, if x i then g i else 0) = 0

/-- Every Hamming ball of radius `davenportConst G` in `{0, 1}^n` contains a zero-sum solution. -/
theorem exists_zeroSumSoln_hammingDist_le {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {n : ℕ} (g : Fin n → G) (y : Cslib.BitString n) :
    ∃ x ∈ zeroSumSolns g, hammingDist x y ≤ davenportConst G := by
  classical
  have hne : (zeroSumSolns g).Nonempty :=
    ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨x, hxmem, hmin⟩ := Finset.exists_min_image (zeroSumSolns g) (fun z => hammingDist z y) hne
  refine ⟨x, hxmem, ?_⟩
  by_contra hgt
  push Not at hgt
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hScard : S.card = hammingDist x y := rfl
  let eS : Fin S.card ≃ S := (Finset.equivFin S).symm
  let h : Fin S.card → G := fun j =>
    let i := (eS j).1
    if x i = false then g i else -(g i)
  have hlt : davenportConst G < S.card := hScard.symm ▸ hgt
  obtain ⟨z, ⟨j0, hj0⟩, hzsum⟩ := hasNontrivialZeroSum_of_davenportConst_lt hlt h
  let T : Finset (Fin n) := (Finset.univ.filter fun j : Fin S.card => z j = true).image
    (fun j => (eS j).1)
  have hTne : T.Nonempty := ⟨(eS j0).1, Finset.mem_image.mpr
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩, rfl⟩⟩
  have hTsub : T ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (eS j).2
  let x' : Cslib.BitString n := fun i => if i ∈ T then !(x i) else x i
  have hx'sol : x' ∈ zeroSumSolns g := by
    rw [zeroSumSolns, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hxsum : (∑ i : Fin n, if x i then g i else 0) = 0 := (Finset.mem_filter.mp hxmem).2
    have hTsum : (∑ i ∈ T, if x i = false then g i else -(g i)) = 0 := by
      dsimp only [T]
      rw [Finset.sum_image (fun a _ b _ hab => eS.injective (Subtype.ext hab)), Finset.sum_filter]
      exact hzsum
    have hdiff : (∑ i : Fin n, if x' i then g i else 0) =
        (∑ i : Fin n, if x i then g i else 0) +
          ∑ i ∈ T, if x i = false then g i else -(g i) := by
      have hT_as_univ : ∑ i ∈ T, (if x i = false then g i else -(g i)) =
          ∑ i : Fin n, if i ∈ T then (if x i = false then g i else -(g i)) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hT_as_univ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T
      · cases hxi : x i <;> simp [x', hi, hxi]
      · simp [x', hi]
    rw [hdiff, hxsum, hTsum, add_zero]
  have hdist_lt : hammingDist x' y < hammingDist x y := by
    have hfilt : (Finset.univ.filter fun i : Fin n => x' i ≠ y i) = S \ T := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S]
      by_cases hi : i ∈ T
      · have hiS : x i ≠ y i := (Finset.mem_filter.mp (hTsub hi)).2
        simp [x', hi, hiS]
      · simp [x', hi]
    change (Finset.univ.filter fun i : Fin n => x' i ≠ y i).card < S.card
    rw [hfilt, Finset.card_sdiff_of_subset hTsub]
    have hTle : T.card ≤ S.card := Finset.card_le_card hTsub
    have hTpos : 0 < T.card := hTne.card_pos
    omega
  exact (not_le_of_gt hdist_lt) (hmin x' hx'sol)

/-- Exact Hamming-ball covering bound for Boolean zero-sum solutions in a finite abelian group:
`2 ^ n ≤ #(zeroSumSolns g) * ∑ k ≤ d(G), n.choose k`. -/
theorem card_zeroSumSolns_mul_ball_ge {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {n : ℕ} (g : Fin n → G) :
    2 ^ n ≤ (zeroSumSolns g).card * ∑ k ∈ Finset.range (davenportConst G + 1), n.choose k := by
  classical
  let ball : Cslib.BitString n → Finset (Cslib.BitString n) := fun x =>
    Finset.univ.filter fun y => hammingDist x y ≤ davenportConst G
  have hcover : (Finset.univ : Finset (Cslib.BitString n)) ⊆ (zeroSumSolns g).biUnion ball := by
    intro y _
    obtain ⟨x, hx, hdist⟩ := exists_zeroSumSoln_hammingDist_le g y
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩
  have hball_card : ∀ x : Cslib.BitString n,
      (ball x).card = ∑ k ∈ Finset.range (davenportConst G + 1), n.choose k := fun x => by
    let e : Cslib.BitString n ≃ Cslib.BitString n :=
      { toFun := fun y i => xor (x i) (y i)
        invFun := fun z i => xor (x i) (z i)
        left_inv := fun y => funext fun i => by
          cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
        right_inv := fun z => funext fun i => by
          cases hx : x i <;> cases hz : z i <;> simp [hx, hz] }
    have hbij : (ball x).card =
        (Finset.univ.filter fun z : Cslib.BitString n =>
          Cslib.BitString.weight z ≤ davenportConst G).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ball] at hy ⊢
        have hwt : Cslib.BitString.weight (e y) = hammingDist x y := by
          change (Finset.univ.filter fun i => xor (x i) (y i) = true).card =
            (Finset.univ.filter fun i => x i ≠ y i).card
          refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
          cases x i <;> cases y i <;> decide
        rw [hwt]; exact hy
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
        have hwt : hammingDist x (e.symm z) = Cslib.BitString.weight z := by
          change (Finset.univ.filter fun i => x i ≠ xor (x i) (z i)).card =
            (Finset.univ.filter fun i => z i = true).card
          refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
          cases x i <;> cases z i <;> decide
        rw [hwt]; exact hz
    rw [hbij, Cslib.BitString.card_filter_weight_le, Fintype.card_fin]
  have h1 : (Finset.univ : Finset (Cslib.BitString n)).card ≤
      ((zeroSumSolns g).biUnion ball).card := Finset.card_le_card hcover
  have h2 : ((zeroSumSolns g).biUnion ball).card ≤ ∑ x ∈ zeroSumSolns g, (ball x).card :=
    Finset.card_biUnion_le
  have h3 : (Finset.univ : Finset (Cslib.BitString n)).card = 2 ^ n := by
    simp [Cslib.BitString]
  rw [h3] at h1
  refine h1.trans (h2.trans ?_)
  simp [hball_card]

private lemma choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hle : (m + 1).choose (k + 1) * (k + 1) ≤ (m + 1) * (m + 1) ^ k := by
        rw [← Nat.add_one_mul_choose_eq]
        have hch : m.choose k ≤ (m + 1) ^ k :=
          (Nat.choose_le_choose k (Nat.le_succ m)).trans (ih (m + 1))
        exact Nat.mul_le_mul_left (m + 1) hch
      calc
        (m + 1).choose (k + 1) ≤ (m + 1).choose (k + 1) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        _ ≤ (m + 1) * (m + 1) ^ k := hle
        _ = (m + 1) ^ (k + 1) := by rw [pow_succ']

private lemma sum_choose_le_pow {n d : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (d + 1), n.choose k ≤ n ^ (d + 1) := by
  have hgeom : (∑ k ∈ Finset.range (d + 1), n ^ k) * (n - 1) = n ^ (d + 1) - 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hpow : 1 ≤ n ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : n ^ (d + 1) * (n - 1) = n ^ (d + 1 + 1) - n ^ (d + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      have hpow2 : n ^ (d + 1) ≤ n ^ (d + 1 + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      rw [hmul]
      omega
  have h1 : ∑ k ∈ Finset.range (d + 1), n.choose k ≤ ∑ k ∈ Finset.range (d + 1), n ^ k :=
    Finset.sum_le_sum fun k _ => choose_le_pow_nat n k
  have h2 : (n - 1) * ∑ k ∈ Finset.range (d + 1), n ^ k ≤ n ^ (d + 1) := by
    rw [mul_comm, hgeom]; exact Nat.sub_le _ _
  calc
    ∑ k ∈ Finset.range (d + 1), n.choose k
        ≤ ∑ k ∈ Finset.range (d + 1), n ^ k := h1
    _ ≤ (n - 1) * ∑ k ∈ Finset.range (d + 1), n ^ k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ n ^ (d + 1) := h2

/-- Quantitative lower bound on Boolean zero-sum solutions for `n ≥ 2`:
`#(zeroSumSolns g) ≥ 2 ^ (n - (d(G) + 1) * log₂ n)`. -/
theorem card_zeroSumSolns_ge {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) :
    (2 : ℝ) ^ ((n : ℝ) - ((davenportConst G : ℝ) + 1) * Real.logb 2 (n : ℝ)) ≤
      ((zeroSumSolns g).card : ℝ) := by
  have hball := card_zeroSumSolns_mul_ball_ge g
  have hchoose : ∑ k ∈ Finset.range (davenportConst G + 1), n.choose k ≤
      n ^ (davenportConst G + 1) := sum_choose_le_pow hn
  have hmul : (2 : ℝ) ^ n ≤ ((zeroSumSolns g).card : ℝ) * (n : ℝ) ^ (davenportConst G + 1) := by
    exact_mod_cast hball.trans (Nat.mul_le_mul_left _ hchoose)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpow : (2 : ℝ) ^ (((davenportConst G : ℝ) + 1) * Real.logb 2 (n : ℝ)) =
      (n : ℝ) ^ (davenportConst G + 1) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    norm_cast
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, hrpow]
  exact (div_le_iff₀ (pow_pos hn_pos _)).mpr hmul

end CslibFrontier.Foundations.BooleanAnalysis
