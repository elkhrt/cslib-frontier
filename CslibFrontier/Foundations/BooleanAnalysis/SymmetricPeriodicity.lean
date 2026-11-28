/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Ring

/-!
# Modular periodicity of symmetric `𝔽₂`-polynomials

This module characterizes symmetric Boolean functions computable by low-degree polynomials over
`𝔽₂` in terms of periodicity of their Hamming weight modulo powers of two.

By Lucas's theorem modulo `2`, the binomial coefficient `C(w, j) mod 2` depends only on
`w mod 2 ^ r` whenever `j < 2 ^ r`. Expanding any symmetric function on `{0, 1}^n` in the basis of
elementary symmetric polynomials over `ZMod 2` via triangular binomial interpolation yields an exact
equivalence: a Boolean function on `n` bits is computed by a symmetric `𝔽₂`-polynomial of degree
strictly less than `2 ^ r` if and only if its value depends only on the Hamming weight modulo
`2 ^ r`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.elemSymmF2`: the `j`-th elementary symmetric
  polynomial `∑_{|S| = j} ∏_{i ∈ S} x_i` over `ZMod 2`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.elemSymmF2_mem_lowDegree`: `elemSymmF2 n j` has
  degree at most `j`.
* `CslibFrontier.Foundations.BooleanAnalysis.elemSymmF2_eq_choose`: `elemSymmF2 n j x` equals
  `(weight x).choose j` in `ZMod 2`.
* `CslibFrontier.Foundations.BooleanAnalysis.choose_mod_two_pow_eq`: Lucas periodicity modulo
  powers of two for binomial coefficients over `ZMod 2`.
* `CslibFrontier.Foundations.BooleanAnalysis.symmetric_lowDegree_weight_mod_two_pow_eq`: every
  symmetric `𝔽₂`-polynomial of degree `< 2 ^ r` depends only on `weight x % 2 ^ r`.
* `CslibFrontier.Foundations.BooleanAnalysis.symmetric_lowDegree_of_weight_mod_two_pow_eq`: every
  Boolean function depending only on `weight x % 2 ^ r` is a symmetric `𝔽₂`-polynomial of degree
  at most `2 ^ r - 1`.
* `CslibFrontier.Foundations.BooleanAnalysis.symmetric_lowDegree_iff_weight_mod_two_pow_eq`:
  exact equivalence between symmetric `𝔽₂`-polynomials of degree `< 2 ^ r` and Hamming-weight
  periodicity modulo `2 ^ r`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-- The `j`-th elementary symmetric polynomial on `n` bits over `ZMod 2`:
`e_j(x) = ∑_{|S| = j} ∏_{i ∈ S} x_i`. -/
def elemSymmF2 (n j : ℕ) (x : BitString n) : ZMod 2 :=
  ∑ S : Finset (Fin n) with #S = j, monomial (ZMod 2) S x

/-- `elemSymmF2 n j` lies in the `ZMod 2`-submodule of degree-at-most-`j` polynomials. -/
theorem elemSymmF2_mem_lowDegree (n j : ℕ) :
    elemSymmF2 n j ∈ lowDegree (ZMod 2) (Fin n) j := by
  have hfun : elemSymmF2 n j = ∑ S : Finset (Fin n) with #S = j, monomial (ZMod 2) S := by
    funext x
    simp [elemSymmF2]
  rw [hfun]
  exact sum_mem_lowDegree _ fun S hS ↦ monomial_mem_lowDegree (mem_filter.mp hS).2.le

/-- `elemSymmF2 n j x` equals `(weight x).choose j` in `ZMod 2`. -/
theorem elemSymmF2_eq_choose (n j : ℕ) (x : BitString n) :
    elemSymmF2 n j x = ((weight x).choose j : ZMod 2) := by
  unfold elemSymmF2
  let T : Finset (Fin n) := univ.filter fun i ↦ x i = true
  have hmon (S : Finset (Fin n)) :
      monomial (ZMod 2) S x = if S ⊆ T then 1 else 0 := by
    rw [monomial_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (fun i hi ↦ mem_filter.mpr ⟨mem_univ i, h1 i hi⟩) h2
    · exact absurd (fun i hi ↦ (mem_filter.mp (h2 hi)).2) h1
    · rfl
  simp_rw [hmon, sum_boole]
  have hfilt : (univ.filter fun S : Finset (Fin n) ↦ #S = j).filter (fun S ↦ S ⊆ T) =
      T.powersetCard j := by
    ext S
    simp [mem_powersetCard, and_comm]
  rw [hfilt, card_powersetCard]
  rfl

/-- Lucas periodicity modulo powers of two: for `j < 2 ^ r`,
`(w.choose j : ZMod 2) = ((w % 2 ^ r).choose j : ZMod 2)`. -/
theorem choose_mod_two_pow_eq {w j r : ℕ} (hj : j < 2 ^ r) :
    (w.choose j : ZMod 2) = ((w % 2 ^ r).choose j : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (p := 2) (n := w) (k := j) r
  have h2 := Choose.choose_modEq_choose_mul_prod_range_choose (p := 2) (n := w % 2 ^ r) (k := j) r
  have hjdiv : j / 2 ^ r = 0 := Nat.div_eq_of_lt hj
  rw [hjdiv, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1 h2
  have hprod : ∏ i ∈ range r, (w / 2 ^ i % 2).choose (j / 2 ^ i % 2) =
      ∏ i ∈ range r, ((w % 2 ^ r) / 2 ^ i % 2).choose (j / 2 ^ i % 2) := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hir : i < r := mem_range.mp hi
    have hbit : (w % 2 ^ r) / 2 ^ i % 2 = w / 2 ^ i % 2 := by
      have hdvd : 2 ^ (i + 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 hir
      have hmod : (w % 2 ^ r) % 2 ^ (i + 1) = w % 2 ^ (i + 1) := Nat.mod_mod_of_dvd w hdvd
      have hdiv : ∀ m : ℕ, m / 2 ^ i % 2 = (m % 2 ^ (i + 1)) / 2 ^ i := fun m ↦ by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [hdiv, hdiv, hmod]
    rw [hbit]
  have hmodeq : (w.choose j : ℤ) ≡ ((w % 2 ^ r).choose j : ℤ) [ZMOD 2] :=
    h1.trans (by rw [hprod]; exact h2.symm)
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).mpr hmodeq

/-- Triangular binomial interpolation over `ZMod 2`. -/
private def binomInterpCoeff (g : ℕ → ZMod 2) : ℕ → ZMod 2
  | k => g k + ∑ j : Fin k, binomInterpCoeff g j.val * (k.choose j.val : ZMod 2)
termination_by k => k

private theorem sum_binomInterpCoeff_mul_choose (g : ℕ → ZMod 2) (w : ℕ) :
    ∑ j ∈ range (w + 1), binomInterpCoeff g j * (w.choose j : ZMod 2) = g w := by
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  conv_lhs => rhs; rw [binomInterpCoeff]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ binomInterpCoeff g j * (w.choose j : ZMod 2)) w]
  have hzero : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  calc (∑ j ∈ range w, binomInterpCoeff g j * (w.choose j : ZMod 2)) +
        (g w + ∑ j ∈ range w, binomInterpCoeff g j * (w.choose j : ZMod 2))
      = g w + ((∑ j ∈ range w, binomInterpCoeff g j * (w.choose j : ZMod 2)) +
          ∑ j ∈ range w, binomInterpCoeff g j * (w.choose j : ZMod 2)) := by ring
    _ = g w + 0 := by rw [hzero]
    _ = g w := add_zero _

private theorem sum_binomInterpCoeff_mul_choose_of_lt (g : ℕ → ZMod 2) {w N : ℕ} (hw : w < N) :
    ∑ j ∈ range N, binomInterpCoeff g j * (w.choose j : ZMod 2) = g w := by
  have hsub : range (w + 1) ⊆ range N := range_mono hw
  rw [← sum_subset hsub]
  · exact sum_binomInterpCoeff_mul_choose g w
  · intro j _ hj
    have hgt : w < j := by
      simp only [mem_range, not_lt] at hj
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]

private theorem coeff_eq_zero_of_sum_monomial_eq_zero {n : ℕ} (c : Finset (Fin n) → ZMod 2)
    (h : ∀ x : BitString n, ∑ S : Finset (Fin n), c S * monomial (ZMod 2) S x = 0) :
    ∀ S : Finset (Fin n), c S = 0 := by
  by_contra hne
  push Not at hne
  let supp : Finset (Finset (Fin n)) := univ.filter fun S ↦ c S ≠ 0
  have hne_supp : supp.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, mem_filter.mpr ⟨mem_univ S, hS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := exists_min_image supp Finset.card hne_supp
  have hS₀_ne : c S₀ ≠ 0 := (mem_filter.mp hS₀_mem).2
  let x₀ : BitString n := fun i ↦ decide (i ∈ S₀)
  have hval := h x₀
  have hsingle : ∑ S : Finset (Fin n), c S * monomial (ZMod 2) S x₀ = c S₀ := by
    rw [sum_eq_single S₀]
    · have hmon : monomial (ZMod 2) S₀ x₀ = 1 := by
        rw [monomial_apply]
        simp [x₀]
      rw [hmon, mul_one]
    · intro S _ hSne
      by_cases hc : c S = 0
      · rw [hc, zero_mul]
      · have hS_supp : S ∈ supp := mem_filter.mpr ⟨mem_univ S, hc⟩
        have hcard_le : #S₀ ≤ #S := hS₀_min S hS_supp
        have hnot_sub : ¬S ⊆ S₀ := fun hsub ↦ hSne (eq_of_subset_of_card_le hsub hcard_le)
        rw [monomial_apply]
        have hnot_all : ¬∀ i ∈ S, x₀ i = true := by
          intro hall
          apply hnot_sub
          intro i hi
          simpa [x₀] using hall i hi
        simp [hnot_all]
    · intro hnot
      exact absurd (mem_univ S₀) hnot
  rw [hsingle] at hval
  exact hS₀_ne hval

private theorem exists_coeffs_of_mem_lowDegree {n d : ℕ} {f : BitString n → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) :
    ∃ b : Finset (Fin n) → ZMod 2, (∀ S, d < #S → b S = 0) ∧
      ∀ x, f x = ∑ S : Finset (Fin n), b S * monomial (ZMod 2) S x := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S₀, hS₀, rfl⟩ := hg
    refine ⟨fun S ↦ if S = S₀ then 1 else 0, fun S hS ↦ ?_, fun x ↦ ?_⟩
    · have hne : S ≠ S₀ := by
        intro h
        subst h
        exact absurd hS (not_lt.mpr hS₀)
      simp [hne]
    · simp
  | zero =>
    exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ by simp⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, hb₁, hf₁⟩ := ih₁
    obtain ⟨b₂, hb₂, hf₂⟩ := ih₂
    refine ⟨fun S ↦ b₁ S + b₂ S, fun S hS ↦ by simp [hb₁ S hS, hb₂ S hS], fun x ↦ ?_⟩
    simp [hf₁ x, hf₂ x, add_mul, sum_add_distrib]
  | smul r f₁ _ ih₁ =>
    obtain ⟨b₁, hb₁, hf₁⟩ := ih₁
    refine ⟨fun S ↦ r * b₁ S, fun S hS ↦ by simp [hb₁ S hS], fun x ↦ ?_⟩
    simp [hf₁ x, mul_assoc, ← mul_sum]

/-- Every symmetric `𝔽₂`-polynomial of degree `d < 2 ^ r` depends only on the Hamming weight
modulo `2 ^ r`. -/
theorem symmetric_lowDegree_weight_mod_two_pow_eq {n d r : ℕ} {p : BitString n → Bool}
    (hsym : BooleanFunction.IsSymmetric p)
    (hdeg : (fun x ↦ bitVal (ZMod 2) (p x)) ∈ lowDegree (ZMod 2) (Fin n) d)
    (hd : d < 2 ^ r) :
    ∀ x y : BitString n, weight x % 2 ^ r = weight y % 2 ^ r → p x = p y := by
  obtain ⟨a, ha⟩ := hsym.exists_eq_comp_weight
  let g : ℕ → ZMod 2 := fun w ↦ bitVal (ZMod 2) (a w)
  let c : ℕ → ZMod 2 := binomInterpCoeff g
  have hrep : ∀ x : BitString n,
      bitVal (ZMod 2) (p x) = ∑ S : Finset (Fin n), c #S * monomial (ZMod 2) S x := by
    intro x
    have h1 : bitVal (ZMod 2) (p x) = g (weight x) := by rw [← ha x]
    rw [h1, ← sum_binomInterpCoeff_mul_choose_of_lt g (Nat.lt_succ_of_le (weight_le_length x))]
    have hgroup : ∑ j ∈ range (n + 1), c j * ((weight x).choose j : ZMod 2) =
        ∑ j ∈ range (n + 1), ∑ S : Finset (Fin n) with #S = j, c #S * monomial (ZMod 2) S x := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← elemSymmF2_eq_choose n j x, elemSymmF2, mul_sum]
      refine sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2]
    rw [hgroup]
    exact Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin n))))
      (t := range (n + 1)) (g := Finset.card)
      (fun S _ ↦ mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S)))
      (f := fun S ↦ c #S * monomial (ZMod 2) S x)
  obtain ⟨b, hb_deg, hb_eq⟩ := exists_coeffs_of_mem_lowDegree hdeg
  have hdiff : ∀ x : BitString n,
      ∑ S : Finset (Fin n), (c #S - b S) * monomial (ZMod 2) S x = 0 := by
    intro x
    simp_rw [sub_mul, sum_sub_distrib, ← hrep x, ← hb_eq x, sub_self]
  have hcb : ∀ S : Finset (Fin n), c #S = b S := fun S ↦
    sub_eq_zero.mp (coeff_eq_zero_of_sum_monomial_eq_zero _ hdiff S)
  have hc_zero : ∀ j ≤ n, d < j → c j = 0 := by
    intro j hj hdj
    obtain ⟨S, -, hSj⟩ := exists_subset_card_eq (by simpa using hj : j ≤ #(univ : Finset (Fin n)))
    rw [← hSj, hcb S, hb_deg S (hSj.symm ▸ hdj)]
  have hformula : ∀ x : BitString n,
      bitVal (ZMod 2) (p x) =
        ∑ j ∈ range (min d n + 1), c j * (((weight x % 2 ^ r).choose j : ℕ) : ZMod 2) := by
    intro x
    have h1 : bitVal (ZMod 2) (p x) = g (weight x) := by rw [← ha x]
    rw [h1, ← sum_binomInterpCoeff_mul_choose_of_lt g (Nat.lt_succ_of_le (weight_le_length x))]
    have hsub : range (min d n + 1) ⊆ range (n + 1) :=
      range_mono (Nat.succ_le_succ (min_le_right _ _))
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjr : j < 2 ^ r := by
        have hjd : j ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
        omega
      rw [choose_mod_two_pow_eq hjr]
    · intro j hj hn
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjgt : d < j := by
        simp only [mem_range, not_lt] at hn
        omega
      change c j * (((weight x).choose j : ℕ) : ZMod 2) = 0
      rw [hc_zero j hjle hjgt, zero_mul]
  intro x y hmod
  have hbv : bitVal (ZMod 2) (p x) = bitVal (ZMod 2) (p y) := by
    rw [hformula x, hformula y, hmod]
  cases hx : p x <;> cases hy : p y <;> simp_all [bitVal]

/-- Every Boolean function depending only on `weight x % 2 ^ r` is symmetric and computable by an
`𝔽₂`-polynomial of degree at most `2 ^ r - 1`. -/
theorem symmetric_lowDegree_of_weight_mod_two_pow_eq {n r : ℕ} {p : BitString n → Bool}
    (hmod : ∀ x y : BitString n, weight x % 2 ^ r = weight y % 2 ^ r → p x = p y) :
    BooleanFunction.IsSymmetric p ∧
      (fun x ↦ bitVal (ZMod 2) (p x)) ∈ lowDegree (ZMod 2) (Fin n) (2 ^ r - 1) := by
  have hsym : BooleanFunction.IsSymmetric p := fun x y hxy ↦ hmod x y (by rw [hxy])
  refine ⟨hsym, ?_⟩
  classical
  let g : ℕ → ZMod 2 := fun rem ↦
    if h : ∃ x : BitString n, weight x % 2 ^ r = rem then bitVal (ZMod 2) (p h.choose) else 0
  have hg : ∀ x : BitString n, g (weight x % 2 ^ r) = bitVal (ZMod 2) (p x) := by
    intro x
    have hex : ∃ y : BitString n, weight y % 2 ^ r = weight x % 2 ^ r := ⟨x, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    rw [hmod hex.choose x hex.choose_spec]
  let c : ℕ → ZMod 2 := binomInterpCoeff g
  have hpow_pos : 0 < 2 ^ r := Nat.pow_pos two_pos
  have heq : (fun x : BitString n ↦ bitVal (ZMod 2) (p x)) =
      ∑ j ∈ range (2 ^ r), c j • elemSymmF2 n j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, elemSymmF2_eq_choose]
    rw [← hg x, ← sum_binomInterpCoeff_mul_choose_of_lt g (Nat.mod_lt (weight x) hpow_pos)]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← choose_mod_two_pow_eq (mem_range.mp hj)]
  rw [heq]
  refine sum_mem_lowDegree _ fun j hj ↦ ?_
  have hjle : j ≤ 2 ^ r - 1 := Nat.le_sub_one_of_lt (mem_range.mp hj)
  exact Submodule.smul_mem _ (c j) (lowDegree_mono hjle (elemSymmF2_mem_lowDegree n j))

/-- Exact characterization of symmetric `𝔽₂`-polynomials of degree `< 2 ^ r`: a Boolean function on
`n` bits is symmetric of `𝔽₂`-degree at most `2 ^ r - 1` if and only if its value depends only on
the Hamming weight modulo `2 ^ r`. -/
theorem symmetric_lowDegree_iff_weight_mod_two_pow_eq {n r : ℕ} {p : BitString n → Bool} :
    (BooleanFunction.IsSymmetric p ∧
        (fun x ↦ bitVal (ZMod 2) (p x)) ∈ lowDegree (ZMod 2) (Fin n) (2 ^ r - 1)) ↔
      (∀ x y : BitString n, weight x % 2 ^ r = weight y % 2 ^ r → p x = p y) := by
  constructor
  · rintro ⟨hsym, hdeg⟩
    exact symmetric_lowDegree_weight_mod_two_pow_eq hsym hdeg
      (Nat.sub_lt (Nat.pow_pos two_pos) one_pos)
  · exact symmetric_lowDegree_of_weight_mod_two_pow_eq

end CslibFrontier.Foundations.BooleanAnalysis
