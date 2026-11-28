module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $p$-Biased Fourier Analysis and Global Hypercontractivity

Develops the orthonormal $p$-biased Fourier basis on the Boolean hypercube under
`Cslib.BitString.bernoulliAverage p`, generalized $p$-biased influences, global
$(2, 4)$-hypercontractivity via elementary coordinate induction, and symmetric $p$-biased
$(2, 4)$-hypercontractivity for coordinate-symmetric low-degree functions when
$d \le m \min(p, 1 - p)$.

## Main definitions

* `IsCoordSymmetric`: invariance of a function on `Fin m → Bool` under coordinate permutations.
* `pBiasedBitChar`, `pBiasedChar`, `pBiasedCoeff`, `pBiasedInfluence`: orthonormal $p$-biased
  Fourier characters, coefficients, and generalized influences $I_S(f)$.

## Main results

* `bernoulliAverage_pBiasedChar_mul`, `sum_pBiasedCoeff_mul_char`,
  `bernoulliAverage_sq_eq_sum_pBiasedCoeff_sq`: orthonormality, Fourier inversion, and Parseval's
  identity on the $p$-biased hypercube.
* `mem_lowDegree_iff_pBiasedCoeff_eq_zero`: degree characterization in the $p$-biased Fourier basis.
* `keevash_global_hypercontractivity`: $p$-biased global $(2, 4)$-hypercontractivity from uniform
  bounds on generalized influences.
* `pBiased_symmetric_hypercontractivity`: $(2, 4)$-hypercontractivity for coordinate-symmetric
  degree-$\le d$ functions when $d \le m \min(p, 1 - p)$.
* `pBiased_symmetric_counterexample_gt_half`: explicit counterexample showing that the bound fails
  for $p > 1/2$ close to $1$ under the asymmetric condition $d \le m p$.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity

open Finset Cslib.BitString
open scoped BigOperators

/-- A function on `Fin m → Bool` is coordinate-symmetric if it is invariant under all coordinate
permutations in `Equiv.Perm (Fin m)`. -/
@[expose] def IsCoordSymmetric {m : ℕ} (f : (Fin m → Bool) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (x : Fin m → Bool), f (fun i ↦ x (π i)) = f x

/-- Single-coordinate $p$-biased Fourier character
$\chi^p_{\{i\}}(b) = \frac{b - p}{\sqrt{p(1-p)}}$. -/
@[expose] noncomputable def pBiasedBitChar (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

/-- $p$-biased Fourier character $\chi^p_S(x) = \prod_{i \in S} \frac{x_i - p}{\sqrt{p(1-p)}}$. -/
@[expose] noncomputable def pBiasedChar {ι : Type*} (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, pBiasedBitChar p (x i)

/-- $p$-biased Fourier coefficient $\hat{f}_S = \mathbb{E}_{\operatorname{Ber}(p)^{\otimes \iota}}
[f \cdot \chi^p_S]$. -/
@[expose] noncomputable def pBiasedCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  Cslib.BitString.bernoulliAverage p (fun x ↦ f x * pBiasedChar p S x)

/-- Generalized influence $I_S(f) = (p(1-p))^{-|S|} \sum_{T \supseteq S} \hat{f}_T^2$. -/
@[expose] noncomputable def pBiasedInfluence {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  (p * (1 - p))⁻¹ ^ S.card * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2

/-- First moment of the single-coordinate $p$-biased character is zero. -/
theorem pBiasedBitChar_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pBiasedBitChar p false + p * pBiasedBitChar p true = 0 := by
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))).ne'
  simp only [pBiasedBitChar, Bool.false_eq_true, ↓reduceIte]
  field_simp [hs]
  ring

/-- Second moment of the single-coordinate $p$-biased character is one. -/
theorem pBiasedBitChar_sq_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pBiasedBitChar p false ^ 2 + p * pBiasedBitChar p true ^ 2 = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  simp only [pBiasedBitChar, Bool.false_eq_true, ↓reduceIte, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- Third moment of the single-coordinate $p$-biased character. -/
theorem pBiasedBitChar_cube_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pBiasedBitChar p false ^ 3 + p * pBiasedBitChar p true ^ 3 =
      (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [pBiasedBitChar, Bool.false_eq_true, ↓reduceIte, div_pow,
    show Real.sqrt (p * (1 - p)) ^ 3 = p * (1 - p) * Real.sqrt (p * (1 - p)) by
      rw [pow_succ, Real.sq_sqrt hpos.le]]
  field_simp [hpos.ne', hs]
  ring

/-- Fourth moment of the single-coordinate $p$-biased character is $(p(1-p))^{-1} - 3$. -/
theorem pBiasedBitChar_pow_four_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pBiasedBitChar p false ^ 4 + p * pBiasedBitChar p true ^ 4 =
      (p * (1 - p))⁻¹ - 3 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  simp only [pBiasedBitChar, Bool.false_eq_true, ↓reduceIte, div_pow,
    show Real.sqrt (p * (1 - p)) ^ 4 = (p * (1 - p)) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]]
  field_simp [hpos.ne']
  ring

/-- Orthonormality of $p$-biased Fourier characters under `bernoulliAverage p`. -/
theorem bernoulliAverage_pBiasedChar_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    Cslib.BitString.bernoulliAverage p (fun x ↦ pBiasedChar p S x * pBiasedChar p T x) =
      if S = T then 1 else 0 := by
  have hprod (x : ι → Bool) : pBiasedChar p S x * pBiasedChar p T x =
      ∏ i : ι, (if i ∈ S then pBiasedBitChar p (x i) else 1) *
        (if i ∈ T then pBiasedBitChar p (x i) else 1) := by
    rw [pBiasedChar, pBiasedChar, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter,
      univ_inter]
  rw [show (fun x : ι → Bool ↦ pBiasedChar p S x * pBiasedChar p T x) =
    fun x ↦ ∏ i : ι, (if i ∈ S then pBiasedBitChar p (x i) else 1) *
      (if i ∈ T then pBiasedBitChar p (x i) else 1) from funext hprod,
    Cslib.BitString.bernoulliAverage_prod (g := fun i b ↦
      (if i ∈ S then pBiasedBitChar p b else 1) * (if i ∈ T then pBiasedBitChar p b else 1))]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, ← sq]
      exact pBiasedBitChar_sq_mean hp0 hp1
    · simp only [hi, ↓reduceIte, mul_one]
      ring
  · simp only [hST, ↓reduceIte]
    have hne : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext fun i ↦ ⟨fun hi ↦ (h i).1 hi,
        fun hi ↦ by by_contra hS; exact (h i).2 hS hi⟩)
    obtain ⟨i, hi | hi⟩ := hne
    · refine prod_eq_zero (mem_univ i) ?_
      simp only [hi.1, hi.2, ↓reduceIte, mul_one]
      exact pBiasedBitChar_mean hp0 hp1
    · refine prod_eq_zero (mem_univ i) ?_
      simp only [hi.1, hi.2, ↓reduceIte, one_mul]
      exact pBiasedBitChar_mean hp0 hp1

/-- $p$-biased Fourier expansion: every function equals $\sum_S \hat{f}_S \chi^p_S$. -/
theorem sum_pBiasedCoeff_mul_char {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, pBiasedCoeff p f S * pBiasedChar p S x = f x := by
  have hpos (y : ι → Bool) : 0 < Cslib.BitString.bernoulliWeight p y :=
    Cslib.BitString.bernoulliWeight_pos hp0 hp1 y
  have hdelta (y : ι → Bool) :
      ∑ S : Finset ι, pBiasedChar p S y * pBiasedChar p S x =
        if y = x then (Cslib.BitString.bernoulliWeight p y)⁻¹ else 0 := by
    have hfactor : ∑ S : Finset ι, pBiasedChar p S y * pBiasedChar p S x =
        ∏ i : ι, (pBiasedBitChar p (y i) * pBiasedBitChar p (x i) + 1) := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [pBiasedChar, prod_mul_distrib, prod_const_one, mul_one]
    rw [hfactor]
    have hbit (a b : Bool) : pBiasedBitChar p a * pBiasedBitChar p b + 1 =
        if a = b then (if a then p else 1 - p)⁻¹ else 0 := by
      have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
      cases a <;> cases b <;>
        simp only [pBiasedBitChar, Bool.false_eq_true, ↓reduceIte,
          Bool.true_eq_false, div_mul_div_comm, Real.mul_self_sqrt hpq.le] <;>
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne'] <;> ring
    simp_rw [hbit]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Cslib.BitString.bernoulliWeight, ← prod_inv_distrib]
    · simp only [hyx, ↓reduceIte]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [pBiasedCoeff, Cslib.BitString.bernoulliAverage, sum_mul]
  rw [sum_comm]
  have hinner (y : ι → Bool) :
      ∑ S : Finset ι, Cslib.BitString.bernoulliWeight p y * (f y * pBiasedChar p S y) *
          pBiasedChar p S x =
        Cslib.BitString.bernoulliWeight p y * f y *
          ∑ S : Finset ι, pBiasedChar p S y * pBiasedChar p S x := by
    rw [mul_sum]
    exact sum_congr rfl fun S _ ↦ by ring
  simp_rw [hinner, hdelta]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    field_simp [(hpos x).ne']
  · intro y _ hyx
    simp only [hyx, ↓reduceIte, mul_zero]
  · intro h; exact False.elim (h (mem_univ x))

/-- Uniqueness of $p$-biased Fourier coefficients. -/
theorem pBiasedCoeff_sum_mul_char {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : Finset ι → ℝ) (S : Finset ι) :
    pBiasedCoeff p (fun x ↦ ∑ T, c T * pBiasedChar p T x) S = c S := by
  simp only [pBiasedCoeff, sum_mul, Cslib.BitString.bernoulliAverage_sum]
  rw [Finset.sum_eq_single S]
  · simp only [mul_assoc, Cslib.BitString.bernoulliAverage_const_mul,
      bernoulliAverage_pBiasedChar_mul hp0 hp1, ↓reduceIte, mul_one]
  · intro T _ hTS
    simp only [mul_assoc, Cslib.BitString.bernoulliAverage_const_mul,
      bernoulliAverage_pBiasedChar_mul hp0 hp1, hTS, ↓reduceIte, mul_zero]
  · intro h; exact False.elim (h (mem_univ S))

/-- Parseval's identity on the $p$-biased hypercube:
$\mathbb{E}[f^2] = \sum_S \hat{f}_S^2$. -/
theorem bernoulliAverage_sq_eq_sum_pBiasedCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) =
      ∑ S : Finset ι, pBiasedCoeff p f S ^ 2 := by
  have hexp (x : ι → Bool) : f x ^ 2 =
      ∑ S : Finset ι, pBiasedCoeff p f S * (f x * pBiasedChar p S x) := by
    have h1 : f x ^ 2 = (∑ S : Finset ι, pBiasedCoeff p f S * pBiasedChar p S x) * f x := by
      rw [sq, sum_pBiasedCoeff_mul_char hp0 hp1 f x]
    rw [h1, sum_mul]
    exact sum_congr rfl fun S _ ↦ by ring
  simp_rw [hexp, Cslib.BitString.bernoulliAverage_sum, Cslib.BitString.bernoulliAverage_const_mul]
  exact sum_congr rfl fun S _ ↦ by rw [← pBiasedCoeff, sq]

/-- Degree characterization in the $p$-biased Fourier basis: a function belongs to
`lowDegree ℝ ι d` iff its $p$-biased Fourier coefficients vanish above degree `d`. -/
theorem mem_lowDegree_iff_pBiasedCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {d : ℕ} {f : (ι → Bool) → ℝ} :
    f ∈ Cslib.BitString.lowDegree ℝ ι d ↔ ∀ S : Finset ι, d < S.card → pBiasedCoeff p f S = 0 := by
  constructor
  · intro hf S hS
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨U, hU, rfl⟩ := hg
      have hne : ∃ i ∈ S, i ∉ U := by
        by_contra h
        push Not at h
        have hsub : S ⊆ U := fun i hi ↦ h i hi
        exact absurd (card_le_card hsub) (not_le.mpr (lt_of_le_of_lt hU hS))
      obtain ⟨i₀, hi₀S, hi₀U⟩ := hne
      rw [pBiasedCoeff]
      have hprod (x : ι → Bool) : Cslib.BitString.monomial ℝ U x * pBiasedChar p S x =
          ∏ i : ι, (if i ∈ U then Cslib.BitString.bitVal ℝ (x i) else 1) *
            (if i ∈ S then pBiasedBitChar p (x i) else 1) := by
        rw [Cslib.BitString.monomial, pBiasedChar, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
          univ_inter, univ_inter]
      rw [show (fun x : ι → Bool ↦ Cslib.BitString.monomial ℝ U x * pBiasedChar p S x) =
          fun x ↦ ∏ i : ι, (if i ∈ U then Cslib.BitString.bitVal ℝ (x i) else 1) *
            (if i ∈ S then pBiasedBitChar p (x i) else 1) from funext hprod,
        Cslib.BitString.bernoulliAverage_prod (g := fun i b ↦
          (if i ∈ U then Cslib.BitString.bitVal ℝ b else 1) *
          (if i ∈ S then pBiasedBitChar p b else 1))]
      refine prod_eq_zero (mem_univ i₀) ?_
      simp only [hi₀U, hi₀S, ↓reduceIte, one_mul]
      exact pBiasedBitChar_mean hp0 hp1
    | zero => simp [pBiasedCoeff, Cslib.BitString.bernoulliAverage]
    | add g₁ g₂ _ _ hg₁ hg₂ =>
      simp only [pBiasedCoeff, Pi.add_apply, add_mul, Cslib.BitString.bernoulliAverage_add]
      change pBiasedCoeff p g₁ S + pBiasedCoeff p g₂ S = 0
      rw [hg₁, hg₂, add_zero]
    | smul a g _ hg =>
      simp only [pBiasedCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc,
        Cslib.BitString.bernoulliAverage_const_mul]
      change a * pBiasedCoeff p g S = 0
      rw [hg, mul_zero]
  · intro hf
    have heq : f = ∑ S ∈ univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        pBiasedCoeff p f S • pBiasedChar p S := by
      funext x
      rw [← sum_pBiasedCoeff_mul_char hp0 hp1 f x, Finset.sum_apply, sum_filter]
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S.card ≤ d
      · simp [hS]
      · simp [hS, hf S (not_le.mp hS)]
    rw [heq]
    refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
    have hdeg1 (i : ι) : (fun x : ι → Bool ↦ pBiasedBitChar p (x i)) ∈
        Cslib.BitString.lowDegree ℝ ι 1 := by
      have hlin : (fun x : ι → Bool ↦ pBiasedBitChar p (x i)) =
          (Real.sqrt (p * (1 - p)))⁻¹ •
            ((fun x ↦ Cslib.BitString.bitVal ℝ (x i)) - fun _ ↦ p) := by
        funext x
        simp only [pBiasedBitChar, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
        cases x i <;> simp [Cslib.BitString.bitVal]
      rw [hlin]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Cslib.BitString.bitVal_mem_lowDegree i) (Cslib.BitString.const_mem_lowDegree 1 p))
    have hprod : pBiasedChar p S = ∏ i ∈ S, (fun x : ι → Bool ↦ pBiasedBitChar p (x i)) := by
      funext x; simp [pBiasedChar]
    rw [hprod]
    exact Cslib.BitString.lowDegree_mono (by simpa using (mem_filter.mp hS).2)
      (Cslib.BitString.prod_mem_lowDegree S fun i _ ↦ hdeg1 i)

/-- Symmetry of $p$-biased Fourier coefficients for coordinate-symmetric functions:
if $|T| = |T'|$, then $\hat{f}_T = \hat{f}_{T'}$. -/
theorem pBiasedCoeff_eq_of_isCoordSymmetric {m : ℕ} {p : ℝ} {f : (Fin m → Bool) → ℝ}
    (hsym : IsCoordSymmetric f) {T T' : Finset (Fin m)} (hcard : T.card = T'.card) :
    pBiasedCoeff p f T = pBiasedCoeff p f T' := by
  have hex : ∃ π : Equiv.Perm (Fin m), T'.map π.toEmbedding = T := by
    have hc : (univ \ T').card = (univ \ T).card := by
      rw [card_sdiff, card_sdiff, inter_univ, inter_univ, hcard]
    let e₁ : T' ≃ T := Fintype.equivOfCardEq (by simp [hcard])
    let e₂ : (univ \ T' : Finset (Fin m)) ≃ (univ \ T : Finset (Fin m)) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])
    let π : Equiv.Perm (Fin m) :=
      { toFun := fun i ↦ if h : i ∈ T' then (e₁ ⟨i, h⟩).1
          else (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).1
        invFun := fun j ↦ if h : j ∈ T then (e₁.symm ⟨j, h⟩).1
          else (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).1
        left_inv := fun i ↦ by
          by_cases h : i ∈ T'
          · simp [h, (e₁ ⟨i, h⟩).2]
          · have hnot : (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).1 ∉ T :=
              (mem_sdiff.mp (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).2).2
            simp [h, hnot]
        right_inv := fun j ↦ by
          by_cases h : j ∈ T
          · simp [h, (e₁.symm ⟨j, h⟩).2]
          · have hnot : (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).1 ∉ T' :=
              (mem_sdiff.mp (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).2).2
            simp [h, hnot] }
    refine ⟨π, Finset.ext fun j ↦ ?_⟩
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp [π, hi, (e₁ ⟨i, hi⟩).2]
    · intro hj
      refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
      simp [π, (e₁.symm ⟨j, hj⟩).2]
  obtain ⟨π, hπ⟩ := hex
  rw [pBiasedCoeff, pBiasedCoeff, ← Cslib.BitString.bernoulliAverage_reindex π p]
  congr 1
  funext x
  have hfx : f (fun j ↦ x (π.symm j)) = f x := hsym π.symm x
  have hchi : pBiasedChar p T (fun j ↦ x (π.symm j)) = pBiasedChar p T' x := by
    rw [← hπ, pBiasedChar, pBiasedChar, prod_map]
    exact prod_congr rfl fun i _ ↦ by simp
  rw [hfx, hchi]

private noncomputable def pBiasedBilinearEnergy {m : ℕ} (p : ℝ)
    (g h : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin m),
    ((1 : ℝ) / 4) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
      (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p g T ^ 2) *
      (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p h T ^ 2)

private noncomputable def splitZero {m : ℕ} (p : ℝ) (f : (Fin (m + 1) → Bool) → ℝ) :
    (Fin m → Bool) → ℝ :=
  fun x ↦ (1 - p) * f (Fin.cons false x) + p * f (Fin.cons true x)

private noncomputable def splitOne {m : ℕ} (p : ℝ) (f : (Fin (m + 1) → Bool) → ℝ) :
    (Fin m → Bool) → ℝ :=
  fun x ↦ Real.sqrt (p * (1 - p)) * (f (Fin.cons true x) - f (Fin.cons false x))

private theorem split_eq {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (Fin (m + 1) → Bool) → ℝ) (b : Bool) (x : Fin m → Bool) :
    f (Fin.cons b x) = splitZero p f x + pBiasedBitChar p b * splitOne p f x := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  cases b <;>
    simp only [splitZero, splitOne, pBiasedBitChar, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hs] <;> ring

private theorem pBiasedCoeff_splitZero {m : ℕ} {p : ℝ}
    (f : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    pBiasedCoeff p (splitZero p f) T = pBiasedCoeff p f (T.map (Fin.succEmb m)) := by
  rw [pBiasedCoeff, pBiasedCoeff, Cslib.BitString.bernoulliAverage_cons]
  have hchar (b : Bool) (x : Fin m → Bool) :
      pBiasedChar p (T.map (Fin.succEmb m)) (Fin.cons b x) = pBiasedChar p T x := by
    rw [pBiasedChar, pBiasedChar, prod_map]
    exact prod_congr rfl fun i _ ↦ by simp
  simp_rw [hchar, splitZero, add_mul, mul_assoc, Cslib.BitString.bernoulliAverage_add,
    Cslib.BitString.bernoulliAverage_const_mul]

private theorem pBiasedCoeff_splitOne {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    pBiasedCoeff p (splitOne p f) T =
      pBiasedCoeff p f (insert 0 (T.map (Fin.succEmb m))) := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [pBiasedCoeff, pBiasedCoeff, Cslib.BitString.bernoulliAverage_cons]
  have h0not : (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := by simp
  have hchar (b : Bool) (x : Fin m → Bool) :
      pBiasedChar p (insert 0 (T.map (Fin.succEmb m))) (Fin.cons b x) =
        pBiasedBitChar p b * pBiasedChar p T x := by
    rw [pBiasedChar, prod_insert h0not, Fin.cons_zero, prod_map, pBiasedChar]
    congr 1
  simp_rw [hchar]
  have hpt (x : Fin m → Bool) :
      splitOne p f x * pBiasedChar p T x =
        (1 - p) * (f (Fin.cons false x) * (pBiasedBitChar p false * pBiasedChar p T x)) +
        p * (f (Fin.cons true x) * (pBiasedBitChar p true * pBiasedChar p T x)) := by
    simp only [splitOne, pBiasedBitChar, Bool.false_eq_true, ↓reduceIte]
    field_simp [hs]
    rw [Real.sq_sqrt hpos.le]
    ring
  simp_rw [hpt, Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_const_mul]

private theorem sum_finset_succ {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ S : Finset (Fin m), (F (S.map (Fin.succEmb m)) + F (insert 0 (S.map (Fin.succEmb m)))) := by
  rw [sum_add_distrib]
  have hpart : (univ : Finset (Finset (Fin (m + 1)))) =
      univ.filter (fun S ↦ (0 : Fin (m + 1)) ∉ S) ∪
      univ.filter (fun S ↦ (0 : Fin (m + 1)) ∈ S) := by
    ext S
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact (em ((0 : Fin (m + 1)) ∈ S)).symm
  have hdisj : Disjoint (univ.filter fun S : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∉ S)
      (univ.filter fun S : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ S) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  rw [hpart, sum_union hdisj]
  congr 1
  · refine Finset.sum_nbij' (fun S ↦ S.preimage Fin.succ (Fin.succ_injective m).injOn)
      (fun S ↦ S.map (Fin.succEmb m)) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro S _; simp
    · intro S hS
      have h0 : (0 : Fin (m + 1)) ∉ S := (mem_filter.mp hS).2
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ i => simp
    · intro S _
      ext i; simp
    · intro S hS
      have h0 : (0 : Fin (m + 1)) ∉ S := (mem_filter.mp hS).2
      congr 1
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ i => simp
  · refine Finset.sum_nbij' (fun S ↦ S.preimage Fin.succ (Fin.succ_injective m).injOn)
      (fun S ↦ insert 0 (S.map (Fin.succEmb m))) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro S _; simp
    · intro S hS
      have h0 : (0 : Fin (m + 1)) ∈ S := (mem_filter.mp hS).2
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ i => simp
    · intro S _
      ext i; simp
    · intro S hS
      have h0 : (0 : Fin (m + 1)) ∈ S := (mem_filter.mp hS).2
      congr 1
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ i => simp

private theorem pBiasedBilinearEnergy_succ {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g h : (Fin (m + 1) → Bool) → ℝ) :
    pBiasedBilinearEnergy p g h =
      pBiasedBilinearEnergy p (splitZero p g) (splitZero p h) +
      4 * pBiasedBilinearEnergy p (splitZero p g) (splitOne p h) +
      4 * pBiasedBilinearEnergy p (splitOne p g) (splitZero p h) +
      (16 + 4 * (p * (1 - p))⁻¹) * pBiasedBilinearEnergy p (splitOne p g) (splitOne p h) := by
  have hsum_no0 (f : (Fin (m + 1) → Bool) → ℝ) (S : Finset (Fin m)) :
      ∑ T ∈ univ.filter (S.map (Fin.succEmb m) ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2 =
        (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p (splitZero p f) T ^ 2) +
        4 * (∑ T ∈ univ.filter (S ⊆ ·),
          (4 : ℝ) ^ T.card * pBiasedCoeff p (splitOne p f) T ^ 2) := by
    rw [sum_filter, sum_finset_succ, sum_add_distrib, sum_filter, sum_filter, mul_sum]
    congr 1
    · refine sum_congr rfl fun T _ ↦ ?_
      have hsub : S.map (Fin.succEmb m) ⊆ T.map (Fin.succEmb m) ↔ S ⊆ T := by
        simp [Finset.subset_iff]
      simp only [hsub, card_map, pBiasedCoeff_splitZero]
    · refine sum_congr rfl fun T _ ↦ ?_
      have hsub : S.map (Fin.succEmb m) ⊆ insert 0 (T.map (Fin.succEmb m)) ↔ S ⊆ T := by
        simp [Finset.subset_iff]
      have h0not : (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := by simp
      simp only [hsub, card_insert_of_notMem h0not, card_map, pow_succ',
        pBiasedCoeff_splitOne hp0 hp1]
      split_ifs <;> ring
  have hsum_with0 (f : (Fin (m + 1) → Bool) → ℝ) (S : Finset (Fin m)) :
      ∑ T ∈ univ.filter (insert 0 (S.map (Fin.succEmb m)) ⊆ ·),
          (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2 =
        4 * (∑ T ∈ univ.filter (S ⊆ ·),
          (4 : ℝ) ^ T.card * pBiasedCoeff p (splitOne p f) T ^ 2) := by
    rw [sum_filter, sum_finset_succ, sum_add_distrib, sum_filter, mul_sum]
    have hfirst : ∑ T : Finset (Fin m),
        (if insert 0 (S.map (Fin.succEmb m)) ⊆ T.map (Fin.succEmb m) then
          (4 : ℝ) ^ (T.map (Fin.succEmb m)).card * pBiasedCoeff p f (T.map (Fin.succEmb m)) ^ 2
        else 0) = 0 := by
      refine sum_eq_zero fun T _ ↦ ?_
      have hnot : ¬(insert 0 (S.map (Fin.succEmb m)) ⊆ T.map (Fin.succEmb m)) := by
        intro h
        have h0 : (0 : Fin (m + 1)) ∈ T.map (Fin.succEmb m) := h (mem_insert_self _ _)
        simp at h0
      simp [hnot]
    rw [hfirst, zero_add]
    refine sum_congr rfl fun T _ ↦ ?_
    have hsub : insert 0 (S.map (Fin.succEmb m)) ⊆ insert 0 (T.map (Fin.succEmb m)) ↔ S ⊆ T := by
      simp [Finset.subset_iff]
    have h0not : (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := by simp
    simp only [hsub, card_insert_of_notMem h0not, card_map, pow_succ',
      pBiasedCoeff_splitOne hp0 hp1]
    split_ifs <;> ring
  rw [pBiasedBilinearEnergy, sum_finset_succ]
  have hR : pBiasedBilinearEnergy p (splitZero p g) (splitZero p h) +
      4 * pBiasedBilinearEnergy p (splitZero p g) (splitOne p h) +
      4 * pBiasedBilinearEnergy p (splitOne p g) (splitZero p h) +
      (16 + 4 * (p * (1 - p))⁻¹) * pBiasedBilinearEnergy p (splitOne p g) (splitOne p h) =
      ∑ S : Finset (Fin m), (
        (1 / 4 : ℝ) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitZero p g) T ^ 2) *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitZero p h) T ^ 2) +
        4 * ((1 / 4 : ℝ) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitZero p g) T ^ 2) *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitOne p h) T ^ 2)) +
        4 * ((1 / 4 : ℝ) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitOne p g) T ^ 2) *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitZero p h) T ^ 2)) +
        (16 + 4 * (p * (1 - p))⁻¹) * ((1 / 4 : ℝ) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitOne p g) T ^ 2) *
          (∑ T ∈ univ.filter (S ⊆ ·), 4 ^ T.card * pBiasedCoeff p (splitOne p h) T ^ 2))) := by
    simp only [pBiasedBilinearEnergy, sum_add_distrib, ← mul_sum]
  rw [hR]
  refine sum_congr rfl fun S _ ↦ ?_
  have h0not : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := by simp
  rw [hsum_no0 g S, hsum_no0 h S, hsum_with0 g S, hsum_with0 h S]
  rw [card_insert_of_notMem h0not, card_map, pow_succ', pow_succ']
  ring

private theorem bernoulliAverage_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (Fin m → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ Cslib.BitString.bernoulliAverage p f := by
  have h0 : Cslib.BitString.bernoulliAverage p (fun _ : Fin m → Bool ↦ (0 : ℝ)) = 0 := by
    simp [Cslib.BitString.bernoulliAverage]
  exact h0 ▸ Cslib.BitString.bernoulliAverage_mono hp0 hp1 hf

private theorem bernoulliAverage_sq_mul_sq_le {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g h : (Fin m → Bool) → ℝ) :
    Cslib.BitString.bernoulliAverage p (fun x ↦ g x ^ 2 * h x ^ 2) ≤
      pBiasedBilinearEnergy p g h := by
  induction m with
  | zero =>
    rw [pBiasedBilinearEnergy]
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [mem_univ, mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hcoeff (f : (Fin 0 → Bool) → ℝ) : pBiasedCoeff p f ∅ = f default := by
      simp only [pBiasedCoeff, pBiasedChar, prod_empty, mul_one,
        Cslib.BitString.bernoulliAverage, Cslib.BitString.bernoulliWeight, Fintype.sum_unique,
        Fintype.prod_empty, one_mul]
      exact congrArg f (Subsingleton.elim _ _)
    rw [huniv, sum_singleton]
    simp only [card_empty, pow_zero, one_mul, empty_subset, filter_true, sum_singleton, hcoeff,
      Cslib.BitString.bernoulliAverage, Cslib.BitString.bernoulliWeight, Fintype.sum_unique,
      Fintype.prod_empty]
    apply le_of_eq
    congr 1
    · exact congrArg (· ^ 2) (congrArg g (Subsingleton.elim _ _))
    · exact congrArg (· ^ 2) (congrArg h (Subsingleton.elim _ _))
  | succ m ih =>
    have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have h1 := pBiasedBitChar_mean hp0 hp1
    have h2 := pBiasedBitChar_sq_mean hp0 hp1
    have h3 := pBiasedBitChar_cube_mean hp0 hp1
    have h4 := pBiasedBitChar_pow_four_mean hp0 hp1
    have hstep (x : Fin m → Bool) :
        (1 - p) * (g (Fin.cons false x) ^ 2 * h (Fin.cons false x) ^ 2) +
          p * (g (Fin.cons true x) ^ 2 * h (Fin.cons true x) ^ 2) ≤
        splitZero p g x ^ 2 * splitZero p h x ^ 2 +
          4 * (splitZero p g x ^ 2 * splitOne p h x ^ 2) +
          4 * (splitOne p g x ^ 2 * splitZero p h x ^ 2) +
          3 * (p * (1 - p))⁻¹ * (splitOne p g x ^ 2 * splitOne p h x ^ 2) := by
      set g0 := splitZero p g x
      set g1 := splitOne p g x
      set h0 := splitZero p h x
      set h1v := splitOne p h x
      set c0 := pBiasedBitChar p false
      set c1 := pBiasedBitChar p true
      have hgf : g (Fin.cons false x) = g0 + c0 * g1 := split_eq hp0 hp1 g false x
      have hgt : g (Fin.cons true x) = g0 + c1 * g1 := split_eq hp0 hp1 g true x
      have hhf : h (Fin.cons false x) = h0 + c0 * h1v := split_eq hp0 hp1 h false x
      have hht : h (Fin.cons true x) = h0 + c1 * h1v := split_eq hp0 hp1 h true x
      rw [hgf, hgt, hhf, hht]
      set m3 := (1 - p) * c0 ^ 3 + p * c1 ^ 3
      set m4 := (1 - p) * c0 ^ 4 + p * c1 ^ 4
      have hexp :
          (1 - p) * ((g0 + c0 * g1) ^ 2 * (h0 + c0 * h1v) ^ 2) +
            p * ((g0 + c1 * g1) ^ 2 * (h0 + c1 * h1v) ^ 2) =
          g0 ^ 2 * h0 ^ 2 + g0 ^ 2 * h1v ^ 2 + g1 ^ 2 * h0 ^ 2 + 4 * g0 * g1 * h0 * h1v +
            2 * m3 * (g0 * g1 * h1v ^ 2 + g1 ^ 2 * h0 * h1v) + m4 * g1 ^ 2 * h1v ^ 2 := by
        have hsum1 : (1 - p) + p = 1 := by ring
        linear_combination
          (g0 ^ 2 * h0 ^ 2) * hsum1 +
          (2 * g0 ^ 2 * h0 * h1v + 2 * g0 * g1 * h0 ^ 2) * h1 +
          (g0 ^ 2 * h1v ^ 2 + 4 * g0 * g1 * h0 * h1v + g1 ^ 2 * h0 ^ 2) * h2
      rw [hexp]
      have hm3_sq : m3 ^ 2 ≤ (p * (1 - p))⁻¹ := by
        have h3eq : m3 = (1 - 2 * p) / Real.sqrt (p * (1 - p)) := h3
        rw [h3eq, div_pow, Real.sq_sqrt hpos.le, ← one_div]
        rw [div_le_div_iff_of_pos_right hpos]
        nlinarith [mul_pos hp0 (sub_pos.mpr hp1)]
      have hm4_le : m4 ≤ (p * (1 - p))⁻¹ := by
        have h4eq : m4 = (p * (1 - p))⁻¹ - 3 := h4
        linarith
      have ham1 : 4 * g0 * g1 * h0 * h1v ≤ 2 * g0 ^ 2 * h1v ^ 2 + 2 * g1 ^ 2 * h0 ^ 2 := by
        have hdiff : (2 * g0 ^ 2 * h1v ^ 2 + 2 * g1 ^ 2 * h0 ^ 2) - 4 * g0 * g1 * h0 * h1v =
            2 * (g0 * h1v - g1 * h0) ^ 2 := by ring
        linarith [sq_nonneg (g0 * h1v - g1 * h0)]
      have ham2 : 2 * m3 * (g0 * g1 * h1v ^ 2) ≤
          g0 ^ 2 * h1v ^ 2 + m3 ^ 2 * g1 ^ 2 * h1v ^ 2 := by
        have hdiff : (g0 ^ 2 * h1v ^ 2 + m3 ^ 2 * g1 ^ 2 * h1v ^ 2) -
            2 * m3 * (g0 * g1 * h1v ^ 2) = (g0 * h1v - m3 * g1 * h1v) ^ 2 := by ring
        linarith [sq_nonneg (g0 * h1v - m3 * g1 * h1v)]
      have ham3 : 2 * m3 * (g1 ^ 2 * h0 * h1v) ≤
          g1 ^ 2 * h0 ^ 2 + m3 ^ 2 * g1 ^ 2 * h1v ^ 2 := by
        have hdiff : (g1 ^ 2 * h0 ^ 2 + m3 ^ 2 * g1 ^ 2 * h1v ^ 2) -
            2 * m3 * (g1 ^ 2 * h0 * h1v) = (g1 * h0 - m3 * g1 * h1v) ^ 2 := by ring
        linarith [sq_nonneg (g1 * h0 - m3 * g1 * h1v)]
      have hm4_comb : (m4 + 2 * m3 ^ 2) * (g1 ^ 2 * h1v ^ 2) ≤
          3 * (p * (1 - p))⁻¹ * (g1 ^ 2 * h1v ^ 2) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [Cslib.BitString.bernoulliAverage_cons]
    have hcomb : (1 - p) * Cslib.BitString.bernoulliAverage p
          (fun x ↦ g (Fin.cons false x) ^ 2 * h (Fin.cons false x) ^ 2) +
        p * Cslib.BitString.bernoulliAverage p
          (fun x ↦ g (Fin.cons true x) ^ 2 * h (Fin.cons true x) ^ 2) =
        Cslib.BitString.bernoulliAverage p (fun x ↦
          (1 - p) * (g (Fin.cons false x) ^ 2 * h (Fin.cons false x) ^ 2) +
          p * (g (Fin.cons true x) ^ 2 * h (Fin.cons true x) ^ 2)) := by
      rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_const_mul,
        Cslib.BitString.bernoulliAverage_const_mul]
    rw [hcomb]
    refine (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le hstep).trans ?_
    simp only [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_const_mul]
    have hE11_nn : 0 ≤ pBiasedBilinearEnergy p (splitOne p g) (splitOne p h) :=
      (bernoulliAverage_nonneg hp0.le hp1.le (fun _ ↦ by positivity)).trans
        (ih (splitOne p g) (splitOne p h))
    rw [pBiasedBilinearEnergy_succ hp0 hp1 g h]
    have h00 := ih (splitZero p g) (splitZero p h)
    have h01 := ih (splitZero p g) (splitOne p h)
    have h10 := ih (splitOne p g) (splitZero p h)
    have h11 := ih (splitOne p g) (splitOne p h)
    have hcoeff : 3 * (p * (1 - p))⁻¹ ≤ 16 + 4 * (p * (1 - p))⁻¹ := by
      have : 0 ≤ (p * (1 - p))⁻¹ := inv_nonneg.mpr hpos.le
      linarith
    have hmul1 : (3 * (p * (1 - p))⁻¹) *
          Cslib.BitString.bernoulliAverage p (fun x ↦ splitOne p g x ^ 2 * splitOne p h x ^ 2) ≤
        (3 * (p * (1 - p))⁻¹) * pBiasedBilinearEnergy p (splitOne p g) (splitOne p h) :=
      mul_le_mul_of_nonneg_left h11 (by positivity)
    have hmul2 : (3 * (p * (1 - p))⁻¹) * pBiasedBilinearEnergy p (splitOne p g) (splitOne p h) ≤
        (16 + 4 * (p * (1 - p))⁻¹) * pBiasedBilinearEnergy p (splitOne p g) (splitOne p h) :=
      mul_le_mul_of_nonneg_right hcoeff hE11_nn
    linarith

/-- Global $(2, 4)$-hypercontractivity on the $p$-biased hypercube ($0 < p < 1$): if $f$ has
degree $\le d$ and generalized influences satisfy $I_S(f) \le b \cdot \mathbb{E}[f^2]$ for all
$|S| \le d$, then $\mathbb{E}[f^4] \le 20^d \cdot b \cdot \mathbb{E}[f^2]^2$, and in particular
$\mathbb{E}[f^4]^{1/4} \le 4^d \cdot b^{1/4} \cdot \sqrt{\mathbb{E}[f^2]}$. -/
theorem keevash_global_hypercontractivity {m d : ℕ} {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : 0 ≤ b) {f : (Fin m → Bool) → ℝ} (hf : f ∈ Cslib.BitString.lowDegree ℝ (Fin m) d)
    (hI : ∀ S : Finset (Fin m), S.card ≤ d →
      pBiasedInfluence p f S ≤ b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) :
    Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) ^ ((1 : ℝ) / 4) ≤
      (4 : ℝ) ^ d * b ^ ((1 : ℝ) / 4) *
        Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) := by
  have hdeg := (mem_lowDegree_iff_pBiasedCoeff_eq_zero hp0 hp1).mp hf
  have hE2_nn : 0 ≤ Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) :=
    bernoulliAverage_nonneg hp0.le hp1.le fun _ ↦ sq_nonneg _
  have hE4_nn : 0 ≤ Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) :=
    bernoulliAverage_nonneg hp0.le hp1.le fun _ ↦ by positivity
  have hE4_le : Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) ≤
      (20 : ℝ) ^ d * b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) ^ 2 := by
    have hbilin := bernoulliAverage_sq_mul_sq_le hp0 hp1 f f
    have h4eq : (fun x ↦ f x ^ 4) = fun x ↦ f x ^ 2 * f x ^ 2 := funext fun x ↦ by ring
    rw [h4eq]
    refine hbilin.trans ?_
    rw [pBiasedBilinearEnergy]
    have hterm (S : Finset (Fin m)) :
        ((1 : ℝ) / 4) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
            (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2) *
            (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2) ≤
          (16 : ℝ) ^ d * b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) *
            (((1 : ℝ) / 4) ^ S.card * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) := by
      by_cases hS : S.card ≤ d
      · have hinner_le :
            ∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2 ≤
              (4 : ℝ) ^ d * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2 := by
          rw [mul_sum]
          refine sum_le_sum fun T _ ↦ ?_
          by_cases hT : T.card ≤ d
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hT) (sq_nonneg _)
          · rw [hdeg T (not_le.mp hT), zero_pow two_ne_zero, mul_zero, mul_zero]
        have hsq_le :
            (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2) *
              (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2) ≤
              (16 : ℝ) ^ d * (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) *
                (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) := by
          have hnn : 0 ≤ ∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2 :=
            sum_nonneg fun _ _ ↦ by positivity
          calc _ ≤ ((4 : ℝ) ^ d * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) *
                ((4 : ℝ) ^ d * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) :=
                mul_le_mul hinner_le hinner_le hnn (by positivity)
            _ = (16 : ℝ) ^ d * (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) *
                (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) := by
                have h16 : (4 : ℝ) ^ d * (4 : ℝ) ^ d = (16 : ℝ) ^ d := by
                  rw [← mul_pow]; norm_num
                linear_combination (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) ^ 2 * h16
        have hIS := hI S hS
        rw [pBiasedInfluence] at hIS
        have hpos_w : 0 ≤ ((1 : ℝ) / 4) ^ S.card * (p * (1 - p))⁻¹ ^ S.card := by
          have : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
          positivity
        calc ((1 : ℝ) / 4) ^ S.card * (p * (1 - p))⁻¹ ^ S.card *
              (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2) *
              (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2)
            = (((1 : ℝ) / 4) ^ S.card * (p * (1 - p))⁻¹ ^ S.card) *
                ((∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2) *
                 (∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2)) := by
              ring
          _ ≤ (((1 : ℝ) / 4) ^ S.card * (p * (1 - p))⁻¹ ^ S.card) *
                ((16 : ℝ) ^ d * (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) *
                 (∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq_le hpos_w
          _ = (16 : ℝ) ^ d * ((p * (1 - p))⁻¹ ^ S.card *
                ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) *
                (((1 : ℝ) / 4) ^ S.card * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) := by
              ring
          _ ≤ (16 : ℝ) ^ d * (b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) *
                (((1 : ℝ) / 4) ^ S.card * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2) := by
              gcongr
          _ = _ := by ring
      · have hzero : ∑ T ∈ univ.filter (S ⊆ ·), (4 : ℝ) ^ T.card * pBiasedCoeff p f T ^ 2 = 0 := by
          refine sum_eq_zero fun T hT ↦ ?_
          have hlt : d < T.card := lt_of_lt_of_le (not_le.mp hS) (card_le_card (mem_filter.mp hT).2)
          rw [hdeg T hlt, zero_pow two_ne_zero, mul_zero]
        rw [hzero, mul_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine (sum_le_sum fun S _ ↦ hterm S).trans ?_
    rw [← mul_sum]
    have hdouble :
        ∑ S : Finset (Fin m),
          ((1 : ℝ) / 4) ^ S.card * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff p f T ^ 2 =
        ∑ T : Finset (Fin m), ((5 : ℝ) / 4) ^ T.card * pBiasedCoeff p f T ^ 2 := by
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [← sum_filter, ← sum_mul]
      congr 1
      have hpow : univ.filter (fun S : Finset (Fin m) ↦ S ⊆ T) = T.powerset := by
        ext S; simp
      rw [hpow]
      have hbin : ∑ S ∈ T.powerset, ((1 : ℝ) / 4) ^ S.card = ((1 : ℝ) / 4 + 1) ^ T.card := by
        have h := Finset.sum_powerset_apply_card (x := T) (f := fun k ↦ ((1 : ℝ) / 4) ^ k)
        rw [h, add_pow]
        refine sum_congr rfl fun k _ ↦ ?_
        simp [nsmul_eq_mul, mul_comm]
      rw [hbin]
      norm_num
    rw [hdouble]
    have h54 : ∑ T : Finset (Fin m), ((5 : ℝ) / 4) ^ T.card * pBiasedCoeff p f T ^ 2 ≤
        ((5 : ℝ) / 4) ^ d * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) := by
      rw [bernoulliAverage_sq_eq_sum_pBiasedCoeff_sq hp0 hp1, mul_sum]
      refine sum_le_sum fun T _ ↦ ?_
      by_cases hT : T.card ≤ d
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hT) (sq_nonneg _)
      · rw [hdeg T (not_le.mp hT), zero_pow two_ne_zero, mul_zero, mul_zero]
    calc (16 : ℝ) ^ d * b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) *
          ∑ T : Finset (Fin m), ((5 : ℝ) / 4) ^ T.card * pBiasedCoeff p f T ^ 2
        ≤ (16 : ℝ) ^ d * b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) *
          (((5 : ℝ) / 4) ^ d * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) :=
          mul_le_mul_of_nonneg_left h54 (by positivity)
      _ = (20 : ℝ) ^ d * b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) ^ 2 := by
          have h20 : (16 : ℝ) ^ d * ((5 : ℝ) / 4) ^ d = (20 : ℝ) ^ d := by
            rw [← mul_pow]; norm_num
          linear_combination b * Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) ^ 2 * h20
  refine le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hb _)) (Real.sqrt_nonneg _)) ?_
  rw [← Real.rpow_natCast (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) ^ _),
    ← Real.rpow_mul hE4_nn, show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    mul_pow, mul_pow,
    show ((4 : ℝ) ^ d) ^ 4 = (256 : ℝ) ^ d by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    ← Real.rpow_natCast (b ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hb,
    show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    show Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) ^ 4 =
      (Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) ^ 2) ^ 2 by ring,
    Real.sq_sqrt hE2_nn]
  refine hE4_le.trans ?_
  gcongr
  norm_num

private theorem div_pow_le_choose_real {m s : ℕ} (hs : 0 < s) (hsm : s ≤ m) :
    ((m : ℝ) / (s : ℝ)) ^ s ≤ (m.choose s : ℕ) := by
  have hfac : ((m.choose s : ℕ) : ℝ) * (s.factorial : ℝ) =
      ∏ i ∈ range s, ((m - i : ℕ) : ℝ) := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range] :
      m.choose s * s.factorial = ∏ i ∈ range s, (m - i))
  have hs_fac : (s.factorial : ℝ) = ∏ i ∈ range s, ((s - i : ℕ) : ℝ) := by
    have : s.factorial = ∏ i ∈ range s, (s - i) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    exact_mod_cast this
  have hsfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  rw [← mul_le_mul_iff_left₀ hsfac_pos, hfac, hs_fac]
  have hcard_range : (range s).card = s := card_range s
  calc ((m : ℝ) / (s : ℝ)) ^ s * ∏ i ∈ range s, ((s - i : ℕ) : ℝ)
      = (∏ _i ∈ range s, ((m : ℝ) / (s : ℝ))) * ∏ i ∈ range s, ((s - i : ℕ) : ℝ) := by
        rw [prod_const, hcard_range]
    _ = ∏ i ∈ range s, ((m : ℝ) / (s : ℝ) * ((s - i : ℕ) : ℝ)) := by rw [← prod_mul_distrib]
    _ ≤ ∏ i ∈ range s, ((m - i : ℕ) : ℝ) := by
        refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
        have his : i < s := mem_range.mp hi
        have him : i ≤ m := his.le.trans hsm
        rw [Nat.cast_sub his.le, Nat.cast_sub him]
        have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
        rw [div_mul_eq_mul_div, div_le_iff₀ hsR]
        have hsmR : (s : ℝ) ≤ m := Nat.cast_le.mpr hsm
        nlinarith [Nat.cast_nonneg (α := ℝ) i]

private theorem comp_not_mem_lowDegree {m d : ℕ} {h : (Fin m → Bool) → ℝ}
    (hh : h ∈ Cslib.BitString.lowDegree ℝ (Fin m) d) :
    (fun x ↦ h fun i ↦ !x i) ∈ Cslib.BitString.lowDegree ℝ (Fin m) d := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    have hprod : (fun x : Fin m → Bool ↦ Cslib.BitString.monomial ℝ S fun i ↦ !x i) =
        ∏ i ∈ S, (fun x : Fin m → Bool ↦ 1 - Cslib.BitString.bitVal ℝ (x i)) := by
      funext x
      simp only [Cslib.BitString.monomial, Finset.prod_apply]
      refine prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp [Cslib.BitString.bitVal]
    rw [hprod]
    have hfac : ∀ i ∈ S, (fun x : Fin m → Bool ↦ 1 - Cslib.BitString.bitVal ℝ (x i)) ∈
        Cslib.BitString.lowDegree ℝ (Fin m) 1 := fun i _ ↦
      Submodule.sub_mem _ (Cslib.BitString.one_mem_lowDegree 1)
        (Cslib.BitString.bitVal_mem_lowDegree i)
    exact Cslib.BitString.lowDegree_mono (by simpa using hS)
      (Cslib.BitString.prod_mem_lowDegree S hfac)
  | zero => exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c f _ ih => exact Submodule.smul_mem _ c ih

/-- Symmetric $p$-biased $(2, 4)$-hypercontractivity: every coordinate-symmetric degree-$\le d$
function on the $p$-biased hypercube ($0 < p < 1$) with $d \le m \min(p, 1 - p)$ satisfies
$\mathbb{E}[f^4]^{1/4} \le 8^d \sqrt{\mathbb{E}[f^2]}$. -/
theorem pBiased_symmetric_hypercontractivity {m d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hd : (d : ℝ) ≤ (m : ℝ) * min p (1 - p)) {f : (Fin m → Bool) → ℝ}
    (hsym : IsCoordSymmetric f) (hf : f ∈ Cslib.BitString.lowDegree ℝ (Fin m) d) :
    Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) ^ ((1 : ℝ) / 4) ≤
      (8 : ℝ) ^ d * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) := by
  suffices hhalf : ∀ (q : ℝ) (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2),
      (d : ℝ) ≤ (m : ℝ) * q →
      ∀ (g : (Fin m → Bool) → ℝ), IsCoordSymmetric g →
      g ∈ Cslib.BitString.lowDegree ℝ (Fin m) d →
      Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 4) ^ ((1 : ℝ) / 4) ≤
        (8 : ℝ) ^ d * Real.sqrt (Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2)) by
    rcases le_or_gt p (1 / 2) with hp_le | hp_gt
    · exact hhalf p hp0 hp_le (hd.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (Nat.cast_nonneg _))) f hsym hf
    · let g : (Fin m → Bool) → ℝ := fun x ↦ f fun i ↦ !x i
      have hgsym : IsCoordSymmetric g := fun π x ↦ by
        simpa [g] using hsym π (fun i ↦ !x i)
      have hglow : g ∈ Cslib.BitString.lowDegree ℝ (Fin m) d := comp_not_mem_lowDegree hf
      have hq0 : 0 < 1 - p := sub_pos.mpr hp1
      have hqhalf : 1 - p ≤ 1 / 2 := by linarith
      have hd' : (d : ℝ) ≤ (m : ℝ) * (1 - p) :=
        hd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
      have hres := hhalf (1 - p) hq0 hqhalf hd' g hgsym hglow
      have havg_flip (h : (Fin m → Bool) → ℝ) :
          Cslib.BitString.bernoulliAverage (1 - p) (fun x ↦ h fun i ↦ !x i) =
            Cslib.BitString.bernoulliAverage p h := by
        let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun x i ↦ !x i
            invFun := fun x i ↦ !x i
            left_inv := fun x ↦ funext fun i ↦ Bool.not_not _
            right_inv := fun x ↦ funext fun i ↦ Bool.not_not _ }
        rw [Cslib.BitString.bernoulliAverage, Cslib.BitString.bernoulliAverage,
          ← Equiv.sum_comp e]
        refine sum_congr rfl fun x _ ↦ ?_
        congr 1
        · simp only [Cslib.BitString.bernoulliWeight, e, Equiv.coe_fn_mk]
          refine prod_congr rfl fun i _ ↦ ?_
          rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [h]
        · simp [e]
      have hE4 : Cslib.BitString.bernoulliAverage (1 - p) (fun x ↦ g x ^ 4) =
          Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) := havg_flip (fun x ↦ f x ^ 4)
      have hE2 : Cslib.BitString.bernoulliAverage (1 - p) (fun x ↦ g x ^ 2) =
          Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) := havg_flip (fun x ↦ f x ^ 2)
      simpa only [hE4, hE2] using hres
  intro q hq0 hqhalf hdm g hgsym hglow
  have hq1 : q < 1 := by linarith
  have hdeg := (mem_lowDegree_iff_pBiasedCoeff_eq_zero hq0 hq1).mp hglow
  have hI : ∀ S : Finset (Fin m), S.card ≤ d →
      pBiasedInfluence q g S ≤
        (4 : ℝ) ^ d * Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2) := by
    intro S hS
    set s := S.card
    have hsm : s ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
    have hsame (S' : Finset (Fin m)) (hS' : S'.card = s) :
        ∑ T ∈ univ.filter (S' ⊆ ·), pBiasedCoeff q g T ^ 2 =
          ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff q g T ^ 2 := by
      have hex : ∃ π : Equiv.Perm (Fin m), S.map π.toEmbedding = S' := by
        have hc : (univ \ S).card = (univ \ S').card := by
          rw [card_sdiff, card_sdiff, inter_univ, inter_univ, hS']
        let e₁ : S ≃ S' := Fintype.equivOfCardEq (by simp [hS', s])
        let e₂ : (univ \ S : Finset (Fin m)) ≃ (univ \ S' : Finset (Fin m)) :=
          Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])
        let π : Equiv.Perm (Fin m) :=
          { toFun := fun i ↦ if h : i ∈ S then (e₁ ⟨i, h⟩).1
              else (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).1
            invFun := fun j ↦ if h : j ∈ S' then (e₁.symm ⟨j, h⟩).1
              else (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).1
            left_inv := fun i ↦ by
              by_cases h : i ∈ S
              · simp [h, (e₁ ⟨i, h⟩).2]
              · have hnot : (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).1 ∉ S' :=
                  (mem_sdiff.mp (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).2).2
                simp [h, hnot]
            right_inv := fun j ↦ by
              by_cases h : j ∈ S'
              · simp [h, (e₁.symm ⟨j, h⟩).2]
              · have hnot : (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).1 ∉ S :=
                  (mem_sdiff.mp (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).2).2
                simp [h, hnot] }
        refine ⟨π, Finset.ext fun j ↦ ?_⟩
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, rfl⟩; simp [π, hi, (e₁ ⟨i, hi⟩).2]
        · intro hj; refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
          simp [π, (e₁.symm ⟨j, hj⟩).2]
      obtain ⟨π, rfl⟩ := hex
      refine Finset.sum_nbij' (fun T ↦ T.map π.symm.toEmbedding) (fun T ↦ T.map π.toEmbedding)
        ?_ ?_ ?_ ?_ ?_
      · intro T hT
        simp only [mem_filter, mem_univ, true_and] at hT ⊢
        intro i hi
        have hmem : π i ∈ T := hT (mem_map.mpr ⟨i, hi, rfl⟩)
        exact mem_map.mpr ⟨π i, hmem, by simp⟩
      · intro T hT
        simp only [mem_filter, mem_univ, true_and] at hT ⊢
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        exact mem_map.mpr ⟨i, hT hi, rfl⟩
      · intro T _; ext j; simp
      · intro T _; ext i; simp
      · intro T _
        rw [pBiasedCoeff_eq_of_isCoordSymmetric hgsym (card_map _).symm]
    have havg : ((m.choose s : ℕ) : ℝ) * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff q g T ^ 2 =
        ∑ T : Finset (Fin m), ((T.card.choose s : ℕ) : ℝ) * pBiasedCoeff q g T ^ 2 := by
      have hcard : #(univ.powersetCard s : Finset (Finset (Fin m))) = m.choose s := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      calc ((m.choose s : ℕ) : ℝ) * ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff q g T ^ 2
          = ∑ S' ∈ (univ.powersetCard s : Finset (Finset (Fin m))),
              ∑ T ∈ univ.filter (S' ⊆ ·), pBiasedCoeff q g T ^ 2 := by
            rw [← hcard, ← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun S' hS' ↦ (hsame S' (mem_powersetCard.mp hS').2).symm
        _ = ∑ T : Finset (Fin m),
              ∑ S' ∈ (univ.powersetCard s : Finset (Finset (Fin m))),
                if S' ⊆ T then pBiasedCoeff q g T ^ 2 else 0 := by
            simp_rw [sum_filter]
            exact sum_comm
        _ = ∑ T : Finset (Fin m), ((T.card.choose s : ℕ) : ℝ) * pBiasedCoeff q g T ^ 2 := by
            refine sum_congr rfl fun T _ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            congr 2
            have heq : (univ.powersetCard s).filter (· ⊆ T) = T.powersetCard s := by
              ext S'; simp [mem_powersetCard, and_comm]
            rw [heq, card_powersetCard]
    have hchoose_le : ∑ T : Finset (Fin m),
        ((T.card.choose s : ℕ) : ℝ) * pBiasedCoeff q g T ^ 2 ≤
        (2 : ℝ) ^ d * Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2) := by
      rw [bernoulliAverage_sq_eq_sum_pBiasedCoeff_sq hq0 hq1, mul_sum]
      refine sum_le_sum fun T _ ↦ ?_
      by_cases hT : T.card ≤ d
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : T.card.choose s ≤ 2 ^ T.card := Nat.choose_le_two_pow T.card s
        have h2 : (2 : ℕ) ^ T.card ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hT
        exact_mod_cast h1.trans h2
      · rw [hdeg T (not_le.mp hT), zero_pow two_ne_zero, mul_zero, mul_zero]
    have hchoose_pos : (0 : ℝ) < (m.choose s : ℕ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hsm)
    have hchoose_lower : ((m : ℝ) / (s : ℝ)) ^ s ≤ (m.choose s : ℕ) := by
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · simp [hs0]
      · exact div_pow_le_choose_real hspos hsm
    have hfactor : (q * (1 - q))⁻¹ ^ s / (m.choose s : ℕ) ≤ (2 : ℝ) ^ d := by
      have hq1q : q / 2 ≤ q * (1 - q) := by nlinarith
      have hinv : (q * (1 - q))⁻¹ ≤ 2 / q := by
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hq0 (sub_pos.mpr hq1)) hq0]
        linarith
      have hinv_pow : (q * (1 - q))⁻¹ ^ s ≤ (2 / q) ^ s :=
        pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hq0 (sub_pos.mpr hq1)).le) hinv s
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · simp only [hs0, pow_zero, Nat.choose_zero_right, Nat.cast_one, div_one]
        exact one_le_pow₀ (by norm_num)
      · have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hspos
        have hmpos : (0 : ℝ) < m := by
          have : (0 : ℝ) < d := lt_of_lt_of_le hsR (by exact_mod_cast hS)
          nlinarith
        have hsmq : (s : ℝ) ≤ (m : ℝ) * q := (Nat.cast_le.mpr hS).trans hdm
        have hrat : (s : ℝ) / ((m : ℝ) * q) ≤ 1 := (div_le_one (mul_pos hmpos hq0)).mpr hsmq
        have hdiv_le : (2 / q) ^ s / ((m : ℝ) / (s : ℝ)) ^ s ≤ (2 : ℝ) ^ s := by
          rw [← div_pow]
          have heq : 2 / q / ((m : ℝ) / (s : ℝ)) = 2 * ((s : ℝ) / ((m : ℝ) * q)) := by
            field_simp [hq0.ne', hmpos.ne', hsR.ne']
          rw [heq, mul_pow]
          exact mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (by positivity) hrat)
        calc (q * (1 - q))⁻¹ ^ s / (m.choose s : ℕ)
            ≤ (2 / q) ^ s / ((m : ℝ) / (s : ℝ)) ^ s :=
              div_le_div₀ (by positivity) hinv_pow (by positivity) hchoose_lower
          _ ≤ (2 : ℝ) ^ s := hdiv_le
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hS
    rw [pBiasedInfluence]
    have hsum_eq : ∑ T ∈ univ.filter (S ⊆ ·), pBiasedCoeff q g T ^ 2 =
        (∑ T : Finset (Fin m), ((T.card.choose s : ℕ) : ℝ) * pBiasedCoeff q g T ^ 2) /
          (m.choose s : ℕ) := by
      rw [eq_div_iff hchoose_pos.ne', mul_comm]
      exact havg
    rw [hsum_eq, mul_div_assoc', ← div_mul_eq_mul_div]
    calc (q * (1 - q))⁻¹ ^ s / (m.choose s : ℕ) *
          ∑ T : Finset (Fin m), ((T.card.choose s : ℕ) : ℝ) * pBiasedCoeff q g T ^ 2
        ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2)) :=
          mul_le_mul hfactor hchoose_le (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (4 : ℝ) ^ d * Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have hkl := keevash_global_hypercontractivity hq0 hq1 (b := (4 : ℝ) ^ d) (by positivity) hglow hI
  have h4pow : ((4 : ℝ) ^ d) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ d := by
    refine le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      ← pow_mul, mul_comm d 4, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 4) d
  calc Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 4) ^ ((1 : ℝ) / 4)
      ≤ (4 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ ((1 : ℝ) / 4) *
          Real.sqrt (Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2)) := hkl
    _ ≤ (4 : ℝ) ^ d * (2 : ℝ) ^ d *
          Real.sqrt (Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4pow (by positivity))
          (Real.sqrt_nonneg _)
    _ = (8 : ℝ) ^ d * Real.sqrt (Cslib.BitString.bernoulliAverage q (fun x ↦ g x ^ 2)) := by
        rw [← mul_pow]; norm_num

/-- Sharpness witness for the symmetric condition $d \le m \min(p, 1 - p)$: when $p > 1/2$ is
close to $1$ ($m = 2$, $d = 1$, $p = 1 - 10^{-5}$), $d \le m p$ holds yet the symmetric degree-$1$
function $f(x_0, x_1) = \chi^p_{\{0\}}(x) + \chi^p_{\{1\}}(x)$ violates
$\mathbb{E}[f^4]^{1/4} \le 8^d \sqrt{\mathbb{E}[f^2]}$. -/
theorem pBiased_symmetric_counterexample_gt_half :
    ∃ (m d : ℕ) (p : ℝ) (_ : 0 < p) (_ : p < 1) (f : (Fin m → Bool) → ℝ),
      (d : ℝ) ≤ (m : ℝ) * p ∧
      IsCoordSymmetric f ∧
      f ∈ Cslib.BitString.lowDegree ℝ (Fin m) d ∧
      (8 : ℝ) ^ d * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) <
        Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) ^ ((1 : ℝ) / 4) := by
  let p : ℝ := 1 - (1 : ℝ) / 100000
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ pBiasedBitChar p (x 0) + pBiasedBitChar p (x 1)
  refine ⟨2, 1, p, hp0, hp1, f, by norm_num [p], ?_, ?_, ?_⟩
  · intro π x
    have hcases : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
      have hne : π 0 ≠ π 1 := fun heq ↦ absurd (π.injective heq) (by decide)
      have hfin (a : Fin 2) : a = 0 ∨ a = 1 := by omega
      rcases hfin (π 0) with h0 | h0 <;> rcases hfin (π 1) with h1 | h1
      · exact False.elim (hne (h0.trans h1.symm))
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact False.elim (hne (h0.trans h1.symm))
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [f, h0, h1]
    · simp only [f, h0, h1, add_comm]
  · have hdeg1 (i : Fin 2) : (fun x : Fin 2 → Bool ↦ pBiasedBitChar p (x i)) ∈
        Cslib.BitString.lowDegree ℝ (Fin 2) 1 := by
      have hlin : (fun x : Fin 2 → Bool ↦ pBiasedBitChar p (x i)) =
          (Real.sqrt (p * (1 - p)))⁻¹ •
            ((fun x ↦ Cslib.BitString.bitVal ℝ (x i)) - fun _ ↦ p) := by
        funext x
        simp only [pBiasedBitChar, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
        cases x i <;> simp [Cslib.BitString.bitVal]
      rw [hlin]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Cslib.BitString.bitVal_mem_lowDegree i) (Cslib.BitString.const_mem_lowDegree 1 p))
    exact Submodule.add_mem _ (hdeg1 0) (hdeg1 1)
  · have hE2 : Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2) = 2 := by
      rw [Cslib.BitString.bernoulliAverage_cons]
      have hcons (b : Bool) :
          Cslib.BitString.bernoulliAverage p (fun x : Fin 1 → Bool ↦ f (Fin.cons b x) ^ 2) =
            (1 - p) * (pBiasedBitChar p b + pBiasedBitChar p false) ^ 2 +
              p * (pBiasedBitChar p b + pBiasedBitChar p true) ^ 2 := by
        rw [Cslib.BitString.bernoulliAverage_cons]
        simp [f, Cslib.BitString.bernoulliAverage, Cslib.BitString.bernoulliWeight]
      rw [hcons false, hcons true]
      set c0 := pBiasedBitChar p false
      set c1 := pBiasedBitChar p true
      have hm1 : (1 - p) * c0 + p * c1 = 0 := pBiasedBitChar_mean hp0 hp1
      have hm2 : (1 - p) * c0 ^ 2 + p * c1 ^ 2 = 1 := pBiasedBitChar_sq_mean hp0 hp1
      have hexp :
          (1 - p) * ((1 - p) * (c0 + c0) ^ 2 + p * (c0 + c1) ^ 2) +
            p * ((1 - p) * (c1 + c0) ^ 2 + p * (c1 + c1) ^ 2) =
          2 * ((1 - p) * c0 ^ 2 + p * c1 ^ 2) + 2 * ((1 - p) * c0 + p * c1) ^ 2 := by ring
      rw [hexp, hm2, hm1]
      ring
    have hE4 : Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) =
        2 * (p * (1 - p))⁻¹ := by
      rw [Cslib.BitString.bernoulliAverage_cons]
      have hcons (b : Bool) :
          Cslib.BitString.bernoulliAverage p (fun x : Fin 1 → Bool ↦ f (Fin.cons b x) ^ 4) =
            (1 - p) * (pBiasedBitChar p b + pBiasedBitChar p false) ^ 4 +
              p * (pBiasedBitChar p b + pBiasedBitChar p true) ^ 4 := by
        rw [Cslib.BitString.bernoulliAverage_cons]
        simp [f, Cslib.BitString.bernoulliAverage, Cslib.BitString.bernoulliWeight]
      rw [hcons false, hcons true]
      set c0 := pBiasedBitChar p false
      set c1 := pBiasedBitChar p true
      have hm1 : (1 - p) * c0 + p * c1 = 0 := pBiasedBitChar_mean hp0 hp1
      have hm2 : (1 - p) * c0 ^ 2 + p * c1 ^ 2 = 1 := pBiasedBitChar_sq_mean hp0 hp1
      have hm4 : (1 - p) * c0 ^ 4 + p * c1 ^ 4 = (p * (1 - p))⁻¹ - 3 :=
        pBiasedBitChar_pow_four_mean hp0 hp1
      have hexp :
          (1 - p) * ((1 - p) * (c0 + c0) ^ 4 + p * (c0 + c1) ^ 4) +
            p * ((1 - p) * (c1 + c0) ^ 4 + p * (c1 + c1) ^ 4) =
          2 * ((1 - p) * c0 ^ 4 + p * c1 ^ 4) +
            8 * ((1 - p) * c0 + p * c1) * ((1 - p) * c0 ^ 3 + p * c1 ^ 3) +
            6 * ((1 - p) * c0 ^ 2 + p * c1 ^ 2) ^ 2 := by ring
      rw [hexp, hm4, hm1, hm2]
      ring
    have hE4_nn : 0 ≤ Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) :=
      bernoulliAverage_nonneg hp0.le hp1.le fun _ ↦ by positivity
    refine lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg hE4_nn _) ?_
    rw [mul_pow, ← Real.rpow_natCast (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 4) ^ _),
      ← Real.rpow_mul hE4_nn, show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      show Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) ^ 4 =
        (Real.sqrt (Cslib.BitString.bernoulliAverage p (fun x ↦ f x ^ 2)) ^ 2) ^ 2 by ring,
      hE2, hE4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [p]

end CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
