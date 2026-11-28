module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.Data.BitString.Parity

import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualAndSpectral
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Parity Composition Lower Bound for Approximate Degree

This module proves the multiplicative lower bound for the approximate degree of composed parity:
for every `n, m : ℕ` and Boolean function `g : BooleanFunction m`,
`n · approxDegree (1 / 3) g ≤ 9 · approxDegree (1 / 3) (blockCompose (parity n) g)`.

The proof constructs an explicit orthogonalized dual polynomial witness via Lagrange
interpolation on equidistant nodes and tensor composition of dual witnesses.

## Main definitions

* `CslibFrontier.QueryComplexity.flattenBlocks`: flattens `n` blocks of length `m` into
  `BitString (n * m)`.
* `CslibFrontier.QueryComplexity.blockCompose`: blockwise Boolean function composition `f ∘ g`.

## Main results

* `CslibFrontier.QueryComplexity.approxDegree_le_compose_parity`:
  `approxDegree ε g ≤ approxDegree ε (blockCompose (parity n) g)` for `1 ≤ n`.
* `CslibFrontier.QueryComplexity.mul_approxDegree_le_compose_parity`:
  `n * approxDegree (1 / 3) g ≤ 9 * approxDegree (1 / 3) (blockCompose (parity n) g)`.
-/

public section

open scoped NNReal Polynomial

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-- Flatten `n` bit strings of length `m` into a bit string of length `n * m`. -/
def flattenBlocks {n m : ℕ} (X : Fin n → BitString m) : BitString (n * m) :=
  fun p => X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

private theorem flattenBlocks_apply {n m : ℕ} (X : Fin n → BitString m) (p : Fin (n * m)) :
    flattenBlocks X p = X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

/-- Blockwise composition `f ∘ g` of `f : BooleanFunction n` and `g : BooleanFunction m`. -/
def blockCompose {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n * m) :=
  fun x => f (fun i => g (fun j => x (finProdFinEquiv (i, j))))

private theorem blockCompose_flattenBlocks {n m : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) (X : Fin n → BitString m) :
    blockCompose f g (flattenBlocks X) = f (fun i => g (X i)) := by
  simp [blockCompose, flattenBlocks]

/-- Fixing the last `n - 1` blocks of `XOR_n ∘ g` gives either `g` or `!g`, so
`adeg_ε(g) ≤ adeg_ε(XOR_n ∘ g)` for all `n ≥ 1`. -/
theorem approxDegree_le_compose_parity {n m : ℕ} (hn : 1 ≤ n) (ε : ℝ≥0)
    (g : BooleanFunction m) :
    approxDegree ε g ≤ approxDegree ε (blockCompose (parity n) g) := by
  let y₀ : BitString m := fun _ => false
  let φ : BitString m → BitString (n * m) := fun y =>
    flattenBlocks (fun i : Fin n => if i.1 = 0 then y else y₀)
  have hφ_low : ∀ p : Fin (n * m),
      (fun y : BitString m => bitVal ℝ (φ y p)) ∈ lowDegree ℝ (Fin m) 1 := by
    intro p
    let ij := finProdFinEquiv.symm p
    by_cases h0 : ij.1.1 = 0
    · have heq : (fun y : BitString m => bitVal ℝ (φ y p)) =
          fun y => bitVal ℝ (y ij.2) := by
        funext y
        simp only [φ, flattenBlocks_apply, ij, h0, ↓reduceIte]
      rw [heq]; exact bitVal_mem_lowDegree ij.2
    · have heq : (fun y : BitString m => bitVal ℝ (φ y p)) =
          fun _ => bitVal ℝ (y₀ ij.2) := by
        funext y
        simp only [φ, flattenBlocks_apply, ij, h0, ↓reduceIte]
      rw [heq]; exact const_mem_lowDegree 1 _
  let i₀ : Fin n := ⟨0, hn⟩
  let rest : Bool := parityOn (Finset.univ.erase i₀) (fun _ => g y₀)
  have hcomp : ∀ y : BitString m,
      blockCompose (parity n) g (φ y) = (g y ^^ rest) := by
    intro y
    rw [blockCompose_flattenBlocks, parity, parityOn_eq_xor_erase (mem_univ i₀)]
    simp only [i₀, ↓reduceIte]
    congr 1
    refine parityOn_congr fun j hj => ?_
    have hne : j ≠ i₀ := (mem_erase.mp hj).1
    have hne0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [hne0]
  obtain ⟨P, hP, hPapprox⟩ := exists_mem_lowDegree_approxDegree (ε := ε)
    (f := blockCompose (parity n) g)
  have hPφ : (fun y => P (φ y)) ∈
      lowDegree ℝ (Fin m) (approxDegree ε (blockCompose (parity n) g)) :=
    comp_mem_lowDegree hφ_low hP
  cases hrest : rest
  · refine approxDegree_le_of_mem_lowDegree hPφ fun y => ?_
    have h1 := hPapprox (φ y)
    rwa [hcomp y, hrest, Bool.xor_false] at h1
  · rw [← approxDegree_not ε g]
    refine approxDegree_le_of_mem_lowDegree hPφ fun y => ?_
    have h1 := hPapprox (φ y)
    rwa [hcomp y, hrest, Bool.xor_true] at h1

private theorem signVal_parity_eq_prod {n : ℕ} (z : BitString n) :
    signVal (parity n z) = ∏ i : Fin n, signVal (z i) := by
  rw [parity, ← chi_eq_signVal_parityOn, chi_eq_prod_signVal]

private theorem sum_prod_dual_mul_lowDegree_eq_zero {n m d D : ℕ}
    {ψ : BitString m → ℝ}
    (hphd : ∀ T : Finset (Fin m), T.card < d → ∑ y, ψ y * chi ℝ T y = 0)
    {p : BitString (n * m) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (n * m)) D)
    {S : Finset (Fin n)} (hSD : D < #S * d) (w_off : (Sᶜ : Finset (Fin n)) → BitString m) :
    ∑ w_S : S → BitString m,
      (∏ i : S, ψ (w_S i)) *
        p (flattenBlocks fun i : Fin n =>
          if hi : i ∈ S then w_S ⟨i, hi⟩ else w_off ⟨i, mem_compl.mpr hi⟩) = 0 := by
  have hp_sign : p ∈ signSpan ℝ (Fin (n * m)) D := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rwa [← lowDegree_eq_signSpan]
  refine Submodule.span_induction
    (p := fun q _ => ∑ w_S : S → BitString m, (∏ i : S, ψ (w_S i)) *
      q (flattenBlocks fun i : Fin n =>
        if hi : i ∈ S then w_S ⟨i, hi⟩ else w_off ⟨i, mem_compl.mpr hi⟩) = 0)
    ?_ ?_ ?_ ?_ hp_sign
  · rintro _ ⟨A, hA, rfl⟩
    let slice : Fin n → Finset (Fin m) := fun i =>
      Finset.univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ A
    have hpart : A.image finProdFinEquiv.symm =
        Finset.univ.biUnion fun i : Fin n => (slice i).image fun j => (i, j) := by
      ext ⟨i, j⟩
      simp only [mem_image, mem_biUnion, mem_univ, true_and, slice, mem_filter]
      constructor
      · rintro ⟨a, ha, h⟩
        have ha' : finProdFinEquiv (i, j) = a := by
          calc finProdFinEquiv (i, j)
              = finProdFinEquiv (finProdFinEquiv.symm a) := congrArg finProdFinEquiv h.symm
            _ = a := finProdFinEquiv.apply_symm_apply a
        exact ⟨i, j, ha'.symm ▸ ha, rfl⟩
      · rintro ⟨i', j', hmem, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨finProdFinEquiv (i', j'), hmem, by simp⟩
    have hdisj_part : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i : Fin n => (slice i).image fun j => (i, j)) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i, j⟩ h₁ h₂
      simp only [mem_image] at h₁ h₂
      obtain ⟨_, _, h1⟩ := h₁
      obtain ⟨_, _, h2⟩ := h₂
      exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
    have hcard_sum : ∑ i : Fin n, #(slice i) = #A := by
      have hbij : #A = #(A.image finProdFinEquiv.symm) :=
        (card_image_of_injective A finProdFinEquiv.symm.injective).symm
      rw [hbij, hpart, card_biUnion hdisj_part]
      refine sum_congr rfl fun i _ => ?_
      exact (card_image_of_injective _ fun j₁ j₂ h => (Prod.mk.inj h).2).symm
    have hexists_small : ∃ i ∈ S, #(slice i) < d := by
      by_contra hall
      push Not at hall
      have hge : #S * d ≤ ∑ i ∈ S, #(slice i) := by
        calc #S * d = ∑ _i ∈ S, d := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ S, #(slice i) := sum_le_sum hall
      have hle : ∑ i ∈ S, #(slice i) ≤ #A := by
        rw [← hcard_sum]
        exact sum_le_sum_of_subset (subset_univ S)
      have hAD : #A ≤ D := by simpa using hA
      omega
    obtain ⟨i₀, hi₀S, hi₀_small⟩ := hexists_small
    have hchi_factor : ∀ w : Fin n → BitString m,
        chi ℝ A (flattenBlocks w) = ∏ i : Fin n, chi ℝ (slice i) (w i) := by
      intro w
      simp only [chi_eq_prod_signVal]
      have hprod : ∏ a ∈ A, signVal (flattenBlocks w a) =
          ∏ p ∈ A.image finProdFinEquiv.symm, signVal (w p.1 p.2) := by
        rw [prod_image fun _ _ _ _ h => finProdFinEquiv.symm.injective h]
        refine prod_congr rfl fun a _ => by simp only [flattenBlocks_apply]
      rw [hprod, hpart, prod_biUnion hdisj_part]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_image fun j₁ _ j₂ _ h => (Prod.mk.inj h).2]
    let C_off : ℝ := ∏ i : (Sᶜ : Finset (Fin n)), chi ℝ (slice i.1) (w_off i)
    have hsplit : ∀ w_S : S → BitString m,
        (∏ i : S, ψ (w_S i)) *
          chi ℝ A (flattenBlocks fun i : Fin n =>
            if hi : i ∈ S then w_S ⟨i, hi⟩ else w_off ⟨i, mem_compl.mpr hi⟩) =
        C_off * ∏ i : S, (ψ (w_S i) * chi ℝ (slice i.1) (w_S i)) := by
      intro w_S
      rw [hchi_factor]
      have hprod_split : (∏ i : Fin n, chi ℝ (slice i)
            (if hi : i ∈ S then w_S ⟨i, hi⟩ else w_off ⟨i, mem_compl.mpr hi⟩)) =
          (∏ i : S, chi ℝ (slice i.1) (w_S i)) * C_off := by
        rw [← Finset.prod_mul_prod_compl S]
        congr 1
        · rw [← Finset.prod_coe_sort S]
          exact prod_congr rfl fun i _ => by simp [i.2]
        · rw [← Finset.prod_coe_sort Sᶜ]
          exact prod_congr rfl fun i _ => by
            have hni : i.1 ∉ S := mem_compl.mp i.2
            simp [hni]
      rw [hprod_split, prod_mul_distrib]
      ring
    simp_rw [hsplit, ← mul_sum]
    have hfactor : ∑ w_S : S → BitString m, ∏ i : S, (ψ (w_S i) * chi ℝ (slice i.1) (w_S i)) =
        ∏ i : S, ∑ y : BitString m, ψ y * chi ℝ (slice i.1) y :=
      (Fintype.prod_sum fun i : S => fun y : BitString m => ψ y * chi ℝ (slice i.1) y).symm
    rw [hfactor]
    have hzero : ∏ i : S, ∑ y : BitString m, ψ y * chi ℝ (slice i.1) y = 0 := by
      let i₀' : S := ⟨i₀, hi₀S⟩
      exact Finset.prod_eq_zero (i := i₀') (mem_univ i₀') (hphd (slice i₀) hi₀_small)
    rw [hzero, mul_zero]
  · simp
  · intro q₁ q₂ _ _ h₁ h₂
    simp only [Pi.add_apply, mul_add, sum_add_distrib, h₁, h₂, add_zero]
  · intro c q _ hq
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ w_S : S → BitString m, (∏ i : S, ψ (w_S i)) * (c * q _)
        = c * ∑ w_S : S → BitString m, (∏ i : S, ψ (w_S i)) * q _ := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hq, mul_zero]

private theorem binomial_inversion (b : ℕ → ℝ) (j : ℕ) :
    ∑ m ∈ range (j + 1), (j.choose m : ℝ) * (-1 : ℝ) ^ m *
      (∑ i ∈ range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * b i) = b j := by
  have hexp : ∑ m ∈ range (j + 1), (j.choose m : ℝ) * (-1 : ℝ) ^ m *
      (∑ i ∈ range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * b i) =
      ∑ i ∈ range (j + 1), b i * (-1 : ℝ) ^ i *
        (∑ m ∈ Icc i j, (j.choose m : ℝ) * (m.choose i : ℝ) * (-1 : ℝ) ^ m) := by
    have h1 : ∀ m ∈ range (j + 1),
        (j.choose m : ℝ) * (-1 : ℝ) ^ m *
          (∑ i ∈ range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * b i) =
        ∑ i ∈ range (j + 1), if i ≤ m then
          b i * (-1 : ℝ) ^ i * ((j.choose m : ℝ) * (m.choose i : ℝ) * (-1 : ℝ) ^ m) else 0 := by
      intro m hm
      rw [mul_sum]
      have hsub : range (m + 1) ⊆ range (j + 1) := by
        intro i hi; simp only [mem_range] at hm hi ⊢; omega
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        simp only [him, ↓reduceIte]; ring
      · intro i _ hni
        have hgt : ¬ i ≤ m := fun h => hni (mem_range.mpr (Nat.lt_succ_of_le h))
        simp only [hgt, ↓reduceIte]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    have hfilt : (range (j + 1)).filter (fun m => i ≤ m) = Icc i j := by
      ext m; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [← sum_filter, hfilt]
  rw [hexp, sum_eq_single j]
  · simp only [Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
    rw [mul_assoc, ← mul_pow]
    norm_num
  · intro i hi hij
    have hij' : i < j := by have := mem_range.mp hi; omega
    have hinner : ∑ m ∈ Icc i j, (j.choose m : ℝ) * (m.choose i : ℝ) * (-1 : ℝ) ^ m = 0 := by
      have hreidx : ∑ m ∈ Icc i j, (j.choose m : ℝ) * (m.choose i : ℝ) * (-1 : ℝ) ^ m =
          (j.choose i : ℝ) * (-1 : ℝ) ^ i *
            ∑ t ∈ range (j - i + 1), ((j - i).choose t : ℝ) * (-1 : ℝ) ^ t := by
        rw [mul_sum]
        refine Finset.sum_bij (fun m _ => m - i) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_Icc] at hm₁ hm₂; omega
        · intro t ht; refine ⟨i + t, ?_, by omega⟩
          simp only [mem_range, mem_Icc] at ht ⊢; omega
        · intro m hm
          have hmb := mem_Icc.mp hm
          have hch : j.choose m * m.choose i = j.choose i * (j - i).choose (m - i) := by
            have := Nat.choose_mul (n := j) (k := m) (s := i) hmb.1
            simpa [Nat.mul_comm] using this
          have hchR : (j.choose m : ℝ) * (m.choose i : ℝ) =
              (j.choose i : ℝ) * ((j - i).choose (m - i) : ℝ) := by exact_mod_cast hch
          have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (m - i) := by
            rw [← pow_add, Nat.add_sub_of_le hmb.1]
          rw [hchR, hpow]; ring
      rw [hreidx]
      have hzero : ∑ t ∈ range (j - i + 1), ((j - i).choose t : ℝ) * (-1 : ℝ) ^ t = 0 := by
        have hbin := add_pow (-1 : ℝ) (1 : ℝ) (j - i)
        rw [neg_add_cancel, zero_pow (by omega : j - i ≠ 0)] at hbin
        rw [hbin]
        refine sum_congr rfl fun t _ => by ring
      rw [hzero, mul_zero]
    rw [hinner, mul_zero]
  · intro h; exact (h (mem_range.mpr (Nat.lt_succ_self j))).elim

private theorem abs_lagrange_basis_zero_Icc {m n j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n) :
    |∏ i ∈ (Icc m n).erase j, (0 - (i : ℝ)) / ((j : ℝ) - (i : ℝ))| =
      (n.choose j : ℝ) * ((j - 1).choose (m - 1) : ℝ) := by
  have hprod_split :
      |∏ i ∈ (Icc m n).erase j, (0 - (i : ℝ)) / ((j : ℝ) - (i : ℝ))| =
        (∏ i ∈ (Icc m n).erase j, (i : ℝ)) /
          ((∏ i ∈ Ico m j, ((j - i : ℕ) : ℝ)) * (∏ i ∈ Ioc j n, ((i - j : ℕ) : ℝ))) := by
    rw [Finset.abs_prod]
    have hdisj : Disjoint (Ico m j) (Ioc j n) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_Ico, mem_Ioc] at h1 h2; omega
    have hunion : (Icc m n).erase j = Ico m j ∪ Ioc j n := by
      ext i; simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
    rw [prod_congr rfl (fun i _ => by
      rw [zero_sub, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg i)])]
    rw [prod_div_distrib]
    congr 1
    rw [hunion, prod_union hdisj]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have hi' := mem_Ico.mp hi
      rw [← Nat.cast_sub hi'.2.le, abs_of_nonneg (Nat.cast_nonneg _)]
    · refine prod_congr rfl fun i hi => ?_
      have hi' := mem_Ioc.mp hi
      rw [abs_sub_comm, ← Nat.cast_sub hi'.1.le, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hprod_split]
  have hnum : (∏ i ∈ (Icc m n).erase j, (i : ℝ)) * ((m - 1).factorial : ℝ) * (j : ℝ) =
      (n.factorial : ℝ) := by
    have hj_mem : j ∈ Icc m n := mem_Icc.mpr ⟨hmj, hjn⟩
    have hfull : (∏ i ∈ (Icc m n).erase j, (i : ℝ)) * (j : ℝ) = ∏ i ∈ Icc m n, (i : ℝ) := by
      rw [mul_comm, Finset.mul_prod_erase _ _ hj_mem]
    have hfact : ∀ a b : ℕ, 1 ≤ a → a ≤ b + 1 →
        (∏ i ∈ Icc a b, (i : ℝ)) * ((a - 1).factorial : ℝ) = (b.factorial : ℝ) := by
      intro a b ha hab
      induction b with
      | zero =>
        have ha1 : a = 1 := by omega
        subst ha1; simp
      | succ b ih =>
        by_cases hle : a ≤ b + 1
        · have hIcc : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          have hnot : b + 1 ∉ Icc a b := by simp [mem_Icc]
          rw [hIcc, prod_insert hnot, mul_assoc, ih hle, Nat.factorial_succ]
          push_cast; ring
        · have ha' : a = b + 2 := by omega
          subst ha'; simp
    calc (∏ i ∈ (Icc m n).erase j, (i : ℝ)) * ((m - 1).factorial : ℝ) * (j : ℝ)
        = ((∏ i ∈ (Icc m n).erase j, (i : ℝ)) * (j : ℝ)) * ((m - 1).factorial : ℝ) := by ring
      _ = (∏ i ∈ Icc m n, (i : ℝ)) * ((m - 1).factorial : ℝ) := by rw [hfull]
      _ = (n.factorial : ℝ) := hfact m n hm (by omega)
  have hprod_fact : ∀ k : ℕ, ∏ t ∈ Icc 1 k, t = k.factorial := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext i; simp [mem_Icc]; omega,
        prod_insert (by simp [mem_Icc]), ih, Nat.factorial_succ]
  have hden1 : (∏ i ∈ Ico m j, ((j - i : ℕ) : ℝ)) = ((j - m).factorial : ℝ) := by
    have hbij : ∏ i ∈ Ico m j, (j - i) = ∏ t ∈ Icc 1 (j - m), t := by
      refine Finset.prod_bij (fun i _ => j - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico, mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Ico] at hi₁ hi₂; omega
      · intro t ht; refine ⟨j - t, ?_, by simp only [mem_Icc] at ht; omega⟩
        simp only [mem_Icc, mem_Ico] at ht ⊢; omega
      · intro _ _; rfl
    have hnat : ∏ i ∈ Ico m j, (j - i) = (j - m).factorial := hbij.trans (hprod_fact (j - m))
    exact_mod_cast hnat
  have hden2 : (∏ i ∈ Ioc j n, ((i - j : ℕ) : ℝ)) = ((n - j).factorial : ℝ) := by
    have hbij : ∏ i ∈ Ioc j n, (i - j) = ∏ t ∈ Icc 1 (n - j), t := by
      refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Ioc] at hi₁ hi₂; omega
      · intro t ht; refine ⟨j + t, ?_, by omega⟩
        simp only [mem_Icc, mem_Ioc] at ht ⊢; omega
      · intro _ _; rfl
    have hnat : ∏ i ∈ Ioc j n, (i - j) = (n - j).factorial := hbij.trans (hprod_fact (n - j))
    exact_mod_cast hnat
  rw [hden1, hden2]
  have hjpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1 : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((j - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacj1 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc1 : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hc2 : ((j - 1).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * ((j - m).factorial : ℝ) =
      ((j - 1).factorial : ℝ) := by
    have hsub : (j - 1) - (m - 1) = j - m := by omega
    rw [← hsub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m - 1 ≤ j - 1)
  have hjfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.factorial_succ]; simp
  rw [div_eq_iff (mul_ne_zero hfac2 hfac3)]
  apply mul_right_cancel₀ (mul_ne_zero hfac1 hjpos)
  apply mul_right_cancel₀ hfacj1
  calc (∏ i ∈ (Icc m n).erase j, (i : ℝ)) * (((m - 1).factorial : ℝ) * (j : ℝ)) *
          ((j - 1).factorial : ℝ)
      = ((∏ i ∈ (Icc m n).erase j, (i : ℝ)) * ((m - 1).factorial : ℝ) * (j : ℝ)) *
          ((j - 1).factorial : ℝ) := by ring
    _ = (n.factorial : ℝ) * ((j - 1).factorial : ℝ) := by rw [hnum]
    _ = ((n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) *
          (((j - 1).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * ((j - m).factorial : ℝ)) := by
        rw [hc1, hc2]
    _ = (n.choose j : ℝ) * ((j - 1).choose (m - 1) : ℝ) *
          (((j - m).factorial : ℝ) * ((n - j).factorial : ℝ)) *
          (((m - 1).factorial : ℝ) * (j : ℝ)) * ((j - 1).factorial : ℝ) := by
        rw [hjfac]; ring

private theorem xor_composition_contradiction {n m d D k : ℕ} {g : BooleanFunction m}
    (hn : 0 < n) (hk2 : 2 ≤ k) (h5k : 5 * k ≤ n) (hD_lt : D < k * d)
    {ψ μ₀ μ₁ : BitString m → ℝ} {q : BitString (n * m) → ℝ} {α β : ℝ}
    (hψ_phd' : ∀ T : Finset (Fin m), T.card < d → ∑ y, ψ y * chi ℝ T y = 0)
    (hq_low : q ∈ lowDegree ℝ (Fin (n * m)) D)
    (hq_prod_bounds : ∀ w : Fin n → BitString m,
      1 / 3 ≤ q (flattenBlocks w) * (∏ i : Fin n, signVal (g (w i))) ∧
      q (flattenBlocks w) * (∏ i : Fin n, signVal (g (w i))) ≤ 5 / 3)
    (hαβ_sum : α + β = 1) (hα_gt : 5 / 6 < α) (hβ_pos : 0 < β) (hα_pos : 0 < α)
    (hμ₀_nn : ∀ y, 0 ≤ μ₀ y) (hμ₁_nn : ∀ y, 0 ≤ μ₁ y)
    (hμ₀_sum : ∑ y, μ₀ y = 1) (hμ₁_sum : ∑ y, μ₁ y = 1)
    (hψ_decomp : ∀ y, ψ y = (α * μ₀ y - β * μ₁ y) * signVal (g y)) : False := by
  let P : Finset (Fin n) → ℝ := fun S =>
    ∑ w : Fin n → BitString m,
      (∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) *
        (q (flattenBlocks w) * ∏ i : Fin n, signVal (g (w i)))
  have hP_bounds : ∀ S : Finset (Fin n), 1 / 3 ≤ P S ∧ P S ≤ 5 / 3 := by
    intro S
    have hprob : ∑ w : Fin n → BitString m,
        (∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) = 1 := by
      rw [← Fintype.prod_sum fun (i : Fin n) (y : BitString m) =>
        if i ∈ S then μ₁ y else μ₀ y]
      exact Finset.prod_eq_one fun i _ => by split_ifs <;> [exact hμ₁_sum; exact hμ₀_sum]
    have hnn : ∀ w : Fin n → BitString m,
        0 ≤ ∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i) := fun w =>
      prod_nonneg fun i _ => by split_ifs <;> [exact hμ₁_nn _; exact hμ₀_nn _]
    constructor
    · calc (1 / 3 : ℝ)
          = (∑ w : Fin n → BitString m,
              ∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) * (1 / 3) := by
            rw [hprob, one_mul]
        _ = ∑ w : Fin n → BitString m,
              (∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) * (1 / 3) := by
            rw [sum_mul]
        _ ≤ P S := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hq_prod_bounds w).1 (hnn w)
    · calc P S ≤ ∑ w : Fin n → BitString m,
              (∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) * (5 / 3) :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hq_prod_bounds w).2 (hnn w)
        _ = (∑ w : Fin n → BitString m,
              ∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) * (5 / 3) := by
            rw [sum_mul]
        _ = 5 / 3 := by rw [hprob, one_mul]
  have hT_zero : ∀ T : Finset (Fin n), k ≤ #T →
      ∑ S ∈ T.powerset, α ^ (#T - #S) * (-β) ^ #S * P S = 0 := by
    intro T hTk
    have hTD : D < #T * d := lt_of_lt_of_le hD_lt (Nat.mul_le_mul_right d hTk)
    have h0 : ∑ w : Fin n → BitString m,
        (∏ i : Fin n, if i ∈ T then ψ (w i) else μ₀ (w i) * signVal (g (w i))) *
          q (flattenBlocks w) = 0 := by
      let e : (Fin n → BitString m) ≃ ((Tᶜ : Finset (Fin n)) → BitString m) × (T → BitString m) :=
        { toFun := fun w => (fun j => w j.1, fun i => w i.1)
          invFun := fun p i => if hi : i ∈ T then p.2 ⟨i, hi⟩ else p.1 ⟨i, mem_compl.mpr hi⟩
          left_inv := fun w => funext fun i => by by_cases hi : i ∈ T <;> simp [hi]
          right_inv := fun ⟨w_off, w_T⟩ => Prod.ext
            (funext fun j => by have hj : j.1 ∉ T := mem_compl.mp j.2; simp [hj])
            (funext fun i => by simp [i.2]) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine sum_eq_zero fun w_off _ => ?_
      have hfactor : ∀ w_T : T → BitString m,
          (∏ i : Fin n, if i ∈ T then ψ (e.symm (w_off, w_T) i)
            else μ₀ (e.symm (w_off, w_T) i) * signVal (g (e.symm (w_off, w_T) i))) *
            q (flattenBlocks (e.symm (w_off, w_T))) =
          (∏ j : (Tᶜ : Finset (Fin n)), μ₀ (w_off j) * signVal (g (w_off j))) *
            ((∏ i : T, ψ (w_T i)) *
              q (flattenBlocks fun i : Fin n =>
                if hi : i ∈ T then w_T ⟨i, hi⟩ else w_off ⟨i, mem_compl.mpr hi⟩)) := by
        intro w_T
        rw [← Finset.prod_mul_prod_compl T]
        have h1 : (∏ i ∈ T, if i ∈ T then ψ (e.symm (w_off, w_T) i)
            else μ₀ (e.symm (w_off, w_T) i) * signVal (g (e.symm (w_off, w_T) i))) =
            ∏ i : T, ψ (w_T i) := by
          rw [← Finset.prod_coe_sort T]
          exact prod_congr rfl fun i _ => by simp [e, i.2]
        have h2 : (∏ i ∈ Tᶜ, if i ∈ T then ψ (e.symm (w_off, w_T) i)
            else μ₀ (e.symm (w_off, w_T) i) * signVal (g (e.symm (w_off, w_T) i))) =
            ∏ j : (Tᶜ : Finset (Fin n)), μ₀ (w_off j) * signVal (g (w_off j)) := by
          rw [← Finset.prod_coe_sort Tᶜ]
          exact prod_congr rfl fun j _ => by
            have hj : j.1 ∉ T := mem_compl.mp j.2
            simp [e, hj]
        have hsymm : e.symm (w_off, w_T) = fun i : Fin n =>
            if hi : i ∈ T then w_T ⟨i, hi⟩ else w_off ⟨i, mem_compl.mpr hi⟩ := rfl
        rw [h1, h2, hsymm]; ring
      simp_rw [hfactor, ← mul_sum]
      rw [sum_prod_dual_mul_lowDegree_eq_zero hψ_phd' hq_low hTD w_off, mul_zero]
    have hexpand : ∀ w : Fin n → BitString m,
        (∏ i : Fin n, if i ∈ T then ψ (w i) else μ₀ (w i) * signVal (g (w i))) *
            q (flattenBlocks w) =
        ∑ S ∈ T.powerset, α ^ (#T - #S) * (-β) ^ #S *
          ((∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i)) *
            (q (flattenBlocks w) * ∏ i : Fin n, signVal (g (w i)))) := by
      intro w
      have hfactor_sign :
          (∏ i : Fin n, if i ∈ T then ψ (w i) else μ₀ (w i) * signVal (g (w i))) =
          (∏ i ∈ T, ((-β) * μ₁ (w i) + α * μ₀ (w i))) *
            (∏ i ∈ Tᶜ, μ₀ (w i)) * (∏ i : Fin n, signVal (g (w i))) := by
        rw [← Finset.prod_mul_prod_compl T
          (f := fun i => if i ∈ T then ψ (w i) else μ₀ (w i) * signVal (g (w i)))]
        rw [← Finset.prod_mul_prod_compl T (f := fun i => signVal (g (w i)))]
        have hT' : (∏ i ∈ T, if i ∈ T then ψ (w i) else μ₀ (w i) * signVal (g (w i))) =
            (∏ i ∈ T, ((-β) * μ₁ (w i) + α * μ₀ (w i))) * ∏ i ∈ T, signVal (g (w i)) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i hi => by
            simp only [hi, ↓reduceIte, hψ_decomp (w i)]; ring
        have hTc' : (∏ i ∈ Tᶜ, if i ∈ T then ψ (w i) else μ₀ (w i) * signVal (g (w i))) =
            (∏ i ∈ Tᶜ, μ₀ (w i)) * ∏ i ∈ Tᶜ, signVal (g (w i)) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i hi => by
            have hni : i ∉ T := mem_compl.mp hi
            simp only [hni, ↓reduceIte]
        rw [hT', hTc']; ring
      rw [hfactor_sign, Finset.prod_add, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      have hST : S ⊆ T := mem_powerset.mp hS
      have hprodS : (∏ i ∈ S, (-β) * μ₁ (w i)) = (-β) ^ #S * ∏ i ∈ S, μ₁ (w i) := by
        rw [prod_mul_distrib, prod_const]
      have hprodTS : (∏ i ∈ T \ S, α * μ₀ (w i)) = α ^ (#T - #S) * ∏ i ∈ T \ S, μ₀ (w i) := by
        rw [prod_mul_distrib, prod_const, card_sdiff_of_subset hST]
      have hmu_eq : (∏ i ∈ S, μ₁ (w i)) * (∏ i ∈ T \ S, μ₀ (w i)) * (∏ i ∈ Tᶜ, μ₀ (w i)) =
          ∏ i : Fin n, if i ∈ S then μ₁ (w i) else μ₀ (w i) := by
        rw [← Finset.prod_mul_prod_compl S (f := fun i => if i ∈ S then μ₁ (w i) else μ₀ (w i))]
        have h1 : (∏ i ∈ S, if i ∈ S then μ₁ (w i) else μ₀ (w i)) = ∏ i ∈ S, μ₁ (w i) :=
          prod_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
        have h2 : (∏ i ∈ Sᶜ, if i ∈ S then μ₁ (w i) else μ₀ (w i)) = ∏ i ∈ Sᶜ, μ₀ (w i) :=
          prod_congr rfl fun i hi => by
            have hni : i ∉ S := mem_compl.mp hi
            simp only [hni, ↓reduceIte]
        have hunion : (T \ S) ∪ Tᶜ = Sᶜ := by
          ext i; simp only [mem_union, mem_sdiff, mem_compl]; tauto
        have hdisj : Disjoint (T \ S) Tᶜ := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (mem_compl.mp h2) (mem_sdiff.mp h1).1
        rw [h1, h2, ← hunion, prod_union hdisj, mul_assoc]
      rw [hprodS, hprodTS]
      calc ((-β) ^ #S * ∏ i ∈ S, μ₁ (w i)) * (α ^ (#T - #S) * ∏ i ∈ T \ S, μ₀ (w i)) *
            (∏ i ∈ Tᶜ, μ₀ (w i)) * (∏ i : Fin n, signVal (g (w i))) * q (flattenBlocks w)
          = α ^ (#T - #S) * (-β) ^ #S *
              (((∏ i ∈ S, μ₁ (w i)) * (∏ i ∈ T \ S, μ₀ (w i)) * (∏ i ∈ Tᶜ, μ₀ (w i))) *
                (q (flattenBlocks w) * ∏ i : Fin n, signVal (g (w i)))) := by ring
        _ = _ := by rw [hmu_eq]
    rw [sum_congr rfl fun w _ => hexpand w, sum_comm] at h0
    simpa only [← mul_sum, P] using h0
  let r : ℝ := β / α
  have hr_pos : 0 < r := div_pos hβ_pos hα_pos
  have hr_lt : r < 1 / 5 := by
    rw [div_lt_iff₀ hα_pos]; linarith
  let L : ℕ → ℝ := fun j =>
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P S) / (n.choose j : ℝ)
  have hL_bounds : ∀ j ≤ n, 1 / 3 ≤ L j ∧ L j ≤ 5 / 3 := by
    intro j hj
    have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    have hcard : #((Finset.univ : Finset (Fin n)).powersetCard j) = n.choose j := by
      simp [card_powersetCard]
    constructor
    · rw [le_div_iff₀ hch_pos]
      calc (1 / 3 : ℝ) * (n.choose j : ℝ)
          = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (1 / 3 : ℝ) := by
            rw [sum_const, hcard, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P S :=
            sum_le_sum fun S _ => (hP_bounds S).1
    · rw [div_le_iff₀ hch_pos]
      calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P S
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (5 / 3 : ℝ) :=
            sum_le_sum fun S _ => (hP_bounds S).2
        _ = (5 / 3 : ℝ) * (n.choose j : ℝ) := by
            rw [sum_const, hcard, nsmul_eq_mul, mul_comm]
  let b : ℕ → ℝ := fun j => r ^ j * L j
  have ha_zero : ∀ t : ℕ, k ≤ t → t ≤ n →
      ∑ j ∈ range (t + 1), (t.choose j : ℝ) * (-1 : ℝ) ^ j * b j = 0 := by
    intro t hkt htn
    have hsumT : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ∑ S ∈ T.powerset, (-r) ^ #S * P S = 0 := by
      refine sum_eq_zero fun T hT => ?_
      have hTc : #T = t := (mem_powersetCard.mp hT).2
      have hz := hT_zero T (hTc ▸ hkt)
      have hαt : α ^ t ≠ 0 := pow_ne_zero t hα_pos.ne'
      apply mul_left_cancel₀ hαt
      rw [mul_zero, mul_sum, ← hz]
      refine sum_congr rfl fun S hS => ?_
      have hST : S ⊆ T := mem_powerset.mp hS
      have hSc : #S ≤ t := hTc ▸ card_le_card hST
      rw [hTc]
      have hpow : α ^ t * (-r) ^ #S = α ^ (t - #S) * (-β) ^ #S := by
        have hsplit : α ^ t = α ^ (t - #S) * α ^ #S := by
          rw [← pow_add, Nat.sub_add_cancel hSc]
        rw [hsplit, mul_assoc, ← mul_pow]
        congr 2
        dsimp [r]; field_simp [hα_pos.ne']
      linarith [show α ^ t * ((-r) ^ #S * P S) = (α ^ t * (-r) ^ #S) * P S by ring,
        congrArg (· * P S) hpow]
    have hdc : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ∑ S ∈ T.powerset, (-r) ^ #S * P S =
        (n.choose t : ℝ) * ∑ j ∈ range (t + 1), (t.choose j : ℝ) * (-1 : ℝ) ^ j * b j := by
      have hstep1 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          ∑ S ∈ T.powerset, (-r) ^ #S * P S =
          ∑ S : Finset (Fin n),
            (#((Finset.univ : Finset (Fin n)).powersetCard t |>.filter (fun T => S ⊆ T)) : ℝ) *
              ((-r) ^ #S * P S) := by
        have hrewrite : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
            ∑ S ∈ T.powerset, (-r) ^ #S * P S =
            ∑ S : Finset (Fin n), if S ⊆ T then (-r) ^ #S * P S else 0 := by
          intro T _
          rw [← sum_subset (subset_univ T.powerset)]
          · refine sum_congr rfl fun S hS => by simp [mem_powerset.mp hS]
          · intro S _ hS; simp [mem_powerset] at hS; simp [hS]
        rw [sum_congr rfl hrewrite, sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hstep1]
      have hcount : ∀ S : Finset (Fin n),
          #((Finset.univ : Finset (Fin n)).powersetCard t |>.filter (fun T => S ⊆ T)) =
            if #S ≤ t then (n - #S).choose (t - #S) else 0 := by
        intro S
        by_cases hSt : #S ≤ t
        · simp only [hSt, ↓reduceIte]
          have hbij : #((Finset.univ : Finset (Fin n)).powersetCard t |>.filter (fun T => S ⊆ T)) =
              #(Sᶜ.powersetCard (t - #S)) := by
            refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
            · intro T hT
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT
              simp only [mem_powersetCard, subset_compl_iff_disjoint_right, sdiff_disjoint,
                true_and]
              rw [card_sdiff_of_subset hT.2, hT.1]
            · intro T₁ hT₁ T₂ hT₂ h
              simp only [mem_filter] at hT₁ hT₂
              rw [← sdiff_union_of_subset hT₁.2, h, sdiff_union_of_subset hT₂.2]
            · intro U hU
              simp only [mem_powersetCard] at hU
              have hdisj : Disjoint U S := subset_compl_iff_disjoint_right.mp hU.1
              refine ⟨U ∪ S, ?_, union_sdiff_cancel_right hdisj⟩
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
              refine ⟨?_, subset_union_right⟩
              rw [card_union_of_disjoint hdisj, hU.2, Nat.sub_add_cancel hSt]
          rw [hbij, card_powersetCard, card_compl, Fintype.card_fin]
        · simp only [hSt, ↓reduceIte]
          rw [card_eq_zero, filter_eq_empty_iff]
          intro T hT hST
          have hTc : #T = t := (mem_powersetCard.mp hT).2
          have := card_le_card hST
          omega
      simp_rw [hcount]
      have hgroup : ∑ S : Finset (Fin n),
          ((if #S ≤ t then (n - #S).choose (t - #S) else 0 : ℕ) : ℝ) * ((-r) ^ #S * P S) =
          ∑ j ∈ range (t + 1),
            ((n - j).choose (t - j) : ℝ) * (-r) ^ j *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P S := by
        have hpart : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ t) =
            (range (t + 1)).biUnion fun j => (Finset.univ : Finset (Fin n)).powersetCard j := by
          ext S
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
            subset_univ]
          constructor
          · intro h; exact ⟨#S, Nat.lt_succ_of_le h, rfl⟩
          · rintro ⟨j, hj, rfl⟩; omega
        have hdisj : (range (t + 1) : Set ℕ).PairwiseDisjoint
            (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) := by
          intro j₁ _ j₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro S h1 h2
          exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
        have hfilt : ∑ S : Finset (Fin n),
            ((if #S ≤ t then (n - #S).choose (t - #S) else 0 : ℕ) : ℝ) * ((-r) ^ #S * P S) =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ t),
              ((n - #S).choose (t - #S) : ℝ) * ((-r) ^ #S * P S) := by
          rw [← sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => #S ≤ t)]
          have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ #S ≤ t),
              ((if #S ≤ t then (n - #S).choose (t - #S) else 0 : ℕ) : ℝ) *
                ((-r) ^ #S * P S) = 0 := by
            refine sum_eq_zero fun S hS => ?_
            have hnot : ¬ #S ≤ t := (mem_filter.mp hS).2
            simp [hnot]
          rw [h0, add_zero]
          refine sum_congr rfl fun S hS => ?_
          have hle : #S ≤ t := (mem_filter.mp hS).2
          simp only [hle, ↓reduceIte]
        rw [hfilt, hpart, sum_biUnion hdisj]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have hSj : #S = j := (mem_powersetCard.mp hS).2
        rw [hSj]; ring
      rw [hgroup, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjn : j ≤ n := hjt.trans htn
      have hch : n.choose t * t.choose j = n.choose j * (n - j).choose (t - j) := by
        have := Nat.choose_mul (n := n) (k := t) (s := j) hjt
        simpa [Nat.mul_comm] using this
      have hchR : (n.choose j : ℝ) * ((n - j).choose (t - j) : ℝ) =
          (n.choose t : ℝ) * (t.choose j : ℝ) := by exact_mod_cast hch.symm
      have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
      have hsumP : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P S =
          (n.choose j : ℝ) * L j := by
        dsimp [L]; rw [mul_div_cancel₀ _ hch_pos.ne']
      rw [hsumP]
      have hpow : (-r) ^ j = (-1 : ℝ) ^ j * r ^ j := by rw [← mul_pow]; congr 1; ring
      rw [hpow]
      calc ((n - j).choose (t - j) : ℝ) * ((-1 : ℝ) ^ j * r ^ j) * ((n.choose j : ℝ) * L j)
          = ((n.choose j : ℝ) * ((n - j).choose (t - j) : ℝ)) *
              ((-1 : ℝ) ^ j * (r ^ j * L j)) := by ring
        _ = (n.choose t : ℝ) * (t.choose j : ℝ) * ((-1 : ℝ) ^ j * (r ^ j * L j)) := by rw [hchR]
        _ = (n.choose t : ℝ) * ((t.choose j : ℝ) * (-1 : ℝ) ^ j * b j) := by dsimp [b]; ring
    rw [hdc] at hsumT
    have hcnt_pos : (n.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htn).ne'
    exact (mul_eq_zero.mp hsumT).resolve_left hcnt_pos
  let a : ℕ → ℝ := fun t => ∑ i ∈ range (t + 1), (t.choose i : ℝ) * (-1 : ℝ) ^ i * b i
  let u : ℝ[X] := ∑ t ∈ range k,
    Polynomial.C ((-1 : ℝ) ^ t * a t / (t.factorial : ℝ)) * descPochhammer ℝ t
  have hu_deg : u.natDegree < k := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    have hk_bot : (⊥ : ℕ) < k := Nat.pos_of_ne_zero (by omega)
    refine (Finset.sup_lt_iff hk_bot).mpr fun t ht => ?_
    have htk : t < k := mem_range.mp ht
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [descPochhammer_natDegree]; exact htk)
  have hu_eval : ∀ j ≤ n, u.eval (j : ℝ) = b j := by
    intro j hjn
    have hbin := binomial_inversion b j
    have htrunc : ∑ t ∈ range (j + 1), (j.choose t : ℝ) * (-1 : ℝ) ^ t * a t =
        ∑ t ∈ range k, (j.choose t : ℝ) * (-1 : ℝ) ^ t * a t := by
      by_cases hjk : j + 1 ≤ k
      · rw [← sum_subset (show range (j + 1) ⊆ range k by
          intro t ht; simp only [mem_range] at ht ⊢; omega)]
        intro t ht hnt
        have hgt : j < t := by simp only [mem_range] at ht hnt; omega
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
      · symm
        rw [← sum_subset (show range k ⊆ range (j + 1) by
          intro t ht; simp only [mem_range] at ht ⊢; omega)]
        intro t ht hnt
        have hkt : k ≤ t := by simp only [mem_range] at ht hnt; omega
        have htn : t ≤ n := by have := mem_range.mp ht; omega
        dsimp only [a]
        rw [ha_zero t hkt htn, mul_zero]
    rw [← hbin, htrunc]
    simp only [u, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine sum_congr rfl fun t _ => ?_
    have hpoch : ∀ t : ℕ, (descPochhammer ℝ t).eval (j : ℝ) =
        (j.choose t : ℝ) * (t.factorial : ℝ) := by
      intro t'
      induction t' with
      | zero => simp
      | succ t' ih =>
        rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_natCast, ih]
        rcases lt_or_ge j t' with hlt | hge
        · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
          simp
        · have hmul : j.choose (t' + 1) * (t' + 1) = j.choose t' * (j - t') := by
            have := Nat.choose_succ_right_eq j t'
            linarith
          have hcast : (j.choose (t' + 1) : ℝ) * ((t' + 1 : ℕ) : ℝ) =
              (j.choose t' : ℝ) * ((j : ℝ) - (t' : ℝ)) := by
            have h1 : ((j.choose (t' + 1) * (t' + 1) : ℕ) : ℝ) =
                ((j.choose t' * (j - t') : ℕ) : ℝ) := by exact_mod_cast hmul
            push_cast [Nat.cast_sub hge] at h1
            simpa [Nat.cast_add, Nat.cast_one] using h1
          rw [Nat.factorial_succ, Nat.cast_mul]
          nlinarith
    have htf : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    rw [hpoch t]; field_simp [htf]
  let m0 : ℕ := n - k + 1
  have hm0_pos : 1 ≤ m0 := by omega
  have hm0_le : m0 ≤ n := by omega
  have hIcc_card : #(Icc m0 n) = k := by rw [Nat.card_Icc]; omega
  have hu_degree_lt : u.degree < (#(Icc m0 n) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (by rw [hIcc_card]; exact hu_deg))
  have hu_lag : Lagrange.interpolate (Icc m0 n) (fun j : ℕ => (j : ℝ))
      (fun j => u.eval (j : ℝ)) = u :=
    (Lagrange.eq_interpolate (Set.injOn_of_injective Nat.cast_injective) hu_degree_lt).symm
  have hu0 : u.eval 0 = ∑ j ∈ Icc m0 n,
      b j * ∏ i ∈ (Icc m0 n).erase j, (0 - (i : ℝ)) / ((j : ℝ) - (i : ℝ)) := by
    conv_lhs => rw [← hu_lag]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    rw [Polynomial.eval_mul, Polynomial.eval_C, hu_eval j hjn]
    congr 1
    rw [Lagrange.basis, Polynomial.eval_prod]
    refine prod_congr rfl fun i _ => ?_
    simp [Lagrange.basisDivisor, div_eq_inv_mul]
  have hu0_ge : 1 / 3 ≤ u.eval 0 := by
    have h0 := hu_eval 0 (Nat.zero_le n)
    rw [Nat.cast_zero] at h0
    rw [h0]
    simpa [b] using (hL_bounds 0 (Nat.zero_le n)).1
  have hu0_lt : |u.eval 0| < 1 / 3 := by
    have hsum1 : |u.eval 0| ≤ (5 / 6 : ℝ) * ∑ j ∈ Icc m0 n, (n.choose j : ℝ) * (2 * r) ^ j := by
      rw [hu0]
      calc |∑ j ∈ Icc m0 n, b j * ∏ i ∈ (Icc m0 n).erase j, (0 - (i : ℝ)) / ((j : ℝ) - (i : ℝ))|
          ≤ ∑ j ∈ Icc m0 n,
              |b j * ∏ i ∈ (Icc m0 n).erase j, (0 - (i : ℝ)) / ((j : ℝ) - (i : ℝ))| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Icc m0 n, |b j| * ((n.choose j : ℝ) * ((j - 1).choose (m0 - 1) : ℝ)) := by
            refine sum_congr rfl fun j hj => ?_
            have hjb := mem_Icc.mp hj
            rw [abs_mul, abs_lagrange_basis_zero_Icc hm0_pos hjb.1 hjb.2]
        _ ≤ ∑ j ∈ Icc m0 n, ((5 / 3 : ℝ) * r ^ j) * ((n.choose j : ℝ) * (2 : ℝ) ^ (j - 1)) := by
            refine sum_le_sum fun j hj => ?_
            have hjb := mem_Icc.mp hj
            have hLb := hL_bounds j hjb.2
            have hb_abs : |b j| ≤ (5 / 3 : ℝ) * r ^ j := by
              rw [abs_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le j) (by linarith [hLb.1]))]
              nlinarith [pow_nonneg hr_pos.le j]
            have hch_le : ((j - 1).choose (m0 - 1) : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by
              have hnat : (j - 1).choose (m0 - 1) ≤ 2 ^ (j - 1) := by
                calc (j - 1).choose (m0 - 1) ≤ ∑ t ∈ range (j - 1 + 1), (j - 1).choose t :=
                      single_le_sum (fun _ _ => Nat.zero_le _)
                        (mem_range.mpr (by omega))
                  _ = 2 ^ (j - 1) := Nat.sum_range_choose (j - 1)
              exact_mod_cast hnat
            exact mul_le_mul hb_abs (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg _))
              (by positivity) (by positivity)
        _ = (5 / 6 : ℝ) * ∑ j ∈ Icc m0 n, (n.choose j : ℝ) * (2 * r) ^ j := by
            rw [mul_sum]
            refine sum_congr rfl fun j hj => ?_
            have hj1 : 1 ≤ j := hm0_pos.trans (mem_Icc.mp hj).1
            have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
              obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              rw [pow_succ, mul_comm]; simp
            rw [mul_pow, h2j]; ring
    have hsum2 : ∑ j ∈ Icc m0 n, (n.choose j : ℝ) * (2 * r) ^ j <
        (2 / 5 : ℝ) ^ m0 * (2 : ℝ) ^ n := by
      have hstep1 : ∑ j ∈ Icc m0 n, (n.choose j : ℝ) * (2 * r) ^ j ≤
          (2 / 5 : ℝ) ^ m0 * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (5 * r) ^ j := by
        rw [mul_sum]
        have hsub : Icc m0 n ⊆ range (n + 1) := by
          intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
        refine (sum_le_sum fun j hj => ?_).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        have hjm : m0 ≤ j := (mem_Icc.mp hj).1
        have hpow_le : (2 * r) ^ j ≤ (2 / 5 : ℝ) ^ m0 * (5 * r) ^ j := by
          have h1 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ (j - m0) := one_le_pow₀ (by norm_num)
          have h2 : (2 / 5 : ℝ) ^ m0 * (5 * r) ^ j = (5 / 2 : ℝ) ^ (j - m0) * (2 * r) ^ j := by
            have h52 : (5 * r) ^ j = (5 / 2 : ℝ) ^ j * (2 * r) ^ j := by
              rw [← mul_pow]; congr 1; ring
            have hsplit : (5 / 2 : ℝ) ^ j = (5 / 2 : ℝ) ^ m0 * (5 / 2 : ℝ) ^ (j - m0) := by
              rw [← pow_add, Nat.add_sub_of_le hjm]
            rw [h52, hsplit, ← mul_assoc, ← mul_assoc, ← mul_pow]
            norm_num
          rw [h2]
          exact le_mul_of_one_le_left (pow_nonneg (by positivity) j) h1
        have := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg (n.choose j))
        linarith
      have hbin : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (5 * r) ^ j = (1 + 5 * r) ^ n := by
        rw [show (1 + 5 * r : ℝ) = 5 * r + 1 by ring, add_pow]
        refine sum_congr rfl fun j _ => by ring
      have hlt_pow : (1 + 5 * r) ^ n < (2 : ℝ) ^ n :=
        pow_lt_pow_left₀ (by linarith) (by positivity) hn.ne'
      calc ∑ j ∈ Icc m0 n, (n.choose j : ℝ) * (2 * r) ^ j
          ≤ (2 / 5 : ℝ) ^ m0 * (1 + 5 * r) ^ n := hbin ▸ hstep1
        _ < (2 / 5 : ℝ) ^ m0 * (2 : ℝ) ^ n :=
            mul_lt_mul_of_pos_left hlt_pow (by positivity)
    have hpow_nat : 4 ^ n ≤ 5 ^ (n - k) * 2 ^ k := by
      have hrem : n = 5 * k + (n - 5 * k) := by omega
      have hsub : n - k = 4 * k + (n - 5 * k) := by omega
      conv_lhs => rw [hrem]
      conv_rhs => rw [hsub]
      rw [pow_add, pow_add, pow_mul, pow_mul]
      calc (4 ^ 5) ^ k * 4 ^ (n - 5 * k)
          ≤ (5 ^ 4 * 2) ^ k * 5 ^ (n - 5 * k) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) k)
              (Nat.pow_le_pow_left (by norm_num) _)
        _ = (5 ^ 4) ^ k * 5 ^ (n - 5 * k) * 2 ^ k := by rw [mul_pow]; ring
    have hpow_real : (2 / 5 : ℝ) ^ (n - k) * (2 : ℝ) ^ n ≤ 1 := by
      have h1 : ((4 : ℝ) ^ n) ≤ (5 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by exact_mod_cast hpow_nat
      have h5 : (0 : ℝ) < (5 : ℝ) ^ (n - k) := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h4 : (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ n * (2 : ℝ) ^ k = (4 : ℝ) ^ n := by
        have hnk : (n - k) + k = n := by omega
        calc (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ n * (2 : ℝ) ^ k
            = ((2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k) * (2 : ℝ) ^ n := by ring
          _ = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← pow_add, hnk]
          _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      rw [div_pow, div_mul_eq_mul_div, div_le_one h5]
      apply le_of_mul_le_mul_right _ h2
      linarith
    have hm0_pow : (2 / 5 : ℝ) ^ m0 * (2 : ℝ) ^ n ≤ 2 / 5 := by
      have : m0 = (n - k) + 1 := rfl
      rw [this, pow_succ]
      nlinarith
    calc |u.eval 0|
        ≤ (5 / 6 : ℝ) * ∑ j ∈ Icc m0 n, (n.choose j : ℝ) * (2 * r) ^ j := hsum1
      _ < (5 / 6 : ℝ) * ((2 / 5 : ℝ) ^ m0 * (2 : ℝ) ^ n) :=
          mul_lt_mul_of_pos_left hsum2 (by norm_num)
      _ ≤ (5 / 6 : ℝ) * (2 / 5 : ℝ) := by linarith
      _ = 1 / 3 := by norm_num
  have := (le_abs_self (u.eval 0)).trans_lt hu0_lt
  linarith


/-- **Parity composition lower bound for approximate degree**:
for every `n, m : ℕ` and Boolean function `g : BooleanFunction m`,
`n · adeg(g) ≤ 9 · adeg(parity_n ∘ g)`. -/
theorem mul_approxDegree_le_compose_parity {n m : ℕ} (g : BooleanFunction m) :
    n * approxDegree (1 / 3) g ≤ 9 * approxDegree (1 / 3) (blockCompose (parity n) g) := by
  set d := approxDegree (1 / 3) g
  set D := approxDegree (1 / 3) (blockCompose (parity n) g)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · simp [hd0]
  by_cases hn9 : n ≤ 9
  · have h1 : d ≤ D := approxDegree_le_compose_parity hn (1 / 3) g
    nlinarith
  set k := n / 5
  have hk2 : 2 ≤ k := by omega
  have h5k : 5 * k ≤ n := by omega
  have hn9k : n ≤ 9 * k := by omega
  suffices hkd : k * d ≤ D by nlinarith
  by_contra hlt
  have hD_lt : D < k * d := lt_of_not_ge hlt
  obtain ⟨ψ, hψ_L1, hψ_corr, hψ_phd⟩ :=
    exists_dual_witness_signVal (ε := 1 / 3) (f := g) (d := d - 1) (by omega)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hψ_corr
  have hψ_phd' : ∀ T : Finset (Fin m), T.card < d → ∑ y, ψ y * chi ℝ T y = 0 :=
    fun T hT => hψ_phd T (by omega)
  obtain ⟨p, hp_low, hp_approx⟩ :=
    exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := blockCompose (parity n) g)
  let q : BitString (n * m) → ℝ := fun x => 1 - 2 * p x
  have hq_low : q ∈ lowDegree ℝ (Fin (n * m)) D :=
    Submodule.sub_mem _ (one_mem_lowDegree D) (Submodule.smul_mem _ (2 : ℝ) hp_low)
  have hq_approx : ∀ w : Fin n → BitString m,
      |q (flattenBlocks w) - ∏ i : Fin n, signVal (g (w i))| ≤ 2 / 3 := by
    intro w
    have h1 := hp_approx (flattenBlocks w)
    rw [blockCompose_flattenBlocks] at h1
    rw [← signVal_parity_eq_prod]
    have heq : q (flattenBlocks w) - signVal (parity n fun i => g (w i)) =
        -2 * (p (flattenBlocks w) - bitVal ℝ (parity n fun i => g (w i))) := by
      simp only [q, signVal_eq_one_sub_two_mul_bitVal]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
    linarith
  have hq_prod_bounds : ∀ w : Fin n → BitString m,
      1 / 3 ≤ q (flattenBlocks w) * (∏ i : Fin n, signVal (g (w i))) ∧
      q (flattenBlocks w) * (∏ i : Fin n, signVal (g (w i))) ≤ 5 / 3 := by
    intro w
    have h1 := abs_le.mp (hq_approx w)
    have hpm : (∏ i : Fin n, signVal (g (w i))) = 1 ∨ (∏ i : Fin n, signVal (g (w i))) = -1 := by
      rw [← signVal_parity_eq_prod]
      cases parity n fun i => g (w i) <;> simp [signVal]
    rcases hpm with hpm | hpm <;> rw [hpm] at h1 ⊢ <;> constructor <;> linarith
  let _ : DecidablePred (fun y : BitString m => 0 ≤ ψ y * signVal (g y)) :=
    Classical.decPred _
  let E : Finset (BitString m) := Finset.univ.filter fun y => 0 ≤ ψ y * signVal (g y)
  let α : ℝ := ∑ y ∈ E, |ψ y|
  let β : ℝ := ∑ y ∈ Eᶜ, |ψ y|
  have hαβ_sum : α + β = 1 := by
    dsimp [α, β]; rw [sum_add_sum_compl, hψ_L1]
  have hαβ_diff : α - β = ∑ y, ψ y * signVal (g y) := by
    have hE : ∑ y ∈ E, ψ y * signVal (g y) = α := by
      refine sum_congr rfl fun y hy => ?_
      have hnn := (mem_filter.mp hy).2
      rw [← abs_of_nonneg hnn, abs_mul, abs_signVal, mul_one]
    have hEc : ∑ y ∈ Eᶜ, ψ y * signVal (g y) = -β := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y hy => ?_
      have hlt : ψ y * signVal (g y) < 0 := by
        have h := mem_compl.mp hy
        simp only [E, mem_filter, mem_univ, true_and, not_le] at h
        exact h
      have habs := abs_of_neg hlt
      rw [abs_mul, abs_signVal, mul_one] at habs
      linarith
    rw [← sum_add_sum_compl E (fun y => ψ y * signVal (g y)), hE, hEc]
    ring
  have hα_gt : 5 / 6 < α := by linarith
  have hβ_nonneg : 0 ≤ β := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hβ0 : β = 0
  · have hψ_good : ∀ y, ψ y = |ψ y| * signVal (g y) := by
      intro y
      by_cases hy : y ∈ E
      · have hnn := (mem_filter.mp hy).2
        have h1 : ψ y * signVal (g y) = |ψ y| := by
          rw [← abs_of_nonneg hnn, abs_mul, abs_signVal, mul_one]
        calc ψ y = (ψ y * signVal (g y)) * signVal (g y) := by
              rw [mul_assoc, signVal_mul_self, mul_one]
          _ = |ψ y| * signVal (g y) := by rw [h1]
      · have hmem : y ∈ Eᶜ := mem_compl.mpr hy
        have h0 : |ψ y| = 0 :=
          (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hβ0 y hmem
        have hψ0 : ψ y = 0 := abs_eq_zero.mp h0
        rw [hψ0, abs_zero, zero_mul]
    let U : Finset (Fin n) := Finset.univ
    have hUD : D < #U * d := by
      have hkn : k ≤ n := by omega
      have hle : k * d ≤ n * d := Nat.mul_le_mul_right d hkn
      have hU : #U = n := by simp [U]
      rw [hU]
      exact lt_of_lt_of_le hD_lt hle
    have horth := sum_prod_dual_mul_lowDegree_eq_zero hψ_phd' hq_low hUD
      (fun i => False.elim (by simpa [U] using i.2))
    have hpos : (1 / 3 : ℝ) ≤ ∑ w : Fin n → BitString m,
        (∏ i : Fin n, ψ (w i)) * q (flattenBlocks w) := by
      have heq : ∑ w : Fin n → BitString m, (∏ i : Fin n, ψ (w i)) * q (flattenBlocks w) =
          ∑ w : Fin n → BitString m,
            (∏ i : Fin n, |ψ (w i)|) * (q (flattenBlocks w) * ∏ i : Fin n, signVal (g (w i))) := by
        refine sum_congr rfl fun w _ => ?_
        have hp : ∏ i : Fin n, ψ (w i) =
            (∏ i : Fin n, |ψ (w i)|) * ∏ i : Fin n, signVal (g (w i)) := by
          rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => hψ_good (w i)
        rw [hp]; ring
      rw [heq]
      calc (1 / 3 : ℝ) = (∑ w : Fin n → BitString m, ∏ i : Fin n, |ψ (w i)|) * (1 / 3) := by
            rw [← Fintype.prod_sum fun (_ : Fin n) (y : BitString m) => |ψ y|]
            simp [hψ_L1]
        _ = ∑ w : Fin n → BitString m, (∏ i : Fin n, |ψ (w i)|) * (1 / 3) := sum_mul ..
        _ ≤ ∑ w : Fin n → BitString m,
              (∏ i : Fin n, |ψ (w i)|) * (q (flattenBlocks w) * ∏ i : Fin n, signVal (g (w i))) :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hq_prod_bounds w).1
              (prod_nonneg fun _ _ => abs_nonneg _)
    have heq_univ : ∑ w : Fin n → BitString m, (∏ i : Fin n, ψ (w i)) * q (flattenBlocks w) =
        ∑ w_S : U → BitString m,
          (∏ i : U, ψ (w_S i)) *
            q (flattenBlocks fun i : Fin n =>
              if hi : i ∈ U then w_S ⟨i, hi⟩
              else (fun j : (Uᶜ : Finset (Fin n)) =>
                False.elim (by simpa [U] using j.2)) ⟨i, mem_compl.mpr hi⟩) := by
      refine Finset.sum_bij (fun w _ => fun i : U => w i.1)
        (fun _ _ => mem_univ _)
        (fun w₁ _ w₂ _ h => funext fun i => congrFun h ⟨i, mem_univ i⟩)
        (fun w_S _ => ⟨fun i => w_S ⟨i, mem_univ i⟩, mem_univ _, rfl⟩)
        (fun w _ => ?_)
      congr 1
      · exact (Finset.prod_coe_sort U (fun i => ψ (w i))).symm
      · congr 2; funext i; simp [U]
    rw [heq_univ, horth] at hpos
    linarith
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg (Ne.symm hβ0)
  have hα_pos : 0 < α := by linarith
  let μ₀ : BitString m → ℝ := fun y => if y ∈ E then |ψ y| / α else 0
  let μ₁ : BitString m → ℝ := fun y => if y ∈ Eᶜ then |ψ y| / β else 0
  have hμ₀_nn : ∀ y, 0 ≤ μ₀ y := fun y => by dsimp [μ₀]; split_ifs <;> positivity
  have hμ₁_nn : ∀ y, 0 ≤ μ₁ y := fun y => by dsimp [μ₁]; split_ifs <;> positivity
  have hμ₀_sum : ∑ y, μ₀ y = 1 := by
    simp only [μ₀, sum_ite_mem, univ_inter, ← sum_div]
    exact div_self hα_pos.ne'
  have hμ₁_sum : ∑ y, μ₁ y = 1 := by
    simp only [μ₁, sum_ite_mem, univ_inter, ← sum_div]
    exact div_self hβ_pos.ne'
  have hψ_decomp : ∀ y, ψ y = (α * μ₀ y - β * μ₁ y) * signVal (g y) := by
    intro y
    by_cases hy : y ∈ E
    · have hnc : y ∉ Eᶜ := by simp [hy]
      simp only [μ₀, μ₁, hy, hnc, ↓reduceIte, mul_zero, sub_zero, mul_div_cancel₀ _ hα_pos.ne']
      have hnn := (mem_filter.mp hy).2
      have h1 : ψ y * signVal (g y) = |ψ y| := by
        rw [← abs_of_nonneg hnn, abs_mul, abs_signVal, mul_one]
      calc ψ y = (ψ y * signVal (g y)) * signVal (g y) := by
            rw [mul_assoc, signVal_mul_self, mul_one]
        _ = |ψ y| * signVal (g y) := by rw [h1]
    · have hc : y ∈ Eᶜ := mem_compl.mpr hy
      simp only [μ₀, μ₁, hy, hc, ↓reduceIte, mul_zero, zero_sub, mul_div_cancel₀ _ hβ_pos.ne']
      have hlt : ψ y * signVal (g y) < 0 := by
        simp only [E, mem_filter, mem_univ, true_and, not_le] at hy; exact hy
      have h1 : ψ y * signVal (g y) = -|ψ y| := by
        have := abs_of_neg hlt
        rw [abs_mul, abs_signVal, mul_one] at this
        linarith
      calc ψ y = (ψ y * signVal (g y)) * signVal (g y) := by
            rw [mul_assoc, signVal_mul_self, mul_one]
        _ = -|ψ y| * signVal (g y) := by rw [h1]
  exact xor_composition_contradiction hn hk2 h5k hD_lt hψ_phd' hq_low hq_prod_bounds
    hαβ_sum hα_gt hβ_pos hα_pos hμ₀_nn hμ₁_nn hμ₀_sum hμ₁_sum hψ_decomp

end CslibFrontier.QueryComplexity
