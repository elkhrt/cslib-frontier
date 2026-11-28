module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Midrijanis
public import CslibFrontier.Foundations.Analysis.PolynomialGridBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Exact polynomial degree vs. block sensitivity, sensitivity, and decision tree complexity

This module sharpens the quadratic relationship between real polynomial degree and block
sensitivity for Boolean functions `f : {0, 1}ⁿ → {0, 1}`:

* **Nisan–Szegedy reduction** (`exists_fullySensitiveAtZero_reduction`): every Boolean function
  reduces to a Boolean function on `bs(f)` variables that is fully sensitive at `0` without
  increasing either exact degree or `ε`-approximate degree.
* **Exact degree vs. block sensitivity** (`degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity`):
  for every Boolean function `f` with `bs(f) ≠ 1`, `deg(f)² ≥ (√10 - 2) * bs(f)`.
* **Sensitivity vs. block sensitivity**
  (`sensitivity_pow_four_ge_sqrt_ten_sub_two_mul_blockSensitivity`):
  `s(f)⁴ ≥ (√10 - 2) * bs(f)` whenever `bs(f) ≠ 1`.
* **Exact degree vs. decision tree complexity**
  (`degree_cube_ge_sqrt_ten_sub_two_mul_complexity`):
  `deg(f)³ ≥ (√10 - 2) * D(f)` whenever `D(f) ≠ 1`.

The condition `bs(f) ≠ 1` (equivalently `D(f) ≠ 1`) is sharp since a 1-bit dictatorship has
`deg(f) = bs(f) = s(f) = D(f) = 1 < √10 - 2`.

## Main definitions

* `IsFullySensitiveAtZero`

## Main results

* `exists_fullySensitiveAtZero_reduction`
* `degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity`
* `sensitivity_pow_four_ge_sqrt_ten_sub_two_mul_blockSensitivity`
* `degree_cube_ge_sqrt_ten_sub_two_mul_complexity`
-/

public section

namespace CslibFrontier.Computability.QueryComplexity.ExactDegreeBlockSensitivity

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree
open CslibFrontier.Foundations.Analysis.MarkovBrothersHigher
open CslibFrontier.Foundations.Analysis.PolynomialGridBounds
open Finset Polynomial Real
open scoped NNReal

/-! ### Full sensitivity at zero -/

/-- A Boolean function `f : {0, 1}ⁿ → {0, 1}` is fully sensitive at `0` if `f(0ⁿ) = 0` and
`s(f, 0ⁿ) = n`. -/
@[expose] public def IsFullySensitiveAtZero {n : ℕ} (f : BooleanFunction n) : Prop :=
  f (fun _ ↦ false) = false ∧ sensitivityAt f (fun _ ↦ false) = n

/-- If `f` is fully sensitive at `0`, then `f` evaluates to `true` on every input of Hamming
weight `1`. -/
theorem IsFullySensitiveAtZero.eval_of_weight_eq_one {n : ℕ} {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {x : BitString n} (hx : weight x = 1) : f x = true := by
  classical
  have hcard : #(sensitiveCoords f (fun _ ↦ false)) = #(@univ (Fin n) _) :=
    hf.2.trans (by simp)
  have hall : ∀ i : Fin n, IsSensitiveCoord f (fun _ ↦ false) i := by
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    intro i
    have hi : i ∈ sensitiveCoords f (fun _ ↦ false) := heq.symm ▸ mem_univ i
    exact mem_sensitiveCoords.mp hi
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx
  have hx_eq : x = Function.update (fun _ : Fin n ↦ false) i (!(false)) := by
    funext j
    have hj : x j = true ↔ j = i := by
      have := Finset.ext_iff.mp hi j
      simpa using this
    by_cases hji : j = i
    · subst hji
      simp [hj.mpr rfl]
    · have hxf : x j = false := Bool.eq_false_iff.mpr (mt hj.mp hji)
      simp [hji, hxf]
  rw [hx_eq]
  have hne : f (Function.update (fun _ : Fin n ↦ false) i (!(false))) ≠ f (fun _ ↦ false) := hall i
  rw [hf.1] at hne
  exact Bool.eq_true_of_not_eq_false hne

/-! ### Binomial basis polynomials -/

/-- The `k`-th binomial basis polynomial `X (X - 1) ⋯ (X - k + 1) / k!`. -/
private noncomputable def binomialBasisPoly (k : ℕ) : ℝ[X] :=
  C ((k.factorial : ℝ)⁻¹) * descPochhammer ℝ k

private theorem binomialBasisPoly_zero : binomialBasisPoly 0 = 1 := by
  simp [binomialBasisPoly]

private theorem binomialBasisPoly_natDegree (k : ℕ) : (binomialBasisPoly k).natDegree = k := by
  have hne : ((k.factorial : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [binomialBasisPoly, natDegree_C_mul hne, descPochhammer_natDegree]

private theorem binomialBasisPoly_leadingCoeff (k : ℕ) :
    (binomialBasisPoly k).leadingCoeff = (k.factorial : ℝ)⁻¹ := by
  have hmonic : (descPochhammer ℝ k).Monic := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right]
      exact ih.mul (monic_X_sub_C _)
  rw [binomialBasisPoly, leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]

private theorem binomialBasisPoly_eval_natCast (k m : ℕ) :
    (binomialBasisPoly k).eval (m : ℝ) = (m.choose k : ℝ) := by
  rw [binomialBasisPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [hfac]

private theorem binomialBasisPoly_eval_of_lt {k m : ℕ} (hm : m < k) :
    (binomialBasisPoly k).eval (m : ℝ) = 0 := by
  rw [binomialBasisPoly_eval_natCast, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]

private theorem binomialBasisPoly_eval_self (k : ℕ) :
    (binomialBasisPoly k).eval (k : ℝ) = 1 := by
  rw [binomialBasisPoly_eval_natCast, Nat.choose_self, Nat.cast_one]

private theorem derivative_binomialBasisPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) :
    (derivative (binomialBasisPoly k)).eval 0 = (-1 : ℝ) ^ (k + 1) / (k : ℝ) := by
  have hderiv : ∀ m : ℕ, 1 ≤ m → (derivative (descPochhammer ℝ m)).eval 0 =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simp [descPochhammer_one]
      | succ s =>
        rw [descPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
          descPochhammer_eval_zero, ite_eq_right (fun h ↦ (Nat.succ_ne_zero s h).elim),
          zero_mul, add_zero, ih (Nat.succ_pos s)]
        simp only [eval_sub, eval_X, eval_natCast, zero_sub, Nat.add_sub_cancel]
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        ring
  rw [binomialBasisPoly, derivative_C_mul, eval_mul, eval_C, hderiv k hk]
  have hfac_eq : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.factorial_succ]
  have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_add]
  rw [hfac_eq, hpow]
  field_simp [hfac1, hkR]

private theorem iterate_derivative_binomialBasisPoly_self (k : ℕ) :
    derivative^[k] (binomialBasisPoly k) = 1 := by
  have hdeg : (binomialBasisPoly k).natDegree = k := binomialBasisPoly_natDegree k
  have hcoeff : (binomialBasisPoly k).coeff k = (k.factorial : ℝ)⁻¹ := by
    have hlc := binomialBasisPoly_leadingCoeff k
    rwa [leadingCoeff, hdeg] at hlc
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  ext n
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases n with
  | zero =>
    rw [zero_add, Nat.descFactorial_self, hcoeff, mul_inv_cancel₀ hfac]
    simp
  | succ m =>
    have hgt : (binomialBasisPoly k).natDegree < m + 1 + k := by rw [hdeg]; omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    simp [coeff_one]

private theorem iterate_derivative_binomialBasisPoly_of_lt {j k : ℕ} (hjk : j < k) :
    derivative^[k] (binomialBasisPoly j) = 0 := by
  apply Polynomial.iterate_derivative_eq_zero
  rw [binomialBasisPoly_natDegree]
  exact hjk

/-- Every real polynomial of degree at most `d` expands uniquely in the binomial basis
`binomialBasisPoly 0, …, binomialBasisPoly d`. -/
private theorem exists_binomialBasis_repr {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ range (d + 1), C (c k) * binomialBasisPoly k := by
  induction d generalizing p with
  | zero =>
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Finset.sum_range_one, binomialBasisPoly_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ m ih =>
    let a : ℝ := p.coeff (m + 1) * ((m + 1).factorial : ℝ)
    let q : ℝ[X] := p - C a * binomialBasisPoly (m + 1)
    have hq_deg : q.natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      have hfac : (((m + 1).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hgt | rfl
      · have hpj : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt)
        have hbj : (binomialBasisPoly (m + 1)).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt ((binomialBasisPoly_natDegree (m + 1)).symm ▸ hgt)
        simp [q, hpj, hbj]
      · have hbm : (binomialBasisPoly (m + 1)).coeff (m + 1) = (((m + 1).factorial : ℝ))⁻¹ := by
          have hlc := binomialBasisPoly_leadingCoeff (m + 1)
          rwa [leadingCoeff, binomialBasisPoly_natDegree (m + 1)] at hlc
        simp only [q, coeff_sub, coeff_C_mul, hbm, a]
        rw [mul_assoc, mul_inv_cancel₀ hfac, mul_one, sub_self]
    obtain ⟨c, hc⟩ := ih hq_deg
    refine ⟨fun k ↦ if k = m + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum : ∑ k ∈ range (m + 1), C (if k = m + 1 then a else c k) * binomialBasisPoly k =
        ∑ k ∈ range (m + 1), C (c k) * binomialBasisPoly k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hne : k ≠ m + 1 := by have := mem_range.mp hk; omega
        simp [hne]
    rw [hsum, ← hc]
    simp [q]

/-! ### Reduction to fully sensitive Boolean functions -/

/-- Flip in `x` the blocks `B j` corresponding to coordinates set to `true` in `y`. -/
private def flipBlocks {n m : ℕ} (B : Fin m → Block n) (x : BitString n) (y : BitString m) :
    BitString n :=
  flipBlock (({j | y j = true} : Finset (Fin m)).biUnion B) x

private theorem bitVal_flipBlocks_mem_lowDegree {n m : ℕ} {B : Fin m → Block n}
    (hB : Pairwise fun j j' ↦ Disjoint (B j) (B j')) (x : BitString n) (i : Fin n) :
    (fun y ↦ bitVal ℝ (flipBlocks B x y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  by_cases hi : ∃ j, i ∈ B j
  · obtain ⟨j, hj⟩ := hi
    have hmem (y : BitString m) :
        i ∈ ({j | y j = true} : Finset (Fin m)).biUnion B ↔ y j = true := by
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j', hj', hij'⟩ ↦ hB.eq (Finset.not_disjoint_iff.mpr ⟨i, hij', hj⟩) ▸ hj',
        fun h ↦ ⟨j, h, hj⟩⟩
    have h : (fun y ↦ bitVal ℝ (flipBlocks B x y i)) = fun y ↦ bitVal ℝ (x i ^^ y j) := by
      funext y
      unfold flipBlocks
      by_cases hy : y j = true
      · rw [flipBlock_apply_of_mem ((hmem y).mpr hy), hy, Bool.xor_true]
      · rw [flipBlock_apply_of_notMem (mt (hmem y).mp hy), Bool.eq_false_iff.mpr hy,
          Bool.xor_false]
    rw [h]
    cases x i
    · simpa using bitVal_mem_lowDegree (R := ℝ) j
    · have := one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j)
      convert this using 1
      funext y
      simp [bitVal_not]
  · push Not at hi
    have h : (fun y ↦ bitVal ℝ (flipBlocks B x y i)) = fun _ ↦ bitVal ℝ (x i) := by
      funext y
      rw [flipBlocks, flipBlock_apply_of_notMem (by simp [hi])]
    rw [h]
    exact const_mem_lowDegree 1 _

/-- **Nisan–Szegedy reduction to fully sensitive Boolean functions** (both exact and
`ε`-approximate): for every Boolean function `f : {0, 1}ⁿ → {0, 1}`, there exists a Boolean
function `g : {0, 1}^{bs(f)} → {0, 1}` that is fully sensitive at `0` with `deg(g) ≤ deg(f)` and
`adeg_ε(g) ≤ adeg_ε(f)` for every `ε : ℝ≥0`. -/
theorem exists_fullySensitiveAtZero_reduction {n : ℕ} (f : BooleanFunction n) :
    ∃ g : BooleanFunction (blockSensitivity f),
      IsFullySensitiveAtZero g ∧ degree g ≤ degree f ∧
      ∀ ε : ℝ≥0, approxDegree ε g ≤ approxDegree ε f := by
  classical
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  rw [mem_sensitiveFamilies] at hF
  have hm_eq : #F = blockSensitivity f := (hx.trans hFcard).symm
  let B : Fin (blockSensitivity f) → Block n :=
    fun j ↦ (F.equivFin.symm (j.cast hm_eq.symm) : Block n)
  have hBF (j : Fin (blockSensitivity f)) : B j ∈ F := (F.equivFin.symm (j.cast hm_eq.symm)).2
  have hBinj : Function.Injective B := fun j j' h ↦ by
    have h1 := F.equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hB : Pairwise fun j j' ↦ Disjoint (B j) (B j') := fun j j' hjj ↦
    hF.2 (hBF j) (hBF j') (hBinj.ne hjj)
  let g : BooleanFunction (blockSensitivity f) := fun y ↦ f (flipBlocks B x y) ^^ f x
  have hg0 : g (fun _ ↦ false) = false := by
    simp [g, flipBlocks]
  have hg_fs : IsFullySensitiveAtZero g := by
    refine ⟨hg0, le_antisymm (sensitivityAt_le_card _ _) ?_⟩
    have hge := card_le_sensitivityAt (f := g) (x := fun _ ↦ false) (S := univ) fun j _ ↦ by
      change g (Function.update (fun _ : Fin (blockSensitivity f) ↦ false) j (!(false))) ≠
        g (fun _ ↦ false)
      have hset : ({i : Fin (blockSensitivity f) |
          Function.update (fun _ : Fin (blockSensitivity f) ↦ false) j true i = true} :
          Finset (Fin (blockSensitivity f))) = {j} := by
        ext i; by_cases hij : i = j <;> simp [hij]
      have hsens : f (flipBlock (B j) x) ≠ f x := hF.1 (B j) (hBF j)
      rw [hg0]
      simp only [g, flipBlocks, hset, singleton_biUnion, Bool.not_false]
      simpa using hsens
    simpa [card_univ] using hge
  have happrox : ∀ ε : ℝ≥0, approxDegree ε g ≤ approxDegree ε f := by
    intro ε
    obtain ⟨p, hp_deg, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    let h : BitString n → ℝ := fun z ↦ if f x then 1 - p z else p z
    have hh_deg : h ∈ lowDegree ℝ (Fin n) (approxDegree ε f) := by
      cases hfx : f x
      · simpa [h, hfx] using hp_deg
      · convert one_sub_mem_lowDegree hp_deg using 1
        funext z; simp [h, hfx]
    have hq_deg : (fun y ↦ h (flipBlocks B x y)) ∈ lowDegree ℝ (Fin (blockSensitivity f))
        (approxDegree ε f) :=
      comp_mem_lowDegree (bitVal_flipBlocks_mem_lowDegree hB x) hh_deg
    refine approxDegree_le_of_mem_lowDegree hq_deg fun y ↦ ?_
    have h1 := hp_err (flipBlocks B x y)
    cases hfx : f x
    · simpa [h, g, hfx] using h1
    · rw [← abs_neg] at h1
      convert h1 using 2
      simp only [h, g, hfx, ↓reduceIte, Bool.xor_true, bitVal_not]
      ring
  have hdeg : degree g ≤ degree f := by
    simpa [approxDegree_zero] using happrox 0
  exact ⟨g, hg_fs, hdeg, happrox⟩

/-! ### Binomial-basis expansion of layer-average polynomials -/

private theorem exists_binomialBasis_layerAverage {n D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) :
    ∃ (q : ℝ[X]) (c : ℕ → ℝ), q.natDegree ≤ D ∧
      q = ∑ k ∈ range (q.natDegree + 1), C (c k) * binomialBasisPoly k ∧
      ∀ k : ℕ, k ≤ n → q.eval (k : ℝ) = layerAverage p k := by
  obtain ⟨q, hq_deg, hq⟩ := exists_natDegree_le_eval_eq_layerAverage hp
  obtain ⟨c, hc⟩ := exists_binomialBasis_repr (d := q.natDegree) le_rfl
  exact ⟨q, c, hq_deg, hc, fun k hk ↦ hq k (by simpa using hk)⟩

private theorem layerAverage_values_exact {n : ℕ} (hn : 1 ≤ n) {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp_layer : ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) = layerAverage (fun y ↦ bitVal ℝ (f y)) k) :
    p.eval 0 = 0 ∧ p.eval 1 = 1 ∧ ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_zero, hp_layer 0 (Nat.zero_le n), layerAverage]
    have hlayer0 : ({y : BitString n | weight y = 0} : Finset (BitString n)) = {fun _ ↦ false} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hw
        funext i
        by_contra h
        have hi : i ∈ univ.filter (fun j : Fin n ↦ y j = true) := by
          simp [Bool.eq_true_of_not_eq_false h]
        rw [card_eq_zero.mp hw] at hi
        exact notMem_empty i hi
      · rintro rfl; simp [weight]
    rw [hlayer0, Finset.expect_singleton, hf.1, bitVal_false]
    simp
  · rw [← Nat.cast_one, hp_layer 1 hn, layerAverage]
    have hne : ({y : BitString n | weight y = 1} : Finset (BitString n)).Nonempty :=
      weightLayer_nonempty (n := n) hn
    have hconst : ∀ y ∈ ({y : BitString n | weight y = 1} : Finset (BitString n)),
        bitVal ℝ (f y) = 1 := fun y hy ↦ by
      rw [hf.eval_of_weight_eq_one (mem_filter.mp hy).2, bitVal_true]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_one, div_self (Nat.cast_ne_zero.mpr hne.card_ne_zero)]
    simp
  · intro k hk
    rw [hp_layer k hk, layerAverage]
    have hne : ({y : BitString n | weight y = k} : Finset (BitString n)).Nonempty :=
      weightLayer_nonempty (n := n) hk
    exact ⟨Finset.le_expect hne fun y _ ↦ by cases f y <;> simp,
      Finset.expect_le hne fun y _ ↦ by cases f y <;> simp⟩

/-- If `deg(f) ≤ 1`, then `bs(f) ≤ 1`. -/
private theorem blockSensitivity_le_one_of_degree_le_one {n : ℕ} {f : BooleanFunction n}
    (hd : degree f ≤ 1) : blockSensitivity f ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨g, hg_fs, hg_deg, -⟩ := exists_fullySensitiveAtZero_reduction f
  have hmem : (fun y ↦ bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin (blockSensitivity f)) 1 :=
    degree_le_iff_mem_lowDegree.mp (hg_deg.trans hd)
  obtain ⟨p, hp_deg, hp_eq⟩ := exists_natDegree_le_eval_eq_layerAverage hmem
  have hp_layer : ∀ k : ℕ, k ≤ blockSensitivity f →
      p.eval (k : ℝ) = layerAverage (fun y ↦ bitVal ℝ (g y)) k :=
    fun k hk ↦ hp_eq k (by simpa using hk)
  obtain ⟨hp0, hp1, hpI⟩ := layerAverage_values_exact (by omega) hg_fs hp_layer
  have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 hgt
  have hev : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x := by
    intro x
    rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
    simp [mul_comm]
  have hc0 : p.coeff 0 = 0 := by simpa [hev 0] using hp0
  have hc1 : p.coeff 1 = 1 := by simpa [hev 1, hc0] using hp1
  have hv2 : p.eval 2 = 2 := by rw [hev 2, hc0, hc1]; norm_num
  linarith [hp2.2]

/-- For a Boolean function `f : {0, 1}ⁿ → {0, 1}` that is fully sensitive at `0` with `n ≥ 4`,
any univariate polynomial `p` agreeing with the layer averages of `f` satisfies
`1 - p(3) ≤ sup_{x ∈ [0, n]} |p'''(x)|`. -/
private theorem third_derivative_lower_bound {n : ℕ} (hn : 4 ≤ n) {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp : ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) = layerAverage (fun y ↦ bitVal ℝ (f y)) k) :
    1 - p.eval 3 ≤ intervalSupNorm (derivative^[3] p) 0 n := by
  obtain ⟨hp0, hp1, hpI⟩ := layerAverage_values_exact (by omega) hf hp
  have hp4 : p.eval 4 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 4 hn
  let y3 := p.eval 3
  let y4 := p.eval 4
  let q : ℝ[X] :=
    C (1 / 6 - y3 / 6 + y4 / 12) * X ^ 3 +
    C (-(7 / 6 : ℝ) + 5 * y3 / 6 - 4 * y4 / 12) * X ^ 2 +
    C (2 - 4 * y3 / 6 + 3 * y4 / 12) * X
  have hq_eval : ∀ x : ℝ, q.eval x =
      (1 / 6 : ℝ) * (x * (x - 3) * (x - 4)) -
      (y3 / 6) * (x * (x - 1) * (x - 4)) +
      (y4 / 12) * (x * (x - 1) * (x - 3)) := fun x ↦ by
    simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hq3 : derivative^[3] q = C (1 - y3 + y4 / 2) := by
    ext m
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    cases m with
    | zero =>
      simp only [zero_add, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero]
      norm_num [Nat.descFactorial]
      ring
    | succ r =>
      rw [coeff_C_succ]
      simp [q]
  let pts : Fin 4 → ℝ := ![0, 1, 3, 4]
  have hmono : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
  have hmem : ∀ i : Fin 4, pts i ∈ Set.Icc (0 : ℝ) 4 := by
    intro i; fin_cases i <;> (dsimp [pts]; norm_num)
  have hroot : ∀ i : Fin 4, (p - q).eval (pts i) = 0 := by
    intro i; fin_cases i
    · simp [pts, hq_eval, hp0]
    · simp [pts, hq_eval, hp1]; norm_num
    · simp [pts, hq_eval, y3]; norm_num
    · simp [pts, hq_eval, y4]; norm_num
  obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 3) (by omega)
    hmono hmem hroot
  have hlin : derivative^[3] (p - q) = derivative^[3] p - derivative^[3] q := by
    have h : ∀ r : ℕ, derivative^[r] (p - q) = derivative^[r] p - derivative^[r] q := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih, derivative_sub, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    exact h 3
  rw [hlin, eval_sub, hq3, eval_C, sub_eq_zero] at hξ_root
  have h4n : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hle := abs_eval_le_intervalSupNorm (derivative^[3] p) (a := 0) (b := n)
    ⟨hξ_mem.1.le, hξ_mem.2.le.trans h4n⟩
  rw [hξ_root] at hle
  calc 1 - p.eval 3 ≤ 1 - y3 + y4 / 2 := by linarith [hp4.1]
    _ ≤ |1 - y3 + y4 / 2| := le_abs_self _
    _ ≤ intervalSupNorm (derivative^[3] p) 0 n := hle

/-- Convergent tail estimate `∑_{k = 4}^∞ 1 / (k * 2^{k - 2}) < 1 / 8`. -/
private theorem tsum_inv_mul_two_pow_lt_one_eighth :
    (∑' k : ℕ, if 4 ≤ k then (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) else 0) < 1 / 8 := by
  let f : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) else 0
  let g : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / (4 * (2 : ℝ) ^ (k - 2)) else 0
  have hg_geom : ∀ m : ℕ, g (m + 4) = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    simp only [g, show 4 ≤ m + 4 by omega, ↓reduceIte, show m + 4 - 2 = m + 2 by omega, pow_add,
      one_div, mul_inv, inv_pow]
    ring
  have hgeom_sum : HasSum (fun m : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m) (1 / 8 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 16 : ℝ)
    convert h using 1
    norm_num
  have hg_hasSum : HasSum g (1 / 8 : ℝ) := by
    rw [← hasSum_nat_add_iff' 4]
    have hzero : ∑ i ∈ range 4, g i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have := mem_range.mp hi
      simp [g, show ¬ (4 ≤ i) by omega]
    rw [hzero, sub_zero]
    simpa only [hg_geom] using hgeom_sum
  have hf_le_g : ∀ k : ℕ, f k ≤ g k := fun k ↦ by
    by_cases hk : 4 ≤ k
    · simp only [f, g, hk, ↓reduceIte]
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    · simp [f, g, hk]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    by_cases hk : 4 ≤ k
    · simp only [f, hk, ↓reduceIte]; positivity
    · simp [f, hk]
  have hf_summable : Summable f :=
    Summable.of_nonneg_of_le hf_nn hf_le_g hg_hasSum.summable
  have h5_lt : f 5 < g 5 := by
    simp only [f, g, show 4 ≤ 5 by omega, ↓reduceIte]
    norm_num
  calc ∑' k : ℕ, f k < ∑' k : ℕ, g k :=
        hf_summable.tsum_lt_tsum (i := 5) hf_le_g h5_lt hg_hasSum.summable
    _ = 1 / 8 := hg_hasSum.tsum_eq

private theorem finset_sum_inv_mul_two_pow_lt_one_eighth (d : ℕ) :
    ∑ k ∈ Finset.Icc 4 d, (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) < 1 / 8 := by
  let f : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) else 0
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    by_cases hk : 4 ≤ k
    · simp only [f, hk, ↓reduceIte]; positivity
    · simp [f, hk]
  have hf_summable : Summable f := by
    let g : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / (4 * (2 : ℝ) ^ (k - 2)) else 0
    have hg_sum : Summable g := by
      rw [← summable_nat_add_iff 4]
      have h : (fun m : ℕ ↦ g (m + 4)) = fun m ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by
        funext m
        simp only [g, show 4 ≤ m + 4 by omega, ↓reduceIte, show m + 4 - 2 = m + 2 by omega,
          pow_add, one_div, mul_inv, inv_pow]
        ring
      rw [h]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le hf_nn (fun k ↦ ?_) hg_sum
    by_cases hk : 4 ≤ k
    · simp only [f, g, hk, ↓reduceIte]
      have : (4 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    · simp [f, g, hk]
  have hsum_eq : ∑ k ∈ Finset.Icc 4 d, (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) =
      ∑ k ∈ Finset.Icc 4 d, f k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [f, (Finset.mem_Icc.mp hk).1]
  rw [hsum_eq]
  exact (hf_summable.sum_le_tsum (Finset.Icc 4 d) fun k _ ↦ hf_nn k).trans_lt
    tsum_inv_mul_two_pow_lt_one_eighth

/-! ### Exact polynomial degree vs. block sensitivity -/

/-- **Exact polynomial degree vs. block sensitivity**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `bs(f) ≠ 1`,
`deg(f)² ≥ (√10 - 2) * bs(f)`. -/
theorem degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity {n : ℕ} (f : BooleanFunction n)
    (hbs : blockSensitivity f ≠ 1) :
    (√10 - 2 : ℝ) * (blockSensitivity f : ℝ) ≤ (degree f : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos (blockSensitivity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  -- Case `bs(f) ∈ {2, 3}`: `deg(f) ≥ 2`, so `deg(f)² ≥ 4 > 3 * (√10 - 2)`
  by_cases hm4 : blockSensitivity f < 4
  · have hd2 : 2 ≤ degree f := by
      by_contra hlt
      have h1 : blockSensitivity f ≤ 1 := blockSensitivity_le_one_of_degree_le_one (by omega)
      omega
    have hd2R : (2 : ℝ) ≤ degree f := by exact_mod_cast hd2
    have hbs3 : (blockSensitivity f : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : blockSensitivity f ≤ 3)
    have hsqrt10 : √(10 : ℝ) < 10 / 3 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 3)]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [sqrt_nonneg 10]
  push Not at hm4
  -- Case `bs(f) ≥ 4`: reduce to fully sensitive `g` on `m = bs(f)` variables
  set m : ℕ := blockSensitivity f
  have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
  obtain ⟨g, hg_fs, hg_deg, -⟩ := exists_fullySensitiveAtZero_reduction f
  have hmem : (fun y ↦ bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin m) (degree g) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  obtain ⟨p, c, hp_deg_g, hp_repr, hp⟩ := exists_binomialBasis_layerAverage hmem
  set d : ℕ := p.natDegree
  have hd_le_m : d ≤ m := hp_deg_g.trans (degree_le_card g)
  have hd_le_df : d ≤ degree f := hp_deg_g.trans hg_deg
  have hd_le_df_sq : (d : ℝ) ^ 2 ≤ (degree f : ℝ) ^ 2 := by
    have : (d : ℝ) ≤ degree f := by exact_mod_cast hd_le_df
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  suffices hmain : (√10 - 2 : ℝ) * (m : ℝ) ≤ (d : ℝ) ^ 2 from hmain.trans hd_le_df_sq
  -- WLOG `d² < √6 * m`, since `√10 - 2 < √6`
  have h10_lt_6 : √(10 : ℝ) - 2 < √6 := by
    have h1 : √(10 : ℝ) < 3.17 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.17)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : (2.4 : ℝ) < √6 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.4)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_cases hlarge : √6 * (m : ℝ) ≤ (d : ℝ) ^ 2
  · nlinarith
  push Not at hlarge
  set x : ℝ := (d : ℝ) ^ 2 / (m : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt_sq6 : x < √6 := (div_lt_iff₀ hmR).mpr hlarge
  have h10_lt_117 : √(10 : ℝ) - 2 < 1.17 := by
    have h1 : √(10 : ℝ) < 3.17 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.17)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  -- Extract values of `p` at `0, 1, 2, 3, ..., m`
  obtain ⟨hp0, hp1, hpI⟩ := layerAverage_values_exact (by omega) hg_fs hp
  -- Case 1: `p(3) < 3/8` gives `|p'''| ≥ 5/8` and applies the `k = 3` derivative ratio bound
  by_cases hp3 : p.eval 3 < 3 / 8
  · have hder3 : (5 / 8 : ℝ) ≤ intervalSupNorm (derivative^[3] p) 0 m :=
      (by linarith : (5 / 8 : ℝ) ≤ 1 - p.eval 3).trans (third_derivative_lower_bound hm4 hg_fs hp)
    have happ := exact_derivative_ratio_bound hpos (k := 3) (by omega) (d := d) le_rfl
      (by norm_num) hpI hder3
    rcases happ with hge | hrat
    · linarith
    · rw [oddDoubleFactorial_three] at hrat
      have hx_ineq : (1 - x ^ 2 / 6) * (75 / 32) < x ^ 3 := by
        convert hrat using 1; simp only [x]; norm_num; ring
      have hx_gt : (1.17 : ℝ) < x := by
        by_contra hle
        push Not at hle
        have h1 : x ^ 2 ≤ (1.17 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
        have h2 : x ^ 3 ≤ (1.17 : ℝ) ^ 3 := pow_le_pow_left₀ hx_nn hle 3
        nlinarith
      exact (le_div_iff₀ hmR).mp (h10_lt_117.trans hx_gt).le
  push Not at hp3
  -- Case 2: `∃ k ∈ [4, d]` with `1 / 2^(k - 2) ≤ |c k|`
  by_cases hex_k : ∃ k : ℕ, 4 ≤ k ∧ k ≤ d ∧ (1 : ℝ) / (2 : ℝ) ^ (k - 2) ≤ |c k|
  · obtain ⟨k, hk4, hkd, hck⟩ := hex_k
    -- Show `|c k| ≤ sup_{[0, m]} |p^{(k)}|` via truncating `hp_repr` + `k`-th Rolle on `{0,…,k}`
    have hder_k : |c k| ≤ intervalSupNorm (derivative^[k] p) 0 m := by
      let q : ℝ[X] := ∑ j ∈ range (k + 1), C (c j) * binomialBasisPoly j
      have hp_sub_q : p - q = ∑ j ∈ Finset.Ico (k + 1) (d + 1), C (c j) * binomialBasisPoly j := by
        have hsplit : range (d + 1) = range (k + 1) ∪ Finset.Ico (k + 1) (d + 1) := by
          ext j; simp only [mem_range, mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range (k + 1)) (Finset.Ico (k + 1) (d + 1)) :=
          disjoint_left.mpr fun j h1 h2 ↦ by
            have := mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
        rw [hp_repr, hsplit, Finset.sum_union hdisj]
        simp [q]
      have hqk : derivative^[k] q = C (c k) := by
        have hlin : ∀ (s : Finset ℕ) (r : ℕ),
            derivative^[r] (∑ j ∈ s, C (c j) * binomialBasisPoly j) =
              ∑ j ∈ s, C (c j) * derivative^[r] (binomialBasisPoly j) := by
          intro s r
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Function.iterate_succ_apply', ihr, derivative_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [derivative_C_mul, Function.iterate_succ_apply']
        rw [hlin, Finset.sum_range_succ,
          Finset.sum_eq_zero fun j hj ↦ by
            rw [iterate_derivative_binomialBasisPoly_of_lt (mem_range.mp hj), mul_zero],
          zero_add, iterate_derivative_binomialBasisPoly_self, mul_one]
      have hroot : ∀ i : Fin (k + 1), (p - q).eval (i.1 : ℝ) = 0 := by
        intro i
        rw [hp_sub_q, eval_finsetSum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : i.1 < j := lt_of_lt_of_le i.2 (Finset.mem_Ico.mp hj).1
        rw [eval_mul, eval_C, binomialBasisPoly_eval_of_lt hlt, mul_zero]
      let pts : Fin (k + 1) → ℝ := fun i ↦ (i.1 : ℝ)
      have hmono : StrictMono pts := fun i j hij ↦ by dsimp only [pts]; exact_mod_cast hij
      have hmem : ∀ i : Fin (k + 1), pts i ∈ Set.Icc (0 : ℝ) (k : ℝ) := fun i ↦
        ⟨Nat.cast_nonneg _, by dsimp only [pts]; exact_mod_cast Nat.le_of_lt_succ i.2⟩
      obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := k) (by omega)
        hmono hmem hroot
      have hlin_sub : derivative^[k] (p - q) = derivative^[k] p - derivative^[k] q := by
        have h : ∀ r : ℕ, derivative^[r] (p - q) = derivative^[r] p - derivative^[r] q := by
          intro r; induction r with
          | zero => rfl
          | succ r ih =>
            rw [Function.iterate_succ_apply', ih, derivative_sub, Function.iterate_succ_apply',
              Function.iterate_succ_apply']
        exact h k
      rw [hlin_sub, eval_sub, hqk, eval_C, sub_eq_zero] at hξ_root
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast (hkd.trans hd_le_m)
      have hle := abs_eval_le_intervalSupNorm (derivative^[k] p) (a := 0) (b := m)
        ⟨hξ_mem.1.le, hξ_mem.2.le.trans hkm⟩
      rwa [hξ_root] at hle
    have hder_k' : (1 : ℝ) / (2 : ℝ) ^ (k - 2) ≤ intervalSupNorm (derivative^[k] p) 0 m :=
      hck.trans hder_k
    have happ := exact_derivative_ratio_bound hpos (k := k) (by omega) (d := d) le_rfl
      (by positivity) hpI hder_k'
    rcases happ with hge | hrat
    · linarith
    · -- Split `k = 4` vs `k ≥ 5` (induction down to `k = 5` using `(2r + 1) / 4 > √6 > x`)
      by_cases hk4eq : k = 4
      · subst hk4eq
        rw [oddDoubleFactorial_four] at hrat
        have hx_ineq : (1 - x ^ 2 / 6) * (105 / 32) < x ^ 4 := by
          convert hrat using 1; simp only [x]; norm_num; ring
        have hx_gt : (1.17 : ℝ) < x := by
          by_contra hle; push Not at hle
          have h1 : x ^ 2 ≤ (1.17 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
          have h2 : x ^ 4 ≤ (1.17 : ℝ) ^ 4 := pow_le_pow_left₀ hx_nn hle 4
          nlinarith
        exact (le_div_iff₀ hmR).mp (h10_lt_117.trans hx_gt).le
      · have hk5 : 5 ≤ k := by omega
        -- Prove by induction on `k ≥ 5` that `(1 - x^2/6) * (945 / 128) < x^5`
        have hstep5 : ∀ r : ℕ, 5 ≤ r →
            (1 - x ^ 2 / 6) * ((oddDoubleFactorial r : ℝ) / (2 : ℝ) ^ (r - 1)) *
              ((1 : ℝ) / (2 : ℝ) ^ (r - 2)) < x ^ r →
            (1 - x ^ 2 / 6) * (945 / 128) < x ^ 5 := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base =>
            intro h
            rw [oddDoubleFactorial_five] at h
            convert h using 1; norm_num; ring
          | succ s hs ih =>
            intro h
            apply ih
            have h2s1 : (11 / 4 : ℝ) ≤ (2 * (s : ℝ) + 1) / 4 := by
              have hs5 : (5 : ℝ) ≤ s := by exact_mod_cast hs
              linarith
            have hx_lt_114 : x < 11 / 4 := by
              have : √(6 : ℝ) < 11 / 4 := by
                rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 4)]
                exact sqrt_lt_sqrt (by norm_num) (by norm_num)
              exact hx_lt_sq6.trans this
            have h1mx_pos : 0 < 1 - x ^ 2 / 6 := by
              have hsq : x ^ 2 < 6 := by
                have := sq_lt_sq' (by linarith [sqrt_nonneg 6]) hx_lt_sq6
                rwa [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at this
              linarith
            have hrew : (1 - x ^ 2 / 6) * ((oddDoubleFactorial (s + 1) : ℝ) / (2 : ℝ) ^ s) *
                ((1 : ℝ) / (2 : ℝ) ^ (s - 1)) =
                ((2 * (s : ℝ) + 1) / 4) * ((1 - x ^ 2 / 6) *
                  ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                  ((1 : ℝ) / (2 : ℝ) ^ (s - 2))) := by
              rw [oddDoubleFactorial_succ]
              have hp1 : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
                have : s = (s - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              have hp2 : (2 : ℝ) ^ (s - 1) = 2 * (2 : ℝ) ^ (s - 2) := by
                have : s - 1 = (s - 2) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              push_cast
              rw [hp1, hp2]
              ring
            have hsub1 : s + 1 - 1 = s := by omega
            have hsub2 : s + 1 - 2 = s - 1 := by omega
            rw [hsub1, hsub2, hrew] at h
            conv_rhs at h => rw [pow_succ']
            have hpos_A : 0 < (1 - x ^ 2 / 6) * ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                ((1 : ℝ) / (2 : ℝ) ^ (s - 2)) := by
              have : (0 : ℝ) < oddDoubleFactorial s := by exact_mod_cast oddDoubleFactorial_pos s
              positivity
            have hx_pos : 0 < x := by
              rcases eq_or_lt_of_le hx_nn with hx0 | hxpos
              · exfalso
                rw [← hx0, zero_mul] at h
                rw [← hx0] at hpos_A
                have : 0 < (2 * (s : ℝ) + 1) / 4 := by positivity
                nlinarith only [h, hpos_A, this]
              · exact hxpos
            by_contra hge
            push Not at hge
            have h1 : x * x ^ s < ((2 * (s : ℝ) + 1) / 4) *
                ((1 - x ^ 2 / 6) * ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                  ((1 : ℝ) / (2 : ℝ) ^ (s - 2))) := by
              calc x * x ^ s < ((2 * (s : ℝ) + 1) / 4) * x ^ s :=
                    mul_lt_mul_of_pos_right (hx_lt_114.trans_le h2s1) (pow_pos hx_pos s)
                _ ≤ ((2 * (s : ℝ) + 1) / 4) * ((1 - x ^ 2 / 6) *
                    ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                    ((1 : ℝ) / (2 : ℝ) ^ (s - 2))) :=
                    mul_le_mul_of_nonneg_left hge (by positivity)
            linarith only [h, h1]
        have hx5 := hstep5 k hk5 hrat
        have hx_gt : (1.17 : ℝ) < x := by
          by_contra hle; push Not at hle
          have h1 : x ^ 2 ≤ (1.17 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
          have h2 : x ^ 5 ≤ (1.17 : ℝ) ^ 5 := pow_le_pow_left₀ hx_nn hle 5
          nlinarith
        exact (le_div_iff₀ hmR).mp (h10_lt_117.trans hx_gt).le
  -- Case 3: `p(3) ≥ 3/8` AND `∀ k ∈ [4, d], |c k| < 1 / 2^(k - 2)` -> bound `p'(0) > 3/2`!
  push Not at hex_k
  -- First note `d ≥ 2` since `m ≥ 4` (if `d ≤ 1` then `p(2) = 2 > 1`)
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hev : ∀ t : ℝ, p.eval t = p.coeff 0 + p.coeff 1 * t := fun t ↦ by
      rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp [mul_comm]
    have hc0 : p.coeff 0 = 0 := by simpa [hev 0] using hp0
    have hc1 : p.coeff 1 = 1 := by simpa [hev 1, hc0] using hp1
    have hv2 : p.eval 2 = 2 := by rw [hev 2, hc0, hc1]; norm_num
    have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 (by omega)
    linarith [hp2.2]
  -- Evaluate `p(0), p(1), p(2), p(3)` in the binomial basis
  have heval_nat : ∀ j : ℕ, j ≤ d →
      p.eval (j : ℝ) = ∑ k ∈ range (j + 1), c k * (j.choose k : ℝ) := by
    intro j hj
    rw [hp_repr, eval_finsetSum]
    have hsplit : range (d + 1) = range (j + 1) ∪ Finset.Ico (j + 1) (d + 1) := by
      ext r; simp only [mem_range, mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range (j + 1)) (Finset.Ico (j + 1) (d + 1)) :=
      disjoint_left.mpr fun r h1 h2 ↦ by
        have := mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    have htail0 : ∑ r ∈ Finset.Ico (j + 1) (d + 1),
        (C (c r) * binomialBasisPoly r).eval (j : ℝ) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [eval_mul, eval_C, binomialBasisPoly_eval_of_lt (Finset.mem_Ico.mp hr).1, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, htail0, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [eval_mul, eval_C, binomialBasisPoly_eval_natCast]
  have hc0 : c 0 = 0 := by
    have := heval_nat 0 (Nat.zero_le d); simpa [hp0] using this.symm
  have hc1 : c 1 = 1 := by
    have := heval_nat 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, hc0, zero_add, hp1] at this
    exact this.symm
  have hc2 : c 2 ≤ -1 := by
    have := heval_nat 2 hd2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, Nat.cast_ofNat, mul_one, hc0, zero_add, hc1, one_mul] at this
    have hp2 : p.eval 2 ≤ 1 := by simpa using (hpI 2 (by omega)).2
    have h21 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    rw [h21] at this
    linarith
  -- Compute `p'(0) = ∑_{k=1}^d (-1)^(k+1) c_k / k`
  have hp'_zero : (derivative p).eval 0 =
      ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ (k + 1) * c k / (k : ℝ) := by
    rw [hp_repr, derivative_sum, eval_finsetSum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d),
      binomialBasisPoly_zero, mul_one, derivative_C, eval_zero, zero_add]
    have hico : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := by ext k; simp
    rw [hico]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [derivative_C_mul, eval_mul, eval_C,
      derivative_binomialBasisPoly_eval_zero (Finset.mem_Icc.mp hk).1]
    ring
  have hp'_gt : (3 / 2 : ℝ) < (derivative p).eval 0 := by
    by_cases hd3 : d = 2
    · -- If `d = 2`, then `p(3) = 3 c_1 + 3 c_2 ≤ 0`, contradicting `p(3) ≥ 3/8`!
      have hev3 : p.eval 3 = 3 * c 1 + 3 * c 2 := by
        rw [hp_repr, hd3, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [eval_mul, eval_C, hc0, zero_mul, zero_add, hc1, one_mul]
        have h1 : (binomialBasisPoly 1).eval (3 : ℝ) = 3 := by
          simpa using binomialBasisPoly_eval_natCast 1 3
        have h2 : (binomialBasisPoly 2).eval (3 : ℝ) = 3 := by
          simpa using binomialBasisPoly_eval_natCast 2 3
        rw [h1, h2]; ring
      linarith
    have hd3ge : 3 ≤ d := by omega
    have hc3 : 3 / 8 ≤ c 3 := by
      have := heval_nat 3 hd3ge
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, mul_one, hc0, zero_add, hc1, one_mul] at this
      have h31 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
      have h32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
      rw [h31, h32] at this
      linarith
    have hsplit : Finset.Icc 1 d = {1, 2, 3} ∪ Finset.Icc 4 d := by
      ext k; simp only [Finset.mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 d) :=
      disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [mem_insert, mem_singleton] at h1
        have := (Finset.mem_Icc.mp h2).1
        omega
    rw [hp'_zero, hsplit, Finset.sum_union hdisj]
    have h123 : ∑ k ∈ ({1, 2, 3} : Finset ℕ), (-1 : ℝ) ^ (k + 1) * c k / (k : ℝ) =
        c 1 - c 2 / 2 + c 3 / 3 := by
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have htail : -(∑ k ∈ Finset.Icc 4 d, (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2))) ≤
        ∑ k ∈ Finset.Icc 4 d, (-1 : ℝ) ^ (k + 1) * c k / (k : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk4 := (Finset.mem_Icc.mp hk).1
      have hkd := (Finset.mem_Icc.mp hk).2
      have hck := (hex_k k hk4 hkd).le
      have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have habs : |(-1 : ℝ) ^ (k + 1) * c k / (k : ℝ)| ≤
          (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hkR,
          div_le_iff₀ hkR]
        calc |c k| ≤ 1 / (2 : ℝ) ^ (k - 2) := hck
          _ = 1 / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) * (k : ℝ) := by field_simp [hkR.ne']
      linarith [(abs_le.mp habs).1]
    have hsum_lt := finset_sum_inv_mul_two_pow_lt_one_eighth d
    rw [h123]
    linarith
  have hder1 : (3 / 2 : ℝ) ≤ intervalSupNorm (derivative^[1] p) 0 m := by
    have hle := abs_eval_le_intervalSupNorm (derivative p) (a := 0) (b := m)
      (Set.left_mem_Icc.mpr hmR.le)
    simpa only [Function.iterate_one] using
      (hp'_gt.le.trans ((le_abs_self _).trans hle))
  have happ := exact_derivative_ratio_bound hpos (k := 1) le_rfl (d := d) le_rfl
    (by norm_num) hpI hder1
  rcases happ with hge | hrat
  · linarith
  · rw [oddDoubleFactorial_one] at hrat
    have hx_ineq : (1 - x ^ 2 / 6) * (3 / 2) < x := by simpa [x] using hrat
    have hsq : 10 < (x + 2) ^ 2 := by nlinarith
    have hx_ge : √10 - 2 ≤ x := by
      have : √10 ≤ x + 2 := by
        rw [← sqrt_sq (by linarith : 0 ≤ x + 2)]
        exact sqrt_le_sqrt hsq.le
      linarith
    exact (le_div_iff₀ hmR).mp hx_ge

/-! ### Consequences for sensitivity and decision tree complexity -/

/-- **Sensitivity vs. block sensitivity**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `bs(f) ≠ 1`,
`s(f)⁴ ≥ (√10 - 2) * bs(f)`, combining the exact-degree bound with `deg(f) ≤ s(f)²`. -/
theorem sensitivity_pow_four_ge_sqrt_ten_sub_two_mul_blockSensitivity {n : ℕ}
    (f : BooleanFunction n) (hbs : blockSensitivity f ≠ 1) :
    (√10 - 2 : ℝ) * (blockSensitivity f : ℝ) ≤ (sensitivity f : ℝ) ^ 4 := by
  have hmain := degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity f hbs
  have hhuang : (degree f : ℝ) ≤ (sensitivity f : ℝ) ^ 2 := by
    exact_mod_cast degree_le_sensitivity_sq f
  have hsq : (degree f : ℝ) ^ 2 ≤ (sensitivity f : ℝ) ^ 4 := by
    calc (degree f : ℝ) ^ 2 ≤ ((sensitivity f : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hhuang 2
      _ = (sensitivity f : ℝ) ^ 4 := by ring
  exact hmain.trans hsq

/-- **Exact polynomial degree vs. decision tree complexity**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `D(f) ≠ 1`,
`deg(f)³ ≥ (√10 - 2) * D(f)`, combining the exact-degree bound with `D(f) ≤ deg(f) * bs(f)`. -/
theorem degree_cube_ge_sqrt_ten_sub_two_mul_complexity {n : ℕ} (f : BooleanFunction n)
    (hD : complexity f ≠ 1) :
    (√10 - 2 : ℝ) * (complexity f : ℝ) ≤ (degree f : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos (complexity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  have hbs_ne1 : blockSensitivity f ≠ 1 := by
    intro h1
    have hle := complexity_le_blockSensitivity_pow_three f
    rw [h1] at hle
    omega
  have hmain := degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity f hbs_ne1
  have hmid : (complexity f : ℝ) ≤ (degree f : ℝ) * (blockSensitivity f : ℝ) := by
    exact_mod_cast complexity_le_degree_mul_blockSensitivity f
  have hsqrt_pos : (0 : ℝ) ≤ √10 - 2 := by
    have : (2 : ℝ) ≤ √10 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact sqrt_le_sqrt (by norm_num)
    linarith
  calc (√10 - 2 : ℝ) * (complexity f : ℝ)
      ≤ (√10 - 2 : ℝ) * ((degree f : ℝ) * (blockSensitivity f : ℝ)) :=
        mul_le_mul_of_nonneg_left hmid hsqrt_pos
    _ = (degree f : ℝ) * ((√10 - 2 : ℝ) * (blockSensitivity f : ℝ)) := by ring
    _ ≤ (degree f : ℝ) * (degree f : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    _ = (degree f : ℝ) ^ 3 := by ring

end CslibFrontier.Computability.QueryComplexity.ExactDegreeBlockSensitivity
