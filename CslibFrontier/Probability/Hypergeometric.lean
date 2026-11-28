module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.Concentration
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Distribution: Bernoulli-Sum Decomposition, Concentration, and Unimodality

This module develops basic properties of the hypergeometric distribution
`P_{k,m,r}(j) = C(m, j) C(k - m, r - j) / C(k, r)`:

## Main definitions

* `hypergeomProb`: the hypergeometric probability mass function `P_{k,m,r}(j)`.
* `bernoulliPMF`: the Bernoulli probability mass function on `Bool`.

## Main results

* `sum_hypergeomProb_eq_one`, `sum_mul_hypergeomProb`: normalization and expectation `m * r / k`.
* `hypergeomProb_eq_bernoulli_sum`: real-rootedness representation of `P_{k,m,r}` as the law of
  a sum of `r` independent Bernoulli random variables with total mean `m * r / k`.
* `hypergeomProb_lower_tail_le`, `hypergeomProb_upper_tail_le`, `hypergeom_concentration_lower`,
  `hypergeom_concentration_upper`, `hypergeom_concentration_central`: Hoeffding concentration
  bounds for the hypergeometric distribution.
* `hypergeomProb_succ_ge_iff`, `hypergeomProb_mono_of_le`, `hypergeomProb_anti_of_le`: exact
  unimodality characterization with threshold `(m * r + m + r - k - 1) / (k + 2)`.
* `choose_div_choose_add_ge`, `hypergeomProb_reflect_ge`, `hypergeomProb_symm_ge`: binomial
  telescoping and reflection lower bounds.
-/

public section

namespace CslibFrontier.Probability.Hypergeometric

open Cslib Cslib.BitString Finset Function Polynomial
open scoped BigOperators NNReal Polynomial

/-! ### Basic definitions and identities -/

/-- The hypergeometric probability `P_{k,m,r}(j) = C(m, j) C(k - m, r - j) / C(k, r)` for `j ≤ r`
and `0` for `j > r`. -/
@[expose] noncomputable def hypergeomProb (k m r j : ℕ) : ℝ :=
  if j ≤ r then ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) / (k.choose r : ℝ) else 0

theorem hypergeomProb_nonneg (k m r j : ℕ) : 0 ≤ hypergeomProb k m r j := by
  unfold hypergeomProb; split_ifs <;> positivity

theorem hypergeomProb_eq_zero_of_gt {k m r j : ℕ} (hj : r < j) : hypergeomProb k m r j = 0 := by
  simp [hypergeomProb, Nat.not_le.mpr hj]

theorem hypergeomProb_eq_zero_of_gt_m {k m r j : ℕ} (hj : m < j) :
    hypergeomProb k m r j = 0 := by
  unfold hypergeomProb
  split_ifs
  · simp [Nat.choose_eq_zero_of_lt hj]
  · rfl

theorem hypergeomProb_pos {k m r j : ℕ} (hr : r ≤ k) (hjm : j ≤ m) (hjr : j ≤ r)
    (hkm : r - j ≤ k - m) : 0 < hypergeomProb k m r j := by
  rw [hypergeomProb, ite_eq_left hjr]
  have h1 : 0 < m.choose j := Nat.choose_pos hjm
  have h2 : 0 < (k - m).choose (r - j) := Nat.choose_pos hkm
  have h3 : 0 < k.choose r := Nat.choose_pos hr
  positivity

theorem sum_hypergeomProb_eq_one {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k) :
    ∑ j ∈ range (r + 1), hypergeomProb k m r j = 1 := by
  have hpos : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hrew : ∑ j ∈ range (r + 1), hypergeomProb k m r j =
      (∑ j ∈ range (r + 1), ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ)) /
        (k.choose r : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hypergeomProb, hjr]
  rw [hrew, div_eq_one_iff_eq hpos.ne']
  norm_cast
  have hv := Nat.add_choose_eq m (k - m) r
  rw [Nat.add_sub_of_le hm, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ m.choose a * (k - m).choose b) r] at hv
  exact hv.symm

theorem sum_mul_hypergeomProb {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hr : r ≤ k) :
    ∑ j ∈ range (r + 1), (j : ℝ) * hypergeomProb k m r j = (m : ℝ) * (r : ℝ) / (k : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : ∑ j ∈ range (r + 1), (j : ℝ) * hypergeomProb k 0 r j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      cases j with
      | zero => simp
      | succ j => simp [hypergeomProb]
    simp [hzero]
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcr_pos : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hnum_nat :
      ∑ j ∈ range (r + 1), j * (m.choose j * (k - m).choose (r - j)) =
        m * (k - 1).choose (r - 1) := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    have hstep (j : ℕ) : (j + 1) * (m.choose (j + 1) * (k - m).choose (r - (j + 1))) =
        m * ((m - 1).choose j * (k - m).choose ((r - 1) - j)) := by
      have hc : m * (m - 1).choose j = (j + 1) * m.choose (j + 1) := by
        simpa [Nat.sub_add_cancel hm1, mul_comm] using Nat.add_one_mul_choose_eq (m - 1) j
      have hsub : r - (j + 1) = (r - 1) - j := by omega
      rw [hsub, ← mul_assoc, ← hc, mul_assoc]
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    have hv := Nat.add_choose_eq (m - 1) (k - m) (r - 1)
    have hadd : m - 1 + (k - m) = k - 1 := by omega
    rw [hadd, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (m - 1).choose a * (k - m).choose b) (r - 1),
      Nat.succ_eq_add_one, Nat.sub_add_cancel hr1] at hv
    exact hv.symm
  have hcr_id : k * (k - 1).choose (r - 1) = r * k.choose r := by
    have h1 := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
    rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel hr1] at h1
    linarith [h1]
  have hsum : ∑ j ∈ range (r + 1), (j : ℝ) * hypergeomProb k m r j =
      ((m * (k - 1).choose (r - 1) : ℕ) : ℝ) / (k.choose r : ℝ) := by
    have hrew : ∑ j ∈ range (r + 1), (j : ℝ) * hypergeomProb k m r j =
        (∑ j ∈ range (r + 1),
          ((j * (m.choose j * (k - m).choose (r - j)) : ℕ) : ℝ)) / (k.choose r : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hypergeomProb, ite_eq_left hjr, Nat.cast_mul, mul_div_assoc']
    rw [hrew]
    congr 1
    exact_mod_cast hnum_nat
  rw [hsum, div_eq_div_iff hcr_pos.ne' hk_pos.ne']
  have hcr_idR : (k : ℝ) * ((k - 1).choose (r - 1) : ℝ) = (r : ℝ) * (k.choose r : ℝ) := by
    exact_mod_cast hcr_id
  push_cast
  linear_combination (m : ℝ) * hcr_idR

/-! ### Real-rootedness preservation and Bernoulli-sum decomposition -/

/-- A real polynomial splits completely with all roots in `[a, b]`. -/
private def HasAllRootsIn (P : ℝ[X]) (a b : ℝ) : Prop :=
  P.roots.card = P.natDegree ∧ ∀ r ∈ P.roots, r ∈ Set.Icc a b

private theorem hasAllRootsIn_derivative {P : ℝ[X]} {a b : ℝ} (hP : P ≠ 0)
    (h : HasAllRootsIn P a b) : HasAllRootsIn P.derivative a b := by
  by_cases hd : P.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd
    simp [HasAllRootsIn]
  have hd_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hd
  have hderiv_ne : P.derivative ≠ 0 := by
    intro h0
    have hdeg := Polynomial.derivative_eq_zero.mp h0
    omega
  have hdeg_deriv : P.derivative.natDegree = P.natDegree - 1 := Polynomial.natDegree_derivative P
  let S : Finset ℝ := P.roots.toFinset
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hcard0 : S.card = 0 := by omega
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard0
    have hroots0 : P.roots = 0 := Multiset.toFinset_eq_empty.mp hS_empty
    have : P.natDegree = 0 := by rw [← h.1, hroots0]; simp
    omega
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have he_mem (i : Fin S.card) : e i ∈ P.roots :=
    Multiset.mem_toFinset.mp (S.orderEmbOfFin_mem rfl i)
  have he_root (i : Fin S.card) : P.eval (e i) = 0 := (Polynomial.mem_roots hP).mp (he_mem i)
  have he_Icc (i : Fin S.card) : e i ∈ Set.Icc a b := h.2 _ (he_mem i)
  have hrolle (i : Fin (S.card - 1)) :
      ∃ c ∈ Set.Ioo (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le S.card 1)⟩)
        (e ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩), P.derivative.eval c = 0 := by
    have hlt : e ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le S.card 1)⟩ <
        e ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
    have hcont : ContinuousOn (fun x ↦ P.eval x)
        (Set.Icc (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le S.card 1)⟩)
          (e ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (P.hasDerivAt x).continuousAt).continuousOn
    have heq : P.eval (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le S.card 1)⟩) =
        P.eval (e ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
      rw [he_root, he_root]
    obtain ⟨c, hcIoo, hcderiv⟩ := exists_deriv_eq_zero hlt hcont heq
    refine ⟨c, hcIoo, ?_⟩
    rwa [← (P.hasDerivAt c).deriv]
  choose c hcIoo hcroot using hrolle
  have hc_notMem_S (i : Fin (S.card - 1)) : c i ∉ S := by
    intro hmem
    have hrange : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S rfl
    have hmem' : c i ∈ Set.range e := hrange ▸ hmem
    obtain ⟨k, hk⟩ := hmem'
    have h1 : (⟨i.val, by omega⟩ : Fin S.card) < k := by
      have := (hcIoo i).1
      rw [← hk] at this
      exact e.lt_iff_lt.mp this
    have h2 : k < (⟨i.val + 1, by omega⟩ : Fin S.card) := by
      have := (hcIoo i).2
      rw [← hk] at this
      exact e.lt_iff_lt.mp this
    change i.val < k.val at h1
    change k.val < i.val + 1 at h2
    omega
  have hc_strictMono : StrictMono c := fun i j hij ↦ by
    have h1 : c i < e ⟨i.val + 1, by omega⟩ := (hcIoo i).2
    have h2 : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
      e.monotone (show i.val + 1 ≤ j.val by omega)
    have h3 : e ⟨j.val, by omega⟩ < c j := (hcIoo j).1
    exact lt_trans (lt_of_lt_of_le h1 h2) h3
  have hc_inj : Function.Injective c := hc_strictMono.injective
  let M1 : Multiset ℝ := ∑ r ∈ S, Multiset.replicate (P.rootMultiplicity r - 1) r
  let M2 : Multiset ℝ := (univ.image c).val
  let M : Multiset ℝ := M1 + M2
  have hM1_count (x : ℝ) : M1.count x = if x ∈ S then P.rootMultiplicity x - 1 else 0 := by
    simp only [M1, Multiset.count_sum', Multiset.count_replicate]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, Finset.sum_eq_single x]
      · simp
      · intro r _ hrx; simp [hrx]
      · intro hm; exact (hm hx).elim
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : r ≠ x := fun h ↦ hx (h ▸ hr)
      simp [hne]
  have hM2_count (x : ℝ) : M2.count x = if x ∈ univ.image c then 1 else 0 :=
    Multiset.count_eq_of_nodup (univ.image c).nodup
  have hM_le : M ≤ P.derivative.roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_add, hM1_count, hM2_count, Polynomial.count_roots]
    by_cases hxS : x ∈ S
    · have hxNotC : x ∉ univ.image c := by
        intro hxC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
        exact hc_notMem_S i hxS
      rw [ite_eq_left hxS, ite_eq_right hxNotC, add_zero]
      exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity P x
    · rw [ite_eq_right hxS, zero_add]
      by_cases hxC : x ∈ univ.image c
      · rw [ite_eq_left hxC]
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
        exact (Polynomial.rootMultiplicity_pos hderiv_ne).mpr (hcroot i)
      · rw [ite_eq_right hxC]; exact Nat.zero_le _
  have hM1_card : M1.card = P.natDegree - S.card := by
    have hsum1 : ∑ r ∈ S, (P.rootMultiplicity r - 1) + S.card =
        ∑ r ∈ S, P.rootMultiplicity r := by
      have : S.card = ∑ _r ∈ S, 1 := by simp
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrpos : 1 ≤ P.rootMultiplicity r := by
        have := Multiset.mem_toFinset.mp hr
        exact (Polynomial.rootMultiplicity_pos hP).mpr ((Polynomial.mem_roots hP).mp this)
      omega
    have hsum2 : ∑ r ∈ S, P.rootMultiplicity r = P.roots.card := by
      have hcount : ∀ r ∈ S, P.rootMultiplicity r = P.roots.count r := fun r _ ↦
        (Polynomial.count_roots P).symm
      rw [Finset.sum_congr rfl hcount]
      exact Multiset.toFinset_sum_count_eq P.roots
    have hcard : M1.card = ∑ r ∈ S, (P.rootMultiplicity r - 1) := by simp [M1]
    rw [hcard, h.1] at *
    omega
  have hM2_card : M2.card = S.card - 1 := by
    change (univ.image c).card = S.card - 1
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
  have hM_card : M.card = P.derivative.natDegree := by
    rw [Multiset.card_add, hM1_card, hM2_card, hdeg_deriv]
    have hSle : S.card ≤ P.natDegree := by
      rw [← h.1]
      exact Multiset.toFinset_card_le P.roots
    omega
  have hM_eq : M = P.derivative.roots :=
    Multiset.eq_of_le_of_card_le hM_le (hM_card ▸ Polynomial.card_roots' P.derivative)
  refine ⟨by rw [← hM_eq, hM_card], fun x hx ↦ ?_⟩
  rw [← hM_eq, Multiset.mem_add] at hx
  rcases hx with hx1 | hx2
  · have hxS : x ∈ S := by
      by_contra hnot
      have hc0 : M1.count x = 0 := by rw [hM1_count, ite_eq_right hnot]
      exact (Multiset.count_pos.mpr hx1).ne' hc0
    exact h.2 x (Multiset.mem_toFinset.mp hxS)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ univ.image c from hx2)
    have h1 := he_Icc ⟨i.val, by omega⟩
    have h2 := he_Icc ⟨i.val + 1, by omega⟩
    exact ⟨h1.1.trans (hcIoo i).1.le, (hcIoo i).2.le.trans h2.2⟩

private theorem hasAllRootsIn_iterate_derivative {P : ℝ[X]} {a b : ℝ}
    (h : HasAllRootsIn P a b) : ∀ t ≤ P.natDegree, HasAllRootsIn (derivative^[t] P) a b := by
  intro t ht
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have hPt_deg : (derivative^[t] P).natDegree = P.natDegree - t := by
      clear ih
      induction t with
      | zero => simp
      | succ s ihs =>
        rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ihs (by omega)]
        omega
    have hPt_ne : derivative^[t] P ≠ 0 := by
      intro h0
      have hdeg0 : (derivative^[t] P).natDegree = 0 := by rw [h0]; simp
      omega
    rw [Function.iterate_succ_apply']
    exact hasAllRootsIn_derivative hPt_ne (ih (by omega))

private theorem iterate_derivative_X_add_one_pow (d t : ℕ) :
    derivative^[t] ((X + 1 : ℝ[X]) ^ d) = C (Nat.descFactorial d t : ℝ) * (X + 1) ^ (d - t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hderiv_X1 : derivative (X + 1 : ℝ[X]) = 1 := by simp
    rw [hderiv_X1, mul_one]
    by_cases hlt : d ≤ t
    · have h0 : d - t = 0 := Nat.sub_eq_zero_of_le hlt
      simp [h0]
    · have hsub : d - t - 1 = d - (t + 1) := by omega
      have hdesc : Nat.descFactorial d (t + 1) = (d - t) * Nat.descFactorial d t := by
        rw [Nat.descFactorial_succ, mul_comm]
      rw [hsub, hdesc, Nat.cast_mul, Polynomial.C_mul]
      ring

private theorem iterate_derivative_hypergeomPoly {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k) :
    derivative^[k - r] ((X : ℝ[X]) ^ m * (X + 1) ^ (k - m)) =
      C ((k - r).factorial : ℝ) *
        ∑ j ∈ range (r + 1),
          C ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) * X ^ j * (X + 1) ^ (r - j) := by
  rw [Polynomial.iterate_derivative_mul]
  simp_rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, iterate_derivative_X_add_one_pow,
    nsmul_eq_mul]
  rw [Finset.mul_sum]
  have hzero_l : ∀ a ∈ range (k - r + 1), ¬(k - r - a ≤ m ∧ a ≤ k - m) →
      ((k - r).choose a : ℝ[X]) *
        (C (m.descFactorial (k - r - a) : ℝ) * X ^ (m - (k - r - a)) *
          (C ((k - m).descFactorial a : ℝ) * (X + 1) ^ (k - m - a))) = 0 := by
    intro a _ hnot
    push Not at hnot
    by_cases h1 : k - r - a ≤ m
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (hnot h1)]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h1)]
  have hzero_r : ∀ j ∈ range (r + 1), ¬(j ≤ m ∧ r - j ≤ k - m) →
      C ((k - r).factorial : ℝ) *
        (C ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) * X ^ j * (X + 1) ^ (r - j)) = 0 := by
    intro j _ hnot
    push Not at hnot
    by_cases h1 : j ≤ m
    · simp [Nat.choose_eq_zero_of_lt (hnot h1)]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h1)]
  conv_lhs =>
    rw [← Finset.sum_filter_of_ne (p := fun a ↦ k - r - a ≤ m ∧ a ≤ k - m)
      (fun a ha hne ↦ by by_contra hnot; exact hne (hzero_l a ha hnot))]
  conv_rhs =>
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ j ≤ m ∧ r - j ≤ k - m)
      (fun j hj hne ↦ by by_contra hnot; exact hne (hzero_r j hj hnot))]
  refine Finset.sum_nbij' (fun a ↦ m - (k - r - a)) (fun j ↦ k - m - (r - j))
    ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
  · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha; omega
  · intro j hj; simp only [mem_filter, mem_range] at hj; omega
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    set j := m - (k - r - a)
    have h1 : k - m - a = r - j := by omega
    have h2 : k - r - a = m - j := by omega
    have h3 : a = (k - m) - (r - j) := by omega
    have hcoeff_nat :
        (k - r).choose a * m.descFactorial (k - r - a) * (k - m).descFactorial a =
          (k - r).factorial * (m.choose j * (k - m).choose (r - j)) := by
      have hfac1 : m.descFactorial (m - j) * j.factorial = m.factorial := by
        have h' := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
        have h'' := Nat.descFactorial_eq_factorial_mul_choose m (m - j)
        rw [Nat.choose_symm (show j ≤ m by omega)] at h''
        nlinarith [Nat.factorial_pos (m - j), Nat.factorial_pos j]
      have hfac2 : (k - m).descFactorial ((k - m) - (r - j)) * (r - j).factorial =
          (k - m).factorial := by
        have h' := Nat.choose_mul_factorial_mul_factorial (show r - j ≤ k - m by omega)
        have h'' := Nat.descFactorial_eq_factorial_mul_choose (k - m) ((k - m) - (r - j))
        rw [Nat.choose_symm (show r - j ≤ k - m by omega)] at h''
        nlinarith [Nat.factorial_pos ((k - m) - (r - j)), Nat.factorial_pos (r - j)]
      have hc1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ k - r by omega)
      have hc2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
      have hc3 := Nat.choose_mul_factorial_mul_factorial (show r - j ≤ k - m by omega)
      have hpos : 0 < a.factorial * (k - r - a).factorial * j.factorial * (r - j).factorial := by
        positivity
      have hmul :
          ((k - r).choose a * m.descFactorial (k - r - a) * (k - m).descFactorial a) *
            (a.factorial * (k - r - a).factorial * j.factorial * (r - j).factorial) =
          ((k - r).factorial * (m.choose j * (k - m).choose (r - j))) *
            (a.factorial * (k - r - a).factorial * j.factorial * (r - j).factorial) := by
        calc ((k - r).choose a * m.descFactorial (k - r - a) * (k - m).descFactorial a) *
              (a.factorial * (k - r - a).factorial * j.factorial * (r - j).factorial)
            = ((k - r).choose a * a.factorial * (k - r - a).factorial) *
                (m.descFactorial (m - j) * j.factorial) *
                ((k - m).descFactorial ((k - m) - (r - j)) * (r - j).factorial) := by
              rw [h2, ← h3]; ring
          _ = (k - r).factorial * m.factorial * (k - m).factorial := by
              rw [hc1, hfac1, hfac2]
          _ = (k - r).factorial * (m.choose j * j.factorial * (m - j).factorial) *
                ((k - m).choose (r - j) * (r - j).factorial * ((k - m) - (r - j)).factorial) := by
              rw [hc2, hc3]
          _ = ((k - r).factorial * (m.choose j * (k - m).choose (r - j))) *
                (a.factorial * (k - r - a).factorial * j.factorial * (r - j).factorial) := by
              rw [← h2, ← h3]; ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    rw [h1]
    have hCnat : ((k - r).choose a : ℝ[X]) = C ((k - r).choose a : ℝ) :=
      (map_natCast C ((k - r).choose a)).symm
    rw [hCnat]
    have hcoeffR : ((k - r).choose a : ℝ) * (m.descFactorial (k - r - a) : ℝ) *
        ((k - m).descFactorial a : ℝ) =
        ((k - r).factorial : ℝ) * ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) := by
      exact_mod_cast hcoeff_nat
    calc C ((k - r).choose a : ℝ) *
          (C (m.descFactorial (k - r - a) : ℝ) * X ^ j *
            (C ((k - m).descFactorial a : ℝ) * (X + 1) ^ (r - j)))
        = C (((k - r).choose a : ℝ) * (m.descFactorial (k - r - a) : ℝ) *
            ((k - m).descFactorial a : ℝ)) * X ^ j * (X + 1) ^ (r - j) := by
          simp only [map_mul]; ring
      _ = C (((k - r).factorial : ℝ) * ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ)) *
            X ^ j * (X + 1) ^ (r - j) := by rw [hcoeffR]
      _ = C ((k - r).factorial : ℝ) *
            (C ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) * X ^ j * (X + 1) ^ (r - j)) := by
          simp only [map_mul]; ring

/-- Expanding `∏ i : Fin r, (C (1 - q i) + C (q i) * X)` by bit-string assignments. -/
private theorem prod_bernoulli_poly {r : ℕ} (q : Fin r → ℝ) :
    (∏ i : Fin r, (C (1 - q i) + C (q i) * X)) =
      ∑ b : BitString r, C (∏ i : Fin r, if b i then q i else 1 - q i) * X ^ weight b := by
  have hprod (s : Finset (Fin r)) :
      (∏ i ∈ s, (C (1 - q i) + C (q i) * X)) =
        ∑ S ∈ s.powerset, C (∏ i ∈ s, if i ∈ S then q i else 1 - q i) * X ^ S.card := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T)))]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert ha, ite_eq_right haS, map_mul]
        ring
      · rw [Finset.sum_image (fun T1 hT1 T2 hT2 heq ↦ by
          have ha1 : a ∉ T1 := fun h ↦ ha (Finset.mem_powerset.mp hT1 h)
          have ha2 : a ∉ T2 := fun h ↦ ha (Finset.mem_powerset.mp hT2 h)
          exact Finset.insert_erase_invOn.2.injOn ha1 ha2 heq)]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.prod_insert ha, ite_eq_left (Finset.mem_insert_self a T),
          Finset.card_insert_of_notMem haT, pow_succ, map_mul]
        have hcongr : ∏ i ∈ s, (if i ∈ insert a T then q i else 1 - q i) =
            ∏ i ∈ s, (if i ∈ T then q i else 1 - q i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hia]
        rw [hcongr]
        ring
  rw [hprod univ]
  let e : Finset (Fin r) ≃ BitString r :=
    { toFun := fun S i ↦ decide (i ∈ S)
      invFun := fun b ↦ univ.filter fun i ↦ b i = true
      left_inv := fun S ↦ by ext i; simp
      right_inv := fun b ↦ by funext i; simp }
  refine Finset.sum_equiv e (fun S ↦ by simp) fun S _ ↦ ?_
  have hw : weight (e S) = S.card := by simp [weight, e]
  rw [hw]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [e]

/-- Bernoulli distribution on `Bool` with success probability `q ≤ 1`. -/
noncomputable def bernoulliPMF (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (q : ENNReal) else 1 - (q : ENNReal)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hq))

theorem bernoulliPMF_apply (q : ℝ≥0) (hq : q ≤ 1) (b : Bool) :
    bernoulliPMF q hq b = if b then (q : ENNReal) else 1 - (q : ENNReal) := by
  simp [bernoulliPMF]

private theorem poly_eval_sum {ι : Type} (s : Finset ι) (f : ι → ℝ[X]) (y : ℝ) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem poly_coeff_sum {ι : Type} (s : Finset ι) (f : ι → ℝ[X]) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem poly_derivative_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ[X]) :
    (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * (f i).derivative := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm ((f a).derivative), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (notMem_erase i s |> fun _ ↦
      fun h ↦ ha (Finset.erase_subset i s h))]
    ring

/-- Independent Bernoulli-sum representation of the hypergeometric distribution: for
`1 ≤ k`, `m ≤ k`, and `r ≤ k`, there exist `q : Fin r → ℝ≥0` with `q i ≤ 1` and
`∑ i, q i = m * r / k` such that `P_{k,m,r}(j)` equals the probability that the sum of `r`
independent `Bernoulli(q_i)` random variables equals `j`. -/
theorem hypergeomProb_eq_bernoulli_sum {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hr : r ≤ k) :
    ∃ (q : Fin r → ℝ≥0) (hq : ∀ i, q i ≤ 1),
      (∑ i : Fin r, (q i : ℝ)) = (m : ℝ) * (r : ℝ) / (k : ℝ) ∧
      ∀ j : ℕ, hypergeomProb k m r j =
        ∑ b : BitString r,
          if weight b = j then
            (Cslib.Probability.PMF.pi (fun i ↦ bernoulliPMF (q i) (hq i)) b).toReal
          else 0 := by
  let H : ℝ[X] := X ^ m * (X + 1) ^ (k - m)
  have hH_monic : H.Monic :=
    (Polynomial.monic_X_pow m).mul ((Polynomial.monic_X_add_C (1 : ℝ)).pow (k - m))
  have hH_ne : H ≠ 0 := hH_monic.ne_zero
  have hH_deg : H.natDegree = k := by
    have h1 : ((X : ℝ[X]) ^ m).natDegree = m := Polynomial.natDegree_X_pow m
    have hX1 : (X + 1 : ℝ[X]) = X + C (1 : ℝ) := by simp
    have h2 : ((X + 1 : ℝ[X]) ^ (k - m)).natDegree = k - m := by
      rw [Polynomial.natDegree_pow, hX1, Polynomial.natDegree_X_add_C, mul_one]
    have hne2 : ((X + 1 : ℝ[X]) ^ (k - m)) ≠ 0 := by
      rw [hX1]; exact ((Polynomial.monic_X_add_C (1 : ℝ)).pow (k - m)).ne_zero
    rw [show H = X ^ m * (X + 1) ^ (k - m) from rfl,
      Polynomial.natDegree_mul (Polynomial.monic_X_pow m).ne_zero hne2, h1, h2]
    omega
  have hH_roots : HasAllRootsIn H (-1) 0 := by
    have hmul : H.roots = (X ^ m : ℝ[X]).roots + ((X + 1 : ℝ[X]) ^ (k - m)).roots :=
      Polynomial.roots_mul hH_ne
    have hr1 : (X ^ m : ℝ[X]).roots = Multiset.replicate m (0 : ℝ) := by
      rw [Polynomial.roots_X_pow, Multiset.nsmul_singleton]
    have hr2 : ((X + 1 : ℝ[X]) ^ (k - m)).roots = Multiset.replicate (k - m) (-1 : ℝ) := by
      have hX1 : (X + 1 : ℝ[X]) = X - C (-1 : ℝ) := by simp
      rw [Polynomial.roots_pow, hX1, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    refine ⟨?_, ?_⟩
    · rw [hmul, hr1, hr2, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
        hH_deg]
      omega
    · intro x hx
      rw [hmul, hr1, hr2, Multiset.mem_add] at hx
      rcases hx with hx | hx
      · rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨by norm_num, le_rfl⟩
      · rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨le_rfl, by norm_num⟩
  set Q : ℝ[X] := derivative^[k - r] H
  have hQ_roots : HasAllRootsIn Q (-1) 0 :=
    hasAllRootsIn_iterate_derivative hH_roots (k - r) (by omega)
  have hQ_deg : Q.natDegree = r := by
    have hiter : ∀ t ≤ k, (derivative^[t] H).natDegree = k - t := by
      intro t ht
      induction t with
      | zero => simpa using hH_deg
      | succ s ih =>
        rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ih (by omega)]
        omega
    have hQeq : Q.natDegree = k - (k - r) := hiter (k - r) (by omega)
    omega
  have hQ_lead : Q.leadingCoeff = ((k - r).factorial * k.choose r : ℕ) := by
    have hlead_deriv (p : ℝ[X]) (hp : 1 ≤ p.natDegree) :
        p.derivative.leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, Polynomial.coeff_derivative,
        Nat.sub_add_cancel hp, Nat.cast_sub hp, Nat.cast_one]
      simp only [sub_add_cancel, Polynomial.leadingCoeff, mul_comm]
    have hlead_iter : ∀ t ≤ k,
        (derivative^[t] H).leadingCoeff = (k.descFactorial t : ℝ) := by
      intro t ht
      induction t with
      | zero => simpa using hH_monic.leadingCoeff
      | succ s ih =>
        have hs_deg : (derivative^[s] H).natDegree = k - s := by
          have hiter : ∀ u ≤ k, (derivative^[u] H).natDegree = k - u := by
            intro u hu
            induction u with
            | zero => simpa using hH_deg
            | succ v ihv =>
              rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ihv (by omega)]
              omega
          exact hiter s (by omega)
        have hs_pos : 1 ≤ (derivative^[s] H).natDegree := by omega
        rw [Function.iterate_succ_apply', hlead_deriv _ hs_pos,
          ih (by omega), hs_deg, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rw [hlead_iter (k - r) (by omega)]
    have hfac := Nat.descFactorial_eq_factorial_mul_choose k (k - r)
    rw [Nat.choose_symm hr] at hfac
    exact_mod_cast hfac
  have hQ_factor : Q = C Q.leadingCoeff * (Q.roots.map fun a ↦ X - C a).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hQ_roots.1).symm
  have hcard_roots : Q.roots.card = r := hQ_roots.1.trans hQ_deg
  let L : List ℝ := Q.roots.toList
  have hL_len : L.length = r := by rw [Multiset.length_toList, hcard_roots]
  let ρ : Fin r → ℝ := fun i ↦ L.get (i.cast hL_len.symm)
  have hρ_mem (i : Fin r) : ρ i ∈ Q.roots :=
    Multiset.mem_toList.mp (List.get_mem L (i.cast hL_len.symm))
  have hρ_Icc (i : Fin r) : ρ i ∈ Set.Icc (-1 : ℝ) 0 := hQ_roots.2 _ (hρ_mem i)
  have hprod_roots : (Q.roots.map fun a ↦ X - C a).prod = ∏ i : Fin r, (X - C (ρ i)) := by
    have hprod_list (l : List ℝ[X]) : l.prod = ∏ i : Fin l.length, l.get i := by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons, ih]
        simpa using (Fin.prod_univ_succ fun i : Fin (t.length + 1) ↦ (a :: t).get i).symm
    have hmult : Q.roots = Multiset.ofList L := (Multiset.coe_toList Q.roots).symm
    rw [hmult, Multiset.map_coe, Multiset.prod_coe, hprod_list]
    refine Fintype.prod_equiv (finCongr (by simp [hL_len])) _ _ fun i ↦ ?_
    simp [ρ, finCongr]
  let qR : Fin r → ℝ := fun i ↦ 1 + ρ i
  have hqR_nonneg (i : Fin r) : 0 ≤ qR i := by linarith [(hρ_Icc i).1]
  have hqR_le_one (i : Fin r) : qR i ≤ 1 := by linarith [(hρ_Icc i).2]
  let q : Fin r → ℝ≥0 := fun i ↦ ⟨qR i, hqR_nonneg i⟩
  have hq : ∀ i, q i ≤ 1 := fun i ↦ by exact_mod_cast hqR_le_one i
  let P_hg : ℝ[X] := ∑ j ∈ range (r + 1), C (hypergeomProb k m r j) * X ^ j
  let P_bern : ℝ[X] := ∏ i : Fin r, (C (1 - qR i) + C (qR i) * X)
  have hpoly_eq : P_hg = P_bern := by
    have hinf : (Set.Iio (1 : ℝ)).Infinite := Set.Iio_infinite 1
    refine Polynomial.eq_of_infinite_eval_eq P_hg P_bern (hinf.mono fun u hu ↦ ?_)
    have h1u : 1 - u ≠ 0 := by linarith [Set.mem_Iio.mp hu]
    have hcr_pos : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
    have hfac_pos : (0 : ℝ) < ((k - r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hscale : ((k - r).factorial : ℝ) * (k.choose r : ℝ) ≠ 0 := by positivity
    set x : ℝ := u / (1 - u)
    have hx1 : x + 1 = 1 / (1 - u) := by simp only [x]; field_simp; ring
    have heval1 : (1 - u) ^ r * Q.eval x =
        ((k - r).factorial : ℝ) * (k.choose r : ℝ) * P_hg.eval u := by
      have hQ_leib : Q = C ((k - r).factorial : ℝ) *
          ∑ j ∈ range (r + 1),
            C ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) * X ^ j * (X + 1) ^ (r - j) :=
        iterate_derivative_hypergeomPoly hm hr
      rw [hQ_leib, Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_one, hx1]
      rw [show P_hg.eval u = ∑ j ∈ range (r + 1), hypergeomProb k m r j * u ^ j by
        simp only [P_hg, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (1 - u) ^ r * (x ^ j * (1 / (1 - u)) ^ (r - j)) = u ^ j := by
        simp only [x, div_pow, one_pow]
        have hsplit : (1 - u) ^ r = (1 - u) ^ j * (1 - u) ^ (r - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjr]
        rw [hsplit]
        field_simp [h1u]
      simp only [hypergeomProb, ite_eq_left hjr]
      have hrearr : (1 - u) ^ r * (((k - r).factorial : ℝ) *
          (((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) * x ^ j * (1 / (1 - u)) ^ (r - j))) =
          ((k - r).factorial : ℝ) * ((m.choose j * (k - m).choose (r - j) : ℕ) : ℝ) *
            ((1 - u) ^ r * (x ^ j * (1 / (1 - u)) ^ (r - j))) := by ring
      rw [hrearr, hpow]
      field_simp [hcr_pos.ne']
    have heval2 : (1 - u) ^ r * Q.eval x =
        ((k - r).factorial : ℝ) * (k.choose r : ℝ) * P_bern.eval u := by
      rw [hQ_factor, hprod_roots, hQ_lead, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, P_bern,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Nat.cast_mul]
      have hpow_prod : (1 - u) ^ r * ∏ i : Fin r, (x - ρ i) =
          ∏ i : Fin r, (1 - qR i + qR i * u) := by
        have h1 : (1 - u) ^ r = ∏ _i : Fin r, (1 - u) := by simp
        rw [h1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [x, qR]
        field_simp [h1u]
        ring
      calc (1 - u) ^ r * (((k - r).factorial : ℝ) * (k.choose r : ℝ) * ∏ i : Fin r, (x - ρ i))
          = ((k - r).factorial : ℝ) * (k.choose r : ℝ) *
              ((1 - u) ^ r * ∏ i : Fin r, (x - ρ i)) := by ring
        _ = ((k - r).factorial : ℝ) * (k.choose r : ℝ) *
              ∏ i : Fin r, (1 - qR i + qR i * u) := by rw [hpow_prod]
    exact mul_left_cancel₀ hscale (heval1.symm.trans heval2)
  have hprob (j : ℕ) :
      hypergeomProb k m r j =
        ∑ b : BitString r,
          if weight b = j then
            (Cslib.Probability.PMF.pi (fun i ↦ bernoulliPMF (q i) (hq i)) b).toReal
          else 0 := by
    have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff j) hpoly_eq
    have hlhs : P_hg.coeff j = hypergeomProb k m r j := by
      simp only [P_hg]
      rw [poly_coeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjr : j ≤ r
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr))).elim
      · rw [hypergeomProb_eq_zero_of_gt (Nat.lt_of_not_ge hjr)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : j ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [hne]
    have hrhs : P_bern.coeff j =
        ∑ b : BitString r,
          if weight b = j then
            (Cslib.Probability.PMF.pi (fun i ↦ bernoulliPMF (q i) (hq i)) b).toReal
          else 0 := by
      rw [show P_bern = _ from prod_bernoulli_poly qR, poly_coeff_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hw : weight b = j
      · rw [ite_eq_left hw.symm, ite_eq_left hw, mul_one, Cslib.Probability.PMF.pi_apply,
          ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [bernoulliPMF_apply]
        cases b i with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_sub_of_le
            (ENNReal.coe_le_one_iff.mpr (hq i)) ENNReal.one_ne_top, ENNReal.toReal_one]
          rfl
        | true =>
          simp only [↓reduceIte]
          rfl
      · rw [ite_eq_right (Ne.symm hw), ite_eq_right hw, mul_zero]
    rw [← hlhs, ← hrhs]
    exact hcoeff
  -- Differentiate `P_hg = P_bern` at `X = 1` to obtain `∑ i, q i = m * r / k`
  have hmean : ∑ i : Fin r, (q i : ℝ) = (m : ℝ) * (r : ℝ) / (k : ℝ) := by
    have hderiv_eq := congrArg (fun P : ℝ[X] ↦ P.derivative.eval 1) hpoly_eq
    have hlhs : P_hg.derivative.eval 1 = (m : ℝ) * (r : ℝ) / (k : ℝ) := by
      rw [← sum_mul_hypergeomProb hk hm hr]
      simp only [P_hg, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rw [poly_eval_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one]
      ring
    have hrhs : P_bern.derivative.eval 1 = ∑ i : Fin r, (q i : ℝ) := by
      simp only [P_bern]
      rw [poly_derivative_prod, poly_eval_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hfactor : ∀ l ∈ univ.erase i, (C (1 - qR l) + C (qR l) * X).eval 1 = 1 := fun l _ ↦ by
        simp
      rw [Finset.prod_eq_one hfactor, one_mul]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, zero_add, mul_one, Polynomial.eval_C]
      rfl
    rw [← hrhs, ← hderiv_eq, hlhs]
  exact ⟨q, hq, hmean, hprob⟩

/-! ### Hoeffding concentration bounds -/

private theorem hypergeom_event_eq_pi_outerMeasure {k m r : ℕ}
    {q : Fin r → ℝ≥0} {hq : ∀ i, q i ≤ 1}
    (hprob : ∀ j : ℕ, hypergeomProb k m r j =
      ∑ b : BitString r,
        if weight b = j then
          (Cslib.Probability.PMF.pi (fun i ↦ bernoulliPMF (q i) (hq i)) b).toReal
        else 0)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ j ∈ (range (r + 1)).filter P, hypergeomProb k m r j =
      ((Cslib.Probability.PMF.pi (fun i ↦ bernoulliPMF (q i) (hq i))).toOuterMeasure
        {b | P (weight b)}).toReal := by
  let p := fun i ↦ bernoulliPMF (q i) (hq i)
  have hmeas : ((Cslib.Probability.PMF.pi p).toOuterMeasure {b | P (weight b)}).toReal =
      ∑ b : BitString r, if P (weight b) then (Cslib.Probability.PMF.pi p b).toReal else 0 := by
    have hne_top : ∀ b : BitString r,
        {b | P (weight b)}.indicator (Cslib.Probability.PMF.pi p) b ≠ ⊤ := fun b ↦ by
      by_cases hb : P (weight b)
      · rw [Set.indicator_of_mem (show b ∈ {b | P (weight b)} from hb)]
        exact PMF.apply_ne_top _ _
      · rw [Set.indicator_of_notMem (show b ∉ {b | P (weight b)} from hb)]
        exact ENNReal.zero_ne_top
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun b _ ↦ hne_top b]
    refine Finset.sum_congr rfl fun b _ ↦ by
      by_cases hb : P (weight b) <;> simp [hb]
  rw [hmeas]
  simp_rw [hprob]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : P (weight b)
  · rw [ite_eq_left hb, Finset.sum_eq_single (weight b)]
    · simp [p]
    · intro j _ hne; simp [Ne.symm hne]
    · intro hm
      have hle : weight b ≤ r := by
        simpa [weight] using (Finset.card_le_univ (univ.filter fun i : Fin r ↦ b i = true))
      exact (hm (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hb⟩)).elim
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : weight b ≠ j := fun h ↦ hb (h ▸ (mem_filter.mp hj).2)
    simp [hne]

/-- General Hoeffding lower-tail inequality for the hypergeometric distribution (`P_{k,m,r}`). -/
theorem hypergeomProb_lower_tail_le {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    (hrk : r ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ (range (r + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (m : ℝ) * (r : ℝ) / (k : ℝ) - t),
        hypergeomProb k m r j ≤
      Real.exp (-2 * t ^ 2 / (r : ℝ)) := by
  obtain ⟨q, hq, hmean, hprob⟩ := hypergeomProb_eq_bernoulli_sum hk hm hrk
  let p : ∀ _ : Fin r, PMF Bool := fun i ↦ bernoulliPMF (q i) (hq i)
  let score : ∀ _ : Fin r, Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore_Icc : ∀ i b, b ∈ (p i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := fun _ b _ ↦ by
    cases b <;> simp [score]
  have hmean_score :
      ∑ i : Fin r, ∑ b : Bool, (p i b).toReal * score i b = (m : ℝ) * (r : ℝ) / (k : ℝ) := by
    rw [← hmean]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [p, score, bernoulliPMF_apply]
  have hscore_sum (b : BitString r) : ∑ i : Fin r, score i (b i) = (weight b : ℝ) := by
    simp [score, weight]
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub p score zero_le_one hscore_Icc ht
  simp only [Fintype.card_fin, one_pow, mul_one, hmean_score] at hhoeff
  have hE_eq : {outcome : BitString r |
      ∑ i : Fin r, score i (outcome i) ≤ (m : ℝ) * (r : ℝ) / (k : ℝ) - t} =
      {b : BitString r | (weight b : ℝ) ≤ (m : ℝ) * (r : ℝ) / (k : ℝ) - t} := by
    ext b; simp [hscore_sum]
  rw [hE_eq] at hhoeff
  rw [hypergeom_event_eq_pi_outerMeasure hprob
    (fun j : ℕ ↦ (j : ℝ) ≤ (m : ℝ) * (r : ℝ) / (k : ℝ) - t)]
  exact hhoeff

/-- General Hoeffding upper-tail inequality for the hypergeometric distribution (`P_{k,m,r}`). -/
theorem hypergeomProb_upper_tail_le {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    (hrk : r ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ (range (r + 1)).filter (fun j : ℕ ↦ (m : ℝ) * (r : ℝ) / (k : ℝ) + t ≤ (j : ℝ)),
        hypergeomProb k m r j ≤
      Real.exp (-2 * t ^ 2 / (r : ℝ)) := by
  obtain ⟨q, hq, hmean, hprob⟩ := hypergeomProb_eq_bernoulli_sum hk hm hrk
  let p : ∀ _ : Fin r, PMF Bool := fun i ↦ bernoulliPMF (q i) (hq i)
  let score : ∀ _ : Fin r, Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore_Icc : ∀ i b, b ∈ (p i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := fun _ b _ ↦ by
    cases b <;> simp [score]
  have hmean_score :
      ∑ i : Fin r, ∑ b : Bool, (p i b).toReal * score i b = (m : ℝ) * (r : ℝ) / (k : ℝ) := by
    rw [← hmean]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [p, score, bernoulliPMF_apply]
  have hscore_sum (b : BitString r) : ∑ i : Fin r, score i (b i) = (weight b : ℝ) := by
    simp [score, weight]
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add p score zero_le_one hscore_Icc ht
  simp only [Fintype.card_fin, one_pow, mul_one, hmean_score] at hhoeff
  have hE_eq : {outcome : BitString r |
      (m : ℝ) * (r : ℝ) / (k : ℝ) + t ≤ ∑ i : Fin r, score i (outcome i)} =
      {b : BitString r | (m : ℝ) * (r : ℝ) / (k : ℝ) + t ≤ (weight b : ℝ)} := by
    ext b; simp [hscore_sum]
  rw [hE_eq] at hhoeff
  rw [hypergeom_event_eq_pi_outerMeasure hprob
    (fun j : ℕ ↦ (m : ℝ) * (r : ℝ) / (k : ℝ) + t ≤ (j : ℝ))]
  exact hhoeff

/-- Lower-tail concentration: `∑_{j ≤ E - √r} P_{k,m,r}(j) ≤ e^{-2}`. -/
theorem hypergeom_concentration_lower {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hr : 1 ≤ r)
    (hrk : r ≤ k) :
    ∑ j ∈ (range (r + 1)).filter
        (fun j : ℕ ↦ (j : ℝ) ≤ (m : ℝ) * (r : ℝ) / (k : ℝ) - Real.sqrt r),
        hypergeomProb k m r j ≤
      Real.exp (-2) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h := hypergeomProb_lower_tail_le hk hm hrk (Real.sqrt_nonneg r)
  have hexp : -2 * Real.sqrt r ^ 2 / (r : ℝ) = -2 := by
    rw [Real.sq_sqrt hrpos.le]
    field_simp [hrpos.ne']
  rwa [hexp] at h

/-- Upper-tail concentration: `∑_{j ≥ E + √r} P_{k,m,r}(j) ≤ e^{-2}`. -/
theorem hypergeom_concentration_upper {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hr : 1 ≤ r)
    (hrk : r ≤ k) :
    ∑ j ∈ (range (r + 1)).filter
        (fun j : ℕ ↦ (m : ℝ) * (r : ℝ) / (k : ℝ) + Real.sqrt r ≤ (j : ℝ)),
        hypergeomProb k m r j ≤
      Real.exp (-2) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h := hypergeomProb_upper_tail_le hk hm hrk (Real.sqrt_nonneg r)
  have hexp : -2 * Real.sqrt r ^ 2 / (r : ℝ) = -2 := by
    rw [Real.sq_sqrt hrpos.le]
    field_simp [hrpos.ne']
  rwa [hexp] at h

/-- Central concentration bound: the hypergeometric probability mass inside
`(E - √r, E + √r)` is at least `1 - 2 e^{-2} ≥ 0.72`. -/
theorem hypergeom_concentration_central {k m r : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hr : 1 ≤ r)
    (hrk : r ≤ k) :
    (72 : ℝ) / 100 ≤
      ∑ j ∈ (range (r + 1)).filter
        (fun j : ℕ ↦ (m : ℝ) * (r : ℝ) / (k : ℝ) - Real.sqrt r < (j : ℝ) ∧
          (j : ℝ) < (m : ℝ) * (r : ℝ) / (k : ℝ) + Real.sqrt r),
        hypergeomProb k m r j := by
  set E : ℝ := (m : ℝ) * (r : ℝ) / (k : ℝ)
  set s := range (r + 1)
  set sL := s.filter fun j : ℕ ↦ (j : ℝ) ≤ E - Real.sqrt r
  set sR := s.filter fun j : ℕ ↦ E + Real.sqrt r ≤ (j : ℝ)
  set sM := s.filter fun j : ℕ ↦ E - Real.sqrt r < (j : ℝ) ∧ (j : ℝ) < E + Real.sqrt r
  have htot : ∑ j ∈ s, hypergeomProb k m r j = 1 := sum_hypergeomProb_eq_one hm hrk
  have hsub : ∑ j ∈ s, hypergeomProb k m r j ≤
      (∑ j ∈ sL, hypergeomProb k m r j) + (∑ j ∈ sM, hypergeomProb k m r j) +
        (∑ j ∈ sR, hypergeomProb k m r j) := by
    have hsplit1 : ∑ j ∈ s, hypergeomProb k m r j =
        (∑ j ∈ sL, hypergeomProb k m r j) +
          ∑ j ∈ s.filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ E - Real.sqrt r)), hypergeomProb k m r j :=
      (Finset.sum_filter_add_sum_filter_not s _ _).symm
    have hsplit2 :
        ∑ j ∈ s.filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ E - Real.sqrt r)), hypergeomProb k m r j ≤
          (∑ j ∈ sM, hypergeomProb k m r j) + (∑ j ∈ sR, hypergeomProb k m r j) := by
      have hsub' : s.filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ E - Real.sqrt r)) ⊆ sM ∪ sR := by
        intro j hj
        simp only [mem_filter, not_le] at hj
        simp only [mem_union, sM, sR, mem_filter]
        by_cases hlt : (j : ℝ) < E + Real.sqrt r
        · exact Or.inl ⟨hj.1, hj.2, hlt⟩
        · exact Or.inr ⟨hj.1, not_lt.mp hlt⟩
      have hunion : ∑ j ∈ sM ∪ sR, hypergeomProb k m r j ≤
          (∑ j ∈ sM, hypergeomProb k m r j) + (∑ j ∈ sR, hypergeomProb k m r j) := by
        have h1 := Finset.sum_union_inter (s₁ := sM) (s₂ := sR) (f := hypergeomProb k m r)
        have h2 : 0 ≤ ∑ j ∈ sM ∩ sR, hypergeomProb k m r j :=
          Finset.sum_nonneg fun j _ ↦ hypergeomProb_nonneg k m r j
        linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub'
        fun j _ _ ↦ hypergeomProb_nonneg k m r j).trans hunion
    linarith
  have hL := hypergeom_concentration_lower hk hm hr hrk
  have hR := hypergeom_concentration_upper hk hm hr hrk
  have hexp_lt : Real.exp (-2) ≤ (14 : ℝ) / 100 := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he2 : (2.7182818283 : ℝ) ^ 2 < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  linarith

/-! ### Exact unimodality -/

/-- Exact ratio identity for consecutive hypergeometric probabilities. -/
theorem hypergeomProb_succ_mul_eq {k m r j : ℕ} (hjr : j + 1 ≤ r) (hm : m ≤ k) (hr : r ≤ k) :
    hypergeomProb k m r (j + 1) * ((j + 1 : ℝ) * ((k + j + 1 - m - r : ℕ) : ℝ)) =
      hypergeomProb k m r j * (((m - j : ℕ) : ℝ) * ((r - j : ℕ) : ℝ)) := by
  have hjle : j ≤ r := by omega
  simp only [hypergeomProb, ite_eq_left hjr, ite_eq_left hjle]
  have hcr_pos : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  by_cases hjm : j < m
  · by_cases hkm : r - j ≤ k - m
    · have h1 : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) := by
        have := Nat.choose_succ_right_eq m j
        linarith
      have h2 : (k - m).choose (r - (j + 1)) * (k + j + 1 - m - r) =
          (k - m).choose (r - j) * (r - j) := by
        have hsub : r - j = (r - (j + 1)) + 1 := by omega
        have h3 := Nat.choose_succ_right_eq (k - m) (r - (j + 1))
        have hsub2 : k - m - (r - (j + 1)) = k + j + 1 - m - r := by omega
        rw [← hsub, hsub2] at h3
        linarith
      have hnat : (m.choose (j + 1) * (k - m).choose (r - (j + 1))) *
          ((j + 1) * (k + j + 1 - m - r)) =
          (m.choose j * (k - m).choose (r - j)) * ((m - j) * (r - j)) := by
        calc (m.choose (j + 1) * (k - m).choose (r - (j + 1))) * ((j + 1) * (k + j + 1 - m - r))
            = (m.choose (j + 1) * (j + 1)) *
                ((k - m).choose (r - (j + 1)) * (k + j + 1 - m - r)) := by ring
          _ = (m.choose j * (m - j)) * ((k - m).choose (r - j) * (r - j)) := by rw [h1, h2]
          _ = (m.choose j * (k - m).choose (r - j)) * ((m - j) * (r - j)) := by ring
      exact_mod_cast hnat
    · have hkm' : k - m < r - j := Nat.lt_of_not_ge hkm
      have h0r : (k - m).choose (r - j) = 0 := Nat.choose_eq_zero_of_lt hkm'
      by_cases hkm1 : k - m < r - (j + 1)
      · simp [h0r, Nat.choose_eq_zero_of_lt hkm1]
      · have heq : k + j + 1 - m - r = 0 := by omega
        simp [h0r, heq]
  · have hmj : m ≤ j := Nat.le_of_not_lt hjm
    have h0l : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0r : m - j = 0 := Nat.sub_eq_zero_of_le hmj
    simp [h0l, h0r]

/-- Exact monotonicity criterion: in the support
`r ≤ k - m + j + 1`, `j < m`, `j < r`, we have `P_{k,m,r}(j) ≤ P_{k,m,r}(j + 1)` if and only if
`j ≤ (m * r + m + r - k - 1) / (k + 2)`. -/
theorem hypergeomProb_succ_ge_iff {k m r j : ℕ} (hm : m ≤ k) (hr : r ≤ k) (hjm : j < m)
    (hjr : j < r) (hkm : r - j ≤ k - m) :
    hypergeomProb k m r j ≤ hypergeomProb k m r (j + 1) ↔
      (j : ℝ) ≤ ((m : ℝ) * (r : ℝ) + (m : ℝ) + (r : ℝ) - (k : ℝ) - 1) / ((k : ℝ) + 2) := by
  have hp : 0 < hypergeomProb k m r j := hypergeomProb_pos hr hjm.le hjr.le hkm
  have hcast1 : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm.le
  have hcast2 : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr.le
  have hcast3 : ((k + j + 1 - m - r : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  have hden : (0 : ℝ) < ((j : ℝ) + 1) * ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1) := by
    rw [← hcast3]
    have hpos_nat : 0 < k + j + 1 - m - r := by omega
    positivity
  have hrel := hypergeomProb_succ_mul_eq (show j + 1 ≤ r by omega) hm hr
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [hcast1, hcast2, hcast3] at hrel
  have hiff1 : hypergeomProb k m r j ≤ hypergeomProb k m r (j + 1) ↔
      ((j : ℝ) + 1) * ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1) ≤
        ((m : ℝ) - (j : ℝ)) * ((r : ℝ) - (j : ℝ)) := by
    constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_right hle hden.le
      rw [hrel] at hmul
      exact le_of_mul_le_mul_left hmul hp
    · intro hle
      have hmul : hypergeomProb k m r j * (((j : ℝ) + 1) *
          ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1)) ≤
          hypergeomProb k m r (j + 1) * (((j : ℝ) + 1) *
          ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1)) := by
        rw [hrel]
        exact mul_le_mul_of_nonneg_left hle hp.le
      exact le_of_mul_le_mul_right hmul hden
  rw [hiff1, le_div_iff₀ hk2]
  constructor <;> intro h <;> linarith

/-- Global unimodality of `hypergeomProb k m r`: nondecreasing on `j ≤ T` and nonincreasing on
`j ≥ T`, where `T = (m * r + m + r - k - 1) / (k + 2)`. -/
theorem hypergeomProb_mono_step {k m r j : ℕ} (hm : m ≤ k) (hr : r ≤ k) (hjr : j + 1 ≤ r)
    (hj : (j : ℝ) ≤ ((m : ℝ) * (r : ℝ) + (m : ℝ) + (r : ℝ) - (k : ℝ) - 1) / ((k : ℝ) + 2)) :
    hypergeomProb k m r j ≤ hypergeomProb k m r (j + 1) := by
  by_cases hjm : j < m
  · by_cases hkm : r - j ≤ k - m
    · exact (hypergeomProb_succ_ge_iff hm hr hjm (by omega) hkm).mpr hj
    · have h0 : hypergeomProb k m r j = 0 := by
        rw [hypergeomProb, ite_eq_left (by omega)]
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)]
      rw [h0]; exact hypergeomProb_nonneg k m r (j + 1)
  · have hmj : m ≤ j := Nat.le_of_not_lt hjm
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hmul := (le_div_iff₀ hk2).mp hj
    have hmjR : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
    have hrkR : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hr
    have hjmR : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hjr
    nlinarith

theorem hypergeomProb_anti_step {k m r j : ℕ} (hm : m ≤ k) (hr : r ≤ k)
    (hj : ((m : ℝ) * (r : ℝ) + (m : ℝ) + (r : ℝ) - (k : ℝ) - 1) / ((k : ℝ) + 2) ≤ (j : ℝ)) :
    hypergeomProb k m r (j + 1) ≤ hypergeomProb k m r j := by
  by_cases hjr : j + 1 ≤ r
  · by_cases hjm : j < m
    · by_cases hkm : r - j ≤ k - m
      · have hrel := hypergeomProb_succ_mul_eq hjr hm hr
        have hp : 0 ≤ hypergeomProb k m r j := hypergeomProb_nonneg k m r j
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hcast1 : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm.le
        have hcast2 : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
        have hcast3 : ((k + j + 1 - m - r : ℕ) : ℝ) =
            (k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
            Nat.cast_one]
          ring
        have hden : (0 : ℝ) < ((j : ℝ) + 1) * ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1) := by
          rw [← hcast3]
          have hpos_nat : 0 < k + j + 1 - m - r := by omega
          positivity
        rw [hcast1, hcast2, hcast3] at hrel
        have hmul_le : ((m : ℝ) - (j : ℝ)) * ((r : ℝ) - (j : ℝ)) ≤
            ((j : ℝ) + 1) * ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1) := by
          have := (div_le_iff₀ hk2).mp hj; linarith
        have hle' : hypergeomProb k m r (j + 1) * (((j : ℝ) + 1) *
            ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1)) ≤
            hypergeomProb k m r j * (((j : ℝ) + 1) *
            ((k : ℝ) - (m : ℝ) - (r : ℝ) + (j : ℝ) + 1)) := by
          rw [hrel]
          exact mul_le_mul_of_nonneg_left hmul_le hp
        exact le_of_mul_le_mul_right hle' hden
      · have hkm' : k - m < r - j := Nat.lt_of_not_ge hkm
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        by_cases hkm1 : k - m < r - (j + 1)
        · have h0 : hypergeomProb k m r (j + 1) = 0 := by
            rw [hypergeomProb, ite_eq_left hjr]
            simp [Nat.choose_eq_zero_of_lt hkm1]
          rw [h0]; exact hypergeomProb_nonneg k m r j
        · -- Here `r - j = k - m + 1`, so `j = m + r - k - 1`, contradicting `hj`!
          have heq : k + j + 1 = m + r := by omega
          have hmul := (div_le_iff₀ hk2).mp hj
          have hjmR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
          have hjrR : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hjr
          have heqR : (k : ℝ) + (j : ℝ) + 1 = (m : ℝ) + (r : ℝ) := by exact_mod_cast heq
          nlinarith
    · have h0 : hypergeomProb k m r (j + 1) = 0 :=
        hypergeomProb_eq_zero_of_gt_m (by omega)
      rw [h0]; exact hypergeomProb_nonneg k m r j
  · rw [hypergeomProb_eq_zero_of_gt (by omega)]
    exact hypergeomProb_nonneg k m r j

theorem hypergeomProb_mono_of_le {k m r a b : ℕ} (hm : m ≤ k) (hr : r ≤ k) (hab : a ≤ b)
    (hbr : b ≤ r)
    (hb : ((b : ℝ) - 1) ≤
      ((m : ℝ) * (r : ℝ) + (m : ℝ) + (r : ℝ) - (k : ℝ) - 1) / ((k : ℝ) + 2)) :
    hypergeomProb k m r a ≤ hypergeomProb k m r b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hstep := hypergeomProb_mono_step hm hr hbr (by push_cast at hb ⊢; linarith)
      exact (ih (Nat.lt_succ_iff.mp hlt) (by omega) (by push_cast at hb ⊢; linarith)).trans hstep

theorem hypergeomProb_anti_of_le {k m r a b : ℕ} (hm : m ≤ k) (hr : r ≤ k) (hab : a ≤ b)
    (ha : ((m : ℝ) * (r : ℝ) + (m : ℝ) + (r : ℝ) - (k : ℝ) - 1) / ((k : ℝ) + 2) ≤ (a : ℝ)) :
    hypergeomProb k m r b ≤ hypergeomProb k m r a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hstep := hypergeomProb_anti_step hm hr (ha.trans (Nat.cast_le.mpr hab'))
      exact hstep.trans (ih hab')

/-! ### Reflection symmetry bounds -/

/-- Elementary exponential bound: `exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos1 : 0 < 1 + 2 * x := by linarith
  have hpos2 : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hinv : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    exact inv_anti₀ hpos1 h1
  have h2 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀' hpos1]
    nlinarith
  exact hinv.trans h2

/-- Telescoping lower bound on `C(N, a) / C(N, a + d)`. -/
theorem choose_div_choose_add_ge {N a d : ℕ} (ha : a + d ≤ N) :
    (((a : ℝ) / (N - a : ℝ)) ^ d) * (N.choose (a + d) : ℝ) ≤ (N.choose a : ℝ) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero =>
      rw [pow_one]
      have hN_sub : (0 : ℝ) < (N - a : ℝ) := by
        have : (a : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hchoose_step : (N.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
          (N.choose a : ℝ) * ((N - a : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq N a
      rw [Nat.cast_sub (by omega)] at hchoose_step
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_sub]
      have ha_le : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (a : ℝ) * (N.choose (a + 1) : ℝ)
          ≤ ((a + 1 : ℕ) : ℝ) * (N.choose (a + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg _)
        _ = (N.choose a : ℝ) * ((N : ℝ) - (a : ℝ)) := by linarith
    | succ d' =>
      have ha1 : a + 1 + (d' + 1) ≤ N := by omega
      have hstep := ih ha1
      have hN_sub : (0 : ℝ) < (N - a : ℝ) := by
        have : (a : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hN_sub1 : (0 : ℝ) < (N - (a + 1 : ℕ) : ℝ) := by
        have : ((a + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hratio : (a : ℝ) / (N - a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / (N - (a + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hN_sub hN_sub1]
        push_cast; nlinarith
      have hpow : ((a : ℝ) / (N - a : ℝ)) ^ (d' + 1) ≤
          (((a + 1 : ℕ) : ℝ) / (N - (a + 1 : ℕ) : ℝ)) ^ (d' + 1) :=
        pow_le_pow_left₀ (by positivity) hratio (d' + 1)
      have hchoose_step : (N.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) =
          (N.choose a : ℝ) * ((N - a : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq N a
      rw [Nat.cast_sub (by omega)] at hchoose_step
      have h1step : ((a : ℝ) / (N - a : ℝ)) * (N.choose (a + 1) : ℝ) ≤ (N.choose a : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hN_sub]
        have ha_le : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc (a : ℝ) * (N.choose (a + 1) : ℝ)
            ≤ ((a + 1 : ℕ) : ℝ) * (N.choose (a + 1) : ℝ) :=
              mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg _)
          _ = (N.choose a : ℝ) * ((N : ℝ) - (a : ℝ)) := by linarith
      have hadd : a + (d' + 1 + 1) = a + 1 + (d' + 1) := by omega
      rw [hadd, pow_succ', mul_assoc]
      calc ((a : ℝ) / (N - a : ℝ)) *
            (((a : ℝ) / (N - a : ℝ)) ^ (d' + 1) * (N.choose (a + 1 + (d' + 1)) : ℝ))
          ≤ ((a : ℝ) / (N - a : ℝ)) *
              ((((a + 1 : ℕ) : ℝ) / (N - (a + 1 : ℕ) : ℝ)) ^ (d' + 1) *
                (N.choose (a + 1 + (d' + 1)) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) (by positivity)
        _ ≤ ((a : ℝ) / (N - a : ℝ)) * (N.choose (a + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ (N.choose a : ℝ) := h1step

/-- Exact reflection lower bound: for `i ≤ m / 2`, `m - i ≤ r`, and `r - i ≤ k - m`,
`P_{k,m,r}(m - i) ≥ ((r - (m - i)) / (k - r - i))^(m - 2i) * P_{k,m,r}(i)`. -/
theorem hypergeomProb_reflect_ge {k m r i : ℕ} (hm : m ≤ k) (hi : 2 * i ≤ m)
    (hmr : m - i ≤ r) (hkm : r - i ≤ k - m) :
    (((r - (m - i) : ℕ) : ℝ) / ((k - r - i : ℕ) : ℝ)) ^ (m - 2 * i) * hypergeomProb k m r i ≤
      hypergeomProb k m r (m - i) := by
  have hir : i ≤ r := by omega
  simp only [hypergeomProb, ite_eq_left hmr, ite_eq_left hir]
  have hcr_nonneg : (0 : ℝ) ≤ (k.choose r : ℝ) := Nat.cast_nonneg _
  rw [Nat.choose_symm (show i ≤ m by omega)]
  have hsub1 : r - (m - i) + (m - 2 * i) = r - i := by omega
  have hsub2 : k - m - (r - (m - i)) = k - r - i := by omega
  have htel := choose_div_choose_add_ge (N := k - m) (a := r - (m - i)) (d := m - 2 * i)
    (by omega)
  rw [hsub1] at htel
  have hden_eq : ((k - m : ℕ) : ℝ) - ((r - (m - i) : ℕ) : ℝ) = ((k - r - i : ℕ) : ℝ) := by
    rw [← Nat.cast_sub (by omega), hsub2]
  rw [hden_eq] at htel
  simp only [Nat.cast_mul]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hcr_nonneg
  calc (((r - (m - i) : ℕ) : ℝ) / ((k - r - i : ℕ) : ℝ)) ^ (m - 2 * i) *
        ((m.choose i : ℝ) * ((k - m).choose (r - i) : ℝ))
      = (m.choose i : ℝ) *
          ((((r - (m - i) : ℕ) : ℝ) / ((k - r - i : ℕ) : ℝ)) ^ (m - 2 * i) *
            ((k - m).choose (r - i) : ℝ)) := by ring
    _ ≤ (m.choose i : ℝ) * ((k - m).choose (r - (m - i)) : ℝ) :=
        mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg _)

/-- Exact symmetric ratio bound around `m / 2` (works for both even and odd `m`):
`P_{k,m,r}(m/2 + j) ≥ ((r - m/2 - j) / (k - m/2 - r + j))^(2j) * P_{k,m,r}(m/2 - j)`. -/
theorem hypergeomProb_symm_ge {k m r j : ℕ} (hj1 : j ≤ m / 2)
    (hj2 : m / 2 + j ≤ r) (hkm : r - (m / 2 - j) ≤ k - m) :
    (((r - m / 2 - j : ℕ) : ℝ) / ((k - m - (r - m / 2 - j) : ℕ) : ℝ)) ^ (2 * j) *
        hypergeomProb k m r (m / 2 - j) ≤
      hypergeomProb k m r (m / 2 + j) := by
  have hir : m / 2 - j ≤ r := by omega
  simp only [hypergeomProb, ite_eq_left hj2, ite_eq_left hir]
  have hcr_nonneg : (0 : ℝ) ≤ (k.choose r : ℝ) := Nat.cast_nonneg _
  have hchoose_m : m.choose (m / 2 - j) ≤ m.choose (m / 2 + j) := by
    by_cases heven : m % 2 = 0
    · have heq : m - (m / 2 - j) = m / 2 + j := by omega
      rw [← heq, Nat.choose_symm (by omega)]
    · have heq : m - (m / 2 - j) = m / 2 + j + 1 := by omega
      have hsymm := Nat.choose_symm (n := m) (k := m / 2 - j) (by omega)
      rw [heq] at hsymm
      rw [← hsymm]
      have hstep := Nat.choose_succ_right_eq m (m / 2 + j)
      have hle : m - (m / 2 + j) ≤ m / 2 + j + 1 := by omega
      have hpos : 0 < m / 2 + j + 1 := by omega
      nlinarith
  have hsub1 : r - m / 2 - j + 2 * j = r - (m / 2 - j) := by omega
  have hsub2 : r - (m / 2 + j) = r - m / 2 - j := by omega
  have htel := choose_div_choose_add_ge (N := k - m) (a := r - m / 2 - j) (d := 2 * j)
    (by omega)
  rw [hsub1] at htel
  have hden_eq : ((k - m : ℕ) : ℝ) - ((r - m / 2 - j : ℕ) : ℝ) =
      ((k - m - (r - m / 2 - j) : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
  rw [hden_eq] at htel
  rw [hsub2]
  simp only [Nat.cast_mul]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hcr_nonneg
  calc (((r - m / 2 - j : ℕ) : ℝ) / ((k - m - (r - m / 2 - j) : ℕ) : ℝ)) ^ (2 * j) *
        ((m.choose (m / 2 - j) : ℝ) * ((k - m).choose (r - (m / 2 - j)) : ℝ))
      = (m.choose (m / 2 - j) : ℝ) *
          ((((r - m / 2 - j : ℕ) : ℝ) / ((k - m - (r - m / 2 - j) : ℕ) : ℝ)) ^ (2 * j) *
            ((k - m).choose (r - (m / 2 - j)) : ℝ)) := by ring
    _ ≤ (m.choose (m / 2 + j) : ℝ) * ((k - m).choose (r - m / 2 - j) : ℝ) :=
        mul_le_mul (Nat.cast_le.mpr hchoose_m) htel (by positivity) (Nat.cast_nonneg _)

end CslibFrontier.Probability.Hypergeometric
