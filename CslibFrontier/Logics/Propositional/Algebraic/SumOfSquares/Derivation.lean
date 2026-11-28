module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Degree-bounded sum-of-squares derivations over the reals

This module formalizes degree-bounded real sum-of-squares (SOS) polynomials and the SOS
derivation proof system over sets of polynomial inequality and equality constraints, together
with foundational algebraic certificates and a bridge to Positivstellensatz refutations.

A real multivariate polynomial `p : MvPolynomial σ ℝ` is a degree-`k` sum of squares
(`IsPolySOS k p`) if it can be written as a finite sum `∑ s_i ^ 2` with `2 * deg(s_i) ≤ k` for
every summand. Over `ℝ`, no leading-degree cancellation can occur in a sum of squares
(`two_mul_totalDegree_le_sum_sq`), so this is equivalent to being a sum of squares with
`p.totalDegree ≤ k` (`isPolySOS_iff_exists_sum_sq_and_totalDegree_le`).

Given inequality constraints `I` (`q ≥ 0` for `q ∈ I`) and equality constraints `E`
(`r = 0` for `r ∈ E`), a degree-`k` SOS derivation `SOSProves I E k p` expresses
`p = u₀ + ∑ u_i q_i + ∑ v_j r_j` where `u₀` and each `u_i` are sums of squares, `q_i ∈ I`,
`r_j ∈ E`, and every summand has total degree at most `k`. A degree-`k` refutation
`SOSRefutes I E k` is a degree-`k` derivation of `-1 ≥ 0`; every such refutation translates into
a degree-`k` Positivstellensatz refutation `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree I E k`
(`SOSRefutes.toPsatz`) and rules out common real solutions (`SOSRefutes.not_exists_eval`).

In addition, this module proves the classical real univariate and bivariate homogeneous SOS
characterizations (`isPolySOS_univariate_of_nonneg`, `isPolySOS_bivariate_homogeneous_of_nonneg`),
degree-`k` SOS monotonicity for powers of affine forms (`sosProves_powers_of_linear`), and the
degree-`2k` SOS midpoint convexity inequality (`isPolySOS_evenPow_midpoint`).

## Main definitions

* `SumOfSquares.IsPolySOS`: degree-`k` real sum-of-squares polynomials.
* `SumOfSquares.SOSProves`: degree-`k` SOS derivations from inequality constraints `I` and
  equality constraints `E`.
* `SumOfSquares.SOSRefutes`: degree-`k` SOS refutations (`SOSProves I E k (-1)`).

## Main results

* `SumOfSquares.two_mul_totalDegree_le_sum_sq`: absence of leading-degree cancellation in sums
  of squares over `ℝ`.
* `SumOfSquares.SOSRefutes.toPsatz`: translation from `SOSRefutes` to
  `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree`.
* `SumOfSquares.isPolySOS_univariate_of_nonneg`: every pointwise nonnegative univariate real
  polynomial is a sum of two squares of bounded degree.
* `SumOfSquares.isPolySOS_bivariate_homogeneous_of_nonneg`: every pointwise nonnegative
  homogeneous bivariate real polynomial is a sum of squares of bounded degree.
* `SumOfSquares.sosProves_powers_of_linear`: degree-`k` SOS derivation of `q ^ k - c ^ k ≥ 0`
  from `q - c ≥ 0` for `c ≥ 0` and affine `q`.
* `SumOfSquares.isPolySOS_evenPow_midpoint`: degree-`2k` SOS certificate for
  `((x + y) / 2) ^ (2k) ≤ (x ^ (2k) + y ^ (2k)) / 2`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

open Finset MvPolynomial
open scoped BigOperators

section Core

variable {σ τ : Type*}

/-- A multivariate real polynomial `p` is a degree-`k` sum of squares (`IsPolySOS k p`) if it
equals a finite sum of squares `∑ s_i ^ 2` with `2 * deg(s_i) ≤ k` for every `s_i`.
Over `ℝ`, this is equivalent to `p` being a sum of squares with `totalDegree p ≤ k`
(`isPolySOS_iff_exists_sum_sq_and_totalDegree_le`). -/
def IsPolySOS (k : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ l : List (MvPolynomial σ ℝ), p = (l.map fun s ↦ s ^ 2).sum ∧ ∀ s ∈ l, 2 * s.totalDegree ≤ k

/-- The maximum total degree of a list of polynomials. -/
private def listMaxDeg (l : List (MvPolynomial σ ℝ)) : ℕ :=
  l.foldr (fun s m ↦ max s.totalDegree m) 0

private lemma totalDegree_le_listMaxDeg {l : List (MvPolynomial σ ℝ)} {s : MvPolynomial σ ℝ}
    (hs : s ∈ l) : s.totalDegree ≤ listMaxDeg l := by
  induction l with
  | nil => simp at hs
  | cons a t ih =>
    simp only [listMaxDeg, List.foldr_cons]
    rcases List.mem_cons.mp hs with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma exists_mem_totalDegree_eq_listMaxDeg {l : List (MvPolynomial σ ℝ)}
    (hl : 0 < listMaxDeg l) : ∃ s ∈ l, s.totalDegree = listMaxDeg l := by
  induction l with
  | nil => simp [listMaxDeg] at hl
  | cons a t ih =>
    have hfold : listMaxDeg (a :: t) = max a.totalDegree (listMaxDeg t) := rfl
    rw [hfold] at hl ⊢
    by_cases h : a.totalDegree ≤ listMaxDeg t
    · rw [max_eq_right h] at hl ⊢
      obtain ⟨s, hs, hdeg⟩ := ih hl
      exact ⟨s, List.mem_cons_of_mem a hs, hdeg⟩
    · have hlt : listMaxDeg t < a.totalDegree := not_le.mp h
      rw [max_eq_left hlt.le]
      exact ⟨a, List.mem_cons_self .., rfl⟩

private lemma homogeneousComponent_sq_top {s : MvPolynomial σ ℝ} {d : ℕ}
    (hs : s.totalDegree ≤ d) :
    homogeneousComponent (2 * d) (s ^ 2) = (homogeneousComponent d s) ^ 2 := by
  classical
  ext m
  rw [coeff_homogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hm : m.degree = 2 * d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    obtain ⟨a, b⟩ := ab
    dsimp only
    have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
    by_cases hca : s.coeff a = 0
    · rw [hca, zero_mul, coeff_homogeneousComponent, hca, ite_self, zero_mul]
    · by_cases hcb : s.coeff b = 0
      · rw [hcb, mul_zero, coeff_homogeneousComponent, coeff_homogeneousComponent, hcb, ite_self,
          mul_zero]
      · have ha' : a.degree ≤ d := (le_totalDegree (mem_support_iff.mpr hca)).trans hs
        have hb' : b.degree ≤ d := (le_totalDegree (mem_support_iff.mpr hcb)).trans hs
        have hsum : a.degree + b.degree = 2 * d := by
          rw [← map_add, hab_eq, hm]
        have ha_eq : a.degree = d := by omega
        have hb_eq : b.degree = d := by omega
        rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
          ite_eq_left_iff.mpr fun h ↦ absurd ha_eq h, ite_eq_left_iff.mpr fun h ↦ absurd hb_eq h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    symm
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    obtain ⟨a, b⟩ := ab
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with ha hb
    · exfalso
      have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
      have hsum : (a + b).degree = a.degree + b.degree := map_add Finsupp.degree a b
      rw [hab_eq, ha, hb] at hsum
      omega
    · simp
    · simp
    · simp

private lemma list_le_sum_of_mem_nonneg {L : List ℝ} {a : ℝ} (ha : a ∈ L)
    (hnn : ∀ r ∈ L, 0 ≤ r) : a ≤ L.sum := by
  induction L with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have ht_nn : 0 ≤ t.sum := List.sum_nonneg fun r hr ↦ hnn r (List.mem_cons_of_mem a hr)
      linarith
    · have hx_nn : 0 ≤ x := hnn x (List.mem_cons_self ..)
      have := ih ht fun r hr ↦ hnn r (List.mem_cons_of_mem x hr)
      linarith

/-- Over `ℝ`, no leading-degree cancellation can occur in a sum of squares: every summand's
squared degree is bounded by the total degree of the sum. -/
theorem two_mul_totalDegree_le_sum_sq {l : List (MvPolynomial σ ℝ)} {s : MvPolynomial σ ℝ}
    (hs : s ∈ l) : 2 * s.totalDegree ≤ ((l.map fun t ↦ t ^ 2).sum).totalDegree := by
  classical
  by_cases h0 : s.totalDegree = 0
  · simp [h0]
  set d := listMaxDeg l
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (totalDegree_le_listMaxDeg hs)
  have hs_le : s.totalDegree ≤ d := totalDegree_le_listMaxDeg hs
  obtain ⟨s₀, hs₀_mem, hs₀_deg⟩ := exists_mem_totalDegree_eq_listMaxDeg hd_pos
  have hcomp : homogeneousComponent (2 * d) ((l.map fun t ↦ t ^ 2).sum) =
      (l.map fun t ↦ (homogeneousComponent d t) ^ 2).sum := by
    rw [map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun t ht ↦ homogeneousComponent_sq_top (totalDegree_le_listMaxDeg ht)
  have hs₀_comp_ne : homogeneousComponent d s₀ ≠ 0 := by
    intro hzero
    have hne : s₀ ≠ 0 := by
      rintro rfl
      rw [totalDegree_zero] at hs₀_deg
      omega
    have hsupp_ne : s₀.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨m, hm_supp, hm_max⟩ := Finset.exists_max_image s₀.support
      (fun m ↦ m.degree) hsupp_ne
    have hm_deg : m.degree = d := by
      rw [show d = s₀.totalDegree from hs₀_deg.symm, MvPolynomial.totalDegree]
      exact le_antisymm (Finset.le_sup hm_supp) (Finset.sup_le fun m' hm' ↦ hm_max m' hm')
    have hc := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff m) hzero
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hm_deg h] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact absurd hc (mem_support_iff.mp hm_supp)
  obtain ⟨x, hx⟩ : ∃ x : σ → ℝ, eval x (homogeneousComponent d s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hs₀_comp_ne (MvPolynomial.funext fun x ↦ by simpa using h x)
  have heval_pos : 0 < eval x (homogeneousComponent (2 * d) ((l.map fun t ↦ t ^ 2).sum)) := by
    rw [hcomp, map_list_sum, List.map_map]
    have hmem : eval x ((homogeneousComponent d s₀) ^ 2) ∈
        l.map (eval x ∘ fun t ↦ (homogeneousComponent d t) ^ 2) :=
      List.mem_map.mpr ⟨s₀, hs₀_mem, rfl⟩
    have hnonneg : ∀ r ∈ l.map (eval x ∘ fun t ↦ (homogeneousComponent d t) ^ 2), 0 ≤ r := by
      intro r hr
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
      simp only [Function.comp_apply, map_pow]
      exact sq_nonneg _
    have hpos : 0 < eval x ((homogeneousComponent d s₀) ^ 2) := by
      rw [map_pow]
      exact sq_pos_of_ne_zero hx
    exact lt_of_lt_of_le hpos (list_le_sum_of_mem_nonneg hmem hnonneg)
  have hcomp_ne : homogeneousComponent (2 * d) ((l.map fun t ↦ t ^ 2).sum) ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at heval_pos
    exact lt_irrefl 0 heval_pos
  obtain ⟨m, hm⟩ :
      ∃ m, (homogeneousComponent (2 * d) ((l.map fun t ↦ t ^ 2).sum)).coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hcomp_ne (MvPolynomial.ext _ _ fun m ↦ by simpa using h m)
  rw [coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg_m
  · have hle := le_totalDegree (mem_support_iff.mpr hm)
    have hsum_eq : m.degree = m.sum (fun _ k ↦ k) := rfl
    omega
  · exact absurd rfl hm

/-- `IsPolySOS k p` implies `p.totalDegree ≤ k`. -/
theorem IsPolySOS.totalDegree_le {k : ℕ} {p : MvPolynomial σ ℝ} (h : IsPolySOS k p) :
    p.totalDegree ≤ k := by
  obtain ⟨l, rfl, hdeg⟩ := h
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le ?_
      (ih fun s hs ↦ hdeg s (List.mem_cons_of_mem a hs)))
    exact (totalDegree_pow a 2).trans (hdeg a (List.mem_cons_self ..))

/-- Over `ℝ`, `IsPolySOS k p` is equivalent to `p` being a sum of squares with
`p.totalDegree ≤ k`. -/
theorem isPolySOS_iff_exists_sum_sq_and_totalDegree_le {k : ℕ} {p : MvPolynomial σ ℝ} :
    IsPolySOS k p ↔ (∃ l : List (MvPolynomial σ ℝ), p = (l.map fun s ↦ s ^ 2).sum) ∧
      p.totalDegree ≤ k := by
  refine ⟨fun h ↦ ⟨let ⟨l, hl, _⟩ := h; ⟨l, hl⟩, h.totalDegree_le⟩, ?_⟩
  rintro ⟨⟨l, rfl⟩, hdeg⟩
  exact ⟨l, rfl, fun s hs ↦ (two_mul_totalDegree_le_sum_sq hs).trans hdeg⟩

/-- Degree monotonicity for `IsPolySOS`. -/
theorem IsPolySOS.mono {k k' : ℕ} {p : MvPolynomial σ ℝ} (h : IsPolySOS k p) (hk : k ≤ k') :
    IsPolySOS k' p :=
  let ⟨l, hl, hd⟩ := h
  ⟨l, hl, fun s hs ↦ (hd s hs).trans hk⟩

/-- `0` is a degree-`k` sum of squares. -/
theorem isPolySOS_zero (k : ℕ) : IsPolySOS k (0 : MvPolynomial σ ℝ) :=
  ⟨[], by simp, by simp⟩

/-- A nonnegative real constant is a degree-`k` sum of squares. -/
theorem isPolySOS_C_of_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IsPolySOS k (C c : MvPolynomial σ ℝ) := by
  refine ⟨[C (Real.sqrt c)], ?_, ?_⟩
  · simp [← C_pow, Real.sq_sqrt hc]
  · simp

/-- A square `s ^ 2` with `2 * s.totalDegree ≤ k` is a degree-`k` sum of squares. -/
theorem isPolySOS_sq {k : ℕ} {s : MvPolynomial σ ℝ} (hs : 2 * s.totalDegree ≤ k) :
    IsPolySOS k (s ^ 2) :=
  ⟨[s], by simp, by simpa using hs⟩

/-- Sums of degree-`k` SOS polynomials are degree-`k` SOS. -/
theorem IsPolySOS.add {k : ℕ} {p q : MvPolynomial σ ℝ} (hp : IsPolySOS k p)
    (hq : IsPolySOS k q) : IsPolySOS k (p + q) := by
  obtain ⟨l₁, rfl, h₁⟩ := hp
  obtain ⟨l₂, rfl, h₂⟩ := hq
  refine ⟨l₁ ++ l₂, by simp [List.map_append, List.sum_append], fun s hs ↦ ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  exacts [h₁ s hs, h₂ s hs]

/-- Finite sums of degree-`k` SOS polynomials are degree-`k` SOS. -/
theorem isPolySOS_sum {ι : Type*} {s : Finset ι} {k : ℕ} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsPolySOS k (f i)) : IsPolySOS k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolySOS_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Scaling a degree-`k` SOS polynomial by a nonnegative constant preserves `IsPolySOS k`. -/
theorem IsPolySOS.const_mul {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : IsPolySOS k p) : IsPolySOS k (C c * p) := by
  obtain ⟨l, rfl, hd⟩ := hp
  refine ⟨l.map (C (Real.sqrt c) * ·), ?_, ?_⟩
  · clear hd
    rw [List.map_map]
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
      rw [ih, mul_pow, ← C_pow, Real.sq_sqrt hc]
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    have hle : (C (Real.sqrt c) * a).totalDegree ≤ a.totalDegree := by
      simpa using totalDegree_mul (C (Real.sqrt c)) a
    exact (Nat.mul_le_mul_left 2 hle).trans (hd a ha)

/-- Product of a degree-`k₁` SOS polynomial and a degree-`k₂` SOS polynomial is
degree-`(k₁ + k₂)` SOS. -/
theorem IsPolySOS.mul {k₁ k₂ : ℕ} {p q : MvPolynomial σ ℝ} (hp : IsPolySOS k₁ p)
    (hq : IsPolySOS k₂ q) : IsPolySOS (k₁ + k₂) (p * q) := by
  obtain ⟨l₁, rfl, h₁⟩ := hp
  obtain ⟨l₂, rfl, h₂⟩ := hq
  refine ⟨l₁.flatMap fun a ↦ l₂.map fun b ↦ a * b, ?_, ?_⟩
  · clear h₁ h₂
    induction l₁ with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
        List.sum_append]
      rw [ih]
      congr 1
      clear ih
      rw [List.map_map]
      induction l₂ with
      | nil => simp
      | cons b u ih₂ =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
        rw [ih₂, mul_pow]
  · intro s hs
    obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    have hdeg := totalDegree_mul a b
    have := h₁ a ha
    have := h₂ b hb
    omega

/-- Evaluating a degree-`k` SOS polynomial at any real point is nonnegative. -/
theorem IsPolySOS.eval_nonneg {k : ℕ} {p : MvPolynomial σ ℝ} (hp : IsPolySOS k p) (x : σ → ℝ) :
    0 ≤ eval x p := by
  obtain ⟨l, rfl, -⟩ := hp
  rw [map_list_sum, List.map_map]
  exact List.sum_nonneg fun r hr ↦ by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hr
    simp [sq_nonneg]

/-- Substituting degree-`≤ d` polynomials into a degree-`k` SOS polynomial produces a
degree-`(k * d)` SOS polynomial (and for linear substitutions `d = 1`, preserves degree `k`). -/
theorem IsPolySOS.aeval {k d : ℕ} {p : MvPolynomial σ ℝ} (hp : IsPolySOS k p)
    (φ : σ → MvPolynomial τ ℝ) (hφ : ∀ i, (φ i).totalDegree ≤ d) :
    IsPolySOS (k * d) (MvPolynomial.aeval φ p) := by
  obtain ⟨l, rfl, hd⟩ := hp
  refine ⟨l.map (MvPolynomial.aeval φ), ?_, ?_⟩
  · rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun s _ ↦ by simp
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    have hle : (MvPolynomial.aeval φ a).totalDegree ≤ a.totalDegree * d := by
      rw [aeval_def, eval₂_eq]
      refine totalDegree_finsetSum_le fun m hm ↦ ?_
      refine (totalDegree_mul _ _).trans ?_
      have hC : (algebraMap ℝ (MvPolynomial τ ℝ) (a.coeff m)).totalDegree = 0 := by
        simp [algebraMap_eq]
      rw [hC, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      calc
        ∑ i ∈ m.support, (φ i ^ m i).totalDegree
            ≤ ∑ i ∈ m.support, m i * (φ i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow (φ i) (m i)
        _ ≤ ∑ i ∈ m.support, m i * d :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (m i) (hφ i)
        _ = (∑ i ∈ m.support, m i) * d := (Finset.sum_mul _ _ _).symm
        _ ≤ a.totalDegree * d := Nat.mul_le_mul_right d (le_totalDegree hm)
    calc
      2 * (MvPolynomial.aeval φ a).totalDegree ≤ 2 * (a.totalDegree * d) :=
        Nat.mul_le_mul_left 2 hle
      _ = (2 * a.totalDegree) * d := by ring
      _ ≤ k * d := Nat.mul_le_mul_right d (hd a ha)

/-- Linear substitution (`totalDegree (φ i) ≤ 1`) preserves `IsPolySOS k`. -/
theorem IsPolySOS.aeval_linear {k : ℕ} {p : MvPolynomial σ ℝ} (hp : IsPolySOS k p)
    (φ : σ → MvPolynomial τ ℝ) (hφ : ∀ i, (φ i).totalDegree ≤ 1) :
    IsPolySOS k (MvPolynomial.aeval φ p) := by
  simpa using hp.aeval φ hφ

/-- Renaming variables preserves `IsPolySOS k`. -/
theorem IsPolySOS.rename {k : ℕ} {p : MvPolynomial σ ℝ} (hp : IsPolySOS k p) (f : σ → τ) :
    IsPolySOS k (MvPolynomial.rename f p) := by
  have h : MvPolynomial.rename f p = MvPolynomial.aeval (fun i ↦ X (f i)) p := by
    rw [MvPolynomial.rename_eq_aeval]
    rfl
  rw [h]
  exact hp.aeval_linear (fun i ↦ X (f i)) (fun i ↦ by simp)

/-- Degree-`k` sum-of-squares derivation of `p ≥ 0` from inequality constraints `I` (`q ≥ 0` for
`q ∈ I`) and equality constraints `E` (`r = 0` for `r ∈ E`): `p = u₀ + ∑ u_i q_i + ∑ v_j r_j`
with `u₀, u_i` sums of squares, `q_i ∈ I`, `r_j ∈ E`, and every summand of total degree at most
`k`. -/
def SOSProves (I E : Set (MvPolynomial σ ℝ)) (k : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (u₀ : MvPolynomial σ ℝ)
    (ineqTerms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ))
    (eqTerms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)),
    IsPolySOS k u₀ ∧
    (∀ t ∈ ineqTerms, t.2 ∈ I ∧
      (∃ l : List (MvPolynomial σ ℝ), t.1 = (l.map fun s ↦ s ^ 2).sum) ∧
      (t.1 * t.2).totalDegree ≤ k) ∧
    (∀ t ∈ eqTerms, t.2 ∈ E ∧ (t.1 * t.2).totalDegree ≤ k) ∧
    p = u₀ + (ineqTerms.map fun t ↦ t.1 * t.2).sum + (eqTerms.map fun t ↦ t.1 * t.2).sum

/-- A degree-`k` SOS refutation of `(I, E)` is a degree-`k` SOS derivation of `-1 ≥ 0`. -/
def SOSRefutes (I E : Set (MvPolynomial σ ℝ)) (k : ℕ) : Prop :=
  SOSProves I E k (-1)

/-- When `I = ∅` and `E = ∅`, `SOSProves ∅ ∅ k p` is equivalent to `IsPolySOS k p`. -/
theorem sosProves_empty_iff {k : ℕ} {p : MvPolynomial σ ℝ} :
    SOSProves ∅ ∅ k p ↔ IsPolySOS k p := by
  constructor
  · rintro ⟨u₀, ineqTerms, eqTerms, hu₀, hineq, heq, rfl⟩
    have hi : ineqTerms = [] := by
      cases ineqTerms with
      | nil => rfl
      | cons a t => exact absurd (hineq a (List.mem_cons_self ..)).1 (Set.notMem_empty _)
    have he : eqTerms = [] := by
      cases eqTerms with
      | nil => rfl
      | cons a t => exact absurd (heq a (List.mem_cons_self ..)).1 (Set.notMem_empty _)
    simpa [hi, he] using hu₀
  · intro hp
    exact ⟨p, [], [], hp, by simp, by simp, by simp⟩

/-- Every degree-`k` SOS polynomial is SOS-provable from any axiom sets `(I, E)`. -/
theorem IsPolySOS.sosProves {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsPolySOS k p) : SOSProves I E k p :=
  ⟨p, [], [], hp, by simp, by simp, by simp⟩

/-- Monotonicity of `SOSProves` in axioms and degree. -/
theorem SOSProves.mono {I I' E E' : Set (MvPolynomial σ ℝ)} {k k' : ℕ} {p : MvPolynomial σ ℝ}
    (h : SOSProves I E k p) (hI : I ⊆ I') (hE : E ⊆ E') (hk : k ≤ k') :
    SOSProves I' E' k' p := by
  obtain ⟨u₀, ineq, eqs, hu₀, hineq, heq, hp⟩ := h
  exact ⟨u₀, ineq, eqs, hu₀.mono hk,
    fun t ht ↦ ⟨hI (hineq t ht).1, (hineq t ht).2.1, (hineq t ht).2.2.trans hk⟩,
    fun t ht ↦ ⟨hE (heq t ht).1, (heq t ht).2.trans hk⟩, hp⟩

/-- Addition rule for SOS derivations: combining derivations over `(I, E)` in degree `k` and
`(I', E')` in degree `k'` yields a derivation over `(I ∪ I', E ∪ E')` in degree `max k k'`. -/
theorem sosProves_add {I I' E E' : Set (MvPolynomial σ ℝ)} {k k' : ℕ} {p p' : MvPolynomial σ ℝ}
    (hp : SOSProves I E k p) (hp' : SOSProves I' E' k' p') :
    SOSProves (I ∪ I') (E ∪ E') (max k k') (p + p') := by
  obtain ⟨u₀, ineq, eqs, hu₀, hineq, heq, rfl⟩ := hp
  obtain ⟨u₀', ineq', eqs', hu₀', hineq', heq', rfl⟩ := hp'
  refine ⟨u₀ + u₀', ineq ++ ineq', eqs ++ eqs',
    (hu₀.mono (le_max_left k k')).add (hu₀'.mono (le_max_right k k')), ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨Or.inl (hineq t ht).1, (hineq t ht).2.1, (hineq t ht).2.2.trans (le_max_left k k')⟩
    · exact ⟨Or.inr (hineq' t ht).1, (hineq' t ht).2.1,
        (hineq' t ht).2.2.trans (le_max_right k k')⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨Or.inl (heq t ht).1, (heq t ht).2.trans (le_max_left k k')⟩
    · exact ⟨Or.inr (heq' t ht).1, (heq' t ht).2.trans (le_max_right k k')⟩
  · simp only [List.map_append, List.sum_append]
    ring

/-- Adding two SOS-provable inequalities over the same axiom sets and degree. -/
theorem SOSProves.add {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {p p' : MvPolynomial σ ℝ}
    (hp : SOSProves I E k p) (hp' : SOSProves I E k p') : SOSProves I E k (p + p') := by
  simpa using sosProves_add hp hp'

/-- Scaling an SOS proof by a nonnegative real constant. -/
theorem SOSProves.const_mul {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial σ ℝ} (hp : SOSProves I E k p) : SOSProves I E k (C c * p) := by
  obtain ⟨u₀, ineq, eqs, hu₀, hineq, heq, rfl⟩ := hp
  refine ⟨C c * u₀, ineq.map fun t ↦ (C c * t.1, t.2), eqs.map fun t ↦ (C c * t.1, t.2),
    hu₀.const_mul hc, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨u, q⟩, hmem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hq, ⟨l, rfl⟩, hdeg⟩ := hineq (u, q) hmem
    refine ⟨hq, ⟨l.map (C (Real.sqrt c) * ·), ?_⟩, ?_⟩
    · have hscale (L : List (MvPolynomial σ ℝ)) :
          C c * (L.map fun s ↦ s ^ 2).sum = (L.map (fun s ↦ (C (Real.sqrt c) * s) ^ 2)).sum := by
        induction L with
        | nil => simp
        | cons a l' ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          rw [ih, mul_pow, ← C_pow, Real.sq_sqrt hc]
      simpa only [List.map_map, Function.comp_def] using hscale l
    · calc
        (C c * (l.map fun s ↦ s ^ 2).sum * q).totalDegree
            = (C c * ((l.map fun s ↦ s ^ 2).sum * q)).totalDegree := by rw [mul_assoc]
        _ ≤ (C c).totalDegree + ((l.map fun s ↦ s ^ 2).sum * q).totalDegree :=
          totalDegree_mul _ _
        _ ≤ k := by simpa using hdeg
  · intro t ht
    obtain ⟨⟨v, r⟩, hmem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hr, hdeg⟩ := heq (v, r) hmem
    refine ⟨hr, ?_⟩
    calc
      (C c * v * r).totalDegree = (C c * (v * r)).totalDegree := by rw [mul_assoc]
      _ ≤ (C c).totalDegree + (v * r).totalDegree := totalDegree_mul _ _
      _ ≤ k := by simpa using hdeg
  · clear hu₀ hineq heq
    simp only [mul_add, List.map_map]
    congr 1
    · congr 1
      induction ineq with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add, mul_assoc]
        rw [ih]
    · induction eqs with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add, mul_assoc]
        rw [ih]

/-- A single inequality axiom `q ∈ I` with `deg(q) ≤ k` is SOS-provable in degree `k`. -/
theorem sosProves_of_mem_ineq {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {q : MvPolynomial σ ℝ}
    (hq : q ∈ I) (hdeg : q.totalDegree ≤ k) : SOSProves I E k q :=
  ⟨0, [(1, q)], [], isPolySOS_zero k,
    by simpa using ⟨hq, ⟨[1], by simp⟩, hdeg⟩, by simp, by simp⟩

/-- A multiple `v * r` of an equality axiom `r ∈ E` with `deg(v * r) ≤ k` is SOS-provable. -/
theorem sosProves_mul_of_mem_eq {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {v r : MvPolynomial σ ℝ}
    (hr : r ∈ E) (hdeg : (v * r).totalDegree ≤ k) : SOSProves I E k (v * r) :=
  ⟨0, [], [(v, r)], isPolySOS_zero k, by simp, by simpa using ⟨hr, hdeg⟩, by simp⟩

/-- A finite sum of SOS-provable polynomials in degree `k` is SOS-provable in degree `k`. -/
theorem sosProves_sum {ι : Type*} {s : Finset ι} {I E : Set (MvPolynomial σ ℝ)} {k : ℕ}
    {f : ι → MvPolynomial σ ℝ} (hf : ∀ i ∈ s, SOSProves I E k (f i)) :
    SOSProves I E k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPolySOS_zero k).sosProves
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Soundness of `SOSProves`: if `SOSProves I E k p`, then `p(x) ≥ 0` at every point `x`
satisfying all constraints in `(I, E)`. -/
theorem SOSProves.eval_nonneg {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {p : MvPolynomial σ ℝ}
    (h : SOSProves I E k p) {x : σ → ℝ} (hI : ∀ q ∈ I, 0 ≤ eval x q)
    (hE : ∀ r ∈ E, eval x r = 0) : 0 ≤ eval x p := by
  obtain ⟨u₀, ineq, eqs, hu₀, hineq, heq, rfl⟩ := h
  rw [map_add, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have h1 : 0 ≤ eval x u₀ := hu₀.eval_nonneg x
  have h2 : 0 ≤ (ineq.map (eval x ∘ fun t ↦ t.1 * t.2)).sum := by
    refine List.sum_nonneg fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    obtain ⟨htI, ⟨l, htl⟩, -⟩ := hineq t ht
    simp only [Function.comp_apply, map_mul]
    refine mul_nonneg ?_ (hI t.2 htI)
    rw [htl, map_list_sum, List.map_map]
    exact List.sum_nonneg fun z hz ↦ by
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
      simp [sq_nonneg]
  have h3 : (eqs.map (eval x ∘ fun t ↦ t.1 * t.2)).sum = 0 := by
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    simp [hE t.2 (heq t ht).1]
  linarith

/-- If `SOSProves I E k (-C c)` holds for a strictly positive constant `c > 0`, then `(I, E)` has
a degree-`k` SOS refutation (`SOSRefutes I E k`). -/
theorem sosRefutes_of_neg_const {I E : Set (MvPolynomial σ ℝ)} {k : ℕ} {c : ℝ} (hc : 0 < c)
    (h : SOSProves I E k (-C c)) : SOSRefutes I E k := by
  have h' := h.const_mul (c := c⁻¹) (inv_nonneg.mpr hc.le)
  have heq : C c⁻¹ * (-C c : MvPolynomial σ ℝ) = -1 := by
    rw [mul_neg, ← C_mul, inv_mul_cancel₀ hc.ne', map_one]
  rwa [heq] at h'

/-- Every degree-`k` SOS refutation yields a degree-`k` Positivstellensatz refutation
`Cslib.Logic.PL.SOS.Psatz.RefutableInDegree`. -/
theorem SOSRefutes.toPsatz {I E : Set (MvPolynomial σ ℝ)} {k : ℕ}
    (h : SOSRefutes I E k) : Cslib.Logic.PL.SOS.Psatz.RefutableInDegree I E k := by
  classical
  obtain ⟨u₀, ineq, eqs, ⟨l₀, rfl, hl₀⟩, hineq, heq, hsum⟩ := h
  have hterms : ∀ t ∈ ineq, ∃ sl : List (Cslib.Logic.PL.SOS.Psatz.Summand σ ℝ),
      (sl.map Cslib.Logic.PL.SOS.Psatz.Summand.toPoly).sum = t.1 * t.2 ∧
      (∀ s ∈ sl, ↑s.factors ⊆ I) ∧ (∀ s ∈ sl, 0 ≤ s.weight) ∧ (∀ s ∈ sl, s.degree ≤ k) := by
    intro t ht
    obtain ⟨htI, ⟨l, htl⟩, hdeg⟩ := hineq t ht
    by_cases hzero : t.1 = 0 ∨ t.2 = 0
    · refine ⟨[], ?_, by simp, by simp, by simp⟩
      rcases hzero with h1 | h2
      · simp [h1]
      · simp [h2]
    · push Not at hzero
      refine ⟨l.map fun s ↦ ⟨{t.2}, 1, s⟩, ?_, ?_, ?_, ?_⟩
      · rw [List.map_map, htl]
        clear htl hzero hdeg htI ht hineq heq hsum hl₀
        induction l with
        | nil => simp
        | cons a l' ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, add_mul]
          rw [ih, Cslib.Logic.PL.SOS.Psatz.Summand.toPoly_def]
          simp
      · intro s hs
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
        simpa using htI
      · intro s hs
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
        exact zero_le_one
      · intro s hs
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
        rw [Cslib.Logic.PL.SOS.Psatz.Summand.degree_def, Finset.sum_singleton]
        have hmul_deg : (t.1 * t.2).totalDegree = t.1.totalDegree + t.2.totalDegree :=
          totalDegree_mul_of_isDomain hzero.1 hzero.2
        have ha_deg : 2 * a.totalDegree ≤ t.1.totalDegree := by
          rw [htl]
          exact two_mul_totalDegree_le_sum_sq ha
        dsimp only
        omega
  have hcollect : ∃ sl : List (Cslib.Logic.PL.SOS.Psatz.Summand σ ℝ),
      (sl.map Cslib.Logic.PL.SOS.Psatz.Summand.toPoly).sum =
        (ineq.map fun t ↦ t.1 * t.2).sum ∧
      (∀ s ∈ sl, ↑s.factors ⊆ I) ∧ (∀ s ∈ sl, 0 ≤ s.weight) ∧ (∀ s ∈ sl, s.degree ≤ k) := by
    clear hsum
    induction ineq with
    | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
    | cons a t ih =>
      obtain ⟨sl₁, heq₁, hI₁, hw₁, hd₁⟩ := hterms a (List.mem_cons_self ..)
      obtain ⟨sl₂, heq₂, hI₂, hw₂, hd₂⟩ :=
        ih (fun b hb ↦ hineq b (List.mem_cons_of_mem a hb))
          (fun b hb ↦ hterms b (List.mem_cons_of_mem a hb))
      refine ⟨sl₁ ++ sl₂, by simp [List.map_append, List.sum_append, heq₁, heq₂], ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        exacts [hI₁ s hs, hI₂ s hs]
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        exacts [hw₁ s hs, hw₂ s hs]
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        exacts [hd₁ s hs, hd₂ s hs]
  obtain ⟨sl, hsl_sum, hsl_I, hsl_w, hsl_d⟩ := hcollect
  let s₀ : List (Cslib.Logic.PL.SOS.Psatz.Summand σ ℝ) := l₀.map fun s ↦ ⟨∅, 1, s⟩
  have hs₀_sum : (s₀.map Cslib.Logic.PL.SOS.Psatz.Summand.toPoly).sum =
      (l₀.map fun s ↦ s ^ 2).sum := by
    simp only [s₀, List.map_map]
    congr 1
    exact List.map_congr_left fun s _ ↦ by
      simp [Cslib.Logic.PL.SOS.Psatz.Summand.toPoly_def]
  exact Cslib.Logic.PL.SOS.Psatz.Refutation.refutableInDegree
    ⟨eqs, s₀ ++ sl, by
      rw [List.map_append, List.sum_append, hs₀_sum, hsl_sum]
      linear_combination -hsum,
    fun p hp ↦ (heq p hp).1, fun p hp ↦ (heq p hp).2,
    fun s hs ↦ by
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
        simp
      · exact hsl_I s hs,
    fun s hs ↦ by
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
        exact zero_le_one
      · exact hsl_w s hs,
    fun s hs ↦ by
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
        simpa [Cslib.Logic.PL.SOS.Psatz.Summand.degree_def] using hl₀ a ha
      · exact hsl_d s hs⟩

/-- Soundness of degree-`k` SOS refutations: a refutable system has no common real solution. -/
theorem SOSRefutes.not_exists_eval {I E : Set (MvPolynomial σ ℝ)} {k : ℕ}
    (h : SOSRefutes I E k) :
    ¬ ∃ x : σ → ℝ, (∀ q ∈ I, 0 ≤ eval x q) ∧ ∀ r ∈ E, eval x r = 0 :=
  h.toPsatz.not_exists_eval

end Core

/-! ### Univariate SOS, Bivariate Homogeneous SOS, Powers, and Even-Power Convexity -/

section Certificates

variable {σ : Type*}

/-- Over `ℝ`, if `p = f ^ 2 + g ^ 2` in `ℝ[X]`, then `2 * f.natDegree ≤ p.natDegree` and
`2 * g.natDegree ≤ p.natDegree`. -/
private lemma two_mul_natDegree_le_of_eq_sq_add_sq {p f g : Polynomial ℝ}
    (h : p = f ^ 2 + g ^ 2) : 2 * f.natDegree ≤ p.natDegree ∧ 2 * g.natDegree ≤ p.natDegree := by
  have haux : ∀ u v : Polynomial ℝ, 2 * u.natDegree ≤ (u ^ 2 + v ^ 2).natDegree := by
    intro u v
    by_cases hu : u.natDegree = 0
    · simp [hu]
    have hu0 : u ≠ 0 := fun hz ↦ hu (by simp [hz])
    set d := max u.natDegree v.natDegree
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pos_of_ne_zero hu) (le_max_left _ _)
    have hcoeff : (u ^ 2 + v ^ 2).coeff (2 * d) = (u.coeff d) ^ 2 + (v.coeff d) ^ 2 := by
      have hsq : ∀ w : Polynomial ℝ, w.natDegree ≤ d → (w ^ 2).coeff (2 * d) = (w.coeff d) ^ 2 := by
        intro w hw
        rw [sq, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single d]
        · rw [show 2 * d - d = d by omega]
        · intro k hk hkd
          have hk' : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases lt_or_gt_of_ne hkd with hlt | hgt
          · have : d < 2 * d - k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hw.trans_lt this), mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hw.trans_lt hgt), zero_mul]
        · intro hd_not
          exfalso
          exact hd_not (Finset.mem_range.mpr (by omega))
      rw [Polynomial.coeff_add, hsq u (le_max_left _ _), hsq v (le_max_right _ _)]
    have hpos : 0 < (u.coeff d) ^ 2 + (v.coeff d) ^ 2 := by
      rcases le_total u.natDegree v.natDegree with huv | hvu
      · have hd : d = v.natDegree := max_eq_right huv
        have hv0 : v ≠ 0 := by
          intro hz
          have : d = 0 := by simpa [hz] using hd
          omega
        have hv_ne : v.coeff d ≠ 0 := by
          rw [hd]
          exact Polynomial.leadingCoeff_ne_zero.mpr hv0
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv_ne)
      · have hd : d = u.natDegree := max_eq_left hvu
        have hu_ne : u.coeff d ≠ 0 := by
          rw [hd]
          exact Polynomial.leadingCoeff_ne_zero.mpr hu0
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu_ne) (sq_nonneg _)
    have hne : (u ^ 2 + v ^ 2).coeff (2 * d) ≠ 0 := by
      rw [hcoeff]
      exact hpos.ne'
    have hle := Polynomial.le_natDegree_of_ne_zero hne
    have : u.natDegree ≤ d := le_max_left _ _
    omega
  rw [h]
  exact ⟨haux f g, by rw [add_comm]; exact haux g f⟩

private lemma totalDegree_aeval_polynomial_le (f : Polynomial ℝ) (q : MvPolynomial σ ℝ) :
    (Polynomial.aeval q f).totalDegree ≤ f.natDegree * q.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi ↦ ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (f.coeff i • q ^ i).totalDegree ≤ (q ^ i).totalDegree := by
    rw [Algebra.smul_def, algebraMap_eq]
    simpa using totalDegree_mul (C (f.coeff i)) (q ^ i)
  exact h1.trans ((totalDegree_pow q i).trans (Nat.mul_le_mul_right _ hi'))

/-- Every pointwise nonnegative univariate real polynomial is a sum of two squares in `ℝ[X]`. -/
private lemma exists_sq_add_sq_of_eval_nonneg :
    ∀ p : Polynomial ℝ, (∀ x : ℝ, 0 ≤ p.eval x) → ∃ f g : Polynomial ℝ, p = f ^ 2 + g ^ 2 := by
  intro p
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hp
    by_cases h0 : n = 0
    · subst h0
      have hpC : p = Polynomial.C (p.eval 0) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval_C]
      refine ⟨Polynomial.C (Real.sqrt (p.eval 0)), 0, ?_⟩
      conv_lhs => rw [hpC]
      rw [zero_pow two_ne_zero, add_zero, ← map_pow, Real.sq_sqrt (hp 0)]
    have hp_ne : p ≠ 0 := fun hz ↦ h0 (by simp [hz] at hn; exact hn.symm)
    have hmap_deg : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_eq_natDegree hp_ne, hn]
      exact_mod_cast Nat.pos_of_ne_zero h0
    obtain ⟨z, hz⟩ := Complex.exists_root hmap_deg
    have haeval_eq (q : Polynomial ℝ) (w : ℂ) :
        Polynomial.aeval w q = (q.map (algebraMap ℝ ℂ)).eval w := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]
    have hmap_real (q : Polynomial ℝ) (r : ℝ) :
        (q.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((q.eval r : ℝ) : ℂ) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast
      rfl
    by_cases hzim : z.im = 0
    · set r := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
      have hr : p.eval r = 0 := by
        have h1 : ((p.eval r : ℝ) : ℂ) = 0 := by
          rw [← hmap_real, ← hz_eq]
          exact hz
        exact Complex.ofReal_eq_zero.mp h1
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hqr : q.eval r = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨δ, hδ, hball⟩ :=
            Metric.continuousAt_iff.mp q.continuous.continuousAt ((-q.eval r) / 2) (by linarith)
          set x := r + δ / 2
          have hdist : dist x r < δ := by
            rw [Real.dist_eq, show x - r = δ / 2 by ring, abs_of_pos (by linarith)]
            linarith
          have hqx : q.eval x < 0 := by
            have := hball hdist
            rw [Real.dist_eq] at this
            linarith [(abs_lt.mp this).2]
          have hpx : p.eval x < 0 := by
            rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            have : 0 < x - r := by simp [x]; linarith
            nlinarith
          linarith [hp x]
        · obtain ⟨δ, hδ, hball⟩ :=
            Metric.continuousAt_iff.mp q.continuous.continuousAt (q.eval r / 2) (by linarith)
          set x := r - δ / 2
          have hdist : dist x r < δ := by
            rw [Real.dist_eq, show x - r = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith
          have hqx : 0 < q.eval x := by
            have := hball hdist
            rw [Real.dist_eq] at this
            linarith [(abs_lt.mp this).1]
          have hpx : p.eval x < 0 := by
            rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            have : x - r < 0 := by simp [x]; linarith
            nlinarith
          linarith [hp x]
      obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
      have hp_fac : p = (Polynomial.X - Polynomial.C r) ^ 2 * h := by
        rw [hq, hh]; ring
      have hh_ne : h ≠ 0 := fun hz' ↦ hp_ne (by simp [hp_fac, hz'])
      have hh_nonneg_ne (x : ℝ) (hxr : x ≠ r) : 0 ≤ h.eval x := by
        have hpx := hp x
        rw [hp_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hpx
        have hpos : 0 < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
        nlinarith
      have hh_nonneg (x : ℝ) : 0 ≤ h.eval x := by
        by_cases hxr : x = r
        · rw [hxr]
          by_contra hlt
          push Not at hlt
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.continuousAt_iff.mp h.continuous.continuousAt ((-h.eval r) / 2) (by linarith)
          have hdist : dist (r + δ / 2) r < δ := by
            rw [Real.dist_eq, show r + δ / 2 - r = δ / 2 by ring, abs_of_pos (by linarith)]
            linarith
          have hval : h.eval (r + δ / 2) < 0 := by
            have := hball hdist
            rw [Real.dist_eq] at this
            linarith [(abs_lt.mp this).2]
          linarith [hh_nonneg_ne (r + δ / 2) (by linarith)]
        · exact hh_nonneg_ne x hxr
      have hdeg_lt : h.natDegree < n := by
        have hmon : ((Polynomial.X - Polynomial.C r) ^ 2 : Polynomial ℝ).Monic :=
          (Polynomial.monic_X_sub_C r).pow 2
        have hdeg2 : ((Polynomial.X - Polynomial.C r) ^ 2 : Polynomial ℝ).natDegree = 2 := by
          rw [(Polynomial.monic_X_sub_C r).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have := congrArg Polynomial.natDegree hp_fac
        rw [hn, hmon.natDegree_mul' hh_ne, hdeg2] at this
        omega
      obtain ⟨f, g, hfg⟩ := ih h.natDegree hdeg_lt h rfl hh_nonneg
      refine ⟨(Polynomial.X - Polynomial.C r) * f, (Polynomial.X - Polynomial.C r) * g, ?_⟩
      rw [hp_fac, hfg]
      ring
    · set a := z.re
      set b := z.im
      let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
      have hQ_eq : Q = Polynomial.X ^ 2 +
          (Polynomial.C (-2 * a) * Polynomial.X + Polynomial.C (a ^ 2 + b ^ 2)) := by
        simp only [Q, map_add, map_mul, map_neg, map_ofNat, map_pow]
        ring
      have htail_deg : (Polynomial.C (-2 * a) * Polynomial.X +
          Polynomial.C (a ^ 2 + b ^ 2)).natDegree <
            (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
        · rw [Polynomial.natDegree_C]; omega
      have hQ_monic : Q.Monic := by
        rw [hQ_eq]
        exact (Polynomial.monic_X_pow 2).add_of_left
          (Polynomial.degree_lt_degree htail_deg)
      have hQ_deg : Q.natDegree = 2 := by
        rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt htail_deg,
          Polynomial.natDegree_X_pow]
      set h := p /ₘ Q
      set r := p %ₘ Q
      have hdiv : r + Q * h = p := Polynomial.modByMonic_add_div p Q
      have hr_deg_lt : r.degree < (2 : WithBot ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt p hQ_monic
        rwa [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hlt
      have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
        ext k
        rcases k with _ | _ | k'
        · simp
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_X]
          have h0 : r.coeff (k' + 2) = 0 := by
            apply Polynomial.coeff_eq_zero_of_degree_lt
            refine hr_deg_lt.trans_le ?_
            exact_mod_cast (show 2 ≤ k' + 2 by omega)
          simp [h0]
      have hQ_aeval : Polynomial.aeval z Q = 0 := by
        simp only [Q, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Complex.coe_algebraMap]
        have hz_sub : z - (a : ℂ) = (b : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a, b]
        rw [hz_sub, mul_pow, Complex.I_sq]
        ring
      have hr_aeval : Polynomial.aeval z r = 0 := by
        have hp_aeval : Polynomial.aeval z p = 0 := by rw [haeval_eq]; exact hz
        have := congrArg (Polynomial.aeval z) hdiv
        simp only [map_add, map_mul, hQ_aeval, zero_mul, add_zero, hp_aeval] at this
        exact this
      rw [hr_eq] at hr_aeval
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap] at hr_aeval
      have hc1 : r.coeff 1 = 0 := by
        have him := congrArg Complex.im hr_aeval
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero, Complex.zero_im] at him
        exact (mul_eq_zero.mp him).resolve_right hzim
      have hc0 : r.coeff 0 = 0 := by
        have hre := congrArg Complex.re hr_aeval
        simp only [hc1, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
          Complex.zero_re] at hre
        exact hre
      have hr0 : r = 0 := by rw [hr_eq, hc0, hc1]; simp
      have hp_fac : p = Q * h := by rw [← hdiv, hr0, zero_add]
      have hh_ne : h ≠ 0 := fun hz' ↦ hp_ne (by simp [hp_fac, hz'])
      have hh_nonneg (x : ℝ) : 0 ≤ h.eval x := by
        have hpx := hp x
        rw [hp_fac, Polynomial.eval_mul] at hpx
        have hQx : 0 < Q.eval x := by
          simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)
        nlinarith
      have hdeg_lt : h.natDegree < n := by
        have := congrArg Polynomial.natDegree hp_fac
        rw [hn, hQ_monic.natDegree_mul' hh_ne, hQ_deg] at this
        omega
      obtain ⟨f, g, hfg⟩ := ih h.natDegree hdeg_lt h rfl hh_nonneg
      refine ⟨(Polynomial.X - Polynomial.C a) * f - Polynomial.C b * g,
        (Polynomial.X - Polynomial.C a) * g + Polynomial.C b * f, ?_⟩
      rw [hp_fac, hfg]
      simp only [Q, map_pow]
      ring

/-- Substitution form of the univariate SOS characterization: if a univariate real polynomial
`p : ℝ[X]` is pointwise nonnegative on `ℝ`, then for any multivariate polynomial `q`, `p(q)` is
a sum of two squares of total degree at most `p.natDegree * q.totalDegree`. -/
theorem isPolySOS_aeval_univariate_of_nonneg {p : Polynomial ℝ}
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) (q : MvPolynomial σ ℝ) :
    IsPolySOS (p.natDegree * q.totalDegree) (Polynomial.aeval q p) := by
  obtain ⟨f, g, hfg⟩ := exists_sq_add_sq_of_eval_nonneg p hp
  obtain ⟨hf, hg⟩ := two_mul_natDegree_le_of_eq_sq_add_sq hfg
  refine ⟨[Polynomial.aeval q f, Polynomial.aeval q g], ?_, ?_⟩
  · simp [hfg]
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · calc
        2 * (Polynomial.aeval q f).totalDegree
            ≤ 2 * (f.natDegree * q.totalDegree) :=
          Nat.mul_le_mul_left 2 (totalDegree_aeval_polynomial_le f q)
        _ = (2 * f.natDegree) * q.totalDegree := by ring
        _ ≤ p.natDegree * q.totalDegree := Nat.mul_le_mul_right _ hf
    · calc
        2 * (Polynomial.aeval q g).totalDegree
            ≤ 2 * (g.natDegree * q.totalDegree) :=
          Nat.mul_le_mul_left 2 (totalDegree_aeval_polynomial_le g q)
        _ = (2 * g.natDegree) * q.totalDegree := by ring
        _ ≤ p.natDegree * q.totalDegree := Nat.mul_le_mul_right _ hg

/-- Every pointwise nonnegative univariate real polynomial `p : ℝ[X]` is SOS of degree at most
`p.natDegree`. -/
theorem isPolySOS_univariate_of_nonneg {p : Polynomial ℝ} (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    IsPolySOS p.natDegree (Polynomial.aeval (X () : MvPolynomial Unit ℝ) p) := by
  simpa using isPolySOS_aeval_univariate_of_nonneg hp (X () : MvPolynomial Unit ℝ)

/-- Homogenization of a univariate polynomial `f` of degree at most `m` into a degree-`m`
homogeneous bivariate polynomial `∑_{i=0}^m f_i X₀^i X₁^(m-i)`. -/
private noncomputable def homogenizeBiv (m : ℕ) (f : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ Finset.range (m + 1), C (f.coeff i) * X 0 ^ i * X 1 ^ (m - i)

private lemma totalDegree_homogenizeBiv_le (m : ℕ) (f : Polynomial ℝ) :
    (homogenizeBiv m f).totalDegree ≤ m := by
  refine totalDegree_finsetSum_le fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    (C (f.coeff i) * X (0 : Fin 2) ^ i * X 1 ^ (m - i)).totalDegree
        ≤ (C (f.coeff i) * X (0 : Fin 2) ^ i).totalDegree + (X (1 : Fin 2) ^ (m - i)).totalDegree :=
      totalDegree_mul _ _
    _ ≤ ((C (f.coeff i)).totalDegree + (X (0 : Fin 2) ^ i).totalDegree) +
        (X (1 : Fin 2) ^ (m - i)).totalDegree :=
      Nat.add_le_add_right (totalDegree_mul _ _) _
    _ ≤ (0 + i * 1) + (m - i) * 1 := by
      have h1 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ i).totalDegree ≤ i * 1 := by
        simp
      have h2 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (m - i)).totalDegree ≤ (m - i) * 1 := by
        simp
      simp only [totalDegree_C]
      omega
    _ = m := by omega

private lemma eval_homogenizeBiv {m : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ m) (x y : ℝ)
    (hy : y ≠ 0) : eval ![x, y] (homogenizeBiv m f) = y ^ m * f.eval (x / y) := by
  rw [homogenizeBiv, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, eval_C, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_pow]
  have hpow : y ^ m = y ^ i * y ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le hi']
  rw [hpow]
  field_simp [hy]

/-- Every homogeneous bivariate real polynomial that is pointwise nonnegative on `ℝ²` is a sum of
squares of total degree at most its homogeneous degree. -/
theorem isPolySOS_bivariate_homogeneous_of_nonneg {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hhom : p.IsHomogeneous d) (hp : ∀ x y : ℝ, 0 ≤ eval ![x, y] p) :
    IsPolySOS d p := by
  by_cases hp0 : p = 0
  · subst hp0
    exact isPolySOS_zero d
  have hd_even : Even d := by
    by_contra hodd
    have hodd' : Odd d := Nat.not_even_iff_odd.mp hodd
    have hzero : p = 0 := MvPolynomial.funext fun v ↦ by
      have hv : v = ![v 0, v 1] := by
        ext i; fin_cases i <;> rfl
      have hpos := hp (v 0) (v 1)
      have hneg := hp (-v 0) (-v 1)
      have hscale : eval ![-v 0, -v 1] p = (-1 : ℝ) ^ d * eval ![v 0, v 1] p := by
        have hvec : ![-v 0, -v 1] = (-1 : ℝ) • ![v 0, v 1] := by
          ext i; fin_cases i <;> simp
        rw [hvec, hhom.eval_smul]
      rw [hscale, hodd'.neg_one_pow, neg_one_mul] at hneg
      rw [hv, map_zero]
      linarith
    exact hp0 hzero
  obtain ⟨m, rfl⟩ := hd_even
  have heval_aeval (φ : Fin 2 → Polynomial ℝ) (r : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
      (aeval φ r).eval t = eval (fun i ↦ (φ i).eval t) r := by
    have hcomp : (Polynomial.aeval (R := ℝ) t).comp (aeval φ) =
        aeval (fun i ↦ (φ i).eval t) := by
      ext i
      simp
    exact AlgHom.congr_fun hcomp r
  let q : Polynomial ℝ := aeval ![Polynomial.X, (1 : Polynomial ℝ)] p
  have hq_eval (t : ℝ) : q.eval t = eval ![t, 1] p := by
    rw [heval_aeval]
    exact congrArg (fun v ↦ eval v p) (by ext i; fin_cases i <;> simp)
  have hq_nonneg : ∀ t : ℝ, 0 ≤ q.eval t := fun t ↦ hq_eval t ▸ hp t 1
  have hq_deg : q.natDegree ≤ m + m := by
    rw [show q = aeval ![Polynomial.X, (1 : Polynomial ℝ)] p from rfl, aeval_def, eval₂_eq']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
    have hsum : ∑ i : Fin 2, e i = m + m := by
      have h1 : ∑ i ∈ e.support, e i = m + m := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp he)
      rw [← h1]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    have hC : (algebraMap ℝ (Polynomial ℝ) (p.coeff e) *
        ∏ i : Fin 2, (![Polynomial.X, (1 : Polynomial ℝ)] i) ^ e i).natDegree ≤
        (∏ i : Fin 2, (![Polynomial.X, (1 : Polynomial ℝ)] i) ^ e i).natDegree := by
      rw [Polynomial.algebraMap_eq]
      exact Polynomial.natDegree_C_mul_le _ _
    refine hC.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc
      ∑ i : Fin 2, ((![Polynomial.X, (1 : Polynomial ℝ)] i) ^ e i).natDegree
          ≤ ∑ i : Fin 2, e i := Finset.sum_le_sum fun i _ ↦ by
            fin_cases i
            · simp
            · simp
      _ = m + m := hsum
  obtain ⟨f, g, hfg⟩ := exists_sq_add_sq_of_eval_nonneg q hq_nonneg
  obtain ⟨hf_deg, hg_deg⟩ := two_mul_natDegree_le_of_eq_sq_add_sq hfg
  have hfm : f.natDegree ≤ m := by omega
  have hgm : g.natDegree ≤ m := by omega
  let A := homogenizeBiv m f
  let B := homogenizeBiv m g
  have hp_eq : p = A ^ 2 + B ^ 2 := by
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    let r : Polynomial ℝ := aeval ![Polynomial.C (v 0), Polynomial.X] (p - (A ^ 2 + B ^ 2))
    have hr_eval (y : ℝ) : r.eval y = eval ![v 0, y] (p - (A ^ 2 + B ^ 2)) := by
      rw [heval_aeval]
      exact congrArg (fun w ↦ eval w (p - (A ^ 2 + B ^ 2))) (by ext i; fin_cases i <;> simp)
    have hr_zero_of_ne (y : ℝ) (hy : y ≠ 0) : r.eval y = 0 := by
      rw [hr_eval, map_sub, map_add, map_pow, map_pow,
        eval_homogenizeBiv hfm (v 0) y hy, eval_homogenizeBiv hgm (v 0) y hy]
      have hhom_eval : eval ![v 0, y] p = y ^ (m + m) * eval ![v 0 / y, 1] p := by
        have hvec : ![v 0, y] = y • ![v 0 / y, 1] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hy]
        rw [hvec, hhom.eval_smul]
      rw [hhom_eval, ← hq_eval, hfg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow]
      rw [pow_add]
      ring
    have hr_zero : r = 0 := by
      by_contra hr0
      have hfin : (r.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      have hinf : ({0}ᶜ : Set ℝ).Infinite := (Set.finite_singleton 0).infinite_compl
      obtain ⟨y, hy0, hyr⟩ := (hinf.sdiff hfin).nonempty
      have hroot : y ∈ r.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0]
        exact hr_zero_of_ne y hy0
      exact hyr hroot
    have h0 := hr_eval (v 1)
    rw [hr_zero, Polynomial.eval_zero, map_sub] at h0
    linarith
  refine ⟨[A, B], by simp [hp_eq], ?_⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · dsimp only [A]; have := totalDegree_homogenizeBiv_le m f; omega
  · dsimp only [B]; have := totalDegree_homogenizeBiv_le m g; omega

/-- For `c ≥ 0`, `k ≥ 1`, and any degree-`≤ 1` polynomial `q`, `{q - C c ≥ 0}` has a degree-`k`
SOS derivation of `q ^ k - C (c ^ k) ≥ 0`. -/
theorem sosProves_powers_of_linear {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k)
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ 1) :
    SOSProves {q - C c} ∅ k (q ^ k - C (c ^ k)) := by
  have hexp : q ^ k - C (c ^ k) =
      ∑ i ∈ Finset.Icc 1 k, C ((k.choose i : ℝ) * c ^ (k - i)) * (q - C c) ^ i := by
    have h1 : q ^ k = ((q - C c) + C c) ^ k := by ring
    rw [h1, add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1)]
    have h0 : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := rfl
    rw [h0]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      C_pow]
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [C_mul, C_pow, C_eq_natCast]
    ring
  rw [hexp]
  refine sosProves_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hcoeff : 0 ≤ (k.choose i : ℝ) * c ^ (k - i) := by positivity
  have hqc_deg : (q - C c).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le hq ?_)
    simp
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (q - C c) ^ (m + m) = ((q - C c) ^ m) ^ 2 := by ring
    rw [hpow]
    have hdeg : 2 * ((q - C c) ^ m).totalDegree ≤ k := by
      have h1 := totalDegree_pow (q - C c) m
      have h2 : m * (q - C c).totalDegree ≤ m := by nlinarith
      omega
    exact ((isPolySOS_sq hdeg).const_mul hcoeff).sosProves
  · have hpow : C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1))) *
        (q - C c) ^ (2 * m + 1) =
        (C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1))) *
          ((q - C c) ^ m) ^ 2) * (q - C c) := by ring
    rw [hpow]
    refine ⟨0, [((C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1))) *
        ((q - C c) ^ m) ^ 2), q - C c)], [], isPolySOS_zero k, ?_, by simp, by simp⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine ⟨Set.mem_singleton _, ?_, ?_⟩
    · refine ⟨[C (Real.sqrt ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1)))) *
          (q - C c) ^ m], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_pow,
        ← C_pow, Real.sq_sqrt hcoeff]
    · have h1 : (C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1))) *
          ((q - C c) ^ m) ^ 2 * (q - C c)).totalDegree =
          (C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1))) *
            (q - C c) ^ (2 * m + 1)).totalDegree := by
        congr 1; ring
      rw [h1]
      calc
        (C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1))) *
            (q - C c) ^ (2 * m + 1)).totalDegree
            ≤ (C ((k.choose (2 * m + 1) : ℝ) * c ^ (k - (2 * m + 1)))).totalDegree +
              ((q - C c) ^ (2 * m + 1)).totalDegree := totalDegree_mul _ _
        _ ≤ 0 + (2 * m + 1) * (q - C c).totalDegree := by
          rw [totalDegree_C]
          exact Nat.add_le_add_left (totalDegree_pow (q - C c) (2 * m + 1)) 0
        _ ≤ k := by nlinarith

/-- Univariate specialization: for `c ≥ 0` and `k ≥ 1`, `{X - C c ≥ 0}` has a degree-`k` SOS
derivation of `X ^ k - C (c ^ k) ≥ 0`. -/
theorem sosProves_powers {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    SOSProves {(X () : MvPolynomial Unit ℝ) - C c} ∅ k (X () ^ k - C (c ^ k)) :=
  sosProves_powers_of_linear hc hk (by simp)

/-- For any `k : ℕ`, the midpoint convexity gap `(X₀^(2k) + X₁^(2k))/2 - ((X₀ + X₁)/2)^(2k)` is
a degree-`2k` sum of squares. -/
theorem isPolySOS_evenPow_midpoint (k : ℕ) :
    IsPolySOS (2 * k)
      (C (1 / 2 : ℝ) * (X (0 : Fin 2) ^ (2 * k) + X 1 ^ (2 * k)) -
        (C (1 / 2 : ℝ) * (X 0 + X 1)) ^ (2 * k)) := by
  have hhom : (C (1 / 2 : ℝ) * (X (0 : Fin 2) ^ (2 * k) + X 1 ^ (2 * k)) -
      (C (1 / 2 : ℝ) * (X 0 + X 1)) ^ (2 * k)).IsHomogeneous (2 * k) := by
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    have h1 : (C (1 / 2 : ℝ) * (X (0 : Fin 2) ^ (2 * k) + X 1 ^ (2 * k))).IsHomogeneous
        (2 * k) := by
      simpa using (isHomogeneous_C (Fin 2) (1 / 2 : ℝ)).mul
        ((hX0.pow (2 * k)).add (hX1.pow (2 * k)))
    have h2 : ((C (1 / 2 : ℝ) * (X (0 : Fin 2) + X 1)) ^ (2 * k)).IsHomogeneous (2 * k) := by
      have hlin : (C (1 / 2 : ℝ) * (X (0 : Fin 2) + X 1)).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) (1 / 2 : ℝ)).mul (hX0.add hX1)
      simpa using hlin.pow (2 * k)
    exact h1.sub h2
  refine isPolySOS_bivariate_homogeneous_of_nonneg hhom fun x y ↦ ?_
  simp only [map_sub, map_mul, eval_C, map_add, map_pow, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ (2 * k)) :=
    Even.convexOn_pow (even_two_mul k)
  have h := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (x + y) = 1 / 2 * x + 1 / 2 * y by ring]
  linarith

/-- Midpoint convexity SOS certificate applied to any two degree-`≤ 1` polynomials `P, Q`. -/
theorem isPolySOS_evenPow_midpoint_of_linear (k : ℕ) {P Q : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1) :
    IsPolySOS (2 * k)
      (C (1 / 2 : ℝ) * (P ^ (2 * k) + Q ^ (2 * k)) - (C (1 / 2 : ℝ) * (P + Q)) ^ (2 * k)) := by
  have h := (isPolySOS_evenPow_midpoint k).aeval_linear ![P, Q] fun i ↦ by
    fin_cases i <;> assumption
  simpa [map_sub, map_mul, map_add, map_pow, aeval_C, aeval_X] using h

end Certificates

end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares
