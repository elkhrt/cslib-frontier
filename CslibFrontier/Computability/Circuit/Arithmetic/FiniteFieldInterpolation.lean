module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Field Lagrange Interpolation Gadgets for Arithmetic Circuits and Formulas

This module develops characteristic-free Lagrange interpolation gadgets for unbounded fan-in
arithmetic circuits (`Cslib.Circuits.Arithmetic.SPCircuit`) and formulas
(`Cslib.Circuits.Arithmetic.SPFormula`) over any field `K` (finite or infinite, of arbitrary
characteristic) with sufficiently many distinct points.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.homogSubset`: degree-`i` homogeneous component
  with respect to a variable subset `S`.
* `CslibFrontier.Computability.Circuit.Arithmetic.spCoeffLast`, `spHomogSubset`, `spLowPart`,
  `spDerivLast`, `spHasseDerivLast`: constant-depth interpolation gadgets for `SPCircuit`.
* `CslibFrontier.Computability.Circuit.Arithmetic.formulaCoeffLast`, `formulaLowPart`,
  `formulaEvalPoly`, `formulaHasseDerivLast`: interpolation gadgets for `SPFormula`.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.interpolation_coeff`: coefficient extraction
  over an arbitrary commutative `K`-algebra via Lagrange basis weights.
* `CslibFrontier.Computability.Circuit.Arithmetic.homogSubset_eq_sum_eval`,
  `CslibFrontier.Computability.Circuit.Arithmetic.iterate_derivative_eq_sum_eval`,
  `CslibFrontier.Computability.Circuit.Arithmetic.hasseDeriv_eq_sum_eval`: algebraic identities
  and circuit/formula complexity bounds for homogeneous components, partial derivatives, and
  Hasse derivatives.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section HomogSubset

variable {K : Type*} [CommSemiring K]

/-- The degree-`i` homogeneous component of `p` with respect to the variable subset `S`. -/
noncomputable def homogSubset {σ : Type*} (S : Finset σ) (i : ℕ)
    (p : MvPolynomial σ K) : MvPolynomial σ K := by
  classical
  exact ∑ m ∈ p.support with (∑ x ∈ S, m x) = i, monomial m (p.coeff m)

theorem coeff_homogSubset {σ : Type*} (S : Finset σ) (i : ℕ)
    (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (homogSubset S i p).coeff m = if (∑ x ∈ S, m x) = i then p.coeff m else 0 := by
  classical
  rw [homogSubset, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro hnot; exact absurd (mem_filter.mpr ⟨hm, h⟩) hnot
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m := fun heq => hm (heq ▸ (mem_filter.mp hb).1)
      simp [hne]
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ m := fun heq => h (heq ▸ (mem_filter.mp hb).2)
    simp [hne]

/-- When `S = Finset.univ`, `homogSubset` coincides with `MvPolynomial.homogeneousComponent`. -/
theorem homogSubset_univ {σ : Type*} [Fintype σ] (i : ℕ) (p : MvPolynomial σ K) :
    homogSubset (Finset.univ : Finset σ) i p = homogeneousComponent i p := by
  ext m
  rw [coeff_homogSubset, coeff_homogeneousComponent]
  have hdeg : ∑ x : σ, m x = m.degree := by
    rw [Finsupp.degree_apply]
    change ∑ x : σ, m x = ∑ x ∈ m.support, m x
    exact (Finset.sum_subset (subset_univ _) fun x _ hx => Finsupp.notMem_support_iff.mp hx).symm
  rw [hdeg]

end HomogSubset

section Interpolation

variable {K : Type*} [Field K] {n : ℕ}

/-- Over a commutative `K`-algebra `R` and distinct
interpolation points `v : Fin (d + 1) ↪ K`, each coefficient `f.coeff i` of a polynomial
`f ∈ R[t]` of degree at most `d` is a fixed `K`-linear combination of
`f.eval (algebraMap K R (v j))` with weights independent of `f`. -/
theorem interpolation_coeff {R : Type*} [CommSemiring R] [Algebra K R] {d : ℕ}
    (v : Fin (d + 1) ↪ K) (i : ℕ) :
    ∃ β : Fin (d + 1) → K, ∀ f : Polynomial R, f.natDegree ≤ d →
      f.coeff i = ∑ j : Fin (d + 1), β j • f.eval (algebraMap K R (v j)) := by
  refine ⟨fun j => (Lagrange.basis univ v j).coeff i, fun f hf => ?_⟩
  exact Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ) v.injective.injOn
    (by simpa using Nat.lt_succ_of_le hf) i

/-- Scaling variables in `S` by `a` scales each `S`-homogeneous component of degree `k` by
`a ^ k`. -/
theorem aeval_scaleSubset_eq_sum {σ : Type*} [DecidableEq σ] (S : Finset σ)
    {p : MvPolynomial σ K} {d : ℕ} (hd : p.totalDegree ≤ d) (a : K) :
    aeval (fun x => if x ∈ S then MvPolynomial.C a * X x else X x) p =
      ∑ k ∈ range (d + 1), MvPolynomial.C a ^ k * homogSubset S k p := by
  classical
  have hle : ∀ m ∈ p.support, ∑ x ∈ S, m x ≤ d := fun m hm => by
    calc ∑ x ∈ S, m x ≤ ∑ x ∈ m.support, m x := by
          rw [← sum_filter_add_sum_filter_not S (· ∈ m.support)]
          have h0 : ∑ x ∈ S.filter (· ∉ m.support), m x = 0 :=
            sum_eq_zero fun x hx => Finsupp.notMem_support_iff.mp (mem_filter.mp hx).2
          rw [h0, add_zero]
          exact sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)
      _ = m.degree := (Finsupp.degree_apply m).symm
      _ ≤ p.totalDegree := le_totalDegree hm
      _ ≤ d := hd
  calc aeval (fun x => if x ∈ S then MvPolynomial.C a * X x else X x) p
      = ∑ m ∈ p.support, MvPolynomial.C a ^ (∑ x ∈ S, m x) * monomial m (p.coeff m) := by
        conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
        have hsplit : ∏ x ∈ m.support, (if x ∈ S then MvPolynomial.C a * X x else X x) ^ m x =
            (∏ x ∈ m.support, (if x ∈ S then MvPolynomial.C a ^ m x else 1)) *
            (∏ x ∈ m.support, X x ^ m x) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun x _ => ?_
          split_ifs <;> simp [mul_pow]
        have hpow : ∏ x ∈ m.support,
            (if x ∈ S then MvPolynomial.C a ^ m x else (1 : MvPolynomial σ K)) =
            MvPolynomial.C a ^ (∑ x ∈ S, m x) := by
          rw [← prod_filter, prod_pow_eq_pow_sum]
          congr 1
          rw [← sum_filter_add_sum_filter_not S (· ∈ m.support)]
          have h0 : ∑ x ∈ S.filter (· ∉ m.support), m x = 0 :=
            sum_eq_zero fun x hx => Finsupp.notMem_support_iff.mp (mem_filter.mp hx).2
          rw [h0, add_zero]
          refine sum_congr ?_ fun _ _ => rfl
          ext x; simp [and_comm]
        rw [hsplit, hpow]
        ring
    _ = ∑ k ∈ range (d + 1), MvPolynomial.C a ^ k * homogSubset S k p := by
        rw [← sum_fiberwise_of_maps_to (fun m hm => mem_range_succ_iff.mpr (hle m hm))]
        refine sum_congr rfl fun k _ => ?_
        rw [homogSubset, mul_sum]
        exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]

/-- Extracting the degree-`i` homogeneous
component with respect to a subset `S` of variables as a fixed linear combination of scaled
evaluations. -/
theorem homogSubset_eq_sum_eval {σ : Type*} [DecidableEq σ] {d : ℕ} (v : Fin (d + 1) ↪ K)
    (S : Finset σ) (i : ℕ) {p : MvPolynomial σ K} (hd : p.totalDegree ≤ d) :
    homogSubset S i p = ∑ j : Fin (d + 1),
      (Lagrange.basis univ v j).coeff i •
        aeval (fun x => if x ∈ S then MvPolynomial.C (v j) * X x else X x) p := by
  let Q : Polynomial (MvPolynomial σ K) :=
    ∑ k ∈ range (d + 1), Polynomial.C (homogSubset S k p) * Polynomial.X ^ k
  have hQdeg : Q.natDegree < #(univ : Finset (Fin (d + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le <| Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range_succ_iff.mp hk)
  have hQcoeff : Q.coeff i = homogSubset S i p := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with hi
    · rfl
    · ext m
      rw [coeff_homogSubset]
      change 0 = _
      split_ifs with hm
      · refine (coeff_eq_zero_of_totalDegree_lt ?_).symm
        by_contra hle
        push Not at hle
        have hsum : ∑ x ∈ S, m x ≤ ∑ x ∈ m.support, m x := by
          rw [← sum_filter_add_sum_filter_not S (· ∈ m.support)]
          have h0 : ∑ x ∈ S.filter (· ∉ m.support), m x = 0 :=
            sum_eq_zero fun x hx => Finsupp.notMem_support_iff.mp (mem_filter.mp hx).2
          rw [h0, add_zero]
          exact sum_le_sum_of_subset fun x hx => (mem_filter.mp hx).2
        omega
      · rfl
  have hQeval (a : K) : Q.eval (MvPolynomial.C a) =
      aeval (fun x => if x ∈ S then MvPolynomial.C a * X x else X x) p := by
    rw [aeval_scaleSubset_eq_sum S hd, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [← hQcoeff, Lagrange.coeff_eq_sum_coeff_basis_smul_eval (v := v) v.injective.injOn hQdeg i]
  exact sum_congr rfl fun j _ => by rw [algebraMap_eq, hQeval]

/-- **Lagrange interpolation identity over an algebra**: any polynomial `P ∈ R[y]` of degree at
most `d` equals `∑ j, L_j(y) * P(v j)`. -/
theorem poly_eq_sum_basis_mul_eval {R : Type*} [CommSemiring R] [Algebra K R] {d : ℕ}
    (v : Fin (d + 1) ↪ K) {P : Polynomial R} (hP : P.natDegree ≤ d) :
    P = ∑ j : Fin (d + 1),
      (Lagrange.basis univ v j).map (algebraMap K R) *
        Polynomial.C (P.eval (algebraMap K R (v j))) := by
  ext i
  rw [Polynomial.finsetSum_coeff,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ) v.injective.injOn
      (by simpa using Nat.lt_succ_of_le hP) i]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]

/-- The `i`-th partial derivative in `y`
is a fixed `K[y]`-linear combination of the evaluations at `d + 1` distinct points. -/
theorem iterate_derivative_eq_sum_eval {R : Type*} [CommSemiring R] [Algebra K R] {d : ℕ}
    (v : Fin (d + 1) ↪ K) (i : ℕ) {P : Polynomial R} (hP : P.natDegree ≤ d) :
    Polynomial.derivative^[i] P = ∑ j : Fin (d + 1),
      (Polynomial.derivative^[i] (Lagrange.basis univ v j)).map (algebraMap K R) *
        Polynomial.C (P.eval (algebraMap K R (v j))) := by
  have hiter : ∀ k (q : Polynomial R) (r : R),
      Polynomial.derivative^[k] (q * Polynomial.C r) =
        (Polynomial.derivative^[k] q) * Polynomial.C r := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro q r
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, Polynomial.derivative_C,
        mul_zero, add_zero, Function.iterate_succ_apply']
  have hsum : ∀ k (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → Polynomial R),
      Polynomial.derivative^[k] (∑ j ∈ s, f j) = ∑ j ∈ s, Polynomial.derivative^[k] (f j) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro s f
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact sum_congr rfl fun j _ => (Function.iterate_succ_apply' _ _ _).symm
  conv_lhs => rw [poly_eq_sum_basis_mul_eval v hP]
  rw [hsum]
  refine sum_congr rfl fun j _ => ?_
  rw [hiter, Polynomial.iterate_derivative_map]

/-- The `i`-th Hasse derivative in `y` is a
fixed `K[y]`-linear combination of the evaluations at `d + 1` distinct points. -/
theorem hasseDeriv_eq_sum_eval {R : Type*} [CommSemiring R] [Algebra K R] {d : ℕ}
    (v : Fin (d + 1) ↪ K) (i : ℕ) {P : Polynomial R} (hP : P.natDegree ≤ d) :
    Polynomial.hasseDeriv i P = ∑ j : Fin (d + 1),
      (Polynomial.hasseDeriv i (Lagrange.basis univ v j)).map (algebraMap K R) *
        Polynomial.C (P.eval (algebraMap K R (v j))) := by
  conv_lhs => rw [poly_eq_sum_basis_mul_eval v hP]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
    mul_comm, Polynomial.hasseDeriv_map]

/-! ### Circuit interpolation gadgets over arbitrary sufficiently large fields -/

/-- Circuit extracting `[y ^ i]` from a circuit `c` in `n + 1` variables using `r + 1` distinct
interpolation points `v : Fin (r + 1) ↪ K`. -/
noncomputable def spCoeffLast {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : SPCircuit K n :=
  spSumOn univ (fun j => (Lagrange.basis univ v j).coeff i) fun j =>
    spCompactSubst (spConstInput (Fin.lastCases (.inr (v j)) .inl)) c

theorem polynomial_spCoeffLast {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    {c : SPCircuit K (n + 1)} (hr : (lastVariableEquiv K n c.polynomial).natDegree ≤ r) :
    (spCoeffLast v i c).polynomial = (lastVariableEquiv K n c.polynomial).coeff i := by
  rw [spCoeffLast, polynomial_spSumOn,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ) v.injective.injOn
      (by simpa using Nat.lt_succ_of_le hr) i]
  refine sum_congr rfl fun j _ => ?_
  rw [polynomial_spCompactSubst, smul_eq_C_mul, algebraMap_eq, eval_lastVariableEquiv]
  congr 2
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

theorem circuitWireSize_spCoeffLast_le {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) :
    circuitWireSize (spCoeffLast v i c) ≤
      (r + 1) * (2 * circuitWireSize c + 2) + (r + 2) := by
  rw [spCoeffLast, circuitWireSize_spSumOn, card_univ, Fintype.card_fin]
  have hterm : ∀ j : Fin (r + 1),
      circuitWireSize (spCompactSubst (spConstInput (Fin.lastCases (.inr (v j)) .inl)) c) ≤
        2 * circuitWireSize c + 2 := fun j => by
    have := circuitWireSize_spCompactSubst_le (W := 1)
      (spConstInput (Fin.lastCases (.inr (v j)) .inl)) c (circuitWireSize_spConstInput_le _)
    omega
  have hsum := (sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans_eq
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  omega

theorem depth_spCoeffLast_le {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) :
    (spCoeffLast v i c).depth ≤ c.depth + 2 := by
  refine depth_spSumOn_le _ _ _ fun j _ => ?_
  exact depth_spCompactSubst_le (D := 1) _ c (depth_spConstInput_le _)

theorem productDepth_spCoeffLast_le {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) :
    (spCoeffLast v i c).productDepth ≤ c.productDepth :=
  productDepth_spSumOn_le _ _ _ fun j _ => by
    simpa using productDepth_spCompactSubst_le (D := 0) _ c fun k =>
      (productDepth_spConstInput _ k).le

/-- Circuit extracting `homogSubset S i c.polynomial` using `d + 1` distinct interpolation
points `v : Fin (d + 1) ↪ K`. -/
noncomputable def spHomogSubset {d : ℕ} (v : Fin (d + 1) ↪ K) (S : Finset (Fin n)) (i : ℕ)
    (c : SPCircuit K n) : SPCircuit K n :=
  spSumOn univ (fun j => (Lagrange.basis univ v j).coeff i) fun j =>
    spCompactSubst (fun k => if k ∈ S then spAffineInput id (fun _ => v j) 0 k else spVar k) c

theorem polynomial_spHomogSubset {d : ℕ} (v : Fin (d + 1) ↪ K) (S : Finset (Fin n)) (i : ℕ)
    {c : SPCircuit K n} (hd : c.polynomial.totalDegree ≤ d) :
    (spHomogSubset v S i c).polynomial = homogSubset S i c.polynomial := by
  rw [spHomogSubset, polynomial_spSumOn, homogSubset_eq_sum_eval v S i hd]
  refine sum_congr rfl fun j _ => ?_
  rw [polynomial_spCompactSubst, smul_eq_C_mul]
  congr 1
  refine congrArg (fun f => aeval f c.polynomial) ?_
  funext k
  by_cases hk : k ∈ S <;> simp [hk]

theorem circuitWireSize_spHomogSubset_le {d : ℕ} (v : Fin (d + 1) ↪ K) (S : Finset (Fin n))
    (i : ℕ) (c : SPCircuit K n) :
    circuitWireSize (spHomogSubset v S i c) ≤
      (d + 1) * (5 * circuitWireSize c + 5) + (d + 2) := by
  rw [spHomogSubset, circuitWireSize_spSumOn, card_univ, Fintype.card_fin]
  have hterm : ∀ j : Fin (d + 1),
      circuitWireSize (spCompactSubst
        (fun k => if k ∈ S then spAffineInput id (fun _ => v j) 0 k else spVar k) c) ≤
        5 * circuitWireSize c + 5 := fun j => by
    have := circuitWireSize_spCompactSubst_le (W := 4)
      (fun k => if k ∈ S then spAffineInput id (fun _ => v j) 0 k else spVar k) c
      (fun k => by split_ifs <;> simp)
    omega
  have hsum := (sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans_eq
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  omega

theorem depth_spHomogSubset_le {d : ℕ} (v : Fin (d + 1) ↪ K) (S : Finset (Fin n)) (i : ℕ)
    (c : SPCircuit K n) : (spHomogSubset v S i c).depth ≤ c.depth + 3 :=
  depth_spSumOn_le _ _ _ fun j _ =>
    depth_spCompactSubst_le (D := 2) _ c fun k => by
      split_ifs
      · exact depth_spAffineInput_le _ _ _ k
      · simp

theorem productDepth_spHomogSubset_le {d : ℕ} (v : Fin (d + 1) ↪ K) (S : Finset (Fin n)) (i : ℕ)
    (c : SPCircuit K n) : (spHomogSubset v S i c).productDepth ≤ c.productDepth :=
  productDepth_spSumOn_le _ _ _ fun j _ => by
    simpa using productDepth_spCompactSubst_le (D := 0) _ c fun k => by
      split_ifs
      · exact (productDepth_spAffineInput _ _ _ k).le
      · simp

private theorem truncateTotalDegree_eq_sum_homogSubset (D : ℕ) (p : MvPolynomial (Fin n) K) :
    truncateTotalDegree D p = ∑ i ∈ range (D + 1), homogSubset univ i p := by
  ext m
  rw [coeff_truncateTotalDegree, coeff_sum]
  simp only [homogSubset_univ, coeff_homogeneousComponent, Finset.sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Circuit computing the total-degree truncation `truncateTotalDegree D c.polynomial` using
`r + 1` distinct interpolation points `v : Fin (r + 1) ↪ K`. -/
noncomputable def spLowPart {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ) (c : SPCircuit K n) :
    SPCircuit K n :=
  spSumOn univ (fun j => ∑ i ∈ range (D + 1), (Lagrange.basis univ v j).coeff i) fun j =>
    spCompactSubst (spAffineInput id (fun _ => v j) 0) c

theorem polynomial_spLowPart {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ) {c : SPCircuit K n}
    (hr : c.polynomial.totalDegree ≤ r) :
    (spLowPart v D c).polynomial = truncateTotalDegree D c.polynomial := by
  rw [truncateTotalDegree_eq_sum_homogSubset, spLowPart, polynomial_spSumOn]
  have hterm (i : ℕ) : homogSubset univ i c.polynomial =
      ∑ j : Fin (r + 1), MvPolynomial.C ((Lagrange.basis univ v j).coeff i) *
        (spCompactSubst (spAffineInput id (fun _ => v j) 0) c).polynomial := by
    rw [homogSubset_eq_sum_eval v univ i hr]
    refine sum_congr rfl fun j _ => ?_
    rw [polynomial_spCompactSubst, smul_eq_C_mul]
    congr 1
    refine congrArg (fun f => aeval f c.polynomial) ?_
    funext k
    simp
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, sum_mul]

theorem circuitWireSize_spLowPart_le {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ)
    (c : SPCircuit K n) :
    circuitWireSize (spLowPart v D c) ≤
      (r + 1) * (5 * circuitWireSize c + 5) + (r + 2) := by
  rw [spLowPart, circuitWireSize_spSumOn, card_univ, Fintype.card_fin]
  have hterm : ∀ j : Fin (r + 1),
      circuitWireSize (spCompactSubst (spAffineInput id (fun _ => v j) 0) c) ≤
        5 * circuitWireSize c + 5 := fun j => by
    have := circuitWireSize_spCompactSubst_le (W := 4)
      (spAffineInput id (fun _ => v j) 0) c (fun _ => by simp)
    omega
  have hsum := (sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans_eq
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  omega

theorem depth_spLowPart_le {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ) (c : SPCircuit K n) :
    (spLowPart v D c).depth ≤ c.depth + 3 :=
  depth_spSumOn_le _ _ _ fun _ _ =>
    depth_spCompactSubst_le (D := 2) _ c (depth_spAffineInput_le _ _ _)

theorem productDepth_spLowPart_le {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ) (c : SPCircuit K n) :
    (spLowPart v D c).productDepth ≤ c.productDepth :=
  productDepth_spSumOn_le _ _ _ fun _ _ => by
    simpa using productDepth_spCompactSubst_le (D := 0) _ c fun k =>
      (productDepth_spAffineInput _ _ _ k).le

/-- Helper circuit multiplying a univariate polynomial `q(y)` in the last variable by a circuit
`c` evaluated at `y = a`. -/
private noncomputable def spMulPolyLast (q : Polynomial K) (a : K)
    (c : SPCircuit K (n + 1)) : SPCircuit K (n + 1) :=
  spMul ![spEvalPoly q (spVar (Fin.last n)),
    spCompactSubst (spConstInput (Fin.lastCases (.inr a) (fun k => .inl k.castSucc))) c]

private theorem lastVariableEquiv_spMulPolyLast (q : Polynomial K) (a : K)
    (c : SPCircuit K (n + 1)) :
    lastVariableEquiv K n (spMulPolyLast q a c).polynomial =
      q.map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) *
        Polynomial.C ((lastVariableEquiv K n c.polynomial).eval (MvPolynomial.C a)) := by
  rw [spMulPolyLast, polynomial_spMul, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, polynomial_spEvalPoly, polynomial_spVar,
    polynomial_spCompactSubst, eval_lastVariableEquiv]
  congr 1
  · rw [Polynomial.aeval_eq_sum_range, map_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, smul_eq_C_mul, map_mul, lastVariableEquiv_C, map_pow,
      lastVariableEquiv_X_last]
  · have hsub : aeval (fun i : Fin (n + 1) =>
        (spConstInput (Fin.lastCases (Sum.inr a) fun k => Sum.inl k.castSucc) i).polynomial)
          c.polynomial =
        rename Fin.castSucc (aeval (Fin.lastCases (MvPolynomial.C a) X :
          Fin (n + 1) → MvPolynomial (Fin n) K) c.polynomial) := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
    rw [hsub]
    have hlv : ∀ p : MvPolynomial (Fin n) K,
        lastVariableEquiv K n (rename Fin.castSucc p) = Polynomial.C p := fun p => by
      have h : (lastVariableEquiv K n).toRingHom.comp (rename Fin.castSucc).toRingHom =
          Polynomial.C := by
        refine ringHom_ext (fun r => by simp) fun i => by simp
      exact RingHom.congr_fun h p
    exact hlv _

private theorem circuitWireSize_spMulPolyLast_le {d : ℕ} {q : Polynomial K}
    (hq : q.natDegree ≤ d) (a : K) (c : SPCircuit K (n + 1)) :
    circuitWireSize (spMulPolyLast q a c) ≤
      2 * (d + 1) ^ 2 + d + 2 * circuitWireSize c + 7 := by
  rw [spMulPolyLast, circuitWireSize_spMul, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h1 := circuitWireSize_spEvalPoly_le q (spVar (K := K) (Fin.last n))
  simp only [circuitWireSize_spVar, zero_add] at h1
  have h2 := circuitWireSize_spCompactSubst_le (W := 1)
    (spConstInput (Fin.lastCases (Sum.inr a) fun k => Sum.inl k.castSucc)) c
    (circuitWireSize_spConstInput_le _)
  have hqsq : (q.natDegree + 1) ^ 2 ≤ (d + 1) ^ 2 := by nlinarith
  nlinarith

private theorem depth_spMulPolyLast_le (q : Polynomial K) (a : K) (c : SPCircuit K (n + 1)) :
    (spMulPolyLast q a c).depth ≤ max c.depth 1 + 2 := by
  refine depth_spMul_le _ fun j => ?_
  fin_cases j
  · exact (depth_spEvalPoly_le q (spVar (Fin.last n))).trans (by simp)
  · exact (depth_spCompactSubst_le (D := 1) _ c (depth_spConstInput_le _)).trans (by omega)

private theorem productDepth_spMulPolyLast_le (q : Polynomial K) (a : K)
    (c : SPCircuit K (n + 1)) :
    (spMulPolyLast q a c).productDepth ≤ max c.productDepth 1 + 1 := by
  refine productDepth_spMul_le _ fun j => ?_
  fin_cases j
  · exact (productDepth_spEvalPoly_le q (spVar (Fin.last n))).trans (by simp)
  · exact (productDepth_spCompactSubst_le (D := 0) _ c fun k =>
      (productDepth_spConstInput _ k).le).trans (by omega)

private theorem natDegree_iterate_derivative_le (i : ℕ) (p : Polynomial K) :
    (Polynomial.derivative^[i] p).natDegree ≤ p.natDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans ih)

/-- Constant-depth circuit computing the `i`-th partial derivative in the last variable. -/
noncomputable def spDerivLast {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : SPCircuit K (n + 1) :=
  spSumOn univ (fun _ => 1) fun j =>
    spMulPolyLast (Polynomial.derivative^[i] (Lagrange.basis univ v j)) (v j) c

theorem lastVariableEquiv_spDerivLast {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    {c : SPCircuit K (n + 1)} (hd : (lastVariableEquiv K n c.polynomial).natDegree ≤ d) :
    lastVariableEquiv K n (spDerivLast v i c).polynomial =
      Polynomial.derivative^[i] (lastVariableEquiv K n c.polynomial) := by
  rw [spDerivLast, polynomial_spSumOn, map_sum, iterate_derivative_eq_sum_eval v i hd]
  refine sum_congr rfl fun j _ => ?_
  rw [C_1, one_mul, lastVariableEquiv_spMulPolyLast, algebraMap_eq]

theorem circuitWireSize_spDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) :
    circuitWireSize (spDerivLast v i c) ≤
      (d + 1) * (2 * (d + 1) ^ 2 + d + 2 * circuitWireSize c + 7) + (d + 2) := by
  rw [spDerivLast, circuitWireSize_spSumOn, card_univ, Fintype.card_fin]
  have hterm : ∀ j : Fin (d + 1),
      circuitWireSize (spMulPolyLast (Polynomial.derivative^[i] (Lagrange.basis univ v j))
        (v j) c) ≤ 2 * (d + 1) ^ 2 + d + 2 * circuitWireSize c + 7 := fun j => by
    refine circuitWireSize_spMulPolyLast_le ?_ _ c
    have hb : (Lagrange.basis univ v j).natDegree ≤ d := by
      rw [Lagrange.natDegree_basis (s := univ) v.injective.injOn (mem_univ j),
        card_univ, Fintype.card_fin]
      omega
    exact (natDegree_iterate_derivative_le i _).trans hb
  have hsum := (sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans_eq
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  omega

theorem depth_spDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : (spDerivLast v i c).depth ≤ c.depth + 4 :=
  (depth_spSumOn_le _ _ _ fun _ _ => depth_spMulPolyLast_le _ _ c).trans (by omega)

theorem productDepth_spDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : (spDerivLast v i c).productDepth ≤ c.productDepth + 2 :=
  (productDepth_spSumOn_le _ _ _ fun _ _ => productDepth_spMulPolyLast_le _ _ c).trans (by omega)

/-- Constant-depth circuit computing the `i`-th Hasse derivative in the last variable. -/
noncomputable def spHasseDerivLast {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : SPCircuit K (n + 1) :=
  spSumOn univ (fun _ => 1) fun j =>
    spMulPolyLast (Polynomial.hasseDeriv i (Lagrange.basis univ v j)) (v j) c

theorem lastVariableEquiv_spHasseDerivLast {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    {c : SPCircuit K (n + 1)} (hd : (lastVariableEquiv K n c.polynomial).natDegree ≤ d) :
    lastVariableEquiv K n (spHasseDerivLast v i c).polynomial =
      Polynomial.hasseDeriv i (lastVariableEquiv K n c.polynomial) := by
  rw [spHasseDerivLast, polynomial_spSumOn, map_sum, hasseDeriv_eq_sum_eval v i hd]
  refine sum_congr rfl fun j _ => ?_
  rw [C_1, one_mul, lastVariableEquiv_spMulPolyLast, algebraMap_eq]

theorem circuitWireSize_spHasseDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) :
    circuitWireSize (spHasseDerivLast v i c) ≤
      (d + 1) * (2 * (d + 1) ^ 2 + d + 2 * circuitWireSize c + 7) + (d + 2) := by
  rw [spHasseDerivLast, circuitWireSize_spSumOn, card_univ, Fintype.card_fin]
  have hterm : ∀ j : Fin (d + 1),
      circuitWireSize (spMulPolyLast (Polynomial.hasseDeriv i (Lagrange.basis univ v j))
        (v j) c) ≤ 2 * (d + 1) ^ 2 + d + 2 * circuitWireSize c + 7 := fun j => by
    refine circuitWireSize_spMulPolyLast_le ?_ _ c
    have hb : (Lagrange.basis univ v j).natDegree ≤ d := by
      rw [Lagrange.natDegree_basis (s := univ) v.injective.injOn (mem_univ j),
        card_univ, Fintype.card_fin]
      omega
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      have hlt : (Lagrange.basis univ v j).natDegree < m + i := by omega
      rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hsum := (sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans_eq
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  omega

theorem depth_spHasseDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : (spHasseDerivLast v i c).depth ≤ c.depth + 4 :=
  (depth_spSumOn_le _ _ _ fun _ _ => depth_spMulPolyLast_le _ _ c).trans (by omega)

theorem productDepth_spHasseDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (c : SPCircuit K (n + 1)) : (spHasseDerivLast v i c).productDepth ≤ c.productDepth + 2 :=
  (productDepth_spSumOn_le _ _ _ fun _ _ => productDepth_spMulPolyLast_le _ _ c).trans (by omega)

/-! ### Finite-field interpolation gadgets for `SPFormula` -/

/-- Formula extracting `[y ^ i]` using `r + 1` distinct interpolation points `v : Fin (r + 1) ↪ K`
over any field `K` (removing the `CharZero` restriction of `SPFormula.coeffLast`). -/
noncomputable def formulaCoeffLast {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K n :=
  SPFormula.sumOn univ (fun j => (Lagrange.basis univ v j).coeff i) fun j =>
    SPFormula.substFormula (SPFormula.constInput (Fin.lastCases (.inr (v j)) .inl)) F

theorem polynomial_formulaCoeffLast {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    {F : SPFormula K (n + 1)} (hr : (lastVariableEquiv K n F.polynomial).natDegree ≤ r) :
    (formulaCoeffLast v i F).polynomial = (lastVariableEquiv K n F.polynomial).coeff i := by
  rw [formulaCoeffLast, SPFormula.polynomial_sumOn,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ) v.injective.injOn
      (by simpa using Nat.lt_succ_of_le hr) i]
  refine sum_congr rfl fun j _ => ?_
  rw [SPFormula.polynomial_substFormula, smul_eq_C_mul, algebraMap_eq, eval_lastVariableEquiv]
  congr 2
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

theorem nodeCount_formulaCoeffLast_le {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (formulaCoeffLast v i F).nodeCount ≤ (r + 1) * F.nodeCount + 1 := by
  rw [formulaCoeffLast, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => SPFormula.nodeCount_substFormula_le (S := 1)
    (fun k => (SPFormula.nodeCount_constInput _ k).le) le_rfl F).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem productDepth_formulaCoeffLast_le {r : ℕ} (v : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) : (formulaCoeffLast v i F).productDepth ≤ F.productDepth :=
  SPFormula.productDepth_sumOn_le _ fun _ _ =>
    SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (SPFormula.productDepth_constInput _ k).le) F

/-- Formula computing `truncateTotalDegree D F.polynomial` over any field `K` using `r + 1`
distinct interpolation points `v : Fin (r + 1) ↪ K`. -/
noncomputable def formulaLowPart {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ)
    (F : SPFormula K n) : SPFormula K n :=
  SPFormula.sumOn univ (fun j => ∑ i ∈ range (D + 1), (Lagrange.basis univ v j).coeff i) fun j =>
    SPFormula.substFormula (SPFormula.affineInput id (fun _ => v j) 0) F

theorem polynomial_formulaLowPart {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ)
    {F : SPFormula K n} (hr : F.polynomial.totalDegree ≤ r) :
    (formulaLowPart v D F).polynomial = truncateTotalDegree D F.polynomial := by
  rw [truncateTotalDegree_eq_sum_homogSubset, formulaLowPart, SPFormula.polynomial_sumOn]
  have hterm (i : ℕ) : homogSubset univ i F.polynomial =
      ∑ j : Fin (r + 1), MvPolynomial.C ((Lagrange.basis univ v j).coeff i) *
        (SPFormula.substFormula (SPFormula.affineInput id (fun _ => v j) 0) F).polynomial := by
    rw [homogSubset_eq_sum_eval v univ i hr]
    refine sum_congr rfl fun j _ => ?_
    rw [SPFormula.polynomial_substFormula, smul_eq_C_mul]
    congr 1
    refine congrArg (fun f => aeval f F.polynomial) ?_
    funext k
    simp
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, sum_mul]

theorem nodeCount_formulaLowPart_le {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ) (F : SPFormula K n) :
    (formulaLowPart v D F).nodeCount ≤ (r + 1) * (3 * F.nodeCount) + 1 := by
  rw [formulaLowPart, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => SPFormula.nodeCount_substFormula_le (S := 3)
    (fun k => (SPFormula.nodeCount_affineInput _ _ _ k).le) (by norm_num) F).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm 3]

theorem productDepth_formulaLowPart_le {r : ℕ} (v : Fin (r + 1) ↪ K) (D : ℕ) (F : SPFormula K n) :
    (formulaLowPart v D F).productDepth ≤ F.productDepth :=
  SPFormula.productDepth_sumOn_le _ fun _ _ =>
    SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (SPFormula.productDepth_affineInput _ _ _ k).le) F

/-- Formula evaluating a univariate polynomial `p` at a formula `F`. -/
noncomputable def formulaEvalPoly (p : Polynomial K) (F : SPFormula K n) : SPFormula K n :=
  SPFormula.sumOn (range (p.natDegree + 1)) (fun k => p.coeff k) fun k =>
    SPFormula.prodOn (range k) fun _ => F

theorem polynomial_formulaEvalPoly (p : Polynomial K) (F : SPFormula K n) :
    (formulaEvalPoly p F).polynomial = Polynomial.aeval F.polynomial p := by
  rw [formulaEvalPoly, SPFormula.polynomial_sumOn, Polynomial.aeval_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [SPFormula.polynomial_prodOn, prod_const, card_range, smul_eq_C_mul]

theorem nodeCount_formulaEvalPoly_le (p : Polynomial K) (F : SPFormula K n) :
    (formulaEvalPoly p F).nodeCount ≤ (p.natDegree + 1) ^ 2 * (F.nodeCount + 1) + 1 := by
  rw [formulaEvalPoly, SPFormula.nodeCount_sumOn]
  have hterm : ∀ k ∈ range (p.natDegree + 1),
      (SPFormula.prodOn (range k) fun _ => F).nodeCount ≤
        (p.natDegree + 1) * (F.nodeCount + 1) := fun k hk => by
    rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
    have hk' : k ≤ p.natDegree := mem_range_succ_iff.mp hk
    nlinarith
  have hsum := (sum_le_card_nsmul _ _ _ hterm).trans_eq (by rw [card_range, smul_eq_mul])
  nlinarith

theorem productDepth_formulaEvalPoly_le (p : Polynomial K) (F : SPFormula K n) :
    (formulaEvalPoly p F).productDepth ≤ F.productDepth + 1 :=
  SPFormula.productDepth_sumOn_le _ fun _ _ => SPFormula.productDepth_prodOn_le fun _ _ => le_rfl

/-- Formula for the `i`-th Hasse derivative in the last variable over any sufficiently large
field `K`. -/
noncomputable def formulaHasseDerivLast {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K (n + 1) :=
  SPFormula.sumOn univ (fun _ => 1) fun j =>
    SPFormula.mul ![formulaEvalPoly (Polynomial.hasseDeriv i (Lagrange.basis univ v j))
      (.input (Fin.last n)),
      SPFormula.substFormula
        (SPFormula.constInput (Fin.lastCases (.inr (v j)) fun k => .inl k.castSucc)) F]

theorem lastVariableEquiv_formulaHasseDerivLast {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    {F : SPFormula K (n + 1)} (hd : (lastVariableEquiv K n F.polynomial).natDegree ≤ d) :
    lastVariableEquiv K n (formulaHasseDerivLast v i F).polynomial =
      Polynomial.hasseDeriv i (lastVariableEquiv K n F.polynomial) := by
  rw [formulaHasseDerivLast, SPFormula.polynomial_sumOn, map_sum, hasseDeriv_eq_sum_eval v i hd]
  refine sum_congr rfl fun j _ => ?_
  rw [C_1, one_mul, SPFormula.polynomial_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, polynomial_formulaEvalPoly,
    SPFormula.polynomial_input, SPFormula.polynomial_substFormula, eval_lastVariableEquiv,
    algebraMap_eq]
  congr 1
  · rw [Polynomial.aeval_eq_sum_range, map_sum]
    conv_rhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow (Polynomial.hasseDeriv i (Lagrange.basis univ v j))]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, smul_eq_C_mul, map_mul, lastVariableEquiv_C, map_pow,
      lastVariableEquiv_X_last]
  · have hsub : aeval (fun k : Fin (n + 1) =>
        (SPFormula.constInput (Fin.lastCases (Sum.inr (v j)) fun l => Sum.inl l.castSucc)
          k).polynomial) F.polynomial =
        rename Fin.castSucc (aeval (Fin.lastCases (MvPolynomial.C (v j)) X :
          Fin (n + 1) → MvPolynomial (Fin n) K) F.polynomial) := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun l => ?_) k <;> simp
    rw [hsub]
    have hlv : ∀ p : MvPolynomial (Fin n) K,
        lastVariableEquiv K n (rename Fin.castSucc p) = Polynomial.C p := fun p => by
      have h : (lastVariableEquiv K n).toRingHom.comp (rename Fin.castSucc).toRingHom =
          Polynomial.C := by
        refine ringHom_ext (fun r => by simp) fun k => by simp
      exact RingHom.congr_fun h p
    exact hlv _

theorem nodeCount_formulaHasseDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (formulaHasseDerivLast v i F).nodeCount ≤
      (d + 1) * (2 * (d + 1) ^ 2 + F.nodeCount + 2) + 1 := by
  rw [formulaHasseDerivLast, SPFormula.nodeCount_sumOn]
  have hterm : ∀ j : Fin (d + 1),
      (SPFormula.mul ![formulaEvalPoly (Polynomial.hasseDeriv i (Lagrange.basis univ v j))
        (.input (Fin.last n)),
        SPFormula.substFormula
          (SPFormula.constInput (Fin.lastCases (.inr (v j)) fun k => .inl k.castSucc))
          F]).nodeCount ≤
        2 * (d + 1) ^ 2 + F.nodeCount + 2 := fun j => by
    rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have hb : (Lagrange.basis univ v j).natDegree ≤ d := by
      rw [Lagrange.natDegree_basis (s := univ) v.injective.injOn (mem_univ j),
        card_univ, Fintype.card_fin]
      omega
    have hhd : (Polynomial.hasseDeriv i (Lagrange.basis univ v j)).natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
        have hlt : (Lagrange.basis univ v j).natDegree < m + i := by omega
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    have h1 := nodeCount_formulaEvalPoly_le (Polynomial.hasseDeriv i (Lagrange.basis univ v j))
      (.input (Fin.last n) : SPFormula K (n + 1))
    simp only [Formula.nodeCount_input] at h1
    have h2 : (SPFormula.substFormula (SPFormula.constInput
        (Fin.lastCases (Sum.inr (v j)) fun k : Fin n => Sum.inl k.castSucc)) F).nodeCount ≤
        F.nodeCount * 1 :=
      SPFormula.nodeCount_substFormula_le (S := 1)
        (fun k => (SPFormula.nodeCount_constInput _ k).le) le_rfl F
    have hsq : ((Polynomial.hasseDeriv i (Lagrange.basis univ v j)).natDegree + 1) ^ 2 ≤
        (d + 1) ^ 2 := by nlinarith
    nlinarith
  have hsum := (sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans_eq
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  omega

theorem productDepth_formulaHasseDerivLast_le {d : ℕ} (v : Fin (d + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (formulaHasseDerivLast v i F).productDepth ≤ F.productDepth + 2 := by
  refine SPFormula.productDepth_sumOn_le _ fun j _ => ?_
  rw [SPFormula.productDepth_mul]
  refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
  fin_cases a
  · exact (productDepth_formulaEvalPoly_le _ _).trans (by simp)
  · exact (SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (SPFormula.productDepth_constInput _ k).le) F).trans (by omega)

end Interpolation

end CslibFrontier.Computability.Circuit.Arithmetic
