/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core models for border depth-three and diagonal algebraic circuits

This module defines the algebraic circuit representations and polynomial-ring border approximation
predicates used to prove the exponential fan-in hierarchy for border depth-three (`ΣΠΣ`) circuits:

* `AffineForm`, `PiSigmaGate`, and `SigmaPiSigmaCircuit` represent affine linear forms,
  product-of-linear-forms (`ΠΣ`) gates, and bounded-top-fan-in depth-three (`Σ^{[k]}ΠΣ`) circuits.
* `DiagTerm`, `DiagCircuit`, and `DiagRatio` represent depth-three diagonal (`Σ∧Σ`) circuits and
  their formal ratios.
* `BorderApproximatesAt`, `HasBorderSigmaPiSigma`, `HasHomogBorderSigmaPiSigma`, and
  `HasBorderDiag` formalize infinitesimal `ε`-approximation over `F[ε][X]`.
* `hasBorderSigmaPiSigma_iff_laurentSeries` establishes exact equivalence between polynomial-ring
  border depth-three complexity (`F[ε]`) and Laurent-series approximation (`F⸨X⸩`) via
  `Cslib.Circuits.Arithmetic.Approximates`.
* `PiSigmaGate.hasDeterminantalRepresentation` and `HasBorderSigmaPiSigma.approximatedWithin`
  connect depth-three circuits to determinantal complexity and general border circuit size.
* `kroneckerWeight`, `kroneckerMaxExp`, `iterPDeriv`, and `exists_submatrix_det_ne_zero_of_rank_ge`
  provide the leading-monomial, differentiation, and matrix-minor tools used in the lower bound.
* `biniCubic` separates border Waring rank `2` (`HasBorderDiag F 2 2 3`) from exact Waring rank `3`.

## Main definitions

* `Cslib.Circuits.Arithmetic.BorderDepthThree.AffineForm`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.PiSigmaGate`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.SigmaPiSigmaCircuit`: depth-three `ΣΠΣ` circuits.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagTerm`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagRatio`: diagonal `Σ∧Σ` circuits and ratios.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.BorderApproximatesAt`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.HasBorderSigmaPiSigma`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.HasHomogBorderSigmaPiSigma`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.HasBorderDiag`: polynomial-ring border classes.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.kroneckerWeight`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.kroneckerMaxExp`: Kronecker leading exponents.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.biniCubic`: border-vs-exact Waring separation cubic.

## Main results

* `Cslib.Circuits.Arithmetic.BorderDepthThree.hasBorderSigmaPiSigma_iff_laurentSeries`:
  equivalence between polynomial-ring and Laurent-series border depth-three computation.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.border_sigmaPiSigma_size_ge_totalDegree`:
  degree lower bound on border depth-three size.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.kroneckerMaxExp_mul`:
  multiplicativity of Kronecker-leading exponents over an integral domain.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.exists_submatrix_det_ne_zero_of_rank_ge`:
  rank-`k` matrices have a nonsingular `k × k` minor.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.biniCubic_border_waring_rank_two`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.biniCubic_not_waring_rank_two`,
  `Cslib.Circuits.Arithmetic.BorderDepthThree.biniCubic_exact_waring_rank_three`:
  non-vacuity separation between border and exact Waring rank.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

open scoped BigOperators Matrix LaurentSeries
open MvPolynomial

/-- Evaluation of `Finsupp.equivFunOnFinite.symm` on a finite index type `Fin n`. -/
@[simp]
theorem equivFunOnFinite_symm_apply_fin {n : ℕ} (t : Fin n → ℕ) (i : Fin n) :
    Finsupp.equivFunOnFinite.symm t i = t i := rfl

/-! ## 1. Exponent Weights, Degree Characterization, and Iterated Partial Derivatives -/

/-- Total degree (coordinate sum) `∑ i, α i` of an exponent vector `α : Fin n →₀ ℕ`. -/
def exponentWeight {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, α i

@[simp]
theorem exponentWeight_zero {n : ℕ} : exponentWeight (0 : Fin n →₀ ℕ) = 0 := by
  simp [exponentWeight]

theorem exponentWeight_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    exponentWeight (α + β) = exponentWeight α + exponentWeight β := by
  simp [exponentWeight, Finset.sum_add_distrib]

@[simp]
theorem exponentWeight_single {n : ℕ} (i : Fin n) (k : ℕ) :
    exponentWeight (Finsupp.single i k) = k := by
  simp [exponentWeight, Finsupp.single_apply]

theorem exponentWeight_le_of_le {n : ℕ} {α β : Fin n →₀ ℕ} (h : α ≤ β) :
    exponentWeight α ≤ exponentWeight β :=
  Finset.sum_le_sum fun i _ => h i

theorem finsupp_degree_eq_exponentWeight {n : ℕ} (α : Fin n →₀ ℕ) :
    α.sum (fun _ e => e) = exponentWeight α := by
  unfold exponentWeight
  exact Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)

theorem exponentWeight_le_totalDegree {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin n) R} {α : Fin n →₀ ℕ} (hα : α ∈ P.support) :
    exponentWeight α ≤ P.totalDegree := by
  rw [← finsupp_degree_eq_exponentWeight]
  exact MvPolynomial.le_totalDegree hα

theorem totalDegree_le_iff_exponentWeight {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin n) R} {d : ℕ} :
    P.totalDegree ≤ d ↔ ∀ α ∈ P.support, exponentWeight α ≤ d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  constructor
  · intro h α hα
    rw [← finsupp_degree_eq_exponentWeight]
    exact h α hα
  · intro h α hα
    rw [finsupp_degree_eq_exponentWeight]
    exact h α hα

/-- Finite set of all `r`-variate exponent vectors of total degree at most `d`. -/
noncomputable def monomialsLe (r d : ℕ) : Finset (Fin r →₀ ℕ) :=
  ((Finset.univ : Finset (Fin r → Fin (d + 1))).filter
    fun f => (∑ i : Fin r, (f i).val) ≤ d).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i).val

/-- Membership characterization: `α ∈ monomialsLe r d ↔ exponentWeight α ≤ d`. -/
theorem mem_monomialsLe {r d : ℕ} {α : Fin r →₀ ℕ} :
    α ∈ monomialsLe r d ↔ exponentWeight α ≤ d := by
  unfold monomialsLe
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa [exponentWeight] using hf
  · intro hle
    have hcoord : ∀ i : Fin r, α i < d + 1 := fun i => by
      have hi : α i ≤ exponentWeight α :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨fun i => ⟨α i, hcoord i⟩, ?_, ?_⟩
    · simpa [exponentWeight] using hle
    · ext i
      simp

/-- Iterated formal partial derivative along a list of variables `w : List (Fin r)`. -/
noncomputable def iterPDeriv {R : Type*} [CommSemiring R] {r : ℕ} :
    List (Fin r) → MvPolynomial (Fin r) R → MvPolynomial (Fin r) R
  | [], P => P
  | i :: ws, P => MvPolynomial.pderiv i (iterPDeriv ws P)

@[simp]
theorem iterPDeriv_nil {R : Type*} [CommSemiring R] {r : ℕ} (P : MvPolynomial (Fin r) R) :
    iterPDeriv [] P = P := rfl

@[simp]
theorem iterPDeriv_cons {R : Type*} [CommSemiring R] {r : ℕ} (i : Fin r) (ws : List (Fin r))
    (P : MvPolynomial (Fin r) R) :
    iterPDeriv (i :: ws) P = MvPolynomial.pderiv i (iterPDeriv ws P) := rfl

theorem iterPDeriv_add {R : Type*} [CommSemiring R] {r : ℕ} (w : List (Fin r))
    (P Q : MvPolynomial (Fin r) R) :
    iterPDeriv w (P + Q) = iterPDeriv w P + iterPDeriv w Q := by
  induction w with
  | nil => rfl
  | cons i ws ih => simp [iterPDeriv, ih, map_add]

/-! ## 2. Polynomial-Ring Infinitesimal Approximation (`F[ε][X]`) -/

/-- Embed `f ∈ R[X]` into `R[ε][X] = MvPolynomial σ (Polynomial R)` with constant
`ε`-coefficients. -/
noncomputable def liftEps {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) : MvPolynomial σ (Polynomial R) :=
  MvPolynomial.map Polynomial.C f

/-- Specialize `P(X, ε) ∈ R[ε][X]` at `ε = e ∈ R`. -/
noncomputable def evalEps {σ R : Type*} [CommSemiring R] (e : R)
    (P : MvPolynomial σ (Polynomial R)) : MvPolynomial σ R :=
  MvPolynomial.map (Polynomial.evalRingHom e) P

/-- Extract the `k`-th `ε`-coefficient polynomial `P_k(X) ∈ R[X]` from
`P(X, ε) = ∑_k ε^k P_k(X)`. -/
noncomputable def epsCoeff {σ R : Type*} [CommSemiring R] (k : ℕ)
    (P : MvPolynomial σ (Polynomial R)) : MvPolynomial σ R :=
  ∑ α ∈ P.support, MvPolynomial.monomial α ((P.coeff α).coeff k)

@[simp]
theorem coeff_epsCoeff {σ R : Type*} [CommSemiring R] (k : ℕ)
    (P : MvPolynomial σ (Polynomial R)) (α : σ →₀ ℕ) :
    (epsCoeff k P).coeff α = (P.coeff α).coeff k := by
  classical
  unfold epsCoeff
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne; simp [hne]
    · intro hnot; exact absurd hα hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      simp [h0]
    · intro β hβ
      have hne : β ≠ α := fun h => hα (h ▸ hβ)
      simp [hne]

@[simp]
theorem epsCoeff_zero {σ R : Type*} [CommSemiring R] (k : ℕ) :
    epsCoeff k (0 : MvPolynomial σ (Polynomial R)) = 0 := by
  ext α; simp

theorem epsCoeff_add {σ R : Type*} [CommSemiring R] (k : ℕ)
    (P Q : MvPolynomial σ (Polynomial R)) :
    epsCoeff k (P + Q) = epsCoeff k P + epsCoeff k Q := by
  ext α; simp

@[simp]
theorem epsCoeff_liftEps {σ R : Type*} [CommSemiring R] (k : ℕ)
    (f : MvPolynomial σ R) :
    epsCoeff k (liftEps f) = if k = 0 then f else 0 := by
  ext α
  unfold liftEps
  rw [coeff_epsCoeff, MvPolynomial.coeff_map, Polynomial.coeff_C]
  split_ifs <;> simp

/-- Shift univariate polynomial coefficients down by `m`, computing `∑_{j ≥ m} p_j X^{j - m}`. -/
noncomputable def polyShiftDown {R : Type*} [CommSemiring R] (m : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ j ∈ p.support, if m ≤ j then Polynomial.monomial (j - m) (p.coeff j) else 0

@[simp]
theorem coeff_polyShiftDown {R : Type*} [CommSemiring R] (m : ℕ) (p : Polynomial R) (k : ℕ) :
    (polyShiftDown m p).coeff k = p.coeff (m + k) := by
  unfold polyShiftDown
  rw [Polynomial.finsetSum_coeff]
  by_cases hmem : m + k ∈ p.support
  · rw [Finset.sum_eq_single (m + k)]
    · have hle : m ≤ m + k := Nat.le_add_right m k
      rw [ite_eq_left hle, Nat.add_sub_cancel_left, Polynomial.coeff_monomial_same]
    · intro j _ hjne
      split_ifs with hle
      · have hne : k ≠ j - m := by omega
        exact Polynomial.coeff_monomial_of_ne _ hne
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.notMem_support_iff.mp hmem).symm
    · intro j hj
      split_ifs with hle
      · have hne : k ≠ j - m := fun heq =>
          hmem (by rw [heq, Nat.add_sub_of_le hle]; exact hj)
        exact Polynomial.coeff_monomial_of_ne _ hne
      · simp

/-- Multiplying `polyShiftDown m p` by `X ^ m` recovers `p` when coefficients below `m` vanish. -/
theorem X_pow_mul_polyShiftDown {R : Type*} [CommSemiring R] {m : ℕ} {p : Polynomial R}
    (hvan : ∀ j < m, p.coeff j = 0) :
    Polynomial.X ^ m * polyShiftDown m p = p := by
  ext j
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hle : m ≤ j
  · rw [ite_eq_left hle, coeff_polyShiftDown, Nat.add_sub_of_le hle]
  · rw [ite_eq_right hle, hvan j (by omega)]

/-- Formal `ε`-border approximation at valuation order `q`:
`P(X, ε) = ε^q · liftEps f + ε^{q+1} · g(X, ε)` in `R[ε][X]`. -/
def BorderApproximatesAt {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ (Polynomial R)) (f : MvPolynomial σ R) (q : ℕ) : Prop :=
  ∃ g : MvPolynomial σ (Polynomial R),
    P = (Polynomial.X ^ q : Polynomial R) • liftEps f +
        (Polynomial.X ^ (q + 1) : Polynomial R) • g

/-- Order-`0` border approximation `P(X, ε) = f(X) + ε · g(X, ε)`. -/
abbrev BorderZeroApprox {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ (Polynomial R)) (f : MvPolynomial σ R) : Prop :=
  BorderApproximatesAt P f 0

/-- Exact characterization of `BorderApproximatesAt P f q` via `ε`-coefficients. -/
theorem borderApproximatesAt_iff_epsCoeff {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ (Polynomial R)) (f : MvPolynomial σ R) (q : ℕ) :
    BorderApproximatesAt P f q ↔
      (∀ j < q, epsCoeff j P = 0) ∧ epsCoeff q P = f := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    have hcoeff : ∀ (j : ℕ) (α : σ →₀ ℕ),
        (((Polynomial.X ^ q : Polynomial R) • liftEps f +
          (Polynomial.X ^ (q + 1) : Polynomial R) • g).coeff α).coeff j =
        (if j = q then f.coeff α else 0) +
        (if q + 1 ≤ j then (g.coeff α).coeff (j - (q + 1)) else 0) := by
      intro j α
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
        smul_eq_mul, Polynomial.coeff_X_pow_mul', liftEps,
        MvPolynomial.coeff_map]
      congr 1
      by_cases hq : q ≤ j
      · rw [ite_eq_left hq, Polynomial.coeff_C]
        by_cases heq : j = q
        · subst heq; simp
        · have hne : j - q ≠ 0 := by omega
          simp [hne, heq]
      · have hne : j ≠ q := by omega
        simp [hq, hne]
    refine ⟨fun j hj => ?_, ?_⟩
    · ext α
      rw [coeff_epsCoeff, hcoeff j α]
      have hne : j ≠ q := by omega
      have hnle : ¬(q + 1 ≤ j) := by omega
      simp [hne, hnle]
    · ext α
      rw [coeff_epsCoeff, hcoeff q α]
      have hnle : ¬(q + 1 ≤ q) := by omega
      simp [hnle]
  · rintro ⟨hvan, heq⟩
    let g : MvPolynomial σ (Polynomial R) :=
      ∑ α ∈ P.support, MvPolynomial.monomial α (polyShiftDown (q + 1) (P.coeff α))
    refine ⟨g, ?_⟩
    ext α j
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
      smul_eq_mul, liftEps, MvPolynomial.coeff_map, g, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Polynomial.coeff_X_pow_mul']
    have hgα : (∑ x ∈ P.support,
        if x = α then polyShiftDown (q + 1) (P.coeff x) else 0) =
        polyShiftDown (q + 1) (P.coeff α) := by
      by_cases hα : α ∈ P.support
      · rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hne; exact ite_eq_right hne
        · intro hnot; exact absurd hα hnot
      · rw [Finset.sum_eq_zero]
        · have h0 : P.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          simp [h0, polyShiftDown]
        · intro β hβ
          exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))
    rw [hgα]
    by_cases hjlt : j < q
    · have h0 : (P.coeff α).coeff j = 0 := by
        rw [← coeff_epsCoeff, hvan j hjlt]; simp
      have hn1 : ¬(q ≤ j) := by omega
      have hn2 : ¬(q + 1 ≤ j) := by omega
      simp [h0, hn1, hn2]
    · by_cases hjeq : j = q
      · subst hjeq
        have hfq : (P.coeff α).coeff j = f.coeff α := by
          rw [← coeff_epsCoeff, heq]
        have hn2 : ¬(j + 1 ≤ j) := by omega
        simp [hfq, hn2]
      · have hjge : q + 1 ≤ j := by omega
        have hn0 : j - q ≠ 0 := by omega
        have hge0 : q ≤ j := by omega
        rw [ite_eq_left hge0, ite_eq_left hjge, Polynomial.coeff_C, ite_eq_right hn0, zero_add,
          coeff_polyShiftDown, Nat.add_sub_of_le hjge]

/-- `liftEps f` approximates `f` at order `0`. -/
theorem borderZeroApprox_liftEps {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    BorderZeroApprox (liftEps f) f :=
  ⟨0, by simp⟩

/-- Order-`0` border approximations are closed under addition. -/
theorem borderZeroApprox_add {σ R : Type*} [CommSemiring R]
    {P₁ P₂ : MvPolynomial σ (Polynomial R)} {f₁ f₂ : MvPolynomial σ R}
    (h₁ : BorderZeroApprox P₁ f₁) (h₂ : BorderZeroApprox P₂ f₂) :
    BorderZeroApprox (P₁ + P₂) (f₁ + f₂) := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  refine ⟨g₁ + g₂, ?_⟩
  simp only [Nat.zero_add, pow_zero, one_smul, pow_one, liftEps, map_add, smul_add]
  abel

/-- Order-`0` border approximations are closed under subtraction. -/
theorem borderZeroApprox_sub {σ R : Type*} [CommRing R]
    {P₁ P₂ : MvPolynomial σ (Polynomial R)} {f₁ f₂ : MvPolynomial σ R}
    (h₁ : BorderZeroApprox P₁ f₁) (h₂ : BorderZeroApprox P₂ f₂) :
    BorderZeroApprox (P₁ - P₂) (f₁ - f₂) := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  refine ⟨g₁ - g₂, ?_⟩
  simp only [Nat.zero_add, pow_zero, one_smul, pow_one, liftEps, map_sub, smul_sub]
  abel

/-- Order-`0` border approximations are closed under multiplication. -/
theorem borderZeroApprox_mul {σ R : Type*} [CommSemiring R]
    {P₁ P₂ : MvPolynomial σ (Polynomial R)} {f₁ f₂ : MvPolynomial σ R}
    (h₁ : BorderZeroApprox P₁ f₁) (h₂ : BorderZeroApprox P₂ f₂) :
    BorderZeroApprox (P₁ * P₂) (f₁ * f₂) := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  refine ⟨liftEps f₁ * g₂ + g₁ * liftEps f₂ + (Polynomial.X : Polynomial R) • (g₁ * g₂), ?_⟩
  simp only [Nat.zero_add, pow_zero, one_smul, pow_one, liftEps, map_mul,
    MvPolynomial.smul_eq_C_mul]
  ring

/-! ## 3. Depth-Three (`ΣΠΣ`) and Diagonal (`Σ∧Σ`) Algebraic Circuit Models -/

/-- An `n`-variate affine-linear form `constCoeff + ∑ i, linCoeff i · X_i` over `R`. -/
structure AffineForm (R : Type*) (n : ℕ) : Type _ where
  /-- The constant term of the affine form. -/
  constCoeff : R
  /-- The coefficient of each variable `X_i`. -/
  linCoeff : Fin n → R

/-- Formal multivariate polynomial computed by an `AffineForm R n`. -/
noncomputable def AffineForm.evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm R n) : MvPolynomial (Fin n) R :=
  MvPolynomial.C L.constCoeff + ∑ i : Fin n, MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i

/-- Pointwise evaluation of an `AffineForm R n` on `v : Fin n → R`. -/
def AffineForm.evalPt {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm R n) (v : Fin n → R) : R :=
  L.constCoeff + ∑ i : Fin n, L.linCoeff i * v i

/-- Pointwise evaluation of `L.evalPoly` matches `L.evalPt`. -/
@[simp]
theorem AffineForm.eval_evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm R n) (v : Fin n → R) :
    MvPolynomial.eval v L.evalPoly = L.evalPt v := by
  simp [AffineForm.evalPoly, AffineForm.evalPt, map_add, map_sum, map_mul]

/-- Homogeneity predicate on an `AffineForm`: the constant term vanishes. -/
def AffineForm.IsHomogeneousForm {R : Type*} [Zero R] {n : ℕ} (L : AffineForm R n) : Prop :=
  L.constCoeff = 0

/-- Homogeneous `AffineForm`s evaluate to homogeneous degree-`1` polynomials. -/
theorem AffineForm.isHomogeneous_evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    {L : AffineForm R n} (hL : L.IsHomogeneousForm) :
    MvPolynomial.IsHomogeneous L.evalPoly 1 := by
  unfold AffineForm.evalPoly
  rw [hL, map_zero, zero_add]
  refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ => ?_
  simpa using
    ((MvPolynomial.isHomogeneous_C (Fin n) (L.linCoeff i)).mul (MvPolynomial.isHomogeneous_X R i))

/-- Total degree of any `AffineForm.evalPoly` is at most `1`. -/
theorem AffineForm.totalDegree_evalPoly_le {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm R n) : L.evalPoly.totalDegree ≤ 1 := by
  unfold AffineForm.evalPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_le_iff_exponentWeight]
    intro α hα
    have hmem : α = Finsupp.single i 1 := by
      classical
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hα
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at hc
      exact hc rfl
    rw [hmem, exponentWeight_single]

/-- Partial derivative of an `AffineForm` with respect to `X_v` is the constant `linCoeff v`. -/
@[simp]
theorem AffineForm.pderiv_evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm R n) (v : Fin n) :
    MvPolynomial.pderiv v L.evalPoly = MvPolynomial.C (L.linCoeff v) := by
  unfold AffineForm.evalPoly
  rw [map_add, MvPolynomial.pderiv_C, zero_add, map_sum]
  rw [Finset.sum_eq_single v]
  · rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
  · intro w _ hne
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      MvPolynomial.pderiv_X_of_ne hne, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ v) hnot

/-- Push an `AffineForm` forward along a ring homomorphism `φ : R →+* S`. -/
def AffineForm.mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n : ℕ} (L : AffineForm R n) : AffineForm S n where
  constCoeff := φ L.constCoeff
  linCoeff := fun i => φ (L.linCoeff i)

/-- `AffineForm.mapRing` commutes with `evalPoly`. -/
@[simp]
theorem AffineForm.evalPoly_mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n : ℕ} (L : AffineForm R n) :
    (L.mapRing φ).evalPoly = MvPolynomial.map φ L.evalPoly := by
  simp [AffineForm.mapRing, AffineForm.evalPoly, map_add, map_sum, map_mul]

/-- Compose an `n`-variate `AffineForm` with `n` homogeneous linear forms `M : Fin n → Fin m → R`
on `m` variables (`X_i ↦ ∑ j, M i j · Y_j`), preserving `constCoeff`. -/
def AffineForm.compLinear {R : Type*} [CommSemiring R] {n m : ℕ}
    (M : Fin n → Fin m → R) (L : AffineForm R n) : AffineForm R m where
  constCoeff := L.constCoeff
  linCoeff := fun j => ∑ i : Fin n, L.linCoeff i * M i j

/-- Polynomial semantics of `AffineForm.compLinear`. -/
theorem AffineForm.evalPoly_compLinear {R : Type*} [CommSemiring R] {n m : ℕ}
    (M : Fin n → Fin m → R) (L : AffineForm R n) :
    (L.compLinear M).evalPoly =
      MvPolynomial.aeval
        (fun i : Fin n => ∑ j : Fin m, MvPolynomial.C (M i j) * MvPolynomial.X j)
        L.evalPoly := by
  unfold AffineForm.compLinear AffineForm.evalPoly
  simp only [map_add, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, map_sum, map_mul, MvPolynomial.aeval_X]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← MvPolynomial.C_mul]

/-- Substitute variable `v : Fin n` inside `L : AffineForm R n` by an `AffineForm` `rep`. -/
def AffineForm.substVar {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm R n) (v : Fin n) (rep : AffineForm R n) : AffineForm R n where
  constCoeff := L.constCoeff + L.linCoeff v * rep.constCoeff
  linCoeff := fun i => (if i = v then 0 else L.linCoeff i) + L.linCoeff v * rep.linCoeff i

/-- Polynomial semantics of `AffineForm.substVar`. -/
theorem AffineForm.evalPoly_substVar {R : Type*} [CommRing R] {n : ℕ}
    (L : AffineForm R n) (v : Fin n) (rep : AffineForm R n) :
    (L.substVar v rep).evalPoly =
      MvPolynomial.aeval (fun i : Fin n => if i = v then rep.evalPoly else MvPolynomial.X i)
        L.evalPoly := by
  unfold AffineForm.substVar AffineForm.evalPoly
  simp only [map_add, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, map_sum, map_mul, MvPolynomial.aeval_X]
  have hsplit : (∑ x : Fin n,
      MvPolynomial.C (L.linCoeff x) * (if x = v then rep.evalPoly else MvPolynomial.X x)) =
      MvPolynomial.C (L.linCoeff v) * rep.evalPoly +
        ∑ x : Fin n, MvPolynomial.C (if x = v then 0 else L.linCoeff x) * MvPolynomial.X x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    congr 1
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ v := Finset.ne_of_mem_erase hx
    simp [hne]
  conv_rhs =>
    rw [show (∑ x : Fin n, MvPolynomial.C (L.linCoeff x) *
          (if x = v then MvPolynomial.C rep.constCoeff +
            ∑ i : Fin n, MvPolynomial.C (rep.linCoeff i) * MvPolynomial.X i
          else MvPolynomial.X x)) =
        (∑ x : Fin n, MvPolynomial.C (L.linCoeff x) *
          (if x = v then rep.evalPoly else MvPolynomial.X x)) from rfl]
    rw [hsplit]
  unfold AffineForm.evalPoly
  simp only [mul_add, Finset.mul_sum]
  have hsum_eq : (∑ x : Fin n,
      (MvPolynomial.C (if x = v then 0 else L.linCoeff x) * MvPolynomial.X x +
        MvPolynomial.C (L.linCoeff v) * (MvPolynomial.C (rep.linCoeff x) * MvPolynomial.X x))) =
      (∑ x : Fin n,
        MvPolynomial.C (L.linCoeff v) * (MvPolynomial.C (rep.linCoeff x) * MvPolynomial.X x)) +
      (∑ x : Fin n, MvPolynomial.C (if x = v then 0 else L.linCoeff x) * MvPolynomial.X x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => add_comm _ _
  have hlin : (∑ x : Fin n,
      (MvPolynomial.C (if x = v then 0 else L.linCoeff x) +
        MvPolynomial.C (L.linCoeff v) * MvPolynomial.C (rep.linCoeff x)) * MvPolynomial.X x) =
      ∑ x : Fin n,
        (MvPolynomial.C (if x = v then 0 else L.linCoeff x) * MvPolynomial.X x +
          MvPolynomial.C (L.linCoeff v) * (MvPolynomial.C (rep.linCoeff x) * MvPolynomial.X x)) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hlin, hsum_eq]
  ring

/-- Linear combination `L₁ + c • L₂` of two `AffineForm`s over an `F`-algebra `R`. -/
def AffineForm.addScale {F R : Type*} [CommRing F] [CommSemiring R] [Algebra F R] {n : ℕ}
    (L₁ : AffineForm R n) (c : F) (L₂ : AffineForm R n) : AffineForm R n where
  constCoeff := L₁.constCoeff + algebraMap F R c * L₂.constCoeff
  linCoeff := fun w => L₁.linCoeff w + algebraMap F R c * L₂.linCoeff w

/-- Polynomial semantics of `AffineForm.addScale`. -/
theorem AffineForm.evalPoly_addScale {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {n : ℕ} (L₁ : AffineForm R n) (c : F) (L₂ : AffineForm R n) :
    (L₁.addScale c L₂).evalPoly = L₁.evalPoly + c • L₂.evalPoly := by
  unfold AffineForm.addScale AffineForm.evalPoly
  have hsmul : ∀ P : MvPolynomial (Fin n) R,
      c • P = MvPolynomial.C (algebraMap F R c) * P := fun P => by
    rw [Algebra.smul_def]
    rfl
  rw [hsmul, mul_add, Finset.mul_sum]
  simp only [MvPolynomial.C_add, MvPolynomial.C_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
  ring

/-- A depth-2 `ΠΣ` product gate `scale · ∏_{j < fanin} (factors j)` over `R`. -/
structure PiSigmaGate (R : Type*) (n : ℕ) : Type _ where
  /-- Outer scalar multiplier. -/
  scale : R
  /-- Number of affine-linear factors. -/
  fanin : ℕ
  /-- The affine-linear factors multiplied by this gate. -/
  factors : Fin fanin → AffineForm R n

/-- Formal multivariate polynomial computed by a `PiSigmaGate`. -/
noncomputable def PiSigmaGate.evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (G : PiSigmaGate R n) : MvPolynomial (Fin n) R :=
  MvPolynomial.C G.scale * ∏ j : Fin G.fanin, (G.factors j).evalPoly

/-- Total degree of `G.evalPoly` is at most `G.fanin`. -/
theorem PiSigmaGate.totalDegree_evalPoly_le {R : Type*} [CommSemiring R] {n : ℕ}
    (G : PiSigmaGate R n) : G.evalPoly.totalDegree ≤ G.fanin := by
  unfold PiSigmaGate.evalPoly
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : ∀ (s : Finset (Fin G.fanin)),
      (∏ j ∈ s, (G.factors j).evalPoly).totalDegree ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have h1 := (G.factors a).totalDegree_evalPoly_le
      omega
  simpa using hprod Finset.univ

/-- Push a `PiSigmaGate` forward along `φ : R →+* S`. -/
def PiSigmaGate.mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n : ℕ} (G : PiSigmaGate R n) : PiSigmaGate S n where
  scale := φ G.scale
  fanin := G.fanin
  factors := fun j => (G.factors j).mapRing φ

/-- `PiSigmaGate.mapRing` commutes with `evalPoly` and preserves `fanin`. -/
@[simp]
theorem PiSigmaGate.evalPoly_mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n : ℕ} (G : PiSigmaGate R n) :
    (G.mapRing φ).evalPoly = MvPolynomial.map φ G.evalPoly := by
  unfold PiSigmaGate.mapRing PiSigmaGate.evalPoly
  dsimp only
  simp only [map_mul, map_prod, MvPolynomial.map_C, AffineForm.evalPoly_mapRing]

/-- Compose a `PiSigmaGate` with homogeneous linear forms `M : Fin n → Fin m → R`. -/
def PiSigmaGate.compLinear {R : Type*} [CommSemiring R] {n m : ℕ}
    (M : Fin n → Fin m → R) (G : PiSigmaGate R n) : PiSigmaGate R m where
  scale := G.scale
  fanin := G.fanin
  factors := fun j => (G.factors j).compLinear M

/-- Polynomial semantics of `PiSigmaGate.compLinear`. -/
theorem PiSigmaGate.evalPoly_compLinear {R : Type*} [CommSemiring R] {n m : ℕ}
    (M : Fin n → Fin m → R) (G : PiSigmaGate R n) :
    (G.compLinear M).evalPoly =
      MvPolynomial.aeval
        (fun i : Fin n => ∑ j : Fin m, MvPolynomial.C (M i j) * MvPolynomial.X j)
        G.evalPoly := by
  unfold PiSigmaGate.compLinear PiSigmaGate.evalPoly
  simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, map_prod, AffineForm.evalPoly_compLinear]

/-- Substitute `X_v ↦ rep` across every affine factor of `G : PiSigmaGate R n`. -/
def PiSigmaGate.substVar {R : Type*} [CommSemiring R] {n : ℕ}
    (G : PiSigmaGate R n) (v : Fin n) (rep : AffineForm R n) : PiSigmaGate R n where
  scale := G.scale
  fanin := G.fanin
  factors := fun j => (G.factors j).substVar v rep

/-- Polynomial semantics of `PiSigmaGate.substVar`. -/
theorem PiSigmaGate.evalPoly_substVar {R : Type*} [CommRing R] {n : ℕ}
    (G : PiSigmaGate R n) (v : Fin n) (rep : AffineForm R n) :
    (G.substVar v rep).evalPoly =
      MvPolynomial.aeval (fun i : Fin n => if i = v then rep.evalPoly else MvPolynomial.X i)
        G.evalPoly := by
  unfold PiSigmaGate.substVar PiSigmaGate.evalPoly
  simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, map_prod, AffineForm.evalPoly_substVar]

/-- Homogeneity predicate on a `PiSigmaGate`: every factor has vanishing constant term. -/
def PiSigmaGate.IsHomogeneousGate {R : Type*} [Zero R] {n : ℕ} (G : PiSigmaGate R n) : Prop :=
  ∀ j : Fin G.fanin, (G.factors j).IsHomogeneousForm

/-- All-non-homogeneous predicate on a `PiSigmaGate`: nonzero scale and nonzero constant term in
every affine factor. -/
def PiSigmaGate.IsAllNonHomog {R : Type*} [Zero R] {n : ℕ} (G : PiSigmaGate R n) : Prop :=
  G.scale ≠ 0 ∧ ∀ j : Fin G.fanin, (G.factors j).constCoeff ≠ 0

/-- Evaluating `G.evalPoly` at `0 : Fin n → R` yields `G.scale * ∏ j, (G.factors j).constCoeff`. -/
theorem PiSigmaGate.evalZero_eq_prod_constCoeff {R : Type*} [CommSemiring R] {n : ℕ}
    (G : PiSigmaGate R n) :
    MvPolynomial.eval 0 G.evalPoly = G.scale * ∏ j : Fin G.fanin, (G.factors j).constCoeff := by
  unfold PiSigmaGate.evalPoly
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AffineForm.eval_evalPoly]
  simp [AffineForm.evalPt]

/-- Over an integral domain `R`, an all-non-homogeneous `PiSigmaGate` has nonzero value at `0`. -/
theorem PiSigmaGate.evalZero_ne_zero_of_isAllNonHomog {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {G : PiSigmaGate R n} (hG : G.IsAllNonHomog) :
    MvPolynomial.eval 0 G.evalPoly ≠ 0 := by
  rw [G.evalZero_eq_prod_constCoeff]
  exact mul_ne_zero hG.1 (Finset.prod_ne_zero_iff.mpr fun j _ => hG.2 j)

/-- Every `PiSigmaGate` of fan-in `r` has an exact determinantal representation of size `r + 1`
in `Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation`, via a diagonal matrix of its
scale and affine factors. -/
theorem PiSigmaGate.hasDeterminantalRepresentation {R : Type*} [CommRing R] {n : ℕ}
    (G : PiSigmaGate R n) :
    HasDeterminantalRepresentation G.evalPoly (G.fanin + 1) := by
  let A : Matrix (Fin (G.fanin + 1)) (Fin (G.fanin + 1)) (MvPolynomial (Fin n) R) :=
    Matrix.diagonal (Fin.cons (MvPolynomial.C G.scale) fun j => (G.factors j).evalPoly)
  refine ⟨A, fun a b => ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp only [A, Matrix.diagonal_apply_eq]
      refine Fin.cases ?_ (fun j => ?_) a
      · simp
      · exact (G.factors j).totalDegree_evalPoly_le
    · simp [A, Matrix.diagonal_apply_ne _ hab]
  · simp [A, Matrix.det_diagonal, Fin.prod_univ_succ, PiSigmaGate.evalPoly]

/-- A depth-three `Σ^{[k]}ΠΣ` algebraic circuit of top fan-in `k` over `R`. -/
structure SigmaPiSigmaCircuit (R : Type*) (n k : ℕ) : Type _ where
  /-- The `k` product gates summed at the top layer. -/
  terms : Fin k → PiSigmaGate R n

/-- Formal multivariate polynomial computed by a `SigmaPiSigmaCircuit R n k`. -/
noncomputable def SigmaPiSigmaCircuit.evalPoly {R : Type*} [CommSemiring R] {n k : ℕ}
    (C : SigmaPiSigmaCircuit R n k) : MvPolynomial (Fin n) R :=
  ∑ i : Fin k, (C.terms i).evalPoly

/-- Product-fan-in size `∑ i, (C.terms i).fanin` of a `SigmaPiSigmaCircuit`. -/
def SigmaPiSigmaCircuit.size {R : Type*} {n k : ℕ} (C : SigmaPiSigmaCircuit R n k) : ℕ :=
  ∑ i : Fin k, (C.terms i).fanin

/-- Maximum product fan-in across top-level gates of a `SigmaPiSigmaCircuit`. -/
def SigmaPiSigmaCircuit.maxDeg {R : Type*} {n k : ℕ} (C : SigmaPiSigmaCircuit R n k) : ℕ :=
  Finset.univ.sup fun i : Fin k => (C.terms i).fanin

/-- `C.maxDeg` is bounded by `C.size`. -/
theorem SigmaPiSigmaCircuit.maxDeg_le_size {R : Type*} {n k : ℕ}
    (C : SigmaPiSigmaCircuit R n k) : C.maxDeg ≤ C.size := by
  unfold SigmaPiSigmaCircuit.maxDeg SigmaPiSigmaCircuit.size
  rw [Finset.sup_le_iff]
  intro i _
  exact Finset.single_le_sum (f := fun j : Fin k => (C.terms j).fanin)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Total degree of `C.evalPoly` is bounded by `C.size`. -/
theorem SigmaPiSigmaCircuit.totalDegree_evalPoly_le {R : Type*} [CommSemiring R] {n k : ℕ}
    (C : SigmaPiSigmaCircuit R n k) : C.evalPoly.totalDegree ≤ C.size := by
  unfold SigmaPiSigmaCircuit.evalPoly SigmaPiSigmaCircuit.size
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  exact le_trans (C.terms i).totalDegree_evalPoly_le
    (Finset.single_le_sum (f := fun j : Fin k => (C.terms j).fanin)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Push a `SigmaPiSigmaCircuit` forward along `φ : R →+* S`. -/
def SigmaPiSigmaCircuit.mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n k : ℕ} (C : SigmaPiSigmaCircuit R n k) : SigmaPiSigmaCircuit S n k where
  terms := fun i => (C.terms i).mapRing φ

/-- `SigmaPiSigmaCircuit.mapRing` preserves `size` and commutes with `evalPoly`. -/
@[simp]
theorem SigmaPiSigmaCircuit.evalPoly_mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n k : ℕ} (C : SigmaPiSigmaCircuit R n k) :
    (C.mapRing φ).size = C.size ∧ (C.mapRing φ).evalPoly = MvPolynomial.map φ C.evalPoly := by
  refine ⟨rfl, ?_⟩
  simp [SigmaPiSigmaCircuit.mapRing, SigmaPiSigmaCircuit.evalPoly, map_sum]

/-- Homogeneity predicate on a `SigmaPiSigmaCircuit`: every nonzero gate has `1 ≤ fanin` and
homogeneous linear factors. -/
def SigmaPiSigmaCircuit.IsHomogeneousCircuit {R : Type*} [Zero R] {n k : ℕ}
    (C : SigmaPiSigmaCircuit R n k) : Prop :=
  ∀ i : Fin k, (C.terms i).scale = 0 ∨ (1 ≤ (C.terms i).fanin ∧ (C.terms i).IsHomogeneousGate)

/-- Border depth-three complexity predicate: `f ∈ F[X_0, ..., X_{n-1}]` is approximated over
`F[ε]` by a `Σ^{[k]}ΠΣ` circuit of size at most `s`. -/
def HasBorderSigmaPiSigma (F : Type*) [CommSemiring F] (n k s : ℕ)
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ (M : ℕ) (C : SigmaPiSigmaCircuit (Polynomial F) n k),
    C.size ≤ s ∧ BorderApproximatesAt C.evalPoly f M

/-- Homogeneous border depth-three complexity predicate. -/
def HasHomogBorderSigmaPiSigma (F : Type*) [CommSemiring F] (n k s : ℕ)
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ (M : ℕ) (C : SigmaPiSigmaCircuit (Polynomial F) n k),
    C.size ≤ s ∧ C.IsHomogeneousCircuit ∧ BorderApproximatesAt C.evalPoly f M

/-- Every exact `Σ^{[k]}ΠΣ` circuit of size `≤ s` lies in `HasBorderSigmaPiSigma` at order `0`. -/
theorem exact_sigmaPiSigma_imp_border {F : Type*} [CommSemiring F] {n k s : ℕ}
    (C : SigmaPiSigmaCircuit F n k) (hSize : C.size ≤ s) :
    HasBorderSigmaPiSigma F n k s C.evalPoly := by
  refine ⟨0, C.mapRing Polynomial.C, ?_, ?_⟩
  · rw [(C.evalPoly_mapRing Polynomial.C).1]; exact hSize
  · rw [(C.evalPoly_mapRing Polynomial.C).2]
    exact borderZeroApprox_liftEps C.evalPoly

/-- Monotonicity of `HasBorderSigmaPiSigma` in both top fan-in `k` and size `s`. -/
theorem border_sigmaPiSigma_mono {F : Type*} [CommSemiring F] {n k₁ k₂ s₁ s₂ : ℕ}
    (hk : k₁ ≤ k₂) (hs : s₁ ≤ s₂) {f : MvPolynomial (Fin n) F}
    (h : HasBorderSigmaPiSigma F n k₁ s₁ f) :
    HasBorderSigmaPiSigma F n k₂ s₂ f := by
  rcases h with ⟨M, C, hCsize, hApprox⟩
  let zeroGate : PiSigmaGate (Polynomial F) n :=
    { scale := 0, fanin := 0, factors := Fin.elim0 }
  let C' : SigmaPiSigmaCircuit (Polynomial F) n k₂ :=
    { terms := fun i => if hi : i.val < k₁ then C.terms ⟨i.val, hi⟩ else zeroGate }
  have hSizeEq : C'.size = C.size := by
    unfold SigmaPiSigmaCircuit.size C'
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin k₂ => i.val < k₁)
        (Finset.univ.filter fun i : Fin k₂ => ¬i.val < k₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hsplit : (Finset.univ : Finset (Fin k₂)) =
        (Finset.univ.filter fun i : Fin k₂ => i.val < k₁) ∪
          (Finset.univ.filter fun i : Fin k₂ => ¬i.val < k₁) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : (∑ x ∈ Finset.univ.filter (fun i : Fin k₂ => ¬i.val < k₁),
        (if hi : x.val < k₁ then C.terms ⟨x.val, hi⟩ else zeroGate).fanin) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hn : ¬x.val < k₁ := (Finset.mem_filter.mp hx).2
      simp [hn, zeroGate]
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun (i : Fin k₂) (hi : i ∈ Finset.univ.filter fun j : Fin k₂ => j.val < k₁) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k₁))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ heq => Fin.ext (congrArg (Fin.val : Fin k₁ → ℕ) heq))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  have hEvalEq : C'.evalPoly = C.evalPoly := by
    unfold SigmaPiSigmaCircuit.evalPoly C'
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin k₂ => i.val < k₁)
        (Finset.univ.filter fun i : Fin k₂ => ¬i.val < k₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hsplit : (Finset.univ : Finset (Fin k₂)) =
        (Finset.univ.filter fun i : Fin k₂ => i.val < k₁) ∪
          (Finset.univ.filter fun i : Fin k₂ => ¬i.val < k₁) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : (∑ x ∈ Finset.univ.filter (fun i : Fin k₂ => ¬i.val < k₁),
        (if hi : x.val < k₁ then C.terms ⟨x.val, hi⟩ else zeroGate).evalPoly) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hn : ¬x.val < k₁ := (Finset.mem_filter.mp hx).2
      simp [hn, zeroGate, PiSigmaGate.evalPoly]
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun (i : Fin k₂) (hi : i ∈ Finset.univ.filter fun j : Fin k₂ => j.val < k₁) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k₁))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ heq => Fin.ext (congrArg (Fin.val : Fin k₁ → ℕ) heq))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  refine ⟨M, C', ?_, ?_⟩
  · rw [hSizeEq]; exact le_trans hCsize hs
  · rwa [hEvalEq]

/-- Unconditional degree lower bound on border `Σ^{[k]}ΠΣ` size: `f.totalDegree ≤ s`. -/
theorem border_sigmaPiSigma_size_ge_totalDegree {F : Type*} [CommRing F] {n k s : ℕ}
    {f : MvPolynomial (Fin n) F} (h : HasBorderSigmaPiSigma F n k s f) :
    f.totalDegree ≤ s := by
  rcases h with ⟨M, C, hCsize, hApprox⟩
  have heps : epsCoeff M C.evalPoly = f :=
    (borderApproximatesAt_iff_epsCoeff C.evalPoly f M).mp hApprox |>.2
  rw [← heps, totalDegree_le_iff_exponentWeight]
  intro α hα
  have hmem : α ∈ C.evalPoly.support := by
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    rw [coeff_epsCoeff] at hα
    intro h0
    rw [h0, Polynomial.coeff_zero] at hα
    exact hα rfl
  exact le_trans (exponentWeight_le_totalDegree hmem)
    (le_trans C.totalDegree_evalPoly_le hCsize)

/-! ## 4. Equivalence with Laurent-Series Border Approximation and General Circuits -/

section LaurentBridge

/-- Canonical ring homomorphism embedding `Polynomial F` into `F⸨X⸩`. -/
private noncomputable def polyToLaurentSeries {F : Type*} [CommSemiring F] :
    Polynomial F →+* F⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ F).comp (Polynomial.coeToPowerSeries.ringHom (R := F))

@[simp]
private theorem coeff_polyToLaurentSeries {F : Type*} [CommSemiring F]
    (p : Polynomial F) (i : ℤ) :
    (polyToLaurentSeries p).coeff i = if 0 ≤ i then p.coeff i.toNat else 0 := by
  cases i with
  | ofNat m =>
    change (HahnSeries.ofPowerSeries ℤ F (p : PowerSeries F)).coeff (m : ℤ) =
      if 0 ≤ (m : ℤ) then p.coeff (m : ℤ).toNat else 0
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simp
  | negSucc m =>
    have hneg : ¬(0 ≤ Int.negSucc m) := by omega
    rw [ite_eq_right hneg]
    change (HahnSeries.ofPowerSeries ℤ F (p : PowerSeries F)).coeff (Int.negSucc m) = 0
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    rintro ⟨a, _, ha⟩
    change (a : ℤ) = Int.negSucc m at ha
    omega

/-- Minimum-order predicate for polynomials over `F⸨X⸩`: no coefficient has a term below `X ^ t`. -/
private def LaurentOrdGe {σ F : Type*} [CommSemiring F] (t : ℤ)
    (u : MvPolynomial σ F⸨X⸩) : Prop :=
  ∀ (d : σ →₀ ℕ) (i : ℤ), i < t → (u.coeff d).coeff i = 0

private theorem LaurentOrdGe.mono {σ F : Type*} [CommSemiring F] {t t' : ℤ}
    {u : MvPolynomial σ F⸨X⸩} (h : LaurentOrdGe t u) (ht : t' ≤ t) :
    LaurentOrdGe t' u :=
  fun d i hi => h d i (by omega)

private theorem LaurentOrdGe.add {σ F : Type*} [CommSemiring F] {t : ℤ}
    {u v : MvPolynomial σ F⸨X⸩} (hu : LaurentOrdGe t u) (hv : LaurentOrdGe t v) :
    LaurentOrdGe t (u + v) := fun d i hi => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, HahnSeries.coeff_add,
    hu d i hi, hv d i hi, add_zero]

private theorem LaurentOrdGe.mul {σ F : Type*} [CommSemiring F] {t t' : ℤ}
    {u v : MvPolynomial σ F⸨X⸩} (hu : LaurentOrdGe t u) (hv : LaurentOrdGe t' v) :
    LaurentOrdGe (t + t') (u * v) := fun d i hi => by
  classical
  rw [MvPolynomial.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have h := (Finset.mem_antidiagonal.1 hij).2.2
  by_cases h1 : ij.1 < t
  · rw [hu x.1 _ h1, zero_mul]
  · rw [hv x.2 ij.2 (by omega), mul_zero]

private theorem laurentOrdGe_zero {σ F : Type*} [CommSemiring F] (t : ℤ) :
    LaurentOrdGe t (0 : MvPolynomial σ F⸨X⸩) :=
  fun _ _ _ => by simp

private theorem laurentOrdGe_C {σ F : Type*} [CommSemiring F] {t : ℤ} {a : F⸨X⸩}
    (ha : ∀ i < t, a.coeff i = 0) : LaurentOrdGe t (MvPolynomial.C a : MvPolynomial σ F⸨X⸩) := by
  classical
  intro d i hi
  rw [MvPolynomial.coeff_C]
  split_ifs
  exacts [ha i hi, rfl]

private theorem laurentOrdGe_X {σ F : Type*} [CommSemiring F] (j : σ) :
    LaurentOrdGe 0 (MvPolynomial.X j : MvPolynomial σ F⸨X⸩) := by
  classical
  intro d i hi
  rw [MvPolynomial.coeff_X]
  split_ifs
  · simp [HahnSeries.coeff_one, hi.ne]
  · rfl

private theorem laurentOrdGe_finsetSum {σ ι F : Type*} [CommSemiring F] {t : ℤ}
    (S : Finset ι) (f : ι → MvPolynomial σ F⸨X⸩) (h : ∀ i ∈ S, LaurentOrdGe t (f i)) :
    LaurentOrdGe t (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using laurentOrdGe_zero t
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Shift a Laurent series `a : F⸨X⸩` by `X ^ B` and truncate to an ordinary polynomial of degree
`< B + T`. -/
private noncomputable def laurentShiftTrunc {F : Type*} [CommSemiring F]
    (B T : ℕ) (a : F⸨X⸩) : Polynomial F :=
  ∑ m ∈ Finset.range (B + T), Polynomial.monomial m (a.coeff ((m : ℤ) - B))

private theorem coeff_laurentShiftTrunc {F : Type*} [CommSemiring F]
    (B T : ℕ) (a : F⸨X⸩) (k : ℕ) :
    (laurentShiftTrunc B T a).coeff k = if k < B + T then a.coeff ((k : ℤ) - B) else 0 := by
  unfold laurentShiftTrunc
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < B + T
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · exact Polynomial.coeff_monomial_same _ _
    · intro m _ hne; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro m hm
    have hlt := Finset.mem_range.mp hm
    exact Polynomial.coeff_monomial_of_ne _ (by omega)

private theorem coeff_single_neg_mul_laurentShiftTrunc {F : Type*} [CommRing F]
    {B T : ℕ} {a : F⸨X⸩} (hpole : ∀ i : ℤ, i < -(B : ℤ) → a.coeff i = 0)
    {i : ℤ} (hi : i < (T : ℤ)) :
    (HahnSeries.single (-(B : ℤ)) (1 : F) * polyToLaurentSeries (laurentShiftTrunc B T a)).coeff i =
      a.coeff i := by
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_polyToLaurentSeries]
  by_cases hge : -(B : ℤ) ≤ i
  · have hnonneg : 0 ≤ i - -(B : ℤ) := by omega
    rw [ite_eq_left hnonneg, coeff_laurentShiftTrunc]
    have hlt : (i - -(B : ℤ)).toNat < B + T := by omega
    rw [ite_eq_left hlt]
    congr 1
    omega
  · have hneg : ¬(0 ≤ i - -(B : ℤ)) := by omega
    rw [ite_eq_right hneg, hpole i (by omega)]

/-- **Polynomial-ring vs. Laurent-series border depth-three equivalence**:
Over any commutative ring `F`, a polynomial `f ∈ F[X_0, ..., X_{n-1}]` lies in
`HasBorderSigmaPiSigma F n k s` (approximated over `F[ε]`) if and only if it is approximated in
the sense of `Cslib.Circuits.Arithmetic.Approximates` by a `SigmaPiSigmaCircuit F⸨X⸩ n k` of
size at most `s`. -/
theorem hasBorderSigmaPiSigma_iff_laurentSeries {F : Type*} [CommRing F] {n k s : ℕ}
    {f : MvPolynomial (Fin n) F} :
    HasBorderSigmaPiSigma F n k s f ↔
      ∃ C : SigmaPiSigmaCircuit F⸨X⸩ n k, C.size ≤ s ∧ Approximates C.evalPoly f := by
  classical
  constructor
  · rintro ⟨M, C, hCsize, hApprox⟩
    have hvan : ∀ j < M, epsCoeff j C.evalPoly = 0 :=
      ((borderApproximatesAt_iff_epsCoeff C.evalPoly f M).mp hApprox).1
    have heq : epsCoeff M C.evalPoly = f :=
      ((borderApproximatesAt_iff_epsCoeff C.evalPoly f M).mp hApprox).2
    let C_L : SigmaPiSigmaCircuit F⸨X⸩ n k :=
      { terms := fun i =>
          { scale := HahnSeries.single (-(M : ℤ)) (1 : F) * polyToLaurentSeries (C.terms i).scale
            fanin := (C.terms i).fanin
            factors := fun j => ((C.terms i).factors j).mapRing polyToLaurentSeries } }
    refine ⟨C_L, hCsize, fun d z hz => ?_⟩
    have hEvalL : C_L.evalPoly =
        MvPolynomial.C (HahnSeries.single (-(M : ℤ)) (1 : F)) *
          MvPolynomial.map polyToLaurentSeries C.evalPoly := by
      unfold C_L SigmaPiSigmaCircuit.evalPoly PiSigmaGate.evalPoly
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      simp only [map_mul, MvPolynomial.map_C, map_prod, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun j _ => AffineForm.evalPoly_mapRing polyToLaurentSeries _
    rw [hEvalL, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, HahnSeries.coeff_single_mul,
      one_mul, coeff_polyToLaurentSeries]
    by_cases hneg : z - -(M : ℤ) < 0
    · have hnot0 : ¬(0 ≤ z - -(M : ℤ)) := by omega
      have hzne : z ≠ 0 := by omega
      rw [ite_eq_right hnot0, ite_eq_right hzne]
    · have hnonneg : 0 ≤ z - -(M : ℤ) := by omega
      rw [ite_eq_left hnonneg]
      by_cases hz0 : z = 0
      · subst hz0
        have hto : (0 - -(M : ℤ)).toNat = M := by omega
        rw [ite_eq_left rfl, hto, ← coeff_epsCoeff, heq]
      · rw [ite_eq_right hz0]
        have hlt : (z - -(M : ℤ)).toNat < M := by omega
        rw [← coeff_epsCoeff, hvan _ hlt]
        simp
  · rintro ⟨C, hCsize, hApprox⟩
    -- Collect a uniform pole bound `B : ℕ` across all constants in `C`.
    let gatePole (i : Fin k) : ℕ :=
      (C.terms i).scale.order.natAbs +
        ∑ j : Fin (C.terms i).fanin,
          (((C.terms i).factors j).constCoeff.order.natAbs +
            ∑ v : Fin n, (((C.terms i).factors j).linCoeff v).order.natAbs)
    let B : ℕ := ∑ i : Fin k, gatePole i
    have hpole_of_le : ∀ {a : F⸨X⸩}, a.order.natAbs ≤ B → ∀ z : ℤ, z < -(B : ℤ) → a.coeff z = 0 :=
      fun hle z hz => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have hscale_pole : ∀ i : Fin k, ∀ z : ℤ, z < -(B : ℤ) → (C.terms i).scale.coeff z = 0 := by
      intro i
      have h1 : (C.terms i).scale.order.natAbs ≤ gatePole i := Nat.le_add_right _ _
      exact hpole_of_le (le_trans h1
        (Finset.single_le_sum (f := gatePole) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    have hconst_pole : ∀ (i : Fin k) (j : Fin (C.terms i).fanin),
        ∀ z : ℤ, z < -(B : ℤ) → ((C.terms i).factors j).constCoeff.coeff z = 0 := by
      intro i j
      refine hpole_of_le ?_
      have h1 : ((C.terms i).factors j).constCoeff.order.natAbs ≤
          ∑ j' : Fin (C.terms i).fanin,
            (((C.terms i).factors j').constCoeff.order.natAbs +
              ∑ v : Fin n, (((C.terms i).factors j').linCoeff v).order.natAbs) :=
        le_trans (Nat.le_add_right _ _)
          (Finset.single_le_sum
            (f := fun j' : Fin (C.terms i).fanin =>
              ((C.terms i).factors j').constCoeff.order.natAbs +
                ∑ v : Fin n, (((C.terms i).factors j').linCoeff v).order.natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      exact le_trans h1 (le_trans (Nat.le_add_left _ _)
        (Finset.single_le_sum (f := gatePole) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    have hlin_pole : ∀ (i : Fin k) (j : Fin (C.terms i).fanin) (v : Fin n),
        ∀ z : ℤ, z < -(B : ℤ) → (((C.terms i).factors j).linCoeff v).coeff z = 0 := by
      intro i j v
      refine hpole_of_le ?_
      have h0 : (((C.terms i).factors j).linCoeff v).order.natAbs ≤
          ∑ v' : Fin n, (((C.terms i).factors j).linCoeff v').order.natAbs :=
        Finset.single_le_sum
          (f := fun v' : Fin n => (((C.terms i).factors j).linCoeff v').order.natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have h1 : (((C.terms i).factors j).linCoeff v).order.natAbs ≤
          ∑ j' : Fin (C.terms i).fanin,
            (((C.terms i).factors j').constCoeff.order.natAbs +
              ∑ v' : Fin n, (((C.terms i).factors j').linCoeff v').order.natAbs) :=
        le_trans (le_trans h0 (Nat.le_add_left _ _))
          (Finset.single_le_sum
            (f := fun j' : Fin (C.terms i).fanin =>
              ((C.terms i).factors j').constCoeff.order.natAbs +
                ∑ v' : Fin n, (((C.terms i).factors j').linCoeff v').order.natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      exact le_trans h1 (le_trans (Nat.le_add_left _ _)
        (Finset.single_le_sum (f := gatePole) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    let D : ℕ := C.maxDeg
    let T : ℕ := D * B + 1
    let M : ℕ := (D + 1) * B
    -- Truncate and clear poles uniformly across every gate of `C`.
    let truncAff (L : AffineForm F⸨X⸩ n) : AffineForm (Polynomial F) n :=
      { constCoeff := laurentShiftTrunc B T L.constCoeff
        linCoeff := fun v => laurentShiftTrunc B T (L.linCoeff v) }
    let C_poly : SigmaPiSigmaCircuit (Polynomial F) n k :=
      { terms := fun i =>
          { scale := Polynomial.X ^ ((D - (C.terms i).fanin) * B) *
              laurentShiftTrunc B T (C.terms i).scale
            fanin := (C.terms i).fanin
            factors := fun j => truncAff ((C.terms i).factors j) } }
    have hSz : C_poly.size = C.size := rfl
    -- Compare the pole-restored truncation `X^(-M) * map polyToLaurentSeries C_poly.evalPoly`
    -- against `C.evalPoly`: their difference has order `≥ 1`!
    let sNegB : F⸨X⸩ := HahnSeries.single (-(B : ℤ)) 1
    let sNegM : F⸨X⸩ := HahnSeries.single (-(M : ℤ)) 1
    have hOrdFac : ∀ (i : Fin k) (j : Fin (C.terms i).fanin),
        LaurentOrdGe (-(B : ℤ)) ((C.terms i).factors j).evalPoly ∧
        LaurentOrdGe (-(B : ℤ))
          (MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff ((C.terms i).factors j)).evalPoly) ∧
        LaurentOrdGe (T : ℤ)
          (MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff ((C.terms i).factors j)).evalPoly -
            ((C.terms i).factors j).evalPoly) := by
      intro i j
      let L := (C.terms i).factors j
      have hL_ord : LaurentOrdGe (-(B : ℤ)) L.evalPoly := by
        unfold AffineForm.evalPoly
        refine (laurentOrdGe_C (hconst_pole i j)).add (laurentOrdGe_finsetSum _ _ fun v _ => ?_)
        simpa using (laurentOrdGe_C (hlin_pole i j v)).mul (laurentOrdGe_X v)
      have hdiff_c : ∀ z < (T : ℤ),
          (sNegB * polyToLaurentSeries (laurentShiftTrunc B T L.constCoeff) -
            L.constCoeff).coeff z = 0 := fun z hz => by
        rw [HahnSeries.coeff_sub,
          coeff_single_neg_mul_laurentShiftTrunc (hconst_pole i j) hz, sub_self]
      have hdiff_l : ∀ v : Fin n, ∀ z < (T : ℤ),
          (sNegB * polyToLaurentSeries (laurentShiftTrunc B T (L.linCoeff v)) -
            L.linCoeff v).coeff z = 0 := fun v z hz => by
        rw [HahnSeries.coeff_sub,
          coeff_single_neg_mul_laurentShiftTrunc (hlin_pole i j v) hz, sub_self]
      have hdiff_ord : LaurentOrdGe (T : ℤ)
          (MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff L).evalPoly - L.evalPoly) := by
        have hrew : MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff L).evalPoly - L.evalPoly =
            MvPolynomial.C
              (sNegB * polyToLaurentSeries (laurentShiftTrunc B T L.constCoeff) - L.constCoeff) +
            ∑ v : Fin n,
              MvPolynomial.C
                (sNegB * polyToLaurentSeries (laurentShiftTrunc B T (L.linCoeff v)) -
                  L.linCoeff v) *
              MvPolynomial.X v := by
          unfold truncAff AffineForm.evalPoly
          simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
            mul_add, Finset.mul_sum, MvPolynomial.C_sub, sub_mul,
            Finset.sum_sub_distrib, mul_assoc]
          abel
        rw [hrew]
        refine (laurentOrdGe_C hdiff_c).add (laurentOrdGe_finsetSum _ _ fun v _ => ?_)
        simpa using (laurentOrdGe_C (hdiff_l v)).mul (laurentOrdGe_X v)
      have htrunc_ord : LaurentOrdGe (-(B : ℤ))
          (MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff L).evalPoly) := by
        have hdecomp : MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff L).evalPoly =
            L.evalPoly +
              (MvPolynomial.C sNegB *
                MvPolynomial.map polyToLaurentSeries (truncAff L).evalPoly - L.evalPoly) := by
          abel
        rw [hdecomp]
        exact hL_ord.add (hdiff_ord.mono (by omega))
      exact ⟨hL_ord, htrunc_ord, hdiff_ord⟩
    have hProdDiff : ∀ {m : ℕ} (A B_p : Fin m → MvPolynomial (Fin n) F⸨X⸩),
        (∀ j, LaurentOrdGe (-(B : ℤ)) (A j)) →
        (∀ j, LaurentOrdGe (-(B : ℤ)) (B_p j)) →
        (∀ j, LaurentOrdGe (T : ℤ) (A j - B_p j)) →
        LaurentOrdGe (-(m * B : ℕ) : ℤ) (∏ j : Fin m, A j) ∧
        LaurentOrdGe (-(m * B : ℕ) : ℤ) (∏ j : Fin m, B_p j) ∧
        LaurentOrdGe ((T : ℤ) - ((m - 1 : ℕ) * B : ℕ))
          ((∏ j : Fin m, A j) - (∏ j : Fin m, B_p j)) := by
      intro m
      induction m with
      | zero =>
        intro A B_p _ _ _
        have h1 : LaurentOrdGe (0 : ℤ) (1 : MvPolynomial (Fin n) F⸨X⸩) := by
          simpa using laurentOrdGe_C (σ := Fin n) (t := 0) (a := (1 : F⸨X⸩)) fun i hi => by
            simp [HahnSeries.coeff_one, hi.ne]
        refine ⟨by simpa using h1, by simpa using h1, by simpa using laurentOrdGe_zero _⟩
      | succ m ih =>
        intro A B_p hA hBp hD
        rcases ih (fun j => A j.succ) (fun j => B_p j.succ) (fun j => hA j.succ)
          (fun j => hBp j.succ) (fun j => hD j.succ) with ⟨hPA, hPB, hPD⟩
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        have h1 : LaurentOrdGe (-((m + 1) * B : ℕ) : ℤ) (A 0 * ∏ j : Fin m, A j.succ) :=
          ((hA 0).mul hPA).mono (by push_cast; nlinarith)
        have h2 : LaurentOrdGe (-((m + 1) * B : ℕ) : ℤ) (B_p 0 * ∏ j : Fin m, B_p j.succ) :=
          ((hBp 0).mul hPB).mono (by push_cast; nlinarith)
        cases m with
        | zero =>
          refine ⟨h1, h2, ?_⟩
          simpa using hD 0
        | succ m' =>
          refine ⟨h1, h2, ?_⟩
          have hsplit : A 0 * (∏ j : Fin (m' + 1), A j.succ) -
              B_p 0 * (∏ j : Fin (m' + 1), B_p j.succ) =
              (A 0 - B_p 0) * (∏ j : Fin (m' + 1), A j.succ) +
                B_p 0 * ((∏ j : Fin (m' + 1), A j.succ) -
                  (∏ j : Fin (m' + 1), B_p j.succ)) := by ring
          rw [hsplit]
          refine (((hD 0).mul hPA).mono ?_).add (((hBp 0).mul hPD).mono ?_)
          · push_cast; nlinarith
          · simp only [Nat.add_sub_cancel]; push_cast; nlinarith
    have hSinglePow : ∀ r : ℕ,
        polyToLaurentSeries ((Polynomial.X : Polynomial F) ^ r) =
          HahnSeries.single (r : ℤ) 1 := by
      intro r; ext z
      rw [coeff_polyToLaurentSeries, Polynomial.coeff_X_pow, HahnSeries.coeff_single]
      cases z with
      | ofNat u =>
        simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
          Nat.cast_inj]
      | negSucc u =>
        have h1 : ¬(0 ≤ Int.negSucc u) := by omega
        simp [h1]
    have hPowSingleNeg : ∀ r : ℕ,
        sNegB ^ r = HahnSeries.single (-((r * B : ℕ) : ℤ)) (1 : F) := by
      intro r
      induction r with
      | zero => simp [HahnSeries.single_zero_one]
      | succ r ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
        refine congrArg (fun k => HahnSeries.single k (1 : F)) ?_
        push_cast
        ring
    have hGateDiff : ∀ i : Fin k,
        LaurentOrdGe (1 : ℤ)
          (MvPolynomial.C sNegM * MvPolynomial.map polyToLaurentSeries (C_poly.terms i).evalPoly -
            (C.terms i).evalPoly) := by
      intro i
      by_cases hdi0 : (C.terms i).fanin = 0
      · have hGate0 : MvPolynomial.C sNegM *
            MvPolynomial.map polyToLaurentSeries (C_poly.terms i).evalPoly -
            (C.terms i).evalPoly =
            MvPolynomial.C
              (sNegB * polyToLaurentSeries (laurentShiftTrunc B T (C.terms i).scale) -
                (C.terms i).scale) := by
          unfold C_poly PiSigmaGate.evalPoly
          dsimp only
          have hEmp : IsEmpty (Fin (C.terms i).fanin) := ⟨fun j => by have := j.isLt; omega⟩
          rw [Finset.prod_eq_one (fun j _ => hEmp.elim j),
            Finset.prod_eq_one (fun j _ => hEmp.elim j), mul_one, mul_one, MvPolynomial.map_C,
            map_mul, hSinglePow, ← MvPolynomial.C_mul, ← map_sub]
          congr 1
          rw [← mul_assoc]
          congr 2
          dsimp only [sNegM, sNegB, M]
          rw [hdi0, Nat.sub_zero, HahnSeries.single_mul_single, one_mul]
          refine congrArg (fun k => HahnSeries.single k (1 : F)) ?_
          push_cast
          ring
        rw [hGate0]
        exact (laurentOrdGe_C fun z hz => by
          rw [HahnSeries.coeff_sub,
            coeff_single_neg_mul_laurentShiftTrunc (hscale_pole i) hz, sub_self]).mono (by
          dsimp only [T]; omega)
      · let d_i := (C.terms i).fanin
        have hdi_pos : 1 ≤ d_i := Nat.pos_of_ne_zero hdi0
        have hdi_le : d_i ≤ D :=
          Finset.le_sup (f := fun j : Fin k => (C.terms j).fanin) (Finset.mem_univ i)
        have hGateShift : MvPolynomial.C sNegM *
            MvPolynomial.map polyToLaurentSeries (C_poly.terms i).evalPoly =
            MvPolynomial.C (sNegB * polyToLaurentSeries (laurentShiftTrunc B T (C.terms i).scale)) *
              ∏ j : Fin d_i,
                (MvPolynomial.C sNegB *
                  MvPolynomial.map polyToLaurentSeries
                    (truncAff ((C.terms i).factors j)).evalPoly) := by
          unfold C_poly PiSigmaGate.evalPoly
          dsimp only
          rw [map_mul, MvPolynomial.map_C, map_prod, map_mul, hSinglePow,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← map_pow, hPowSingleNeg]
          have hM_split : sNegM * HahnSeries.single (((D - d_i) * B : ℕ) : ℤ) (1 : F) =
              sNegB * HahnSeries.single (-((d_i * B : ℕ) : ℤ)) (1 : F) := by
            dsimp only [sNegM, sNegB, M]
            rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
            refine congrArg (fun k => HahnSeries.single k (1 : F)) ?_
            have hsub : (D - d_i) * B + d_i * B = D * B := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hdi_le]
            have hsubZ : (((D - d_i) * B : ℕ) : ℤ) + ((d_i * B : ℕ) : ℤ) = ((D * B : ℕ) : ℤ) := by
              exact_mod_cast hsub
            have hDB : (((D + 1) * B : ℕ) : ℤ) = ((D * B : ℕ) : ℤ) + (B : ℤ) := by
              push_cast; ring
            linarith
          simp only [← mul_assoc, ← MvPolynomial.C_mul]
          rw [hM_split]
          simp only [MvPolynomial.C_mul]
          ring
        rw [hGateShift]
        let scA : MvPolynomial (Fin n) F⸨X⸩ := MvPolynomial.C
          (sNegB * polyToLaurentSeries (laurentShiftTrunc B T (C.terms i).scale))
        let scB : MvPolynomial (Fin n) F⸨X⸩ := MvPolynomial.C (C.terms i).scale
        let pA := ∏ j : Fin d_i,
          (MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff ((C.terms i).factors j)).evalPoly)
        let pB := ∏ j : Fin d_i, ((C.terms i).factors j).evalPoly
        have hsc_diff : LaurentOrdGe (T : ℤ) (scA - scB) := by
          rw [show scA - scB = MvPolynomial.C
            (sNegB * polyToLaurentSeries (laurentShiftTrunc B T (C.terms i).scale) -
              (C.terms i).scale) by rw [map_sub]]
          exact laurentOrdGe_C fun z hz => by
            rw [HahnSeries.coeff_sub,
              coeff_single_neg_mul_laurentShiftTrunc (hscale_pole i) hz, sub_self]
        have hscB_ord : LaurentOrdGe (-(B : ℤ)) scB := laurentOrdGe_C (hscale_pole i)
        rcases hProdDiff
          (fun j : Fin d_i => MvPolynomial.C sNegB *
            MvPolynomial.map polyToLaurentSeries (truncAff ((C.terms i).factors j)).evalPoly)
          (fun j : Fin d_i => ((C.terms i).factors j).evalPoly)
          (fun j => (hOrdFac i j).2.1) (fun j => (hOrdFac i j).1) (fun j => (hOrdFac i j).2.2) with
          ⟨hPA_ord, _, hPD_ord⟩
        change LaurentOrdGe (1 : ℤ) (scA * pA - scB * pB)
        rw [show scA * pA - scB * pB = (scA - scB) * pA + scB * (pA - pB) by ring]
        refine ((hsc_diff.mul hPA_ord).mono ?_).add ((hscB_ord.mul hPD_ord).mono ?_)
        · dsimp only [T]
          have hmul_le : d_i * B ≤ D * B := Nat.mul_le_mul_right B hdi_le
          omega
        · dsimp only [T]
          have hmul_le : (d_i - 1) * B + B ≤ D * B := by
            have h1 : (d_i - 1) * B + B = d_i * B := by
              rw [show (d_i - 1) * B + B = (d_i - 1 + 1) * B by ring, Nat.sub_add_cancel hdi_pos]
            rw [h1]
            exact Nat.mul_le_mul_right B hdi_le
          omega
    have hSumDiff : LaurentOrdGe (1 : ℤ)
        (MvPolynomial.C sNegM * MvPolynomial.map polyToLaurentSeries C_poly.evalPoly -
          C.evalPoly) := by
      have hrew : MvPolynomial.C sNegM * MvPolynomial.map polyToLaurentSeries C_poly.evalPoly -
          C.evalPoly =
          ∑ i : Fin k,
            (MvPolynomial.C sNegM *
              MvPolynomial.map polyToLaurentSeries (C_poly.terms i).evalPoly -
              (C.terms i).evalPoly) := by
        unfold SigmaPiSigmaCircuit.evalPoly
        rw [map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hrew]
      exact laurentOrdGe_finsetSum Finset.univ _ fun i _ => hGateDiff i
    refine ⟨M, C_poly, hSz.trans_le hCsize, ?_⟩
    rw [borderApproximatesAt_iff_epsCoeff]
    have hcoeff_eq : ∀ (α : Fin n →₀ ℕ) (j : ℕ), j ≤ M →
        (C_poly.evalPoly.coeff α).coeff j =
          if j = M then f.coeff α else 0 := by
      intro α j hj
      have hdiff0 := hSumDiff α ((j : ℤ) - M) (by omega)
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, coeff_polyToLaurentSeries,
        sub_eq_zero] at hdiff0
      have hnonneg : 0 ≤ (j : ℤ) - M - -(M : ℤ) := by omega
      have hto : ((j : ℤ) - M - -(M : ℤ)).toNat = j := by omega
      rw [ite_eq_left hnonneg, hto] at hdiff0
      rw [hdiff0, hApprox α ((j : ℤ) - M) (by omega)]
      by_cases hjm : j = M
      · subst hjm; simp
      · have hne : (j : ℤ) - M ≠ 0 := by omega
        simp [hjm, hne]
    refine ⟨fun j hj => ?_, ?_⟩
    · ext α
      rw [coeff_epsCoeff, hcoeff_eq α j (Nat.le_of_lt hj), ite_eq_right (Nat.ne_of_lt hj)]
      simp
    · ext α
      rw [coeff_epsCoeff, hcoeff_eq α M le_rfl, ite_eq_left rfl]

/-- Every `SigmaPiSigmaCircuit K n k` computes its polynomial within
`k * (C.maxDeg * (n * 4 + 4) + 4) + 1` arithmetic circuit nodes. -/
theorem SigmaPiSigmaCircuit.computedWithin {K : Type*} [CommRing K] {n k : ℕ}
    (C : SigmaPiSigmaCircuit K n k) :
    ComputedWithin C.evalPoly (k * (C.maxDeg * (n * 4 + 4) + 4) + 1) := by
  have hAff : ∀ L : AffineForm K n, ComputedWithin L.evalPoly (n * 4 + 3) := by
    intro L
    unfold AffineForm.evalPoly
    have hsum : ComputedWithin
        (∑ i : Fin n, MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i) (n * 4 + 1) := by
      have h := ComputedWithin.sum (Finset.univ : Finset (Fin n))
        (f := fun i => MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i) (s := 3) fun i _ =>
          (computedWithin_C (L.linCoeff i)).mul (computedWithin_X i)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    exact ((computedWithin_C L.constCoeff).add hsum).mono (by omega)
  have hGate : ∀ i : Fin k, ComputedWithin (C.terms i).evalPoly
      (C.maxDeg * (n * 4 + 4) + 3) := by
    intro i
    have hle : (C.terms i).fanin ≤ C.maxDeg :=
      Finset.le_sup (f := fun j : Fin k => (C.terms j).fanin) (Finset.mem_univ i)
    unfold PiSigmaGate.evalPoly
    have hprod := ComputedWithin.prod (Finset.univ : Finset (Fin (C.terms i).fanin))
      (f := fun j => ((C.terms i).factors j).evalPoly) (s := n * 4 + 3) fun j _ => hAff _
    have hprod' : ComputedWithin (∏ j : Fin (C.terms i).fanin, ((C.terms i).factors j).evalPoly)
        (C.maxDeg * (n * 4 + 4) + 1) := by
      refine hprod.mono ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1
    exact ((computedWithin_C (C.terms i).scale).mul hprod').mono (by omega)
  unfold SigmaPiSigmaCircuit.evalPoly
  have hsum := ComputedWithin.sum (Finset.univ : Finset (Fin k))
    (f := fun i => (C.terms i).evalPoly) (s := C.maxDeg * (n * 4 + 4) + 3) fun i _ => hGate i
  simpa [Finset.card_univ, Fintype.card_fin] using hsum

/-- Every polynomial in `HasBorderSigmaPiSigma F n k s` is approximated by a general arithmetic
circuit of size `k * (s * (n * 4 + 4) + 4) + 1` in `ApproximatedWithin`. -/
theorem HasBorderSigmaPiSigma.approximatedWithin {F : Type*} [CommRing F] {n k s : ℕ}
    {f : MvPolynomial (Fin n) F} (h : HasBorderSigmaPiSigma F n k s f) :
    ApproximatedWithin f (k * (s * (n * 4 + 4) + 4) + 1) := by
  obtain ⟨C, hCsize, hApprox⟩ := hasBorderSigmaPiSigma_iff_laurentSeries.mp h
  refine ⟨C.evalPoly, hApprox, C.computedWithin.mono ?_⟩
  have hdeg : C.maxDeg ≤ s := le_trans C.maxDeg_le_size hCsize
  have h1 : C.maxDeg * (n * 4 + 4) + 4 ≤ s * (n * 4 + 4) + 4 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hdeg) 4
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k h1) 1

end LaurentBridge

/-! ## 5. Diagonal Circuits (`Σ∧Σ`) and Ratios (`DiagRatio`) -/

/-- A powering gate `coeff · (base)^exp` (`∧Σ` term). -/
structure DiagTerm (R : Type*) (n : ℕ) : Type _ where
  /-- Outer scalar coefficient. -/
  coeff : R
  /-- Powering exponent. -/
  exp : ℕ
  /-- Base affine-linear form. -/
  base : AffineForm R n

/-- Formal multivariate polynomial computed by a `DiagTerm`. -/
noncomputable def DiagTerm.evalPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (T : DiagTerm R n) : MvPolynomial (Fin n) R :=
  MvPolynomial.C T.coeff * T.base.evalPoly ^ T.exp

/-- A depth-three diagonal circuit `Σ^{[s]}∧Σ` (`∑_{i < s} c_i · ℓ_i^{e_i}`). -/
structure DiagCircuit (R : Type*) (n s : ℕ) : Type _ where
  /-- The `s` powering terms summed by the circuit. -/
  terms : Fin s → DiagTerm R n

/-- Formal multivariate polynomial computed by a `DiagCircuit R n s`. -/
noncomputable def DiagCircuit.evalPoly {R : Type*} [CommSemiring R] {n s : ℕ}
    (D : DiagCircuit R n s) : MvPolynomial (Fin n) R :=
  ∑ i : Fin s, (D.terms i).evalPoly

/-- Maximum exponent `max_{i < s} e_i` across a `DiagCircuit`. -/
def DiagCircuit.maxExp {R : Type*} {n s : ℕ} (D : DiagCircuit R n s) : ℕ :=
  Finset.univ.sup fun i : Fin s => (D.terms i).exp

/-- Push a `DiagCircuit` forward along `φ : R →+* S`. -/
def DiagCircuit.mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n s : ℕ} (D : DiagCircuit R n s) : DiagCircuit S n s where
  terms := fun i =>
    { coeff := φ (D.terms i).coeff
      exp := (D.terms i).exp
      base := (D.terms i).base.mapRing φ }

/-- `DiagCircuit.mapRing` preserves `maxExp` and commutes with `evalPoly`. -/
@[simp]
theorem DiagCircuit.evalPoly_mapRing {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n s : ℕ} (D : DiagCircuit R n s) :
    (D.mapRing φ).maxExp = D.maxExp ∧ (D.mapRing φ).evalPoly = MvPolynomial.map φ D.evalPoly := by
  refine ⟨rfl, ?_⟩
  simp [DiagCircuit.mapRing, DiagCircuit.evalPoly, DiagTerm.evalPoly, map_sum, map_mul, map_pow,
    MvPolynomial.map_C]

/-- Border diagonal circuit class: `f` is `ε`-approximated by a `DiagCircuit` of size `s` and
maximum exponent at most `E`. -/
def HasBorderDiag (F : Type*) [CommSemiring F] (n s E : ℕ)
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ (M : ℕ) (D : DiagCircuit (Polynomial F) n s),
    D.maxExp ≤ E ∧ BorderApproximatesAt D.evalPoly f M

/-- Formal ratio `num / den` of two diagonal circuits (`Σ∧Σ / Σ∧Σ`). -/
structure DiagRatio (R : Type*) (n sNum sDen : ℕ) : Type _ where
  /-- Numerator diagonal circuit. -/
  num : DiagCircuit R n sNum
  /-- Denominator diagonal circuit. -/
  den : DiagCircuit R n sDen

/-! ## 6. Matrix Rank and Nonsingular Minors -/

/-- Every matrix over a field of rank at least `k` has a `k × k` submatrix with nonzero
determinant. -/
theorem exists_submatrix_det_ne_zero_of_rank_ge {K : Type*} [Field K] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hk : k ≤ A.rank) :
    ∃ (rowIdx : Fin k → Fin m) (colIdx : Fin k → Fin n),
      (A.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  -- Step 1: Extract `k` linearly independent columns of `A`.
  have hColSpan : Module.finrank K (Submodule.span K (Set.range A.col)) = A.rank :=
    A.rank_eq_finrank_span_cols.symm
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ := exists_linearIndependent K (Set.range A.col)
  have ht_fin : t.Finite := (Set.finite_range A.col).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  let tFin := ht_fin.toFinset
  have ht_card : tFin.card = A.rank := by
    have h1 := finrank_span_eq_card hli_t
    rw [Subtype.range_coe, hspan_t, hColSpan] at h1
    have hcard : Fintype.card t = tFin.card := by
      simp [tFin]
    rw [hcard] at h1
    exact h1.symm
  let et : Fin tFin.card ≃ tFin := (Fintype.equivFinOfCardEq (Fintype.card_coe tFin)).symm
  have hcol_ex : ∀ j : Fin k, ∃ c : Fin n, A.col c = (et ⟨j.val, by omega⟩).val := fun j =>
    ht_sub (ht_fin.mem_toFinset.mp (et ⟨j.val, by omega⟩).property)
  let colIdx : Fin k → Fin n := fun j => Classical.choose (hcol_ex j)
  have hcol_eq : ∀ j : Fin k, A.col (colIdx j) = (et ⟨j.val, by omega⟩).val :=
    fun j => Classical.choose_spec (hcol_ex j)
  let A₁ : Matrix (Fin m) (Fin k) K := A.submatrix id colIdx
  have hA₁_li : LinearIndependent K A₁.col := by
    have hfn : A₁.col = fun j : Fin k => ((⟨(et ⟨j.val, by omega⟩).val,
        ht_fin.mem_toFinset.mp (et ⟨j.val, by omega⟩).property⟩ : t) : Fin m → K) := by
      funext j
      exact hcol_eq j
    rw [hfn]
    refine hli_t.comp (fun j : Fin k => ⟨(et ⟨j.val, by omega⟩).val,
      ht_fin.mem_toFinset.mp (et ⟨j.val, by omega⟩).property⟩) ?_
    intro j₁ j₂ h
    have hval : (et ⟨j₁.val, by omega⟩ : tFin) = et ⟨j₂.val, by omega⟩ :=
      Subtype.ext (congrArg (Subtype.val : t → Fin m → K) h)
    have hfin := et.injective hval
    exact Fin.ext (congrArg (Fin.val : Fin tFin.card → ℕ) hfin)
  have hA₁_rank : A₁.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hA₁_li,
      Fintype.card_fin]
  -- Step 2: Apply the same column extraction to `A₁ᵀ` (`rank = k`) to pick `k` independent rows.
  have hRowSpan : Module.finrank K (Submodule.span K (Set.range A₁ᵀ.col)) = k := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, hA₁_rank]
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent K (Set.range A₁ᵀ.col)
  have hs_fin : s.Finite := (Set.finite_range A₁ᵀ.col).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let sFin := hs_fin.toFinset
  have hs_card : sFin.card = k := by
    have h1 := finrank_span_eq_card hli_s
    rw [Subtype.range_coe, hspan_s, hRowSpan] at h1
    have hcard : Fintype.card s = sFin.card := by
      simp [sFin]
    rw [hcard] at h1
    exact h1.symm
  let es : Fin sFin.card ≃ sFin := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm
  have hrow_ex : ∀ i : Fin k, ∃ r : Fin m, A₁ᵀ.col r = (es ⟨i.val, by omega⟩).val := fun i =>
    hs_sub (hs_fin.mem_toFinset.mp (es ⟨i.val, by omega⟩).property)
  let rowIdx : Fin k → Fin m := fun i => Classical.choose (hrow_ex i)
  have hrow_eq : ∀ i : Fin k, A₁ᵀ.col (rowIdx i) = (es ⟨i.val, by omega⟩).val :=
    fun i => Classical.choose_spec (hrow_ex i)
  refine ⟨rowIdx, colIdx, ?_⟩
  let M : Matrix (Fin k) (Fin k) K := A.submatrix rowIdx colIdx
  have hMT_li : LinearIndependent K Mᵀ.col := by
    have hfn : Mᵀ.col = fun i : Fin k => ((⟨(es ⟨i.val, by omega⟩).val,
        hs_fin.mem_toFinset.mp (es ⟨i.val, by omega⟩).property⟩ : s) : Fin k → K) := by
      funext i
      exact hrow_eq i
    rw [hfn]
    refine hli_s.comp (fun i : Fin k => ⟨(es ⟨i.val, by omega⟩).val,
      hs_fin.mem_toFinset.mp (es ⟨i.val, by omega⟩).property⟩) ?_
    intro i₁ i₂ h
    have hval : (es ⟨i₁.val, by omega⟩ : sFin) = es ⟨i₂.val, by omega⟩ :=
      Subtype.ext (congrArg (Subtype.val : s → Fin k → K) h)
    have hfin := es.injective hval
    exact Fin.ext (congrArg (Fin.val : Fin sFin.card → ℕ) hfin)
  intro hdet0
  have hMT_det0 : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMT_det0
  have hcomb : ∑ i : Fin k, v i • Mᵀ.col i = 0 := by
    funext j
    have hj := congrFun hv_mul j
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hj
  have hv0 := Fintype.linearIndependent_iff.mp hMT_li v hcomb
  exact hv_ne (funext hv0)

/-! ## 7. Kronecker Exponent Weights and Leading-Monomial Multiplicativity -/

/-- Product of powers of a single element equals the element raised to the sum of exponents. -/
theorem prod_pow_eq_pow_sum {M ι : Type*} [CommMonoid M] (s : Finset ι) (a : M) (e : ι → ℕ) :
    (∏ i ∈ s, a ^ e i) = a ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]

/-- Base-`D` Kronecker exponent weight `∑ i, α i · D ^ i`. -/
def kroneckerWeight (D : ℕ) {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, α i * D ^ i.val

@[simp]
theorem kroneckerWeight_zero (D : ℕ) {n : ℕ} :
    kroneckerWeight D (0 : Fin n →₀ ℕ) = 0 := by
  simp [kroneckerWeight]

theorem kroneckerWeight_add (D : ℕ) {n : ℕ} (α β : Fin n →₀ ℕ) :
    kroneckerWeight D (α + β) = kroneckerWeight D α + kroneckerWeight D β := by
  simp [kroneckerWeight, add_mul, Finset.sum_add_distrib]

theorem kroneckerWeight_cons (D : ℕ) {n : ℕ} (k : ℕ) (α : Fin n →₀ ℕ) :
    kroneckerWeight D (Finsupp.cons k α) = k + D * kroneckerWeight D α := by
  unfold kroneckerWeight
  rw [Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Fin.val_zero, pow_zero, mul_one, Finsupp.cons_succ,
    Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Every `D`-bounded exponent vector `α` (`∀ i, α i < D`) has `kroneckerWeight D α < D^n`. -/
theorem kroneckerWeight_lt_pow {D : ℕ} (hD : 1 ≤ D) :
    ∀ {n : ℕ} {α : Fin n →₀ ℕ}, (∀ i : Fin n, α i < D) → kroneckerWeight D α < D ^ n
  | 0, α, _ => by
    have h0 : α = 0 := Subsingleton.elim α 0
    subst h0; simp
  | n + 1, α, hα => by
    have hcons : α = Finsupp.cons (α 0) (Finsupp.tail α) := (Finsupp.cons_tail α).symm
    rw [hcons, kroneckerWeight_cons, pow_succ']
    have h0 : α 0 < D := hα 0
    have htail : kroneckerWeight D (Finsupp.tail α) < D ^ n :=
      kroneckerWeight_lt_pow hD (fun j => hα j.succ)
    have hle : kroneckerWeight D (Finsupp.tail α) + 1 ≤ D ^ n := htail
    calc
      α 0 + D * kroneckerWeight D (Finsupp.tail α)
        < D + D * kroneckerWeight D (Finsupp.tail α) := by omega
      _ = D * (kroneckerWeight D (Finsupp.tail α) + 1) := by ring
      _ ≤ D * D ^ n := Nat.mul_le_mul_left D hle

/-- Base-`D` digit injectivity: `kroneckerWeight D` is injective on exponent vectors with all
entries strictly less than `D`. -/
theorem kroneckerWeight_injective_on_bounded (D : ℕ) :
    ∀ {n : ℕ} {α β : Fin n →₀ ℕ},
      (∀ i : Fin n, α i < D) → (∀ i : Fin n, β i < D) →
      kroneckerWeight D α = kroneckerWeight D β → α = β
  | 0, α, β, _, _, _ => Subsingleton.elim α β
  | n + 1, α, β, hα, hβ, hEq => by
    have hDpos : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (hα 0)
    have hαc : α = Finsupp.cons (α 0) (Finsupp.tail α) := (Finsupp.cons_tail α).symm
    have hβc : β = Finsupp.cons (β 0) (Finsupp.tail β) := (Finsupp.cons_tail β).symm
    rw [hαc, hβc, kroneckerWeight_cons, kroneckerWeight_cons] at hEq
    have hmod1 : (α 0 + D * kroneckerWeight D (Finsupp.tail α)) % D = α 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hα 0)]
    have hmod2 : (β 0 + D * kroneckerWeight D (Finsupp.tail β)) % D = β 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hβ 0)]
    have h0eq : α 0 = β 0 := by rw [← hmod1, hEq, hmod2]
    have hMulEq : D * kroneckerWeight D (Finsupp.tail α) =
        D * kroneckerWeight D (Finsupp.tail β) := by omega
    have hTailEq : kroneckerWeight D (Finsupp.tail α) =
        kroneckerWeight D (Finsupp.tail β) := Nat.eq_of_mul_eq_mul_left hDpos hMulEq
    have hTail := kroneckerWeight_injective_on_bounded D
      (fun j => hα j.succ) (fun j => hβ j.succ) hTailEq
    rw [hαc, hβc, h0eq, hTail]

open scoped Classical in
/-- Kronecker-leading exponent `α* ∈ P.support` maximizing `kroneckerWeight D α`
(or `0` when `P = 0`). -/
noncomputable def kroneckerMaxExp (D : ℕ) {R : Type*} [CommSemiring R] {r : ℕ}
    (P : MvPolynomial (Fin r) R) : Fin r →₀ ℕ :=
  if h : P.support.Nonempty then
    Classical.choose (Finset.exists_max_image P.support (kroneckerWeight D) h)
  else 0

/-- Specification and uniqueness of `kroneckerMaxExp D P` when `P ≠ 0` and `P.totalDegree < D`. -/
theorem kroneckerMaxExp_spec {R : Type*} [CommSemiring R] {r D : ℕ}
    {P : MvPolynomial (Fin r) R} (hP : P ≠ 0) (hDeg : P.totalDegree < D) :
    let α_max := kroneckerMaxExp D P
    α_max ∈ P.support ∧
    (∀ α ∈ P.support, kroneckerWeight D α ≤ kroneckerWeight D α_max) ∧
    (∀ α ∈ P.support, α ≠ α_max → kroneckerWeight D α < kroneckerWeight D α_max) := by
  classical
  have hSupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he; apply hP; ext α
    by_contra hc
    have := MvPolynomial.mem_support_iff.mpr hc
    rw [he] at this
    exact Finset.notMem_empty _ this
  have hDef : kroneckerMaxExp D P =
      Classical.choose (Finset.exists_max_image P.support (kroneckerWeight D) hSupp) := by
    unfold kroneckerMaxExp
    exact dite_eq_left hSupp
  rcases Classical.choose_spec (Finset.exists_max_image P.support (kroneckerWeight D) hSupp) with
    ⟨hMem, hMax⟩
  rw [← hDef] at hMem hMax
  have hBnd : ∀ α ∈ P.support, ∀ i : Fin r, α i < D := by
    intro α hα i
    have hi_le : α i ≤ exponentWeight α := by
      unfold exponentWeight
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (le_trans hi_le (exponentWeight_le_totalDegree hα)) hDeg
  refine ⟨hMem, hMax, fun α hα hne => ?_⟩
  have hle := hMax α hα
  have hne_w : kroneckerWeight D α ≠ kroneckerWeight D (kroneckerMaxExp D P) := fun hw =>
    hne (kroneckerWeight_injective_on_bounded D (hBnd α hα) (hBnd _ hMem) hw)
  omega

/-- Multiplicativity of Kronecker-leading exponents over an integral domain: when `P ≠ 0`,
`Q ≠ 0`, and `P.totalDegree + Q.totalDegree < D`, we have `P * Q ≠ 0` and
`kroneckerMaxExp D (P * Q) = kroneckerMaxExp D P + kroneckerMaxExp D Q`. -/
theorem kroneckerMaxExp_mul {R : Type*} [CommRing R] [IsDomain R] {r D : ℕ}
    {P Q : MvPolynomial (Fin r) R} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hDeg : P.totalDegree + Q.totalDegree < D) :
    P * Q ≠ 0 ∧ kroneckerMaxExp D (P * Q) = kroneckerMaxExp D P + kroneckerMaxExp D Q := by
  classical
  have hPD : P.totalDegree < D := by omega
  have hQD : Q.totalDegree < D := by omega
  rcases kroneckerMaxExp_spec hP hPD with ⟨hMemP, hLeP, hLtP⟩
  rcases kroneckerMaxExp_spec hQ hQD with ⟨hMemQ, hLeQ, hLtQ⟩
  let α_P := kroneckerMaxExp D P
  let α_Q := kroneckerMaxExp D Q
  have hCoeffSum : (P * Q).coeff (α_P + α_Q) =
      P.coeff α_P * Q.coeff α_Q := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (α_P, α_Q)]
    · intro ⟨p₁, p₂⟩ hp hne
      by_contra hnz
      have hp_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hm1 := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
      have hm2 := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
      have hw : kroneckerWeight D p₁ + kroneckerWeight D p₂ =
          kroneckerWeight D α_P + kroneckerWeight D α_Q := by
        rw [← kroneckerWeight_add, ← kroneckerWeight_add, hp_eq]
      by_cases h1 : p₁ = α_P
      · subst h1
        have h2ne : p₂ ≠ α_Q := fun h2 => hne (Prod.ext rfl h2)
        have := hLtQ p₂ hm2 h2ne
        dsimp only [α_Q] at *
        omega
      · have := hLtP p₁ hm1 h1
        have := hLeQ p₂ hm2
        dsimp only [α_P, α_Q] at *
        omega
    · intro hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
      exact False.elim (hnot rfl)
  have hNzSum : (P * Q).coeff (α_P + α_Q) ≠ 0 := by
    rw [hCoeffSum]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hMemP)
      (MvPolynomial.mem_support_iff.mp hMemQ)
  have hPQ_ne : P * Q ≠ 0 := by
    intro h0; rw [h0] at hNzSum; exact hNzSum (by simp)
  have hPQ_deg : (P * Q).totalDegree < D :=
    lt_of_le_of_lt (MvPolynomial.totalDegree_mul P Q) hDeg
  rcases kroneckerMaxExp_spec hPQ_ne hPQ_deg with ⟨hMemPQ, hLePQ, _⟩
  refine ⟨hPQ_ne, ?_⟩
  have hSumMem : α_P + α_Q ∈ (P * Q).support := MvPolynomial.mem_support_iff.mpr hNzSum
  have hGe : kroneckerWeight D (α_P + α_Q) ≤ kroneckerWeight D (kroneckerMaxExp D (P * Q)) :=
    hLePQ _ hSumMem
  have hNzMax := MvPolynomial.mem_support_iff.mp hMemPQ
  rw [MvPolynomial.coeff_mul] at hNzMax
  obtain ⟨⟨p₁, p₂⟩, hp_mem, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNzMax
  have hp_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem
  have hm1 := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hp_nz)
  have hm2 := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_nz)
  have hLe : kroneckerWeight D (kroneckerMaxExp D (P * Q)) ≤ kroneckerWeight D (α_P + α_Q) := by
    rw [← hp_eq, kroneckerWeight_add, kroneckerWeight_add]
    exact Nat.add_le_add (hLeP p₁ hm1) (hLeQ p₂ hm2)
  have hEqW : kroneckerWeight D (kroneckerMaxExp D (P * Q)) = kroneckerWeight D (α_P + α_Q) :=
    le_antisymm hLe hGe
  have hBndPQ : ∀ γ ∈ (P * Q).support, ∀ i : Fin r, γ i < D := by
    intro γ hγ i
    have hi_le : γ i ≤ exponentWeight γ := by
      unfold exponentWeight
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (le_trans hi_le (exponentWeight_le_totalDegree hγ)) hPQ_deg
  exact kroneckerWeight_injective_on_bounded D (hBndPQ _ hMemPQ) (hBndPQ _ hSumMem) hEqW

/-! ## 8. Non-Vacuity Separation: Border vs. Exact Waring Rank of `X₀ X₁²` -/

/-- The bivariate cubic `X₀ · X₁²`, witnessing strict separation between border Waring rank `2`
and exact Waring rank `3`. -/
noncomputable def biniCubic (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2

/-- Over any characteristic-zero field, `(1/3)(X₁ + ε X₀)^3 - (1/3) X₁^3` approximates `X₀ X₁²`
at order `1` (border Waring rank `2`), witnessing `HasBorderDiag F 2 2 3 (biniCubic F)`. -/
theorem biniCubic_border_waring_rank_two (F : Type*) [Field F] [CharZero F] :
    let X₀ : MvPolynomial (Fin 2) (Polynomial F) := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) (Polynomial F) := MvPolynomial.X 1
    let ε : Polynomial F := Polynomial.X
    let P_eps : MvPolynomial (Fin 2) (Polynomial F) :=
      Polynomial.C (3⁻¹ : F) • (X₁ + ε • X₀) ^ 3 - Polynomial.C (3⁻¹ : F) • X₁ ^ 3
    BorderApproximatesAt P_eps (biniCubic F) 1 := by
  intro X₀ X₁ ε P_eps
  have h3 : (3 : F) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  refine ⟨X₀ ^ 2 * X₁ + (ε * Polynomial.C (3⁻¹ : F)) • X₀ ^ 3, ?_⟩
  have hC3 : (Polynomial.C (3 : F) : Polynomial F) * Polynomial.C (3⁻¹ : F) = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ h3, Polynomial.C_1]
  have hInj : ∀ p q : MvPolynomial (Fin 2) (Polynomial F),
      MvPolynomial.C (Polynomial.C (3 : F)) * p =
        MvPolynomial.C (Polynomial.C (3 : F)) * q → p = q := by
    intro p q hpq
    have hInv : MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * MvPolynomial.C (Polynomial.C (3 : F)) =
        (1 : MvPolynomial (Fin 2) (Polynomial F)) := by
      rw [← MvPolynomial.C_mul, mul_comm, hC3, map_one]
    calc
      p = 1 * p := (one_mul p).symm
      _ = MvPolynomial.C (Polynomial.C (3⁻¹ : F)) *
            (MvPolynomial.C (Polynomial.C (3 : F)) * p) := by
        rw [← mul_assoc, hInv]
      _ = MvPolynomial.C (Polynomial.C (3⁻¹ : F)) *
            (MvPolynomial.C (Polynomial.C (3 : F)) * q) := by
        rw [hpq]
      _ = q := by rw [← mul_assoc, hInv, one_mul]
  apply hInj
  dsimp only [P_eps, biniCubic, liftEps]
  simp only [pow_one, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.smul_eq_C_mul]
  change MvPolynomial.C (Polynomial.C (3 : F)) *
      (MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * (X₁ + MvPolynomial.C ε * X₀) ^ 3 -
       MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * X₁ ^ 3) =
    MvPolynomial.C (Polynomial.C (3 : F)) *
      (MvPolynomial.C ε * (X₀ * X₁ ^ 2) +
       MvPolynomial.C ε ^ (1 + 1) *
         (X₀ ^ 2 * X₁ + MvPolynomial.C ε * MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * X₀ ^ 3))
  have hC3_inv : MvPolynomial.C (Polynomial.C (3 : F)) * MvPolynomial.C (Polynomial.C (3⁻¹ : F)) =
      (1 : MvPolynomial (Fin 2) (Polynomial F)) := by
    rw [← MvPolynomial.C_mul, hC3, map_one]
  have hC3_nat : MvPolynomial.C (Polynomial.C (3 : F)) =
      (3 : MvPolynomial (Fin 2) (Polynomial F)) := by
    rw [Polynomial.C_ofNat, map_ofNat]
  calc
    MvPolynomial.C (Polynomial.C (3 : F)) *
        (MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * (X₁ + MvPolynomial.C ε * X₀) ^ 3 -
         MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * X₁ ^ 3)
      = (MvPolynomial.C (Polynomial.C (3 : F)) * MvPolynomial.C (Polynomial.C (3⁻¹ : F))) *
          ((X₁ + MvPolynomial.C ε * X₀) ^ 3 - X₁ ^ 3) := by ring
    _ = (X₁ + MvPolynomial.C ε * X₀) ^ 3 - X₁ ^ 3 := by rw [hC3_inv, one_mul]
    _ = 3 * MvPolynomial.C ε * (X₀ * X₁ ^ 2) +
          3 * MvPolynomial.C ε ^ (1 + 1) * (X₀ ^ 2 * X₁) +
          MvPolynomial.C ε ^ (1 + 1) * MvPolynomial.C ε * X₀ ^ 3 := by ring
    _ = MvPolynomial.C (Polynomial.C (3 : F)) * MvPolynomial.C ε * (X₀ * X₁ ^ 2) +
        MvPolynomial.C (Polynomial.C (3 : F)) * MvPolynomial.C ε ^ (1 + 1) * (X₀ ^ 2 * X₁) +
        MvPolynomial.C ε ^ (1 + 1) * MvPolynomial.C ε *
          (MvPolynomial.C (Polynomial.C (3 : F)) * MvPolynomial.C (Polynomial.C (3⁻¹ : F))) *
          X₀ ^ 3 := by
        rw [hC3_inv, mul_one, hC3_nat]
    _ = MvPolynomial.C (Polynomial.C (3 : F)) *
          (MvPolynomial.C ε * (X₀ * X₁ ^ 2) +
           MvPolynomial.C ε ^ (1 + 1) *
             (X₀ ^ 2 * X₁ +
               MvPolynomial.C ε * MvPolynomial.C (Polynomial.C (3⁻¹ : F)) * X₀ ^ 3)) := by
        ring

/-- `biniCubic F` lies in `HasBorderDiag F 2 2 3` (border diagonal size `2`, max exponent `3`). -/
theorem biniCubic_hasBorderDiag_two (F : Type*) [Field F] [CharZero F] :
    HasBorderDiag F 2 2 3 (biniCubic F) := by
  let D : DiagCircuit (Polynomial F) 2 2 :=
    { terms := fun i =>
        if i = 0 then
          { coeff := Polynomial.C (3⁻¹ : F)
            exp := 3
            base := { constCoeff := 0, linCoeff := ![Polynomial.X, 1] } }
        else
          { coeff := -Polynomial.C (3⁻¹ : F)
            exp := 3
            base := { constCoeff := 0, linCoeff := ![0, 1] } } }
  refine ⟨1, D, ?_, ?_⟩
  · unfold DiagCircuit.maxExp D
    rw [Finset.sup_le_iff]
    intro i _
    fin_cases i <;> simp
  · have hEval : D.evalPoly =
        Polynomial.C (3⁻¹ : F) •
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) (Polynomial F)) +
            (Polynomial.X : Polynomial F) • MvPolynomial.X 0) ^ 3 -
        Polynomial.C (3⁻¹ : F) • (MvPolynomial.X 1) ^ 3 := by
      unfold DiagCircuit.evalPoly D DiagTerm.evalPoly AffineForm.evalPoly
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, map_zero, zero_add,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul,
        zero_mul, map_neg, MvPolynomial.smul_eq_C_mul]
      ring
    rw [hEval]
    exact biniCubic_border_waring_rank_two F

/-- Over any characteristic-zero field, `X₀ X₁²` cannot be written as a sum of `2` cubes of
linear forms (exact Waring rank `> 2`). -/
theorem biniCubic_not_waring_rank_two {F : Type*} [Field F] [CharZero F] :
    ¬∃ (c₁ α₁ β₁ c₂ α₂ β₂ : F),
      c₁ • (α₁ • (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) + β₁ • MvPolynomial.X 1) ^ 3 +
      c₂ • (α₂ • MvPolynomial.X 0 + β₂ • MvPolynomial.X 1) ^ 3 = biniCubic F := by
  rintro ⟨c₁, α₁, β₁, c₂, α₂, β₂, hEq⟩
  have h2 : (2 : F) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have h6 : (6 : F) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have ev10 := congrArg (MvPolynomial.eval ![1, 0]) hEq
  have ev01 := congrArg (MvPolynomial.eval ![0, 1]) hEq
  have ev11 := congrArg (MvPolynomial.eval ![1, 1]) hEq
  have ev1m := congrArg (MvPolynomial.eval ![1, -1]) hEq
  simp only [biniCubic, MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ev10 ev01 ev11 ev1m
  have e30 : c₁ * α₁ ^ 3 + c₂ * α₂ ^ 3 = 0 := by
    calc
      c₁ * α₁ ^ 3 + c₂ * α₂ ^ 3
        = c₁ * (α₁ * 1 + β₁ * 0) ^ 3 + c₂ * (α₂ * 1 + β₂ * 0) ^ 3 := by ring
      _ = 1 * 0 ^ 2 := ev10
      _ = 0 := by ring
  have e03 : c₁ * β₁ ^ 3 + c₂ * β₂ ^ 3 = 0 := by
    calc
      c₁ * β₁ ^ 3 + c₂ * β₂ ^ 3
        = c₁ * (α₁ * 0 + β₁ * 1) ^ 3 + c₂ * (α₂ * 0 + β₂ * 1) ^ 3 := by ring
      _ = 0 * 1 ^ 2 := ev01
      _ = 0 := by ring
  have e12 : 3 * (c₁ * α₁ * β₁ ^ 2 + c₂ * α₂ * β₂ ^ 2) = 1 := by
    apply mul_left_cancel₀ h2
    calc
      2 * (3 * (c₁ * α₁ * β₁ ^ 2 + c₂ * α₂ * β₂ ^ 2))
        = (c₁ * (α₁ * 1 + β₁ * 1) ^ 3 + c₂ * (α₂ * 1 + β₂ * 1) ^ 3) +
          (c₁ * (α₁ * 1 + β₁ * (-1)) ^ 3 + c₂ * (α₂ * 1 + β₂ * (-1)) ^ 3) -
          2 * (c₁ * α₁ ^ 3 + c₂ * α₂ ^ 3) := by ring
      _ = 1 * 1 ^ 2 + 1 * (-1) ^ 2 - 2 * 0 := by rw [ev11, ev1m, e30]
      _ = 2 * 1 := by ring
  have e21 : c₁ * α₁ ^ 2 * β₁ + c₂ * α₂ ^ 2 * β₂ = 0 := by
    apply mul_left_cancel₀ h6
    calc
      6 * (c₁ * α₁ ^ 2 * β₁ + c₂ * α₂ ^ 2 * β₂)
        = (c₁ * (α₁ * 1 + β₁ * 1) ^ 3 + c₂ * (α₂ * 1 + β₂ * 1) ^ 3) -
          (c₁ * (α₁ * 1 + β₁ * (-1)) ^ 3 + c₂ * (α₂ * 1 + β₂ * (-1)) ^ 3) -
          2 * (c₁ * β₁ ^ 3 + c₂ * β₂ ^ 3) := by ring
      _ = 1 * 1 ^ 2 - 1 * (-1) ^ 2 - 2 * 0 := by rw [ev11, ev1m, e03]
      _ = 6 * 0 := by ring
  have hElim1 : c₁ * α₁ ^ 2 * (α₁ * β₂ - α₂ * β₁) = 0 := by
    calc
      c₁ * α₁ ^ 2 * (α₁ * β₂ - α₂ * β₁)
        = β₂ * (c₁ * α₁ ^ 3 + c₂ * α₂ ^ 3) -
            α₂ * (c₁ * α₁ ^ 2 * β₁ + c₂ * α₂ ^ 2 * β₂) := by ring
      _ = 0 := by rw [e30, e21]; ring
  have hElim2 : c₂ * α₂ ^ 2 * (α₁ * β₂ - α₂ * β₁) = 0 := by
    calc
      c₂ * α₂ ^ 2 * (α₁ * β₂ - α₂ * β₁)
        = α₁ * (c₁ * α₁ ^ 2 * β₁ + c₂ * α₂ ^ 2 * β₂) -
            β₁ * (c₁ * α₁ ^ 3 + c₂ * α₂ ^ 3) := by ring
      _ = 0 := by rw [e21, e30]; ring
  by_cases hDet : α₁ * β₂ - α₂ * β₁ = 0
  · have hb10 : β₁ = 0 := by
      calc
        β₁ = β₁ * 1 := (mul_one β₁).symm
        _ = β₁ * (3 * (c₁ * α₁ * β₁ ^ 2 + c₂ * α₂ * β₂ ^ 2)) := by rw [e12]
        _ = 3 * α₁ * (c₁ * β₁ ^ 3 + c₂ * β₂ ^ 3) -
              3 * c₂ * β₂ ^ 2 * (α₁ * β₂ - α₂ * β₁) := by ring
        _ = 0 := by rw [e03, hDet]; ring
    have hb20 : β₂ = 0 := by
      calc
        β₂ = β₂ * 1 := (mul_one β₂).symm
        _ = β₂ * (3 * (c₁ * α₁ * β₁ ^ 2 + c₂ * α₂ * β₂ ^ 2)) := by rw [e12]
        _ = 3 * α₂ * (c₁ * β₁ ^ 3 + c₂ * β₂ ^ 3) +
              3 * c₁ * β₁ ^ 2 * (α₁ * β₂ - α₂ * β₁) := by ring
        _ = 0 := by rw [e03, hDet]; ring
    rw [hb10, hb20] at e12
    norm_num at e12
  · have hc1a1 : c₁ * α₁ ^ 2 = 0 := (mul_eq_zero.mp hElim1).resolve_right hDet
    have hc2a2 : c₂ * α₂ ^ 2 = 0 := (mul_eq_zero.mp hElim2).resolve_right hDet
    have hc10 : c₁ * α₁ = 0 := by
      rcases mul_eq_zero.mp hc1a1 with hc1 | ha1
      · simp [hc1]
      · simp [sq_eq_zero_iff.mp ha1]
    have hc20 : c₂ * α₂ = 0 := by
      rcases mul_eq_zero.mp hc2a2 with hc2 | ha2
      · simp [hc2]
      · simp [sq_eq_zero_iff.mp ha2]
    rw [hc10, hc20] at e12
    norm_num at e12

/-- Exact Waring rank `3` witness for `X₀ X₁²`:
`X₀ X₁² = (1/6)(X₀ + X₁)^3 + (1/6)(X₀ - X₁)^3 - (1/3) X₀^3`. -/
theorem biniCubic_exact_waring_rank_three (F : Type*) [Field F] [CharZero F] :
    let X₀ : MvPolynomial (Fin 2) F := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) F := MvPolynomial.X 1
    (6⁻¹ : F) • (X₀ + X₁) ^ 3 + (6⁻¹ : F) • (X₀ - X₁) ^ 3 - (3⁻¹ : F) • X₀ ^ 3 =
      biniCubic F := by
  intro X₀ X₁
  have h6 : (6 : F) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have h3 : (3 : F) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hPoly : (6 : F) • ((6⁻¹ : F) • (X₀ + X₁) ^ 3 +
      (6⁻¹ : F) • (X₀ - X₁) ^ 3 - (3⁻¹ : F) • X₀ ^ 3) =
      (6 : F) • biniCubic F := by
    dsimp only [biniCubic, X₀, X₁]
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
    have h66 : (6 : F) * 6⁻¹ = 1 := mul_inv_cancel₀ h6
    have h63 : (6 : F) * 3⁻¹ = 2 := by field_simp [h3]; ring
    rw [h66, one_smul, one_smul, h63]
    simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  calc
    (6⁻¹ : F) • (X₀ + X₁) ^ 3 + (6⁻¹ : F) • (X₀ - X₁) ^ 3 - (3⁻¹ : F) • X₀ ^ 3
      = (6⁻¹ : F) • ((6 : F) • ((6⁻¹ : F) • (X₀ + X₁) ^ 3 +
          (6⁻¹ : F) • (X₀ - X₁) ^ 3 - (3⁻¹ : F) • X₀ ^ 3)) := by
        rw [smul_smul, inv_mul_cancel₀ h6, one_smul]
    _ = (6⁻¹ : F) • ((6 : F) • biniCubic F) := by rw [hPoly]
    _ = biniCubic F := by rw [smul_smul, inv_mul_cancel₀ h6, one_smul]

end Cslib.Circuits.Arithmetic.BorderDepthThree
