module

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-r-ic Depth-Three Arithmetic Circuits and Skewed Partial Derivatives

This module formalizes multi-`r`-ic depth-three (`ΣΠΣ`) arithmetic circuits and the skewed partial
derivative complexity measure over an arbitrary field `K`.

Given a partition of the variable set `σ` into `Y` and `Z`, the `k`-th order skewed partial
derivative space `skpSpace K Y k f` is the `K`-linear span of all `k`-th order partial derivatives
of `f` with respect to variables in `Y`, after setting all variables in `Y` to `0` (`zeroOut K Y`).
Its dimension `skpComplexity K Y k f` is sub-additive and satisfies an upper bound
`C.topFanIn * ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i` for every multi-`r`-ic depth-three
circuit `C`.

As an application, for every `n, k, r ≥ 1` and every field `K`, the explicit homogeneous
multilinear polynomial `skewedHardPoly K n k = ∏ i : Fin k, ∑ a, ∑ b, y_{i,a,b} z_{i,a,0} z_{i,b,1}`
has skewed partial derivative complexity exactly `n ^ (2 * k)`, yielding the lower bound
`(n / (2 * Real.exp 1 * r)) ^ k ≤ C.topFanIn` on every multi-`r`-ic depth-three circuit computing
it.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.zeroOut`: the `K`-algebra endomorphism
  setting all variables in a set `Y` to `0` and fixing all other variables.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.AffineForm`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.DepthThreeTerm`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.DepthThreeCircuit`: depth-three (`ΣΠΣ`)
  arithmetic circuits, their formal individual degrees, multi-`r`-icity (`IsMultiR`), and variable
  restrictions.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.skpSpace`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.skpComplexity`: the skewed partial
  derivative subspace and its dimension.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.skewedHardPoly`: explicit homogeneous
  multilinear polynomial family with maximal skewed partial derivative complexity.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.DepthThreeCircuit.polynomial_restrict`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.DepthThreeCircuit.IsMultiR.restrict`:
  variable-injective restrictions preserve multi-`r`-icity and compute projected polynomials.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.skpComplexity_add_le`: sub-additivity of
  skewed partial derivative complexity.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.skpComplexity_depthThree_le`: upper bound
  on skewed partial derivative complexity for multi-`r`-ic depth-three circuits.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.skpComplexity_skewedHardPoly`: exact
  evaluation `skpComplexity = n ^ (2 * k)` for `skewedHardPoly`.
* `CslibFrontier.Computability.Circuit.Arithmetic.MultiRic.depthThree_topFanIn_lower_bound`:
  `(n / (2 * e * r)) ^ k` lower bound on the top fan-in of multi-`r`-ic depth-three circuits
  computing `skewedHardPoly`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.MultiRic

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

variable {K σ τ : Type*}

/-! ### Variable Zero-Out Homomorphism -/

/-- The `K`-algebra endomorphism of `MvPolynomial σ K` setting all variables in `Y` to `0` and
fixing all variables outside `Y`. -/
noncomputable def zeroOut (K : Type*) [CommSemiring K] (Y : Set σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K := by
  classical
  exact MvPolynomial.aeval fun i ↦ if i ∈ Y then 0 else MvPolynomial.X i

/-- `zeroOut` sends variables in `Y` to `0`. -/
@[simp] theorem zeroOut_X_of_mem [CommSemiring K] {Y : Set σ} {i : σ} (hi : i ∈ Y) :
    zeroOut K Y (X i) = 0 := by
  classical simp [zeroOut, hi]

/-- `zeroOut` fixes variables outside `Y`. -/
@[simp] theorem zeroOut_X_of_notMem [CommSemiring K] {Y : Set σ} {i : σ} (hi : i ∉ Y) :
    zeroOut K Y (X i) = X i := by
  classical simp [zeroOut, hi]

/-- `zeroOut` fixes monomials whose support is disjoint from `Y`. -/
theorem zeroOut_monomial_of_disjoint [CommSemiring K] {Y : Set σ} {e : σ →₀ ℕ} (a : K)
    (h : ∀ i ∈ e.support, i ∉ Y) :
    zeroOut K Y (monomial e a) = monomial e a := by
  classical
  rw [zeroOut, aeval_monomial]
  have hprod : e.prod (fun i k ↦ (if i ∈ Y then (0 : MvPolynomial σ K) else X i) ^ k) =
      e.prod (fun i k ↦ (X i : MvPolynomial σ K) ^ k) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [h i hi]
  rw [hprod, algebraMap_eq, ← MvPolynomial.monomial_eq]

/-- `zeroOut` annihilates monomials whose support intersects `Y`. -/
theorem zeroOut_monomial_of_mem [CommSemiring K] {Y : Set σ} {e : σ →₀ ℕ} (a : K)
    {i : σ} (hi : i ∈ e.support) (hiY : i ∈ Y) :
    zeroOut K Y (monomial e a) = 0 := by
  classical
  rw [zeroOut, aeval_monomial]
  have hzero : e.prod (fun j k ↦ (if j ∈ Y then (0 : MvPolynomial σ K) else X j) ^ k) = 0 := by
    refine Finset.prod_eq_zero hi ?_
    simp [hiY, Finsupp.mem_support_iff.mp hi]
  rw [hzero, mul_zero]

/-- If `f` is supported entirely on `Y`, then `zeroOut K Y f` is a constant polynomial. -/
theorem exists_C_zeroOut_of_supported [CommSemiring K] {Y : Set σ} {f : MvPolynomial σ K}
    (hf : f ∈ MvPolynomial.supported K Y) :
    ∃ c : K, zeroOut K Y f = C c := by
  classical
  refine ⟨f.coeff 0, ?_⟩
  rw [MvPolynomial.as_sum f, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [zeroOut_monomial_of_disjoint _ (by simp)]
    simp [MvPolynomial.monomial_zero']
  · intro e he hne
    obtain ⟨i, hi⟩ : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    have hiY : i ∈ Y := MvPolynomial.mem_supported.mp hf
      (Finset.mem_coe.mpr ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨e, he, hi⟩))
    exact zeroOut_monomial_of_mem _ hi hiY
  · intro h0
    rw [MvPolynomial.notMem_support_iff.mp h0, map_zero, map_zero]

/-! ### Multi-r-ic Depth-Three (`ΣΠΣ`) Arithmetic Circuits -/

/-- An affine linear form `∑ v, coeffs v * X v + constTerm` over `K`. -/
@[ext] structure AffineForm (K σ : Type*) where
  /-- Linear coefficients of the variables. -/
  coeffs : σ → K
  /-- Constant term. -/
  constTerm : K

namespace AffineForm

/-- The polynomial represented by an affine form. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (ℓ : AffineForm K σ) :
    MvPolynomial σ K :=
  ∑ v, C (ℓ.coeffs v) * X v + C ℓ.constTerm

/-- Formal individual degree of an affine form with respect to `v`: `1` if `coeffs v ≠ 0`,
otherwise `0`. -/
@[expose] noncomputable def formalDeg [Zero K] (ℓ : AffineForm K σ) (v : σ) : ℕ :=
  by classical exact if ℓ.coeffs v = 0 then 0 else 1

/-- Partial derivative of an affine form with respect to `v` is the constant `C (coeffs v)`. -/
theorem pderiv_polynomial [CommSemiring K] [Fintype σ] (ℓ : AffineForm K σ) (v : σ) :
    pderiv v ℓ.polynomial = C (ℓ.coeffs v) := by
  classical
  rw [polynomial, map_add, map_sum, pderiv_C, add_zero]
  rw [Finset.sum_eq_single v]
  · simp [pderiv_X, smul_eq_mul]
  · intro b _ hb
    simp [pderiv_X, Pi.single_eq_of_ne hb, smul_eq_mul]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- An affine form whose coefficients on `Z` all vanish lies in `supported K Zᶜ`. -/
theorem polynomial_mem_supported_compl [CommSemiring K] [Fintype σ] {Z : Set σ}
    {ℓ : AffineForm K σ} (h : ∀ z ∈ Z, ℓ.coeffs z = 0) :
    ℓ.polynomial ∈ MvPolynomial.supported K Zᶜ := by
  rw [polynomial]
  refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun v _ ↦ ?_)
    (Subalgebra.algebraMap_mem _ _)
  by_cases hv : v ∈ Z
  · simp [h v hv]
  · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨v, hv, rfl⟩)

end AffineForm

/-- A single product term in a depth-three (`ΣΠΣ`) arithmetic circuit. -/
structure DepthThreeTerm (K σ : Type*) where
  /-- Number of affine-form factors in the product. -/
  fanIn : ℕ
  /-- The affine-form factors. -/
  factors : Fin fanIn → AffineForm K σ

namespace DepthThreeTerm

/-- The polynomial computed by a depth-three product term. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (T : DepthThreeTerm K σ) :
    MvPolynomial σ K :=
  ∏ j, (T.factors j).polynomial

/-- Formal individual degree of a depth-three product term with respect to variable `v`. -/
@[expose] noncomputable def formalDeg [Zero K] (T : DepthThreeTerm K σ) (v : σ) : ℕ :=
  ∑ j, (T.factors j).formalDeg v

end DepthThreeTerm

/-- A depth-three (`ΣΠΣ`) arithmetic circuit over `K` in variables `σ`. -/
structure DepthThreeCircuit (K σ : Type*) where
  /-- Top addition gate fan-in (number of product terms). -/
  topFanIn : ℕ
  /-- Edge scalars on the top addition gate. -/
  outCoeff : Fin topFanIn → K
  /-- The product terms. -/
  terms : Fin topFanIn → DepthThreeTerm K σ

namespace DepthThreeCircuit

/-- The polynomial computed by a depth-three circuit. -/
@[expose] noncomputable def polynomial [CommSemiring K] [Fintype σ] (C : DepthThreeCircuit K σ) :
    MvPolynomial σ K :=
  ∑ i, MvPolynomial.C (C.outCoeff i) * (C.terms i).polynomial

/-- Formal individual degree of a depth-three circuit with respect to variable `v`. -/
@[expose] noncomputable def formalDeg [Zero K] (C : DepthThreeCircuit K σ) (v : σ) : ℕ :=
  Finset.univ.sup fun i ↦ (C.terms i).formalDeg v

/-- A depth-three circuit is multi-`r`-ic if every variable has formal degree at most `r`. -/
@[expose] def IsMultiR [Zero K] (r : ℕ) (C : DepthThreeCircuit K σ) : Prop :=
  ∀ v, C.formalDeg v ≤ r

/-- Edge-count size of a depth-three circuit. -/
@[expose] noncomputable def size [Zero K] [Fintype σ] (C : DepthThreeCircuit K σ) : ℕ :=
  by classical exact C.topFanIn + ∑ i, ((C.terms i).fanIn +
    ∑ j, (Finset.univ.filter fun v ↦ ((C.terms i).factors j).coeffs v ≠ 0).card)

/-- The top fan-in of a depth-three circuit is at most its size. -/
theorem topFanIn_le_size [Zero K] [Fintype σ] (C : DepthThreeCircuit K σ) :
    C.topFanIn ≤ C.size := by
  classical exact Nat.le_add_right _ _

/-- Restrict a depth-three circuit by substituting each variable with either a target variable or
a constant (`ρ : σ → τ ⊕ K`). -/
@[expose] noncomputable def restrict [CommSemiring K] [Fintype σ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (C : DepthThreeCircuit K σ) : DepthThreeCircuit K τ where
  topFanIn := C.topFanIn
  outCoeff := C.outCoeff
  terms i :=
    { fanIn := (C.terms i).fanIn
      factors := fun j ↦
        let ℓ := (C.terms i).factors j
        { coeffs := fun t ↦
            ∑ v, match ρ v with | Sum.inl u => if u = t then ℓ.coeffs v else 0 | Sum.inr _ => 0
          constTerm := ℓ.constTerm +
            ∑ v, match ρ v with | Sum.inr a => ℓ.coeffs v * a | _ => 0 } }

/-- Restricting a depth-three circuit computes the projected polynomial. -/
theorem polynomial_restrict [CommSemiring K] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (ρ : σ → τ ⊕ K) (C : DepthThreeCircuit K σ) :
    (C.restrict ρ).polynomial = projection ρ C.polynomial := by
  simp only [polynomial, restrict, DepthThreeTerm.polynomial, map_sum, map_mul, map_prod,
    projection_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  set ℓ := (C.terms i).factors j
  simp only [AffineForm.polynomial, map_add, map_sum, map_mul, projection_C, projection_X]
  have hsplit :
      ∑ v : σ, MvPolynomial.C (ℓ.coeffs v) * Sum.elim X (fun a ↦ MvPolynomial.C a) (ρ v) =
      (∑ t : τ, (∑ v : σ, MvPolynomial.C (match ρ v with
          | Sum.inl u => if u = t then ℓ.coeffs v else 0 | Sum.inr _ => 0)) * X t) +
      ∑ v : σ, MvPolynomial.C (match ρ v with | Sum.inr a => ℓ.coeffs v * a | _ => 0) := by
    have h1 : ∀ v : σ, MvPolynomial.C (ℓ.coeffs v) *
        Sum.elim X (fun a ↦ MvPolynomial.C a) (ρ v) =
        (match ρ v with | Sum.inl t => MvPolynomial.C (ℓ.coeffs v) * X t | Sum.inr _ => 0) +
        (match ρ v with | Sum.inl _ => 0 | Sum.inr a => MvPolynomial.C (ℓ.coeffs v * a)) := by
      intro v; cases ρ v with | inl t => simp | inr a => simp [map_mul]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases hρ : ρ v with
      | inl t =>
        rw [Finset.sum_eq_single t]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ t) h
      | inr a => simp
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases ρ v <;> simp
  rw [hsplit, add_assoc, add_comm (MvPolynomial.C ℓ.constTerm)]
  congr!

/-- A restriction that is injective on surviving variables preserves multi-`r`-icity of a
depth-three circuit. -/
theorem IsMultiR.restrict [CommSemiring K] [Fintype σ] [DecidableEq τ]
    {ρ : σ → τ ⊕ K} (hinj : ∀ v₁ v₂ t, ρ v₁ = Sum.inl t → ρ v₂ = Sum.inl t → v₁ = v₂)
    {r : ℕ} {C : DepthThreeCircuit K σ} (hC : C.IsMultiR r) :
    (C.restrict ρ).IsMultiR r := by
  classical
  intro t
  change Finset.univ.sup (fun i : Fin C.topFanIn ↦
    ∑ j : Fin (C.terms i).fanIn,
      (if (∑ w : σ, match ρ w with
          | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
          | Sum.inr _ => 0) = 0 then 0 else 1)) ≤ r
  by_cases hex : ∃ v, ρ v = Sum.inl t
  · obtain ⟨v, hv⟩ := hex
    refine (Finset.sup_le fun i _ ↦ ?_).trans (hC v)
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.le_sup (f := fun i ↦ (C.terms i).formalDeg v) (Finset.mem_univ i))
    simp only [AffineForm.formalDeg]
    have hsum : (∑ w : σ, match ρ w with
          | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
          | Sum.inr _ => 0) = ((C.terms i).factors j).coeffs v := by
      rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro w _ hne
        cases hρw : ρ w with
        | inl u =>
          by_cases hut : u = t
          · subst hut; exact absurd (hinj w v u hρw hv) hne
          · simp [hut]
        | inr _ => rfl
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsum]
  · push Not at hex
    refine Finset.sup_le fun i _ ↦ ?_
    have hzero : (∑ j : Fin (C.terms i).fanIn,
        (if (∑ w : σ, match ρ w with
            | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
            | Sum.inr _ => 0) = 0 then 0 else 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hs0 : (∑ w : σ, match ρ w with
          | Sum.inl u => if u = t then ((C.terms i).factors j).coeffs w else 0
          | Sum.inr _ => 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        cases hρw : ρ w with
        | inl u =>
          have hne : u ≠ t := fun h ↦ hex w (h ▸ hρw)
          simp [hne]
        | inr _ => rfl
      rw [hs0, ite_eq_left rfl]
    rw [hzero]
    exact Nat.zero_le r

end DepthThreeCircuit

/-! ### Partial Derivative Helpers -/

private theorem pderiv_comm_apply [CommSemiring K] (a b : σ) (f : MvPolynomial σ K) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
  by_cases hab : a = b
  · subst hab; rfl
  · ext m
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hab,
      Finsupp.single_eq_of_ne (Ne.symm hab), add_zero]
    rw [add_right_comm, mul_right_comm]

private theorem pderiv_iteratedPDeriv_comm [CommSemiring K] {k : ℕ} (a : σ) (α : Fin k → σ)
    (f : MvPolynomial σ K) :
    pderiv a (iteratedPDeriv α f) = iteratedPDeriv α (pderiv a f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply, iteratedPDeriv_succ_apply, pderiv_comm_apply, ih]

private theorem iteratedPDeriv_succAbove [CommSemiring K] {k : ℕ} (j : Fin (k + 1))
    (α : Fin (k + 1) → σ) (f : MvPolynomial σ K) :
    iteratedPDeriv α f = pderiv (α j) (iteratedPDeriv (α ∘ j.succAbove) f) := by
  induction k generalizing f with
  | zero =>
    fin_cases j
    rw [iteratedPDeriv_succ_apply]
    rfl
  | succ k ih =>
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [iteratedPDeriv_succ_apply]; rfl
    · rw [iteratedPDeriv_succ_apply, ih j' (Fin.tail α) f, pderiv_comm_apply]
      congr 1
      rw [iteratedPDeriv_succ_apply]
      have h0 : (α ∘ j'.succ.succAbove) 0 = α 0 := by simp
      have htail : Fin.tail (α ∘ j'.succ.succAbove) = Fin.tail α ∘ j'.succAbove := by
        ext t; simp [Fin.tail, Fin.succ_succAbove_succ]
      rw [h0, htail]

private theorem iteratedPDeriv_comp_equiv [CommSemiring K] {k : ℕ} (e : Equiv.Perm (Fin k))
    (α : Fin k → σ) (f : MvPolynomial σ K) :
    iteratedPDeriv (α ∘ e) f = iteratedPDeriv α f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let i₀ : Fin (k + 1) := e 0
    have hbij : ∀ j : Fin k, e j.succ ≠ i₀ := fun j h ↦ Fin.succ_ne_zero j (e.injective h)
    let fwd : Fin k → Fin k := fun j ↦ (Fin.exists_succAbove_eq (hbij j)).choose
    have hfwd : ∀ j : Fin k, i₀.succAbove (fwd j) = e j.succ := fun j ↦
      (Fin.exists_succAbove_eq (hbij j)).choose_spec
    have hfwd_inj : Function.Injective fwd := fun j₁ j₂ h ↦ by
      have h1 : e j₁.succ = e j₂.succ := by rw [← hfwd j₁, ← hfwd j₂, h]
      exact Fin.succ_injective _ (e.injective h1)
    let e' : Equiv.Perm (Fin k) :=
      Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
    have htail : Fin.tail (α ∘ e) = (α ∘ i₀.succAbove) ∘ e' := by
      ext j
      simp only [Fin.tail, Function.comp_apply, e', Equiv.ofBijective_apply, hfwd j]
    rw [iteratedPDeriv_succ_apply, htail, ih e' (α ∘ i₀.succAbove) f]
    exact (iteratedPDeriv_succAbove i₀ α f).symm

private theorem pderiv_mem_supported [CommSemiring K] {Y : Set σ} {f : MvPolynomial σ K}
    (hf : f ∈ MvPolynomial.supported K Y) (v : σ) :
    pderiv v f ∈ MvPolynomial.supported K Y := by
  classical
  rw [MvPolynomial.mem_supported] at hf ⊢
  intro x hx
  obtain ⟨e, he, hxe⟩ := (MvPolynomial.mem_vars_iff_mem_support x).mp (Finset.mem_coe.mp hx)
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at he
  have hne : f.coeff (e + Finsupp.single v 1) ≠ 0 := by
    intro h0; simp [h0] at he
  have hx' : x ∈ (e + Finsupp.single v 1).support := by
    rw [Finsupp.mem_support_iff] at hxe ⊢
    rw [Finsupp.add_apply]
    omega
  exact hf (Finset.mem_coe.mpr ((MvPolynomial.mem_vars_iff_mem_support x).mpr
    ⟨e + Finsupp.single v 1, MvPolynomial.mem_support_iff.mpr hne, hx'⟩))

private theorem pderiv_finset_prod [CommSemiring K] {ι : Type*} [DecidableEq ι] (v : σ)
    (s : Finset ι) (g : ι → MvPolynomial σ K) :
    pderiv v (∏ i ∈ s, g i) = ∑ i ∈ s, (∏ j ∈ s.erase i, g j) * pderiv v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

private theorem pderiv_pderiv_eq_zero_of_finset_deg_le_one [CommSemiring K] {B : Finset σ}
    {f : MvPolynomial σ K} (hf : ∀ e ∈ f.support, (∑ v ∈ B, e v) ≤ 1)
    {v₁ v₂ : σ} (h1 : v₁ ∈ B) (h2 : v₂ ∈ B) :
    pderiv v₁ (pderiv v₂ f) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_cases hcoeff : f.coeff (m + Finsupp.single v₁ 1 + Finsupp.single v₂ 1) = 0
  · simp [hcoeff]
  · exfalso
    have hmem : m + Finsupp.single v₁ 1 + Finsupp.single v₂ 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr hcoeff
    have hle1 := hf _ hmem
    have hsum : ∑ v ∈ B, (m + Finsupp.single v₁ 1 + Finsupp.single v₂ 1 : σ →₀ ℕ) v =
        (∑ v ∈ B, m v) + 1 + 1 := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, h1, h2, ↓reduceIte]
    omega

private theorem linearIndependent_monomial_one [Field K] {ι : Type*} (e : ι → (σ →₀ ℕ))
    (he : Function.Injective e) :
    LinearIndependent K (fun i ↦ (MvPolynomial.monomial (e i) 1 : MvPolynomial σ K)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (e i)) hsum
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    have hne : e j ≠ e i := fun h ↦ hji (he h)
    simp [hne]
  · intro h; exact absurd hi h

private theorem iteratedPDeriv_prod_disjoint [CommSemiring K] {k : ℕ}
    (α : Fin k → σ) (g : Fin k → MvPolynomial σ K)
    (hzero : ∀ i j : Fin k, j ≠ i → pderiv (α i) (g j) = 0) :
    iteratedPDeriv α (∏ i : Fin k, g i) = ∏ i : Fin k, pderiv (α i) (g i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply, Fin.prod_univ_succ]
    have hinner : iteratedPDeriv (Fin.tail α) (g 0 * ∏ i : Fin k, g i.succ) =
        g 0 * iteratedPDeriv (Fin.tail α) (∏ i : Fin k, g i.succ) := by
      have haux : ∀ (m : ℕ) (β : Fin m → σ) (p q : MvPolynomial σ K),
          (∀ t, pderiv (β t) p = 0) →
          iteratedPDeriv β (p * q) = p * iteratedPDeriv β q := by
        intro m
        induction m with
        | zero => intro _ _ _ _; simp
        | succ m ihm =>
          intro β p q hp
          rw [iteratedPDeriv_succ_apply, ihm (Fin.tail β) p q (fun t ↦ hp t.succ),
            Derivation.leibniz, hp 0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
            iteratedPDeriv_succ_apply]
      exact haux k (Fin.tail α) (g 0) _ (fun t ↦ hzero t.succ 0 (Fin.succ_ne_zero t).symm)
    rw [hinner, ih (Fin.tail α) (fun i ↦ g i.succ)
      (fun i j hij ↦ hzero i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h)))]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hprod_zero :
        pderiv (α 0) (∏ i : Fin k, pderiv (Fin.tail α i) (g i.succ)) = 0 := by
      rw [pderiv_finset_prod]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [pderiv_comm_apply, hzero 0 i.succ (Fin.succ_ne_zero i), map_zero, mul_zero]
    rw [hprod_zero, mul_zero, zero_add, mul_comm]
    exact (Fin.prod_univ_succ fun i ↦ pderiv (α i) (g i)).symm

/-! ### Skewed Partial Derivative Space and Sub-Additivity -/

/-- The `K`-subspace spanned by all `k`-th order partial derivatives of `f` with respect to
variables in `Y`, after zeroing out `Y`. -/
@[expose] noncomputable def skpSpace (K : Type*) [Field K] (Y : Set σ) (k : ℕ)
    (f : MvPolynomial σ K) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K (Set.range fun α : Fin k → Y ↦ zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1) f))

/-- The skewed partial derivative complexity `dim_K(skpSpace K Y k f)`. -/
@[expose] noncomputable def skpComplexity (K : Type*) [Field K] (Y : Set σ) (k : ℕ)
    (f : MvPolynomial σ K) : ℕ :=
  Module.finrank K (skpSpace K Y k f)

/-- `skpSpace` is finite-dimensional whenever the variable type `σ` is finite. -/
theorem skpSpace_finite [Field K] [Finite σ] (Y : Set σ) (k : ℕ) (f : MvPolynomial σ K) :
    Module.Finite K (skpSpace K Y k f) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

/-- The skewed partials space of `0` is `⊥`. -/
@[simp] theorem skpSpace_zero [Field K] (Y : Set σ) (k : ℕ) :
    skpSpace K Y k (0 : MvPolynomial σ K) = ⊥ := by
  rw [skpSpace, Submodule.span_eq_bot]
  rintro _ ⟨α, rfl⟩
  simp

/-- The skewed partials complexity of `0` is `0`. -/
@[simp] theorem skpComplexity_zero [Field K] (Y : Set σ) (k : ℕ) :
    skpComplexity K Y k (0 : MvPolynomial σ K) = 0 := by
  rw [skpComplexity, skpSpace_zero, finrank_bot]

/-- Scalar multiplication does not enlarge `skpSpace`. -/
theorem skpSpace_C_mul_le [Field K] (Y : Set σ) (k : ℕ) (c : K) (f : MvPolynomial σ K) :
    skpSpace K Y k (C c * f) ≤ skpSpace K Y k f := by
  rw [skpSpace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  have hsmul : C c * f = c • f := by rw [smul_eq_C_mul]
  rw [hsmul, map_smul, map_smul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨α, rfl⟩)

/-- Sub-additivity of `skpSpace`. -/
theorem skpSpace_add_le [Field K] (Y : Set σ) (k : ℕ) (g h : MvPolynomial σ K) :
    skpSpace K Y k (g + h) ≤ skpSpace K Y k g ⊔ skpSpace K Y k h := by
  rw [skpSpace, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [map_add, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨α, rfl⟩) (Submodule.subset_span ⟨α, rfl⟩)

/-- Sub-additivity of skewed partial derivative complexity. -/
theorem skpComplexity_add_le [Field K] [Finite σ] (Y : Set σ) (k : ℕ) (g h : MvPolynomial σ K) :
    skpComplexity K Y k (g + h) ≤ skpComplexity K Y k g + skpComplexity K Y k h := by
  have : Module.Finite K (skpSpace K Y k g) := skpSpace_finite Y k g
  have : Module.Finite K (skpSpace K Y k h) := skpSpace_finite Y k h
  have hmono : Module.finrank K (skpSpace K Y k (g + h)) ≤
      Module.finrank K (skpSpace K Y k g ⊔ skpSpace K Y k h : Submodule K _) :=
    Submodule.finrank_mono (skpSpace_add_le Y k g h)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (skpSpace K Y k g) (skpSpace K Y k h)
  rw [skpComplexity, skpComplexity, skpComplexity]
  omega

/-- Sub-additivity of `skpComplexity` over finite sums. -/
theorem skpComplexity_sum_le [Field K] [Finite σ] {ι : Type*} (Y : Set σ) (k : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    skpComplexity K Y k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, skpComplexity K Y k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (skpComplexity_add_le Y k (f a) _).trans (Nat.add_le_add_left ih _)

/-! ### Upper Bound for Multi-r-ic Depth-Three Circuits -/

private theorem iteratedPDeriv_prod_affine_mul_mem_span [Field K] [Fintype σ] {ι : Type*}
    [DecidableEq ι] (Y : Set σ) (I : Finset ι) (ℓ : ι → AffineForm K σ) (k : ℕ)
    (α : Fin k → Y) {Q : MvPolynomial σ K} (hQ : Q ∈ MvPolynomial.supported K Y) :
    iteratedPDeriv (fun t ↦ (α t).1) ((∏ j ∈ I, (ℓ j).polynomial) * Q) ∈
      Submodule.span K { p : MvPolynomial σ K |
        ∃ R ∈ I.powerset, R.card ≤ k ∧ ∃ q ∈ MvPolynomial.supported K Y,
          p = (∏ j ∈ I \ R, (ℓ j).polynomial) * q } := by
  induction k with
  | zero =>
    simp only [iteratedPDeriv_zero, one_apply_eq_self]
    refine Submodule.subset_span ⟨∅, Finset.empty_mem_powerset I, by simp, Q, hQ, ?_⟩
    simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply]
    have hprev := ih (Fin.tail α)
    have hmap : pderiv (α 0).1 (iteratedPDeriv (fun t ↦ (Fin.tail α t).1)
        ((∏ j ∈ I, (ℓ j).polynomial) * Q)) ∈
        Submodule.map (pderiv (α 0).1).toLinearMap
          (Submodule.span K { p : MvPolynomial σ K |
            ∃ R ∈ I.powerset, R.card ≤ k ∧ ∃ q ∈ MvPolynomial.supported K Y,
              p = (∏ j ∈ I \ R, (ℓ j).polynomial) * q }) :=
      Submodule.mem_map_of_mem hprev
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨p, ⟨R, hR, hRcard, q, hq, rfl⟩, rfl⟩
    change pderiv (α 0).1 ((∏ j ∈ I \ R, (ℓ j).polynomial) * q) ∈ _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_finset_prod, Finset.mul_sum]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.subset_span ⟨R, hR, Nat.le_succ_of_le hRcard, pderiv (α 0).1 q,
        pderiv_mem_supported hq (α 0).1, rfl⟩
    · refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
      have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
      rw [AffineForm.pderiv_polynomial]
      refine Submodule.subset_span
        ⟨insert j R, Finset.mem_powerset.mpr (Finset.insert_subset hjI (Finset.mem_powerset.mp hR)),
          by rw [Finset.card_insert_of_notMem hjR]; omega,
          C ((ℓ j).coeffs (α 0).1) * q,
          Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hq, ?_⟩
      rw [Finset.sdiff_insert]
      ring

/-- Upper bound on the skewed partial derivative complexity of a single product term of a
multi-`r`-ic depth-three circuit. -/
theorem skpComplexity_depthThreeTerm_le [Field K] [Fintype σ] {Y : Set σ} {Z : Finset σ}
    (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {r k : ℕ} (T : DepthThreeTerm K σ)
    (hT : ∀ z ∈ Z, T.formalDeg z ≤ r) :
    skpComplexity K Y k T.polynomial ≤ ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by
  classical
  let IZ : Finset (Fin T.fanIn) :=
    Finset.univ.filter fun j ↦ ∃ z ∈ Z, (T.factors j).coeffs z ≠ 0
  let IY : Finset (Fin T.fanIn) :=
    Finset.univ.filter fun j ↦ ¬ ∃ z ∈ Z, (T.factors j).coeffs z ≠ 0
  have hT_split : T.polynomial =
      (∏ j ∈ IZ, (T.factors j).polynomial) * (∏ j ∈ IY, (T.factors j).polynomial) := by
    rw [DepthThreeTerm.polynomial,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin T.fanIn ↦ ∃ z ∈ Z, (T.factors j).coeffs z ≠ 0)]
  have hQ_supp : (∏ j ∈ IY, (T.factors j).polynomial) ∈ MvPolynomial.supported K Y := by
    refine Subalgebra.prod_mem _ fun j hj ↦ ?_
    have hcoeff0 : ∀ z ∈ Z, (T.factors j).coeffs z = 0 := by
      intro z hz
      have hnot := (Finset.mem_filter.mp hj).2
      push Not at hnot
      exact hnot z hz
    have hsupp := AffineForm.polynomial_mem_supported_compl (Z := (Z : Set σ)) hcoeff0
    have hYc : (Z : Set σ)ᶜ = Y := by ext v; simp [hpart v]
    rwa [hYc] at hsupp
  have hIZ_card : IZ.card ≤ Z.card * r := by
    have h1 : IZ.card ≤ ∑ j ∈ IZ, ∑ z ∈ Z, (T.factors j).formalDeg z := by
      calc
        IZ.card = ∑ _j ∈ IZ, 1 := by simp
        _ ≤ ∑ j ∈ IZ, ∑ z ∈ Z, (T.factors j).formalDeg z := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨z, hz, hne⟩ := (Finset.mem_filter.mp hj).2
          have hdeg1 : (T.factors j).formalDeg z = 1 := by simp [AffineForm.formalDeg, hne]
          calc
            1 = (T.factors j).formalDeg z := hdeg1.symm
            _ ≤ ∑ z' ∈ Z, (T.factors j).formalDeg z' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz
    calc
      IZ.card ≤ ∑ j ∈ IZ, ∑ z ∈ Z, (T.factors j).formalDeg z := h1
      _ = ∑ z ∈ Z, ∑ j ∈ IZ, (T.factors j).formalDeg z := Finset.sum_comm
      _ ≤ ∑ z ∈ Z, T.formalDeg z := Finset.sum_le_sum fun z _ ↦
          Finset.sum_le_sum_of_subset (Finset.subset_univ IZ)
      _ ≤ ∑ _z ∈ Z, r := Finset.sum_le_sum fun z hz ↦ hT z hz
      _ = Z.card * r := by simp
  let omitSets : Finset (Finset (Fin T.fanIn)) :=
    (Finset.range (k + 1)).biUnion fun i ↦ IZ.powersetCard i
  have hspan : skpSpace K Y k T.polynomial ≤
      Submodule.span K (Set.image (fun R ↦ ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial)
        (omitSets : Set (Finset (Fin T.fanIn)))) := by
    rw [skpSpace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    rw [hT_split]
    have hstep := iteratedPDeriv_prod_affine_mul_mem_span Y IZ T.factors k α hQ_supp
    have hmap : zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1)
        ((∏ j ∈ IZ, (T.factors j).polynomial) * ∏ j ∈ IY, (T.factors j).polynomial)) ∈
        Submodule.map (zeroOut K Y).toLinearMap
          (Submodule.span K { p : MvPolynomial σ K |
            ∃ R ∈ IZ.powerset, R.card ≤ k ∧ ∃ q ∈ MvPolynomial.supported K Y,
              p = (∏ j ∈ IZ \ R, (T.factors j).polynomial) * q }) :=
      Submodule.mem_map_of_mem hstep
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨p, ⟨R, hR, hRcard, q, hq, rfl⟩, rfl⟩
    change zeroOut K Y ((∏ j ∈ IZ \ R, (T.factors j).polynomial) * q) ∈ _
    obtain ⟨c, hc⟩ := exists_C_zeroOut_of_supported hq
    rw [map_mul, map_prod, hc, mul_comm, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨R, ?_, rfl⟩)
    simp only [omitSets, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨R.card, Nat.lt_succ_of_le hRcard, Finset.mem_powerset.mp hR, rfl⟩
  have hfin : Module.Finite K (Submodule.span K
      (Set.image (fun R ↦ ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial)
        (omitSets : Set (Finset (Fin T.fanIn))))) :=
    Module.Finite.span_of_finite K ((Finset.finite_toSet omitSets).image _)
  have hcard_omit : omitSets.card ≤ ∑ i ∈ Finset.range (k + 1), IZ.card.choose i := by
    calc
      omitSets.card ≤ ∑ i ∈ Finset.range (k + 1), (IZ.powersetCard i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (k + 1), IZ.card.choose i := by
        simp only [Finset.card_powersetCard]
  have hfinrank : skpComplexity K Y k T.polynomial ≤ omitSets.card := by
    rw [skpComplexity]
    calc
      Module.finrank K (skpSpace K Y k T.polynomial)
          ≤ Module.finrank K (Submodule.span K
              ((omitSets.image fun R ↦
                ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial) : Set (MvPolynomial σ K))) := by
            rw [Finset.coe_image]
            exact Submodule.finrank_mono hspan
      _ ≤ (omitSets.image fun R ↦
            ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial).card :=
            (finrank_span_le_card
              ((omitSets.image fun R ↦
                ∏ j ∈ IZ \ R, zeroOut K Y (T.factors j).polynomial) :
                  Set (MvPolynomial σ K))).trans_eq (by simp)
      _ ≤ omitSets.card := Finset.card_image_le
  exact hfinrank.trans (hcard_omit.trans
    (Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hIZ_card))

/-- Upper bound on the skewed partial derivative complexity of any multi-`r`-ic depth-three
circuit. -/
theorem skpComplexity_depthThree_le [Field K] [Fintype σ] {Y : Set σ} {Z : Finset σ}
    (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {r k : ℕ} (C : DepthThreeCircuit K σ) (hC : C.IsMultiR r) :
    skpComplexity K Y k C.polynomial ≤
      C.topFanIn * ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by
  rw [DepthThreeCircuit.polynomial]
  calc
    skpComplexity K Y k
        (∑ j : Fin C.topFanIn, MvPolynomial.C (C.outCoeff j) * (C.terms j).polynomial)
        ≤ ∑ j : Fin C.topFanIn,
            skpComplexity K Y k (MvPolynomial.C (C.outCoeff j) * (C.terms j).polynomial) :=
          skpComplexity_sum_le Y k Finset.univ _
    _ ≤ ∑ j : Fin C.topFanIn, skpComplexity K Y k (C.terms j).polynomial := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have : Module.Finite K (skpSpace K Y k (C.terms j).polynomial) :=
            skpSpace_finite Y k _
          exact Submodule.finrank_mono (skpSpace_C_mul_le Y k _ _)
    _ ≤ ∑ _j : Fin C.topFanIn, ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by
          refine Finset.sum_le_sum fun j _ ↦ skpComplexity_depthThreeTerm_le hpart (C.terms j) ?_
          intro z _
          exact (Finset.le_sup (f := fun i ↦ (C.terms i).formalDeg z) (Finset.mem_univ j)).trans
            (hC z)
    _ = C.topFanIn * ∑ i ∈ Finset.range (k + 1), (Z.card * r).choose i := by simp

/-! ### Explicit Multilinear Hard Polynomial and Depth-Three Lower Bound -/

/-- Variable type for the explicit multilinear polynomial family: `Sum.inl (i, a, b)` indexes the
`n^2 * k` differentiation variables and `Sum.inr (i, a, t)` indexes the `2 * n * k` surviving
variables. -/
abbrev SkewedHardVar (n k : ℕ) : Type :=
  (Fin k × Fin n × Fin n) ⊕ (Fin k × Fin n × Fin 2)

/-- The differentiation variable set `Y` of `SkewedHardVar n k`. -/
@[expose] def skewedHardY (n k : ℕ) : Set (SkewedHardVar n k) :=
  { v | v.isLeft }

/-- The surviving variable finset `Z` of `SkewedHardVar n k`. -/
@[expose] def skewedHardZ (n k : ℕ) : Finset (SkewedHardVar n k) :=
  Finset.univ.filter fun v ↦ v.isRight

/-- `skewedHardY` and `skewedHardZ` partition `SkewedHardVar n k`. -/
theorem skewedHardY_iff_notMem_Z (n k : ℕ) (v : SkewedHardVar n k) :
    v ∈ skewedHardY n k ↔ v ∉ skewedHardZ n k := by
  cases v <;> simp [skewedHardY, skewedHardZ]

/-- Cardinality of the surviving variable finset `skewedHardZ n k` is `2 * n * k`. -/
theorem card_skewedHardZ (n k : ℕ) : (skewedHardZ n k).card = 2 * n * k := by
  have h : skewedHardZ n k =
      Finset.univ.image (Sum.inr : Fin k × Fin n × Fin 2 → SkewedHardVar n k) := by
    ext v
    cases v <;> simp [skewedHardZ]
  rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- The `i`-th cubic factor `∑ a, ∑ b, y_{i, a, b} * z_{i, a, 0} * z_{i, b, 1}`. -/
@[expose] noncomputable def skewedHardFactor (K : Type*) [CommSemiring K] (n k : ℕ)
    (i : Fin k) : MvPolynomial (SkewedHardVar n k) K :=
  ∑ a : Fin n, ∑ b : Fin n,
    X (Sum.inl (i, a, b)) * X (Sum.inr (i, a, 0)) * X (Sum.inr (i, b, 1))

/-- The explicit multilinear polynomial `∏ i : Fin k, skewedHardFactor K n k i`. -/
@[expose] noncomputable def skewedHardPoly (K : Type*) [CommSemiring K] (n k : ℕ) :
    MvPolynomial (SkewedHardVar n k) K :=
  ∏ i : Fin k, skewedHardFactor K n k i

/-- Exact skewed partial derivative complexity of `skewedHardPoly K n k` over any field `K`. -/
theorem skpComplexity_skewedHardPoly [Field K] (n k : ℕ) :
    skpComplexity K (skewedHardY n k) k (skewedHardPoly K n k) = n ^ (2 * k) := by
  classical
  let zExp : (Fin k → Fin n) × (Fin k → Fin n) → (SkewedHardVar n k →₀ ℕ) :=
    fun p ↦ ∑ i : Fin k,
      (Finsupp.single (Sum.inr (i, p.1 i, 0)) 1 + Finsupp.single (Sum.inr (i, p.2 i, 1)) 1)
  have hzExp_apply : ∀ (p : (Fin k → Fin n) × (Fin k → Fin n)) (i : Fin k) (c : Fin n),
      zExp p (Sum.inr (i, c, 0)) = (if c = p.1 i then 1 else 0) ∧
      zExp p (Sum.inr (i, c, 1)) = (if c = p.2 i then 1 else 0) := by
    intro p i c
    constructor <;> {
      change Finsupp.applyAddHom _ (∑ j : Fin k, _) = _
      rw [map_sum, Finset.sum_eq_single i]
      · simp [Finsupp.single_apply, eq_comm]
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    }
  have hzExp_inj : Function.Injective zExp := by
    intro p₁ p₂ h
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hi := congrArg (fun f : SkewedHardVar n k →₀ ℕ ↦ f (Sum.inr (i, p₁.1 i, 0))) h
      rw [(hzExp_apply p₁ i (p₁.1 i)).1, (hzExp_apply p₂ i (p₁.1 i)).1] at hi
      simp only [↓reduceIte] at hi
      split_ifs at hi with heq
      exact heq
    · have hi := congrArg (fun f : SkewedHardVar n k →₀ ℕ ↦ f (Sum.inr (i, p₁.2 i, 1))) h
      rw [(hzExp_apply p₁ i (p₁.2 i)).2, (hzExp_apply p₂ i (p₁.2 i)).2] at hi
      simp only [↓reduceIte] at hi
      split_ifs at hi with heq
      exact heq
  have hprod_eq_mono : ∀ p : (Fin k → Fin n) × (Fin k → Fin n),
      (∏ i : Fin k, (X (Sum.inr (i, p.1 i, 0)) * X (Sum.inr (i, p.2 i, 1)) :
        MvPolynomial (SkewedHardVar n k) K)) = monomial (zExp p) 1 := by
    intro p
    have haux : ∀ s : Finset (Fin k),
        (∏ i ∈ s, (X (Sum.inr (i, p.1 i, 0)) * X (Sum.inr (i, p.2 i, 1)) :
          MvPolynomial (SkewedHardVar n k) K)) =
        monomial (∑ i ∈ s, (Finsupp.single (Sum.inr (i, p.1 i, 0)) 1 +
          Finsupp.single (Sum.inr (i, p.2 i, 1)) 1)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
          one_mul, one_mul]
    exact haux Finset.univ
  have hpderiv_factor : ∀ (i j : Fin k) (a b : Fin n),
      pderiv (Sum.inl (i, a, b) : SkewedHardVar n k) (skewedHardFactor K n k j) =
        if j = i then X (Sum.inr (i, a, 0)) * X (Sum.inr (i, b, 1)) else 0 := by
    intro i j a b
    rw [skewedHardFactor, map_sum]
    simp_rw [map_sum]
    have hterm : ∀ a' b' : Fin n,
        pderiv (Sum.inl (i, a, b) : SkewedHardVar n k)
          (X (Sum.inl (j, a', b')) * X (Sum.inr (j, a', 0)) * X (Sum.inr (j, b', 1)) :
            MvPolynomial (SkewedHardVar n k) K) =
        if j = i ∧ a' = a ∧ b' = b then X (Sum.inr (i, a, 0)) * X (Sum.inr (i, b, 1)) else 0 := by
      intro a' b'
      rw [mul_assoc, Derivation.leibniz, Derivation.leibniz, pderiv_X, pderiv_X, pderiv_X]
      simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero,
        add_zero, Sum.inl.injEq, Prod.mk.injEq]
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp
    simp_rw [hterm]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hji]
      exact Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [hji]
  have hderiv_aligned : ∀ p : (Fin k → Fin n) × (Fin k → Fin n),
      zeroOut K (skewedHardY n k)
        (iteratedPDeriv (fun i : Fin k ↦ (Sum.inl (i, p.1 i, p.2 i) : SkewedHardVar n k))
          (skewedHardPoly K n k)) = monomial (zExp p) 1 := by
    intro p
    rw [skewedHardPoly, iteratedPDeriv_prod_disjoint]
    · have hprod : (∏ i : Fin k, pderiv (Sum.inl (i, p.1 i, p.2 i))
          (skewedHardFactor K n k i)) =
          ∏ i : Fin k, (X (Sum.inr (i, p.1 i, 0)) * X (Sum.inr (i, p.2 i, 1)) :
            MvPolynomial (SkewedHardVar n k) K) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hpderiv_factor, ite_eq_left rfl]
      rw [hprod, hprod_eq_mono, zeroOut_monomial_of_disjoint]
      intro v hv
      have hne0 : zExp p v ≠ 0 := Finsupp.mem_support_iff.mp hv
      cases v with
      | inl q =>
        exfalso
        apply hne0
        change Finsupp.applyAddHom (Sum.inl q) (∑ i : Fin k, _) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp
      | inr q => simp [skewedHardY]
    · intro i j hij
      rw [hpderiv_factor, ite_eq_right hij]
  have hspace_eq : skpSpace K (skewedHardY n k) k (skewedHardPoly K n k) =
      Submodule.span K (Set.range fun p : (Fin k → Fin n) × (Fin k → Fin n) ↦
        (monomial (zExp p) 1 : MvPolynomial (SkewedHardVar n k) K)) := by
    apply le_antisymm
    · rw [skpSpace, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      dsimp only
      have hleft : ∀ t : Fin k, ∃ i a b, (α t).1 = Sum.inl (i, a, b) := fun t ↦ by
        rcases h : (α t).1 with ⟨i, a, b⟩ | q
        · exact ⟨i, a, b, rfl⟩
        · have hm := (α t).2
          simp [skewedHardY, h] at hm
      let blk : Fin k → Fin k := fun t ↦ (hleft t).choose
      let row : Fin k → Fin n := fun t ↦ (hleft t).choose_spec.choose
      let col : Fin k → Fin n := fun t ↦ (hleft t).choose_spec.choose_spec.choose
      have hα_eq : ∀ t : Fin k, (α t).1 = Sum.inl (blk t, row t, col t) := fun t ↦
        (hleft t).choose_spec.choose_spec.choose_spec
      by_cases hinj : Function.Injective blk
      · let e : Equiv.Perm (Fin k) :=
          (Equiv.ofBijective blk (Finite.injective_iff_bijective.mp hinj)).symm
        have hcomp : (fun t ↦ (α t).1) ∘ e =
            fun i : Fin k ↦ Sum.inl (i, row (e i), col (e i)) := by
          ext i
          simp only [Function.comp_apply, hα_eq (e i)]
          have hblk : blk (e i) = i :=
            (Equiv.ofBijective blk (Finite.injective_iff_bijective.mp hinj)).apply_symm_apply i
          rw [hblk]
        rw [← iteratedPDeriv_comp_equiv e (fun t ↦ (α t).1), hcomp,
          hderiv_aligned (fun i ↦ row (e i), fun i ↦ col (e i))]
        exact Submodule.subset_span ⟨(fun i ↦ row (e i), fun i ↦ col (e i)), rfl⟩
      · rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨t₁, t₂, hblk_eq, hne⟩ := hinj
        set i₀ : Fin k := blk t₁
        let Bi : Finset (SkewedHardVar n k) :=
          (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ Sum.inl (i₀, p.1, p.2)
        have hmemBi : ∀ a b, (Sum.inl (i₀, a, b) : SkewedHardVar n k) ∈ Bi := fun a b ↦
          Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
        have hfac_deg : ∀ (j : Fin k) (e : SkewedHardVar n k →₀ ℕ),
            e ∈ (skewedHardFactor K n k j).support →
            (∑ v ∈ Bi, e v) ≤ if j = i₀ then 1 else 0 := by
          intro j e he
          rw [skewedHardFactor] at he
          obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
          obtain ⟨b, _, heb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hea)
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            mul_one, mul_one] at heb
          have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heb)
          subst heq
          simp only [Finsupp.add_apply, Finset.sum_add_distrib]
          have h0_1 :
              ∑ v ∈ Bi, (Finsupp.single (Sum.inr (j, a, 0) : SkewedHardVar n k) 1) v = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
              simp
          have h0_2 :
              ∑ v ∈ Bi, (Finsupp.single (Sum.inr (j, b, 1) : SkewedHardVar n k) 1) v = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
              simp
          rw [h0_1, h0_2, add_zero, add_zero]
          by_cases hji : j = i₀
          · subst hji
            simp only [↓reduceIte, Finsupp.single_apply, Finset.sum_ite_eq, hmemBi a b]
            exact le_rfl
          · simp only [hji, ↓reduceIte]
            have hnot : (Sum.inl (j, a, b) : SkewedHardVar n k) ∉ Bi := by
              intro hmem
              obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
              simp only [Sum.inl.injEq, Prod.mk.injEq] at hp
              exact hji hp.1.symm
            simp [Finsupp.single_apply, Finset.sum_ite_eq, hnot]
        have hzdeg_aux : ∀ (s : Finset (Fin k)) (e : SkewedHardVar n k →₀ ℕ),
            e ∈ (∏ j ∈ s, skewedHardFactor K n k j).support →
            (∑ v ∈ Bi, e v) ≤ if i₀ ∈ s then 1 else 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro e he
            rw [Finset.prod_empty, show (1 : MvPolynomial (SkewedHardVar n k) K) =
              monomial 0 1 from rfl] at he
            have he0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
            subst he0
            simp
          | insert j s hjs ihs =>
            intro e he
            rw [Finset.prod_insert hjs] at he
            obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
            simp only [Finsupp.add_apply, Finset.sum_add_distrib]
            have h1 := hfac_deg j e₁ he₁
            have h2 := ihs e₂ he₂
            by_cases hji : j = i₀
            · subst hji
              simp only [↓reduceIte, Finset.mem_insert_self, hjs] at h1 h2 ⊢
              omega
            · simp only [hji, Ne.symm hji, ↓reduceIte, Finset.mem_insert, false_or] at h1 h2 ⊢
              omega
        have hzdeg : ∀ e ∈ (skewedHardPoly K n k).support, (∑ v ∈ Bi, e v) ≤ 1 := fun e he ↦ by
          simpa using hzdeg_aux Finset.univ e he
        cases k with
        | zero => exact t₁.elim0
        | succ k' =>
          cases k' with
          | zero =>
            fin_cases t₁; fin_cases t₂; exact absurd rfl hne
          | succ k'' =>
            rw [iteratedPDeriv_succAbove t₁]
            obtain ⟨t₂', ht₂'⟩ := Fin.exists_succAbove_eq hne.symm
            rw [iteratedPDeriv_succAbove t₂']
            simp only [Function.comp_apply, ht₂']
            have h1Bi : (α t₁).1 ∈ Bi := by rw [hα_eq t₁]; exact hmemBi (row t₁) (col t₁)
            have h2Bi : (α t₂).1 ∈ Bi := by
              rw [hα_eq t₂, ← hblk_eq]; exact hmemBi (row t₂) (col t₂)
            rw [pderiv_iteratedPDeriv_comm, pderiv_iteratedPDeriv_comm,
              pderiv_pderiv_eq_zero_of_finset_deg_le_one hzdeg h1Bi h2Bi,
              map_zero, map_zero]
            exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [← hderiv_aligned p]
      exact Submodule.subset_span
        ⟨fun i ↦ ⟨Sum.inl (i, p.1 i, p.2 i), by simp [skewedHardY]⟩, rfl⟩
  rw [skpComplexity, hspace_eq,
    finrank_span_eq_card (linearIndependent_monomial_one zExp hzExp_inj)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Binomial tail sum bound: for `1 ≤ k ≤ m`,
`∑ i ∈ Finset.range (k + 1), choose m i ≤ (m * e / k) ^ k`. -/
theorem sum_choose_le_mul_exp_pow {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) ≤
      ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_ge : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (m.choose i : ℝ) ≤ ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (m.choose i : ℝ) * (i.factorial : ℝ) ≤ (m : ℝ) ^ i := by
      have hnat : m.choose i * i.factorial ≤ m ^ i := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m i
      exact_mod_cast hnat
    have hdiv : (m.choose i : ℝ) ≤ (m : ℝ) ^ i / (i.factorial : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr hch
    have hpow : (m : ℝ) ^ i ≤ ((m : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ i := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr hm_ge
      have h2 : ((m : ℝ) / (k : ℝ)) ^ i ≤ ((m : ℝ) / (k : ℝ)) ^ k :=
        pow_le_pow_right₀ h1 hik
      have h3 : (m : ℝ) ^ i = ((m : ℝ) / (k : ℝ)) ^ i * (k : ℝ) ^ i := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero i hk_pos.ne')]
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    calc
      (m.choose i : ℝ) ≤ (m : ℝ) ^ i / (i.factorial : ℝ) := hdiv
      _ ≤ (((m : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ i) / (i.factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) := by ring
  calc
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ))
        ≤ ∑ i ∈ Finset.range (k + 1),
            ((m : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ((m : ℝ) / (k : ℝ)) ^ k * ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ ((m : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
    _ = ((m : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul, mul_one]
    _ = ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring

/-- Exponential lower bound on the top fan-in of any multi-`r`-ic depth-three (`ΣΠΣ`) circuit
computing `skewedHardPoly K n k` over any field `K`. -/
theorem depthThree_topFanIn_lower_bound [Field K] {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (C : DepthThreeCircuit K (SkewedHardVar n k)) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = skewedHardPoly K n k) :
    ((n : ℝ) / (2 * Real.exp 1 * (r : ℝ))) ^ k ≤ (C.topFanIn : ℝ) := by
  have hskp := skpComplexity_depthThree_le (skewedHardY_iff_notMem_Z n k) (r := r) (k := k) C hC
  rw [hpoly, skpComplexity_skewedHardPoly, card_skewedHardZ] at hskp
  have hreal : ((n : ℝ) ^ (2 * k)) ≤
      (C.topFanIn : ℝ) * ∑ i ∈ Finset.range (k + 1), ((2 * n * k * r).choose i : ℝ) := by
    exact_mod_cast hskp
  have hkm : k ≤ 2 * n * k * r := by
    have h1 : 1 ≤ 2 * n * r := by nlinarith
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * (2 * n * r) := Nat.mul_le_mul_left k h1
      _ = 2 * n * k * r := by ring
  have htail := sum_choose_le_mul_exp_pow hk hkm
  have hsimp : ((2 * n * k * r : ℕ) : ℝ) * Real.exp 1 / (k : ℝ) =
      2 * Real.exp 1 * (r : ℝ) * (n : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk0]
  rw [hsimp] at htail
  have hbound : (n : ℝ) ^ (2 * k) ≤
      (C.topFanIn : ℝ) * (2 * Real.exp 1 * (r : ℝ) * (n : ℝ)) ^ k :=
    hreal.trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _))
  have hden_pos : (0 : ℝ) < (2 * Real.exp 1 * (r : ℝ) * (n : ℝ)) ^ k := by positivity
  rw [show (n : ℝ) / (2 * Real.exp 1 * (r : ℝ)) =
      (n : ℝ) ^ 2 / (2 * Real.exp 1 * (r : ℝ) * (n : ℝ)) by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]]
  rw [div_pow, ← pow_mul, div_le_iff₀ hden_pos]
  simpa [mul_comm] using hbound

end CslibFrontier.Computability.Circuit.Arithmetic.MultiRic
