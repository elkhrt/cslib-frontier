module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Syntactic Multi-r-ic Depth-Four Arithmetic Circuits and Projected Shifted Skew Partials

This module defines syntactic depth-four (`ΣΠΣΠ`) arithmetic circuits, bounded bottom support,
syntactically multi-`r`-ic depth-four circuits, zero-restrictions and variable projections on
depth-four circuits, monomial distance, the projected shifted skew partial derivative complexity
measure `Γ_{k, ℓ}`, and random zero-restriction bottom-support reduction.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit`: syntactic `ΣΠΣΠ` arithmetic
  circuit over a commutative semiring `F` and variable type `σ`.
* `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.HasBottomSupport`: bound `μ` on
  the number of distinct variables appearing in each bottom product gate.
* `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.IsMultiRicVec` and
  `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.IsMultiRic`: syntactic
  multi-`r`-ic constraint at bottom and top product gates.
* `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.restrict` and
  `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.project`: syntactic
  zero-restriction and variable-to-(variable-or-zero) projection on depth-four circuits.
* `CslibFrontier.Computability.Circuit.Arithmetic.monomialDist`: distance between monomials as
  variable multisets.
* `CslibFrontier.Computability.Circuit.Arithmetic.projShiftedSkewSpace` and
  `CslibFrontier.Computability.Circuit.Arithmetic.gammaMeasure`: the projected shifted skew partial
  derivative space and its dimension `Γ_{k, ℓ}(f)`.
* `CslibFrontier.Computability.Circuit.Arithmetic.restrictionPMF`: independent Bernoulli random
  zero-restriction distribution.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.gammaMeasure_add_le`: sub-additivity of the
  projected shifted skew partial derivative dimension `Γ_{k, ℓ}`.
* `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.isMultiRic_restrict`,
  `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.isMultiRic_project`,
  `CslibFrontier.Computability.Circuit.Arithmetic.DepthFourCircuit.hasBottomSupport_project`:
  closure of syntactic multi-`r`-ic and low-bottom-support depth-four circuits under restrictions
  and variable-injective projections.
* `CslibFrontier.Computability.Circuit.Arithmetic.random_restriction_bottomSupport`: a random
  zero-restriction with survival probability `N^{-2γ}` reduces any multi-`r`-ic depth-four circuit
  of size `≤ N^{γ μ}` to bottom support at most `μ` with probability at least `1 - N^{-γ μ}`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial

/-! ### Monomial Support, Multilinearity, and Multilinear Projection -/

section MonomialSupport

variable {F σ : Type*} [CommSemiring F]

/-- Number of distinct variables appearing in a monomial `m`. -/
@[expose] def monomialSupportCard (m : σ →₀ ℕ) : ℕ :=
  m.support.card

/-- Maximum monomial support size over all monomials appearing in `f`. -/
@[expose] noncomputable def polyMonomialSupport (f : MvPolynomial σ F) : ℕ :=
  f.support.sup monomialSupportCard

/-- A monomial is multilinear if every variable has exponent at most `1`. -/
@[expose] def isMultilinearMonom (m : σ →₀ ℕ) : Prop :=
  ∀ v, m v ≤ 1

/-- A polynomial is multilinear if every monomial in its support is multilinear. -/
@[expose] def isMultilinearPoly (f : MvPolynomial σ F) : Prop :=
  ∀ m ∈ f.support, isMultilinearMonom m

/-- Total degree of a monomial `m : σ →₀ ℕ`. -/
@[expose] def monomialDegree (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e ↦ e

/-- Monomial distance between `m₁` and `m₂` viewed as variable multisets:
`max(deg m₁, deg m₂) - deg(gcd(m₁, m₂))`. -/
@[expose] noncomputable def monomialDist (m₁ m₂ : σ →₀ ℕ) : ℕ :=
  max (monomialDegree m₁) (monomialDegree m₂) - monomialDegree (m₁ ⊓ m₂)

private lemma coeff_sum_filter_monomial (p : MvPolynomial σ F) (P : (σ →₀ ℕ) → Prop)
    [DecidablePred P] (m : σ →₀ ℕ) :
    (∑ m' ∈ p.support, if P m' then monomial m' (p.coeff m') else 0).coeff m =
      if P m then p.coeff m else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m' ∈ p.support,
      (if P m' then monomial m' (p.coeff m') else 0).coeff m =
        if m' = m then (if P m then p.coeff m else 0) else 0 := by
    intro m' _
    by_cases hEq : m' = m
    · subst hEq
      by_cases hP : P m' <;> simp [hP]
    · by_cases hP : P m'
      · simp [hP, MvPolynomial.coeff_monomial, hEq]
      · simp [hP, hEq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : m ∈ p.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

/-- The `F`-linear multilinear projection removing all non-multilinear monomials. -/
noncomputable def multProj (F : Type*) [CommSemiring F] {σ : Type*} :
    MvPolynomial σ F →ₗ[F] MvPolynomial σ F where
  toFun f :=
    ∑ m ∈ f.support, if ∀ v ∈ m.support, m v ≤ 1 then monomial m (f.coeff m) else 0
  map_add' f g := by
    classical
    ext m
    change (∑ m' ∈ (f + g).support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' ((f + g).coeff m') else 0).coeff m =
      (∑ m' ∈ f.support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (f.coeff m') else 0).coeff m +
      (∑ m' ∈ g.support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (g.coeff m') else 0).coeff m
    rw [coeff_sum_filter_monomial, coeff_sum_filter_monomial, coeff_sum_filter_monomial]
    split_ifs <;> simp
  map_smul' c f := by
    classical
    ext m
    change (∑ m' ∈ (c • f).support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' ((c • f).coeff m') else 0).coeff m =
      c • (∑ m' ∈ f.support,
        if ∀ v ∈ m'.support, m' v ≤ 1 then monomial m' (f.coeff m') else 0).coeff m
    rw [coeff_sum_filter_monomial, coeff_sum_filter_monomial]
    split_ifs <;> simp

end MonomialSupport

/-! ### Projected Shifted Skew Partial Derivatives -/

section ComplexityMeasure

variable (F : Type*) [CommSemiring F] {Y Z : Type*}

/-- Evaluation homomorphism `F[Y ⊔ Z] →ₐ[F] F[Z]` setting all `Y`-variables to `0`. -/
noncomputable def evalYZero : MvPolynomial (Y ⊕ Z) F →ₐ[F] MvPolynomial Z F :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) MvPolynomial.X)

/-- Iterated partial derivative of order `k` with respect to a `k`-tuple of `Y`-variables. -/
@[expose] noncomputable def pderivY {k : ℕ} (α : Fin k → Y) :
    Module.End F (MvPolynomial (Y ⊕ Z) F) :=
  MvPolynomial.iteratedPDeriv (Sum.inl ∘ α)

/-- The `F`-subspace of projected shifted skew partial derivatives
`span_F { mult(z^{≤ ℓ} · σ_Y(∂_Y^{=k} f)) }`. -/
noncomputable def projShiftedSkewSpace (k ℓ : ℕ) (f : MvPolynomial (Y ⊕ Z) F) :
    Submodule F (MvPolynomial Z F) :=
  Submodule.span F
    { g : MvPolynomial Z F |
      ∃ (α : Fin k → Y) (m : Z →₀ ℕ),
        monomialDegree m ≤ ℓ ∧
        g = multProj F (monomial m 1 * evalYZero F (pderivY F α f)) }

/-- Dimension `Γ_{k, ℓ}(f)` of the projected shifted skew partial derivative space. -/
@[expose] noncomputable def gammaMeasure {F : Type*} [Field F] {Y Z : Type*} (k ℓ : ℕ)
    (f : MvPolynomial (Y ⊕ Z) F) : ℕ :=
  Module.finrank F (projShiftedSkewSpace F k ℓ f)

theorem projShiftedSkewSpace_finiteDimensional {F : Type*} [Field F] {Y Z : Type*}
    [Finite Y] [Finite Z] (k ℓ : ℕ) (f : MvPolynomial (Y ⊕ Z) F) :
    Module.Finite F (projShiftedSkewSpace F k ℓ f) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have : Fintype Z := Fintype.ofFinite Z
  let S_mon : Finset (Z →₀ ℕ) :=
    (Fintype.piFinset fun _ : Z ↦ Finset.range (ℓ + 1)).image Finsupp.equivFunOnFinite.symm
  have hsub :
      { g : MvPolynomial Z F |
        ∃ (α : Fin k → Y) (m : Z →₀ ℕ),
          monomialDegree m ≤ ℓ ∧
          g = multProj F (monomial m 1 * evalYZero F (pderivY F α f)) } ⊆
      (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F)) := by
    rintro g ⟨α, m, hm, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(α, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [Finset.mem_image]
    refine ⟨fun z ↦ m z, ?_, by ext z; simp⟩
    rw [Fintype.mem_piFinset]
    intro z
    rw [Finset.mem_range]
    have hz : m z ≤ monomialDegree m := by
      by_cases hmz : z ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmz
      · simp [Finsupp.notMem_support_iff.mp hmz]
    omega
  have hle : projShiftedSkewSpace F k ℓ f ≤
      Submodule.span F (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F)) :=
    Submodule.span_mono hsub
  have hfg : (Submodule.span F (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F))).FG :=
    Submodule.fg_span (Finset.finite_toSet _)
  have : Module.Finite F (Submodule.span F
      (((Finset.univ : Finset (Fin k → Y)) ×ˢ S_mon).image fun p ↦
        multProj F (monomial p.2 1 * evalYZero F (pderivY F p.1 f)) : Set (MvPolynomial Z F))) :=
    Module.Finite.of_fg hfg
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Sub-additivity of the projected shifted skew partial derivative dimension. -/
theorem gammaMeasure_add_le {F : Type*} [Field F] {Y Z : Type*} [Finite Y] [Finite Z]
    (k ℓ : ℕ) (f₁ f₂ : MvPolynomial (Y ⊕ Z) F) :
    gammaMeasure k ℓ (f₁ + f₂) ≤ gammaMeasure k ℓ f₁ + gammaMeasure k ℓ f₂ := by
  have := projShiftedSkewSpace_finiteDimensional (F := F) k ℓ f₁
  have := projShiftedSkewSpace_finiteDimensional (F := F) k ℓ f₂
  have hsub : projShiftedSkewSpace F k ℓ (f₁ + f₂) ≤
      projShiftedSkewSpace F k ℓ f₁ ⊔ projShiftedSkewSpace F k ℓ f₂ := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨α, m, hm, rfl⟩
    rw [map_add, map_add, mul_add, map_add]
    exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨α, m, hm, rfl⟩)
      (Submodule.subset_span ⟨α, m, hm, rfl⟩)
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (projShiftedSkewSpace F k ℓ f₁) (projShiftedSkewSpace F k ℓ f₂)
  simp only [gammaMeasure]
  omega

end ComplexityMeasure

/-! ### Syntactic Multi-r-ic Depth-Four Circuits -/

section DepthFourCircuit

/-- A syntactic depth-four (`ΣΠΣΠ`) arithmetic circuit over `F` and variables `σ`. -/
@[ext] structure DepthFourCircuit (F σ : Type*) [CommSemiring F] where
  /-- Number of bottom `Π` gates. -/
  botCount : ℕ
  /-- Exponent vector computed by each bottom `Π` gate. -/
  botMonom : Fin botCount → (σ →₀ ℕ)
  /-- Number of middle `Σ` gates. -/
  midCount : ℕ
  /-- Coefficient of each bottom `Π` gate in each middle `Σ` gate. -/
  midWeight : Fin midCount → Fin botCount → F
  /-- Number of top `Π` gates feeding into the output `Σ` gate. -/
  topCount : ℕ
  /-- Scalar coefficient of each top `Π` gate. -/
  topCoeff : Fin topCount → F
  /-- Fan-in of each top `Π` gate. -/
  topFanin : Fin topCount → ℕ
  /-- Middle `Σ` gates feeding into each top `Π` gate. -/
  topInputs : (i : Fin topCount) → Fin (topFanin i) → Fin midCount

namespace DepthFourCircuit

variable {F σ τ : Type*} [CommSemiring F]

/-- Total gate count of a depth-four circuit. -/
@[expose] def size (c : DepthFourCircuit F σ) : ℕ :=
  1 + c.topCount + c.midCount + c.botCount

/-- Polynomial computed by the `j`-th middle `Σ` gate. -/
@[expose] noncomputable def midPoly (c : DepthFourCircuit F σ) (j : Fin c.midCount) :
    MvPolynomial σ F :=
  ∑ b : Fin c.botCount, monomial (c.botMonom b) (c.midWeight j b)

/-- Polynomial computed by the `i`-th top `Π` gate. -/
@[expose] noncomputable def topPoly (c : DepthFourCircuit F σ) (i : Fin c.topCount) :
    MvPolynomial σ F :=
  C (c.topCoeff i) * ∏ u : Fin (c.topFanin i), c.midPoly (c.topInputs i u)

/-- Output polynomial computed by the depth-four circuit. -/
@[expose] noncomputable def eval (c : DepthFourCircuit F σ) : MvPolynomial σ F :=
  ∑ i : Fin c.topCount, c.topPoly i

/-- Bottom-support bound: every bottom product gate depends on at most `μ` distinct variables. -/
@[expose] def HasBottomSupport (c : DepthFourCircuit F σ) (μ : ℕ) : Prop :=
  ∀ b : Fin c.botCount, monomialSupportCard (c.botMonom b) ≤ μ

/-- Syntactic multi-`r`-ic constraint (per-variable vector form). -/
@[expose] def IsMultiRicVec (c : DepthFourCircuit F σ) (r : σ → ℕ) : Prop :=
  (∀ (b : Fin c.botCount) (v : σ), c.botMonom b v ≤ r v) ∧
  (∀ (i : Fin c.topCount) (v : σ),
    (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
      0 < (c.midPoly (c.topInputs i u)).degreeOf v).card ≤ r v ∧
    ∑ u : Fin (c.topFanin i), (c.midPoly (c.topInputs i u)).degreeOf v ≤ r v)

/-- Syntactic multi-`r`-ic constraint (uniform degree bound `r`). -/
@[expose] def IsMultiRic (c : DepthFourCircuit F σ) (r : ℕ) : Prop :=
  c.IsMultiRicVec (fun _ ↦ r)

/-- Zero-restriction algebra homomorphism setting `X v ↦ 0` when `ρ v = false`. -/
noncomputable def restrictAlgHom (F : Type*) [CommSemiring F] {σ : Type*} (ρ : σ → Bool) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval fun v ↦ if ρ v then X v else 0

theorem restrictAlgHom_monomial (ρ : σ → Bool) (m : σ →₀ ℕ) (a : F) :
    restrictAlgHom F ρ (monomial m a) =
      if ∀ v ∈ m.support, ρ v = true then monomial m a else 0 := by
  classical
  simp only [restrictAlgHom, MvPolynomial.aeval_monomial]
  split_ifs with h
  · have hprod : (m.prod fun v e ↦ (if ρ v then (X v : MvPolynomial σ F) else 0) ^ e) =
        m.prod fun v e ↦ (X v : MvPolynomial σ F) ^ e := by
      refine Finsupp.prod_congr fun v hv ↦ ?_
      simp [h v hv]
    rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
  · push Not at h
    rcases h with ⟨v, hv, hfv⟩
    have hv' : ρ v = false := Bool.eq_false_iff.mpr hfv
    have hzero : (m.prod fun w e ↦ (if ρ w then (X w : MvPolynomial σ F) else 0) ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hv ?_
      rw [hv']
      simp [zero_pow (Finsupp.mem_support_iff.mp hv)]
    rw [hzero, mul_zero]

/-- Syntactically apply a zero-restriction `ρ : σ → Bool` to a depth-four circuit. -/
@[expose] noncomputable def restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) :
    DepthFourCircuit F σ :=
  { botCount := c.botCount
    botMonom := fun b ↦ if ∀ v ∈ (c.botMonom b).support, ρ v = true then c.botMonom b else 0
    midCount := c.midCount
    midWeight := fun j b ↦ if ∀ v ∈ (c.botMonom b).support, ρ v = true then c.midWeight j b else 0
    topCount := c.topCount
    topCoeff := c.topCoeff
    topFanin := c.topFanin
    topInputs := c.topInputs }

@[simp] theorem size_restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) :
    (c.restrict ρ).size = c.size := rfl

theorem eval_restrict (c : DepthFourCircuit F σ) (ρ : σ → Bool) :
    (c.restrict ρ).eval = restrictAlgHom F ρ c.eval := by
  classical
  have hmid : ∀ j, (c.restrict ρ).midPoly j = restrictAlgHom F ρ (c.midPoly j) := by
    intro j
    simp only [midPoly, restrict, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [restrictAlgHom_monomial]
    split_ifs <;> simp
  simp only [eval, topPoly, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : restrictAlgHom F ρ (C (c.topCoeff i)) = C (c.topCoeff i) := by simp [restrictAlgHom]
  rw [hc]
  congr 1
  exact Finset.prod_congr rfl fun u _ ↦ hmid (c.topInputs i u)

theorem isMultiRic_restrict {c : DepthFourCircuit F σ} {r : ℕ}
    (hc : c.IsMultiRic r) (ρ : σ → Bool) :
    (c.restrict ρ).IsMultiRic r := by
  classical
  have hdeg_le : ∀ (f : MvPolynomial σ F) (v : σ),
      (restrictAlgHom F ρ f).degreeOf v ≤ f.degreeOf v := by
    intro f v
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm
    have hsupp : m ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      have hcoeff : (restrictAlgHom F ρ f).coeff m =
          if ∀ w ∈ m.support, ρ w = true then f.coeff m else 0 := by
        conv_lhs => rw [f.as_sum]
        rw [map_sum]
        have hsum_eq : (∑ x ∈ f.support, restrictAlgHom F ρ (monomial x (f.coeff x))) =
            ∑ x ∈ f.support,
              if ∀ w ∈ x.support, ρ w = true then monomial x (f.coeff x) else 0 :=
          Finset.sum_congr rfl fun x _ ↦ restrictAlgHom_monomial ρ x (f.coeff x)
        rw [hsum_eq]
        exact coeff_sum_filter_monomial f (fun x ↦ ∀ w ∈ x.support, ρ w = true) m
      rw [hcoeff, h0]
      split_ifs <;> rfl
    exact MvPolynomial.le_degreeOf_of_mem_support v hsupp
  have hmid : ∀ j : Fin c.midCount,
      (c.restrict ρ).midPoly j = restrictAlgHom F ρ (c.midPoly j) := by
    intro j
    simp only [midPoly, restrict, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [restrictAlgHom_monomial]
    split_ifs <;> simp
  refine ⟨fun b v ↦ ?_, fun (i : Fin c.topCount) v ↦ ?_⟩
  · simp only [restrict]
    split_ifs
    · exact hc.1 b v
    · simp
  · have hdeg : ∀ u : Fin (c.topFanin i),
        ((c.restrict ρ).midPoly (c.topInputs i u)).degreeOf v ≤
          (c.midPoly (c.topInputs i u)).degreeOf v := fun u ↦ by
      rw [hmid]; exact hdeg_le _ v
    constructor
    · change (Finset.univ.filter fun u : Fin (c.topFanin i) ↦
          0 < ((c.restrict ρ).midPoly (c.topInputs i u)).degreeOf v).card ≤ r
      refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (hc.2 i v).1
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_of_lt_of_le hu.2 (hdeg u)⟩
    · exact le_trans (Finset.sum_le_sum fun u _ ↦ hdeg u) (hc.2 i v).2

/-- Variable-to-(variable-or-zero) projection homomorphism
`MvPolynomial σ F →ₐ[F] MvPolynomial τ F`.
-/
noncomputable def projectAlgHom (F : Type*) [CommSemiring F] {σ τ : Type*} (π : σ → Option τ) :
    MvPolynomial σ F →ₐ[F] MvPolynomial τ F :=
  MvPolynomial.aeval fun v ↦ match π v with
    | some w => X w
    | none => 0

/-- Pushforward of an exponent vector along `π : σ → Option τ`. -/
noncomputable def mapMonomOption (π : σ → Option τ) (m : σ →₀ ℕ) : τ →₀ ℕ :=
  m.sum fun v e ↦ match π v with
    | some w => Finsupp.single w e
    | none => 0

/-- Syntactically apply a variable-to-(variable-or-zero) projection `π` to a depth-four circuit. -/
@[expose] noncomputable def project (c : DepthFourCircuit F σ) (π : σ → Option τ) :
    DepthFourCircuit F τ :=
  { botCount := c.botCount
    botMonom := fun b ↦
      if ∀ v ∈ (c.botMonom b).support, (π v).isSome then mapMonomOption π (c.botMonom b) else 0
    midCount := c.midCount
    midWeight := fun j b ↦
      if ∀ v ∈ (c.botMonom b).support, (π v).isSome then c.midWeight j b else 0
    topCount := c.topCount
    topCoeff := c.topCoeff
    topFanin := c.topFanin
    topInputs := c.topInputs }

@[simp] theorem size_project (c : DepthFourCircuit F σ) (π : σ → Option τ) :
    (c.project π).size = c.size := rfl

theorem hasBottomSupport_project {c : DepthFourCircuit F σ} {μ : ℕ}
    (hμ : c.HasBottomSupport μ) (π : σ → Option τ) :
    (c.project π).HasBottomSupport μ := by
  classical
  intro b
  simp only [project]
  split_ifs
  · have hsub : (mapMonomOption π (c.botMonom b)).support ⊆
        (c.botMonom b).support.biUnion fun v ↦ match π v with | some w => {w} | none => ∅ := by
      refine Finset.Subset.trans Finsupp.support_sum ?_
      refine Finset.biUnion_mono fun v _ ↦ ?_
      cases π v with
      | none => simp
      | some w => exact Finsupp.support_single_subset
    have hcard : monomialSupportCard (mapMonomOption π (c.botMonom b)) ≤
        monomialSupportCard (c.botMonom b) := by
      calc
        (mapMonomOption π (c.botMonom b)).support.card
          ≤ ((c.botMonom b).support.biUnion
              fun v ↦ match π v with | some w => {w} | none => ∅).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v ∈ (c.botMonom b).support,
              (match π v with | some w => ({w} : Finset τ) | none => ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ (c.botMonom b).support, 1 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            cases π v <;> simp
        _ = (c.botMonom b).support.card := by simp
    exact le_trans hcard (hμ b)
  · simp [monomialSupportCard]

end DepthFourCircuit

end DepthFourCircuit

/-! ### Random Zero-Restrictions and Bottom-Support Reduction -/

section RandomRestriction

/-- Product Bernoulli distribution on zero-restrictions `ρ : σ → Bool` keeping each variable
alive independently with probability `q`. -/
@[expose] noncomputable def restrictionPMF (σ : Type*) [Fintype σ] (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (σ → Bool) :=
  Cslib.Probability.PMF.pi fun _ : σ ↦ Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩

/-- Random zero-restriction bottom-support reduction: under independent survival probability
`N^{-2γ}`, a syntactically multi-`r`-ic depth-four circuit over `N = |σ| ≥ 1` variables of size
`≤ N^{γ μ}` reduces to bottom support at most `μ` with probability at least `1 - N^{-γ μ}`. -/
theorem random_restriction_bottomSupport {F σ : Type*} [CommSemiring F] [Fintype σ]
    {r μ : ℕ} {γ : ℝ} (hN_pos : 0 < Fintype.card σ) (hγ : 0 < γ)
    (C : DepthFourCircuit F σ) (hC_ric : C.IsMultiRic r)
    (hsize : (C.size : ℝ) ≤ (Fintype.card σ : ℝ) ^ (γ * (μ : ℝ))) :
    let q : ℝ := (Fintype.card σ : ℝ) ^ (-2 * γ)
    have hq0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hq1 : q ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN_pos) (by linarith)
    1 - (Fintype.card σ : ℝ) ^ (-(γ * (μ : ℝ))) ≤
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure
        {ρ | (C.restrict ρ).HasBottomSupport μ ∧
             (C.restrict ρ).IsMultiRic r ∧
             (C.restrict ρ).size = C.size ∧
             (C.restrict ρ).eval = DepthFourCircuit.restrictAlgHom F ρ C.eval}).toReal := by
  classical
  intro q hq0 hq1
  set N : ℕ := Fintype.card σ
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hprob_true : ∀ S : Finset σ,
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure {ρ | ∀ v ∈ S, ρ v = true}).toReal =
        q ^ S.card := by
    intro S
    let E : σ → Set Bool := fun v ↦ if v ∈ S then {true} else Set.univ
    have hset : ({ρ : σ → Bool | ∀ v ∈ S, ρ v = true}) = {ρ | ∀ v, ρ v ∈ E v} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, E]
      constructor
      · intro h v
        split_ifs with hv
        · exact h v hv
        · trivial
      · intro h v hv
        have := h v
        simp only [hv, ↓reduceIte, Set.mem_singleton_iff] at this
        exact this
    rw [hset, restrictionPMF, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
    have hterm : ∀ v : σ,
        (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩).toOuterMeasure (E v) =
          if v ∈ S then ENNReal.ofReal q else 1 := by
      intro v
      dsimp only [E]
      split_ifs
      · rw [PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.coin_apply]; simp
      · have h := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
          (Cslib.Probability.PMF.coin ⟨q, ⟨hq0, hq1⟩⟩) Set.univ
        simpa using h
    rw [Finset.prod_congr rfl fun v _ ↦ hterm v, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.filter fun v : σ ↦ v ∈ S) = S := by ext v; simp
    rw [hfilt, Finset.prod_const, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq0]
  let Heavy : Finset (Fin C.botCount) :=
    Finset.univ.filter fun b ↦ μ < monomialSupportCard (C.botMonom b)
  let Survive : Fin C.botCount → Set (σ → Bool) :=
    fun b ↦ {ρ | ∀ v ∈ (C.botMonom b).support, ρ v = true}
  have hsurv_le : ∀ b ∈ Heavy,
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure (Survive b)).toReal ≤
        (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := by
    intro b hb
    have hgt : μ < monomialSupportCard (C.botMonom b) := (Finset.mem_filter.mp hb).2
    rw [show Survive b = {ρ | ∀ v ∈ (C.botMonom b).support, ρ v = true} from rfl, hprob_true]
    have hpow : q ^ (C.botMonom b).support.card ≤ q ^ μ :=
      pow_le_pow_of_le_one hq0 hq1 (le_of_lt hgt)
    refine le_trans hpow ?_
    rw [show q ^ μ = ((N : ℝ) ^ (-2 * γ)) ^ (μ : ℝ) from (Real.rpow_natCast q μ).symm,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
  let BadAll : Set (σ → Bool) := ⋃ b ∈ Heavy, Survive b
  have hbad_le :
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure BadAll).toReal ≤
        (N : ℝ) ^ (-(γ * (μ : ℝ))) := by
    have hne : ∑ b ∈ Heavy, (restrictionPMF σ q hq0 hq1).toOuterMeasure (Survive b) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun b _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hunion : ((restrictionPMF σ q hq0 hq1).toOuterMeasure BadAll).toReal ≤
        ∑ b ∈ Heavy, ((restrictionPMF σ q hq0 hq1).toOuterMeasure (Survive b)).toReal := by
      have h1 := ENNReal.toReal_mono hne (MeasureTheory.measure_biUnion_finset_le Heavy Survive)
      rwa [ENNReal.toReal_sum fun b _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at h1
    calc
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure BadAll).toReal
        ≤ ∑ b ∈ Heavy, ((restrictionPMF σ q hq0 hq1).toOuterMeasure (Survive b)).toReal := hunion
      _ ≤ ∑ _b ∈ Heavy, (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := Finset.sum_le_sum fun b hb ↦ hsurv_le b hb
      _ = (Heavy.card : ℝ) * (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := by simp
      _ ≤ (C.size : ℝ) * (N : ℝ) ^ (-2 * γ * (μ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          have h1 : Heavy.card ≤ C.botCount := le_trans (Finset.card_filter_le _ _) (by simp)
          have h2 : C.botCount ≤ C.size := by simp only [DepthFourCircuit.size]; omega
          exact_mod_cast le_trans h1 h2
      _ ≤ (N : ℝ) ^ (γ * (μ : ℝ)) * (N : ℝ) ^ (-2 * γ * (μ : ℝ)) :=
          mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = (N : ℝ) ^ (-(γ * (μ : ℝ))) := by
          rw [← Real.rpow_add hN_posR]; congr 1; ring
  have hcompl_ge : 1 - (N : ℝ) ^ (-(γ * (μ : ℝ))) ≤
      ((restrictionPMF σ q hq0 hq1).toOuterMeasure BadAllᶜ).toReal := by
    have := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (restrictionPMF σ q hq0 hq1) BadAll
    linarith
  refine le_trans hcompl_ge ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine (restrictionPMF σ q hq0 hq1).toOuterMeasure.mono ?_
  intro ρ hρ
  refine ⟨?_, C.isMultiRic_restrict hC_ric ρ, C.size_restrict ρ, C.eval_restrict ρ⟩
  intro b
  simp only [DepthFourCircuit.restrict]
  split_ifs with h
  · by_contra hgt
    push Not at hgt
    apply hρ
    rw [Set.mem_iUnion₂]
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩, h⟩
  · simp [monomialSupportCard]

end RandomRestriction

end CslibFrontier.Computability.Circuit.Arithmetic
