module

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Distributions and Fourier Analysis over Arbitrary Finite Fields

This module generalizes small-bias distributions, bit-string small-bias generators,
additive-character
Fourier analysis, and the finite-field powering construction from binary strings to vector spaces
`Fⁿ` over arbitrary finite fields `F`.

Given a finite field `F` and a non-trivial complex additive character `e : AddChar F ℂ`, a
distribution `D : PMF (Fin n → F)` is `δ`-small-bias if for every linear polynomial `ℓ(x) = ⟨a, x⟩`,
the complex expectation `𝔼_{x ∈ D}[e(ℓ(x))]` differs from `𝔼_{x ∈ U}[e(ℓ(x))]` by strictly less
than `δ`. The module develops additive-character orthogonality, Fourier inversion, Parseval's
identity, a character-to-total-variation statistical distance bound, and an explicit bit-string
small-bias generator construction via finite field extensions and the powering map
`(x, y) ↦ (φ(xⁱ y))_{i < n}` combined with modulo rounding from uniform bit strings.

## Main definitions

* `CslibFrontier.Probability.SmallBias.FiniteField.pmfExpect`: complex expectation of a function
  under a `PMF` on a finite type.
* `CslibFrontier.Probability.SmallBias.FiniteField.linearPoly`: linear multivariate polynomial
  `∑ i, a i * X i`.
* `CslibFrontier.Probability.SmallBias.FiniteField.IsSmallBiasDist`: small-bias distribution over
  `Fⁿ` with respect to an additive character `e`.
* `CslibFrontier.Probability.SmallBias.FiniteField.IsSmallBiasGen`: bit-string generator whose
  pushforward distribution on `Fⁿ` is small-bias.
* `CslibFrontier.Probability.SmallBias.FiniteField.fourierCoeff`: additive-character Fourier
  coefficient of a complex function on `Fⁿ`.
* `CslibFrontier.Probability.SmallBias.FiniteField.fieldPoweringGen`: finite-field powering map
  `(x, y) ↦ (φ(xⁱ y))_{i < n}` from `K × K` to `Fⁿ`.

## Main results

* `CslibFrontier.Probability.SmallBias.FiniteField.fourier_inversion`: Fourier inversion on `Fⁿ`.
* `CslibFrontier.Probability.SmallBias.FiniteField.parseval`: Parseval's identity on `Fⁿ`.
* `CslibFrontier.Probability.SmallBias.FiniteField.statisticalDist_le_of_addChar_bound`: total
  variation distance bound `(1 / 2) * ε * √(|F| - 1)` from additive-character bias bounds.
* `CslibFrontier.Probability.SmallBias.FiniteField.isSmallBiasDist_fieldPoweringGen`: the
  finite-field powering distribution over `K × K` is `δ`-small-bias whenever `(n - 1) / |K| < δ`.
* `CslibFrontier.Probability.SmallBias.FiniteField.exists_smallBiasGen`: explicit existence of a
  bit-string small-bias generator `G : {0, 1}ʳ → Fⁿ` with `2ʳ ≤ 90 * |F|² * n² / δ³`.
-/

public section

namespace CslibFrontier.Probability.SmallBias.FiniteField

open Finset Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

section Expectation

variable {α β : Type*}

/-- Complex expectation `𝔼_{a ∈ D}[f(a)]` of a function `f : α → ℂ` under a `PMF` on a finite
type `α`. -/
noncomputable def pmfExpect [Fintype α] (D : PMF α) (f : α → ℂ) : ℂ :=
  ∑ a : α, ((D a).toReal : ℂ) * f a

/-- Expansion of `pmfExpect` as a finite sum. -/
theorem pmfExpect_eq_sum [Fintype α] (D : PMF α) (f : α → ℂ) :
    pmfExpect D f = ∑ a : α, ((D a).toReal : ℂ) * f a := by
  rw [pmfExpect]

private theorem sum_pmf_toReal_eq_one [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← D.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ D.apply_ne_top a]

/-- Under the uniform distribution on a finite nonempty type `α`, `pmfExpect` equals the uniform
average. -/
theorem pmfExpect_uniformOfFintype [Fintype α] [Nonempty α] (f : α → ℂ) :
    pmfExpect (uniformOfFintype α) f =
      (((Fintype.card α : ℝ) : ℂ)⁻¹) * ∑ a : α, f a := by
  simp only [pmfExpect, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, ← Finset.mul_sum]

/-- The expectation of a constant complex function equals that constant. -/
@[simp]
theorem pmfExpect_const [Fintype α] (D : PMF α) (c : ℂ) :
    pmfExpect D (fun _ ↦ c) = c := by
  rw [pmfExpect, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_pmf_toReal_eq_one,
    Complex.ofReal_one, one_mul]

/-- Linearity of `pmfExpect` with respect to left scalar multiplication. -/
theorem pmfExpect_mul_left [Fintype α] (D : PMF α) (c : ℂ) (f : α → ℂ) :
    pmfExpect D (fun a ↦ c * f a) = c * pmfExpect D f := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `pmfExpect` with respect to finite sums. -/
theorem pmfExpect_sum {ι : Type*} [Fintype α] (D : PMF α) (s : Finset ι) (f : ι → α → ℂ) :
    pmfExpect D (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect D (fun a ↦ f i a) := by
  simp only [pmfExpect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Congruence for `pmfExpect`. -/
theorem pmfExpect_congr [Fintype α] {D : PMF α} {f g : α → ℂ} (h : ∀ a, f a = g a) :
    pmfExpect D f = pmfExpect D g :=
  Finset.sum_congr rfl fun a _ ↦ by rw [h a]

/-- Expectation of a real-valued function embedded in `ℂ`. -/
theorem pmfExpect_ofReal [Fintype α] (D : PMF α) (f : α → ℝ) :
    pmfExpect D (fun a ↦ (f a : ℂ)) = ((∑ a : α, (D a).toReal * f a : ℝ) : ℂ) := by
  simp only [pmfExpect, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Real part of `pmfExpect`. -/
theorem re_pmfExpect [Fintype α] (D : PMF α) (f : α → ℂ) :
    (pmfExpect D f).re = ∑ a : α, (D a).toReal * (f a).re := by
  simp [pmfExpect]

/-- Imaginary part of `pmfExpect`. -/
theorem im_pmfExpect [Fintype α] (D : PMF α) (f : α → ℂ) :
    (pmfExpect D f).im = ∑ a : α, (D a).toReal * (f a).im := by
  simp [pmfExpect]

/-- Change of variables for `pmfExpect` under `PMF.map`. -/
theorem pmfExpect_map [Fintype α] [Fintype β] (D : PMF α) (g : α → β) (f : β → ℂ) :
    pmfExpect (D.map g) f = pmfExpect D (fun a ↦ f (g a)) := by
  classical
  simp only [pmfExpect]
  have hmap : ∀ b : β, ((D.map g b).toReal : ℂ) =
      ∑ a : α, if b = g a then ((D a).toReal : ℂ) else 0 := by
    intro b
    rw [map_apply_toReal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Invariance of uniform expectation under an equivalence `α ≃ β`. -/
theorem pmfExpect_uniformOfFintype_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (f : β → ℂ) :
    pmfExpect (uniformOfFintype α) (fun a ↦ f (e a)) = pmfExpect (uniformOfFintype β) f := by
  rw [← pmfExpect_map, uniformOfFintype_map_equiv]

/-- Complex Cauchy–Schwarz for finite-PMF expectations: `‖𝔼[Z]‖² ≤ 𝔼[‖Z‖²]`. -/
theorem norm_pmfExpect_sq_le [Fintype α] (D : PMF α) (Z : α → ℂ) :
    ‖pmfExpect D Z‖ ^ 2 ≤ ∑ a : α, (D a).toReal * ‖Z a‖ ^ 2 := by
  set μ : ℂ := pmfExpect D Z
  have hsum1 : ∑ a : α, (D a).toReal = 1 := sum_pmf_toReal_eq_one D
  have hre : ∑ a : α, (D a).toReal * (Z a).re = μ.re := (re_pmfExpect D Z).symm
  have him : ∑ a : α, (D a).toReal * (Z a).im = μ.im := (im_pmfExpect D Z).symm
  have hcoord : ∀ (g : α → ℝ) (m : ℝ), (∑ a : α, (D a).toReal * g a = m) →
      m ^ 2 ≤ ∑ a : α, (D a).toReal * (g a) ^ 2 := by
    intro g m hm
    have h0 : 0 ≤ ∑ a : α, (D a).toReal * (g a - m) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hexp : ∑ a : α, (D a).toReal * (g a - m) ^ 2 =
        (∑ a : α, (D a).toReal * (g a) ^ 2) - m ^ 2 := by
      have hterm : ∀ a : α, (D a).toReal * (g a - m) ^ 2 =
          (D a).toReal * (g a) ^ 2 - 2 * m * ((D a).toReal * g a) +
            m ^ 2 * (D a).toReal := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hm, hsum1]
      ring
    linarith
  have hre_sq : μ.re ^ 2 ≤ ∑ a : α, (D a).toReal * (Z a).re ^ 2 :=
    hcoord (fun a ↦ (Z a).re) μ.re hre
  have him_sq : μ.im ^ 2 ≤ ∑ a : α, (D a).toReal * (Z a).im ^ 2 :=
    hcoord (fun a ↦ (Z a).im) μ.im him
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm_sq μ]
  calc μ.re ^ 2 + μ.im ^ 2
      ≤ (∑ a : α, (D a).toReal * (Z a).re ^ 2) + ∑ a : α, (D a).toReal * (Z a).im ^ 2 :=
        add_le_add hre_sq him_sq
    _ = ∑ a : α, (D a).toReal * ‖Z a‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hnorm_sq (Z a)]; ring

end Expectation

section Definitions

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- The linear polynomial `∑ i, a i * X i` over `R` determined by a coefficient vector `a`. -/
noncomputable def linearPoly {R : Type*} [CommRing R] (a : Fin n → R) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i

/-- Evaluation of `linearPoly a` at `x` is the inner product `⟨a, x⟩`. -/
@[simp]
theorem eval_linearPoly {R : Type*} [CommRing R] (a x : Fin n → R) :
    MvPolynomial.eval x (linearPoly a) = dotProduct a x := by
  simp [linearPoly, dotProduct, map_sum]

/-- A distribution `D` on `Fⁿ` is `ε`-pseudorandom against a polynomial `p` with respect to an
additive character `e : AddChar F ℂ` if `‖𝔼_{D}[e(p(x))] - 𝔼_{U}[e(p(x))]‖ < ε`. -/
def IsPseudorandomAgainst (e : AddChar F ℂ) (D : PMF (Fin n → F)) (p : MvPolynomial (Fin n) F)
    (ε : ℝ) : Prop :=
  ‖pmfExpect D (fun x ↦ e (MvPolynomial.eval x p)) -
      pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (MvPolynomial.eval x p))‖ < ε

/-- Characterization of `IsPseudorandomAgainst`. -/
theorem isPseudorandomAgainst_iff (e : AddChar F ℂ) (D : PMF (Fin n → F))
    (p : MvPolynomial (Fin n) F) (ε : ℝ) :
    IsPseudorandomAgainst e D p ε ↔
      ‖pmfExpect D (fun x ↦ e (MvPolynomial.eval x p)) -
          pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (MvPolynomial.eval x p))‖ < ε :=
  Iff.rfl

/-- A distribution `D` on `Fⁿ` is `δ`-small-bias with respect to `e` if it is `δ`-pseudorandom
against every linear polynomial `∑ i, a i * X i`. -/
def IsSmallBiasDist (e : AddChar F ℂ) (D : PMF (Fin n → F)) (δ : ℝ) : Prop :=
  ∀ a : Fin n → F, IsPseudorandomAgainst e D (linearPoly a) δ

/-- Characterization of `IsSmallBiasDist`. -/
theorem isSmallBiasDist_iff (e : AddChar F ℂ) (D : PMF (Fin n → F)) (δ : ℝ) :
    IsSmallBiasDist e D δ ↔ ∀ a : Fin n → F, IsPseudorandomAgainst e D (linearPoly a) δ :=
  Iff.rfl

/-- A bit-string generator `G : {0, 1}ʳ → Fⁿ` is `δ`-small-bias if its pushforward distribution is
`δ`-small-bias. -/
def IsSmallBiasGen (e : AddChar F ℂ) {r : ℕ} (G : (Fin r → Bool) → (Fin n → F)) (δ : ℝ) : Prop :=
  IsSmallBiasDist e ((uniformOfFintype (Fin r → Bool)).map G) δ

/-- Characterization of `IsSmallBiasGen`. -/
theorem isSmallBiasGen_iff (e : AddChar F ℂ) {r : ℕ} (G : (Fin r → Bool) → (Fin n → F)) (δ : ℝ) :
    IsSmallBiasGen e G δ ↔ IsSmallBiasDist e ((uniformOfFintype (Fin r → Bool)).map G) δ :=
  Iff.rfl

/-- The normalized Hermitian inner product `⟨f, g⟩ = 𝔼_{x ∈ U}[conj(f(x)) * g(x)]` on `Fⁿ`. -/
noncomputable def hermitianInner (f g : (Fin n → F) → ℂ) : ℂ :=
  pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ starRingEnd ℂ (f x) * g x)

/-- Fourier coefficient `f̂_α = 𝔼_{x ∈ U}[f(x) * e(-⟨α, x⟩)]` of a function `f : Fⁿ → ℂ`. -/
noncomputable def fourierCoeff (e : AddChar F ℂ) (f : (Fin n → F) → ℂ) (α : Fin n → F) : ℂ :=
  pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ f x * e (-(dotProduct α x)))

end Definitions

section FourierAnalysis

private theorem ringChar_pos_of_fintype_field {F : Type*} [Field F] [Finite F] :
    0 < ringChar F :=
  Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite F (ringChar F))

/-- Every value of a complex additive character on a finite field has unit modulus. -/
theorem norm_addChar_eq_one {F : Type*} [Field F] [Finite F] (e : AddChar F ℂ) (a : F) :
    ‖e a‖ = 1 := by
  have hpos : 0 < ringChar F := ringChar_pos_of_fintype_field
  have hpow : e a ^ ringChar F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul,
      AddChar.map_zero_eq_one]
  have hnorm_pow : ‖e a‖ ^ ringChar F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have h1 : ‖e a‖ ^ ringChar F = (1 : ℝ) ^ ringChar F := by rw [hnorm_pow, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hpos.ne').mp h1

/-- Complex conjugation of an additive character on a finite field negates its argument. -/
theorem star_addChar_apply {F : Type*} [Field F] [Finite F] (e : AddChar F ℂ) (a : F) :
    starRingEnd ℂ (e a) = e (-a) := by
  have hne : e a ≠ 0 := by
    intro h0
    have := norm_addChar_eq_one e a
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h1 : e a * starRingEnd ℂ (e a) = 1 := by
    rw [Complex.mul_conj', norm_addChar_eq_one]
    simp
  have h2 : e a * e (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- The sum over all values of a non-trivial complex additive character on a finite additive
group vanishes. -/
theorem sum_addChar_eq_zero_of_ne_one {G : Type*} [AddGroup G] [Fintype G]
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 1) : ∑ a : G, ψ a = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : G, ψ b ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hψ (by ext x; exact hall x)
  have h1 : ψ b * ∑ a : G, ψ a = ∑ a : G, ψ a := by
    rw [Finset.mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    exact Fintype.sum_bijective (b + ·) (AddGroup.addLeft_bijective b) _ _ fun _ ↦ rfl
  exact eq_zero_of_mul_eq_self_left hb h1

/-- Character sum over a multiplicative shift: `∑ x, e(x * b)` is `|F|` if `b = 0` and `0`
otherwise. -/
theorem sum_addChar_mulShift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e ≠ 1) (b : F) :
    ∑ x : F, e (x * b) = if b = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp
  · have hne : e.mulShift b ≠ 1 := by
      intro h
      apply he
      ext y
      have hy := congrArg (fun φ : AddChar F ℂ ↦ φ (y * b⁻¹)) h
      simp only [AddChar.mulShift_apply, one_apply] at hy
      rw [show b * (y * b⁻¹) = y by field_simp [hb]] at hy
      simpa [one_apply] using hy
    have hcomm : ∑ x : F, e (x * b) = ∑ x : F, e.mulShift b x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [AddChar.mulShift_apply, mul_comm]
    rw [hcomm]
    exact sum_addChar_eq_zero_of_ne_one hne

private theorem addChar_map_sum {G : Type*} [AddCommMonoid G] {ι : Type*}
    (e : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, Finset.prod_insert ha, ih]

/-- Orthogonality sum for an additive character evaluated on inner products over `Fⁿ`. -/
theorem sum_addChar_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (α : Fin n → F) :
    ∑ x : Fin n → F, e (dotProduct α x) =
      if α = 0 then (Fintype.card (Fin n → F) : ℂ) else 0 := by
  have hprod : ∑ x : Fin n → F, e (dotProduct α x) =
      ∏ i : Fin n, ∑ y : F, e (y * α i) := by
    have h1 : ∑ x : Fin n → F, e (dotProduct α x) =
        ∑ x : Fin n → F, ∏ i : Fin n, e (x i * α i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dotProduct, addChar_map_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
    rw [h1]
    exact (Fintype.prod_sum (fun i y ↦ e (y * α i))).symm
  rw [hprod]
  simp_rw [sum_addChar_mulShift he]
  split_ifs with hα
  · subst hα
    simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Uniform expectation of `x ↦ e(⟨α, x⟩)` is `1` when `α = 0` and `0` otherwise. -/
theorem expect_addChar_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (α : Fin n → F) :
    pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ e (dotProduct α x)) =
      if α = 0 then 1 else 0 := by
  rw [pmfExpect_uniformOfFintype, sum_addChar_dotProduct he]
  split_ifs
  · push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := Fin n → F)).ne')
  · simp

/-- Orthonormality of the character basis `{x ↦ e(⟨α, x⟩)}` on `Fⁿ`. -/
theorem hermitianInner_char_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (α β : Fin n → F) :
    hermitianInner (fun x ↦ e (dotProduct α x)) (fun x ↦ e (dotProduct β x)) =
      if α = β then 1 else 0 := by
  rw [hermitianInner]
  have hfun : (fun x : Fin n → F ↦
      starRingEnd ℂ (e (dotProduct α x)) * e (dotProduct β x)) =
      fun x ↦ e (dotProduct (β - α) x) := by
    funext x
    rw [star_addChar_apply, ← AddChar.map_add_eq_mul, sub_dotProduct, neg_add_eq_sub]
  rw [hfun, expect_addChar_dotProduct he]
  by_cases h : α = β
  · subst h
    simp
  · have hne : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

/-- Fourier inversion formula on `Fⁿ`: `f(x) = ∑_{α ∈ Fⁿ} f̂_α e(⟨α, x⟩)`. -/
theorem fourier_inversion {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (f : (Fin n → F) → ℂ) (x : Fin n → F) :
    f x = ∑ α : Fin n → F, fourierCoeff e f α * e (dotProduct α x) := by
  classical
  have hrhs : ∑ α : Fin n → F, fourierCoeff e f α * e (dotProduct α x) =
      ∑ y : Fin n → F, f y *
        pmfExpect (uniformOfFintype (Fin n → F)) (fun α ↦ e (dotProduct (x - y) α)) := by
    simp_rw [fourierCoeff, pmfExpect_uniformOfFintype, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hexp : e (-(dotProduct α y)) * e (dotProduct α x) = e (dotProduct (x - y) α) := by
      rw [← AddChar.map_add_eq_mul, neg_add_eq_sub, dotProduct_comm α x, dotProduct_comm α y,
        sub_dotProduct]
    calc (((Fintype.card (Fin n → F) : ℝ) : ℂ)⁻¹ * (f y * e (-(dotProduct α y)))) *
          e (dotProduct α x)
        = f y * (((Fintype.card (Fin n → F) : ℝ) : ℂ)⁻¹ *
            (e (-(dotProduct α y)) * e (dotProduct α x))) := by ring
      _ = f y * (((Fintype.card (Fin n → F) : ℝ) : ℂ)⁻¹ * e (dotProduct (x - y) α)) := by
          rw [hexp]
  rw [hrhs]
  simp_rw [expect_addChar_dotProduct he]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    simp [hne]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Parseval's identity on `Fⁿ`: `∑_α ‖f̂_α‖² = 𝔼_{x ∈ U}[‖f(x)‖²]`. -/
theorem parseval {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e ≠ 1) (f : (Fin n → F) → ℂ) :
    ∑ α : Fin n → F, ‖fourierCoeff e f α‖ ^ 2 =
      ∑ x : Fin n → F, (uniformOfFintype (Fin n → F) x).toReal * ‖f x‖ ^ 2 := by
  classical
  have hc : (∑ α : Fin n → F, ((‖fourierCoeff e f α‖ ^ 2 : ℝ) : ℂ)) =
      pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
      rw [Complex.ofReal_pow, mul_comm, Complex.mul_conj']
    simp_rw [hnorm]
    calc ∑ α : Fin n → F, starRingEnd ℂ (fourierCoeff e f α) * fourierCoeff e f α
        = ∑ α : Fin n → F, ∑ β : Fin n → F,
            starRingEnd ℂ (fourierCoeff e f α) * fourierCoeff e f β *
              hermitianInner (fun x ↦ e (dotProduct α x)) (fun x ↦ e (dotProduct β x)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp_rw [hermitianInner_char_eq he]
          rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hβα
            simp [Ne.symm hβα]
          · intro hα
            exact absurd (Finset.mem_univ α) hα
      _ = pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦
            starRingEnd ℂ (∑ α : Fin n → F, fourierCoeff e f α * e (dotProduct α x)) *
              (∑ β : Fin n → F, fourierCoeff e f β * e (dotProduct β x))) := by
          simp_rw [hermitianInner, ← pmfExpect_mul_left, ← pmfExpect_sum]
          refine pmfExpect_congr fun x ↦ ?_
          simp only [map_sum, map_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
      _ = pmfExpect (uniformOfFintype (Fin n → F)) (fun x ↦ starRingEnd ℂ (f x) * f x) := by
          refine pmfExpect_congr fun x ↦ ?_
          rw [← fourier_inversion he f x]
  rw [pmfExpect_ofReal, ← Complex.ofReal_sum] at hc
  exact Complex.ofReal_injective hc

/-- Total variation distance bound from additive-character expectations: if two `F`-valued
distributions `μ, ν` satisfy `‖𝔼_{a ∈ μ}[e(b * a)] - 𝔼_{a ∈ ν}[e(b * a)]‖ ≤ ε` for every `b ≠ 0`,
then `dist μ ν ≤ (1 / 2) * ε * √(|F| - 1)`. -/
theorem statisticalDist_le_of_addChar_bound {F : Type*} [Field F] [Fintype F]
    {e : AddChar F ℂ} (he : e ≠ 1) {μ ν : PMF F} {ε : ℝ} (hε : 0 ≤ ε)
    (hchar : ∀ b : F, b ≠ 0 →
      ‖pmfExpect μ (fun a ↦ e (b * a)) - pmfExpect ν (fun a ↦ e (b * a))‖ ≤ ε) :
    dist μ ν ≤ (1 / 2 : ℝ) * ε * Real.sqrt ((Fintype.card F : ℝ) - 1) := by
  classical
  set g : F → ℝ := fun a ↦ (μ a).toReal - (ν a).toReal
  set S : F → ℂ := fun b ↦ ∑ a : F, (g a : ℂ) * e (b * a)
  have hg_sum : ∑ a : F, g a = 0 := by
    simp only [g, Finset.sum_sub_distrib, sum_pmf_toReal_eq_one, sub_self]
  have hS0 : S 0 = 0 := by
    simp only [S, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, hg_sum,
      Complex.ofReal_zero]
  have hS_eq : ∀ b : F, S b =
    pmfExpect μ (fun a ↦ e (b * a)) - pmfExpect ν (fun a ↦ e (b * a)) := by
    intro b
    rw [pmfExpect_eq_sum, pmfExpect_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [g, Complex.ofReal_sub, sub_mul]
  have hparseval1D : ∑ b : F, ‖S b‖ ^ 2 = (Fintype.card F : ℝ) * ∑ a : F, (g a) ^ 2 := by
    have hc : (∑ b : F, ((‖S b‖ ^ 2 : ℝ) : ℂ)) =
        (Fintype.card F : ℂ) * ∑ a : F, (((g a) ^ 2 : ℝ) : ℂ) := by
      have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
        rw [Complex.ofReal_pow, Complex.mul_conj']
      simp_rw [hnorm, S, map_sum, map_mul, Complex.conj_ofReal, star_addChar_apply]
      calc ∑ b : F, (∑ a₁ : F, (g a₁ : ℂ) * e (b * a₁)) *
              (∑ a₂ : F, (g a₂ : ℂ) * e (-(b * a₂)))
          = ∑ a₁ : F, ∑ a₂ : F, (g a₁ : ℂ) * (g a₂ : ℂ) *
              ∑ b : F, e (b * (a₁ - a₂)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hexp : e (b * a₁) * e (-(b * a₂)) = e (b * (a₁ - a₂)) := by
              rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
            calc (g a₁ : ℂ) * e (b * a₁) * ((g a₂ : ℂ) * e (-(b * a₂)))
                = (g a₁ : ℂ) * (g a₂ : ℂ) * (e (b * a₁) * e (-(b * a₂))) := by ring
              _ = (g a₁ : ℂ) * (g a₂ : ℂ) * e (b * (a₁ - a₂)) := by rw [hexp]
        _ = ∑ a₁ : F, (g a₁ : ℂ) * (g a₁ : ℂ) * (Fintype.card F : ℂ) := by
            refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
            simp_rw [sum_addChar_mulShift he]
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro a₂ _ hne
              have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
              simp [hsub]
            · intro ha₁
              exact absurd (Finset.mem_univ a₁) ha₁
        _ = (Fintype.card F : ℂ) * ∑ a : F, (((g a) ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
    have hc' : ((∑ b : F, ‖S b‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card F : ℝ) * ∑ a : F, (g a) ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hc
    exact Complex.ofReal_injective hc'
  have hS_bound : ∑ b : F, ‖S b‖ ^ 2 ≤ ((Fintype.card F : ℝ) - 1) * ε ^ 2 := by
    have hsplit : ∑ b : F, ‖S b‖ ^ 2 = ∑ b ∈ Finset.univ.erase (0 : F), ‖S b‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ ‖S b‖ ^ 2) (Finset.mem_univ (0 : F)),
        hS0, norm_zero, zero_pow two_ne_zero, zero_add]
    rw [hsplit]
    calc ∑ b ∈ Finset.univ.erase (0 : F), ‖S b‖ ^ 2
        ≤ ∑ _b ∈ Finset.univ.erase (0 : F), ε ^ 2 := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hbn : b ≠ 0 := (Finset.mem_erase.mp hb).1
          exact pow_le_pow_left₀ (norm_nonneg _) (by rw [hS_eq]; exact hchar b hbn) 2
      _ = ((Finset.univ.erase (0 : F)).card : ℝ) * ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card F : ℝ) - 1) * ε ^ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
          have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
          rw [Nat.cast_sub h1, Nat.cast_one]
  have hcs : (∑ a : F, |g a|) ^ 2 ≤ (Fintype.card F : ℝ) * ∑ a : F, (g a) ^ 2 := by
    have hclaim := norm_pmfExpect_sq_le (uniformOfFintype F) (fun a ↦ ((|g a| : ℝ) : ℂ))
    have hcard_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    have hlhs : ‖pmfExpect (uniformOfFintype F) (fun a ↦ ((|g a| : ℝ) : ℂ))‖ ^ 2 =
        ((∑ a : F, |g a|) / (Fintype.card F : ℝ)) ^ 2 := by
      rw [pmfExpect_uniformOfFintype, ← Complex.ofReal_sum, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by
          exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)), inv_mul_eq_div]
    have hrhs : ∑ a : F, (uniformOfFintype F a).toReal * ‖((|g a| : ℝ) : ℂ)‖ ^ 2 =
        (∑ a : F, (g a) ^ 2) / (Fintype.card F : ℝ) := by
      simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), sq_abs, ← Finset.mul_sum,
        inv_mul_eq_div]
    rw [hlhs, hrhs, div_pow, div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos] at hclaim
    nlinarith
  have hcard_ge : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    linarith
  have hsum_sq : (∑ a : F, |g a|) ^ 2 ≤ (ε * Real.sqrt ((Fintype.card F : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcard_ge, mul_comm (ε ^ 2)]
    exact hcs.trans (hparseval1D.symm.trans_le hS_bound)
  have hsum_le : ∑ a : F, |g a| ≤ ε * Real.sqrt ((Fintype.card F : ℝ) - 1) := by
    have hnonneg1 : 0 ≤ ∑ a : F, |g a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnonneg2 : 0 ≤ ε * Real.sqrt ((Fintype.card F : ℝ) - 1) := by positivity
    nlinarith [hsum_sq]
  rw [dist_eq]
  change (∑ a : F, |g a|) / 2 ≤ (1 / 2 : ℝ) * ε * Real.sqrt ((Fintype.card F : ℝ) - 1)
  linarith

end FourierAnalysis

section PoweringGenerator

/-- Every finite field `F` admits a finite field extension `K / F` of cardinality `|F|ᵗ` for
every positive integer `t`. -/
theorem exists_extension_card_eq_pow (F : Type*) [Field F] [Fintype F] {t : ℕ} (ht : 0 < t) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Fintype.card K = Fintype.card F ^ t := by
  let p : ℕ := ringChar F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hAlgF : Algebra (ZMod p) F := ZMod.algebra F p
  let k : ℕ := Module.finrank (ZMod p) F
  have hk_card : p ^ k = Fintype.card F := FiniteField.pow_finrank_eq_card p F
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_card
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hkt : k * t ≠ 0 := Nat.mul_ne_zero hk_pos.ne' ht.ne'
  let K : Type := GaloisField p (k * t)
  have hK_fin : Finite K :=
    Nat.finite_of_card_ne_zero (by
      rw [GaloisField.card p (k * t) hkt]
      exact pow_ne_zero _ hp_prime.out.ne_zero)
  let hK_fintype : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = Fintype.card F ^ t := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (k * t) hkt, pow_mul, hk_card]
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    change k ∣ Module.finrank (ZMod p) (GaloisField p (k * t))
    rw [GaloisField.finrank p hkt]
    exact dvd_mul_right k t
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := K) hdvd
  let hAlgFK : Algebra F K := φ.toRingHom.toAlgebra
  exact ⟨K, inferInstance, hK_fintype, hAlgFK, hK_card⟩

/-- Every field extension `K / F` admits a surjective `F`-linear functional `K →ₗ[F] F`. -/
theorem exists_surjective_linearMap_of_algebra (F K : Type*) [Field F] [Field K] [Algebra F K] :
    ∃ φ : K →ₗ[F] F, Function.Surjective φ := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex F K) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : b.repr (1 : K) = 0 := Finsupp.ext fun i ↦ hempty.elim i
    exact one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i₀⟩ := hne
  refine ⟨b.coord i₀, fun c ↦ ⟨c • b i₀, ?_⟩⟩
  simp

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The finite-field powering generator `(x, y) ↦ (φ(xⁱ y))_{i < n}` mapping `K × K` into `Fⁿ`. -/
def fieldPoweringGen (φ : K →ₗ[F] F) (n : ℕ) (s : K × K) : Fin n → F :=
  fun i ↦ φ (s.1 ^ (i : ℕ) * s.2)

omit [Fintype F] in
private theorem sum_addChar_comp_surjective_linearMap {e : AddChar F ℂ} (he : e ≠ 1)
    {φ : K →ₗ[F] F} (hφ : Function.Surjective φ) :
    ∑ y : K, e (φ y) = 0 := by
  let ψ : AddChar K ℂ := e.compAddMonoidHom φ.toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    intro h
    apply he
    ext c
    obtain ⟨y, rfl⟩ := hφ c
    have hy := congrArg (fun χ : AddChar K ℂ ↦ χ y) h
    simpa [ψ] using hy
  simpa [ψ] using sum_addChar_eq_zero_of_ne_one hψ_ne

omit [Fintype F] in
/-- Linear bias bound for the finite-field powering generator: for every nonzero `a ∈ Fⁿ`,
`‖𝔼_{s ∈ K × K}[e(⟨a, fieldPoweringGen φ n s⟩)]‖ ≤ (n - 1) / |K|`. -/
theorem norm_pmfExpect_fieldPoweringGen_le {e : AddChar F ℂ} (he : e ≠ 1)
    {φ : K →ₗ[F] F} (hφ : Function.Surjective φ) {n : ℕ} {a : Fin n → F} (ha : a ≠ 0) :
    ‖pmfExpect (uniformOfFintype (K × K))
        (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ ≤
      ((n - 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let P : Polynomial K :=
    ∑ i : Fin n, Polynomial.C (algebraMap F K (a i)) * Polynomial.X ^ (i : ℕ)
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    intro hP0
    have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff (i₀ : ℕ)) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    have hsum : ∑ i : Fin n, (if (i₀ : ℕ) = (i : ℕ) then algebraMap F K (a i) else 0) =
        algebraMap F K (a i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hii₀
        have hne : (i₀ : ℕ) ≠ (i : ℕ) := fun h ↦ hii₀ (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum] at hcoeff
    exact hi₀ ((injective_iff_map_eq_zero (algebraMap F K)).mp (algebraMap F K).injective _ hcoeff)
  have hP_deg : P.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (algebraMap F K (a i)) (i : ℕ)).trans (by omega)
  have hroots_card : #{x : K | P.eval x = 0} ≤ n - 1 := by
    refine le_trans (Polynomial.card_le_degree_of_subset_roots fun x hx ↦ ?_) hP_deg
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hx).2
  have hdot : ∀ x y : K,
      MvPolynomial.eval (fieldPoweringGen φ n (x, y)) (linearPoly a) = φ (P.eval x * y) := by
    intro x y
    rw [eval_linearPoly, dotProduct]
    dsimp only [fieldPoweringGen]
    have hlin : ∑ i : Fin n, a i * φ (x ^ (i : ℕ) * y) =
        φ (∑ i : Fin n, a i • (x ^ (i : ℕ) * y)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
    rw [hlin]
    congr 1
    have heval : P.eval x = ∑ i : Fin n, algebraMap F K (a i) * x ^ (i : ℕ) := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [heval, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_assoc]
  have hinner : ∀ x : K, ∑ y : K, e (φ (P.eval x * y)) =
      if P.eval x = 0 then (Fintype.card K : ℂ) else 0 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have hbij : Function.Bijective (fun y : K ↦ P.eval x * y) :=
        (Equiv.mulLeft₀ (P.eval x) hx).bijective
      rw [Fintype.sum_bijective (fun y : K ↦ P.eval x * y) hbij _ (fun z ↦ e (φ z)) (fun _ ↦ rfl)]
      exact sum_addChar_comp_surjective_linearMap he hφ
  have hexp : pmfExpect (uniformOfFintype (K × K))
      (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a))) =
      ((((#{x : K | P.eval x = 0} : ℕ) : ℝ) / (Fintype.card K : ℝ) : ℝ) : ℂ) := by
    rw [pmfExpect_uniformOfFintype, Fintype.sum_prod_type]
    simp_rw [hdot, hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, Fintype.card_prod]
    have hK0 : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
    push_cast
    field_simp [hK0]
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

/-- If `(n - 1) / |K| < δ`, then the finite-field powering distribution over `K × K` is
`δ`-small-bias. -/
theorem isSmallBiasDist_fieldPoweringGen {e : AddChar F ℂ} (he : e ≠ 1)
    {φ : K →ₗ[F] F} (hφ : Function.Surjective φ) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ((n - 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) < δ) :
    IsSmallBiasDist e ((uniformOfFintype (K × K)).map (fieldPoweringGen φ n)) δ := by
  classical
  rw [isSmallBiasDist_iff]
  intro a
  rw [isPseudorandomAgainst_iff, pmfExpect_map]
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ x : Fin n → F, MvPolynomial.eval x (linearPoly (0 : Fin n → F)) = 0 := fun x ↦ by
      simp [eval_linearPoly]
    simp_rw [h0, AddChar.map_zero_eq_one, pmfExpect_const, sub_self, norm_zero]
    exact hδ
  · have hU : pmfExpect (uniformOfFintype (Fin n → F))
        (fun x ↦ e (MvPolynomial.eval x (linearPoly a))) = 0 := by
      simp_rw [eval_linearPoly]
      rw [expect_addChar_dotProduct he, ite_eq_right ha]
    rw [hU, sub_zero]
    exact (norm_pmfExpect_fieldPoweringGen_le he hφ ha).trans_lt hbound

private theorem norm_mod_round_expect_sub_le {S : Type*} [Fintype S] [Nonempty S]
    (r : ℕ) (eS : Fin (Fintype.card S) ≃ S) (eB : (Fin r → Bool) ≃ Fin (2 ^ r))
    (h : S → ℂ) (hh : ∀ s, ‖h s‖ ≤ 1) :
    ‖pmfExpect (uniformOfFintype (Fin r → Bool))
          (fun b ↦ h (eS ⟨(eB b).val % Fintype.card S, Nat.mod_lt _ Fintype.card_pos⟩)) -
        pmfExpect (uniformOfFintype S) h‖ ≤
      2 * (Fintype.card S : ℝ) / (2 ^ r : ℝ) := by
  classical
  let M : ℕ := Fintype.card S
  have hM_pos : 0 < M := Fintype.card_pos
  let N : ℕ := 2 ^ r
  have hN_pos : 0 < N := pow_pos (by norm_num) r
  let Q : ℕ := N / M
  let R : ℕ := N % M
  have hdiv : Q * M + R = N := by
    dsimp only [Q, R]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hR_lt : R < M := Nat.mod_lt N hM_pos
  have hB_exp :
      pmfExpect (uniformOfFintype (Fin r → Bool))
          (fun b ↦ h (eS ⟨(eB b).val % M, Nat.mod_lt _ hM_pos⟩)) =
        (((N : ℝ) : ℂ)⁻¹) * ∑ j : Fin N, h (eS ⟨j.val % M, Nat.mod_lt _ hM_pos⟩) := by
    rw [pmfExpect_uniformOfFintype_equiv eB
      (fun j : Fin N ↦ h (eS ⟨j.val % M, Nat.mod_lt _ hM_pos⟩)),
      pmfExpect_uniformOfFintype, Fintype.card_fin]
  have hS_exp : pmfExpect (uniformOfFintype S) h =
      (((M : ℝ) : ℂ)⁻¹) * ∑ m : Fin M, h (eS m) := by
    rw [← pmfExpect_uniformOfFintype_equiv eS h, pmfExpect_uniformOfFintype, Fintype.card_fin]
  have hsplit_sum :
      ∑ j : Fin N, h (eS ⟨j.val % M, Nat.mod_lt _ hM_pos⟩) =
        (Q : ℂ) * (∑ m : Fin M, h (eS m)) +
          ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩) := by
    let eN : Fin (Q * M) ⊕ Fin R ≃ Fin N := finSumFinEquiv.trans (finCongr hdiv)
    rw [← Equiv.sum_comp eN, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · let eQM : Fin Q × Fin M ≃ Fin (Q * M) := finProdFinEquiv
      rw [← Equiv.sum_comp eQM, Fintype.sum_prod_type]
      have hterm : ∀ (q : Fin Q) (m : Fin M),
          h (eS ⟨(eN (Sum.inl (eQM (q, m)))).val % M, Nat.mod_lt _ hM_pos⟩) = h (eS m) := by
        intro q m
        congr 1
        apply congrArg eS
        apply Fin.ext
        have hval : (eN (Sum.inl (eQM (q, m)))).val = m.val + M * q.val := by
          simp [eN, eQM, finProdFinEquiv, Nat.mul_comm]
        change (eN (Sum.inl (eQM (q, m)))).val % M = m.val
        rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact Finset.sum_congr rfl fun t _ ↦ by congr 1
  have hdiff :
      pmfExpect (uniformOfFintype (Fin r → Bool))
          (fun b ↦ h (eS ⟨(eB b).val % M, Nat.mod_lt _ hM_pos⟩)) -
        pmfExpect (uniformOfFintype S) h =
      (((N : ℝ) : ℂ)⁻¹) * ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩) -
        ((R : ℂ) / ((M : ℂ) * (N : ℂ))) * ∑ m : Fin M, h (eS m) := by
    rw [hB_exp, hS_exp, hsplit_sum]
    have hdivC : (Q : ℂ) * (M : ℂ) + (R : ℂ) = (N : ℂ) := by exact_mod_cast hdiv
    have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hN_neC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    push_cast
    field_simp [hM_neC, hN_neC]
    linear_combination (∑ m : Fin M, h (eS m)) * hdivC
  change ‖pmfExpect (uniformOfFintype (Fin r → Bool))
      (fun b ↦ h (eS ⟨(eB b).val % M, Nat.mod_lt _ hM_pos⟩)) -
      pmfExpect (uniformOfFintype S) h‖ ≤ 2 * (M : ℝ) / (2 ^ r : ℝ)
  rw [hdiff]
  have h1 : ‖(((N : ℝ) : ℂ)⁻¹) *
      ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖ ≤ (R : ℝ) / (N : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N),
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    calc ‖∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖
        ≤ ∑ t : Fin R, ‖h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin R, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hh _
      _ = (R : ℝ) := by simp
  have h2 : ‖((R : ℂ) / ((M : ℂ) * (N : ℂ))) * ∑ m : Fin M, h (eS m)‖ ≤
      (R : ℝ) / (N : ℝ) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast]
    have hsum : ‖∑ m : Fin M, h (eS m)‖ ≤ (M : ℝ) := by
      calc ‖∑ m : Fin M, h (eS m)‖
          ≤ ∑ m : Fin M, ‖h (eS m)‖ := norm_sum_le _ _
        _ ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hh _
        _ = (M : ℝ) := by simp
    have hdiv_nonneg : 0 ≤ (R : ℝ) / ((M : ℝ) * (N : ℝ)) := by positivity
    calc (R : ℝ) / ((M : ℝ) * (N : ℝ)) * ‖∑ m : Fin M, h (eS m)‖
        ≤ (R : ℝ) / ((M : ℝ) * (N : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum hdiv_nonneg
      _ = (R : ℝ) / (N : ℝ) := by
          have hM_r : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
          field_simp [hM_r]
  have hR_le : (R : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR_lt.le
  calc ‖_ - _‖
      ≤ ‖(((N : ℝ) : ℂ)⁻¹) *
          ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖ +
        ‖((R : ℂ) / ((M : ℂ) * (N : ℂ))) * ∑ m : Fin M, h (eS m)‖ := norm_sub_le _ _
    _ ≤ (R : ℝ) / (N : ℝ) + (R : ℝ) / (N : ℝ) := add_le_add h1 h2
    _ = 2 * (R : ℝ) / (N : ℝ) := by ring
    _ ≤ 2 * (M : ℝ) / (2 ^ r : ℝ) := by
        push_cast [N]
        gcongr

/-- Explicit existence of a bit-string small-bias generator over any finite field `F`: for
`n ≥ 1` and `0 < δ ≤ 1`, there exists `r : ℕ` with `(2 : ℝ) ^ r ≤ 90 * |F|² * n² / δ³` and a
generator `G : {0, 1}ʳ → Fⁿ` that is `δ`-small-bias. -/
theorem exists_smallBiasGen {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ} (he : e ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (r : ℕ) (G : (Fin r → Bool) → (Fin n → F)),
      (2 : ℝ) ^ r ≤ 90 * (Fintype.card F : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 ∧
      IsSmallBiasGen e G δ := by
  classical
  set q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set B : ℕ := Nat.ceil (2 * (n : ℝ) / δ)
  have hB_ge2 : 2 ≤ B := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2B : (2 : ℝ) ≤ (B : ℝ) := h2.trans (Nat.le_ceil _)
    exact_mod_cast h2B
  set t : ℕ := Nat.clog q (B + 1)
  have ht_pos : 0 < t := Nat.clog_pos (by omega) (by omega)
  have hqt_gt : 2 * (n : ℝ) / δ < (q ^ t : ℕ) := by
    have h1 : B + 1 ≤ q ^ t := Nat.le_pow_clog (by omega) (B + 1)
    have h2 : 2 * (n : ℝ) / δ ≤ (B : ℝ) := Nat.le_ceil _
    have h3 : (B : ℝ) + 1 ≤ ((q ^ t : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hqt_le : ((q ^ t : ℕ) : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) / δ := by
    have hprev : q ^ (t - 1) < B + 1 := Nat.pow_pred_clog_lt_self q (by omega)
    have hprev_le : q ^ (t - 1) ≤ B := by omega
    have hmul : q ^ t ≤ q * B := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq, pow_succ']
      exact Nat.mul_le_mul_left q hprev_le
    have hB_lt : (B : ℝ) < 2 * (n : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hB_le : (B : ℝ) ≤ 3 * (n : ℝ) / δ := by
      linarith [show 2 * (n : ℝ) / δ + (n : ℝ) / δ = 3 * (n : ℝ) / δ by ring]
    have hmulR : ((q ^ t : ℕ) : ℝ) ≤ (q : ℝ) * (B : ℝ) := by exact_mod_cast hmul
    calc ((q ^ t : ℕ) : ℝ)
        ≤ (q : ℝ) * (B : ℝ) := hmulR
      _ ≤ (q : ℝ) * (3 * (n : ℝ) / δ) := mul_le_mul_of_nonneg_left hB_le hq_pos.le
      _ = 3 * (q : ℝ) * (n : ℝ) / δ := by ring
  obtain ⟨K, _, _, _, hK_card⟩ := exists_extension_card_eq_pow F ht_pos
  obtain ⟨φ, hφ⟩ := exists_surjective_linearMap_of_algebra F K
  set M : ℕ := Fintype.card (K × K)
  have hM_eq : M = q ^ (2 * t) := by
    simp only [M, Fintype.card_prod, hK_card, q, two_mul, pow_add]
  have hM_ge4 : 4 ≤ M := by
    rw [hM_eq]
    have h2 : 2 ≤ 2 * t := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge2 2
      _ ≤ q ^ (2 * t) := Nat.pow_le_pow_right (by omega) h2
  have hM_le : (M : ℝ) ≤ 9 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 2 := by
    have hM_sq : (M : ℝ) = ((q ^ t : ℕ) : ℝ) ^ 2 := by
      rw [hM_eq, two_mul, pow_add]
      push_cast
      ring
    rw [hM_sq]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hqt_le 2
    linarith [show (3 * (q : ℝ) * (n : ℝ) / δ) ^ 2 = 9 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 2 by ring]
  set C : ℕ := Nat.ceil (4 * (M : ℝ) / δ)
  have hC_ge2 : 2 ≤ C := by
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
    have h16 : (16 : ℝ) ≤ 4 * (M : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hC16 : (16 : ℝ) ≤ (C : ℝ) := h16.trans (Nat.le_ceil _)
    have hC_nat : 16 ≤ C := by exact_mod_cast hC16
    omega
  set r : ℕ := Nat.clog 2 (C + 1)
  have hr_pos : 0 < r := Nat.clog_pos (by norm_num) (by omega)
  have h2r_gt : 4 * (M : ℝ) / δ < (2 : ℝ) ^ r := by
    have h1 : C + 1 ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) (C + 1)
    have h2 : 4 * (M : ℝ) / δ ≤ (C : ℝ) := Nat.le_ceil _
    have h3 : (C : ℝ) + 1 ≤ (2 : ℝ) ^ r := by exact_mod_cast h1
    linarith
  have h2r_le : (2 : ℝ) ^ r ≤ 90 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 := by
    have hprev : 2 ^ (r - 1) < C + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hprev_le : 2 ^ (r - 1) ≤ C := by omega
    have hmul : 2 ^ r ≤ 2 * C := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq, pow_succ']
      exact Nat.mul_le_mul_left 2 hprev_le
    have hC_lt : (C : ℝ) < 4 * (M : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (M : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
      nlinarith
    have hC_le : (C : ℝ) ≤ 5 * (M : ℝ) / δ := by
      linarith [show 4 * (M : ℝ) / δ + (M : ℝ) / δ = 5 * (M : ℝ) / δ by ring]
    have hmulR : (2 : ℝ) ^ r ≤ 2 * (C : ℝ) := by exact_mod_cast hmul
    have h10 : (2 : ℝ) ^ r ≤ 10 * (M : ℝ) / δ := by
      linarith [show 2 * (5 * (M : ℝ) / δ) = 10 * (M : ℝ) / δ by ring]
    have h10M : 10 * (M : ℝ) / δ ≤ 90 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 := by
      calc 10 * (M : ℝ) / δ
          ≤ 10 * (9 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 2) / δ := by gcongr
        _ = 90 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 := by ring
    exact h10.trans h10M
  let eS : Fin M ≃ K × K := (Fintype.equivFin (K × K)).symm
  let eB : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans
      (finCongr (by simp [Fintype.card_bool]))
  let G : (Fin r → Bool) → (Fin n → F) :=
    fun b ↦ fieldPoweringGen φ n (eS ⟨(eB b).val % M, Nat.mod_lt _ Fintype.card_pos⟩)
  refine ⟨r, G, h2r_le, ?_⟩
  rw [isSmallBiasGen_iff, isSmallBiasDist_iff]
  intro a
  rw [isPseudorandomAgainst_iff, pmfExpect_map]
  have hround :
      ‖pmfExpect (uniformOfFintype (Fin r → Bool))
            (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
          pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ ≤
        2 * (M : ℝ) / (2 ^ r : ℝ) :=
    norm_mod_round_expect_sub_le r eS eB
      (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))
      (fun s ↦ (norm_addChar_eq_one e _).le)
  have hround_lt : 2 * (M : ℝ) / (2 ^ r : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul : 4 * (M : ℝ) < (2 : ℝ) ^ r * δ := by
      have := (div_lt_iff₀ hδ0).mp h2r_gt
      linarith
    linarith
  have hpow_lt : ((n - 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) < δ / 2 := by
    have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    rw [div_lt_div_iff₀ hK_pos (by norm_num)]
    have hK_eq : (Fintype.card K : ℝ) = ((q ^ t : ℕ) : ℝ) := by exact_mod_cast hK_card
    rw [hK_eq]
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hgt : 2 * (n : ℝ) < ((q ^ t : ℕ) : ℝ) * δ := (div_lt_iff₀ hδ0).mp hqt_gt
    nlinarith
  have hpow_dist :
      ‖pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a))) -
          pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x (linearPoly a)))‖ < δ / 2 := by
    have hsb := isSmallBiasDist_fieldPoweringGen he hφ (n := n) (half_pos hδ0) hpow_lt
    have ha' := (isSmallBiasDist_iff ..).mp hsb a
    rwa [isPseudorandomAgainst_iff, pmfExpect_map] at ha'
  have htri :
      ‖pmfExpect (uniformOfFintype (Fin r → Bool))
            (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
          pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x (linearPoly a)))‖ ≤
        ‖pmfExpect (uniformOfFintype (Fin r → Bool))
            (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
          pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ +
        ‖pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a))) -
          pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x (linearPoly a)))‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le
        (pmfExpect (uniformOfFintype (Fin r → Bool))
            (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
          pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a))))
        (pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a))) -
          pmfExpect (uniformOfFintype (Fin n → F))
            (fun x ↦ e (MvPolynomial.eval x (linearPoly a))))
  linarith

end PoweringGenerator

end CslibFrontier.Probability.SmallBias.FiniteField
