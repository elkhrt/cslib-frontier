module

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.Cube
public import CslibFrontier.Computability.Communication.NOF.TwoParty
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-party box norm and product-distribution correlation bounds

The two-party box norm (Gowers `U^2`-type / rectangle norm) of a Boolean function `f : X → Y → Bool`
under product distributions `μ` on `X` and `ρ` on `Y` is
`R_2^{μ, ρ}(f) = ∑_{x₀, x₁, y₀, y₁} μ(x₀) μ(x₁) ρ(y₀) ρ(y₁) ∏_{a,b} signVal (f x_a y_b)`.
Expanding over `(y₀, y₁)` shows that `R_2^{μ, ρ}(f)` equals the expected squared signed correlation
of `f(x₀, ·)` and `f(x₁, ·)` under `ρ`, so it lies in `[0, 1]`.

Two applications of Cauchy–Schwarz bound the fourth power of the product-distribution discrepancy by
`R_2^{μ, ρ}(f)`, yielding the correlation bound for deterministic and public-coin two-party
protocols. Under the uniform distribution on finite types, `R_2` coincides with the two-player
number-on-forehead cube expectation, is deterministically at least `max(|X|⁻¹, |Y|⁻¹)` for every
Boolean function, and has exact expectation `|X|⁻¹ + |Y|⁻¹ - (|X| |Y|)⁻¹` over a uniformly random
Boolean function.

## Main definitions

* `CslibFrontier.Computability.Communication.productPMF`: independent product of two discrete
  distributions.
* `CslibFrontier.Computability.Communication.signCorr`: signed correlation of two Boolean functions
  under a discrete distribution.
* `CslibFrontier.Computability.Communication.twoPartyBoxNorm`: weighted two-party box norm
  `R_2^{μ, ρ}(f)`.

## Main results

* `CslibFrontier.Computability.Communication.twoPartyBoxNorm_eq_sum_sq_signCorr`: expresses the box
  norm as the expected squared correlation between two independent rows.
* `CslibFrontier.Computability.Communication.discrepancy_productPMF_pow_four_le`:
  `discrepancy (productPMF μ ρ) f ^ 4 ≤ twoPartyBoxNorm μ ρ f`.
* `CslibFrontier.Computability.Communication.abs_corr_protocol_le`: deterministic protocols of depth
  `c` have signed correlation at most `2 ^ c * (twoPartyBoxNorm μ ρ f) ^ (1 / 4)`.
* `CslibFrontier.Computability.Communication.two_mul_gamma_pow_four_le_of_publicCoin`: public-coin
  protocols of depth `c` and error `1 / 2 - γ` satisfy
  `(2 * γ) ^ 4 ≤ (2 ^ c) ^ 4 * twoPartyBoxNorm μ ρ f`.
* `CslibFrontier.Computability.Communication.twoPartyBoxNorm_uniform_eq_cubeExpectation`: agreement
  with `Cslib.Communication.NOF.cubeExpectation` for `Fin 2`.
* `CslibFrontier.Computability.Communication.inv_card_le_twoPartyBoxNorm_uniform`: every Boolean
  function satisfies `|X|⁻¹ ≤ R_2(f)`.
* `CslibFrontier.Computability.Communication.expect_twoPartyBoxNorm_uniform`: exact uniform
  expectation `|X|⁻¹ + |Y|⁻¹ - (|X| |Y|)⁻¹`.
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

section Basic

variable {X Y : Type*}

/-- The independent product distribution of two discrete distributions `μ` and `ρ`. -/
noncomputable def productPMF (μ : PMF X) (ρ : PMF Y) : PMF (X × Y) :=
  μ.bind fun x => ρ.map fun y => (x, y)

/-- Point mass of the product distribution `productPMF μ ρ`. -/
@[simp]
theorem productPMF_apply (μ : PMF X) (ρ : PMF Y) (p : X × Y) :
    productPMF μ ρ p = μ p.1 * ρ p.2 := by
  classical
  simp only [productPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single p.1]
  · rw [tsum_eq_single p.2]
    · simp
    · intro y hy
      have hne : p ≠ (p.1, y) := fun h => hy (congrArg Prod.snd h).symm
      simp [hne]
  · intro x hx
    simp only [mul_eq_zero, tsum_eq_zero_iff]
    right
    intro y
    have hne : p ≠ (x, y) := fun h => hx (congrArg Prod.fst h).symm
    simp [hne]

/-- Real-valued point mass of `productPMF μ ρ`. -/
theorem productPMF_apply_toReal (μ : PMF X) (ρ : PMF Y) (x : X) (y : Y) :
    (productPMF μ ρ (x, y)).toReal = (μ x).toReal * (ρ y).toReal := by
  rw [productPMF_apply, ENNReal.toReal_mul]

/-- The product of two uniform distributions on nonempty finite types is uniform on the product. -/
theorem productPMF_uniformOfFintype [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    productPMF (PMF.uniformOfFintype X) (PMF.uniformOfFintype Y) =
      PMF.uniformOfFintype (X × Y) := by
  ext ⟨x, y⟩
  simp [Fintype.card_prod, ENNReal.mul_inv]

/-- Signed correlation `∑ y, ρ(y) * signVal (g₁ y) * signVal (g₂ y)` of two Boolean functions
under a distribution `ρ`. -/
noncomputable def signCorr [Fintype Y] (ρ : PMF Y) (g₁ g₂ : Y → Bool) : ℝ :=
  ∑ y, (ρ y).toReal * signVal (g₁ y) * signVal (g₂ y)

/-- Symmetry of signed correlation. -/
theorem signCorr_comm [Fintype Y] (ρ : PMF Y) (g₁ g₂ : Y → Bool) :
    signCorr ρ g₁ g₂ = signCorr ρ g₂ g₁ := by
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- A Boolean function has signed correlation `1` with itself. -/
@[simp]
theorem signCorr_self [Fintype Y] (ρ : PMF Y) (g : Y → Bool) :
    signCorr ρ g g = 1 := by
  unfold signCorr
  have h : ∀ y : Y, (ρ y).toReal * signVal (g y) * signVal (g y) = (ρ y).toReal := fun y => by
    rw [mul_assoc, signVal_mul_self, mul_one]
  simp_rw [h]
  exact Cslib.Probability.PMF.sum_toReal ρ

/-- Signed correlation has absolute value at most `1`. -/
theorem abs_signCorr_le_one [Fintype Y] (ρ : PMF Y) (g₁ g₂ : Y → Bool) :
    |signCorr ρ g₁ g₂| ≤ 1 := by
  calc |signCorr ρ g₁ g₂|
      ≤ ∑ y, |(ρ y).toReal * signVal (g₁ y) * signVal (g₂ y)| := abs_sum_le_sum_abs _ _
    _ = ∑ y, (ρ y).toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
          abs_of_nonneg ENNReal.toReal_nonneg]
    _ = 1 := Cslib.Probability.PMF.sum_toReal ρ

/-- Signed correlation in terms of agreement probability:
`signCorr ρ g₁ g₂ = 2 * Pr_{y ~ ρ}[g₁ y = g₂ y] - 1`. -/
theorem signCorr_eq_two_mul_agree_sub_one [Fintype Y] (ρ : PMF Y) (g₁ g₂ : Y → Bool) :
    signCorr ρ g₁ g₂ = 2 * (ρ.toOuterMeasure {y | g₁ y = g₂ y}).toReal - 1 := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Cslib.Probability.PMF.sum_toReal ρ,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, signVal_mul_signVal]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- The weighted two-party box norm `R_2^{μ, ρ}(f)` of `f : X → Y → Bool` under product
distributions `μ` and `ρ`. -/
noncomputable def twoPartyBoxNorm [Fintype X] [Fintype Y]
    (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool) : ℝ :=
  ∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁,
    (μ x₀).toReal * (μ x₁).toReal * (ρ y₀).toReal * (ρ y₁).toReal *
      (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁))

/-- The two-party box norm equals the expected squared signed correlation between two
independently drawn rows of `f`. -/
theorem twoPartyBoxNorm_eq_sum_sq_signCorr [Fintype X] [Fintype Y]
    (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool) :
    twoPartyBoxNorm μ ρ f =
      ∑ x₀, ∑ x₁, (μ x₀).toReal * (μ x₁).toReal * (signCorr ρ (f x₀) (f x₁)) ^ 2 := by
  unfold twoPartyBoxNorm signCorr
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  ring

/-- The two-party box norm is symmetric under exchanging the two players. -/
theorem twoPartyBoxNorm_symm [Fintype X] [Fintype Y]
    (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool) :
    twoPartyBoxNorm μ ρ f = twoPartyBoxNorm ρ μ (fun y x => f x y) := by
  unfold twoPartyBoxNorm
  calc
    ∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁,
        (μ x₀).toReal * (μ x₁).toReal * (ρ y₀).toReal * (ρ y₁).toReal *
          (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁))
      = ∑ x₀, ∑ y₀, ∑ x₁, ∑ y₁,
          (μ x₀).toReal * (μ x₁).toReal * (ρ y₀).toReal * (ρ y₁).toReal *
            (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y₀, ∑ x₀, ∑ x₁, ∑ y₁,
          (μ x₀).toReal * (μ x₁).toReal * (ρ y₀).toReal * (ρ y₁).toReal *
            (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁)) :=
        Finset.sum_comm
    _ = ∑ y₀, ∑ x₀, ∑ y₁, ∑ x₁,
          (μ x₀).toReal * (μ x₁).toReal * (ρ y₀).toReal * (ρ y₁).toReal *
            (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y₀, ∑ y₁, ∑ x₀, ∑ x₁,
          (μ x₀).toReal * (μ x₁).toReal * (ρ y₀).toReal * (ρ y₁).toReal *
            (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₁ _ =>
          Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        ring

/-- The two-party box norm is always nonnegative. -/
theorem twoPartyBoxNorm_nonneg [Fintype X] [Fintype Y]
    (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool) :
    0 ≤ twoPartyBoxNorm μ ρ f := by
  rw [twoPartyBoxNorm_eq_sum_sq_signCorr]
  refine Finset.sum_nonneg fun x₀ _ => Finset.sum_nonneg fun x₁ _ => ?_
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)

/-- The two-party box norm is at most `1`. -/
theorem twoPartyBoxNorm_le_one [Fintype X] [Fintype Y]
    (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool) :
    twoPartyBoxNorm μ ρ f ≤ 1 := by
  rw [twoPartyBoxNorm_eq_sum_sq_signCorr]
  calc
    ∑ x₀, ∑ x₁, (μ x₀).toReal * (μ x₁).toReal * (signCorr ρ (f x₀) (f x₁)) ^ 2
      ≤ ∑ x₀, ∑ x₁, (μ x₀).toReal * (μ x₁).toReal * 1 := by
        refine Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun x₁ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have h := abs_signCorr_le_one ρ (f x₀) (f x₁)
        rw [← sq_abs]
        nlinarith [abs_nonneg (signCorr ρ (f x₀) (f x₁))]
    _ = (∑ x₀, (μ x₀).toReal) * (∑ x₁, (μ x₁).toReal) := by
        simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 1 := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]

end Basic

section DiscrepancyBound

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Weighted Cauchy–Schwarz over a finite set with nonnegative weights summing to at most `1`. -/
private theorem sq_sum_mul_le_sum_mul_sq {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ ∑ i ∈ s, w i * (a i) ^ 2 := by
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i)) ^ 2 ≤
      (∑ i ∈ s, (Real.sqrt (w i)) ^ 2) * ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * a i)
  have hL : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hW : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hR : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hL, hW, hR] at h1
  have hRnn : 0 ≤ ∑ i ∈ s, w i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  exact h1.trans (mul_le_of_le_one_left hRnn hsum)

/-- Signed rectangle sum under a product distribution has fourth power at most the box norm. -/
theorem abs_sum_rectangle_pow_four_le (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) :
    |∑ x ∈ A, ∑ y ∈ B, (productPMF μ ρ (x, y)).toReal * signVal (f x y)| ^ 4 ≤
      twoPartyBoxNorm μ ρ f := by
  have hsumA : ∑ x ∈ A, (μ x).toReal ≤ 1 := by
    calc ∑ x ∈ A, (μ x).toReal ≤ ∑ x : X, (μ x).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal μ
  have hsumB : ∑ y ∈ B, (ρ y).toReal ≤ 1 := by
    calc ∑ y ∈ B, (ρ y).toReal ≤ ∑ y : Y, (ρ y).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal ρ
  set S : ℝ := ∑ x ∈ A, ∑ y ∈ B, (productPMF μ ρ (x, y)).toReal * signVal (f x y)
  have hS_eq : S = ∑ x ∈ A, (μ x).toReal * ∑ y ∈ B, (ρ y).toReal * signVal (f x y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [productPMF_apply_toReal, mul_assoc]
  have hstep1 : S ^ 2 ≤
      ∑ y₀ ∈ B, ∑ y₁ ∈ B, (ρ y₀).toReal * (ρ y₁).toReal *
        (∑ x : X, (μ x).toReal * signVal (f x y₀) * signVal (f x y₁)) := by
    have hcs1 := sq_sum_mul_le_sum_mul_sq A (fun x => (μ x).toReal)
      (fun x => ∑ y ∈ B, (ρ y).toReal * signVal (f x y))
      (fun _ _ => ENNReal.toReal_nonneg) hsumA
    rw [← hS_eq] at hcs1
    have hle : ∑ x ∈ A, (μ x).toReal * (∑ y ∈ B, (ρ y).toReal * signVal (f x y)) ^ 2 ≤
        ∑ x : X, (μ x).toReal * (∑ y ∈ B, (ρ y).toReal * signVal (f x y)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    refine (hcs1.trans hle).trans_eq ?_
    calc
      ∑ x : X, (μ x).toReal * (∑ y ∈ B, (ρ y).toReal * signVal (f x y)) ^ 2
        = ∑ x : X, ∑ y₀ ∈ B, ∑ y₁ ∈ B,
            (ρ y₀).toReal * (ρ y₁).toReal *
              ((μ x).toReal * signVal (f x y₀) * signVal (f x y₁)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          ring
      _ = ∑ y₀ ∈ B, ∑ x : X, ∑ y₁ ∈ B,
            (ρ y₀).toReal * (ρ y₁).toReal *
              ((μ x).toReal * signVal (f x y₀) * signVal (f x y₁)) := Finset.sum_comm
      _ = ∑ y₀ ∈ B, ∑ y₁ ∈ B, ∑ x : X,
            (ρ y₀).toReal * (ρ y₁).toReal *
              ((μ x).toReal * signVal (f x y₀) * signVal (f x y₁)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₁ _ => ?_
          rw [← Finset.mul_sum]
  have hsumBB : ∑ p ∈ B ×ˢ B, (ρ p.1).toReal * (ρ p.2).toReal ≤ 1 := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    nlinarith [Finset.sum_nonneg (s := B) (f := fun y => (ρ y).toReal)
      (fun _ _ => ENNReal.toReal_nonneg)]
  have hstep2 : (∑ y₀ ∈ B, ∑ y₁ ∈ B, (ρ y₀).toReal * (ρ y₁).toReal *
        (∑ x : X, (μ x).toReal * signVal (f x y₀) * signVal (f x y₁))) ^ 2 ≤
      twoPartyBoxNorm μ ρ f := by
    rw [← Finset.sum_product (s := B) (t := B)
      (f := fun p : Y × Y => (ρ p.1).toReal * (ρ p.2).toReal *
        (∑ x : X, (μ x).toReal * signVal (f x p.1) * signVal (f x p.2)))]
    have hcs2 := sq_sum_mul_le_sum_mul_sq (B ×ˢ B)
      (fun p => (ρ p.1).toReal * (ρ p.2).toReal)
      (fun p => ∑ x : X, (μ x).toReal * signVal (f x p.1) * signVal (f x p.2))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hsumBB
    refine hcs2.trans ?_
    have hle2 : ∑ p ∈ B ×ˢ B, (ρ p.1).toReal * (ρ p.2).toReal *
          (∑ x : X, (μ x).toReal * signVal (f x p.1) * signVal (f x p.2)) ^ 2 ≤
        ∑ p : Y × Y, (ρ p.1).toReal * (ρ p.2).toReal *
          (∑ x : X, (μ x).toReal * signVal (f x p.1) * signVal (f x p.2)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ =>
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)
    refine hle2.trans_eq ?_
    rw [Fintype.sum_prod_type, twoPartyBoxNorm_symm, twoPartyBoxNorm_eq_sum_sq_signCorr]
    rfl
  calc |S| ^ 4 = (S ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    _ ≤ (∑ y₀ ∈ B, ∑ y₁ ∈ B, (ρ y₀).toReal * (ρ y₁).toReal *
          (∑ x : X, (μ x).toReal * signVal (f x y₀) * signVal (f x y₁))) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg S) hstep1 2
    _ ≤ twoPartyBoxNorm μ ρ f := hstep2

/-- **Product-distribution box-norm discrepancy bound**:
`discrepancy (productPMF μ ρ) f ^ 4 ≤ twoPartyBoxNorm μ ρ f`. -/
theorem discrepancy_productPMF_pow_four_le (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool) :
    discrepancy (productPMF μ ρ) f ^ 4 ≤ twoPartyBoxNorm μ ρ f := by
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy (productPMF μ ρ) f
  rw [← hAB]
  exact abs_sum_rectangle_pow_four_le μ ρ f A B

/-- **Correlation bound (fourth-power form)**: every deterministic protocol `p` of depth at most `c`
has signed correlation under `μ × ρ` bounded by `2 ^ c * (twoPartyBoxNorm μ ρ f) ^ (1 / 4)`. -/
theorem abs_corr_protocol_pow_four_le (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool)
    (p : Protocol X Y Bool) {c : ℕ} (hc : p.depth ≤ c) :
    |∑ x, ∑ y, (productPMF μ ρ (x, y)).toReal * signVal (f x y) * signVal (p.run x y)| ^ 4 ≤
      ((2 : ℝ) ^ c) ^ 4 * twoPartyBoxNorm μ ρ f := by
  have hdisc := p.abs_sum_mul_signVal_le (productPMF μ ρ) f
  have hleaves : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ c := by
    have h1 : p.leafCount ≤ 2 ^ c :=
      p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) hc)
    exact_mod_cast h1
  have hle : |∑ x, ∑ y, (productPMF μ ρ (x, y)).toReal * signVal (f x y) *
        signVal (p.run x y)| ≤ (2 : ℝ) ^ c * discrepancy (productPMF μ ρ) f :=
    hdisc.trans (mul_le_mul_of_nonneg_right hleaves discrepancy_nonneg)
  calc
    |∑ x, ∑ y, (productPMF μ ρ (x, y)).toReal * signVal (f x y) * signVal (p.run x y)| ^ 4
      ≤ ((2 : ℝ) ^ c * discrepancy (productPMF μ ρ) f) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 4
    _ = ((2 : ℝ) ^ c) ^ 4 * discrepancy (productPMF μ ρ) f ^ 4 := mul_pow _ _ 4
    _ ≤ ((2 : ℝ) ^ c) ^ 4 * twoPartyBoxNorm μ ρ f :=
        mul_le_mul_of_nonneg_left (discrepancy_productPMF_pow_four_le μ ρ f) (by positivity)

/-- **Correlation bound (quarter-root form)**: every deterministic protocol `p` of depth at most
`c` has signed correlation under `μ × ρ` at most `2 ^ c * (twoPartyBoxNorm μ ρ f) ^ (1 / 4)`. -/
theorem abs_corr_protocol_le (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool)
    (p : Protocol X Y Bool) {c : ℕ} (hc : p.depth ≤ c) :
    |∑ x, ∑ y, (productPMF μ ρ (x, y)).toReal * signVal (f x y) * signVal (p.run x y)| ≤
      (2 : ℝ) ^ c * (twoPartyBoxNorm μ ρ f) ^ ((1 : ℝ) / 4) := by
  have h4 := abs_corr_protocol_pow_four_le μ ρ f p hc
  have hnn : 0 ≤ twoPartyBoxNorm μ ρ f := twoPartyBoxNorm_nonneg μ ρ f
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ c * (twoPartyBoxNorm μ ρ f) ^ ((1 : ℝ) / 4) := by positivity
  have hrhs_pow : ((2 : ℝ) ^ c * (twoPartyBoxNorm μ ρ f) ^ ((1 : ℝ) / 4)) ^ 4 =
      ((2 : ℝ) ^ c) ^ 4 * twoPartyBoxNorm μ ρ f := by
    rw [mul_pow, ← Real.rpow_natCast ((twoPartyBoxNorm μ ρ f) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul hnn]
    norm_num
  have hle4 : |∑ x, ∑ y, (productPMF μ ρ (x, y)).toReal * signVal (f x y) *
      signVal (p.run x y)| ^ 4 ≤
      ((2 : ℝ) ^ c * (twoPartyBoxNorm μ ρ f) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [hrhs_pow]
    exact h4
  exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hrhs_nn hle4

/-- **Distributional protocol lower bound on the box norm**: if a deterministic protocol of depth
at most `c` computes `f` under `μ × ρ` with error at most `1 / 2 - γ` (`γ ≥ 0`), then
`(2 * γ) ^ 4 ≤ (2 ^ c) ^ 4 * twoPartyBoxNorm μ ρ f`. -/
theorem two_mul_gamma_pow_four_le_of_protocol (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool)
    (p : Protocol X Y Bool) {c : ℕ} {γ : ℝ} (hc : p.depth ≤ c) (hγ : 0 ≤ γ)
    (hp : p.distributionalError (productPMF μ ρ) (fun x y b => f x y = b) ≤ 1 / 2 - γ) :
    (2 * γ) ^ 4 ≤ ((2 : ℝ) ^ c) ^ 4 * twoPartyBoxNorm μ ρ f := by
  have hcorr := abs_corr_protocol_pow_four_le μ ρ f p hc
  rw [p.sum_mul_signVal_eq] at hcorr
  have h1 : 2 * γ ≤ |1 - 2 * p.distributionalError (productPMF μ ρ) (fun x y b => f x y = b)| :=
    le_trans (by linarith) (le_abs_self _)
  exact (pow_le_pow_left₀ (by linarith) h1 4).trans hcorr

/-- **Public-coin lower bound on the box norm**: if a public-coin protocol of depth at most `c`
computes `f` on every input with error at most `1 / 2 - γ` (`γ ≥ 0`), then for EVERY product
distribution `μ × ρ`, `(2 * γ) ^ 4 ≤ (2 ^ c) ^ 4 * twoPartyBoxNorm μ ρ f`. -/
theorem two_mul_gamma_pow_four_le_of_publicCoin (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool)
    {π : PublicCoin X Y Bool} {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hπ : π.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ)
    (hc : π.depth ≤ c) :
    (2 * γ) ^ 4 ≤ ((2 : ℝ) ^ c) ^ 4 * twoPartyBoxNorm μ ρ f := by
  obtain ⟨p, hp, herr⟩ := hπ.exists_distributionalError_le (productPMF μ ρ)
    fun _ _ => ⟨trivial, trivial⟩
  have hd : p.depth ≤ c := mod_cast (PublicCoin.depth_le_depth hp).trans hc
  exact two_mul_gamma_pow_four_le_of_protocol μ ρ f p hd hγ herr

/-- Public-coin communication complexity version of the box-norm lower bound. -/
theorem two_mul_gamma_pow_four_le_of_ecomplexity (μ : PMF X) (ρ : PMF Y) (f : X → Y → Bool)
    {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    (2 * γ) ^ 4 ≤ ((2 : ℝ) ^ c) ^ 4 * twoPartyBoxNorm μ ρ f := by
  obtain ⟨π, hπ, hc⟩ := PublicCoin.ecomplexity_le_iff.mp h
  exact two_mul_gamma_pow_four_le_of_publicCoin μ ρ f hγ hπ hc

end DiscrepancyBound

section UniformProperties

universe u

/-- Two-player input family `Fin.cases X (fun _ => Y)` indexed by `Fin 2` for interfacing with
`Cslib.Communication.NOF`. -/
@[expose] def twoPartyFamily (X Y : Type u) : Fin 2 → Type u :=
  Fin.cases X (fun _ => Y)

instance instFintypeTwoPartyFamily {X Y : Type u} [Fintype X] [Fintype Y] (i : Fin 2) :
    Fintype (twoPartyFamily X Y i) :=
  Fin.cases (motive := fun i => Fintype (twoPartyFamily X Y i)) ‹Fintype X› (fun _ => ‹Fintype Y›) i

/-- Under uniform distributions on `X` and `Y`, the two-party box norm equals the two-player
number-on-forehead cube expectation `Cslib.Communication.NOF.cubeExpectation`. -/
theorem twoPartyBoxNorm_uniform_eq_cubeExpectation {X Y : Type u} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    twoPartyBoxNorm (PMF.uniformOfFintype X) (PMF.uniformOfFintype Y) f =
      NOF.cubeExpectation (X := twoPartyFamily X Y) (fun v => f (v 0) (v 1)) := by
  let e : (∀ i, twoPartyFamily X Y i) ≃ X × Y :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => Fin.cases (motive := twoPartyFamily X Y) p.1 (fun _ => p.2)
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hcard : (Fintype.card (∀ i, twoPartyFamily X Y i) : ℝ) =
      Fintype.card X * Fintype.card Y := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  rw [NOF.cubeExpectation]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [Finset.sum_div]
  simp_rw [div_div]
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [twoPartyBoxNorm]
  have hpiece (S : Finset (Fin 2)) (a c : X) (b d : Y) :
      signVal (f ((S.piecewise (e.symm (c, d)) (e.symm (a, b))) 0)
        ((S.piecewise (e.symm (c, d)) (e.symm (a, b))) 1)) =
      signVal (f (if (0 : Fin 2) ∈ S then c else a) (if (1 : Fin 2) ∈ S then d else b)) := by
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp only [Finset.piecewise, h0, h1, ↓reduceIte] <;> rfl
  have h1 : ∀ (a : X) (b : Y) (c : X) (d : Y),
      (∏ S : Finset (Fin 2), signVal (f ((S.piecewise (e.symm (c, d)) (e.symm (a, b))) 0)
        ((S.piecewise (e.symm (c, d)) (e.symm (a, b))) 1))) =
      signVal (f a b) * signVal (f a d) * signVal (f c b) * signVal (f c d) := by
    intro a b c d
    have hcongr :
        (∏ S : Finset (Fin 2), signVal (f ((S.piecewise (e.symm (c, d)) (e.symm (a, b))) 0)
          ((S.piecewise (e.symm (c, d)) (e.symm (a, b))) 1))) =
        ∏ S : Finset (Fin 2),
          signVal (f (if (0 : Fin 2) ∈ S then c else a) (if (1 : Fin 2) ∈ S then d else b)) :=
      Finset.prod_congr rfl fun S _ => hpiece S a c b d
    rw [hcongr]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {1}, {0}, {0, 1}} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    have h0e : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
    have h1e : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
    have h01' : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have h11' : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
    have h00' : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have h10' : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have h0a : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    have h1a : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    simp only [h0e, h1e, h01', h11', h00', h10', h0a, h1a, ↓reduceIte]
    ring
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁,
        ((PMF.uniformOfFintype X x₀).toReal * (PMF.uniformOfFintype X x₁).toReal *
          (PMF.uniformOfFintype Y y₀).toReal * (PMF.uniformOfFintype Y y₁).toReal *
          (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁)))
      = ∑ x₀, ∑ y₀, ∑ x₁, ∑ y₁,
          ((PMF.uniformOfFintype X x₀).toReal * (PMF.uniformOfFintype X x₁).toReal *
            (PMF.uniformOfFintype Y y₀).toReal * (PMF.uniformOfFintype Y y₁).toReal *
            (signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
          signVal (f a b) * signVal (f a d) * signVal (f c b) * signVal (f c d) /
            ((Fintype.card (∀ i, twoPartyFamily X Y i) : ℝ) *
              Fintype.card (∀ i, twoPartyFamily X Y i)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
        field_simp
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [h1 a b c d]

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Every Boolean function on `X × Y` has uniform two-party box norm at least `|X|⁻¹`. -/
theorem inv_card_le_twoPartyBoxNorm_uniform (f : X → Y → Bool) :
    (Fintype.card X : ℝ)⁻¹ ≤
      twoPartyBoxNorm (PMF.uniformOfFintype X) (PMF.uniformOfFintype Y) f := by
  rw [twoPartyBoxNorm_eq_sum_sq_signCorr]
  have hdiag : ∑ x₀ : X, (PMF.uniformOfFintype X x₀).toReal *
      (PMF.uniformOfFintype X x₀).toReal *
      (signCorr (PMF.uniformOfFintype Y) (f x₀) (f x₀)) ^ 2 ≤
      ∑ x₀ : X, ∑ x₁ : X, (PMF.uniformOfFintype X x₀).toReal *
        (PMF.uniformOfFintype X x₁).toReal *
        (signCorr (PMF.uniformOfFintype Y) (f x₀) (f x₁)) ^ 2 := by
    refine Finset.sum_le_sum fun x₀ _ => ?_
    exact Finset.single_le_sum
      (f := fun x₁ => (PMF.uniformOfFintype X x₀).toReal *
        (PMF.uniformOfFintype X x₁).toReal *
        (signCorr (PMF.uniformOfFintype Y) (f x₀) (f x₁)) ^ 2)
      (fun _ _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sq_nonneg _))
      (Finset.mem_univ x₀)
  refine le_trans ?_ hdiag
  simp only [signCorr_self, one_pow, mul_one, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hXpos : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  rfl

/-- Exact average of the uniform two-party box norm over all Boolean functions `f : X → Y → Bool`:
`𝔼_f [R_2(f)] = |X|⁻¹ + |Y|⁻¹ - (|X| * |Y|)⁻¹`. -/
theorem expect_twoPartyBoxNorm_uniform [DecidableEq X] [DecidableEq Y] :
    𝔼 f : X → Y → Bool,
      twoPartyBoxNorm (PMF.uniformOfFintype X) (PMF.uniformOfFintype Y) f =
      (Fintype.card X : ℝ)⁻¹ + (Fintype.card Y : ℝ)⁻¹ -
        ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ := by
  have hXpos : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hYpos : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcorner (x₀ x₁ : X) (y₀ y₁ : Y) :
      𝔼 f : X → Y → Bool,
        signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁) =
        if x₀ = x₁ ∨ y₀ = y₁ then (1 : ℝ) else 0 := by
    by_cases h : x₀ = x₁ ∨ y₀ = y₁
    · simp only [h, ↓reduceIte]
      have h1 : ∀ f : X → Y → Bool,
          signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₁ y₀) * signVal (f x₁ y₁) = 1 := by
        intro f
        rcases h with rfl | rfl
        · calc signVal (f x₀ y₀) * signVal (f x₀ y₁) * signVal (f x₀ y₀) * signVal (f x₀ y₁)
              = (signVal (f x₀ y₀) * signVal (f x₀ y₀)) *
                (signVal (f x₀ y₁) * signVal (f x₀ y₁)) := by ring
            _ = 1 := by rw [signVal_mul_self, signVal_mul_self, one_mul]
        · calc signVal (f x₀ y₀) * signVal (f x₀ y₀) * signVal (f x₁ y₀) * signVal (f x₁ y₀)
              = (signVal (f x₀ y₀) * signVal (f x₀ y₀)) *
                (signVal (f x₁ y₀) * signVal (f x₁ y₀)) := by ring
            _ = 1 := by rw [signVal_mul_self, signVal_mul_self, one_mul]
      simp [h1]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨hx, hy⟩ := h
      let flip : (X → Y → Bool) → (X → Y → Bool) := fun f x y =>
        if x = x₀ ∧ y = y₀ then !f x y else f x y
      have hinv : Function.Involutive flip := fun f => by
        funext x y
        dsimp only [flip]
        split_ifs with hxy <;> simp
      have hneg : ∀ f : X → Y → Bool,
          signVal (flip f x₀ y₀) * signVal (flip f x₀ y₁) *
            signVal (flip f x₁ y₀) * signVal (flip f x₁ y₁) =
          -(signVal (f x₀ y₀) * signVal (f x₀ y₁) *
            signVal (f x₁ y₀) * signVal (f x₁ y₁)) := fun f => by
        have h00 : flip f x₀ y₀ = !f x₀ y₀ := by simp [flip]
        have h01 : flip f x₀ y₁ = f x₀ y₁ := by simp [flip, hy.symm]
        have h10 : flip f x₁ y₀ = f x₁ y₀ := by simp [flip, hx.symm]
        have h11 : flip f x₁ y₁ = f x₁ y₁ := by simp [flip, hx.symm]
        rw [h00, h01, h10, h11, signVal_not]
        ring
      have heq := Fintype.expect_equiv hinv.toPerm
        (fun f => signVal (flip f x₀ y₀) * signVal (flip f x₀ y₁) *
          signVal (flip f x₁ y₀) * signVal (flip f x₁ y₁))
        (fun f => signVal (f x₀ y₀) * signVal (f x₀ y₁) *
          signVal (f x₁ y₀) * signVal (f x₁ y₁))
        (fun _ => rfl)
      simp_rw [hneg] at heq
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Finset.sum_neg_distrib, neg_div] at heq
      rw [Fintype.expect_eq_sum_div_card]
      linarith
  unfold twoPartyBoxNorm
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
  simp_rw [hcorner]
  have hcount : ∑ x₀ : X, ∑ x₁ : X, ∑ y₀ : Y, ∑ y₁ : Y,
      (if x₀ = x₁ ∨ y₀ = y₁ then (1 : ℝ) else 0) =
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ^ 2 +
        (Fintype.card X : ℝ) ^ 2 * Fintype.card Y -
        (Fintype.card X : ℝ) * Fintype.card Y := by
    have hpt (x₀ x₁ : X) (y₀ y₁ : Y) :
        (if x₀ = x₁ ∨ y₀ = y₁ then (1 : ℝ) else 0) =
          (if x₀ = x₁ then 1 else 0) + (if y₀ = y₁ then 1 else 0) -
            (if x₀ = x₁ then 1 else 0) * (if y₀ = y₁ then 1 else 0) := by
      by_cases hx : x₀ = x₁ <;> by_cases hy : y₀ = y₁ <;> simp [hx, hy]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    ring
  calc
    ∑ x₀ : X, ∑ x₁ : X, ∑ y₀ : Y, ∑ y₁ : Y,
        ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
          (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
          if x₀ = x₁ ∨ y₀ = y₁ then (1 : ℝ) else 0)
      = ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
          (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
        ∑ x₀ : X, ∑ x₁ : X, ∑ y₀ : Y, ∑ y₁ : Y,
          (if x₀ = x₁ ∨ y₀ = y₁ then (1 : ℝ) else 0) := by
        simp_rw [← Finset.mul_sum]
    _ = ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
          (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ^ 2 +
          (Fintype.card X : ℝ) ^ 2 * Fintype.card Y -
          (Fintype.card X : ℝ) * Fintype.card Y) := by rw [hcount]
    _ = (Fintype.card X : ℝ)⁻¹ + (Fintype.card Y : ℝ)⁻¹ -
          ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ := by
        field_simp

end UniformProperties

end CslibFrontier.Computability.Communication
