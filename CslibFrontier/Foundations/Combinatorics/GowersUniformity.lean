module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gowers `U³` Uniformity Norm and the Generalized von Neumann Inequality

This module defines the multiplicative derivative and the Gowers `U³` uniformity norm on finite
additive abelian groups and proves the generalized von Neumann inequality controlling four-term
arithmetic progressions under standard Lean axioms.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.mulDeriv`: the real multiplicative derivative
  `(Δ_b g)(a) = g(a + b) * g(a)`.
* `CslibFrontier.Foundations.Combinatorics.gowersU3Pow8`: the eighth power of the Gowers `U³` norm
  on a finite additive abelian group.
* `CslibFrontier.Foundations.Combinatorics.gowersU3Norm`: the Gowers `U³` uniformity norm.

## Main results

* `CslibFrontier.Foundations.Combinatorics.gowersU3Pow8_nonneg`: nonnegativity of the eighth power
  of the `U³` norm.
* `CslibFrontier.Foundations.Combinatorics.gowersU3Norm_nonneg`: nonnegativity of the Gowers `U³`
  norm.
* `CslibFrontier.Foundations.Combinatorics.gowersU3Norm_pow_eight`:
  `(gowersU3Norm g) ^ 8 = gowersU3Pow8 g`.
* `CslibFrontier.Foundations.Combinatorics.abs_expect_ap4_le_gowersU3Norm`: generalized von Neumann
  inequality for four-term arithmetic progressions on finite additive abelian groups where
  multiplication by `2` and `3` are bijective.
* `CslibFrontier.Foundations.Combinatorics.abs_sum_ap4_zmod_le`: unnormalized sum form over
  `ZMod n` for `n` coprime to `6`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset
open scoped BigOperators

section MulDeriv

variable {G : Type*} [AddCommGroup G]

/-- The real multiplicative derivative `(Δ_b g)(a) = g(a + b) * g(a)`. -/
def mulDeriv (b : G) (g : G → ℝ) (a : G) : ℝ :=
  g (a + b) * g a

/-- Evaluation formula for the multiplicative derivative. -/
theorem mulDeriv_apply (b : G) (g : G → ℝ) (a : G) :
    mulDeriv b g a = g (a + b) * g a := by
  unfold mulDeriv
  rfl

/-- Taking the multiplicative derivative preserves pointwise boundedness by `1`. -/
theorem abs_mulDeriv_le_one {g : G → ℝ} (hg : ∀ a, |g a| ≤ 1) (b a : G) :
    |mulDeriv b g a| ≤ 1 := by
  rw [mulDeriv_apply, abs_mul]
  calc
    |g (a + b)| * |g a| ≤ 1 * 1 :=
      mul_le_mul (hg (a + b)) (hg a) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The multiplicative derivative is homogeneous of degree `2`. -/
theorem mulDeriv_const_mul (c : ℝ) (b : G) (g : G → ℝ) (a : G) :
    mulDeriv b (fun x ↦ c * g x) a = c ^ 2 * mulDeriv b g a := by
  simp only [mulDeriv_apply]
  ring

/-- The multiplicative derivative of the zero function is zero. -/
@[simp]
theorem mulDeriv_zero (b : G) (a : G) : mulDeriv b (0 : G → ℝ) a = 0 := by
  simp [mulDeriv_apply]

/-- The multiplicative derivatives commute: `Δ_b (Δ_c g) = Δ_c (Δ_b g)`. -/
theorem mulDeriv_comm (b c : G) (g : G → ℝ) (a : G) :
    mulDeriv b (mulDeriv c g) a = mulDeriv c (mulDeriv b g) a := by
  simp only [mulDeriv_apply, add_right_comm]
  ring

end MulDeriv

section GowersU3

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The eighth power of the Gowers `U³` uniformity norm on a finite additive abelian group:
`𝔼_{a, b, c, d ∈ G} Δ_b Δ_c Δ_d g(a)`. -/
noncomputable def gowersU3Pow8 (g : G → ℝ) : ℝ :=
  𝔼 a : G, 𝔼 b : G, 𝔼 c : G, 𝔼 d : G, mulDeriv b (mulDeriv c (mulDeriv d g)) a

/-- The Gowers `U³` uniformity norm `‖g‖_{U³} = (𝔼_{a, b, c, d ∈ G} Δ_b Δ_c Δ_d g(a))^(1/8)`. -/
noncomputable def gowersU3Norm (g : G → ℝ) : ℝ :=
  (gowersU3Pow8 g) ^ ((1 : ℝ) / 8)

/-- For any real-valued function `f` on a finite additive abelian group,
`𝔼_a 𝔼_h f(a + h) f(a) = (𝔼_a f(a)) ^ 2`. -/
theorem expect_mulDeriv_eq_sq_expect (f : G → ℝ) :
    (𝔼 a : G, 𝔼 h : G, mulDeriv h f a) = (𝔼 a : G, f a) ^ 2 := by
  have hshift : ∀ a : G, (𝔼 h : G, f (a + h) * f a) = (𝔼 y : G, f y) * f a := by
    intro a
    rw [← expect_mul]
    congr 1
    exact Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl
  simp_rw [mulDeriv_apply, hshift, ← mul_expect, sq]

/-- The eighth power of the Gowers `U³` norm equals `𝔼_{b, c} (𝔼_a Δ_b Δ_c g(a)) ^ 2`,
and is therefore nonnegative. -/
theorem gowersU3Pow8_eq_expect_sq (g : G → ℝ) :
    gowersU3Pow8 g = 𝔼 b : G, 𝔼 c : G, (𝔼 a : G, mulDeriv b (mulDeriv c g) a) ^ 2 := by
  unfold gowersU3Pow8
  have h1 : ∀ a b c d : G,
      mulDeriv b (mulDeriv c (mulDeriv d g)) a =
        mulDeriv d (mulDeriv b (mulDeriv c g)) a := by
    intro a b c d
    have hc : mulDeriv c (mulDeriv d g) = mulDeriv d (mulDeriv c g) :=
      funext fun x ↦ mulDeriv_comm c d g x
    rw [hc, mulDeriv_comm b d (mulDeriv c g) a]
  have hrew : (𝔼 a : G, 𝔼 b : G, 𝔼 c : G, 𝔼 d : G, mulDeriv b (mulDeriv c (mulDeriv d g)) a) =
      𝔼 a : G, 𝔼 b : G, 𝔼 c : G, 𝔼 d : G, mulDeriv d (mulDeriv b (mulDeriv c g)) a := by
    refine expect_congr rfl fun a _ ↦ expect_congr rfl fun b _ ↦ expect_congr rfl fun c _ ↦
      expect_congr rfl fun d _ ↦ h1 a b c d
  rw [hrew, expect_comm]
  refine expect_congr rfl fun b _ ↦ ?_
  rw [expect_comm]
  refine expect_congr rfl fun c _ ↦ ?_
  exact expect_mulDeriv_eq_sq_expect (mulDeriv b (mulDeriv c g))

/-- The eighth power of the Gowers `U³` uniformity norm is nonnegative. -/
theorem gowersU3Pow8_nonneg (g : G → ℝ) : 0 ≤ gowersU3Pow8 g := by
  rw [gowersU3Pow8_eq_expect_sq]
  exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _

/-- The Gowers `U³` uniformity norm is nonnegative. -/
theorem gowersU3Norm_nonneg (g : G → ℝ) : 0 ≤ gowersU3Norm g :=
  Real.rpow_nonneg (gowersU3Pow8_nonneg g) _

/-- Raising `gowersU3Norm g` to the eighth power recovers `gowersU3Pow8 g`. -/
theorem gowersU3Norm_pow_eight (g : G → ℝ) : gowersU3Norm g ^ 8 = gowersU3Pow8 g := by
  unfold gowersU3Norm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (gowersU3Pow8_nonneg g)]
  norm_num

/-- The Gowers `U³` norm of the zero function is zero. -/
@[simp]
theorem gowersU3Norm_zero : gowersU3Norm (0 : G → ℝ) = 0 := by
  have h : gowersU3Pow8 (0 : G → ℝ) = 0 := by
    unfold gowersU3Pow8
    simp [mulDeriv_apply]
  simp [gowersU3Norm, h]

/-- Scaling a function scales its `U³` norm by `|c|`. -/
theorem gowersU3Norm_const_mul (c : ℝ) (g : G → ℝ) :
    gowersU3Norm (fun x ↦ c * g x) = |c| * gowersU3Norm g := by
  have hpow : gowersU3Pow8 (fun x ↦ c * g x) = |c| ^ 8 * gowersU3Pow8 g := by
    have hpt : ∀ a b c₁ d : G,
        mulDeriv b (mulDeriv c₁ (mulDeriv d (fun x ↦ c * g x))) a =
          c ^ 8 * mulDeriv b (mulDeriv c₁ (mulDeriv d g)) a := by
      intro a b c₁ d
      simp only [mulDeriv_apply]
      ring
    unfold gowersU3Pow8
    simp_rw [hpt, ← mul_expect]
    have hc : |c| ^ 8 = c ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [hc]
  unfold gowersU3Norm
  rw [hpow, Real.mul_rpow (by positivity) (gowersU3Pow8_nonneg g)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
  norm_num

/-- Jensen's inequality for squaring under uniform expectation on a finite group. -/
private theorem sq_expect_le_expect_sq (F : G → ℝ) :
    (𝔼 x : G, F x) ^ 2 ≤ 𝔼 x : G, F x ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G)) (f := F)
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  simp only [expect_eq_sum_div_card, card_univ] at h ⊢
  rw [div_pow, div_le_div_iff₀ (by positivity) hcard]
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hcard)
  linarith

/-- Cauchy–Schwarz step eliminating one bounded factor from a bilinear expectation over `G × G`.
For any `u : G → ℝ` with `|u a| ≤ 1` and any `F : G → G → ℝ`:
`(𝔼_a u(a) (𝔼_b F(a, b))) ^ 2 ≤ 𝔼_h 𝔼_{a, b} F(a, b + h) F(a, b)`. -/
private theorem sq_expect_mul_le_expect_mul_shift {u : G → ℝ} (hu : ∀ a, |u a| ≤ 1)
    (F : G → G → ℝ) :
    (𝔼 a : G, u a * (𝔼 b : G, F a b)) ^ 2 ≤
      𝔼 h : G, 𝔼 a : G, 𝔼 b : G, F a (b + h) * F a b := by
  have hcs := sq_expect_le_expect_sq (fun a ↦ u a * (𝔼 b : G, F a b))
  have hle : (𝔼 a : G, (u a * (𝔼 b : G, F a b)) ^ 2) ≤
      𝔼 a : G, (𝔼 b : G, F a b) ^ 2 := by
    refine expect_le_expect fun a _ ↦ ?_
    rw [mul_pow]
    have hu2 : u a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (u a)).mpr (hu a)
    nlinarith [sq_nonneg (𝔼 b : G, F a b)]
  refine (hcs.trans hle).trans_eq ?_
  rw [expect_comm]
  refine expect_congr rfl fun a _ ↦ ?_
  rw [← expect_mulDeriv_eq_sq_expect (F a)]
  rw [expect_comm]
  rfl

/-- **Generalized von Neumann inequality for four-term arithmetic progressions** on a finite
additive abelian group `G` in which multiplication by `2` and `3` are bijective. -/
theorem abs_expect_ap4_le_gowersU3Norm
    (h2 : Function.Bijective (fun x : G ↦ (2 : ℕ) • x))
    (h3 : Function.Bijective (fun x : G ↦ (3 : ℕ) • x))
    {x₁ x₂ x₃ : G → ℝ} (hx₁ : ∀ a, |x₁ a| ≤ 1) (hx₂ : ∀ a, |x₂ a| ≤ 1) (hx₃ : ∀ a, |x₃ a| ≤ 1)
    (f₀ : G → ℝ) :
    |𝔼 a : G, 𝔼 b : G,
        x₁ a * x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b)| ≤ gowersU3Norm f₀ := by
  have h3smul : ∀ x : G, (3 : ℕ) • x = x + (x + x) := fun x ↦ by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, add_nsmul, one_nsmul, two_smul]
  -- Step 1: Eliminate `x₁` using Cauchy–Schwarz in `a`, then reindex `a' = a + b`.
  have hstep1 :
      (𝔼 a : G, 𝔼 b : G, x₁ a * x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b)) ^ 2 ≤
        𝔼 h₁ : G, 𝔼 a' : G, 𝔼 b : G,
          mulDeriv h₁ x₂ a' * mulDeriv (2 • h₁) x₃ (a' + b) *
            mulDeriv (3 • h₁) f₀ (a' + 2 • b) := by
    have hrew : (𝔼 a : G, 𝔼 b : G, x₁ a * x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b)) =
        𝔼 a : G, x₁ a * (𝔼 b : G, x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b)) := by
      refine expect_congr rfl fun a _ ↦ ?_
      rw [mul_expect]
      refine expect_congr rfl fun b _ ↦ ?_
      ring
    rw [hrew]
    refine (sq_expect_mul_le_expect_mul_shift hx₁
      (fun a b ↦ x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b))).trans_eq ?_
    refine expect_congr rfl fun h₁ _ ↦ ?_
    rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun b _ ↦ ?_
    refine Fintype.expect_equiv (Equiv.addRight b) _ _ fun a ↦ ?_
    simp only [Equiv.coe_addRight, mulDeriv_apply, nsmul_add, two_smul]
    have ha1 : a + (b + h₁) = a + b + h₁ := by abel
    have ha2 : a + (b + h₁ + (b + h₁)) = a + b + b + (h₁ + h₁) := by abel
    have ha3 : a + (3 • b + 3 • h₁) = a + b + (b + b) + 3 • h₁ := by
      rw [h3smul b]; abel
    have ha4 : a + (b + b) = a + b + b := by abel
    have ha5 : a + 3 • b = a + b + (b + b) := by
      rw [h3smul b]; abel
    rw [ha1, ha2, ha3, ha4, ha5]
    ring
  -- Step 2: Eliminate `Δ_{h₁} x₂` using Cauchy–Schwarz in `(h₁, a')`, then reindex `a'' = a' + b`.
  have hstep2 :
      (𝔼 h₁ : G, 𝔼 a' : G, 𝔼 b : G,
          mulDeriv h₁ x₂ a' * mulDeriv (2 • h₁) x₃ (a' + b) *
            mulDeriv (3 • h₁) f₀ (a' + 2 • b)) ^ 2 ≤
        𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 a'' : G, 𝔼 b : G,
          mulDeriv h₂ (mulDeriv (2 • h₁) x₃) a'' *
            mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀) (a'' + b) := by
    refine (sq_expect_le_expect_sq _).trans (expect_le_expect fun h₁ _ ↦ ?_)
    have hrew : (𝔼 a' : G, 𝔼 b : G,
          mulDeriv h₁ x₂ a' * mulDeriv (2 • h₁) x₃ (a' + b) *
            mulDeriv (3 • h₁) f₀ (a' + 2 • b)) =
        𝔼 a' : G, mulDeriv h₁ x₂ a' *
          (𝔼 b : G, mulDeriv (2 • h₁) x₃ (a' + b) * mulDeriv (3 • h₁) f₀ (a' + 2 • b)) := by
      refine expect_congr rfl fun a' _ ↦ ?_
      rw [mul_expect]
      refine expect_congr rfl fun b _ ↦ ?_
      ring
    rw [hrew]
    refine (sq_expect_mul_le_expect_mul_shift (abs_mulDeriv_le_one hx₂ h₁)
      (fun a' b ↦ mulDeriv (2 • h₁) x₃ (a' + b) *
        mulDeriv (3 • h₁) f₀ (a' + 2 • b))).trans_eq ?_
    refine expect_congr rfl fun h₂ _ ↦ ?_
    rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun b _ ↦ ?_
    refine Fintype.expect_equiv (Equiv.addRight b) _ _ fun a' ↦ ?_
    simp only [Equiv.coe_addRight, mulDeriv_apply, two_smul]
    have ha1 : a' + (b + h₂) = a' + b + h₂ := by abel
    have ha2 : a' + (b + h₂ + (b + h₂)) = a' + b + b + (h₂ + h₂) := by abel
    have ha3 : a' + (b + b) = a' + b + b := by abel
    rw [ha1, ha2, ha3]
    ring
  -- Step 3: Eliminate `Δ_{h₂} Δ_{2 h₁} x₃` using Cauchy–Schwarz in `(h₁, h₂, a'')`.
  have hstep3 :
      (𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 a'' : G, 𝔼 b : G,
          mulDeriv h₂ (mulDeriv (2 • h₁) x₃) a'' *
            mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀) (a'' + b)) ^ 2 ≤
        𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
          mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀)) a''' := by
    refine (sq_expect_le_expect_sq _).trans (expect_le_expect fun h₁ _ ↦ ?_)
    refine (sq_expect_le_expect_sq _).trans (expect_le_expect fun h₂ _ ↦ ?_)
    have hrew : (𝔼 a'' : G, 𝔼 b : G,
          mulDeriv h₂ (mulDeriv (2 • h₁) x₃) a'' *
            mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀) (a'' + b)) =
        𝔼 a'' : G, mulDeriv h₂ (mulDeriv (2 • h₁) x₃) a'' *
          (𝔼 b : G, mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀) (a'' + b)) := by
      refine expect_congr rfl fun a'' _ ↦ ?_
      rw [mul_expect]
    rw [hrew]
    refine (sq_expect_mul_le_expect_mul_shift
      (abs_mulDeriv_le_one (abs_mulDeriv_le_one hx₃ (2 • h₁)) h₂)
      (fun a'' b ↦ mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀) (a'' + b))).trans_eq ?_
    refine expect_congr rfl fun h₃ _ ↦ ?_
    rw [expect_comm]
    have hconst : (𝔼 a''' : G, mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀)) a''') =
        𝔼 _b : G, 𝔼 a''' : G, mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀)) a''' :=
      (expect_const (univ_nonempty : (univ : Finset G).Nonempty) _).symm
    rw [hconst]
    refine expect_congr rfl fun b _ ↦ ?_
    refine Fintype.expect_equiv (Equiv.addRight b) _ _ fun a'' ↦ ?_
    simp only [Equiv.coe_addRight, mulDeriv_apply]
    have ha1 : a'' + (b + h₃) = a'' + b + h₃ := by abel
    rw [ha1]
  -- Step 4: Reindex `h₁ ↦ 3 • h₁` and `h₂ ↦ 2 • h₂` to recover `gowersU3Pow8 f₀`.
  have hreindex :
      (𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
          mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀)) a''') =
        gowersU3Pow8 f₀ := by
    let e2 : G ≃ G := Equiv.ofBijective _ h2
    let e3 : G ≃ G := Equiv.ofBijective _ h3
    calc
      (𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
          mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀)) a''')
          = 𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
              mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv h₁ f₀)) a''' :=
            Fintype.expect_equiv e3 _ _ fun h₁ ↦ by
              simp only [e3, Equiv.ofBijective_apply]
      _ = 𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
            mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' := by
            refine expect_congr rfl fun h₁ _ ↦ ?_
            exact Fintype.expect_equiv e2 _ _ fun h₂ ↦ by
              simp only [e2, Equiv.ofBijective_apply]
      _ = gowersU3Pow8 f₀ := by
            unfold gowersU3Pow8
            have hswap1 :
                (𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''') =
                𝔼 h₂ : G, 𝔼 h₁ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' := by
              rw [expect_comm]
            have hswap2 :
                (𝔼 h₂ : G, 𝔼 h₁ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''') =
                𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 h₁ : G, 𝔼 a''' : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' :=
              expect_congr rfl fun _ _ ↦ by rw [expect_comm]
            have hswap3 :
                (𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 h₁ : G, 𝔼 a''' : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''') =
                𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' :=
              expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by rw [expect_comm]
            have hswap4 :
                (𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''') =
                𝔼 h₃ : G, 𝔼 h₂ : G, 𝔼 a''' : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' := by
              rw [expect_comm]
            have hswap5 :
                (𝔼 h₃ : G, 𝔼 h₂ : G, 𝔼 a''' : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''') =
                𝔼 h₃ : G, 𝔼 a''' : G, 𝔼 h₂ : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' :=
              expect_congr rfl fun _ _ ↦ by rw [expect_comm]
            have hswap6 :
                (𝔼 h₃ : G, 𝔼 a''' : G, 𝔼 h₂ : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''') =
                𝔼 a''' : G, 𝔼 h₃ : G, 𝔼 h₂ : G, 𝔼 h₁ : G,
                  mulDeriv h₃ (mulDeriv h₂ (mulDeriv h₁ f₀)) a''' := by
              rw [expect_comm]
            exact hswap1.trans (hswap2.trans (hswap3.trans (hswap4.trans (hswap5.trans hswap6))))
  -- Step 5: Combine the three squaring inequalities.
  set S := 𝔼 a : G, 𝔼 b : G, x₁ a * x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b)
  have h8 : |S| ^ 8 ≤ gowersU3Norm f₀ ^ 8 := by
    rw [gowersU3Norm_pow_eight, ← hreindex]
    have h4 : (S ^ 2) ^ 2 ≤ 𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 a'' : G, 𝔼 b : G,
        mulDeriv h₂ (mulDeriv (2 • h₁) x₃) a'' *
          mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀) (a'' + b) :=
      (pow_le_pow_left₀ (sq_nonneg S) hstep1 2).trans hstep2
    have h8' : ((S ^ 2) ^ 2) ^ 2 ≤
        𝔼 h₁ : G, 𝔼 h₂ : G, 𝔼 h₃ : G, 𝔼 a''' : G,
          mulDeriv h₃ (mulDeriv (2 • h₂) (mulDeriv (3 • h₁) f₀)) a''' :=
      (pow_le_pow_left₀ (sq_nonneg _) h4 2).trans hstep3
    have habs8 : |S| ^ 8 = ((S ^ 2) ^ 2) ^ 2 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs]
      ring
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (gowersU3Norm_nonneg f₀) h8

/-- Multiplication by `k` is bijective on `ZMod n` whenever `n` is coprime to `k`. -/
theorem bijective_nsmul_zmod {n k : ℕ} (hk : Nat.Coprime n k) :
    Function.Bijective (fun x : ZMod n ↦ k • x) := by
  have hu : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk.symm
  obtain ⟨u, hu'⟩ := hu
  have hfn : (fun x : ZMod n ↦ k • x) = fun x ↦ (u : ZMod n) * x := by
    funext x
    simp [nsmul_eq_mul, hu']
  rw [hfn]
  refine ⟨fun a b h ↦ u.isUnit.mul_left_cancel h, fun y ↦ ⟨↑u⁻¹ * y, ?_⟩⟩
  dsimp only
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- **Generalized von Neumann inequality over `ZMod n`** (sum form): when `n` is coprime to `6`,
for any functions `x₁, x₂, x₃ : ZMod n → ℝ` bounded in `[-1, 1]` and any `f₀ : ZMod n → ℝ`,
`|∑_{a, b ∈ ZMod n} x₁(a) x₂(a + b) x₃(a + 2b) f₀(a + 3b)| ≤ n² ‖f₀‖_{U³}`. -/
theorem abs_sum_ap4_zmod_le {n : ℕ} [NeZero n] (h6 : Nat.Coprime n 6)
    {x₁ x₂ x₃ : ZMod n → ℝ} (hx₁ : ∀ a, |x₁ a| ≤ 1) (hx₂ : ∀ a, |x₂ a| ≤ 1)
    (hx₃ : ∀ a, |x₃ a| ≤ 1) (f₀ : ZMod n → ℝ) :
    |∑ a : ZMod n, ∑ b : ZMod n,
        x₁ a * x₂ (a + b) * x₃ (a + 2 * b) * f₀ (a + 3 * b)| ≤
      (n : ℝ) ^ 2 * gowersU3Norm f₀ := by
  have h2 : Nat.Coprime n 2 := h6.coprime_dvd_right (by norm_num)
  have h3 : Nat.Coprime n 3 := h6.coprime_dvd_right (by norm_num)
  have h := abs_expect_ap4_le_gowersU3Norm (bijective_nsmul_zmod h2) (bijective_nsmul_zmod h3)
    hx₁ hx₂ hx₃ f₀
  have hrew : (𝔼 a : ZMod n, 𝔼 b : ZMod n,
        x₁ a * x₂ (a + b) * x₃ (a + 2 • b) * f₀ (a + 3 • b)) =
      (∑ a : ZMod n, ∑ b : ZMod n,
        x₁ a * x₂ (a + b) * x₃ (a + 2 * b) * f₀ (a + 3 * b)) / (n : ℝ) ^ 2 := by
    simp only [expect_eq_sum_div_card, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat,
      ← sum_div, div_div, sq]
  rw [hrew, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))] at h
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : 0 < n := NeZero.pos n
    positivity
  exact ((div_le_iff₀ hn).mp h).trans_eq (mul_comm _ _)

end GowersU3

end CslibFrontier.Foundations.Combinatorics
