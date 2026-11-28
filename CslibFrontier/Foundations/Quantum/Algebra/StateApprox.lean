module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.Consistency
public import CslibFrontier.Foundations.Quantum.Algebra.SandwichedMeasurement
public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
public import CslibFrontier.Foundations.Quantum.Naimark
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-Dependent Approximation Calculus for Quantum Measurements

This module develops a state-dependent approximation calculus for families of quantum measurements
in finite-dimensional and general `C*`-algebraic settings on top of `Cslib.Quantum.AlgState`,
`Cslib.Quantum.Measurement`, and `Cslib.Quantum.kroneckerOne` / `oneKronecker`:

* Averaged squared state-norm distance (`expectNormSubSq`) and averaged agreement
  (`expectAgreement`) with respect to a finite probability distribution `PMF X` and state `φ`.
* Consistency implies state-norm closeness (`consist_to_approx`) and its converse
  (`approx_to_consist`).
* Expectation difference bounds for close measurements (`approx_subsum_diff_le`,
  `approx_subpovm_diff_le`).
* Left multiplication by sub-isometric operator families (`approx_mul_left_family`) and `k`-step
  Cauchy–Schwarz chaining (`approx_chain_rule`).
* Sandwiched products of `k` projective measurements (`sandwichProd`, `sandwichProdMeasurement`)
  and their joint state-norm approximation bound (`approx_k_prod`).

## Main definitions

* `CslibFrontier.Quantum.expectNormSubSq`
* `CslibFrontier.Quantum.expectAgreement`
* `CslibFrontier.Quantum.sandwichProd`
* `CslibFrontier.Quantum.sandwichProdMeasurement`

## Main results

* `CslibFrontier.Quantum.consist_to_approx`
* `CslibFrontier.Quantum.approx_subsum_diff_le`
* `CslibFrontier.Quantum.approx_to_consist`
* `CslibFrontier.Quantum.approx_mul_left_family`
* `CslibFrontier.Quantum.approx_chain_rule`
* `CslibFrontier.Quantum.approx_k_prod`
-/

public section

namespace CslibFrontier.Quantum

open Finset Matrix Cslib.Quantum
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

/-! ### Averaged state-norm distance and agreement (general `C*`-algebraic form) -/

section GeneralAlgebra

variable {A X α : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype X] [Fintype α]

/-- Averaged squared state-norm distance `E_{x ~ μ} ∑_a ‖(A x a - B x a)‖²_φ`. -/
@[expose] noncomputable def expectNormSubSq (μ : PMF X) (φ : AlgState A)
    (M N : X → α → A) : ℝ :=
  ∑ x, (μ x).toReal * ∑ a, φ.norm (M x a - N x a) ^ 2

/-- Averaged agreement `E_{x ~ μ} ∑_a Re φ(M x a * N x a)`. -/
@[expose] noncomputable def expectAgreement (μ : PMF X) (φ : AlgState A)
    (M N : X → Measurement α A) : ℝ :=
  ∑ x, (μ x).toReal * Measurement.agreement φ (M x) (N x)

theorem expectNormSubSq_nonneg (μ : PMF X) (φ : AlgState A) (M N : X → α → A) :
    0 ≤ expectNormSubSq μ φ M N :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun _ _ => sq_nonneg _)

theorem expectNormSubSq_comm (μ : PMF X) (φ : AlgState A) (M N : X → α → A) :
    expectNormSubSq μ φ M N = expectNormSubSq μ φ N M := by
  unfold expectNormSubSq
  refine sum_congr rfl fun x _ => congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [AlgState.norm_sub_comm]

omit [StarOrderedRing A] in
theorem expectAgreement_comm (μ : PMF X) (φ : AlgState A) (M N : X → Measurement α A)
    (hcomm : ∀ x a, Commute ((M x).effect a) ((N x).effect a)) :
    expectAgreement μ φ M N = expectAgreement μ φ N M := by
  unfold expectAgreement
  exact sum_congr rfl fun x _ => congrArg _ (Measurement.agreement_comm φ (M x) (N x) (hcomm x))

/-- Consistency implies state-norm closeness:
If commuting POVMs `M, N` satisfy `E_x agreement(M_x, N_x) ≥ 1 - δ`, then
`E_x ∑_a ‖M_{x,a} - N_{x,a}‖²_φ ≤ 2 δ`. -/
theorem consist_to_approx (μ : PMF X) (φ : AlgState A) (M N : X → Measurement α A)
    (hcomm : ∀ x a, Commute ((M x).effect a) ((N x).effect a)) {δ : ℝ}
    (hagree : 1 - δ ≤ expectAgreement μ φ M N) :
    expectNormSubSq μ φ (fun x a => (M x).effect a) (fun x a => (N x).effect a) ≤ 2 * δ := by
  have h1 : expectNormSubSq μ φ (fun x a => (M x).effect a) (fun x a => (N x).effect a) ≤
      ∑ x, (μ x).toReal * (2 - 2 * Measurement.agreement φ (M x) (N x)) := by
    unfold expectNormSubSq
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Measurement.sum_norm_sub_sq_le φ (M x) (N x) (hcomm x)) ENNReal.toReal_nonneg
  have hsum : ∑ x, (μ x).toReal * (2 - 2 * Measurement.agreement φ (M x) (N x)) =
      2 - 2 * expectAgreement μ φ M N := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal,
      one_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← mul_sum]
    rfl
  linarith

/-- Averaged Cauchy–Schwarz over `(x, a)` weighted by `μ : PMF X`. -/
theorem abs_expect_sum_re_star_mul_le (μ : PMF X) (φ : AlgState A) (P Q : X → α → A) :
    |∑ x, (μ x).toReal * ∑ a, (φ (star (P x a) * Q x a)).re| ≤
      Real.sqrt (∑ x, (μ x).toReal * ∑ a, φ.norm (P x a) ^ 2) *
        Real.sqrt (∑ x, (μ x).toReal * ∑ a, φ.norm (Q x a) ^ 2) := by
  have h1 : |∑ x, (μ x).toReal * ∑ a, (φ (star (P x a) * Q x a)).re| ≤
      ∑ x, (μ x).toReal *
        (Real.sqrt (∑ a, φ.norm (P x a) ^ 2) * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) := by
    calc
      |∑ x, (μ x).toReal * ∑ a, (φ (star (P x a) * Q x a)).re|
          ≤ ∑ x, |(μ x).toReal * ∑ a, (φ (star (P x a) * Q x a)).re| := abs_sum_le_sum_abs _ _
      _ = ∑ x, (μ x).toReal * |∑ a, (φ (star (P x a) * Q x a)).re| := by
            refine sum_congr rfl fun x _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ x, (μ x).toReal *
            (Real.sqrt (∑ a, φ.norm (P x a) ^ 2) * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (φ.abs_sum_re_star_mul_le (P x) (Q x)) ENNReal.toReal_nonneg
  have h2 : ∑ x, (μ x).toReal *
        (Real.sqrt (∑ a, φ.norm (P x a) ^ 2) * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) =
      ∑ x, (Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (P x a) ^ 2)) *
        (Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) := by
    refine sum_congr rfl fun x _ => ?_
    have hsq := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := μ x))
    calc
      (μ x).toReal *
          (Real.sqrt (∑ a, φ.norm (P x a) ^ 2) * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2))
          = (Real.sqrt (μ x).toReal * Real.sqrt (μ x).toReal) *
              (Real.sqrt (∑ a, φ.norm (P x a) ^ 2) * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) := by
            rw [hsq]
      _ = (Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (P x a) ^ 2)) *
            (Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) := by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
    (fun x => Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (P x a) ^ 2))
    (fun x => Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2))
  have hsqP : ∑ x, (Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (P x a) ^ 2)) ^ 2 =
      ∑ x, (μ x).toReal * ∑ a, φ.norm (P x a) ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have hsqQ : ∑ x, (Real.sqrt (μ x).toReal * Real.sqrt (∑ a, φ.norm (Q x a) ^ 2)) ^ 2 =
      ∑ x, (μ x).toReal * ∑ a, φ.norm (Q x a) ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hsqP, hsqQ] at hcs
  exact h1.trans (h2.le.trans hcs)

/-- State-norm closeness implies consistency:
If commuting measurements `M, N` have `M` projective and `E_x ∑_a ‖M_{x,a} - N_{x,a}‖²_φ ≤ δ`,
then `E_x agreement(M_x, N_x) ≥ 1 - √δ`. -/
theorem approx_to_consist (μ : PMF X) (φ : AlgState A) (M N : X → Measurement α A)
    (hproj : ∀ x, (M x).IsProjective) {δ : ℝ}
    (happrox : expectNormSubSq μ φ (fun x a => (M x).effect a) (fun x a => (N x).effect a) ≤ δ) :
    1 - Real.sqrt δ ≤ expectAgreement μ φ M N := by
  have hdiff : 1 - expectAgreement μ φ M N =
      ∑ x, (μ x).toReal * ∑ a,
        (φ (star ((M x).effect a) * ((M x).effect a - (N x).effect a))).re := by
    have h1 : (1 : ℝ) = ∑ x, (μ x).toReal * ∑ a, (φ ((M x).effect a)).re := by
      simp_rw [show ∀ x, ∑ a, (φ ((M x).effect a)).re = 1 from fun x => (M x).sum_prob φ,
        mul_one, Cslib.Probability.PMF.sum_toReal]
    rw [h1, expectAgreement, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Measurement.agreement, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [((M x).nonneg a).isSelfAdjoint.star_eq, mul_sub, hproj x a, map_sub, Complex.sub_re]
  have hMnorm : ∑ x, (μ x).toReal * ∑ a, φ.norm ((M x).effect a) ^ 2 ≤ 1 := by
    calc
      ∑ x, (μ x).toReal * ∑ a, φ.norm ((M x).effect a) ^ 2
          = ∑ x, (μ x).toReal * ∑ a, (φ ((M x).effect a * (M x).effect a)).re := by
            refine sum_congr rfl fun x _ => congrArg _ (sum_congr rfl fun a _ => ?_)
            rw [AlgState.norm_sq, ((M x).nonneg a).isSelfAdjoint.star_eq]
      _ ≤ ∑ x, (μ x).toReal * 1 := sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (Measurement.sum_re_effect_sq_le_one φ (M x))
              ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  have hcs := abs_expect_sum_re_star_mul_le μ φ
    (fun x a => (M x).effect a) (fun x a => (M x).effect a - (N x).effect a)
  rw [← hdiff] at hcs
  have hle : 1 - expectAgreement μ φ M N ≤ Real.sqrt δ := by
    calc
      1 - expectAgreement μ φ M N ≤ |1 - expectAgreement μ φ M N| := le_abs_self _
      _ ≤ Real.sqrt 1 * Real.sqrt δ := hcs.trans
            (mul_le_mul (Real.sqrt_le_sqrt hMnorm) (Real.sqrt_le_sqrt happrox)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt δ := by simp
  linarith

/-- One-sided subset expectation bound: for projective `M` and sub-POVM `N`
(`0 ≤ N x a ≤ 1`, `∑_a N x a ≤ 1`) with `expectNormSubSq μ φ M N ≤ δ`, for any subset
`S : X → Finset α`, `E_x ∑_{a ∈ S x} Re φ(M x a - N x a) ≤ 2 √δ`. -/
private theorem expect_subsum_le_two_sqrt (μ : PMF X) (φ : AlgState A)
    (M : X → Measurement α A) (N : X → α → A)
    (hproj : ∀ x, (M x).IsProjective)
    (hN0 : ∀ x a, 0 ≤ N x a) (hN1 : ∀ x a, N x a ≤ 1) (hNsum : ∀ x, ∑ a, N x a ≤ 1)
    (S : X → Finset α) {δ : ℝ}
    (happrox : expectNormSubSq μ φ (fun x a => (M x).effect a) N ≤ δ) :
    ∑ x, (μ x).toReal * ∑ a ∈ S x, (φ ((M x).effect a - N x a)).re ≤ 2 * Real.sqrt δ := by
  classical
  have hle_sq : ∑ x, (μ x).toReal * ∑ a ∈ S x, (φ ((M x).effect a - N x a)).re ≤
      ∑ x, (μ x).toReal * ∑ a ∈ S x, (φ ((M x).effect a - N x a * N x a)).re := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_)
      ENNReal.toReal_nonneg
    rw [map_sub, map_sub, Complex.sub_re, Complex.sub_re]
    have hsq := mul_self_le_self_of_nonneg_of_le_one (hN0 x a) (hN1 x a)
    linarith [φ.re_apply_mono hsq]
  have hsplit : ∀ x a, (M x).effect a - N x a * N x a =
      star ((M x).effect a) * ((M x).effect a - N x a) +
      star ((M x).effect a - N x a) * N x a := fun x a => by
    rw [((M x).nonneg a).isSelfAdjoint.star_eq, star_sub, ((M x).nonneg a).isSelfAdjoint.star_eq,
      (hN0 x a).isSelfAdjoint.star_eq, mul_sub, sub_mul, hproj x a]
    abel
  let indM : X → α → A := fun x a => if a ∈ S x then (M x).effect a else 0
  let indN : X → α → A := fun x a => if a ∈ S x then N x a else 0
  let indD : X → α → A := fun x a => if a ∈ S x then (M x).effect a - N x a else 0
  have heq_sum : ∑ x, (μ x).toReal * ∑ a ∈ S x, (φ ((M x).effect a - N x a * N x a)).re =
      (∑ x, (μ x).toReal * ∑ a, (φ (star (indM x a) * indD x a)).re) +
      (∑ x, (μ x).toReal * ∑ a, (φ (star (indD x a) * indN x a)).re) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (S x)) (fun a _ ha => by
      simp [indM, indN, indD, ha])]
    refine sum_congr rfl fun a ha => ?_
    simp only [ha, ↓reduceIte, indM, indN, indD, hsplit, map_add, Complex.add_re]
  have hMnorm : ∑ x, (μ x).toReal * ∑ a, φ.norm (indM x a) ^ 2 ≤ 1 := by
    calc
      ∑ x, (μ x).toReal * ∑ a, φ.norm (indM x a) ^ 2
          ≤ ∑ x, (μ x).toReal * ∑ a, φ.norm ((M x).effect a) ^ 2 :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by
              dsimp only [indM]; split_ifs
              · exact le_rfl
              · simp only [AlgState.norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
              ENNReal.toReal_nonneg
      _ ≤ ∑ x, (μ x).toReal * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            simpa only [AlgState.norm_sq, ((M x).nonneg _).isSelfAdjoint.star_eq] using
              Measurement.sum_re_effect_sq_le_one φ (M x)) ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  have hNnorm : ∑ x, (μ x).toReal * ∑ a, φ.norm (indN x a) ^ 2 ≤ 1 := by
    calc
      ∑ x, (μ x).toReal * ∑ a, φ.norm (indN x a) ^ 2
          ≤ ∑ x, (μ x).toReal * ∑ a, φ.norm (N x a) ^ 2 :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by
              dsimp only [indN]; split_ifs
              · exact le_rfl
              · simp only [AlgState.norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
              ENNReal.toReal_nonneg
      _ ≤ ∑ x, (μ x).toReal * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            have hle : ∑ a, φ.norm (N x a) ^ 2 ≤ ∑ a, (φ (N x a)).re :=
              sum_le_sum fun a _ => by
                rw [AlgState.norm_sq, (hN0 x a).isSelfAdjoint.star_eq]
                exact φ.re_apply_mono (mul_self_le_self_of_nonneg_of_le_one (hN0 x a) (hN1 x a))
            have hsum1 : ∑ a, (φ (N x a)).re ≤ 1 := by
              rw [← Complex.re_sum, ← map_sum]
              exact φ.re_apply_le_one (hNsum x)
            exact hle.trans hsum1) ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  have hDnorm : ∑ x, (μ x).toReal * ∑ a, φ.norm (indD x a) ^ 2 ≤ δ := by
    calc
      ∑ x, (μ x).toReal * ∑ a, φ.norm (indD x a) ^ 2
          ≤ expectNormSubSq μ φ (fun x a => (M x).effect a) N :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by
              dsimp only [indD]; split_ifs
              · exact le_rfl
              · simp only [AlgState.norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
              ENNReal.toReal_nonneg
      _ ≤ δ := happrox
  have hcs1 : ∑ x, (μ x).toReal * ∑ a, (φ (star (indM x a) * indD x a)).re ≤ Real.sqrt δ := by
    have h := (le_abs_self _).trans (abs_expect_sum_re_star_mul_le μ φ indM indD)
    calc
      _ ≤ Real.sqrt 1 * Real.sqrt δ := h.trans (mul_le_mul (Real.sqrt_le_sqrt hMnorm)
            (Real.sqrt_le_sqrt hDnorm) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt δ := by simp
  have hcs2 : ∑ x, (μ x).toReal * ∑ a, (φ (star (indD x a) * indN x a)).re ≤ Real.sqrt δ := by
    have h := (le_abs_self _).trans (abs_expect_sum_re_star_mul_le μ φ indD indN)
    calc
      _ ≤ Real.sqrt δ * Real.sqrt 1 := h.trans (mul_le_mul (Real.sqrt_le_sqrt hDnorm)
            (Real.sqrt_le_sqrt hNnorm) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt δ := by simp
  linarith

/-- Expectation difference on measurable subsets for close measurements:
If `M` is projective, `N` is a measurement, and `E_x ∑_a ‖M_{x,a} - N_{x,a}‖²_φ ≤ δ`,
then for any event `S : X → Finset α`,
`|E_x ∑_{a ∈ S x} Re φ(M_{x,a} - N_{x,a})| ≤ 2 √δ`. -/
theorem approx_subsum_diff_le (μ : PMF X) (φ : AlgState A)
    (M N : X → Measurement α A) (hproj : ∀ x, (M x).IsProjective)
    (S : X → Finset α) {δ : ℝ}
    (happrox : expectNormSubSq μ φ (fun x a => (M x).effect a)
      (fun x a => (N x).effect a) ≤ δ) :
    |∑ x, (μ x).toReal * ∑ a ∈ S x, (φ ((M x).effect a - (N x).effect a)).re| ≤
      2 * Real.sqrt δ := by
  classical
  have hupper := expect_subsum_le_two_sqrt μ φ M (fun x a => (N x).effect a) hproj
    (fun x a => (N x).nonneg a) (fun x a => (N x).effect_le_one a)
    (fun x => (N x).sum_effect.le) S happrox
  have hcompl := expect_subsum_le_two_sqrt μ φ M (fun x a => (N x).effect a) hproj
    (fun x a => (N x).nonneg a) (fun x a => (N x).effect_le_one a)
    (fun x => (N x).sum_effect.le) (fun x => (S x)ᶜ) happrox
  have hsum_zero : ∀ x,
      (∑ a ∈ S x, (φ ((M x).effect a - (N x).effect a)).re) +
      (∑ a ∈ (S x)ᶜ, (φ ((M x).effect a - (N x).effect a)).re) = 0 := fun x => by
    rw [Finset.sum_add_sum_compl (S x), ← Complex.re_sum, ← map_sum, Finset.sum_sub_distrib,
      (M x).sum_effect, (N x).sum_effect, sub_self, map_zero, Complex.zero_re]
  have hneg : -(∑ x, (μ x).toReal * ∑ a ∈ S x, (φ ((M x).effect a - (N x).effect a)).re) =
      ∑ x, (μ x).toReal * ∑ a ∈ (S x)ᶜ, (φ ((M x).effect a - (N x).effect a)).re := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    linear_combination -(μ x).toReal * hsum_zero x
  rw [abs_le]
  exact ⟨by linarith, hupper⟩

/-- Expectation difference for sub-POVMs close to a projective measurement:
For projective `M` and any sub-POVM `N` (`0 ≤ N x a ≤ 1`, `∑_a N x a ≤ 1`) with
`expectNormSubSq μ φ M N ≤ δ`, `|E_x ∑_a Re φ(M_{x,a} - N_{x,a})| ≤ 2 √δ`. -/
theorem approx_subpovm_diff_le (μ : PMF X) (φ : AlgState A)
    (M : X → Measurement α A) (N : X → α → A) (hproj : ∀ x, (M x).IsProjective)
    (hN0 : ∀ x a, 0 ≤ N x a) (hN1 : ∀ x a, N x a ≤ 1) (hNsum : ∀ x, ∑ a, N x a ≤ 1) {δ : ℝ}
    (happrox : expectNormSubSq μ φ (fun x a => (M x).effect a) N ≤ δ) :
    |∑ x, (μ x).toReal * ∑ a, (φ ((M x).effect a - N x a)).re| ≤ 2 * Real.sqrt δ := by
  have hupper := expect_subsum_le_two_sqrt μ φ M N hproj hN0 hN1 hNsum (fun _ => Finset.univ)
    happrox
  have hnonneg : 0 ≤ ∑ x, (μ x).toReal * ∑ a, (φ ((M x).effect a - N x a)).re := by
    refine sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg ?_
    rw [← Complex.re_sum, ← map_sum, Finset.sum_sub_distrib, (M x).sum_effect]
    exact φ.re_apply_nonneg (sub_nonneg.mpr (hNsum x))
  rwa [abs_of_nonneg hnonneg]

/-- Left multiplication by a sub-isometric operator family preserves state-norm closeness:
If `∑_b (C x a b)⋆ (C x a b) ≤ 1` for all `x, a`, then left multiplication by `C` does not
increase `expectNormSubSq`. -/
theorem approx_mul_left_family {β : Type*} [Fintype β] (μ : PMF X) (φ : AlgState A)
    (C : X → α → β → A) (hC : ∀ x a, ∑ b, star (C x a b) * C x a b ≤ 1)
    (M N : X → α → A) {δ : ℝ} (happrox : expectNormSubSq μ φ M N ≤ δ) :
    expectNormSubSq μ φ (fun x (p : α × β) => C x p.1 p.2 * M x p.1)
      (fun x (p : α × β) => C x p.1 p.2 * N x p.1) ≤ δ := by
  have hle : expectNormSubSq μ φ (fun x (p : α × β) => C x p.1 p.2 * M x p.1)
      (fun x (p : α × β) => C x p.1 p.2 * N x p.1) ≤ expectNormSubSq μ φ M N := by
    unfold expectNormSubSq
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun a _ => ?_
    have hD : ∀ b, φ.norm (C x a b * M x a - C x a b * N x a) ^ 2 =
        (φ (star (M x a - N x a) * (star (C x a b) * C x a b) * (M x a - N x a))).re := fun b => by
      rw [← mul_sub, AlgState.norm_sq, star_mul]
      simp only [mul_assoc]
    simp_rw [hD, ← Complex.re_sum, ← map_sum, ← sum_mul, ← mul_sum]
    rw [AlgState.norm_sq]
    simpa only [mul_one] using φ.re_apply_mono
      (star_left_conjugate_le_conjugate (hC x a) (M x a - N x a))
  exact hle.trans happrox

/-- Chaining `k` state-norm approximations via Cauchy–Schwarz:
Chaining `k` approximations `F i ≈_{δ i} F (i+1)` yields
`F 0 ≈_{k ∑_i δ i} F k`. -/
theorem approx_chain_rule {k : ℕ} (μ : PMF X) (φ : AlgState A)
    (F : Fin (k + 1) → X → α → A) (δ : Fin k → ℝ)
    (hstep : ∀ i : Fin k, expectNormSubSq μ φ (F i.castSucc) (F i.succ) ≤ δ i) :
    expectNormSubSq μ φ (F 0) (F (Fin.last k)) ≤ (k : ℝ) * ∑ i : Fin k, δ i := by
  have hpt : ∀ x a, φ.norm (F 0 x a - F (Fin.last k) x a) ^ 2 ≤
      (k : ℝ) * ∑ i : Fin k, φ.norm (F i.castSucc x a - F i.succ x a) ^ 2 := fun x a => by
    have htele : F 0 x a - F (Fin.last k) x a =
        ∑ i : Fin k, (F i.castSucc x a - F i.succ x a) := by
      have h : ∀ j : ℕ, (hj : j ≤ k) →
          F 0 x a - F ⟨j, Nat.lt_succ_of_le hj⟩ x a =
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
              (F i.castSucc x a - F i.succ x a) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hj0 : j ≤ k := Nat.le_of_succ_le hj
          have hset : Finset.univ.filter (fun i : Fin k => i.val < j + 1) =
              insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin k => i.val < j)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨j, hj⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.val < j) := by
            simp
          rw [hset, Finset.sum_insert hnot, ← ih hj0]
          simp only [Fin.castSucc_mk, Fin.succ_mk]
          abel
      have hk := h k le_rfl
      have hall : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
        ext i; simp
      rw [hall] at hk
      exact hk
    have htri : φ.norm (F 0 x a - F (Fin.last k) x a) ≤
        ∑ i : Fin k, φ.norm (F i.castSucc x a - F i.succ x a) := by
      rw [htele]
      have hsub : ∀ s : Finset (Fin k),
          φ.norm (∑ i ∈ s, (F i.castSucc x a - F i.succ x a)) ≤
            ∑ i ∈ s, φ.norm (F i.castSucc x a - F i.succ x a) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb]
          exact (φ.norm_add_le _ _).trans (by gcongr)
      exact hsub Finset.univ
    have hsq := pow_le_pow_left₀ (φ.norm_nonneg _) htri 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin k => φ.norm (F i.castSucc x a - F i.succ x a))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    exact hsq.trans hcs
  calc
    expectNormSubSq μ φ (F 0) (F (Fin.last k))
        ≤ ∑ x, (μ x).toReal *
            ∑ a, (k : ℝ) * ∑ i : Fin k, φ.norm (F i.castSucc x a - F i.succ x a) ^ 2 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun a _ => hpt x a) ENNReal.toReal_nonneg
    _ = (k : ℝ) * ∑ i : Fin k, expectNormSubSq μ φ (F i.castSucc) (F i.succ) := by
          unfold expectNormSubSq
          simp_rw [← Finset.mul_sum]
          rw [Finset.mul_sum]
          calc
            ∑ x, (μ x).toReal * ((k : ℝ) * ∑ a, ∑ i : Fin k,
                φ.norm (F i.castSucc x a - F i.succ x a) ^ 2)
                = ∑ x, ∑ i : Fin k, (k : ℝ) * ((μ x).toReal *
                    ∑ a, φ.norm (F i.castSucc x a - F i.succ x a) ^ 2) := by
                  refine sum_congr rfl fun x _ => ?_
                  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
                  refine sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin k, (k : ℝ) * ∑ x, (μ x).toReal *
                  ∑ a, φ.norm (F i.castSucc x a - F i.succ x a) ^ 2 := by
                  rw [Finset.sum_comm]
                  exact sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ (k : ℝ) * ∑ i : Fin k, δ i :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hstep i) (Nat.cast_nonneg k)

/-! ### Sandwiched product of `k` measurements  -/

/-- Sandwiched product `B_k(a_k) ⋯ B_1(a_1) B_0(a_0) B_1(a_1) ⋯ B_k(a_k)` of `k + 1`
measurements with possibly heterogeneous outcome types `α i`. -/
@[expose] def sandwichProd : {k : ℕ} → {α : Fin (k + 1) → Type*} →
    [(i : Fin (k + 1)) → Fintype (α i)] →
    ((i : Fin (k + 1)) → Measurement (α i) A) → ((i : Fin (k + 1)) → α i) → A
  | 0, _, _, B, a => (B 0).effect (a 0)
  | _ + 1, _, _, B, a =>
      (B (Fin.last _)).effect (a (Fin.last _)) *
        sandwichProd (fun i => B i.castSucc) (fun i => a i.castSucc) *
        (B (Fin.last _)).effect (a (Fin.last _))

theorem sandwichProd_nonneg : ∀ {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] (B : ∀ i, Measurement (α i) A) (a : ∀ i, α i),
    0 ≤ sandwichProd B a
  | 0, _, _, B, a => (B 0).nonneg (a 0)
  | _ + 1, _, _, B, a => by
      dsimp only [sandwichProd]
      have hmid := sandwichProd_nonneg (fun i => B i.castSucc) (fun i => a i.castSucc)
      have hself := ((B (Fin.last _)).nonneg (a (Fin.last _))).isSelfAdjoint.star_eq
      simpa only [hself] using star_left_conjugate_nonneg hmid
        ((B (Fin.last _)).effect (a (Fin.last _)))

omit [StarOrderedRing A] in
theorem sum_sandwichProd_eq_one : ∀ {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] (B : ∀ i, Measurement (α i) A)
    (_hproj : ∀ i, (B i).IsProjective),
    ∑ a : ∀ i, α i, sandwichProd B a = 1
  | 0, α, _, B, _ => by
      let e : (∀ i : Fin 1, α i) ≃ α 0 :=
        { toFun := fun f => f 0
          invFun := fun x i => (Fin.eq_zero i).symm ▸ x
          left_inv := fun f => funext fun i => by cases Fin.eq_zero i; rfl
          right_inv := fun _ => rfl }
      dsimp only [sandwichProd]
      change ∑ a : ∀ i : Fin 1, α i, (B 0).effect (e a) = 1
      rw [Fintype.sum_equiv e (fun a => (B 0).effect (e a)) (fun a => (B 0).effect a)
        (fun _ => rfl)]
      exact (B 0).sum_effect
  | k + 1, α, _, B, hproj => by
      let e : (∀ i : Fin (k + 2), α i) ≃
          (∀ i : Fin (k + 1), α i.castSucc) × α (Fin.last (k + 1)) :=
        { toFun := fun a => (fun i => a i.castSucc, a (Fin.last (k + 1)))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun a => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun ⟨f, b⟩ => by
            ext i
            · simp
            · simp }
      dsimp only [sandwichProd]
      change ∑ a : ∀ i : Fin (k + 2), α i,
          (B (Fin.last (k + 1))).effect (e a).2 *
            sandwichProd (fun i => B i.castSucc) (e a).1 *
            (B (Fin.last (k + 1))).effect (e a).2 = 1
      rw [Fintype.sum_equiv e _ (fun p =>
          (B (Fin.last (k + 1))).effect p.2 *
            sandwichProd (fun i => B i.castSucc) p.1 *
            (B (Fin.last (k + 1))).effect p.2) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      have hplast : ∀ b, (B (Fin.last (k + 1))).effect b * (B (Fin.last (k + 1))).effect b =
          (B (Fin.last (k + 1))).effect b := hproj (Fin.last (k + 1))
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum,
        sum_sandwichProd_eq_one (fun i => B i.castSucc) (fun i => hproj i.castSucc),
        mul_one, hplast]
      exact (B (Fin.last (k + 1))).sum_effect

/-- The sandwiched product of `k + 1` projective measurements is a POVM (`Measurement`). -/
@[expose] def sandwichProdMeasurement {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] (B : ∀ i, Measurement (α i) A)
    (hproj : ∀ i, (B i).IsProjective) : Measurement (∀ i, α i) A where
  effect a := sandwichProd B a
  nonneg a := sandwichProd_nonneg B a
  sum_effect := sum_sandwichProd_eq_one B hproj

/-- Orthogonal projective effects satisfy `E_a * E_b = 0` for `a ≠ b`. -/
theorem isProjective_effect_mul_eq_zero {M : Measurement α A} (hM : M.IsProjective)
    {a b : α} (hab : a ≠ b) : M.effect a * M.effect b = 0 := by
  classical
  have hsum : M.effect a * (∑ c ∈ Finset.univ.erase a, M.effect c) * M.effect a = 0 := by
    have he : ∑ c ∈ Finset.univ.erase a, M.effect c = 1 - M.effect a := by
      have h1 := Finset.add_sum_erase Finset.univ M.effect (Finset.mem_univ a)
      rw [M.sum_effect] at h1
      exact eq_sub_of_add_eq' h1
    rw [he, mul_sub, mul_one, hM a, sub_mul, hM a, sub_self]
  have hterm : M.effect a * M.effect b * M.effect a = 0 := by
    have hnn : ∀ c ∈ Finset.univ.erase a, 0 ≤ M.effect a * M.effect c * M.effect a := fun c _ => by
      simpa only [(M.nonneg a).isSelfAdjoint.star_eq] using
        star_left_conjugate_nonneg (M.nonneg c) (M.effect a)
    have hle : M.effect a * M.effect b * M.effect a ≤
        ∑ c ∈ Finset.univ.erase a, M.effect a * M.effect c * M.effect a :=
      Finset.single_le_sum hnn (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum] at hle
    exact le_antisymm hle (hnn b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩))
  have hstar : star (M.effect b * M.effect a) * (M.effect b * M.effect a) = 0 := by
    rw [star_mul, (M.nonneg a).isSelfAdjoint.star_eq, (M.nonneg b).isSelfAdjoint.star_eq,
      mul_assoc, ← mul_assoc (M.effect b), hM b, ← mul_assoc, hterm]
  have hba : M.effect b * M.effect a = 0 := star_mul_self_eq_zero.mp hstar
  have hst := congrArg star hba
  rwa [star_mul, (M.nonneg a).isSelfAdjoint.star_eq, (M.nonneg b).isSelfAdjoint.star_eq,
    star_zero] at hst

/-- Projective marginal identity: for a projective joint measurement `M` on `∀ i, α i`,
its `j`-th marginal `M.map (fun a => a j)` satisfies `M_a * M_{j, a j} = M_a`. -/
theorem isProjective_effect_mul_marginal {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : Measurement (∀ i, α i) A} (hM : M.IsProjective)
    (j : Fin (k + 1)) (a : ∀ i, α i) :
    M.effect a * (M.map (fun b => b j)).effect (a j) = M.effect a := by
  classical
  rw [Measurement.map_effect, Finset.mul_sum]
  rw [Finset.sum_eq_single a]
  · exact hM a
  · intro b _ hba; exact isProjective_effect_mul_eq_zero hM hba.symm
  · intro h
    exact absurd (show a ∈ Finset.univ.filter (fun x : ∀ i, α i => x j = a j) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩) h

/-- Left-hand prefix product `∏_{i ≥ s} M_{i, a_i}` of marginals of a projective measurement
satisfies `M_a = (∏_{i > s} M_{i, a_i}) * M_{s, a_s}` and commutes with every `B`. -/
private def marginalSuffix {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : Measurement (∀ i, α i) A) (a : ∀ i, α i) (s : ℕ) : A :=
  ∑ b ∈ Finset.univ.filter (fun b : ∀ i, α i =>
    ∀ i : Fin (k + 1), s ≤ i.val → b i = a i), M.effect b

omit [StarOrderedRing A] in
private theorem marginalSuffix_zero {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : Measurement (∀ i, α i) A) (a : ∀ i, α i) :
    marginalSuffix M a 0 = M.effect a := by
  classical
  unfold marginalSuffix
  rw [Finset.sum_eq_single a]
  · intro b hb hba
    have heq : b = a := funext fun i => (Finset.mem_filter.mp hb).2 i (Nat.zero_le _)
    exact absurd heq hba
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun _ _ => rfl⟩) h

omit [StarOrderedRing A] in
private theorem marginalSuffix_ge {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : Measurement (∀ i, α i) A) (a : ∀ i, α i) {s : ℕ} (hs : k + 1 ≤ s) :
    marginalSuffix M a s = 1 := by
  classical
  unfold marginalSuffix
  have hall : Finset.univ.filter (fun b : ∀ i, α i =>
      ∀ i : Fin (k + 1), s ≤ i.val → b i = a i) = Finset.univ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi; exact absurd (hi.trans_lt i.isLt) (by omega)
  rw [hall, M.sum_effect]

private theorem marginalSuffix_succ_mul_marginal {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : Measurement (∀ i, α i) A} (hM : M.IsProjective) (a : ∀ i, α i)
    {s : ℕ} (hs : s < k + 1) :
    marginalSuffix M a (s + 1) * (M.map (fun b => b ⟨s, hs⟩)).effect (a ⟨s, hs⟩) =
      marginalSuffix M a s := by
  classical
  unfold marginalSuffix
  rw [Measurement.map_effect, Finset.sum_mul]
  have hterm : ∀ b ∈ Finset.univ.filter (fun b : ∀ i, α i =>
      ∀ i : Fin (k + 1), s + 1 ≤ i.val → b i = a i),
      M.effect b * (∑ c ∈ Finset.univ.filter (fun c : ∀ i, α i => c ⟨s, hs⟩ = a ⟨s, hs⟩),
        M.effect c) = if b ⟨s, hs⟩ = a ⟨s, hs⟩ then M.effect b else 0 := fun b _ => by
    rw [Finset.mul_sum]
    by_cases hbs : b ⟨s, hs⟩ = a ⟨s, hs⟩
    · simp only [hbs, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · exact hM b
      · intro c _ hcb; exact isProjective_effect_mul_eq_zero hM hcb.symm
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbs⟩) h
    · simp only [hbs, ↓reduceIte]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcs := (Finset.mem_filter.mp hc).2
      have hne : b ≠ c := fun h => hbs (h ▸ hcs)
      exact isProjective_effect_mul_eq_zero hM hne
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
  congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨h1, h2⟩ i hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · have : i = ⟨s, hs⟩ := Fin.ext heq.symm
      rwa [this]
    · exact h1 i hlt
  · intro h
    exact ⟨fun i hi => h i (by omega), h ⟨s, hs⟩ le_rfl⟩

private theorem marginalSuffix_mul_marginal_of_le {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : Measurement (∀ i, α i) A} (hM : M.IsProjective) (a : ∀ i, α i)
    (j : Fin (k + 1)) :
    M.effect a * (M.map (fun b => b j)).effect (a j) = M.effect a :=
  isProjective_effect_mul_marginal hM j a

private theorem marginalSuffix_nonneg {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : Measurement (∀ i, α i) A) (a : ∀ i, α i) (s : ℕ) :
    0 ≤ marginalSuffix M a s :=
  Finset.sum_nonneg fun b _ => M.nonneg b

private theorem marginalSuffix_le_one {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : Measurement (∀ i, α i) A) (a : ∀ i, α i) (s : ℕ) :
    marginalSuffix M a s ≤ 1 := by
  classical
  unfold marginalSuffix
  rw [← M.sum_effect]
  exact Finset.sum_le_univ_sum_of_nonneg fun b => M.nonneg b

private theorem marginalSuffix_isProjective {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : Measurement (∀ i, α i) A} (hM : M.IsProjective) (a : ∀ i, α i) (s : ℕ) :
    marginalSuffix M a s * marginalSuffix M a s = marginalSuffix M a s := by
  classical
  unfold marginalSuffix
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · exact hM b
  · intro c _ hcb; exact isProjective_effect_mul_eq_zero hM hcb.symm
  · intro h; exact absurd hb h

/-- Right-hand product `B_k(a_k) * B_{k-1}(a_{k-1}) * ... * B_{k+1-r}(a_{k+1-r})`. -/
private def rightProdB {k : ℕ} {α : Fin (k + 1) → Type*} [∀ i, Fintype (α i)]
    (B : ∀ i, Measurement (α i) A) (a : ∀ i, α i) : (r : ℕ) → r ≤ k + 1 → A
  | 0, _ => 1
  | r + 1, hr =>
      rightProdB B a r (Nat.le_of_succ_le hr) *
        (B ⟨k - r, by omega⟩).effect (a ⟨k - r, by omega⟩)

/-- Full intermediate operator along the `2k + 1` hybrid steps:
* For `t ≤ k`: `M_a * rightProdB B a t`,
* For `t = k + 1 + s` (`0 ≤ s ≤ k`):
  `marginalSuffix M a (s + 1) * rightProdB B a (k + 1) * (B_1 ⋯ B_s)`! -/
private def leftProdB {k : ℕ} {α : Fin (k + 1) → Type*} [∀ i, Fintype (α i)]
    (B : ∀ i, Measurement (α i) A) (a : ∀ i, α i) : (s : ℕ) → s ≤ k + 1 → A
  | 0, _ => 1
  | s + 1, hs =>
      leftProdB B a s (Nat.le_of_succ_le hs) * (B ⟨s, by omega⟩).effect (a ⟨s, by omega⟩)

omit [StarOrderedRing A] in
private theorem rightProdB_mul_leftProdB_eq_sandwich {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] (B : ∀ i, Measurement (α i) A) (hB : ∀ i, (B i).IsProjective)
    (a : ∀ i, α i) :
    rightProdB B a (k + 1) le_rfl *
      leftProdB (k := k) B a (k + 1) le_rfl = sandwichProd B a := by
  induction k with
  | zero =>
      simp only [rightProdB, leftProdB, sandwichProd, Nat.sub_zero, one_mul, Fin.zero_eta]
      exact hB 0 (a 0)
  | succ k ih =>
      -- Factor `B (Fin.last (k+1))` off both ends!
      have hR : ∀ r (hr : r ≤ k + 1),
          rightProdB (k := k + 1) B a (r + 1) (Nat.succ_le_succ hr) =
            (B (Fin.last (k + 1))).effect (a (Fin.last (k + 1))) *
              rightProdB (k := k) (fun i => B i.castSucc) (fun i => a i.castSucc) r hr := by
        intro r
        induction r with
        | zero =>
            intro _
            simp only [rightProdB, one_mul, mul_one, Nat.sub_zero]; rfl
        | succ r ihr =>
            intro hr
            change rightProdB (k := k + 1) B a (r + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hr)) *
                (B ⟨k + 1 - (r + 1), by omega⟩).effect (a ⟨k + 1 - (r + 1), by omega⟩) = _
            rw [ihr (Nat.le_of_succ_le hr), mul_assoc]
            congr 1
            change rightProdB (k := k) (fun i => B i.castSucc) (fun i => a i.castSucc) r
                (Nat.le_of_succ_le hr) * _ =
              rightProdB (k := k) (fun i => B i.castSucc) (fun i => a i.castSucc) r
                (Nat.le_of_succ_le hr) * _
            congr 1
            have hB_eq : ∀ {i j : Fin (k + 2)}, i = j → (B i).effect (a i) = (B j).effect (a j) :=
              fun h => by subst h; rfl
            exact hB_eq (Fin.ext (by dsimp only [Fin.val_castSucc]; omega))
      have hL : ∀ s (hs : s ≤ k + 1),
          leftProdB (k := k + 1) B a s (Nat.le_succ_of_le hs) =
            leftProdB (k := k) (fun i => B i.castSucc) (fun i => a i.castSucc) s hs := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s ihs =>
            intro hs
            change leftProdB (k := k + 1) B a s (Nat.le_succ_of_le (Nat.le_of_succ_le hs)) * _ =
              leftProdB (k := k) (fun i => B i.castSucc) (fun i => a i.castSucc) s
                (Nat.le_of_succ_le hs) * _
            rw [ihs (Nat.le_of_succ_le hs)]; rfl
      have hLlast : leftProdB (k := k + 1) B a (k + 2) le_rfl =
          leftProdB (k := k) (fun i => B i.castSucc) (fun i => a i.castSucc) (k + 1) le_rfl *
            (B (Fin.last (k + 1))).effect (a (Fin.last (k + 1))) := by
        change leftProdB (k := k + 1) B a (k + 1) (Nat.le_succ_of_le le_rfl) * _ = _
        rw [hL (k + 1) le_rfl]; rfl
      rw [hR (k + 1) le_rfl, hLlast, mul_assoc, ← mul_assoc (rightProdB _ _ _ _),
        ih (fun i => B i.castSucc) (fun i => hB i.castSucc) (fun i => a i.castSucc),
        ← mul_assoc]
      rfl

/-- Contraction bound for summing `rightProdB⋆ * rightProdB` over the last `r` coordinates. -/
private theorem sum_star_rightProdB_mul_self {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (B : ∀ i, Measurement (α i) A) (hB : ∀ i, (B i).IsProjective)
    (r : ℕ) (hr : r ≤ k + 1) (c : ∀ i, α i) :
    ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
        ∀ i : Fin (k + 1), i.val < k + 1 - r → a i = c i),
      star (rightProdB B a r hr) * rightProdB B a r hr = 1 := by
  classical
  induction r generalizing c with
  | zero =>
      have hfilt : Finset.univ.filter (fun a : ∀ i, α i =>
          ∀ i : Fin (k + 1), i.val < k + 1 - 0 → a i = c i) = {c} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.sub_zero]
        exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => h ▸ rfl⟩
      rw [hfilt, Finset.sum_singleton]; simp [rightProdB]
  | succ r ih =>
      let idx : Fin (k + 1) := ⟨k - r, by omega⟩
      have hfiber : ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
            ∀ i : Fin (k + 1), i.val < k + 1 - (r + 1) → a i = c i),
            star (rightProdB B a (r + 1) hr) * rightProdB B a (r + 1) hr =
          ∑ x : α idx, ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
            ∀ i : Fin (k + 1), i.val < k + 1 - r → a i = Function.update c idx x i),
            star ((B idx).effect x) *
              (star (rightProdB B a r (Nat.le_of_succ_le hr)) *
                rightProdB B a r (Nat.le_of_succ_le hr)) * (B idx).effect x := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => a idx)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hset : (Finset.univ.filter (fun a : ∀ i, α i =>
              ∀ i : Fin (k + 1), i.val < k + 1 - (r + 1) → a i = c i)).filter
              (fun a => a idx = x) =
            Finset.univ.filter (fun a : ∀ i, α i =>
              ∀ i : Fin (k + 1), i.val < k + 1 - r → a i = Function.update c idx x i) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases hie : i = idx
            · subst hie; simp [h2]
            · rw [Function.update_of_ne hie]
              have hne : i.val ≠ k - r := fun he => hie (Fin.ext he)
              exact h1 i (by omega)
          · intro h
            refine ⟨fun i hi => ?_, ?_⟩
            · have hne : i ≠ idx := fun he => by
                have hv := congrArg Fin.val he; dsimp only [idx] at hv; omega
              simpa [Function.update_of_ne hne] using h i (by omega)
            · simpa using h idx (by dsimp only [idx]; omega)
        rw [hset]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hax : a idx = x := by
          simpa using (Finset.mem_filter.mp ha).2 idx (by dsimp only [idx]; omega)
        change star (rightProdB B a r (Nat.le_of_succ_le hr) * (B idx).effect (a idx)) *
            (rightProdB B a r (Nat.le_of_succ_le hr) * (B idx).effect (a idx)) = _
        rw [star_mul, hax]
        simp only [mul_assoc]
      rw [hfiber]
      have hinner : ∀ x : α idx,
          ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
            ∀ i : Fin (k + 1), i.val < k + 1 - r → a i = Function.update c idx x i),
            star ((B idx).effect x) *
              (star (rightProdB B a r (Nat.le_of_succ_le hr)) *
                rightProdB B a r (Nat.le_of_succ_le hr)) * (B idx).effect x =
          (B idx).effect x := fun x => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ih (Nat.le_of_succ_le hr), mul_one,
          ((B idx).nonneg x).isSelfAdjoint.star_eq, hB idx x]
      simp_rw [hinner]
      exact (B idx).sum_effect

/-- Contraction bound for summing `(rightProdB (k+1) * leftProdB s)⋆ * (...)` over all coordinates
except `j = ⟨s, _⟩` (used in the second half of the hybrid argument). -/
private theorem sum_star_sandwich_partial_le_one {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (B : ∀ i, Measurement (α i) A) (hB : ∀ i, (B i).IsProjective)
    (s : ℕ) (hs : s ≤ k) (val : α ⟨s, by omega⟩) :
    ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a ⟨s, by omega⟩ = val),
      star (rightProdB B a (k + 1) le_rfl * leftProdB B a s (by omega)) *
        (rightProdB B a (k + 1) le_rfl * leftProdB B a s (by omega)) ≤ 1 := by
  classical
  -- Decompose `rightProdB B a (k + 1) = tailR(a) * midR(a)` where `tailR` uses coords `> s`
  -- and `midR` uses coords `≤ s`!
  -- Actually even simpler: split `rightProdB B a (k + 1) = rightProdB B a (k - s) * lowR`,
  -- where `lowR = B_s * B_{s-1} * ... * B_0`!
  -- Wait: `star (tailR * lowR * leftProdB s) * (tailR * lowR * leftProdB s)`
  -- `= (leftProdB s)⋆ * lowR⋆ * (tailR⋆ * tailR) * lowR * leftProdB s`.
  -- Summing over coords `> s` makes `∑ tailR⋆ * tailR = 1`!
  -- Then `lowR⋆ * lowR` with `B_s(val)` fixed: `(B_s * lowR_{<s})⋆ * (B_s * lowR_{<s})`
  -- `= lowR_{<s}⋆ * B_s * lowR_{<s} ≤ lowR_{<s}⋆ * lowR_{<s}`!
  -- And `lowR_{<s} * leftProdB s = sandwichProd_{< s}` (for `s ≥ 1`), whose square is `≤
  -- sandwichProd_{<s}`,
  -- summing to `1`! For `s = 0`, `leftProdB 0 = 1` and `lowR = B_0(val)` gives `B_0(val)² =
  -- B_0(val) ≤ 1`!
  let tailLen : ℕ := k - s
  have htail_le : tailLen ≤ k + 1 := by omega
  let lowR : (∀ i, α i) → A := fun a =>
    rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) (fun i => a ⟨i.val, by omega⟩) (s + 1) le_rfl
  have hsplit_R : ∀ a : ∀ i, α i,
      rightProdB B a (k + 1) le_rfl = rightProdB B a tailLen htail_le * lowR a := by
    intro a
    have hgen : ∀ t (ht : t ≤ s + 1),
        rightProdB B a (tailLen + t) (by omega) =
          rightProdB B a tailLen htail_le *
            rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) (fun i => a ⟨i.val, by omega⟩)
              t ht := by
      intro t
      induction t with
      | zero => intro _; simp [rightProdB]
      | succ t iht =>
          intro ht
          have h1 : tailLen + (t + 1) = (tailLen + t) + 1 := by omega
          have hstep : rightProdB B a (tailLen + (t + 1)) (by omega) =
              rightProdB B a (tailLen + t) (by omega) *
                (B ⟨k - (tailLen + t), by omega⟩).effect (a ⟨k - (tailLen + t), by omega⟩) := rfl
          rw [hstep, iht (Nat.le_of_succ_le ht), mul_assoc]
          change rightProdB B a tailLen htail_le *
              (rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) (fun i => a ⟨i.val, by omega⟩) t
                (Nat.le_of_succ_le ht) * _) =
            rightProdB B a tailLen htail_le *
              (rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) (fun i => a ⟨i.val, by omega⟩) t
                (Nat.le_of_succ_le ht) * _)
          congr 2
          have hB_eq : ∀ {i j : Fin (k + 1)}, i = j → (B i).effect (a i) = (B j).effect (a j) :=
            fun h => by subst h; rfl
          exact hB_eq (Fin.ext (by dsimp only [tailLen]; omega))
    have htot : tailLen + (s + 1) = k + 1 := by dsimp only [tailLen]; omega
    have h := hgen (s + 1) le_rfl
    simpa only [htot, lowR] using h
  -- If any `α i` is empty, the filtered sum is empty (`0 ≤ 1`)
  by_cases hne : ∀ i : Fin (k + 1), Nonempty (α i)
  · -- Construct a default element in each `α i`
    let d : ∀ i : Fin (k + 1), α i := fun i => Classical.choice (hne i)
    -- Group by coordinates `i ≤ s`, summing freely over `i > s` first
    let lowProj (a : ∀ i, α i) : ∀ i : Fin (s + 1), α ⟨i.val, by omega⟩ :=
      fun i => a ⟨i.val, by omega⟩
    let extendLow (c : ∀ i : Fin (s + 1), α ⟨i.val, by omega⟩) : ∀ i : Fin (k + 1), α i :=
      fun i => if hi : i.val ≤ s then c ⟨i.val, by omega⟩ else d i
    have hlow_right : ∀ a : ∀ i, α i,
        leftProdB B a s (by omega) =
          leftProdB (k := s) (fun i => B ⟨i.val, by omega⟩) (lowProj a) s (by omega) := by
      intro a
      have hgen : ∀ t (ht : t ≤ s),
          leftProdB B a t (by omega) =
            leftProdB (k := s) (fun i => B ⟨i.val, by omega⟩) (lowProj a) t (by omega) := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
            intro ht
            dsimp only [leftProdB]
            rw [iht (Nat.le_of_succ_le ht)]
      exact hgen s le_rfl
    have hsum_tail : ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a ⟨s, by omega⟩ = val),
          star (rightProdB B a (k + 1) le_rfl * leftProdB B a s (by omega)) *
            (rightProdB B a (k + 1) le_rfl * leftProdB B a s (by omega)) =
        ∑ c ∈ Finset.univ.filter
            (fun c : ∀ i : Fin (s + 1), α ⟨i.val, by omega⟩ => c (Fin.last s) = val),
          star (rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) c (s + 1) le_rfl *
            leftProdB (k := s) (fun i => B ⟨i.val, by omega⟩) c s (by omega)) *
          (rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) c (s + 1) le_rfl *
            leftProdB (k := s) (fun i => B ⟨i.val, by omega⟩) c s (by omega)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := lowProj)
        (t := Finset.univ.filter
          (fun c : ∀ i : Fin (s + 1), α ⟨i.val, by omega⟩ => c (Fin.last s) = val))
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, lowProj, Fin.last] at ha ⊢
          exact ha)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcval : c (Fin.last s) = val := (Finset.mem_filter.mp hc).2
      have hfib_eq : (Finset.univ.filter (fun a : ∀ i, α i => a ⟨s, by omega⟩ = val)).filter
            (fun a => lowProj a = c) =
          Finset.univ.filter (fun a : ∀ i, α i =>
            ∀ i : Fin (k + 1), i.val < k + 1 - tailLen → a i = extendLow c i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hlow⟩ i hi
          have his : i.val ≤ s := by dsimp only [tailLen] at hi; omega
          simp only [extendLow, his, ↓reduceDIte]
          rw [← hlow]
        · intro hall
          have hlow : lowProj a = c := funext fun i => by
            have h1 := hall ⟨i.val, by omega⟩ (by dsimp only [tailLen]; omega)
            have his : i.val ≤ s := by omega
            simpa only [extendLow, his, ↓reduceDIte, lowProj] using h1
          refine ⟨?_, hlow⟩
          have h1 : a ⟨s, by omega⟩ = c (Fin.last s) := congrFun hlow (Fin.last s)
          exact h1.trans hcval
      rw [hfib_eq]
      let P_c : A :=
        rightProdB (k := s) (fun i => B ⟨i.val, by omega⟩) c (s + 1) le_rfl *
          leftProdB (k := s) (fun i => B ⟨i.val, by omega⟩) c s (by omega)
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
            ∀ i : Fin (k + 1), i.val < k + 1 - tailLen → a i = extendLow c i),
          star (rightProdB B a (k + 1) le_rfl * leftProdB B a s (by omega)) *
            (rightProdB B a (k + 1) le_rfl * leftProdB B a s (by omega)) =
          star P_c * (star (rightProdB B a tailLen htail_le) * rightProdB B a tailLen htail_le) *
            P_c := fun a ha => by
        have hlow : lowProj a = c := funext fun i => by
          have h1 := (Finset.mem_filter.mp ha).2 ⟨i.val, by omega⟩
            (by dsimp only [tailLen]; omega)
          have his : i.val ≤ s := by omega
          simpa only [extendLow, his, ↓reduceDIte, lowProj] using h1
        have hlowR : lowR a = rightProdB (k :=
          s) (fun i => B ⟨i.val, by omega⟩) c (s + 1) le_rfl := by
          rw [← hlow]
        rw [hsplit_R a, hlowR, hlow_right a, hlow, mul_assoc]
        change star (rightProdB B a tailLen htail_le * P_c) *
            (rightProdB B a tailLen htail_le * P_c) =
          star P_c * (star (rightProdB B a tailLen htail_le) * rightProdB B a tailLen htail_le) *
            P_c
        rw [star_mul]; simp only [mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_star_rightProdB_mul_self B hB tailLen htail_le (extendLow c), mul_one]
    rw [hsum_tail]
    -- Now bound the remaining sum over `c : Fin (s + 1) → ...` with `c (Fin.last s) = val`
    cases s with
    | zero =>
        let c0 : ∀ i : Fin 1, α ⟨i.val, by omega⟩ := fun i => (Fin.eq_zero i).symm ▸ val
        rw [Finset.sum_eq_single c0]
        · simp only [rightProdB, leftProdB, Nat.sub_zero, one_mul, mul_one, c0]
          rw [((B ⟨0, by omega⟩).nonneg val).isSelfAdjoint.star_eq, hB ⟨0, by omega⟩ val]
          exact (B ⟨0, by omega⟩).effect_le_one val
        · intro c hc hne
          exfalso; apply hne
          funext i; cases Fin.eq_zero i; exact (Finset.mem_filter.mp hc).2
        · intro h
          exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    | succ s' =>
        let B' : ∀ i : Fin (s' + 1), Measurement (α ⟨i.val, by omega⟩) A :=
          fun i => B ⟨i.val, by omega⟩
        have hB' : ∀ i : Fin (s' + 1), (B' i).IsProjective := fun i => hB ⟨i.val, by omega⟩
        let e : {c : ∀ i : Fin (s' + 2), α ⟨i.val, by omega⟩ // c (Fin.last (s' + 1)) = val} ≃
            (∀ i : Fin (s' + 1), α ⟨i.val, by omega⟩) :=
          { toFun := fun ⟨c, _⟩ i => c i.castSucc
            invFun := fun f => ⟨Fin.snoc f val, by simp⟩
            left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun i => by
              refine Fin.lastCases ?_ ?_ i
              · simp [hc]
              · intro j; simp)
            right_inv := fun f => funext fun j => by simp }
        -- Factor out `B_{s'+1}(val)` from `rightProdB (s' + 2)` and use `rightProdB * leftProdB =
        -- sandwichProd`
        have hRstep : ∀ c : ∀ i : Fin (s' + 2), α ⟨i.val, by omega⟩,
            rightProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (s' + 2) le_rfl =
              (B ⟨s' + 1, by omega⟩).effect (c (Fin.last (s' + 1))) *
                rightProdB (k := s') B' (fun i => c i.castSucc) (s' + 1) le_rfl := by
          intro c
          have hgen : ∀ r (hr : r ≤ s' + 1),
              rightProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (r + 1)
                (Nat.succ_le_succ hr) =
                (B ⟨s' + 1, by omega⟩).effect (c (Fin.last (s' + 1))) *
                  rightProdB (k := s') B' (fun i => c i.castSucc) r hr := by
            intro r
            induction r with
            | zero => intro _; simp only [rightProdB, one_mul, mul_one, Nat.sub_zero]; rfl
            | succ r ihr =>
                intro hr
                change rightProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (r + 1)
                    (Nat.succ_le_succ (Nat.le_of_succ_le hr)) *
                  (B ⟨s' + 1 - (r + 1), by omega⟩).effect
                    (c ⟨s' + 1 - (r + 1), by omega⟩) = _
                rw [ihr (Nat.le_of_succ_le hr), mul_assoc]
                congr 1
                change rightProdB (k := s') B' (fun i => c i.castSucc) r
                    (Nat.le_of_succ_le hr) * _ =
                  rightProdB (k := s') B' (fun i => c i.castSucc) r
                    (Nat.le_of_succ_le hr) * _
                congr 1
                have hB_eq : ∀ {i j : Fin (s' + 2)}, i = j →
                    (B ⟨i.val, by omega⟩).effect (c i) = (B ⟨j.val, by omega⟩).effect (c j) :=
                  fun h => by subst h; rfl
                exact hB_eq (i := ⟨s' + 1 - (r + 1), by omega⟩)
                  (j := (⟨s' - r, by omega⟩ : Fin (s' + 1)).castSucc)
                  (Fin.ext (by change s' + 1 - (r + 1) = s' - r; omega))
          exact hgen (s' + 1) le_rfl
        have hLstep : ∀ c : ∀ i : Fin (s' + 2), α ⟨i.val, by omega⟩,
            leftProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (s' + 1) (by omega) =
              leftProdB (k := s') B' (fun i => c i.castSucc) (s' + 1) le_rfl := by
          intro c
          have hgen : ∀ t (ht : t ≤ s' + 1),
              leftProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c t (by omega) =
                leftProdB (k := s') B' (fun i => c i.castSucc) t ht := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ t iht => intro ht; dsimp only [leftProdB]; rw [iht (Nat.le_of_succ_le ht)]; rfl
          exact hgen (s' + 1) le_rfl
        have hsum_eq : ∑ c ∈ Finset.univ.filter
              (fun c : ∀ i : Fin (s' + 2), α ⟨i.val, by omega⟩ => c (Fin.last (s' + 1)) = val),
              star (rightProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (s' + 2) le_rfl *
                leftProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (s' + 1) (by omega)) *
              (rightProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (s' + 2) le_rfl *
                leftProdB (k := s' + 1) (fun i => B ⟨i.val, by omega⟩) c (s' + 1) (by omega)) =
            ∑ f : ∀ i : Fin (s' + 1), α ⟨i.val, by omega⟩,
              star ((B ⟨s' + 1, by omega⟩).effect val * sandwichProd B' f) *
                ((B ⟨s' + 1, by omega⟩).effect val * sandwichProd B' f) := by
          refine Finset.sum_bij (fun c _ => fun i : Fin (s' + 1) => c i.castSucc)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ hc₁ c₂ hc₂ heq => by
              have h1 := (Finset.mem_filter.mp hc₁).2
              have h2 := (Finset.mem_filter.mp hc₂).2
              funext i
              refine Fin.lastCases ?_ ?_ i
              · exact h1.trans h2.symm
              · intro j; exact congrFun heq j)
            (fun f _ => ⟨Fin.snoc f val, by simp, funext fun j => by simp⟩)
            (fun c hc => by
              have hcv := (Finset.mem_filter.mp hc).2
              rw [hRstep c, hLstep c, hcv, mul_assoc,
                rightProdB_mul_leftProdB_eq_sandwich B' hB'])
        rw [hsum_eq]
        let J := sandwichProdMeasurement B' hB'
        calc
          ∑ f : ∀ i : Fin (s' + 1), α ⟨i.val, by omega⟩,
              star ((B ⟨s' + 1, by omega⟩).effect val * sandwichProd B' f) *
                ((B ⟨s' + 1, by omega⟩).effect val * sandwichProd B' f)
              ≤ ∑ f : ∀ i : Fin (s' + 1), α ⟨i.val, by omega⟩,
                  star (sandwichProd B' f) * sandwichProd B' f := by
                refine Finset.sum_le_sum fun f _ => ?_
                have hBsq : star ((B ⟨s' + 1, by omega⟩).effect val) *
                    (B ⟨s' + 1, by omega⟩).effect val ≤ 1 := by
                  rw [((B ⟨s' + 1, by omega⟩).nonneg val).isSelfAdjoint.star_eq,
                    hB ⟨s' + 1, by omega⟩ val]
                  exact (B ⟨s' + 1, by omega⟩).effect_le_one val
                have hconj := star_left_conjugate_le_conjugate hBsq (sandwichProd B' f)
                simpa only [star_mul, mul_assoc, mul_one] using hconj
          _ ≤ ∑ f : ∀ i : Fin (s' + 1), α ⟨i.val, by omega⟩, J.effect f :=
                Finset.sum_le_sum fun f _ => by
                  change star (J.effect f) * J.effect f ≤ J.effect f
                  rw [(J.nonneg f).isSelfAdjoint.star_eq]
                  exact J.effect_mul_self_le f
          _ = 1 := J.sum_effect
  · -- Some `α i` is empty, so `∀ i, α i` is empty and the sum is `0 ≤ 1`
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hempty : Finset.univ.filter (fun a : ∀ i, α i => a ⟨s, by omega⟩ = val) = ∅ := by
      ext a; exact False.elim (hi₀.false (a i₀))
    rw [hempty, Finset.sum_empty]
    exact zero_le_one

/-- Joint state-norm approximation by the sandwiched product of `k + 1` projective measurements:
For `k + 1` projective measurements `B_0, ..., B_k` commuting with a projective joint measurement
`M` on `∀ i : Fin (k + 1), α i`, if each marginal `M_{i, ·}` satisfies
`expectNormSubSq μ φ M_{i, ·} B_i ≤ δ`, then
`expectNormSubSq μ φ M (sandwichProd B) ≤ (2 * (k + 1) - 1)² * δ`. -/
theorem approx_k_prod {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (μ : PMF X) (φ : AlgState A)
    (M : X → Measurement (∀ i, α i) A) (hM : ∀ x, (M x).IsProjective)
    (B : ∀ i : Fin (k + 1), X → Measurement (α i) A)
    (hB : ∀ i x, (B i x).IsProjective)
    (hcomm : ∀ x a i b, Commute ((M x).effect a) ((B i x).effect b))
    {δ : ℝ}
    (happrox : ∀ i : Fin (k + 1),
      expectNormSubSq μ φ (fun x b => ((M x).map (fun a => a i)).effect b)
        (fun x b => (B i x).effect b) ≤ δ) :
    expectNormSubSq μ φ (fun x a => (M x).effect a)
      (fun x a => sandwichProd (fun i => B i x) a) ≤
      ((2 * (k + 1) - 1 : ℕ) : ℝ) ^ 2 * δ := by
  classical
  -- Helper: commutation of `M`'s marginals with `rightProdB` and `leftProdB`
  have hcomm_marg : ∀ x a s i b, Commute (marginalSuffix (M x) a s) ((B i x).effect b) :=
    fun x a s i b => Commute.sum_left _ _ _ fun c _ => hcomm x c i b
  have hcomm_rightB : ∀ x a r hr i b,
      Commute (((M x).map (fun c => c i)).effect b) (rightProdB (fun j => B j x) a r hr) := by
    intro x a r
    induction r with
    | zero => intro _ _ _; exact Commute.one_right _
    | succ r ih =>
        intro hr i b
        dsimp only [rightProdB]
        exact (ih (Nat.le_of_succ_le hr) i b).mul_right
          (Commute.sum_left _ _ _ fun c _ => hcomm x c _ _)
  have hcomm_leftB : ∀ x a s hs i b,
      Commute (((M x).map (fun c => c i)).effect b) (leftProdB (fun j => B j x) a s hs) := by
    intro x a s
    induction s with
    | zero => intro _ _ _; exact Commute.one_right _
    | succ s ih =>
        intro hs i b
        dsimp only [leftProdB]
        exact (ih (Nat.le_of_succ_le hs) i b).mul_right
          (Commute.sum_left _ _ _ fun c _ => hcomm x c _ _)
  have hcomm_ms_right : ∀ x a s r hr,
      Commute (marginalSuffix (M x) a s) (rightProdB (fun j => B j x) a r hr) := by
    intro x a s r
    induction r with
    | zero => intro _; exact Commute.one_right _
    | succ r ih =>
        intro hr
        dsimp only [rightProdB]
        exact (ih (Nat.le_of_succ_le hr)).mul_right (hcomm_marg x a s _ _)
  have hcomm_ms_left : ∀ x a s t ht,
      Commute (marginalSuffix (M x) a s) (leftProdB (fun j => B j x) a t ht) := by
    intro x a s t
    induction t with
    | zero => intro _; exact Commute.one_right _
    | succ t ih =>
        intro ht
        dsimp only [leftProdB]
        exact (ih (Nat.le_of_succ_le ht)).mul_right (hcomm_marg x a s _ _)
  -- Define the `2k + 1` steps (`Fin (2 * k + 2)` vertices)
  let F : Fin (2 * k + 2) → X → (∀ i : Fin (k + 1), α i) → A := fun t x a =>
    if ht : t.val ≤ k then
      (M x).effect a * rightProdB (fun j => B j x) a t.val (by omega)
    else
      marginalSuffix (M x) a (t.val - k) *
        (rightProdB (fun j => B j x) a (k + 1) le_rfl *
          leftProdB (fun j => B j x) a (t.val - k) (by omega))
  have hF0 : F 0 = fun x a => (M x).effect a := by
    funext x a; simp [F, rightProdB]
  have hFlast : F (Fin.last (2 * k + 1)) = fun x a => sandwichProd (fun j => B j x) a := by
    funext x a
    have hnot : ¬(2 * k + 1 ≤ k) := by omega
    simp only [F, Fin.val_last, hnot, ↓reduceDIte]
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [marginalSuffix_ge (M x) a (by omega), one_mul]
    have heq : leftProdB (fun j => B j x) a (2 * k + 1 - k) (by omega) =
        leftProdB (fun j => B j x) a (k + 1) le_rfl := by congr 1
    rw [heq, rightProdB_mul_leftProdB_eq_sandwich (fun j => B j x) (fun j => hB j x) a]
  -- Helper: transport `approx_mul_left_family` from `(α j × {a // a j = ...})` to `∀ i, α i`
  have hstep_from_coord : ∀ (j : Fin (k + 1)) (C : X → (∀ i, α i) → A)
      (hC : ∀ x (val : α j),
        ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a j = val),
          star (C x a) * C x a ≤ 1),
      expectNormSubSq μ φ
        (fun x a => C x a * ((M x).map (fun c => c j)).effect (a j))
        (fun x a => C x a * (B j x).effect (a j)) ≤ δ := fun j C hC => by
    have hle : expectNormSubSq μ φ
          (fun x a => C x a * ((M x).map (fun c => c j)).effect (a j))
          (fun x a => C x a * (B j x).effect (a j)) ≤
        expectNormSubSq μ φ (fun x b => ((M x).map (fun c => c j)).effect b)
          (fun x b => (B j x).effect b) := by
      unfold expectNormSubSq
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ i, α i => a j)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun val _ => ?_
      have hD : ∀ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a j = val),
          φ.norm (C x a * ((M x).map (fun c => c j)).effect (a j) -
            C x a * (B j x).effect (a j)) ^ 2 =
          (φ (star (((M x).map (fun c => c j)).effect val - (B j x).effect val) *
            (star (C x a) * C x a) *
            (((M x).map (fun c => c j)).effect val - (B j x).effect val))).re := fun a ha => by
        have haj : a j = val := (Finset.mem_filter.mp ha).2
        rw [haj, ← mul_sub, AlgState.norm_sq, star_mul]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl hD, ← Complex.re_sum, ← map_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, AlgState.norm_sq]
      simpa only [mul_one] using φ.re_apply_mono
        (star_left_conjugate_le_conjugate (hC x val)
          (((M x).map (fun c => c j)).effect val - (B j x).effect val))
    exact hle.trans (happrox j)
  -- Proof-irrelevant congruence helpers for `rightProdB` and `leftProdB`
  have hright_congr : ∀ {r₁ r₂ : ℕ} (h₁ : r₁ ≤ k + 1) (h₂ : r₂ ≤ k + 1), r₁ = r₂ →
      ∀ x a, rightProdB (fun i => B i x) a r₁ h₁ = rightProdB (fun i => B i x) a r₂ h₂ :=
    fun _ _ heq _ _ => by subst heq; rfl
  have hleft_congr : ∀ {s₁ s₂ : ℕ} (h₁ : s₁ ≤ k + 1) (h₂ : s₂ ≤ k + 1), s₁ = s₂ →
      ∀ x a, leftProdB (fun i => B i x) a s₁ h₁ = leftProdB (fun i => B i x) a s₂ h₂ :=
    fun _ _ heq _ _ => by subst heq; rfl
  -- Verify each step `t : Fin (2 * k + 1)` has error `≤ δ`
  have hstep : ∀ t : Fin (2 * k + 1), expectNormSubSq μ φ (F t.castSucc) (F t.succ) ≤ δ := by
    intro t
    by_cases ht_lt : t.val < k
    · -- First phase (`t < k`): replace `M_{k - t}` by `B_{k - t}`
      let j : Fin (k + 1) := ⟨k - t.val, by omega⟩
      let C : X → (∀ i, α i) → A := fun x a =>
        (M x).effect a * rightProdB (fun i => B i x) a t.val (by omega)
      have hF1 : F t.castSucc = fun x a => C x a * ((M x).map (fun c => c j)).effect (a j) := by
        funext x a
        have hle : t.val ≤ k := by omega
        simp only [F, Fin.val_castSucc, hle, ↓reduceDIte, C]
        rw [mul_assoc, ← (hcomm_rightB x a t.val (by omega) j (a j)).eq, ← mul_assoc,
          isProjective_effect_mul_marginal (hM x) j a]
      have hF2 : F t.succ = fun x a => C x a * (B j x).effect (a j) := by
        funext x a
        have hle : t.val + 1 ≤ k := by omega
        simp only [F, Fin.val_succ, hle, ↓reduceDIte, C, rightProdB, mul_assoc]
        rfl
      rw [hF1, hF2]
      refine hstep_from_coord j C fun x val => ?_
      -- Bound `∑_{a : a j = val} (M_a * rightProdB t)⋆ (M_a * rightProdB t) ≤ 1`
      by_cases hne : ∀ i : Fin (k + 1), Nonempty (α i)
      · let d : ∀ i : Fin (k + 1), α i := fun i => Classical.choice (hne i)
        let d' : ∀ i : Fin (k + 1), α i := Function.update d j val
        let hiProj (a : ∀ i, α i) : ∀ i : Fin (k + 1), α i :=
          fun i => if i.val < k + 1 - t.val then d' i else a i
        let tailSet := Finset.univ.filter (fun c : ∀ i, α i =>
          ∀ i : Fin (k + 1), i.val < k + 1 - t.val → c i = d' i)
        have hmaps : ∀ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a j = val),
            hiProj a ∈ tailSet := fun a _ => by
          simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, hiProj]
          intro i hi; simp [hi]
        rw [← Finset.sum_fiberwise_of_maps_to (g := hiProj) hmaps]
        have hfib_le : ∀ c ∈ tailSet,
            ∑ a ∈ (Finset.univ.filter (fun a : ∀ i, α i => a j = val)).filter
              (fun a => hiProj a = c), star (C x a) * C x a ≤
            star (rightProdB (fun i => B i x) c t.val (by omega)) *
              rightProdB (fun i => B i x) c t.val (by omega) := fun c _ => by
          have hright_eq : ∀ a ∈ (Finset.univ.filter (fun a : ∀ i, α i => a j = val)).filter
                (fun a => hiProj a = c),
              rightProdB (fun i => B i x) a t.val (by omega) =
                rightProdB (fun i => B i x) c t.val (by omega) := fun a ha => by
            have hh := (Finset.mem_filter.mp ha).2
            have hgen : ∀ r (hr : r ≤ t.val),
                rightProdB (fun i => B i x) a r (by omega) =
                  rightProdB (fun i => B i x) c r (by omega) := by
              intro r
              induction r with
              | zero => intro _; rfl
              | succ r ihr =>
                  intro hr
                  dsimp only [rightProdB]
                  rw [ihr (Nat.le_of_succ_le hr)]
                  have hge : ¬(k - r < k + 1 - t.val) := by omega
                  have heq := congrFun hh ⟨k - r, by omega⟩
                  simp only [hiProj, hge, ↓reduceIte] at heq
                  rw [heq]
            exact hgen t.val le_rfl
          have hterm : ∀ a ∈ (Finset.univ.filter (fun a : ∀ i, α i => a j = val)).filter
                (fun a => hiProj a = c),
              star (C x a) * C x a =
                star (rightProdB (fun i => B i x) c t.val (by omega)) * (M x).effect a *
                  rightProdB (fun i => B i x) c t.val (by omega) := fun a ha => by
            dsimp only [C]
            rw [hright_eq a ha, star_mul, ((M x).nonneg a).isSelfAdjoint.star_eq, mul_assoc,
              ← mul_assoc ((M x).effect a), hM x a, ← mul_assoc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
          have hsumM : ∑ a ∈ (Finset.univ.filter (fun a : ∀ i, α i => a j = val)).filter
              (fun a => hiProj a = c), (M x).effect a ≤ 1 := by
            rw [← (M x).sum_effect]
            exact Finset.sum_le_univ_sum_of_nonneg fun a => (M x).nonneg a
          simpa only [mul_one] using star_left_conjugate_le_conjugate hsumM
            (rightProdB (fun i => B i x) c t.val (by omega))
        calc
          ∑ c ∈ tailSet, ∑ a ∈ (Finset.univ.filter (fun a : ∀ i, α i => a j = val)).filter
              (fun a => hiProj a = c), star (C x a) * C x a
              ≤ ∑ c ∈ tailSet, star (rightProdB (fun i => B i x) c t.val (by omega)) *
                  rightProdB (fun i => B i x) c t.val (by omega) :=
                Finset.sum_le_sum hfib_le
          _ = 1 := sum_star_rightProdB_mul_self (fun i => B i x) (fun i => hB i x) t.val
                (by omega) d'
      · push Not at hne
        obtain ⟨i₀, hi₀⟩ := hne
        have hempty : Finset.univ.filter (fun a : ∀ i, α i => a j = val) = ∅ := by
          ext a; exact False.elim (hi₀.false (a i₀))
        rw [hempty, Finset.sum_empty]; exact zero_le_one
    · by_cases ht_eq : t.val = k
      · -- Middle step (`t = k`): replace `M_0` by `B_0`
        let j : Fin (k + 1) := ⟨0, by omega⟩
        let C : X → (∀ i, α i) → A := fun x a =>
          marginalSuffix (M x) a 1 * rightProdB (fun i => B i x) a k (by omega)
        have hF1 : F t.castSucc = fun x a => C x a * ((M x).map (fun c => c j)).effect (a j) := by
          funext x a
          have hle : t.val ≤ k := by omega
          simp only [F, Fin.val_castSucc, hle, ↓reduceDIte, C]
          rw [hright_congr _ _ ht_eq, mul_assoc,
            ← (hcomm_rightB x a k (by omega) j (a j)).eq, ← mul_assoc,
            marginalSuffix_succ_mul_marginal (hM x) a (show 0 < k + 1 by omega),
            marginalSuffix_zero]
        have hF2 : F t.succ = fun x a => C x a * (B j x).effect (a j) := by
          funext x a
          have hnot : ¬(t.val + 1 ≤ k) := by omega
          simp only [F, Fin.val_succ, hnot, ↓reduceDIte, C]
          have hsub : t.val + 1 - k = 1 := by omega
          rw [hleft_congr (by omega) (by omega) hsub, hsub]
          have hB0 : rightProdB (fun i => B i x) a (k + 1) le_rfl *
              leftProdB (fun i => B i x) a 1 (by omega) =
              rightProdB (fun i => B i x) a k (by omega) * (B j x).effect (a j) := by
            have hB_eq : ∀ {i₁ i₂ : Fin (k + 1)}, i₁ = i₂ →
                (B i₁ x).effect (a i₁) = (B i₂ x).effect (a i₂) := fun h => by subst h; rfl
            have hEq := hB_eq (Fin.ext (by dsimp only [j]; omega) :
              (⟨k - k, by omega⟩ : Fin (k + 1)) = j)
            change (rightProdB (fun i => B i x) a k (by omega) *
                (B ⟨k - k, by omega⟩ x).effect (a ⟨k - k, by omega⟩)) *
                (1 * (B j x).effect (a j)) = _
            rw [hEq, one_mul, mul_assoc, hB j x (a j)]
          rw [hB0, ← mul_assoc]
        rw [hF1, hF2]
        refine hstep_from_coord j C fun x val => ?_
        by_cases hne : ∀ i : Fin (k + 1), Nonempty (α i)
        · let d : ∀ i : Fin (k + 1), α i := fun i => Classical.choice (hne i)
          let d' : ∀ i : Fin (k + 1), α i := Function.update d j val
          have hset : Finset.univ.filter (fun a : ∀ i, α i => a j = val) =
              Finset.univ.filter (fun a : ∀ i, α i =>
                ∀ i : Fin (k + 1), i.val < k + 1 - k → a i = d' i) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ha i hi
              have hi0 : i = j := Fin.ext (by dsimp only [j]; omega)
              subst hi0; simpa [d'] using ha
            · intro h; simpa [d'] using h j (by dsimp only [j]; omega)
          rw [hset]
          calc
            ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
                  ∀ i : Fin (k + 1), i.val < k + 1 - k → a i = d' i), star (C x a) * C x a
                ≤ ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i =>
                    ∀ i : Fin (k + 1), i.val < k + 1 - k → a i = d' i),
                    star (rightProdB (fun i => B i x) a k (by omega)) *
                      rightProdB (fun i => B i x) a k (by omega) := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  dsimp only [C]
                  have hms_sq : star (marginalSuffix (M x) a 1) * marginalSuffix (M x) a 1 ≤ 1 := by
                    rw [(marginalSuffix_nonneg (M x) a 1).isSelfAdjoint.star_eq,
                      marginalSuffix_isProjective (hM x) a 1]
                    exact marginalSuffix_le_one (M x) a 1
                  simpa only [star_mul, mul_assoc, mul_one] using
                    star_left_conjugate_le_conjugate hms_sq
                      (rightProdB (fun i => B i x) a k (by omega))
            _ = 1 := sum_star_rightProdB_mul_self (fun i => B i x) (fun i => hB i x) k
                  (by omega) d'
        · push Not at hne
          obtain ⟨i₀, hi₀⟩ := hne
          have hempty : Finset.univ.filter (fun a : ∀ i, α i => a j = val) = ∅ := by
            ext a; exact False.elim (hi₀.false (a i₀))
          rw [hempty, Finset.sum_empty]; exact zero_le_one
      · -- Second phase (`k < t ≤ 2k`): `s = t - k ∈ {1, ..., k}`, replace `M_s` by `B_s`
        let s : ℕ := t.val - k
        have hs_pos : 1 ≤ s := by dsimp only [s]; omega
        have hs_le : s ≤ k := by dsimp only [s]; omega
        let j : Fin (k + 1) := ⟨s, by omega⟩
        let C : X → (∀ i, α i) → A := fun x a =>
          marginalSuffix (M x) a (s + 1) *
            (rightProdB (fun i => B i x) a (k + 1) le_rfl *
              leftProdB (fun i => B i x) a s (by omega))
        have hF1 : F t.castSucc = fun x a => C x a * ((M x).map (fun c => c j)).effect (a j) := by
          funext x a
          have hnot : ¬(t.val ≤ k) := by omega
          simp only [F, Fin.val_castSucc, hnot, ↓reduceDIte, C]
          have hcomm_rl : Commute (((M x).map (fun c => c j)).effect (a j))
              (rightProdB (fun i => B i x) a (k + 1) le_rfl *
                leftProdB (fun i => B i x) a s (by omega)) :=
            (hcomm_rightB x a (k + 1) le_rfl j (a j)).mul_right
              (hcomm_leftB x a s (by omega) j (a j))
          conv_rhs => rw [mul_assoc, ← hcomm_rl.eq, ← mul_assoc]
          have hms := marginalSuffix_succ_mul_marginal (hM x) a (show s < k + 1 by omega)
          rw [hms]
        have hF2 : F t.succ = fun x a => C x a * (B j x).effect (a j) := by
          funext x a
          have hnot : ¬(t.val + 1 ≤ k) := by omega
          simp only [F, Fin.val_succ, hnot, ↓reduceDIte, C]
          have hsub : t.val + 1 - k = s + 1 := by dsimp only [s]; omega
          rw [hleft_congr (by omega) (by omega) hsub, hsub]
          change marginalSuffix (M x) a (s + 1) *
              (rightProdB (fun i => B i x) a (k + 1) le_rfl *
                (leftProdB (fun i => B i x) a s (by omega) * (B j x).effect (a j))) = _
          simp only [mul_assoc]
        rw [hF1, hF2]
        refine hstep_from_coord j C fun x val => ?_
        calc
          ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a j = val), star (C x a) * C x a
              ≤ ∑ a ∈ Finset.univ.filter (fun a : ∀ i, α i => a j = val),
                  star (rightProdB (fun i => B i x) a (k + 1) le_rfl *
                    leftProdB (fun i => B i x) a s (by omega)) *
                  (rightProdB (fun i => B i x) a (k + 1) le_rfl *
                    leftProdB (fun i => B i x) a s (by omega)) := by
                refine Finset.sum_le_sum fun a _ => ?_
                dsimp only [C]
                have hms_sq : star (marginalSuffix (M x) a (s + 1)) *
                    marginalSuffix (M x) a (s + 1) ≤ 1 := by
                  rw [(marginalSuffix_nonneg (M x) a (s + 1)).isSelfAdjoint.star_eq,
                    marginalSuffix_isProjective (hM x) a (s + 1)]
                  exact marginalSuffix_le_one (M x) a (s + 1)
                simpa only [star_mul, mul_assoc, mul_one] using
                  star_left_conjugate_le_conjugate hms_sq
                    (rightProdB (fun i => B i x) a (k + 1) le_rfl *
                      leftProdB (fun i => B i x) a s (by omega))
          _ ≤ 1 := sum_star_sandwich_partial_le_one (fun i => B i x) (fun i => hB i x) s hs_le val
  have hchain := approx_chain_rule μ φ F (fun _ => δ) hstep
  rw [hF0, hFlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ← sq] at hchain
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = ((2 * (k + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * k + 1 = 2 * (k + 1) - 1 by omega)
  rwa [hcast] at hchain

end GeneralAlgebra

end CslibFrontier.Quantum
