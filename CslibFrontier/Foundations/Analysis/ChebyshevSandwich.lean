module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Sandwiching Polynomials for Step Indicators

Constructs explicit degree-`≤ 4mr` real upper and lower sandwiching polynomials `Ppos`, `Pneg`
approximating the step function `1_{z ≥ 0}` with transition width `2η = 12 / r` and polynomial
tail error `2 (8 z)^{4mr}`, by integrating an even power of a Chebyshev kernel of the second kind.

## Main results

* `exists_step_sandwich_polys`: degree-`≤ 4mr` upper and lower sandwiching polynomials for
  `1_{z ≥ 0}`.
-/

public section

open scoped BigOperators
open Polynomial

namespace CslibFrontier.Foundations.Analysis

/-! ### Chebyshev polynomial bounds and polynomial antiderivatives -/

private theorem continuous_poly_eval (Q : ℝ[X]) : Continuous (fun u : ℝ => Q.eval u) := by
  have heq : (fun u : ℝ => Q.eval u) =
      fun u => ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * u ^ i := by
    ext u; exact Q.eval_eq_sum_range u
  rw [heq]
  induction (Finset.range (Q.natDegree + 1)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun u : ℝ => ∑ i ∈ insert a s, Q.coeff i * u ^ i) =
        fun u => Q.coeff a * u ^ a + ∑ i ∈ s, Q.coeff i * u ^ i := by
      ext u; exact Finset.sum_insert ha
    rw [hfun]
    exact (continuous_const.mul (continuous_pow a)).add ih

/-- Formal antiderivative of a real polynomial. -/
private noncomputable def polyAntideriv (Q : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * Polynomial.X ^ (i + 1)

private theorem natDegree_polyAntideriv_le (Q : ℝ[X]) :
    (polyAntideriv Q).natDegree ≤ Q.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi_le : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private theorem hasDerivAt_polyAntideriv (Q : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => (polyAntideriv Q).eval t) (Q.eval x) x := by
  have heval : (fun t => (polyAntideriv Q).eval t) =
      fun t => ∑ i ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * t ^ (i + 1) := by
    ext t
    dsimp only [polyAntideriv]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [heval, Polynomial.eval_eq_sum_range]
  have hsum : HasDerivAt
      (fun t => ∑ i ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * t ^ (i + 1))
      (∑ i ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * (((i + 1 : ℕ) : ℝ) * x ^ i)) x := by
    simpa using HasDerivAt.fun_sum (u := Finset.range (Q.natDegree + 1))
      (fun i _ => (hasDerivAt_pow (i + 1) x).const_mul (Q.coeff i / ((i + 1 : ℕ) : ℝ)))
  convert hsum using 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private theorem integral_poly_eq_sub_antideriv (Q : ℝ[X]) (a b : ℝ) :
    ∫ u in a..b, Q.eval u = (polyAntideriv Q).eval b - (polyAntideriv Q).eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_polyAntideriv Q x) ((continuous_poly_eval Q).intervalIntegrable a b)

/-- Global growth bound for Chebyshev polynomials of the second kind:
`|U_j(w)| ≤ (2 |w| + 1)^j` for all `j : ℕ` and `w : ℝ`. -/
private theorem abs_chebyshev_U_le (j : ℕ) (w : ℝ) :
    |(Polynomial.Chebyshev.U ℝ (j : ℤ)).eval w| ≤ (2 * |w| + 1) ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, abs_mul, pow_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  | more j ih0 ih1 =>
    have hstep : Polynomial.Chebyshev.U ℝ ((j + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ) -
        Polynomial.Chebyshev.U ℝ (j : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.U_add_two ℝ (j : ℤ)
    rw [hstep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have hge1 : 1 ≤ 2 * |w| + 1 := by linarith [abs_nonneg w]
    have hpow : (2 * |w| + 1) ^ j ≤ (2 * |w| + 1) ^ (j + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by linarith [abs_nonneg w] : (0 : ℝ) ≤ 2 * |w| + 1) j]
    calc
      |2 * w * (Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).eval w -
          (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval w|
          ≤ |2 * w * (Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).eval w| +
            |(Polynomial.Chebyshev.U ℝ (j : ℤ)).eval w| := abs_sub _ _
      _ = 2 * |w| * |(Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).eval w| +
            |(Polynomial.Chebyshev.U ℝ (j : ℤ)).eval w| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |w| * (2 * |w| + 1) ^ (j + 1) + (2 * |w| + 1) ^ j := by gcongr
      _ ≤ 2 * |w| * (2 * |w| + 1) ^ (j + 1) + (2 * |w| + 1) ^ (j + 1) := by linarith
      _ = (2 * |w| + 1) ^ (j + 2) := by rw [pow_succ]; ring

/-- The Chebyshev kernel polynomial `Q(u) = (U_{r-1}(1 - u^2 / 2))^(2m)`. -/
private noncomputable def chebyshevKernel (r m : ℕ) : ℝ[X] :=
  ((Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).comp
    (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2)) ^ (2 * m)

private theorem chebyshevKernel_eval (r m : ℕ) (u : ℝ) :
    (chebyshevKernel r m).eval u =
      ((Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)) ^ (2 * m) := by
  simp only [chebyshevKernel, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring_nf

private theorem chebyshevKernel_eval_nonneg (r m : ℕ) (u : ℝ) :
    0 ≤ (chebyshevKernel r m).eval u := by
  rw [chebyshevKernel_eval]
  exact Even.pow_nonneg (even_two_mul m) _

private theorem chebyshevKernel_eval_neg (r m : ℕ) (u : ℝ) :
    (chebyshevKernel r m).eval (-u) = (chebyshevKernel r m).eval u := by
  simp [chebyshevKernel_eval]

private theorem natDegree_chebyshevKernel_le (r m : ℕ) :
    (chebyshevKernel r m).natDegree ≤ 4 * m * (r - 1) := by
  unfold chebyshevKernel
  refine le_trans (Polynomial.natDegree_pow_le) ?_
  refine le_trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_comp_le)) ?_
  rw [Polynomial.Chebyshev.natDegree_U_natCast]
  have hdeg2 : (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
  have h1 := Nat.mul_le_mul_left (r - 1) hdeg2
  have h2 := Nat.mul_le_mul_left (2 * m) h1
  linarith

private theorem chebyshevKernel_eval_le_outer (r m : ℕ) {u : ℝ} (hu : (1 / 2 : ℝ) ≤ |u|) :
    (chebyshevKernel r m).eval u ≤ (4 * |u|) ^ (4 * m * (r - 1)) := by
  rw [chebyshevKernel_eval]
  have hU := abs_chebyshev_U_le (r - 1) (1 - u ^ 2 / 2)
  have harg : 2 * |1 - u ^ 2 / 2| + 1 ≤ (4 * |u|) ^ 2 := by
    have habs : |1 - u ^ 2 / 2| ≤ 1 + u ^ 2 / 2 := by
      calc
        |1 - u ^ 2 / 2| ≤ |1| + |u ^ 2 / 2| := abs_sub _ _
        _ = 1 + u ^ 2 / 2 := by rw [abs_one, abs_of_nonneg (by positivity)]
    have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have h14 : (1 / 4 : ℝ) ≤ |u| ^ 2 := by nlinarith
    nlinarith
  have hbase : |(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| ≤
      (4 * |u|) ^ (2 * (r - 1)) := by
    refine le_trans hU ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith [abs_nonneg (1 - u ^ 2 / 2)]) harg (r - 1)
  have hev : Even (2 * m) := even_two_mul m
  rw [← hev.pow_abs]
  calc
    |(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| ^ (2 * m)
        ≤ ((4 * |u|) ^ (2 * (r - 1))) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hbase _
    _ = (4 * |u|) ^ (4 * m * (r - 1)) := by rw [← pow_mul]; congr 1; ring

/-- Trigonometric angle relation for `w = 1 - u^2 / 2` on `u ∈ [0, 1]`. -/
private theorem arccos_one_sub_sq_div_two_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ Real.arccos (1 - u ^ 2 / 2) ∧ Real.arccos (1 - u ^ 2 / 2) ≤ Real.pi / 2 * u := by
  have hw0 : (0 : ℝ) ≤ 1 - u ^ 2 / 2 := by nlinarith
  have hw1 : 1 - u ^ 2 / 2 ≤ 1 := by nlinarith
  set θ : ℝ := Real.arccos (1 - u ^ 2 / 2) with hθ_def
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_half : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hw0
  have hcos : Real.cos θ = 1 - u ^ 2 / 2 := Real.cos_arccos (by linarith) hw1
  constructor
  · by_cases hθz : θ = 0
    · rw [hθz, Real.cos_zero] at hcos
      have hu0' : u ^ 2 = 0 := by linarith
      have : u = 0 := sq_eq_zero_iff.mp hu0'
      linarith
    · have hlt := Real.one_sub_sq_div_two_lt_cos hθz
      rw [hcos] at hlt
      have hsq : u ^ 2 ≤ θ ^ 2 := by linarith
      nlinarith
  · -- `u^2 / 2 = 1 - cos θ = 2 sin^2 (θ/2) ≥ 2 ((2/π)(θ/2))^2 = (2/π^2) θ^2`
    -- Wait: `1 - cos θ = 2 sin(θ/2)^2`, and `2/π * (θ/2) ≤ sin(θ/2)` by Jordan's inequality.
    have hsin_lb : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])
    have h1cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hring : 2 * (θ / 2) = θ := by ring
      rw [hring] at h2
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hu_sq : u ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by linarith
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hu_eq : u = 2 * Real.sin (θ / 2) := by nlinarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h2u : (2 / Real.pi) * θ ≤ u := by linarith
    rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 / Real.pi by positivity)]
    have hcancel : (2 / Real.pi) * (Real.pi / 2 * u) = u := by field_simp
    linarith

/-- Lower bound on `chebyshevKernel` near `0`: for `r ≥ 1` and `u ∈ [0, 1 / (2r)]`,
`Q(u) ≥ ((2 / π) * r)^(2m)`. -/
private theorem chebyshevKernel_eval_ge_inner {r m : ℕ} (hr : 1 ≤ r) {u : ℝ}
    (hu0 : 0 ≤ u) (hur : u ≤ 1 / (2 * (r : ℝ))) :
    ((2 / Real.pi) * (r : ℝ)) ^ (2 * m) ≤ (chebyshevKernel r m).eval u := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hu1 : u ≤ 1 := by
    have : 1 / (2 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    linarith
  rw [chebyshevKernel_eval]
  have hU_ge : (2 / Real.pi) * (r : ℝ) ≤
      (Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2) := by
    by_cases huz : u = 0
    · subst huz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
        Polynomial.Chebyshev.U_eval_one, Int.cast_natCast]
      have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
        rw [Nat.cast_sub hr, Nat.cast_one]; ring
      rw [hcast]
      have h2pi : 2 / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        exact Real.two_le_pi
      nlinarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
      set θ : ℝ := Real.arccos (1 - u ^ 2 / 2) with hθ_def
      have ⟨hθ_lb, hθ_ub⟩ := arccos_one_sub_sq_div_two_bounds hu0 hu1
      have hθ_pos : 0 < θ := lt_of_lt_of_le hu_pos hθ_lb
      have hcos : Real.cos θ = 1 - u ^ 2 / 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
      have hrθ_le : (r : ℝ) * θ ≤ Real.pi / 2 := by
        have h1 : (r : ℝ) * θ ≤ (r : ℝ) * (Real.pi / 2 * (1 / (2 * (r : ℝ)))) := by
          have h2 : θ ≤ Real.pi / 2 * (1 / (2 * (r : ℝ))) :=
            le_trans hθ_ub (mul_le_mul_of_nonneg_left hur (by positivity))
          exact mul_le_mul_of_nonneg_left h2 hr_pos.le
        have hsimpl : (r : ℝ) * (Real.pi / 2 * (1 / (2 * (r : ℝ)))) = Real.pi / 4 := by
          field_simp; ring
        linarith [Real.pi_pos]
      have hsin_rθ : (2 / Real.pi) * ((r : ℝ) * θ) ≤ Real.sin ((r : ℝ) * θ) :=
        Real.mul_le_sin (by positivity) hrθ_le
      have hsin_θ_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
      have hθ_le_pi2 : θ ≤ Real.pi / 2 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith
      have hsin_θ_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ_le_pi2 (by linarith [Real.pi_pos]))
      have hUcos := Polynomial.Chebyshev.U_real_cos θ ((r - 1 : ℕ) : ℤ)
      have hr_cast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
        rw [Nat.cast_sub hr, Nat.cast_one]; ring
      rw [hcos] at hUcos
      have hUcos' : (Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2) *
          Real.sin θ = Real.sin ((r : ℝ) * θ) := by
        simpa [Int.cast_add, Int.cast_natCast, Int.cast_one, hr_cast] using hUcos
      have hmul : (2 / Real.pi) * (r : ℝ) * Real.sin θ ≤
          (Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2) * Real.sin θ := by
        rw [hUcos']
        have h1 : (2 / Real.pi) * (r : ℝ) * Real.sin θ ≤ (2 / Real.pi) * (r : ℝ) * θ :=
          mul_le_mul_of_nonneg_left hsin_θ_le (by positivity)
        linarith
      exact le_of_mul_le_mul_right hmul hsin_θ_pos
  exact pow_le_pow_left₀ (by positivity) hU_ge (2 * m)

/-- Upper bound on `chebyshevKernel` away from `0`: for `r ≥ 1` and `u ∈ (0, 1]`,
`Q(u) ≤ (π / (2 u))^(2m)`. -/
private theorem chebyshevKernel_eval_le_tail {r m : ℕ} (_hr : 1 ≤ r) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (chebyshevKernel r m).eval u ≤ (Real.pi / (2 * u)) ^ (2 * m) := by
  rw [chebyshevKernel_eval]
  set θ : ℝ := Real.arccos (1 - u ^ 2 / 2) with hθ_def
  have ⟨hθ_lb, _⟩ := arccos_one_sub_sq_div_two_bounds hu0.le hu1
  have hθ_le_pi2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by nlinarith)
  have hθ_pos : 0 < θ := lt_of_lt_of_le hu0 hθ_lb
  have hcos : Real.cos θ = 1 - u ^ 2 / 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin_lb : (2 / Real.pi) * u ≤ Real.sin θ := by
    have h1 := Real.mul_le_sin hθ_pos.le hθ_le_pi2
    have h2 : (2 / Real.pi) * u ≤ (2 / Real.pi) * θ :=
      mul_le_mul_of_nonneg_left hθ_lb (by positivity)
    linarith
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin_lb
  have hUcos := Polynomial.Chebyshev.U_real_cos θ ((r - 1 : ℕ) : ℤ)
  rw [hcos] at hUcos
  have hUabs : |(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| ≤
      Real.pi / (2 * u) := by
    have hprod : |(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| *
        Real.sin θ ≤ 1 := by
      rw [← abs_of_pos hsin_pos, ← abs_mul, hUcos]
      exact Real.abs_sin_le_one _
    have h2u_pos : 0 < (2 / Real.pi) * u := by positivity
    have hprod2 : |(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| *
        ((2 / Real.pi) * u) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hsin_lb (abs_nonneg _)) hprod
    rw [le_div_iff₀ (by positivity)]
    have hrew : |(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| * (2 * u) =
        Real.pi * (|(Polynomial.Chebyshev.U ℝ ((r - 1 : ℕ) : ℤ)).eval (1 - u ^ 2 / 2)| *
          ((2 / Real.pi) * u)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [hrew]
    nlinarith [Real.pi_pos]
  have hev : Even (2 * m) := even_two_mul m
  rw [← hev.pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hUabs (2 * m)

/-- Lower bound on the normalizing integral `J = ∫_{-1/2}^{1/2} Q(u) du`. -/
private theorem chebyshevKernel_integral_ge {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1) ≤
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (chebyshevKernel r m).eval u := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hstep : 1 / (2 * (r : ℝ)) ≤ (1 / 2 : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hQcont := continuous_poly_eval (chebyshevKernel r m)
  have hsplit1 :
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (chebyshevKernel r m).eval u =
      (∫ u in (-1 / 2 : ℝ)..(0 : ℝ), (chebyshevKernel r m).eval u) +
      (∫ u in (0 : ℝ)..(1 / 2 : ℝ), (chebyshevKernel r m).eval u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hQcont.intervalIntegrable _ _) (hQcont.intervalIntegrable _ _)).symm
  have hsplit2 :
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (chebyshevKernel r m).eval u =
      (∫ u in (0 : ℝ)..(1 / (2 * (r : ℝ))), (chebyshevKernel r m).eval u) +
      (∫ u in (1 / (2 * (r : ℝ)))..(1 / 2 : ℝ), (chebyshevKernel r m).eval u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hQcont.intervalIntegrable _ _) (hQcont.intervalIntegrable _ _)).symm
  have hnn1 : 0 ≤ ∫ u in (-1 / 2 : ℝ)..(0 : ℝ), (chebyshevKernel r m).eval u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => chebyshevKernel_eval_nonneg r m u)
  have hnn2 : 0 ≤ ∫ u in (1 / (2 * (r : ℝ)))..(1 / 2 : ℝ), (chebyshevKernel r m).eval u :=
    intervalIntegral.integral_nonneg hstep (fun u _ => chebyshevKernel_eval_nonneg r m u)
  have hinner :
      ∫ u in (0 : ℝ)..(1 / (2 * (r : ℝ))), ((2 / Real.pi) * (r : ℝ)) ^ (2 * m) ≤
      ∫ u in (0 : ℝ)..(1 / (2 * (r : ℝ))), (chebyshevKernel r m).eval u :=
    intervalIntegral.integral_mono_on (by positivity)
      intervalIntegrable_const (hQcont.intervalIntegrable _ _)
      (fun u hu => chebyshevKernel_eval_ge_inner hr hu.1 hu.2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hinner
  have heq : 1 / (2 * (r : ℝ)) * ((2 / Real.pi) * (r : ℝ)) ^ (2 * m) =
      (1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1) := by
    have h2m : 1 ≤ 2 * m := by omega
    rw [mul_pow]
    have hpow : (r : ℝ) ^ (2 * m) = (r : ℝ) * (r : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    field_simp
  linarith

/-- Upper bound on the tail integral `∫_η^{1/2} Q(u) du`. -/
private theorem chebyshevKernel_tail_integral_le {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∫ u in η..(1 / 2 : ℝ), (chebyshevKernel r m).eval u ≤
      (Real.pi / 2) ^ (2 * m) / (((2 * m - 1 : ℕ) : ℝ) * η ^ (2 * m - 1)) := by
  have hQcont := continuous_poly_eval (chebyshevKernel r m)
  have hcont_pow :
      ContinuousOn (fun u : ℝ => (Real.pi / (2 * u)) ^ (2 * m)) (Set.uIcc η (1 / 2)) := by
    have hsub : Set.uIcc η (1 / 2) = Set.Icc η (1 / 2) := Set.uIcc_of_le hη1
    rw [hsub]
    refine ContinuousOn.pow ?_ _
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id) ?_
    intro u hu
    have : 0 < u := lt_of_lt_of_le hη0 hu.1
    positivity
  have hmono :
      ∫ u in η..(1 / 2 : ℝ), (chebyshevKernel r m).eval u ≤
      ∫ u in η..(1 / 2 : ℝ), (Real.pi / (2 * u)) ^ (2 * m) :=
    intervalIntegral.integral_mono_on hη1 (hQcont.intervalIntegrable _ _)
      (hcont_pow.intervalIntegrable) (fun u hu =>
        chebyshevKernel_eval_le_tail hr (lt_of_lt_of_le hη0 hu.1) (le_trans hu.2 (by norm_num)))
  -- Compute `∫_η^{1/2} (π / (2 u))^(2m) du` explicitly via FTC.
  set d : ℕ := 2 * m - 1 with hd_def
  have hd1 : 1 ≤ d := by omega
  have hd_add : d + 1 = 2 * m := by omega
  let G : ℝ → ℝ := fun u => -((Real.pi / 2) ^ (2 * m) / ((d : ℝ) * u ^ d))
  have hderiv : ∀ u ∈ Set.uIcc η (1 / 2 : ℝ),
      HasDerivAt G ((Real.pi / (2 * u)) ^ (2 * m)) u := by
    intro u hu
    rw [Set.uIcc_of_le hη1] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hη0 hu.1
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hpow_ne : u ^ d ≠ 0 := pow_ne_zero d hu_ne
    have hinv : HasDerivAt (fun t : ℝ => (t ^ d)⁻¹) (-((d : ℝ) * u ^ (d - 1)) / (u ^ d) ^ 2) u :=
      (hasDerivAt_pow d u).inv hpow_ne
    have hG_eq : G = fun t : ℝ => (-(Real.pi / 2) ^ (2 * m) / (d : ℝ)) * (t ^ d)⁻¹ := by
      ext t; simp [G, div_eq_mul_inv]; ring
    rw [hG_eq]
    convert hinv.const_mul (-(Real.pi / 2) ^ (2 * m) / (d : ℝ)) using 1
    have hpow_eq : u ^ (d - 1) / (u ^ d) ^ 2 = (u ^ (2 * m))⁻¹ := by
      rw [← hd_add]
      have h1 : (u ^ d) ^ 2 = u ^ (d - 1) * u ^ (d + 1) := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      rw [h1]
      have hne1 : u ^ (d - 1) ≠ 0 := pow_ne_zero _ hu_ne
      have hne2 : u ^ (d + 1) ≠ 0 := pow_ne_zero _ hu_ne
      field_simp
    have hpi_eq : (Real.pi / (2 * u)) ^ (2 * m) = (Real.pi / 2) ^ (2 * m) * (u ^ (2 * m))⁻¹ := by
      rw [show Real.pi / (2 * u) = (Real.pi / 2) * u⁻¹ by ring, mul_pow, inv_pow]
    rw [hpi_eq]
    have hrew : (-(Real.pi / 2) ^ (2 * m) / (d : ℝ)) * (-((d : ℝ) * u ^ (d - 1)) / (u ^ d) ^ 2) =
        (Real.pi / 2) ^ (2 * m) * (u ^ (d - 1) / (u ^ d) ^ 2) := by
      field_simp
    rw [hrew, hpow_eq]
  have hint : ∫ u in η..(1 / 2 : ℝ), (Real.pi / (2 * u)) ^ (2 * m) = G (1 / 2) - G η :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_pow.intervalIntegrable
  refine le_trans hmono ?_
  rw [hint]
  have hGhalf : G (1 / 2) ≤ 0 := by
    simp only [G]
    have : 0 ≤ (Real.pi / 2) ^ (2 * m) / ((d : ℝ) * (1 / 2 : ℝ) ^ d) := by positivity
    linarith
  have hGη : -G η = (Real.pi / 2) ^ (2 * m) / (((2 * m - 1 : ℕ) : ℝ) * η ^ (2 * m - 1)) := by
    simp [G, hd_def]
  linarith

/-- Even symmetry of the tail integral: `∫_{-1/2}^{-η} Q(u) du = ∫_η^{1/2} Q(u) du`. -/
private theorem chebyshevKernel_left_tail_eq (r m : ℕ) (η : ℝ) :
    ∫ u in (-1 / 2 : ℝ)..(-η), (chebyshevKernel r m).eval u =
      ∫ u in η..(1 / 2 : ℝ), (chebyshevKernel r m).eval u := by
  have h := intervalIntegral.integral_comp_neg (f := fun u => (chebyshevKernel r m).eval u)
    (a := (-1 / 2 : ℝ)) (b := -η)
  simp only [chebyshevKernel_eval_neg, neg_neg] at h
  have h12 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
  rw [h12] at h
  exact h

/-! ### Sandwiching polynomials `P_+` and `P_-` for `1_{z ≥ 0}` -/

/-- Existence of degree-`≤ 4mr` upper and lower sandwiching polynomials for `1_{z ≥ 0}`
with sharp transition width `2η` and polynomial tail `2 (8z)^{4mr}`. -/
theorem exists_step_sandwich_polys {k m r : ℕ}
    (hk : 4000000 ≤ k) (hm3 : 3 ≤ m) (hkm : (k : ℝ) ≤ (2 : ℝ) ^ (m - 2)) (hr24 : 24 ≤ r) :
    let η : ℝ := 6 / (r : ℝ)
    let s : ℕ := 4 * m * r
    ∃ Ppos Pneg : ℝ[X],
      Ppos.natDegree ≤ s ∧ Pneg.natDegree ≤ s ∧
      (∀ z : ℝ, (if 0 ≤ z then (1 : ℝ) else 0) ≤ Ppos.eval z) ∧
      (∀ z : ℝ, Ppos.eval z - (if 0 ≤ z then (1 : ℝ) else 0) ≤
        2 / (k : ℝ) + 2 * (8 * z) ^ s + (if -2 * η < z ∧ z < 0 then (1 : ℝ) else 0)) ∧
      (∀ z : ℝ, Pneg.eval z ≤ (if 0 ≤ z then (1 : ℝ) else 0)) ∧
      (∀ z : ℝ, (if 0 ≤ z then (1 : ℝ) else 0) - Pneg.eval z ≤
        2 / (k : ℝ) + 2 * (8 * z) ^ s + (if 0 ≤ z ∧ z < 2 * η then (1 : ℝ) else 0)) := by
  intro η s
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    dsimp only [η]
    rw [div_le_div_iff₀ hr_pos (by norm_num)]
    have : (24 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr24
    linarith
  let Q : ℝ[X] := chebyshevKernel r m
  set J : ℝ := ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Q.eval u with hJ_def
  have hJ_lb : (1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1) ≤ J :=
    chebyshevKernel_integral_ge (by omega) (by omega)
  have hJ_ge1 : 1 ≤ J := by
    refine le_trans ?_ hJ_lb
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_lt_four]
    have hr12 : (12 : ℝ) ≤ (r : ℝ) := by
      have : (24 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr24
      linarith
    have hpow1 : (1 / 2 : ℝ) ^ (2 * m) ≤ (2 / Real.pi) ^ (2 * m) :=
      pow_le_pow_left₀ (by norm_num) h2pi (2 * m)
    have hpow2 : (12 : ℝ) ^ (2 * m - 1) ≤ (r : ℝ) ^ (2 * m - 1) :=
      pow_le_pow_left₀ (by norm_num) hr12 (2 * m - 1)
    have hprod : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) * (12 : ℝ) ^ (2 * m - 1) ≤
        (1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1) := by gcongr
    have hnum : (1 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) * (12 : ℝ) ^ (2 * m - 1) := by
      have hrew : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) * (12 : ℝ) ^ (2 * m - 1) =
          (1 / 4 : ℝ) * (6 : ℝ) ^ (2 * m - 1) := by
        have h1 : (1 / 2 : ℝ) ^ (2 * m) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 1) := by
          conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h1]
        calc
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 1)) * (12 : ℝ) ^ (2 * m - 1)
              = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * 12) ^ (2 * m - 1) := by rw [mul_pow]; ring
          _ = (1 / 4 : ℝ) * (6 : ℝ) ^ (2 * m - 1) := by norm_num
      rw [hrew]
      have h6 : (6 : ℝ) ^ 1 ≤ (6 : ℝ) ^ (2 * m - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [pow_one (6 : ℝ)]
    linarith
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one hJ_ge1
  -- Define `F_poly` so `F_poly.eval w = (1 / J) * ∫ u in (-1/2)..w, Q.eval u`.
  let F_poly : ℝ[X] :=
    Polynomial.C (1 / J) * (polyAntideriv Q - Polynomial.C ((polyAntideriv Q).eval (-1 / 2)))
  have hF_eval : ∀ w : ℝ, F_poly.eval w = (1 / J) * ∫ u in (-1 / 2 : ℝ)..w, Q.eval u := by
    intro w
    simp only [F_poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
    rw [integral_poly_eq_sub_antideriv]
  have hF_deg : F_poly.natDegree ≤ s := by
    dsimp only [F_poly]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_left]
    have h1 := natDegree_polyAntideriv_le Q
    have h2 := natDegree_chebyshevKernel_le r m
    have h3 : 4 * m * (r - 1) + 1 ≤ 4 * m * r := by
      have : 4 * m * r = 4 * m * (r - 1) + 4 * m := by
        calc
          4 * m * r = 4 * m * ((r - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 4 * m * (r - 1) + 4 * m := by ring
      omega
    exact le_trans (le_trans h1 (Nat.add_le_add_right h2 1)) h3
  have hQcont := continuous_poly_eval Q
  have hF_mono : Monotone (fun w => F_poly.eval w) := by
    intro a b hab
    change F_poly.eval a ≤ F_poly.eval b
    rw [hF_eval a, hF_eval b]
    have hadd : ∫ u in (-1 / 2 : ℝ)..b, Q.eval u =
        (∫ u in (-1 / 2 : ℝ)..a, Q.eval u) + (∫ u in a..b, Q.eval u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hQcont.intervalIntegrable _ _) (hQcont.intervalIntegrable _ _)).symm
    have hnn : 0 ≤ ∫ u in a..b, Q.eval u :=
      intervalIntegral.integral_nonneg hab (fun u _ => chebyshevKernel_eval_nonneg r m u)
    rw [hadd]
    nlinarith [one_div_pos.mpr hJ_pos]
  have hF_neg_half : F_poly.eval (-1 / 2) = 0 := by rw [hF_eval]; simp
  have hF_pos_half : F_poly.eval (1 / 2) = 1 := by
    rw [hF_eval, ← hJ_def, one_div_mul_cancel hJ_pos.ne']
  -- Tail probability bound: `(1/J) * ∫_η^{1/2} Q(u) du ≤ 1 / (2k)`.
  have htail : (1 / J) * ∫ u in η..(1 / 2 : ℝ), Q.eval u ≤ 1 / (2 * (k : ℝ)) := by
    have hnum := chebyshevKernel_tail_integral_le (r := r) (m := m) (by omega) (by omega)
      hη_pos (by linarith)
    have h1 : (1 / J) * ∫ u in η..(1 / 2 : ℝ), Q.eval u ≤
        ((Real.pi / 2) ^ (2 * m) / (((2 * m - 1 : ℕ) : ℝ) * η ^ (2 * m - 1))) /
          ((1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1)) := by
      rw [one_div_mul_eq_div]
      exact div_le_div₀ (by positivity) hnum (by positivity) hJ_lb
    refine le_trans h1 ?_
    have hrη : (r : ℝ) * η = 6 := by dsimp only [η]; field_simp
    have hrew : ((Real.pi / 2) ^ (2 * m) / (((2 * m - 1 : ℕ) : ℝ) * η ^ (2 * m - 1))) /
          ((1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1)) =
        (2 * (Real.pi ^ 2 / 4) / ((2 * m - 1 : ℕ) : ℝ)) *
          (Real.pi ^ 2 / (4 * ((r : ℝ) * η))) ^ (2 * m - 1) := by
      have hpow_pi : (Real.pi / 2) ^ (2 * m) / (2 / Real.pi) ^ (2 * m) =
          (Real.pi ^ 2 / 4) ^ (2 * m) := by
        rw [← div_pow]; congr 1; field_simp; ring
      have hsplit : (Real.pi ^ 2 / 4) ^ (2 * m) =
          (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 4) ^ (2 * m - 1) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
      have hmul_pow : η ^ (2 * m - 1) * (r : ℝ) ^ (2 * m - 1) = ((r : ℝ) * η) ^ (2 * m - 1) := by
        rw [← mul_pow, mul_comm]
      have hdiv_pow : (Real.pi ^ 2 / 4) ^ (2 * m - 1) / ((r : ℝ) * η) ^ (2 * m - 1) =
          (Real.pi ^ 2 / (4 * ((r : ℝ) * η))) ^ (2 * m - 1) := by
        rw [← div_pow]; congr 1; ring
      have h2m1_ne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ 2 * m - 1 := by omega
        positivity
      have hpi2_ne : (2 / Real.pi) ^ (2 * m) ≠ 0 := by positivity
      have hr_pow_ne : (r : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
      have hη_pow_ne : η ^ (2 * m - 1) ≠ 0 := by positivity
      calc
        ((Real.pi / 2) ^ (2 * m) / (((2 * m - 1 : ℕ) : ℝ) * η ^ (2 * m - 1))) /
            ((1 / 2 : ℝ) * (2 / Real.pi) ^ (2 * m) * (r : ℝ) ^ (2 * m - 1))
            = (2 / ((2 * m - 1 : ℕ) : ℝ)) *
              ((Real.pi / 2) ^ (2 * m) / (2 / Real.pi) ^ (2 * m)) /
              (η ^ (2 * m - 1) * (r : ℝ) ^ (2 * m - 1)) := by field_simp
        _ = (2 / ((2 * m - 1 : ℕ) : ℝ)) * ((Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 4) ^ (2 * m - 1)) /
              ((r : ℝ) * η) ^ (2 * m - 1) := by rw [hpow_pi, hsplit, hmul_pow]
        _ = (2 * (Real.pi ^ 2 / 4) / ((2 * m - 1 : ℕ) : ℝ)) *
              ((Real.pi ^ 2 / 4) ^ (2 * m - 1) / ((r : ℝ) * η) ^ (2 * m - 1)) := by ring
        _ = (2 * (Real.pi ^ 2 / 4) / ((2 * m - 1 : ℕ) : ℝ)) *
              (Real.pi ^ 2 / (4 * ((r : ℝ) * η))) ^ (2 * m - 1) := by rw [hdiv_pow]
    rw [hrew, hrη]
    have hpi_sq : Real.pi ^ 2 < 10 := by
      have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
      nlinarith [Real.pi_pos]
    have hbase : Real.pi ^ 2 / (4 * 6) ≤ 1 / 2 := by linarith
    have hpref : 2 * (Real.pi ^ 2 / 4) / ((2 * m - 1 : ℕ) : ℝ) ≤ 1 := by
      have h5 : (5 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
        have : 5 ≤ 2 * m - 1 := by omega
        exact_mod_cast this
      rw [div_le_one (by positivity)]
      linarith
    have hpow_le : (Real.pi ^ 2 / (4 * 6)) ^ (2 * m - 1) ≤ (1 / 2 : ℝ) ^ (2 * m - 1) :=
      pow_le_pow_left₀ (by positivity) hbase (2 * m - 1)
    have h2m1 : (1 / 2 : ℝ) ^ (2 * m - 1) ≤ (1 / 2 : ℝ) ^ (m - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hk_bound : (1 / 2 : ℝ) ^ (m - 1) ≤ 1 / (2 * (k : ℝ)) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      have hsplit : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ, mul_comm]
      linarith
    have hprod_le : (2 * (Real.pi ^ 2 / 4) / ((2 * m - 1 : ℕ) : ℝ)) *
        (Real.pi ^ 2 / (4 * 6)) ^ (2 * m - 1) ≤ 1 * (1 / 2 : ℝ) ^ (2 * m - 1) :=
      mul_le_mul hpref hpow_le (by positivity) (by norm_num)
    linarith
  have hF_neg_η : F_poly.eval (-η) ≤ 1 / (2 * (k : ℝ)) := by
    rw [hF_eval, chebyshevKernel_left_tail_eq]
    exact htail
  have hF_pos_η : 1 - 1 / (2 * (k : ℝ)) ≤ F_poly.eval η := by
    have hsplit : ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Q.eval u =
        (∫ u in (-1 / 2 : ℝ)..η, Q.eval u) + (∫ u in η..(1 / 2 : ℝ), Q.eval u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hQcont.intervalIntegrable _ _) (hQcont.intervalIntegrable _ _)).symm
    have hsum : F_poly.eval η + (1 / J) * ∫ u in η..(1 / 2 : ℝ), Q.eval u = 1 := by
      rw [hF_eval, ← mul_add, ← hsplit, ← hJ_def, one_div_mul_cancel hJ_pos.ne']
    linarith
  -- Construct `Ppos` and `Pneg`.
  let Ppos : ℝ[X] :=
    F_poly.comp (Polynomial.X + Polynomial.C η) + Polynomial.C (1 / (k : ℝ)) +
      (Polynomial.C (4 : ℝ) * Polynomial.X) ^ s
  let Pneg : ℝ[X] := 1 - Ppos.comp (-Polynomial.X)
  have hPpos_eval : ∀ z : ℝ, Ppos.eval z =
      F_poly.eval (z + η) + 1 / (k : ℝ) + (4 * z) ^ s := by
    intro z
    simp [Ppos]
  have hPneg_eval : ∀ z : ℝ, Pneg.eval z = 1 - Ppos.eval (-z) := by
    intro z
    simp [Pneg]
  have hPpos_deg : Ppos.natDegree ≤ s := by
    dsimp only [Ppos]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_comp_le ?_
        have hlin : (Polynomial.X + Polynomial.C η).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp
        calc
          F_poly.natDegree * (Polynomial.X + Polynomial.C η).natDegree
              ≤ s * 1 := Nat.mul_le_mul hF_deg hlin
          _ = s := mul_one s
      · simp
    · refine le_trans Polynomial.natDegree_pow_le ?_
      have h1 : (Polynomial.C (4 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        simp
      have := Nat.mul_le_mul_left s h1
      omega
  have hPneg_deg : Pneg.natDegree ≤ s := by
    dsimp only [Pneg]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (-Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    calc
      Ppos.natDegree * (-Polynomial.X : ℝ[X]).natDegree
          ≤ s * 1 := Nat.mul_le_mul hPpos_deg hlin
      _ = s := mul_one s
  have hs_even : Even s := ⟨2 * m * r, by dsimp only [s]; ring⟩
  have hpow4_le_8 : ∀ z : ℝ, (4 * z) ^ s ≤ (8 * z) ^ s := by
    intro z
    rw [← hs_even.pow_abs (4 * z), ← hs_even.pow_abs (8 * z), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg z]) s
  -- Lower bound: `1_{z ≥ 0} ≤ Ppos.eval z`.
  have hPpos_ge : ∀ z : ℝ, (if 0 ≤ z then (1 : ℝ) else 0) ≤ Ppos.eval z := by
    intro z
    rw [hPpos_eval]
    have h4nn : 0 ≤ (4 * z) ^ s := hs_even.pow_nonneg _
    by_cases hz0 : 0 ≤ z
    · simp only [hz0, ↓reduceIte]
      have hFge : 1 - 1 / (2 * (k : ℝ)) ≤ F_poly.eval (z + η) :=
        le_trans hF_pos_η (hF_mono (by linarith))
      have hk_half : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith
      linarith
    · simp only [hz0, ↓reduceIte]
      by_cases hz_mid : -1 / 2 - η ≤ z
      · have hFnn : 0 ≤ F_poly.eval (z + η) := by
          rw [← hF_neg_half]; exact hF_mono (by linarith)
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
      · -- `z + η < -1 / 2`: bound `-F_poly.eval (z + η) ≤ (4 z)^s`.
        have hlt : z + η < -1 / 2 := by linarith
        have hz_neg : z < -1 / 2 := by linarith
        have habs_z : 1 / 2 < |z| := by rw [abs_of_neg (by linarith)]; linarith
        have hF_neg : -F_poly.eval (z + η) = (1 / J) * ∫ u in (z + η)..(-1 / 2 : ℝ), Q.eval u := by
          rw [hF_eval, intervalIntegral.integral_symm (z + η) (-1 / 2)]; ring
        have hint_le : ∫ u in (z + η)..(-1 / 2 : ℝ), Q.eval u ≤
            ((-1 / 2 : ℝ) - (z + η)) * (4 * |z|) ^ (4 * m * (r - 1)) := by
          have h1 : ∫ u in (z + η)..(-1 / 2 : ℝ), Q.eval u ≤
              ∫ _u in (z + η)..(-1 / 2 : ℝ), (4 * |z|) ^ (4 * m * (r - 1)) := by
            refine intervalIntegral.integral_mono_on hlt.le
              (hQcont.intervalIntegrable _ _) intervalIntegrable_const (fun u hu => ?_)
            have hu_neg : u ≤ -1 / 2 := hu.2
            have habs_u_lb : (1 / 2 : ℝ) ≤ |u| := by rw [abs_of_neg (by linarith)]; linarith
            have habs_u_ub : |u| ≤ |z| := by
              rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
              linarith [hu.1]
            exact le_trans (chebyshevKernel_eval_le_outer r m habs_u_lb)
              (pow_le_pow_left₀ (by positivity) (by linarith) _)
          rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hlen : (-1 / 2 : ℝ) - (z + η) ≤ |z| := by
          rw [abs_of_neg (by linarith)]; linarith
        have hJinv : 1 / J ≤ 1 := by rw [div_le_one hJ_pos]; exact hJ_ge1
        have hbound1 : -F_poly.eval (z + η) ≤ |z| * (4 * |z|) ^ (4 * m * (r - 1)) := by
          rw [hF_neg]
          calc
            (1 / J) * ∫ u in (z + η)..(-1 / 2 : ℝ), Q.eval u
                ≤ 1 * (((-1 / 2 : ℝ) - (z + η)) * (4 * |z|) ^ (4 * m * (r - 1))) :=
                  mul_le_mul hJinv hint_le
                    (intervalIntegral.integral_nonneg hlt.le
                      (fun u _ => chebyshevKernel_eval_nonneg r m u))
                    zero_le_one
            _ ≤ |z| * (4 * |z|) ^ (4 * m * (r - 1)) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_right hlen (by positivity)
        have hdom : |z| * (4 * |z|) ^ (4 * m * (r - 1)) ≤ (4 * z) ^ s := by
          rw [← hs_even.pow_abs (4 * z), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hs_split : s = 4 * m * (r - 1) + 4 * m := by
            dsimp only [s]
            calc
              4 * m * r = 4 * m * ((r - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 4 * m * (r - 1) + 4 * m := by ring
          rw [hs_split, pow_add, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2le : (2 : ℝ) ≤ 4 * |z| := by linarith
          have h4m_ge : (4 * |z|) ^ (4 * m) ≥ (4 * |z|) * 1 := by
            have h1 : (4 * |z|) ^ 1 ≤ (4 * |z|) ^ (4 * m) :=
              pow_le_pow_right₀ (by linarith) (by omega)
            simpa using h1
          linarith
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
  -- Upper bound on `Ppos.eval z - 1_{z ≥ 0}`.
  have hPpos_le : ∀ z : ℝ, Ppos.eval z - (if 0 ≤ z then (1 : ℝ) else 0) ≤
      2 / (k : ℝ) + 2 * (8 * z) ^ s + (if -2 * η < z ∧ z < 0 then (1 : ℝ) else 0) := by
    intro z
    rw [hPpos_eval]
    have h4le8 := hpow4_le_8 z
    have h8nn : 0 ≤ (8 * z) ^ s := hs_even.pow_nonneg _
    have hk_half : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith
    have h2k : 2 / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) := by ring
    have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    by_cases hz_left : z ≤ -2 * η
    · have hnot0 : ¬ 0 ≤ z := by linarith
      have hnot_win : ¬ (-2 * η < z ∧ z < 0) := by intro h; linarith [h.1]
      simp only [hnot0, hnot_win, ↓reduceIte, sub_zero, add_zero]
      have hFle : F_poly.eval (z + η) ≤ 1 / (2 * (k : ℝ)) :=
        le_trans (hF_mono (by linarith)) hF_neg_η
      linarith
    · push Not at hz_left
      by_cases hz0 : z < 0
      · have hnot0 : ¬ 0 ≤ z := not_le.mpr hz0
        simp only [hnot0, hz_left, hz0, and_self, ↓reduceIte, sub_zero]
        have hFle1 : F_poly.eval (z + η) ≤ 1 := by
          rw [← hF_pos_half]; exact hF_mono (by linarith)
        linarith
      · push Not at hz0
        have hnot_win : ¬ (-2 * η < z ∧ z < 0) := by intro h; linarith [h.2]
        simp only [hz0, hnot_win, ↓reduceIte, add_zero]
        by_cases hz_mid : z ≤ 1 / 2 - η
        · have hFle1 : F_poly.eval (z + η) ≤ 1 := by
            rw [← hF_pos_half]; exact hF_mono (by linarith)
          linarith
        · -- `z > 1 / 2 - η ≥ 1 / 4`: bound `F_poly.eval (z + η) - 1 ≤ (8 z)^s`.
          push Not at hz_mid
          have hz_gt : (1 / 4 : ℝ) < z := by linarith
          have hF_sub : F_poly.eval (z + η) - 1 =
              (1 / J) * ∫ u in (1 / 2 : ℝ)..(z + η), Q.eval u := by
            have hsplit : ∫ u in (-1 / 2 : ℝ)..(z + η), Q.eval u =
                (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Q.eval u) +
                (∫ u in (1 / 2 : ℝ)..(z + η), Q.eval u) :=
              (intervalIntegral.integral_add_adjacent_intervals
                (hQcont.intervalIntegrable _ _) (hQcont.intervalIntegrable _ _)).symm
            rw [hF_eval, hsplit, mul_add, ← hJ_def, one_div_mul_cancel hJ_pos.ne']
            ring
          have hint_le : ∫ u in (1 / 2 : ℝ)..(z + η), Q.eval u ≤
              ((z + η) - 1 / 2) * (8 * z) ^ (4 * m * (r - 1)) := by
            have h1 : ∫ u in (1 / 2 : ℝ)..(z + η), Q.eval u ≤
                ∫ _u in (1 / 2 : ℝ)..(z + η), (8 * z) ^ (4 * m * (r - 1)) := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hQcont.intervalIntegrable _ _) intervalIntegrable_const (fun u hu => ?_)
              have hu_lb : (1 / 2 : ℝ) ≤ |u| := by
                rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.1
              have h4u_le : 4 * |u| ≤ 8 * z := by
                rw [abs_of_nonneg (by linarith [hu.1])]
                linarith [hu.2]
              exact le_trans (chebyshevKernel_eval_le_outer r m hu_lb)
                (pow_le_pow_left₀ (by positivity) h4u_le _)
            rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
          have hJinv : 1 / J ≤ 1 := by rw [div_le_one hJ_pos]; exact hJ_ge1
          have hlen : (z + η) - 1 / 2 ≤ z := by linarith
          have hbound1 : F_poly.eval (z + η) - 1 ≤ z * (8 * z) ^ (4 * m * (r - 1)) := by
            rw [hF_sub]
            calc
              (1 / J) * ∫ u in (1 / 2 : ℝ)..(z + η), Q.eval u
                  ≤ 1 * (((z + η) - 1 / 2) * (8 * z) ^ (4 * m * (r - 1))) :=
                    mul_le_mul hJinv hint_le
                      (intervalIntegral.integral_nonneg (by linarith)
                        (fun u _ => chebyshevKernel_eval_nonneg r m u))
                      zero_le_one
              _ ≤ z * (8 * z) ^ (4 * m * (r - 1)) := by
                    rw [one_mul]
                    exact mul_le_mul_of_nonneg_right hlen (by positivity)
          have hdom : z * (8 * z) ^ (4 * m * (r - 1)) ≤ (8 * z) ^ s := by
            have hs_split : s = 4 * m * (r - 1) + 4 * m := by
              dsimp only [s]
              calc
                4 * m * r = 4 * m * ((r - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
                _ = 4 * m * (r - 1) + 4 * m := by ring
            rw [hs_split, pow_add, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : (8 * z) ^ 1 ≤ (8 * z) ^ (4 * m) :=
              pow_le_pow_right₀ (by linarith) (by omega)
            rw [pow_one] at h1
            linarith
          linarith
  -- Deduce the matching bounds for `Pneg(z) = 1 - Ppos(-z)`.
  have hPneg_le : ∀ z : ℝ, Pneg.eval z ≤ (if 0 ≤ z then (1 : ℝ) else 0) := by
    intro z
    rw [hPneg_eval]
    have h := hPpos_ge (-z)
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ if 0 ≤ -z then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · simp only [hz, ↓reduceIte]
      have hneg : 0 ≤ -z := by linarith
      simp only [hneg, ↓reduceIte] at h
      linarith
  have hPneg_gap : ∀ z : ℝ, (if 0 ≤ z then (1 : ℝ) else 0) - Pneg.eval z ≤
      2 / (k : ℝ) + 2 * (8 * z) ^ s + (if 0 ≤ z ∧ z < 2 * η then (1 : ℝ) else 0) := by
    intro z
    rw [hPneg_eval]
    have hpow_neg : (8 * (-z)) ^ s = (8 * z) ^ s := by
      rw [mul_neg]; exact hs_even.neg_pow (8 * z)
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte, sub_sub_cancel]
      by_cases hz_win : z < 2 * η
      · simp only [hz_win, and_self, ↓reduceIte]
        rw [hPpos_eval]
        have hFle1 : F_poly.eval (-z + η) ≤ 1 := by
          rw [← hF_pos_half]; exact hF_mono (by linarith)
        have h4le8 : (4 * (-z)) ^ s ≤ (8 * z) ^ s := by
          rw [← hpow_neg]; exact hpow4_le_8 (-z)
        have h8nn : 0 ≤ (8 * z) ^ s := hs_even.pow_nonneg _
        have h2k : 2 / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) := by ring
        have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
      · simp only [hz_win, and_false, ↓reduceIte, add_zero]
        have h := hPpos_le (-z)
        have hnot0 : ¬ 0 ≤ -z := by linarith
        have hnot_w : ¬ (-2 * η < -z ∧ -z < 0) := by intro h'; linarith [h'.1]
        simp only [hnot0, hnot_w, ↓reduceIte, sub_zero, add_zero] at h
        rwa [hpow_neg] at h
    · simp only [hz, false_and, ↓reduceIte, zero_sub, neg_sub, add_zero]
      have h := hPpos_le (-z)
      have h0 : 0 ≤ -z := by linarith
      have hnot_w : ¬ (-2 * η < -z ∧ -z < 0) := by intro h'; linarith [h'.2]
      simp only [h0, hnot_w, ↓reduceIte, add_zero] at h
      rwa [hpow_neg] at h
  exact ⟨Ppos, Pneg, hPpos_deg, hPneg_deg, hPpos_ge, hPpos_le, hPneg_le, hPneg_gap⟩


end CslibFrontier.Foundations.Analysis
