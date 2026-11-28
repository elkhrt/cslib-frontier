module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Analysis.ChebyshevBounds

/-!
# Noise-Robust Multivariate Polynomials

This module proves that any bounded low-degree real polynomial on the Boolean cube `{0, 1}^N` can
be converted into a multivariate polynomial that is robust to coordinate-wise additive input noise
`‖Δ‖_∞ ≤ η` for any `η ∈ (0, 1 / 6]`, with explicit degree bounds in both the constant-noise
regime (`η = 1 / 6`) and the small-noise regime (`η = 2 ^ (-s)` for `s ≥ 23`).

## Main results

- `CslibFrontier.Computability.QueryComplexity.exists_robust_mvPolynomial`: general robust
  polynomial construction parameterized by `η ∈ (0, 1 / 6]`.
- `CslibFrontier.Computability.QueryComplexity.exists_robust_mvPolynomial_sixth`: specialization to
  `η = 1 / 6` with degree `≤ 76 * (2 * d + ⌈log₂(160 M / δ)⌉ + 1)`.
- `CslibFrontier.Computability.QueryComplexity.exists_robust_mvPolynomial_inv_two_pow`:
  specialization to `η = 2 ^ (-s)` (`s ≥ 23`) with degree
  `≤ 2 * d + 2 * ⌈(d + log₂(160 M / δ)) / ((s - 17) / 2)⌉ + 2`.
- `CslibFrontier.Computability.QueryComplexity.eval_comp_mem_lowDegree`: composing a multivariate
  polynomial of total degree `D` with functions in `lowDegree ℝ (Fin m) E` yields a function in
  `lowDegree ℝ (Fin m) (D * E)`.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Cslib Cslib.BitString CslibFrontier.Foundations.Analysis Finset Polynomial
open scoped BigOperators

/-! ### Part 1: Basic Polynomial Helpers -/

section BasicHelpers

private lemma pow_le_pow_unit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n m : ℕ} (h : n ≤ m) :
    a ^ m ≤ a ^ n :=
  Bound.pow_le_pow_right_of_le_one_or_one_le (Or.inr ⟨ha0, ha1, h⟩)

private lemma eval_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

end BasicHelpers

/-! ### Part 2: Multilinear Polynomial Representation, Markov Bound, and Complex Cube Bound -/

section MultilinearBounds

private lemma eval_mvAeval_eq {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (g : Fin N → ℝ[X]) (t : ℝ) :
    (MvPolynomial.aeval g P).eval t = MvPolynomial.eval (fun i => (g i).eval t) P := by
  have hcomp : (Polynomial.aeval t : ℝ[X] →ₐ[ℝ] ℝ).comp (MvPolynomial.aeval g) =
      MvPolynomial.aeval (fun i => (g i).eval t) := by
    ext i; simp
  simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp P

private lemma aeval_mvAeval_complex_eq {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (g : Fin N → ℝ[X])
    (z : ℂ) :
    Polynomial.aeval z (MvPolynomial.aeval g P) =
      MvPolynomial.aeval (fun i => Polynomial.aeval z (g i)) P := by
  have hcomp : (Polynomial.aeval z : ℝ[X] →ₐ[ℝ] ℂ).comp (MvPolynomial.aeval g) =
      MvPolynomial.aeval (fun i => Polynomial.aeval z (g i)) := by
    ext i; simp
  exact AlgHom.congr_fun hcomp P

private lemma prod_X_eq_sum_indicatorPoly {N : ℕ} (S : Finset (Fin N)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) =
      ∑ a : BitString N, MvPolynomial.C (BitString.monomial ℝ S a) * indicatorPoly a := by
  classical
  have h1 : (∏ i ∈ Sᶜ, ((MvPolynomial.X i : MvPolynomial (Fin N) ℝ) + (1 - MvPolynomial.X i))) =
    1 :=
    Finset.prod_eq_one fun i _ => by ring
  have hprod :
      (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) =
      ∏ i : Fin N, (if i ∈ S then MvPolynomial.X i else MvPolynomial.X i +
        (1 - MvPolynomial.X i)) := by
    rw [← mul_one (∏ i ∈ S, MvPolynomial.X i), ← h1]
    have huniv : (univ : Finset (Fin N)) = S ∪ Sᶜ := (union_compl S).symm
    conv_rhs => rw [huniv, prod_union disjoint_compl_right]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [hi]
    · exact prod_congr rfl fun i hi => by simp [mem_compl.mp hi]
  rw [hprod]
  let g (i : Fin N) (b : Bool) : MvPolynomial (Fin N) ℝ :=
    if b then MvPolynomial.X i else if i ∈ S then 0 else 1 - MvPolynomial.X i
  have hfactor (i : Fin N) :
      (if i ∈ S then (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)
        else MvPolynomial.X i + (1 - MvPolynomial.X i)) = ∑ b : Bool, g i b := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ i ∈ S, a i = true
  · have hmon : BitString.monomial ℝ S a = 1 := by
      rw [monomial_apply]; split_ifs; rfl
    rw [hmon, map_one, one_mul, indicatorPoly]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hai : a i
    · have hiS : i ∉ S := fun h => Bool.false_ne_true (hai.symm.trans (ha i h))
      simp [g, hiS]
    · simp [g]
  · have hmon : BitString.monomial ℝ S a = 0 := by
      rw [monomial_apply]; split_ifs; rfl
    rw [hmon, map_zero, zero_mul]
    push Not at ha
    obtain ⟨i, hiS, hai⟩ := ha
    exact Finset.prod_eq_zero (mem_univ i) (by simp [g, Bool.eq_false_iff.mpr hai, hiS])

private lemma totalDegree_C_mul_le_of_mv {N : ℕ} (c : ℝ) (P : MvPolynomial (Fin N) ℝ) :
    (MvPolynomial.C c * P).totalDegree ≤ P.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

private lemma totalDegree_multilinearExtension_le_of_mem_lowDegree {N d : ℕ}
    {f : BitString N → ℝ} (hf : f ∈ lowDegree ℝ (Fin N) d) :
    (multilinearExtension f).totalDegree ≤ d := by
  classical
  have hspan : ∃ P : MvPolynomial (Fin N) ℝ, P.totalDegree ≤ d ∧ P = multilinearExtension f := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      refine ⟨∏ i ∈ S, MvPolynomial.X i, ?_, prod_X_eq_sum_indicatorPoly S⟩
      exact (MvPolynomial.totalDegree_finsetProd _ _).trans <|
        (Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
          (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)).trans (by simpa using hS)
    | zero => exact ⟨0, by simp, by simp [multilinearExtension]⟩
    | add g h _ _ ihg ihh =>
      obtain ⟨Pg, hPg, hPgeq⟩ := ihg
      obtain ⟨Ph, hPh, hPheq⟩ := ihh
      refine ⟨Pg + Ph, (MvPolynomial.totalDegree_add _ _).trans (max_le hPg hPh), ?_⟩
      rw [hPgeq, hPheq, multilinearExtension, multilinearExtension, multilinearExtension,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp [add_mul]
    | smul c g _ ihg =>
      obtain ⟨Pg, hPg, hPgeq⟩ := ihg
      refine ⟨MvPolynomial.C c * Pg, (totalDegree_C_mul_le_of_mv c Pg).trans hPg, ?_⟩
      rw [hPgeq, multilinearExtension, multilinearExtension, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp [mul_assoc]
  obtain ⟨P, hP, rfl⟩ := hspan; exact hP

private lemma abs_eval_multilinearExtension_le {N : ℕ} {f : BitString N → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {v : Fin N → ℝ} (hv : ∀ i, v i ∈ Set.Icc 0 1) :
    |MvPolynomial.eval v (multilinearExtension f)| ≤ M := by
  classical
  rw [eval_multilinearExtension_eq_sum]
  have hind_nn (a : BitString N) :
      0 ≤ MvPolynomial.eval v (indicatorPoly a : MvPolynomial (Fin N) ℝ) := by
    rw [eval_indicatorPoly_apply]
    refine Finset.prod_nonneg fun i _ => ?_
    cases a i
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hv i).2]
    · simp only [↓reduceIte]; exact (hv i).1
  have hind_sum :
      ∑ a : BitString N, MvPolynomial.eval v (indicatorPoly a : MvPolynomial (Fin N) ℝ) = 1 := by
    have h1 := congrArg (MvPolynomial.eval v) (prod_X_eq_sum_indicatorPoly (N := N) ∅)
    simpa [monomial_empty] using h1.symm
  calc |∑ a : BitString N, f a * MvPolynomial.eval v (indicatorPoly a)|
      ≤ ∑ a : BitString N, |f a * MvPolynomial.eval v (indicatorPoly a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : BitString N, M * MvPolynomial.eval v (indicatorPoly a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hind_nn a)]
        exact mul_le_mul_of_nonneg_right (hf a) (hind_nn a)
    _ = M := by rw [← Finset.mul_sum, hind_sum, mul_one]

private lemma natDegree_aeval_affine_le {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (a b : Fin N → ℝ) :
    (MvPolynomial.aeval (fun i => C (a i) + C (b i) * X) P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs => ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (natDegree_prod_le _ _).trans ?_
  have hterm (i : Fin N) : ((C (a i) + C (b i) * X) ^ s i).natDegree ≤ s i := by
    refine natDegree_pow_le.trans ?_
    have hlin : (C (a i) + C (b i) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    nlinarith
  exact (Finset.sum_le_sum fun i _ => hterm i).trans (MvPolynomial.le_totalDegree hs)

private lemma abs_eval_multilinearExtension_sub_le {N d : ℕ} {f : BitString N → ℝ}
    (hf_deg : f ∈ lowDegree ℝ (Fin N) d) {M : ℝ} (hf_bd : ∀ y, |f y| ≤ M)
    (x : BitString N) {z : Fin N → ℝ} (hz : ∀ i, z i ∈ Set.Icc 0 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hdist : ∀ i, |z i - bitVal ℝ (x i)| ≤ ε) :
    |MvPolynomial.eval z (multilinearExtension f) - f x| ≤ 2 * (d : ℝ) ^ 2 * M * ε := by
  classical
  let P := multilinearExtension f
  let Q : ℝ[X] :=
    MvPolynomial.aeval (fun i => C (bitVal ℝ (x i)) + C (z i - bitVal ℝ (x i)) * X) P
  have hQdeg : Q.natDegree ≤ d :=
    (natDegree_aeval_affine_le P _ _).trans
      (totalDegree_multilinearExtension_le_of_mem_lowDegree hf_deg)
  have hQeval (t : ℝ) :
      Q.eval t = MvPolynomial.eval (fun i => bitVal ℝ (x i) + (z i - bitVal ℝ (x i)) * t) P := by
    rw [show Q = _ from rfl, eval_mvAeval_eq]
    exact congrArg (fun v => MvPolynomial.eval v P) (funext fun i => by simp)
  have hQ0 : Q.eval 0 = f x := by rw [hQeval 0]; simpa [P] using eval_multilinearExtension f x
  have hQ1 : Q.eval 1 = MvPolynomial.eval z P := by
    rw [hQeval 1, show (fun i => bitVal ℝ (x i) + (z i - bitVal ℝ (x i)) * 1) = z by
      funext i; ring]
  have hQbd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / ε), |Q.eval t| ≤ M := by
    intro t ht
    rw [hQeval t]
    refine abs_eval_multilinearExtension_le hf_bd fun i => ?_
    have hi := abs_le.mp (hdist i)
    have ht1 : t * ε ≤ 1 := (le_div_iff₀ hε0).mp ht.2
    cases hx : x i
    · simp only [hx, bitVal_false, zero_add, sub_zero] at hi ⊢
      exact ⟨by nlinarith [ht.1, (hz i).1], by nlinarith [ht.1, hi.2]⟩
    · simp only [hx, bitVal_true] at hi ⊢
      exact ⟨by nlinarith [ht.1, hi.1], by nlinarith [ht.1, (hz i).2]⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / ε),
      |(derivative Q).eval t| ≤ 2 * (d : ℝ) ^ 2 * M * ε := by
    intro t ht
    have hmark := Polynomial.sub_mul_abs_eval_derivative_le hQdeg
      (by positivity : (0 : ℝ) < 1 / ε) hQbd ht
    rw [sub_zero] at hmark
    calc |(derivative Q).eval t| = ε * ((1 / ε) * |(derivative Q).eval t|) := by
          field_simp [hε0.ne']
      _ ≤ ε * (2 * (d : ℝ) ^ 2 * M) := mul_le_mul_of_nonneg_left hmark hε0.le
      _ = 2 * (d : ℝ) ^ 2 * M * ε := by ring
  have h1le : (1 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hmvt := (convex_Icc (0 : ℝ) (1 / ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Q.eval t) (fun t _ => (Polynomial.hasDerivAt Q t).hasDerivWithinAt) hderiv
    ⟨le_rfl, by positivity⟩ ⟨zero_le_one, h1le⟩
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, hQ1, hQ0] using hmvt

private lemma abs_eval_multilinearExtension_expanded_le {N d : ℕ} {f : BitString N → ℝ}
    (hf_deg : f ∈ lowDegree ℝ (Fin N) d) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y, |f y| ≤ M)
    {v : Fin N → ℝ} (hv : ∀ i, v i ∈ Set.Icc (-(1 / 90 : ℝ)) (1 + 1 / 90)) :
    |MvPolynomial.eval v (multilinearExtension f)| ≤ 2 * (d + 1 : ℝ) * M * (5 / 4 : ℝ) ^ d := by
  classical
  let P := multilinearExtension f
  let μ : ℝ := 1 / 45
  let h : ℝ[X] := MvPolynomial.aeval (fun i => C (1 / 2 : ℝ) + C ((v i - 1 / 2) / (1 + μ)) * X) P
  have hhdeg : h.natDegree ≤ d :=
    (natDegree_aeval_affine_le P _ _).trans
      (totalDegree_multilinearExtension_le_of_mem_lowDegree hf_deg)
  have hheval (s : ℝ) :
      h.eval s = MvPolynomial.eval (fun i => 1 / 2 + (v i - 1 / 2) / (1 + μ) * s) P := by
    rw [show h = _ from rfl, eval_mvAeval_eq]
    exact congrArg (fun u => MvPolynomial.eval u P) (funext fun i => by simp)
  have hhbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h.eval s| ≤ M := by
    intro s hs
    rw [hheval s]
    refine abs_eval_multilinearExtension_le hf_bd fun i => ?_
    have hvi := hv i
    have hfrac : |(v i - 1 / 2) / (1 + μ)| ≤ 1 / 2 := by
      rw [abs_le]; simp only [μ]
      constructor
      · rw [le_div_iff₀ (by norm_num)]; linarith [hvi.1]
      · rw [div_le_iff₀ (by norm_num)]; linarith [hvi.2]
    have hmul : |(v i - 1 / 2) / (1 + μ) * s| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hs)).trans hfrac
    have hab := abs_le.mp hmul
    exact ⟨by linarith, by linarith⟩
  have hh_at : h.eval (1 + μ) = MvPolynomial.eval v P := by
    rw [hheval (1 + μ), show (fun i => 1 / 2 + (v i - 1 / 2) / (1 + μ) * (1 + μ)) = v by
      funext i; have hne : (1 + μ : ℝ) ≠ 0 := by simp only [μ]; norm_num
      field_simp [hne]; ring]
  rw [← hh_at]
  exact abs_eval_le_of_bound_Icc_real hhdeg hM hhbd (by simp only [μ]; norm_num) (by norm_num)
    (by simp only [μ]; norm_num)

private lemma norm_aeval_multilinearExtension_complex_le {N d : ℕ} {f : BitString N → ℝ}
    (hf_deg : f ∈ lowDegree ℝ (Fin N) d) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y, |f y| ≤ M)
    (x : BitString N) {w : Fin N → ℂ} (hw : ∀ i, ‖w i - (bitVal ℝ (x i) : ℂ)‖ ≤ 1 / 1000) :
    ‖MvPolynomial.aeval w (multilinearExtension f)‖ ≤ 40 * M * 2 ^ d := by
  classical
  let P := multilinearExtension f
  let a (i : Fin N) : ℝ := (w i).re - bitVal ℝ (x i)
  let b (i : Fin N) : ℝ := (w i).im
  have ha (i : Fin N) : |a i| ≤ 1 / 1000 := by
    rw [show a i = (w i - (bitVal ℝ (x i) : ℂ)).re by simp [a]]
    exact (Complex.abs_re_le_norm _).trans (hw i)
  have hb (i : Fin N) : |b i| ≤ 1 / 1000 := by
    rw [show b i = (w i - (bitVal ℝ (x i) : ℂ)).im by simp [b]]
    exact (Complex.abs_im_le_norm _).trans (hw i)
  let g : ℝ[X] := MvPolynomial.aeval (fun i => C (bitVal ℝ (x i) + a i) + C (10 * b i) * X) P
  have hgdeg : g.natDegree ≤ d :=
    (natDegree_aeval_affine_le P _ _).trans
      (totalDegree_multilinearExtension_le_of_mem_lowDegree hf_deg)
  have hgeval (s : ℝ) :
      g.eval s = MvPolynomial.eval (fun i => bitVal ℝ (x i) + a i + 10 * b i * s) P := by
    rw [show g = _ from rfl, eval_mvAeval_eq]
    exact congrArg (fun u => MvPolynomial.eval u P) (funext fun i => by simp)
  have hgbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g.eval s| ≤ 2 * (d + 1 : ℝ) * M * (5 / 4 : ℝ) ^ d := by
    intro s hs
    rw [hgeval s]
    refine abs_eval_multilinearExtension_expanded_le hf_deg hM hf_bd fun i => ?_
    have hai := abs_le.mp (ha i)
    have hsb : |10 * b i * s| ≤ 10 / 1000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      have := mul_le_of_le_one_right (by positivity : 0 ≤ 10 * |b i|) (abs_le.mpr hs)
      linarith [hb i]
    have hsbi := abs_le.mp hsb
    cases x i <;> simp only [bitVal_false, bitVal_true] <;> constructor <;> linarith
  have hgat : Polynomial.aeval (Complex.I / 10) g = MvPolynomial.aeval w P := by
    rw [aeval_mvAeval_complex_eq]
    have hfun : (fun i => Polynomial.aeval (Complex.I / 10)
        (C (bitVal ℝ (x i) + a i) + C (10 * b i) * X)) = w := by
      funext i
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
      apply Complex.ext <;> [simp [a]; (simp [b]; ring)]
    rw [hfun]
  rw [← hgat]
  have hc := norm_aeval_le_of_bound_Icc_complex hgdeg (by positivity) hgbd
    (z := Complex.I / 10) (r := 1 / 10) (lam := 6 / 5)
    (by simp [Complex.norm_I]) (by norm_num) (by norm_num)
  have hpoly : 4 * (d + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ d ≤ 40 * 2 ^ d := by
    have hratio : ((d + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ d ≤ 10 := by
      have hmono : ∀ n : ℕ, 8 ≤ n →
          ((n + 2 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ (n + 1) ≤ ((n + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ n := by
        intro n hn; rw [pow_succ (3 / 4 : ℝ) n]
        have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
        have hquad : ((n + 2 : ℝ) ^ 2) * (3 / 4 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
        calc ((n + 2 : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ n * (3 / 4))
            = (((n + 2 : ℝ) ^ 2) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ n := by ring
          _ ≤ ((n + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hquad (by positivity)
      have hge8 : ∀ n : ℕ, 8 ≤ n → ((n + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ n ≤ 10 := by
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction k with
        | zero => norm_num
        | succ k ih =>
          calc (((8 + (k + 1) : ℕ) + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ (8 + (k + 1))
              = (((8 + k : ℕ) + 2 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((8 + k) + 1) := by push_cast; ring
            _ ≤ (((8 + k : ℕ) + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ (8 + k) := hmono (8 + k) (by omega)
            _ ≤ 10 := ih (by omega)
      rcases le_or_gt 8 d with hd | hd
      · exact hge8 d hd
      · interval_cases d <;> norm_num
    rw [show (3 / 2 : ℝ) ^ d = (3 / 4 : ℝ) ^ d * 2 ^ d by rw [← mul_pow]; norm_num]
    nlinarith [show (0 : ℝ) ≤ 2 ^ d by positivity]
  calc ‖Polynomial.aeval (Complex.I / 10) g‖
      ≤ 2 * (d + 1 : ℝ) * (2 * (d + 1 : ℝ) * M * (5 / 4 : ℝ) ^ d) * (6 / 5 : ℝ) ^ d := hc
    _ = 4 * (d + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ d * M := by
        have h32 : (5 / 4 : ℝ) ^ d * (6 / 5 : ℝ) ^ d = (3 / 2 : ℝ) ^ d := by
          rw [← mul_pow]; norm_num
        calc 2 * (d + 1 : ℝ) * (2 * (d + 1 : ℝ) * M * (5 / 4 : ℝ) ^ d) * (6 / 5 : ℝ) ^ d
            = 4 * (d + 1 : ℝ) ^ 2 * ((5 / 4 : ℝ) ^ d * (6 / 5 : ℝ) ^ d) * M := by ring
          _ = 4 * (d + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ d * M := by rw [h32]
    _ ≤ (40 * 2 ^ d) * M := mul_le_mul_of_nonneg_right hpoly hM
    _ = 40 * M * 2 ^ d := by ring

end MultilinearBounds

/-! ### Part 3: Univariate Binomial Step Approximation -/

section StepPoly

/-- Univariate Bernstein/binomial step polynomial of degree `≤ 2 * m` for noise level `η`:
maps `t ↦ u(t) = (t + η) / (1 + 2 * η)` and computes
`∑_{j=m}^{2m-1} C(2m-1, j) u^j (1-u)^{2m-1-j}`. -/
private noncomputable def stepPoly (η : ℝ) (m : ℕ) : ℝ[X] :=
  let u : ℝ[X] := C (η / (1 + 2 * η)) + C (1 / (1 + 2 * η)) * X
  ∑ j ∈ Ico m (2 * m), C ((Nat.choose (2 * m - 1) j : ℝ)) * u ^ j * (1 - u) ^ (2 * m - 1 - j)

private lemma natDegree_stepPoly_le (η : ℝ) (m : ℕ) : (stepPoly η m).natDegree ≤ 2 * m := by
  dsimp only [stepPoly]
  set u : ℝ[X] := C (η / (1 + 2 * η)) + C (1 / (1 + 2 * η)) * X
  have hudeg : u.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have h1udeg : (1 - u).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) hudeg)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  have hjlt : j < 2 * m := (mem_Ico.mp hj).2
  refine natDegree_mul_le.trans ?_
  have h1 : (C ((Nat.choose (2 * m - 1) j : ℝ)) * u ^ j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by nlinarith))
  have h2 : ((1 - u) ^ (2 * m - 1 - j)).natDegree ≤ 2 * m - 1 - j :=
    natDegree_pow_le.trans (by nlinarith)
  omega

private lemma eval_stepPoly_eq (η : ℝ) (m : ℕ) (t : ℝ) :
    (stepPoly η m).eval t =
      let u := (t + η) / (1 + 2 * η)
      ∑ j ∈ Ico m (2 * m), (Nat.choose (2 * m - 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * m - 1 - j) := by
  rw [stepPoly, eval_sum_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_add, eval_X]
  have hu : η / (1 + 2 * η) + 1 / (1 + 2 * η) * t = (t + η) / (1 + 2 * η) := by ring
  rw [hu]

private lemma eval_stepPoly_one_sub {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (stepPoly η m).eval (1 - t) = 1 - (stepPoly η m).eval t := by
  rw [eval_stepPoly_eq, eval_stepPoly_eq]; dsimp only
  set u := (t + η) / (1 + 2 * η)
  have h1u : (1 - t + η) / (1 + 2 * η) = 1 - u := by
    have hne : (1 + 2 * η : ℝ) ≠ 0 := by linarith
    simp only [u]; field_simp [hne]; ring
  rw [h1u, sub_sub_cancel]
  have hbinom :
      ∑ j ∈ range (2 * m),
        (Nat.choose (2 * m - 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * m - 1 - j) = 1 := by
    have h := add_pow u (1 - u) (2 * m - 1)
    rw [add_sub_cancel, one_pow, show 2 * m - 1 + 1 = 2 * m by omega] at h
    conv_rhs => rw [h]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsplit : range (2 * m) = range m ∪ Ico m (2 * m) := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range m) (Ico m (2 * m)) := by
    rw [disjoint_left]; intro j hj1 hj2; simp only [mem_range, mem_Ico] at hj1 hj2; omega
  have hbij :
      ∑ j ∈ Ico m (2 * m), (Nat.choose (2 * m - 1) j : ℝ) * (1 - u) ^ j * u ^ (2 * m - 1 - j) =
      ∑ j ∈ range m, (Nat.choose (2 * m - 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * m - 1 - j) := by
    refine Finset.sum_nbij (fun j => 2 * m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; dsimp only at h; simp only [mem_coe, mem_Ico] at hj₁ hj₂; omega
    · intro k hk
      refine ⟨2 * m - 1 - k, ?_, ?_⟩
      · simp only [mem_coe, mem_range, mem_Ico] at hk ⊢; omega
      · dsimp only; simp only [mem_coe, mem_range] at hk; omega
    · intro j hj
      simp only [mem_Ico] at hj
      rw [Nat.choose_symm (by omega : j ≤ 2 * m - 1), show 2 * m - 1 - (2 * m - 1 - j) = j by omega]
      ring
  rw [hsplit, Finset.sum_union hdisj] at hbinom
  linarith [hbij, hbinom]

private lemma eval_stepPoly_bounds_zero {η : ℝ} (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) {m : ℕ}
    (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (-η) η) :
    0 ≤ (stepPoly η m).eval t ∧
      (stepPoly η m).eval t ≤
        (1 / 3 : ℝ) * (4 * (2 * η / (1 + 2 * η)) * (1 - 2 * η / (1 + 2 * η))) ^ m := by
  rw [eval_stepPoly_eq]; dsimp only
  set u := (t + η) / (1 + 2 * η)
  set v := 2 * η / (1 + 2 * η)
  have hden : (0 : ℝ) < 1 + 2 * η := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith [ht.1]) hden.le
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith [ht.2]) hden.le
  have hv4 : v ≤ 1 / 4 := by rw [div_le_iff₀ hden]; linarith
  have hu4 : u ≤ 1 / 4 := huv.trans hv4
  have h1u : 3 / 4 ≤ 1 - u := by linarith
  refine ⟨Finset.sum_nonneg fun j _ => by positivity, ?_⟩
  have hterm (j : ℕ) (hj : j ∈ Ico m (2 * m)) :
      u ^ j * (1 - u) ^ (2 * m - 1 - j) ≤ u ^ m * (1 - u) ^ (m - 1) := by
    have hjm : m ≤ j := (mem_Ico.mp hj).1
    have hjlt : j < 2 * m := (mem_Ico.mp hj).2
    rw [show u ^ j = u ^ m * u ^ (j - m) by rw [← pow_add, Nat.add_sub_cancel' hjm],
      show (1 - u) ^ (m - 1) = (1 - u) ^ (j - m) * (1 - u) ^ (2 * m - 1 - j) by
        rw [← pow_add]; congr 1; omega]
    have hule : u ^ (j - m) ≤ (1 - u) ^ (j - m) := pow_le_pow_left₀ hu0 (by linarith) (j - m)
    have : u ^ m * u ^ (j - m) * (1 - u) ^ (2 * m - 1 - j) ≤
        u ^ m * (1 - u) ^ (j - m) * (1 - u) ^ (2 * m - 1 - j) := by gcongr
    linarith
  have hchoose_sum : ∑ j ∈ Ico m (2 * m), (Nat.choose (2 * m - 1) j : ℝ) = 2 ^ (2 * m - 2) := by
    have htot : ∑ j ∈ range (2 * m), Nat.choose (2 * m - 1) j = 2 ^ (2 * m - 1) := by
      set k := 2 * m - 1
      have hk : 2 * m = k + 1 := by omega
      rw [hk, Nat.sum_range_choose]
    have hsplit : range (2 * m) = range m ∪ Ico m (2 * m) := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range m) (Ico m (2 * m)) := by
      rw [disjoint_left]; intro j hj1 hj2; simp only [mem_range, mem_Ico] at hj1 hj2; omega
    have hsym : ∑ j ∈ range m, Nat.choose (2 * m - 1) j =
        ∑ j ∈ Ico m (2 * m), Nat.choose (2 * m - 1) j := by
      refine Finset.sum_nbij (fun j => 2 * m - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range, mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; dsimp only at h; simp only [mem_coe, mem_range] at hj₁ hj₂; omega
      · intro k hk
        refine ⟨2 * m - 1 - k, ?_, ?_⟩
        · simp only [mem_coe, mem_Ico, mem_range] at hk ⊢; omega
        · dsimp only; simp only [mem_coe, mem_Ico] at hk; omega
      · intro j hj; simp only [mem_range] at hj
        exact (Nat.choose_symm (by omega : j ≤ 2 * m - 1)).symm
    rw [hsplit, Finset.sum_union hdisj, hsym] at htot
    have hpow : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by rw [← pow_succ']; congr 1; omega
    have hnat : ∑ j ∈ Ico m (2 * m), Nat.choose (2 * m - 1) j = 2 ^ (2 * m - 2) := by omega
    exact_mod_cast hnat
  have huv_prod : u * (1 - u) ≤ v * (1 - v) := by nlinarith
  calc ∑ j ∈ Ico m (2 * m), (Nat.choose (2 * m - 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * m - 1 - j)
      ≤ ∑ j ∈ Ico m (2 * m), (Nat.choose (2 * m - 1) j : ℝ) * (u ^ m * (1 - u) ^ (m - 1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = 2 ^ (2 * m - 2) * (u ^ m * (1 - u) ^ (m - 1)) := by rw [← Finset.sum_mul, hchoose_sum]
    _ = (1 / (4 * (1 - u))) * (4 * u * (1 - u)) ^ m := by
        have h1u_ne : 1 - u ≠ 0 := by linarith
        have hpow1 : (1 - u) ^ m = (1 - u) * (1 - u) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
        have hpow2 : (4 : ℝ) ^ m = 4 * (2 : ℝ) ^ (2 * m - 2) := by
          rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num,
            show 2 * m = 2 + (2 * m - 2) by omega, pow_add]; norm_num
        rw [mul_pow, mul_pow, hpow1, hpow2]; field_simp [h1u_ne]
    _ ≤ (1 / 3 : ℝ) * (4 * v * (1 - v)) ^ m := by
        have hcoef : 1 / (4 * (1 - u)) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact mul_le_mul hcoef (pow_le_pow_left₀ (by nlinarith) (by linarith) m)
          (by positivity) (by norm_num)

private lemma eval_stepPoly_mem_Icc {η : ℝ} (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) {m : ℕ}
    (hm : 1 ≤ m) (b : Bool) {t : ℝ} (ht : |t - bitVal ℝ b| ≤ η) :
    (stepPoly η m).eval t ∈ Set.Icc (0 : ℝ) 1 ∧
      |(stepPoly η m).eval t - bitVal ℝ b| ≤
        (1 / 3 : ℝ) * (4 * (2 * η / (1 + 2 * η)) * (1 - 2 * η / (1 + 2 * η))) ^ m := by
  set q := 4 * (2 * η / (1 + 2 * η)) * (1 - 2 * η / (1 + 2 * η))
  have hden : (0 : ℝ) < 1 + 2 * η := by linarith
  have hv0 : 0 < 2 * η / (1 + 2 * η) := div_pos (by linarith) hden
  have hv4 : 2 * η / (1 + 2 * η) ≤ 1 / 4 := by rw [div_le_iff₀ hden]; linarith
  have hqm : (1 / 3 : ℝ) * q ^ m ≤ 1 := by
    have : q ^ m ≤ 1 := pow_le_one₀ (by simp only [q]; nlinarith) (by simp only [q]; nlinarith)
    linarith
  cases b
  · simp only [bitVal_false, sub_zero] at ht ⊢
    have h0 := eval_stepPoly_bounds_zero hη0 hη6 hm (abs_le.mp ht)
    exact ⟨⟨h0.1, h0.2.trans hqm⟩, by rw [abs_of_nonneg h0.1]; exact h0.2⟩
  · simp only [bitVal_true] at ht ⊢
    have hab := abs_le.mp ht
    have h0 := eval_stepPoly_bounds_zero hη0 hη6 hm (t := 1 - t) ⟨by linarith, by linarith⟩
    have hsym : (stepPoly η m).eval t = 1 - (stepPoly η m).eval (1 - t) := by
      simpa using eval_stepPoly_one_sub hη0 hm (1 - t)
    rw [hsym]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [show 1 - (stepPoly η m).eval (1 - t) - 1 = -(stepPoly η m).eval (1 - t) by ring,
      abs_neg, abs_of_nonneg h0.1]
    exact h0.2

end StepPoly

/-! ### Part 4: Discrete Roots-of-Unity Coefficient Bound -/

section RootsOfUnity

private lemma norm_coeff_mul_pow_le {D : ℕ} {H : ℂ[X]} (hH : H.natDegree ≤ D) {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hbound : ∀ z : ℂ, ‖z‖ = ρ → ‖H.eval z‖ ≤ B) (k : ℕ) :
    ‖H.coeff k‖ * ρ ^ k ≤ B := by
  by_cases hk : k ≤ D
  · let M : ℕ := D + 1
    have hMpos : 0 < M := Nat.succ_pos D
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    have hω_norm : ‖ω‖ = 1 := by
      rw [show ω = Complex.exp (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I) by
        simp only [ω]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hω_inv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
    have horth (m : ℕ) (hm : m < M) :
        ∑ j ∈ range M, (ω ^ m * (ω⁻¹) ^ k) ^ j = if m = k then (M : ℂ) else 0 := by
      by_cases hmk : m = k
      · subst hmk
        have h1 : ω ^ m * (ω⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hω_ne, one_pow]
        rw [h1]; simp
      · simp only [hmk, ↓reduceIte]
        have hne1 : ω ^ m * (ω⁻¹) ^ k ≠ 1 := by
          intro h1
          have hexp : ω ^ m * (ω⁻¹) ^ k =
              Complex.exp (((2 * Real.pi * ((m : ℝ) -
                (k : ℝ)) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
            simp only [ω, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hexp, Complex.exp_eq_one_iff] at h1
          obtain ⟨n, hn⟩ := h1
          have hreal : 2 * Real.pi * ((m : ℝ) - (k : ℝ)) / (M : ℝ) = n * (2 * Real.pi) := by
            have hr : (n : ℂ) * (2 * Real.pi * Complex.I) =
                ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hr] at hn
            simpa [Complex.mul_im] using congrArg Complex.im hn
          have hdiv : ((m : ℝ) - (k : ℝ)) / (M : ℝ) = (n : ℝ) := by
            have hmul : ((m : ℝ) - (k : ℝ)) / (M : ℝ) * (2 * Real.pi) =
              (n : ℝ) * (2 * Real.pi) := by
              linarith [show 2 * Real.pi * ((m : ℝ) - (k : ℝ)) / (M : ℝ) =
                ((m : ℝ) - (k : ℝ)) / (M : ℝ) * (2 * Real.pi) by ring]
            exact mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
          have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
          have hint : (m : ℤ) - (k : ℤ) = n * (M : ℤ) := by
            exact_mod_cast (div_eq_iff hMR.ne').mp hdiv
          have : -(M : ℤ) < (m : ℤ) - (k : ℤ) := by omega
          have : (m : ℤ) - (k : ℤ) < (M : ℤ) := by omega
          have : (0 : ℤ) < M := Int.natCast_pos.mpr hMpos
          rcases lt_trichotomy n 0 with _ | rfl | _
          · nlinarith
          · simp at hint; omega
          · nlinarith
        rw [geom_sum_eq hne1]
        have hpowM : (ω ^ m * (ω⁻¹) ^ k) ^ M = 1 := by
          have hωM : ω ^ M = 1 := by
            simp only [ω, ← Complex.exp_nat_mul]
            rw [mul_div_cancel₀ _ hMC, Complex.exp_two_pi_mul_I]
          rw [mul_pow, ← pow_mul, mul_comm m M, pow_mul, hωM, one_pow, one_mul,
            ← pow_mul, mul_comm k M, pow_mul, inv_pow, hωM, inv_one, one_pow]
        rw [hpowM, sub_self, zero_div]
    have hcoeff_eq :
        H.coeff k * (ρ : ℂ) ^ k * (M : ℂ) =
          ∑ j ∈ range M, H.eval ((ρ : ℂ) * ω ^ j) * (ω⁻¹) ^ (k * j) := by
      have hHsum : H = ∑ m ∈ range M, C (H.coeff m) * X ^ m := by
        conv_lhs => rw [Polynomial.as_sum_range' H M (Nat.lt_succ_of_le hH)]
        exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.C_mul_X_pow_eq_monomial]
      conv_rhs =>
        arg 2; ext j
        rw [hHsum, eval_sum_eq]
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner (m : ℕ) (hm : m ∈ range M) :
          ∑ j ∈ range M, H.coeff m * ((ρ : ℂ) * ω ^ j) ^ m * (ω⁻¹) ^ (k * j) =
            if m = k then H.coeff k * (ρ : ℂ) ^ k * (M : ℂ) else 0 := by
        have hfac :
            ∑ j ∈ range M, H.coeff m * ((ρ : ℂ) * ω ^ j) ^ m * (ω⁻¹) ^ (k * j) =
            H.coeff m * (ρ : ℂ) ^ m * ∑ j ∈ range M, (ω ^ m * (ω⁻¹) ^ k) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j m]; ring
        rw [hfac, horth m (mem_range.mp hm)]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have hkM : k ∈ range M := mem_range.mpr (Nat.lt_succ_of_le hk)
      simp only [hkM, ↓reduceIte]
    have hnorm := congrArg norm hcoeff_eq
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      Complex.norm_natCast] at hnorm
    have hle : ‖∑ j ∈ range M, H.eval ((ρ : ℂ) * ω ^ j) * (ω⁻¹) ^ (k * j)‖ ≤ M * B := by
      calc ‖∑ j ∈ range M, H.eval ((ρ : ℂ) * ω ^ j) * (ω⁻¹) ^ (k * j)‖
          ≤ ∑ j ∈ range M, ‖H.eval ((ρ : ℂ) * ω ^ j) * (ω⁻¹) ^ (k * j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ range M, B := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_pow, hω_inv_norm, one_pow, mul_one]
            refine hbound ((ρ : ℂ) * ω ^ j) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_pow, hω_norm,
              one_pow, mul_one]
        _ = M * B := by simp
    rw [← hnorm] at hle
    have : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
    nlinarith
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < k), hB]

end RootsOfUnity

/-! ### Part 5: Sherstov's Robust Polynomial Construction -/

section SherstovConstruction

private lemma totalDegree_coeff_telescoping_le {N m₀ R : ℕ}
    (Δ : ℕ → ℝ[X]) (hΔ0 : (Δ 0).natDegree ≤ 2 * m₀)
    (hΔr : ∀ r, 1 ≤ r → (Δ r).natDegree ≤ 2 * (2 ^ r * m₀))
    (P : MvPolynomial (Fin N) ℝ) :
    let liftY (i : Fin N) (q : ℝ[X]) : MvPolynomial (Fin N) ℝ :=
      Polynomial.aeval (MvPolynomial.X i) q
    let arg (i : Fin N) : (MvPolynomial (Fin N) ℝ)[X] :=
      C (liftY i (Δ 0)) + ∑ r ∈ Icc 1 R, C (liftY i (Δ r)) * X ^ (2 ^ r)
    ∀ k : ℕ, ((MvPolynomial.aeval arg P).coeff k).totalDegree ≤ 2 * m₀ * (P.totalDegree + k) := by
  classical
  intro liftY arg
  have hlift_deg (i : Fin N) (q : ℝ[X]) : (liftY i q).totalDegree ≤ q.natDegree := by
    simp only [liftY]
    conv_lhs => rw [q.as_sum_range, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
    have hjle : j ≤ q.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [Polynomial.aeval_monomial]
    have hX : ((MvPolynomial.X i : MvPolynomial (Fin N) ℝ) ^ j).totalDegree ≤ j := by
      rw [MvPolynomial.X_pow_eq_monomial]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (totalDegree_C_mul_le_of_mv _ _).trans (hX.trans hjle)
  have harg_deg (i : Fin N) (j : ℕ) : ((arg i).coeff j).totalDegree ≤ 2 * m₀ * (1 + j) := by
    simp only [arg, coeff_add, coeff_C]
    rw [coeff_sum_eq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs
      · exact (hlift_deg i (Δ 0)).trans (hΔ0.trans (by nlinarith))
      · simp
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
      rw [coeff_C_mul_X_pow]
      split_ifs with hjeq
      · subst hjeq
        have := (hlift_deg i (Δ r)).trans (hΔr r (mem_Icc.mp hr).1)
        nlinarith
      · simp
  have hmul_step : ∀ {d₁ d₂ : ℕ} {A B : (MvPolynomial (Fin N) ℝ)[X]},
      (∀ k, (A.coeff k).totalDegree ≤ 2 * m₀ * (d₁ + k)) →
      (∀ k, (B.coeff k).totalDegree ≤ 2 * m₀ * (d₂ + k)) →
      ∀ k, ((A * B).coeff k).totalDegree ≤ 2 * m₀ * (d₁ + d₂ + k) := by
    intro d₁ d₂ A B hA hB k
    rw [Polynomial.coeff_mul]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p hp => ?_)
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hA p.1; have h2 := hB p.2
    nlinarith
  have hpow_step (i : Fin N) (e : ℕ) :
      ∀ k, (((arg i) ^ e).coeff k).totalDegree ≤ 2 * m₀ * (e + k) := by
    induction e with
    | zero => intro k; simp only [pow_zero, coeff_one]; split_ifs <;> simp
    | succ e ih =>
      intro k; rw [pow_succ]; simpa [Nat.add_assoc] using hmul_step ih (harg_deg i) k
  have hmon_step (s : Fin N →₀ ℕ) :
      ∀ k, ((s.prod fun i e => (arg i) ^ e).coeff k).totalDegree ≤
        2 * m₀ * ((s.sum fun _ e => e) + k) := by
    induction s using Finsupp.induction with
    | zero =>
      intro k
      simp only [Finsupp.prod_zero_index, Finsupp.sum_zero_index, coeff_one]
      split_ifs <;> simp
    | single_add i e s hi he ih =>
      intro k
      have hprod1 : (Finsupp.single i e).prod (fun j c => (arg j) ^ c) = (arg i) ^ e :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hprod1,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      exact hmul_step (hpow_step i e) ih k
  intro k
  conv_lhs => rw [P.as_sum, map_sum, coeff_sum_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.aeval_monomial,
    IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ) (MvPolynomial (Fin N) ℝ)[X],
    Polynomial.algebraMap_eq, coeff_C_mul]
  refine (totalDegree_C_mul_le_of_mv _ _).trans ?_
  have hsle : (s.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
  exact (hmon_step s k).trans (by nlinarith)

/-- **Sherstov's Robust Polynomial Theorem (parameterized by noise `η ∈ (0, 1/6]`)**:
Given `f ∈ lowDegree ℝ (Fin N) d` with `|f x| ≤ M` on `{0, 1}^N`, noise level `η ∈ (0, 1/6]`,
and target error `δ > 0`, let `q = 4 * v * (1 - v)` where `v = 2 * η / (1 + 2 * η)`.
Choose any `m₀ ≥ 1`, `ρ ≥ 2` with `q ^ m₀ ≤ 1 / (10000 * ρ ^ 2)` and `K : ℕ` with
`80 * M * 2 ^ d / ρ ^ K ≤ δ / 2`. Then there exists `P : MvPolynomial (Fin N) ℝ` with
`P.totalDegree ≤ 2 * m₀ * (d + K)` such that for all `x : BitString N` and `Δ : Fin N → ℝ`
with `∀ i, |Δ i| ≤ η`, `|MvPolynomial.eval (fun i => bitVal ℝ (x i) + Δ i) P - f x| ≤ δ`. -/
theorem exists_robust_mvPolynomial {N d m₀ K : ℕ} {f : BitString N → ℝ}
    (hf_deg : f ∈ lowDegree ℝ (Fin N) d) {M η δ ρ : ℝ} (hM : 0 < M)
    (hf_bd : ∀ x, |f x| ≤ M) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) (hδ : 0 < δ)
    (hm₀ : 1 ≤ m₀) (hρ : 2 ≤ ρ)
    (hq_small : (4 * (2 * η / (1 + 2 * η)) * (1 - 2 * η / (1 + 2 * η))) ^ m₀ ≤
      1 / (10000 * ρ ^ 2))
    (hK : 80 * M * 2 ^ d / ρ ^ K ≤ δ / 2) :
    ∃ P : MvPolynomial (Fin N) ℝ, P.totalDegree ≤ 2 * m₀ * (d + K) ∧
      ∀ (x : BitString N) (Δ : Fin N → ℝ), (∀ i, |Δ i| ≤ η) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + Δ i) P - f x| ≤ δ := by
  classical
  set v := 2 * η / (1 + 2 * η)
  set q := 4 * v * (1 - v)
  have hden : (0 : ℝ) < 1 + 2 * η := by linarith
  have hv0 : 0 < v := div_pos (by linarith) hden
  have hv4 : v ≤ 1 / 4 := by rw [div_le_iff₀ hden]; linarith
  have hq0 : 0 < q := by simp only [q]; nlinarith
  have hq34 : q ≤ 3 / 4 := by simp only [q]; nlinarith
  have hqm0_lt1 : q ^ m₀ < 1 := by
    have hρ2 : (4 : ℝ) ≤ ρ ^ 2 := by nlinarith
    have : 1 / (10000 * ρ ^ 2) ≤ 1 / 40000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hexR : ∃ R : ℕ, 2 * (d : ℝ) ^ 2 * M * ((1 / 3 : ℝ) * (q ^ m₀) ^ (2 ^ R)) ≤ δ / 2 := by
    have htend : Filter.Tendsto (fun n : ℕ => (q ^ m₀) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqm0_lt1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨R, hR⟩ := htend (δ / (2 * (2 * (d : ℝ) ^ 2 * M + 1))) (by positivity)
    refine ⟨R, ?_⟩
    have hsmall := hR (2 ^ R) (Nat.le_of_lt Nat.lt_two_pow_self)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    have hmul : (2 * (d : ℝ) ^ 2 * M) * (q ^ m₀) ^ (2 ^ R) ≤
        (2 * (d : ℝ) ^ 2 * M + 1) * (δ / (2 * (2 * (d : ℝ) ^ 2 * M + 1))) :=
      mul_le_mul (by linarith) hsmall.le (by positivity) (by positivity)
    have hsimp : (2 * (d : ℝ) ^ 2 * M + 1) * (δ / (2 * (2 * (d : ℝ) ^ 2 * M + 1))) = δ / 2 := by
      have hne : (2 * (d : ℝ) ^ 2 * M + 1) ≠ 0 := by positivity
      field_simp [hne]
    nlinarith [show (0 : ℝ) ≤ (q ^ m₀) ^ (2 ^ R) by positivity]
  obtain ⟨R, hR⟩ := hexR
  let Δp : ℕ → ℝ[X] := fun r =>
    if r = 0 then stepPoly η m₀ else stepPoly η (2 ^ r * m₀) - stepPoly η (2 ^ (r - 1) * m₀)
  have hΔ0 : (Δp 0).natDegree ≤ 2 * m₀ := by simpa [Δp] using natDegree_stepPoly_le η m₀
  have hΔr : ∀ r, 1 ≤ r → (Δp r).natDegree ≤ 2 * (2 ^ r * m₀) := by
    intro r hr
    have hr0 : r ≠ 0 := by omega
    simp only [Δp, hr0, ↓reduceIte]
    have hpow : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_stepPoly_le η _) ((natDegree_stepPoly_le η _).trans (by nlinarith)))
  let P0 := multilinearExtension f
  have hP0deg : P0.totalDegree ≤ d := totalDegree_multilinearExtension_le_of_mem_lowDegree hf_deg
  let liftY (i : Fin N) (p : ℝ[X]) : MvPolynomial (Fin N) ℝ :=
    Polynomial.aeval (MvPolynomial.X i) p
  let arg (i : Fin N) : (MvPolynomial (Fin N) ℝ)[X] :=
    C (liftY i (Δp 0)) + ∑ r ∈ Icc 1 R, C (liftY i (Δp r)) * X ^ (2 ^ r)
  let Hpoly : (MvPolynomial (Fin N) ℝ)[X] := MvPolynomial.aeval arg P0
  let Prob : MvPolynomial (Fin N) ℝ := ∑ k ∈ range (K + 1), Hpoly.coeff k
  refine ⟨Prob, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hkle : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact (totalDegree_coeff_telescoping_le Δp hΔ0 hΔr P0 k).trans (by nlinarith)
  · intro x Δ hΔ
    let y : Fin N → ℝ := fun i => bitVal ℝ (x i) + Δ i
    have hy_dist (i : Fin N) : |y i - bitVal ℝ (x i)| ≤ η := by simpa [y] using hΔ i
    have htele (i : Fin N) :
        (Δp 0).eval (y i) + ∑ r ∈ Icc 1 R, (Δp r).eval (y i) =
          (stepPoly η (2 ^ R * m₀)).eval (y i) := by
      clear hR
      induction R with
      | zero => simp [Δp]
      | succ R ih =>
        rw [show Icc 1 (R + 1) = insert (R + 1) (Icc 1 R) by
              ext r; simp only [mem_Icc, mem_insert]; omega,
            Finset.sum_insert (by simp)]
        have hstep : (Δp (R + 1)).eval (y i) =
            (stepPoly η (2 ^ (R + 1) * m₀)).eval (y i) -
              (stepPoly η (2 ^ R * m₀)).eval (y i) := by simp [Δp]
        linarith
    let evalYC : MvPolynomial (Fin N) ℝ →+* ℂ := (Complex.ofRealHom).comp (MvPolynomial.eval y)
    let Hy : ℂ[X] := Hpoly.map evalYC
    have hHy_coeff (k : ℕ) : Hy.coeff k = ((MvPolynomial.eval y (Hpoly.coeff k) : ℝ) : ℂ) := by
      simp [Hy, evalYC]
    have hlift_eval (i : Fin N) (p : ℝ[X]) : MvPolynomial.eval y (liftY i p) = p.eval (y i) := by
      simp only [liftY]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum,
        Polynomial.eval_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hHy_eval (u : ℂ) :
        Hy.eval u = MvPolynomial.aeval
          (fun i => (((Δp 0).eval (y i) : ℝ) : ℂ) +
            ∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)) P0 := by
      let φ : (MvPolynomial (Fin N) ℝ)[X] →+* ℂ :=
        (Polynomial.evalRingHom u).comp (Polynomial.mapRingHom evalYC)
      have hφ_def : Hy.eval u = φ (MvPolynomial.aeval arg P0) := rfl
      have harg_φ (i : Fin N) :
          φ (arg i) = (((Δp 0).eval (y i) : ℝ) : ℂ) +
            ∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r) := by
        change (Polynomial.map evalYC (arg i)).eval u = _
        simp only [arg, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_sum_eq, eval_mul,
          eval_C, eval_pow, eval_X, evalYC, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
          hlift_eval]
      rw [hφ_def, P0.as_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
      congr 1
      · simp [φ, evalYC]
      · exact Finsupp.prod_congr fun i _ => by rw [map_pow, harg_φ i]
    have hHy_bd : ∀ u : ℂ, ‖u‖ = ρ → ‖Hy.eval u‖ ≤ 40 * M * 2 ^ d := by
      intro u hu
      rw [hHy_eval u]
      refine norm_aeval_multilinearExtension_complex_le hf_deg hM.le hf_bd x fun i => ?_
      have h0 := (eval_stepPoly_mem_Icc hη0 hη6 hm₀ (x i) (hy_dist i)).2
      have h0_small : |(Δp 0).eval (y i) - bitVal ℝ (x i)| ≤ 1 / 30000 := by
        simp only [Δp, ↓reduceIte]
        have hρ2 : (4 : ℝ) ≤ ρ ^ 2 := by nlinarith
        have hqle : q ^ m₀ ≤ 1 / 40000 :=
          hq_small.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        linarith [h0]
      have hterm' (r : ℕ) (hr : r ∈ Icc 1 R) :
          ‖(((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)‖ ≤
            (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        have hr0 : r ≠ 0 := by omega
        have hm1 : 1 ≤ 2 ^ r * m₀ := Nat.mul_pos (Nat.two_pow_pos _) hm₀
        have hm2 : 1 ≤ 2 ^ (r - 1) * m₀ := Nat.mul_pos (Nat.two_pow_pos _) hm₀
        have hb1 := (eval_stepPoly_mem_Icc hη0 hη6 hm1 (x i) (hy_dist i)).2
        have hb2 := (eval_stepPoly_mem_Icc hη0 hη6 hm2 (x i) (hy_dist i)).2
        have hΔabs : |(Δp r).eval (y i)| ≤ (2 / 3 : ℝ) * (q ^ m₀) ^ (2 ^ (r - 1)) := by
          simp only [Δp, hr0, ↓reduceIte, eval_sub]
          have hpow1 : q ^ (2 ^ r * m₀) ≤ q ^ (2 ^ (r - 1) * m₀) :=
            pow_le_pow_unit hq0.le (by linarith)
              (Nat.mul_le_mul_right m₀ (Nat.pow_le_pow_right (by decide) (by omega)))
          have hpow2 : q ^ (2 ^ (r - 1) * m₀) = (q ^ m₀) ^ (2 ^ (r - 1)) := by
            rw [mul_comm, pow_mul]
          have htri := abs_sub_le ((stepPoly η (2 ^ r * m₀)).eval (y i)) (bitVal ℝ (x i))
            ((stepPoly η (2 ^ (r - 1) * m₀)).eval (y i))
          rw [abs_sub_comm (bitVal ℝ (x i))] at htri
          linarith [hb1, hb2, hpow1, hpow2]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hu]
        have hpow_split : ρ ^ (2 ^ r) = (ρ ^ 2) ^ (2 ^ (r - 1)) := by
          rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hr1]
        have hprod : (q ^ m₀) ^ (2 ^ (r - 1)) * ρ ^ (2 ^ r) ≤ (1 / 10000 : ℝ) ^ (2 ^ (r - 1)) := by
          rw [hpow_split, ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have := mul_le_mul_of_nonneg_right hq_small (by positivity : 0 ≤ ρ ^ 2)
          have hρne : ρ ^ 2 ≠ 0 := by positivity
          calc q ^ m₀ * ρ ^ 2 ≤ 1 / (10000 * ρ ^ 2) * ρ ^ 2 := this
            _ = 1 / 10000 := by field_simp [hρne]
        have hge1 : 1 + (r - 1) ≤ 2 ^ (r - 1) := by
          have := Nat.lt_two_pow_self (n := r - 1); omega
        have hbound_pow :
            (1 / 10000 : ℝ) ^ (2 ^ (r - 1)) ≤ (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
          calc (1 / 10000 : ℝ) ^ (2 ^ (r - 1))
              ≤ (1 / 10000 : ℝ) ^ (1 + (r - 1)) := pow_le_pow_unit (by norm_num) (by norm_num) hge1
            _ = (1 / 10000 : ℝ) * (1 / 10000 : ℝ) ^ (r - 1) := by rw [pow_add, pow_one]
            _ ≤ (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by gcongr; norm_num
        calc |(Δp r).eval (y i)| * ρ ^ (2 ^ r)
            ≤ (2 / 3 : ℝ) * ((q ^ m₀) ^ (2 ^ (r - 1)) * ρ ^ (2 ^ r)) := by
              have := mul_le_mul_of_nonneg_right hΔabs (by positivity : 0 ≤ ρ ^ (2 ^ r)); linarith
          _ ≤ (2 / 3 : ℝ) * (1 / 10000 : ℝ) ^ (2 ^ (r - 1)) := by gcongr
          _ ≤ (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
              have : (0 : ℝ) ≤ (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by positivity
              linarith [hbound_pow]
      have hsum_small :
          ‖∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)‖ ≤ 1 / 5000 := by
        calc ‖∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)‖
            ≤ ∑ r ∈ Icc 1 R, ‖(((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)‖ := norm_sum_le _ _
          _ ≤ ∑ r ∈ Icc 1 R, (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := Finset.sum_le_sum hterm'
          _ = (1 / 10000 : ℝ) * ∑ k ∈ range R, (1 / 2 : ℝ) ^ k := by
              rw [← Finset.mul_sum]; congr 1
              refine Finset.sum_nbij (fun r => r - 1) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro r hr; simp only [mem_Icc, mem_range] at hr ⊢; omega
              · intro r₁ hr₁ r₂ hr₂ h; dsimp only at h; simp only [mem_coe,
                mem_Icc] at hr₁ hr₂; omega
              · intro k hk
                exact ⟨k + 1, by simp only [mem_coe, mem_range, mem_Icc] at hk ⊢; omega,
                  by dsimp only; omega⟩
          _ ≤ (1 / 10000 : ℝ) * 2 := by
              have hgeom : ∑ k ∈ range R, (1 / 2 : ℝ) ^ k ≤ 2 := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
                  show ((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ R by ring]
                linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R by positivity]
              linarith
          _ = 1 / 5000 := by norm_num
      have hrearr :
          ((((Δp 0).eval (y i) : ℝ) : ℂ) +
            ∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)) - (bitVal ℝ (x i) : ℂ) =
          ((((Δp 0).eval (y i) - bitVal ℝ (x i) : ℝ) : ℂ)) +
            ∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r) := by push_cast; ring
      rw [hrearr]
      calc ‖((((Δp 0).eval (y i) - bitVal ℝ (x i) : ℝ) : ℂ)) +
              ∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)‖
          ≤ ‖((((Δp 0).eval (y i) - bitVal ℝ (x i) : ℝ) : ℂ))‖ +
            ‖∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * u ^ (2 ^ r)‖ := norm_add_le _ _
        _ ≤ 1 / 30000 + 1 / 5000 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith [h0_small, hsum_small]
        _ ≤ 1 / 1000 := by norm_num
    let zR : Fin N → ℝ := fun i => (stepPoly η (2 ^ R * m₀)).eval (y i)
    have hHy1 : (Hy.eval 1).re = MvPolynomial.eval zR P0 := by
      rw [hHy_eval 1]
      have h1 (i : Fin N) :
          (((Δp 0).eval (y i) : ℝ) : ℂ) +
            ∑ r ∈ Icc 1 R, (((Δp r).eval (y i) : ℝ) : ℂ) * (1 : ℂ) ^ (2 ^ r) = (zR i : ℂ) := by
        simp only [one_pow, mul_one, zR, ← htele i]; push_cast; rfl
      simp_rw [h1]
      have hmap : MvPolynomial.aeval (fun i => (zR i : ℂ)) P0 =
          ((MvPolynomial.eval zR P0 : ℝ) : ℂ) := by
        have hcomp : MvPolynomial.eval₂ ((algebraMap ℝ ℂ).comp (RingHom.id ℝ))
            (fun i => algebraMap ℝ ℂ (zR i)) P0 =
            algebraMap ℝ ℂ (MvPolynomial.eval₂ (RingHom.id ℝ) zR P0) :=
          (MvPolynomial.hom_eval₂ P0 (RingHom.id ℝ) (algebraMap ℝ ℂ) zR).symm
        simp only [RingHom.comp_id, Complex.coe_algebraMap] at hcomp
        exact hcomp
      rw [hmap, Complex.ofReal_re]
    have hpartA : |MvPolynomial.eval zR P0 - f x| ≤ δ / 2 := by
      have hmR : 1 ≤ 2 ^ R * m₀ := Nat.mul_pos (Nat.two_pow_pos _) hm₀
      have hzR_mem (i : Fin N) : zR i ∈ Set.Icc (0 : ℝ) 1 :=
        (eval_stepPoly_mem_Icc hη0 hη6 hmR (x i) (hy_dist i)).1
      have hzR_dist (i : Fin N) : |zR i - bitVal ℝ (x i)| ≤ (1 / 3 : ℝ) * (q ^ m₀) ^ (2 ^ R) := by
        have hpow : q ^ (2 ^ R * m₀) = (q ^ m₀) ^ (2 ^ R) := by rw [mul_comm, pow_mul]
        simpa only [zR, ← hpow] using (eval_stepPoly_mem_Icc hη0 hη6 hmR (x i) (hy_dist i)).2
      have hεR_le1 : (1 / 3 : ℝ) * (q ^ m₀) ^ (2 ^ R) ≤ 1 := by
        linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ q ^ m₀) hqm0_lt1.le (n := 2 ^ R)]
      exact (abs_eval_multilinearExtension_sub_le hf_deg hf_bd x hzR_mem
        (by positivity) hεR_le1 hzR_dist).trans hR
    have hpartB : |MvPolynomial.eval y Prob - (Hy.eval 1).re| ≤ δ / 2 := by
      have hHy_re_eval1 : (Hy.eval 1).re =
          ∑ k ∈ range (Hy.natDegree + 1), MvPolynomial.eval y (Hpoly.coeff k) := by
        rw [Polynomial.eval_eq_sum_range, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [hHy_coeff]
      have hProb_eval : MvPolynomial.eval y Prob =
          ∑ k ∈ range (K + 1), MvPolynomial.eval y (Hpoly.coeff k) := by simp [Prob]
      rw [hProb_eval, hHy_re_eval1]
      by_cases hKD : Hy.natDegree ≤ K
      · have heq : ∑ k ∈ range (K + 1), MvPolynomial.eval y (Hpoly.coeff k) =
            ∑ k ∈ range (Hy.natDegree + 1), MvPolynomial.eval y (Hpoly.coeff k) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk2 => ?_
          have hc0 : Hy.coeff k = 0 := coeff_eq_zero_of_natDegree_lt
            (by simp only [mem_range] at hk2; omega)
          rwa [hHy_coeff, Complex.ofReal_eq_zero] at hc0
        rw [heq, sub_self, abs_zero]; linarith
      · have hsplit : range (Hy.natDegree + 1) =
            range (K + 1) ∪ Ico (K + 1) (Hy.natDegree + 1) := by
          ext k; simp only [mem_range, mem_union, mem_Ico]; omega
        have hdisj : Disjoint (range (K + 1)) (Ico (K + 1) (Hy.natDegree + 1)) := by
          rw [disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
        rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left, abs_neg]
        have hcoeff_bd (k : ℕ) : |MvPolynomial.eval y (Hpoly.coeff k)| ≤
          40 * M * 2 ^ d / ρ ^ k := by
          have h := norm_coeff_mul_pow_le (le_refl Hy.natDegree) (by linarith : 0 < ρ)
            (by positivity) hHy_bd k
          rw [hHy_coeff, Complex.norm_real, Real.norm_eq_abs] at h
          exact (le_div_iff₀ (by positivity)).mpr h
        calc |∑ k ∈ Ico (K + 1) (Hy.natDegree + 1), MvPolynomial.eval y (Hpoly.coeff k)|
            ≤ ∑ k ∈ Ico (K + 1) (Hy.natDegree + 1), |MvPolynomial.eval y (Hpoly.coeff k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Ico (K + 1) (Hy.natDegree + 1), (40 * M * 2 ^ d / ρ ^ k) :=
              Finset.sum_le_sum fun k _ => hcoeff_bd k
          _ ≤ 80 * M * 2 ^ d / ρ ^ K := by
              have hfac : ∑ k ∈ Ico (K + 1) (Hy.natDegree + 1), (40 * M * 2 ^ d / ρ ^ k) =
                  (40 * M * 2 ^ d / ρ ^ (K + 1)) *
                    ∑ j ∈ range (Hy.natDegree - K), (1 / ρ) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_nbij (fun k => k - (K + 1)) ?_ ?_ ?_ ?_
                · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
                · intro k₁ hk₁ k₂ hk₂ h; dsimp only at h; simp only [mem_coe, mem_Ico] at hk₁ hk₂
                  omega
                · intro j hj
                  refine ⟨j + (K + 1), ?_, by dsimp only; omega⟩
                  simp only [mem_coe, mem_range, mem_Ico] at hj ⊢; omega
                · intro k hk
                  have hk1 : K + 1 ≤ k := (mem_Ico.mp hk).1
                  have hρne : ρ ≠ 0 := by linarith
                  rw [one_div_pow]
                  field_simp [hρne]
                  rw [← pow_add, Nat.add_sub_cancel' hk1]
              rw [hfac]
              have hinv_le : 1 / ρ ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              have hgeom : ∑ j ∈ range (Hy.natDegree - K), (1 / ρ) ^ j ≤ 2 := by
                calc ∑ j ∈ range (Hy.natDegree - K), (1 / ρ) ^ j
                    ≤ ∑ j ∈ range (Hy.natDegree - K), (1 / 2 : ℝ) ^ j :=
                      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j
                  _ ≤ 2 := by
                      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
                        show ((1 / 2 : ℝ) ^ (Hy.natDegree - K) - 1) / (1 / 2 - 1) =
                          2 - 2 * (1 / 2 : ℝ) ^ (Hy.natDegree - K) by ring]
                      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Hy.natDegree - K) by positivity]
              calc (40 * M * 2 ^ d / ρ ^ (K + 1)) *
                      ∑ j ∈ range (Hy.natDegree - K), (1 / ρ) ^ j
                  ≤ (40 * M * 2 ^ d / ρ ^ (K + 1)) * 2 := by gcongr
                _ = 80 * M * 2 ^ d / (ρ ^ K * ρ) := by rw [pow_succ]; ring
                _ ≤ 80 * M * 2 ^ d / (ρ ^ K * 1) := by gcongr; linarith
                _ = 80 * M * 2 ^ d / ρ ^ K := by ring
          _ ≤ δ / 2 := hK
    have htri := abs_sub_le (MvPolynomial.eval y Prob) (MvPolynomial.eval zR P0) (f x)
    rw [← hHy1] at htri hpartA
    change |MvPolynomial.eval y Prob - f x| ≤ δ
    linarith [hpartA, hpartB, htri]

/-- **Noise-robust polynomial at noise `η = 1 / 6`**: any function `f ∈ lowDegree ℝ (Fin N) d`
bounded by `M > 0` on `{0, 1}^N` can be made robust to coordinate-wise noise `‖Δ‖_∞ ≤ 1/6`
with additional error `δ > 0` by a polynomial of degree `≤ 76 * (2 * d + ⌈log₂(160 M / δ)⌉ + 1)`. -/
theorem exists_robust_mvPolynomial_sixth {N d : ℕ} {f : BitString N → ℝ}
    (hf_deg : f ∈ lowDegree ℝ (Fin N) d) {M δ : ℝ} (hM : 0 < M) (hf_bd : ∀ x, |f x| ≤ M)
    (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin N) ℝ,
      P.totalDegree ≤ 76 * (2 * d + Nat.ceil (Real.logb 2 (160 * M / δ)) + 1) ∧
      ∀ (x : BitString N) (Δ : Fin N → ℝ), (∀ i, |Δ i| ≤ 1 / 6) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + Δ i) P - f x| ≤ δ := by
  let K := d + Nat.ceil (Real.logb 2 (160 * M / δ)) + 1
  have hq : (4 * (2 * (1 / 6 : ℝ) / (1 + 2 * (1 / 6))) *
      (1 - 2 * (1 / 6) / (1 + 2 * (1 / 6)))) ^ 38 ≤ 1 / (10000 * (2 : ℝ) ^ 2) := by norm_num
  have hK : 80 * M * 2 ^ d / (2 : ℝ) ^ K ≤ δ / 2 := by
    have hpow : 160 * M / δ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (160 * M / δ))) := by
      calc 160 * M / δ = (2 : ℝ) ^ Real.logb 2 (160 * M / δ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ ((Nat.ceil (Real.logb 2 (160 * M / δ)) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (160 * M / δ))) := Real.rpow_natCast 2 _
    have h2K : (2 : ℝ) ^ d * (160 * M / δ) ≤ (2 : ℝ) ^ K := by
      simp only [K, pow_add, pow_one]
      have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 ^ d)
      have : (0 : ℝ) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ Nat.ceil (Real.logb 2 (160 * M / δ)) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h2K (by positivity : 0 ≤ δ / 2)
    have hsimp : δ / 2 * ((2 : ℝ) ^ d * (160 * M / δ)) = 80 * M * 2 ^ d := by
      field_simp [hδ.ne']; ring
    linarith
  obtain ⟨P, hPdeg, hP⟩ := exists_robust_mvPolynomial hf_deg hM hf_bd (by norm_num) le_rfl hδ
    (m₀ := 38) (K := K) (ρ := 2) (by decide) le_rfl hq hK
  exact ⟨P, hPdeg.trans (by simp only [K]; omega), hP⟩

/-- **Noise-robust polynomial at small noise `η = 2 ^ (-s)` (`s ≥ 23`)**: yields the sharp
`O(d + log(M / δ) / (s - 17))` degree bound (with `m₀ = 1` and `ρ = 2 ^ ((s - 17) / 2)`). -/
theorem exists_robust_mvPolynomial_inv_two_pow {N d s : ℕ} (hs : 23 ≤ s)
    {f : BitString N → ℝ} (hf_deg : f ∈ lowDegree ℝ (Fin N) d) {M δ : ℝ} (hM : 0 < M)
    (hf_bd : ∀ x, |f x| ≤ M) (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin N) ℝ,
      P.totalDegree ≤ 2 * d +
        2 * Nat.ceil ((d + Real.logb 2 (160 * M / δ)) / (((s - 17) / 2 : ℕ) : ℝ)) + 2 ∧
      ∀ (x : BitString N) (Δ : Fin N → ℝ), (∀ i, |Δ i| ≤ (2 : ℝ) ^ (-(s : ℤ))) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + Δ i) P - f x| ≤ δ := by
  let a : ℕ := (s - 17) / 2
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  let η : ℝ := (2 : ℝ) ^ (-(s : ℤ))
  have hη0 : 0 < η := by positivity
  have hη6 : η ≤ 1 / 6 := by
    have h2s : (6 : ℝ) ≤ (2 : ℝ) ^ s :=
      le_trans (by norm_num : (6 : ℝ) ≤ 2 ^ 23) (pow_le_pow_right₀ (by norm_num) hs)
    simp only [η, zpow_neg, zpow_natCast, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2s
  let ρ : ℝ := (2 : ℝ) ^ a
  have hρ2 : 2 ≤ ρ :=
    le_trans (by simp : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hq_small : (4 * (2 * η / (1 + 2 * η)) * (1 - 2 * η / (1 + 2 * η))) ^ 1 ≤
      1 / (10000 * ρ ^ 2) := by
    rw [pow_one]
    have hv : 2 * η / (1 + 2 * η) ≤ 2 * η := div_le_self (by positivity) (by linarith)
    have hv0 : 0 ≤ 2 * η / (1 + 2 * η) := by positivity
    have hq_le : 4 * (2 * η / (1 + 2 * η)) * (1 - 2 * η / (1 + 2 * η)) ≤ 8 * η := by nlinarith
    refine hq_le.trans ?_
    simp only [η, ρ, zpow_neg, zpow_natCast]
    have h2pow : 8 * (10000 * ((2 : ℝ) ^ a) ^ 2) ≤ (2 : ℝ) ^ s := by
      calc 8 * (10000 * ((2 : ℝ) ^ a) ^ 2)
          = 80000 * (2 : ℝ) ^ (2 * a) := by rw [← pow_mul, mul_comm a 2]; ring
        _ ≤ (2 : ℝ) ^ 17 * (2 : ℝ) ^ (2 * a) := by gcongr; norm_num
        _ = (2 : ℝ) ^ (17 + 2 * a) := by rw [pow_add]
        _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let K := Nat.ceil ((d + Real.logb 2 (160 * M / δ)) / (a : ℝ)) + 1
  have hK : 80 * M * 2 ^ d / ρ ^ K ≤ δ / 2 := by
    have hKge : (d : ℝ) + Real.logb 2 (160 * M / δ) ≤ (a : ℝ) * (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left
        (Nat.le_ceil ((d + Real.logb 2 (160 * M / δ)) / (a : ℝ))) ha_pos.le
      rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
      have hK1 : (Nat.ceil ((d + Real.logb 2 (160 * M / δ)) / (a : ℝ)) : ℝ) ≤ K := by
        simp only [K]; push_cast; linarith
      nlinarith
    have hpow : (2 : ℝ) ^ d * (160 * M / δ) ≤ ρ ^ K := by
      rw [show (2 : ℝ) ^ d * (160 * M / δ) = (2 : ℝ) ^ ((d : ℝ) + Real.logb 2 (160 * M / δ)) by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]]
      calc (2 : ℝ) ^ ((d : ℝ) + Real.logb 2 (160 * M / δ))
          ≤ (2 : ℝ) ^ ((a : ℝ) * (K : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hKge
        _ = (2 : ℝ) ^ ((a * K : ℕ) : ℝ) := by push_cast; rfl
        _ = (2 : ℝ) ^ (a * K) := Real.rpow_natCast 2 _
        _ = ρ ^ K := by simp only [ρ, pow_mul]
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ δ / 2)
    have hsimp : δ / 2 * ((2 : ℝ) ^ d * (160 * M / δ)) = 80 * M * 2 ^ d := by
      field_simp [hδ.ne']; ring
    linarith
  obtain ⟨P, hPdeg, hP⟩ := exists_robust_mvPolynomial hf_deg hM hf_bd hη0 hη6 hδ
    (m₀ := 1) (K := K) (ρ := ρ) le_rfl hρ2 hq_small hK
  exact ⟨P, hPdeg.trans (by simp only [K, a]; omega), hP⟩

/-- Composing a multivariate polynomial `P : MvPolynomial (Fin N) ℝ` of total degree `≤ D`
with functions `q : Fin N → (Fin m → Bool) → ℝ` each lying in `lowDegree ℝ (Fin m) E`
produces a function in `lowDegree ℝ (Fin m) (D * E)`. -/
theorem eval_comp_mem_lowDegree {N m D E : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.totalDegree ≤ D) {q : Fin N → BitString m → ℝ}
    (hq : ∀ i, q i ∈ lowDegree ℝ (Fin m) E) :
    (fun y => MvPolynomial.eval (fun i => q i y) P) ∈ lowDegree ℝ (Fin m) (D * E) := by
  classical
  have hsum : (fun y => MvPolynomial.eval (fun i => q i y) P) =
      ∑ s ∈ P.support, P.coeff s • (fun y => s.prod fun i e => (q i y) ^ e) := by
    funext y
    conv_lhs => rw [P.as_sum, map_sum]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by simp [MvPolynomial.eval_monomial]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  have hsle : (s.sum fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hs).trans hP
  have hprod : (fun y => s.prod fun i e => (q i y) ^ e) ∈
      lowDegree ℝ (Fin m) ((s.sum fun _ e => e) * E) := by
    clear hs hsle hsum
    induction s using Finsupp.induction with
    | zero => simpa using const_mem_lowDegree (R := ℝ) (ι := Fin m) 0 (1 : ℝ)
    | single_add i e s hi he ih =>
      have hfn : (fun y => (Finsupp.single i e + s).prod fun j k => (q j y) ^ k) =
          (q i) ^ e * (fun y => s.prod fun j k => (q j y) ^ k) := by
        funext y
        simp only [Pi.mul_apply, Pi.pow_apply]
        have h1 : (Finsupp.single i e).prod (fun j k => (q j y) ^ k) = (q i y) ^ e :=
          Finsupp.prod_single_index (pow_zero _)
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), h1]
      rw [hfn, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, add_mul]
      exact mul_mem_lowDegree (pow_mem_lowDegree (hq i) e) ih
  exact lowDegree_mono (Nat.mul_le_mul_right E hsle) hprod

end SherstovConstruction

end CslibFrontier.Computability.QueryComplexity
