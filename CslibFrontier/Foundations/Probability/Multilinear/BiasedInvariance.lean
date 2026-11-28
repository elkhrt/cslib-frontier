module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Multilinear.Invariance

import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Bonami Lemma and Lipschitz Invariance Principle

Extends the multilinear invariance principle beyond random variables with vanishing third moment,
covering `p`-biased Boolean ensembles (`0 < p < 1`) where `E[z^3] ≠ 0`:

* `HasFourthMomentBound B μ`: probability measures on `ℝ` with mean `0`, variance `1`, and
  fourth moment `∫ z^4 ∂μ ≤ B`.
* Generalized Bonami lemma (`integral_multilinearEval_pow_four_le_of_fourthMomentBound`):
  `∫ F(z)^4 ∂(Measure.pi μ) ≤ (max 13 (5 * B)) ^ k * (∑ S, c(S)^2)^2` for degree-`k` multilinear
  polynomials `F`.
* `C³` invariance principle (`abs_integral_comp_multilinearEval_sub_le_of_fourthMomentBound`):
  `|E[ψ(F(X))] - E[ψ(F(Y))]| ≤ (C₃ / 3) * (max 13 (5 * B))^(k / 2) * ∑_t Inf_t(F)^(3 / 2)`
  for bounded `C³` test functions `ψ` with `‖ψ'''‖_∞ ≤ C₃`.
* Lipschitz invariance principle (`abs_integral_comp_multilinearEval_sub_le_of_lipschitzWith`):
  via Gaussian smoothing, compares `E[ψ(F(X))]` and `E[ψ(F(Y))]` for arbitrary `L`-Lipschitz
  functions `ψ : ℝ → ℝ`.
-/

public section

namespace CslibFrontier.Multilinear

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Nat

/-! ### Generalized Bonami Lemma without `E[z³] = 0` -/

/-- A standardized real random variable with mean `0`, variance `1`, and fourth moment bounded by
`B ≥ 1` (no symmetry / vanishing third moment assumption). -/
structure HasFourthMomentBound (B : ℝ) (μ : Measure ℝ) : Prop where
  /-- The fourth-moment bound is at least `1`. -/
  one_le : 1 ≤ B
  /-- Finite fourth moment. -/
  memLp_four : MemLp id 4 μ
  /-- Mean zero. -/
  integral_id : ∫ z, z ∂μ = 0
  /-- Unit variance. -/
  integral_sq : ∫ z, z ^ 2 ∂μ = 1
  /-- Fourth moment at most `B`. -/
  integral_pow_four_le : ∫ z, z ^ 4 ∂μ ≤ B

namespace HasFourthMomentBound

variable {B : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Under `HasFourthMomentBound B`, `E|z|³ ≤ √B`. -/
theorem integral_abs_pow_three_le (hμ : HasFourthMomentBound B μ) :
    ∫ s, |s| ^ 3 ∂μ ≤ Real.sqrt B := by
  have h := sq_integral_abs_pow_three_le hμ.memLp_four
  rw [hμ.integral_sq, one_mul] at h
  exact Real.le_sqrt_of_sq_le (h.trans hμ.integral_pow_four_le)

/-- Under `HasFourthMomentBound B`, `(E[z³])² ≤ B`. -/
theorem sq_integral_pow_three_le (hμ : HasFourthMomentBound B μ) :
    (∫ s, s ^ 3 ∂μ) ^ 2 ≤ B := by
  have h1 : |∫ s, s ^ 3 ∂μ| ≤ ∫ s, |s| ^ 3 ∂μ := by
    calc |∫ s, s ^ 3 ∂μ| ≤ ∫ s, |s ^ 3| ∂μ := abs_integral_le_integral_abs
      _ = ∫ s, |s| ^ 3 ∂μ := by congr 1 with s : 1; rw [abs_pow]
  have h2 : (∫ s, |s| ^ 3 ∂μ) ^ 2 ≤ B := by
    have h := sq_integral_abs_pow_three_le hμ.memLp_four
    rw [hμ.integral_sq, one_mul] at h
    exact h.trans hμ.integral_pow_four_le
  have h0 : 0 ≤ |∫ s, s ^ 3 ∂μ| := abs_nonneg _
  have hsq : |∫ s, s ^ 3 ∂μ| ^ 2 ≤ (∫ s, |s| ^ 3 ∂μ) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  rw [sq_abs] at hsq
  exact hsq.trans h2

/-- One-coordinate `C³` replacement step under `HasFourthMomentBound B`: only matching moments of
orders `0, 1, 2` are required. -/
theorem abs_integral_sub_le_of_contDiff_three (hμ : HasFourthMomentBound B μ)
    (hν : HasFourthMomentBound B ν) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ}
    (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) (a b : ℝ) :
    |∫ s, ψ (a + s * b) ∂ν - ∫ s, ψ (a + s * b) ∂μ| ≤ C * Real.sqrt B / 3 * |b| ^ 3 := by
  have h := abs_integral_sub_integral_le_of_moments (n := 2)
    (by exact_mod_cast hν.memLp_four.mono_exponent (by norm_num))
    (by exact_mod_cast hμ.memLp_four.mono_exponent (by norm_num)) ?_ hψ hC a b
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine h.trans ((mul_le_mul_of_nonneg_left
      (add_le_add hν.integral_abs_pow_three_le hμ.integral_abs_pow_three_le)
      (by positivity)).trans_eq ?_)
    rw [show ((2 + 1)! : ℝ) = 6 by norm_num [Nat.factorial]]
    ring
  · intro j hj
    interval_cases j
    · simp
    · simpa using hν.integral_id.trans hμ.integral_id.symm
    · rw [hν.integral_sq, hμ.integral_sq]

end HasFourthMomentBound

/-- General fourth-moment expansion of `e + z * d` for mean-`0`, variance-`1` variables without
requiring `E[z³] = 0`. -/
private theorem integral_add_mul_pow_four_general {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm : MemLp id 4 m) (h1 : ∫ z, z ∂m = 0) (h2 : ∫ z, z ^ 2 ∂m = 1) (e d : ℝ) :
    ∫ z, (e + z * d) ^ 4 ∂m =
      e ^ 4 + 6 * (e ^ 2 * d ^ 2) + 4 * (e * d ^ 3) * (∫ z, z ^ 3 ∂m) +
        d ^ 4 * (∫ z, z ^ 4 ∂m) := by
  have h4 : MemLp id ((4 : ℕ) : ENNReal) m := by exact_mod_cast hm
  have hint0 : Integrable (fun _ : ℝ => e ^ 4) m := integrable_const _
  have hint1 : Integrable (fun z : ℝ => (4 * e ^ 3 * d) * z ^ 1) m :=
    (integrable_pow_of_memLp h4 (j := 1) (by norm_num)).const_mul _
  have hint2 : Integrable (fun z : ℝ => (6 * e ^ 2 * d ^ 2) * z ^ 2) m :=
    (integrable_pow_of_memLp h4 (j := 2) (by norm_num)).const_mul _
  have hint3 : Integrable (fun z : ℝ => (4 * e * d ^ 3) * z ^ 3) m :=
    (integrable_pow_of_memLp h4 (j := 3) (by norm_num)).const_mul _
  have hint4 : Integrable (fun z : ℝ => d ^ 4 * z ^ 4) m :=
    (integrable_pow_of_memLp h4 (j := 4) le_rfl).const_mul _
  have hexp : (fun z : ℝ => (e + z * d) ^ 4) = fun z =>
      ((((e ^ 4 : ℝ) + (4 * e ^ 3 * d) * z ^ 1) + (6 * e ^ 2 * d ^ 2) * z ^ 2) +
        (4 * e * d ^ 3) * z ^ 3) + d ^ 4 * z ^ 4 := by
    funext z; ring
  rw [hexp,
    integral_add
      (f := fun z => (((e ^ 4 + (4 * e ^ 3 * d) * z ^ 1) + (6 * e ^ 2 * d ^ 2) * z ^ 2) +
        (4 * e * d ^ 3) * z ^ 3))
      (g := fun z => d ^ 4 * z ^ 4)
      (((hint0.add hint1).add hint2).add hint3) hint4,
    integral_add
      (f := fun z => (e ^ 4 + (4 * e ^ 3 * d) * z ^ 1) + (6 * e ^ 2 * d ^ 2) * z ^ 2)
      (g := fun z => (4 * e * d ^ 3) * z ^ 3)
      ((hint0.add hint1).add hint2) hint3,
    integral_add
      (f := fun z => e ^ 4 + (4 * e ^ 3 * d) * z ^ 1)
      (g := fun z => (6 * e ^ 2 * d ^ 2) * z ^ 2)
      (hint0.add hint1) hint2,
    integral_add (f := fun _ => e ^ 4) (g := fun z => (4 * e ^ 3 * d) * z ^ 1) hint0 hint1,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [pow_one, h1, h2]
  ring

/-- Numerical induction step of the generalized Bonami lemma without `E[z³] = 0`: with
`C = max 13 (5 * B)`, the cross term `4 * m₃ * W` is absorbed via `4 * m₃ * W ≤ Z + 4 * B * Y`,
giving `X + 6 * Z + 4 * m₃ * W + m₄ * Y ≤ X + 7 * Z + 5 * B * Y ≤ C ^ (k + 1) * (a₂ + b₂) ^ 2`. -/
private theorem bonami_step_general {B C a₂ b₂ X Y Z W m₃ m₄ : ℝ} {k : ℕ}
    (hB : 1 ≤ B) (hC13 : 13 ≤ C) (hC5B : 5 * B ≤ C) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hX : X ≤ C ^ (k + 1) * a₂ ^ 2) (hYk : Y ≤ C ^ k * b₂ ^ 2)
    (hCS1 : Z ^ 2 ≤ X * Y) (hCS2 : W ^ 2 ≤ Z * Y) (hm3 : m₃ ^ 2 ≤ B) (hm4 : m₄ ≤ B) :
    X + 6 * Z + 4 * W * m₃ + Y * m₄ ≤ C ^ (k + 1) * (a₂ + b₂) ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCk : 0 ≤ C ^ k := pow_nonneg hC0 k
  have hW_bound : 4 * W * m₃ ≤ Z + 4 * B * Y := by
    have hsq : (4 * W * m₃) ^ 2 ≤ (Z + 4 * B * Y) ^ 2 := by
      have h1 : (4 * W * m₃) ^ 2 = 16 * W ^ 2 * m₃ ^ 2 := by ring
      have h2 : 16 * W ^ 2 * m₃ ^ 2 ≤ 16 * (Z * Y) * B := by
        have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
        have hZY : 0 ≤ Z * Y := mul_nonneg hZ hY
        nlinarith
      have h3 : 16 * (Z * Y) * B ≤ (Z + 4 * B * Y) ^ 2 := by
        nlinarith [sq_nonneg (Z - 4 * B * Y)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hZ7 : 7 * Z ≤ 2 * C ^ (k + 1) * a₂ * b₂ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have hXY : X * Y ≤ (C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2) :=
      mul_le_mul hX hYk hY (by positivity)
    calc (7 * Z) ^ 2 = 49 * Z ^ 2 := by ring
      _ ≤ 49 * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by
          gcongr; exact hCS1.trans hXY
      _ ≤ (4 * C) * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by
          gcongr; linarith
      _ = (2 * C ^ (k + 1) * a₂ * b₂) ^ 2 := by ring
  have hYm4 : Y * m₄ ≤ B * Y := by nlinarith
  have h5BY : 5 * B * Y ≤ C ^ (k + 1) * b₂ ^ 2 := by
    calc 5 * B * Y ≤ C * Y := mul_le_mul_of_nonneg_right hC5B hY
      _ ≤ C * (C ^ k * b₂ ^ 2) := mul_le_mul_of_nonneg_left hYk hC0
      _ = C ^ (k + 1) * b₂ ^ 2 := by ring
  calc X + 6 * Z + 4 * W * m₃ + Y * m₄
      ≤ X + 7 * Z + 5 * B * Y := by linarith
    _ ≤ C ^ (k + 1) * a₂ ^ 2 + 2 * C ^ (k + 1) * a₂ * b₂ + C ^ (k + 1) * b₂ ^ 2 := by linarith
    _ = C ^ (k + 1) * (a₂ + b₂) ^ 2 := by ring

private theorem integral_multilinearEval_pow_four_le_general_aux {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ}
    (hμ : ∀ i, HasFourthMomentBound B (μ i)) (T : Finset ι) :
    ∀ (k : ℕ) (c : Finset ι → ℝ), (∀ S, ¬ S ⊆ T → c S = 0) → (∀ S, k < #S → c S = 0) →
      ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤
        (max 13 (5 * B)) ^ k * (∫ z, multilinearEval c z ^ 2 ∂Measure.pi μ) ^ 2 := by
  classical
  set C := max 13 (5 * B)
  have hC13 : 13 ≤ C := le_max_left _ _
  have hC5B : 5 * B ≤ C := le_max_right _ _
  induction T using Finset.induction_on with
  | empty =>
    intro k c hc _
    simp only [multilinearEval_of_forall_nonempty fun S hS => hc S (by
      simpa [subset_empty, nonempty_iff_ne_empty] using hS), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have : (1 : ℝ) ≤ C ^ k := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (c ∅ ^ 2)]
  | insert a T ha ih =>
    intro k c hc hk
    have h4 (i : ι) : MemLp id 4 (μ i) := (hμ i).memLp_four
    have hint (c' : Finset ι → ℝ) {j : ℕ} (hj : j ≤ 4) :=
      integrable_multilinearEval_pow μ h4 c' hj
    set P := Measure.pi μ
    set E := multilinearEval (multilinearExpectCoeff c a)
    set D := multilinearEval (multilinearDerivCoeff c a)
    set m₃ := ∫ z, z ^ 3 ∂μ a
    set m₄ := ∫ z, z ^ 4 ∂μ a
    have hE4 : Integrable (fun v => E v ^ 4) P := hint _ le_rfl
    have hD4 : Integrable (fun v => D v ^ 4) P := hint _ le_rfl
    have hED : Integrable (fun v => E v ^ 2 * D v ^ 2) P := by
      refine ((hE4.add hD4).div_const 2).mono'
        ((((continuous_multilinearEval _).pow 2).mul
          ((continuous_multilinearEval _).pow 2)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
      nlinarith [sq_nonneg (E v ^ 2 - D v ^ 2)]
    have hED3 : Integrable (fun v => E v * D v ^ 3) P := by
      refine ((hED.add hD4).div_const 2).mono'
        (((continuous_multilinearEval _).mul
          ((continuous_multilinearEval _).pow 3)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      have hsq : |E v * D v ^ 3| = |E v * D v| * D v ^ 2 := by
        rw [abs_mul, abs_pow, abs_mul, show |D v| ^ 3 = |D v| * |D v| ^ 2 by ring, sq_abs]
        ring
      rw [hsq]
      nlinarith [sq_nonneg (|E v * D v| - D v ^ 2), sq_abs (E v * D v)]
    rw [← integral_integral_update μ (hint c (j := 4) le_rfl) a,
      ← integral_integral_update μ (hint c (j := 2) (by norm_num)) a]
    simp_rw [multilinearEval_update c a,
      integral_add_mul_pow_four_general (h4 a) (hμ a).integral_id (hμ a).integral_sq,
      integral_add_mul_sq ((h4 a).mono_exponent (by norm_num)) (hμ a).integral_id,
      (hμ a).integral_sq, mul_one]
    change ∫ v, E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2) + 4 * (E v * D v ^ 3) * m₃ + D v ^ 4 * m₄ ∂P ≤
      C ^ k * (∫ v, E v ^ 2 + D v ^ 2 ∂P) ^ 2
    rw [integral_add
        (f := fun v => E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2) + 4 * (E v * D v ^ 3) * m₃)
        (g := fun v => D v ^ 4 * m₄)
        ((hE4.add (hED.const_mul 6)).add ((hED3.const_mul 4).mul_const m₃))
        (hD4.mul_const m₄),
      integral_add (f := fun v => E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2))
        (g := fun v => 4 * (E v * D v ^ 3) * m₃)
        (hE4.add (hED.const_mul 6)) ((hED3.const_mul 4).mul_const m₃),
      integral_add (f := fun v => E v ^ 4) (g := fun v => 6 * (E v ^ 2 * D v ^ 2))
        hE4 (hED.const_mul 6),
      integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul,
      integral_add (f := fun v => E v ^ 2) (g := fun v => D v ^ 2)
        (hint _ (by norm_num)) (hint _ (by norm_num))]
    have hX := ih k _ (multilinearExpectCoeff_eq_zero_of_not_subset hc)
      (multilinearExpectCoeff_eq_zero_of_card_lt hk a)
    rcases k with _ | k
    · have hDz : D = 0 := funext fun v => by
        simp [D, multilinearDerivCoeff_eq_zero_of_degree_zero hk a]
      simpa [hDz] using hX
    · have hCS1 := sq_integral_mul_le (f := fun v => E v ^ 2) (g := fun v => D v ^ 2) (P := P)
        (by simpa only [← pow_mul] using hE4) (by simpa only [← pow_mul] using hD4) hED
      simp only [← pow_mul] at hCS1
      have hCS2 := sq_integral_mul_le (f := fun v => E v * D v) (g := fun v => D v ^ 2) (P := P)
        (hED.congr (ae_of_all _ fun v => by ring))
        (by simpa only [← pow_mul] using hD4)
        (hED3.congr (ae_of_all _ fun v => by ring))
      have hCS2' : (∫ v, E v * D v ^ 3 ∂P) ^ 2 ≤
          (∫ v, E v ^ 2 * D v ^ 2 ∂P) * (∫ v, D v ^ 4 ∂P) := by
        convert hCS2 using 2
        · congr 1 with v : 1; ring
        · congr 1 with v : 1; ring
        · congr 1 with v : 1; ring
      exact bonami_step_general (hμ a).one_le hC13 hC5B
        (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
        hX (ih k _ (multilinearDerivCoeff_eq_zero_of_not_subset hc)
          (multilinearDerivCoeff_eq_zero_of_card_lt hk a))
        hCS1 hCS2' (hμ a).sq_integral_pow_three_le (hμ a).integral_pow_four_le

/-- **Generalized Bonami Lemma without `E[z³] = 0`**: for independent standardized variables with
fourth moment bounded by `B ≥ 1` and any formal multilinear polynomial `F` of degree at most `k`,
`E[F⁴] ≤ (max 13 (5 * B)) ^ k * (∑ S, c S ^ 2) ^ 2`. -/
theorem integral_multilinearEval_pow_four_le_of_fourthMomentBound {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ}
    (hμ : ∀ i, HasFourthMomentBound B (μ i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) :
    ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤ (max 13 (5 * B)) ^ k * (∑ S, c S ^ 2) ^ 2 := by
  have h2 := integral_multilinearEval_sq μ (fun i => (hμ i).memLp_four)
    (fun i => (hμ i).integral_id) (fun i => (hμ i).integral_sq) c
  rw [← h2]
  exact integral_multilinearEval_pow_four_le_general_aux μ hμ univ k c
    (fun S hS => absurd (subset_univ S) hS) hc

/-! ### `C³` and Lipschitz Invariance Principles under `HasFourthMomentBound` -/

private theorem hasFourthMomentBound_piecewise {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {B : ℝ} {μ ν : ι → Measure ℝ} (hμ : ∀ i, HasFourthMomentBound B (μ i))
    (hν : ∀ i, HasFourthMomentBound B (ν i)) (i : ι) :
    HasFourthMomentBound B (s.piecewise ν μ i) := by
  by_cases h : i ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]; exact hν i
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]; exact hμ i

private theorem integral_abs_multilinearDerivCoeff_pow_three_le_general {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] {B : ℝ}
    (hP : ∀ i, HasFourthMomentBound B (P i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (t : ι) :
    ∫ z, |multilinearEval (multilinearDerivCoeff c t) z| ^ 3 ∂Measure.pi P ≤
      Real.sqrt (max 13 (5 * B)) ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
  set C₀ := max 13 (5 * B)
  have hC₀_ge : 1 ≤ C₀ := le_trans (by norm_num) (le_max_left 13 (5 * B))
  have hC₀_nonneg : 0 ≤ C₀ := by linarith
  set D := multilinearEval (multilinearDerivCoeff c t)
  set I := multilinearInfluence c t
  have hI0 : 0 ≤ I := multilinearInfluence_nonneg c t
  have hm4 (i : ι) := (hP i).memLp_four
  have h2 : ∫ z, D z ^ 2 ∂Measure.pi P = I := by
    rw [integral_multilinearEval_sq P hm4 (fun i => (hP i).integral_id)
      (fun i => (hP i).integral_sq), ← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq]
  have h4 : ∫ z, D z ^ 4 ∂Measure.pi P ≤ C₀ ^ k * I ^ 2 := by
    rcases k with _ | k
    · have hD0 := multilinearDerivCoeff_eq_zero_of_degree_zero hc t
      have hI : I = 0 := by
        rw [show I = multilinearInfluence c t from rfl,
          multilinearInfluence_eq_sum_multilinearDerivCoeff_sq, hD0]
        simp
      simp [D, hD0, hI]
    · have hstep := integral_multilinearEval_pow_four_le_of_fourthMomentBound P hP
        (multilinearDerivCoeff_eq_zero_of_card_lt hc t)
      rw [← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hC₀_ge (Nat.le_succ k)) (sq_nonneg _))
  have hD2 : Integrable (fun z => D z ^ 2) (Measure.pi P) :=
    integrable_multilinearEval_pow P hm4 _ (by norm_num)
  have hD4 : Integrable (fun z => D z ^ 4) (Measure.pi P) :=
    integrable_multilinearEval_pow P hm4 _ le_rfl
  have hD3 : Integrable (fun z => |D z| ^ 3) (Measure.pi P) :=
    integrable_abs_multilinearEval_pow P hm4 _ (by norm_num)
  have hCS := sq_integral_mul_le (P := Measure.pi P) (f := fun z => |D z|)
    (g := fun z => D z ^ 2) (by simpa using hD2) (by simpa only [← pow_mul] using hD4)
    (hD3.congr (ae_of_all _ fun z => by simp only; rw [← sq_abs (D z)]; ring))
  have h3 : ∫ z, |D z| * D z ^ 2 ∂Measure.pi P = ∫ z, |D z| ^ 3 ∂Measure.pi P := by
    congr 1 with z : 1; rw [← sq_abs (D z)]; ring
  simp only [sq_abs, ← pow_mul, Nat.reduceMul] at hCS
  rw [h3, h2] at hCS
  set M := ∫ z, |D z| ^ 3 ∂Measure.pi P
  have hM0 : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hR0 : 0 ≤ Real.sqrt C₀ ^ k * I ^ ((3 : ℝ) / 2) := by positivity
  have hR : (Real.sqrt C₀ ^ k * I ^ ((3 : ℝ) / 2)) ^ 2 = C₀ ^ k * I ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hC₀_nonneg,
      ← Real.rpow_mul_natCast hI0]
    norm_num
  refine (pow_le_pow_iff_left₀ hM0 hR0 two_ne_zero).1 ?_
  rw [hR]
  calc M ^ 2 ≤ I * ∫ z, D z ^ 4 ∂Measure.pi P := hCS
    _ ≤ I * (C₀ ^ k * I ^ 2) := mul_le_mul_of_nonneg_left h4 hI0
    _ = C₀ ^ k * I ^ 3 := by ring

/-- **`C³` Invariance Principle under `HasFourthMomentBound`**: comparing two independent
standardized ensembles with fourth moments bounded by `B ≥ 1` on a degree-`≤ k` multilinear
polynomial. -/
theorem abs_integral_comp_multilinearEval_sub_le_of_fourthMomentBound {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {B : ℝ} (hμ : ∀ i, HasFourthMomentBound B (μ i))
    (hν : ∀ i, HasFourthMomentBound B (ν i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ}
    (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      C * Real.sqrt B / 3 * Real.sqrt (max 13 (5 * B)) ^ k *
        ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
  have hint (s : Finset ι) :
      Integrable (fun z => ψ (multilinearEval c z)) (Measure.pi (s.piecewise ν μ)) := by
    have := isProbabilityMeasure_piecewise μ ν s
    exact integrable_comp_multilinearEval _
      (fun i => (hasFourthMomentBound_piecewise s hμ hν i).memLp_four) c (by norm_num) hψ hC
  rw [mul_sum]
  refine abs_integral_pi_sub_le_sum μ ν _ fun s t ht => ?_
  have := isProbabilityMeasure_piecewise μ ν s
  have hPm := hasFourthMomentBound_piecewise s hμ hν
  rw [integral_pi_piecewise_insert_sub μ ν ht hint]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set K := C * Real.sqrt B / 3
  have hK0 : 0 ≤ K := by positivity
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_abs_multilinearEval_pow _ (fun i => (hPm i).memLp_four) _ (j := 3)
      (by norm_num)).const_mul K)
    (ae_of_all _ fun v => by
      simp only [multilinearEval_update c t]
      exact (hμ t).abs_integral_sub_le_of_contDiff_three (hν t) hψ hC _ _))).trans ?_
  rw [integral_const_mul]
  have hD := integral_abs_multilinearDerivCoeff_pow_three_le_general _ hPm hc t
  calc K * ∫ z, |multilinearEval (multilinearDerivCoeff c t) z| ^ 3
        ∂Measure.pi (s.piecewise ν μ)
      ≤ K * (Real.sqrt (max 13 (5 * B)) ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hD hK0
    _ = C * Real.sqrt B / 3 * Real.sqrt (max 13 (5 * B)) ^ k *
        multilinearInfluence c t ^ ((3 : ℝ) / 2) := by ring

/-- Bound `∑ t, Inf_t[F] ^ (3 / 2) ≤ √τ * k * Var[F]` when `deg F ≤ k` and every `Inf_t[F] ≤ τ`. -/
theorem sum_multilinearInfluence_rpow_three_halves_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0) {τ : ℝ}
    (hτ : ∀ t, multilinearInfluence c t ≤ τ) :
    ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2) ≤
      Real.sqrt τ * k * ∑ S with S ≠ ∅, c S ^ 2 := by
  have hk : ∑ S, (#S : ℝ) * c S ^ 2 ≤ k * ∑ S with S ≠ ∅, c S ^ 2 := by
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun S _ => ?_
    split_ifs with hS
    · rcases le_or_gt #S k with h | h
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
      · rw [hc S h]; simp
    · rw [not_not.1 hS]; simp
  calc ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2)
      ≤ ∑ t, Real.sqrt τ * multilinearInfluence c t := by
        refine sum_le_sum fun t _ => ?_
        have hI0 := multilinearInfluence_nonneg c t
        have hsplit : multilinearInfluence c t ^ ((3 : ℝ) / 2) =
            Real.sqrt (multilinearInfluence c t) * multilinearInfluence c t := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hI0 (by norm_num)]
          norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hτ t)) hI0
    _ = Real.sqrt τ * ∑ S, (#S : ℝ) * c S ^ 2 := by
        rw [← mul_sum, sum_multilinearInfluence]
    _ ≤ Real.sqrt τ * (k * ∑ S with S ≠ ∅, c S ^ 2) :=
        mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg τ)
    _ = _ := by ring

/-- **Lipschitz Invariance Principle under `HasFourthMomentBound`**: for any `K`-Lipschitz test
function `ψ`, degree-`≤ k` multilinear polynomial `F` with `Var[F] ≤ 1` and max influence `≤ τ`,
`|E_μ[ψ(F)] - E_ν[ψ(F)]| ≤ 10 * K * (√B / 3 * (√(max 13 (5 * B))) ^ k * √τ * k) ^ (1 / 3)`. -/
theorem abs_integral_comp_multilinearEval_sub_le_of_lipschitzWith {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {B : ℝ} (hμ : ∀ i, HasFourthMomentBound B (μ i))
    (hν : ∀ i, HasFourthMomentBound B (ν i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1)
    {τ : ℝ} (hτ : ∀ t, multilinearInfluence c t ≤ τ)
    {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      10 * K * (Real.sqrt B / 3 * Real.sqrt (max 13 (5 * B)) ^ k * Real.sqrt τ * k) ^
        ((1 : ℝ) / 3) := by
  set E := Real.sqrt B / 3 * Real.sqrt (max 13 (5 * B)) ^ k * Real.sqrt τ * k
  have hE0 : 0 ≤ E := by positivity
  set t := E ^ ((1 : ℝ) / 3)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hE0 _
  have ht3 : t ^ 3 = E := by
    rw [show t ^ 3 = t ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hE0]
    norm_num
  have hmain := ProbabilityTheory.abs_integral_comp_sub_le_of_lipschitzWith
    (P := Measure.pi μ) (Q := Measure.pi ν) (X := multilinearEval c) (Y := multilinearEval c)
    (m := 3) (by norm_num) ht0 (fun g C hg hC => ?_) hψ
  · convert hmain using 1
    norm_num
  · refine ⟨integrable_comp_multilinearEval μ (fun i => (hμ i).memLp_four) c (by norm_num) hg hC,
      integrable_comp_multilinearEval ν (fun i => (hν i).memLp_four) c (by norm_num) hg hC, ?_⟩
    have hC3 := abs_integral_comp_multilinearEval_sub_le_of_fourthMomentBound μ ν hμ hν hc hg hC
    have hsum := sum_multilinearInfluence_rpow_three_halves_le hc hτ
    have hsum1 : ∑ s, multilinearInfluence c s ^ ((3 : ℝ) / 2) ≤ Real.sqrt τ * k := by
      have hmul := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ Real.sqrt τ * k)
      linarith
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    rw [ht3]
    calc |∫ z, g (multilinearEval c z) ∂Measure.pi μ -
          ∫ z, g (multilinearEval c z) ∂Measure.pi ν|
        ≤ C * Real.sqrt B / 3 * Real.sqrt (max 13 (5 * B)) ^ k *
            ∑ s, multilinearInfluence c s ^ ((3 : ℝ) / 2) := hC3
      _ ≤ C * Real.sqrt B / 3 * Real.sqrt (max 13 (5 * B)) ^ k * (Real.sqrt τ * k) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = C * E := by ring

end CslibFrontier.Multilinear
