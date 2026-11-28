module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercontractive Agreement Bounds over the Binary Symmetric Channel

Bridges the binary symmetric channel PMF (`Cslib.BitString.bsc`) with the Boolean noise operator
`T_ρ` (`Cslib.BitString.noiseOp`), and proves a hypercontractive upper bound on the agreement
probability of two randomized functions evaluated on `ρ`-correlated bitstrings.

## Main definitions

- `CslibFrontier.Foundations.BooleanAnalysis.bscChannel`:
  binary symmetric channel with correlation parameter `ρ ∈ [-1, 1]` (bit-flip rate `(1 - ρ)/2`).
- `CslibFrontier.Foundations.BooleanAnalysis.uniformMatchProb`:
  collision probability `Pr_{x}[f(x) = g(x*)]` for randomized functions `f, g : {0,1}^n → PMF Y`.
- `CslibFrontier.Foundations.BooleanAnalysis.correlatedMatchProb`:
  correlated collision probability `Pr_{x, x̃ ~ N_ρ(x)}[f(x̃) = g(x)]`.

## Main results

- `CslibFrontier.Foundations.BooleanAnalysis.bscChannel_expect_eq_noiseOp`:
  expectation under `bscChannel ρ` equals `noiseOp ρ`.
- `CslibFrontier.Foundations.BooleanAnalysis.uniform_bind_bscChannel`:
  the uniform distribution on `{0,1}^n` is stationary for `bscChannel ρ`.
- `CslibFrontier.Foundations.BooleanAnalysis.correlatedMatchProb_le_of_uniformMatchProb_le`:
  if `uniformMatchProb f g x* ≤ α` for all `x*` (`α > 0`, `ρ ∈ [0, 1]`), then
  `correlatedMatchProb ρ f g ≤ α ^ ((1 / 2) * ((1 - ρ^2) / (1 + ρ^2)))`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal unitInterval

/-- The binary symmetric channel `N_ρ` on `BitString n`: flips each bit independently with
probability `(1 - ρ) / 2`, backed by `Cslib.BitString.bsc`. -/
@[expose] noncomputable def bscChannel {n : ℕ} (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : BitString n) : PMF (BitString n) :=
  Cslib.BitString.bsc ⟨(1 - ρ) / 2, by linarith, by linarith⟩ x

/-- Expectation of a real function under the binary symmetric channel `N_ρ(x)` equals the
Boolean noise operator `T_ρ f x`. -/
theorem bscChannel_expect_eq_noiseOp {n : ℕ} (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : BitString n → ℝ) (x : BitString n) :
    ∑ y, (bscChannel ρ hρ0 hρ1 x y).toReal * f y = noiseOp ρ f x := by
  let p : I := ⟨(1 - ρ) / 2, by linarith, by linarith⟩
  change ∑ y, (Cslib.BitString.bsc p x y).toReal * f y = _
  rw [bsc_eq_map, sum_map_mul, noiseOp, bernoulliAverage]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [bscNoise_apply_toReal]

/-- Applying the binary symmetric channel `N_ρ` to a uniform string preserves uniformity. -/
theorem uniform_bind_bscChannel {n : ℕ} (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (PMF.uniformOfFintype (BitString n)).bind (bscChannel ρ hρ0 hρ1) =
      PMF.uniformOfFintype (BitString n) := by
  let p : I := ⟨(1 - ρ) / 2, by linarith, by linarith⟩
  have h1 : bscChannel ρ hρ0 hρ1 = fun x : BitString n => (bscNoise p).map (x + ·) :=
    funext fun x => bsc_eq_map p x
  rw [h1]
  ext y
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have hinner (e : BitString n) :
      ∑' x : BitString n,
        (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ * (if y = x + e then bscNoise p e else 0) =
      (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ * bscNoise p e := by
    rw [tsum_eq_single (y + e)]
    · have hye : y = y + e + e := by
        funext i
        change y i = xor (xor (y i) (e i)) (e i)
        cases y i <;> cases e i <;> rfl
      simp [← hye]
    · intro x hx
      have hne : y ≠ x + e := by
        intro h
        apply hx
        funext i
        have hi := congrFun h i
        change y i = xor (x i) (e i) at hi
        change x i = xor (y i) (e i)
        rw [hi]
        cases x i <;> cases e i <;> rfl
      simp [hne]
  calc _
      = ∑' b : BitString n, (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ * bscNoise p b :=
        tsum_congr fun b => by convert hinner b
    _ = (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ * ∑' b : BitString n, bscNoise p b :=
        ENNReal.tsum_mul_left
    _ = (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, mul_one]

/-- Probability that `f(x) = g(x*)` when `x` is uniform in `{0,1}^n` and `f, g` are randomized
functions with independent internal randomness. -/
@[expose] noncomputable def uniformMatchProb {n : ℕ} {Y : Type*} [DecidableEq Y]
    (f g : BitString n → PMF Y) (xStar : BitString n) : ℝ :=
  (((PMF.uniformOfFintype (BitString n)).bind fun x =>
    (f x).bind fun yf =>
    (g xStar).map fun yg => decide (yf = yg)) true).toReal

/-- Probability that `f(x̃) = g(x)` when `x` is uniform in `{0,1}^n` and `x̃ ~ N_ρ(x)`. -/
@[expose] noncomputable def correlatedMatchProb {n : ℕ} {Y : Type*} [DecidableEq Y]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f g : BitString n → PMF Y) : ℝ :=
  (((PMF.uniformOfFintype (BitString n)).bind fun x =>
    (bscChannel ρ hρ0 hρ1 x).bind fun xtilde =>
    (f xtilde).bind fun yf =>
    (g x).map fun yg => decide (yf = yg)) true).toReal

/-- Helper: probability that two independent samples `μ, ν : PMF Y` collide equals
`∑' y, (μ y).toReal * (ν y).toReal`. -/
private theorem pmf_eq_prob_toReal {Y : Type*} [DecidableEq Y] (μ ν : PMF Y) :
    ((μ.bind fun yf => ν.map fun yg => decide (yf = yg)) true).toReal =
      ∑' y, (μ y).toReal * (ν y).toReal := by
  have h1 : (μ.bind fun yf => ν.map fun yg => decide (yf = yg)) true =
      ∑' y, μ y * ν y := by
    rw [PMF.bind_apply]
    refine tsum_congr fun yf => ?_
    rw [PMF.map_apply, tsum_eq_single yf]
    · simp
    · intro yg hyg
      simp [Ne.symm hyg]
  rw [h1]
  have hsum : Summable fun y => (μ y).toReal * (ν y).toReal := by
    refine Summable.of_nonneg_of_le (fun y => by positivity)
      (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one ν y))
      (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top))
  have hne : (∑' y, μ y * ν y) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc ∑' y, μ y * ν y ≤ ∑' y, μ y * 1 :=
          tsum_le_tsum fun y => mul_le_mul_right (ν.coe_le_one y) _
      _ = 1 := by simp [μ.tsum_coe]
  rw [ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top (μ.apply_ne_top y) (ν.apply_ne_top y))]
  exact tsum_congr fun y => ENNReal.toReal_mul

/-- Helper: `∑' y, (μ y).toReal = 1` for any `PMF Y`. -/
private theorem tsum_pmf_toReal {Y : Type*} (μ : PMF Y) :
    ∑' y, (μ y).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun y => μ.apply_ne_top y), μ.tsum_coe, ENNReal.toReal_one]

/-- Helper: `Summable fun y => (μ y).toReal` for any `PMF Y`. -/
private theorem summable_pmf_toReal {Y : Type*} (μ : PMF Y) :
    Summable fun y => (μ y).toReal :=
  ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)

/-- Express `uniformMatchProb` as `∑' y, (𝔼 x, (f x y).toReal) * (g x* y).toReal`. -/
private theorem uniformMatchProb_eq_tsum {n : ℕ} {Y : Type*} [DecidableEq Y]
    (f g : BitString n → PMF Y) (xStar : BitString n) :
    uniformMatchProb f g xStar =
      ∑' y, (𝔼 x : BitString n, (f x y).toReal) * (g xStar y).toReal := by
  have hbind : uniformMatchProb f g xStar =
      𝔼 x : BitString n, ∑' y, (f x y).toReal * (g xStar y).toReal := by
    rw [uniformMatchProb, toReal_uniformOfFintype_bind_apply]
    refine Finset.expect_congr rfl fun x _ => pmf_eq_prob_toReal (f x) (g xStar)
  rw [hbind, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  have hsumm (x : BitString n) : Summable fun y => (f x y).toReal * (g xStar y).toReal :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one _ y))
      (summable_pmf_toReal (f x))
  have hdiv (x : BitString n) :
      (∑' y, (f x y).toReal * (g xStar y).toReal) / (Fintype.card (BitString n) : ℝ) =
        ∑' y, (f x y).toReal * (g xStar y).toReal / (Fintype.card (BitString n) : ℝ) := by
    rw [tsum_div_const]
  simp_rw [hdiv]
  rw [← Summable.tsum_finsetSum (fun x _ => (hsumm x).div_const _)]
  refine tsum_congr fun y => ?_
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Express `correlatedMatchProb` as `∑' y, 𝔼 x, q_y(x) * T_ρ p_y(x)`. -/
private theorem correlatedMatchProb_eq_tsum {n : ℕ} {Y : Type*} [DecidableEq Y]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f g : BitString n → PMF Y) :
    correlatedMatchProb ρ hρ0 hρ1 f g =
      ∑' y, 𝔼 x : BitString n,
        (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x := by
  have hstep1 : correlatedMatchProb ρ hρ0 hρ1 f g =
      𝔼 x : BitString n,
        ∑ xtilde : BitString n, (bscChannel ρ hρ0 hρ1 x xtilde).toReal *
          ∑' y, (f xtilde y).toReal * (g x y).toReal := by
    rw [correlatedMatchProb, toReal_uniformOfFintype_bind_apply]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [bind_apply_toReal]
    refine Finset.sum_congr rfl fun xtilde _ => ?_
    rw [pmf_eq_prob_toReal]
  have hsumm (x xtilde : BitString n) :
      Summable fun y =>
        (bscChannel ρ hρ0 hρ1 x xtilde).toReal * ((f xtilde y).toReal * (g x y).toReal) :=
    (Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one _ y))
      (summable_pmf_toReal (f xtilde))).mul_left _
  have hinner (x : BitString n) :
      ∑ xtilde : BitString n, (bscChannel ρ hρ0 hρ1 x xtilde).toReal *
          ∑' y, (f xtilde y).toReal * (g x y).toReal =
        ∑' y, (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun xtilde _ => hsumm x xtilde)]
    refine tsum_congr fun y => ?_
    rw [← bscChannel_expect_eq_noiseOp ρ hρ0 hρ1 (fun z => (f z y).toReal) x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xtilde _ => by ring
  rw [hstep1]
  simp_rw [hinner]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  have hsumm_x (x : BitString n) :
      Summable fun y => (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x := by
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg
      (noiseOp_nonneg hρ0 hρ1 (fun _ => ENNReal.toReal_nonneg) x)) (fun y => ?_)
      (summable_pmf_toReal (g x))
    have hle1 : noiseOp ρ (fun z => (f z y).toReal) x ≤ 1 := by
      rw [← bscChannel_expect_eq_noiseOp ρ hρ0 hρ1]
      exact sum_mul_le _ _ 1 fun z => toReal_apply_le_one (f z) y
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
  have hdiv (x : BitString n) :
      (∑' y, (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x) /
          (Fintype.card (BitString n) : ℝ) =
        ∑' y, (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x /
          (Fintype.card (BitString n) : ℝ) := by
    rw [tsum_div_const]
  simp_rw [hdiv]
  rw [← Summable.tsum_finsetSum (fun x _ => (hsumm_x x).div_const _)]
  refine tsum_congr fun y => ?_
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]

/-- Hypercontractive correlated agreement bound: for `α > 0`, `ρ ∈ [0, 1]`, and arbitrary
randomized functions `f, g : {0,1}^n → PMF Y` such that `uniformMatchProb f g x* ≤ α` for all
`x* ∈ {0,1}^n`, the correlated agreement probability under the binary symmetric channel `N_ρ`
satisfies `correlatedMatchProb ρ f g ≤ α ^ ((1 / 2) * ((1 - ρ^2) / (1 + ρ^2)))`. -/
theorem correlatedMatchProb_le_of_uniformMatchProb_le {n : ℕ} {Y : Type*} [DecidableEq Y]
    {α ρ : ℝ} (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f g : BitString n → PMF Y)
    (hfg : ∀ xStar : BitString n, uniformMatchProb f g xStar ≤ α) :
    correlatedMatchProb ρ (by linarith) hρ1 f g ≤
      α ^ ((1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))) := by
  have hρ_ge : -1 ≤ ρ := by linarith
  rcases hρ1.eq_or_lt with rfl | hρ_lt
  · simp only [one_pow, sub_self, zero_div, mul_zero, Real.rpow_zero]
    exact toReal_apply_le_one _ true
  let P : Y → ℝ := fun y => 𝔼 x : BitString n, (f x y).toReal
  let Q : Y → ℝ := fun y => 𝔼 x : BitString n, (g x y).toReal
  have hP_nonneg (y : Y) : 0 ≤ P y :=
    Finset.expect_nonneg fun x _ => ENNReal.toReal_nonneg
  have hQ_nonneg (y : Y) : 0 ≤ Q y :=
    Finset.expect_nonneg fun x _ => ENNReal.toReal_nonneg
  have hP_summ : Summable P := by
    have h := summable_sum (s := (Finset.univ : Finset (BitString n)))
      (f := fun x y => (f x y).toReal / (Fintype.card (BitString n) : ℝ))
      (fun x _ => (summable_pmf_toReal (f x)).div_const _)
    exact h.congr fun y => by simp [P, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  have hQ_summ : Summable Q := by
    have h := summable_sum (s := (Finset.univ : Finset (BitString n)))
      (f := fun x y => (g x y).toReal / (Fintype.card (BitString n) : ℝ))
      (fun x _ => (summable_pmf_toReal (g x)).div_const _)
    exact h.congr fun y => by simp [Q, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  have hP_sum : ∑' y, P y = 1 := by
    have h1 : ∀ y, P y = ∑ x : BitString n, (f x y).toReal / (Fintype.card (BitString n) : ℝ) :=
      fun y => by simp [P, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    simp_rw [h1]
    rw [Summable.tsum_finsetSum (fun x _ => (summable_pmf_toReal (f x)).div_const _)]
    simp_rw [tsum_div_const, tsum_pmf_toReal]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hQ_sum : ∑' y, Q y = 1 := by
    have h1 : ∀ y, Q y = ∑ x : BitString n, (g x y).toReal / (Fintype.card (BitString n) : ℝ) :=
      fun y => by simp [Q, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    simp_rw [h1]
    rw [Summable.tsum_finsetSum (fun x _ => (summable_pmf_toReal (g x)).div_const _)]
    simp_rw [tsum_div_const, tsum_pmf_toReal]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hQP_summ : Summable fun y => Q y * P y :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hQ_nonneg y) (hP_nonneg y))
      (fun y => mul_le_of_le_one_right (hQ_nonneg y)
        (Finset.expect_le Finset.univ_nonempty fun x _ => toReal_apply_le_one (f x) y))
      hQ_summ
  have hQP_sum : ∑' y, Q y * P y ≤ α := by
    have havg : ∑' y, Q y * P y = 𝔼 xStar : BitString n, uniformMatchProb f g xStar := by
      simp_rw [uniformMatchProb_eq_tsum]
      have h1 : ∀ y, Q y * P y =
          ∑ xStar : BitString n,
            (P y * (g xStar y).toReal) / (Fintype.card (BitString n) : ℝ) := fun y => by
        rw [show Q y = (∑ xStar : BitString n, (g xStar y).toReal) /
          (Fintype.card (BitString n) : ℝ) from Fintype.expect_eq_sum_div_card _,
          div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun xStar _ => by ring
      simp_rw [h1]
      have hs (xStar : BitString n) :
          Summable fun y => P y * (g xStar y).toReal / (Fintype.card (BitString n) : ℝ) :=
        (Summable.of_nonneg_of_le (fun y => mul_nonneg (hP_nonneg y) ENNReal.toReal_nonneg)
          (fun y => mul_le_of_le_one_right (hP_nonneg y) (toReal_apply_le_one _ y))
          hP_summ).div_const _
      rw [Summable.tsum_finsetSum (fun xStar _ => hs xStar), Fintype.expect_eq_sum_div_card,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun xStar _ => by rw [tsum_div_const]
    rw [havg]
    exact Finset.expect_le Finset.univ_nonempty fun xStar _ => hfg xStar
  have h1ρ : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have hterm (y : Y) :
      𝔼 x : BitString n, (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x ≤
        Q y ^ (1 / 2 : ℝ) * P y ^ (1 / (1 + ρ ^ 2)) := by
    have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ
      (fun x => (g x y).toReal) (fun x => noiseOp ρ (fun z => (f z y).toReal) x)
    have hq_le : Real.sqrt (𝔼 x : BitString n, (g x y).toReal ^ 2) ≤ Q y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_sqrt (Finset.expect_le_expect fun x _ => ?_)
      have h0 : 0 ≤ (g x y).toReal := ENNReal.toReal_nonneg
      have h1 : (g x y).toReal ≤ 1 := toReal_apply_le_one (g x) y
      nlinarith
    have hp1 : 1 ≤ 1 + ρ ^ 2 := by nlinarith
    have hp2 : 1 + ρ ^ 2 ≤ 2 := by nlinarith
    have hρ' : ρ ≤ Real.sqrt ((1 + ρ ^ 2) - 1) := by
      rw [add_sub_cancel_left, Real.sqrt_sq hρ0]
    have hhc := lpNorm_two_noiseOp_le hp1 hp2 hρ0 hρ' (fun z => (f z y).toReal)
    rw [lpNorm_two] at hhc
    have hp_le : Cslib.lpNorm (1 + ρ ^ 2) (fun z => (f z y).toReal) ≤ P y ^ (1 / (1 + ρ ^ 2)) := by
      rw [lpNorm_of_nonneg _ (fun _ => ENNReal.toReal_nonneg), one_div]
      refine Real.rpow_le_rpow (Finset.expect_nonneg fun z _ => Real.rpow_nonneg
        ENNReal.toReal_nonneg _) (Finset.expect_le_expect fun z _ => ?_) (inv_nonneg.mpr h1ρ.le)
      have h0 : 0 ≤ (f z y).toReal := ENNReal.toReal_nonneg
      have h1 : (f z y).toReal ≤ 1 := toReal_apply_le_one (f z) y
      have hge1 : (1 : ℝ) ≤ 1 + ρ ^ 2 := by nlinarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' h0 h1 zero_le_one hge1
    exact hcs.trans (mul_le_mul hq_le (hhc.trans hp_le) (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (hQ_nonneg y) _))
  set a : ℝ := (1 / 2 : ℝ) * ((1 - ρ ^ 2) / (1 + ρ ^ 2))
  set b : ℝ := ρ ^ 2 / (1 + ρ ^ 2)
  set c : ℝ := 1 / 2
  have ha_pos : 0 < a := by
    have : 0 < 1 - ρ ^ 2 := by nlinarith
    positivity
  have hb_nonneg : 0 ≤ b := by positivity
  have hc_nonneg : 0 ≤ c := by positivity
  have habc : a + b + c = 1 := by
    simp only [a, b, c]
    field_simp
    ring
  have hab : a + b = 1 / 2 := by
    simp only [a, b]
    field_simp
    ring
  have hac : a + c = 1 / (1 + ρ ^ 2) := by
    simp only [a, c]
    field_simp
    ring
  have hpointwise (y : Y) :
      Q y ^ (1 / 2 : ℝ) * P y ^ (1 / (1 + ρ ^ 2)) ≤
        α ^ a * (a * (Q y * P y / α) + b * Q y + c * P y) := by
    have hfactor : Q y ^ (1 / 2 : ℝ) * P y ^ (1 / (1 + ρ ^ 2)) =
        α ^ a * ((Q y * P y / α) ^ a * Q y ^ b * P y ^ c) := by
      have hdiv : (Q y * P y / α) ^ a = Q y ^ a * P y ^ a / α ^ a := by
        rw [Real.div_rpow (mul_nonneg (hQ_nonneg y) (hP_nonneg y)) hα.le,
          Real.mul_rpow (hQ_nonneg y) (hP_nonneg y)]
      have hα_ne : α ^ a ≠ 0 := (Real.rpow_pos_of_pos hα a).ne'
      rw [hdiv]
      calc Q y ^ (1 / 2 : ℝ) * P y ^ (1 / (1 + ρ ^ 2))
          = Q y ^ (a + b) * P y ^ (a + c) := by rw [hab, hac]
        _ = (Q y ^ a * Q y ^ b) * (P y ^ a * P y ^ c) := by
            rw [Real.rpow_add' (hQ_nonneg y) (by linarith),
              Real.rpow_add' (hP_nonneg y) (by positivity)]
        _ = α ^ a * (Q y ^ a * P y ^ a / α ^ a * Q y ^ b * P y ^ c) := by
            field_simp [hα_ne]
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα.le a)
    exact Real.geom_mean_le_arith_mean3_weighted ha_pos.le hb_nonneg hc_nonneg
      (div_nonneg (mul_nonneg (hQ_nonneg y) (hP_nonneg y)) hα.le)
      (hQ_nonneg y) (hP_nonneg y) habc
  have hrhs_summ : Summable fun y =>
      α ^ a * (a * (Q y * P y / α) + b * Q y + c * P y) :=
    (((hQP_summ.div_const α).mul_left a).add (hQ_summ.mul_left b) |>.add
      (hP_summ.mul_left c)).mul_left (α ^ a)
  have hlhs_summ : Summable fun y =>
      𝔼 x : BitString n, (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x :=
    Summable.of_nonneg_of_le
      (fun y => Finset.expect_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
        (noiseOp_nonneg hρ_ge hρ1 (fun _ => ENNReal.toReal_nonneg) x))
      (fun y => (hterm y).trans (hpointwise y))
      hrhs_summ
  rw [correlatedMatchProb_eq_tsum]
  calc ∑' y, 𝔼 x : BitString n, (g x y).toReal * noiseOp ρ (fun z => (f z y).toReal) x
      ≤ ∑' y, α ^ a * (a * (Q y * P y / α) + b * Q y + c * P y) :=
        hlhs_summ.tsum_le_tsum (fun y => (hterm y).trans (hpointwise y)) hrhs_summ
    _ = α ^ a * (a * ((∑' y, Q y * P y) / α) + b * (∑' y, Q y) + c * (∑' y, P y)) := by
        rw [tsum_mul_left,
          Summable.tsum_add (((hQP_summ.div_const α).mul_left a).add (hQ_summ.mul_left b))
            (hP_summ.mul_left c),
          Summable.tsum_add ((hQP_summ.div_const α).mul_left a) (hQ_summ.mul_left b),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_div_const]
    _ ≤ α ^ a * (a * (α / α) + b * 1 + c * 1) := by
        rw [hQ_sum, hP_sum]
        gcongr
    _ = α ^ a := by
        rw [div_self hα.ne', mul_one, mul_one, mul_one, habc, mul_one]

end CslibFrontier.Foundations.BooleanAnalysis
