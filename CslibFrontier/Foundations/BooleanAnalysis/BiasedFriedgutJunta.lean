module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Function.DependsOn

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# p-Biased Fourier Analysis, Hypercontractivity, and Friedgut's Junta Theorem

Self-contained development of `p`-biased Fourier analysis on the Boolean cube, hypercontractivity,
and Friedgut's junta theorem for `p`-biased Boolean functions under standard Lean axioms, built on
`CslibFrontier.Foundations.BooleanAnalysis.{Bernoulli, MargulisRusso}`:

1. `p`-biased orthonormal characters `biasedChi p S` and Fourier coefficients `biasedFourierCoeff`,
   with orthonormality, Fourier inversion, and Parseval's identity.
2. `p`-biased noise operator `biasedNoiseOp p ρ` with spectral action `ρ ^ #S` and self-adjointness.
3. Algebraic two-point `(2, 4)` hypercontractivity at `ρ_p = (p (1 - p)) ^ (1/4) / 3`, tensorized
   via Euclidean `L₂` Minkowski inequality on `f ^ 2`, and dualized via `(4, 4/3)` Hölder to
   `‖T_{ρ_p} f‖₂ ≤ ‖f‖_{4/3}`.
4. `p`-biased influence `biasedInfluence` and average sensitivity `biasedAvgSens`, spectral
   derivative identity, hypercontractive KKL-style tail bound, and the `p`-biased Friedgut junta
   theorem (`biasedFriedgut_junta`).
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Real
open Cslib.BitString
open scoped BigOperators

section BiasedFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-bit `p`-biased orthonormal character `φ_p(b)`: `√((1 - p) / p)` for `true` and
`-√(p / (1 - p))` for `false`. -/
noncomputable def biasedBitChar (p : ℝ) (b : Bool) : ℝ :=
  if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

/-- The `p`-biased orthonormal Fourier character `φ_S(x) = ∏ i ∈ S, φ_p(x i)`. -/
noncomputable def biasedChi (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedBitChar p (x i)

/-- The `p`-biased Fourier coefficient `f̂^{(p)}(S) = 𝔼_p[f · φ_S]`. -/
noncomputable def biasedFourierCoeff (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  bernoulliAverage p fun x => f x * biasedChi p S x

/-- The `p`-biased influence of coordinate `i` on a Boolean function `f : (ι → Bool) → Bool`
`Pr_{x ~ μ_p}[f(x^{i ↦ true}) ≠ f(x^{i ↦ false})]`. -/
@[expose] noncomputable def biasedInfluence (p : ℝ) (i : ι) (f : (ι → Bool) → Bool) : ℝ :=
  bernoulliAverage p fun x =>
    if f (Function.update x i true) ≠ f (Function.update x i false) then 1 else 0

/-- The `p`-biased average sensitivity `as_p(f) = ∑ i, Infl_i^{(p)}(f)`. -/
@[expose] noncomputable def biasedAvgSens (p : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  ∑ i : ι, biasedInfluence p i f

/-- The `p`-biased measure of a Boolean function `f : (ι → Bool) → Bool`: `Pr_{x ~ μ_p}[f x]`. -/
@[expose] noncomputable def biasedMeasure (p : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  bernoulliAverage p fun x => bitVal ℝ (f x)

/-- The Margulis–Russo formula directly via
`Cslib.BitString.hasDerivAt_bernoulliAverage_bitVal_of_monotone`: for monotone `f`, the derivative
of `q ↦ biasedMeasure q f` at `p` equals `biasedAvgSens p f`. -/
theorem hasDerivAt_biasedMeasure_of_monotone {f : (ι → Bool) → Bool} (hf : Monotone f) (p : ℝ) :
    HasDerivAt (fun q => biasedMeasure q f) (biasedAvgSens p f) p :=
  hasDerivAt_bernoulliAverage_bitVal_of_monotone hf p

/-- Helper: single-bit `p`-biased mean of `φ_p` is `0`. -/
private theorem biasedBitChar_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBitChar p false + p * biasedBitChar p true = 0 := by
  have h1p : 0 < 1 - p := by linarith
  simp only [biasedBitChar, Bool.false_eq_true, ite_false, ite_true]
  rw [Real.sqrt_div hp0.le, Real.sqrt_div h1p.le]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hsq1p : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1p.le
  field_simp [hsp, hs1p]
  nlinarith [hsqp, hsq1p]

/-- Helper: single-bit `p`-biased second moment of `φ_p` is `1`. -/
private theorem biasedBitChar_sq_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBitChar p false ^ 2 + p * biasedBitChar p true ^ 2 = 1 := by
  have h1p : 0 < 1 - p := by linarith
  simp only [biasedBitChar, Bool.false_eq_true, ite_false, ite_true, neg_sq]
  rw [Real.sq_sqrt (div_nonneg hp0.le h1p.le), Real.sq_sqrt (div_nonneg h1p.le hp0.le)]
  field_simp [hp0.ne', h1p.ne']
  ring

/-- Helper: single-bit `p`-biased third moment of `φ_p` is `(1 - 2 p) / √(p (1 - p))`. -/
private theorem biasedBitChar_cube_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBitChar p false ^ 3 + p * biasedBitChar p true ^ 3 =
      (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  simp only [biasedBitChar, Bool.false_eq_true, ite_false, ite_true]
  have hc1 : (-Real.sqrt (p / (1 - p))) ^ 3 = -(p / (1 - p)) * Real.sqrt (p / (1 - p)) := by
    have hsq : Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p)) = p / (1 - p) :=
      Real.mul_self_sqrt (div_nonneg hp0.le h1p.le)
    calc (-Real.sqrt (p / (1 - p))) ^ 3
        = -(Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p))) * Real.sqrt (p / (1 - p)) := by ring
      _ = -(p / (1 - p)) * Real.sqrt (p / (1 - p)) := by rw [hsq]
  have hc2 : Real.sqrt ((1 - p) / p) ^ 3 = ((1 - p) / p) * Real.sqrt ((1 - p) / p) := by
    have hsq : Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p) = (1 - p) / p :=
      Real.mul_self_sqrt (div_nonneg h1p.le hp0.le)
    calc Real.sqrt ((1 - p) / p) ^ 3
        = (Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p)) * Real.sqrt ((1 - p) / p) := by ring
      _ = ((1 - p) / p) * Real.sqrt ((1 - p) / p) := by rw [hsq]
  rw [hc1, hc2, Real.sqrt_div hp0.le, Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hsq1p : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1p.le
  field_simp [hp0.ne', h1p.ne', hsp, hs1p]
  nlinarith [hsqp, hsq1p]

/-- Helper: single-bit `p`-biased fourth moment of `φ_p` is `1 / (p (1 - p)) - 3`. -/
private theorem biasedBitChar_pow_four_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedBitChar p false ^ 4 + p * biasedBitChar p true ^ 4 =
      1 / (p * (1 - p)) - 3 := by
  have h1p : 0 < 1 - p := by linarith
  simp only [biasedBitChar, Bool.false_eq_true, ite_false, ite_true]
  have h41 : (-Real.sqrt (p / (1 - p))) ^ 4 = (p / (1 - p)) ^ 2 := by
    have : (-Real.sqrt (p / (1 - p))) ^ 4 = (Real.sqrt (p / (1 - p)) ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt (div_nonneg hp0.le h1p.le)]
  have h42 : Real.sqrt ((1 - p) / p) ^ 4 = ((1 - p) / p) ^ 2 := by
    have : Real.sqrt ((1 - p) / p) ^ 4 = (Real.sqrt ((1 - p) / p) ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt (div_nonneg h1p.le hp0.le)]
  rw [h41, h42]
  field_simp [hp0.ne', h1p.ne']
  ring

/-- Orthonormality of the `p`-biased Fourier characters:
`𝔼_p[φ_S · φ_T] = 1` if `S = T` and `0` otherwise. -/
theorem bernoulliAverage_biasedChi_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    bernoulliAverage p (fun x => biasedChi p S x * biasedChi p T x) =
      if S = T then 1 else 0 := by
  have hprod : ∀ x : ι → Bool,
      biasedChi p S x * biasedChi p T x =
        ∏ i : ι, (if i ∈ S then biasedBitChar p (x i) else 1) *
          (if i ∈ T then biasedBitChar p (x i) else 1) := by
    intro x
    simp only [biasedChi, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  rw [bernoulliAverage_prod (g := fun i b =>
    (if i ∈ S then biasedBitChar p b else 1) * (if i ∈ T then biasedBitChar p b else 1))]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, ← sq]
      exact biasedBitChar_sq_mean hp0 hp1
    · simp [hi]
  · rw [ite_eq_right hST]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext fun i => ⟨(h i).1, fun hT => by_contra fun hS => (h i).2 hS hT⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩
    · simp only [hS, hT, ite_true, ite_false, mul_one]
      exact biasedBitChar_mean hp0 hp1
    · simp only [hS, hT, ite_true, ite_false, one_mul]
      exact biasedBitChar_mean hp0 hp1

/-- **Fourier expansion** in the `p`-biased basis: `f x = ∑ S, f̂^{(p)}(S) · φ_S(x)`. -/
theorem biasedFourier_expansion {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S x := by
  -- Use finite-dimensional orthonormal basis: the span of `biasedChi p S` has full dimension
  -- `2 ^ |ι|`, or prove directly via the point-mass kernel `∑ S, φ_S(x) φ_S(y) = 1_{x=y} / μ_p(x)`.
  have hker : ∀ y : ι → Bool,
      ∑ S : Finset ι, biasedChi p S y * biasedChi p S x =
        if y = x then (bernoulliWeight p x)⁻¹ else 0 := by
    intro y
    have hfactor :
        ∑ S : Finset ι, biasedChi p S y * biasedChi p S x =
          ∏ i : ι, (1 + biasedBitChar p (y i) * biasedBitChar p (x i)) := by
      have hcomm : ∏ i : ι, (1 + biasedBitChar p (y i) * biasedBitChar p (x i)) =
          ∏ i : ι, (biasedBitChar p (y i) * biasedBitChar p (x i) + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [biasedChi, Finset.prod_mul_distrib]
    rw [hfactor]
    have h1p : 0 < 1 - p := by linarith
    have hbit : ∀ b₁ b₂ : Bool,
        1 + biasedBitChar p b₁ * biasedBitChar p b₂ =
          if b₁ = b₂ then (if b₂ then p else 1 - p)⁻¹ else 0 := by
      intro b₁ b₂
      cases b₁ <;> cases b₂ <;> simp only [biasedBitChar, Bool.false_eq_true, ite_true, ite_false,
        neg_mul, mul_neg, neg_neg, reduceCtorEq]
      · rw [Real.mul_self_sqrt (div_nonneg hp0.le h1p.le)]
        field_simp [h1p.ne']; ring
      · rw [← Real.sqrt_mul (div_nonneg hp0.le h1p.le)]
        have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp0.ne', h1p.ne']
        rw [this, Real.sqrt_one, add_neg_cancel]
      · rw [← Real.sqrt_mul (div_nonneg h1p.le hp0.le)]
        have : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp [hp0.ne', h1p.ne']
        rw [this, Real.sqrt_one, add_neg_cancel]
      · rw [Real.mul_self_sqrt (div_nonneg h1p.le hp0.le)]
        field_simp [hp0.ne']; ring
    simp_rw [hbit]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, bernoulliWeight, Finset.prod_inv_distrib]
    · rw [ite_eq_right hyx]
      have hex : ∃ i, y i ≠ x i := by
        by_contra h; push Not at h; exact hyx (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  simp only [biasedFourierCoeff, bernoulliAverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsimp :
      ∑ y : ι → Bool, ∑ S : Finset ι,
        bernoulliWeight p y * (f y * biasedChi p S y) * biasedChi p S x =
      ∑ y : ι → Bool, bernoulliWeight p y * f y *
        ∑ S : Finset ι, biasedChi p S y * biasedChi p S x := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hsimp]
  simp_rw [hker]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    have hpos : bernoulliWeight p x ≠ 0 := (bernoulliWeight_pos hp0 hp1 x).ne'
    field_simp [hpos]
  · intro y _ hyx; simp [hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- **Plancherel / Parseval identity** for `p`-biased Fourier coefficients. -/
theorem bernoulliAverage_mul_eq_sum_biasedFourierCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f g : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x * g x) =
      ∑ S : Finset ι, biasedFourierCoeff p f S * biasedFourierCoeff p g S := by
  have hexp : ∀ x, f x * g x =
      ∑ S : Finset ι, (biasedFourierCoeff p f S * (g x * biasedChi p S x)) := by
    intro x
    conv_lhs => rw [biasedFourier_expansion hp0 hp1 f x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hexp]
  rw [bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [bernoulliAverage_const_mul]
  rfl

/-- **Parseval's identity** for `p`-biased `L₂` norm: `𝔼_p[f²] = ∑ S, f̂^{(p)}(S)²`. -/
theorem bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x ^ 2) =
      ∑ S : Finset ι, biasedFourierCoeff p f S ^ 2 := by
  simpa only [sq] using bernoulliAverage_mul_eq_sum_biasedFourierCoeff hp0 hp1 f f

/-! ### `p`-Biased Noise Operator and `(2, 4)` / `(4/3, 2)` Hypercontractivity -/

/-- The `p`-biased noise operator `(T_ρ^{(p)} f)(x) = ∑ S, ρ ^ #S * f̂^{(p)}(S) * φ_S(x)`. -/
noncomputable def biasedNoiseOp (p ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, ρ ^ S.card * biasedFourierCoeff p f S * biasedChi p S x

/-- Fourier coefficients of `T_ρ^{(p)} f` are `ρ ^ #S * f̂^{(p)}(S)`. -/
theorem biasedFourierCoeff_biasedNoiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) (T : Finset ι) :
    biasedFourierCoeff p (biasedNoiseOp p ρ f) T = ρ ^ T.card * biasedFourierCoeff p f T := by
  unfold biasedFourierCoeff biasedNoiseOp
  have h1 : ∀ x, (∑ S : Finset ι, ρ ^ S.card * biasedFourierCoeff p f S * biasedChi p S x) *
      biasedChi p T x =
      ∑ S : Finset ι, (ρ ^ S.card * biasedFourierCoeff p f S) *
        (biasedChi p S x * biasedChi p T x) := by
    intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [h1]
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul hp0 hp1]
  rw [Finset.sum_eq_single T]
  · simp [biasedFourierCoeff]
  · intro S _ hST; simp [hST]
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- Self-adjointness of `biasedNoiseOp p ρ` under `μ_p`. -/
theorem bernoulliAverage_mul_biasedNoiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (f g : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x * biasedNoiseOp p ρ g x) =
      bernoulliAverage p (fun x => biasedNoiseOp p ρ f x * g x) := by
  rw [bernoulliAverage_mul_eq_sum_biasedFourierCoeff hp0 hp1,
    bernoulliAverage_mul_eq_sum_biasedFourierCoeff hp0 hp1]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1, biasedFourierCoeff_biasedNoiseOp hp0 hp1]
  ring

/-- Semigroup property `T_{ρ₁} (T_{ρ₂} f) = T_{ρ₁ * ρ₂} f`. -/
theorem biasedNoiseOp_comp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ₁ ρ₂ : ℝ)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p ρ₁ (biasedNoiseOp p ρ₂ f) x = biasedNoiseOp p (ρ₁ * ρ₂) f x := by
  change ∑ S : Finset ι, ρ₁ ^ S.card * biasedFourierCoeff p (biasedNoiseOp p ρ₂ f) S *
      biasedChi p S x =
    ∑ S : Finset ι, (ρ₁ * ρ₂) ^ S.card * biasedFourierCoeff p f S * biasedChi p S x
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1, mul_pow]
  ring

/-- The explicit hypercontractive parameter `ρ_p = (p (1 - p)) ^ (1 / 4) / 3`. -/
@[expose] noncomputable def biasedHyperParam (p : ℝ) : ℝ :=
  (p * (1 - p)) ^ ((1 : ℝ) / 4) / 3

/-- Positivity of `biasedHyperParam p` for `0 < p < 1`. -/
theorem biasedHyperParam_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < biasedHyperParam p := by
  unfold biasedHyperParam
  have h1p : 0 < 1 - p := by linarith
  positivity

/-- Upper bound `biasedHyperParam p ≤ 1 / 3` for `0 < p < 1`. -/
theorem biasedHyperParam_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    biasedHyperParam p ≤ 1 / 3 := by
  unfold biasedHyperParam
  have hprod : p * (1 - p) ≤ 1 := by nlinarith
  have h1 : (p * (1 - p)) ^ ((1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one (by nlinarith) hprod (by norm_num)
  linarith

/-- Two-point `(2, 4)` `p`-biased hypercontractive inequality (pure algebra). -/
private theorem two_point_hypercontractive_four {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    (1 - p) * (a + biasedHyperParam p * b * biasedBitChar p false) ^ 4 +
      p * (a + biasedHyperParam p * b * biasedBitChar p true) ^ 4 ≤
      (a ^ 2 + b ^ 2) ^ 2 := by
  set ρ := biasedHyperParam p
  set s := p * (1 - p)
  have hs0 : 0 < s := mul_pos hp0 (by linarith)
  have hs_le : s ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hρ4 : ρ ^ 4 = s / 81 := by
    have hr : (s ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      norm_num
    have : ρ ^ 4 = (s ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) / 81 := by
      simp only [ρ, biasedHyperParam]; ring
    rw [this, hr]
  have hρ0 : 0 < ρ := biasedHyperParam_pos hp0 hp1
  have hρ2_le : ρ ^ 2 ≤ 1 / 18 := by
    have hsq : (ρ ^ 2) ^ 2 = s / 81 := by
      have : (ρ ^ 2) ^ 2 = ρ ^ 4 := by ring
      rw [this, hρ4]
    nlinarith [sq_nonneg (ρ ^ 2)]
  have h1 := biasedBitChar_mean hp0 hp1
  have h2 := biasedBitChar_sq_mean hp0 hp1
  have h3 := biasedBitChar_cube_mean hp0 hp1
  have h4 := biasedBitChar_pow_four_mean hp0 hp1
  have hexpand :
      (1 - p) * (a + ρ * b * biasedBitChar p false) ^ 4 +
        p * (a + ρ * b * biasedBitChar p true) ^ 4 =
      a ^ 4 + 4 * a ^ 3 * ρ * b *
        ((1 - p) * biasedBitChar p false + p * biasedBitChar p true) +
      6 * a ^ 2 * ρ ^ 2 * b ^ 2 *
        ((1 - p) * biasedBitChar p false ^ 2 + p * biasedBitChar p true ^ 2) +
      4 * a * ρ ^ 3 * b ^ 3 *
        ((1 - p) * biasedBitChar p false ^ 3 + p * biasedBitChar p true ^ 3) +
      ρ ^ 4 * b ^ 4 *
        ((1 - p) * biasedBitChar p false ^ 4 + p * biasedBitChar p true ^ 4) := by ring
  rw [hexpand, h1, h2, h3, h4]
  -- Bound the cubic cross-term via AM-GM: `4 a b³ ρ³ m₃ ≤ a² b² + 4 ρ⁶ m₃² b⁴`.
  set m₃ := (1 - 2 * p) / Real.sqrt s
  have hm₃_sq : m₃ ^ 2 ≤ 1 / s := by
    have hnum : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith
    have hden : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
    rw [show m₃ ^ 2 = (1 - 2 * p) ^ 2 / Real.sqrt s ^ 2 by simp [m₃, div_pow], hden]
    exact div_le_div_of_nonneg_right hnum hs0.le
  have hamgm : 4 * a * ρ ^ 3 * b ^ 3 * m₃ ≤ a ^ 2 * b ^ 2 + 4 * ρ ^ 6 * m₃ ^ 2 * b ^ 4 := by
    nlinarith [sq_nonneg (a * b - 2 * ρ ^ 3 * m₃ * b ^ 2)]
  have hρ6m : 4 * ρ ^ 6 * m₃ ^ 2 ≤ 4 / (81 * 18) := by
    have hρ6 : ρ ^ 6 = ρ ^ 4 * ρ ^ 2 := by ring
    rw [hρ6, hρ4]
    have hmul : s / 81 * ρ ^ 2 * m₃ ^ 2 ≤ s / 81 * (1 / 18) * (1 / s) := by
      have h1' : s / 81 * ρ ^ 2 ≤ s / 81 * (1 / 18) :=
        mul_le_mul_of_nonneg_left hρ2_le (by positivity)
      exact mul_le_mul h1' hm₃_sq (sq_nonneg _) (by positivity)
    have hcancel : s / 81 * (1 / 18) * (1 / s) = 1 / (81 * 18) := by
      field_simp [hs0.ne']
    linarith
  have hρ4m4 : ρ ^ 4 * (1 / s - 3) ≤ 1 / 81 := by
    rw [hρ4]
    have : s / 81 * (1 / s - 3) = 1 / 81 - 3 * s / 81 := by field_simp [hs0.ne']
    linarith
  have ha2b2 : 6 * a ^ 2 * ρ ^ 2 * b ^ 2 ≤ (1 / 3) * a ^ 2 * b ^ 2 := by
    have : 0 ≤ a ^ 2 * b ^ 2 := by positivity
    nlinarith
  have hb4_nn : 0 ≤ b ^ 4 := by positivity
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- Reindexing `biasedChi` under an equivalence `e : ι ≃ κ`. -/
private theorem biasedChi_reindex {κ : Type*} (e : ι ≃ κ)
    (p : ℝ) (S : Finset κ) (x : ι → Bool) :
    biasedChi p S (fun j => x (e.symm j)) = biasedChi p (S.map e.symm.toEmbedding) x := by
  unfold biasedChi
  rw [Finset.prod_map]
  rfl

/-- Reindexing `biasedFourierCoeff` under an equivalence `e : ι ≃ κ`. -/
private theorem biasedFourierCoeff_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (p : ℝ) (f : (κ → Bool) → ℝ) (S : Finset κ) :
    biasedFourierCoeff p (fun x : ι → Bool => f (fun j => x (e.symm j)))
      (S.map e.symm.toEmbedding) = biasedFourierCoeff p f S := by
  unfold biasedFourierCoeff
  rw [← bernoulliAverage_reindex e p]
  refine congrArg (bernoulliAverage p) (funext fun x => ?_)
  rw [biasedChi_reindex]

/-- Reindexing `biasedNoiseOp` under an equivalence `e : ι ≃ κ`. -/
private theorem biasedNoiseOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (p ρ : ℝ) (f : (κ → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p ρ (fun y : ι → Bool => f (fun j => y (e.symm j))) x =
      biasedNoiseOp p ρ f (fun j => x (e.symm j)) := by
  unfold biasedNoiseOp
  let eS : Finset κ ≃ Finset ι :=
    { toFun := fun S => S.map e.symm.toEmbedding
      invFun := fun S => S.map e.toEmbedding
      left_inv := fun S => by ext j; simp
      right_inv := fun S => by ext i; simp }
  rw [← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [eS, Equiv.coe_fn_mk, Finset.card_map, biasedFourierCoeff_reindex, biasedChi_reindex]

/-- Action of `biasedNoiseOp` on `Fin (n + 1) → Bool` splits by head coordinate `b` and tail `y`. -/
private theorem biasedNoiseOp_cons {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (y : Fin n → Bool) :
    biasedNoiseOp p ρ f (Fin.cons b y) =
      let f₀ := fun z => f (Fin.cons false z)
      let f₁ := fun z => f (Fin.cons true z)
      let a := fun z => (1 - p) * f₀ z + p * f₁ z
      let d := fun z => Real.sqrt (p * (1 - p)) * (f₁ z - f₀ z)
      biasedNoiseOp p ρ a y + ρ * biasedBitChar p b * biasedNoiseOp p ρ d y := by
  have h1p : 0 < 1 - p := by linarith
  -- Verify equality of Fourier coefficients on `Fin (n + 1)` by splitting subsets `S` according
  -- to whether `0 ∈ S`.
  let f₀ : (Fin n → Bool) → ℝ := fun z => f (Fin.cons false z)
  let f₁ : (Fin n → Bool) → ℝ := fun z => f (Fin.cons true z)
  let a : (Fin n → Bool) → ℝ := fun z => (1 - p) * f₀ z + p * f₁ z
  let d : (Fin n → Bool) → ℝ := fun z => Real.sqrt (p * (1 - p)) * (f₁ z - f₀ z)
  -- Helper: split `biasedChi` on `Fin.cons b' z`.
  have hchi_succ : ∀ (T : Finset (Fin n)) (b' : Bool) (z : Fin n → Bool),
      biasedChi p (T.map ⟨Fin.succ, Fin.succ_injective n⟩) (Fin.cons b' z) = biasedChi p T z := by
    intro T b' z; simp [biasedChi, Finset.prod_map]
  have hchi_ins : ∀ (T : Finset (Fin n)) (b' : Bool) (z : Fin n → Bool),
      biasedChi p (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)) (Fin.cons b' z) =
        biasedBitChar p b' * biasedChi p T z := by
    intro T b' z
    have h0 : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
      simp [Finset.mem_map]
    simp [biasedChi, Finset.prod_insert h0, Finset.prod_map]
  have hcoeff_succ : ∀ T : Finset (Fin n),
      biasedFourierCoeff p f (T.map ⟨Fin.succ, Fin.succ_injective n⟩) =
        biasedFourierCoeff p a T := by
    intro T
    unfold biasedFourierCoeff
    rw [bernoulliAverage_cons]
    simp_rw [hchi_succ]
    rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
    refine congrArg (bernoulliAverage p) (funext fun z => ?_)
    simp only [a, f₀, f₁]; ring
  have hcoeff_ins : ∀ T : Finset (Fin n),
      biasedFourierCoeff p f (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)) =
        biasedFourierCoeff p d T := by
    intro T
    unfold biasedFourierCoeff
    rw [bernoulliAverage_cons]
    simp_rw [hchi_ins]
    rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
    refine congrArg (bernoulliAverage p) (funext fun z => ?_)
    have hpos_m : (1 - p) * biasedBitChar p false = -Real.sqrt (p * (1 - p)) := by
      simp only [biasedBitChar, Bool.false_eq_true, ite_false, Real.sqrt_div hp0.le,
        Real.sqrt_mul hp0.le]
      have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
      have hsq1p : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1p.le
      field_simp [hs1p]; nlinarith [hsq1p]
    have hpos_p : p * biasedBitChar p true = Real.sqrt (p * (1 - p)) := by
      simp only [biasedBitChar, ite_true, Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
      have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
      field_simp [hsp]; nlinarith [hsqp]
    simp only [d, f₀, f₁]
    calc (1 - p) * (f (Fin.cons false z) * (biasedBitChar p false * biasedChi p T z)) +
          p * (f (Fin.cons true z) * (biasedBitChar p true * biasedChi p T z))
        = ((1 - p) * biasedBitChar p false) * f (Fin.cons false z) * biasedChi p T z +
          (p * biasedBitChar p true) * f (Fin.cons true z) * biasedChi p T z := by ring
      _ = (-Real.sqrt (p * (1 - p))) * f (Fin.cons false z) * biasedChi p T z +
          Real.sqrt (p * (1 - p)) * f (Fin.cons true z) * biasedChi p T z := by
            rw [hpos_m, hpos_p]
      _ = Real.sqrt (p * (1 - p)) * (f (Fin.cons true z) - f (Fin.cons false z)) *
          biasedChi p T z := by ring
  -- Split `∑ S : Finset (Fin (n + 1))` into `{S | 0 ∉ S}` and `{S | 0 ∈ S}`.
  unfold biasedNoiseOp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => 0 ∈ S)]
  have hsum_not :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => 0 ∉ S),
        ρ ^ S.card * biasedFourierCoeff p f S * biasedChi p S (Fin.cons b y) =
      ∑ T : Finset (Fin n), ρ ^ T.card * biasedFourierCoeff p a T * biasedChi p T y := by
    refine Finset.sum_bij (fun S _ => S.preimage Fin.succ (Fin.succ_injective n).injOn) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq
      have h0₁ : (0 : Fin (n + 1)) ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have h0₂ : (0 : Fin (n + 1)) ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0₁, h0₂]
      · intro i
        have := Finset.ext_iff.mp heq i
        simpa [Finset.mem_preimage] using this
    · intro T _
      refine ⟨T.map ⟨Fin.succ, Fin.succ_injective n⟩, ?_, ?_⟩
      · simp [Finset.mem_filter, Finset.mem_map]
      · ext i; simp [Finset.mem_preimage]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.mp hS).2
      have hSm : (S.preimage Fin.succ (Fin.succ_injective n).injOn).map
          ⟨Fin.succ, Fin.succ_injective n⟩ = S := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [h0, Finset.mem_map]
        · intro i; simp [Finset.mem_preimage]
      conv_lhs => rw [← hSm]
      rw [Finset.card_map, hcoeff_succ, hchi_succ]
  have hsum_mem :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => 0 ∈ S),
        ρ ^ S.card * biasedFourierCoeff p f S * biasedChi p S (Fin.cons b y) =
      ρ * biasedBitChar p b *
        ∑ T : Finset (Fin n), ρ ^ T.card * biasedFourierCoeff p d T * biasedChi p T y := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => (S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq
      have h0₁ : (0 : Fin (n + 1)) ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h0₂ : (0 : Fin (n + 1)) ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0₁, h0₂]
      · intro i
        have := Finset.ext_iff.mp heq i
        simpa [Finset.mem_preimage, Finset.mem_erase] using this
    · intro T _
      refine ⟨insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩), ?_, ?_⟩
      · simp [Finset.mem_filter]
      · ext i; simp [Finset.mem_preimage, Finset.mem_map]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      let T := (S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn
      have hSm : insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩) = S := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [h0]
        · intro i; simp [T, Finset.mem_preimage, Finset.mem_erase]
      have h0not : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        simp [Finset.mem_map]
      conv_lhs => rw [← hSm]
      rw [Finset.card_insert_of_notMem h0not, Finset.card_map, pow_succ', hcoeff_ins, hchi_ins]
      ring
  rw [hsum_mem, hsum_not, add_comm]

/-- Weighted Minkowski inequality in `L₂` (from Cauchy–Schwarz):
`√(∑ wᵢ (uᵢ + vᵢ)²) ≤ √(∑ wᵢ uᵢ²) + √(∑ wᵢ vᵢ²)` for nonnegative weights `wᵢ`. -/
private theorem sqrt_bernoulliAverage_add_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : (ι → Bool) → ℝ) :
    Real.sqrt (bernoulliAverage p fun x => (u x + v x) ^ 2) ≤
      Real.sqrt (bernoulliAverage p fun x => u x ^ 2) +
        Real.sqrt (bernoulliAverage p fun x => v x ^ 2) := by
  have hnn : ∀ x : ι → Bool, 0 ≤ bernoulliWeight p x := fun x => by
    unfold bernoulliWeight
    exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hu : 0 ≤ bernoulliAverage p fun x => u x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (sq_nonneg _)
  have hv : 0 ≤ bernoulliAverage p fun x => v x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (sq_nonneg _)
  -- Cauchy–Schwarz: `(∑ w u v)² ≤ (∑ w u²)(∑ w v²)`.
  have hcs : (bernoulliAverage p fun x => u x * v x) ^ 2 ≤
      (bernoulliAverage p fun x => u x ^ 2) * (bernoulliAverage p fun x => v x ^ 2) := by
    unfold bernoulliAverage
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x) * u x)
      (fun x => Real.sqrt (bernoulliWeight p x) * v x)
    have hlhs : ∑ x : ι → Bool,
        (Real.sqrt (bernoulliWeight p x) * u x) * (Real.sqrt (bernoulliWeight p x) * v x) =
        ∑ x : ι → Bool, bernoulliWeight p x * (u x * v x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsq := Real.mul_self_sqrt (hnn x)
      calc (Real.sqrt (bernoulliWeight p x) * u x) * (Real.sqrt (bernoulliWeight p x) * v x)
          = (Real.sqrt (bernoulliWeight p x) * Real.sqrt (bernoulliWeight p x)) * (u x * v x) := by
            ring
        _ = bernoulliWeight p x * (u x * v x) := by rw [hsq]
    have hr1 : ∑ x : ι → Bool, (Real.sqrt (bernoulliWeight p x) * u x) ^ 2 =
        ∑ x : ι → Bool, bernoulliWeight p x * u x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (hnn x)]
    have hr2 : ∑ x : ι → Bool, (Real.sqrt (bernoulliWeight p x) * v x) ^ 2 =
        ∑ x : ι → Bool, bernoulliWeight p x * v x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (hnn x)]
    rw [hlhs, hr1, hr2] at h1
    exact h1
  have huv : bernoulliAverage p (fun x => u x * v x) ≤
      Real.sqrt (bernoulliAverage p fun x => u x ^ 2) *
        Real.sqrt (bernoulliAverage p fun x => v x ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : bernoulliAverage p (fun x => (u x + v x) ^ 2) =
      (bernoulliAverage p fun x => u x ^ 2) +
        2 * (bernoulliAverage p fun x => u x * v x) +
        (bernoulliAverage p fun x => v x ^ 2) := by
    have hpt : ∀ x, (u x + v x) ^ 2 = u x ^ 2 + (2 * (u x * v x) + v x ^ 2) := fun x => by ring
    simp_rw [hpt]
    rw [bernoulliAverage_add, bernoulliAverage_add, bernoulliAverage_const_mul]
    ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-- **`(2, 4)` `p`-biased hypercontractivity on `Fin n → Bool`** by induction on `n`. -/
private theorem bernoulliAverage_biasedNoiseOp_pow_four_le_fin {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (f : (Fin n → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p (biasedHyperParam p) f x ^ 4) ≤
      (bernoulliAverage p fun x => f x ^ 2) ^ 2 := by
  induction n with
  | zero =>
    have huniv : ∀ g : (Fin 0 → Bool) → ℝ, bernoulliAverage p g = g Fin.elim0 := by
      intro g
      unfold bernoulliAverage bernoulliWeight
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro x _ hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniv, huniv]
    have hnoise : biasedNoiseOp p (biasedHyperParam p) f Fin.elim0 = f Fin.elim0 := by
      unfold biasedNoiseOp biasedFourierCoeff biasedChi
      rw [Finset.sum_eq_single ∅]
      · simp [huniv]
      · intro S _ hS; exact absurd (Finset.eq_empty_of_isEmpty S) hS
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hnoise]
    have : f Fin.elim0 ^ 4 = (f Fin.elim0 ^ 2) ^ 2 := by ring
    rw [this]
  | succ n ih =>
    set ρ := biasedHyperParam p
    let f₀ : (Fin n → Bool) → ℝ := fun z => f (Fin.cons false z)
    let f₁ : (Fin n → Bool) → ℝ := fun z => f (Fin.cons true z)
    let a : (Fin n → Bool) → ℝ := fun z => (1 - p) * f₀ z + p * f₁ z
    let d : (Fin n → Bool) → ℝ := fun z => Real.sqrt (p * (1 - p)) * (f₁ z - f₀ z)
    have hstep1 :
        bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) =
          bernoulliAverage p fun y =>
            (1 - p) * (biasedNoiseOp p ρ a y +
              ρ * biasedBitChar p false * biasedNoiseOp p ρ d y) ^ 4 +
            p * (biasedNoiseOp p ρ a y +
              ρ * biasedBitChar p true * biasedNoiseOp p ρ d y) ^ 4 := by
      rw [bernoulliAverage_cons]
      simp_rw [biasedNoiseOp_cons hp0 hp1]
      rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
    rw [hstep1]
    have hstep2 :
        bernoulliAverage p (fun y =>
            (1 - p) * (biasedNoiseOp p ρ a y +
              ρ * biasedBitChar p false * biasedNoiseOp p ρ d y) ^ 4 +
            p * (biasedNoiseOp p ρ a y +
              ρ * biasedBitChar p true * biasedNoiseOp p ρ d y) ^ 4) ≤
          bernoulliAverage p fun y =>
            (biasedNoiseOp p ρ a y ^ 2 + biasedNoiseOp p ρ d y ^ 2) ^ 2 := by
      refine bernoulliAverage_mono hp0.le hp1.le fun y => ?_
      have h2pt := two_point_hypercontractive_four hp0 hp1 (biasedNoiseOp p ρ a y)
        (biasedNoiseOp p ρ d y)
      simpa only [mul_assoc, mul_comm (biasedBitChar p _), mul_left_comm] using h2pt
    -- Apply `L₂` Minkowski to `u(y) = (T_ρ a y)²` and `v(y) = (T_ρ d y)²`.
    have hmink := sqrt_bernoulliAverage_add_sq_le hp0.le hp1.le
      (fun y => biasedNoiseOp p ρ a y ^ 2) (fun y => biasedNoiseOp p ρ d y ^ 2)
    have hmink_sq :
        bernoulliAverage p (fun y =>
            (biasedNoiseOp p ρ a y ^ 2 + biasedNoiseOp p ρ d y ^ 2) ^ 2) ≤
          (Real.sqrt (bernoulliAverage p fun y => biasedNoiseOp p ρ a y ^ 4) +
            Real.sqrt (bernoulliAverage p fun y => biasedNoiseOp p ρ d y ^ 4)) ^ 2 := by
      have h4a : (fun y => (biasedNoiseOp p ρ a y ^ 2) ^ 2) =
          fun y => biasedNoiseOp p ρ a y ^ 4 := funext fun y => by ring
      have h4d : (fun y => (biasedNoiseOp p ρ d y ^ 2) ^ 2) =
          fun y => biasedNoiseOp p ρ d y ^ 4 := funext fun y => by ring
      rw [h4a, h4d] at hmink
      have hnn : 0 ≤ bernoulliAverage p fun y =>
          (biasedNoiseOp p ρ a y ^ 2 + biasedNoiseOp p ρ d y ^ 2) ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg
          (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (sq_nonneg _)
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hmink
      rwa [Real.mul_self_sqrt hnn, ← sq] at hsq
    have hiha := Real.sqrt_le_sqrt (ih a)
    have hihd := Real.sqrt_le_sqrt (ih d)
    have ha_nn : 0 ≤ bernoulliAverage p fun y => a y ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg
        (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (sq_nonneg _)
    have hd_nn : 0 ≤ bernoulliAverage p fun y => d y ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg
        (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (sq_nonneg _)
    rw [Real.sqrt_sq ha_nn] at hiha
    rw [Real.sqrt_sq hd_nn] at hihd
    have hsum_ad :
        (bernoulliAverage p fun y => a y ^ 2) + (bernoulliAverage p fun y => d y ^ 2) =
          bernoulliAverage p fun x => f x ^ 2 := by
      rw [← bernoulliAverage_add, bernoulliAverage_cons]
      rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
      refine congrArg (bernoulliAverage p) (funext fun y => ?_)
      have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) :=
        Real.sq_sqrt (mul_nonneg hp0.le (by linarith))
      simp only [a, d, f₀, f₁]
      calc ((1 - p) * f (Fin.cons false y) + p * f (Fin.cons true y)) ^ 2 +
            (Real.sqrt (p * (1 - p)) * (f (Fin.cons true y) - f (Fin.cons false y))) ^ 2
          = ((1 - p) * f (Fin.cons false y) + p * f (Fin.cons true y)) ^ 2 +
            Real.sqrt (p * (1 - p)) ^ 2 * (f (Fin.cons true y) - f (Fin.cons false y)) ^ 2 := by
              ring
        _ = ((1 - p) * f (Fin.cons false y) + p * f (Fin.cons true y)) ^ 2 +
            p * (1 - p) * (f (Fin.cons true y) - f (Fin.cons false y)) ^ 2 := by rw [hsq]
        _ = (1 - p) * f (Fin.cons false y) ^ 2 + p * f (Fin.cons true y) ^ 2 := by ring
    have hcomb :
        (Real.sqrt (bernoulliAverage p fun y => biasedNoiseOp p ρ a y ^ 4) +
            Real.sqrt (bernoulliAverage p fun y => biasedNoiseOp p ρ d y ^ 4)) ^ 2 ≤
          ((bernoulliAverage p fun y => a y ^ 2) + (bernoulliAverage p fun y => d y ^ 2)) ^ 2 := by
      have hadd : Real.sqrt (bernoulliAverage p fun y => biasedNoiseOp p ρ a y ^ 4) +
          Real.sqrt (bernoulliAverage p fun y => biasedNoiseOp p ρ d y ^ 4) ≤
          (bernoulliAverage p fun y => a y ^ 2) + (bernoulliAverage p fun y => d y ^ 2) := by
        linarith
      exact pow_le_pow_left₀ (by positivity) hadd 2
    rw [hsum_ad] at hcomb
    exact hstep2.trans (hmink_sq.trans hcomb)

/-- **`(2, 4)` `p`-biased hypercontractivity** on any finite index type `ι`:
`𝔼_p[(T_{ρ_p}^{(p)} f)⁴] ≤ (𝔼_p[f²])²`. -/
theorem bernoulliAverage_biasedNoiseOp_pow_four_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p (biasedHyperParam p) f x ^ 4) ≤
      (bernoulliAverage p fun x => f x ^ 2) ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => f (fun j => x (e.symm j))
  have h1 : bernoulliAverage p (fun x => biasedNoiseOp p (biasedHyperParam p) f x ^ 4) =
      bernoulliAverage p (fun x => biasedNoiseOp p (biasedHyperParam p) g x ^ 4) := by
    rw [← bernoulliAverage_reindex e p]
    refine congrArg (bernoulliAverage p) (funext fun x => ?_)
    rw [biasedNoiseOp_reindex e]
  have h2 : bernoulliAverage p (fun x => f x ^ 2) = bernoulliAverage p (fun x => g x ^ 2) :=
    (bernoulliAverage_reindex e p (fun y => f y ^ 2)).symm
  rw [h1, h2]
  exact bernoulliAverage_biasedNoiseOp_pow_four_le_fin hp0 hp1 g

/-- **`(4/3, 2)` `p`-biased hypercontractivity** by Hölder duality:
`𝔼_p[(T_{ρ_p}^{(p)} f)²] ≤ (𝔼_p[|f|^{4/3}])^{3/2}`. -/
theorem bernoulliAverage_biasedNoiseOp_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p (biasedHyperParam p) f x ^ 2) ≤
      (bernoulliAverage p fun x => |f x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
  set ρ := biasedHyperParam p
  set g := biasedNoiseOp p ρ f
  have hnn : ∀ x : ι → Bool, 0 ≤ bernoulliWeight p x := fun x =>
    (bernoulliWeight_pos hp0 hp1 x).le
  have hg2_nn : 0 ≤ bernoulliAverage p fun x => g x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (sq_nonneg _)
  rcases eq_or_lt_of_le hg2_nn with hg0 | hgpos
  · rw [← hg0]
    have h43_nn : 0 ≤ bernoulliAverage p fun x => |f x| ^ ((4 : ℝ) / 3) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (Real.rpow_nonneg (abs_nonneg _) _)
    exact Real.rpow_nonneg h43_nn _
  · -- Rewrite `𝔼_p[g²] = 𝔼_p[f · T_ρ g]` by self-adjointness and apply Hölder `(4/3, 4)`.
    have hself : bernoulliAverage p (fun x => g x ^ 2) =
        bernoulliAverage p (fun x => f x * biasedNoiseOp p ρ g x) := by
      have : (fun x => g x ^ 2) = fun x => g x * biasedNoiseOp p ρ f x :=
        funext fun x => by ring
      rw [this, bernoulliAverage_mul_biasedNoiseOp hp0 hp1]
      refine congrArg (bernoulliAverage p) (funext fun x => mul_comm _ _)
    -- Weighted `(4/3, 4)` Hölder inequality.
    have hconj : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by
      constructor <;> norm_num
    have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (ι → Bool))
      (fun x => bernoulliWeight p x ^ ((3 : ℝ) / 4) * |f x|)
      (fun x => bernoulliWeight p x ^ ((1 : ℝ) / 4) * |biasedNoiseOp p ρ g x|) hconj
    have hlhs : bernoulliAverage p (fun x => f x * biasedNoiseOp p ρ g x) ≤
        ∑ x : ι → Bool,
          (bernoulliWeight p x ^ ((3 : ℝ) / 4) * |f x|) *
            (bernoulliWeight p x ^ ((1 : ℝ) / 4) * |biasedNoiseOp p ρ g x|) := by
      unfold bernoulliAverage
      refine Finset.sum_le_sum fun x _ => ?_
      have hw : bernoulliWeight p x ^ ((3 : ℝ) / 4) * bernoulliWeight p x ^ ((1 : ℝ) / 4) =
          bernoulliWeight p x := by
        rw [← Real.rpow_add (bernoulliWeight_pos hp0 hp1 x)]
        norm_num
      calc bernoulliWeight p x * (f x * biasedNoiseOp p ρ g x)
          ≤ bernoulliWeight p x * (|f x| * |biasedNoiseOp p ρ g x|) := by
            refine mul_le_mul_of_nonneg_left ?_ (hnn x)
            rw [← abs_mul]; exact le_abs_self _
        _ = (bernoulliWeight p x ^ ((3 : ℝ) / 4) * |f x|) *
            (bernoulliWeight p x ^ ((1 : ℝ) / 4) * |biasedNoiseOp p ρ g x|) := by
            conv_lhs => rw [← hw]
            ring
    have hr1 : (∑ x : ι → Bool,
        |bernoulliWeight p x ^ ((3 : ℝ) / 4) * (|f x|)| ^ ((4 : ℝ) / 3)) =
        bernoulliAverage p (fun x => |f x| ^ ((4 : ℝ) / 3)) := by
      unfold bernoulliAverage
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) _) (abs_nonneg _)),
        Real.mul_rpow (Real.rpow_nonneg (hnn x) _) (abs_nonneg _),
        ← Real.rpow_mul (hnn x)]
      norm_num
    have hr2 : (∑ x : ι → Bool,
        |bernoulliWeight p x ^ ((1 : ℝ) / 4) * (|biasedNoiseOp p ρ g x|)| ^ (4 : ℝ)) =
        bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 4) := by
      unfold bernoulliAverage
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) _) (abs_nonneg _)),
        Real.mul_rpow (Real.rpow_nonneg (hnn x) _) (abs_nonneg _),
        ← Real.rpow_mul (hnn x),
        show ((1 : ℝ) / 4) * (4 : ℝ) = 1 by norm_num, Real.rpow_one]
      have : |biasedNoiseOp p ρ g x| ^ (4 : ℝ) = biasedNoiseOp p ρ g x ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : |biasedNoiseOp p ρ g x| ^ 4 = (|biasedNoiseOp p ρ g x| ^ 2) ^ 2 := by ring
        rw [this, sq_abs]; ring
      rw [this]
    rw [hr1, hr2] at hholder
    have h4le : (bernoulliAverage p fun x => biasedNoiseOp p ρ g x ^ 4) ^ (1 / (4 : ℝ)) ≤
        (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) := by
      have hhc := bernoulliAverage_biasedNoiseOp_pow_four_le hp0 hp1 g
      calc (bernoulliAverage p fun x => biasedNoiseOp p ρ g x ^ 4) ^ (1 / (4 : ℝ))
          ≤ ((bernoulliAverage p fun x => g x ^ 2) ^ 2) ^ (1 / (4 : ℝ)) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (by positivity))
              hhc (by norm_num)
        _ = (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hg2_nn]; norm_num
    have h43_nn : 0 ≤ bernoulliAverage p fun x => |f x| ^ ((4 : ℝ) / 3) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (Real.rpow_nonneg (abs_nonneg _) _)
    have hmain : bernoulliAverage p (fun x => g x ^ 2) ≤
        (bernoulliAverage p fun x => |f x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
          (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) := by
      have h1 : (1 : ℝ) / ((4 : ℝ) / 3) = 3 / 4 := by norm_num
      rw [h1] at hholder
      exact hself.le.trans (hlhs.trans (hholder.trans
        (mul_le_mul_of_nonneg_left h4le (Real.rpow_nonneg h43_nn _))))
    have hhalf_pos : 0 < (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hgpos _
    have hdiv : (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) ≤
        (bernoulliAverage p fun x => |f x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
      have hsq_eq : bernoulliAverage p (fun x => g x ^ 2) =
          (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) *
            (bernoulliAverage p fun x => g x ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hgpos]; norm_num
      conv_lhs at hmain => rw [hsq_eq]
      exact le_of_mul_le_mul_right hmain hhalf_pos
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hg2_nn _) hdiv 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg2_nn,
      ← Real.rpow_natCast, ← Real.rpow_mul h43_nn] at hsq
    norm_num at hsq
    exact hsq

/-! ### `p`-Biased Spectral Derivative Identity and Friedgut's Junta Theorem -/

/-- Splitting `ι → Bool` into coordinate `i` and remaining coordinates. -/
private def splitCoordEquiv (i : ι) : (ι → Bool) ≃ Bool × ({j : ι // j ≠ i} → Bool) where
  toFun x := (x i, fun j => x j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv x := funext fun j => by by_cases h : j = i <;> simp [h]
  right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2])

private theorem bernoulliWeight_splitCoord (p : ℝ) (i : ι) (b : Bool)
    (y : {j : ι // j ≠ i} → Bool) :
    bernoulliWeight p ((splitCoordEquiv i).symm (b, y)) =
      (if b then p else 1 - p) * ∏ j : {j : ι // j ≠ i}, if y j then p else 1 - p := by
  unfold bernoulliWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp [splitCoordEquiv]
  · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => by simp [splitCoordEquiv, (Finset.mem_erase.mp hj).1])

private theorem biasedFourierCoeff_insert_eq_sqrt_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (i : ι) (S : Finset ι) (hi : i ∉ S) :
    biasedFourierCoeff p (fun x => bitVal ℝ (f x)) (insert i S) =
      Real.sqrt (p * (1 - p)) *
        biasedFourierCoeff p
          (fun x => bitVal ℝ (f (Function.update x i true)) -
            bitVal ℝ (f (Function.update x i false))) S := by
  have h1p : 0 < 1 - p := by linarith
  let e := splitCoordEquiv i
  have hchiS_indep : ∀ b₁ b₂ y,
      biasedChi p S (e.symm (b₁, y)) = biasedChi p S (e.symm (b₂, y)) := fun _ _ _ =>
    Finset.prod_congr rfl fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [e, splitCoordEquiv, hji]
  have hchi_ins : ∀ b y, biasedChi p (insert i S) (e.symm (b, y)) =
      biasedBitChar p b * biasedChi p S (e.symm (b, y)) := fun b y => by
    simp [biasedChi, Finset.prod_insert hi, e, splitCoordEquiv]
  have hupd : ∀ b₁ b₂ y, Function.update (e.symm (b₁, y)) i b₂ = e.symm (b₂, y) := fun _ _ _ =>
    funext fun j => by by_cases h : j = i <;> simp [e, splitCoordEquiv, h]
  have hpos_m : (1 - p) * biasedBitChar p false = -Real.sqrt (p * (1 - p)) := by
    simp only [biasedBitChar, Bool.false_eq_true, ite_false, Real.sqrt_div hp0.le,
      Real.sqrt_mul hp0.le]
    have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    have hsq1p : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1p.le
    field_simp [hs1p]; nlinarith [hsq1p]
  have hpos_p : p * biasedBitChar p true = Real.sqrt (p * (1 - p)) := by
    simp only [biasedBitChar, ite_true, Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
    field_simp [hsp]; nlinarith [hsqp]
  unfold biasedFourierCoeff bernoulliAverage
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_bool, bernoulliWeight_splitCoord, hchi_ins, hupd, ite_true,
    Bool.false_eq_true, ite_false, e]
  rw [hchiS_indep false true y]
  set W := ∏ j : {j : ι // j ≠ i}, if y j then p else 1 - p
  set χ := biasedChi p S (e.symm (true, y))
  set v₁ := bitVal ℝ (f (e.symm (true, y)))
  set v₀ := bitVal ℝ (f (e.symm (false, y)))
  calc p * W * (v₁ * (biasedBitChar p true * χ)) +
        (1 - p) * W * (v₀ * (biasedBitChar p false * χ))
      = (p * biasedBitChar p true) * W * v₁ * χ +
        ((1 - p) * biasedBitChar p false) * W * v₀ * χ := by ring
    _ = Real.sqrt (p * (1 - p)) * W * v₁ * χ +
        (-Real.sqrt (p * (1 - p))) * W * v₀ * χ := by rw [hpos_p, hpos_m]
    _ = Real.sqrt (p * (1 - p)) * (p * W * ((v₁ - v₀) * χ) +
        (1 - p) * W * ((v₁ - v₀) * χ)) := by ring

/-- When `i ∈ S`, the `p`-biased Fourier coefficient of the `i`-independent difference vanishes. -/
private theorem biasedFourierCoeff_diff_eq_zero_of_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (i : ι) (S : Finset ι) (hi : i ∈ S) :
    biasedFourierCoeff p
      (fun x => bitVal ℝ (f (Function.update x i true)) -
        bitVal ℝ (f (Function.update x i false))) S = 0 := by
  let e := splitCoordEquiv i
  have hchi : ∀ b y, biasedChi p S (e.symm (b, y)) =
      biasedBitChar p b * biasedChi p (S.erase i) (e.symm (true, y)) := fun b y => by
    unfold biasedChi
    rw [← Finset.mul_prod_erase S _ hi]
    exact congrArg₂ (· * ·) (by simp [e, splitCoordEquiv])
      (Finset.prod_congr rfl fun j hj => by simp [e, splitCoordEquiv, (Finset.mem_erase.mp hj).1])
  have hupd : ∀ b₁ b₂ y, Function.update (e.symm (b₁, y)) i b₂ = e.symm (b₂, y) := fun _ _ _ =>
    funext fun j => by by_cases h : j = i <;> simp [e, splitCoordEquiv, h]
  unfold biasedFourierCoeff bernoulliAverage
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp only [Fintype.sum_bool, bernoulliWeight_splitCoord, hchi, hupd, ite_true,
    Bool.false_eq_true, ite_false, e]
  have hm := biasedBitChar_mean hp0 hp1
  set W := ∏ j : {j : ι // j ≠ i}, if y j then p else 1 - p
  set χ := biasedChi p (S.erase i) (e.symm (true, y))
  set d := bitVal ℝ (f (e.symm (true, y))) - bitVal ℝ (f (e.symm (false, y)))
  calc p * W * (d * (biasedBitChar p true * χ)) +
        (1 - p) * W * (d * (biasedBitChar p false * χ))
      = ((1 - p) * biasedBitChar p false + p * biasedBitChar p true) * (W * d * χ) := by ring
    _ = 0 := by rw [hm, zero_mul]

/-- Spectral formula for `p`-biased influence:
`∑_{S ∋ i} f̂^{(p)}(S)² = p (1 - p) · Infl_i^{(p)}(f)`. -/
theorem sum_biasedFourierCoeff_sq_mem_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (i : ι) :
    ∑ S with i ∈ S, biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 =
      p * (1 - p) * biasedInfluence p i f := by
  let g : (ι → Bool) → ℝ := fun x =>
    bitVal ℝ (f (Function.update x i true)) - bitVal ℝ (f (Function.update x i false))
  have hsum : ∑ S with i ∈ S, biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 =
      p * (1 - p) * ∑ T : Finset ι, biasedFourierCoeff p g T ^ 2 := by
    rw [Finset.mul_sum]
    have hsplit : ∑ T : Finset ι, p * (1 - p) * biasedFourierCoeff p g T ^ 2 =
        ∑ T with i ∉ T, p * (1 - p) * biasedFourierCoeff p g T ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset ι => i ∉ T)]
      have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => ¬ i ∉ T),
          p * (1 - p) * biasedFourierCoeff p g T ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hi : i ∈ T := by simpa using (Finset.mem_filter.mp hT).2
        rw [biasedFourierCoeff_diff_eq_zero_of_mem hp0 hp1 f i T hi]; ring
      linarith
    rw [hsplit]
    refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro T hT
      have hni : i ∉ T := (Finset.mem_filter.mp hT).2
      exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
        Finset.erase_insert hni⟩
    · intro S hS
      have h1 : i ∈ S := (Finset.mem_filter.mp hS).2
      have hni : i ∉ S.erase i := Finset.notMem_erase i S
      conv_lhs => rw [← Finset.insert_erase h1]
      rw [biasedFourierCoeff_insert_eq_sqrt_mul hp0 hp1 f i (S.erase i) hni, mul_pow,
        Real.sq_sqrt (mul_nonneg hp0.le (by linarith))]
  rw [hsum, ← bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp0 hp1 g]
  congr 1
  unfold biasedInfluence
  refine congrArg (bernoulliAverage p) (funext fun x => ?_)
  simp only [g]
  cases f (Function.update x i true) <;> cases f (Function.update x i false) <;> simp

/-- Spectral formula for `p`-biased average sensitivity:
`∑ S, |S| · f̂^{(p)}(S)² = p (1 - p) · as_p(f)`. -/
theorem sum_card_mul_biasedFourierCoeff_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) :
    ∑ S : Finset ι, (S.card : ℝ) * biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 =
      p * (1 - p) * biasedAvgSens p f := by
  unfold biasedAvgSens
  rw [Finset.mul_sum]
  simp_rw [← sum_biasedFourierCoeff_sq_mem_eq hp0 hp1 f]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.sum_const]

/-- **`p`-biased KKL hypercontractive bound** for a single coordinate `i`:
`∑_{S ∋ i} ρ_p ^ (2 * (|S| - 1)) · f̂^{(p)}(S)² ≤ p (1 - p) · (Infl_i^{(p)}(f)) ^ (3/2)`. -/
theorem sum_biasedFourierCoeff_sq_weighted_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (i : ι) :
    ∑ S with i ∈ S, biasedHyperParam p ^ (2 * (S.card - 1)) *
        biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 ≤
      p * (1 - p) * biasedInfluence p i f ^ ((3 : ℝ) / 2) := by
  set ρ := biasedHyperParam p
  let g : (ι → Bool) → ℝ := fun x =>
    bitVal ℝ (f (Function.update x i true)) - bitVal ℝ (f (Function.update x i false))
  have hlhs : ∑ S with i ∈ S, ρ ^ (2 * (S.card - 1)) *
      biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 =
      p * (1 - p) * bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ 2) := by
    rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp0 hp1, Finset.mul_sum]
    have hsplit : ∑ T : Finset ι, p * (1 - p) * biasedFourierCoeff p (biasedNoiseOp p ρ g) T ^ 2 =
        ∑ T with i ∉ T, p * (1 - p) * (ρ ^ T.card * biasedFourierCoeff p g T) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset ι => i ∉ T)]
      have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => ¬ i ∉ T),
          p * (1 - p) * biasedFourierCoeff p (biasedNoiseOp p ρ g) T ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hi : i ∈ T := by simpa using (Finset.mem_filter.mp hT).2
        rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1,
          biasedFourierCoeff_diff_eq_zero_of_mem hp0 hp1 f i T hi]; ring
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1]
    rw [hsplit]
    refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro T hT
      have hni : i ∉ T := (Finset.mem_filter.mp hT).2
      exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
        Finset.erase_insert hni⟩
    · intro S hS
      have h1 : i ∈ S := (Finset.mem_filter.mp hS).2
      have hni : i ∉ S.erase i := Finset.notMem_erase i S
      have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem h1
      conv_lhs => rw [← Finset.insert_erase h1]
      rw [biasedFourierCoeff_insert_eq_sqrt_mul hp0 hp1 f i (S.erase i) hni,
        Finset.card_insert_of_notMem hni, Nat.add_sub_cancel, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg hp0.le (by linarith))]
      rw [show ρ ^ (2 * (S.erase i).card) = (ρ ^ (S.erase i).card) ^ 2 by rw [mul_comm, pow_mul]]
      ring
  have hg43 : bernoulliAverage p (fun x => |g x| ^ ((4 : ℝ) / 3)) = biasedInfluence p i f := by
    unfold biasedInfluence
    refine congrArg (bernoulliAverage p) (funext fun x => ?_)
    simp only [g]
    cases f (Function.update x i true) <;> cases f (Function.update x i false) <;>
      simp [Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)]
  rw [hlhs, ← hg43]
  exact mul_le_mul_of_nonneg_left (bernoulliAverage_biasedNoiseOp_sq_le hp0 hp1 g)
    (mul_nonneg hp0.le (by linarith))

/-- Rounding the `J`-conditional expectation of a Boolean function `f` to a `J`-junta incurs
`p`-biased disagreement at most `4` times the Fourier weight outside `J` (in fact at most
`2` times, and `1` time with exact variance). -/
theorem exists_dependsOn_bernoulliAverage_ne_le_sum_not_subset {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (J : Finset ι) :
    ∃ g : (ι → Bool) → Bool, DependsOn g (J : Set ι) ∧
      bernoulliAverage p (fun x => if f x ≠ g x then 1 else 0) ≤
        4 * ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 := by
  let h : (ι → Bool) → ℝ := fun x =>
    ∑ S with S ⊆ J, biasedFourierCoeff p (fun y => bitVal ℝ (f y)) S * biasedChi p S x
  let g : (ι → Bool) → Bool := fun x => decide (1 / 2 ≤ h x)
  have hdep_h : DependsOn h (J : Set ι) := by
    intro x y hxy
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hxy i ((Finset.mem_filter.mp hS).2 hi)]
  have hdep_g : DependsOn g (J : Set ι) := by
    intro x y hxy
    simp only [g, hdep_h hxy]
  refine ⟨g, hdep_g, ?_⟩
  have hpt : ∀ x, (if f x ≠ g x then (1 : ℝ) else 0) ≤ 4 * (bitVal ℝ (f x) - h x) ^ 2 := by
    intro x
    by_cases hfg : f x = g x
    · simp only [hfg, ne_eq, not_true_eq_false, ite_false]
      positivity
    · simp only [hfg, ne_eq, not_false_eq_true, ite_true]
      simp only [g] at hfg
      cases hfx : f x
      · rw [hfx] at hfg
        have hge : 1 / 2 ≤ h x := by
          have : decide (1 / 2 ≤ h x) = true := by
            cases hd : decide (1 / 2 ≤ h x)
            · exact absurd hd.symm hfg
            · rfl
          exact of_decide_eq_true this
        simp only [bitVal, Bool.false_eq_true, ite_false]
        nlinarith
      · rw [hfx] at hfg
        have hlt : h x < 1 / 2 := by
          have : decide (1 / 2 ≤ h x) = false := by
            cases hd : decide (1 / 2 ≤ h x)
            · rfl
            · exact absurd hd.symm hfg
          exact not_le.mp (of_decide_eq_false this)
        simp only [bitVal, ite_true]
        nlinarith
  have hmono := bernoulliAverage_mono hp0.le hp1.le hpt
  rw [bernoulliAverage_const_mul] at hmono
  have herr : bernoulliAverage p (fun x => (bitVal ℝ (f x) - h x) ^ 2) =
      ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 := by
    rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp0 hp1]
    have hcoeff_h : ∀ T : Finset ι,
        biasedFourierCoeff p h T =
          if T ⊆ J then biasedFourierCoeff p (fun x => bitVal ℝ (f x)) T else 0 := by
      intro T
      unfold biasedFourierCoeff h
      have h1 : ∀ x, (∑ S with S ⊆ J,
          biasedFourierCoeff p (fun y => bitVal ℝ (f y)) S * biasedChi p S x) *
          biasedChi p T x =
          ∑ S with S ⊆ J, biasedFourierCoeff p (fun y => bitVal ℝ (f y)) S *
            (biasedChi p S x * biasedChi p T x) := by
        intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
      simp_rw [h1]
      rw [bernoulliAverage_sum]
      simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul hp0 hp1]
      by_cases hTJ : T ⊆ J
      · rw [ite_eq_left hTJ, Finset.sum_eq_single T]
        · simp [biasedFourierCoeff]
        · intro S _ hST; simp [hST]
        · intro hT; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTJ⟩) hT
      · rw [ite_eq_right hTJ]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hST : S ≠ T := fun h => hTJ (h ▸ (Finset.mem_filter.mp hS).2)
        simp [hST]
    have hcoeff_sub : ∀ T : Finset ι,
        biasedFourierCoeff p (fun x => bitVal ℝ (f x) - h x) T =
          if T ⊆ J then 0 else biasedFourierCoeff p (fun x => bitVal ℝ (f x)) T := by
      intro T
      have hlin : biasedFourierCoeff p (fun x => bitVal ℝ (f x) - h x) T =
          biasedFourierCoeff p (fun x => bitVal ℝ (f x)) T - biasedFourierCoeff p h T := by
        unfold biasedFourierCoeff
        have : (fun x => (bitVal ℝ (f x) - h x) * biasedChi p T x) =
            fun x => bitVal ℝ (f x) * biasedChi p T x - h x * biasedChi p T x :=
          funext fun x => sub_mul _ _ _
        rw [this, bernoulliAverage_sub]
      rw [hlin, hcoeff_h]
      split_ifs <;> ring
    simp_rw [hcoeff_sub]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset ι => T ⊆ J)]
    have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ⊆ J),
        (if T ⊆ J then (0 : ℝ) else biasedFourierCoeff p (fun x => bitVal ℝ (f x)) T) ^ 2 = 0 :=
      Finset.sum_eq_zero fun T hT => by simp [(Finset.mem_filter.mp hT).2]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun T hT => by simp [(Finset.mem_filter.mp hT).2]
  linarith

/-- Explicit base constant `C(q) = max 4 (exp 5 * (biasedHyperParam q)⁻¹ ^ 12)` in `p`-biased
Friedgut's Junta Theorem; bounded uniformly on every compact subinterval `[a, b] ⊆ (0, 1)`. -/
@[expose] noncomputable def biasedFriedgutConst (q : ℝ) : ℝ :=
  max 4 (Real.exp 5 * (biasedHyperParam q)⁻¹ ^ (12 : ℕ))

/-- `p`-biased Friedgut junta theorem with explicit base: for every bias `q ∈ (0, 1)`,
every finite coordinate set `ι`, every `f : (ι → Bool) → Bool`, and every `η > 0`, there exist a
set `J : Finset ι` and `g` depending only on `J` with `#J ≤ biasedFriedgutConst q ^ (as_q(f) / η)`
and `Pr_{x ~ μ_q}[f x ≠ g x] ≤ η`. -/
theorem biasedFriedgut_junta_explicit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : (ι → Bool) → Bool) {η : ℝ} (hη : 0 < η) :
    ∃ (J : Finset ι) (g : (ι → Bool) → Bool),
      (J.card : ℝ) ≤ biasedFriedgutConst q ^ (biasedAvgSens q f / η) ∧
      DependsOn g (J : Set ι) ∧
      bernoulliAverage q (fun x => if f x ≠ g x then 1 else 0) ≤ η := by
  set ρ := biasedHyperParam q
  have hρ0 : 0 < ρ := biasedHyperParam_pos hq0 hq1
  have hρ_le : ρ ≤ 1 / 3 := biasedHyperParam_le hq0 hq1
  have h1q : 0 < 1 - q := by linarith
  have hσ2_pos : 0 < q * (1 - q) := mul_pos hq0 h1q
  have hσ2_le : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  set B : ℝ := Real.exp 5 * (ρ⁻¹) ^ (12 : ℕ)
  set C : ℝ := biasedFriedgutConst q
  have hC1 : 1 ≤ C := le_trans (by norm_num) (le_max_left 4 B)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  set K := biasedAvgSens q f
  have hinf_nonneg : ∀ i, 0 ≤ biasedInfluence q i f := fun i => by
    unfold biasedInfluence bernoulliAverage
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (bernoulliWeight_pos hq0 hq1 x).le (by dsimp only; split_ifs <;> norm_num)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ => hinf_nonneg i
  -- Case 0: `1 ≤ η` — any constant `0`-junta has disagreement probability `≤ 1 ≤ η`.
  by_cases hη1 : 1 ≤ η
  · refine ⟨∅, fun _ => false, ?_, fun _ _ _ => rfl, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg hC_pos.le _
    · have hle1 : bernoulliAverage q (fun x => if f x ≠ false then (1 : ℝ) else 0) ≤ 1 := by
        simpa only [bernoulliAverage_const] using
          bernoulliAverage_mono hq0.le hq1.le (g := fun _ => (1 : ℝ))
            fun x => by split_ifs <;> norm_num
      exact hle1.trans hη1
  push Not at hη1
  -- Case 1: `4 * q * (1 - q) * K ≤ η` — a constant `0`-junta suffices!
  by_cases hsmall : 4 * (q * (1 - q)) * K ≤ η
  · obtain ⟨g, hdep, herr⟩ := exists_dependsOn_bernoulliAverage_ne_le_sum_not_subset hq0 hq1 f ∅
    refine ⟨∅, g, ?_, hdep, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg hC_pos.le _
    · have hsum_le : ∑ S with ¬ S ⊆ (∅ : Finset ι),
          biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
          ∑ S : Finset ι, (S.card : ℝ) *
            biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hne : S = ∅
        · subst hne; simp
        · have hsub : ¬ S ⊆ (∅ : Finset ι) := by simpa [Finset.subset_empty] using hne
          rw [ite_eq_left hsub]
          have hcard : 1 ≤ (S.card : ℝ) := by
            exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hne).card_pos
          nlinarith [sq_nonneg (biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S)]
      rw [sum_card_mul_biasedFourierCoeff_sq hq0 hq1 f] at hsum_le
      linarith
  · push Not at hsmall
    -- Now `η < 4 * q * (1 - q) * K ≤ K`, so `K / η > 1 / (4 q (1 - q)) ≥ 1`!
    have hK_pos : 0 < K := by nlinarith
    have hratio_ge : 1 ≤ K / η := by
      rw [one_le_div hη]; nlinarith
    -- Set degree cutoff `k = ⌈8 * q * (1 - q) * K / η⌉₊` (so `k ≥ 1` and `k ≤ 2 * K / η + 1`).
    set k : ℕ := Nat.ceil (8 * (q * (1 - q)) * K / η)
    have hk_ge : 8 * (q * (1 - q)) * K / η ≤ (k : ℝ) := Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ 8 * (q * (1 - q)) * K / η + 1 := by
      have hpos : 0 ≤ 8 * (q * (1 - q)) * K / η := by positivity
      exact (Nat.ceil_lt_add_one hpos).le
    have hk_le_three : (k : ℝ) ≤ 3 * (K / η) := by
      have hdiv : 8 * (q * (1 - q)) * K / η = 8 * (q * (1 - q)) * (K / η) := by ring
      rw [hdiv] at hk_le
      nlinarith [hσ2_le, hratio_ge, div_nonneg hK_pos.le hη.le]
    -- Set influence threshold `τ` so `√τ = η * ρ ^ (2 * k) / (8 * q * (1 - q) * K)`.
    set sτ : ℝ := η * ρ ^ (2 * k) / (8 * (q * (1 - q)) * K)
    have hsτ_pos : 0 < sτ := by positivity
    set τ : ℝ := sτ ^ 2
    have hτ_pos : 0 < τ := sq_pos_of_pos hsτ_pos
    let J : Finset ι := Finset.univ.filter fun i => τ ≤ biasedInfluence q i f
    -- 1. Bound `#J ≤ K / τ`.
    have hJ_card : (J.card : ℝ) ≤ K / τ := by
      have hsumJ : (J.card : ℝ) * τ ≤ ∑ i ∈ J, biasedInfluence q i f := by
        calc (J.card : ℝ) * τ = ∑ _i ∈ J, τ := by simp [Finset.sum_const]
          _ ≤ ∑ i ∈ J, biasedInfluence q i f :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      have hleK : ∑ i ∈ J, biasedInfluence q i f ≤ K :=
        Finset.sum_le_univ_sum_of_nonneg hinf_nonneg
      exact (le_div_iff₀ hτ_pos).mpr (hsumJ.trans hleK)
    -- 2. Bound Fourier weight above degree `k` by `η / 8`.
    have hhigh : ∑ S with k < S.card,
        biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤ η / 8 := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
      have hmul : (k : ℝ) * ∑ S with k < S.card,
          biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
          q * (1 - q) * K := by
        rw [Finset.mul_sum, ← sum_card_mul_biasedFourierCoeff_sq hq0 hq1 f, Finset.sum_filter]
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs with hgt
        · have hle : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hgt.le
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · positivity
      have h8 : 8 * (q * (1 - q) * K) ≤ (k : ℝ) * η := by
        have := (div_le_iff₀ hη).mp hk_ge; linarith
      nlinarith
    -- 3. Bound Fourier weight on `¬ S ⊆ J` and `S.card ≤ k` by `η / 8`.
    have hlow : ∑ S with ¬ S ⊆ J ∧ S.card ≤ k,
        biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤ η / 8 := by
      have h1 : ∑ S with ¬ S ⊆ J ∧ S.card ≤ k,
          biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
          ∑ i ∈ Jᶜ, ∑ S with i ∈ S ∧ S.card ≤ k,
            biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hcond : ¬ S ⊆ J ∧ S.card ≤ k
        · rw [ite_eq_left hcond]
          have hex : ∃ i ∈ Jᶜ, i ∈ S := by
            by_contra h
            push Not at h
            exact hcond.1 fun i hi => by
              by_contra hni
              exact h i (Finset.mem_compl.mpr hni) hi
          obtain ⟨i₀, hi₀c, hi₀S⟩ := hex
          have hterm := Finset.single_le_sum
            (f := fun i => if i ∈ S ∧ S.card ≤ k then
              biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 else 0)
            (fun i _ => by split_ifs <;> positivity) hi₀c
          simpa [hi₀S, hcond.2] using hterm
        · rw [ite_eq_right hcond]
          exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have h2 : ∀ i ∈ Jᶜ,
          ∑ S with i ∈ S ∧ S.card ≤ k,
            biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
          ρ⁻¹ ^ (2 * k) * (q * (1 - q) * (sτ * biasedInfluence q i f)) := by
        intro i hi
        have hlt : biasedInfluence q i f < τ := by
          have := (Finset.mem_compl.mp hi)
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          exact this
        have hinf_nn : 0 ≤ biasedInfluence q i f := hinf_nonneg i
        have hmul_pow : ∑ S with i ∈ S ∧ S.card ≤ k,
            biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
            ρ⁻¹ ^ (2 * k) * ∑ S with i ∈ S,
              ρ ^ (2 * (S.card - 1)) *
                biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (s := Finset.univ.filter fun S : Finset ι => i ∈ S ∧ S.card ≤ k)
            (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩)
            (fun S _ _ => by positivity)).trans' ?_
          refine Finset.sum_le_sum fun S hS => ?_
          have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2.2
          have hle_exp : 2 * (S.card - 1) ≤ 2 * k := by omega
          have hρ_le1 : ρ ≤ 1 := by linarith
          have hpow_ge : ρ ^ (2 * k) ≤ ρ ^ (2 * (S.card - 1)) :=
            pow_le_pow_of_le_one hρ0.le hρ_le1 hle_exp
          have hone : 1 ≤ ρ⁻¹ ^ (2 * k) * ρ ^ (2 * (S.card - 1)) := by
            have hinv : ρ⁻¹ ^ (2 * k) * ρ ^ (2 * k) = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow]
            calc (1 : ℝ) = ρ⁻¹ ^ (2 * k) * ρ ^ (2 * k) := hinv.symm
              _ ≤ ρ⁻¹ ^ (2 * k) * ρ ^ (2 * (S.card - 1)) :=
                mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          nlinarith [sq_nonneg (biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S)]
        have hkkl := sum_biasedFourierCoeff_sq_weighted_le hq0 hq1 f i
        have h32 : biasedInfluence q i f ^ ((3 : ℝ) / 2) ≤ sτ * biasedInfluence q i f := by
          have hsplit : biasedInfluence q i f ^ ((3 : ℝ) / 2) =
              Real.sqrt (biasedInfluence q i f) * biasedInfluence q i f := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hinf_nn (by norm_num)]
            norm_num
          rw [hsplit]
          have hsq_le : Real.sqrt (biasedInfluence q i f) ≤ sτ := by
            rw [← Real.sqrt_sq hsτ_pos.le]
            exact Real.sqrt_le_sqrt hlt.le
          exact mul_le_mul_of_nonneg_right hsq_le hinf_nn
        exact hmul_pow.trans (mul_le_mul_of_nonneg_left
          (hkkl.trans (mul_le_mul_of_nonneg_left h32 hσ2_pos.le)) (by positivity))
      have h3 : ∑ i ∈ Jᶜ, ∑ S with i ∈ S ∧ S.card ≤ k,
          biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
          ρ⁻¹ ^ (2 * k) * (q * (1 - q) * (sτ * K)) := by
        calc _ ≤ ∑ i ∈ Jᶜ, ρ⁻¹ ^ (2 * k) * (q * (1 - q) * (sτ * biasedInfluence q i f)) :=
              Finset.sum_le_sum h2
          _ = ρ⁻¹ ^ (2 * k) * (q * (1 - q) * (sτ * ∑ i ∈ Jᶜ, biasedInfluence q i f)) := by
              simp_rw [← Finset.mul_sum]
          _ ≤ ρ⁻¹ ^ (2 * k) * (q * (1 - q) * (sτ * K)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ?_ hsτ_pos.le) hσ2_pos.le) (by positivity)
              exact Finset.sum_le_univ_sum_of_nonneg hinf_nonneg
      have h4 : ρ⁻¹ ^ (2 * k) * (q * (1 - q) * (sτ * K)) = η / 8 := by
        have hinv : ρ⁻¹ ^ (2 * k) * ρ ^ (2 * k) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow]
        simp only [sτ]
        have h8 : (8 : ℝ) * (q * (1 - q)) * K ≠ 0 := by positivity
        field_simp [hσ2_pos.ne', hK_pos.ne', h8]
        rw [one_div]
        exact hinv
      exact (h1.trans h3).trans h4.le
    -- 4. Combine high + low weights and round to a `J`-junta.
    obtain ⟨g, hdep, herr⟩ := exists_dependsOn_bernoulliAverage_ne_le_sum_not_subset hq0 hq1 f J
    have htotal : ∑ S with ¬ S ⊆ J,
        biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤ η / 4 := by
      have hsplit : ∑ S with ¬ S ⊆ J,
          biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2 ≤
          (∑ S with ¬ S ⊆ J ∧ S.card ≤ k,
            biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2) +
          (∑ S with k < S.card,
            biasedFourierCoeff q (fun x => bitVal ℝ (f x)) S ^ 2) := by
        simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases h1 : ¬ S ⊆ J <;> by_cases h2 : S.card ≤ k
        · have h3 : ¬ k < S.card := not_lt.mpr h2
          simp [h1, h2, h3]
        · have h3 : k < S.card := not_le.mp h2
          simp [h1, h2, h3]
        · have h3 : ¬ k < S.card := not_lt.mpr h2
          simp [h1, h2, h3]
        · have h3 : k < S.card := not_le.mp h2
          simp only [h1, h2, h3, ite_true, ite_false, and_false, zero_add]
          positivity
      linarith
    -- 5. Verify `K / τ ≤ C ^ (K / η)`.
    have hcard_bound : K / τ ≤ C ^ (K / η) := by
      set R := K / η
      have hR_ge : 1 ≤ R := hratio_ge
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
      have hK_lt_R : K ≤ R := by
        have : K = R * η := by simp only [R]; field_simp [hη.ne']
        nlinarith
      have hKt_eq : K / τ = 64 * (q * (1 - q)) ^ 2 * (R ^ 2 * K) * (ρ⁻¹) ^ (4 * k) := by
        have hρ2k : ρ ^ (2 * k) ≠ 0 := pow_ne_zero _ hρ0.ne'
        have h4k : (ρ⁻¹) ^ (4 * k) = ((ρ ^ (2 * k)) ^ 2)⁻¹ := by
          rw [inv_pow, ← pow_mul, show 2 * k * 2 = 4 * k by omega]
        simp only [τ, sτ, R, h4k]
        field_simp [hη.ne', hρ2k, hσ2_pos.ne', hK_pos.ne']
        ring
      have h64 : 64 * (q * (1 - q)) ^ 2 ≤ 4 := by nlinarith
      have hR2K : R ^ 2 * K ≤ R ^ 3 := by
        have : R ^ 3 = R ^ 2 * R := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hK_lt_R (sq_nonneg R)
      have h4R3 : 4 * R ^ 3 ≤ Real.exp (5 * R) := by
        have h4le : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (Real.exp_nonneg _)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have hRle : R ≤ Real.exp R := by
          have := Real.add_one_le_exp R; linarith
        have hR3 : R ^ 3 ≤ Real.exp (3 * R) := by
          calc R ^ 3 ≤ (Real.exp R) ^ 3 := pow_le_pow_left₀ hR_pos.le hRle 3
            _ = Real.exp (3 * R) := by rw [← Real.exp_nat_mul]; norm_num
        calc 4 * R ^ 3 ≤ Real.exp 2 * Real.exp (3 * R) :=
              mul_le_mul h4le hR3 (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (2 + 3 * R) := (Real.exp_add 2 (3 * R)).symm
          _ ≤ Real.exp (5 * R) := Real.exp_le_exp.mpr (by linarith)
      have hρinv_ge1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).mpr (by linarith)
      have hpow_le : (ρ⁻¹) ^ (4 * k) ≤ ((ρ⁻¹) ^ (12 : ℕ)) ^ R := by
        have h4k_le : ((4 * k : ℕ) : ℝ) ≤ 12 * R := by
          push_cast; linarith
        calc (ρ⁻¹) ^ (4 * k) = (ρ⁻¹) ^ ((4 * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (ρ⁻¹) ^ (12 * R) := Real.rpow_le_rpow_of_exponent_le hρinv_ge1 h4k_le
          _ = ((ρ⁻¹) ^ (12 : ℕ)) ^ R := by
              rw [← Real.rpow_natCast (ρ⁻¹) 12, ← Real.rpow_mul (by positivity)]
              norm_num
      have hexp_eq : Real.exp (5 * R) = (Real.exp 5) ^ R := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 5), Real.log_exp]
      have hBC : B ≤ C := le_max_right 4 B
      calc K / τ = (64 * (q * (1 - q)) ^ 2) * (R ^ 2 * K) * (ρ⁻¹) ^ (4 * k) := hKt_eq
        _ ≤ 4 * R ^ 3 * ((ρ⁻¹) ^ (12 : ℕ)) ^ R := by
            have h12 : 64 * (q * (1 - q)) ^ 2 * (R ^ 2 * K) ≤ 4 * R ^ 3 :=
              mul_le_mul h64 hR2K (by positivity) (by norm_num)
            exact mul_le_mul h12 hpow_le (by positivity) (by positivity)
        _ ≤ (Real.exp 5) ^ R * ((ρ⁻¹) ^ (12 : ℕ)) ^ R := by
            rw [← hexp_eq]
            exact mul_le_mul_of_nonneg_right h4R3 (by positivity)
        _ = B ^ R := by
            rw [← Real.mul_rpow (Real.exp_nonneg 5) (by positivity)]
        _ ≤ C ^ R := Real.rpow_le_rpow (by positivity) hBC hR_pos.le
    exact ⟨J, g, hJ_card.trans hcard_bound, hdep, by linarith⟩

/-- Existential form of the `p`-biased Friedgut junta theorem. -/
theorem biasedFriedgut_junta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) {η : ℝ}, 0 < η →
        ∃ (J : Finset ι) (g : (ι → Bool) → Bool),
          (J.card : ℝ) ≤ C ^ (biasedAvgSens q f / η) ∧
          DependsOn g (J : Set ι) ∧
          bernoulliAverage q (fun x => if f x ≠ g x then 1 else 0) ≤ η :=
  ⟨biasedFriedgutConst q, le_trans (by norm_num) (le_max_left 4 _),
    fun {_} _ _ f {_} hη => biasedFriedgut_junta_explicit hq0 hq1 f hη⟩

end BiasedFourier

end CslibFrontier.Foundations.BooleanAnalysis
