module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Biased Fourier Analysis, Hypercontractivity, and Friedgut's Junta Theorem

This module develops `p`-biased Fourier analysis on the Boolean hypercube `{0, 1}^n` under the
product Bernoulli measure `μ_p` (`0 < p < 1`), together with `p`-biased `(2, 4, ρ)`
Bonami–Beckner hypercontractivity and a monotonicity-preserving `p`-biased Friedgut Junta Theorem.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.biasedChiSingle`,
  `CslibFrontier.Foundations.BooleanAnalysis.biasedChi`: orthonormal `p`-biased Fourier characters.
* `CslibFrontier.Foundations.BooleanAnalysis.biasedInner`,
  `CslibFrontier.Foundations.BooleanAnalysis.biasedFourierCoeff`: `L²(μ_p)` inner product and
  `p`-biased Fourier coefficients.
* `CslibFrontier.Foundations.BooleanAnalysis.biasedInfluence`,
  `CslibFrontier.Foundations.BooleanAnalysis.biasedTotalInfluence`: coordinate and total
  `p`-biased influences.
* `CslibFrontier.Foundations.BooleanAnalysis.biasedNoiseOp`: the `p`-biased Bonami–Beckner
  noise operator.

## Main results

* `biasedInner_biasedChi`, `eq_sum_biasedFourierCoeff_mul_biasedChi`, `biased_plancherel`,
  `biased_parseval`: orthonormality, Fourier expansion, Plancherel, and Parseval identities for
  the `p`-biased Fourier basis.
* `biasedInfluence_eq_sum_fourierCoeff_sq`, `biasedTotalInfluence_eq_sum_card_fourierCoeff_sq`:
  spectral formulas for `p`-biased coordinate and total influences.
* `biasedNoiseOp_eq_sum_fourier`, `biasedFourierCoeff_biasedNoiseOp`: spectral action of the
  `p`-biased noise operator.
* `unate_total_influence_le_sqrt`, `monotone_total_influence_le_sqrt`: total `p`-biased influence
  bound `I^{(p)}[f] ≤ √(n / (p (1 - p)))` for unate and monotone Boolean functions.
* `biased_bonami_beckner_2_4`: `p`-biased `(2, 4, ρ)` Bonami–Beckner hypercontractivity.
* `biased_friedgut_junta`: `p`-biased Friedgut Junta Theorem preserving monotonicity under
  conditional-expectation rounding.
-/

public section

open scoped BigOperators
open Finset Cslib.BitString

namespace CslibFrontier.Foundations.BooleanAnalysis

/-! ### `p`-Biased Fourier Basis and Parseval Identity -/

/-- The `0`/`1` real-valued indicator of a Boolean function. -/
@[expose] def boolIndicator {ι : Type*} (f : (ι → Bool) → Bool) : (ι → Bool) → ℝ :=
  fun x => bitVal ℝ (f x)

/-- The `p`-biased singleton character `χ_i^{(p)}(b) = (b - p) / √(p (1 - p))`. -/
@[expose] noncomputable def biasedChiSingle (p : ℝ) (b : Bool) : ℝ :=
  (bitVal ℝ b - p) / Real.sqrt (p * (1 - p))

/-- The `p`-biased Fourier character `χ_S^{(p)}(x) = ∏_{i ∈ S} χ_i^{(p)}(x_i)`. -/
@[expose] noncomputable def biasedChi {ι : Type*} (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedChiSingle p (x i)

/-- The inner product on `L²({0, 1}^ι, μ_p)`. -/
@[expose] def biasedInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f g : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage p fun x => f x * g x

/-- The `p`-biased Fourier coefficient `f̂^{(p)}(S) = ⟨f, χ_S^{(p)}⟩_{μ_p}`. -/
@[expose] noncomputable def biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  biasedInner p f (biasedChi p S)

/-- Discrete coordinate derivative `D_i f(x) = f(x[i := true]) - f(x[i := false])`. -/
@[expose] def coordDeriv {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι)
    (x : ι → Bool) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

/-- Coordinate `p`-biased influence `Inf_i^{(p)}[f] = E_{μ_p}[(D_i f)^2]`. -/
@[expose] def biasedInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  bernoulliAverage p fun x => coordDeriv f i x ^ 2

/-- Total `p`-biased influence `I^{(p)}[f] = ∑_i Inf_i^{(p)}[f]`. -/
@[expose] def biasedTotalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, biasedInfluence p f i

/-- Single-bit transition weight of the `(p, 1 - δ)`-noisy channel. -/
@[expose] def noisyBitWeight (p δ : ℝ) (a b : Bool) : ℝ :=
  (if b = a then 1 - δ else 0) + δ * (if b = true then p else 1 - p)

/-- Product transition weight of the `(p, 1 - δ)`-noisy channel on `{0, 1}^ι`. -/
@[expose] def noisyWeight {ι : Type*} [Fintype ι] (p δ : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i : ι, noisyBitWeight p δ (x i) (y i)

/-- The `p`-biased noise operator `T_{1 - δ}^{(p)} f(x) = ∑_y N_{1 - δ}^{(p)}(x)(y) f(y)`. -/
@[expose] def biasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y : ι → Bool, noisyWeight p δ x y * f y

private theorem bernoulliWeight_nonneg' {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) : 0 ≤ bernoulliWeight p x :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

private theorem biasedChiSingle_true (p : ℝ) :
    biasedChiSingle p true = (1 - p) / Real.sqrt (p * (1 - p)) := by
  simp [biasedChiSingle, bitVal]

private theorem biasedChiSingle_false (p : ℝ) :
    biasedChiSingle p false = -p / Real.sqrt (p * (1 - p)) := by
  simp [biasedChiSingle, bitVal]

private theorem biasedChiSingle_expect {p : ℝ} :
    (1 - p) * biasedChiSingle p false + p * biasedChiSingle p true = 0 := by
  simp only [biasedChiSingle, bitVal_false, bitVal_true]
  ring

private theorem biasedChiSingle_sq_expect {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedChiSingle p false ^ 2 + p * biasedChiSingle p true ^ 2 = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  simp only [biasedChiSingle, bitVal_false, bitVal_true, div_pow, hsq]
  field_simp [hpos.ne']
  ring

private theorem mul_biasedChiSingle_true {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * biasedChiSingle p true = Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedChiSingle_true]
  field_simp [hs.ne']
  rw [Real.sq_sqrt (mul_pos hp0 h1p).le]

private theorem mul_biasedChiSingle_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedChiSingle p false = -Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedChiSingle_false]
  field_simp [hs.ne']
  rw [Real.sq_sqrt (mul_pos hp0 h1p).le]

private theorem biasedChiSingle_true_mul_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    biasedChiSingle p true * Real.sqrt (p * (1 - p)) = 1 - p := by
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1))
  rw [biasedChiSingle_true, div_mul_cancel₀ _ hs.ne']

private theorem biasedChiSingle_false_mul_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    biasedChiSingle p false * Real.sqrt (p * (1 - p)) = -p := by
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1))
  rw [biasedChiSingle_false, div_mul_cancel₀ _ hs.ne']

/-- Orthonormality of the `p`-biased Fourier characters. -/
theorem biasedInner_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    biasedInner p (biasedChi p S) (biasedChi p T) = if S = T then 1 else 0 := by
  let g : ι → Bool → ℝ := fun i b =>
    (if i ∈ S then biasedChiSingle p b else 1) * (if i ∈ T then biasedChiSingle p b else 1)
  have h : (fun x => biasedChi p S x * biasedChi p T x) = fun x => ∏ i : ι, g i (x i) := by
    funext x
    rw [Finset.prod_mul_distrib]
    simp [biasedChi, Finset.prod_ite_mem]
  rw [biasedInner, h, bernoulliAverage_prod p g]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [g, hi, ↓reduceIte, ← sq]
      exact biasedChiSingle_sq_expect hp0 hp1
    · simp [g, hi]
  · simp only [hST, ↓reduceIte]
    have hne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hST (symmDiff_eq_bot.1 h0)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [Finset.mem_symmDiff] at hi
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩ <;>
      simp [g, hiS, hiT, biasedChiSingle_expect]

/-- Pointwise completeness of the `p`-biased Fourier characters. -/
theorem sum_biasedChi_mul_biasedChi {ι : Type*} [Fintype ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : ι → Bool) :
    ∑ S : Finset ι, biasedChi p S x * biasedChi p S y =
      if x = y then (bernoulliWeight p x)⁻¹ else 0 := by
  classical
  have hprod : ∑ S : Finset ι, biasedChi p S x * biasedChi p S y =
      ∏ i : ι, (biasedChiSingle p (x i) * biasedChiSingle p (y i) + 1) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [biasedChi, Finset.prod_mul_distrib]
  rw [hprod]
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
    Real.mul_self_sqrt hpos.le
  have hsingle (a b : Bool) :
      biasedChiSingle p a * biasedChiSingle p b + 1 =
        if a = b then (if a = true then p else 1 - p)⁻¹ else 0 := by
    simp only [biasedChiSingle, div_mul_div_comm, hsq]
    have hp0' : p ≠ 0 := hp0.ne'
    have hp1' : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
    cases a <;> cases b <;> simp [bitVal] <;> field_simp [hp0', hp1'] <;> ring
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, bernoulliWeight]
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hsingle]
  · simp only [hxy, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [hsingle, hi]

/-- The `p`-biased Fourier expansion `f(x) = ∑_S f̂^{(p)}(S) χ_S^{(p)}(x)`. -/
theorem eq_sum_biasedFourierCoeff_mul_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S x := by
  simp only [biasedFourierCoeff, biasedInner, bernoulliAverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (y : ι → Bool) :
      ∑ S : Finset ι, bernoulliWeight p y * (f y * biasedChi p S y) * biasedChi p S x =
        bernoulliWeight p y * f y * ∑ S : Finset ι, biasedChi p S y * biasedChi p S x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hterm, sum_biasedChi_mul_biasedChi hp0 hp1]
  rw [Finset.sum_eq_single x]
  · have hpos := (bernoulliWeight_pos (ι := ι) hp0 hp1 x).ne'
    simp [mul_assoc, mul_left_comm, hpos]
  · intro y _ hyx; simp [hyx]
  · intro hx; exact (hx (mem_univ x)).elim

/-- The `p`-biased Plancherel identity `⟨f, g⟩_{μ_p} = ∑_S f̂^{(p)}(S) ĝ^{(p)}(S)`. -/
theorem biased_plancherel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f g : (ι → Bool) → ℝ) :
    biasedInner p f g = ∑ S : Finset ι, biasedFourierCoeff p f S * biasedFourierCoeff p g S := by
  have h : (fun x => f x * g x) =
      fun x => ∑ S : Finset ι, biasedFourierCoeff p f S * (g x * biasedChi p S x) := by
    funext x
    conv_lhs => rw [eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [biasedInner, h, bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [bernoulliAverage_const_mul]
  rfl

/-- The `p`-biased Parseval identity `E_{μ_p}[f^2] = ∑_S f̂^{(p)}(S)^2`. -/
theorem biased_parseval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x ^ 2) = ∑ S : Finset ι, biasedFourierCoeff p f S ^ 2 := by
  simpa only [biasedInner, sq] using biased_plancherel hp0 hp1 f f

/-- Spectral action of the `p`-biased noise operator on Fourier characters. -/
theorem biasedNoiseOp_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedNoiseOp p δ (biasedChi p S) x = (1 - δ) ^ S.card * biasedChi p S x := by
  let g : ι → Bool → ℝ := fun i b =>
    noisyBitWeight p δ (x i) b * (if i ∈ S then biasedChiSingle p b else 1)
  have h : (fun y => noisyWeight p δ x y * biasedChi p S y) =
      fun y => ∏ i : ι, g i (y i) := by
    funext y
    rw [Finset.prod_mul_distrib]
    simp [noisyWeight, biasedChi, Finset.prod_ite_mem]
  rw [biasedNoiseOp, h, ← Fintype.prod_sum]
  have hfac (i : ι) :
      ∑ b : Bool, g i b = if i ∈ S then (1 - δ) * biasedChiSingle p (x i) else 1 := by
    by_cases hi : i ∈ S
    · simp only [g, hi, ↓reduceIte, Fintype.sum_bool, noisyBitWeight]
      have h0 := biasedChiSingle_expect (p := p)
      cases x i <;> simp <;> linear_combination δ * h0
    · simp only [g, hi, ↓reduceIte, mul_one, Fintype.sum_bool, noisyBitWeight]
      cases x i <;> simp <;> ring
  simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
    Finset.prod_const, biasedChi]

/-- Spectral expansion `T_{1 - δ}^{(p)} f = ∑_S (1 - δ)^{|S|} f̂^{(p)}(S) χ_S^{(p)}`. -/
theorem biasedNoiseOp_eq_sum_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p δ f x =
      ∑ S : Finset ι, (1 - δ) ^ S.card * biasedFourierCoeff p f S * biasedChi p S x := by
  have hf : f = fun y => ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S y :=
    funext (eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f)
  conv_lhs => rw [hf]
  have hsum : biasedNoiseOp p δ
        (fun y => ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S y) x =
      ∑ S : Finset ι,
        biasedNoiseOp p δ (fun y => biasedFourierCoeff p f S * biasedChi p S y) x := by
    simp only [biasedNoiseOp, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmul : biasedNoiseOp p δ (fun y => biasedFourierCoeff p f S * biasedChi p S y) x =
      biasedFourierCoeff p f S * biasedNoiseOp p δ (biasedChi p S) x := by
    simp only [biasedNoiseOp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hmul, biasedNoiseOp_biasedChi]; ring

/-- Fourier coefficients of the noisy function `T_{1 - δ}^{(p)} f`. -/
theorem biasedFourierCoeff_biasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (biasedNoiseOp p δ f) S =
      (1 - δ) ^ S.card * biasedFourierCoeff p f S := by
  have h1 : biasedNoiseOp p δ f =
      fun x => ∑ T : Finset ι, (1 - δ) ^ T.card * biasedFourierCoeff p f T *
        biasedChi p T x := funext (biasedNoiseOp_eq_sum_fourier hp0 hp1 δ f)
  rw [h1, biasedFourierCoeff, biasedInner]
  simp_rw [Finset.sum_mul]
  rw [bernoulliAverage_sum]
  have hterm (T : Finset ι) :
      bernoulliAverage p (fun x =>
          (1 - δ) ^ T.card * biasedFourierCoeff p f T * biasedChi p T x * biasedChi p S x) =
        if T = S then (1 - δ) ^ T.card * biasedFourierCoeff p f T else 0 := by
    have hpull : bernoulliAverage p (fun x =>
          (1 - δ) ^ T.card * biasedFourierCoeff p f T * biasedChi p T x * biasedChi p S x) =
        ((1 - δ) ^ T.card * biasedFourierCoeff p f T) *
          biasedInner p (biasedChi p T) (biasedChi p S) := by
      simp only [biasedInner, bernoulliAverage, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, biasedInner_biasedChi hp0 hp1]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun T _ => hterm T]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact (h (mem_univ S)).elim

/-! ### Coordinate Derivatives, Influences, and Unate Total Influence Bound -/

private theorem bernoulliAverage_update_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (g : (ι → Bool) → ℝ) (i : ι) :
    bernoulliAverage p g =
      bernoulliAverage p (fun x =>
        p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) := by
  simp only [bernoulliAverage]
  have hw (x : ι → Bool) :
      (1 - p) * bernoulliWeight p (Function.update x i true) =
        p * bernoulliWeight p (Function.update x i false) := by
    have hR (b : Bool) :
        ∏ j ∈ Finset.univ.erase i, (if Function.update x i b j = true then p else 1 - p) =
          ∏ j ∈ Finset.univ.erase i, (if x j = true then p else 1 - p) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [bernoulliWeight, bernoulliWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hR, hR]
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; ring
  have hsplit (h : (ι → Bool) → ℝ) :
      2 * ∑ x : ι → Bool, h x =
        ∑ x : ι → Bool, (h (Function.update x i true) + h (Function.update x i false)) := by
    have h1 := sum_update_false_add_update_true i h
    have hcomm : ∑ x : ι → Bool, (h (Function.update x i false) + h (Function.update x i true)) =
        ∑ x : ι → Bool, (h (Function.update x i true) + h (Function.update x i false)) :=
      Finset.sum_congr rfl fun x _ => add_comm _ _
    linarith
  have h1 := hsplit (fun x => bernoulliWeight p x * g x)
  have h2 := hsplit (fun x => bernoulliWeight p x *
    (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)))
  have hpt (x : ι → Bool) :
      bernoulliWeight p (Function.update x i true) * g (Function.update x i true) +
        bernoulliWeight p (Function.update x i false) * g (Function.update x i false) =
      bernoulliWeight p (Function.update x i true) *
          (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) +
        bernoulliWeight p (Function.update x i false) *
          (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) := by
    linear_combination (g (Function.update x i true) - g (Function.update x i false)) * hw x
  have hsum : ∑ x : ι → Bool,
        (bernoulliWeight p (Function.update x i true) * g (Function.update x i true) +
          bernoulliWeight p (Function.update x i false) * g (Function.update x i false)) =
      ∑ x : ι → Bool,
        (bernoulliWeight p (Function.update x i true) *
            (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) +
          bernoulliWeight p (Function.update x i false) *
            (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false))) :=
    Finset.sum_congr rfl fun x _ => hpt x
  simp only [Function.update_idem] at h2
  linarith

/-- Nonnegativity of `p`-biased coordinate influence for `p ∈ [0, 1]`. -/
theorem biasedInfluence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) (i : ι) :
    0 ≤ biasedInfluence p f i :=
  Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg' hp0 hp1 x) (sq_nonneg _)

/-- Fourier coefficients of the discrete coordinate derivative `D_i f`. -/
theorem biasedFourierCoeff_coordDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (i : ι) (S : Finset ι) :
    (i ∈ S → biasedFourierCoeff p (coordDeriv f i) S = 0) ∧
    (i ∉ S → biasedFourierCoeff p f (insert i S) =
      Real.sqrt (p * (1 - p)) * biasedFourierCoeff p (coordDeriv f i) S) := by
  have hpt := mul_biasedChiSingle_true hp0 hp1
  have hpf := mul_biasedChiSingle_false hp0 hp1
  constructor
  · intro hi
    rw [biasedFourierCoeff, biasedInner, bernoulliAverage_update_split p _ i]
    have hchi (x : ι → Bool) (b : Bool) :
        biasedChi p S (Function.update x i b) =
          biasedChiSingle p b * biasedChi p (S.erase i) x := by
      rw [biasedChi, ← Finset.mul_prod_erase _ _ hi, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hupd (x : ι → Bool) (b : Bool) :
        coordDeriv f i (Function.update x i b) = coordDeriv f i x := by simp [coordDeriv]
    simp only [hupd, hchi, bernoulliAverage]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : p * (coordDeriv f i x * (biasedChiSingle p true * biasedChi p (S.erase i) x)) +
        (1 - p) * (coordDeriv f i x * (biasedChiSingle p false * biasedChi p (S.erase i) x)) =
        0 := by
      linear_combination coordDeriv f i x * biasedChi p (S.erase i) x * (hpt + hpf)
    rw [h0, mul_zero]
  · intro hi
    rw [biasedFourierCoeff, biasedInner, bernoulliAverage_update_split p _ i]
    have hchi (x : ι → Bool) (b : Bool) :
        biasedChi p (insert i S) (Function.update x i b) =
          biasedChiSingle p b * biasedChi p S x := by
      rw [biasedChi, Finset.prod_insert hi, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
    simp only [hchi, biasedFourierCoeff, biasedInner, bernoulliAverage, Finset.mul_sum, coordDeriv]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p * (f (Function.update x i true) * (biasedChiSingle p true * biasedChi p S x)) +
        (1 - p) * (f (Function.update x i false) * (biasedChiSingle p false * biasedChi p S x)) =
        Real.sqrt (p * (1 - p)) *
          ((f (Function.update x i true) - f (Function.update x i false)) * biasedChi p S x) := by
      linear_combination (f (Function.update x i true) * biasedChi p S x) * hpt +
        (f (Function.update x i false) * biasedChi p S x) * hpf
    rw [h1]; ring

/-- Spectral formula for `p`-biased coordinate influence:
`Inf_i^{(p)}[f] = (p (1 - p))⁻¹ ∑_{S ∋ i} f̂^{(p)}(S)^2`. -/
theorem biasedInfluence_eq_sum_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence p f i =
      (p * (1 - p))⁻¹ * ∑ S with i ∈ S, biasedFourierCoeff p f S ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  rw [biasedInfluence, biased_parseval hp0 hp1]
  have h1 : ∑ T : Finset ι, biasedFourierCoeff p (coordDeriv f i) T ^ 2 =
      ∑ T with i ∉ T, biasedFourierCoeff p (coordDeriv f i) T ^ 2 := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun T hT => ?_)
      (fun _ _ => rfl)
    have hiT : i ∈ T := by
      have := (Finset.mem_sdiff.1 hT).2
      simpa [Finset.mem_filter] using this
    rw [(biasedFourierCoeff_coordDeriv hp0 hp1 f i T).1 hiT, zero_pow two_ne_zero]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
  · intro T₁ h1 T₂ h2 heq
    have hi1 : i ∉ T₁ := (Finset.mem_filter.1 h1).2
    have hi2 : i ∉ T₂ := (Finset.mem_filter.1 h2).2
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
  · intro S hS
    have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
    exact ⟨S.erase i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase hiS⟩
  · intro T hT
    have hiT : i ∉ T := (Finset.mem_filter.1 hT).2
    rw [(biasedFourierCoeff_coordDeriv hp0 hp1 f i T).2 hiT, mul_pow,
      Real.sq_sqrt (mul_pos hp0 h1p).le]
    field_simp [(mul_pos hp0 h1p).ne']

/-- Spectral formula for `p`-biased total influence:
`I^{(p)}[f] = (p (1 - p))⁻¹ ∑_S |S| f̂^{(p)}(S)^2`. -/
theorem biasedTotalInfluence_eq_sum_card_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    biasedTotalInfluence p f =
      (p * (1 - p))⁻¹ * ∑ S : Finset ι, (S.card : ℝ) * biasedFourierCoeff p f S ^ 2 := by
  simp only [biasedTotalInfluence, biasedInfluence_eq_sum_fourierCoeff_sq hp0 hp1,
    ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- For a unate Boolean function `f`, `Inf_i^{(p)}[f] = |f̂^{(p)}({i})| / √(p (1 - p))`. -/
theorem biasedInfluence_eq_abs_fourier_singleton_of_unate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → Bool} (hf : IsUnate f) (i : ι) :
    biasedInfluence p (boolIndicator f) i =
      |biasedFourierCoeff p (boolIndicator f) {i}| / Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  have hsing : biasedFourierCoeff p (boolIndicator f) {i} =
      Real.sqrt (p * (1 - p)) * bernoulliAverage p (coordDeriv (boolIndicator f) i) := by
    have h := (biasedFourierCoeff_coordDeriv hp0 hp1 (boolIndicator f) i ∅).2
      (Finset.notMem_empty i)
    simpa [biasedFourierCoeff, biasedInner, biasedChi] using h
  rw [hsing, abs_mul, abs_of_pos hs, mul_div_cancel_left₀ _ hs.ne', biasedInfluence]
  rcases hf i with hinc | hdec
  · have hnonneg (x : ι → Bool) : 0 ≤ coordDeriv (boolIndicator f) i x := by
      have hle := hinc x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolIndicator, bitVal, h0, h1] at hle ⊢
      · norm_num
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
    have hsq_eq (x : ι → Bool) :
        coordDeriv (boolIndicator f) i x ^ 2 = coordDeriv (boolIndicator f) i x := by
      have hle := hinc x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolIndicator, bitVal, h0, h1] at hle ⊢
      · norm_num
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
    have havg_nn : 0 ≤ bernoulliAverage p (coordDeriv (boolIndicator f) i) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le x) (hnonneg x)
    rw [abs_of_nonneg havg_nn]
    simp only [bernoulliAverage]
    exact Finset.sum_congr rfl fun x _ => by rw [hsq_eq x]
  · have hnonpos (x : ι → Bool) : coordDeriv (boolIndicator f) i x ≤ 0 := by
      have hle := hdec x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolIndicator, bitVal, h0, h1] at hle ⊢
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
      · norm_num
    have hsq_eq (x : ι → Bool) :
        coordDeriv (boolIndicator f) i x ^ 2 = -coordDeriv (boolIndicator f) i x := by
      have hle := hdec x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolIndicator, bitVal, h0, h1] at hle ⊢
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
      · norm_num
    have havg_np : bernoulliAverage p (coordDeriv (boolIndicator f) i) ≤ 0 :=
      Finset.sum_nonpos fun x _ =>
        mul_nonpos_of_nonneg_of_nonpos (bernoulliWeight_nonneg' hp0.le hp1.le x) (hnonpos x)
    rw [abs_of_nonpos havg_np]
    simp only [bernoulliAverage, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_neg, ← hsq_eq x]

/-- Total `p`-biased influence bound for unate Boolean functions:
`I^{(p)}[f] ≤ √(n / (p (1 - p)))`. -/
theorem unate_total_influence_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → Bool} (hf : IsUnate f) :
    biasedTotalInfluence p (boolIndicator f) ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (p * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedTotalInfluence]
  have hrew : ∑ i : ι, biasedInfluence p (boolIndicator f) i =
      (∑ i : ι, |biasedFourierCoeff p (boolIndicator f) {i}|) / Real.sqrt (p * (1 - p)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ =>
      biasedInfluence_eq_abs_fourier_singleton_of_unate hp0 hp1 hf i
  rw [hrew, Real.sqrt_div (Nat.cast_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |biasedFourierCoeff p (boolIndicator f) {i}|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hsum_sq : ∑ i : ι, biasedFourierCoeff p (boolIndicator f) {i} ^ 2 ≤ 1 := by
    have hsub : ∑ i : ι, biasedFourierCoeff p (boolIndicator f) {i} ^ 2 ≤
        ∑ S : Finset ι, biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
      have hinj : ∑ i : ι, biasedFourierCoeff p (boolIndicator f) {i} ^ 2 =
          ∑ S ∈ Finset.univ.image (fun i : ι => ({i} : Finset ι)),
            biasedFourierCoeff p (boolIndicator f) S ^ 2 :=
        (Finset.sum_image (f := fun S : Finset ι => biasedFourierCoeff p (boolIndicator f) S ^ 2)
          (fun _ _ _ _ h => Finset.singleton_injective h)).symm
      rw [hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hpar := biased_parseval hp0 hp1 (boolIndicator f)
    have hle1 : bernoulliAverage p (fun x => boolIndicator f x ^ 2) ≤ 1 := by
      calc bernoulliAverage p (fun x => boolIndicator f x ^ 2)
          ≤ bernoulliAverage p (fun _ => (1 : ℝ)) :=
            bernoulliAverage_mono hp0.le hp1.le fun x => by
              simp only [boolIndicator]; cases f x <;> norm_num [bitVal]
        _ = 1 := bernoulliAverage_const p 1
    linarith
  have hsq : (∑ i : ι, |biasedFourierCoeff p (boolIndicator f) {i}|) ^ 2 ≤
      (Fintype.card ι : ℝ) := by
    calc (∑ i : ι, |biasedFourierCoeff p (boolIndicator f) {i}|) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ i : ι, biasedFourierCoeff p (boolIndicator f) {i} ^ 2 := hcs
      _ ≤ (Fintype.card ι : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) := mul_one _
  calc ∑ i : ι, |biasedFourierCoeff p (boolIndicator f) {i}|
      = Real.sqrt ((∑ i : ι, |biasedFourierCoeff p (boolIndicator f) {i}|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
    _ ≤ Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_le_sqrt hsq

/-- Total `p`-biased influence bound for monotone Boolean functions. -/
theorem monotone_total_influence_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → Bool} (hf : Monotone f) :
    biasedTotalInfluence p (boolIndicator f) ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (p * (1 - p))) :=
  unate_total_influence_le_sqrt hp0 hp1 hf.isUnate

/-! ### `p`-Biased `(2, 4, ρ)` Hypercontractivity and Friedgut's Junta Theorem -/

private theorem one_bit_biased_hypercontractivity {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16) (a b₁ : ℝ) :
    p * (a + ρ * b₁ * biasedChiSingle p true) ^ 4 +
      (1 - p) * (a + ρ * b₁ * biasedChiSingle p false) ^ 4 ≤ (a ^ 2 + b₁ ^ 2) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  set s := Real.sqrt (p * (1 - p))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp0 h1p).le
  have hχt : biasedChiSingle p true = (1 - p) / s := biasedChiSingle_true p
  have hχf : biasedChiSingle p false = -p / s := biasedChiSingle_false p
  set m3 := p * ((1 - p) / s) ^ 3 + (1 - p) * (-p / s) ^ 3
  set m4 := p * ((1 - p) / s) ^ 4 + (1 - p) * (-p / s) ^ 4
  have hexp : p * (a + ρ * b₁ * biasedChiSingle p true) ^ 4 +
      (1 - p) * (a + ρ * b₁ * biasedChiSingle p false) ^ 4 =
      a ^ 4 + 6 * ρ ^ 2 * a ^ 2 * b₁ ^ 2 + 4 * ρ ^ 3 * a * b₁ ^ 3 * m3 +
        ρ ^ 4 * b₁ ^ 4 * m4 := by
    rw [hχt, hχf]
    have hm1 : p * ((1 - p) / s) + (1 - p) * (-p / s) = 0 := by field_simp [hs_pos.ne']; ring
    have hm2 : p * ((1 - p) / s) ^ 2 + (1 - p) * (-p / s) ^ 2 = 1 := by
      field_simp [hs_pos.ne']; rw [hs_sq]; ring
    linear_combination (4 * a ^ 3 * ρ * b₁) * hm1 + (6 * a ^ 2 * ρ ^ 2 * b₁ ^ 2) * hm2
  have hm3_sq : m3 ^ 2 ≤ (p * (1 - p))⁻¹ := by
    have hm3_eq : m3 = (1 - 2 * p) / s := by
      dsimp only [m3]; field_simp [hs_pos.ne']; rw [hs_sq]; ring
    rw [hm3_eq, div_pow, hs_sq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (mul_pos hp0 h1p).le) (by nlinarith)
  have hm4_le : m4 ≤ (p * (1 - p))⁻¹ := by
    have hm4_eq : m4 = ((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)) := by
      dsimp only [m4]; field_simp [hs_pos.ne']; rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; ring
    rw [hm4_eq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (mul_pos hp0 h1p).le) (by nlinarith)
  have hamgm : 4 * ρ ^ 3 * a * b₁ ^ 3 * m3 ≤
      ρ ^ 2 * a ^ 2 * b₁ ^ 2 + 4 * ρ ^ 4 * b₁ ^ 4 * m3 ^ 2 := by
    have hsq : 0 ≤ (a * (ρ * b₁) - 2 * ρ ^ 2 * b₁ ^ 2 * m3) ^ 2 := sq_nonneg _
    linarith
  have hterm3 : 4 * ρ ^ 4 * b₁ ^ 4 * m3 ^ 2 ≤ (1 / 4 : ℝ) * b₁ ^ 4 := by
    have hmul : ρ ^ 4 * m3 ^ 2 ≤ 1 / 16 := by
      calc ρ ^ 4 * m3 ^ 2 ≤ (p * (1 - p) / 16) * (p * (1 - p))⁻¹ :=
            mul_le_mul hρ4 hm3_sq (sq_nonneg _) (by positivity)
        _ = 1 / 16 := by field_simp [(mul_pos hp0 h1p).ne']
    have hb4 : 0 ≤ b₁ ^ 4 := by positivity
    nlinarith
  have hterm4 : ρ ^ 4 * b₁ ^ 4 * m4 ≤ (1 / 16 : ℝ) * b₁ ^ 4 := by
    have hmul : ρ ^ 4 * m4 ≤ 1 / 16 := by
      have hm4_nn : 0 ≤ m4 := by
        dsimp only [m4]; exact add_nonneg (mul_nonneg hp0.le (by positivity))
          (mul_nonneg h1p.le (by positivity))
      calc ρ ^ 4 * m4 ≤ (p * (1 - p) / 16) * (p * (1 - p))⁻¹ :=
            mul_le_mul hρ4 hm4_le hm4_nn (by positivity)
        _ = 1 / 16 := by field_simp [(mul_pos hp0 h1p).ne']
    have hb4 : 0 ≤ b₁ ^ 4 := by positivity
    nlinarith
  have hmid : 7 * ρ ^ 2 * a ^ 2 * b₁ ^ 2 ≤ (7 / 8 : ℝ) * a ^ 2 * b₁ ^ 2 := by
    have hnn : 0 ≤ a ^ 2 * b₁ ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b₁)
    nlinarith
  rw [hexp]
  have ha2b2 : 0 ≤ a ^ 2 * b₁ ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b₁)
  have hb4 : 0 ≤ b₁ ^ 4 := by positivity
  nlinarith

private def finSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

private theorem biasedNoiseOp_cons_decomp {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (y : Fin n → Bool) :
    let g₀ : (Fin n → Bool) → ℝ := fun z =>
      p * g (Fin.cons true z) + (1 - p) * g (Fin.cons false z)
    let g₁ : (Fin n → Bool) → ℝ := fun z =>
      Real.sqrt (p * (1 - p)) * (g (Fin.cons true z) - g (Fin.cons false z))
    biasedNoiseOp p (1 - ρ) g (Fin.cons b y) =
      biasedNoiseOp p (1 - ρ) g₀ y + ρ * biasedNoiseOp p (1 - ρ) g₁ y * biasedChiSingle p b := by
  intro g₀ g₁
  simp only [biasedNoiseOp]
  rw [← (finSuccEquiv n).sum_comp, Fintype.sum_prod_type]
  have hpair (c : Bool) (w : Fin n → Bool) :
      noisyWeight p (1 - ρ) (Fin.cons b y) ((finSuccEquiv n) (c, w)) =
        (if c = b then ρ + (1 - ρ) * (if c = true then p else 1 - p)
          else (1 - ρ) * (if c = true then p else 1 - p)) *
          noisyWeight p (1 - ρ) y w := by
    simp only [noisyWeight, finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    congr 1
    cases b <;> cases c <;> simp [noisyBitWeight]
  simp_rw [hpair, finSuccEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_bool]
  have hlin (c : Bool) :
      ∑ w : Fin n → Bool,
          ((if c = b then ρ + (1 - ρ) * (if c = true then p else 1 - p)
            else (1 - ρ) * (if c = true then p else 1 - p)) * noisyWeight p (1 - ρ) y w) *
          g (Fin.cons c w) =
        (if c = b then ρ + (1 - ρ) * (if c = true then p else 1 - p)
          else (1 - ρ) * (if c = true then p else 1 - p)) *
          ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g (Fin.cons c w) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlin true, hlin false]
  set St := ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g (Fin.cons true w)
  set Sf := ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g (Fin.cons false w)
  have hg0_eq : ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g₀ w =
      p * St + (1 - p) * Sf := by
    simp only [g₀, mul_add, Finset.sum_add_distrib, St, Sf, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hg1_eq : ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g₁ w =
      Real.sqrt (p * (1 - p)) * (St - Sf) := by
    simp only [g₁, St, Sf]
    rw [mul_sub (Real.sqrt (p * (1 - p))), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hg0_eq, hg1_eq]
  have hpt := biasedChiSingle_true_mul_sqrt hp0 hp1
  have hpf := biasedChiSingle_false_mul_sqrt hp0 hp1
  cases b
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination -ρ * (St - Sf) * hpf
  · simp only [↓reduceIte, Bool.false_eq_true]
    linear_combination -ρ * (St - Sf) * hpt

/-- **`p`-Biased `(2, 4, ρ)` Bonami–Beckner Hypercontractivity**:
if `ρ^2 ≤ 1 / 8` and `ρ^4 ≤ p (1 - p) / 16`, then
`E_{μ_p}[(T_ρ^{(p)} g)^4] ≤ (E_{μ_p}[g^2])^2`. -/
theorem biased_bonami_beckner_2_4 {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16) (g : (Fin n → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p (1 - ρ) g x ^ 4) ≤
      bernoulliAverage p (fun x => g x ^ 2) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  induction n with
  | zero =>
    have hconst : ∀ x : Fin 0 → Bool, biasedNoiseOp p (1 - ρ) g x = g x := fun x => by
      simp [biasedNoiseOp, noisyWeight, Subsingleton.elim _ x]
    have havg (h : (Fin 0 → Bool) → ℝ) : bernoulliAverage p h = h Fin.elim0 := by
      have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x
        exact ⟨fun _ => Finset.mem_singleton.2 (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
      rw [bernoulliAverage, hu, Finset.sum_singleton]; simp [bernoulliWeight]
    simp_rw [hconst, havg]; ring_nf; exact le_rfl
  | succ n ih =>
    let g₀ : (Fin n → Bool) → ℝ := fun z =>
      p * g (Fin.cons true z) + (1 - p) * g (Fin.cons false z)
    let g₁ : (Fin n → Bool) → ℝ := fun z =>
      Real.sqrt (p * (1 - p)) * (g (Fin.cons true z) - g (Fin.cons false z))
    have hsplit_avg (F : (Fin (n + 1) → Bool) → ℝ) :
        bernoulliAverage p F =
          bernoulliAverage p (fun y =>
            p * F (Fin.cons true y) + (1 - p) * F (Fin.cons false y)) := by
      simp only [bernoulliAverage]
      rw [← (finSuccEquiv n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      have hbw (c : Bool) (y : Fin n → Bool) :
          bernoulliWeight p ((finSuccEquiv n) (c, y)) =
            (if c = true then p else 1 - p) * bernoulliWeight p y := by
        simp only [bernoulliWeight, finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
      simp_rw [hbw, finSuccEquiv, Equiv.coe_fn_mk, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp; ring
    have hstep1 : bernoulliAverage p (fun x => biasedNoiseOp p (1 - ρ) g x ^ 4) ≤
        bernoulliAverage p (fun y =>
          (biasedNoiseOp p (1 - ρ) g₀ y ^ 2 + biasedNoiseOp p (1 - ρ) g₁ y ^ 2) ^ 2) := by
      rw [hsplit_avg]
      refine Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg' hp0.le hp1.le y)
      dsimp only
      have ht := biasedNoiseOp_cons_decomp (ρ := ρ) hp0 hp1 g true y
      have hf := biasedNoiseOp_cons_decomp (ρ := ρ) hp0 hp1 g false y
      dsimp only at ht hf
      rw [ht, hf]
      exact one_bit_biased_hypercontractivity hp0 hp1 hρ2 hρ4
        (biasedNoiseOp p (1 - ρ) g₀ y) (biasedNoiseOp p (1 - ρ) g₁ y)
    set A : (Fin n → Bool) → ℝ := fun y => biasedNoiseOp p (1 - ρ) g₀ y ^ 2
    set B : (Fin n → Bool) → ℝ := fun y => biasedNoiseOp p (1 - ρ) g₁ y ^ 2
    have hEA2 : bernoulliAverage p (fun y => A y ^ 2) ≤
        bernoulliAverage p (fun y => g₀ y ^ 2) ^ 2 := by
      have h4 : ∀ y, A y ^ 2 = biasedNoiseOp p (1 - ρ) g₀ y ^ 4 := fun y => by dsimp [A]; ring
      simp_rw [h4]; exact ih g₀
    have hEB2 : bernoulliAverage p (fun y => B y ^ 2) ≤
        bernoulliAverage p (fun y => g₁ y ^ 2) ^ 2 := by
      have h4 : ∀ y, B y ^ 2 = biasedNoiseOp p (1 - ρ) g₁ y ^ 4 := fun y => by dsimp [B]; ring
      simp_rw [h4]; exact ih g₁
    have hcross : bernoulliAverage p (fun y => A y * B y) ≤
        bernoulliAverage p (fun y => g₀ y ^ 2) * bernoulliAverage p (fun y => g₁ y ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
        (fun y => Real.sqrt (bernoulliWeight p y) * A y)
        (fun y => Real.sqrt (bernoulliWeight p y) * B y)
      have hlhs : ∑ y : Fin n → Bool,
          (Real.sqrt (bernoulliWeight p y) * A y) * (Real.sqrt (bernoulliWeight p y) * B y) =
          bernoulliAverage p (fun y => A y * B y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hw := bernoulliWeight_nonneg' hp0.le hp1.le y
        calc (Real.sqrt (bernoulliWeight p y) * A y) * (Real.sqrt (bernoulliWeight p y) * B y)
            = (Real.sqrt (bernoulliWeight p y) * Real.sqrt (bernoulliWeight p y)) *
                (A y * B y) := by ring
          _ = bernoulliWeight p y * (A y * B y) := by rw [Real.mul_self_sqrt hw]
      have hrhsA : ∑ y : Fin n → Bool, (Real.sqrt (bernoulliWeight p y) * A y) ^ 2 =
          bernoulliAverage p (fun y => A y ^ 2) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le y)]
      have hrhsB : ∑ y : Fin n → Bool, (Real.sqrt (bernoulliWeight p y) * B y) ^ 2 =
          bernoulliAverage p (fun y => B y ^ 2) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le y)]
      rw [hlhs, hrhsA, hrhsB] at hcs
      have hnnB : 0 ≤ bernoulliAverage p (fun y => B y ^ 2) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le y) (sq_nonneg _)
      have hnn0 : 0 ≤ bernoulliAverage p (fun y => g₀ y ^ 2) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le y) (sq_nonneg _)
      have hnn1 : 0 ≤ bernoulliAverage p (fun y => g₁ y ^ 2) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le y) (sq_nonneg _)
      have hsq_le : bernoulliAverage p (fun y => A y * B y) ^ 2 ≤
          (bernoulliAverage p (fun y => g₀ y ^ 2) *
            bernoulliAverage p (fun y => g₁ y ^ 2)) ^ 2 := by
        rw [mul_pow]
        exact hcs.trans (mul_le_mul hEA2 hEB2 hnnB (sq_nonneg _))
      have hcross_nn : 0 ≤ bernoulliAverage p (fun y => A y * B y) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le y)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have habs := sq_le_sq.1 hsq_le
      rwa [abs_of_nonneg hcross_nn, abs_of_nonneg (mul_nonneg hnn0 hnn1)] at habs
    have hstep2 : bernoulliAverage p (fun y => (A y + B y) ^ 2) ≤
        (bernoulliAverage p (fun y => g₀ y ^ 2) + bernoulliAverage p (fun y => g₁ y ^ 2)) ^ 2 := by
      have hexp : bernoulliAverage p (fun y => (A y + B y) ^ 2) =
          bernoulliAverage p (fun y => A y ^ 2) + 2 * bernoulliAverage p (fun y => A y * B y) +
            bernoulliAverage p (fun y => B y ^ 2) := by
        simp only [bernoulliAverage, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hexp]; nlinarith
    have hparseval_step :
        bernoulliAverage p (fun y => g₀ y ^ 2) + bernoulliAverage p (fun y => g₁ y ^ 2) =
          bernoulliAverage p (fun x => g x ^ 2) := by
      rw [hsplit_avg]
      simp only [bernoulliAverage, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpt : g₀ y ^ 2 + g₁ y ^ 2 =
          p * g (Fin.cons true y) ^ 2 + (1 - p) * g (Fin.cons false y) ^ 2 := by
        dsimp only [g₀, g₁]
        rw [mul_pow, Real.sq_sqrt (mul_pos hp0 h1p).le]
        ring
      linear_combination bernoulliWeight p y * hpt
    exact hstep1.trans (hstep2.trans_eq (by rw [hparseval_step]))

private theorem biased_hypercontractivity_sign_sq {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16)
    (h : (Fin n → Bool) → ℝ) (hval : ∀ x, h x ^ 2 = |h x|) :
    bernoulliAverage p (fun x => biasedNoiseOp p (1 - ρ) h x ^ 2) ^ 2 ≤
      bernoulliAverage p (fun x => h x ^ 2) ^ 3 := by
  set u := biasedNoiseOp p (1 - ρ) h
  set v := biasedNoiseOp p (1 - ρ) u
  have hEu2_nn : 0 ≤ bernoulliAverage p (fun x => u x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le x) (sq_nonneg _)
  have hEh2_nn : 0 ≤ bernoulliAverage p (fun x => h x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le x) (sq_nonneg _)
  have hself : bernoulliAverage p (fun x => u x ^ 2) = bernoulliAverage p (fun x => h x * v x) := by
    have h1 := biased_plancherel hp0 hp1 u u
    have h2 := biased_plancherel hp0 hp1 h v
    have heq : ∑ S : Finset (Fin n), biasedFourierCoeff p u S * biasedFourierCoeff p u S =
        ∑ S : Finset (Fin n), biasedFourierCoeff p h S * biasedFourierCoeff p v S := by
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [u, v, biasedFourierCoeff_biasedNoiseOp hp0 hp1]; ring
    have hsq : bernoulliAverage p (fun x => u x ^ 2) = biasedInner p u u := by
      simp only [biasedInner, sq]
    rw [hsq, h1, heq, ← h2]; rfl
  have hcs1 : bernoulliAverage p (fun x => h x * v x) ^ 2 ≤
      bernoulliAverage p (fun x => h x ^ 2) * bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x) * |h x|)
      (fun x => Real.sqrt (bernoulliWeight p x) * |h x| * |v x|)
    have hle1 : |bernoulliAverage p (fun x => h x * v x)| ≤
        ∑ x : Fin n → Bool,
          (Real.sqrt (bernoulliWeight p x) * |h x|) *
            (Real.sqrt (bernoulliWeight p x) * |h x| * |v x|) := by
      calc |bernoulliAverage p (fun x => h x * v x)|
          ≤ ∑ x : Fin n → Bool, |bernoulliWeight p x * (h x * v x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin n → Bool, bernoulliWeight p x * (|h x| * |v x|) := by
            refine Finset.sum_congr rfl fun x _ => by
              rw [abs_mul, abs_mul, abs_of_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le x)]
        _ = ∑ x : Fin n → Bool,
              (Real.sqrt (bernoulliWeight p x) * |h x|) *
                (Real.sqrt (bernoulliWeight p x) * |h x| * |v x|) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have habs_sq : |h x| * |h x| = |h x| := by rw [← sq, sq_abs, hval x]
            calc bernoulliWeight p x * (|h x| * |v x|)
                = (Real.sqrt (bernoulliWeight p x) * Real.sqrt (bernoulliWeight p x)) *
                    ((|h x| * |h x|) * |v x|) := by
                  rw [Real.mul_self_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le x), habs_sq]
              _ = _ := by ring
    have hrhs1 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * |h x|) ^ 2 =
        bernoulliAverage p (fun x => h x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le x), sq_abs]
    have hrhs2 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * |h x| * |v x|) ^ 2 =
        bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le x),
          sq_abs, sq_abs]; ring
    rw [hrhs1, hrhs2] at hcs
    calc bernoulliAverage p (fun x => h x * v x) ^ 2
        = |bernoulliAverage p (fun x => h x * v x)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := (pow_le_pow_left₀ (abs_nonneg _) hle1 2).trans hcs
  have hcs2 : bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) ^ 2 ≤
      bernoulliAverage p (fun x => h x ^ 2) * bernoulliAverage p (fun x => v x ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x) * h x ^ 2)
      (fun x => Real.sqrt (bernoulliWeight p x) * v x ^ 2)
    have hlhs : ∑ x : Fin n → Bool,
        (Real.sqrt (bernoulliWeight p x) * h x ^ 2) *
          (Real.sqrt (bernoulliWeight p x) * v x ^ 2) =
        bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (Real.sqrt (bernoulliWeight p x) * h x ^ 2) *
            (Real.sqrt (bernoulliWeight p x) * v x ^ 2)
          = (Real.sqrt (bernoulliWeight p x) * Real.sqrt (bernoulliWeight p x)) *
              (h x ^ 2 * v x ^ 2) := by ring
        _ = bernoulliWeight p x * (h x ^ 2 * v x ^ 2) := by
            rw [Real.mul_self_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le x)]
    have hrhs1 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * h x ^ 2) ^ 2 =
        bernoulliAverage p (fun x => h x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le x)]
      have h4 : (h x ^ 2) ^ 2 = h x ^ 2 := by
        conv_lhs => rw [hval x]
        exact sq_abs _
      rw [h4]
    have hrhs2 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * v x ^ 2) ^ 2 =
        bernoulliAverage p (fun x => v x ^ 4) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg' hp0.le hp1.le x)]; ring
    rwa [hlhs, hrhs1, hrhs2] at hcs
  have hbb := biased_bonami_beckner_2_4 hp0 hp1 hρ2 hρ4 u
  have hpow4 : bernoulliAverage p (fun x => u x ^ 2) ^ 4 ≤
      bernoulliAverage p (fun x => h x ^ 2) ^ 3 * bernoulliAverage p (fun x => u x ^ 2) ^ 2 := by
    conv_lhs => rw [hself]
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : (bernoulliAverage p (fun x => h x ^ 2) *
          bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2)) ^ 2 ≤
        bernoulliAverage p (fun x => h x ^ 2) ^ 3 * bernoulliAverage p (fun x => v x ^ 4) := by
      rw [mul_pow]
      calc bernoulliAverage p (fun x => h x ^ 2) ^ 2 *
              bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) ^ 2
          ≤ bernoulliAverage p (fun x => h x ^ 2) ^ 2 *
              (bernoulliAverage p (fun x => h x ^ 2) * bernoulliAverage p (fun x => v x ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = _ := by ring
    have h3 : bernoulliAverage p (fun x => h x ^ 2) ^ 3 * bernoulliAverage p (fun x => v x ^ 4) ≤
        bernoulliAverage p (fun x => h x ^ 2) ^ 3 *
          bernoulliAverage p (fun x => u x ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hbb (pow_nonneg hEh2_nn 3)
    have h4eq : bernoulliAverage p (fun x => h x * v x) ^ 4 =
        (bernoulliAverage p (fun x => h x * v x) ^ 2) ^ 2 := by ring
    rw [h4eq]; exact h1.trans (h2.trans h3)
  rcases eq_or_lt_of_le hEu2_nn with h0 | hpos
  · rw [← h0, zero_pow two_ne_zero]; exact pow_nonneg hEh2_nn 3
  · have hpos2 : 0 < bernoulliAverage p (fun x => u x ^ 2) ^ 2 := sq_pos_of_pos hpos
    have h4eq : bernoulliAverage p (fun x => u x ^ 2) ^ 4 =
        bernoulliAverage p (fun x => u x ^ 2) ^ 2 * bernoulliAverage p (fun x => u x ^ 2) ^ 2 := by
      ring
    rw [h4eq] at hpow4
    exact le_of_mul_le_mul_right hpow4 hpos2

private theorem biased_friedgut_per_coord_tail {n k : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16)
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
      ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) *
        biasedInfluence p (boolIndicator f) i *
          Real.sqrt (biasedInfluence p (boolIndicator f) i) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hderiv_val (x : Fin n → Bool) :
      coordDeriv (boolIndicator f) i x ^ 2 = |coordDeriv (boolIndicator f) i x| := by
    simp only [coordDeriv, boolIndicator]
    cases f (Function.update x i true) <;> cases f (Function.update x i false) <;>
      norm_num [bitVal]
  have hhc := biased_hypercontractivity_sign_sq hp0 hp1 hρ2 hρ4
    (coordDeriv (boolIndicator f) i) hderiv_val
  have hpar_D : bernoulliAverage p (fun x =>
        biasedNoiseOp p (1 - ρ) (coordDeriv (boolIndicator f) i) x ^ 2) =
      (p * (1 - p))⁻¹ * ∑ S with i ∈ S,
        ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
    rw [biased_parseval hp0 hp1]
    have h1 : ∑ T : Finset (Fin n),
          biasedFourierCoeff p (biasedNoiseOp p (1 - ρ) (coordDeriv (boolIndicator f) i)) T ^ 2 =
        ∑ T with i ∉ T, ρ ^ (2 * T.card) *
          biasedFourierCoeff p (coordDeriv (boolIndicator f) i) T ^ 2 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun T hT => ?_)
        (fun T _ => ?_)
      · have hiT : i ∈ T := by
          have := (Finset.mem_sdiff.1 hT).2
          simpa [Finset.mem_filter] using this
        rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1,
          (biasedFourierCoeff_coordDeriv hp0 hp1 _ i T).1 hiT, mul_zero, zero_pow two_ne_zero]
      · rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1, mul_pow, sub_sub_cancel, ← pow_mul,
          mul_comm T.card 2]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
    · intro T₁ h1 T₂ h2 heq
      have hi1 : i ∉ T₁ := (Finset.mem_filter.1 h1).2
      have hi2 : i ∉ T₂ := (Finset.mem_filter.1 h2).2
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    · intro S hS
      have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
      exact ⟨S.erase i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
        Finset.insert_erase hiS⟩
    · intro T hT
      have hiT : i ∉ T := (Finset.mem_filter.1 hT).2
      rw [Finset.card_insert_of_notMem hiT, Nat.add_sub_cancel,
        (biasedFourierCoeff_coordDeriv hp0 hp1 _ i T).2 hiT, mul_pow,
        Real.sq_sqrt (mul_pos hp0 h1p).le]
      field_simp [(mul_pos hp0 h1p).ne']
  have hinf_nn : 0 ≤ biasedInfluence p (boolIndicator f) i :=
    biasedInfluence_nonneg hp0.le hp1.le _ i
  have hsqrt_hc : bernoulliAverage p (fun x =>
        biasedNoiseOp p (1 - ρ) (coordDeriv (boolIndicator f) i) x ^ 2) ≤
      biasedInfluence p (boolIndicator f) i *
        Real.sqrt (biasedInfluence p (boolIndicator f) i) := by
    have hrhs_sq :
        (biasedInfluence p (boolIndicator f) i *
          Real.sqrt (biasedInfluence p (boolIndicator f) i)) ^ 2 =
        biasedInfluence p (boolIndicator f) i ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hinf_nn]; ring
    have hnn_l : 0 ≤ bernoulliAverage p (fun x =>
        biasedNoiseOp p (1 - ρ) (coordDeriv (boolIndicator f) i) x ^ 2) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (bernoulliWeight_nonneg' hp0.le hp1.le x) (sq_nonneg _)
    have hnn_r : 0 ≤ biasedInfluence p (boolIndicator f) i *
        Real.sqrt (biasedInfluence p (boolIndicator f) i) := by positivity
    have hsq_le : bernoulliAverage p (fun x =>
            biasedNoiseOp p (1 - ρ) (coordDeriv (boolIndicator f) i) x ^ 2) ^ 2 ≤
          (biasedInfluence p (boolIndicator f) i *
            Real.sqrt (biasedInfluence p (boolIndicator f) i)) ^ 2 := by
      rw [hrhs_sq]; exact hhc
    have habs := sq_le_sq.1 hsq_le
    rwa [abs_of_nonneg hnn_l, abs_of_nonneg hnn_r] at habs
  rw [hpar_D] at hsqrt_hc
  have hweighted : ∑ S with i ∈ S,
        ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
      p * (1 - p) * biasedInfluence p (boolIndicator f) i *
        Real.sqrt (biasedInfluence p (boolIndicator f) i) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_hc (mul_pos hp0 h1p).le
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hp0 h1p).ne', one_mul] at h1
    linarith
  have hstep : ρ ^ (2 * k) *
        ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
      ∑ S with i ∈ S, ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ S with i ∈ S ∧ S.card ≤ k, ρ ^ (2 * k) * biasedFourierCoeff p (boolIndicator f) S ^ 2
        ≤ ∑ S with i ∈ S ∧ S.card ≤ k,
            ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
          refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by
            have := (Finset.mem_filter.1 hS).2.2; omega)
      _ ≤ ∑ S with i ∈ S, ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolIndicator f) S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.1⟩)
            fun _ _ _ => mul_nonneg (pow_nonneg hρ_pos.le _) (sq_nonneg _)
  have hinv : ρ ^ (-(2 * (k : ℤ))) = (ρ ^ (2 * k))⁻¹ := by
    rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hinv]
  have hmul := mul_le_mul_of_nonneg_left (hstep.trans hweighted)
    (inv_nonneg.2 (pow_nonneg hρ_pos.le (2 * k)))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hρ_pos _).ne', one_mul] at hmul
  linarith

/-- **`p`-Biased Friedgut Junta Theorem** (preserving monotonicity):
for every `B, ν > 0` and `λ ∈ (0, 1/2]`, there exists `M : ℕ` such that for any
`p ∈ [λ, 1 - λ]` and any Boolean function `f : (Fin n → Bool) → Bool` with
`I^{(p)}[f] ≤ B`, there exist `J ⊆ Fin n` with `|J| ≤ M` and a `J`-junta `h` satisfying
`Pr_{μ_p}[f ≠ h] ≤ ν` and `Monotone f → Monotone h`. -/
theorem biased_friedgut_junta {B ν lam : ℝ} (hB : 0 < B) (hν : 0 < ν)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ M : ℕ,
      ∀ {n : ℕ} {p : ℝ}, lam ≤ p → p ≤ 1 - lam →
        ∀ f : (Fin n → Bool) → Bool,
          biasedTotalInfluence p (boolIndicator f) ≤ B →
          ∃ (J : Finset (Fin n)) (h : (Fin n → Bool) → Bool),
            J.card ≤ M ∧
            (∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → h x = h y) ∧
            (Monotone f → Monotone h) ∧
            bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) ≤ ν := by
  let k : ℕ := max 1 (Nat.ceil (4 * B / ν))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_ge : 4 * B / ν ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  let ρ : ℝ := Real.sqrt (Real.sqrt (lam * (1 - lam) / 16))
  have hlam1p : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hρ_sq : ρ ^ 2 = Real.sqrt (lam * (1 - lam) / 16) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hρ4_eq : ρ ^ 4 = lam * (1 - lam) / 16 := by
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ = Real.sqrt (lam * (1 - lam) / 16) ^ 2 := by rw [hρ_sq]
      _ = lam * (1 - lam) / 16 := Real.sq_sqrt (by positivity)
  have hρ2_le : ρ ^ 2 ≤ 1 / 8 := by
    rw [hρ_sq]
    have hle : lam * (1 - lam) / 16 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hρ_le1 : ρ ≤ 1 := by nlinarith
  let τ : ℝ := ((ν / 16) * ρ ^ (2 * k) / B) ^ 2
  have hτ_pos : 0 < τ := sq_pos_of_pos (by positivity)
  let M : ℕ := Nat.ceil (B / τ)
  refine ⟨M, fun {n p} hp_lo hp_hi f hfB => ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le hlam0 hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi (by linarith)
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hρ4_le : ρ ^ 4 ≤ p * (1 - p) / 16 := by linarith
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun i => τ ≤ biasedInfluence p (boolIndicator f) i
  have hJ_card : J.card ≤ M := by
    have hsum : (J.card : ℝ) * τ ≤ B := by
      calc (J.card : ℝ) * τ
          = ∑ _i ∈ J, τ := by simp
        _ ≤ ∑ i ∈ J, biasedInfluence p (boolIndicator f) i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
        _ ≤ ∑ i : Fin n, biasedInfluence p (boolIndicator f) i :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              biasedInfluence_nonneg hp0.le hp1.le _ i
        _ = biasedTotalInfluence p (boolIndicator f) := rfl
        _ ≤ B := hfB
    have hle : (J.card : ℝ) ≤ B / τ := (le_div_iff₀ hτ_pos).2 hsum
    exact_mod_cast hle.trans (Nat.le_ceil _)
  let comb (x z : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ J then x i else z i
  let g : (Fin n → Bool) → ℝ := fun x => bernoulliAverage p (fun z => boolIndicator f (comb x z))
  let h : (Fin n → Bool) → Bool := fun x => decide ((1 / 2 : ℝ) ≤ g x)
  have hg_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y := by
    intro x y hxy
    simp only [g, bernoulliAverage]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2; ext i; simp only [comb]; split_ifs with hi
    · exact hxy i hi
    · rfl
  have hh_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → h x = h y := fun x y hxy => by
    simp only [h, hg_junta x y hxy]
  have hh_mono : Monotone f → Monotone h := by
    intro hf_mono x y hxy
    have hg_le : g x ≤ g y := by
      refine Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg' hp0.le hp1.le z)
      have hcomb_le : comb x z ≤ comb y z := fun i => by
        simp only [comb]; split_ifs with hi
        · exact hxy i
        · exact le_rfl
      have hfle := hf_mono hcomb_le
      cases h1 : f (comb x z) <;> cases h2 : f (comb y z) <;>
        simp only [boolIndicator, bitVal, h1, h2] at hfle ⊢
      · exact le_rfl
      · norm_num
      · exact absurd hfle (by decide)
      · exact le_rfl
    simp only [h]
    by_cases hx : (1 / 2 : ℝ) ≤ g x
    · rw [decide_eq_true hx, decide_eq_true (hx.trans hg_le)]
    · rw [decide_eq_false hx]; exact Bool.false_le _
  have hg_fourier (x : Fin n → Bool) :
      g x = ∑ S ∈ J.powerset, biasedFourierCoeff p (boolIndicator f) S * biasedChi p S x := by
    have hfx (z : Fin n → Bool) :
        boolIndicator f (comb x z) =
          ∑ S : Finset (Fin n),
            biasedFourierCoeff p (boolIndicator f) S * biasedChi p S (comb x z) :=
      eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 (boolIndicator f) (comb x z)
    simp only [g]
    simp_rw [hfx, bernoulliAverage, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (S : Finset (Fin n)) :
        ∑ z : Fin n → Bool,
            bernoulliWeight p z *
              (biasedFourierCoeff p (boolIndicator f) S * biasedChi p S (comb x z)) =
          if S ⊆ J then biasedFourierCoeff p (boolIndicator f) S * biasedChi p S x else 0 := by
      let fac : Fin n → Bool → ℝ := fun i b =>
        if i ∈ S then biasedChiSingle p (if i ∈ J then x i else b) else 1
      have hfac : ∑ z : Fin n → Bool,
            bernoulliWeight p z *
              (biasedFourierCoeff p (boolIndicator f) S * biasedChi p S (comb x z)) =
          biasedFourierCoeff p (boolIndicator f) S *
            bernoulliAverage p (fun z => ∏ i : Fin n, fac i (z i)) := by
        simp only [bernoulliAverage, biasedChi, Finset.mul_sum, fac, comb]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]; ring
      rw [hfac, bernoulliAverage_prod]
      by_cases hSJ : S ⊆ J
      · simp only [hSJ, ↓reduceIte]; congr 1
        rw [biasedChi, ← Finset.prod_subset (Finset.subset_univ S)
          (fun i _ hi => by simp [fac, hi])]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiJ : i ∈ J := hSJ hi
        simp only [fac, hi, ↓reduceIte, hiJ]; ring
      · simp only [hSJ, ↓reduceIte]
        rw [Finset.not_subset] at hSJ
        obtain ⟨i₀, hi0S, hi0J⟩ := hSJ
        have hzero : ∏ i : Fin n, ((1 - p) * fac i false + p * fac i true) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp only [fac, hi0S, ↓reduceIte, hi0J]
          rw [mul_biasedChiSingle_false hp0 hp1, mul_biasedChiSingle_true hp0 hp1]; ring
        rw [hzero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp [Finset.mem_powerset]
  have hL2_eq : bernoulliAverage p (fun x => (boolIndicator f x - g x) ^ 2) =
      ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
    have hcoeff (S : Finset (Fin n)) :
        biasedFourierCoeff p (fun x => boolIndicator f x - g x) S =
          if S ⊆ J then 0 else biasedFourierCoeff p (boolIndicator f) S := by
      have hg_coeff : biasedFourierCoeff p g S =
          if S ⊆ J then biasedFourierCoeff p (boolIndicator f) S else 0 := by
        rw [biasedFourierCoeff, biasedInner, bernoulliAverage]
        simp_rw [hg_fourier, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ T ∈ J.powerset,
            ∑ x : Fin n → Bool,
                bernoulliWeight p x *
                  (biasedFourierCoeff p (boolIndicator f) T * biasedChi p T x *
                    biasedChi p S x) =
              if T = S then biasedFourierCoeff p (boolIndicator f) T else 0 := fun T _ => by
          have hpull : ∑ x : Fin n → Bool,
                bernoulliWeight p x *
                  (biasedFourierCoeff p (boolIndicator f) T * biasedChi p T x *
                    biasedChi p S x) =
              biasedFourierCoeff p (boolIndicator f) T *
                biasedInner p (biasedChi p T) (biasedChi p S) := by
            simp only [biasedInner, bernoulliAverage, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, biasedInner_biasedChi hp0 hp1]; split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' J.powerset S]
        by_cases hSJ : S ⊆ J <;> simp [hSJ, Finset.mem_powerset]
      have hsub : biasedFourierCoeff p (fun x => boolIndicator f x - g x) S =
          biasedFourierCoeff p (boolIndicator f) S - biasedFourierCoeff p g S := by
        simp only [biasedFourierCoeff, biasedInner, bernoulliAverage, sub_mul, mul_sub,
          Finset.sum_sub_distrib]
      rw [hsub, hg_coeff]; split_ifs <;> ring
    rw [biased_parseval hp0 hp1]
    have hsq_ite (S : Finset (Fin n)) :
        biasedFourierCoeff p (fun x => boolIndicator f x - g x) S ^ 2 =
          if ¬ S ⊆ J then biasedFourierCoeff p (boolIndicator f) S ^ 2 else 0 := by
      rw [hcoeff S]; by_cases hS : S ⊆ J <;> simp [hS]
    simp_rw [hsq_ite, ← Finset.sum_filter]
  have htail_hi :
      ∑ S with k < S.card, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤ ν / 16 := by
    have h1 : (k : ℝ) * ∑ S with k < S.card, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
        p * (1 - p) * biasedTotalInfluence p (boolIndicator f) := by
      rw [biasedTotalInfluence_eq_sum_card_fourierCoeff_sq hp0 hp1, ← mul_assoc,
        mul_inv_cancel₀ (mul_pos hp0 h1p).ne', one_mul, Finset.mul_sum]
      calc ∑ S with k < S.card, (k : ℝ) * biasedFourierCoeff p (boolIndicator f) S ^ 2
          ≤ ∑ S with k < S.card, (S.card : ℝ) * biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
            refine Finset.sum_le_sum fun S hS =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hS).2.le)
                (sq_nonneg _)
        _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * biasedFourierCoeff p (boolIndicator f) S ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hpp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h2 : (k : ℝ) * ∑ S with k < S.card, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
        B / 4 := by
      have hIB : 0 ≤ biasedTotalInfluence p (boolIndicator f) :=
        Finset.sum_nonneg fun i _ => biasedInfluence_nonneg hp0.le hp1.le _ i
      nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h3 : B / 4 ≤ (k : ℝ) * (ν / 16) := by
      have := (div_le_iff₀ hν).1 hk_ge; nlinarith
    nlinarith
  have htail_lo :
      ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤ ν / 16 := by
    have hcover : ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
        ∑ i with i ∉ J,
          ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
      have hrew : ∑ i with i ∉ J,
            ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 =
          ∑ S with S.card ≤ k,
            ((S.filter (· ∉ J)).card : ℝ) * biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
        calc ∑ i with i ∉ J,
                ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2
            = ∑ i with i ∉ J, ∑ S with S.card ≤ k,
                if i ∈ S then biasedFourierCoeff p (boolIndicator f) S ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext S; simp [and_comm]
          _ = ∑ S with S.card ≤ k, ∑ i with i ∉ J,
                if i ∈ S then biasedFourierCoeff p (boolIndicator f) S ^ 2 else 0 :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : ((Finset.univ.filter (· ∉ J)).filter (· ∈ S)) = S.filter (· ∉ J) := by
                ext i; simp [and_comm]
              rw [hfilt]
      rw [hrew]
      calc ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2
          ≤ ∑ S with ¬ S ⊆ J ∧ S.card ≤ k,
              ((S.filter (· ∉ J)).card : ℝ) * biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hns := (Finset.mem_filter.1 hS).2.1
            rw [Finset.not_subset] at hns
            obtain ⟨i₀, hi0S, hi0J⟩ := hns
            have hge1 : 1 ≤ (S.filter (· ∉ J)).card :=
              Finset.one_le_card.2 ⟨i₀, Finset.mem_filter.2 ⟨hi0S, hi0J⟩⟩
            have hge1R : (1 : ℝ) ≤ ((S.filter (· ∉ J)).card : ℝ) := by exact_mod_cast hge1
            exact le_mul_of_one_le_left (sq_nonneg _) hge1R
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.2⟩)
            fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hsqrt_τ : Real.sqrt τ = (ν / 16) * ρ ^ (2 * k) / B := Real.sqrt_sq (by positivity)
    have hinv_eq : ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * B = ν / 16 := by
      rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        hsqrt_τ]
      field_simp [hB.ne', (pow_pos hρ_pos (2 * k)).ne']
    calc ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2
        ≤ ∑ i with i ∉ J,
            ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2 := hcover
      _ ≤ ∑ i with i ∉ J, ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) *
            biasedInfluence p (boolIndicator f) i *
              Real.sqrt (biasedInfluence p (boolIndicator f) i) :=
          Finset.sum_le_sum fun i _ =>
            biased_friedgut_per_coord_tail hp0 hp1 hρ_pos hρ_le1 hρ2_le hρ4_le f i
      _ ≤ ∑ i with i ∉ J,
            ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * biasedInfluence p (boolIndicator f) i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt : biasedInfluence p (boolIndicator f) i < τ := by
            have := (Finset.mem_filter.1 hi).2
            simpa [J] using this
          have hsq_le : Real.sqrt (biasedInfluence p (boolIndicator f) i) ≤ Real.sqrt τ :=
            Real.sqrt_le_sqrt hlt.le
          have hpp_le1 : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
          have hinf_nn : 0 ≤ biasedInfluence p (boolIndicator f) i :=
            biasedInfluence_nonneg hp0.le hp1.le _ i
          have hzp_nn : 0 ≤ ρ ^ (-(2 * (k : ℤ))) := zpow_nonneg hρ_pos.le _
          have h1 : ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) *
                biasedInfluence p (boolIndicator f) i ≤
              ρ ^ (-(2 * (k : ℤ))) * biasedInfluence p (boolIndicator f) i := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hinf_nn hpp_le1) hzp_nn
          calc ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) * biasedInfluence p (boolIndicator f) i *
                Real.sqrt (biasedInfluence p (boolIndicator f) i)
              ≤ ρ ^ (-(2 * (k : ℤ))) * biasedInfluence p (boolIndicator f) i * Real.sqrt τ :=
                mul_le_mul h1 hsq_le (Real.sqrt_nonneg _) (mul_nonneg hzp_nn hinf_nn)
            _ = ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * biasedInfluence p (boolIndicator f) i := by
                ring
      _ = ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ *
            ∑ i with i ∉ J, biasedInfluence p (boolIndicator f) i := by
          rw [← Finset.mul_sum]
      _ ≤ ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * B := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_univ_sum_of_nonneg fun i =>
            biasedInfluence_nonneg hp0.le hp1.le _ i).trans hfB
      _ = ν / 16 := hinv_eq
  have hL2_le : bernoulliAverage p (fun x => (boolIndicator f x - g x) ^ 2) ≤ ν / 8 := by
    rw [hL2_eq]
    have hsplit : (Finset.univ.filter fun S : Finset (Fin n) => ¬ S ⊆ J) ⊆
        (Finset.univ.filter fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ k) ∪
          (Finset.univ.filter fun S : Finset (Fin n) => k < S.card) := by
      intro S hS; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      by_cases hkS : S.card ≤ k
      · exact Or.inl ⟨hS, hkS⟩
      · exact Or.inr (not_le.1 hkS)
    have hsum_le : ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
        (∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolIndicator f) S ^ 2) +
          ∑ S with k < S.card, biasedFourierCoeff p (boolIndicator f) S ^ 2 := by
      let A := Finset.univ.filter fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ k
      let B' := Finset.univ.filter fun S : Finset (Fin n) => k < S.card
      have h1 : ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (boolIndicator f) S ^ 2 ≤
          ∑ S ∈ A ∪ B', biasedFourierCoeff p (boolIndicator f) S ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => sq_nonneg _
      have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B')
        (f := fun S : Finset (Fin n) => biasedFourierCoeff p (boolIndicator f) S ^ 2)
      have hnn : 0 ≤ ∑ S ∈ A ∩ B', biasedFourierCoeff p (boolIndicator f) S ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    linarith
  refine ⟨J, h, hJ_card, hh_junta, hh_mono, ?_⟩
  have hround : bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) ≤
      4 * bernoulliAverage p (fun x => (boolIndicator f x - g x) ^ 2) := by
    simp only [bernoulliAverage, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := bernoulliWeight_nonneg' hp0.le hp1.le x
    by_cases heq : f x = h x
    · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, mul_zero]; positivity
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, mul_one]
      have hsq : (1 / 4 : ℝ) ≤ (boolIndicator f x - g x) ^ 2 := by
        cases hfx : f x <;> simp only [hfx, h, boolIndicator, bitVal] at heq ⊢
        · have hge : (1 / 2 : ℝ) ≤ g x := by
            by_contra hlt; push Not at hlt
            exact heq (by rw [decide_eq_false (not_le.2 hlt)])
          simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
        · have hlt : g x < (1 / 2 : ℝ) := by
            by_contra hge; push Not at hge
            exact heq (by rw [decide_eq_true hge])
          simp only [↓reduceIte]; nlinarith
      nlinarith
  linarith

end CslibFrontier.Foundations.BooleanAnalysis
