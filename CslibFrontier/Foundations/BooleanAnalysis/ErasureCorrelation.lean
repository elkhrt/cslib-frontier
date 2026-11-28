module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Binary Erasure Correlation and Sign-Flip Alignments

This module defines the symmetric binary erasure correlation functional `Φ_p[f]` for Boolean
functions `f : (ι → Bool) → Bool` on a finite Boolean cube, proves its equivalence with the
conditional-expectation formulation over the erased alphabet `ι → Option Bool`, establishes its
invariance under coordinate sign flips, output negation, and coordinate permutations, proves a
variational characterization of optimal `[-1, 1]`-valued erasure decoders, and proves coordinate
sign-flip alignment theorems for unate functions and degree-one Fourier coefficients.

## Main definitions

* `CslibFrontier.BooleanAnalysis.erasureCorrelation`: the symmetric binary erasure correlation
  `Φ_p[f] = 𝔼_{S ~ p} 𝔼_x |𝔼_{y} [signVal (f (resample S y x))]|`.
* `CslibFrontier.BooleanAnalysis.sbesMarginalWeight`,
  `CslibFrontier.BooleanAnalysis.sbesCondExp`: marginal probability weight and conditional
  expectation on the erased cube `ι → Option Bool`.
* `CslibFrontier.BooleanAnalysis.IsOptimalDecoder`: predicate characterizing `[-1, 1]`-valued
  decoders depending only on unmasked bits that achieve the pointwise optimal correlation.

## Main results

* `CslibFrontier.BooleanAnalysis.erasureCorrelation_eq_sbes`: equivalence between the mask-based
  and `ι → Option Bool` formulations of symmetric binary erasure correlation.
* `CslibFrontier.BooleanAnalysis.erasureCorrelation_comp_add`,
  `CslibFrontier.BooleanAnalysis.erasureCorrelation_not`,
  `CslibFrontier.BooleanAnalysis.erasureCorrelation_comp_equiv`: invariance under coordinate
  sign flips, output negation, and coordinate permutations.
* `CslibFrontier.BooleanAnalysis.expect_abs_projectionAverage_mono`: tower-law / Jensen
  monotonicity of `𝔼_x |projectionAverage f s x|` with respect to the revealed-coordinate mask.
* `CslibFrontier.BooleanAnalysis.expect_mul_decoder_le_erasureCorrelation`,
  `CslibFrontier.BooleanAnalysis.isOptimalDecoder_iff_eq_erasureCorrelation`: variational
  characterization of optimal decoders for `erasureCorrelation`.
* `CslibFrontier.BooleanAnalysis.exists_monotone_comp_add_of_isUnate`: every unate Boolean
  function becomes monotone after a suitable coordinate sign flip.
* `CslibFrontier.BooleanAnalysis.exists_comp_add_fourierCoeff_singleton_nonneg`: every Boolean
  function admits a coordinate sign flip making all degree-one Fourier coefficients nonnegative.
* `CslibFrontier.BooleanAnalysis.noiseOp_comp_add`,
  `CslibFrontier.BooleanAnalysis.noiseStability_comp_add`,
  `CslibFrontier.BooleanAnalysis.noiseStability_eq_bernoulliAverage_expect`: translation
  invariance and Bernoulli-mask representation of the noise operator and noise stability.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

section NoiseInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Bonami–Beckner noise operator `T_ρ` commutes with coordinate sign flips `x ↦ x + a`. -/
theorem noiseOp_comp_add (ρ : ℝ) (f : (ι → Bool) → ℝ) (a x : ι → Bool) :
    noiseOp ρ (fun y ↦ f (y + a)) x = noiseOp ρ f (x + a) := by
  simp only [noiseOp]
  congr 1
  funext P
  rw [add_right_comm]

/-- Noise stability `Stab_ρ` is invariant under coordinate sign flips `x ↦ x + a`. -/
theorem noiseStability_comp_add (ρ : ℝ) (f : (ι → Bool) → ℝ) (a : ι → Bool) :
    noiseStability ρ (fun y ↦ f (y + a)) = noiseStability ρ f := by
  simp only [noiseStability, noiseOp_comp_add]
  have h := Fintype.expect_add_left (fun y : ι → Bool ↦ f y * noiseOp ρ f y) a
  simpa only [add_comm a] using h

/-- Negating a real-valued function preserves its noise stability `Stab_ρ`. -/
theorem noiseStability_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ (fun x ↦ -f x) = noiseStability ρ f := by
  have h : (fun x ↦ -f x) = (fun x ↦ (-1 : ℝ) * f x) := funext fun x ↦ by ring
  simp only [noiseStability, h, noiseOp_const_mul]
  refine expect_congr rfl fun x _ ↦ by ring

/-- Noise stability at `ρ = 1 - 2 q` equals the Bernoulli average over flip masks `P` of
`𝔼_x [f x * f (x + P)]`. -/
theorem noiseStability_eq_bernoulliAverage_expect (q : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability (1 - 2 * q) f = bernoulliAverage q fun P ↦ 𝔼 x, f x * f (x + P) := by
  rw [noiseStability]
  simp only [noiseOp, show (1 - (1 - 2 * q)) / 2 = q by ring, ← bernoulliAverage_const_mul]
  exact (bernoulliAverage_expect_comm univ q fun P x ↦ f x * f (x + P)).symm

end NoiseInvariance

section ErasureCorrelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric binary erasure correlation functional `Φ_p[f]`: each coordinate is revealed
independently with probability `p` (erased with probability `1 - p`), and we average
`|𝔼[signVal (f x) | x_S]|` over the revealed mask `S` and revealed coordinates `x_S`. -/
noncomputable def erasureCorrelation (p : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  bernoulliAverage p fun s ↦ 𝔼 x, |projectionAverage (fun y ↦ signVal (f y)) s x|

/-- Unfolding identity for `erasureCorrelation` as a Bernoulli average over masks. -/
theorem erasureCorrelation_eq_bernoulliAverage (p : ℝ) (f : (ι → Bool) → Bool) :
    erasureCorrelation p f =
      bernoulliAverage p fun s ↦ 𝔼 x, |projectionAverage (fun y ↦ signVal (f y)) s x| := by
  rfl

/-- Marginal probability weight of an erased string `y : ι → Option Bool` under the symmetric
binary erasure source with non-erasure probability `p` (`none` has probability `1 - p`;
`some false` and `some true` each have probability `p / 2`). -/
noncomputable def sbesMarginalWeight (p : ℝ) (y : ι → Option Bool) : ℝ :=
  ∏ i : ι, match y i with | some _ => p / 2 | none => 1 - p

/-- Conditional expectation `𝔼[signVal (f x) | Y = y]` given an erased observation
`y : ι → Option Bool`, where `none` coordinates are resampled uniformly. -/
noncomputable def sbesCondExp (f : (ι → Bool) → Bool) (y : ι → Option Bool) : ℝ :=
  projectionAverage (fun x ↦ signVal (f x)) (fun i ↦ (y i).isSome) (fun i ↦ (y i).getD false)

/-- Equivalence between `erasureCorrelation` and the explicit `ι → Option Bool` symmetric binary
erasure source formula `∑_{y : ι → Option Bool} Pr[Y = y] * |𝔼[f(x) | Y = y]|`. -/
theorem erasureCorrelation_eq_sbes (p : ℝ) (f : (ι → Bool) → Bool) :
    erasureCorrelation p f = ∑ y : ι → Option Bool, sbesMarginalWeight p y * |sbesCondExp f y| := by
  let enc : (Σ s : ι → Bool, ({i // s i = true} → Bool)) ≃ (ι → Option Bool) :=
    { toFun := fun ⟨s, z⟩ i ↦ if h : s i = true then some (z ⟨i, h⟩) else none
      invFun := fun y ↦ ⟨fun i ↦ (y i).isSome, fun i ↦ (y i.1).get (by simpa using i.2)⟩
      left_inv := fun ⟨s, z⟩ ↦ by
        have hsi (i : ι) : (if h : s i = true then some (z ⟨i, h⟩) else none).isSome = s i := by
          by_cases h : s i = true <;> simp [h]
        have hs : (fun i ↦ (if h : s i = true then some (z ⟨i, h⟩) else none).isSome) = s :=
          funext hsi
        refine Sigma.ext hs ?_
        refine Function.hfunext (by dsimp only; simp_rw [hsi]) fun a b hab ↦ ?_
        have hval : a.1 = b.1 := by
          cases a with
          | mk i hi =>
            cases b with
            | mk j hj =>
              have hsub : ∀ {p q : ι → Prop} (hpq : p = q) (x : Subtype p) (y : Subtype q),
                  HEq x y → x.1 = y.1 := by
                rintro p _ rfl x _ rfl; rfl
              exact hsub (funext fun k ↦ by dsimp only; rw [hsi k]) ⟨i, hi⟩ ⟨j, hj⟩ hab
        have hbi : s a.1 = true := hval ▸ b.2
        have h1 : (if h : s a.1 = true then some (z ⟨a.1, h⟩) else none).get (by simpa using a.2) =
            z ⟨a.1, hbi⟩ := by
          simp [hbi]
        have h2 : (⟨a.1, hbi⟩ : {i // s i = true}) = b := Subtype.ext hval
        exact heq_of_eq (h1.trans (congrArg z h2))
      right_inv := fun y ↦ funext fun i ↦ by cases hy : y i <;> simp [hy] }
  rw [← Fintype.sum_equiv enc _ _ fun _ ↦ rfl, Fintype.sum_sigma, erasureCorrelation,
    bernoulliAverage]
  refine sum_congr rfl fun s _ ↦ ?_
  have hcond (z : {i // s i = true} → Bool) :
      sbesCondExp f (enc ⟨s, z⟩) = coordinateMarginal (fun x ↦ signVal (f x)) s z := by
    rw [sbesCondExp, projectionAverage_eq_coordinateMarginal,
      coordinateMarginal_eq_expect_completePattern, coordinateMarginal_eq_expect_completePattern]
    refine expect_congr rfl fun x _ ↦ congrArg (fun u ↦ signVal (f u)) (funext fun i ↦ ?_)
    by_cases h : s i = true <;> simp [enc, completePattern, h]
  have hwt (z : {i // s i = true} → Bool) :
      sbesMarginalWeight p (enc ⟨s, z⟩) =
        bernoulliWeight p s / (2 : ℝ) ^ Fintype.card {i // s i = true} := by
    rw [sbesMarginalWeight, bernoulliWeight]
    have hprod :
        ∏ i, (match enc ⟨s, z⟩ i with | some _ => p / 2 | none => 1 - p) =
          ∏ i, ((if s i = true then p else 1 - p) / (if s i = true then (2 : ℝ) else 1)) := by
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases h : s i = true <;> simp [enc, h]
    rw [hprod, prod_div_distrib]
    congr 1
    rw [prod_ite, prod_const_one, mul_one, prod_const, Fintype.card_subtype]
  simp_rw [hcond, hwt, div_mul_eq_mul_div, ← sum_div, ← mul_sum, expect_comp_projectionAverage,
    Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- Conditional expectation `projectionAverage` shifts cleanly under coordinate sign flips. -/
theorem projectionAverage_comp_add (f : (ι → Bool) → ℝ) (a s x : ι → Bool) :
    projectionAverage (fun y ↦ f (y + a)) s x = projectionAverage f s (x + a) := by
  simp only [projectionAverage]
  have hres (y : ι → Bool) : resample s y x + a = resample s (y + a) (x + a) := by
    funext i
    change ((if s i = true then x i else y i) ^^ a i) =
      if s i = true then (x i ^^ a i) else (y i ^^ a i)
    cases s i <;> rfl
  simp_rw [hres]
  have h := Fintype.expect_add_left (fun y ↦ f (resample s y (x + a))) a
  simpa only [add_comm a] using h

/-- `erasureCorrelation` is invariant under coordinate sign flips `x ↦ x + a`. -/
theorem erasureCorrelation_comp_add (p : ℝ) (f : (ι → Bool) → Bool) (a : ι → Bool) :
    erasureCorrelation p (fun x ↦ f (x + a)) = erasureCorrelation p f := by
  simp only [erasureCorrelation]
  congr 1
  funext s
  have hp (x : ι → Bool) :
      projectionAverage (fun y ↦ signVal (f (y + a))) s x =
        projectionAverage (fun y ↦ signVal (f y)) s (x + a) :=
    projectionAverage_comp_add (fun y ↦ signVal (f y)) a s x
  simp_rw [hp]
  have h := Fintype.expect_add_left
    (fun x ↦ |projectionAverage (fun y ↦ signVal (f y)) s x|) a
  simpa only [add_comm a] using h

/-- `erasureCorrelation` is invariant under output negation `x ↦ !f x`. -/
theorem erasureCorrelation_not (p : ℝ) (f : (ι → Bool) → Bool) :
    erasureCorrelation p (fun x ↦ !f x) = erasureCorrelation p f := by
  simp only [erasureCorrelation]
  congr 1
  funext s
  refine expect_congr rfl fun x _ ↦ ?_
  have hneg : projectionAverage (fun y ↦ signVal (!f y)) s x =
      -projectionAverage (fun y ↦ signVal (f y)) s x := by
    simp only [projectionAverage, signVal_not, expect_neg_distrib]
  rw [hneg, abs_neg]

/-- `erasureCorrelation` is invariant under coordinate equivalences `e : ι ≃ κ`. -/
theorem erasureCorrelation_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (p : ℝ) (f : (κ → Bool) → Bool) :
    erasureCorrelation p (fun x ↦ f (fun j ↦ x (e.symm j))) = erasureCorrelation p f := by
  simp only [erasureCorrelation]
  rw [← bernoulliAverage_reindex e p]
  congr 1
  funext s
  simp_rw [projectionAverage_reindex e (fun y ↦ signVal (f y))]
  exact Fintype.expect_comp_arrowCongr e
    (fun y ↦ |projectionAverage (fun z ↦ signVal (f z)) (fun j ↦ s (e.symm j)) y|)

/-- At `p = 0`, any balanced Boolean function has `erasureCorrelation 0 f = 0`. -/
theorem erasureCorrelation_zero_of_isBalanced {f : (ι → Bool) → Bool} (hf : IsBalanced f) :
    erasureCorrelation 0 f = 0 := by
  rw [erasureCorrelation, bernoulliAverage_zero]
  have h0 : 𝔼 y, signVal (f y) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, sum_signVal_eq_zero_iff.2 hf, zero_div]
  have hproj (x : ι → Bool) :
      projectionAverage (fun y ↦ signVal (f y)) (fun _ ↦ false) x = 0 := by
    simpa only [projectionAverage, resample_false] using h0
  simp [hproj]

/-- Tower-law / Jensen monotonicity of `𝔼_x |projectionAverage f s x|` with respect to the
revealed-coordinate mask `s ≤ t`. -/
theorem expect_abs_projectionAverage_mono (f : (ι → Bool) → ℝ) {s t : ι → Bool} (hst : s ≤ t) :
    (𝔼 x, |projectionAverage f s x|) ≤ 𝔼 x, |projectionAverage f t x| := by
  have htower (x : ι → Bool) :
      projectionAverage f s x = projectionAverage (projectionAverage f t) s x := by
    simp only [projectionAverage]
    have hres (y z : ι → Bool) :
        resample t z (resample s y x) = resample s (resample t z y) x := by
      funext i
      simp only [resample_apply]
      have hi := hst i
      cases hs : s i <;> cases ht : t i <;> simp_all [Bool.le_iff_imp]
    simp_rw [hres]
    rw [Finset.expect_comm]
    exact (expect_resample (fun w ↦ f (resample s w x)) t).symm
  calc (𝔼 x, |projectionAverage f s x|)
      = 𝔼 x, |projectionAverage (projectionAverage f t) s x| :=
        expect_congr rfl fun x _ ↦ congrArg abs (htower x)
    _ ≤ 𝔼 x, projectionAverage (fun z ↦ |projectionAverage f t z|) s x :=
        expect_le_expect fun x _ ↦ abs_expect_le _ _
    _ = 𝔼 x, |projectionAverage f t x| := expect_projectionAverage _ s

/-- A `[-1, 1]`-valued erasure decoder `g s x` depending only on the revealed bits `x_S` is
optimal for `f` if for every mask `s` and input `x`,
`g s x * projectionAverage (signVal ∘ f) s x = |projectionAverage (signVal ∘ f) s x|`. -/
structure IsOptimalDecoder (f : (ι → Bool) → Bool) (g : (ι → Bool) → (ι → Bool) → ℝ) : Prop where
  /-- The decoder output `g s x` depends only on coordinates where `s i = true`. -/
  depends_on : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y
  /-- The decoder is bounded in `[-1, 1]`. -/
  abs_le_one : ∀ s x, |g s x| ≤ 1
  /-- Pointwise optimality: `g` agrees with the sign of `projectionAverage (signVal ∘ f) s x`. -/
  mul_projectionAverage_eq_abs : ∀ s x,
    g s x * projectionAverage (fun y ↦ signVal (f y)) s x =
      |projectionAverage (fun y ↦ signVal (f y)) s x|

/-- Tower-law expectation identity: when `g s` depends only on coordinates revealed by `s`,
`𝔼_x [h x * g s x] = 𝔼_x [projectionAverage h s x * g s x]`. -/
theorem expect_mul_eq_expect_projectionAverage_mul (h : (ι → Bool) → ℝ)
    (g : (ι → Bool) → (ι → Bool) → ℝ)
    (hg_dep : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y) (s : ι → Bool) :
    𝔼 x, h x * g s x = 𝔼 x, projectionAverage h s x * g s x := by
  have h1 : 𝔼 x, h x * g s x = 𝔼 x, 𝔼 y, h (resample s y x) * g s (resample s y x) := by
    rw [← expect_resample (fun z ↦ h z * g s z) (fun i ↦ !s i)]
    refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ ?_
    rw [resample_not]
  rw [h1]
  refine expect_congr rfl fun x _ ↦ ?_
  have hgs (y : ι → Bool) : g s (resample s y x) = g s x :=
    hg_dep s _ _ fun i hi ↦ by simp [resample, hi]
  simp_rw [hgs, ← expect_mul, projectionAverage]

/-- Variational upper bound: for any `p ∈ [0, 1]` and any `[-1, 1]`-valued decoder `g` depending
only on the revealed bits `x_S`, `𝔼_{S ~ p} 𝔼_x [signVal (f x) * g S x] ≤ erasureCorrelation p f`.
-/
theorem expect_mul_decoder_le_erasureCorrelation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → Bool) (g : (ι → Bool) → (ι → Bool) → ℝ)
    (hg_dep : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y)
    (hg_bdd : ∀ s x, |g s x| ≤ 1) :
    bernoulliAverage p (fun s ↦ 𝔼 x, signVal (f x) * g s x) ≤ erasureCorrelation p f := by
  rw [erasureCorrelation]
  refine bernoulliAverage_mono hp0 hp1 fun s ↦ ?_
  rw [expect_mul_eq_expect_projectionAverage_mul _ g hg_dep s]
  refine expect_le_expect fun x _ ↦ ?_
  calc projectionAverage (fun y ↦ signVal (f y)) s x * g s x
      ≤ |projectionAverage (fun y ↦ signVal (f y)) s x * g s x| := le_abs_self _
    _ = |projectionAverage (fun y ↦ signVal (f y)) s x| * |g s x| := abs_mul _ _
    _ ≤ |projectionAverage (fun y ↦ signVal (f y)) s x| * 1 :=
        mul_le_mul_of_nonneg_left (hg_bdd s x) (abs_nonneg _)
    _ = |projectionAverage (fun y ↦ signVal (f y)) s x| := mul_one _

/-- For `p ∈ (0, 1)`, a `[-1, 1]`-valued decoder depending only on revealed bits satisfies
`IsOptimalDecoder f g` if and only if it attains `erasureCorrelation p f`. -/
theorem isOptimalDecoder_iff_eq_erasureCorrelation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (ι → Bool) → Bool) (g : (ι → Bool) → (ι → Bool) → ℝ)
    (hg_dep : ∀ s x y, (∀ i, s i = true → x i = y i) → g s x = g s y)
    (hg_bdd : ∀ s x, |g s x| ≤ 1) :
    IsOptimalDecoder f g ↔
      bernoulliAverage p (fun s ↦ 𝔼 x, signVal (f x) * g s x) = erasureCorrelation p f := by
  constructor
  · rintro ⟨_, _, hopt⟩
    rw [erasureCorrelation]
    congr 1
    funext s
    rw [expect_mul_eq_expect_projectionAverage_mul _ g hg_dep s]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [mul_comm, hopt s x]
  · intro heq
    refine ⟨hg_dep, hg_bdd, fun s x ↦ ?_⟩
    have hdiff :
        bernoulliAverage p (fun t ↦ 𝔼 z,
          (|projectionAverage (fun y ↦ signVal (f y)) t z| -
            g t z * projectionAverage (fun y ↦ signVal (f y)) t z)) = 0 := by
      simp_rw [expect_sub_distrib, bernoulliAverage_sub]
      have hlhs :
          bernoulliAverage p (fun t ↦ 𝔼 z, g t z * projectionAverage (fun y ↦ signVal (f y)) t z) =
            bernoulliAverage p (fun t ↦ 𝔼 z, signVal (f z) * g t z) := by
        congr 1
        funext t
        rw [expect_mul_eq_expect_projectionAverage_mul _ g hg_dep t]
        exact expect_congr rfl fun z _ ↦ mul_comm _ _
      rw [hlhs, heq, erasureCorrelation, sub_self]
    have hpt_nonneg (t z : ι → Bool) :
        0 ≤ |projectionAverage (fun y ↦ signVal (f y)) t z| -
          g t z * projectionAverage (fun y ↦ signVal (f y)) t z := by
      have h1 : g t z * projectionAverage (fun y ↦ signVal (f y)) t z ≤
          |g t z * projectionAverage (fun y ↦ signVal (f y)) t z| := le_abs_self _
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right (hg_bdd t z) (abs_nonneg (projectionAverage
        (fun y ↦ signVal (f y)) t z))
      linarith
    have hterm_zero :
        bernoulliWeight p s * 𝔼 z,
          (|projectionAverage (fun y ↦ signVal (f y)) s z| -
            g s z * projectionAverage (fun y ↦ signVal (f y)) s z) = 0 := by
      rw [bernoulliAverage] at hdiff
      exact (sum_eq_zero_iff_of_nonneg fun t _ ↦
        mul_nonneg (bernoulliWeight_pos hp0 hp1 t).le
          (expect_nonneg fun z _ ↦ hpt_nonneg t z)).1 hdiff s (mem_univ s)
    have hexp_zero :
        𝔼 z, (|projectionAverage (fun y ↦ signVal (f y)) s z| -
          g s z * projectionAverage (fun y ↦ signVal (f y)) s z) = 0 :=
      (mul_eq_zero.1 hterm_zero).resolve_left (bernoulliWeight_pos hp0 hp1 s).ne'
    have hx := (expect_eq_zero_iff_of_nonneg fun z _ ↦ hpt_nonneg s z).1 hexp_zero x (mem_univ x)
    linarith

end ErasureCorrelation

section SignFlipAlignments

/-- Every unate Boolean function on a finite cube becomes monotone after a coordinate sign flip
`x ↦ x + a`. -/
theorem exists_monotone_comp_add_of_isUnate {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsUnate f) :
    ∃ a : ι → Bool, Monotone fun x ↦ f (x + a) := by
  classical
  have := Fintype.ofFinite ι
  let a : ι → Bool := fun i ↦ decide (¬ ∀ x, f (Function.update x i false) ≤
    f (Function.update x i true))
  refine ⟨a, ?_⟩
  intro x y hxy
  have hstep (i : ι) (z : ι → Bool) :
      f (Function.update z i false + a) ≤ f (Function.update z i true + a) := by
    have hupd (b : Bool) : Function.update z i b + a = Function.update (z + a) i (b ^^ a i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Function.update_self]; rfl
      · simp only [Pi.add_apply, Function.update_of_ne hj]
    rw [hupd false, hupd true]
    by_cases hinc : ∀ w, f (Function.update w i false) ≤ f (Function.update w i true)
    · have hai : a i = false := decide_eq_false (not_not.2 hinc)
      rw [hai, Bool.xor_false, Bool.xor_false]
      exact hinc (z + a)
    · have hai : a i = true := decide_eq_true hinc
      have hdec : ∀ w, f (Function.update w i true) ≤ f (Function.update w i false) :=
        (hf i).resolve_left hinc
      rw [hai, Bool.false_xor, Bool.true_xor]
      exact hdec (z + a)
  suffices h : ∀ (S : Finset ι) (x y : ι → Bool), x ≤ y →
      (∀ i, x i ≠ y i → i ∈ S) → f (x + a) ≤ f (y + a) from
    h univ x y hxy fun i _ ↦ mem_univ i
  intro S
  induction S using Finset.induction with
  | empty =>
    intro x y _ hdiff
    have heq : x = y := funext fun i ↦ by
      by_contra hne; exact notMem_empty i (hdiff i hne)
    rw [heq]
  | insert i S hi ih =>
    intro x y hxy hdiff
    let x' : ι → Bool := Function.update x i (y i)
    have hxx' : f (x + a) ≤ f (x' + a) := by
      by_cases hxi : x i = y i
      · have : x' = x := Function.update_eq_self_iff.2 hxi.symm
        rw [this]
      · have hxy_i := hxy i
        have hx0 : x i = false := by
          cases hx : x i <;> cases hy : y i <;> simp_all [Bool.le_iff_imp]
        have hy1 : y i = true := by
          cases hy : y i <;> simp_all [Bool.le_iff_imp]
        have hxf : Function.update x i false = x := Function.update_eq_self_iff.2 hx0.symm
        have hxt : Function.update x i true = x' := by simp [x', hy1]
        rw [← hxf, ← hxt]
        exact hstep i x
    have hx'y : x' ≤ y := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [x']
      · simp [x', hj, hxy j]
    have hdiff' : ∀ j, x' j ≠ y j → j ∈ S := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; simp [x'] at hj
      have hxj : x j ≠ y j := by simpa [x', hji] using hj
      exact (mem_insert.1 (hdiff j hxj)).resolve_left hji
    exact hxx'.trans (ih x' y hx'y hdiff')

/-- Every Boolean function admits a coordinate sign-flip mask `a` making all degree-one Fourier
coefficients nonnegative. -/
theorem exists_comp_add_fourierCoeff_singleton_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ a : ι → Bool, ∀ i : ι, 0 ≤ fourierCoeff (fun x ↦ signVal (f (x + a))) {i} := by
  classical
  let a : ι → Bool := fun i ↦ decide (fourierCoeff (fun x ↦ signVal (f x)) {i} < 0)
  refine ⟨a, fun i ↦ ?_⟩
  have hfc :
      fourierCoeff (fun x ↦ signVal (f (x + a))) {i} =
        signVal (a i) * fourierCoeff (fun x ↦ signVal (f x)) {i} := by
    simp only [fourierCoeff, chi_singleton]
    have h1 :
        (𝔼 x : ι → Bool, signVal (f (x + a)) * signVal (x i)) =
          𝔼 y : ι → Bool, signVal (f y) * signVal ((y + a) i) := by
      have hl :
          (fun x : ι → Bool ↦ signVal (f (x + a)) * signVal (x i)) =
            fun x ↦ (fun y ↦ signVal (f y) * signVal ((y + a) i)) (a + x) := by
        funext x
        have hxa : a + x = x + a := add_comm a x
        have hax : (x + a + a) i = x i := by
          change ((x i ^^ a i) ^^ a i) = x i
          cases x i <;> cases a i <;> rfl
        dsimp only
        rw [hxa, hax]
      rw [hl]
      exact Fintype.expect_add_left (fun y : ι → Bool ↦ signVal (f y) * signVal ((y + a) i)) a
    rw [h1, mul_expect]
    refine expect_congr rfl fun y _ ↦ ?_
    change signVal (f y) * signVal (y i ^^ a i) = signVal (a i) * (signVal (f y) * signVal (y i))
    rw [signVal_xor]
    ring
  rw [hfc]
  by_cases hlt : fourierCoeff (fun x ↦ signVal (f x)) {i} < 0
  · have hai : a i = true := decide_eq_true hlt
    rw [hai, signVal_true]
    linarith
  · have hai : a i = false := decide_eq_false hlt
    rw [hai, signVal_false]
    linarith

end SignFlipAlignments

end CslibFrontier.BooleanAnalysis
