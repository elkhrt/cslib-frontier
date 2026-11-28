module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Dual Polynomials and Spectral Sensitivity Lower Bound for Approximate Degree

This module proves the dual polynomial characterization of approximate degree and the spectral
sensitivity lower bound on approximate degree for Boolean functions, unconditionally under
standard Lean axioms:

* **Dual polynomial method**: soundness (`dual_witness_lower_bound`) and Hahn–Banach strong LP
  duality completeness (`exists_dual_witness_signVal`) characterizing `approxDegree ε f` via
  `ℓ₁`-normalized real functions orthogonal to all low-degree Fourier characters.
* **Bernstein's inequality**: discrete orthogonality on shifted odd grids (`sum_exp_odd_grid`) and
  Bernstein's derivative bound at the origin for complex trigonometric polynomials
  (`bernstein_trig_poly_zero`).
* **Spectral sensitivity bound**: `(1 - 2 ε) · λ(f) ≤ (1 + 2 ε) · adeg_ε(f)`
  (`spectralSensitivity_le_of_approxDegree`), specializing at `ε = 1 / 3` to
  `λ(f) ≤ 5 · adeg(f)` (`spectralSensitivity_le_five_mul_approxDegree`).

## Main results

* `CslibFrontier.QueryComplexity.dual_witness_lower_bound`
* `CslibFrontier.QueryComplexity.exists_dual_witness_signVal`
* `CslibFrontier.QueryComplexity.sum_exp_odd_grid`
* `CslibFrontier.QueryComplexity.bernstein_trig_poly_zero`
* `CslibFrontier.QueryComplexity.spectralSensitivity_le_of_approxDegree`
* `CslibFrontier.QueryComplexity.spectralSensitivity_le_five_mul_approxDegree`
-/

public section

open scoped NNReal

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Dual polynomial soundness and Hahn–Banach completeness -/

/-- **Dual polynomial soundness**: if `ψ : {0,1}^n → ℝ` has `ℓ₁`-norm `1`, correlates
strictly more than `ε` with `f`, and is orthogonal to all characters `χ_T` of degree `|T| ≤ d`,
then `d + 1 ≤ adeg_ε(f)`. -/
theorem dual_witness_lower_bound {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    {ψ : BitString n → ℝ}
    (hL1 : ∑ x, |ψ x| = 1)
    (hcorr : (ε : ℝ) < ∑ x, ψ x * bitVal ℝ (f x))
    (hphd : ∀ T : Finset (Fin n), T.card ≤ d → ∑ x, ψ x * chi ℝ T x = 0) :
    d + 1 ≤ approxDegree ε f := by
  by_contra hlt
  have hle : approxDegree ε f ≤ d := by omega
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  have hp_d : p ∈ lowDegree ℝ (Fin n) d := lowDegree_mono hle hp
  have hp_sign : p ∈ signSpan ℝ (Fin n) d := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rwa [← lowDegree_eq_signSpan]
  have horth : ∑ x, ψ x * p x = 0 := by
    refine Submodule.span_induction (p := fun q _ => ∑ x, ψ x * q x = 0) ?_ ?_ ?_ ?_ hp_sign
    · rintro _ ⟨T, hT, rfl⟩
      exact hphd T hT
    · simp
    · intro q₁ q₂ _ _ h₁ h₂
      simp only [Pi.add_apply, mul_add, sum_add_distrib, h₁, h₂, add_zero]
    · intro c q _ hq
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ x, ψ x * (c * q x) = c * ∑ x, ψ x * q x := by
            rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [hq, mul_zero]
  have hbound : ∑ x, ψ x * bitVal ℝ (f x) ≤ ε := by
    calc ∑ x, ψ x * bitVal ℝ (f x)
        = ∑ x, ψ x * (bitVal ℝ (f x) - p x) := by
          simp only [mul_sub, sum_sub_distrib, horth, sub_zero]
      _ ≤ ∑ x, |ψ x * (bitVal ℝ (f x) - p x)| := sum_le_sum fun x _ => le_abs_self _
      _ = ∑ x, |ψ x| * |p x - bitVal ℝ (f x)| :=
          sum_congr rfl fun x _ => by rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ x, |ψ x| * (ε : ℝ) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpf x) (abs_nonneg _)
      _ = (∑ x, |ψ x|) * (ε : ℝ) := (sum_mul ..).symm
      _ = (ε : ℝ) := by rw [hL1, one_mul]
  linarith

/-- **Strong LP duality for approximate degree** (in `±1` convention): whenever
`d < approxDegree ε f`, there exists a dual witness `ψ : BitString n → ℝ` with `∑ |ψ| = 1`,
`2 ε < ∑ ψ(x) · signVal(f(x))`, and `∑ ψ(x) · χ_T(x) = 0` for all `|T| ≤ d`. -/
theorem exists_dual_witness_signVal {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    (h : d < approxDegree ε f) :
    ∃ ψ : BitString n → ℝ,
      (∑ x, |ψ x| = 1) ∧
      (2 * (ε : ℝ) < ∑ x, ψ x * signVal (f x)) ∧
      (∀ T : Finset (Fin n), T.card ≤ d → ∑ x, ψ x * chi ℝ T x = 0) := by
  classical
  let g : BitString n → ℝ := fun x => signVal (f x)
  let B : Set (BitString n → ℝ) := Metric.closedBall g (2 * (ε : ℝ))
  let V : Set (BitString n → ℝ) := (lowDegree ℝ (Fin n) d : Set (BitString n → ℝ))
  have hB_conv : Convex ℝ B := convex_closedBall g (2 * (ε : ℝ))
  have hB_comp : IsCompact B := isCompact_closedBall g (2 * (ε : ℝ))
  have hV_conv : Convex ℝ V := (lowDegree ℝ (Fin n) d).convex
  have hV_closed : IsClosed V := Submodule.isClosed_of_finiteDimensional (lowDegree ℝ (Fin n) d)
  have hdisj : Disjoint B V := by
    rw [Set.disjoint_left]
    intro q hqB hqV
    have hq_dist : ∀ x, |q x - signVal (f x)| ≤ 2 * (ε : ℝ) := by
      intro x
      have hdist : dist q g ≤ 2 * (ε : ℝ) := Metric.mem_closedBall.mp hqB
      have hx : dist (q x) (g x) ≤ dist q g := dist_le_pi_dist q g x
      simpa [Real.dist_eq, g] using hx.trans hdist
    let p : BitString n → ℝ := (2⁻¹ : ℝ) • (1 - q)
    have hp_mem : p ∈ lowDegree ℝ (Fin n) d :=
      Submodule.smul_mem _ _ (one_sub_mem_lowDegree hqV)
    have hp_approx : ∀ x, |p x - bitVal ℝ (f x)| ≤ ε := by
      intro x
      have heq : p x - bitVal ℝ (f x) = -(q x - signVal (f x)) / 2 := by
        simp only [p, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
          signVal_eq_one_sub_two_mul_bitVal]
        ring
      rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hq_dist x]
    exact (not_le_of_gt h) (approxDegree_le_of_mem_lowDegree hp_mem hp_approx)
  obtain ⟨L, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hB_conv hB_comp hV_conv hV_closed hdisj
  have hL_zero : ∀ p ∈ lowDegree ℝ (Fin n) d, L p = 0 := by
    intro p hp
    by_contra hne
    have hgt : ∀ t : ℝ, v < t * L p := fun t => by
      have htp : t • p ∈ V := Submodule.smul_mem _ t hp
      simpa [map_smul, smul_eq_mul] using hv (t • p) htp
    have hbad := hgt ((v - 1) / L p)
    rw [div_mul_cancel₀ _ hne] at hbad
    linarith
  have h0_gt : v < 0 := by
    have := hv 0 (Submodule.zero_mem _)
    simpa using this
  let w : BitString n → ℝ := fun x => -L (Pi.single x (1 : ℝ))
  have hw_eval : ∀ q : BitString n → ℝ, ∑ x, w x * q x = -L q := by
    intro q
    have hq : q = ∑ x, q x • Pi.single x (1 : ℝ) := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hq, map_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [w, map_smul, smul_eq_mul]
    ring
  let hpt : BitString n → ℝ := fun x => g x - (2 * (ε : ℝ)) * if 0 ≤ w x then 1 else -1
  have hhpt_mem : hpt ∈ B := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro x
    rw [Real.dist_eq]
    have hsub : hpt x - g x = -(2 * (ε : ℝ)) * if 0 ≤ w x then 1 else -1 := by
      simp only [hpt]; ring
    rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    split_ifs <;> simp
  have hL_hpt_neg : L hpt < 0 := (hu hpt hhpt_mem).trans (huv.trans h0_gt)
  have hpos_sum : 0 < ∑ x, w x * hpt x := by
    rw [hw_eval]
    linarith
  have hsum_hpt : ∑ x, w x * hpt x = (∑ x, w x * g x) - 2 * (ε : ℝ) * ∑ x, |w x| := by
    calc ∑ x, w x * hpt x
        = ∑ x, (w x * g x - 2 * (ε : ℝ) * |w x|) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hpt]
          split_ifs with hwx
          · rw [abs_of_nonneg hwx]; ring
          · rw [abs_of_neg (lt_of_not_ge hwx)]; ring
      _ = (∑ x, w x * g x) - 2 * (ε : ℝ) * ∑ x, |w x| := by
          rw [sum_sub_distrib, ← mul_sum]
  have hW_pos : 0 < ∑ x, |w x| := by
    by_contra hle
    have h0 : ∑ x, |w x| = 0 :=
      le_antisymm (le_of_not_gt hle) (sum_nonneg fun _ _ => abs_nonneg _)
    have hw0 : ∀ x, w x = 0 := fun x =>
      abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h0 x (mem_univ x))
    have : ∑ x, w x * hpt x = 0 := by simp [hw0]
    linarith
  let W : ℝ := ∑ x, |w x|
  refine ⟨fun x => w x / W, ?_, ?_, ?_⟩
  · calc ∑ x, |w x / W|
        = ∑ x, |w x| / W := sum_congr rfl fun x _ => by rw [abs_div, abs_of_pos hW_pos]
      _ = (∑ x, |w x|) / W := (sum_div ..).symm
      _ = 1 := div_self hW_pos.ne'
  · have : ∑ x, (w x / W) * signVal (f x) = (∑ x, w x * g x) / W := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => by simp only [g]; ring
    rw [this, lt_div_iff₀ hW_pos]
    linarith
  · intro T hT
    have hchi : chi ℝ T ∈ lowDegree ℝ (Fin n) d := lowDegree_mono hT (chi_mem_lowDegree T)
    calc ∑ x, (w x / W) * chi ℝ T x
        = (∑ x, w x * chi ℝ T x) / W := by
          rw [sum_div]; exact sum_congr rfl fun x _ => by ring
      _ = (-L (chi ℝ T)) / W := by rw [hw_eval]
      _ = 0 := by rw [hL_zero _ hchi, neg_zero, zero_div]

/-! ### Riesz interpolation identity and Bernstein's inequality for trigonometric polynomials -/

private theorem neg_one_pow_inv (j : ℕ) : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j :=
  inv_eq_of_mul_eq_one_left (by rw [← mul_pow]; norm_num)

/-- Discrete exponential orthogonality on the `2d`-point odd grid `(2j + 1) π / (2d)`. -/
theorem sum_exp_odd_grid (d : ℕ) (hd : 0 < d) (r : ℤ) :
    ∑ j ∈ range (2 * d),
        Complex.exp ((r : ℂ) * (((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) *
          Complex.I) =
      if (2 * (d : ℤ)) ∣ r then
        (2 * (d : ℂ)) * (-1 : ℂ) ^ (r / (2 * (d : ℤ))).natAbs
      else 0 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let θ0 : ℂ := ((Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ)
  let step : ℂ := Complex.exp ((r : ℂ) * (((Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I))
  have hterm : ∀ j : ℕ,
      Complex.exp ((r : ℂ) * (((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) *
        Complex.I) = Complex.exp ((r : ℂ) * θ0 * Complex.I) * step ^ j := by
    intro j
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [θ0]
    push_cast
    field_simp [hdC]
    ring
  simp_rw [hterm, ← mul_sum]
  by_cases hdiv : (2 * (d : ℤ)) ∣ r
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdiv
    have hstep1 : step = 1 := by
      simp only [step]
      have harg : ((2 * (d : ℤ) * m : ℤ) : ℂ) * (((Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hdC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hbase : Complex.exp (((2 * (d : ℤ) * m : ℤ) : ℂ) * θ0 * Complex.I) =
        (-1 : ℂ) ^ m.natAbs := by
      have harg : ((2 * (d : ℤ) * m : ℤ) : ℂ) * θ0 * Complex.I =
          (m : ℂ) * (Real.pi * Complex.I) := by
        simp only [θ0]
        push_cast
        field_simp [hdC]
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases Int.natAbs_eq m with hm | hm
      · conv_lhs => rw [hm, zpow_natCast]
      · conv_lhs => rw [hm, zpow_neg, zpow_natCast]
        exact neg_one_pow_inv m.natAbs
    have hquot : 2 * (d : ℤ) * m / (2 * (d : ℤ)) = m :=
      Int.mul_ediv_cancel_left m (by omega)
    rw [hstep1, hbase, hquot]
    simp [mul_comm]
  · simp only [hdiv, ↓reduceIte]
    have hstep_ne : step ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : (r : ℝ) / (d : ℝ) = 2 * (m : ℝ) := by
        have hI := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at hI
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have h1' : (r : ℝ) / (d : ℝ) * Real.pi = 2 * (m : ℝ) * Real.pi := by
          have : (r : ℝ) * (Real.pi / (d : ℝ)) = (m : ℝ) * (2 * Real.pi) := by linarith
          linarith [show (r : ℝ) / (d : ℝ) * Real.pi = (r : ℝ) * (Real.pi / (d : ℝ)) by ring,
            show 2 * (m : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by ring]
        exact mul_right_cancel₀ hpi h1'
      have hrm : r = 2 * (d : ℤ) * m := by
        have h' : (r : ℝ) = (2 * (d : ℤ) * m : ℤ) := by
          push_cast
          have := (div_eq_iff hdR).mp hre
          linarith
        exact_mod_cast h'
      exact hdiv ⟨m, hrm⟩
    have hpow : step ^ (2 * d) = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (2 * d : ℕ) * ((r : ℂ) * (((Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I)) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hdC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I r
    have hgeom : ∑ j ∈ range (2 * d), step ^ j = 0 := by
      have hmul := geom_sum_mul step (2 * d)
      rw [hpow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hstep_ne)
    rw [hgeom, mul_zero]

private theorem exp_d_mul_odd_grid (d : ℕ) (hd : 0 < d) (j : ℕ) :
    Complex.exp ((d : ℂ) * (((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) *
      Complex.I) = Complex.I * (-1 : ℂ) ^ j := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have harg : (d : ℂ) * (((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I + (j : ℂ) * (Real.pi * Complex.I) := by
    push_cast; field_simp [hdC]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

private theorem fejer_kernel_on_odd_grid (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : j < 2 * d) :
    (1 / (2 * (d : ℝ) * Real.sin (((2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)))) ^ 2) : ℂ) =
      ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
        ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          Complex.exp ((m : ℂ) *
            (((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let θ : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ))
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hθ_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hθ_lt : θ / 2 < Real.pi := by
    have hj' : (2 * (j : ℝ) + 1) < 4 * (d : ℝ) := by
      have : (j : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast hj
      linarith
    have h4d : 0 < 4 * (d : ℝ) := by positivity
    have hdiv : (2 * (j : ℝ) + 1) / (4 * (d : ℝ)) < 1 := (div_lt_one h4d).mpr hj'
    have heq : θ / 2 = (2 * (j : ℝ) + 1) / (4 * (d : ℝ)) * Real.pi := by dsimp [θ]; ring
    rw [heq]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hsin2 : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hcos : Real.cos θ = 1 := by
      have := congrArg Complex.re h1
      simpa [ζ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
    have : Real.sin (θ / 2) ^ 2 = 0 := by linarith
    exact hsin_ne (sq_eq_zero_iff.mp this)
  have hζd : ζ ^ d = Complex.I * (-1 : ℂ) ^ j := by
    rw [← Complex.exp_nat_mul]
    simpa [θ, mul_assoc] using exp_d_mul_odd_grid d hd j
  have hζinv_d : ζ⁻¹ ^ d = -Complex.I * (-1 : ℂ) ^ j := by
    rw [inv_pow, hζd, mul_inv, neg_one_pow_inv, Complex.inv_I]
  have hsq_geom : (∑ a ∈ range d, ζ ^ a) * (∑ b ∈ range d, ζ⁻¹ ^ b) =
      (2 : ℂ) / ((1 - ζ) * (1 - ζ⁻¹)) := by
    have h1 : (∑ a ∈ range d, ζ ^ a) * (ζ - 1) = ζ ^ d - 1 := geom_sum_mul ζ d
    have h2 : (∑ b ∈ range d, ζ⁻¹ ^ b) * (ζ⁻¹ - 1) = ζ⁻¹ ^ d - 1 := geom_sum_mul ζ⁻¹ d
    have h1' : (1 - ζ) * ∑ a ∈ range d, ζ ^ a = 1 - ζ ^ d := by linear_combination -h1
    have h2' : (1 - ζ⁻¹) * ∑ b ∈ range d, ζ⁻¹ ^ b = 1 - ζ⁻¹ ^ d := by linear_combination -h2
    have hne1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ_ne.symm
    have hne2 : 1 - ζ⁻¹ ≠ 0 := by
      intro h
      exact hζ_ne (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    rw [eq_div_iff (mul_ne_zero hne1 hne2)]
    calc (∑ a ∈ range d, ζ ^ a) * (∑ b ∈ range d, ζ⁻¹ ^ b) * ((1 - ζ) * (1 - ζ⁻¹))
        = ((1 - ζ) * ∑ a ∈ range d, ζ ^ a) * ((1 - ζ⁻¹) * ∑ b ∈ range d, ζ⁻¹ ^ b) := by ring
      _ = (1 - ζ ^ d) * (1 - ζ⁻¹ ^ d) := by rw [h1', h2']
      _ = (1 - Complex.I * (-1 : ℂ) ^ j) * (1 - (-Complex.I * (-1 : ℂ) ^ j)) := by
          rw [hζd, hζinv_d]
      _ = 1 - (Complex.I ^ 2) * ((-1 : ℂ) ^ j) ^ 2 := by ring
      _ = 2 := by
          rw [Complex.I_sq, ← pow_mul, mul_comm j 2, pow_mul]
          norm_num
  have hdenom : (1 - ζ) * (1 - ζ⁻¹) = (4 * Real.sin (θ / 2) ^ 2 : ℝ) := by
    have hζ_inv : ζ⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      simp only [ζ, ← Complex.exp_neg]; congr 1; push_cast; ring
    have hmul : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hsum : ζ + ζ⁻¹ = (2 * Real.cos θ : ℝ) := by
      rw [hζ_inv]
      simp only [ζ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    calc (1 - ζ) * (1 - ζ⁻¹) = 1 + ζ * ζ⁻¹ - (ζ + ζ⁻¹) := by ring
      _ = 2 - (2 * Real.cos θ : ℝ) := by rw [hmul, hsum]; norm_num
      _ = (2 - 2 * Real.cos θ : ℝ) := by push_cast; ring
      _ = (4 * Real.sin (θ / 2) ^ 2 : ℝ) := by rw [hsin2]
  have hfejer : ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
      ((d - m.natAbs : ℕ) : ℂ) * ζ ^ m =
      (∑ a ∈ range d, ζ ^ a) * (∑ b ∈ range d, ζ⁻¹ ^ b) := by
    rw [sum_mul]
    simp_rw [mul_sum]
    have hpair : ∑ a ∈ range d, ∑ b ∈ range d, ζ ^ a * ζ⁻¹ ^ b =
        ∑ p ∈ range d ×ˢ range d, ζ ^ ((p.1 : ℤ) - (p.2 : ℤ)) := by
      rw [sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [zpow_sub₀ (Complex.exp_ne_zero _), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hpair]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1))
      (fun p hp => by simp only [mem_product, mem_range] at hp; simp only [mem_Icc]; omega)]
    refine sum_congr rfl fun m hm => ?_
    have hcard : #{p ∈ range d ×ˢ range d | (p.1 : ℤ) - (p.2 : ℤ) = m} = d - m.natAbs := by
      have hm' := mem_Icc.mp hm
      by_cases hnonneg : 0 ≤ m
      · have hm_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hnonneg
        rw [← Finset.card_range (d - m.natAbs)]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          exact Prod.ext (by omega) h
        · intro b hb
          simp only [mem_range] at hb
          refine ⟨(b + m.natAbs, b), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_range]
          omega
      · have hm_eq : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)
        rw [← Finset.card_range (d - m.natAbs)]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          exact Prod.ext h (by omega)
        · intro a ha
          simp only [mem_range] at ha
          refine ⟨(a, a + m.natAbs), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_range]
          omega
    calc ((d - m.natAbs : ℕ) : ℂ) * ζ ^ m
        = ∑ _p ∈ (range d ×ˢ range d).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m), ζ ^ m := by
          rw [sum_const, nsmul_eq_mul, hcard]
      _ = ∑ p ∈ (range d ×ˢ range d).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m),
            ζ ^ ((p.1 : ℤ) - (p.2 : ℤ)) :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  have hdiv : (∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
      ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      ((∑ a ∈ range d, ζ ^ a) * (∑ b ∈ range d, ζ⁻¹ ^ b)) / (d : ℂ) := by
    rw [← hfejer, sum_div]
    refine sum_congr rfl fun m hm => ?_
    have hm_le : m.natAbs ≤ d := by have := mem_Icc.mp hm; omega
    have hexp : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) = ζ ^ m := by
      simp only [ζ, ← Complex.exp_int_mul, mul_assoc]
    rw [hexp, Nat.cast_sub hm_le]
    push_cast
    field_simp [hdC]
  rw [show (2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)) = θ / 2 by dsimp [θ]; ring]
  change (1 / (2 * (d : ℝ) * Real.sin (θ / 2) ^ 2) : ℂ) =
    ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
      ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)
  rw [hdiv, hsq_geom, hdenom]
  have hsinC : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  push_cast
  field_simp [hdC, hsinC]
  norm_num

private theorem riesz_interp_basis (d : ℕ) (hd : 0 < d) (k : ℤ) (hk : k ∈ Icc (-(d : ℤ)) d) :
    ∑ j ∈ range (2 * d),
      ((-1 : ℂ) ^ j *
        (1 / (4 * (d : ℝ) * Real.sin (((2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)))) ^ 2) : ℂ)) *
        Complex.exp ((k : ℂ) *
          (((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * Complex.I := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let θ : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ))
  have hneg1 (j : ℕ) : (-1 : ℂ) ^ j =
      (Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) -
        Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I)) / (2 * Complex.I) := by
    have hplus : Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) = Complex.I * (-1 : ℂ) ^ j :=
      exp_d_mul_odd_grid d hd j
    have hminus : Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I) =
        -Complex.I * (-1 : ℂ) ^ j := by
      rw [show -(d : ℂ) * (θ j : ℂ) * Complex.I = -((d : ℂ) * (θ j : ℂ) * Complex.I) by ring,
        Complex.exp_neg, hplus, mul_inv, Complex.inv_I, neg_one_pow_inv]
    rw [hplus, hminus]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  have hstep1 : ∑ j ∈ range (2 * d),
      ((-1 : ℂ) ^ j *
        (1 / (4 * (d : ℝ) * Real.sin (((2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)))) ^ 2) : ℂ)) *
        Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) =
      (1 / (4 * Complex.I)) * ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
        ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ((∑ j ∈ range (2 * d),
              Complex.exp ((((k + m + d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I)) -
           (∑ j ∈ range (2 * d),
              Complex.exp ((((k + m - d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I))) := by
    have hterm : ∀ j ∈ range (2 * d),
        ((-1 : ℂ) ^ j *
          (1 / (4 * (d : ℝ) * Real.sin (((2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)))) ^ 2) : ℂ)) *
          Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) =
        (1 / (4 * Complex.I)) * ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
          ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
            (Complex.exp ((((k + m + d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I) -
             Complex.exp ((((k + m - d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I)) := by
      intro j hj
      have hhalf : (1 / (4 * (d : ℝ) *
          Real.sin (((2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)))) ^ 2) : ℂ) =
          (1 / 2 : ℂ) *
            (1 / (2 * (d : ℝ) *
              Real.sin (((2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)))) ^ 2) : ℂ) := by
        ring
      rw [hhalf, fejer_kernel_on_odd_grid d hd j (mem_range.mp hj), hneg1 j]
      rw [mul_sum, mul_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have hplus : Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp ((m : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp ((((k + m + d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hminus : Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp ((m : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp ((((k + m - d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      change ((Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) -
              Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I)) / (2 * Complex.I) *
            ((1 / 2 : ℂ) * (((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
              Complex.exp ((m : ℂ) * (θ j : ℂ) * Complex.I)))) *
            Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) = _
      calc _ = (1 / (4 * Complex.I)) * ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
              (Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) *
                Complex.exp ((m : ℂ) * (θ j : ℂ) * Complex.I) *
                Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) -
               Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I) *
                Complex.exp ((m : ℂ) * (θ j : ℂ) * Complex.I) *
                Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I)) := by ring
        _ = (1 / (4 * Complex.I)) * (((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
              (Complex.exp ((((k + m + d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I) -
               Complex.exp ((((k + m - d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I))) := by
            rw [hplus, hminus]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sum, sum_sub_distrib]
  rw [hstep1]
  have hk_bounds := mem_Icc.mp hk
  have hsum_plus : ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
      ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        (∑ j ∈ range (2 * d), Complex.exp ((((k + m + d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I)) =
      -(2 * (k : ℂ)) := by
    dsimp only [θ]
    simp_rw [sum_exp_odd_grid d hd]
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · rw [sum_eq_single (-(d : ℤ) - k)]
      · have hzero : k + (-(d : ℤ) - k) + d = 0 := by ring
        rw [hzero]
        simp only [dvd_zero, ↓reduceIte, Int.zero_ediv, Int.natAbs_zero, pow_zero, mul_one]
        have habsR : ((-(d : ℤ) - k).natAbs : ℝ) = (d : ℝ) + (k : ℝ) := by
          have h1 : ((-(d : ℤ) - k).natAbs : ℤ) = (d : ℤ) + k := by
            rw [show -(d : ℤ) - k = -(d + k) by ring, Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (by omega)
          have h2 := congrArg (Int.cast (R := ℝ)) h1
          simpa using h2
        rw [habsR]; push_cast; field_simp [hdC]; ring
      · intro m hm hne
        have hmb := mem_Icc.mp hm
        have hndiv : ¬ (2 * (d : ℤ)) ∣ (k + m + d) := by
          rintro ⟨q, hq⟩
          have : q = 0 := by nlinarith
          subst this; omega
        simp only [hndiv, ↓reduceIte, mul_zero]
      · intro hnot; exfalso; apply hnot; simp only [mem_Icc]; omega
    · simp only [Int.cast_zero, mul_zero, neg_zero, zero_add]
      refine sum_eq_zero fun m hm => ?_
      have hmb := mem_Icc.mp hm
      have hndiv : ¬ (2 * (d : ℤ)) ∣ (m + d) := by
        rintro ⟨q, hq⟩
        have : q ≤ 0 ∨ 1 ≤ q := by omega
        rcases this with h0 | h1 <;> nlinarith
      simp only [hndiv, ↓reduceIte, mul_zero]
    · rw [sum_eq_single ((d : ℤ) - k)]
      · have h2d : k + ((d : ℤ) - k) + d = 2 * (d : ℤ) := by ring
        rw [h2d]
        simp only [dvd_rfl, ↓reduceIte, Int.ediv_self (by omega : (2 * (d : ℤ)) ≠ 0),
          Int.natAbs_one, pow_one]
        have habsR : (((d : ℤ) - k).natAbs : ℝ) = (d : ℝ) - (k : ℝ) := by
          have h1 : (((d : ℤ) - k).natAbs : ℤ) = (d : ℤ) - k := Int.natAbs_of_nonneg (by omega)
          have h2 := congrArg (Int.cast (R := ℝ)) h1
          simpa using h2
        rw [habsR]; push_cast; field_simp [hdC]; ring
      · intro m hm hne
        have hmb := mem_Icc.mp hm
        have hndiv : ¬ (2 * (d : ℤ)) ∣ (k + m + d) := by
          rintro ⟨q, hq⟩
          have : q ≤ 0 ∨ q = 1 ∨ 2 ≤ q := by omega
          rcases this with h0 | rfl | h2
          · nlinarith
          · omega
          · nlinarith
        simp only [hndiv, ↓reduceIte, mul_zero]
      · intro hnot; exfalso; apply hnot; simp only [mem_Icc]; omega
  have hsum_minus : ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
      ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        (∑ j ∈ range (2 * d), Complex.exp ((((k + m - d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I)) =
      2 * (k : ℂ) := by
    dsimp only [θ]
    simp_rw [sum_exp_odd_grid d hd]
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · rw [sum_eq_single (-(d : ℤ) - k)]
      · have h2d : k + (-(d : ℤ) - k) - d = -(2 * (d : ℤ)) := by ring
        rw [h2d]
        simp only [dvd_neg.mpr dvd_rfl, ↓reduceIte, Int.neg_ediv_of_dvd dvd_rfl,
          Int.ediv_self (by omega : (2 * (d : ℤ)) ≠ 0), Int.natAbs_neg, Int.natAbs_one, pow_one]
        have habsR : ((-(d : ℤ) - k).natAbs : ℝ) = (d : ℝ) + (k : ℝ) := by
          have h1 : ((-(d : ℤ) - k).natAbs : ℤ) = (d : ℤ) + k := by
            rw [show -(d : ℤ) - k = -(d + k) by ring, Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (by omega)
          have h2 := congrArg (Int.cast (R := ℝ)) h1
          simpa using h2
        rw [habsR]; push_cast; field_simp [hdC]; ring
      · intro m hm hne
        have hmb := mem_Icc.mp hm
        have hndiv : ¬ (2 * (d : ℤ)) ∣ (k + m - d) := by
          rintro ⟨q, hq⟩
          have : q ≤ -2 ∨ q = -1 ∨ 0 ≤ q := by omega
          rcases this with h2 | rfl | h0
          · nlinarith
          · omega
          · nlinarith
        simp only [hndiv, ↓reduceIte, mul_zero]
      · intro hnot; exfalso; apply hnot; simp only [mem_Icc]; omega
    · simp only [Int.cast_zero, mul_zero, zero_add]
      refine sum_eq_zero fun m hm => ?_
      have hmb := mem_Icc.mp hm
      have hndiv : ¬ (2 * (d : ℤ)) ∣ (m - d) := by
        rintro ⟨q, hq⟩
        have : q ≤ -1 ∨ 0 ≤ q := by omega
        rcases this with h1 | h0 <;> nlinarith
      simp only [hndiv, ↓reduceIte, mul_zero]
    · rw [sum_eq_single ((d : ℤ) - k)]
      · have h0 : k + ((d : ℤ) - k) - d = 0 := by ring
        rw [h0]
        simp only [dvd_zero, ↓reduceIte, Int.zero_ediv, Int.natAbs_zero, pow_zero, mul_one]
        have habsR : (((d : ℤ) - k).natAbs : ℝ) = (d : ℝ) - (k : ℝ) := by
          have h1 : (((d : ℤ) - k).natAbs : ℤ) = (d : ℤ) - k := Int.natAbs_of_nonneg (by omega)
          have h2 := congrArg (Int.cast (R := ℝ)) h1
          simpa using h2
        rw [habsR]; push_cast; field_simp [hdC]; ring
      · intro m hm hne
        have hmb := mem_Icc.mp hm
        have hndiv : ¬ (2 * (d : ℤ)) ∣ (k + m - d) := by
          rintro ⟨q, hq⟩
          have : q = 0 := by nlinarith
          subst this; omega
        simp only [hndiv, ↓reduceIte, mul_zero]
      · intro hnot; exfalso; apply hnot; simp only [mem_Icc]; omega
  have hdiff : ∑ m ∈ Icc (-((d : ℤ) - 1)) ((d : ℤ) - 1),
      ((1 - (m.natAbs : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        ((∑ j ∈ range (2 * d), Complex.exp ((((k + m + d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I)) -
         (∑ j ∈ range (2 * d), Complex.exp ((((k + m - d : ℤ) : ℂ)) * (θ j : ℂ) * Complex.I))) =
      -(4 * (k : ℂ)) := by
    simp_rw [mul_sub, sum_sub_distrib, hsum_plus, hsum_minus]
    ring
  rw [hdiff]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  rw [Complex.I_sq]
  ring

/-- **Bernstein's inequality for complex trigonometric polynomials at `0`**:
if `‖∑_{k=-d}^d c_k e^{i k θ}‖ ≤ M` for all `θ ∈ ℝ`, then `‖∑_{k=-d}^d k c_k‖ ≤ d · M`. -/
theorem bernstein_trig_poly_zero {d : ℕ} (c : ℤ → ℂ) {M : ℝ}
    (hbound : ∀ θ : ℝ,
      ‖∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ≤ M) :
    ‖∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k‖ ≤ (d : ℝ) * M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let θ : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ))
  let w : ℕ → ℝ := fun j => 1 / (4 * (d : ℝ) * Real.sin (θ j / 2) ^ 2)
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j => by dsimp [w]; positivity
  have hident : (∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k) * Complex.I =
      ∑ j ∈ range (2 * d), ((-1 : ℂ) ^ j * (w j : ℂ)) *
        (∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I)) := by
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hbasis' : ∑ j ∈ range (2 * d),
        ((-1 : ℂ) ^ j * (w j : ℂ)) * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) =
        (k : ℂ) * Complex.I := by
      rw [← riesz_interp_basis d hd k hk]
      refine sum_congr rfl fun j _ => ?_
      have hθ_half : (2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)) = θ j / 2 := by
        dsimp [θ]; ring
      dsimp [w, θ]
      rw [← hθ_half]
      push_cast
      rfl
    calc (k : ℂ) * c k * Complex.I = c k * ((k : ℂ) * Complex.I) := by ring
      _ = c k * ∑ j ∈ range (2 * d),
            ((-1 : ℂ) ^ j * (w j : ℂ)) * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) := by
          rw [← hbasis']
      _ = ∑ j ∈ range (2 * d),
            ((-1 : ℂ) ^ j * (w j : ℂ)) *
              (c k * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I)) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hsum_w : ∑ j ∈ range (2 * d), w j = (d : ℝ) := by
    have hbasis_w : ∀ k ∈ Icc (-(d : ℤ)) d,
        ∑ j ∈ range (2 * d),
          ((-1 : ℂ) ^ j * (w j : ℂ)) * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) =
          (k : ℂ) * Complex.I := by
      intro k hk
      rw [← riesz_interp_basis d hd k hk]
      refine sum_congr rfl fun j _ => ?_
      have hθ_half : (2 * (j : ℝ) + 1) * Real.pi / (4 * (d : ℝ)) = θ j / 2 := by
        dsimp [θ]; ring
      dsimp [w, θ]
      rw [← hθ_half]
      push_cast
      rfl
    have h1 := hbasis_w (d : ℤ) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have h2 := hbasis_w (-(d : ℤ)) (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hsub : ∑ j ∈ range (2 * d),
        ((-1 : ℂ) ^ j * (w j : ℂ)) *
          (Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) -
           Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I)) =
        2 * (d : ℂ) * Complex.I := by
      have h' : ∑ j ∈ range (2 * d),
          ((-1 : ℂ) ^ j * (w j : ℂ)) *
            (Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) -
             Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I)) =
          (∑ j ∈ range (2 * d), ((-1 : ℂ) ^ j * (w j : ℂ)) *
            Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I)) -
          (∑ j ∈ range (2 * d), ((-1 : ℂ) ^ j * (w j : ℂ)) *
            Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I)) := by
        simp_rw [mul_sub, sum_sub_distrib]
      rw [h']
      have h2' : ∑ j ∈ range (2 * d), ((-1 : ℂ) ^ j * (w j : ℂ)) *
          Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I) = -(d : ℂ) * Complex.I := by
        simpa [Int.cast_neg, Int.cast_natCast] using h2
      have h1' : ∑ j ∈ range (2 * d), ((-1 : ℂ) ^ j * (w j : ℂ)) *
          Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) = (d : ℂ) * Complex.I := by
        simpa [Int.cast_natCast] using h1
      rw [h1', h2']; ring
    have hterm_eq : ∀ j ∈ range (2 * d),
        ((-1 : ℂ) ^ j * (w j : ℂ)) *
          (Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) -
           Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I)) =
        (w j : ℂ) * (2 * Complex.I) := by
      intro j _
      have hplus : Complex.exp ((d : ℂ) * (θ j : ℂ) * Complex.I) = Complex.I * (-1 : ℂ) ^ j :=
        exp_d_mul_odd_grid d hd j
      have hminus : Complex.exp (-(d : ℂ) * (θ j : ℂ) * Complex.I) =
          -Complex.I * (-1 : ℂ) ^ j := by
        rw [show -(d : ℂ) * (θ j : ℂ) * Complex.I = -((d : ℂ) * (θ j : ℂ) * Complex.I) by ring,
          Complex.exp_neg, hplus, mul_inv, Complex.inv_I, neg_one_pow_inv]
      rw [hplus, hminus]
      have hsq : ((-1 : ℂ) ^ j) * ((-1 : ℂ) ^ j) = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (2 * Complex.I * (w j : ℂ)) * hsq
    rw [sum_congr rfl hterm_eq, ← sum_mul] at hsub
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hC : (∑ j ∈ range (2 * d), (w j : ℂ)) = (d : ℂ) := by
      apply mul_right_cancel₀ h2I
      linear_combination hsub
    exact_mod_cast hC
  calc ‖∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k‖
      = ‖(∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k) * Complex.I‖ := by
        rw [norm_mul, Complex.norm_I, mul_one]
    _ = ‖∑ j ∈ range (2 * d), ((-1 : ℂ) ^ j * (w j : ℂ)) *
          (∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I))‖ := by
        rw [hident]
    _ ≤ ∑ j ∈ range (2 * d), ‖((-1 : ℂ) ^ j * (w j : ℂ)) *
          (∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ range (2 * d), w j * M := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hw_nonneg j)]
        exact mul_le_mul_of_nonneg_left (hbound (θ j)) (hw_nonneg j)
    _ = (∑ j ∈ range (2 * d), w j) * M := (sum_mul ..).symm
    _ = (d : ℝ) * M := by rw [hsum_w]

/-! ### Spectral sensitivity lower bound on approximate degree -/

private theorem laplacian_fourier_eq {n : ℕ} (u : BitString n → ℝ) (x : BitString n) :
    (∑ S : Finset (Fin n), (#S : ℝ) * fourierCoeff u S * chi ℝ S x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, (u x - u (Function.update x i (!x i))) := by
  have hchi_lap (S : Finset (Fin n)) :
      (1 / 2 : ℝ) * ∑ i : Fin n, (chi ℝ S x - chi ℝ S (Function.update x i (!x i))) =
        (#S : ℝ) * chi ℝ S x := by
    have hterm : ∀ i : Fin n,
        chi ℝ S x - chi ℝ S (Function.update x i (!x i)) =
          if i ∈ S then 2 * chi ℝ S x else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [chi_update_of_mem hi, chi_eq_prod_signVal,
          show S = insert i (S.erase i) from (insert_erase hi).symm,
          prod_insert (notMem_erase i S), ← chi_eq_prod_signVal]
        cases x i <;> simp [signVal] <;> ring
      · simp only [hi, ↓reduceIte, chi_update_of_notMem hi, sub_self]
    simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  symm
  calc (1 / 2 : ℝ) * ∑ i : Fin n, (u x - u (Function.update x i (!x i)))
      = (1 / 2 : ℝ) * ∑ i : Fin n,
          ((∑ S, fourierCoeff u S * chi ℝ S x) -
           (∑ S, fourierCoeff u S * chi ℝ S (Function.update x i (!x i)))) := by
        congr 1; refine sum_congr rfl fun i _ => by
          rw [sum_fourierCoeff_mul_chi, sum_fourierCoeff_mul_chi]
    _ = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ S,
          fourierCoeff u S * (chi ℝ S x - chi ℝ S (Function.update x i (!x i))) := by
        congr 1; refine sum_congr rfl fun i _ => by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
    _ = ∑ S, fourierCoeff u S *
          ((1 / 2 : ℝ) * ∑ i : Fin n, (chi ℝ S x - chi ℝ S (Function.update x i (!x i)))) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun S _ => by rw [← mul_sum]; ring
    _ = ∑ S, (#S : ℝ) * fourierCoeff u S * chi ℝ S x := by
        refine sum_congr rfl fun S _ => by rw [hchi_lap S]; ring

private theorem sum_fourier_shift_bound {n d : ℕ} {q : BitString n → ℝ}
    (hq : q ∈ lowDegree ℝ (Fin n) d) {M : ℝ} (hM : 0 ≤ M) (hqM : ∀ x, |q x| ≤ M)
    (u w : BitString n → ℝ) :
    |(1 / 2 : ℝ) * ∑ x, ∑ i : Fin n, (q x - q (Function.update x i (!x i))) *
        u x * w (Function.update x i (!x i))| ≤
      (d : ℝ) * M * √(∑ x, u x ^ 2) * √(∑ x, w x ^ 2) := by
  let A : Finset (Fin n) → Finset (Fin n) → ℝ := fun S T =>
    ∑ x, q x * (fourierCoeff u S * chi ℝ S x) * (fourierCoeff w T * chi ℝ T x)
  let c : ℤ → ℂ := fun k =>
    ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      if ((#S : ℤ) - (#T : ℤ)) = k then (A S T : ℂ) else 0
  have hA_zero : ∀ S T : Finset (Fin n), d < ((#S : ℤ) - (#T : ℤ)).natAbs → A S T = 0 := by
    intro S T hgt
    have hsd : d < #(symmDiff S T) := by
      have hs : #S = #(S ∩ T) + #(S \ T) := (card_inter_add_card_sdiff S T).symm
      have ht : #T = #(T ∩ S) + #(T \ S) := (card_inter_add_card_sdiff T S).symm
      have hsd_eq : #(symmDiff S T) = #(S \ T) + #(T \ S) := by
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
      rw [inter_comm] at ht
      omega
    have hfq : fourierCoeff q (symmDiff S T) = 0 := fourierCoeff_eq_zero_of_mem_lowDegree hq hsd
    have hsum_q : ∑ x, q x * chi ℝ (symmDiff S T) x = 0 := by
      rw [fourierCoeff_eq_sum] at hfq
      exact (div_eq_zero_iff.mp hfq).resolve_right (by positivity)
    calc A S T
        = fourierCoeff u S * fourierCoeff w T * ∑ x, q x * chi ℝ (symmDiff S T) x := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [← chi_mul_chi S T x]
          ring
      _ = 0 := by rw [hsum_q, mul_zero]
  have hG_eval : ∀ θ : ℝ,
      (∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ x : BitString n, (q x : ℂ) *
          (∑ S : Finset (Fin n),
            (fourierCoeff u S * chi ℝ S x : ℂ) * Complex.exp ((#S : ℂ) * (θ : ℂ) * Complex.I)) *
          (∑ T : Finset (Fin n),
            (fourierCoeff w T * chi ℝ T x : ℂ) *
              Complex.exp (-(#T : ℂ) * (θ : ℂ) * Complex.I)) := by
    intro θ
    have h1 : (∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          (A S T : ℂ) * Complex.exp (((#S : ℤ) - (#T : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      simp only [c, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : ((#S : ℤ) - (#T : ℤ)) ∈ Icc (-(d : ℤ)) d
      · rw [sum_eq_single ((#S : ℤ) - (#T : ℤ))]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hST).elim
      · have hgt : d < ((#S : ℤ) - (#T : ℤ)).natAbs := by
          simp only [mem_Icc, not_and_or, not_le] at hST
          omega
        rw [hA_zero S T hgt]
        simp
    rw [h1]
    have h2 : ∀ x : BitString n,
        (q x : ℂ) *
          (∑ S : Finset (Fin n),
            (fourierCoeff u S * chi ℝ S x : ℂ) * Complex.exp ((#S : ℂ) * (θ : ℂ) * Complex.I)) *
          (∑ T : Finset (Fin n),
            (fourierCoeff w T * chi ℝ T x : ℂ) * Complex.exp (-(#T : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          ((q x * (fourierCoeff u S * chi ℝ S x) * (fourierCoeff w T * chi ℝ T x) : ℝ) : ℂ) *
            Complex.exp (((#S : ℤ) - (#T : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      intro x
      rw [mul_sum (s := univ) (a := (q x : ℂ)), sum_mul]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun T _ => ?_
      have hexp : Complex.exp ((#S : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(#T : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp (((#S : ℤ) - (#T : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [← hexp]
      push_cast
      ring
    simp_rw [h2]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    simp only [A, Complex.ofReal_sum, sum_mul]
  have hparseval : ∀ (v : BitString n → ℝ) (φ : Finset (Fin n) → ℝ),
      ∑ x : BitString n,
        ‖∑ S : Finset (Fin n),
          (fourierCoeff v S * chi ℝ S x : ℂ) * Complex.exp ((φ S : ℂ) * Complex.I)‖ ^ 2 =
        ∑ x : BitString n, v x ^ 2 := by
    intro v φ
    let a : Finset (Fin n) → ℂ := fun S =>
      (fourierCoeff v S : ℂ) * Complex.exp ((φ S : ℂ) * Complex.I)
    have hsq : ∀ x : BitString n,
        (‖∑ S, a S * (chi ℝ S x : ℂ)‖ ^ 2 : ℂ) =
          ∑ S, ∑ T, a S * starRingEnd ℂ (a T) * ((chi ℝ S x * chi ℝ T x : ℝ) : ℂ) := by
      intro x
      rw [← Complex.mul_conj', map_sum, sum_mul]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun T _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      push_cast; ring
    have hsumC : (∑ x : BitString n,
        (‖∑ S, (fourierCoeff v S * chi ℝ S x : ℂ) * Complex.exp ((φ S : ℂ) * Complex.I)‖ ^ 2 : ℂ)) =
        (∑ x : BitString n, (v x ^ 2 : ℂ)) := by
      have hlhs : ∀ x : BitString n,
          ∑ S, (fourierCoeff v S * chi ℝ S x : ℂ) * Complex.exp ((φ S : ℂ) * Complex.I) =
            ∑ S, a S * (chi ℝ S x : ℂ) := fun x =>
        sum_congr rfl fun S _ => by simp only [a]; ring
      simp_rw [hlhs, hsq]
      rw [sum_comm]
      calc ∑ S, ∑ x, ∑ T, a S * starRingEnd ℂ (a T) * ((chi ℝ S x * chi ℝ T x : ℝ) : ℂ)
          = ∑ S, ∑ T, a S * starRingEnd ℂ (a T) *
              ((∑ x, chi ℝ S x * chi ℝ T x : ℝ) : ℂ) := by
            refine sum_congr rfl fun S _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun T _ => by rw [← mul_sum, Complex.ofReal_sum]
        _ = ∑ S, a S * starRingEnd ℂ (a S) * ((2 ^ n : ℝ) : ℂ) := by
            refine sum_congr rfl fun S _ => ?_
            rw [sum_eq_single S]
            · have hS : ∑ x : BitString n, chi ℝ S x * chi ℝ S x = 2 ^ n := by
                simp [chi_mul_self]
              rw [hS]
            · intro T _ hTS
              have h0 : ∑ x : BitString n, chi ℝ S x * chi ℝ T x = 0 := by
                have h := expect_chi_mul_chi S T
                simp only [hTS.symm, ↓reduceIte, Finset.expect_eq_sum_div_card] at h
                have hcard : (Fintype.card (BitString n) : ℝ) ≠ 0 := by
                  simp
                exact (div_eq_zero_iff.mp h).resolve_right hcard
              rw [h0]; simp
            · simp
        _ = (2 ^ n : ℂ) * ∑ S, (fourierCoeff v S ^ 2 : ℂ) := by
            rw [mul_sum]
            refine sum_congr rfl fun S _ => ?_
            have ha : a S * starRingEnd ℂ (a S) = (fourierCoeff v S ^ 2 : ℂ) := by
              rw [Complex.mul_conj']
              simp only [a, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
                Real.norm_eq_abs]
              rw [← Complex.ofReal_pow, sq_abs]
              push_cast; rfl
            rw [ha]; push_cast; ring
        _ = ∑ x : BitString n, (v x ^ 2 : ℂ) := by
            have hp : ∑ S : Finset (Fin n), fourierCoeff v S ^ 2 =
                (∑ x : BitString n, v x ^ 2) / 2 ^ n := by
              have h := (expect_sq_eq_sum_fourierCoeff_sq v).symm
              rw [Finset.expect_eq_sum_div_card] at h
              simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                Nat.cast_pow, Nat.cast_ofNat] at h
              exact h
            have hpC : (∑ S : Finset (Fin n), (fourierCoeff v S ^ 2 : ℂ)) =
                (∑ x : BitString n, (v x ^ 2 : ℂ)) / (2 ^ n : ℂ) := by
              exact_mod_cast hp
            have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n two_ne_zero
            rw [hpC, mul_div_cancel₀ _ h2n]
    exact_mod_cast hsumC
  have hG_bound : ∀ θ : ℝ,
      ‖∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        M * √(∑ x, u x ^ 2) * √(∑ x, w x ^ 2) := by
    intro θ
    rw [hG_eval θ]
    let U : BitString n → ℝ := fun x =>
      ‖∑ S, (fourierCoeff u S * chi ℝ S x : ℂ) * Complex.exp ((#S : ℂ) * (θ : ℂ) * Complex.I)‖
    let W : BitString n → ℝ := fun x =>
      ‖∑ T, (fourierCoeff w T * chi ℝ T x : ℂ) * Complex.exp (-(#T : ℂ) * (θ : ℂ) * Complex.I)‖
    have hU : ∑ x, U x ^ 2 = ∑ x, u x ^ 2 := by
      simpa [U] using hparseval u (fun S => (#S : ℝ) * θ)
    have hW : ∑ x, W x ^ 2 = ∑ x, w x ^ 2 := by
      have h' := hparseval w (fun T => -((#T : ℝ) * θ))
      have heq : ∀ x : BitString n,
          W x = ‖∑ T, (fourierCoeff w T * chi ℝ T x : ℂ) *
            Complex.exp (((-(#T : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := by
        intro x; simp only [W]
        congr 1; refine sum_congr rfl fun T _ => ?_
        congr 2; push_cast; ring
      simpa [heq] using h'
    calc ‖∑ x, (q x : ℂ) * _ * _‖
        ≤ ∑ x, ‖(q x : ℂ) *
            (∑ S, (fourierCoeff u S * chi ℝ S x : ℂ) *
              Complex.exp ((#S : ℂ) * (θ : ℂ) * Complex.I)) *
            (∑ T, (fourierCoeff w T * chi ℝ T x : ℂ) *
              Complex.exp (-(#T : ℂ) * (θ : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ = ∑ x, |q x| * (U x * W x) := sum_congr rfl fun x _ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      _ ≤ ∑ x, M * (U x * W x) := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hqM x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M * ∑ x, U x * W x := (mul_sum ..).symm
      _ ≤ M * (√(∑ x, U x ^ 2) * √(∑ x, W x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          exact Real.sum_mul_le_sqrt_mul_sqrt univ U W
      _ = M * √(∑ x, u x ^ 2) * √(∑ x, w x ^ 2) := by rw [hU, hW, mul_assoc]
  have hbern := bernstein_trig_poly_zero c hG_bound
  have hcomm : (∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k) =
      (((1 / 2 : ℝ) * ∑ x, ∑ i : Fin n, (q x - q (Function.update x i (!x i))) *
        u x * w (Function.update x i (!x i)) : ℝ) : ℂ) := by
    have h1 : (∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), (((#S : ℝ) - (#T : ℝ)) * A S T : ℂ) := by
      simp only [c, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : ((#S : ℤ) - (#T : ℤ)) ∈ Icc (-(d : ℤ)) d
      · rw [sum_eq_single ((#S : ℤ) - (#T : ℤ))]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hST).elim
      · have hgt : d < ((#S : ℤ) - (#T : ℤ)).natAbs := by
          simp only [mem_Icc, not_and_or, not_le] at hST
          omega
        rw [hA_zero S T hgt]
        simp
    rw [h1]
    suffices hreal : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        ((#S : ℝ) - (#T : ℝ)) * A S T =
        (1 / 2 : ℝ) * ∑ x, ∑ i : Fin n, (q x - q (Function.update x i (!x i))) *
          u x * w (Function.update x i (!x i)) by
      have : (∑ S : Finset (Fin n), ∑ T : Finset (Fin n), (((#S : ℝ) - (#T : ℝ)) * A S T : ℂ)) =
          ((∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            ((#S : ℝ) - (#T : ℝ)) * A S T : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, hreal]
    have hexpand : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        ((#S : ℝ) - (#T : ℝ)) * A S T =
        ∑ x : BitString n, q x *
          ((∑ S, (#S : ℝ) * fourierCoeff u S * chi ℝ S x) * w x -
           u x * (∑ T, (#T : ℝ) * fourierCoeff w T * chi ℝ T x)) := by
      simp only [A, mul_sum]
      rw [sum_comm]
      conv_lhs =>
        arg 2; ext S; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hu := sum_fourierCoeff_mul_chi u x
      have hw := sum_fourierCoeff_mul_chi w x
      rw [← hu, ← hw]
      simp only [mul_sub, sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
    rw [hexpand]
    simp_rw [laplacian_fourier_eq]
    have hcancel : ∀ x : BitString n,
        q x * (((1 / 2 : ℝ) * ∑ i : Fin n, (u x - u (Function.update x i (!x i)))) * w x -
          u x * ((1 / 2 : ℝ) * ∑ i : Fin n, (w x - w (Function.update x i (!x i))))) =
        (1 / 2 : ℝ) * ∑ i : Fin n,
          (q x * u x * w (Function.update x i (!x i)) -
           q x * u (Function.update x i (!x i)) * w x) := by
      intro x
      simp only [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    simp_rw [hcancel, ← mul_sum]
    congr 1
    simp_rw [sum_sub_distrib]
    rw [sum_comm (f := fun x i => q x * u (Function.update x i (!x i)) * w x)]
    have hswap : ∑ i : Fin n, ∑ x : BitString n, q x * u (Function.update x i (!x i)) * w x =
        ∑ i : Fin n, ∑ x : BitString n,
          q (Function.update x i (!x i)) * u x * w (Function.update x i (!x i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_update_not i (fun x => q x * u (Function.update x i (!x i)) * w x)]
      refine sum_congr rfl fun x _ => by
        simp only [Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self]
    rw [hswap, sum_comm (f := fun i x => q (Function.update x i (!x i)) * u x *
      w (Function.update x i (!x i))), ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [hcomm, Complex.norm_real, Real.norm_eq_abs] at hbern
  linarith

/-- **General spectral sensitivity lower bound on `ε`-approximate degree**:
for every Boolean function `f` and `ε : ℝ≥0`, `(1 - 2 ε) · λ(f) ≤ (1 + 2 ε) · adeg_ε(f)`. -/
theorem spectralSensitivity_le_of_approxDegree {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    (1 - 2 * (ε : ℝ)) * spectralSensitivity f ≤
      (1 + 2 * (ε : ℝ)) * (approxDegree ε f : ℝ) := by
  by_cases hε : (1 : ℝ) - 2 * (ε : ℝ) ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hε (spectralSensitivity_nonneg f)).trans (by positivity)
  have hεpos : 0 < 1 - 2 * (ε : ℝ) := lt_of_not_ge hε
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  let q : BitString n → ℝ := fun x => p x - 1 / 2
  have hq_mem : q ∈ lowDegree ℝ (Fin n) (approxDegree ε f) :=
    Submodule.sub_mem _ hp (const_mem_lowDegree _ (1 / 2))
  have hq_bound : ∀ x, |q x| ≤ 1 / 2 + (ε : ℝ) := by
    intro x
    have h1 := abs_le.1 (hpf x)
    rw [abs_le]
    cases hfx : f x <;> simp only [hfx, bitVal_false, bitVal_true] at h1 <;>
      exact ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq_gap : ∀ x y, f x = true → f y = false → 1 - 2 * (ε : ℝ) ≤ q x - q y := by
    intro x y hx hy
    have h1 := abs_le.1 (hpf x)
    have h2 := abs_le.1 (hpf y)
    simp only [hx, bitVal_true] at h1
    simp only [hy, bitVal_false] at h2
    dsimp [q]; linarith
  have hK_nonneg : 0 ≤ ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) * (approxDegree ε f : ℝ) := by
    positivity
  have hspec : spectralSensitivity f ≤
      ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ))) * (approxDegree ε f : ℝ) := by
    refine spectralSensitivity_le_of_forall_sum_le hK_nonneg fun u w hu hw hu1 hw1 => ?_
    let u₁ : BitString n → ℝ := fun x => if f x then u x else 0
    let u₀ : BitString n → ℝ := fun x => if f x then 0 else u x
    let w₁ : BitString n → ℝ := fun x => if f x then w x else 0
    let w₀ : BitString n → ℝ := fun x => if f x then 0 else w x
    have hsplit (a b : BitString n → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        (1 / 2 : ℝ) * (1 - 2 * (ε : ℝ)) *
          ∑ x, ∑ i ∈ sensitiveCoords f x,
            (if f x then a x else 0) *
              (if f (Function.update x i (!x i)) then 0 else b (Function.update x i (!x i))) ≤
          (approxDegree ε f : ℝ) * (1 / 2 + (ε : ℝ)) *
            √(∑ x, (if f x then a x else 0) ^ 2) * √(∑ x, (if f x then 0 else b x) ^ 2) := by
      let a₁ : BitString n → ℝ := fun x => if f x then a x else 0
      let b₀ : BitString n → ℝ := fun x => if f x then 0 else b x
      have hterm_le : ∀ x (i : Fin n),
          (1 - 2 * (ε : ℝ)) *
            (if i ∈ sensitiveCoords f x then a₁ x * b₀ (Function.update x i (!x i)) else 0) ≤
            (q x - q (Function.update x i (!x i))) * a₁ x * b₀ (Function.update x i (!x i)) := by
        intro x i
        by_cases hfx : f x = true
        · by_cases hfy : f (Function.update x i (!x i)) = false
          · have hsens : i ∈ sensitiveCoords f x := by
              rw [mem_sensitiveCoords, IsSensitiveCoord, hfx, hfy]; decide
            simp only [hsens, ↓reduceIte]
            have hnn : 0 ≤ a₁ x * b₀ (Function.update x i (!x i)) := by
              simp only [a₁, b₀, hfx, hfy, ↓reduceIte, Bool.false_eq_true]
              exact mul_nonneg (ha x) (hb _)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (hq_gap x _ hfx hfy) hnn
          · have hfy' : f (Function.update x i (!x i)) = true := Bool.eq_true_of_not_eq_false hfy
            simp [b₀, hfy']
        · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
          simp [a₁, hfx']
      have hsum_le : (1 / 2 : ℝ) * (1 - 2 * (ε : ℝ)) *
          ∑ x, ∑ i ∈ sensitiveCoords f x, a₁ x * b₀ (Function.update x i (!x i)) ≤
          (1 / 2 : ℝ) * ∑ x, ∑ i : Fin n,
            (q x - q (Function.update x i (!x i))) * a₁ x * b₀ (Function.update x i (!x i)) := by
        rw [mul_assoc, mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine sum_le_sum fun x _ => ?_
        have hrew : ∑ i ∈ sensitiveCoords f x,
              (1 - 2 * (ε : ℝ)) * (a₁ x * b₀ (Function.update x i (!x i))) =
            ∑ i : Fin n, (1 - 2 * (ε : ℝ)) *
              (if i ∈ sensitiveCoords f x then a₁ x * b₀ (Function.update x i (!x i)) else 0) := by
          simp_rw [mul_ite, mul_zero, sum_ite_mem, univ_inter]
        rw [mul_sum, hrew]
        exact sum_le_sum fun i _ => hterm_le x i
      have hbern := sum_fourier_shift_bound hq_mem (by positivity) hq_bound a₁ b₀
      exact hsum_le.trans ((le_abs_self _).trans hbern)
    have h1 := hsplit u w hu hw
    have h2 := hsplit w u hw hu
    have h2_swap : ∑ x, ∑ i ∈ sensitiveCoords f x,
        (if f x then w x else 0) *
          (if f (Function.update x i (!x i)) then 0 else u (Function.update x i (!x i))) =
        ∑ x, ∑ i ∈ sensitiveCoords f x,
          (if f x then 0 else u x) *
            (if f (Function.update x i (!x i)) then w (Function.update x i (!x i)) else 0) := by
      have h := sum_sum_sensitiveCoords_update f
        (fun i x =>
          (if f (Function.update x i (!x i)) then w (Function.update x i (!x i)) else 0) *
          (if f x then 0 else u x))
      have hsimp : ∑ x, ∑ i ∈ sensitiveCoords f x,
          (if f (Function.update (Function.update x i (!x i)) i
              (!(Function.update x i (!x i) i)))
            then w (Function.update (Function.update x i (!x i)) i
              (!(Function.update x i (!x i) i)))
            else 0) *
          (if f (Function.update x i (!x i)) then 0 else u (Function.update x i (!x i))) =
          ∑ x, ∑ i ∈ sensitiveCoords f x,
            (if f x then w x else 0) *
              (if f (Function.update x i (!x i)) then 0 else u (Function.update x i (!x i))) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => by
          simp only [Function.update_self, Bool.not_not, Function.update_idem,
            Function.update_eq_self]
      rw [← hsimp, h]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_comm _ _
    have htotal : ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) =
        (∑ x, ∑ i ∈ sensitiveCoords f x,
          (if f x then u x else 0) *
            (if f (Function.update x i (!x i)) then 0 else w (Function.update x i (!x i)))) +
        (∑ x, ∑ i ∈ sensitiveCoords f x,
          (if f x then 0 else u x) *
            (if f (Function.update x i (!x i)) then w (Function.update x i (!x i)) else 0)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hne : f (Function.update x i (!x i)) ≠ f x := mem_sensitiveCoords.mp hi
      cases hfx : f x <;> cases hfy : f (Function.update x i (!x i)) <;> simp_all
    have hcs : √(∑ x, u₁ x ^ 2) * √(∑ x, w₀ x ^ 2) +
        √(∑ x, w₁ x ^ 2) * √(∑ x, u₀ x ^ 2) ≤ 1 := by
      have hu_sum : (∑ x, u₁ x ^ 2) + (∑ x, u₀ x ^ 2) = 1 := by
        rw [← sum_add_distrib, ← hu1]
        exact sum_congr rfl fun x _ => by cases hfx : f x <;> simp [u₁, u₀, hfx]
      have hw_sum : (∑ x, w₁ x ^ 2) + (∑ x, w₀ x ^ 2) = 1 := by
        rw [← sum_add_distrib, ← hw1]
        exact sum_congr rfl fun x _ => by cases hfx : f x <;> simp [w₁, w₀, hfx]
      have h_am1 : 2 * (√(∑ x, u₁ x ^ 2) * √(∑ x, w₀ x ^ 2)) ≤
          (∑ x, u₁ x ^ 2) + (∑ x, w₀ x ^ 2) := by
        have hsq := sq_nonneg (√(∑ x, u₁ x ^ 2) - √(∑ x, w₀ x ^ 2))
        rw [sub_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        linarith
      have h_am2 : 2 * (√(∑ x, w₁ x ^ 2) * √(∑ x, u₀ x ^ 2)) ≤
          (∑ x, w₁ x ^ 2) + (∑ x, u₀ x ^ 2) := by
        have hsq := sq_nonneg (√(∑ x, w₁ x ^ 2) - √(∑ x, u₀ x ^ 2))
        rw [sub_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        linarith
      linarith
    have hcomb : (1 / 2 : ℝ) * (1 - 2 * (ε : ℝ)) *
        ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) ≤
        (approxDegree ε f : ℝ) * (1 / 2 + (ε : ℝ)) * 1 := by
      rw [htotal, mul_add, ← h2_swap]
      calc _ ≤ (approxDegree ε f : ℝ) * (1 / 2 + (ε : ℝ)) * √(∑ x, u₁ x ^ 2) * √(∑ x, w₀ x ^ 2) +
               (approxDegree ε f : ℝ) * (1 / 2 + (ε : ℝ)) * √(∑ x, w₁ x ^ 2) * √(∑ x, u₀ x ^ 2) :=
            add_le_add h1 h2
        _ = (approxDegree ε f : ℝ) * (1 / 2 + (ε : ℝ)) *
              (√(∑ x, u₁ x ^ 2) * √(∑ x, w₀ x ^ 2) + √(∑ x, w₁ x ^ 2) * √(∑ x, u₀ x ^ 2)) := by
            ring
        _ ≤ (approxDegree ε f : ℝ) * (1 / 2 + (ε : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hεpos]
    linarith
  have := (le_div_iff₀ hεpos).mp (by simpa [div_mul_eq_mul_div] using hspec)
  linarith

/-- **Spectral sensitivity lower bound on approximate degree**: for every Boolean function `f`,
`λ(f) ≤ 5 · adeg(f)`. -/
theorem spectralSensitivity_le_five_mul_approxDegree {n : ℕ} (f : BooleanFunction n) :
    spectralSensitivity f ≤ 5 * (approxDegree (1 / 3) f : ℝ) := by
  have h := spectralSensitivity_le_of_approxDegree (1 / 3) f
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  linarith

end CslibFrontier.QueryComplexity
