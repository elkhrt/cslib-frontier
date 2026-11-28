module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert-Valued Hypercontractivity on Finite Product Spaces

Self-contained proof of Efron–Stein product-space hypercontractivity for vector-valued functions
over arbitrary finite product probability spaces `(∏ i : Fin n, Ω i, ∏ i, μ i)` taking values in
a finite-dimensional weighted complex inner-product space:

- `klmBeta`, `klmBeta_pos`: noise-scaling parameter controlling the Efron–Stein derivative weights.
- `klm_one_coord_hilbert`: one-coordinate `L^{2q}` hypercontractive inequality for weighted complex
  vectors.
- `prodNoise`, `esDeriv`, `esDerivL2Sq`: product Bonami–Beckner noise operator and iterated
  Efron–Stein derivatives.
- `klm_product_hilbert`, `klm_product_complex`: full multi-coordinate `L^{2q}` hypercontractivity
  bounds for Hilbert-valued and complex-valued functions.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open scoped BigOperators

section ProductHypercontractivity

/-! ### Scaling Parameter `β` and Elementary One-Variable Inequality -/

/-- Noise-scaling parameter `β(q, ρ) = ρ √(2q) (1 + 4(q - 1) / ln(ρ⁻¹ (2q)^{-1/2}))`. -/
@[expose] noncomputable def klmBeta (q : ℕ) (ρ : ℝ) : ℝ :=
  ρ * Real.sqrt (2 * q) * (1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹))

lemma klmBeta_pos {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < (3 * Real.sqrt (2 * q))⁻¹) : 0 < klmBeta q ρ := by
  have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hsq : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.2 h2q
  have harg : 3 < ρ⁻¹ * (Real.sqrt (2 * q))⁻¹ := by
    have h1 : 3 * Real.sqrt (2 * q) < ρ⁻¹ :=
      (lt_inv_comm₀ hρ0 (show 0 < 3 * Real.sqrt (2 * q) by positivity)).1 hρ1
    calc 3 = (3 * Real.sqrt (2 * q)) * (Real.sqrt (2 * q))⁻¹ := by field_simp
      _ < ρ⁻¹ * (Real.sqrt (2 * q))⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.2 hsq)
  have hlog : 0 < Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := Real.log_pos (by linarith)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq; linarith
  unfold klmBeta
  have hinner : 0 < 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := by
    have : 0 ≤ 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := by positivity
    linarith
  positivity

/-- One-variable calculus bound underlying the one-coordinate hypercontractive inequality:
for `q ≥ 2`, `0 < ρ < (3 √(2q))⁻¹`, and `t ≥ 0`,
`(1 + t)^{2q} - 1 - 2q t ≤ (q / ρ^2) t^2 + (klmBeta q ρ / √(2q) · t / ρ)^{2q}`. -/
private lemma klm_one_var_real_ineq {q : ℕ} (hq : 2 ≤ q) {ρ t : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < (3 * Real.sqrt (2 * q))⁻¹) (ht : 0 ≤ t) :
    (1 + t) ^ (2 * q) - 1 - 2 * (q : ℝ) * t ≤
      ((q : ℝ) / ρ ^ 2) * t ^ 2 + (klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t) ^ (2 * q) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2q : (0 : ℝ) < 2 * (q : ℝ) := by linarith
  have hsq : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.2 h2q
  have harg : 3 < ρ⁻¹ * (Real.sqrt (2 * q))⁻¹ := by
    have h1 : 3 * Real.sqrt (2 * q) < ρ⁻¹ :=
      (lt_inv_comm₀ hρ0 (show 0 < 3 * Real.sqrt (2 * q) by positivity)).1 hρ1
    calc 3 = (3 * Real.sqrt (2 * q)) * (Real.sqrt (2 * q))⁻¹ := by field_simp
      _ < ρ⁻¹ * (Real.sqrt (2 * q))⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.2 hsq)
  have hlogA : 0 < Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := Real.log_pos (by linarith)
  set R : ℝ := ((2 * (q : ℝ) - 1) * ρ ^ 2)⁻¹
  have hR_ge : (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) ^ 2 ≤ R := by
    have hsq2 : (Real.sqrt (2 * q)) ^ 2 = 2 * (q : ℝ) := Real.sq_sqrt h2q.le
    have hA2 : (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) ^ 2 = (2 * (q : ℝ) * ρ ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow, inv_pow, hsq2, ← mul_inv, mul_comm]
    rw [hA2]
    exact inv_anti₀ (by nlinarith [sq_pos_of_pos hρ0]) (by nlinarith [sq_pos_of_pos hρ0])
  have hR_gt1 : 1 < R := by
    have h9 : (9 : ℝ) < (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) ^ 2 := by nlinarith
    linarith
  have hlogR_ge : 2 * Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) ≤ Real.log R := by
    have h := Real.log_le_log (by positivity) hR_ge
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogR_pos : 0 < Real.log R := by linarith
  set K₀ : ℝ := 1 + (2 * (q : ℝ) - 2) / Real.log R
  have hK₀_le : K₀ ≤ klmBeta q ρ / (ρ * Real.sqrt (2 * q)) := by
    unfold klmBeta
    have hne : ρ * Real.sqrt (2 * q) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne]
    dsimp only [K₀]
    have hdiv : (2 * (q : ℝ) - 2) / Real.log R ≤
        ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := by
      rw [div_le_div_iff₀ hlogR_pos hlogA]
      nlinarith
    have h4 : ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) ≤
        4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := by
      rw [div_le_div_iff_of_pos_right hlogA]; linarith
    linarith
  have hK₀_pos : 0 < K₀ := by
    have hq2 : (0 : ℝ) ≤ 2 * (q : ℝ) - 2 := by linarith
    have : 0 ≤ (2 * (q : ℝ) - 2) / Real.log R := div_nonneg hq2 hlogR_pos.le
    linarith
  set τ : ℝ := Real.log R / (2 * (q : ℝ) - 2)
  have hτ_pos : 0 < τ := div_pos hlogR_pos (by linarith)
  by_cases htτ : t ≤ τ
  · -- On `[0, τ]`, `g(s) = (1 + s)^{2q} - 1 - 2q s - (q/ρ^2) s^2` has `g'' ≤ 0`, `g'(0) = 0`.
    let g : ℝ → ℝ := fun s => (1 + s) ^ (2 * q) - 1 - 2 * (q : ℝ) * s - ((q : ℝ) / ρ ^ 2) * s ^ 2
    let g' : ℝ → ℝ := fun s =>
      2 * (q : ℝ) * (1 + s) ^ (2 * q - 1) - 2 * (q : ℝ) - 2 * ((q : ℝ) / ρ ^ 2) * s
    let g'' : ℝ → ℝ := fun s =>
      2 * (q : ℝ) * (2 * (q : ℝ) - 1) * (1 + s) ^ (2 * q - 2) - 2 * ((q : ℝ) / ρ ^ 2)
    have hdg : ∀ s, HasDerivAt g (g' s) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ (2 * q))
          (((2 * q : ℕ) : ℝ) * (1 + s) ^ (2 * q - 1) * 1) s :=
        ((hasDerivAt_id s).const_add 1).pow (2 * q)
      have h2 : HasDerivAt (fun x : ℝ => 2 * (q : ℝ) * x) (2 * (q : ℝ) * 1) s :=
        (hasDerivAt_id s).const_mul (2 * (q : ℝ))
      have h3 : HasDerivAt (fun x : ℝ => ((q : ℝ) / ρ ^ 2) * x ^ 2)
          (((q : ℝ) / ρ ^ 2) * (2 * s ^ 1)) s :=
        ((hasDerivAt_pow 2 s)).const_mul ((q : ℝ) / ρ ^ 2)
      convert ((h1.sub_const 1).sub h2).sub h3 using 1
      simp only [g', Nat.cast_mul, Nat.cast_ofNat, pow_one]; ring
    have hdg' : ∀ s, HasDerivAt g' (g'' s) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => 2 * (q : ℝ) * (1 + x) ^ (2 * q - 1))
          (2 * (q : ℝ) * (((2 * q - 1 : ℕ) : ℝ) * (1 + s) ^ (2 * q - 1 - 1) * 1)) s :=
        (((hasDerivAt_id s).const_add 1).pow (2 * q - 1)).const_mul (2 * (q : ℝ))
      have h2 : HasDerivAt (fun x : ℝ => 2 * ((q : ℝ) / ρ ^ 2) * x)
          (2 * ((q : ℝ) / ρ ^ 2) * 1) s :=
        (hasDerivAt_id s).const_mul (2 * ((q : ℝ) / ρ ^ 2))
      convert (h1.sub_const (2 * (q : ℝ))).sub h2 using 1
      have hsub : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hexp : 2 * q - 1 - 1 = 2 * q - 2 := by omega
      rw [hsub, hexp]; dsimp only [g'']; ring
    have hg''_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) τ, g'' s ≤ 0 := by
      intro s hs
      have h1s : 1 + s ≤ Real.exp τ :=
        (show 1 + s ≤ Real.exp s by linarith [Real.add_one_le_exp s]).trans (Real.exp_le_exp.2 hs.2)
      have hpow : (1 + s) ^ (2 * q - 2) ≤ R := by
        calc (1 + s) ^ (2 * q - 2)
            ≤ (Real.exp τ) ^ (2 * q - 2) := pow_le_pow_left₀ (by linarith [hs.1]) h1s _
          _ = Real.exp (((2 * q - 2 : ℕ) : ℝ) * τ) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (Real.log R) := by
              congr 1
              have hcast : ((2 * q - 2 : ℕ) : ℝ) = 2 * (q : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
              rw [hcast]
              dsimp only [τ]
              have hne : 2 * (q : ℝ) - 2 ≠ 0 := by linarith
              rw [mul_div_cancel₀ _ hne]
          _ = R := Real.exp_log (by linarith)
      have hmul : 2 * (q : ℝ) * (2 * (q : ℝ) - 1) * (1 + s) ^ (2 * q - 2) ≤
          2 * (q : ℝ) * (2 * (q : ℝ) - 1) * R :=
        mul_le_mul_of_nonneg_left hpow (by nlinarith)
      have hR_eq : 2 * (q : ℝ) * (2 * (q : ℝ) - 1) * R = 2 * ((q : ℝ) / ρ ^ 2) := by
        have hne1 : 2 * (q : ℝ) - 1 ≠ 0 := by linarith
        dsimp only [R]; field_simp [hne1, hρ0.ne']
      dsimp only [g'']; linarith
    have hg'_anti : AntitoneOn g' (Set.Icc (0 : ℝ) τ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        (fun s _ => (hdg' s).continuousAt.continuousWithinAt)
        (fun s _ => (hdg' s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hdg' s).deriv]
          exact hg''_nonpos s (interior_subset hs))
    have hg'_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) τ, g' s ≤ 0 := fun s hs => by
      have h0 : g' 0 = 0 := by simp [g']
      exact (hg'_anti (Set.left_mem_Icc.2 hτ_pos.le) hs hs.1).trans h0.le
    have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) τ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        (fun s _ => (hdg s).continuousAt.continuousWithinAt)
        (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hdg s).deriv]
          exact hg'_nonpos s (interior_subset hs))
    have hgt : g t ≤ 0 := by
      have h0 : g 0 = 0 := by simp [g]
      exact (hg_anti (Set.left_mem_Icc.2 hτ_pos.le) ⟨ht, htτ⟩ ht).trans h0.le
    have hnn : 0 ≤ (klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t) ^ (2 * q) := by
      have hb := klmBeta_pos (by omega) hρ0 hρ1
      positivity
    dsimp only [g] at hgt
    linarith
  · -- For `t > τ`, `1 + t ≤ (1 + 1/τ) t = K₀ t ≤ (klmBeta / (ρ √(2q))) t`.
    push Not at htτ
    have ht_pos : 0 < t := hτ_pos.trans htτ
    have h1t : 1 + t ≤ K₀ * t := by
      have hinv : t⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ_pos htτ.le
      have hK_eq : K₀ = 1 + τ⁻¹ := by
        dsimp only [K₀, τ]; rw [inv_div]
      rw [hK_eq]
      have h1 : 1 + t = (1 + t⁻¹) * t := by field_simp; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    have hpow : (1 + t) ^ (2 * q) ≤ (klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t) ^ (2 * q) := by
      have hle : 1 + t ≤ klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t :=
        h1t.trans (mul_le_mul_of_nonneg_right hK₀_le ht_pos.le)
      exact pow_le_pow_left₀ (by linarith) hle (2 * q)
    have hnn1 : 0 ≤ 1 + 2 * (q : ℝ) * t := by positivity
    have hnn2 : 0 ≤ ((q : ℝ) / ρ ^ 2) * t ^ 2 := by positivity
    linarith

/-! ### Weighted Complex Inner Product Space `κ → ℂ` -/

/-- Weighted squared `L²` norm `∑ a, w a * ‖v a‖²` on `κ → ℂ`. -/
@[expose] noncomputable def wNormSq {κ : Type*} [Fintype κ] (w : κ → ℝ) (v : κ → ℂ) : ℝ :=
  ∑ a : κ, w a * ‖v a‖ ^ 2

/-- Weighted real inner product `∑ a, w a * Re(u a * star (v a))` on `κ → ℂ`. -/
@[expose] noncomputable def wInnerRe {κ : Type*} [Fintype κ] (w : κ → ℝ) (u v : κ → ℂ) : ℝ :=
  ∑ a : κ, w a * (u a * star (v a)).re

lemma wNormSq_nonneg {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : ∀ a, 0 ≤ w a) (v : κ → ℂ) :
    0 ≤ wNormSq w v :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)

lemma wNormSq_add_smul {κ : Type*} [Fintype κ] (w : κ → ℝ) (u v : κ → ℂ) (ρ : ℝ) :
    wNormSq w (fun a => u a + (ρ : ℂ) * v a) =
      wNormSq w u + 2 * ρ * wInnerRe w u v + ρ ^ 2 * wNormSq w v := by
  unfold wNormSq wInnerRe
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ‖u a + (ρ : ℂ) * v a‖ ^ 2 =
      ‖u a‖ ^ 2 + 2 * ρ * (u a * star (v a)).re + ρ ^ 2 * ‖v a‖ ^ 2 := by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns, hns, hns]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]; ring

lemma abs_wInnerRe_le {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : ∀ a, 0 ≤ w a) (u v : κ → ℂ) :
    |wInnerRe w u v| ≤ Real.sqrt (wNormSq w u) * Real.sqrt (wNormSq w v) := by
  have hsq : (wInnerRe w u v) ^ 2 ≤ wNormSq w u * wNormSq w v := by
    have hle1 : |wInnerRe w u v| ≤
        ∑ a : κ, (Real.sqrt (w a) * ‖u a‖) * (Real.sqrt (w a) * ‖v a‖) := by
      calc |wInnerRe w u v|
          ≤ ∑ a : κ, |w a * (u a * star (v a)).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : κ, (Real.sqrt (w a) * ‖u a‖) * (Real.sqrt (w a) * ‖v a‖) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (hw a)]
            have hre : |(u a * star (v a)).re| ≤ ‖u a‖ * ‖v a‖ := by
              calc |(u a * star (v a)).re|
                  ≤ ‖u a * star (v a)‖ := Complex.abs_re_le_norm _
                _ = ‖u a‖ * ‖v a‖ := by rw [norm_mul, norm_star]
            have hsqw : Real.sqrt (w a) * Real.sqrt (w a) = w a := Real.mul_self_sqrt (hw a)
            calc w a * |(u a * star (v a)).re|
                ≤ w a * (‖u a‖ * ‖v a‖) := mul_le_mul_of_nonneg_left hre (hw a)
              _ = (Real.sqrt (w a) * ‖u a‖) * (Real.sqrt (w a) * ‖v a‖) := by
                  conv_lhs => rw [← hsqw]
                  ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
      (fun a => Real.sqrt (w a) * ‖u a‖) (fun a => Real.sqrt (w a) * ‖v a‖)
    have hsq1 : (∑ a : κ, (Real.sqrt (w a) * ‖u a‖) ^ 2) = wNormSq w u := by
      unfold wNormSq
      refine Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hw a)]
    have hsq2 : (∑ a : κ, (Real.sqrt (w a) * ‖v a‖) ^ 2) = wNormSq w v := by
      unfold wNormSq
      refine Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hw a)]
    rw [hsq1, hsq2] at hcs
    calc (wInnerRe w u v) ^ 2 = |wInnerRe w u v| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ a : κ, (Real.sqrt (w a) * ‖u a‖) * (Real.sqrt (w a) * ‖v a‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle1 2
      _ ≤ wNormSq w u * wNormSq w v := hcs
  calc |wInnerRe w u v| = Real.sqrt ((wInnerRe w u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (wNormSq w u * wNormSq w v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (wNormSq w u) * Real.sqrt (wNormSq w v) := Real.sqrt_mul (wNormSq_nonneg hw u) _

/-! ### Moment Interpolation and One-Coordinate Inequality -/

/-- Hölder interpolation for discrete moments: for `2 ≤ m ≤ 2q` (`q ≥ 2`),
`∑ z, μ z * X z ^ m ≤ (∑ z, μ z * X z ^ 2)^((2q-m)/(2q-2)) * (∑ z, μ z * X z ^{2q})^((m-2)/(2q-2))`.
-/
private lemma moment_interp {Ω : Type*} [Fintype Ω] {μ X : Ω → ℝ}
    (hμ : ∀ z, 0 ≤ μ z) (hX : ∀ z, 0 ≤ X z) {q m : ℕ} (hq : 2 ≤ q)
    (hm2 : 2 ≤ m) (hmq : m ≤ 2 * q) :
    (∑ z : Ω, μ z * X z ^ m) ≤
      (∑ z : Ω, μ z * X z ^ 2) ^ (((2 * q - m : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ)) *
      (∑ z : Ω, μ z * X z ^ (2 * q)) ^ (((m - 2 : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ)) := by
  by_cases hm_eq2 : m = 2
  · subst hm_eq2
    have hpos : ((2 * q - 2 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * q - 2 := by omega
      exact_mod_cast this.ne'
    simp [div_self hpos]
  by_cases hm_eq2q : m = 2 * q
  · subst hm_eq2q
    have hpos : ((2 * q - 2 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * q - 2 := by omega
      exact_mod_cast this.ne'
    simp [div_self hpos]
  set p : ℝ := ((2 * q - 2 : ℕ) : ℝ) / ((2 * q - m : ℕ) : ℝ)
  set r : ℝ := ((2 * q - 2 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)
  have h1 : (0 : ℝ) < ((2 * q - m : ℕ) : ℝ) := by
    have : 0 < 2 * q - m := by omega
    exact_mod_cast this
  have h2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by
    have : 0 < m - 2 := by omega
    exact_mod_cast this
  have htot : ((2 * q - m : ℕ) : ℝ) + ((m - 2 : ℕ) : ℝ) = ((2 * q - 2 : ℕ) : ℝ) := by
    exact_mod_cast show (2 * q - m) + (m - 2) = 2 * q - 2 by omega
  have hpq : p.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [p]; rw [one_lt_div h1]; linarith
    · dsimp only [p, r]; rw [inv_div, inv_div, ← add_div, htot, div_self (by linarith)]
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset Ω)
    (fun z => (μ z * X z ^ 2) ^ (p⁻¹)) (fun z => (μ z * X z ^ (2 * q)) ^ (r⁻¹)) hpq
  simp only [one_div] at hholder
  have hp_pos : 0 < p := hpq.pos
  have hr_pos : 0 < r := hpq.symm.pos
  have hlhs : (∑ z : Ω, μ z * X z ^ m) =
      ∑ z : Ω, (μ z * X z ^ 2) ^ (p⁻¹) * (μ z * X z ^ (2 * q)) ^ (r⁻¹) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    have hμz := hμ z; have hXz := hX z
    rw [Real.mul_rpow hμz (sq_nonneg _), Real.mul_rpow hμz (pow_nonneg hXz _)]
    have hμpow : μ z ^ p⁻¹ * μ z ^ r⁻¹ = μ z := by
      rw [← Real.rpow_add' hμz (by linarith [hpq.inv_add_inv_eq_one]), hpq.inv_add_inv_eq_one,
        Real.rpow_one]
    have hXpow : (X z ^ 2) ^ p⁻¹ * (X z ^ (2 * q)) ^ r⁻¹ = X z ^ m := by
      rw [← Real.rpow_natCast (X z) 2, ← Real.rpow_natCast (X z) (2 * q),
        ← Real.rpow_mul hXz, ← Real.rpow_mul hXz, ← Real.rpow_add' hXz]
      · rw [← Real.rpow_natCast (X z) m]
        congr 1
        dsimp only [p, r]
        have hm_eq : (2 : ℝ) * ((2 * q - m : ℕ) : ℝ) + (2 * q : ℝ) * ((m - 2 : ℕ) : ℝ) =
            (m : ℝ) * ((2 * q - 2 : ℕ) : ℝ) := by
          have hc1 : ((2 * q - m : ℕ) : ℝ) = 2 * (q : ℝ) - m := by
            rw [Nat.cast_sub hmq, Nat.cast_mul, Nat.cast_ofNat]
          have hc2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            rw [Nat.cast_sub hm2, Nat.cast_ofNat]
          have hc3 : ((2 * q - 2 : ℕ) : ℝ) = 2 * (q : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          rw [hc1, hc2, hc3]; ring
        have hden : ((2 * q - 2 : ℕ) : ℝ) ≠ 0 := by linarith
        rw [inv_div, inv_div]; push_cast; field_simp; linarith
      · positivity
    calc μ z * X z ^ m = (μ z ^ p⁻¹ * μ z ^ r⁻¹) * ((X z ^ 2) ^ p⁻¹ * (X z ^ (2 * q)) ^ r⁻¹) := by
          rw [hμpow, hXpow]
      _ = μ z ^ p⁻¹ * (X z ^ 2) ^ p⁻¹ * (μ z ^ r⁻¹ * (X z ^ (2 * q)) ^ r⁻¹) := by ring
  have hrhs1 : (∑ z : Ω, |(μ z * X z ^ 2) ^ p⁻¹| ^ p) ^ p⁻¹ =
      (∑ z : Ω, μ z * X z ^ 2) ^ (((2 * q - m : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ)) := by
    have hpi : p⁻¹ = ((2 * q - m : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ) := inv_div _ _
    have hsum : (∑ z : Ω, |(μ z * X z ^ 2) ^ p⁻¹| ^ p) = ∑ z : Ω, μ z * X z ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hnn : 0 ≤ μ z * X z ^ 2 := mul_nonneg (hμ z) (sq_nonneg _)
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
        inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    rw [hsum, hpi]
  have hrhs2 : (∑ z : Ω, |(μ z * X z ^ (2 * q)) ^ r⁻¹| ^ r) ^ r⁻¹ =
      (∑ z : Ω, μ z * X z ^ (2 * q)) ^ (((m - 2 : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ)) := by
    have hri : r⁻¹ = ((m - 2 : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ) := inv_div _ _
    have hsum : (∑ z : Ω, |(μ z * X z ^ (2 * q)) ^ r⁻¹| ^ r) = ∑ z : Ω, μ z * X z ^ (2 * q) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hnn : 0 ≤ μ z * X z ^ (2 * q) := mul_nonneg (hμ z) (pow_nonneg (hX z) _)
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
        inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
    rw [hsum, hri]
  rw [hlhs]
  exact hholder.trans_eq (by rw [hrhs1, hrhs2])

private lemma sum_range_split_two {n : ℕ} (hn : 2 ≤ n) (F : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), F j) = F 0 + F 1 + ∑ j ∈ Finset.Icc 2 n, F j := by
  have hIcc : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring

/-- One-coordinate Hilbert-space `L^{2q}` hypercontractive inequality:
For `a ∈ (κ → ℂ)`, `b : Ω → κ → ℂ` with `∑ z, μ z • b z = 0`, `q ≥ 1`, and
`0 < ρ < (3 √(2q))⁻¹`,
`∑ z, μ z * ‖a + ρ b z‖_w^{2q} ≤ (‖a‖_w^2 + ∑ z, μ z * ‖b z‖_w^2)^q +
 (klmBeta q ρ)^{2q} (2q)^{-q} * ∑ z, μ z * ‖b z‖_w^{2q}`. -/
lemma klm_one_coord_hilbert {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    {w : κ → ℝ} (hw : ∀ a, 0 ≤ w a)
    {μ : Ω → ℝ} (hμ_nn : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z : Ω, μ z = 1)
    {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < (3 * Real.sqrt (2 * q))⁻¹)
    (a : κ → ℂ) (b : Ω → κ → ℂ) (hb0 : ∀ c : κ, ∑ z : Ω, (μ z : ℂ) * b z c = 0) :
    (∑ z : Ω, μ z * (wNormSq w (fun c => a c + (ρ : ℂ) * b z c)) ^ q) ≤
      (wNormSq w a + ∑ z : Ω, μ z * wNormSq w (b z)) ^ q +
        (klmBeta q ρ) ^ (2 * q) * (2 * (q : ℝ))⁻¹ ^ q *
          (∑ z : Ω, μ z * (wNormSq w (b z)) ^ q) := by
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.2 h2q_pos
  have hρ_le1 : ρ ≤ 1 := by
    have h1 : 1 ≤ 3 * Real.sqrt (2 * q) := by
      have : (1 : ℝ) ≤ Real.sqrt (2 * q) := by
        rw [Real.one_le_sqrt]; have : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq; linarith
      linarith
    exact hρ1.le.trans (inv_le_one_of_one_le₀ h1)
  have hinner0 : ∑ z : Ω, μ z * wInnerRe w a (b z) = 0 := by
    unfold wInnerRe
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hsum : (∑ z : Ω, μ z * (w c * (a c * star (b z c)).re)) =
        w c * (a c * star (∑ z : Ω, (μ z : ℂ) * b z c)).re := by
      conv_rhs => rw [star_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have : (a c * ((μ z : ℂ) * star (b z c))).re = μ z * (a c * star (b z c)).re := by
        rw [show a c * ((μ z : ℂ) * star (b z c)) = (μ z : ℂ) * (a c * star (b z c)) by ring,
          Complex.re_ofReal_mul]
      rw [← Complex.star_def, this]; ring
    rw [hsum, hb0 c, star_zero, mul_zero, Complex.zero_re, mul_zero]
  -- Case `q = 1`: exact quadratic expansion.
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [pow_one, Nat.cast_one]
    have hexp1 : (∑ z : Ω, μ z * wNormSq w (fun c => a c + (ρ : ℂ) * b z c)) =
        wNormSq w a * (∑ z : Ω, μ z) + 2 * ρ * (∑ z : Ω, μ z * wInnerRe w a (b z)) +
        ρ ^ 2 * (∑ z : Ω, μ z * wNormSq w (b z)) := by
      simp_rw [wNormSq_add_smul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1 <;> refine Finset.sum_congr rfl fun z _ => by ring
      · refine Finset.sum_congr rfl fun z _ => by ring
    rw [hexp1, hinner0, mul_zero, add_zero, hμ_sum, mul_one]
    have h1 : ρ ^ 2 * (∑ z : Ω, μ z * wNormSq w (b z)) ≤ ∑ z : Ω, μ z * wNormSq w (b z) := by
      have hnn : 0 ≤ ∑ z : Ω, μ z * wNormSq w (b z) :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hμ_nn z) (wNormSq_nonneg hw _)
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hnn2 : 0 ≤ (klmBeta 1 ρ) ^ 2 * (2 * 1 : ℝ)⁻¹ * (∑ z : Ω, μ z * wNormSq w (b z)) := by
      have hb := klmBeta_pos (le_refl 1) hρ0 (by simpa using hρ1)
      have hnn : 0 ≤ ∑ z : Ω, μ z * wNormSq w (b z) :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hμ_nn z) (wNormSq_nonneg hw _)
      positivity
    linarith
  -- Case `q ≥ 2`.
  have hq_ge2 : 2 ≤ q := hq2
  set u : ℝ := Real.sqrt (wNormSq w a)
  set X : Ω → ℝ := fun z => Real.sqrt (wNormSq w (b z))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = wNormSq w a := Real.sq_sqrt (wNormSq_nonneg hw a)
  have hX_nn : ∀ z, 0 ≤ X z := fun z => Real.sqrt_nonneg _
  have hX_sq : ∀ z, X z ^ 2 = wNormSq w (b z) := fun z => Real.sq_sqrt (wNormSq_nonneg hw (b z))
  -- Step 1: Pointwise expansion + cancelling the linear `Y` term in expectation!
  have hstep1 : (∑ z : Ω, μ z * (wNormSq w (fun c => a c + (ρ : ℂ) * b z c)) ^ q) ≤
      u ^ (2 * q) + ∑ m ∈ Finset.Icc 2 (2 * q),
        ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m) := by
    have hpt : ∀ z : Ω, (wNormSq w (fun c => a c + (ρ : ℂ) * b z c)) ^ q ≤
        2 * (q : ℝ) * ρ * u ^ (2 * q - 2) * wInnerRe w a (b z) +
          u ^ (2 * q) +
          ∑ m ∈ Finset.Icc 2 (2 * q),
            ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * X z ^ m := by
      intro z
      set Y := wInnerRe w a (b z)
      set W := 2 * ρ * Y + ρ ^ 2 * X z ^ 2
      have hW_abs : |W| ≤ 2 * ρ * u * X z + ρ ^ 2 * X z ^ 2 := by
        have hY : |Y| ≤ u * X z := abs_wInnerRe_le hw a (b z)
        calc |W| ≤ |2 * ρ * Y| + |ρ ^ 2 * X z ^ 2| := abs_add_le _ _
          _ = 2 * ρ * |Y| + ρ ^ 2 * X z ^ 2 := by
              rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * ρ by positivity),
                abs_of_nonneg (mul_nonneg (sq_nonneg ρ) (sq_nonneg (X z)))]
          _ ≤ 2 * ρ * (u * X z) + ρ ^ 2 * X z ^ 2 := by
              linarith [mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 * ρ by positivity)]
          _ = 2 * ρ * u * X z + ρ ^ 2 * X z ^ 2 := by ring
      rw [wNormSq_add_smul, ← hu_sq, ← hX_sq z, add_assoc]
      change (u ^ 2 + W) ^ q ≤ _
      rw [add_pow]
      -- Use `W + u ^ 2` order so `j` counts power of `W`!
      have hswap : (∑ j ∈ Finset.range (q + 1), (u ^ 2) ^ j * W ^ (q - j) * (q.choose j : ℝ)) =
          ∑ j ∈ Finset.range (q + 1), W ^ j * (u ^ 2) ^ (q - j) * (q.choose j : ℝ) := by
        rw [← add_pow, ← add_pow, add_comm]
      rw [hswap, sum_range_split_two hq_ge2]
      have hbound_tail : (∑ j ∈ Finset.Icc 2 q, W ^ j * (u ^ 2) ^ (q - j) * (q.choose j : ℝ)) ≤
          ∑ j ∈ Finset.Icc 2 q,
            (2 * ρ * u * X z + ρ ^ 2 * X z ^ 2) ^ j * (u ^ 2) ^ (q - j) * (q.choose j : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hWj : W ^ j ≤ (2 * ρ * u * X z + ρ ^ 2 * X z ^ 2) ^ j :=
          (le_abs_self _).trans ((abs_pow W j).symm ▸ pow_le_pow_left₀ (abs_nonneg W) hW_abs j)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hWj (by positivity)) (Nat.cast_nonneg _)
      have htail_id :
          (∑ j ∈ Finset.Icc 2 q,
            (2 * ρ * u * X z + ρ ^ 2 * X z ^ 2) ^ j * (u ^ 2) ^ (q - j) * (q.choose j : ℝ)) =
          (u + ρ * X z) ^ (2 * q) - u ^ (2 * q) - 2 * (q : ℝ) * ρ * u ^ (2 * q - 1) * X z -
            (q : ℝ) * ρ ^ 2 * u ^ (2 * q - 2) * X z ^ 2 := by
        set B := 2 * ρ * u * X z + ρ ^ 2 * X z ^ 2
        have hsum_all : (∑ j ∈ Finset.range (q + 1), B ^ j * (u ^ 2) ^ (q - j) * (q.choose j : ℝ)) =
            (u + ρ * X z) ^ (2 * q) := by
          rw [← add_pow, show B + u ^ 2 = (u + ρ * X z) ^ 2 by dsimp only [B]; ring, ← pow_mul,
            mul_comm 2 q]
        rw [sum_range_split_two hq_ge2] at hsum_all
        have he0 : B ^ 0 * (u ^ 2) ^ (q - 0) * (q.choose 0 : ℝ) = u ^ (2 * q) := by
          simp [← pow_mul, mul_comm 2 q]
        have he1 : B ^ 1 * (u ^ 2) ^ (q - 1) * (q.choose 1 : ℝ) =
            2 * (q : ℝ) * ρ * u ^ (2 * q - 1) * X z +
              (q : ℝ) * ρ ^ 2 * u ^ (2 * q - 2) * X z ^ 2 := by
          have hpow1 : (u ^ 2) ^ (q - 1) = u ^ (2 * q - 2) := by
            rw [← pow_mul]; congr 1; omega
          have hpow2 : u * u ^ (2 * q - 2) = u ^ (2 * q - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [pow_one, Nat.choose_one_right, hpow1]
          dsimp only [B]
          calc (2 * ρ * u * X z + ρ ^ 2 * X z ^ 2) * u ^ (2 * q - 2) * (q : ℝ)
              = 2 * (q : ℝ) * ρ * (u * u ^ (2 * q - 2)) * X z +
                  (q : ℝ) * ρ ^ 2 * u ^ (2 * q - 2) * X z ^ 2 := by ring
            _ = _ := by rw [hpow2]
        linarith
      have hbin_2q : (u + ρ * X z) ^ (2 * q) - u ^ (2 * q) -
            2 * (q : ℝ) * ρ * u ^ (2 * q - 1) * X z =
          ∑ m ∈ Finset.Icc 2 (2 * q),
            ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * X z ^ m := by
        have hexp : (u + ρ * X z) ^ (2 * q) =
            ∑ m ∈ Finset.range (2 * q + 1),
              ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * X z ^ m := by
          rw [add_comm, add_pow]
          refine Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
        rw [hexp, sum_range_split_two (by omega : 2 ≤ 2 * q)]
        have hm0 : ((2 * q).choose 0 : ℝ) * u ^ (2 * q - 0) * ρ ^ 0 * X z ^ 0 = u ^ (2 * q) := by
          simp
        have hm1 : ((2 * q).choose 1 : ℝ) * u ^ (2 * q - 1) * ρ ^ 1 * X z ^ 1 =
            2 * (q : ℝ) * ρ * u ^ (2 * q - 1) * X z := by
          rw [Nat.choose_one_right, pow_one, pow_one, Nat.cast_mul, Nat.cast_ofNat]; ring
        linarith
      have hW0 : W ^ 0 * (u ^ 2) ^ (q - 0) * (q.choose 0 : ℝ) = u ^ (2 * q) := by
        simp [← pow_mul, mul_comm 2 q]
      have hW1 : W ^ 1 * (u ^ 2) ^ (q - 1) * (q.choose 1 : ℝ) =
          2 * (q : ℝ) * ρ * u ^ (2 * q - 2) * Y +
            (q : ℝ) * ρ ^ 2 * u ^ (2 * q - 2) * X z ^ 2 := by
        have hpow1 : (u ^ 2) ^ (q - 1) = u ^ (2 * q - 2) := by rw [← pow_mul]; congr 1; omega
        rw [pow_one, Nat.choose_one_right, hpow1]; dsimp only [W]; ring
      linarith
    calc (∑ z : Ω, μ z * (wNormSq w (fun c => a c + (ρ : ℂ) * b z c)) ^ q)
        ≤ ∑ z : Ω, μ z * (2 * (q : ℝ) * ρ * u ^ (2 * q - 2) * wInnerRe w a (b z) +
            u ^ (2 * q) +
            ∑ m ∈ Finset.Icc 2 (2 * q),
              ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * X z ^ m) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hμ_nn z)
      _ = 2 * (q : ℝ) * ρ * u ^ (2 * q - 2) * (∑ z : Ω, μ z * wInnerRe w a (b z)) +
          u ^ (2 * q) * (∑ z : Ω, μ z) +
          ∑ m ∈ Finset.Icc 2 (2 * q),
            ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun z _ => by ring
            · refine Finset.sum_congr rfl fun z _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun z _ => by ring
      _ = u ^ (2 * q) + ∑ m ∈ Finset.Icc 2 (2 * q),
            ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m) := by
          rw [hinner0, hμ_sum]; ring
  -- Step 2: Handle degenerate cases `u = 0` or `∑ μ X^2 = 0`, else apply `klm_one_var_real_ineq`.
  set E2 : ℝ := ∑ z : Ω, μ z * X z ^ 2
  set E2q : ℝ := ∑ z : Ω, μ z * X z ^ (2 * q)
  have hE2_eq : E2 = ∑ z : Ω, μ z * wNormSq w (b z) :=
    Finset.sum_congr rfl fun z _ => by rw [hX_sq z]
  have hE2q_eq : E2q = ∑ z : Ω, μ z * (wNormSq w (b z)) ^ q :=
    Finset.sum_congr rfl fun z _ => by rw [← hX_sq z, ← pow_mul, mul_comm 2 q]
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun z _ => mul_nonneg (hμ_nn z) (sq_nonneg _)
  have hE2q_nn : 0 ≤ E2q :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hμ_nn z) (pow_nonneg (hX_nn z) _)
  have hcoeff_eq : (klmBeta q ρ) ^ (2 * q) * (2 * (q : ℝ))⁻¹ ^ q =
      (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) := by
    rw [div_pow, show (Real.sqrt (2 * q)) ^ (2 * q) = (2 * (q : ℝ)) ^ q by
      rw [pow_mul, Real.sq_sqrt h2q_pos.le], div_eq_mul_inv, inv_pow]
  have hbeta_ge : ρ ≤ klmBeta q ρ / Real.sqrt (2 * q) := by
    unfold klmBeta
    rw [mul_assoc, mul_comm (Real.sqrt (2 * q)), ← mul_assoc, mul_div_cancel_right₀ _ hsq_pos.ne']
    have harg : 3 < ρ⁻¹ * (Real.sqrt (2 * q))⁻¹ := by
      have h1 : 3 * Real.sqrt (2 * q) < ρ⁻¹ := (lt_inv_comm₀ hρ0 (by positivity)).1 hρ1
      calc 3 = (3 * Real.sqrt (2 * q)) * (Real.sqrt (2 * q))⁻¹ := by field_simp
        _ < ρ⁻¹ * (Real.sqrt (2 * q))⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.2 hsq_pos)
    have hlogA : 0 < Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := Real.log_pos (by linarith)
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq; linarith
    have hge1 : 1 ≤ 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := by
      have : 0 ≤ 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (Real.sqrt (2 * q))⁻¹) := by positivity
      linarith
    nlinarith
  by_cases hu0 : u = 0
  · -- When `u = 0`, `wNormSq w a = 0`, so only `m = 2q` survives in `hstep1`.
    have htail_u0 : (∑ m ∈ Finset.Icc 2 (2 * q),
        ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m)) =
        ρ ^ (2 * q) * E2q := by
      rw [Finset.sum_eq_single (2 * q)]
      · simp [E2q]
      · intro m hm hne
        have hpos : 0 < 2 * q - m := by
          have := (Finset.mem_Icc.1 hm).2; omega
        rw [hu0, zero_pow hpos.ne', mul_zero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩) h
    have h1 := hstep1.trans_eq (by rw [htail_u0, hu0, zero_pow (by omega), zero_add])
    rw [hcoeff_eq, ← hE2q_eq]
    calc _ ≤ ρ ^ (2 * q) * E2q := h1
      _ ≤ (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * E2q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0.le hbeta_ge _) hE2q_nn
      _ ≤ (wNormSq w a + ∑ z : Ω, μ z * wNormSq w (b z)) ^ q +
            (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * E2q := by
          have : 0 ≤ (wNormSq w a + ∑ z : Ω, μ z * wNormSq w (b z)) ^ q :=
            pow_nonneg (add_nonneg (wNormSq_nonneg hw a) (hE2_eq ▸ hE2_nn)) _
          linarith
  by_cases hE2_0 : E2 = 0
  · -- When `E2 = 0`, `μ z * X z ^ 2 = 0` for all `z`, so `μ z * X z ^ m = 0` for all `m ≥ 2`.
    have hm_zero : ∀ m ∈ Finset.Icc 2 (2 * q), (∑ z : Ω, μ z * X z ^ m) = 0 := by
      intro m hm
      have hterm0 : ∀ z ∈ (Finset.univ : Finset Ω), μ z * X z ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
          mul_nonneg (hμ_nn z) (sq_nonneg _)).1 hE2_0
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases mul_eq_zero.1 (hterm0 z (Finset.mem_univ z)) with hμ0 | hX0
      · rw [hμ0, zero_mul]
      · have hXz0 : X z = 0 := by nlinarith [hX_nn z]
        have hmpos : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
        rw [hXz0, zero_pow hmpos, mul_zero]
    have hsum0 : (∑ m ∈ Finset.Icc 2 (2 * q),
        ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m)) = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [hm_zero m hm, mul_zero]
    have h1 := hstep1.trans_eq (by rw [hsum0, add_zero])
    have hu_le : u ^ (2 * q) ≤ (wNormSq w a + ∑ z : Ω, μ z * wNormSq w (b z)) ^ q := by
      rw [← hu_sq, ← hE2_eq, hE2_0, add_zero, ← pow_mul, mul_comm 2 q]
    have hnn : 0 ≤ (klmBeta q ρ) ^ (2 * q) * (2 * (q : ℝ))⁻¹ ^ q *
        (∑ z : Ω, μ z * (wNormSq w (b z)) ^ q) := by
      have hb := klmBeta_pos hq hρ0 hρ1
      rw [← hE2q_eq]; positivity
    linarith
  -- Generic case: `u > 0` and `E2 > 0`.
  have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
  have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2_nn (Ne.symm hE2_0)
  have hE2q_pos : 0 < E2q := by
    -- By Jensen/power-mean (`E2 ^ q ≤ E2q`), or simply `∃ z, μ z > 0 ∧ X z > 0`.
    by_contra hle
    push Not at hle
    have h0 : E2q = 0 := le_antisymm hle hE2q_nn
    have hterm0 : ∀ z ∈ (Finset.univ : Finset Ω), μ z * X z ^ (2 * q) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
        mul_nonneg (hμ_nn z) (pow_nonneg (hX_nn z) _)).1 h0
    have hE2_zero : E2 = 0 := Finset.sum_eq_zero fun z _ => by
      rcases mul_eq_zero.1 (hterm0 z (Finset.mem_univ z)) with hμ0 | hX0
      · rw [hμ0, zero_mul]
      · have hXz0 : X z = 0 := (pow_eq_zero_iff (by omega)).1 hX0
        rw [hXz0, zero_pow (by omega), mul_zero]
    exact hE2_0 hE2_zero
  set lam : ℝ := (E2q / E2) ^ (((2 * q - 2 : ℕ) : ℝ)⁻¹)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hE2q_pos hE2_pos) _
  have h2q2_pos : (0 : ℝ) < ((2 * q - 2 : ℕ) : ℝ) := by
    have : 0 < 2 * q - 2 := by omega
    exact_mod_cast this
  have hlam_pow : lam ^ (2 * q - 2) = E2q / E2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hE2q_pos hE2_pos).le,
      inv_mul_cancel₀ h2q2_pos.ne', Real.rpow_one]
  set t : ℝ := ρ * lam / u
  have ht_pos : 0 < t := by positivity
  -- Apply `moment_interp` to each `m ∈ [2, 2q]`.
  have hinterp : ∀ m ∈ Finset.Icc 2 (2 * q),
      u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m) ≤
        (E2 / lam ^ 2) * u ^ (2 * q) * t ^ m := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmq : m ≤ 2 * q := (Finset.mem_Icc.1 hm).2
    have hmi := moment_interp hμ_nn hX_nn hq_ge2 hm2 hmq
    have hE_eq : E2 ^ (((2 * q - m : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ)) *
        E2q ^ (((m - 2 : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ)) = E2 * lam ^ (m - 2) := by
      have htot : ((2 * q - m : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ) +
          ((m - 2 : ℕ) : ℝ) / ((2 * q - 2 : ℕ) : ℝ) = 1 := by
        rw [← add_div]
        have : ((2 * q - m : ℕ) : ℝ) + ((m - 2 : ℕ) : ℝ) = ((2 * q - 2 : ℕ) : ℝ) := by
          exact_mod_cast show (2 * q - m) + (m - 2) = 2 * q - 2 by omega
        rw [this, div_self h2q2_pos.ne']
      have hE2q_eq' : E2q = E2 * (E2q / E2) := by field_simp
      conv_lhs => rw [hE2q_eq', Real.mul_rpow hE2_pos.le (div_pos hE2q_pos hE2_pos).le]
      rw [← mul_assoc, ← Real.rpow_add hE2_pos, htot, Real.rpow_one]
      congr 1
      dsimp only [lam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hE2q_pos hE2_pos).le]
      congr 1; ring
    have hmul : u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m) ≤
        u ^ (2 * q - m) * ρ ^ m * (E2 * lam ^ (m - 2)) :=
      mul_le_mul_of_nonneg_left (hmi.trans_eq hE_eq) (by positivity)
    refine hmul.trans_eq ?_
    dsimp only [t]
    rw [div_pow, mul_pow]
    have hu_split : u ^ (2 * q) / u ^ m = u ^ (2 * q - m) := by
      rw [div_eq_iff (pow_ne_zero m hu_pos.ne'), ← pow_add, Nat.sub_add_cancel hmq]
    have hlam_split : lam ^ m / lam ^ 2 = lam ^ (m - 2) := by
      rw [div_eq_iff (pow_ne_zero 2 hlam_pos.ne'), ← pow_add, Nat.sub_add_cancel hm2]
    rw [← hu_split, ← hlam_split]; field_simp
  have hsum_t : (∑ m ∈ Finset.Icc 2 (2 * q), ((2 * q).choose m : ℝ) * t ^ m) =
      (1 + t) ^ (2 * q) - 1 - 2 * (q : ℝ) * t := by
    have hexp : (1 + t) ^ (2 * q) =
        ∑ m ∈ Finset.range (2 * q + 1), ((2 * q).choose m : ℝ) * t ^ m := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    rw [hexp, sum_range_split_two (by omega : 2 ≤ 2 * q)]
    have h0 : ((2 * q).choose 0 : ℝ) * t ^ 0 = 1 := by simp
    have h1 : ((2 * q).choose 1 : ℝ) * t ^ 1 = 2 * (q : ℝ) * t := by
      rw [Nat.choose_one_right, pow_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hmain_sum : (∑ m ∈ Finset.Icc 2 (2 * q),
      ((2 * q).choose m : ℝ) * u ^ (2 * q - m) * ρ ^ m * (∑ z : Ω, μ z * X z ^ m)) ≤
      (q : ℝ) * u ^ (2 * q - 2) * E2 +
        (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * E2q := by
    calc _ ≤ ∑ m ∈ Finset.Icc 2 (2 * q),
            ((2 * q).choose m : ℝ) * ((E2 / lam ^ 2) * u ^ (2 * q) * t ^ m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hinterp m hm)
            (Nat.cast_nonneg _)
      _ = (E2 / lam ^ 2) * u ^ (2 * q) *
            (∑ m ∈ Finset.Icc 2 (2 * q), ((2 * q).choose m : ℝ) * t ^ m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = (E2 / lam ^ 2) * u ^ (2 * q) * ((1 + t) ^ (2 * q) - 1 - 2 * (q : ℝ) * t) := by
          rw [hsum_t]
      _ ≤ (E2 / lam ^ 2) * u ^ (2 * q) *
            (((q : ℝ) / ρ ^ 2) * t ^ 2 +
              (klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left (klm_one_var_real_ineq hq_ge2 hρ0 hρ1 ht_pos.le)
            (by positivity)
      _ = (q : ℝ) * u ^ (2 * q - 2) * E2 +
            (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * E2q := by
          have ht1 : (E2 / lam ^ 2) * u ^ (2 * q) * (((q : ℝ) / ρ ^ 2) * t ^ 2) =
              (q : ℝ) * u ^ (2 * q - 2) * E2 := by
            dsimp only [t]
            have hu2 : u ^ (2 * q) / u ^ 2 = u ^ (2 * q - 2) := by
              rw [div_eq_iff (pow_ne_zero 2 hu_pos.ne'), ← pow_add, Nat.sub_add_cancel (by omega)]
            rw [← hu2]; field_simp
          have ht2 : (E2 / lam ^ 2) * u ^ (2 * q) *
              (klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t) ^ (2 * q) =
              (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * E2q := by
            have hsimp : klmBeta q ρ / (ρ * Real.sqrt (2 * q)) * t =
                (klmBeta q ρ / Real.sqrt (2 * q)) * (lam / u) := by
              dsimp only [t]; field_simp
            rw [hsimp, mul_pow, div_pow lam u]
            have hlam2q : lam ^ (2 * q) / lam ^ 2 = E2q / E2 := by
              rw [← hlam_pow, div_eq_iff (pow_ne_zero 2 hlam_pos.ne'), ← pow_add,
                Nat.sub_add_cancel (by omega)]
            calc (E2 / lam ^ 2) * u ^ (2 * q) *
                  ((klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * (lam ^ (2 * q) / u ^ (2 * q)))
                = (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) *
                    (E2 * (lam ^ (2 * q) / lam ^ 2)) := by field_simp
              _ = (klmBeta q ρ / Real.sqrt (2 * q)) ^ (2 * q) * E2q := by
                  rw [hlam2q]; field_simp
          rw [mul_add, ht1, ht2]
  have hbinom_ge : u ^ (2 * q) + (q : ℝ) * u ^ (2 * q - 2) * E2 ≤ (u ^ 2 + E2) ^ q := by
    conv_rhs => rw [add_comm, add_pow]
    rw [sum_range_split_two hq_ge2]
    have h0 : E2 ^ 0 * (u ^ 2) ^ (q - 0) * (q.choose 0 : ℝ) = u ^ (2 * q) := by
      simp [← pow_mul, mul_comm 2 q]
    have h1 : E2 ^ 1 * (u ^ 2) ^ (q - 1) * (q.choose 1 : ℝ) = (q : ℝ) * u ^ (2 * q - 2) * E2 := by
      have hpow1 : (u ^ 2) ^ (q - 1) = u ^ (2 * q - 2) := by rw [← pow_mul]; congr 1; omega
      rw [pow_one, Nat.choose_one_right, hpow1]; ring
    have hrest : 0 ≤ ∑ j ∈ Finset.Icc 2 q, E2 ^ j * (u ^ 2) ^ (q - j) * (q.choose j : ℝ) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  rw [hcoeff_eq, ← hu_sq, ← hE2_eq, ← hE2q_eq]
  linarith

/-! ### Noise Operator, Efron–Stein Derivatives, and Full Induction on `n` Coordinates -/

/-- Product probability weight `∏ i, μ i (y i)` on `∀ i : Fin n, Ω i`. -/
@[expose] def prodWeight {n : ℕ} {Ω : Fin n → Type*} (μ : ∀ i, Ω i → ℝ)
    (y : ∀ i, Ω i) : ℝ :=
  ∏ i : Fin n, μ i (y i)

lemma prodWeight_nonneg {n : ℕ} {Ω : Fin n → Type*} {μ : ∀ i, Ω i → ℝ}
    (hμ : ∀ i z, 0 ≤ μ i z) (y : ∀ i, Ω i) : 0 ≤ prodWeight μ y :=
  Finset.prod_nonneg fun i _ => hμ i (y i)

lemma sum_prodWeight {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i, ∑ z : Ω i, μ i z = 1) :
    ∑ y : ∀ i, Ω i, prodWeight μ y = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  simp [hμ]

/-- Product noise kernel `K_ρ(y, z) = ∏ i, (ρ · 1_{z i = y i} + (1 - ρ) μ i (z i))`. -/
@[expose] def prodNoiseKernel {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (ρ : ℝ) (μ : ∀ i, Ω i → ℝ) (y z : ∀ i, Ω i) : ℝ :=
  ∏ i : Fin n, ((if z i = y i then ρ else 0) + (1 - ρ) * μ i (z i))

/-- Product noise operator `T_ρ f(y) = ∑ z, K_ρ(y, z) · f(z)` on vector-valued functions. -/
@[expose] def prodNoise {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {κ : Type*} (ρ : ℝ) (μ : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → κ → ℂ)
    (y : ∀ i, Ω i) (a : κ) : ℂ :=
  ∑ z : ∀ i, Ω i, (prodNoiseKernel ρ μ y z : ℂ) * f z a

/-- Efron–Stein derivative `D_{S, x}[f](y)` with respect to coordinate set `S : Finset (Fin n)` and
values `x : ∀ i : {i // i ∈ S}, Ω i`. -/
@[expose] def esDeriv {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {κ : Type*} (μ : ∀ i, Ω i → ℝ) (S : Finset (Fin n))
    (x : ∀ i : {i // i ∈ S}, Ω i) (f : (∀ i, Ω i) → κ → ℂ)
    (y : ∀ i : {i // i ∉ S}, Ω i) (a : κ) : ℂ :=
  ∑ z : ∀ i : {i // i ∈ S}, Ω i,
    (∏ i : {i // i ∈ S}, ((if z i = x i then (1 : ℂ) else 0) - (μ i.1 (z i) : ℂ))) *
      f (fun j => if h : j ∈ S then z ⟨j, h⟩ else y ⟨j, h⟩) a

/-- Squared `L²` norm of `esDeriv μ S x f` over the remaining coordinates `i ∉ S`. -/
@[expose] noncomputable def esDerivL2Sq {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (μ : ∀ i, Ω i → ℝ) (S : Finset (Fin n))
    (x : ∀ i : {i // i ∈ S}, Ω i) (f : (∀ i, Ω i) → κ → ℂ) : ℝ :=
  ∑ y : ∀ i : {i // i ∉ S}, Ω i,
    (∏ i : {i // i ∉ S}, μ i.1 (y i)) * wNormSq w (esDeriv μ S x f y)

/-- Split `∀ i : Fin (n + 1), Ω i` into prefix `∀ i : Fin n, Ω i.castSucc` and last coordinate. -/
private def piSnocEquiv {n : ℕ} (Ω : Fin (n + 1) → Type*) :
    (∀ i : Fin (n + 1), Ω i) ≃ ((∀ i : Fin n, Ω i.castSucc) × Ω (Fin.last n)) where
  toFun y := (fun i => y i.castSucc, y (Fin.last n))
  invFun p i := Fin.lastCases p.2 p.1 i
  left_inv y := funext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := Prod.ext (funext fun j => by simp) (by simp)

universe u

/-- Vector-valued product-space hypercontractivity via Efron–Stein derivatives:
For any finite product probability space `(∀ i : Fin n, Ω i)` with weights `μ`, any weighted
Hilbert space `(κ → ℂ, w)`, any `q ≥ 1`, and any `0 < ρ < (3 √(2q))⁻¹`:
`𝔼_y[‖T_ρ f(y)‖_w^{2q}] ≤ ∑_S β^{2q|S|} (2q)^{-q|S|} 𝔼_{x_S}[‖D_{S, x} f‖_{L², w}^{2q}]`. -/
theorem klm_product_hilbert :
    ∀ {n : ℕ} {Ω : Fin n → Type u} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
      {κ : Type u} [Fintype κ] {w : κ → ℝ} (_hw : ∀ a, 0 ≤ w a)
      {μ : ∀ i, Ω i → ℝ} (_hμ_nn : ∀ i z, 0 ≤ μ i z) (_hμ_sum : ∀ i, ∑ z : Ω i, μ i z = 1)
      {q : ℕ} (_hq : 1 ≤ q) {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ < (3 * Real.sqrt (2 * q))⁻¹)
      (f : (∀ i, Ω i) → κ → ℂ),
      (∑ y : ∀ i, Ω i, prodWeight μ y * (wNormSq w (prodNoise ρ μ f y)) ^ q) ≤
        ∑ S : Finset (Fin n),
          ((klmBeta q ρ) ^ (2 * q) * (2 * (q : ℝ))⁻¹ ^ q) ^ S.card *
            ∑ x : ∀ i : {i // i ∈ S}, Ω i,
              (∏ i : {i // i ∈ S}, μ i.1 (x i)) * (esDerivL2Sq w μ S x f) ^ q := by
  intro n
  induction n with
  | zero =>
    intro Ω _ _ κ _ w hw μ hμ_nn hμ_sum q hq ρ hρ0 hρ1 f
    let y0 : ∀ i : Fin 0, Ω i := fun i => Fin.elim0 i
    have hy0 : ∀ y : ∀ i : Fin 0, Ω i, y = y0 := fun y => funext fun i => Fin.elim0 i
    have hS0 : ∀ S : Finset (Fin 0), S = ∅ := fun S =>
      Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
    rw [Finset.sum_eq_single y0 (fun y _ h => absurd (hy0 y) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (∅ : Finset (Fin 0)) (fun S _ h => absurd (hS0 S) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    let x0 : ∀ i : {i : Fin 0 // i ∈ (∅ : Finset (Fin 0))}, Ω i.1 := fun i => Fin.elim0 i.1
    let z0 : ∀ i : {i : Fin 0 // i ∉ (∅ : Finset (Fin 0))}, Ω i.1 := fun i => Fin.elim0 i.1
    rw [Finset.sum_eq_single x0 (fun x _ h => absurd (funext fun i => Fin.elim0 i.1) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    unfold prodWeight esDerivL2Sq
    rw [Finset.sum_eq_single z0 (fun z _ h => absurd (funext fun i => Fin.elim0 i.1) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]
    refine le_of_eq ?_
    congr 1
    unfold wNormSq
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    unfold prodNoise esDeriv prodNoiseKernel
    rw [Finset.sum_eq_single y0 (fun y _ h => absurd (hy0 y) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single x0 (fun x _ h => absurd (funext fun i => Fin.elim0 i.1) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_mul]
    congr 1
  | succ n ih =>
    intro Ω _ _ κ _ w hw μ hμ_nn hμ_sum q hq ρ hρ0 hρ1 f
    let Ω' : Fin n → Type u := fun i => Ω i.castSucc
    let μ' : ∀ i : Fin n, Ω' i → ℝ := fun i => μ i.castSucc
    let last := Fin.last n
    let μL : Ω last → ℝ := μ last
    -- Decompose `f(y', z) = g(y') + h(y', z)` where `g(y') = 𝔼_z[f(y', z)]`.
    let g : (∀ i : Fin n, Ω' i) → κ → ℂ := fun y' a =>
      ∑ z : Ω last, (μL z : ℂ) * f ((piSnocEquiv Ω).symm (y', z)) a
    let h : (∀ i : Fin n, Ω' i) → Ω last → κ → ℂ := fun y' z a =>
      f ((piSnocEquiv Ω).symm (y', z)) a - g y' a
    have hh0 : ∀ y' a, ∑ z : Ω last, (μL z : ℂ) * h y' z a = 0 := fun y' a => by
      simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : (∑ z : Ω last, (μL z : ℂ)) = 1 := by exact_mod_cast hμ_sum last
      rw [h1, one_mul]; dsimp only [g]; ring
    -- `T_ρ f (y', z) = T_ρ g (y') + ρ · T_ρ (h · z) (y')`.
    have hnoise_split : ∀ (y' : ∀ i : Fin n, Ω' i) (z : Ω last) (a : κ),
        prodNoise ρ μ f ((piSnocEquiv Ω).symm (y', z)) a =
          prodNoise ρ μ' g y' a + (ρ : ℂ) * prodNoise ρ μ' (fun u => h u z) y' a := by
      intro y' z a
      unfold prodNoise
      rw [← Equiv.sum_comp (piSnocEquiv Ω).symm, Fintype.sum_prod_type]
      have hker : ∀ (u : ∀ i : Fin n, Ω' i) (wL : Ω last),
          prodNoiseKernel ρ μ ((piSnocEquiv Ω).symm (y', z)) ((piSnocEquiv Ω).symm (u, wL)) =
            prodNoiseKernel ρ μ' y' u * ((if wL = z then ρ else 0) + (1 - ρ) * μL wL) := by
        intro u wL
        unfold prodNoiseKernel
        rw [Fin.prod_univ_castSucc]
        simp [piSnocEquiv, μ', μL, last]
      simp_rw [hker, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
      have hinner : ∀ u : ∀ i : Fin n, Ω' i,
          (∑ wL : Ω last,
            (((if wL = z then ρ else 0) + (1 - ρ) * μL wL : ℝ) : ℂ) *
              f ((piSnocEquiv Ω).symm (u, wL)) a) =
            g u a + (ρ : ℂ) * h u z a := by
        intro u
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          add_mul, Finset.sum_add_distrib]
        have h1 : (∑ wL : Ω last, ((if wL = z then ρ else 0 : ℝ) : ℂ) *
            f ((piSnocEquiv Ω).symm (u, wL)) a) =
            (ρ : ℂ) * f ((piSnocEquiv Ω).symm (u, z)) a := by
          rw [Finset.sum_eq_single z]
          · simp
          · intro wL _ hne; simp [hne]
          · intro hz; exact absurd (Finset.mem_univ z) hz
        have h2 : (∑ wL : Ω last, (1 - (ρ : ℂ)) * (μL wL : ℂ) *
            f ((piSnocEquiv Ω).symm (u, wL)) a) = (1 - (ρ : ℂ)) * g u a := by
          dsimp only [g]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun wL _ => by ring
        rw [h1, h2]; dsimp only [h]; ring
      rw [Finset.sum_congr rfl fun u _ => by rw [hinner u, mul_add], Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    -- Apply 1-coordinate Hilbert inequality for each fixed `y'`.
    have hmean_Th : ∀ y' a,
        ∑ z : Ω last, (μL z : ℂ) * prodNoise ρ μ' (fun u => h u z) y' a = 0 := by
      intro y' a
      unfold prodNoise
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hcomm : (∑ z : Ω last, (μL z : ℂ) * ((prodNoiseKernel ρ μ' y' u : ℂ) * h u z a)) =
          (prodNoiseKernel ρ μ' y' u : ℂ) * ∑ z : Ω last, (μL z : ℂ) * h u z a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hcomm, hh0 u a, mul_zero]
    set α := (klmBeta q ρ) ^ (2 * q) * (2 * (q : ℝ))⁻¹ ^ q
    have hstep_y : ∀ y' : ∀ i : Fin n, Ω' i,
        (∑ z : Ω last, μL z *
          (wNormSq w (prodNoise ρ μ f ((piSnocEquiv Ω).symm (y', z)))) ^ q) ≤
        (wNormSq w (prodNoise ρ μ' g y') +
          ∑ z : Ω last, μL z * wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q +
        α * ∑ z : Ω last, μL z * (wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q := by
      intro y'
      have hrew : (∑ z : Ω last, μL z *
          (wNormSq w (prodNoise ρ μ f ((piSnocEquiv Ω).symm (y', z)))) ^ q) =
          ∑ z : Ω last, μL z *
            (wNormSq w (fun a => prodNoise ρ μ' g y' a +
              (ρ : ℂ) * prodNoise ρ μ' (fun u => h u z) y' a)) ^ q :=
        Finset.sum_congr rfl fun z _ => by
          congr 2; unfold wNormSq
          exact Finset.sum_congr rfl fun a _ => by rw [hnoise_split y' z a]
      rw [hrew]
      exact klm_one_coord_hilbert hw (hμ_nn last) (hμ_sum last) hq hρ0 hρ1
        (prodNoise ρ μ' g y') (fun z => prodNoise ρ μ' (fun u => h u z) y') (hmean_Th y')
    -- Average `hstep_y` over `y' ~ prodWeight μ'`.
    have hlhs_split : (∑ y : ∀ i, Ω i, prodWeight μ y * (wNormSq w (prodNoise ρ μ f y)) ^ q) =
        ∑ y' : ∀ i : Fin n, Ω' i, prodWeight μ' y' *
          ∑ z : Ω last, μL z *
            (wNormSq w (prodNoise ρ μ f ((piSnocEquiv Ω).symm (y', z)))) ^ q := by
      rw [← Equiv.sum_comp (piSnocEquiv Ω).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hpw : prodWeight μ ((piSnocEquiv Ω).symm (y', z)) = prodWeight μ' y' * μL z := by
        unfold prodWeight; rw [Fin.prod_univ_castSucc]; simp [piSnocEquiv, μ', μL, last]
      rw [hpw, mul_assoc]
    have hsplit_avg :
        (∑ y : ∀ i, Ω i, prodWeight μ y * (wNormSq w (prodNoise ρ μ f y)) ^ q) ≤
          (∑ y' : ∀ i : Fin n, Ω' i, prodWeight μ' y' *
            (wNormSq w (prodNoise ρ μ' g y') +
              ∑ z : Ω last, μL z * wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q) +
          α * ∑ z : Ω last, μL z *
            ∑ y' : ∀ i : Fin n, Ω' i, prodWeight μ' y' *
              (wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q := by
      rw [hlhs_split]
      calc _ ≤ ∑ y' : ∀ i : Fin n, Ω' i, prodWeight μ' y' *
              ((wNormSq w (prodNoise ρ μ' g y') +
                ∑ z : Ω last, μL z * wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q +
              α * ∑ z : Ω last, μL z * (wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q) :=
            Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hstep_y y')
              (prodWeight_nonneg (fun i => hμ_nn i.castSucc) y')
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y' _ => by ring
    -- Term 1: apply IH to vector-valued `F : (∀ i : Fin n, Ω' i) → (κ × (PUnit ⊕ Ω last)) → ℂ`.
    let κ' : Type u := κ × (PUnit.{u + 1} ⊕ Ω last)
    let w' : κ' → ℝ := fun p => match p.2 with
      | Sum.inl _ => w p.1
      | Sum.inr z => w p.1 * μL z
    have hw' : ∀ p : κ', 0 ≤ w' p := fun p => by
      dsimp only [w']
      cases hp : p.2 with
      | inl _ => exact hw p.1
      | inr z => exact mul_nonneg (hw p.1) (hμ_nn last z)
    let F : (∀ i : Fin n, Ω' i) → κ' → ℂ := fun y' p => match p.2 with
      | Sum.inl _ => g y' p.1
      | Sum.inr z => h y' z p.1
    have hF_noise : ∀ y' : ∀ i : Fin n, Ω' i,
        wNormSq w' (prodNoise ρ μ' F y') =
          wNormSq w (prodNoise ρ μ' g y') +
            ∑ z : Ω last, μL z * wNormSq w (prodNoise ρ μ' (fun u => h u z) y') := by
      intro y'
      unfold wNormSq
      rw [Fintype.sum_prod_type]
      have hpu : (default : PUnit.{u + 1}) = PUnit.unit := rfl
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_unique, hpu]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        dsimp only [w', F, prodNoise]; ring
    have hIH1 := ih hw' (μ := μ') (fun i => hμ_nn i.castSucc) (fun i => hμ_sum i.castSucc)
      hq hρ0 hρ1 F
    simp_rw [hF_noise] at hIH1
    -- Term 2: apply IH to `fun u => h u z` for each `z : Ω last`.
    have hIH2 : ∀ z : Ω last,
        (∑ y' : ∀ i : Fin n, Ω' i, prodWeight μ' y' *
          (wNormSq w (prodNoise ρ μ' (fun u => h u z) y')) ^ q) ≤
        ∑ S : Finset (Fin n), α ^ S.card *
          ∑ x : ∀ i : {i // i ∈ S}, Ω' i,
            (∏ i : {i // i ∈ S}, μ' i.1 (x i)) * (esDerivL2Sq w μ' S x (fun u => h u z)) ^ q :=
      fun z => ih hw (fun i => hμ_nn i.castSucc) (fun i => hμ_sum i.castSucc) hq hρ0 hρ1
        (fun u => h u z)
    -- Split `Finset (Fin (n + 1))` into subsets not containing `last` vs containing `last`.
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    have hRHS_split :
        (∑ S : Finset (Fin (n + 1)), α ^ S.card *
          ∑ x : ∀ i : {i // i ∈ S}, Ω i,
            (∏ i : {i // i ∈ S}, μ i.1 (x i)) * (esDerivL2Sq w μ S x f) ^ q) =
        (∑ S : Finset (Fin n), α ^ S.card *
          ∑ x : ∀ i : {i // i ∈ S}, Ω' i,
            (∏ i : {i // i ∈ S}, μ' i.1 (x i)) * (esDerivL2Sq w' μ' S x F) ^ q) +
        α * (∑ z : Ω last, μL z *
          ∑ S : Finset (Fin n), α ^ S.card *
            ∑ x : ∀ i : {i // i ∈ S}, Ω' i,
              (∏ i : {i // i ∈ S}, μ' i.1 (x i)) *
                (esDerivL2Sq w μ' S x (fun u => h u z)) ^ q) := by
      -- Partition `Finset (Fin (n + 1))` by `last ∈ S`.
      let pre (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
        Finset.univ.filter fun j : Fin n => j.castSucc ∈ S
      have hmem_pre : ∀ (S : Finset (Fin (n + 1))) (j : Fin n),
          j ∈ pre S ↔ j.castSucc ∈ S := fun S j => by simp [pre]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun S : Finset (Fin (n + 1)) => last ∉ S)]
      congr 1
      · -- Subsets not containing `last`: biject with `S : Finset (Fin n)` via `S.map emb`.
        refine Finset.sum_bij (fun S _ => pre S)
          (fun _ _ => Finset.mem_univ _)
          (fun S₁ h₁ S₂ h₂ heq => by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [last, (Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2]
            · exact iff_of_eq (by
                simpa only [hmem_pre] using congrArg (fun T : Finset (Fin n) => j ∈ T) heq))
          (fun S _ => ⟨S.map emb, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              simp [emb, last, Fin.castSucc_ne_last]⟩, by
            ext j; simp [hmem_pre, emb]⟩)
          (fun S hS => ?_)
        have hnotL : last ∉ S := (Finset.mem_filter.1 hS).2
        set S' : Finset (Fin n) := pre S
        have hS_eq : S = S'.map emb := by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hnotL, emb, last, Fin.castSucc_ne_last]
          · simp [S', hmem_pre, emb]
        have hcard : S.card = S'.card := by rw [hS_eq, Finset.card_map]
        rw [hcard]; congr 1
        have hnotL' : Fin.last n ∉ S := hnotL
        let eDom : {i : Fin (n + 1) // i ∈ S} ≃ {i : Fin n // i ∈ S'} :=
          { toFun := fun i =>
              ⟨i.1.castPred (fun h => hnotL' (h ▸ i.2)),
                (hmem_pre S _).2 (by rw [Fin.castSucc_castPred]; exact i.2)⟩
            invFun := fun i => ⟨i.1.castSucc, (hmem_pre S i.1).1 i.2⟩
            left_inv := fun i => Subtype.ext (by dsimp only; exact Fin.castSucc_castPred _ _)
            right_inv := fun i => Subtype.ext (by dsimp only; exact Fin.castPred_castSucc _) }
        let eX : (∀ i : {i // i ∈ S}, Ω i.1) ≃ (∀ i : {i // i ∈ S'}, Ω' i.1) :=
          { toFun := fun x i => x (eDom.symm i)
            invFun := fun x i =>
              (Fin.castSucc_castPred i.1 (fun h => hnotL' (h ▸ i.2))) ▸ x (eDom i)
            left_inv := fun x => funext fun i => by
              dsimp only
              exact eq_of_heq ((eqRec_heq (Fin.castSucc_castPred i.1
                (fun h => hnotL' (h ▸ i.2))) _).trans (congr_arg_heq x (eDom.symm_apply_apply i)))
            right_inv := fun x => funext fun i => by
              dsimp only
              exact eq_of_heq (congr_arg_heq x (eDom.apply_symm_apply i)) }
        rw [← Equiv.sum_comp eX.symm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hprod_x : (∏ i : {i // i ∈ S}, μ i.1 (eX.symm x i)) =
            ∏ i : {i // i ∈ S'}, μ' i.1 (x i) := by
          rw [← Equiv.prod_comp eDom.symm]
          exact Finset.prod_congr rfl fun i _ =>
            congrArg (μ' i.1) (congrFun (eX.apply_symm_apply x) i)
        rw [hprod_x]; congr 2
        -- Show `esDerivL2Sq` matches `F` by orthogonality in `z`.
        let eCompl : {i : Fin (n + 1) // i ∉ S} ≃ ({i : Fin n // i ∉ S'} ⊕ PUnit.{u + 1}) :=
          { toFun := fun i =>
              if hi : i.1 = last then Sum.inr PUnit.unit
              else Sum.inl ⟨i.1.castPred hi, fun hm => i.2 (by
                have : (i.1.castPred hi).castSucc ∈ S := (hmem_pre S _).1 hm
                rwa [Fin.castSucc_castPred] at this)⟩
            invFun := Sum.elim
              (fun i => ⟨i.1.castSucc, fun hm => i.2 ((hmem_pre S i.1).2 hm)⟩)
              (fun _ => ⟨last, hnotL⟩)
            left_inv := fun i => by
              dsimp only; by_cases hi : i.1 = last
              · rw [dite_eq_left hi]; exact Subtype.ext hi.symm
              · rw [dite_eq_right hi]; exact Subtype.ext (Fin.castSucc_castPred i.1 hi)
            right_inv := fun s => by
              cases s with
              | inl i => simp [Fin.castSucc_ne_last, last]
              | inr u => cases u; simp [last] }
        let eY : (∀ i : {i // i ∉ S}, Ω i.1) ≃ ((∀ i : {i // i ∉ S'}, Ω' i.1) × Ω last) :=
          (Equiv.piCongrLeft' (fun i : {i // i ∉ S} => Ω i.1) eCompl).trans <|
          (Equiv.sumPiEquivProdPi (fun s => Ω (eCompl.symm s).1)).trans <|
          Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique PUnit.{u + 1} (Ω last))
        unfold esDerivL2Sq
        rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hprod_y : ∀ z : Ω last,
            (∏ i : {i // i ∉ S}, μ i.1 (eY.symm (y', z) i)) =
              (∏ i : {i // i ∉ S'}, μ' i.1 (y' i)) * μL z := by
          intro z
          have hpu : (default : PUnit.{u + 1}) = PUnit.unit := rfl
          rw [← Equiv.prod_comp eCompl.symm, Fintype.prod_sum_type,
            Fintype.prod_unique (ι := PUnit.{u + 1}), hpu]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have h1 := congrFun (congrArg Prod.fst (eY.apply_symm_apply (y', z))) i
            exact congrArg (μ' i.1) h1
          · have h2 := congrArg Prod.snd (eY.apply_symm_apply (y', z))
            exact congrArg μL h2
        simp_rw [hprod_y, mul_assoc, ← Finset.mul_sum]
        congr 1
        -- Split `esDeriv` into `g` and `h` parts.
        have hder_eq : ∀ (z : Ω last) (a : κ),
            esDeriv μ S (eX.symm x) f (eY.symm (y', z)) a =
              esDeriv μ' S' x g y' a + esDeriv μ' S' x (fun u => h u z) y' a := by
          intro z a; unfold esDeriv
          rw [← Finset.sum_add_distrib, ← Equiv.sum_comp eX.symm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [← mul_add]
          have hwt : (∏ i : {i // i ∈ S},
              ((if eX.symm z' i = eX.symm x i then (1 : ℂ) else 0) - (μ i.1 (eX.symm z' i) : ℂ))) =
              ∏ i : {i // i ∈ S'},
                ((if z' i = x i then (1 : ℂ) else 0) - (μ' i.1 (z' i) : ℂ)) := by
            rw [← Equiv.prod_comp eDom.symm]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hz1 : eX.symm z' (eDom.symm i) = z' i := congrFun (eX.apply_symm_apply z') i
            have hx1 : eX.symm x (eDom.symm i) = x i := congrFun (eX.apply_symm_apply x) i
            rw [hz1, hx1]; rfl
          have harg : (fun j : Fin (n + 1) =>
              if hj : j ∈ S then eX.symm z' ⟨j, hj⟩ else eY.symm (y', z) ⟨j, hj⟩) =
              (piSnocEquiv Ω).symm
                (fun j : Fin n => if hj : j ∈ S' then z' ⟨j, hj⟩ else y' ⟨j, hj⟩, z) := by
            funext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · rw [dite_eq_right hnotL]
              simp only [piSnocEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last]
              exact congrArg Prod.snd (eY.apply_symm_apply (y', z))
            · simp only [piSnocEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
              by_cases hk : k ∈ S'
              · have hkS : k.castSucc ∈ S := (hmem_pre S k).1 hk
                rw [dite_eq_left hkS, dite_eq_left hk]
                exact congrFun (eX.apply_symm_apply z') ⟨k, hk⟩
              · have hkS : k.castSucc ∉ S := fun hm => hk ((hmem_pre S k).2 hm)
                rw [dite_eq_right hkS, dite_eq_right hk]
                exact congrFun (congrArg Prod.fst (eY.apply_symm_apply (y', z))) ⟨k, hk⟩
          rw [hwt, harg]; dsimp only [h]; ring
        -- Use orthogonality `∑ z, μL z * esDeriv μ' S' x (h · z) y' a = 0`.
        have horth : ∀ a : κ,
            ∑ z : Ω last, (μL z : ℂ) * esDeriv μ' S' x (fun u => h u z) y' a = 0 := by
          intro a; unfold esDeriv; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun z' _ => ?_
          have hpull : (∑ z : Ω last, (μL z : ℂ) *
              ((∏ i : {i // i ∈ S'}, ((if z' i = x i then (1 : ℂ) else 0) - (μ' i.1 (z' i) : ℂ))) *
                h (fun j => if h : j ∈ S' then z' ⟨j, h⟩ else y' ⟨j, h⟩) z a)) =
              (∏ i : {i // i ∈ S'}, ((if z' i = x i then (1 : ℂ) else 0) - (μ' i.1 (z' i) : ℂ))) *
              ∑ z : Ω last, (μL z : ℂ) *
                h (fun j => if h : j ∈ S' then z' ⟨j, h⟩ else y' ⟨j, h⟩) z a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
          rw [hpull, hh0 _ a, mul_zero]
        have hpyth : (∑ z : Ω last, μL z *
            wNormSq w (esDeriv μ S (eX.symm x) f (eY.symm (y', z)))) =
            wNormSq w (esDeriv μ' S' x g y') +
              ∑ z : Ω last, μL z * wNormSq w (esDeriv μ' S' x (fun u => h u z) y') := by
          have hrew : (∑ z : Ω last, μL z *
              wNormSq w (esDeriv μ S (eX.symm x) f (eY.symm (y', z)))) =
              ∑ z : Ω last, μL z *
                wNormSq w (fun a => esDeriv μ' S' x g y' a +
                  (1 : ℝ) * esDeriv μ' S' x (fun u => h u z) y' a) :=
            Finset.sum_congr rfl fun z _ => by
              congr 2; funext a; simp [hder_eq z a]
          rw [hrew]
          have hstep : (∑ z : Ω last, μL z *
              wNormSq w (fun a => esDeriv μ' S' x g y' a +
                (1 : ℝ) * esDeriv μ' S' x (fun u => h u z) y' a)) =
              (∑ z : Ω last, μL z) * wNormSq w (esDeriv μ' S' x g y') +
              2 * (∑ z : Ω last, μL z *
                wInnerRe w (esDeriv μ' S' x g y')
                  (esDeriv μ' S' x (fun u => h u z) y')) +
              ∑ z : Ω last, μL z *
                wNormSq w (esDeriv μ' S' x (fun u => h u z) y') := by
            simp_rw [wNormSq_add_smul, one_pow, one_mul, mul_add, Finset.sum_add_distrib]
            rw [← Finset.sum_mul, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun z _ => by ring
          rw [hstep]
          have hcross0 : ∑ z : Ω last, μL z *
              wInnerRe w (esDeriv μ' S' x g y') (esDeriv μ' S' x (fun u => h u z) y') = 0 := by
            unfold wInnerRe
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun a _ => ?_
            have h1 : (∑ z : Ω last, μL z * (w a *
                (esDeriv μ' S' x g y' a * star (esDeriv μ' S' x (fun u => h u z) y' a)).re)) =
                w a * (esDeriv μ' S' x g y' a *
                  star (∑ z : Ω last, (μL z : ℂ) * esDeriv μ' S' x (fun u => h u z) y' a)).re := by
              rw [star_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              have : (esDeriv μ' S' x g y' a * ((μL z : ℂ) *
                  star (esDeriv μ' S' x (fun u => h u z) y' a))).re = μL z *
                  (esDeriv μ' S' x g y' a * star (esDeriv μ' S' x (fun u => h u z) y' a)).re := by
                rw [show esDeriv μ' S' x g y' a * ((μL z : ℂ) *
                    star (esDeriv μ' S' x (fun u => h u z) y' a)) = (μL z : ℂ) *
                    (esDeriv μ' S' x g y' a * star (esDeriv μ' S' x (fun u => h u z) y' a)) by ring,
                  Complex.re_ofReal_mul]
              rw [← Complex.star_def, this]; ring
            rw [h1, horth a, star_zero, mul_zero, Complex.zero_re, mul_zero]
          rw [hcross0, hμ_sum last]; ring
        rw [hpyth]
        -- Finally show `wNormSq w' (esDeriv μ' S' x F y')` equals the same sum!
        unfold wNormSq
        rw [Fintype.sum_prod_type]
        have hpu : (default : PUnit.{u + 1}) = PUnit.unit := rfl
        simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_unique, hpu]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          dsimp only [w', F, esDeriv]; ring
      · -- Subsets containing `last`: biject with `S' : Finset (Fin n)` via `insert last`.
        have hrhs_rew :
            α * (∑ z : Ω last, μL z *
              ∑ S' : Finset (Fin n), α ^ S'.card *
                ∑ x : ∀ i : {i // i ∈ S'}, Ω' i,
                  (∏ i : {i // i ∈ S'}, μ' i.1 (x i)) *
                    (esDerivL2Sq w μ' S' x (fun u => h u z)) ^ q) =
            ∑ S' : Finset (Fin n), (α * α ^ S'.card) *
              ∑ z : Ω last, μL z *
                ∑ x : ∀ i : {i // i ∈ S'}, Ω' i,
                  (∏ i : {i // i ∈ S'}, μ' i.1 (x i)) *
                    (esDerivL2Sq w μ' S' x (fun u => h u z)) ^ q := by
          rw [Finset.mul_sum]
          have h1 : ∀ z : Ω last, α * (μL z * ∑ S' : Finset (Fin n), α ^ S'.card *
              ∑ x : ∀ i : {i // i ∈ S'}, Ω' i, (∏ i : {i // i ∈ S'}, μ' i.1 (x i)) *
                (esDerivL2Sq w μ' S' x (fun u => h u z)) ^ q) =
              ∑ S' : Finset (Fin n), (α * α ^ S'.card) * (μL z *
                ∑ x : ∀ i : {i // i ∈ S'}, Ω' i, (∏ i : {i // i ∈ S'}, μ' i.1 (x i)) *
                  (esDerivL2Sq w μ' S' x (fun u => h u z)) ^ q) := fun z => by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S' _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S' _ => by rw [← Finset.mul_sum]
        rw [hrhs_rew]
        refine Finset.sum_bij (fun S _ => pre S)
          (fun _ _ => Finset.mem_univ _)
          (fun S₁ h₁ S₂ h₂ heq => by
            have hL₁ : last ∈ S₁ := by simpa using (Finset.mem_filter.1 h₁).2
            have hL₂ : last ∈ S₂ := by simpa using (Finset.mem_filter.1 h₂).2
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [last, hL₁, hL₂]
            · exact iff_of_eq (by
                simpa only [hmem_pre] using congrArg (fun T : Finset (Fin n) => j ∈ T) heq))
          (fun S' _ => ⟨insert last (S'.map emb),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, by
            ext j; simp [hmem_pre, emb, last, Fin.castSucc_ne_last]⟩)
          (fun S hS => ?_)
        have hL : last ∈ S := by simpa using (Finset.mem_filter.1 hS).2
        set S' : Finset (Fin n) := pre S
        have hS_eq : S = insert last (S'.map emb) := by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [last, hL]
          · simp [S', hmem_pre, emb, last, Fin.castSucc_ne_last]
        have hcard : S.card = S'.card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem (by simp [emb, last, Fin.castSucc_ne_last]),
            Finset.card_map]
        rw [hcard, pow_succ']; congr 1
        let eDom : {i : Fin (n + 1) // i ∈ S} ≃ ({i : Fin n // i ∈ S'} ⊕ PUnit.{u + 1}) :=
          { toFun := fun i =>
              if hi : i.1 = last then Sum.inr PUnit.unit
              else Sum.inl ⟨i.1.castPred hi,
                (hmem_pre S _).2 (by rw [Fin.castSucc_castPred]; exact i.2)⟩
            invFun := Sum.elim
              (fun i => ⟨i.1.castSucc, (hmem_pre S i.1).1 i.2⟩)
              (fun _ => ⟨last, hL⟩)
            left_inv := fun i => by
              dsimp only; by_cases hi : i.1 = last
              · rw [dite_eq_left hi]; exact Subtype.ext hi.symm
              · rw [dite_eq_right hi]; exact Subtype.ext (Fin.castSucc_castPred i.1 hi)
            right_inv := fun s => by
              cases s with
              | inl i => simp [Fin.castSucc_ne_last, last]
              | inr u => cases u; simp [last] }
        let eX : (∀ i : {i // i ∈ S}, Ω i.1) ≃ (Ω last × (∀ i : {i // i ∈ S'}, Ω' i.1)) :=
          (Equiv.piCongrLeft' (fun i : {i // i ∈ S} => Ω i.1) eDom).trans <|
          (Equiv.sumPiEquivProdPi (fun s => Ω (eDom.symm s).1)).trans <|
          (Equiv.prodComm _ _).trans <|
          Equiv.prodCongr (Equiv.funUnique PUnit.{u + 1} (Ω last)) (Equiv.refl _)
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        have hprod_x : (∏ i : {i // i ∈ S}, μ i.1 (eX.symm (z, x') i)) =
            μL z * ∏ i : {i // i ∈ S'}, μ' i.1 (x' i) := by
          have hpu : (default : PUnit.{u + 1}) = PUnit.unit := rfl
          rw [← Equiv.prod_comp eDom.symm, Fintype.prod_sum_type, mul_comm,
            Fintype.prod_unique, hpu]
          congr 1
          · exact congrArg μL (congrArg Prod.fst (eX.apply_symm_apply (z, x')))
          · refine Finset.prod_congr rfl fun i _ =>
              congrArg (μ' i.1) (congrFun (congrArg Prod.snd (eX.apply_symm_apply (z, x'))) i)
        rw [hprod_x, mul_assoc]; congr 3
        -- Identify `esDerivL2Sq` for `S` with `esDerivL2Sq` of `h · z` on `S'`.
        let eCompl : {i : Fin (n + 1) // i ∉ S} ≃ {i : Fin n // i ∉ S'} :=
          { toFun := fun i =>
              ⟨i.1.castPred (fun h => i.2 (h ▸ hL)), fun hm => i.2 (by
                have : (i.1.castPred _).castSucc ∈ S := (hmem_pre S _).1 hm
                rwa [Fin.castSucc_castPred] at this)⟩
            invFun := fun i => ⟨i.1.castSucc, fun hm => i.2 ((hmem_pre S i.1).2 hm)⟩
            left_inv := fun i => Subtype.ext (Fin.castSucc_castPred i.1 (fun h => i.2 (h ▸ hL)))
            right_inv := fun i =>
              Subtype.ext (Fin.castPred_castSucc (h' := Fin.castSucc_ne_last i.1)) }
        let eY : (∀ i : {i // i ∉ S}, Ω i.1) ≃ (∀ i : {i // i ∉ S'}, Ω' i.1) :=
          Equiv.piCongrLeft' (fun i : {i // i ∉ S} => Ω i.1) eCompl
        unfold esDerivL2Sq
        rw [← Equiv.sum_comp eY.symm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hprod_y : (∏ i : {i // i ∉ S}, μ i.1 (eY.symm y' i)) =
            ∏ i : {i // i ∉ S'}, μ' i.1 (y' i) := by
          rw [← Equiv.prod_comp eCompl.symm]
          refine Finset.prod_congr rfl fun i _ => ?_
          have h1 := congrFun (eY.apply_symm_apply y') i
          exact congrArg (μ' i.1) h1
        rw [hprod_y]; congr 2
        ext a
        unfold esDeriv
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        have hwt_split : ∀ wL : Ω last,
            (∏ i : {i // i ∈ S},
              ((if eX.symm (wL, z') i = eX.symm (z, x') i then (1 : ℂ) else 0) -
                (μ i.1 (eX.symm (wL, z') i) : ℂ))) =
            ((if wL = z then (1 : ℂ) else 0) - (μL wL : ℂ)) *
              ∏ i : {i // i ∈ S'},
                ((if z' i = x' i then (1 : ℂ) else 0) - (μ' i.1 (z' i) : ℂ)) := by
          intro wL
          have hpu : (default : PUnit.{u + 1}) = PUnit.unit := rfl
          rw [← Equiv.prod_comp eDom.symm, Fintype.prod_sum_type, mul_comm,
            Fintype.prod_unique, hpu]
          congr 1
          · have h1 : eX.symm (wL, z') (eDom.symm (Sum.inr PUnit.unit)) = wL :=
              congrArg Prod.fst (eX.apply_symm_apply (wL, z'))
            have h2 : eX.symm (z, x') (eDom.symm (Sum.inr PUnit.unit)) = z :=
              congrArg Prod.fst (eX.apply_symm_apply (z, x'))
            rw [h1, h2]; rfl
          · refine Finset.prod_congr rfl fun i _ => ?_
            have h1 : eX.symm (wL, z') (eDom.symm (Sum.inl i)) = z' i :=
              congrFun (congrArg Prod.snd (eX.apply_symm_apply (wL, z'))) i
            have h2 : eX.symm (z, x') (eDom.symm (Sum.inl i)) = x' i :=
              congrFun (congrArg Prod.snd (eX.apply_symm_apply (z, x'))) i
            rw [h1, h2]; rfl
        have harg_split : ∀ wL : Ω last,
            (fun j : Fin (n + 1) =>
              if hj : j ∈ S then eX.symm (wL, z') ⟨j, hj⟩ else eY.symm y' ⟨j, hj⟩) =
            (piSnocEquiv Ω).symm
              (fun j : Fin n => if hj : j ∈ S' then z' ⟨j, hj⟩ else y' ⟨j, hj⟩, wL) := by
          intro wL; funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · rw [dite_eq_left hL]
            simp only [piSnocEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last]
            exact congrArg Prod.fst (eX.apply_symm_apply (wL, z'))
          · simp only [piSnocEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
            by_cases hk : k ∈ S'
            · rw [dite_eq_left ((hmem_pre S k).1 hk), dite_eq_left hk]
              exact congrFun (congrArg Prod.snd (eX.apply_symm_apply (wL, z'))) ⟨k, hk⟩
            · rw [dite_eq_right (fun hm => hk ((hmem_pre S k).2 hm)), dite_eq_right hk]
              exact congrFun (eY.apply_symm_apply y') ⟨k, hk⟩
        simp_rw [hwt_split, harg_split]
        set u' : ∀ i : Fin n, Ω' i := fun j => if hj : j ∈ S' then z' ⟨j, hj⟩ else y' ⟨j, hj⟩
        have hpull : ∀ wL : Ω last,
            (((if wL = z then (1 : ℂ) else 0) - (μL wL : ℂ)) *
              ∏ i : {i // i ∈ S'}, ((if z' i = x' i then (1 : ℂ) else 0) - (μ' i.1 (z' i) : ℂ))) *
              f ((piSnocEquiv Ω).symm (u', wL)) a =
            (∏ i : {i // i ∈ S'}, ((if z' i = x' i then (1 : ℂ) else 0) - (μ' i.1 (z' i) : ℂ))) *
              (((if wL = z then (1 : ℂ) else 0) - (μL wL : ℂ)) *
                f ((piSnocEquiv Ω).symm (u', wL)) a) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]; congr 1
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single z (fun _ _ hw => by simp [hw]) (by simp)]
        simp; rfl
    rw [hRHS_split]
    have hα_nn : 0 ≤ α := by have hb := klmBeta_pos hq hρ0 hρ1; positivity
    have hT2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Ω last))) fun z _ =>
        mul_le_mul_of_nonneg_left (hIH2 z) (hμ_nn last z)) hα_nn
    linarith

/-- Scalar complex-valued product-space hypercontractivity via Efron–Stein derivatives:
For any finite product probability space `(∀ i : Fin n, Ω i)` with product measure `∏ i, μ i`,
any `q ≥ 1`, and any `0 < ρ < (3 √(2q))⁻¹`:
`𝔼_y[|T_ρ f(y)|^{2q}] ≤ ∑_{S ⊆ Fin n} β^{2q |S|} (2q)^{-q |S|} 𝔼_{x_S}[‖D_{S, x} f‖₂^{2q}]`. -/
theorem klm_product_complex {n : ℕ} {Ω : Fin n → Type u} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ_nn : ∀ i z, 0 ≤ μ i z) (hμ_sum : ∀ i, ∑ z : Ω i, μ i z = 1)
    {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < (3 * Real.sqrt (2 * q))⁻¹)
    (f : (∀ i, Ω i) → ℂ) :
    (∑ y : ∀ i, Ω i, prodWeight μ y *
      ‖prodNoise ρ μ (fun z (_ : PUnit.{u + 1}) => f z) y PUnit.unit‖ ^ (2 * q)) ≤
      ∑ S : Finset (Fin n),
        ((klmBeta q ρ) ^ (2 * q) * (2 * (q : ℝ))⁻¹ ^ q) ^ S.card *
          ∑ x : ∀ i : {i // i ∈ S}, Ω i,
            (∏ i : {i // i ∈ S}, μ i.1 (x i)) *
              (∑ y : ∀ i : {i // i ∉ S}, Ω i,
                (∏ i : {i // i ∉ S}, μ i.1 (y i)) *
                  ‖esDeriv μ S x (fun z (_ : PUnit.{u + 1}) => f z) y PUnit.unit‖ ^ 2) ^ q := by
  have h := klm_product_hilbert (w := fun _ : PUnit.{u + 1} => (1 : ℝ)) (fun _ => zero_le_one)
    hμ_nn hμ_sum hq hρ0 hρ1 (fun z _ => f z)
  have hpu : (default : PUnit.{u + 1}) = PUnit.unit := rfl
  have hlhs : ∀ y : ∀ i, Ω i,
      (wNormSq (fun _ : PUnit.{u + 1} => (1 : ℝ)) (prodNoise ρ μ (fun z _ => f z) y)) ^ q =
      ‖prodNoise ρ μ (fun z _ => f z) y PUnit.unit‖ ^ (2 * q) := fun y => by
    unfold wNormSq; simp only [Fintype.sum_unique, hpu, one_mul, ← pow_mul, mul_comm 2 q]; rfl
  have hrhs : ∀ (S : Finset (Fin n)) (x : ∀ i : {i // i ∈ S}, Ω i),
      esDerivL2Sq (fun _ : PUnit.{u + 1} => (1 : ℝ)) μ S x (fun z _ => f z) =
      ∑ y : ∀ i : {i // i ∉ S}, Ω i, (∏ i : {i // i ∉ S}, μ i.1 (y i)) *
        ‖esDeriv μ S x (fun z _ => f z) y PUnit.unit‖ ^ 2 := fun S x => by
    unfold esDerivL2Sq wNormSq; simp only [Fintype.sum_unique, hpu, one_mul]; rfl
  simpa only [hlhs, hrhs] using h

end ProductHypercontractivity

end CslibFrontier.Foundations.BooleanAnalysis
