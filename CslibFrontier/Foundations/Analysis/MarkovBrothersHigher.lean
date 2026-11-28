module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.Algebra
import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.Interlacing
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Higher-order Markov brothers' inequality

For every real polynomial `p` of degree at most `d` bounded by `M` on `[-1, 1]`, and every order
`k : ℕ`, the `k`-th derivative satisfies `|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M` on `[-1, 1]`, where
`T_d` is the `d`-th Chebyshev polynomial of the first kind.

The proof combines root interlacing and Lagrange interpolation in the outer region `|x| ≥ γ_{max}`
(with `γ_{max}` the largest root of `T_d^{(k+1)}`), a Sturm comparison lower bound on
`arccos γ_{max}`, Bernstein's ellipse inequality via the maximum modulus principle, a discrete
roots-of-unity Cauchy derivative estimate, and an elementary Stirling/logarithm bound.

## Main definitions

* `CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.intervalSupNorm`
* `CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.polySupNorm`

## Main results

* `CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.abs_eval_iterate_derivative_le_chebyshev`
* `CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.markov_brothers_inequality_sharp`
-/

public section

namespace CslibFrontier.Foundations.Analysis.MarkovBrothersHigher

open Finset Polynomial Real

/-! ### Supremum norms of real polynomials on closed intervals -/

/-- The supremum norm `sup_{x ∈ [a, b]} |p(x)|` of a real polynomial on `[a, b]`. -/
noncomputable def intervalSupNorm (p : ℝ[X]) (a b : ℝ) : ℝ :=
  sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)

/-- The supremum norm `‖p‖ = sup_{x ∈ [-1, 1]} |p(x)|` of a real polynomial on `[-1, 1]`. -/
noncomputable def polySupNorm (p : ℝ[X]) : ℝ :=
  intervalSupNorm p (-1) 1

theorem polySupNorm_eq_intervalSupNorm (p : ℝ[X]) :
    polySupNorm p = intervalSupNorm p (-1) 1 := by rfl

private theorem isCompact_abs_eval_image (p : ℝ[X]) (a b : ℝ) :
    IsCompact ((fun x ↦ |p.eval x|) '' Set.Icc a b) :=
  isCompact_Icc.image (continuous_abs.comp p.continuous)

private theorem bddAbove_abs_eval_image (p : ℝ[X]) (a b : ℝ) :
    BddAbove ((fun x ↦ |p.eval x|) '' Set.Icc a b) :=
  (isCompact_abs_eval_image p a b).bddAbove

theorem abs_eval_le_intervalSupNorm (p : ℝ[X]) {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |p.eval x| ≤ intervalSupNorm p a b :=
  le_csSup (bddAbove_abs_eval_image p a b) ⟨x, hx, rfl⟩

theorem intervalSupNorm_le (p : ℝ[X]) {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) : intervalSupNorm p a b ≤ M :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

theorem intervalSupNorm_nonneg (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ intervalSupNorm p a b :=
  (abs_nonneg _).trans (abs_eval_le_intervalSupNorm p (Set.left_mem_Icc.mpr hab))

theorem exists_mem_Icc_abs_eval_eq_intervalSupNorm (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, |p.eval x| = intervalSupNorm p a b := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (continuous_abs.comp p.continuous).continuousOn
  refine ⟨x, hx, le_antisymm (abs_eval_le_intervalSupNorm p hx) ?_⟩
  exact intervalSupNorm_le p hab fun y hy ↦ hmax hy

theorem abs_eval_le_polySupNorm (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ polySupNorm p :=
  abs_eval_le_intervalSupNorm p hx

theorem polySupNorm_le (p : ℝ[X]) {M : ℝ} (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    polySupNorm p ≤ M :=
  intervalSupNorm_le p (by norm_num) hM

theorem polySupNorm_nonneg (p : ℝ[X]) : 0 ≤ polySupNorm p :=
  intervalSupNorm_nonneg p (by norm_num)

theorem exists_mem_Icc_abs_eval_eq_polySupNorm (p : ℝ[X]) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| = polySupNorm p :=
  exists_mem_Icc_abs_eval_eq_intervalSupNorm p (by norm_num)

/-! ### Step 3: Sturm lower bound on `θ₁ = arccos(γ_{max})` -/

/-- Second derivative nonpositivity at an interior local maximum. -/
private theorem deriv2_nonpos_of_isLocalMax {f f' f'' : ℝ → ℝ} {c : ℝ}
    (hmax : IsLocalMax f c) (hf' : ∀ t, HasDerivAt f (f' t) t) (hf'' : HasDerivAt f' (f'' c) c) :
    f'' c ≤ 0 := by
  have hf'c : f' c = 0 := (hf' c).deriv ▸ hmax.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hev_max : ∀ᶠ t in nhds c, f t ≤ f c := hmax
  have hev_slope : ∀ᶠ t in nhdsWithin c (Set.Ioi c), 0 < (f' t - f' c) / (t - c) := by
    have htend : Filter.Tendsto (fun t ↦ (f' t - f' c) / (t - c)) (nhdsWithin c {c}ᶜ)
        (nhds (f'' c)) := by
      have hslope : slope f' c = fun t ↦ (f' t - f' c) / (t - c) :=
        funext fun t ↦ slope_def_field f' c t
      simpa only [hslope] using hasDerivAt_iff_tendsto_slope.mp hf''
    exact (htend.mono_left (nhdsWithin_mono c fun t ht ↦ ne_of_gt ht)).eventually
      (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_max
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev_slope
  set r := min (δ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have hf'_pos : ∀ t ∈ Set.Ioo c (c + r), 0 < f' t := by
    intro t ht
    have hdist : dist t c < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2, min_le_right (δ / 2) (ε / 2)]
    have hq : 0 < (f' t - f' c) / (t - c) := hε ⟨Metric.mem_ball.mpr hdist, ht.1⟩
    rw [hf'c, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr ht.1)] at hq
    exact hq
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : c < c + r)
    (fun t _ ↦ (hf' t).continuousAt.continuousWithinAt) fun t _ ↦ hf' t
  have hfr_le : f (c + r) ≤ f c := by
    apply hδ
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
    linarith [min_le_left (δ / 2) (ε / 2)]
  have hle0 : f' ξ ≤ 0 := by
    rw [hslope]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith [hf'_pos ξ hξ]

/-- **Step 3 conclusion**: for `2 ≤ k` and `k + 3 ≤ d`, the largest root `γ_{max}` of
`T_d^{(k+1)}` lies in `(0, 1)` and satisfies
`s (1 - 5 / (4 d²)) + √(1 - s²) (3 / (2 d)) ≤ √(1 - γ_{max}²)` where `s = √(k(k+1)) / d`. -/
private theorem sin_arccos_largest_root_ge {d k : ℕ} (hk2 : 2 ≤ k) (hk3 : k + 3 ≤ d)
    {γ : Fin (d - 1 - k) → ℝ} (hγ_mono : StrictMono γ)
    (hγ_mem : ∀ j, γ j ∈ Set.Ioo (-1 : ℝ) 1)
    (hγ_root : ∀ j, (derivative^[k + 1] (Chebyshev.T ℝ d)).eval (γ j) = 0) :
    let γmax := γ ⟨d - 2 - k, by omega⟩
    let s := √((k : ℝ) * ((k : ℝ) + 1)) / (d : ℝ)
    0 < γmax ∧ s < 1 ∧
      s * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (d : ℝ))) ≤
        √(1 - γmax ^ 2) := by
  intro γmax s
  let m : ℕ := d - 1 - k
  have hm2 : 2 ≤ m := by omega
  set H : ℝ[X] := derivative^[k + 1] (Chebyshev.T ℝ d)
  have hk_lt : k < d := by omega
  obtain ⟨hH_deg, hH_lc, -⟩ := chebyshev_iterate_derivative_roots hk_lt
  have hH_ne : H ≠ 0 := leadingCoeff_ne_zero.mp hH_lc.ne'
  have hH_fac : H = C H.leadingCoeff * ∏ j : Fin m, (X - C (γ j)) :=
    eq_C_leadingCoeff_mul_prod_of_roots hH_deg hH_ne hγ_mono hγ_root
  -- Parity of `H`: `H(-x) = (-1)^m H(x)`
  have hH_par : ∀ x : ℝ, H.eval (-x) = (-1 : ℝ) ^ m * H.eval x := by
    intro x
    have h1 := congrArg (eval x) (chebyshev_iterate_derivative_comp_neg_X d (k + 1))
    have hsub : d - (k + 1) = m := by omega
    simpa [H, hsub, eval_comp, eval_neg, eval_X, eval_mul, eval_C] using h1
  have hγmax_pos : 0 < γmax := by
    have h0_lt : γ ⟨0, by omega⟩ < γmax := hγ_mono (Fin.lt_def.mpr (by dsimp [γmax]; omega))
    have hneg_root : H.eval (-γ ⟨0, by omega⟩) = 0 := by
      rw [hH_par, hγ_root, mul_zero]
    have hle_max : ∀ r : ℝ, H.eval r = 0 → r ≤ γmax := by
      intro r hr
      rw [hH_fac, eval_mul, eval_C, eval_prod] at hr
      rcases mul_eq_zero.mp hr with h0 | hprod
      · exact absurd h0 hH_lc.ne'
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
        rw [hj]
        exact hγ_mono.monotone (Fin.le_def.mpr (by dsimp [γmax]; omega))
    have h1 := hle_max (-γ ⟨0, by omega⟩) hneg_root
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs_lt : s < 1 := by
    rw [div_lt_one hdR]
    have hkk : (k : ℝ) * ((k : ℝ) + 1) < (d : ℝ) ^ 2 := by
      have : (k : ℝ) + 3 ≤ d := by exact_mod_cast hk3
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc √((k : ℝ) * ((k : ℝ) + 1)) < √((d : ℝ) ^ 2) := sqrt_lt_sqrt (by positivity) hkk
      _ = d := sqrt_sq hdR.le
  refine ⟨hγmax_pos, hs_lt, ?_⟩
  set θ₁ : ℝ := arccos γmax
  have hγmax_lt1 : γmax < 1 := (hγ_mem _).2
  have hθ₁_pos : 0 < θ₁ := arccos_pos.mpr hγmax_lt1
  have hθ₁_lt_pi2 : θ₁ < π / 2 := arccos_lt_pi_div_two.mpr hγmax_pos
  have hcos_θ₁ : cos θ₁ = γmax := cos_arccos (by linarith) hγmax_lt1.le
  have hsin_θ₁ : sin θ₁ = √(1 - γmax ^ 2) := sin_arccos γmax
  -- Define `w(θ) = (sin θ)^(k+1) * H(cos θ)` and its first two derivatives
  let w : ℝ → ℝ := fun θ ↦ (sin θ) ^ (k + 1) * H.eval (cos θ)
  let w' : ℝ → ℝ := fun θ ↦
    ((k + 1 : ℕ) : ℝ) * (sin θ) ^ k * cos θ * H.eval (cos θ) -
      (sin θ) ^ (k + 2) * (derivative H).eval (cos θ)
  let w'' : ℝ → ℝ := fun θ ↦
    ((k : ℝ) * ((k : ℝ) + 1) - (d : ℝ) ^ 2 * (sin θ) ^ 2) * (sin θ) ^ (k - 1) * H.eval (cos θ)
  have hw_deriv : ∀ θ : ℝ, HasDerivAt w (w' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t ↦ (sin t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (sin θ) ^ k * cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (k + 1)
    have h2 : HasDerivAt (fun t ↦ H.eval (cos t)) ((derivative H).eval (cos θ) * (-sin θ)) θ :=
      (H.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [w', pow_succ]
    ring
  have hw'_deriv : ∀ θ : ℝ, HasDerivAt w' (w'' θ) θ := by
    intro θ
    have ha : HasDerivAt (fun t ↦ ((k + 1 : ℕ) : ℝ) * (sin t) ^ k * cos t * H.eval (cos t))
        ((((k + 1 : ℕ) : ℝ) * ((k : ℝ) * (sin θ) ^ (k - 1) * cos θ) * cos θ +
          ((k + 1 : ℕ) : ℝ) * (sin θ) ^ k * (-sin θ)) * H.eval (cos θ) +
          ((k + 1 : ℕ) : ℝ) * (sin θ) ^ k * cos θ *
            ((derivative H).eval (cos θ) * (-sin θ))) θ := by
      have hsk : HasDerivAt (fun t ↦ (sin t) ^ k) ((k : ℝ) * (sin θ) ^ (k - 1) * cos θ) θ := by
        simpa using (Real.hasDerivAt_sin θ).fun_pow k
      have h1 : HasDerivAt (fun t ↦ ((k + 1 : ℕ) : ℝ) * (sin t) ^ k * cos t)
          (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * (sin θ) ^ (k - 1) * cos θ) * cos θ +
            ((k + 1 : ℕ) : ℝ) * (sin θ) ^ k * (-sin θ)) θ :=
        (hsk.const_mul _).mul (Real.hasDerivAt_cos θ)
      have h2 : HasDerivAt (fun t ↦ H.eval (cos t)) ((derivative H).eval (cos θ) * (-sin θ)) θ :=
        (H.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)
      exact h1.mul h2
    have hb : HasDerivAt (fun t ↦ (sin t) ^ (k + 2) * (derivative H).eval (cos t))
        ((((k + 2 : ℕ) : ℝ) * (sin θ) ^ (k + 1) * cos θ) * (derivative H).eval (cos θ) +
          (sin θ) ^ (k + 2) * ((derivative (derivative H)).eval (cos θ) * (-sin θ))) θ := by
      have hs2 : HasDerivAt (fun t ↦ (sin t) ^ (k + 2))
          (((k + 2 : ℕ) : ℝ) * (sin θ) ^ (k + 1) * cos θ) θ := by
        simpa using (Real.hasDerivAt_sin θ).fun_pow (k + 2)
      have hH' : HasDerivAt (fun t ↦ (derivative H).eval (cos t))
          ((derivative (derivative H)).eval (cos θ) * (-sin θ)) θ :=
        ((derivative H).hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)
      exact hs2.mul hH'
    have hsub := ha.sub hb
    convert hsub using 1
    have hode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) d (k + 1) (cos θ)
    have hH'' : (derivative (derivative H)).eval (cos θ) =
        (derivative^[k + 3] (Chebyshev.T ℝ d)).eval (cos θ) := by
      simp [H, Function.iterate_succ_apply']
    have hH' : (derivative H).eval (cos θ) =
        (derivative^[k + 2] (Chebyshev.T ℝ d)).eval (cos θ) := by
      simp [H, Function.iterate_succ_apply']
    have hsin2 : 1 - (cos θ) ^ 2 = (sin θ) ^ 2 := by
      linarith [sin_sq_add_cos_sq θ]
    rw [hH'']
    rw [hsin2] at hode
    have hode' : (sin θ) ^ 2 * (derivative^[k + 3] (Chebyshev.T ℝ d)).eval (cos θ) =
        (2 * (k : ℝ) + 3) * cos θ * (derivative H).eval (cos θ) -
          ((d : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2) * H.eval (cos θ) := by
      have h1 : 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 := by ring
      rw [hH', ← h1]
      simpa [H, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hode
    have hk_pow : (sin θ) ^ k = (sin θ) ^ (k - 1) * sin θ := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hk1_pow : (sin θ) ^ (k + 1) = (sin θ) ^ (k - 1) * (sin θ) ^ 2 := by
      rw [pow_succ, hk_pow]; ring
    have hk2_pow : (sin θ) ^ (k + 2) = (sin θ) ^ (k - 1) * (sin θ) ^ 3 := by
      rw [pow_succ, hk1_pow]; ring
    have hcos2 : (cos θ) ^ 2 = 1 - (sin θ) ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    simp only [w'', Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hk_pow, hk1_pow, hk2_pow]
    linear_combination -(sin θ) ^ (k - 1) * (sin θ) ^ 2 * hode' -
      ((k : ℝ) + 1) * (k : ℝ) * (sin θ) ^ (k - 1) * H.eval (cos θ) * hcos2
  -- `w > 0` on `(0, θ₁)` and `w(0) = w(θ₁) = 0`
  have hw_pos : ∀ θ ∈ Set.Ioo 0 θ₁, 0 < w θ := by
    intro θ hθ
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [pi_pos]))
    have hcos_gt : γmax < cos θ := by
      rw [← hcos_θ₁]
      exact cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (by linarith [pi_pos]) hθ.2
    have hHpos : 0 < H.eval (cos θ) := by
      rw [hH_fac, eval_mul, eval_C, eval_prod]
      exact mul_pos hH_lc (Finset.prod_pos fun j _ ↦ by
        simp only [eval_sub, eval_X, eval_C]
        exact sub_pos.mpr
          ((hγ_mono.monotone (Fin.le_def.mpr (by omega : j.1 ≤ d - 2 - k))).trans_lt hcos_gt))
    exact mul_pos (pow_pos hsin _) hHpos
  have hw0 : w 0 = 0 := by simp [w]
  have hwθ₁ : w θ₁ = 0 := by simp [w, hcos_θ₁, γmax, hγ_root]
  -- Maximum of `w` on `[0, θ₁]` is attained at an interior point `θs ∈ (0, θ₁)`
  have hw_cont : Continuous w := (continuous_sin.pow _).mul (H.continuous.comp continuous_cos)
  obtain ⟨θs, hθs_mem, hθs_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hθ₁_pos.le)
    hw_cont.continuousOn
  have hθs_pos_val : 0 < w θs :=
    (hw_pos (θ₁ / 2) ⟨half_pos hθ₁_pos, half_lt_self hθ₁_pos⟩).trans_le
      (hθs_max ⟨(half_pos hθ₁_pos).le, (half_lt_self hθ₁_pos).le⟩)
  have hθs_ioo : θs ∈ Set.Ioo 0 θ₁ := by
    refine ⟨lt_of_le_of_ne hθs_mem.1 fun h ↦ by rw [← h, hw0] at hθs_pos_val; linarith,
      lt_of_le_of_ne hθs_mem.2 fun h ↦ by rw [h, hwθ₁] at hθs_pos_val; linarith⟩
  have hθs_lmax : IsLocalMax w θs := hθs_max.isLocalMax (Icc_mem_nhds hθs_ioo.1 hθs_ioo.2)
  have hw's : w' θs = 0 := (hw_deriv θs).deriv ▸ hθs_lmax.deriv_eq_zero
  have hw''s : w'' θs ≤ 0 := deriv2_nonpos_of_isLocalMax hθs_lmax hw_deriv (hw'_deriv θs)
  -- From `w'' θs ≤ 0` and `w θs > 0`, deduce `s ≤ sin θs`, hence `arcsin s ≤ θs`
  have hsin_θs_pos : 0 < sin θs :=
    sin_pos_of_pos_of_lt_pi hθs_ioo.1 (hθs_ioo.2.trans (by linarith [pi_pos]))
  have hH_θs_pos : 0 < H.eval (cos θs) := by
    have := hθs_pos_val
    simp only [w] at this
    exact pos_of_mul_pos_right this (pow_nonneg hsin_θs_pos.le _)
  have hs_le_sin : s ≤ sin θs := by
    have hfac_pos : 0 < (sin θs) ^ (k - 1) * H.eval (cos θs) :=
      mul_pos (pow_pos hsin_θs_pos _) hH_θs_pos
    have hle0 : (k : ℝ) * ((k : ℝ) + 1) - (d : ℝ) ^ 2 * (sin θs) ^ 2 ≤ 0 := by
      have : ((k : ℝ) * ((k : ℝ) + 1) - (d : ℝ) ^ 2 * (sin θs) ^ 2) *
          ((sin θs) ^ (k - 1) * H.eval (cos θs)) ≤ 0 := by
        simpa [w'', mul_assoc] using hw''s
      exact nonpos_of_mul_nonpos_left this hfac_pos
    have hsq : s ^ 2 ≤ (sin θs) ^ 2 := by
      simp only [s, div_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))]
      rw [div_le_iff₀ (sq_pos_of_pos hdR)]
      linarith
    have hs_nn : 0 ≤ s := by positivity
    calc s = √(s ^ 2) := (sqrt_sq hs_nn).symm
      _ ≤ √((sin θs) ^ 2) := sqrt_le_sqrt hsq
      _ = sin θs := sqrt_sq hsin_θs_pos.le
  have harcsin_le : arcsin s ≤ θs := by
    rw [← arcsin_sin (by linarith [hθs_ioo.1, pi_pos]) (hθs_ioo.2.le.trans hθ₁_lt_pi2.le)]
    exact arcsin_le_arcsin hs_le_sin
  -- Sturm comparison on `[θs, θ₁]` with `u(θ) = cos (d * (θ - θs))`: proves `θs + π / (2 * d) < θ₁`
  have hsturm : θs + π / (2 * (d : ℝ)) < θ₁ := by
    by_contra hle
    push Not at hle
    let u : ℝ → ℝ := fun θ ↦ cos ((d : ℝ) * (θ - θs))
    let u' : ℝ → ℝ := fun θ ↦ -(d : ℝ) * sin ((d : ℝ) * (θ - θs))
    let W : ℝ → ℝ := fun θ ↦ w' θ * u θ - w θ * u' θ
    have hW_deriv : ∀ θ : ℝ, HasDerivAt W
        (((k : ℝ) * ((k : ℝ) + 1)) * (sin θ) ^ (k - 1) * H.eval (cos θ) * u θ) θ := by
      intro θ
      have hu : HasDerivAt u (u' θ) θ := by
        have hlin : HasDerivAt (fun t ↦ (d : ℝ) * (t - θs)) (d : ℝ) θ := by
          simpa using ((hasDerivAt_id θ).sub_const θs).const_mul (d : ℝ)
        refine ((Real.hasDerivAt_cos ((d : ℝ) * (θ - θs))).comp θ hlin).congr_deriv ?_
        dsimp only [u']; ring
      have hu' : HasDerivAt u' (-((d : ℝ) ^ 2) * u θ) θ := by
        have hlin : HasDerivAt (fun t ↦ (d : ℝ) * (t - θs)) (d : ℝ) θ := by
          simpa using ((hasDerivAt_id θ).sub_const θs).const_mul (d : ℝ)
        refine (((Real.hasDerivAt_sin ((d : ℝ) * (θ - θs))).comp θ hlin).const_mul
          (-(d : ℝ))).congr_deriv ?_
        dsimp only [u]; ring
      refine (((hw'_deriv θ).fun_mul hu).fun_sub ((hw_deriv θ).fun_mul hu')).congr_deriv ?_
      have hk1_pow : (sin θ) ^ (k + 1) = (sin θ) ^ (k - 1) * (sin θ) ^ 2 := by
        have : k + 1 = (k - 1) + 2 := by omega
        rw [this, pow_add]
      simp only [w, w'', hk1_pow]
      ring
    have hW_strict : W θs < W θ₁ := by
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W
        (fun θ ↦ ((k : ℝ) * ((k : ℝ) + 1)) * (sin θ) ^ (k - 1) * H.eval (cos θ) * u θ)
        hθs_ioo.2 (fun t _ ↦ (hW_deriv t).continuousAt.continuousWithinAt)
        fun t _ ↦ hW_deriv t
      have hξ_ioo : ξ ∈ Set.Ioo 0 θ₁ := ⟨hθs_ioo.1.trans hξ.1, hξ.2⟩
      have hsin_ξ : 0 < sin ξ :=
        sin_pos_of_pos_of_lt_pi hξ_ioo.1 (hξ_ioo.2.trans (by linarith [pi_pos]))
      have hH_ξ : 0 < H.eval (cos ξ) :=
        pos_of_mul_pos_right (hw_pos ξ hξ_ioo) (pow_nonneg hsin_ξ.le _)
      have hu_ξ : 0 < u ξ := by
        refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have : 0 < (d : ℝ) * (ξ - θs) := mul_pos hdR (sub_pos.mpr hξ.1)
          linarith [pi_pos]
        · have h1 : ξ - θs < π / (2 * (d : ℝ)) :=
            lt_of_lt_of_le (sub_lt_sub_right hξ.2 θs) (by linarith)
          calc (d : ℝ) * (ξ - θs) < (d : ℝ) * (π / (2 * (d : ℝ))) := mul_lt_mul_of_pos_left h1 hdR
            _ = π / 2 := by field_simp [hdR.ne']
      have hpos_ξ : 0 < ((k : ℝ) * ((k : ℝ) + 1)) * (sin ξ) ^ (k - 1) * H.eval (cos ξ) * u ξ :=
        mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hsin_ξ _)) hH_ξ) hu_ξ
      rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hθs_ioo.2)] at hpos_ξ
      linarith
    have hWs : W θs = 0 := by simp [W, hw's, u', sub_self, mul_zero, sin_zero]
    have hw'θ₁ : w' θ₁ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have htend : Filter.Tendsto (fun t ↦ (w t - w θ₁) / (t - θ₁)) (nhdsWithin θ₁ (Set.Iio θ₁))
          (nhds (w' θ₁)) := by
        have hslope : slope w θ₁ = fun t ↦ (w t - w θ₁) / (t - θ₁) :=
          funext fun t ↦ slope_def_field w θ₁ t
        have h1 := (hasDerivAt_iff_tendsto_slope.mp (hw_deriv θ₁)).mono_left
          (nhdsWithin_mono θ₁ fun t ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
        simpa only [hslope] using h1
      obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp
        (htend.eventually (Ioi_mem_nhds hpos))
      set t := max (θ₁ / 2) (θ₁ - ε / 2)
      have ht_lt : t < θ₁ := max_lt (half_lt_self hθ₁_pos) (by linarith)
      have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hθ₁_pos) (le_max_left _ _)
      have hdist : dist t θ₁ < ε := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        linarith [le_max_right (θ₁ / 2) (θ₁ - ε / 2)]
      have hq : 0 < (w t - w θ₁) / (t - θ₁) := hε ⟨Metric.mem_ball.mpr hdist, ht_lt⟩
      rw [hwθ₁, sub_zero] at hq
      have hneg : w t / (t - θ₁) < 0 :=
        div_neg_of_pos_of_neg (hw_pos t ⟨ht_pos, ht_lt⟩) (sub_neg.mpr ht_lt)
      linarith
    have huθ₁ : 0 ≤ u θ₁ := by
      refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ (d : ℝ) * (θ₁ - θs) := mul_nonneg hdR.le (sub_nonneg.mpr hθs_ioo.2.le)
        linarith [pi_pos]
      · have h1 : θ₁ - θs ≤ π / (2 * (d : ℝ)) := by linarith
        calc (d : ℝ) * (θ₁ - θs) ≤ (d : ℝ) * (π / (2 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hdR.le
          _ = π / 2 := by field_simp [hdR.ne']
    have hWθ₁ : W θ₁ ≤ 0 := by
      simp only [W, hwθ₁, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hw'θ₁ huθ₁
    linarith
  -- Deduce `sin θ₁ ≥ sin (arcsin s + π / (2d))` and plug in elementary trig bounds
  have hα_le : arcsin s + π / (2 * (d : ℝ)) ≤ θ₁ := by linarith [harcsin_le, hsturm]
  have hα_nn : 0 ≤ arcsin s + π / (2 * (d : ℝ)) := by
    have : 0 ≤ arcsin s := arcsin_nonneg.mpr (by positivity)
    positivity
  have hsin_ge : sin (arcsin s + π / (2 * (d : ℝ))) ≤ sin θ₁ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ₁_lt_pi2.le hα_le
  rw [sin_add, sin_arcsin (by linarith [show 0 ≤ s by positivity]) hs_lt.le, cos_arcsin,
    hsin_θ₁] at hsin_ge
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast (by omega : 5 ≤ d)
  have hpi_hi : π < 3.15 := by linarith only [Real.pi_lt_d2]
  have hpi_lo : 3.14 < π := Real.pi_gt_d2
  set β : ℝ := π / (2 * (d : ℝ))
  have hβ_pos : 0 < β := by positivity
  have hcos_lb : 1 - 5 / (4 * (d : ℝ) ^ 2) ≤ cos β := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := β)
    have hpi2 : π ^ 2 < 10 := by nlinarith only [hpi_hi, pi_pos]
    have hβ_sq : β ^ 2 / 2 ≤ 5 / (4 * (d : ℝ) ^ 2) := by
      simp only [β, div_pow]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hpi2, sq_pos_of_pos hdR]
    linarith only [h1, hβ_sq]
  have hsin_lb : 3 / (2 * (d : ℝ)) ≤ sin β := by
    have h1 := Real.sin_gt_sub_cube hβ_pos
    have hβ_le : β ≤ 3.15 / 10 := by
      simp only [β]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hpi_hi, hd5]
    have hβ_ge : 3.14 / (2 * (d : ℝ)) ≤ β := by
      simp only [β]
      exact div_le_div_of_nonneg_right hpi_lo.le (by positivity)
    have hβ3 : β ^ 3 / 6 ≤ (3.15 / 10) ^ 2 / 6 * β := by
      have hsq : β ^ 2 ≤ (3.15 / 10) ^ 2 := sq_le_sq' (by linarith only [hβ_pos]) hβ_le
      nlinarith only [hsq, hβ_pos]
    have hlin : 3 / (2 * (d : ℝ)) ≤ (1 - (3.15 / 10) ^ 2 / 6) * β := by
      have hcoef : (3 : ℝ) / 3.14 ≤ 1 - (3.15 / 10) ^ 2 / 6 := by norm_num
      calc 3 / (2 * (d : ℝ)) = (3 / 3.14) * (3.14 / (2 * (d : ℝ))) := by ring
        _ ≤ (1 - (3.15 / 10) ^ 2 / 6) * β :=
          mul_le_mul hcoef hβ_ge (by positivity) (by norm_num)
    linarith only [h1, hβ3, hlin]
  have hcomb : s * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (d : ℝ))) ≤
      s * cos β + √(1 - s ^ 2) * sin β :=
    add_le_add (mul_le_mul_of_nonneg_left hcos_lb (by positivity))
      (mul_le_mul_of_nonneg_left hsin_lb (sqrt_nonneg _))
  exact hcomb.trans hsin_ge

/-! ### Step 4a: Bernstein ellipse lemma and discrete Cauchy bound -/

/-- **Bernstein's ellipse lemma**: if a real polynomial `p` of degree `≤ d` satisfies `|p| ≤ 1` on
`[-1, 1]`, then for every `R > 1` and every `z : ℂ` inside the closed Bernstein ellipse
`(Re z / a)² + (Im z / b)² ≤ 1` (`a = (R + R⁻¹)/2`, `b = (R - R⁻¹)/2`), `‖p(z)‖ ≤ R^d`. -/
private theorem complex_bernstein_ellipse_bound {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1) {R : ℝ} (hR : 1 < R) {z : ℂ}
    (hz : z.re ^ 2 / ((R + R⁻¹) / 2) ^ 2 + z.im ^ 2 / ((R - R⁻¹) / 2) ^ 2 ≤ 1) :
    ‖(p.map (algebraMap ℝ ℂ)).eval z‖ ≤ R ^ d := by
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  let Q : ℂ[X] := ∑ j ∈ range (d + 1),
    C ((p.coeff j : ℝ) : ℂ) * ((X ^ 2 + 1) * C ((2 : ℂ)⁻¹)) ^ j * X ^ (d - j)
  have hQ_eval : ∀ w : ℂ, w ≠ 0 → Q.eval w = w ^ d * P.eval ((w + w⁻¹) / 2) := by
    intro w hw
    have hP_deg : P.natDegree ≤ d := Polynomial.natDegree_map_le.trans hp
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcoeff : P.coeff j = ((p.coeff j : ℝ) : ℂ) := by
      simp [P, Polynomial.coeff_map]
    rw [hcoeff]
    have hpow : w ^ d = w ^ j * w ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hj_le]
    have hterm : ((w ^ 2 + 1) * (2 : ℂ)⁻¹) ^ j = w ^ j * ((w + w⁻¹) / 2) ^ j := by
      rw [← mul_pow]
      congr 1
      field_simp [hw]
    rw [hterm, hpow]
    ring
  have hQ_bdry : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖Q.eval w‖ ≤ 1 := by
    intro w hw
    have hw_norm : ‖w‖ = 1 := by
      have hmem := Metric.frontier_ball_subset_sphere hw
      simpa [Metric.mem_sphere] using hmem
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hw_inv : w⁻¹ = starRingEnd ℂ w := by
      have hmul : w * starRingEnd ℂ w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]; norm_num
      exact inv_eq_of_mul_eq_one_right hmul
    have hreal : (w + w⁻¹) / 2 = (w.re : ℂ) := by
      rw [hw_inv, Complex.add_conj]
      push_cast
      ring
    rw [hQ_eval w hw_ne, hreal, norm_mul, norm_pow, hw_norm, one_pow, one_mul]
    have hPeval : P.eval (w.re : ℂ) = ((p.eval w.re : ℝ) : ℂ) := by
      simpa [P] using (Polynomial.eval_map_apply (algebraMap ℝ ℂ) w.re (p := p))
    rw [hPeval, Complex.norm_real, Real.norm_eq_abs]
    have hw_re : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans_eq hw_norm
    exact hM w.re (abs_le.mp hw_re)
  have hQ_ball : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Q.eval w‖ ≤ 1 := by
    intro w hw
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      Q.differentiable.diffContOnCl hQ_bdry hw_cl
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) two_pos
  have hprod : (z + s) * (z - s) = 1 := by
    have : (z + s) * (z - s) = z ^ 2 - s ^ 2 := by ring
    rw [this, hs]; ring
  have hsum : (z + s) + (z - s) = 2 * z := by ring
  have hnorm_prod : ‖z + s‖ * ‖z - s‖ = 1 := by
    rw [← norm_mul, hprod, norm_one]
  have hex_w : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ (w + w⁻¹) / 2 = z := by
    rcases le_or_gt ‖z + s‖ 1 with hle | hgt
    · have hne : z + s ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_mul] at hnorm_prod; norm_num at hnorm_prod
      refine ⟨z + s, hne, hle, ?_⟩
      have hinv : (z + s)⁻¹ = z - s := inv_eq_of_mul_eq_one_right hprod
      rw [hinv, hsum]; ring
    · have hne : z - s ≠ 0 := by
        intro h0; rw [h0, norm_zero, mul_zero] at hnorm_prod; norm_num at hnorm_prod
      have hle : ‖z - s‖ ≤ 1 := by nlinarith [norm_nonneg (z - s)]
      refine ⟨z - s, hne, hle, ?_⟩
      have hinv : (z - s)⁻¹ = z + s := inv_eq_of_mul_eq_one_left hprod
      rw [hinv, add_comm, hsum]; ring
  obtain ⟨w, hw_ne, hw_le, hw_z⟩ := hex_w
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hinv_le : ‖w‖⁻¹ ≤ R := by
    by_contra hgt
    push Not at hgt
    set r : ℝ := ‖w‖⁻¹
    have hr1 : 1 < r := hR.trans hgt
    have ha_pos : 0 < (R + R⁻¹) / 2 := by positivity
    have hb_pos : 0 < (R - R⁻¹) / 2 := by
      have : R⁻¹ < R := by rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; nlinarith
      linarith
    have hra : (R + R⁻¹) / 2 < (r + r⁻¹) / 2 := by
      have h1 : (r - R) * (r * R - 1) > 0 := mul_pos (by linarith) (by nlinarith)
      have h2 : r + r⁻¹ - (R + R⁻¹) = (r - R) * (r * R - 1) / (r * R) := by
        field_simp [(by positivity : r ≠ 0), (by positivity : R ≠ 0)]
        ring
      have h3 : 0 < r + r⁻¹ - (R + R⁻¹) := by rw [h2]; exact div_pos h1 (by positivity)
      linarith
    have hrb : (R - R⁻¹) / 2 < (r - r⁻¹) / 2 := by
      have : r⁻¹ < R⁻¹ := inv_strictAnti₀ (by positivity) hgt
      linarith
    set c : ℝ := w.re / ‖w‖
    set u : ℝ := w.im / ‖w‖
    have hcu : c ^ 2 + u ^ 2 = 1 := by
      have hnsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        have := Complex.normSq_apply w
        rw [Complex.normSq_eq_norm_sq] at this
        linarith
      simp only [c, u, div_pow]
      rw [← add_div, hnsq, div_self (sq_pos_of_pos hw_pos).ne']
    have hwinv_re : (w⁻¹).re = w.re / ‖w‖ ^ 2 := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hwinv_im : (w⁻¹).im = -w.im / ‖w‖ ^ 2 := by
      rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
    have hz_re : z.re = (r + r⁻¹) / 2 * c := by
      rw [← hw_z, Complex.div_ofNat_re, Complex.add_re, hwinv_re]
      simp only [r, c, inv_inv]
      field_simp [hw_pos.ne']
      ring
    have hz_im : z.im = -(r - r⁻¹) / 2 * u := by
      rw [← hw_z, Complex.div_ofNat_im, Complex.add_im, hwinv_im]
      simp only [r, u, inv_inv]
      field_simp [hw_pos.ne']
      ring
    have hre_ge : c ^ 2 ≤ z.re ^ 2 / ((R + R⁻¹) / 2) ^ 2 := by
      rw [hz_re, mul_pow, mul_div_right_comm]
      have hge1 : 1 ≤ ((r + r⁻¹) / 2) ^ 2 / ((R + R⁻¹) / 2) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos ha_pos)]
        nlinarith
      nlinarith [sq_nonneg c]
    have him_ge : u ^ 2 ≤ z.im ^ 2 / ((R - R⁻¹) / 2) ^ 2 := by
      rw [hz_im]
      have hsq_eq : (-(r - r⁻¹) / 2 * u) ^ 2 = ((r - r⁻¹) / 2) ^ 2 * u ^ 2 := by ring
      rw [hsq_eq, mul_div_right_comm]
      have hge1 : 1 ≤ ((r - r⁻¹) / 2) ^ 2 / ((R - R⁻¹) / 2) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hb_pos)]
        nlinarith
      nlinarith [sq_nonneg u]
    have hstrict : 1 < z.re ^ 2 / ((R + R⁻¹) / 2) ^ 2 + z.im ^ 2 / ((R - R⁻¹) / 2) ^ 2 := by
      rcases eq_or_ne c 0 with hc0 | hcne
      · have hu2 : u ^ 2 = 1 := by rw [hc0] at hcu; linarith
        have hgt1 : 1 < ((r - r⁻¹) / 2) ^ 2 / ((R - R⁻¹) / 2) ^ 2 := by
          rw [one_lt_div (sq_pos_of_pos hb_pos)]; nlinarith
        have hsq_eq : (-(r - r⁻¹) / 2 * u) ^ 2 = ((r - r⁻¹) / 2) ^ 2 * u ^ 2 := by ring
        rw [hz_im, hsq_eq, hu2, mul_one]
        linarith [div_nonneg (sq_nonneg z.re) (sq_nonneg ((R + R⁻¹) / 2))]
      · have hgt1 : 1 < ((r + r⁻¹) / 2) ^ 2 / ((R + R⁻¹) / 2) ^ 2 := by
          rw [one_lt_div (sq_pos_of_pos ha_pos)]; nlinarith
        have hre_gt : c ^ 2 < z.re ^ 2 / ((R + R⁻¹) / 2) ^ 2 := by
          rw [hz_re, mul_pow, mul_div_right_comm]
          exact lt_mul_of_one_lt_left (sq_pos_of_ne_zero hcne) hgt1
        linarith
    linarith
  have hQle := hQ_ball w hw_le
  rw [hQ_eval w hw_ne, hw_z, norm_mul, norm_pow] at hQle
  have h1 : ‖P.eval z‖ ≤ (‖w‖⁻¹) ^ d := by
    rw [inv_pow, inv_eq_one_div, le_div_iff₀' (pow_pos hw_pos d)]
    exact hQle
  exact h1.trans (pow_le_pow_left₀ (by positivity) hinv_le d)

/-- **Discrete Cauchy bound via roots of unity**: for `q : ℂ[X]` of degree `≤ d`, `k ≤ d`,
`x : ℂ`, and `r > 0`, `‖q^{(k)}(x)‖ * r^k ≤ k! * B` whenever `‖q(x + r e^{2πij/(d+1)})‖ ≤ B` for
all `j < d + 1`. -/
private theorem discrete_cauchy_derivative_bound {d k : ℕ} (hk : k ≤ d) {q : ℂ[X]}
    (hq : q.natDegree ≤ d) (x : ℂ) {r B : ℝ} (hr : 0 < r)
    (hbound : ∀ j ∈ range (d + 1),
      ‖q.eval (x + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d + 1 : ℂ)))‖ ≤ B) :
    ‖(derivative^[k] q).eval x‖ * r ^ k ≤ (k.factorial : ℝ) * B := by
  set N : ℕ := d + 1
  have hN_pos : 0 < N := Nat.succ_pos d
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω_pow (m : ℕ) : ω ^ m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hω_norm : ‖ω‖ = 1 := by
    have : 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [ω]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have horth : ∀ m ∈ range N,
      ∑ j ∈ range N, (ω⁻¹) ^ (k * j) * (ω ^ j) ^ m = if m = k then (N : ℂ) else 0 := by
    intro m hm
    have hm_lt : m < N := mem_range.mp hm
    have hk_lt : k < N := Nat.lt_succ_of_le hk
    set ζ : ℂ := (ω⁻¹) ^ k * ω ^ m
    have hsum : ∑ j ∈ range N, (ω⁻¹) ^ (k * j) * (ω ^ j) ^ m = ∑ j ∈ range N, ζ ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ζ, mul_pow, ← pow_mul]
      ring_nf
    rw [hsum]
    by_cases hmk : m = k
    · subst hmk
      have hζ1 : ζ = 1 := by simp [ζ, ← mul_pow, inv_mul_cancel₀ hω_ne]
      simp [hζ1]
    · simp only [hmk, ↓reduceIte]
      have hζ_pow : ζ ^ N = 1 := by
        have hωN : ω ^ N = 1 := by
          rw [hω_pow, mul_div_cancel_right₀ _ hNC, Complex.exp_two_pi_mul_I]
        simp only [ζ, mul_pow, inv_pow]
        rw [← pow_mul, ← pow_mul, mul_comm k N, mul_comm m N, pow_mul, pow_mul, hωN]
        simp
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        have hζ_exp : ζ = Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi / N) : ℝ) *
            Complex.I) := by
          rw [show ζ = (ω ^ k)⁻¹ * ω ^ m by simp only [ζ, inv_pow],
            hω_pow k, hω_pow m, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hζ_exp, Complex.exp_eq_one_iff] at h1
        obtain ⟨t, ht⟩ := h1
        have hre : ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi / N)) = t * (2 * Real.pi) := by
          have hC : (((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi / N) : ℝ) : ℂ) =
              ((t * (2 * Real.pi) : ℝ) : ℂ) := by
            apply mul_right_cancel₀ Complex.I_ne_zero
            simpa [mul_assoc] using ht
          exact Complex.ofReal_injective hC
        have hdiv : (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) = (t : ℝ) * (N : ℝ) := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp [hNR.ne'] at hre
          nlinarith
        have hint : (m : ℤ) - (k : ℤ) = t * (N : ℤ) := by exact_mod_cast hdiv
        have habs : |(m : ℤ) - (k : ℤ)| < (N : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [hint, abs_mul, abs_of_pos (by exact_mod_cast hN_pos : (0 : ℤ) < N)] at habs
        have ht0 : t = 0 := by
          by_contra htne
          have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs htne
          nlinarith
        subst ht0
        simp at hint
        exact hmk (by omega)
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hcauchy : (N : ℂ) * ((hasseDeriv k q).eval x * (r : ℂ) ^ k) =
      ∑ j ∈ range N, (ω⁻¹) ^ (k * j) * q.eval (x + (r : ℂ) * ω ^ j) := by
    have htaylor : ∀ j : ℕ, q.eval (x + (r : ℂ) * ω ^ j) =
        ∑ m ∈ range N, (hasseDeriv m q).eval x * ((r : ℂ) * ω ^ j) ^ m := by
      intro j
      rw [add_comm, ← taylor_eval,
        eval_eq_sum_range' (n := N) (by rw [natDegree_taylor]; omega)]
      simp only [taylor_coeff]
    simp_rw [htaylor, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ range N,
        ∑ j ∈ range N, (ω⁻¹) ^ (k * j) * ((hasseDeriv m q).eval x * ((r : ℂ) * ω ^ j) ^ m) =
        (hasseDeriv m q).eval x * (r : ℂ) ^ m * (if m = k then (N : ℂ) else 0) := by
      intro m hm
      rw [← horth m hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le hk))
        (fun m _ hmk ↦ by simp [hmk])]
    simp [mul_comm]
  have hnorm_le : (N : ℝ) * (‖(hasseDeriv k q).eval x‖ * r ^ k) ≤ (N : ℝ) * B := by
    have hlhs : ‖(N : ℂ) * ((hasseDeriv k q).eval x * (r : ℂ) ^ k)‖ =
        (N : ℝ) * (‖(hasseDeriv k q).eval x‖ * r ^ k) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    rw [← hlhs, hcauchy]
    calc ‖∑ j ∈ range N, (ω⁻¹) ^ (k * j) * q.eval (x + (r : ℂ) * ω ^ j)‖
        ≤ ∑ j ∈ range N, ‖(ω⁻¹) ^ (k * j) * q.eval (x + (r : ℂ) * ω ^ j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ range N, B := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul, norm_pow, norm_inv, hω_norm, inv_one, one_pow, one_mul, hω_pow]
          simpa only [N, Nat.cast_add, Nat.cast_one] using hbound j hj
      _ = (N : ℝ) * B := by simp
  have hhasse : ‖(hasseDeriv k q).eval x‖ * r ^ k ≤ B :=
    le_of_mul_le_mul_left hnorm_le hNR
  have hderiv_eq : (derivative^[k] q).eval x = (k.factorial : ℂ) * (hasseDeriv k q).eval x := by
    have h : derivative^[k] q = k.factorial • hasseDeriv k q := by
      simpa using (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) k) q).symm
    rw [h, nsmul_eq_mul, eval_mul, eval_natCast]
  rw [hderiv_eq, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hhasse (Nat.cast_nonneg _)

/-! ### Main theorems -/

/-- **Higher-order Markov brothers' inequality (sharp Chebyshev form)**:
for every real polynomial `p` of degree at most `d` satisfying `|p(y)| ≤ M` on `[-1, 1]`,
and every `k : ℕ` and `x ∈ [-1, 1]`,
`|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M`. -/
theorem abs_eval_iterate_derivative_le_chebyshev {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {M : ℝ} (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · have hp0 : p = 0 := by
      by_contra hne
      have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := fun y hy ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
        exact abs_nonpos_iff.mp (hM y hy)
      exact hinf (p.roots.toFinset.finite_toSet.subset hsub)
    have hdk0 : derivative^[k] (0 : ℝ[X]) = 0 := by
      induction k with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
    rw [hp0, hdk0, eval_zero, abs_zero, mul_zero]
  suffices h1 : ∀ {q : ℝ[X]}, q.natDegree ≤ d → (∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) →
      ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
      |(derivative^[k] q).eval t| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 by
    let q : ℝ[X] := C M⁻¹ * p
    have hq_deg : q.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hp
    have hq_M : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1 := fun y hy ↦ by
      simp only [q, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hM_pos]
      rw [inv_mul_le_iff₀ hM_pos, mul_one]
      exact hM y hy
    have hq_der : ∀ n : ℕ, derivative^[n] q = C M⁻¹ * derivative^[n] p := by
      intro n
      induction n with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih, derivative_C_mul, Function.iterate_succ_apply']
    have hres := h1 hq_deg hq_M hx
    rw [hq_der k, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hM_pos, inv_mul_le_iff₀ hM_pos,
      mul_comm] at hres
    exact hres
  intro q hq hq1 t ht
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hq1 t ht
  rcases eq_or_ne k 1 with rfl | hk1
  · simpa [Chebyshev.derivative_T_eval_one] using Polynomial.abs_eval_derivative_le_sq_mul hq hq1 ht
  by_cases hgt : d < k
  · have h0 : derivative^[k] q = 0 := Polynomial.iterate_derivative_eq_zero (hq.trans_lt hgt)
    have hT0 : derivative^[k] (Chebyshev.T ℝ d) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hgt
    simp [h0, hT0]
  by_cases heq : k = d
  · subst heq
    exact abs_eval_iterate_derivative_self_le hq hq1 t
  by_cases hdm1 : k + 1 = d
  · obtain ⟨hAt1, hAtm1, -⟩ := abs_eval_iterate_derivative_le_at_extrema (by omega : k < d) hq hq1
    have hlin_deg : (derivative^[k] q).natDegree ≤ 1 := by
      have hiter : ∀ r : ℕ, (derivative^[r] q).natDegree ≤ q.natDegree - r := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Function.iterate_succ_apply']
          exact (natDegree_derivative_le _).trans (by omega)
      exact (hiter k).trans (by omega)
    set L : ℝ[X] := derivative^[k] q
    have hL_eval : ∀ z : ℝ, L.eval z = L.coeff 0 + L.coeff 1 * z := by
      intro z
      rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp [mul_comm]
    have hL_conv : L.eval t = ((1 + t) / 2) * L.eval 1 + ((1 - t) / 2) * L.eval (-1) := by
      rw [hL_eval t, hL_eval 1, hL_eval (-1)]; ring
    rw [hL_conv]
    have h1pt : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    have h1mt : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
    calc |((1 + t) / 2) * L.eval 1 + ((1 - t) / 2) * L.eval (-1)|
        ≤ |((1 + t) / 2) * L.eval 1| + |((1 - t) / 2) * L.eval (-1)| := abs_add_le _ _
      _ = ((1 + t) / 2) * |L.eval 1| + ((1 - t) / 2) * |L.eval (-1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1pt, abs_of_nonneg h1mt]
      _ ≤ ((1 + t) / 2) * (derivative^[k] (Chebyshev.T ℝ d)).eval 1 +
          ((1 - t) / 2) * (derivative^[k] (Chebyshev.T ℝ d)).eval 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hAt1 h1pt) (mul_le_mul_of_nonneg_left hAtm1 h1mt)
      _ = (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by ring
  -- Remaining case: `2 ≤ k` and `k + 2 ≤ d`
  have hk2 : 2 ≤ k := by omega
  have hkd2 : k + 2 ≤ d := by omega
  obtain ⟨hH_deg, hH_lc, γ, hγ_mono, hγ_mem, hγ_root⟩ :=
    chebyshev_iterate_derivative_roots (d := d) (k := k) (by omega)
  set γmax : ℝ := γ ⟨d - 2 - k, by omega⟩
  by_cases ht_hi : γmax ≤ t
  · exact abs_eval_iterate_derivative_le_outer (by omega) hkd2 hq hq1 hγ_mono hγ_mem hγ_root
      ht_hi ht.2
  by_cases ht_lo : t ≤ -γmax
  · let q' : ℝ[X] := q.comp (-X)
    have hq'_deg : q'.natDegree ≤ d := by
      simpa [q', natDegree_comp, natDegree_neg, natDegree_X] using hq
    have hq'_1 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q'.eval y| ≤ 1 := fun y hy ↦ by
      simpa [q', eval_comp] using hq1 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hq'_der : ∀ r : ℕ,
        derivative^[r] q' = C ((-1 : ℝ) ^ r) * (derivative^[r] q).comp (-X) := by
      intro r
      induction r with
      | zero => simp [q']
      | succ r ihr =>
        simp only [Function.iterate_succ_apply', ihr, derivative_C_mul, derivative_comp,
          derivative_X, pow_succ, map_mul, map_neg, map_one]
        ring
    have hout := abs_eval_iterate_derivative_le_outer (by omega) hkd2 hq'_deg hq'_1 hγ_mono hγ_mem
      hγ_root (x := -t) (by linarith) (by linarith [ht.1])
    rw [hq'_der k, eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_neg, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul] at hout
    exact hout
  push Not at ht_hi ht_lo
  -- If `k + 2 = d`, then `T_d^{(d-1)}` is odd of degree `1`, so `γmax = 0`
  by_cases hdm2 : k + 2 = d
  · have hγ0 : γmax = 0 := by
      have hpar : (derivative^[k + 1] (Chebyshev.T ℝ d)).eval 0 = 0 := by
        have hev := congrArg (eval 0) (chebyshev_iterate_derivative_comp_neg_X d (k + 1))
        have hsub : d - (k + 1) = 1 := by omega
        simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C, hsub, pow_one,
          neg_one_mul] at hev
        linarith
      have hfac := eq_C_leadingCoeff_mul_prod_of_roots hH_deg (leadingCoeff_ne_zero.mp hH_lc.ne')
        hγ_mono hγ_root
      rw [hfac, eval_mul, eval_C, eval_prod] at hpar
      rcases mul_eq_zero.mp hpar with h0 | hprod
      · exact absurd h0 hH_lc.ne'
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
        simp only [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hj
        have hj_eq : j = ⟨d - 2 - k, by omega⟩ := Fin.ext (by omega)
        change γ ⟨d - 2 - k, by omega⟩ = 0
        rw [← hj_eq]
        exact hj
    linarith
  -- Now `2 ≤ k`, `k + 3 ≤ d`, and `|t| < γmax`: apply Steps 3 & 4
  have hk3 : k + 3 ≤ d := by omega
  obtain ⟨hγmax_pos, hs_lt1, hsturm⟩ := sin_arccos_largest_root_ge hk2 hk3 hγ_mono hγ_mem hγ_root
  set R : ℝ := √(((d : ℝ) + k) / ((d : ℝ) - k))
  set a : ℝ := (R + R⁻¹) / 2
  set b : ℝ := (R - R⁻¹) / 2
  set s : ℝ := √((k : ℝ) * ((k : ℝ) + 1)) / (d : ℝ)
  set sin_lb : ℝ := s * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (d : ℝ)))
  have hdk_pos : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast (by omega : k < d)
    linarith
  have hdpk_pos : (0 : ℝ) < (d : ℝ) + k := by positivity
  have hR_gt1 : 1 < R := by
    rw [← sqrt_one]
    exact sqrt_lt_sqrt zero_le_one ((one_lt_div hdk_pos).mpr (by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      linarith))
  have hb_eq : b = (k : ℝ) / √((d : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
    have hR2 : R ^ 2 = ((d : ℝ) + k) / ((d : ℝ) - k) := sq_sqrt (div_pos hdpk_pos hdk_pos).le
    have hRpos : 0 < R := zero_lt_one.trans hR_gt1
    have hprod : R * ((d : ℝ) - k) = √((d : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
      have h1 : (R * ((d : ℝ) - k)) ^ 2 = (d : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
        rw [mul_pow, hR2]; field_simp [hdk_pos.ne']; ring
      rw [← h1, sqrt_sq (mul_pos hRpos hdk_pos).le]
    simp only [b]
    have h1 : R - R⁻¹ = (R ^ 2 - 1) / R := by field_simp [hRpos.ne']
    rw [h1, hR2]
    have h2 : (((d : ℝ) + k) / ((d : ℝ) - k) - 1) / R / 2 = (k : ℝ) / (R * ((d : ℝ) - k)) := by
      field_simp [hdk_pos.ne', hRpos.ne']; ring
    rw [h2, hprod]
  have ha2_sub_b2 : a ^ 2 - b ^ 2 = 1 := by
    have hRne : R ≠ 0 := (zero_lt_one.trans hR_gt1).ne'
    simp only [a, b]; field_simp [hRne]; ring
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact div_pos (by exact_mod_cast (by omega : 0 < k)) (sqrt_pos.mpr (by nlinarith))
  have ha_pos : 0 < a := by
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
    simp only [a]
    positivity
  set r : ℝ := b * √(1 - t ^ 2)
  have h1mt2_pos : 0 < 1 - t ^ 2 := by
    have hlt1 : |t| < 1 := (abs_lt.mpr ⟨ht_lo, ht_hi⟩).trans (hγ_mem _).2
    nlinarith [(abs_lt.mp hlt1).1, (abs_lt.mp hlt1).2]
  have hr_pos : 0 < r := mul_pos hb_pos (sqrt_pos.mpr h1mt2_pos)
  have hdisk_in_ellipse : ∀ j ∈ range (d + 1),
      ‖(q.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d + 1 : ℂ)))‖ ≤ R ^ d := by
    intro j _
    apply complex_bernstein_ellipse_bound hq hq1 hR_gt1
    set φ : ℝ := 2 * Real.pi * (j : ℝ) / ((d : ℝ) + 1)
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d + 1 : ℂ)) =
        Complex.exp ((φ : ℂ) * Complex.I) := by
      congr 1; simp only [φ]; push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    have hre : ((t : ℂ) + (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).re =
        t + r * cos φ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.cos_ofReal_im]
    have him : ((t : ℂ) + (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).im =
        r * sin φ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.cos_ofReal_im]
    rw [hre, him, div_add_div _ _ (sq_pos_of_pos ha_pos).ne' (sq_pos_of_pos hb_pos).ne',
      div_le_one (mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos))]
    have hsq_1t : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := sq_sqrt h1mt2_pos.le
    have htrig : (sin φ) ^ 2 = 1 - (cos φ) ^ 2 := by linarith [sin_sq_add_cos_sq φ]
    have hid : (t + r * cos φ) ^ 2 * b ^ 2 + a ^ 2 * (r * sin φ) ^ 2 - a ^ 2 * b ^ 2 =
        -(b ^ 2 * (√(1 - t ^ 2) * cos φ - b * t) ^ 2) := by
      have ha2 : a ^ 2 = 1 + b ^ 2 := by linarith
      simp only [r]
      rw [ha2, mul_pow, htrig]
      linear_combination b ^ 2 * (1 + b ^ 2) * hsq_1t
    nlinarith [sq_nonneg (b * (√(1 - t ^ 2) * cos φ - b * t))]
  have hP_deg : (q.map (algebraMap ℝ ℂ)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hq
  have hcauchy := discrete_cauchy_derivative_bound (by omega : k ≤ d) hP_deg (t : ℂ) hr_pos
    hdisk_in_ellipse
  have hmap_der : ∀ n : ℕ, derivative^[n] (q.map (algebraMap ℝ ℂ)) =
      (derivative^[n] q).map (algebraMap ℝ ℂ) := by
    intro n
    induction n with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_map, Function.iterate_succ_apply']
  rw [hmap_der k, show (t : ℂ) = algebraMap ℝ ℂ t from rfl, Polynomial.eval_map_apply,
    Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at hcauchy
  have h1d2_pos : 0 < 1 - 5 / (4 * (d : ℝ) ^ 2) := by
    have : (5 : ℝ) ≤ d := by exact_mod_cast (by omega : 5 ≤ d)
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hs_pos : 0 < s := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    simp only [s]
    positivity
  have hsin_lb_pos : 0 < sin_lb :=
    add_pos_of_pos_of_nonneg (mul_pos hs_pos h1d2_pos) (by positivity)
  have hsqrt_ge : sin_lb ≤ √(1 - t ^ 2) :=
    hsturm.trans (sqrt_le_sqrt (by nlinarith [ht_hi, ht_lo]))
  have hr_ge : b * sin_lb ≤ r := mul_le_mul_of_nonneg_left hsqrt_ge hb_pos.le
  have hbound_r : |(derivative^[k] q).eval t| ≤ (k.factorial : ℝ) * R ^ d / (b * sin_lb) ^ k := by
    rw [le_div_iff₀ (pow_pos (mul_pos hb_pos hsin_lb_pos) k)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hb_pos hsin_lb_pos).le hr_ge k)
      (abs_nonneg _)).trans hcauchy
  have halg := interior_markov_algebra_bound hk2 hk3
  rw [← hb_eq] at halg
  exact hbound_r.trans halg

/-- **Higher-order Markov brothers' inequality (sharp sup-norm form)**:
for every real polynomial `p` of degree at most `d` and every `k : ℕ`,
`‖p^{(k)}‖ ≤ T_d^{(k)}(1) * ‖p‖`. -/
theorem markov_brothers_inequality_sharp {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (k : ℕ) :
    polySupNorm (derivative^[k] p) ≤
      (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * polySupNorm p :=
  polySupNorm_le _ fun _ hx ↦
    abs_eval_iterate_derivative_le_chebyshev hp (fun _ hy ↦ abs_eval_le_polySupNorm p hy) k hx

end CslibFrontier.Foundations.Analysis.MarkovBrothersHigher
