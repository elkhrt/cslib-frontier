module

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure
import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bonet–Buss Formula and Protocol Size–Depth Balancing

Establishes the Bonet–Buss size–depth balancing tradeoff for deterministic communication
protocols and De Morgan Boolean formulas.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.bonetBussGamma`: the size-blowup exponent
  `γ(k) = 1 + 1 / (1 + log₂ (k - 1))` for parameter `k ≥ 2`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.protocol_balancing`: every deterministic
  communication protocol `p` admits an equivalent protocol `p'` of depth at most
  `3 ln 2 · k · log₂ p.leafCount` and leaf count at most `p.leafCount ^ γ(k)`.
* `CslibFrontier.Computability.Circuit.Boolean.formula_balancing`: every De Morgan Boolean
  formula `F` admits an equivalent formula `F'` of binary depth at most
  `3 ln 2 · k · log₂ F.leafSize` and leaf size at most `F.leafSize ^ γ(k)`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Real-analytic inequalities for the Bonet–Buss exponent -/

/-- The Bonet–Buss size exponent `γ(k) = 1 + 1 / (1 + log₂ (k - 1))` for `k ≥ 2`. -/
noncomputable def bonetBussGamma (k : ℝ) : ℝ :=
  1 + 1 / (1 + Real.logb 2 (k - 1))

theorem bonetBussGamma_sub_one (k : ℝ) :
    bonetBussGamma k - 1 = 1 / (1 + Real.logb 2 (k - 1)) := by
  simp only [bonetBussGamma, add_sub_cancel_left]

theorem bonetBussDelta_pos {k : ℝ} (hk : 2 ≤ k) :
    0 < 1 / (1 + Real.logb 2 (k - 1)) := by
  have hlog : 0 ≤ Real.logb 2 (k - 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  positivity

theorem bonetBussDelta_le_one {k : ℝ} (hk : 2 ≤ k) :
    1 / (1 + Real.logb 2 (k - 1)) ≤ 1 := by
  have hlog : 0 ≤ Real.logb 2 (k - 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact (div_le_one (by linarith)).2 (by linarith)

theorem one_lt_bonetBussGamma {k : ℝ} (hk : 2 ≤ k) : 1 < bonetBussGamma k := by
  rw [bonetBussGamma]
  linarith [bonetBussDelta_pos hk]

theorem bonetBussGamma_le_two {k : ℝ} (hk : 2 ≤ k) : bonetBussGamma k ≤ 2 := by
  rw [bonetBussGamma]
  linarith [bonetBussDelta_le_one hk]

/-- For `δ ∈ [0, 1]`, `2 ^ δ ≤ 1 + δ` by convexity of `exp`. -/
private theorem two_rpow_le_one_add {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (2 : ℝ) ^ δ ≤ 1 + δ := by
  have hconv := convexOn_exp.2 (x := (0 : ℝ)) (y := Real.log 2) trivial trivial
    (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  linarith

/-- For `x ≤ 1` and `δ ∈ [0, 1]`, `(1 - x) ^ δ ≤ 1 - δ * x` by weighted AM–GM. -/
private theorem one_sub_rpow_le {x δ : ℝ} (hx1 : x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - x) ^ δ ≤ 1 - δ * x := by
  have ham := Real.geom_mean_le_arith_mean2_weighted hδ0 (sub_nonneg.2 hδ1)
    (sub_nonneg.2 hx1) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
  simp only [Real.one_rpow, mul_one] at ham
  linarith

/-- For `a, b ≥ 0` and `γ ≥ 1`, `a ^ γ + b ^ γ ≤ (a + b) ^ γ`. -/
theorem rpow_add_rpow_le_add_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 1 ≤ γ) :
    a ^ γ + b ^ γ ≤ (a + b) ^ γ := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hγ0 : γ ≠ 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hγ0]
  have hrpow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : u ^ γ ≤ u := by
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp [Real.zero_rpow (by linarith : γ ≠ 0)]
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hγ
  have hdiv : (a / (a + b)) ^ γ + (b / (a + b)) ^ γ ≤ 1 := by
    have ha1 : a / (a + b) ≤ 1 := (div_le_one hab_pos).2 (by linarith)
    have hb1 : b / (a + b) ≤ 1 := (div_le_one hab_pos).2 (by linarith)
    have h1 := hrpow_le (div_nonneg ha hab_pos.le) ha1
    have h2 := hrpow_le (div_nonneg hb hab_pos.le) hb1
    have hsum : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hab_pos.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hab_pos.le γ)
  rw [one_mul, add_mul, Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos γ).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos γ).ne'] at hmul
  exact hmul

/-- Key Bonet–Buss size inequality at the endpoint `x = 1 / k`. -/
private theorem bonetBuss_endpoint {k : ℝ} (hk : 2 ≤ k) :
    2 * (1 / k) ^ bonetBussGamma k + (1 - 1 / k) ^ bonetBussGamma k ≤ 1 := by
  set δ := 1 / (1 + Real.logb 2 (k - 1))
  have hδ0 : 0 < δ := bonetBussDelta_pos hk
  have hδ1 : δ ≤ 1 := bonetBussDelta_le_one hk
  have hk_pos : 0 < k := by linarith
  have hkm1_pos : 0 < k - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2km1_rpow : (2 * (k - 1)) ^ δ = 2 := by
    have h1 : 1 + Real.logb 2 (k - 1) = Real.log (2 * (k - 1)) / Real.log 2 := by
      rw [Real.logb, Real.log_mul (by norm_num) hkm1_pos.ne', add_div,
        div_self hlog2_pos.ne']
    have hδ_eq : δ = Real.log 2 / Real.log (2 * (k - 1)) := by
      simp only [δ, h1, one_div, inv_div]
    have hlog_pos : 0 < Real.log (2 * (k - 1)) :=
      Real.log_pos (by linarith)
    rw [Real.rpow_def_of_pos (by positivity), hδ_eq,
      mul_div_cancel₀ _ hlog_pos.ne', Real.exp_log (by norm_num)]
  have hstep1 : 2 * k ^ (-δ) ≤ 1 + δ - δ / k := by
    have heq : 2 * k ^ (-δ) = (2 : ℝ) ^ δ * (1 - 1 / k) ^ δ := by
      have h1mk : 1 - 1 / k = (k - 1) / k := by field_simp [hk_pos.ne']
      calc 2 * k ^ (-δ)
          = (2 * (k - 1)) ^ δ * k ^ (-δ) := by rw [h2km1_rpow]
        _ = (2 : ℝ) ^ δ * (k - 1) ^ δ * k ^ (-δ) := by
            rw [Real.mul_rpow (by norm_num) hkm1_pos.le]
        _ = (2 : ℝ) ^ δ * ((k - 1) ^ δ / k ^ δ) := by
            rw [Real.rpow_neg hk_pos.le, div_eq_mul_inv, mul_assoc]
        _ = (2 : ℝ) ^ δ * ((k - 1) / k) ^ δ := by rw [← Real.div_rpow hkm1_pos.le hk_pos.le]
        _ = (2 : ℝ) ^ δ * (1 - 1 / k) ^ δ := by rw [← h1mk]
    rw [heq]
    have hA := two_rpow_le_one_add hδ0.le hδ1
    have hB := one_sub_rpow_le (x := 1 / k) ((div_le_one hk_pos).2 (by linarith)) hδ0.le hδ1
    have hmul := mul_le_mul hA hB (Real.rpow_nonneg (by
      have : 1 / k ≤ 1 := (div_le_one hk_pos).2 (by linarith); linarith) δ) (by linarith)
    have hsq : 0 ≤ δ ^ 2 / k := by positivity
    have hexp : (1 + δ) * (1 - δ * (1 / k)) = 1 + δ - δ / k - δ ^ 2 / k := by ring
    linarith
  have hterm1 : 2 * (1 / k) ^ bonetBussGamma k ≤ (1 + δ) / k - δ / k ^ 2 := by
    have hpow : (1 / k) ^ bonetBussGamma k = (1 / k) * k ^ (-δ) := by
      rw [bonetBussGamma, Real.rpow_add (by positivity), Real.rpow_one, one_div,
        Real.inv_rpow hk_pos.le, Real.rpow_neg hk_pos.le]
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ 1 / k)
    have hL : 2 * (1 / k * k ^ (-δ)) = 1 / k * (2 * k ^ (-δ)) := by ring
    have hR : 1 / k * (1 + δ - δ / k) = (1 + δ) / k - δ / k ^ 2 := by ring
    linarith
  have hterm2 : (1 - 1 / k) ^ bonetBussGamma k ≤ 1 - (1 + δ) / k + δ / k ^ 2 := by
    have h1mk_pos : 0 < 1 - 1 / k := by
      have : 1 / k < 1 := (div_lt_one hk_pos).2 (by linarith)
      linarith
    rw [bonetBussGamma, Real.rpow_add h1mk_pos, Real.rpow_one]
    have hB := one_sub_rpow_le (x := 1 / k) ((div_le_one hk_pos).2 (by linarith)) hδ0.le hδ1
    have hmul := mul_le_mul_of_nonneg_left hB h1mk_pos.le
    have hexp : (1 - 1 / k) * (1 - δ * (1 / k)) = 1 - (1 + δ) / k + δ / k ^ 2 := by ring
    linarith
  linarith

/-- For `k ≥ 2` and `x ∈ [0, 1 / k]`, `2 * x ^ γ + (1 - x) ^ γ ≤ 1`. -/
theorem two_mul_rpow_add_one_sub_rpow_le_one {k x : ℝ} (hk : 2 ≤ k)
    (hx0 : 0 ≤ x) (hxk : x ≤ 1 / k) :
    2 * x ^ bonetBussGamma k + (1 - x) ^ bonetBussGamma k ≤ 1 := by
  set γ := bonetBussGamma k
  have hγ1 : 1 ≤ γ := (one_lt_bonetBussGamma hk).le
  have hk_pos : 0 < k := by linarith
  set t := k * x
  have ht0 : 0 ≤ t := mul_nonneg hk_pos.le hx0
  have ht1 : t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hxk hk_pos.le
    rwa [mul_one_div_cancel hk_pos.ne'] at this
  have hx_eq : x = (1 - t) * 0 + t * (1 / k) := by
    simp only [t, mul_zero, zero_add]
    field_simp [hk_pos.ne']
  have h1mx_eq : 1 - x = (1 - t) * 1 + t * (1 - 1 / k) := by
    have : t * (1 / k) = x := by simp only [t]; field_simp [hk_pos.ne']
    linarith
  have hconv := convexOn_rpow hγ1
  have h1 := hconv.2 (x := (0 : ℝ)) (y := 1 / k) (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 (by positivity)) (sub_nonneg.2 ht1) ht0 (by ring)
  have h2 := hconv.2 (x := (1 : ℝ)) (y := 1 - 1 / k) (Set.mem_Ici.2 (by norm_num))
    (Set.mem_Ici.2 (by
      have : 1 / k ≤ 1 := (div_le_one hk_pos).2 (by linarith); linarith))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [← hx_eq, Real.zero_rpow (by linarith : γ ≠ 0), mul_zero, zero_add] at h1
  rw [← h1mx_eq, Real.one_rpow, mul_one] at h2
  have hend := bonetBuss_endpoint hk
  nlinarith

/-- Homogeneous form of the Bonet–Buss size step: if `r ≤ L / k`, `a + b = L - r`,
then `2 * r ^ γ + a ^ γ + b ^ γ ≤ L ^ γ`. -/
theorem bonetBuss_size_step {k L r a b : ℝ} (hk : 2 ≤ k)
    (hL : 0 < L) (hr0 : 0 ≤ r) (hrk : r ≤ L / k) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a + b + r = L) :
    2 * r ^ bonetBussGamma k + a ^ bonetBussGamma k + b ^ bonetBussGamma k ≤
      L ^ bonetBussGamma k := by
  set γ := bonetBussGamma k
  have hγ1 : 1 ≤ γ := (one_lt_bonetBussGamma hk).le
  have hab_le : a ^ γ + b ^ γ ≤ (L - r) ^ γ := by
    have : a + b = L - r := by linarith
    rw [← this]
    exact rpow_add_rpow_le_add_rpow ha0 hb0 hγ1
  have hx0 : 0 ≤ r / L := div_nonneg hr0 hL.le
  have hxk : r / L ≤ 1 / k := by
    rw [div_le_div_iff₀ hL (by linarith : (0 : ℝ) < k), one_mul]
    exact (le_div_iff₀ (by linarith : (0 : ℝ) < k)).1 hrk
  have hstep := two_mul_rpow_add_one_sub_rpow_le_one hk hx0 hxk
  have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hL.le γ)
  have h1 : (1 - r / L) = (L - r) / L := by field_simp [hL.ne']
  have hLmr : 0 ≤ L - r := by linarith
  rw [one_mul, add_mul, mul_assoc, h1, Real.div_rpow hr0 hL.le, Real.div_rpow hLmr hL.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL γ).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL γ).ne'] at hmul
  linarith

/-- Key Bonet–Buss depth step: shrinking leaf count by `(k - 1) / k` saves at least `3`
levels in `3 * ln 2 * k * log₂ L`. -/
theorem bonetBuss_depth_step {k L M : ℝ} (hk : 2 ≤ k) (hM : 0 < M)
    (hML : M ≤ (k - 1) / k * L) :
    3 + 3 * Real.log 2 * k * Real.logb 2 M ≤ 3 * Real.log 2 * k * Real.logb 2 L := by
  have hk_pos : 0 < k := by linarith
  have hL_pos : 0 < L := by
    have hfrac : 0 < (k - 1) / k := div_pos (by linarith) hk_pos
    nlinarith
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsimp (x : ℝ) : 3 * Real.log 2 * k * Real.logb 2 x = 3 * k * Real.log x := by
    rw [Real.logb]; field_simp [hlog2_ne]
  rw [hsimp M, hsimp L]
  have hratio_pos : 0 < M / L := div_pos hM hL_pos
  have hratio_le : M / L ≤ 1 - 1 / k := by
    rw [div_le_iff₀ hL_pos]
    have : (1 - 1 / k) * L = (k - 1) / k * L := by field_simp [hk_pos.ne']
    linarith
  have hlog_le : Real.log (M / L) ≤ -1 / k := by
    have h1 := Real.log_le_sub_one_of_pos hratio_pos
    rw [neg_div]
    linarith
  rw [Real.log_div hM.ne' hL_pos.ne'] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 3 * k)
  have hR : 3 * k * (-1 / k) = -3 := by field_simp [hk_pos.ne']
  linarith

/-! ### Bonet–Buss balancing for deterministic communication protocols -/

section ProtocolBalancing

variable {X Y Z : Type*}

/-- Result of walking down the heavy spine of a protocol `p` until the last node whose
leaf count exceeds `T`. -/
private inductive ProtocolSpineSplit (X Y Z : Type*) (p : Protocol X Y Z) (T : ℝ) where
  /-- Both children of the root already have leaf count at most `T`. -/
  | root (wrap : Protocol X Y Z → Protocol X Y Z → Protocol X Y Z)
      (p₀ p₁ : Protocol X Y Z)
      (hrun : ∀ q₀ q₁ x y,
        (wrap q₀ q₁).run x y = p.run x y → True)
      (heq : ∀ q₀ q₁, q₀.run = p₀.run → q₁.run = p₁.run → (wrap q₀ q₁).run = p.run)
      (hdepth : ∀ q₀ q₁, (wrap q₀ q₁).depth = max q₀.depth q₁.depth + 1)
      (hleaf : ∀ q₀ q₁, (wrap q₀ q₁).leafCount = q₀.leafCount + q₁.leafCount)
      (h0 : (p₀.leafCount : ℝ) ≤ T) (h1 : (p₁.leafCount : ℝ) ≤ T)
      (hsum : p₀.leafCount + p₁.leafCount = p.leafCount)
  /-- A proper heavy subtree `v` (with children `v₀, v₁` of size `≤ T`) is split off from
  the pruned remainder `rest` (of size `p.leafCount - v.leafCount`). -/
  | proper (staysAlice : X → Bool) (staysBob : Y → Bool)
      (wrapV : Protocol X Y Z → Protocol X Y Z → Protocol X Y Z)
      (v₀ v₁ rest : Protocol X Y Z)
      (hdepthV : ∀ q₀ q₁, (wrapV q₀ q₁).depth = max q₀.depth q₁.depth + 1)
      (hleafV : ∀ q₀ q₁, (wrapV q₀ q₁).leafCount = q₀.leafCount + q₁.leafCount)
      (hrun_in : ∀ q₀ q₁, q₀.run = v₀.run → q₁.run = v₁.run →
        ∀ x y, staysAlice x = true → staysBob y = true → (wrapV q₀ q₁).run x y = p.run x y)
      (hrun_out : ∀ x y, (staysAlice x = false ∨ staysBob y = false) → rest.run x y = p.run x y)
      (hv0 : (v₀.leafCount : ℝ) ≤ T) (hv1 : (v₁.leafCount : ℝ) ≤ T)
      (hv_gt : T < (v₀.leafCount : ℝ) + (v₁.leafCount : ℝ))
      (hsum : rest.leafCount + v₀.leafCount + v₁.leafCount = p.leafCount)

/-- Heavy-spine decomposition of any protocol `p` with `1 ≤ T < p.leafCount`. -/
private noncomputable def protocolSpineSplit (p : Protocol X Y Z) {T : ℝ}
    (hT1 : 1 ≤ T) (hp : T < (p.leafCount : ℝ)) : ProtocolSpineSplit X Y Z p T :=
  match p with
  | .output z =>
    False.elim (by simp only [Protocol.leafCount_output, Nat.cast_one] at hp; linarith)
  | .alice send p₀ p₁ =>
    if h0 : (p₀.leafCount : ℝ) ≤ T then
      if h1 : (p₁.leafCount : ℝ) ≤ T then
        .root (Protocol.alice send) p₀ p₁ (fun _ _ _ _ _ => trivial)
          (fun q₀ q₁ hq₀ hq₁ => by funext x y; simp [hq₀, hq₁])
          (fun _ _ => rfl) (fun _ _ => rfl) h0 h1 rfl
      else
        match protocolSpineSplit p₁ hT1 (not_le.1 h1) with
        | .root wrapV v₀ v₁ _ heq hdepthV hleafV hv0 hv1 hsumV =>
          .proper (fun x => send x) (fun _ => true) wrapV v₀ v₁ p₀ hdepthV hleafV
            (fun q₀ q₁ hq₀ hq₁ x y hA _ => by
              rw [heq q₀ q₁ hq₀ hq₁]; simp [hA])
            (fun x y h => by
              rcases h with hA | hB
              · simp [hA]
              · simp at hB)
            hv0 hv1 (by
              have hlt : T < (p₁.leafCount : ℝ) := not_le.1 h1
              have hcast : (v₀.leafCount : ℝ) + (v₁.leafCount : ℝ) = (p₁.leafCount : ℝ) := by
                exact_mod_cast hsumV
              linarith)
            (by simp only [Protocol.leafCount_alice]; omega)
        | .proper sA sB wrapV v₀ v₁ rest₁ hdepthV hleafV hrin hrout hv0 hv1 hvgt hsum₁ =>
          .proper (fun x => send x && sA x) sB wrapV v₀ v₁ (.alice send p₀ rest₁) hdepthV hleafV
            (fun q₀ q₁ hq₀ hq₁ x y hA hB => by
              simp only [Bool.and_eq_true] at hA
              simp [hA.1, hrin q₀ q₁ hq₀ hq₁ x y hA.2 hB])
            (fun x y h => by
              cases hsx : send x
              · simp [hsx]
              · simp only [hsx, Bool.true_and] at h
                simp [hsx, hrout x y h])
            hv0 hv1 hvgt
            (by simp only [Protocol.leafCount_alice]; omega)
    else
      match protocolSpineSplit p₀ hT1 (not_le.1 h0) with
      | .root wrapV v₀ v₁ _ heq hdepthV hleafV hv0 hv1 hsumV =>
        .proper (fun x => !send x) (fun _ => true) wrapV v₀ v₁ p₁ hdepthV hleafV
          (fun q₀ q₁ hq₀ hq₁ x y hA _ => by
            simp only [Bool.not_eq_true'] at hA
            rw [heq q₀ q₁ hq₀ hq₁]; simp [hA])
          (fun x y h => by
            rcases h with hA | hB
            · simp only [Bool.not_eq_false'] at hA; simp [hA]
            · simp at hB)
          hv0 hv1 (by
            have hlt : T < (p₀.leafCount : ℝ) := not_le.1 h0
            have hcast : (v₀.leafCount : ℝ) + (v₁.leafCount : ℝ) = (p₀.leafCount : ℝ) := by
              exact_mod_cast hsumV
            linarith)
          (by simp only [Protocol.leafCount_alice]; omega)
      | .proper sA sB wrapV v₀ v₁ rest₀ hdepthV hleafV hrin hrout hv0 hv1 hvgt hsum₀ =>
        .proper (fun x => !send x && sA x) sB wrapV v₀ v₁ (.alice send rest₀ p₁) hdepthV hleafV
          (fun q₀ q₁ hq₀ hq₁ x y hA hB => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA
            simp [hA.1, hrin q₀ q₁ hq₀ hq₁ x y hA.2 hB])
          (fun x y h => by
            cases hsx : send x
            · simp only [hsx, Bool.not_false, Bool.true_and] at h
              simp [hsx, hrout x y h]
            · simp [hsx])
          hv0 hv1 hvgt
          (by simp only [Protocol.leafCount_alice]; omega)
  | .bob send p₀ p₁ =>
    if h0 : (p₀.leafCount : ℝ) ≤ T then
      if h1 : (p₁.leafCount : ℝ) ≤ T then
        .root (Protocol.bob send) p₀ p₁ (fun _ _ _ _ _ => trivial)
          (fun q₀ q₁ hq₀ hq₁ => by funext x y; simp [hq₀, hq₁])
          (fun _ _ => rfl) (fun _ _ => rfl) h0 h1 rfl
      else
        match protocolSpineSplit p₁ hT1 (not_le.1 h1) with
        | .root wrapV v₀ v₁ _ heq hdepthV hleafV hv0 hv1 hsumV =>
          .proper (fun _ => true) (fun y => send y) wrapV v₀ v₁ p₀ hdepthV hleafV
            (fun q₀ q₁ hq₀ hq₁ x y _ hB => by
              rw [heq q₀ q₁ hq₀ hq₁]; simp [hB])
            (fun x y h => by
              rcases h with hA | hB
              · simp at hA
              · simp [hB])
            hv0 hv1 (by
              have hlt : T < (p₁.leafCount : ℝ) := not_le.1 h1
              have hcast : (v₀.leafCount : ℝ) + (v₁.leafCount : ℝ) = (p₁.leafCount : ℝ) := by
                exact_mod_cast hsumV
              linarith)
            (by simp only [Protocol.leafCount_bob]; omega)
        | .proper sA sB wrapV v₀ v₁ rest₁ hdepthV hleafV hrin hrout hv0 hv1 hvgt hsum₁ =>
          .proper sA (fun y => send y && sB y) wrapV v₀ v₁ (.bob send p₀ rest₁) hdepthV hleafV
            (fun q₀ q₁ hq₀ hq₁ x y hA hB => by
              simp only [Bool.and_eq_true] at hB
              simp [hB.1, hrin q₀ q₁ hq₀ hq₁ x y hA hB.2])
            (fun x y h => by
              cases hsy : send y
              · simp [hsy]
              · simp only [hsy, Bool.true_and] at h
                simp [hsy, hrout x y h])
            hv0 hv1 hvgt
            (by simp only [Protocol.leafCount_bob]; omega)
    else
      match protocolSpineSplit p₀ hT1 (not_le.1 h0) with
      | .root wrapV v₀ v₁ _ heq hdepthV hleafV hv0 hv1 hsumV =>
        .proper (fun _ => true) (fun y => !send y) wrapV v₀ v₁ p₁ hdepthV hleafV
          (fun q₀ q₁ hq₀ hq₁ x y _ hB => by
            simp only [Bool.not_eq_true'] at hB
            rw [heq q₀ q₁ hq₀ hq₁]; simp [hB])
          (fun x y h => by
            rcases h with hA | hB
            · simp at hA
            · simp only [Bool.not_eq_false'] at hB; simp [hB])
          hv0 hv1 (by
            have hlt : T < (p₀.leafCount : ℝ) := not_le.1 h0
            have hcast : (v₀.leafCount : ℝ) + (v₁.leafCount : ℝ) = (p₀.leafCount : ℝ) := by
              exact_mod_cast hsumV
            linarith)
          (by simp only [Protocol.leafCount_bob]; omega)
      | .proper sA sB wrapV v₀ v₁ rest₀ hdepthV hleafV hrin hrout hv0 hv1 hvgt hsum₀ =>
        .proper sA (fun y => !send y && sB y) wrapV v₀ v₁ (.bob send rest₀ p₁) hdepthV hleafV
          (fun q₀ q₁ hq₀ hq₁ x y hA hB => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
            simp [hB.1, hrin q₀ q₁ hq₀ hq₁ x y hA hB.2])
          (fun x y h => by
            cases hsy : send y
            · simp only [hsy, Bool.not_false, Bool.true_and] at h
              simp [hsy, hrout x y h]
            · simp [hsy])
          hv0 hv1 hvgt
          (by simp only [Protocol.leafCount_bob]; omega)

/-- Bonet–Buss balancing for deterministic communication protocols: for any `k ≥ 2` and any
protocol `p`, there exists a protocol `p'` computing the exact same function `p'.run = p.run`
with `p'.depth ≤ 3 ln 2 · k · log₂ p.leafCount` and `p'.leafCount ≤ p.leafCount ^ γ(k)`. -/
theorem protocol_balancing {k : ℝ} (hk : 2 ≤ k) (p : Protocol X Y Z) :
    ∃ p' : Protocol X Y Z, p'.run = p.run ∧
      (p'.depth : ℝ) ≤ 3 * Real.log 2 * k * Real.logb 2 p.leafCount ∧
      (p'.leafCount : ℝ) ≤ (p.leafCount : ℝ) ^ bonetBussGamma k := by
  suffices hstrong : ∀ N : ℕ, ∀ p : Protocol X Y Z, p.leafCount ≤ N →
      ∃ p' : Protocol X Y Z, p'.run = p.run ∧
        (p'.depth : ℝ) ≤ 3 * Real.log 2 * k * Real.logb 2 p.leafCount ∧
        (p'.leafCount : ℝ) ≤ (p.leafCount : ℝ) ^ bonetBussGamma k from
    hstrong p.leafCount p le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p hpN
    by_cases hp1 : p.leafCount ≤ 1
    · cases p with
      | output z =>
        refine ⟨.output z, rfl, by simp, by simp⟩
      | alice _ p₀ p₁ | bob _ p₀ p₁ =>
        have h0 := p₀.leafCount_pos
        have h1 := p₁.leafCount_pos
        simp only [Protocol.leafCount_alice, Protocol.leafCount_bob] at hp1
        omega
    have hp2 : 2 ≤ p.leafCount := by omega
    set L : ℝ := (p.leafCount : ℝ)
    set T : ℝ := (k - 1) / k * L
    have hL2 : (2 : ℝ) ≤ L := by simp only [L]; exact_mod_cast hp2
    have hL_pos : 0 < L := by linarith
    have hk_pos : 0 < k := by linarith
    have hT1 : 1 ≤ T := by
      have hfrac : (1 / 2 : ℝ) ≤ (k - 1) / k := by
        rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
      nlinarith
    have hTL : T < L := by
      have hfrac : (k - 1) / k < 1 := (div_lt_one hk_pos).2 (by linarith)
      nlinarith
    have hstrict {q : Protocol X Y Z} (hq : (q.leafCount : ℝ) ≤ T) : q.leafCount < N := by
      have hlt : (q.leafCount : ℝ) < (p.leafCount : ℝ) := hq.trans_lt hTL
      have hnat : q.leafCount < p.leafCount := by exact_mod_cast hlt
      exact hnat.trans_le hpN
    cases hsplit : protocolSpineSplit p hT1 hTL with
    | root wrap p₀ p₁ _ heq hdepth hleaf h0 h1 hsum =>
      obtain ⟨q₀, hq₀_run, hq₀_d, hq₀_l⟩ := ih p₀.leafCount (hstrict h0) p₀ le_rfl
      obtain ⟨q₁, hq₁_run, hq₁_d, hq₁_l⟩ := ih p₁.leafCount (hstrict h1) p₁ le_rfl
      refine ⟨wrap q₀ q₁, heq q₀ q₁ hq₀_run hq₁_run, ?_, ?_⟩
      · rw [hdepth, Nat.cast_add, Nat.cast_max, Nat.cast_one]
        have hd₀ := bonetBuss_depth_step hk (Nat.cast_pos.2 p₀.leafCount_pos) h0
        have hd₁ := bonetBuss_depth_step hk (Nat.cast_pos.2 p₁.leafCount_pos) h1
        have hmax : max (q₀.depth : ℝ) (q₁.depth : ℝ) ≤
            3 * Real.log 2 * k * Real.logb 2 L - 3 :=
          max_le (by linarith) (by linarith)
        linarith
      · rw [hleaf, Nat.cast_add]
        have hsumR : (p₀.leafCount : ℝ) + (p₁.leafCount : ℝ) = L := by
          simp only [L]; exact_mod_cast hsum
        calc (q₀.leafCount : ℝ) + (q₁.leafCount : ℝ)
            ≤ (p₀.leafCount : ℝ) ^ bonetBussGamma k + (p₁.leafCount : ℝ) ^ bonetBussGamma k :=
              add_le_add hq₀_l hq₁_l
          _ ≤ ((p₀.leafCount : ℝ) + (p₁.leafCount : ℝ)) ^ bonetBussGamma k :=
              rpow_add_rpow_le_add_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                (one_lt_bonetBussGamma hk).le
          _ = L ^ bonetBussGamma k := by rw [hsumR]
    | proper sA sB wrapV v₀ v₁ rest hdepthV hleafV hrin hrout hv0 hv1 hvgt hsum =>
      have hsumR : (rest.leafCount : ℝ) + (v₀.leafCount : ℝ) + (v₁.leafCount : ℝ) = L := by
        simp only [L]; exact_mod_cast hsum
      have hrest_le_Lk : (rest.leafCount : ℝ) ≤ L / k := by
        have : L - T = L / k := by simp only [T]; field_simp [hk_pos.ne']; ring
        linarith
      have hrest_le_T : (rest.leafCount : ℝ) ≤ T := by
        have hLk : L / k ≤ (k - 1) / k * L := by
          have h1 : L / k = (1 / k) * L := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) hk_pos.le) hL_pos.le
        exact hrest_le_Lk.trans hLk
      obtain ⟨q₀, hq₀_run, hq₀_d, hq₀_l⟩ := ih v₀.leafCount (hstrict hv0) v₀ le_rfl
      obtain ⟨q₁, hq₁_run, hq₁_d, hq₁_l⟩ := ih v₁.leafCount (hstrict hv1) v₁ le_rfl
      obtain ⟨qr, hqr_run, hqr_d, hqr_l⟩ := ih rest.leafCount (hstrict hrest_le_T) rest le_rfl
      let p' : Protocol X Y Z :=
        .alice sA qr (.bob sB qr (wrapV q₀ q₁))
      refine ⟨p', ?_, ?_, ?_⟩
      · funext x y
        simp only [p', Protocol.run_alice, Protocol.run_bob]
        cases hA : sA x
        · simp [hqr_run, hrout x y (Or.inl hA)]
        · cases hB : sB y
          · simp [hqr_run, hrout x y (Or.inr hB)]
          · simp [hrin q₀ q₁ hq₀_run hq₁_run x y hA hB]
      · have hd₀ := bonetBuss_depth_step hk (Nat.cast_pos.2 v₀.leafCount_pos) hv0
        have hd₁ := bonetBuss_depth_step hk (Nat.cast_pos.2 v₁.leafCount_pos) hv1
        have hdr := bonetBuss_depth_step hk (Nat.cast_pos.2 rest.leafCount_pos) hrest_le_T
        simp only [p', Protocol.depth_alice, Protocol.depth_bob, hdepthV]
        push_cast
        have hq₀' : (q₀.depth : ℝ) + 3 ≤ 3 * Real.log 2 * k * Real.logb 2 L := by linarith
        have hq₁' : (q₁.depth : ℝ) + 3 ≤ 3 * Real.log 2 * k * Real.logb 2 L := by linarith
        have hqr' : (qr.depth : ℝ) + 3 ≤ 3 * Real.log 2 * k * Real.logb 2 L := by linarith
        have hm1 : max (q₀.depth : ℝ) (q₁.depth : ℝ) + 1 + 1 + 1 ≤
            3 * Real.log 2 * k * Real.logb 2 L := by
          have : max (q₀.depth : ℝ) (q₁.depth : ℝ) ≤ 3 * Real.log 2 * k * Real.logb 2 L - 3 :=
            max_le (by linarith) (by linarith)
          linarith
        have hm2 : max (qr.depth : ℝ) (max (q₀.depth : ℝ) (q₁.depth : ℝ) + 1) + 1 + 1 ≤
            3 * Real.log 2 * k * Real.logb 2 L := by
          have : max (qr.depth : ℝ) (max (q₀.depth : ℝ) (q₁.depth : ℝ) + 1) ≤
              3 * Real.log 2 * k * Real.logb 2 L - 2 :=
            max_le (by linarith) (by linarith)
          linarith
        have hm3 : max (qr.depth : ℝ)
            (max (qr.depth : ℝ) (max (q₀.depth : ℝ) (q₁.depth : ℝ) + 1) + 1) + 1 ≤
            3 * Real.log 2 * k * Real.logb 2 L := by
          have : max (qr.depth : ℝ)
              (max (qr.depth : ℝ) (max (q₀.depth : ℝ) (q₁.depth : ℝ) + 1) + 1) ≤
              3 * Real.log 2 * k * Real.logb 2 L - 1 :=
            max_le (by linarith) (by linarith)
          linarith
        exact hm3
      · simp only [p', Protocol.leafCount_alice, Protocol.leafCount_bob, hleafV]
        push_cast
        have hbound := bonetBuss_size_step hk hL_pos (Nat.cast_nonneg rest.leafCount) hrest_le_Lk
          (Nat.cast_nonneg v₀.leafCount) (Nat.cast_nonneg v₁.leafCount)
          (by linarith)
        linarith

end ProtocolBalancing

/-! ### Bonet–Buss balancing for De Morgan formulas -/

section FormulaBalancing

variable {n : ℕ}

/-- A constant-free NNF De Morgan formula `F` has `leafSize ≥ 1`. -/
private theorem one_le_leafSize_of_cf_nnf {F : Formula Boolean.signature n}
    (hcf : F.IsConstantFree) (hnnf : F.IsNNF) : 1 ≤ F.leafSize := by
  induction hnnf with
  | input _ => simp
  | not_input _ => simp
  | const _ => exact hcf.elim
  | and _ _ ih₁ _ =>
    simp only [Formula.leafSize_and]
    have := ih₁ hcf.1
    omega
  | or _ _ ih₁ _ =>
    simp only [Formula.leafSize_or]
    have := ih₁ hcf.1
    omega

/-- Result of splitting a constant-free NNF formula along its heavy spine. -/
private inductive FormulaSpineSplit (n : ℕ) (F : Formula Boolean.signature n) (T : ℝ) where
  | root (isOr : Bool) (F₀ F₁ : Formula Boolean.signature n)
      (hcf₀ : F₀.IsConstantFree) (hnnf₀ : F₀.IsNNF)
      (hcf₁ : F₁.IsConstantFree) (hnnf₁ : F₁.IsNNF)
      (heval : ∀ x, F.eval Boolean.interpretation x =
        if isOr then F₀.eval Boolean.interpretation x || F₁.eval Boolean.interpretation x
        else F₀.eval Boolean.interpretation x && F₁.eval Boolean.interpretation x)
      (h0 : (F₀.leafSize : ℝ) ≤ T) (h1 : (F₁.leafSize : ℝ) ≤ T)
      (hsum : F₀.leafSize + F₁.leafSize = F.leafSize)
  | proper (isOrV : Bool) (v₀ v₁ c0 c1 : Formula Boolean.signature n)
      (hcf₀ : v₀.IsConstantFree) (hnnf₀ : v₀.IsNNF)
      (hcf₁ : v₁.IsConstantFree) (hnnf₁ : v₁.IsNNF)
      (heval : ∀ x, F.eval Boolean.interpretation x =
        (c0.eval Boolean.interpretation x ||
          ((if isOrV then v₀.eval Boolean.interpretation x || v₁.eval Boolean.interpretation x
            else v₀.eval Boolean.interpretation x && v₁.eval Boolean.interpretation x) &&
           c1.eval Boolean.interpretation x)))
      (hv0 : (v₀.leafSize : ℝ) ≤ T) (hv1 : (v₁.leafSize : ℝ) ≤ T)
      (hv_gt : T < (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ))
      (hc0 : c0.leafSize + v₀.leafSize + v₁.leafSize ≤ F.leafSize)
      (hc1 : c1.leafSize + v₀.leafSize + v₁.leafSize ≤ F.leafSize)

private theorem leafSize_eq_one_of_not_nnf
    {args : Fin (Boolean.signature.Arity Boolean.Op.not) → Formula Boolean.signature n}
    (hnnf : (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).IsNNF) :
    (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).leafSize = 1 := by
  generalize hG : Formula.gate (σ := Boolean.signature) Boolean.Op.not args = G at hnnf
  cases hnnf with
  | input _ | const _ => simp [Formula.const] at hG
  | not_input i => simp
  | and _ _ | or _ _ => simp [Formula.and, Formula.or] at hG

private theorem isNNF_of_gate_and
    {args : Fin (Boolean.signature.Arity Boolean.Op.and) → Formula Boolean.signature n}
    (hnnf : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).IsNNF) :
    (args 0).IsNNF ∧ (args 1).IsNNF := by
  generalize hG : Formula.gate (σ := Boolean.signature) Boolean.Op.and args = G at hnnf
  cases hnnf with
  | input _ | const _ | not_input _ | or _ _ =>
    simp [Formula.const, Formula.not, Formula.or] at hG
  | and h₀ h₁ =>
    have hfun : args = ![_, _] := eq_of_heq (Formula.gate.inj hG).2
    have h0 : args 0 = _ := congrFun hfun 0
    have h1 : args 1 = _ := congrFun hfun 1
    simpa [h0, h1] using And.intro h₀ h₁

private theorem isNNF_of_gate_or
    {args : Fin (Boolean.signature.Arity Boolean.Op.or) → Formula Boolean.signature n}
    (hnnf : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).IsNNF) :
    (args 0).IsNNF ∧ (args 1).IsNNF := by
  generalize hG : Formula.gate (σ := Boolean.signature) Boolean.Op.or args = G at hnnf
  cases hnnf with
  | input _ | const _ | not_input _ | and _ _ =>
    simp [Formula.const, Formula.not, Formula.and] at hG
  | or h₀ h₁ =>
    have hfun : args = ![_, _] := eq_of_heq (Formula.gate.inj hG).2
    have h0 : args 0 = _ := congrFun hfun 0
    have h1 : args 1 = _ := congrFun hfun 1
    simpa [h0, h1] using And.intro h₀ h₁

/-- Heavy-spine decomposition of any constant-free NNF De Morgan formula `F` with
`1 ≤ T < F.leafSize`. -/
private noncomputable def formulaSpineSplit (F : Formula Boolean.signature n)
    (hcf : F.IsConstantFree) (hnnf : F.IsNNF) {T : ℝ}
    (hT1 : 1 ≤ T) (hF : T < (F.leafSize : ℝ)) : FormulaSpineSplit n F T :=
  match F, hcf, hnnf with
  | .input _, _, _ =>
    False.elim (by simp only [Formula.leafSize_input, Nat.cast_one] at hF; linarith)
  | .gate (.const _) _, hcf, _ => False.elim hcf
  | .gate .not args, _, hnnf =>
    False.elim (by
      have h1 := leafSize_eq_one_of_not_nnf hnnf
      rw [h1, Nat.cast_one] at hF
      linarith)
  | .gate .and args, hcf, hnnf => by
    have hgate : Formula.gate (σ := Boolean.signature) Boolean.Op.and args =
        (args 0).and (args 1) :=
      Formula.gate_and_eq args
    have hnnf01 : (args 0).IsNNF ∧ (args 1).IsNNF := isNNF_of_gate_and hnnf
    have hleaf_eq : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).leafSize =
        (args 0).leafSize + (args 1).leafSize := by
      rw [hgate, Formula.leafSize_and]
    have heval_eq : ∀ x,
        (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).eval Boolean.interpretation x =
        ((args 0).eval Boolean.interpretation x && (args 1).eval Boolean.interpretation x) := by
      intro x; rw [hgate, Formula.eval_and]
    by_cases h0 : ((args 0).leafSize : ℝ) ≤ T
    · by_cases h1 : ((args 1).leafSize : ℝ) ≤ T
      · exact .root false (args 0) (args 1) hcf.1 hnnf01.1 hcf.2 hnnf01.2
          (fun x => by simpa using heval_eq x) h0 h1 hleaf_eq.symm
      · cases formulaSpineSplit (args 1) hcf.2 hnnf01.2 hT1 (not_le.1 h1) with
        | root isOrV v₀ v₁ hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hsumV =>
          exact .proper isOrV v₀ v₁ (.const false) (args 0) hvcf0 hvnnf0 hvcf1 hvnnf1
            (fun x => by
              rw [heval_eq x, hev x, Formula.eval_const, Bool.false_or, Bool.and_comm])
            hv0 hv1 (by
              have hlt : T < ((args 1).leafSize : ℝ) := not_le.1 h1
              have hcast : (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) = ((args 1).leafSize : ℝ) := by
                exact_mod_cast hsumV
              linarith)
            (by simp only [Formula.leafSize_const]; omega)
            (by omega)
        | proper isOrV v₀ v₁ c0 c1 hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hvgt hc0 hc1 =>
          exact .proper isOrV v₀ v₁ (c0.and (args 0)) (c1.and (args 0)) hvcf0 hvnnf0 hvcf1 hvnnf1
            (fun x => by
              rw [heval_eq x, hev x, Formula.eval_and, Formula.eval_and]
              cases (args 0).eval Boolean.interpretation x <;>
                cases c0.eval Boolean.interpretation x <;>
                cases c1.eval Boolean.interpretation x <;>
                cases (if isOrV
                  then v₀.eval Boolean.interpretation x || v₁.eval Boolean.interpretation x
                  else v₀.eval Boolean.interpretation x && v₁.eval Boolean.interpretation x) <;>
                rfl)
            hv0 hv1 hvgt
            (by simp only [Formula.leafSize_and]; omega)
            (by simp only [Formula.leafSize_and]; omega)
    · cases formulaSpineSplit (args 0) hcf.1 hnnf01.1 hT1 (not_le.1 h0) with
      | root isOrV v₀ v₁ hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hsumV =>
        exact .proper isOrV v₀ v₁ (.const false) (args 1) hvcf0 hvnnf0 hvcf1 hvnnf1
          (fun x => by
            rw [heval_eq x, hev x, Formula.eval_const, Bool.false_or])
          hv0 hv1 (by
            have hlt : T < ((args 0).leafSize : ℝ) := not_le.1 h0
            have hcast : (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) = ((args 0).leafSize : ℝ) := by
              exact_mod_cast hsumV
            linarith)
          (by simp only [Formula.leafSize_const]; omega)
          (by omega)
      | proper isOrV v₀ v₁ c0 c1 hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hvgt hc0 hc1 =>
        exact .proper isOrV v₀ v₁ (c0.and (args 1)) (c1.and (args 1)) hvcf0 hvnnf0 hvcf1 hvnnf1
          (fun x => by
            rw [heval_eq x, hev x, Formula.eval_and, Formula.eval_and]
            cases (args 1).eval Boolean.interpretation x <;>
              cases c0.eval Boolean.interpretation x <;>
              cases c1.eval Boolean.interpretation x <;>
              cases (if isOrV
                then v₀.eval Boolean.interpretation x || v₁.eval Boolean.interpretation x
                else v₀.eval Boolean.interpretation x && v₁.eval Boolean.interpretation x) <;>
              rfl)
          hv0 hv1 hvgt
          (by simp only [Formula.leafSize_and]; omega)
          (by simp only [Formula.leafSize_and]; omega)
  | .gate .or args, hcf, hnnf => by
    have hgate : Formula.gate (σ := Boolean.signature) Boolean.Op.or args =
        (args 0).or (args 1) :=
      Formula.gate_or_eq args
    have hnnf01 : (args 0).IsNNF ∧ (args 1).IsNNF := isNNF_of_gate_or hnnf
    have hleaf_eq : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).leafSize =
        (args 0).leafSize + (args 1).leafSize := by
      rw [hgate, Formula.leafSize_or]
    have heval_eq : ∀ x,
        (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).eval Boolean.interpretation x =
        ((args 0).eval Boolean.interpretation x || (args 1).eval Boolean.interpretation x) := by
      intro x; rw [hgate, Formula.eval_or]
    by_cases h0 : ((args 0).leafSize : ℝ) ≤ T
    · by_cases h1 : ((args 1).leafSize : ℝ) ≤ T
      · exact .root true (args 0) (args 1) hcf.1 hnnf01.1 hcf.2 hnnf01.2
          (fun x => by simpa using heval_eq x) h0 h1 hleaf_eq.symm
      · cases formulaSpineSplit (args 1) hcf.2 hnnf01.2 hT1 (not_le.1 h1) with
        | root isOrV v₀ v₁ hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hsumV =>
          exact .proper isOrV v₀ v₁ (args 0) (.const true) hvcf0 hvnnf0 hvcf1 hvnnf1
            (fun x => by
              rw [heval_eq x, hev x, Formula.eval_const, Bool.and_true])
            hv0 hv1 (by
              have hlt : T < ((args 1).leafSize : ℝ) := not_le.1 h1
              have hcast : (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) = ((args 1).leafSize : ℝ) := by
                exact_mod_cast hsumV
              linarith)
            (by omega)
            (by simp only [Formula.leafSize_const]; omega)
        | proper isOrV v₀ v₁ c0 c1 hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hvgt hc0 hc1 =>
          exact .proper isOrV v₀ v₁ (c0.or (args 0)) c1 hvcf0 hvnnf0 hvcf1 hvnnf1
            (fun x => by
              rw [heval_eq x, hev x, Formula.eval_or]
              cases (args 0).eval Boolean.interpretation x <;>
                cases c0.eval Boolean.interpretation x <;>
                cases c1.eval Boolean.interpretation x <;>
                cases (if isOrV
                  then v₀.eval Boolean.interpretation x || v₁.eval Boolean.interpretation x
                  else v₀.eval Boolean.interpretation x && v₁.eval Boolean.interpretation x) <;>
                rfl)
            hv0 hv1 hvgt
            (by simp only [Formula.leafSize_or]; omega)
            (by omega)
    · cases formulaSpineSplit (args 0) hcf.1 hnnf01.1 hT1 (not_le.1 h0) with
      | root isOrV v₀ v₁ hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hsumV =>
        exact .proper isOrV v₀ v₁ (args 1) (.const true) hvcf0 hvnnf0 hvcf1 hvnnf1
          (fun x => by
            rw [heval_eq x, hev x, Formula.eval_const, Bool.and_true, Bool.or_comm])
          hv0 hv1 (by
            have hlt : T < ((args 0).leafSize : ℝ) := not_le.1 h0
            have hcast : (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) = ((args 0).leafSize : ℝ) := by
              exact_mod_cast hsumV
            linarith)
          (by omega)
          (by simp only [Formula.leafSize_const]; omega)
      | proper isOrV v₀ v₁ c0 c1 hvcf0 hvnnf0 hvcf1 hvnnf1 hev hv0 hv1 hvgt hc0 hc1 =>
        exact .proper isOrV v₀ v₁ (c0.or (args 1)) c1 hvcf0 hvnnf0 hvcf1 hvnnf1
          (fun x => by
            rw [heval_eq x, hev x, Formula.eval_or]
            cases (args 1).eval Boolean.interpretation x <;>
              cases c0.eval Boolean.interpretation x <;>
              cases c1.eval Boolean.interpretation x <;>
              cases (if isOrV
                then v₀.eval Boolean.interpretation x || v₁.eval Boolean.interpretation x
                else v₀.eval Boolean.interpretation x && v₁.eval Boolean.interpretation x) <;>
              rfl)
          hv0 hv1 hvgt
          (by simp only [Formula.leafSize_or]; omega)
          (by omega)

/-- A constant-free NNF formula with leaf size `1` is a literal, so has binary depth `0`. -/
private theorem depthWith_eq_zero_of_leafSize_le_one {F : Formula Boolean.signature n}
    (hcf : F.IsConstantFree) (hnnf : F.IsNNF) (hL : F.leafSize ≤ 1) :
    F.depthWith Boolean.binaryCost = 0 := by
  cases hnnf with
  | input i => simp
  | not_input i => simp
  | const _ => exact hcf.elim
  | and h₁ h₂ =>
    have h1 := one_le_leafSize_of_cf_nnf hcf.1 h₁
    have h2 := one_le_leafSize_of_cf_nnf hcf.2 h₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    simp only [Formula.leafSize_and] at hL
    omega
  | or h₁ h₂ =>
    have h1 := one_le_leafSize_of_cf_nnf hcf.1 h₁
    have h2 := one_le_leafSize_of_cf_nnf hcf.2 h₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    simp only [Formula.leafSize_or] at hL
    omega

/-- For any `k ≥ 2` and any De Morgan formula `F`, there exists an equivalent formula `F'`
satisfying `D(F') ≤ 3 ln 2 · k · log₂ L(F)` and `L(F') ≤ L(F)^γ`, where
`γ = 1 + 1 / (1 + log₂ (k - 1))`. -/
theorem formula_balancing {k : ℝ} (hk : 2 ≤ k) (F : Formula Boolean.signature n) :
    ∃ F' : Formula Boolean.signature n,
      (∀ x, F'.eval Boolean.interpretation x = F.eval Boolean.interpretation x) ∧
      (F'.depthWith Boolean.binaryCost : ℝ) ≤ 3 * Real.log 2 * k * Real.logb 2 F.leafSize ∧
      (F'.leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ bonetBussGamma k := by
  suffices hstrong : ∀ N : ℕ, ∀ F : Formula Boolean.signature n, F.leafSize ≤ N →
      ∃ F' : Formula Boolean.signature n,
        (∀ x, F'.eval Boolean.interpretation x = F.eval Boolean.interpretation x) ∧
        (F'.depthWith Boolean.binaryCost : ℝ) ≤ 3 * Real.log 2 * k * Real.logb 2 F.leafSize ∧
        (F'.leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ bonetBussGamma k from
    hstrong F.leafSize F le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F hFN
    have hγ0 : 0 < bonetBussGamma k := by linarith [one_lt_bonetBussGamma hk]
    have hγ1 : 1 ≤ bonetBussGamma k := (one_lt_bonetBussGamma hk).le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_pos : 0 < k := by linarith
    -- Simplify constants and push negations to leaves first.
    let H₀ := F.restrict BitString.PartialAssignment.empty
    have hH₀_eval : ∀ x, H₀.eval Boolean.interpretation x = F.eval Boolean.interpretation x :=
      fun x => by simp [H₀]
    have hH₀_leaf : H₀.leafSize ≤ F.leafSize := by
      simpa only [H₀, BitString.PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
        Formula.leafSize_restrict_le BitString.PartialAssignment.empty F
    rcases Formula.restrict_eq_const_or_isSimplified BitString.PartialAssignment.empty F with
      ⟨b, hb⟩ | hsimp
    · refine ⟨Formula.const b, fun x => by rw [← hH₀_eval x, show H₀ = Formula.const b from hb],
        ?_, ?_⟩
      · simp only [Formula.depthWith_const, Boolean.binaryCost_const, Nat.cast_zero]
        rcases Nat.eq_zero_or_pos F.leafSize with h0 | hpos
        · simp [h0]
        · have hge1 : (1 : ℝ) ≤ (F.leafSize : ℝ) := by exact_mod_cast hpos
          have hlog : 0 ≤ Real.logb 2 (F.leafSize : ℝ) := Real.logb_nonneg (by norm_num) hge1
          positivity
      · simp only [Formula.leafSize_const, Nat.cast_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    -- Now `H = H₀.nnf false` is constant-free NNF with `1 ≤ H.leafSize ≤ F.leafSize`.
    let H := H₀.nnf false
    have hH_cf : H.IsConstantFree := hsimp.isConstantFree.nnf false
    have hH_nnf : H.IsNNF := H₀.isNNF_nnf false
    have hH_eval : ∀ x, H.eval Boolean.interpretation x = F.eval Boolean.interpretation x :=
      fun x => by simpa [H] using hH₀_eval x
    have hH_leaf_le : H.leafSize ≤ F.leafSize := by
      simpa [H, Formula.leafSize_nnf] using hH₀_leaf
    have hH_pos : 1 ≤ H.leafSize := one_le_leafSize_of_cf_nnf hH_cf hH_nnf
    have hmono_depth (M : ℕ) (hM : 1 ≤ M) (hMF : M ≤ F.leafSize) :
        3 * Real.log 2 * k * Real.logb 2 (M : ℝ) ≤
          3 * Real.log 2 * k * Real.logb 2 (F.leafSize : ℝ) := by
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by exact_mod_cast hM : (0 : ℝ) < (M : ℝ))
        (by exact_mod_cast hMF : (M : ℝ) ≤ (F.leafSize : ℝ))
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    have hmono_size (M : ℕ) (hMF : M ≤ F.leafSize) :
        (M : ℝ) ^ bonetBussGamma k ≤ (F.leafSize : ℝ) ^ bonetBussGamma k :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) (by exact_mod_cast hMF) hγ0.le
    by_cases hH1 : H.leafSize ≤ 1
    · refine ⟨H, hH_eval, ?_, ?_⟩
      · rw [depthWith_eq_zero_of_leafSize_le_one hH_cf hH_nnf hH1, Nat.cast_zero]
        have h1 : (1 : ℝ) ≤ (F.leafSize : ℝ) := by exact_mod_cast (hH_pos.trans hH_leaf_le)
        have hlog : 0 ≤ Real.logb 2 (F.leafSize : ℝ) := Real.logb_nonneg (by norm_num) h1
        positivity
      · have hH_eq1 : H.leafSize = 1 := by omega
        rw [hH_eq1, Nat.cast_one]
        calc (1 : ℝ) = (1 : ℝ) ^ bonetBussGamma k := by simp
          _ ≤ (F.leafSize : ℝ) ^ bonetBussGamma k := by
              simpa using hmono_size 1 (hH_pos.trans hH_leaf_le)
    have hH2 : 2 ≤ H.leafSize := by omega
    set L : ℝ := (H.leafSize : ℝ)
    set T : ℝ := (k - 1) / k * L
    have hL2 : (2 : ℝ) ≤ L := by simp only [L]; exact_mod_cast hH2
    have hL_pos : 0 < L := by linarith
    have hT1 : 1 ≤ T := by
      have hfrac : (1 / 2 : ℝ) ≤ (k - 1) / k := by
        rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
      nlinarith
    have hTL : T < L := by
      have hfrac : (k - 1) / k < 1 := (div_lt_one hk_pos).2 (by linarith)
      nlinarith
    have hstrict {G : Formula Boolean.signature n} (hG : (G.leafSize : ℝ) ≤ T) :
        G.leafSize < N := by
      have hlt : (G.leafSize : ℝ) < (H.leafSize : ℝ) := hG.trans_lt hTL
      have hnat : G.leafSize < H.leafSize := by exact_mod_cast hlt
      exact (hnat.trans_le hH_leaf_le).trans_le hFN
    have hstep_depth {G G' : Formula Boolean.signature n} (hGT : (G.leafSize : ℝ) ≤ T)
        (hd : (G'.depthWith Boolean.binaryCost : ℝ) ≤
          3 * Real.log 2 * k * Real.logb 2 (G.leafSize : ℝ)) :
        (G'.depthWith Boolean.binaryCost : ℝ) + 3 ≤ 3 * Real.log 2 * k * Real.logb 2 L := by
      rcases Nat.eq_zero_or_pos G.leafSize with hG0 | hGpos
      · simp only [hG0, Nat.cast_zero, Real.logb_zero, mul_zero] at hd
        have hstep := bonetBuss_depth_step hk (M := 1) (by norm_num) hT1
        simp only [Real.logb_one, mul_zero, add_zero] at hstep
        linarith
      · have hstep := bonetBuss_depth_step hk (Nat.cast_pos.2 hGpos) hGT
        linarith
    cases formulaSpineSplit H hH_cf hH_nnf hT1 hTL with
    | root isOr F₀ F₁ _ _ _ _ heval h0 h1 hsum =>
      obtain ⟨G₀, hG₀_e, hG₀_d, hG₀_l⟩ := ih F₀.leafSize (hstrict h0) F₀ le_rfl
      obtain ⟨G₁, hG₁_e, hG₁_d, hG₁_l⟩ := ih F₁.leafSize (hstrict h1) F₁ le_rfl
      let F' := if isOr then G₀.or G₁ else G₀.and G₁
      refine ⟨F', fun x => ?_, ?_, ?_⟩
      · rw [← hH_eval x, heval x]
        cases isOr <;> simp [F', hG₀_e x, hG₁_e x]
      · have hd₀ := hstep_depth h0 hG₀_d
        have hd₁ := hstep_depth h1 hG₁_d
        have hF'_d : (F'.depthWith Boolean.binaryCost : ℝ) =
            max (G₀.depthWith Boolean.binaryCost : ℝ)
              (G₁.depthWith Boolean.binaryCost : ℝ) + 1 := by
          cases isOr <;> simp [F']
        rw [hF'_d]
        have hm : max (G₀.depthWith Boolean.binaryCost : ℝ) (G₁.depthWith Boolean.binaryCost : ℝ) ≤
            3 * Real.log 2 * k * Real.logb 2 L - 3 := max_le (by linarith) (by linarith)
        exact (by linarith : _ ≤ 3 * Real.log 2 * k * Real.logb 2 L).trans
          (hmono_depth H.leafSize hH_pos hH_leaf_le)
      · have hF'_l : (F'.leafSize : ℝ) = (G₀.leafSize : ℝ) + (G₁.leafSize : ℝ) := by
          cases isOr <;> simp [F']
        rw [hF'_l]
        have hsumR : (F₀.leafSize : ℝ) + (F₁.leafSize : ℝ) = L := by
          simp only [L]; exact_mod_cast hsum
        calc (G₀.leafSize : ℝ) + (G₁.leafSize : ℝ)
            ≤ (F₀.leafSize : ℝ) ^ bonetBussGamma k + (F₁.leafSize : ℝ) ^ bonetBussGamma k :=
              add_le_add hG₀_l hG₁_l
          _ ≤ ((F₀.leafSize : ℝ) + (F₁.leafSize : ℝ)) ^ bonetBussGamma k :=
              rpow_add_rpow_le_add_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) hγ1
          _ = L ^ bonetBussGamma k := by rw [hsumR]
          _ ≤ (F.leafSize : ℝ) ^ bonetBussGamma k := hmono_size H.leafSize hH_leaf_le
    | proper isOrV v₀ v₁ c0 c1 _ _ _ _ heval hv0 hv1 hvgt hc0 hc1 =>
      set r : ℝ := L - ((v₀.leafSize : ℝ) + (v₁.leafSize : ℝ))
      have hr0 : 0 ≤ r := by
        have hle : v₀.leafSize + v₁.leafSize ≤ H.leafSize := by omega
        have hleR : (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) ≤ L := by
          simp only [L]; exact_mod_cast hle
        linarith
      have hrk : r ≤ L / k := by
        have : L - T = L / k := by simp only [T]; field_simp [hk_pos.ne']; ring
        linarith
      have hrT : r ≤ T := by
        have hLk : L / k ≤ (k - 1) / k * L := by
          have h1 : L / k = (1 / k) * L := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) hk_pos.le) hL_pos.le
        exact hrk.trans hLk
      have hc0_le_r : (c0.leafSize : ℝ) ≤ r := by
        have hcast : (c0.leafSize : ℝ) + (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) ≤ L := by
          simp only [L]; exact_mod_cast hc0
        linarith
      have hc1_le_r : (c1.leafSize : ℝ) ≤ r := by
        have hcast : (c1.leafSize : ℝ) + (v₀.leafSize : ℝ) + (v₁.leafSize : ℝ) ≤ L := by
          simp only [L]; exact_mod_cast hc1
        linarith
      have hc0_T : (c0.leafSize : ℝ) ≤ T := hc0_le_r.trans hrT
      have hc1_T : (c1.leafSize : ℝ) ≤ T := hc1_le_r.trans hrT
      obtain ⟨gv0, hgv0_e, hgv0_d, hgv0_l⟩ := ih v₀.leafSize (hstrict hv0) v₀ le_rfl
      obtain ⟨gv1, hgv1_e, hgv1_d, hgv1_l⟩ := ih v₁.leafSize (hstrict hv1) v₁ le_rfl
      obtain ⟨gc0, hgc0_e, hgc0_d, hgc0_l⟩ := ih c0.leafSize (hstrict hc0_T) c0 le_rfl
      obtain ⟨gc1, hgc1_e, hgc1_d, hgc1_l⟩ := ih c1.leafSize (hstrict hc1_T) c1 le_rfl
      let gv := if isOrV then gv0.or gv1 else gv0.and gv1
      let F' := gc0.or (gv.and gc1)
      refine ⟨F', fun x => ?_, ?_, ?_⟩
      · rw [← hH_eval x, heval x]
        cases isOrV <;> simp [F', gv, hgv0_e x, hgv1_e x, hgc0_e x, hgc1_e x]
      · have hd0 := hstep_depth hv0 hgv0_d
        have hd1 := hstep_depth hv1 hgv1_d
        have hdc0 := hstep_depth hc0_T hgc0_d
        have hdc1 := hstep_depth hc1_T hgc1_d
        have hgv_d : (gv.depthWith Boolean.binaryCost : ℝ) =
            max (gv0.depthWith Boolean.binaryCost : ℝ)
              (gv1.depthWith Boolean.binaryCost : ℝ) + 1 := by
          cases isOrV <;> simp [gv]
        have hF'_d : (F'.depthWith Boolean.binaryCost : ℝ) =
            max (gc0.depthWith Boolean.binaryCost : ℝ)
              (max (gv.depthWith Boolean.binaryCost : ℝ)
                (gc1.depthWith Boolean.binaryCost : ℝ) + 1) + 1 := by
          simp [F']
        rw [hF'_d, hgv_d]
        set B := 3 * Real.log 2 * k * Real.logb 2 L
        have hm1 : max (gv0.depthWith Boolean.binaryCost : ℝ)
            (gv1.depthWith Boolean.binaryCost : ℝ) ≤ B - 3 := max_le (by linarith) (by linarith)
        have hm2 : max (max (gv0.depthWith Boolean.binaryCost : ℝ)
            (gv1.depthWith Boolean.binaryCost : ℝ) + 1)
            (gc1.depthWith Boolean.binaryCost : ℝ) ≤ B - 2 := max_le (by linarith) (by linarith)
        have hm3 : max (gc0.depthWith Boolean.binaryCost : ℝ)
            (max (max (gv0.depthWith Boolean.binaryCost : ℝ)
              (gv1.depthWith Boolean.binaryCost : ℝ) + 1)
              (gc1.depthWith Boolean.binaryCost : ℝ) + 1) ≤ B - 1 :=
          max_le (by linarith) (by linarith)
        exact (by linarith : _ ≤ B).trans (hmono_depth H.leafSize hH_pos hH_leaf_le)
      · have hgv_l : (gv.leafSize : ℝ) = (gv0.leafSize : ℝ) + (gv1.leafSize : ℝ) := by
          cases isOrV <;> simp [gv]
        have hF'_l : (F'.leafSize : ℝ) =
            (gc0.leafSize : ℝ) + (gv0.leafSize : ℝ) + (gv1.leafSize : ℝ) + (gc1.leafSize : ℝ) := by
          simp only [F', Formula.leafSize_or, Formula.leafSize_and, Nat.cast_add, hgv_l]
          ring
        rw [hF'_l]
        have hc0_rpow : (c0.leafSize : ℝ) ^ bonetBussGamma k ≤ r ^ bonetBussGamma k :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hc0_le_r hγ0.le
        have hc1_rpow : (c1.leafSize : ℝ) ^ bonetBussGamma k ≤ r ^ bonetBussGamma k :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hc1_le_r hγ0.le
        have hbound := bonetBuss_size_step hk hL_pos hr0 hrk
          (Nat.cast_nonneg v₀.leafSize) (Nat.cast_nonneg v₁.leafSize)
          (by simp only [r]; ring)
        calc (gc0.leafSize : ℝ) + (gv0.leafSize : ℝ) + (gv1.leafSize : ℝ) + (gc1.leafSize : ℝ)
            ≤ (c0.leafSize : ℝ) ^ bonetBussGamma k + (v₀.leafSize : ℝ) ^ bonetBussGamma k +
              (v₁.leafSize : ℝ) ^ bonetBussGamma k + (c1.leafSize : ℝ) ^ bonetBussGamma k := by
              linarith
          _ ≤ 2 * r ^ bonetBussGamma k + (v₀.leafSize : ℝ) ^ bonetBussGamma k +
              (v₁.leafSize : ℝ) ^ bonetBussGamma k := by linarith
          _ ≤ L ^ bonetBussGamma k := hbound
          _ ≤ (F.leafSize : ℝ) ^ bonetBussGamma k := hmono_size H.leafSize hH_leaf_le

end FormulaBalancing


end CslibFrontier.Computability.Circuit.Boolean
