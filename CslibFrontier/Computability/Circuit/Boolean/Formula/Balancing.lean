/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Size-Depth Trade-Offs for De Morgan Formulas

Every Boolean formula over the De Morgan basis (`AND`, `OR`, `NOT`, constants) can be balanced to
logarithmic binary-gate depth with an arbitrarily small polynomial blow-up in leaf size. Given any
trade-off parameter `α > 0` and any De Morgan formula `F` of leaf size `s`, heavy-path context
splitting at threshold `⌊(1 - θ) m⌋` with `θ = min(1 / 2, 2 ^ (-1 / α))` rewrites a subformula
`C[P]` into `C[false] ∨ (C[true] ∧ P)` along monotone negation-normal-form contexts. Convexity of
`t ↦ t ^ (1 + α)` on `[0, 1]` bounds the resulting leaf size by `s ^ (1 + α)` while binary-gate
depth grows by at most `3` per multiplicative reduction of `(1 - θ)`, yielding an equivalent De
Morgan formula of binary-gate depth at most `9 * 2 ^ (1 / α) * log₂ s` and leaf size at most
`s ^ (1 + α)`.

## Main results

* `CslibFrontier.Circuits.Boolean.exists_balanced_formula_rpow`: for every `s : ℕ`, `α > 0`, and
  De Morgan formula `F` with `F.leafSize = s`, there exists an equivalent De Morgan formula `F'`
  with `(F'.depthWith binaryCost : ℝ) ≤ 9 * 2 ^ (1 / α) * Real.logb 2 s` and
  `(F'.leafSize : ℝ) ≤ s ^ (1 + α)`.
* `CslibFrontier.Circuits.Boolean.exists_balanced_formula_uniform`: uniform-constant formulation
  providing a single positive constant independent of `n`, `s`, and `α`.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- One-hole monotone context along an `AND`/`OR` spine of a De Morgan formula. -/
private inductive MonoCtx (n : ℕ) : Type
  | hole : MonoCtx n
  | andLeft (C : MonoCtx n) (R : Formula signature n) : MonoCtx n
  | andRight (L : Formula signature n) (C : MonoCtx n) : MonoCtx n
  | orLeft (C : MonoCtx n) (R : Formula signature n) : MonoCtx n
  | orRight (L : Formula signature n) (C : MonoCtx n) : MonoCtx n

private def MonoCtx.plug {n : ℕ} : MonoCtx n → Formula signature n → Formula signature n
  | .hole, G => G
  | .andLeft C R, G => (C.plug G).and R
  | .andRight L C, G => L.and (C.plug G)
  | .orLeft C R, G => (C.plug G).or R
  | .orRight L C, G => L.or (C.plug G)

private def MonoCtx.weight {n : ℕ} : MonoCtx n → ℕ
  | .hole => 0
  | .andLeft C R => C.weight + R.leafSize
  | .andRight L C => L.leafSize + C.weight
  | .orLeft C R => C.weight + R.leafSize
  | .orRight L C => L.leafSize + C.weight

private theorem MonoCtx.leafSize_plug {n : ℕ} (C : MonoCtx n) (G : Formula signature n) :
    (C.plug G).leafSize = C.weight + G.leafSize := by
  induction C with
  | hole => simp [plug, weight]
  | andLeft C R ih => simp only [plug, weight, Formula.leafSize_and, ih]; omega
  | andRight L C ih => simp only [plug, weight, Formula.leafSize_and, ih]; omega
  | orLeft C R ih => simp only [plug, weight, Formula.leafSize_or, ih]; omega
  | orRight L C ih => simp only [plug, weight, Formula.leafSize_or, ih]; omega

private theorem MonoCtx.eval_plug_eq_const {n : ℕ} (C : MonoCtx n) (G : Formula signature n)
    (x : BitString n) :
    (C.plug G).eval interpretation x =
      (C.plug (.const (G.eval interpretation x))).eval interpretation x := by
  induction C with
  | hole => simp [plug]
  | andLeft C R ih => simp [plug, ih]
  | andRight L C ih => simp [plug, ih]
  | orLeft C R ih => simp [plug, ih]
  | orRight L C ih => simp [plug, ih]

private theorem MonoCtx.eval_mono {n : ℕ} (C : MonoCtx n) (x : BitString n) :
    (C.plug (.const false)).eval interpretation x = true →
      (C.plug (.const true)).eval interpretation x = true := by
  induction C with
  | hole => simp [plug]
  | andLeft C R ih =>
    simp only [plug, Formula.eval_and, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | andRight L C ih =>
    simp only [plug, Formula.eval_and, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
  | orLeft C R ih =>
    simp only [plug, Formula.eval_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h1 => .inl (ih h1)) .inr
  | orRight L C ih =>
    simp only [plug, Formula.eval_or, Bool.or_eq_true]
    exact fun h => h.elim .inl (fun h2 => .inr (ih h2))

private theorem MonoCtx.eval_decomp {n : ℕ} (C : MonoCtx n) (G : Formula signature n)
    (x : BitString n) :
    (C.plug G).eval interpretation x =
      ((C.plug (.const false)).eval interpretation x ||
        ((C.plug (.const true)).eval interpretation x && G.eval interpretation x)) := by
  rw [C.eval_plug_eq_const G x]
  have hm := C.eval_mono x
  cases hg : G.eval interpretation x <;>
    cases h0 : (C.plug (.const false)).eval interpretation x <;>
    cases h1 : (C.plug (.const true)).eval interpretation x
  all_goals simp_all

private theorem exists_monoCtx_split {n : ℕ} {F : Formula signature n} (hNNF : F.IsNNF)
    (hCF : F.IsConstantFree) {M : ℕ} (_hM1 : 1 ≤ M) (hMF : M < F.leafSize) :
    ∃ (C : MonoCtx n) (G₁ G₂ : Formula signature n) (isAnd : Bool),
      C.plug (if isAnd then G₁.and G₂ else G₁.or G₂) = F ∧
      G₁.IsNNF ∧ G₁.IsConstantFree ∧ G₂.IsNNF ∧ G₂.IsConstantFree ∧
      G₁.leafSize ≤ M ∧ G₂.leafSize ≤ M ∧ M < G₁.leafSize + G₂.leafSize := by
  induction hNNF with
  | input i =>
    simp only [Formula.leafSize_input] at hMF
    omega
  | not_input i =>
    simp only [Formula.leafSize_not, Formula.leafSize_input] at hMF
    omega
  | const b => exact False.elim hCF
  | @and L R hL hR ihL ihR =>
    obtain ⟨hCFL, hCFR⟩ := hCF
    simp only [Formula.leafSize_and] at hMF
    by_cases hML : M < L.leafSize
    · obtain ⟨C, G₁, G₂, isAnd, hplug, h1, h2, h3, h4, hle1, hle2, hgt⟩ := ihL hCFL hML
      exact ⟨.andLeft C R, G₁, G₂, isAnd, by simp [MonoCtx.plug, hplug],
        h1, h2, h3, h4, hle1, hle2, hgt⟩
    · by_cases hMR : M < R.leafSize
      · obtain ⟨C, G₁, G₂, isAnd, hplug, h1, h2, h3, h4, hle1, hle2, hgt⟩ := ihR hCFR hMR
        exact ⟨.andRight L C, G₁, G₂, isAnd, by simp [MonoCtx.plug, hplug],
          h1, h2, h3, h4, hle1, hle2, hgt⟩
      · exact ⟨.hole, L, R, true, rfl, hL, hCFL, hR, hCFR,
          not_lt.mp hML, not_lt.mp hMR, hMF⟩
  | @or L R hL hR ihL ihR =>
    obtain ⟨hCFL, hCFR⟩ := hCF
    simp only [Formula.leafSize_or] at hMF
    by_cases hML : M < L.leafSize
    · obtain ⟨C, G₁, G₂, isAnd, hplug, h1, h2, h3, h4, hle1, hle2, hgt⟩ := ihL hCFL hML
      exact ⟨.orLeft C R, G₁, G₂, isAnd, by simp [MonoCtx.plug, hplug],
        h1, h2, h3, h4, hle1, hle2, hgt⟩
    · by_cases hMR : M < R.leafSize
      · obtain ⟨C, G₁, G₂, isAnd, hplug, h1, h2, h3, h4, hle1, hle2, hgt⟩ := ihR hCFR hMR
        exact ⟨.orRight L C, G₁, G₂, isAnd, by simp [MonoCtx.plug, hplug],
          h1, h2, h3, h4, hle1, hle2, hgt⟩
      · exact ⟨.hole, L, R, false, rfl, hL, hCFL, hR, hCFR,
          not_lt.mp hML, not_lt.mp hMR, hMF⟩

private theorem rpow_le_self_of_le_one {u γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hγ : 1 ≤ γ) :
    u ^ γ ≤ u := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · have hγ0 : γ ≠ 0 := by linarith
    simp [Real.zero_rpow hγ0]
  · conv_rhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_ge hupos hu1 hγ

private theorem balancing_rpow_ineq {θ γ x y₁ y₂ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hγ : 1 ≤ γ) (h2θ : 2 * θ ^ γ ≤ θ) (hx0 : 0 ≤ x) (hxθ : x < θ)
    (_hy₁0 : 0 ≤ y₁) (hy₁ : y₁ ≤ 1 - θ) (_hy₂0 : 0 ≤ y₂) (hy₂ : y₂ ≤ 1 - θ)
    (hsum : x + y₁ + y₂ = 1) :
    2 * x ^ γ + y₁ ^ γ + y₂ ^ γ ≤ 1 := by
  have ha0 : 0 ≤ θ - x := by linarith
  have hb0 : 0 ≤ 1 - θ := by linarith
  have hy₁_lb : θ - x ≤ y₁ := by linarith
  have hy_sum : y₁ ^ γ + y₂ ^ γ ≤ (1 - θ) ^ γ + (θ - x) ^ γ := by
    rcases eq_or_lt_of_le (by linarith : θ - x ≤ 1 - θ) with heq_end | hab
    · have hy₁_eq : y₁ = 1 - θ := by linarith
      have hy₂_eq : y₂ = θ - x := by linarith
      rw [hy₁_eq, hy₂_eq]
    · have hden : 0 < (1 - θ) - (θ - x) := by linarith
      let t : ℝ := (y₁ - (θ - x)) / ((1 - θ) - (θ - x))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h1mt : 0 ≤ 1 - t := by linarith
      have hy₁_comb : t * (1 - θ) + (1 - t) * (θ - x) = y₁ := by
        have : t * ((1 - θ) - (θ - x)) = y₁ - (θ - x) := div_mul_cancel₀ _ hden.ne'
        linarith
      have hy₂_comb : (1 - t) * (1 - θ) + t * (θ - x) = y₂ := by linarith
      have hconv := convexOn_rpow hγ
      have hcy₁ : y₁ ^ γ ≤ t * (1 - θ) ^ γ + (1 - t) * (θ - x) ^ γ := by
        rw [← hy₁_comb]
        exact hconv.2 hb0 ha0 ht0 h1mt (by ring)
      have hcy₂ : y₂ ^ γ ≤ (1 - t) * (1 - θ) ^ γ + t * (θ - x) ^ γ := by
        rw [← hy₂_comb]
        exact hconv.2 hb0 ha0 h1mt ht0 (by ring)
      linarith
  let u : ℝ := x / θ
  have hu0 : 0 ≤ u := div_nonneg hx0 hθ0.le
  have hu1 : u ≤ 1 := (div_le_one hθ0).mpr hxθ.le
  have hx_eq : x = u * θ := (div_mul_cancel₀ x hθ0.ne').symm
  have hθx_eq : θ - x = (1 - u) * θ := by linarith
  have hu_pow : u ^ γ ≤ u := rpow_le_self_of_le_one hu0 hu1 hγ
  have h1mu_pow : (1 - u) ^ γ ≤ 1 - u :=
    rpow_le_self_of_le_one (by linarith) (by linarith) hγ
  have hθ_pow_nonneg : 0 ≤ θ ^ γ := Real.rpow_nonneg hθ0.le γ
  have hx_bound : x ^ γ ≤ u * θ ^ γ := by
    rw [hx_eq, Real.mul_rpow hu0 hθ0.le]
    exact mul_le_mul_of_nonneg_right hu_pow hθ_pow_nonneg
  have hθx_bound : (θ - x) ^ γ ≤ (1 - u) * θ ^ γ := by
    rw [hθx_eq, Real.mul_rpow (by linarith) hθ0.le]
    exact mul_le_mul_of_nonneg_right h1mu_pow hθ_pow_nonneg
  have h1mθ_bound : (1 - θ) ^ γ ≤ 1 - θ :=
    rpow_le_self_of_le_one hb0 (by linarith) hγ
  have hmid : 2 * x ^ γ + (θ - x) ^ γ ≤ 2 * θ ^ γ := by
    have : (1 + u) * θ ^ γ ≤ 2 * θ ^ γ :=
      mul_le_mul_of_nonneg_right (by linarith) hθ_pow_nonneg
    linarith
  linarith

private theorem rpow_add_le_add_rpow_of_one_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : 1 ≤ γ) :
    a ^ γ + b ^ γ ≤ (a + b) ^ γ := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    have hγ0 : γ ≠ 0 := by linarith
    simp [Real.zero_rpow hγ0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    let u := a / (a + b)
    let v := b / (a + b)
    have hu0 : 0 ≤ u := div_nonneg ha hpos.le
    have hu1 : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hv0 : 0 ≤ v := div_nonneg hb hpos.le
    have hv1 : v ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have ha_eq : a = u * (a + b) := (div_mul_cancel₀ a hpos.ne').symm
    have hb_eq : b = v * (a + b) := (div_mul_cancel₀ b hpos.ne').symm
    have hu_pow : u ^ γ ≤ u := rpow_le_self_of_le_one hu0 hu1 hγ
    have hv_pow : v ^ γ ≤ v := rpow_le_self_of_le_one hv0 hv1 hγ
    have huv : u + v = 1 := by
      dsimp only [u, v]
      rw [← add_div, div_self hpos.ne']
    have hnn : 0 ≤ (a + b) ^ γ := Real.rpow_nonneg hpos.le γ
    calc a ^ γ + b ^ γ
        = u ^ γ * (a + b) ^ γ + v ^ γ * (a + b) ^ γ := by
          rw [← Real.mul_rpow hu0 hpos.le, ← ha_eq, ← Real.mul_rpow hv0 hpos.le, ← hb_eq]
      _ = (u ^ γ + v ^ γ) * (a + b) ^ γ := by ring
      _ ≤ (u + v) * (a + b) ^ γ := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (a + b) ^ γ := by rw [huv, one_mul]

private theorem constantFree_one_le_leafSize {n : ℕ} {K : Formula signature n}
    (hcf : K.IsConstantFree) : 1 ≤ K.leafSize := by
  induction K with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => exact False.elim hcf
    | not =>
      simp only [Formula.leafSize_gate, Fin.sum_univ_one]
      exact ih 0 hcf
    | and =>
      have := ih 0 hcf.1
      simp only [Formula.leafSize_gate, Fin.sum_univ_two]
      omega
    | or =>
      have := ih 0 hcf.1
      simp only [Formula.leafSize_gate, Fin.sum_univ_two]
      omega

private theorem depthWith_binaryCost_eq_zero_of_leafSize_eq_one {n : ℕ} {K : Formula signature n}
    (hnnf : K.IsNNF) (hcf : K.IsConstantFree) (h1 : K.leafSize = 1) :
    K.depthWith binaryCost = 0 := by
  cases hnnf with
  | input _ => simp
  | not_input _ => simp [Formula.not, binaryCost]
  | const _ => exact False.elim hcf
  | @and A B _ _ =>
    exfalso
    have hcf' : A.IsConstantFree ∧ B.IsConstantFree := by
      simpa [Formula.IsConstantFree, Formula.and] using hcf
    have hpA := constantFree_one_le_leafSize hcf'.1
    have hpB := constantFree_one_le_leafSize hcf'.2
    simp only [Formula.leafSize_and] at h1
    omega
  | @or A B _ _ =>
    exfalso
    have hcf' : A.IsConstantFree ∧ B.IsConstantFree := by
      simpa [Formula.IsConstantFree, Formula.or] using hcf
    have hpA := constantFree_one_le_leafSize hcf'.1
    have hpB := constantFree_one_le_leafSize hcf'.2
    simp only [Formula.leafSize_or] at h1
    omega

private theorem balanced_formula_aux {n : ℕ} {α : ℝ} (hα : 0 < α) :
    let θ : ℝ := min (1 / 2) ((2 : ℝ) ^ (-(1 / α)))
    ∀ (s : ℕ) (F : Formula signature n), F.leafSize ≤ s →
      ∃ F' : Formula signature n,
        (∀ x, F'.eval interpretation x = F.eval interpretation x) ∧
        (F'.leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ (1 + α) ∧
        (F'.depthWith binaryCost : ℝ) ≤
          if F.leafSize ≤ 1 then 0 else 3 * (1 + Real.logb 2 F.leafSize / θ) := by
  intro θ s
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθpow : θ ≤ (2 : ℝ) ^ (-(1 / α)) := min_le_right _ _
  have hγ1 : 1 ≤ 1 + α := by linarith
  have h2θ : 2 * θ ^ (1 + α) ≤ θ := by
    have hθα : θ ^ α ≤ 1 / 2 := by
      calc θ ^ α
          ≤ ((2 : ℝ) ^ (-(1 / α))) ^ α := Real.rpow_le_rpow hθ0.le hθpow hα.le
        _ = (2 : ℝ) ^ (-(1 / α) * α) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-1 : ℝ) := by congr 1; field_simp [hα.ne']
        _ = 1 / 2 := by norm_num
    calc 2 * θ ^ (1 + α)
        = 2 * (θ ^ (1 : ℝ) * θ ^ α) := by rw [Real.rpow_add hθ0]
      _ = 2 * θ ^ α * θ := by rw [Real.rpow_one]; ring
      _ ≤ 2 * (1 / 2) * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0.le
      _ = θ := by ring
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro F hFs
    let H0 := F.restrict BitString.PartialAssignment.empty
    have hH0_eval : ∀ x, H0.eval interpretation x = F.eval interpretation x := fun x => by
      simp [H0]
    have hH0_leaf : H0.leafSize ≤ F.leafSize := by
      simpa only [BitString.PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
        Formula.leafSize_restrict_le BitString.PartialAssignment.empty F
    rcases Formula.restrict_eq_const_or_isSimplified
        BitString.PartialAssignment.empty F with ⟨b, hb⟩ | hsimp
    · refine ⟨.const b, fun x => by simpa [H0, hb] using hH0_eval x, ?_, ?_⟩
      · simp only [Formula.leafSize_const, Nat.cast_zero]; positivity
      · have hc0 : ((Formula.const b : Formula signature n).depthWith binaryCost : ℝ) = 0 := by
          simp [Formula.const, binaryCost]
        rw [hc0]
        split_ifs with h1
        · exact le_rfl
        · have hlog0 : 0 ≤ Real.logb 2 (F.leafSize : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ F.leafSize))
          positivity
    · let H := H0.nnf false
      have hH_eval : ∀ x, H.eval interpretation x = F.eval interpretation x := fun x => by
        simpa [H] using hH0_eval x
      have hH_leaf : H.leafSize ≤ F.leafSize := by simpa [H] using hH0_leaf
      have hH_nnf : H.IsNNF := H0.isNNF_nnf false
      have hH_cf : H.IsConstantFree := hsimp.isConstantFree.nnf false
      have hH_pos : 1 ≤ H.leafSize := by simpa [H] using hsimp.one_le_leafSize
      by_cases hH1 : H.leafSize ≤ 1
      · have hH_eq1 : H.leafSize = 1 := by omega
        have hdepth0 : H.depthWith binaryCost = 0 :=
          depthWith_binaryCost_eq_zero_of_leafSize_eq_one hH_nnf hH_cf hH_eq1
        refine ⟨H, hH_eval, ?_, ?_⟩
        · rw [hH_eq1, Nat.cast_one]
          exact Real.one_le_rpow (by exact_mod_cast hH_pos.trans hH_leaf) (by positivity)
        · rw [hdepth0, Nat.cast_zero]
          split_ifs with hF1
          · exact le_rfl
          · have hlog0 : 0 ≤ Real.logb 2 (F.leafSize : ℝ) :=
              Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ F.leafSize))
            positivity
      · set m := H.leafSize
        have hm2 : 2 ≤ m := by omega
        let M : ℕ := Nat.floor ((1 - θ) * (m : ℝ))
        have hM_real_ge1 : 1 ≤ (1 - θ) * (m : ℝ) := by
          have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          nlinarith
        have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hM_real_ge1)
        have hM_lt_real : (1 - θ) * (m : ℝ) < (m : ℝ) := by
          have hm_pos : (0 : ℝ) < m := by positivity
          nlinarith
        have hMm : M < m := (Nat.floor_lt (by positivity)).mpr hM_lt_real
        obtain ⟨C, G₁, G₂, isAnd, hplug, _, _, _, _, hG₁M, hG₂M, _⟩ :=
          exists_monoCtx_split hH_nnf hH_cf hM1 hMm
        have hm_le_s : m ≤ s := hH_leaf.trans hFs
        have hG₁_lt_s : G₁.leafSize < s := lt_of_le_of_lt hG₁M (lt_of_lt_of_le hMm hm_le_s)
        have hG₂_lt_s : G₂.leafSize < s := lt_of_le_of_lt hG₂M (lt_of_lt_of_le hMm hm_le_s)
        obtain ⟨G₁', hG₁'eval, hG₁'size, hG₁'depth⟩ := ih G₁.leafSize hG₁_lt_s G₁ le_rfl
        obtain ⟨G₂', hG₂'eval, hG₂'size, hG₂'depth⟩ := ih G₂.leafSize hG₂_lt_s G₂ le_rfl
        let P' : Formula signature n := if isAnd then G₁'.and G₂' else G₁'.or G₂'
        have hP'_eval : ∀ x, P'.eval interpretation x =
            (if isAnd then G₁.and G₂ else G₁.or G₂).eval interpretation x := fun x => by
          cases isAnd <;> simp [P', hG₁'eval x, hG₂'eval x]
        have hP'_leaf : P'.leafSize = G₁'.leafSize + G₂'.leafSize := by
          cases isAnd <;> simp [P']
        have hP'_depth : P'.depthWith binaryCost =
            max (G₁'.depthWith binaryCost) (G₂'.depthWith binaryCost) + 1 := by
          cases isAnd <;> simp [P']
        have hsub_depth : ∀ {k : ℕ} {d : ℝ},
            (k : ℝ) ≤ (1 - θ) * (m : ℝ) →
            d ≤ (if k ≤ 1 then 0 else 3 * (1 + Real.logb 2 k / θ)) →
            d ≤ 3 * (Real.logb 2 m / θ) := by
          intro k d hk_le hd
          have hm_pos : (0 : ℝ) < m := by positivity
          have hlogm_pos : 0 ≤ Real.logb 2 m :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
          split_ifs at hd with hk1
          · exact hd.trans (by positivity)
          · have hk_pos : (0 : ℝ) < k := by
              have : 2 ≤ k := by omega
              positivity
            have h1mθ_pos : 0 < 1 - θ := by linarith
            have hlog_1mθ : Real.logb 2 (1 - θ) ≤ -θ := by
              rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
              have hln1 : Real.log (1 - θ) ≤ -θ := by
                have := Real.add_one_le_exp (-θ)
                have hexp := Real.log_le_log h1mθ_pos (by linarith : 1 - θ ≤ Real.exp (-θ))
                rwa [Real.log_exp] at hexp
              have hlog2_lt1 : Real.log 2 ≤ 1 := by
                have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                simpa using Real.log_le_log (by norm_num) h2le
              nlinarith
            have hlog_k : Real.logb 2 k ≤ Real.logb 2 m - θ := by
              calc Real.logb 2 k
                  ≤ Real.logb 2 ((1 - θ) * m) :=
                    Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le
                _ = Real.logb 2 (1 - θ) + Real.logb 2 m :=
                    Real.logb_mul h1mθ_pos.ne' hm_pos.ne'
                _ ≤ Real.logb 2 m - θ := by linarith
            have hdiv : 1 + Real.logb 2 k / θ ≤ Real.logb 2 m / θ := by
              rw [le_div_iff₀ hθ0, add_mul, div_mul_cancel₀ _ hθ0.ne']
              linarith
            linarith
        have hweight_sum : C.weight + (G₁.leafSize + G₂.leafSize) = m := by
          have hplug_leaf := congrArg Formula.leafSize hplug
          rw [C.leafSize_plug] at hplug_leaf
          cases isAnd <;> simp only [↓reduceIte, Bool.false_eq_true, Formula.leafSize_and,
            Formula.leafSize_or] at hplug_leaf <;> omega
        have hP_gt_real : (1 - θ) * (m : ℝ) < (G₁.leafSize : ℝ) + G₂.leafSize := by
          by_contra hle
          push Not at hle
          have : G₁.leafSize + G₂.leafSize ≤ M := Nat.le_floor (by exact_mod_cast hle)
          omega
        have hc_lt_θm : (C.weight : ℝ) < θ * (m : ℝ) := by
          have hsum_real : (C.weight : ℝ) + ((G₁.leafSize : ℝ) + G₂.leafSize) = m := by
            exact_mod_cast hweight_sum
          linarith
        by_cases hc0 : C.weight = 0
        · have hChole : C = .hole := by
            cases C with
            | hole => rfl
            | andLeft C' R =>
              exfalso
              have hRcf : R.IsConstantFree := by rw [← hplug] at hH_cf; exact hH_cf.2
              have := constantFree_one_le_leafSize hRcf
              simp only [MonoCtx.weight] at hc0; omega
            | andRight L C' =>
              exfalso
              have hLcf : L.IsConstantFree := by rw [← hplug] at hH_cf; exact hH_cf.1
              have := constantFree_one_le_leafSize hLcf
              simp only [MonoCtx.weight] at hc0; omega
            | orLeft C' R =>
              exfalso
              have hRcf : R.IsConstantFree := by rw [← hplug] at hH_cf; exact hH_cf.2
              have := constantFree_one_le_leafSize hRcf
              simp only [MonoCtx.weight] at hc0; omega
            | orRight L C' =>
              exfalso
              have hLcf : L.IsConstantFree := by rw [← hplug] at hH_cf; exact hH_cf.1
              have := constantFree_one_le_leafSize hLcf
              simp only [MonoCtx.weight] at hc0; omega
          refine ⟨P', fun x => ?_, ?_, ?_⟩
          · rw [hP'_eval, ← hH_eval, ← hplug, hChole, MonoCtx.plug]
          · rw [hP'_leaf, Nat.cast_add]
            have hm_eq : (G₁.leafSize : ℝ) + G₂.leafSize = m := by
              have : G₁.leafSize + G₂.leafSize = m := by omega
              exact_mod_cast this
            calc (G₁'.leafSize : ℝ) + G₂'.leafSize
                ≤ (G₁.leafSize : ℝ) ^ (1 + α) + (G₂.leafSize : ℝ) ^ (1 + α) :=
                  add_le_add hG₁'size hG₂'size
              _ ≤ ((G₁.leafSize : ℝ) + G₂.leafSize) ^ (1 + α) :=
                  rpow_add_le_add_rpow_of_one_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hγ1
              _ = (m : ℝ) ^ (1 + α) := by rw [hm_eq]
              _ ≤ (F.leafSize : ℝ) ^ (1 + α) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hH_leaf) (by positivity)
          · have hd1 := hsub_depth
              ((Nat.cast_le.mpr hG₁M).trans (Nat.floor_le (by positivity))) hG₁'depth
            have hd2 := hsub_depth
              ((Nat.cast_le.mpr hG₂M).trans (Nat.floor_le (by positivity))) hG₂'depth
            have hF1 : ¬ F.leafSize ≤ 1 := by omega
            simp only [hF1, ↓reduceIte]
            rw [hP'_depth, Nat.cast_add, Nat.cast_max, Nat.cast_one]
            have hmax : max (G₁'.depthWith binaryCost : ℝ) (G₂'.depthWith binaryCost : ℝ) ≤
                3 * (Real.logb 2 m / θ) := max_le hd1 hd2
            have hlog_le : Real.logb 2 m ≤ Real.logb 2 F.leafSize :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hH_leaf)
            have hdiv_le : Real.logb 2 m / θ ≤ Real.logb 2 F.leafSize / θ :=
              div_le_div_of_nonneg_right hlog_le hθ0.le
            linarith
        · have hc_lt_1mθ : (C.weight : ℝ) ≤ (1 - θ) * (m : ℝ) := by
            have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have : θ ≤ 1 - θ := by linarith
            exact hc_lt_θm.le.trans (mul_le_mul_of_nonneg_right this hm_pos)
          have hc_lt_s : C.weight < s := by
            have : (C.weight : ℝ) < m := by
              have hm_pos : (0 : ℝ) < m := by positivity
              nlinarith
            exact lt_of_lt_of_le (by exact_mod_cast this) hm_le_s
          let C₀ := C.plug (.const false)
          let C₁ := C.plug (.const true)
          have hC₀_leaf : C₀.leafSize = C.weight := by simp [C₀, MonoCtx.leafSize_plug]
          have hC₁_leaf : C₁.leafSize = C.weight := by simp [C₁, MonoCtx.leafSize_plug]
          obtain ⟨C₀', hC₀'eval, hC₀'size, hC₀'depth⟩ := ih C.weight hc_lt_s C₀ hC₀_leaf.le
          obtain ⟨C₁', hC₁'eval, hC₁'size, hC₁'depth⟩ := ih C.weight hc_lt_s C₁ hC₁_leaf.le
          let F' : Formula signature n := C₀'.or (C₁'.and P')
          refine ⟨F', fun x => ?_, ?_, ?_⟩
          · rw [← hH_eval, ← hplug, C.eval_decomp]
            simp [F', hC₀'eval x, hC₁'eval x, hP'_eval x, C₀, C₁]
          · simp only [F', Formula.leafSize_or, Formula.leafSize_and, hP'_leaf, Nat.cast_add]
            rw [hC₀_leaf] at hC₀'size
            rw [hC₁_leaf] at hC₁'size
            have hm_pos : (0 : ℝ) < m := by positivity
            let x : ℝ := (C.weight : ℝ) / m
            let y₁ : ℝ := (G₁.leafSize : ℝ) / m
            let y₂ : ℝ := (G₂.leafSize : ℝ) / m
            have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hm_pos.le
            have hxθ : x < θ := (div_lt_iff₀ hm_pos).mpr hc_lt_θm
            have hy₁0 : 0 ≤ y₁ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
            have hy₁_le : y₁ ≤ 1 - θ := (div_le_iff₀ hm_pos).mpr
              ((Nat.cast_le.mpr hG₁M).trans (Nat.floor_le (by positivity)))
            have hy₂0 : 0 ≤ y₂ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
            have hy₂_le : y₂ ≤ 1 - θ := (div_le_iff₀ hm_pos).mpr
              ((Nat.cast_le.mpr hG₂M).trans (Nat.floor_le (by positivity)))
            have hsum1 : x + y₁ + y₂ = 1 := by
              dsimp only [x, y₁, y₂]
              rw [← add_div, ← add_div, div_eq_one_iff_eq hm_pos.ne']
              have : C.weight + G₁.leafSize + G₂.leafSize = m := by omega
              exact_mod_cast this
            have hineq := balancing_rpow_ineq hθ0 hθhalf hγ1 h2θ hx0 hxθ hy₁0 hy₁_le
              hy₂0 hy₂_le hsum1
            have hscale : ∀ u : ℕ, (u : ℝ) ^ (1 + α) =
              ((u : ℝ) / m) ^ (1 + α) * (m : ℝ) ^ (1 + α) := fun u => by
              rw [← Real.mul_rpow (div_nonneg (Nat.cast_nonneg u) hm_pos.le) hm_pos.le,
                div_mul_cancel₀ _ hm_pos.ne']
            calc (C₀'.leafSize : ℝ) + ((C₁'.leafSize : ℝ) + ((G₁'.leafSize : ℝ) + G₂'.leafSize))
                ≤ (C.weight : ℝ) ^ (1 + α) + ((C.weight : ℝ) ^ (1 + α) +
                    ((G₁.leafSize : ℝ) ^ (1 + α) + (G₂.leafSize : ℝ) ^ (1 + α))) := by
                  linarith [hC₀'size, hC₁'size, hG₁'size, hG₂'size]
              _ = (2 * x ^ (1 + α) + y₁ ^ (1 + α) + y₂ ^ (1 + α)) * (m : ℝ) ^ (1 + α) := by
                  rw [hscale C.weight, hscale G₁.leafSize, hscale G₂.leafSize]; ring
              _ ≤ 1 * (m : ℝ) ^ (1 + α) :=
                  mul_le_mul_of_nonneg_right hineq (Real.rpow_nonneg hm_pos.le _)
              _ = (m : ℝ) ^ (1 + α) := one_mul _
              _ ≤ (F.leafSize : ℝ) ^ (1 + α) :=
                  Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hH_leaf) (by positivity)
          · rw [hC₀_leaf] at hC₀'depth
            rw [hC₁_leaf] at hC₁'depth
            have hdC₀ := hsub_depth hc_lt_1mθ hC₀'depth
            have hdC₁ := hsub_depth hc_lt_1mθ hC₁'depth
            have hdG₁ := hsub_depth
              ((Nat.cast_le.mpr hG₁M).trans (Nat.floor_le (by positivity))) hG₁'depth
            have hdG₂ := hsub_depth
              ((Nat.cast_le.mpr hG₂M).trans (Nat.floor_le (by positivity))) hG₂'depth
            have hF1 : ¬ F.leafSize ≤ 1 := by omega
            simp only [hF1, ↓reduceIte]
            have hF'_depth : F'.depthWith binaryCost ≤
                max (C₀'.depthWith binaryCost)
                  (max (C₁'.depthWith binaryCost)
                    (max (G₁'.depthWith binaryCost) (G₂'.depthWith binaryCost) + 1) + 1) + 1 := by
              simp [F', hP'_depth]
            have hF'_real : (F'.depthWith binaryCost : ℝ) ≤
                3 * (Real.logb 2 m / θ) + 3 := by
              have hcast : (F'.depthWith binaryCost : ℝ) ≤
                  max (C₀'.depthWith binaryCost : ℝ)
                    (max (C₁'.depthWith binaryCost : ℝ)
                      (max (G₁'.depthWith binaryCost : ℝ) (G₂'.depthWith binaryCost : ℝ) + 1) + 1) +
                        1 := by exact_mod_cast hF'_depth
              have hm1 : max (G₁'.depthWith binaryCost : ℝ) (G₂'.depthWith binaryCost : ℝ) ≤
                  3 * (Real.logb 2 m / θ) := max_le hdG₁ hdG₂
              have hm2' : max (C₁'.depthWith binaryCost : ℝ)
                  (max (G₁'.depthWith binaryCost : ℝ) (G₂'.depthWith binaryCost : ℝ) + 1) ≤
                  3 * (Real.logb 2 m / θ) + 1 := max_le (by linarith) (by linarith)
              have hm3 : max (C₀'.depthWith binaryCost : ℝ)
                  (max (C₁'.depthWith binaryCost : ℝ)
                    (max (G₁'.depthWith binaryCost : ℝ) (G₂'.depthWith binaryCost : ℝ) + 1) + 1) ≤
                  3 * (Real.logb 2 m / θ) + 2 := max_le (by linarith) (by linarith)
              linarith
            have hlog_le : Real.logb 2 m ≤ Real.logb 2 F.leafSize :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hH_leaf)
            have hdiv_le : Real.logb 2 m / θ ≤ Real.logb 2 F.leafSize / θ :=
              div_le_div_of_nonneg_right hlog_le hθ0.le
            linarith

/-- For every `s : ℕ`, `α > 0`, and De Morgan formula `F` of leaf size `s`, there exists an
equivalent De Morgan formula `F'` with binary-gate depth at most `9 * 2 ^ (1 / α) * log₂ s` and
leaf size at most `s ^ (1 + α)`. -/
theorem exists_balanced_formula_rpow {n : ℕ} (s : ℕ) {α : ℝ} (hα : 0 < α)
    (F : Formula signature n) (hs : F.leafSize = s) :
    ∃ F' : Formula signature n,
      (∀ x, F'.eval interpretation x = F.eval interpretation x) ∧
      (F'.depthWith binaryCost : ℝ) ≤ 9 * (2 : ℝ) ^ (1 / α) * Real.logb 2 s ∧
      (F'.leafSize : ℝ) ≤ (s : ℝ) ^ (1 + α) := by
  obtain ⟨F', heval, hsize, hdepth⟩ := balanced_formula_aux hα s F hs.le
  rw [hs] at hsize hdepth
  refine ⟨F', heval, ?_, hsize⟩
  split_ifs at hdepth with hs1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with rfl | rfl
    · simp only [Nat.cast_zero, Real.logb_zero, mul_zero] at hdepth ⊢; exact hdepth
    · simp only [Nat.cast_one, Real.logb_one, mul_zero] at hdepth ⊢; exact hdepth
  · have hs2 : 2 ≤ s := by omega
    have hlog_ge1 : 1 ≤ Real.logb 2 (s : ℝ) := by
      have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (s : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs2)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    let θ : ℝ := min (1 / 2) ((2 : ℝ) ^ (-(1 / α)))
    have h2pow_gt1 : 1 ≤ (2 : ℝ) ^ (1 / α) := Real.one_le_rpow (by norm_num) (by positivity)
    have hinv_θ : 1 / θ ≤ 2 * (2 : ℝ) ^ (1 / α) := by
      dsimp only [θ]
      rcases le_total (1 / 2 : ℝ) ((2 : ℝ) ^ (-(1 / α))) with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle, one_div, Real.rpow_neg (by norm_num), inv_inv]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / α) := by positivity
        linarith
    have hdiv_le : Real.logb 2 s / θ ≤ 2 * (2 : ℝ) ^ (1 / α) * Real.logb 2 s := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv_θ (by linarith)
    have h1_le : 1 ≤ (2 : ℝ) ^ (1 / α) * Real.logb 2 s := by nlinarith
    calc (F'.depthWith binaryCost : ℝ)
        ≤ 3 * (1 + Real.logb 2 s / θ) := hdepth
      _ ≤ 3 * ((2 : ℝ) ^ (1 / α) * Real.logb 2 s + 2 * (2 : ℝ) ^ (1 / α) * Real.logb 2 s) := by
          linarith
      _ = 9 * (2 : ℝ) ^ (1 / α) * Real.logb 2 s := by ring

/-- Uniform-constant size-depth balancing theorem for De Morgan formulas over arbitrary `α > 0`. -/
theorem exists_balanced_formula_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (n s : ℕ) (α : ℝ), 0 < α → ∀ F : Formula signature n, F.leafSize = s →
      ∃ F' : Formula signature n,
        (∀ x, F'.eval interpretation x = F.eval interpretation x) ∧
        (F'.depthWith binaryCost : ℝ) ≤ C * (2 : ℝ) ^ (1 / α) * Real.logb 2 s ∧
        (F'.leafSize : ℝ) ≤ (s : ℝ) ^ (1 + α) :=
  ⟨9, by norm_num, fun _ s _ hα F hs => exists_balanced_formula_rpow s hα F hs⟩

end CslibFrontier.Circuits.Boolean
