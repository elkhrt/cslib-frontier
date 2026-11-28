module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expectation and Conditional Variance on Finite PMFs

Finite-`PMF` expectation, variance, and expected conditional variance, together with the law of
total variance, data-processing monotonicity under coarser observations, additivity under
conditional independence, signed rounded-square discretization with bounded variance loss, and
a maximum a posteriori (MAP) Boolean predictor error bound.

## Main definitions

* `CslibFrontier.Probability.PMF.sign`: maps `Bool` to `{±1} ⊆ ℝ` (`true ↦ 1`, `false ↦ -1`).
* `CslibFrontier.Probability.PMF.pmfExpect`, `pmfVar`: expectation and variance under a finite
  `PMF`.
* `CslibFrontier.Probability.PMF.condVar`, `condVarMap`: expected conditional variance
  `E_B[Var_A[f(B, A) | B]]`.
* `CslibFrontier.Probability.PMF.signRoundSq`: signed rounded-square discretization encoding the
  sign and `δ`-quantized square of a bounded real value.
* `CslibFrontier.Probability.PMF.mapBoolGuess`: maximum a posteriori `Bool` predictor.

## Main results

* `CslibFrontier.Probability.PMF.condVar_eq_sub`, `condVar_le_var`: variance decomposition
  `E_B[Var_A[f | B]] = E[f²] - E_B[E_A[f | B]²] ≤ Var[f]`.
* `CslibFrontier.Probability.PMF.condVarMap_le_of_comp`: conditioning on a finer observation does
  not increase expected conditional variance.
* `CslibFrontier.Probability.PMF.condVarMap_add_of_condIndep`: conditional variance of a sum of
  conditionally independent random variables equals the sum of their conditional variances.
* `CslibFrontier.Probability.PMF.condVarMap_signRoundSq_le`: revealing the sign and `δ`-rounded
  square of the conditional expectation incurs at most `δ` additive variance loss.
* `CslibFrontier.Probability.PMF.two_mul_mapBoolGuess_error_le_condVar`: twice the error
  probability of the MAP Boolean predictor is at most the expected conditional variance of
  `sign ∘ target`.
-/

public section

namespace CslibFrontier.Probability.PMF

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Maps `Bool` to `{-1, 1} ⊆ ℝ`, sending `true` to `1` and `false` to `-1`. -/
@[expose] def sign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl

@[simp] theorem sign_false : sign false = -1 := rfl

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

theorem sign_mul_sign (a b : Bool) : sign a * sign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [sign]

/-- Expectation of a real-valued function under a finite `PMF`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

/-- Variance of a real-valued function under a finite `PMF`. -/
noncomputable def pmfVar {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  pmfExpect p (fun a ↦ (f a - pmfExpect p f) ^ 2)

/-- Expected conditional variance `E_B[Var_A[f(B, A) | B]]` of a joint distribution on `β × α`. -/
noncomputable def condVar {β α : Type*} [Fintype β] [Fintype α]
    (joint : PMF (β × α)) (f : β × α → ℝ) : ℝ :=
  ∑ b, ((joint.map Prod.fst) b).toReal * pmfVar (conditionalSnd joint b) (fun a ↦ f (b, a))

section ExpectVar

variable {α β γ Ω : Type*}

theorem pmfExpect_eq_sum [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ a, (p a).toReal * f a := by
  rw [pmfExpect]

@[simp] theorem pmfExpect_const [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  rw [pmfExpect, ← Finset.sum_mul, sum_toReal, one_mul]

theorem pmfExpect_add [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a ↦ f a + g a) = pmfExpect p f + pmfExpect p g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

theorem pmfExpect_sub [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a ↦ f a - g a) = pmfExpect p f - pmfExpect p g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

theorem pmfExpect_const_mul [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun a ↦ c * f a) = c * pmfExpect p f := by
  simp only [pmfExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem pmfExpect_congr_on_support [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : pmfExpect p f = pmfExpect p g := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

theorem pmfExpect_nonneg [Fintype α] (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExpect p f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf a)

theorem pmfExpect_mono [Fintype α] (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    pmfExpect p f ≤ pmfExpect p g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem pmfExpect_mono_on_support [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : pmfExpect p f ≤ pmfExpect p g := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ((PMF.mem_support_iff p a).mpr ha)) ENNReal.toReal_nonneg

theorem pmfExpect_map [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (p.map g) f = pmfExpect p (fun a ↦ f (g a)) :=
  sum_map_mul p g f

theorem pmfExpect_bind [Fintype α] [Fintype β] (p : PMF α) (k : α → PMF β) (f : β → ℝ) :
    pmfExpect (p.bind k) f = ∑ a, (p a).toReal * pmfExpect (k a) f :=
  sum_bind_mul p k f

theorem pmfExpect_eq_sum_conditionalSnd [Fintype β] [Fintype α]
    (joint : PMF (β × α)) (f : β × α → ℝ) :
    pmfExpect joint f =
      ∑ b, ((joint.map Prod.fst) b).toReal *
        pmfExpect (conditionalSnd joint b) (fun a ↦ f (b, a)) := by
  rw [pmfExpect, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmfExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

theorem pmfVar_nonneg [Fintype α] (p : PMF α) (f : α → ℝ) : 0 ≤ pmfVar p f :=
  pmfExpect_nonneg p fun _ ↦ sq_nonneg _

theorem pmfVar_eq_sub [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f = pmfExpect p (fun a ↦ (f a) ^ 2) - (pmfExpect p f) ^ 2 := by
  set m := pmfExpect p f
  have h : (fun a ↦ (f a - m) ^ 2) = fun a ↦ (f a) ^ 2 - 2 * m * f a + m ^ 2 := by
    funext a; ring
  rw [pmfVar, h, pmfExpect_add, pmfExpect_sub, pmfExpect_const_mul, pmfExpect_const]
  ring

theorem sq_pmfExpect_le_pmfExpect_sq [Fintype α] (p : PMF α) (f : α → ℝ) :
    (pmfExpect p f) ^ 2 ≤ pmfExpect p (fun a ↦ (f a) ^ 2) := by
  linarith [pmfVar_nonneg p f, pmfVar_eq_sub p f]

theorem pmfExpect_mul_sq_le [Fintype α] (p : PMF α) (f g : α → ℝ) :
    (pmfExpect p (fun a ↦ f a * g a)) ^ 2 ≤
      pmfExpect p (fun a ↦ (f a) ^ 2) * pmfExpect p (fun a ↦ (g a) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a ↦ Real.sqrt (p a).toReal * f a) (fun a ↦ Real.sqrt (p a).toReal * g a)
  have h1 : ∑ a, (Real.sqrt (p a).toReal * f a) * (Real.sqrt (p a).toReal * g a) =
      pmfExpect p (fun a ↦ f a * g a) := by
    rw [pmfExpect]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hp : Real.sqrt (p a).toReal * Real.sqrt (p a).toReal = (p a).toReal :=
      Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc Real.sqrt (p a).toReal * f a * (Real.sqrt (p a).toReal * g a)
        = (Real.sqrt (p a).toReal * Real.sqrt (p a).toReal) * (f a * g a) := by ring
      _ = (p a).toReal * (f a * g a) := by rw [hp]
  have h2 : ∑ a, (Real.sqrt (p a).toReal * f a) ^ 2 = pmfExpect p (fun a ↦ (f a) ^ 2) := by
    rw [pmfExpect]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have h3 : ∑ a, (Real.sqrt (p a).toReal * g a) ^ 2 = pmfExpect p (fun a ↦ (g a) ^ 2) := by
    rw [pmfExpect]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [h1, h2, h3] at hcs
  exact hcs

theorem pmfVar_congr_on_support [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : pmfVar p f = pmfVar p g := by
  rw [pmfVar_eq_sub, pmfVar_eq_sub, pmfExpect_congr_on_support p h,
    pmfExpect_congr_on_support p fun a ha ↦ by rw [h a ha]]

theorem pmfVar_map [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfVar (p.map g) f = pmfVar p (fun a ↦ f (g a)) := by
  rw [pmfVar_eq_sub, pmfVar_eq_sub, pmfExpect_map, pmfExpect_map]

theorem pmfVar_add_of_indep [Fintype α] [Fintype β] (p : PMF α) (q : PMF β)
    (u : α → ℝ) (v : β → ℝ) :
    pmfVar (p.bind fun a ↦ q.map (a, ·)) (fun ab ↦ u ab.1 + v ab.2) =
      pmfVar p u + pmfVar q v := by
  set joint := p.bind fun a ↦ q.map (a, ·)
  have hjoint (a : α) (b : β) : (joint (a, b)).toReal = (p a).toReal * (q b).toReal := by
    rw [show joint (a, b) = p a * q b from bind_map_prodMk_apply p (fun _ ↦ q) (a, b),
      ENNReal.toReal_mul]
  have hprod (φ : α → ℝ) (ψ : β → ℝ) :
      pmfExpect joint (fun ab ↦ φ ab.1 * ψ ab.2) = pmfExpect p φ * pmfExpect q ψ := by
    rw [pmfExpect, Fintype.sum_prod_type]
    simp_rw [hjoint, pmfExpect]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hu : pmfExpect joint (fun ab ↦ u ab.1) = pmfExpect p u := by
    simpa [pmfExpect_const] using hprod u (fun _ ↦ 1)
  have hv : pmfExpect joint (fun ab ↦ v ab.2) = pmfExpect q v := by
    simpa [pmfExpect_const] using hprod (fun _ ↦ 1) v
  have hu2 : pmfExpect joint (fun ab ↦ (u ab.1) ^ 2) = pmfExpect p (fun a ↦ (u a) ^ 2) := by
    simpa [pmfExpect_const] using hprod (fun a ↦ (u a) ^ 2) (fun _ ↦ 1)
  have hv2 : pmfExpect joint (fun ab ↦ (v ab.2) ^ 2) = pmfExpect q (fun b ↦ (v b) ^ 2) := by
    simpa [pmfExpect_const] using hprod (fun _ ↦ 1) (fun b ↦ (v b) ^ 2)
  have huv : pmfExpect joint (fun ab ↦ u ab.1 * v ab.2) = pmfExpect p u * pmfExpect q v :=
    hprod u v
  have hsq : (fun ab : α × β ↦ (u ab.1 + v ab.2) ^ 2) =
      fun ab ↦ (u ab.1) ^ 2 + 2 * (u ab.1 * v ab.2) + (v ab.2) ^ 2 := by
    funext ab; ring
  rw [pmfVar_eq_sub, pmfVar_eq_sub, pmfVar_eq_sub, hsq, pmfExpect_add, pmfExpect_add,
    pmfExpect_const_mul, pmfExpect_add, hu, hv, hu2, hv2, huv]
  ring

/-- Conditional variance decomposition:
`E_B[Var_A[f(B, A) | B]] = E[f(B, A)^2] - E_B[E_A[f(B, A) | B]^2]`. -/
theorem condVar_eq_sub [Fintype β] [Fintype α] (joint : PMF (β × α)) (f : β × α → ℝ) :
    condVar joint f =
      pmfExpect joint (fun p ↦ (f p) ^ 2) -
        ∑ b, ((joint.map Prod.fst) b).toReal *
          (pmfExpect (conditionalSnd joint b) (fun a ↦ f (b, a))) ^ 2 := by
  rw [condVar, pmfExpect_eq_sum_conditionalSnd joint (fun p ↦ (f p) ^ 2),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmfVar_eq_sub, mul_sub]

theorem condVar_nonneg [Fintype β] [Fintype α] (joint : PMF (β × α)) (f : β × α → ℝ) :
    0 ≤ condVar joint f :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfVar_nonneg _ _)

/-- Law of total variance inequality: `E_B[Var_A[f(B, A) | B]] ≤ Var[f(B, A)]`. -/
theorem condVar_le_var [Fintype β] [Fintype α] (joint : PMF (β × α)) (f : β × α → ℝ) :
    condVar joint f ≤ pmfVar joint f := by
  rw [condVar_eq_sub, pmfVar_eq_sub]
  have hcs := sq_pmfExpect_le_pmfExpect_sq (joint.map Prod.fst)
    (fun b ↦ pmfExpect (conditionalSnd joint b) (fun a ↦ f (b, a)))
  have hexp : pmfExpect (joint.map Prod.fst)
      (fun b ↦ pmfExpect (conditionalSnd joint b) (fun a ↦ f (b, a))) = pmfExpect joint f :=
    (pmfExpect_eq_sum_conditionalSnd joint f).symm
  rw [hexp] at hcs
  conv_rhs at hcs => rw [pmfExpect_eq_sum]
  linarith

/-- Expected conditional variance of `g : Ω → ℝ` given an observation `obs : Ω → β`. -/
noncomputable def condVarMap [Fintype Ω] [Fintype β] (ν : PMF Ω) (obs : Ω → β) (g : Ω → ℝ) : ℝ :=
  condVar (ν.map fun ω ↦ (obs ω, ω)) (fun p ↦ g p.2)

theorem condVarMap_nonneg [Fintype Ω] [Fintype β] (ν : PMF Ω) (obs : Ω → β) (g : Ω → ℝ) :
    0 ≤ condVarMap ν obs g :=
  condVar_nonneg _ _

theorem condVarMap_eq_sub [Fintype Ω] [Fintype β] (ν : PMF Ω) (obs : Ω → β) (g : Ω → ℝ) :
    condVarMap ν obs g =
      pmfExpect ν (fun ω ↦ (g ω) ^ 2) -
        ∑ b, ((ν.map obs) b).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b) g) ^ 2 := by
  rw [condVarMap, condVar_eq_sub, pmfExpect_map, map_fst_map_prodMk]

theorem condVarMap_le_var [Fintype Ω] [Fintype β] (ν : PMF Ω) (obs : Ω → β) (g : Ω → ℝ) :
    condVarMap ν obs g ≤ pmfVar ν g := by
  have h := condVar_le_var (ν.map fun ω ↦ (obs ω, ω)) (fun p ↦ g p.2)
  rwa [pmfVar_map] at h

/-- Tower property for finite-PMF conditional expectation along a coarse observation
`k ∘ obs₁ = obs₂`. -/
theorem sum_fiber_conditionalSnd_expect [Fintype Ω] [Fintype β] [DecidableEq γ]
    (ν : PMF Ω) (obs₁ : Ω → β) (obs₂ : Ω → γ) (k : β → γ)
    (hk : ∀ ω ∈ ν.support, obs₂ ω = k (obs₁ ω)) (g : Ω → ℝ) (c : γ) :
    ∑ b with k b = c, ((ν.map obs₁) b).toReal *
        pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g =
      ((ν.map obs₂) c).toReal *
        pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₂ ω, ω)) c) g := by
  classical
  have hterm (b : β) :
      ((ν.map obs₁) b).toReal *
        pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g =
      ∑ ω, if obs₁ ω = b then (ν ω).toReal * g ω else 0 := by
    rw [pmfExpect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hb : (ν.map obs₁) b = 0
    · have hω : obs₁ ω = b → ν ω = 0 := fun heq ↦
        le_antisymm (hb ▸ heq ▸ le_map_apply ν obs₁ ω) bot_le
      split_ifs with heq
      · simp [hb, hω heq]
      · simp [hb]
    · rw [← mul_assoc, ← ENNReal.toReal_mul, ← map_fst_map_prodMk ν obs₁,
        marginal_mul_conditionalSnd]
      have hmap : (ν.map fun ω' ↦ (obs₁ ω', ω')) (b, ω) = if obs₁ ω = b then ν ω else 0 := by
        rw [PMF.map_apply, tsum_eq_single ω (fun ω' hω' ↦ by simp [Ne.symm hω'])]
        simp [eq_comm]
      rw [hmap]
      split_ifs <;> simp
  have hrhs :
      ((ν.map obs₂) c).toReal *
        pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₂ ω, ω)) c) g =
      ∑ ω, if obs₂ ω = c then (ν ω).toReal * g ω else 0 := by
    rw [pmfExpect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hc : (ν.map obs₂) c = 0
    · have hω : obs₂ ω = c → ν ω = 0 := fun heq ↦
        le_antisymm (hc ▸ heq ▸ le_map_apply ν obs₂ ω) bot_le
      split_ifs with heq
      · simp [hc, hω heq]
      · simp [hc]
    · rw [← mul_assoc, ← ENNReal.toReal_mul, ← map_fst_map_prodMk ν obs₂,
        marginal_mul_conditionalSnd]
      have hmap : (ν.map fun ω' ↦ (obs₂ ω', ω')) (c, ω) = if obs₂ ω = c then ν ω else 0 := by
        rw [PMF.map_apply, tsum_eq_single ω (fun ω' hω' ↦ by simp [Ne.symm hω'])]
        simp [eq_comm]
      rw [hmap]
      split_ifs <;> simp
  rw [hrhs]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ν ω = 0
  · simp [hω]
  · have hmem : ω ∈ ν.support := (PMF.mem_support_iff ν ω).mpr hω
    have hkc : k (obs₁ ω) = c ↔ obs₂ ω = c := by rw [hk ω hmem]
    rw [Finset.sum_filter]
    have hite (b : β) :
        (if k b = c then if obs₁ ω = b then (ν ω).toReal * g ω else 0 else 0) =
        if b = obs₁ ω then (if obs₂ ω = c then (ν ω).toReal * g ω else 0) else 0 := by
      by_cases hb : b = obs₁ ω
      · subst hb; simp [hkc]
      · simp [hb, Ne.symm hb]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Fiber probabilities sum to the coarse marginal probability. -/
theorem sum_fiber_map_toReal [Finite Ω] [Fintype β] [DecidableEq γ]
    (ν : PMF Ω) (obs₁ : Ω → β) (obs₂ : Ω → γ) (k : β → γ)
    (hk : ∀ ω ∈ ν.support, obs₂ ω = k (obs₁ ω)) (c : γ) :
    ∑ b with k b = c, ((ν.map obs₁) b).toReal = ((ν.map obs₂) c).toReal := by
  let _ := Fintype.ofFinite Ω
  have h := sum_fiber_conditionalSnd_expect ν obs₁ obs₂ k hk (fun _ ↦ 1) c
  simpa only [pmfExpect_const, mul_one] using h

/-- Conditioning on a finer observation `obs₁` (determining `obs₂ = k ∘ obs₁` on the support)
cannot increase expected conditional variance. -/
theorem condVarMap_le_of_comp [Fintype Ω] [Fintype β] [Fintype γ]
    (ν : PMF Ω) (obs₁ : Ω → β) (obs₂ : Ω → γ) (k : β → γ)
    (hk : ∀ ω ∈ ν.support, obs₂ ω = k (obs₁ ω)) (g : Ω → ℝ) :
    condVarMap ν obs₁ g ≤ condVarMap ν obs₂ g := by
  classical
  rw [condVarMap_eq_sub, condVarMap_eq_sub]
  suffices h :
      ∑ c, ((ν.map obs₂) c).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₂ ω, ω)) c) g) ^ 2 ≤
      ∑ b, ((ν.map obs₁) b).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g) ^ 2 by
    linarith
  have hpart :
      ∑ b, ((ν.map obs₁) b).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g) ^ 2 =
      ∑ c : γ, ∑ b with k b = c, ((ν.map obs₁) b).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  set P := ((ν.map obs₂) c).toReal
  set E := pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₂ ω, ω)) c) g
  have hsumP : ∑ b with k b = c, ((ν.map obs₁) b).toReal = P :=
    sum_fiber_map_toReal ν obs₁ obs₂ k hk c
  have hsumE : ∑ b with k b = c, ((ν.map obs₁) b).toReal *
      pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g = P * E :=
    sum_fiber_conditionalSnd_expect ν obs₁ obs₂ k hk g c
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter fun b ↦ k b = c)
    (fun b ↦ Real.sqrt ((ν.map obs₁) b).toReal)
    (fun b ↦ Real.sqrt ((ν.map obs₁) b).toReal *
      pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g)
  have hL : ∑ b with k b = c, Real.sqrt ((ν.map obs₁) b).toReal *
      (Real.sqrt ((ν.map obs₁) b).toReal *
        pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g) = P * E := by
    rw [← hsumE]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hR1 : ∑ b with k b = c, Real.sqrt ((ν.map obs₁) b).toReal ^ 2 = P := by
    rw [← hsumP]
    exact Finset.sum_congr rfl fun b _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
  have hR2 : ∑ b with k b = c, (Real.sqrt ((ν.map obs₁) b).toReal *
      pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g) ^ 2 =
      ∑ b with k b = c, ((ν.map obs₁) b).toReal *
        (pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs₁ ω, ω)) b) g) ^ 2 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hL, hR1, hR2] at hcs
  by_cases hP : P = 0
  · rw [hP, zero_mul]
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  · have hPpos : 0 < P := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hP)
    nlinarith

/-- Injective re-encoding of the observation on the support preserves `condVarMap`. -/
theorem condVarMap_congr_obs [Fintype Ω] [Fintype β] [Fintype γ]
    (ν : PMF Ω) (obs₁ : Ω → β) (obs₂ : Ω → γ) (e : β → γ)
    (he : Function.Injective e) (h : ∀ ω ∈ ν.support, obs₂ ω = e (obs₁ ω)) (g : Ω → ℝ) :
    condVarMap ν obs₁ g = condVarMap ν obs₂ g := by
  classical
  have hle1 : condVarMap ν obs₁ g ≤ condVarMap ν obs₂ g := condVarMap_le_of_comp ν obs₁ obs₂ e h g
  obtain ⟨ω₀, _⟩ := ν.support_nonempty
  let k : γ → β := fun c ↦ if hc : ∃ b, e b = c then hc.choose else obs₁ ω₀
  have hk : ∀ ω ∈ ν.support, obs₁ ω = k (obs₂ ω) := by
    intro ω hω
    have hex : ∃ b, e b = obs₂ ω := ⟨obs₁ ω, (h ω hω).symm⟩
    simp only [k, dite_eq_left hex]
    exact (he (hex.choose_spec.trans (h ω hω))).symm
  exact le_antisymm hle1 (condVarMap_le_of_comp ν obs₂ obs₁ k hk g)

/-- Replacing the target by a function agreeing on the support preserves `condVarMap`. -/
theorem condVarMap_congr_fun [Fintype Ω] [Fintype β] (ν : PMF Ω) (obs : Ω → β)
    {g₁ g₂ : Ω → ℝ} (h : ∀ ω ∈ ν.support, g₁ ω = g₂ ω) :
    condVarMap ν obs g₁ = condVarMap ν obs g₂ := by
  rw [condVarMap_eq_sub, condVarMap_eq_sub,
    pmfExpect_congr_on_support ν fun ω hω ↦ by rw [h ω hω]]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : (ν.map obs) b = 0
  · simp [hb]
  · congr 2
    refine pmfExpect_congr_on_support _ fun ω hω ↦ ?_
    have hb' : b ∈ ((ν.map fun ω' ↦ (obs ω', ω')).map Prod.fst).support := by
      rwa [map_fst_map_prodMk, PMF.mem_support_iff]
    rw [mem_support_conditionalSnd_iff _ _ hb', PMF.mem_support_map_iff] at hω
    obtain ⟨ω', hω'supp, hpair⟩ := hω
    have hEq : ω' = ω := (Prod.mk.inj hpair).2
    exact h ω (hEq ▸ hω'supp)

/-- `condVarMap` pushes forward cleanly under a deterministic map on `Ω`. -/
theorem condVarMap_map [Fintype Ω] [Fintype α] [Fintype β]
    (ν : PMF Ω) (φ : Ω → α) (obs : α → β) (g : α → ℝ) :
    condVarMap (ν.map φ) obs g = condVarMap ν (obs ∘ φ) (g ∘ φ) := by
  classical
  rw [condVarMap_eq_sub, condVarMap_eq_sub, pmfExpect_map, PMF.map_comp]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : (ν.map (obs ∘ φ)) b = 0
  · simp [hb]
  · congr 2
    have hcond : conditionalSnd ((ν.map φ).map fun a ↦ (obs a, a)) b =
        (conditionalSnd (ν.map fun ω ↦ ((obs ∘ φ) ω, ω)) b).map φ := by
      ext a
      have hb1 : (ν.map (obs ∘ φ)) b ≠ 0 := hb
      have hb2 : ((ν.map φ).map obs) b ≠ 0 := by rwa [PMF.map_comp]
      rw [conditionalSnd_map_prodMk_apply (ν.map φ) obs hb2 a]
      conv_rhs => rw [PMF.map_apply]
      have hterm (ω : Ω) : (if a = φ ω then
            conditionalSnd (ν.map fun ω' ↦ ((obs ∘ φ) ω', ω')) b ω else 0) =
          (if a = φ ω ∧ obs (φ ω) = b then ν ω else 0) / (ν.map (obs ∘ φ)) b := by
        rw [conditionalSnd_map_prodMk_apply ν (obs ∘ φ) hb1 ω]
        dsimp only [Function.comp_def]
        by_cases ha : a = φ ω <;> by_cases hbo : obs (φ ω) = b <;> simp [ha, hbo]
      rw [tsum_congr hterm]
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, ← div_eq_mul_inv, PMF.map_comp]
      congr 1
      by_cases hba : obs a = b
      · rw [ite_eq_left hba, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases ha : a = φ ω
        · subst ha; simp [hba]
        · simp [ha]
      · rw [ite_eq_right hba]
        symm
        refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
        by_cases ha : a = φ ω
        · subst ha; exact ite_eq_right fun h ↦ hba h.2
        · exact ite_eq_right fun h ↦ ha h.1
    rw [hcond, pmfExpect_map]
    rfl

/-- Conditional variance under a product-form conditional independence splits additively:
if `(C, A, B)` factors as `F c a * G c b`, then
`E_C[Var[u(C, A) + v(C, B) | C]] = E_C[Var[u(C, A) | C]] + E_C[Var[v(C, B) | C]]`. -/
theorem condVarMap_add_of_condIndep {α₁ α₂ : Type*} [Fintype Ω] [Fintype γ]
    [Finite α₁] [Finite α₂] (ν : PMF Ω)
    (C : Ω → γ) (A : Ω → α₁) (B : Ω → α₂)
    (F : γ → α₁ → ℝ≥0∞) (G : γ → α₂ → ℝ≥0∞)
    (hfac : ∀ c a b, (ν.map fun ω ↦ (C ω, A ω, B ω)) (c, a, b) = F c a * G c b)
    (u : γ → α₁ → ℝ) (v : γ → α₂ → ℝ) :
    condVarMap ν C (fun ω ↦ u (C ω) (A ω) + v (C ω) (B ω)) =
      condVarMap ν C (fun ω ↦ u (C ω) (A ω)) + condVarMap ν C (fun ω ↦ v (C ω) (B ω)) := by
  classical
  let _ := Fintype.ofFinite α₁
  let _ := Fintype.ofFinite α₂
  set joint := ν.map fun ω ↦ (C ω, A ω, B ω)
  have hred (h : γ → α₁ → α₂ → ℝ) :
      condVarMap ν C (fun ω ↦ h (C ω) (A ω) (B ω)) =
        condVar joint (fun t ↦ h t.1 t.2.1 t.2.2) := by
    have h1 := condVarMap_map ν (fun ω ↦ (C ω, A ω, B ω)) Prod.fst (fun t ↦ h t.1 t.2.1 t.2.2)
    have h2 : condVarMap joint Prod.fst (fun t ↦ h t.1 t.2.1 t.2.2) =
        condVar joint (fun t ↦ h t.1 t.2.1 t.2.2) := by
      rw [condVarMap, condVar_eq_sub, condVar_eq_sub, pmfExpect_map, map_fst_map_prodMk]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : (joint.map Prod.fst) c = 0
      · simp [hc]
      · congr 2
        have hcond : (conditionalSnd (joint.map fun t ↦ (t.1, t)) c).map Prod.snd =
            conditionalSnd joint c := by
          ext ⟨a, b⟩
          have hc' : c ∈ (joint.map Prod.fst).support := (PMF.mem_support_iff _ _).mpr hc
          rw [PMF.map_apply, conditionalSnd_apply joint c hc' (a, b)]
          rw [tsum_eq_single (c, a, b)]
          · rw [conditionalSnd_map_prodMk_apply joint Prod.fst hc (c, a, b)]
            simp
          · intro t ht
            by_cases h2 : (a, b) = t.2
            · rw [ite_eq_left h2, conditionalSnd_map_prodMk_apply joint Prod.fst hc t]
              have hne : t.1 ≠ c := fun h1 ↦ ht (by cases t; simp_all)
              simp [hne]
            · simp [h2]
        have heq : pmfExpect (conditionalSnd (joint.map fun t ↦ (t.1, t)) c)
            (fun t ↦ h t.1 t.2.1 t.2.2) =
            pmfExpect (conditionalSnd (joint.map fun t ↦ (t.1, t)) c)
              (fun t ↦ h c t.2.1 t.2.2) := by
          refine pmfExpect_congr_on_support _ fun t ht ↦ ?_
          rw [eq_of_mem_support_conditionalSnd_map joint Prod.fst hc ht]
        rw [heq, ← hcond, pmfExpect_map]
    exact h1.symm.trans h2
  rw [hred (fun c a b ↦ u c a + v c b), hred (fun c a _ ↦ u c a), hred (fun c _ b ↦ v c b)]
  rw [condVar, condVar, condVar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : (joint.map Prod.fst) c = 0
  · simp [hc]
  · rw [← mul_add]
    congr 1
    have hmi : mutualInfo (conditionalSnd joint c) = 0 := by
      have hc' : c ∈ (joint.map Prod.fst).support := (PMF.mem_support_iff _ _).mpr hc
      have hfac' (a : α₁) (b : α₂) :
          conditionalSnd joint c (a, b) = (F c a / (joint.map Prod.fst) c) * G c b := by
        rw [conditionalSnd_apply joint c hc' (a, b), hfac c a b, ENNReal.mul_div_right_comm]
      have hcm := condMutualInfo_eq_zero_of_apply_eq_mul
        ((conditionalSnd joint c).map fun ab ↦ ((), ab.1, ab.2))
        (fun _ a ↦ F c a / (joint.map Prod.fst) c) (fun _ b ↦ G c b) (fun _ a b ↦ by
          rw [show ((), a, b) = (fun ab : α₁ × α₂ ↦ ((), ab.1, ab.2)) (a, b) from rfl,
            map_apply_of_injective _ (fun _ _ h ↦ by simpa using h)]
          exact hfac' a b)
      have hmi_eq : mutualInfo (conditionalSnd joint c) =
          condMutualInfo ((conditionalSnd joint c).map fun ab ↦ ((), ab.1, ab.2)) := by
        have hmid : conditionalSnd joint c = (conditionalSnd joint c).map fun ab ↦ (ab.1, ab.2) :=
          (PMF.map_id _).symm
        conv_lhs => rw [hmid, mutualInfo_map]
        rw [condMutualInfo_map]
        have e0 : entropy ((conditionalSnd joint c).map fun _ ↦ ()) = 0 := by
          have : ((conditionalSnd joint c).map fun _ ↦ ()) = PMF.pure () := by
            ext x; cases x
            rw [PMF.map_apply, PMF.pure_apply_self]
            simpa using (conditionalSnd joint c).tsum_coe
          rw [this, entropy_pure]
        have e1 := entropy_map_eq_of_comp (conditionalSnd joint c)
          (F := Prod.fst) (G := fun ab ↦ ((), ab.1)) (e := fun a ↦ ((), a))
          (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp (conditionalSnd joint c)
          (F := Prod.snd) (G := fun ab ↦ ((), ab.2)) (e := fun b ↦ ((), b))
          (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        have e3 := entropy_map_eq_of_comp (conditionalSnd joint c)
          (F := fun ab ↦ (ab.1, ab.2)) (G := fun ab ↦ ((), ab.1, ab.2))
          (e := fun ab ↦ ((), ab.1, ab.2))
          (fun _ _ h ↦ by simpa using h) (fun _ _ ↦ rfl)
        linarith
      rw [hmi_eq, hcm]
    have hindep := (mutualInfo_eq_zero_iff (conditionalSnd joint c)).mp hmi
    dsimp only
    conv_lhs => rw [hindep]
    rw [pmfVar_add_of_indep]
    congr 1
    · rw [pmfVar_map]
    · rw [pmfVar_map]

/-- Number of buckets needed to discretize `[0, B^2]` in steps of `δ`. -/
@[expose] noncomputable def roundBucketCount (B δ : ℝ) : ℕ :=
  Nat.floor (B ^ 2 / δ) + 1

/-- Signed rounded-square encoding of a real value `z` with step `δ > 0` and cap `B`.
Recording the 1-bit sign of `z` alongside `⌊z² / δ⌋` preserves sign coherence across fibers,
preventing cancellation between `+z` and `-z`. -/
noncomputable def signRoundSq (B δ : ℝ) (z : ℝ) : Bool × Fin (roundBucketCount B δ) :=
  (decide (0 ≤ z),
    ⟨min (Nat.floor (z ^ 2 / δ)) (Nat.floor (B ^ 2 / δ)),
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

theorem card_signRoundSq (B δ : ℝ) :
    Fintype.card (Bool × Fin (roundBucketCount B δ)) = 2 * (Nat.floor (B ^ 2 / δ) + 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, roundBucketCount]

/-- Exact-message conditional variance identity: if `W` is a deterministic function of `(C, X)`
that determines the conditional expectation `E[g | C, X]`, then conditioning on `(C, W)` yields
the same expected conditional variance as conditioning on `(C, X)`. -/
theorem condVarMap_eq_of_expect_factored [Fintype Ω] [Fintype γ] [Fintype α] [Fintype β]
    (ν : PMF Ω) (C : Ω → γ) (X : Ω → α) (W : γ → α → β) (decode : γ → β → ℝ) (g : Ω → ℝ)
    (hdec : ∀ c x, (c, x) ∈ (ν.map fun ω ↦ (C ω, X ω)).support →
      pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) (c, x)) g =
        decode c (W c x)) :
    condVarMap ν (fun ω ↦ (C ω, W (C ω) (X ω))) g = condVarMap ν (fun ω ↦ (C ω, X ω)) g := by
  classical
  have hge := condVarMap_le_of_comp ν (fun ω ↦ (C ω, X ω)) (fun ω ↦ (C ω, W (C ω) (X ω)))
    (fun cx ↦ (cx.1, W cx.1 cx.2)) (fun _ _ ↦ rfl) g
  refine le_antisymm ?_ hge
  rw [condVarMap_eq_sub, condVarMap_eq_sub]
  suffices h :
      ∑ cx, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx) g) ^ 2 ≤
      ∑ cw, ((ν.map fun ω ↦ (C ω, W (C ω) (X ω))) cw).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, W (C ω) (X ω)), ω)) cw) g) ^ 2 by
    linarith
  have hpart :
      ∑ cx : γ × α, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx) g) ^ 2 =
      ∑ cw : γ × β, ∑ cx with (cx.1, W cx.1 cx.2) = cw,
          ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal *
            (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx) g) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun cx : γ × α ↦ (cx.1, W cx.1 cx.2))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_le_sum fun cw _ ↦ ?_
  by_cases hcw : (ν.map fun ω ↦ (C ω, W (C ω) (X ω))) cw = 0
  · have hzero : ∀ cx ∈ Finset.univ.filter (fun cx : γ × α ↦ (cx.1, W cx.1 cx.2) = cw),
        ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal = 0 := by
      intro cx hcx
      have heq := (Finset.mem_filter.mp hcx).2
      have hle : (ν.map fun ω ↦ (C ω, X ω)) cx ≤ (ν.map fun ω ↦ (C ω, W (C ω) (X ω))) cw := by
        rw [← heq]
        have hcomp : (ν.map fun ω ↦ (C ω, W (C ω) (X ω))) =
            (ν.map fun ω ↦ (C ω, X ω)).map (fun p ↦ (p.1, W p.1 p.2)) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp]
        exact le_map_apply _ _ cx
      rw [hcw] at hle
      rw [le_antisymm hle bot_le, ENNReal.toReal_zero]
    rw [Finset.sum_eq_zero fun cx hcx ↦ by rw [hzero cx hcx, zero_mul], hcw,
      ENNReal.toReal_zero, zero_mul]
  · have hP := sum_fiber_map_toReal ν (fun ω ↦ (C ω, X ω)) (fun ω ↦ (C ω, W (C ω) (X ω)))
      (fun cx ↦ (cx.1, W cx.1 cx.2)) (fun _ _ ↦ rfl) cw
    have hE := sum_fiber_conditionalSnd_expect ν (fun ω ↦ (C ω, X ω))
      (fun ω ↦ (C ω, W (C ω) (X ω))) (fun cx ↦ (cx.1, W cx.1 cx.2)) (fun _ _ ↦ rfl) g cw
    have hconst : ∀ cx ∈ Finset.univ.filter (fun cx : γ × α ↦ (cx.1, W cx.1 cx.2) = cw),
        ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal *
          pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx) g =
        ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * decode cw.1 cw.2 := by
      intro cx hcx
      by_cases h0 : (ν.map fun ω ↦ (C ω, X ω)) cx = 0
      · simp [h0]
      · have hsupp : cx ∈ (ν.map fun ω ↦ (C ω, X ω)).support := (PMF.mem_support_iff _ _).mpr h0
        have heq := (Finset.mem_filter.mp hcx).2
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rw [hdec cx.1 cx.2 hsupp, h2, h1]
    have hconst2 : ∀ cx ∈ Finset.univ.filter (fun cx : γ × α ↦ (cx.1, W cx.1 cx.2) = cw),
        ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal *
          (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx) g) ^ 2 =
        ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (decode cw.1 cw.2) ^ 2 := by
      intro cx hcx
      by_cases h0 : (ν.map fun ω ↦ (C ω, X ω)) cx = 0
      · simp [h0]
      · have hsupp : cx ∈ (ν.map fun ω ↦ (C ω, X ω)).support := (PMF.mem_support_iff _ _).mpr h0
        have heq := (Finset.mem_filter.mp hcx).2
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rw [hdec cx.1 cx.2 hsupp, h2, h1]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, hP] at hE
    have hPne : ((ν.map fun ω ↦ (C ω, W (C ω) (X ω))) cw).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hcw, PMF.apply_ne_top _ _⟩
    have hEeq : pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, W (C ω) (X ω)), ω)) cw) g =
        decode cw.1 cw.2 := mul_left_cancel₀ hPne hE.symm
    rw [Finset.sum_congr rfl hconst2, ← Finset.sum_mul, hP, hEeq]

/-- Rounding + 1-bit sign variance bound: if `|g ω| ≤ B` and `δ > 0`, then revealing
`signRoundSq B δ (E[g | C, X])` alongside `C` incurs at most `δ` additive increase in expected
conditional variance compared to revealing `(C, X)`. -/
theorem condVarMap_signRoundSq_le [Fintype Ω] [Fintype γ] [Fintype α]
    (ν : PMF Ω) (C : Ω → γ) (X : Ω → α) (g : Ω → ℝ) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hg : ∀ ω, |g ω| ≤ B) :
    let Z : γ × α → ℝ := fun cx ↦
      pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx) g
    condVarMap ν (fun ω ↦ (C ω, signRoundSq B δ (Z (C ω, X ω)))) g ≤
      condVarMap ν (fun ω ↦ (C ω, X ω)) g + δ := by
  classical
  intro Z
  set W : γ × α → Bool × Fin (roundBucketCount B δ) := fun cx ↦ signRoundSq B δ (Z cx)
  have hZle (cx : γ × α) : |Z cx| ≤ B := by
    have h1 : |Z cx| ≤ pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) cx)
        (fun ω ↦ |g ω|) := by
      calc |Z cx|
          ≤ ∑ ω, |(conditionalSnd (ν.map fun ω' ↦ ((C ω', X ω'), ω')) cx ω).toReal * g ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω, (conditionalSnd (ν.map fun ω' ↦ ((C ω', X ω'), ω')) cx ω).toReal * |g ω| := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact h1.trans ((pmfExpect_mono _ hg).trans_eq (pmfExpect_const _ B))
  have hZsq_le (cx : γ × α) : (Z cx) ^ 2 ≤ B ^ 2 := by
    have := hZle cx
    nlinarith [abs_nonneg (Z cx), sq_abs (Z cx)]
  have hmin_eq (cx : γ × α) : (W cx).2.val = Nat.floor ((Z cx) ^ 2 / δ) := by
    simp only [W, signRoundSq]
    exact Nat.min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right (hZsq_le cx) hδ.le))
  have hbucket_lo (cx : γ × α) : ((W cx).2.val : ℝ) * δ ≤ (Z cx) ^ 2 := by
    rw [hmin_eq cx]
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le))
  have hbucket_hi (cx : γ × α) : (Z cx) ^ 2 ≤ (((W cx).2.val : ℝ) + 1) * δ := by
    rw [hmin_eq cx]
    exact le_of_lt ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _))
  rw [condVarMap_eq_sub, condVarMap_eq_sub]
  suffices h :
      ∑ cx, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2 - δ ≤
      ∑ cw, ((ν.map fun ω ↦ (C ω, W (C ω, X ω))) cw).toReal *
        (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, W (C ω, X ω)), ω)) cw) g) ^ 2 by
    linarith
  have hpart :
      ∑ cx : γ × α, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2 =
      ∑ cw : γ × (Bool × Fin (roundBucketCount B δ)),
        ∑ cx with (cx.1, W cx) = cw, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun cx : γ × α ↦ (cx.1, W cx))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hsum_delta :
      ∑ cw : γ × (Bool × Fin (roundBucketCount B δ)),
        ((ν.map fun ω ↦ (C ω, W (C ω, X ω))) cw).toReal * δ = δ := by
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  calc ∑ cx : γ × α, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2 - δ
      = ∑ cw : γ × (Bool × Fin (roundBucketCount B δ)),
          (∑ cx with (cx.1, W cx) = cw, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2 -
            ((ν.map fun ω ↦ (C ω, W (C ω, X ω))) cw).toReal * δ) := by
        rw [Finset.sum_sub_distrib, hpart, hsum_delta]
    _ ≤ ∑ cw : γ × (Bool × Fin (roundBucketCount B δ)),
          ((ν.map fun ω ↦ (C ω, W (C ω, X ω))) cw).toReal *
            (pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, W (C ω, X ω)), ω)) cw) g) ^ 2 := by
        refine Finset.sum_le_sum fun cw _ ↦ ?_
        set P := ((ν.map fun ω ↦ (C ω, W (C ω, X ω))) cw).toReal
        set E := pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, W (C ω, X ω)), ω)) cw) g
        have hP : ∑ b with (b.1, W b) = cw, ((ν.map fun ω ↦ (C ω, X ω)) b).toReal = P :=
          sum_fiber_map_toReal ν (fun ω ↦ (C ω, X ω)) (fun ω ↦ (C ω, W (C ω, X ω)))
            (fun cx ↦ (cx.1, W cx)) (fun _ _ ↦ rfl) cw
        have hE : ∑ b with (b.1, W b) = cw, ((ν.map fun ω ↦ (C ω, X ω)) b).toReal *
            pmfExpect (conditionalSnd (ν.map fun ω ↦ ((C ω, X ω), ω)) b) g = P * E :=
          sum_fiber_conditionalSnd_expect ν (fun ω ↦ (C ω, X ω))
            (fun ω ↦ (C ω, W (C ω, X ω))) (fun cx ↦ (cx.1, W cx)) (fun _ _ ↦ rfl) g cw
        have hupper :
            ∑ cx with (cx.1, W cx) = cw, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2 ≤
              P * (((cw.2.2.val : ℝ) + 1) * δ) := by
          calc ∑ cx with (cx.1, W cx) = cw, ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (Z cx) ^ 2
              ≤ ∑ cx with (cx.1, W cx) = cw,
                  ((ν.map fun ω ↦ (C ω, X ω)) cx).toReal * (((cw.2.2.val : ℝ) + 1) * δ) := by
                refine Finset.sum_le_sum fun cx hcx ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hw : W cx = cw.2 := congrArg Prod.snd (Finset.mem_filter.mp hcx).2
                simpa [hw] using hbucket_hi cx
            _ = P * (((cw.2.2.val : ℝ) + 1) * δ) := by rw [← Finset.sum_mul, hP]
        have hlower : P * ((cw.2.2.val : ℝ) * δ) ≤ P * E ^ 2 := by
          by_cases hP0 : P = 0
          · simp [hP0]
          · have hPpos : 0 < P := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hP0)
            refine mul_le_mul_of_nonneg_left ?_ hPpos.le
            set r := Real.sqrt ((cw.2.2.val : ℝ) * δ)
            have hr0 : 0 ≤ r := Real.sqrt_nonneg _
            have hrsq : r ^ 2 = (cw.2.2.val : ℝ) * δ :=
              Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hδ.le)
            cases hsign : cw.2.1
            · have hle_neg : P * E ≤ P * (-r) := by
                rw [← hE, ← hP, Finset.sum_mul]
                refine Finset.sum_le_sum fun cx hcx ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hw : W cx = cw.2 := congrArg Prod.snd (Finset.mem_filter.mp hcx).2
                have hneg : ¬ (0 ≤ Z cx) := by
                  have : decide (0 ≤ Z cx) = false := by
                    simpa [W, signRoundSq, hsign] using congrArg Prod.fst hw
                  exact of_decide_eq_false this
                have hsq : r ^ 2 ≤ (Z cx) ^ 2 := by
                  rw [hrsq]
                  simpa [hw] using hbucket_lo cx
                have habs : r ≤ -Z cx := by nlinarith
                linarith
              have hE_le : E ≤ -r := le_of_mul_le_mul_left hle_neg hPpos
              nlinarith
            · have hge_pos : P * r ≤ P * E := by
                rw [← hE, ← hP, Finset.sum_mul]
                refine Finset.sum_le_sum fun cx hcx ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hw : W cx = cw.2 := congrArg Prod.snd (Finset.mem_filter.mp hcx).2
                have hpos : 0 ≤ Z cx := by
                  have : decide (0 ≤ Z cx) = true := by
                    simpa [W, signRoundSq, hsign] using congrArg Prod.fst hw
                  exact of_decide_eq_true this
                have hsq : r ^ 2 ≤ (Z cx) ^ 2 := by
                  rw [hrsq]
                  simpa [hw] using hbucket_lo cx
                nlinarith
              have hE_ge : r ≤ E := le_of_mul_le_mul_left hge_pos hPpos
              nlinarith
        linarith

/-- Maximum a posteriori `Bool` predictor from observation `b`: outputs `true` iff the posterior
expectation of `sign (target ω)` given `obs ω = b` is nonnegative. -/
noncomputable def mapBoolGuess [Fintype Ω] (ν : PMF Ω) (obs : Ω → β)
    (target : Ω → Bool) (b : β) : Bool :=
  decide (0 ≤ pmfExpect (conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b) (fun ω ↦ sign (target ω)))

/-- Variance-to-error bound for a `{±1}`-valued Boolean target: twice the MAP error probability
is at most the expected conditional variance of `sign ∘ target`. -/
theorem two_mul_mapBoolGuess_error_le_condVar [Fintype Ω] [Fintype β]
    (ν : PMF Ω) (obs : Ω → β) (target : Ω → Bool) :
    2 * (ν.toOuterMeasure {ω | mapBoolGuess ν obs target (obs ω) ≠ target ω}).toReal ≤
      condVarMap ν obs (fun ω ↦ sign (target ω)) := by
  classical
  have h1 (b : β) :
      let q := conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b
      2 * (q.toOuterMeasure {ω | mapBoolGuess ν obs target b ≠ target ω}).toReal ≤
        pmfVar q (fun ω ↦ sign (target ω)) := by
    intro q
    set p1 := (q.toOuterMeasure {ω | target ω = true}).toReal
    set p0 := (q.toOuterMeasure {ω | target ω = false}).toReal
    have hp1_nonneg : 0 ≤ p1 := ENNReal.toReal_nonneg
    have hp0_nonneg : 0 ≤ p0 := ENNReal.toReal_nonneg
    have hp_sum : p1 + p0 = 1 := by
      have hcompl : {ω | target ω = false} = {ω | target ω = true}ᶜ := by
        ext ω; simp
      rw [show p0 = (q.toOuterMeasure {ω | target ω = true}ᶜ).toReal by rw [← hcompl]]
      exact toOuterMeasure_toReal_add_compl q _
    have hp1_eq : p1 = ∑ ω, if target ω = true then (q ω).toReal else 0 := by
      rw [show p1 = (q.toOuterMeasure {ω | target ω = true}).toReal from rfl,
        toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases ht : target ω = true <;> simp [ht]
    have hp0_eq : p0 = ∑ ω, if target ω = false then (q ω).toReal else 0 := by
      rw [show p0 = (q.toOuterMeasure {ω | target ω = false}).toReal from rfl,
        toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases ht : target ω = false <;> simp [ht]
    have hexp : pmfExpect q (fun ω ↦ sign (target ω)) = p1 - p0 := by
      rw [pmfExpect, hp1_eq, hp0_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      cases target ω <;> simp [sign]
    have hexp2 : pmfExpect q (fun ω ↦ (sign (target ω)) ^ 2) = 1 := by
      simp only [sign_sq, pmfExpect_const]
    have hvar : pmfVar q (fun ω ↦ sign (target ω)) = 4 * p1 * p0 := by
      rw [pmfVar_eq_sub, hexp2, hexp]
      nlinarith
    rw [hvar]
    unfold mapBoolGuess
    by_cases hge : 0 ≤ pmfExpect q (fun ω ↦ sign (target ω))
    · have htrue : decide (0 ≤ pmfExpect q (fun ω ↦ sign (target ω))) = true := decide_eq_true hge
      rw [htrue]
      have hev : {ω | true ≠ target ω} = {ω | target ω = false} := by
        ext ω; cases target ω <;> simp
      rw [hev]
      change 2 * p0 ≤ 4 * p1 * p0
      nlinarith
    · have hfalse : decide (0 ≤ pmfExpect q (fun ω ↦ sign (target ω))) = false :=
        decide_eq_false hge
      rw [hfalse]
      have hev : {ω | false ≠ target ω} = {ω | target ω = true} := by
        ext ω; cases target ω <;> simp
      rw [hev]
      change 2 * p1 ≤ 4 * p1 * p0
      nlinarith
  have herr :
      (ν.toOuterMeasure {ω | mapBoolGuess ν obs target (obs ω) ≠ target ω}).toReal =
      ∑ b, ((ν.map obs) b).toReal *
        ((conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b).toOuterMeasure
          {ω | mapBoolGuess ν obs target b ≠ target ω}).toReal := by
    have hind : (ν.toOuterMeasure {ω | mapBoolGuess ν obs target (obs ω) ≠ target ω}).toReal =
        pmfExpect ν (fun ω ↦ if mapBoolGuess ν obs target (obs ω) ≠ target ω then 1 else 0) := by
      rw [toOuterMeasure_toReal_eq_sum_ite ν _, pmfExpect]
      exact Finset.sum_congr rfl fun ω _ ↦ by simp only [Set.mem_ofPred_eq]
    rw [hind, ← pmfExpect_map ν (fun ω ↦ (obs ω, ω))
        (fun p ↦ if mapBoolGuess ν obs target p.1 ≠ target p.2 then 1 else 0),
      pmfExpect_eq_sum_conditionalSnd, map_fst_map_prodMk]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    rw [pmfExpect, toOuterMeasure_toReal_eq_sum_ite]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp only [Set.mem_ofPred_eq]
  rw [herr, Finset.mul_sum, condVarMap, condVar, map_fst_map_prodMk]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  calc 2 * (((ν.map obs) b).toReal *
        ((conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b).toOuterMeasure
          {ω | mapBoolGuess ν obs target b ≠ target ω}).toReal)
      = ((ν.map obs) b).toReal *
          (2 * ((conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b).toOuterMeasure
            {ω | mapBoolGuess ν obs target b ≠ target ω}).toReal) := by ring
    _ ≤ ((ν.map obs) b).toReal *
          pmfVar (conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) b) (fun ω ↦ sign (target ω)) :=
        mul_le_mul_of_nonneg_left (h1 b) ENNReal.toReal_nonneg

end ExpectVar

end CslibFrontier.Probability.PMF
