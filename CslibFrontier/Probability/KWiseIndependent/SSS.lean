module

public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schmidt–Siegel–Srinivasan Concentration for `d`-Wise Independent Random Variables

This module defines `d`-wise independent distributions over finite product spaces, bridges
`Cslib.Probability.IsKWiseIndependentHash` families to `d`-wise independent marginally uniform
distributions, and gives a self-contained elementary proof of the Schmidt–Siegel–Srinivasan
Chernoff-style upper tail inequality for `d`-wise independent `[0, 1]`-valued and Boolean random
variables.

## Main definitions

* `CslibFrontier.Probability.KWiseIndependent.IsDWiseIndependent`: `d`-wise independence of a
  `PMF` on `ι → α`.
* `CslibFrontier.Probability.KWiseIndependent.IsDeltaBiased`: `δ`-biased distributions on
  `ι → Bool`.
* `CslibFrontier.Probability.KWiseIndependent.IsMarginallyUniform`: marginally uniform
  distributions on `ι → α`.

## Main results

* `CslibFrontier.Probability.KWiseIndependent.isDWiseIndependent_of_isKWiseIndependentHash`: a
  `d`-wise independent hash family under a uniform seed induces a `d`-wise independent marginally
  uniform distribution.
* `CslibFrontier.Probability.KWiseIndependent.sss_tail_bound_real`: sharp relative-entropy upper
  tail bound for `d`-wise independent `[0, 1]`-valued random variables.
* `CslibFrontier.Probability.KWiseIndependent.sss_tail_bound_real_exp_div`: simplified
  `exp(-γ^2 μ / (2 + γ))` form for `[0, 1]`-valued random variables.
* `CslibFrontier.Probability.KWiseIndependent.sss_tail_bound_weighted`,
  `CslibFrontier.Probability.KWiseIndependent.sss_tail_bound_weighted_exp_div`,
  `CslibFrontier.Probability.KWiseIndependent.sss_tail_bound`: weighted and unweighted Boolean
  specializations.
-/

public section

namespace CslibFrontier.Probability.KWiseIndependent

open Cslib Cslib.Probability
open scoped BigOperators NNReal ENNReal

/-- A distribution `μ` over tuples `ι → α` is `d`-wise independent if every subset `S` of at most
`d` coordinates is jointly distributed as the product of its marginals. -/
@[expose] def IsDWiseIndependent {ι α : Type*} [Fintype α]
    (d : ℕ) (μ : PMF (ι → α)) : Prop :=
  ∀ S : Finset ι, S.card ≤ d →
    μ.map S.restrict = Cslib.Probability.PMF.pi fun i : S => μ.map (fun ω => ω i.1)

/-- A distribution `μ` over `ι → Bool` is `δ`-biased if every coordinate equals `true` with
probability `δ`. -/
@[expose] def IsDeltaBiased {ι : Type*} (δ : ℝ) (μ : PMF (ι → Bool)) : Prop :=
  ∀ i : ι, ((μ.map (fun ω => ω i)) true).toReal = δ

/-- A distribution `μ` over `ι → α` is marginally uniform if every coordinate is uniform on `α`. -/
@[expose] def IsMarginallyUniform {ι α : Type*} [Fintype α] [Nonempty α] (μ : PMF (ι → α)) :
    Prop :=
  ∀ i : ι, μ.map (fun ω => ω i) = PMF.uniformOfFintype α

/-- A `d`-wise independent hash family (`Cslib.Probability.IsKWiseIndependentHash`) yields a
`d`-wise independent marginally uniform distribution under a uniform seed. -/
theorem isDWiseIndependent_of_isKWiseIndependentHash {ι X Y : Type*}
    [Fintype ι] [Nonempty ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {d : ℕ} (hd : 1 ≤ d) {h : ι → X → Y} (hh : IsKWiseIndependentHash d h) :
    IsDWiseIndependent d ((PMF.uniformOfFintype ι).map h) ∧
      IsMarginallyUniform ((PMF.uniformOfFintype ι).map h) := by
  classical
  have hcard_filter : ∀ (T : Finset X), T.card ≤ d → ∀ y : T → Y,
      (Finset.univ.filter fun i : ι => T.restrict (h i) = y).card * Fintype.card Y ^ T.card =
        Fintype.card ι := by
    intro T hT y
    have hdens := hh.dens_filter_restrict_eq hT y
    rw [Finset.dens_eq_card_div_card] at hdens
    have hι0 : (Fintype.card ι : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hY0 : ((Fintype.card Y : ℚ≥0) ^ T.card) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hq : ((Finset.univ.filter fun i : ι => T.restrict (h i) = y).card : ℚ≥0) *
        (Fintype.card Y : ℚ≥0) ^ T.card = (Fintype.card ι : ℚ≥0) := by
      have h1 := (div_eq_iff hι0).mp hdens
      calc ((Finset.univ.filter fun i : ι => T.restrict (h i) = y).card : ℚ≥0) *
            (Fintype.card Y : ℚ≥0) ^ T.card
          = ((Fintype.card Y : ℚ≥0) ^ T.card)⁻¹ * (Fintype.card ι : ℚ≥0) *
            (Fintype.card Y : ℚ≥0) ^ T.card := by rw [h1]
        _ = (Fintype.card ι : ℚ≥0) *
            (((Fintype.card Y : ℚ≥0) ^ T.card)⁻¹ * (Fintype.card Y : ℚ≥0) ^ T.card) := by ring
        _ = (Fintype.card ι : ℚ≥0) := by rw [inv_mul_cancel₀ hY0, mul_one]
    exact_mod_cast hq
  have hmarg : IsMarginallyUniform ((PMF.uniformOfFintype ι).map h) := by
    intro x
    rw [PMF.map_comp]
    ext y
    have h1 := hcard_filter {x} (by simpa using hd) (fun _ => y)
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    have hsum :
        (∑ a : ι, if y = ((fun ω => ω x) ∘ h) a then (PMF.uniformOfFintype ι) a else 0) =
        ((Finset.univ.filter fun i : ι => h i x = y).card : ℝ≥0∞) *
          (Fintype.card ι : ℝ≥0∞)⁻¹ := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y = h i x
      · simp [hi, PMF.uniformOfFintype_apply]
      · have hi' : h i x ≠ y := fun h => hi h.symm
        simp [hi, hi']
    trans ((Finset.univ.filter fun i : ι => h i x = y).card : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)⁻¹
    · convert hsum
    have hcard_eq : (Finset.univ.filter fun i : ι => h i x = y).card * Fintype.card Y =
        Fintype.card ι := by
      have h1' : (Finset.univ.filter fun i : ι => ({x} : Finset X).restrict (h i) =
          fun _ => y).card * Fintype.card Y ^ ({x} : Finset X).card = Fintype.card ι := h1
      simp only [Finset.card_singleton, pow_one] at h1'
      have hfilt : (Finset.univ.filter fun i : ι => h i x = y) =
          (Finset.univ.filter fun i : ι => ({x} : Finset X).restrict (h i) = fun _ => y) := by
        ext i; simp [Finset.restrict_def, funext_iff]
      rw [hfilt]
      exact h1'
    have hι_ne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
    have hY_ne : (Fintype.card Y : ℝ≥0∞) ≠ 0 := by positivity
    have hcast : ((Finset.univ.filter fun i : ι => h i x = y).card : ℝ≥0∞) *
        (Fintype.card Y : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) := by
      exact_mod_cast hcard_eq
    calc ((Finset.univ.filter fun i : ι => h i x = y).card : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)⁻¹
        = ((Finset.univ.filter fun i : ι => h i x = y).card : ℝ≥0∞) *
            ((Fintype.card Y : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹) *
            (Fintype.card ι : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hY_ne (ENNReal.natCast_ne_top _), mul_one]
      _ = ((Finset.univ.filter fun i : ι => h i x = y).card : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞) *
            (Fintype.card ι : ℝ≥0∞)⁻¹ * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
          ring
      _ = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
          rw [hcast, ENNReal.mul_inv_cancel hι_ne (ENNReal.natCast_ne_top _), one_mul]
  refine ⟨?_, hmarg⟩
  intro S hS
  rw [PMF.map_comp]
  ext f
  rw [Cslib.Probability.PMF.pi_apply]
  have hprod : ∏ i : S, (((PMF.uniformOfFintype ι).map h).map (fun ω => ω i.1)) (f i) =
      ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [hmarg _, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Nat.cast_pow, ENNReal.inv_pow]
  rw [hprod, PMF.map_apply, tsum_fintype]
  have hsum : ∑ a : ι, (if f = S.restrict (h a) then (PMF.uniformOfFintype ι) a else 0) =
      ((Finset.univ.filter fun a : ι => S.restrict (h a) = f).card : ℝ≥0∞) *
        (Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : f = S.restrict (h a)
    · simp [ha, PMF.uniformOfFintype_apply]
    · have ha' : S.restrict (h a) ≠ f := fun h => ha h.symm
      simp [ha, ha']
  trans ((Finset.univ.filter fun a : ι => S.restrict (h a) = f).card : ℝ≥0∞) *
      (Fintype.card ι : ℝ≥0∞)⁻¹
  · simp only [Function.comp_apply]; convert hsum
  have hcard := hcard_filter S hS f
  have hι_ne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
  have hYS_ne : ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hcast : ((Finset.univ.filter fun a : ι => S.restrict (h a) = f).card : ℝ≥0∞) *
      ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) := by
    exact_mod_cast hcard
  calc ((Finset.univ.filter fun a : ι => S.restrict (h a) = f).card : ℝ≥0∞) *
          (Fintype.card ι : ℝ≥0∞)⁻¹
      = ((Finset.univ.filter fun a : ι => S.restrict (h a) = f).card : ℝ≥0∞) *
          (((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞) *
            ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞)⁻¹) *
          (Fintype.card ι : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hYS_ne (ENNReal.natCast_ne_top _), mul_one]
    _ = ((Finset.univ.filter fun a : ι => S.restrict (h a) = f).card : ℝ≥0∞) *
          ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞) *
          (Fintype.card ι : ℝ≥0∞)⁻¹ * ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞)⁻¹ := by
        ring
    _ = ((Fintype.card Y ^ S.card : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [hcast, ENNReal.mul_inv_cancel hι_ne (ENNReal.natCast_ne_top _), one_mul]

/-- `k`-th elementary symmetric sum `S_k(z) = ∑_{|T| = k} ∏_{i ∈ T} z_i`. -/
private def elemSymm {ι : Type*} [Fintype ι] (k : ℕ) (z : ι → ℝ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ T, z i

/-- `k! * S_k(z) ≤ (∑ z_i)^k` for nonnegative `z`. -/
private theorem factorial_mul_elemSymm_le_pow {ι : Type*} [Fintype ι]
    (k : ℕ) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    (k.factorial : ℝ) * elemSymm k z ≤ (∑ i : ι, z i) ^ k := by
  classical
  -- Expand `(∑ i, z i)^k = ∑ f : Fin k → ι, ∏ j, z (f j)` and restrict to injective `f`.
  have hexp : (∑ i : ι, z i) ^ k = ∑ f : Fin k → ι, ∏ j : Fin k, z (f j) := by
    rw [Fintype.sum_pow]
  rw [hexp]
  -- Each `T ∈ powersetCard k univ` has `k!` injective maps `f : Fin k → ι` with `image f = T`.
  let injMaps : Finset (Fin k → ι) := Finset.univ.filter Function.Injective
  have hsub : ∑ f ∈ injMaps, ∏ j : Fin k, z (f j) ≤ ∑ f : Fin k → ι, ∏ j : Fin k, z (f j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => hz _
  refine le_trans ?_ hsub
  -- Group `injMaps` by `Finset.univ.image f ∈ powersetCard k univ`.
  have hgroup :
      ∑ f ∈ injMaps, ∏ j : Fin k, z (f j) =
      ∑ T ∈ (Finset.univ : Finset ι).powersetCard k,
        ∑ f ∈ injMaps.filter (fun f => Finset.univ.image f = T), ∏ j : Fin k, z (f j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → ι => Finset.univ.image f)]
    intro f hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_fin]
  rw [hgroup, elemSymm, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun T hT => ?_)
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hterm (f : Fin k → ι) (hf : f ∈ injMaps.filter (fun f => Finset.univ.image f = T)) :
      ∏ j : Fin k, z (f j) = ∏ i ∈ T, z i := by
    obtain ⟨hf_inj, hfim⟩ := Finset.mem_filter.mp hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf_inj).2
    rw [← hfim, Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Biject `injMaps.filter (image = T)` with `Equiv.Perm (Fin k)` via `T.equivFin`.
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let bij : Equiv.Perm (Fin k) → (Fin k → ι) := fun π j => (eT (π j)).1
  have hcard : (injMaps.filter (fun f => Finset.univ.image f = T)).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
    symm
    refine Finset.card_bij (fun π _ => bij π) (fun π _ => ?_) (fun π₁ _ π₂ _ h => ?_)
      (fun f hf => ?_)
    · rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun a b hab =>
        π.injective (eT.injective (Subtype.ext hab))⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, bij]
      constructor
      · rintro ⟨j, rfl⟩; exact (eT (π j)).2
      · intro hx; exact ⟨π.symm (eT.symm ⟨x, hx⟩), by simp⟩
    · apply Equiv.ext
      intro j
      have hj := congrFun h j
      exact eT.injective (Subtype.ext hj)
    · rw [Finset.mem_filter, Finset.mem_filter] at hf
      obtain ⟨⟨_, hinj⟩, himg⟩ := hf
      have hmem (j : Fin k) : f j ∈ T := by
        rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
      let g : Fin k → Fin k := fun j => eT.symm ⟨f j, hmem j⟩
      have hginj : Function.Injective g := fun a b hab =>
        hinj (congrArg Subtype.val (eT.symm.injective hab))
      let π : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨π, Finset.mem_univ _, ?_⟩
      funext j
      simp [bij, π, g]
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- Falling polynomial `P_k(t) = ∏_{j < k} (t - j)` is nonnegative, increasing, and convex on
`[k - 1, ∞)`. -/
private theorem fallingProd_convex_props (k : ℕ) (hk : 1 ≤ k) :
    (∀ t : ℝ, (k - 1 : ℝ) ≤ t → 0 ≤ ∏ j ∈ Finset.range k, (t - (j : ℝ))) ∧
    (∀ t₁ t₂ : ℝ, (k - 1 : ℝ) ≤ t₁ → t₁ ≤ t₂ →
      ∏ j ∈ Finset.range k, (t₁ - (j : ℝ)) ≤ ∏ j ∈ Finset.range k, (t₂ - (j : ℝ))) ∧
    (∀ t₁ t₂ r : ℝ, (k - 1 : ℝ) ≤ t₁ → (k - 1 : ℝ) ≤ t₂ → 0 ≤ r → r ≤ 1 →
      ∏ j ∈ Finset.range k, ((1 - r) * t₁ + r * t₂ - (j : ℝ)) ≤
        (1 - r) * (∏ j ∈ Finset.range k, (t₁ - (j : ℝ))) +
        r * (∏ j ∈ Finset.range k, (t₂ - (j : ℝ)))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun t ht => by simp at ht ⊢; linarith,
        fun t₁ t₂ _ h12 => by simpa using h12,
        fun t₁ t₂ r _ _ _ _ => by simp⟩
    | succ k' =>
      obtain ⟨hnn, hmono, hconv⟩ := ih (by omega)
      have hcast : ((k' + 1 + 1 : ℕ) : ℝ) - 1 = ((k' + 1 : ℕ) : ℝ) := by push_cast; ring
      have hle_prev (t : ℝ) (ht : ((k' + 1 + 1 : ℕ) : ℝ) - 1 ≤ t) :
          ((k' + 1 : ℕ) : ℝ) - 1 ≤ t := by linarith
      refine ⟨fun t ht => ?_, fun t₁ t₂ ht₁ h12 => ?_, fun t₁ t₂ r ht₁ ht₂ hr0 hr1 => ?_⟩
      · rw [Finset.prod_range_succ]
        exact mul_nonneg (hnn t (hle_prev t ht)) (by linarith [hcast])
      · conv_lhs => rw [Finset.prod_range_succ]
        conv_rhs => rw [Finset.prod_range_succ]
        have hsub_le : t₁ - ((k' + 1 : ℕ) : ℝ) ≤ t₂ - ((k' + 1 : ℕ) : ℝ) := by linarith
        have hsub_nn : 0 ≤ t₁ - ((k' + 1 : ℕ) : ℝ) := by linarith [hcast]
        exact mul_le_mul (hmono t₁ t₂ (hle_prev t₁ ht₁) h12) hsub_le hsub_nn
          (hnn t₂ (hle_prev t₂ (ht₁.trans h12)))
      · have hL : ∏ j ∈ Finset.range (k' + 1 + 1), ((1 - r) * t₁ + r * t₂ - (j : ℝ)) =
            (∏ j ∈ Finset.range (k' + 1), ((1 - r) * t₁ + r * t₂ - (j : ℝ))) *
              ((1 - r) * t₁ + r * t₂ - ((k' + 1 : ℕ) : ℝ)) := Finset.prod_range_succ _ _
        have hR1 : ∏ j ∈ Finset.range (k' + 1 + 1), (t₁ - (j : ℝ)) =
            (∏ j ∈ Finset.range (k' + 1), (t₁ - (j : ℝ))) * (t₁ - ((k' + 1 : ℕ) : ℝ)) :=
          Finset.prod_range_succ _ _
        have hR2 : ∏ j ∈ Finset.range (k' + 1 + 1), (t₂ - (j : ℝ)) =
            (∏ j ∈ Finset.range (k' + 1), (t₂ - (j : ℝ))) * (t₂ - ((k' + 1 : ℕ) : ℝ)) :=
          Finset.prod_range_succ _ _
        rw [hL, hR1, hR2]
        set a := ∏ j ∈ Finset.range (k' + 1), (t₁ - (j : ℝ))
        set b := ∏ j ∈ Finset.range (k' + 1), (t₂ - (j : ℝ))
        set c := t₁ - ((k' + 1 : ℕ) : ℝ)
        set d := t₂ - ((k' + 1 : ℕ) : ℝ)
        have ha : 0 ≤ a := hnn t₁ (hle_prev t₁ ht₁)
        have hb : 0 ≤ b := hnn t₂ (hle_prev t₂ ht₂)
        have hc : 0 ≤ c := by dsimp only [c]; linarith [hcast]
        have hd : 0 ≤ d := by dsimp only [d]; linarith [hcast]
        have hlin : (1 - r) * t₁ + r * t₂ - ((k' + 1 : ℕ) : ℝ) = (1 - r) * c + r * d := by
          dsimp only [c, d]; ring
        have hconv' := hconv t₁ t₂ r (hle_prev t₁ ht₁) (hle_prev t₂ ht₂) hr0 hr1
        have hprod_le :
            (∏ j ∈ Finset.range (k' + 1), ((1 - r) * t₁ + r * t₂ - (j : ℝ))) *
              ((1 - r) * c + r * d) ≤
            ((1 - r) * a + r * b) * ((1 - r) * c + r * d) :=
          mul_le_mul_of_nonneg_right hconv' (by nlinarith)
        have hdiff_nonneg : 0 ≤ (b - a) * (d - c) := by
          rcases le_total t₁ t₂ with h12 | h21
          · exact mul_nonneg (sub_nonneg.mpr (hmono t₁ t₂ (hle_prev t₁ ht₁) h12))
              (by dsimp only [c, d]; linarith)
          · have hba : b ≤ a := hmono t₂ t₁ (hle_prev t₂ ht₂) h21
            have hdc : d ≤ c := by dsimp only [c, d]; linarith
            nlinarith
        have hident :
            ((1 - r) * a + r * b) * ((1 - r) * c + r * d) =
            (1 - r) * (a * c) + r * (b * d) - r * (1 - r) * ((b - a) * (d - c)) := by ring
        have hpen : 0 ≤ r * (1 - r) * ((b - a) * (d - c)) :=
          mul_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr1)) hdiff_nonneg
        rw [hlin]
        linarith

/-- Falling factorial equals `k! * choose m k` for `m ≥ k - 1`. -/
private theorem fallingProd_nat_eq (m k : ℕ) :
    ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) = (k.factorial : ℝ) * (Nat.choose m k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    have hchoose : (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
      have h := Nat.add_one_mul_choose_eq m k
      -- `Nat.choose_succ_right_eq : choose m (k+1) * (k+1) = choose m k * (m - k)`
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    by_cases hmk : k ≤ m
    · have hreal : ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) =
          ((m : ℝ) - (k : ℝ)) * (Nat.choose m k : ℝ) := by
        have h1 : (((k + 1) * Nat.choose m (k + 1) : ℕ) : ℝ) =
            (((m - k) * Nat.choose m k : ℕ) : ℝ) := by exact_mod_cast hchoose
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hmk] at h1
      calc ((k.factorial : ℝ) * (Nat.choose m k : ℝ)) * ((m : ℝ) - (k : ℝ))
          = (k.factorial : ℝ) * (((m : ℝ) - (k : ℝ)) * (Nat.choose m k : ℝ)) := by ring
        _ = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ)) := by
            rw [← hreal]
        _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (Nat.choose m (k + 1) : ℝ) := by ring
    · push Not at hmk
      have hcz : Nat.choose m (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hzero : ∃ j ∈ Finset.range k, (m : ℝ) - (j : ℝ) = 0 :=
        ⟨m, Finset.mem_range.mpr hmk, sub_self _⟩
      have hprod0 : ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (sub_self _)
      rw [← ih, hprod0, hcz]
      ring

/-- Vertex lower bound on `elemSymm k z` for `z ∈ [0, 1]^ι` with `∑ z_i ≥ a ≥ k - 1`. -/
private theorem fallingProd_le_factorial_mul_elemSymm {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : (k - 1 : ℝ) ≤ a) :
    ∀ {z : ι → ℝ}, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → a ≤ ∑ i : ι, z i →
      ∏ j ∈ Finset.range k, (a - (j : ℝ)) ≤ (k.factorial : ℝ) * elemSymm k z := by
  classical
  intro z hz hsum
  -- Strong induction on the number of strictly fractional entries of `z`.
  let frac (w : ι → ℝ) : Finset ι := Finset.univ.filter fun i => 0 < w i ∧ w i < 1
  suffices ∀ n : ℕ, ∀ w : ι → ℝ, (frac w).card = n →
      (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) → a ≤ ∑ i : ι, w i →
      ∏ j ∈ Finset.range k, (a - (j : ℝ)) ≤ (k.factorial : ℝ) * elemSymm k w from
    this (frac z).card z rfl hz hsum
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hfrac hw hsumw
    by_cases h2 : 2 ≤ (frac w).card
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (frac w).card)
      -- WLOG `w i ≤ w j`.
      suffices hpush : ∀ p q : ι, p ∈ frac w → q ∈ frac w → p ≠ q → w p ≤ w q →
          ∏ j ∈ Finset.range k, (a - (j : ℝ)) ≤ (k.factorial : ℝ) * elemSymm k w by
        rcases le_total (w i) (w j) with hle | hle
        · exact hpush i j hi hj hij hle
        · exact hpush j i hj hi hij.symm hle
      intro p q hp hq hpq hwpq
      obtain ⟨hp0, hp1⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hq0, hq1⟩ := (Finset.mem_filter.mp hq).2
      let δ : ℝ := min (w p) (1 - w q)
      have hδ_pos : 0 < δ := lt_min hp0 (sub_pos.mpr hq1)
      let w' : ι → ℝ := Function.update (Function.update w p (w p - δ)) q (w q + δ)
      have hw'p : w' p = w p - δ := by
        simp [w', Function.update_of_ne hpq]
      have hw'q : w' q = w q + δ := by
        simp [w']
      have hw'other : ∀ l, l ≠ p → l ≠ q → w' l = w l := fun l hlp hlq => by
        simp [w', Function.update_of_ne hlq, Function.update_of_ne hlp]
      have hw'Icc : ∀ l, w' l ∈ Set.Icc (0 : ℝ) 1 := by
        intro l
        by_cases hlq : l = q
        · rw [hlq, hw'q]; exact ⟨by linarith, by linarith [min_le_right (w p) (1 - w q)]⟩
        · by_cases hlp : l = p
          · rw [hlp, hw'p]; exact ⟨by linarith [min_le_left (w p) (1 - w q)], by linarith⟩
          · rw [hw'other l hlp hlq]; exact hw l
      have hsumw' : ∑ l : ι, w' l = ∑ l : ι, w l := by
        have hsum_pq (f : ι → ℝ) :
            ∑ l : ι, f l = f p + f q + ∑ l ∈ (Finset.univ.erase p).erase q, f l := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
          ring
        rw [hsum_pq w', hsum_pq w, hw'p, hw'q]
        have hrest : ∑ l ∈ (Finset.univ.erase p).erase q, w' l =
            ∑ l ∈ (Finset.univ.erase p).erase q, w l :=
          Finset.sum_congr rfl fun l hl =>
            hw'other l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
        rw [hrest]
        ring
      have hfrac_lt : (frac w').card < n := by
        rw [← hfrac]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro l hl
          simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          by_cases hlq : l = q
          · subst hlq; exact ⟨hq0, hq1⟩
          · by_cases hlp : l = p
            · subst hlp; exact ⟨hp0, hp1⟩
            · rwa [hw'other l hlp hlq] at hl
        · intro heq
          rcases min_cases (w p) (1 - w q) with ⟨hδ, _⟩ | ⟨hδ, _⟩
          · have hp_not : p ∉ frac w' := by
              simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, hw'p]
              dsimp only [δ]
              rw [hδ]
              simp
            exact hp_not (heq ▸ hp)
          · have hq_not : q ∉ frac w' := by
              simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, hw'q]
              dsimp only [δ]
              rw [hδ]
              simp
            exact hq_not (heq ▸ hq)
      -- Show `elemSymm k w' ≤ elemSymm k w` by pairing `p ∈ T, q ∉ T` with `q ∈ T, p ∉ T`.
      have hSk_le : elemSymm k w' ≤ elemSymm k w := by
        -- Partition `powersetCard k univ` into `both`, `onlyP`, `onlyQ`, `neither`.
        let S := (Finset.univ : Finset ι).powersetCard k
        let swap : Finset ι → Finset ι := fun T =>
          if p ∈ T ∧ q ∉ T then insert q (T.erase p)
          else if q ∈ T ∧ p ∉ T then insert p (T.erase q)
          else T
        have hswap_invol : ∀ T, swap (swap T) = T := by
          intro T
          by_cases hpT : p ∈ T <;> by_cases hqT : q ∈ T
          · simp [swap, hpT, hqT]
          · have h1 : swap T = insert q (T.erase p) := by simp [swap, hpT, hqT]
            rw [h1]
            have hq1' : q ∈ insert q (T.erase p) := Finset.mem_insert_self _ _
            have hp1' : p ∉ insert q (T.erase p) := by simp [hpq]
            simp only [swap, hp1', hq1', false_and, ↓reduceIte, and_true, not_false_eq_true]
            ext x
            by_cases hxp : x = p
            · subst hxp; simp [hpT]
            · by_cases hxq : x = q
              · subst hxq; simp [hqT, hpq.symm]
              · simp [hxp, hxq]
          · have h1 : swap T = insert p (T.erase q) := by simp [swap, hpT, hqT]
            rw [h1]
            have hp1' : p ∈ insert p (T.erase q) := Finset.mem_insert_self _ _
            have hq1' : q ∉ insert p (T.erase q) := by simp [hpq.symm]
            simp only [swap, hp1', hq1', and_true, not_false_eq_true, ↓reduceIte]
            ext x
            by_cases hxp : x = p
            · subst hxp; simp [hpT, hpq]
            · by_cases hxq : x = q
              · subst hxq; simp [hqT]
              · simp [hxp, hxq]
          · simp [swap, hpT, hqT]
        have hswap_mem : ∀ T ∈ S, swap T ∈ S := by
          intro T hT
          rw [Finset.mem_powersetCard] at hT ⊢
          refine ⟨Finset.subset_univ _, ?_⟩
          by_cases hpT : p ∈ T <;> by_cases hqT : q ∈ T
          · simp [swap, hpT, hqT, hT.2]
          · simp only [swap, hpT, hqT, not_false_eq_true, and_self, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (by simp [hqT]), Finset.card_erase_of_mem hpT]
            have : 1 ≤ T.card := Finset.one_le_card.mpr ⟨p, hpT⟩
            omega
          · simp only [swap, hpT, hqT, false_and, ↓reduceIte, and_true, not_false_eq_true]
            rw [Finset.card_insert_of_notMem (by simp [hpT]), Finset.card_erase_of_mem hqT]
            have : 1 ≤ T.card := Finset.one_le_card.mpr ⟨q, hqT⟩
            omega
          · simp [swap, hpT, hqT, hT.2]
        -- Compare `∏_{i ∈ T} w' i + ∏_{i ∈ swap T} w' i ≤ ∏_{i ∈ T} w i + ∏_{i ∈ swap T} w i`.
        have hpair_le : ∀ T ∈ S,
            (∏ l ∈ T, w' l) + (∏ l ∈ swap T, w' l) ≤ (∏ l ∈ T, w l) + (∏ l ∈ swap T, w l) := by
          intro T _
          by_cases hpT : p ∈ T <;> by_cases hqT : q ∈ T
          · simp only [swap, hpT, hqT, not_true_eq_false, and_false, ↓reduceIte]
            suffices ∏ l ∈ T, w' l ≤ ∏ l ∈ T, w l by linarith
            rw [← Finset.mul_prod_erase T w' hpT,
              ← Finset.mul_prod_erase (T.erase p) w' (Finset.mem_erase.mpr ⟨hpq.symm, hqT⟩),
              ← Finset.mul_prod_erase T w hpT,
              ← Finset.mul_prod_erase (T.erase p) w (Finset.mem_erase.mpr ⟨hpq.symm, hqT⟩),
              ← mul_assoc, ← mul_assoc, hw'p, hw'q]
            have hrest : ∏ l ∈ (T.erase p).erase q, w' l = ∏ l ∈ (T.erase p).erase q, w l :=
              Finset.prod_congr rfl fun l hl =>
                hw'other l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                  (Finset.mem_erase.mp hl).1
            rw [hrest]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun l _ => (hw l).1)
            nlinarith
          · have hsw : swap T = insert q (T.erase p) := by simp [swap, hpT, hqT]
            rw [hsw, ← Finset.mul_prod_erase T w' hpT, ← Finset.mul_prod_erase T w hpT,
              Finset.prod_insert (by simp [hqT]), Finset.prod_insert (by simp [hqT]),
              hw'p, hw'q]
            have hrest : ∏ l ∈ T.erase p, w' l = ∏ l ∈ T.erase p, w l :=
              Finset.prod_congr rfl fun l hl =>
                hw'other l (Finset.mem_erase.mp hl).1
                  fun hlq => hqT (hlq ▸ (Finset.mem_erase.mp hl).2)
            rw [hrest]
            linarith
          · have hsw : swap T = insert p (T.erase q) := by simp [swap, hpT, hqT]
            rw [hsw, ← Finset.mul_prod_erase T w' hqT, ← Finset.mul_prod_erase T w hqT,
              Finset.prod_insert (by simp [hpT]), Finset.prod_insert (by simp [hpT]),
              hw'p, hw'q]
            have hrest : ∏ l ∈ T.erase q, w' l = ∏ l ∈ T.erase q, w l :=
              Finset.prod_congr rfl fun l hl =>
                hw'other l (fun hlp => hpT (hlp ▸ (Finset.mem_erase.mp hl).2))
                  (Finset.mem_erase.mp hl).1
            rw [hrest]
            linarith
          · simp only [swap, hpT, hqT, false_and, ↓reduceIte]
            have heq : ∏ l ∈ T, w' l = ∏ l ∈ T, w l :=
              Finset.prod_congr rfl fun l hl =>
                hw'other l (fun hlp => hpT (hlp ▸ hl)) (fun hlq => hqT (hlq ▸ hl))
            rw [heq]
        have hsum_swap (f : ι → ℝ) :
            ∑ T ∈ S, ∏ l ∈ swap T, f l = ∑ T ∈ S, ∏ l ∈ T, f l :=
          Finset.sum_nbij swap hswap_mem
            (fun a _ b _ h => by simpa [hswap_invol] using congrArg swap h)
            (fun T hT => ⟨swap T, hswap_mem T hT, hswap_invol T⟩)
            (fun _ _ => rfl)
        have h2le :
            ∑ T ∈ S, ((∏ l ∈ T, w' l) + (∏ l ∈ swap T, w' l)) ≤
            ∑ T ∈ S, ((∏ l ∈ T, w l) + (∏ l ∈ swap T, w l)) :=
          Finset.sum_le_sum hpair_le
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_swap w', hsum_swap w] at h2le
        unfold elemSymm
        linarith
      exact (ih (frac w').card hfrac_lt w' rfl hw'Icc (hsumw' ▸ hsumw)).trans
        (mul_le_mul_of_nonneg_left hSk_le (Nat.cast_nonneg _))
    · -- Base case: at most 1 fractional coordinate.
      push Not at h2
      let ones : Finset ι := Finset.univ.filter fun i => w i = 1
      let m := ones.card
      -- Either `frac w = ∅` or `frac w = {i₀}`.
      have hbase : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
          ∑ i : ι, w i = (m : ℝ) + r ∧
          elemSymm k w = (Nat.choose m k : ℝ) + r * (Nat.choose m (k - 1) : ℝ) := by
        rcases (frac w).eq_empty_or_nonempty with hfrac_empty | ⟨i₀, hi₀⟩
        · have hzero_out : ∀ i, i ∉ ones → w i = 0 := by
            intro i h1
            have hnot1 : w i ≠ 1 := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hnotf : i ∉ frac w := by rw [hfrac_empty]; simp
            simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_lt] at hnotf
            rcases hnotf with hle0 | hge1
            · linarith [(hw i).1]
            · exact (hnot1 (le_antisymm (hw i).2 hge1)).elim
          refine ⟨0, le_rfl, zero_lt_one, ?_, ?_⟩
          · rw [add_zero]
            have hsum_eq : ∑ i : ι, w i = ∑ i ∈ ones, w i :=
              (Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => hzero_out i hnot).symm
            rw [hsum_eq, Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          · rw [zero_mul, add_zero]
            unfold elemSymm
            have hsub : ones.powersetCard k ⊆ (Finset.univ : Finset ι).powersetCard k :=
              Finset.powersetCard_mono (Finset.subset_univ _)
            have hSk : ∑ T ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ T, w i =
                ∑ T ∈ ones.powersetCard k, ∏ i ∈ T, w i := by
              symm
              refine Finset.sum_subset hsub fun T hT hnot => ?_
              have hnot_sub : ¬ T ⊆ ones := fun h =>
                hnot (Finset.mem_powersetCard.mpr ⟨h, (Finset.mem_powersetCard.mp hT).2⟩)
              rw [Finset.not_subset] at hnot_sub
              obtain ⟨x, hxT, hxnot⟩ := hnot_sub
              exact Finset.prod_eq_zero hxT (hzero_out x hxnot)
            have hcongr : ∑ T ∈ ones.powersetCard k, ∏ i ∈ T, w i =
                ∑ _T ∈ ones.powersetCard k, (1 : ℝ) :=
              Finset.sum_congr rfl fun T hT => Finset.prod_eq_one fun i hi =>
                (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hi)).2
            rw [hSk, hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
        · have hfrac_eq : frac w = {i₀} := by
            refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hi₀)
            intro x hx
            rw [Finset.mem_singleton]
            exact Finset.card_le_one.mp (by omega : (frac w).card ≤ 1) x hx i₀ hi₀
          obtain ⟨hr0, hr1⟩ := (Finset.mem_filter.mp hi₀).2
          refine ⟨w i₀, hr0.le, hr1, ?_, ?_⟩
          · -- Sum equals `m + w i₀`.
            have hdisj : Disjoint ones {i₀} := by
              rw [Finset.disjoint_singleton_right]
              intro hmem
              have h1 : w i₀ = 1 := (Finset.mem_filter.mp hmem).2
              linarith
            have hsum_eq : ∑ i : ι, w i = ∑ i ∈ ones ∪ {i₀}, w i := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
              have hnot1 : w i ≠ 1 :=
                fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  h⟩))
              have hnoti : i ≠ i₀ :=
                fun h => hnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
              have hnotf : i ∉ frac w := by rw [hfrac_eq]; simpa using hnoti
              simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
                not_lt] at hnotf
              rcases hnotf with hle0 | hge1
              · linarith [(hw i).1]
              · exact (hnot1 (le_antisymm (hw i).2 hge1)).elim
            rw [hsum_eq, Finset.sum_union hdisj, Finset.sum_singleton]
            have hones : ∑ i ∈ ones, w i = (m : ℝ) := by
              rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const,
                nsmul_eq_mul, mul_one]
            rw [hones]
          · -- `elemSymm k w = choose m k + w i₀ * choose m (k - 1)`.
            have hdisj : Disjoint ones {i₀} := by
              rw [Finset.disjoint_singleton_right]
              intro hmem
              linarith [(Finset.mem_filter.mp hmem).2]
            have hzero_out : ∀ i, i ∉ ones → i ≠ i₀ → w i = 0 := by
              intro i h1 h2'
              have hnot1 : w i ≠ 1 := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hnotf : i ∉ frac w := by rw [hfrac_eq]; simpa using h2'
              simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
                not_lt] at hnotf
              rcases hnotf with hle0 | hge1
              · linarith [(hw i).1]
              · exact (hnot1 (le_antisymm (hw i).2 hge1)).elim
            -- Only subsets of `ones ∪ {i₀}` contribute.
            let A := ones.powersetCard k
            let B := (ones.powersetCard (k - 1)).image (insert i₀)
            have hAB_disj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro T hTA hTB
              obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hTB
              have hi₀T : i₀ ∈ insert i₀ U := Finset.mem_insert_self _ _
              have hi₀1 : i₀ ∈ ones := (Finset.mem_powersetCard.mp hTA).1 hi₀T
              linarith [(Finset.mem_filter.mp hi₀1).2]
            have hAB_sub : A ∪ B ⊆ (Finset.univ : Finset ι).powersetCard k := by
              intro T hT
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              rcases Finset.mem_union.mp hT with hA | hB
              · exact (Finset.mem_powersetCard.mp hA).2
              · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hB
                obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
                have hnot : i₀ ∉ U := fun h =>
                  Finset.disjoint_left.mp hdisj (hUsub h) (Finset.mem_singleton_self _)
                rw [Finset.card_insert_of_notMem hnot, hUcard]
                omega
            have hSk : elemSymm k w = ∑ T ∈ A ∪ B, ∏ i ∈ T, w i := by
              unfold elemSymm
              symm
              refine Finset.sum_subset hAB_sub fun T hT hnot => ?_
              by_cases hsubT : T ⊆ ones ∪ {i₀}
              · exfalso
                by_cases hi₀T : i₀ ∈ T
                · apply hnot
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T.erase i₀, ?_,
                    Finset.insert_erase hi₀T⟩)
                  rw [Finset.mem_powersetCard]
                  refine ⟨fun x hx => ?_, ?_⟩
                  · have hxT := Finset.mem_erase.mp hx
                    rcases Finset.mem_union.mp (hsubT hxT.2) with h1 | h2'
                    · exact h1
                    · exact (hxT.1 (Finset.mem_singleton.mp h2')).elim
                  · rw [Finset.card_erase_of_mem hi₀T, (Finset.mem_powersetCard.mp hT).2]
                · apply hnot
                  refine Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨fun x hx => ?_,
                    (Finset.mem_powersetCard.mp hT).2⟩)
                  rcases Finset.mem_union.mp (hsubT hx) with h1 | h2'
                  · exact h1
                  · exact (hi₀T (Finset.mem_singleton.mp h2' ▸ hx)).elim
              · rw [Finset.not_subset] at hsubT
                obtain ⟨x, hxT, hxnot⟩ := hsubT
                exact Finset.prod_eq_zero hxT (hzero_out x
                  (fun h => hxnot (Finset.mem_union_left _ h))
                  (fun h => hxnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
            rw [hSk, Finset.sum_union hAB_disj]
            have hA_sum : ∑ T ∈ A, ∏ i ∈ T, w i = (Nat.choose m k : ℝ) := by
              have hcongr : ∑ T ∈ A, ∏ i ∈ T, w i = ∑ _T ∈ A, (1 : ℝ) :=
                Finset.sum_congr rfl fun T hT => Finset.prod_eq_one fun i hi =>
                  (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hi)).2
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
            have hB_sum : ∑ T ∈ B, ∏ i ∈ T, w i = w i₀ * (Nat.choose m (k - 1) : ℝ) := by
              rw [Finset.sum_image]
              · have hcongr : ∑ U ∈ ones.powersetCard (k - 1), ∏ i ∈ insert i₀ U, w i =
                    ∑ _U ∈ ones.powersetCard (k - 1), w i₀ :=
                  Finset.sum_congr rfl fun U hU => by
                    have hnot : i₀ ∉ U := fun h => Finset.disjoint_left.mp hdisj
                      ((Finset.mem_powersetCard.mp hU).1 h) (Finset.mem_singleton_self _)
                    rw [Finset.prod_insert hnot, Finset.prod_eq_one fun i hi =>
                      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hU).1 hi)).2, mul_one]
                rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
              · intro U₁ hU₁ U₂ hU₂ heq
                have hn1 : i₀ ∉ U₁ := fun h => Finset.disjoint_left.mp hdisj
                  ((Finset.mem_powersetCard.mp hU₁).1 h) (Finset.mem_singleton_self _)
                have hn2 : i₀ ∉ U₂ := fun h => Finset.disjoint_left.mp hdisj
                  ((Finset.mem_powersetCard.mp hU₂).1 h) (Finset.mem_singleton_self _)
                have := congrArg (fun S => S.erase i₀) heq
                simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
            rw [hA_sum, hB_sum]
      obtain ⟨r, hr0, hr1, hsum_mr, hSk_mr⟩ := hbase
      have hm_ge : k - 1 ≤ m := by
        have hreal : ((k - 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by
          rw [Nat.cast_sub hk, Nat.cast_one]
          linarith
        have hnat : k - 1 < m + 1 := by exact_mod_cast hreal
        omega
      have hm_ge_real : (k - 1 : ℝ) ≤ (m : ℝ) := by
        have : ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        rwa [Nat.cast_sub hk, Nat.cast_one] at this
      obtain ⟨_, hmono, hconv⟩ := fallingProd_convex_props k hk
      -- Linear interpolation of `fallingProd` at `m` and `m + 1` equals `k! * (C(m,k) + r
      -- C(m,k-1))`.
      have hlin_interp :
          (1 - r) * (∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ))) +
            r * (∏ j ∈ Finset.range k, (((m + 1 : ℕ) : ℝ) - (j : ℝ))) =
          (k.factorial : ℝ) * ((Nat.choose m k : ℝ) + r * (Nat.choose m (k - 1) : ℝ)) := by
        rw [fallingProd_nat_eq m k, fallingProd_nat_eq (m + 1) k]
        have hpascal : Nat.choose (m + 1) k = Nat.choose m k + Nat.choose m (k - 1) := by
          cases k with
          | zero => omega
          | succ k' => rw [Nat.choose_succ_succ, Nat.add_sub_cancel, add_comm]
        rw [hpascal, Nat.cast_add]
        ring
      calc ∏ j ∈ Finset.range k, (a - (j : ℝ))
          ≤ ∏ j ∈ Finset.range k, (((m : ℝ) + r) - (j : ℝ)) :=
            hmono a ((m : ℝ) + r) ha (by linarith)
        _ = ∏ j ∈ Finset.range k, ((1 - r) * (m : ℝ) + r * ((m + 1 : ℕ) : ℝ) - (j : ℝ)) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            push_cast; ring
        _ ≤ (1 - r) * (∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ))) +
              r * (∏ j ∈ Finset.range k, (((m + 1 : ℕ) : ℝ) - (j : ℝ))) :=
            hconv (m : ℝ) ((m + 1 : ℕ) : ℝ) r hm_ge_real (by push_cast; linarith) hr0 hr1.le
        _ = (k.factorial : ℝ) * elemSymm k w := by rw [hlin_interp, hSk_mr]

/-- Analytic log-sum step for the Schmidt–Siegel–Srinivasan bound: for `mean > 0`, `γ > 0`,
`a = (1 + γ) * mean`, and `k = ⌈mean * γ⌉₊`,
`∏_{j < k} (mean / (a - j)) ≤ exp(mean * (γ - (1 + γ) log(1 + γ)))`. -/
private theorem sss_prod_le_exp {mean γ : ℝ} (hmean : 0 < mean) (hγ : 0 < γ) :
    let a := (1 + γ) * mean
    let k := ⌈mean * γ⌉₊
    ∏ j ∈ Finset.range k, (mean / (a - (j : ℝ))) ≤
      Real.exp (mean * (γ - (1 + γ) * Real.log (1 + γ))) := by
  intro a k
  have hmγ : 0 < mean * γ := mul_pos hmean hγ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hmγ).ne'
  have hk_sub_lt : ((k - 1 : ℕ) : ℝ) < mean * γ := by
    have hpos : (k : ℝ) - 1 < mean * γ := by
      by_contra hge
      push Not at hge
      have hceil : k ≤ k - 1 := Nat.ceil_le.mpr (by rwa [Nat.cast_sub hk1, Nat.cast_one])
      omega
    rwa [Nat.cast_sub hk1, Nat.cast_one]
  have hle_k : mean * γ ≤ (k : ℝ) := Nat.le_ceil _
  -- Every denominator `a - j > mean > 0` for `j < k`.
  have hden_gt : ∀ j ∈ Finset.range k, mean < a - (j : ℝ) := by
    intro j hj
    have hj_le : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
    have hj_real : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
    dsimp only [a]; linarith
  have hterm_pos : ∀ j ∈ Finset.range k, 0 < mean / (a - (j : ℝ)) := fun j hj =>
    div_pos hmean (hmean.trans (hden_gt j hj))
  -- Take `Real.log` of the product.
  rw [← Real.exp_log (Finset.prod_pos hterm_pos), Real.exp_le_exp,
    Real.log_prod fun j hj => (hterm_pos j hj).ne']
  -- Define antiderivative `F(t) = (a - t) * log ((a - t) / mean) - (a - t)` on `[0, mean * γ]`.
  let F : ℝ → ℝ := fun t => (a - t) * Real.log ((a - t) / mean) - (a - t)
  let g : ℝ → ℝ := fun t => Real.log (mean / (a - t))
  have hderiv : ∀ t : ℝ, t < a → HasDerivAt F (g t) t := by
    intro t ht
    have hpos : 0 < a - t := sub_pos.mpr ht
    have h1 : HasDerivAt (fun s => a - s) (-1) t := by
      have h := (hasDerivAt_const t a).sub (hasDerivAt_id t)
      rw [zero_sub] at h
      exact h
    have h2 : HasDerivAt (fun s => (a - s) / mean) (-1 / mean) t := h1.div_const mean
    have h3 : HasDerivAt (fun s => Real.log ((a - s) / mean))
        ((-1 / mean) / ((a - t) / mean)) t := h2.log (div_pos hpos hmean).ne'
    have h4 : HasDerivAt (fun s => (a - s) * Real.log ((a - s) / mean))
        ((-1) * Real.log ((a - t) / mean) + (a - t) * ((-1 / mean) / ((a - t) / mean))) t :=
      h1.mul h3
    have h5 := h4.sub h1
    have heq : (-1) * Real.log ((a - t) / mean) +
        (a - t) * ((-1 / mean) / ((a - t) / mean)) - (-1) = g t := by
      dsimp only [g]
      have hsimp : (a - t) * ((-1 / mean) / ((a - t) / mean)) = -1 := by
        field_simp [hpos.ne', hmean.ne']
      rw [hsimp, Real.log_div hmean.ne' hpos.ne', Real.log_div hpos.ne' hmean.ne']
      ring
    rwa [heq] at h5
  have hg_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → t₂ < a → g t₁ ≤ g t₂ := by
    intro t₁ t₂ h12 h2a
    dsimp only [g]
    refine Real.log_le_log (div_pos hmean (by linarith)) ?_
    exact div_le_div_of_nonneg_left hmean.le (sub_pos.mpr h2a) (by linarith)
  have hg_nonpos : ∀ t : ℝ, t ≤ mean * γ → g t ≤ 0 := by
    intro t ht
    dsimp only [g]
    have hat : mean ≤ a - t := by dsimp only [a]; linarith
    refine Real.log_nonpos (div_pos hmean (by linarith)).le ?_
    exact (div_le_one (by linarith)).mpr hat
  -- Bound each term `j < k - 1` by `F(j+1) - F(j)` and `j = k - 1` by `F(mean * γ) - F(k - 1)`.
  have hstep_mid : ∀ j : ℕ, j < k - 1 → g (j : ℝ) ≤ F ((j + 1 : ℕ) : ℝ) - F (j : ℝ) := by
    intro j hj
    have hj1_lt : ((j + 1 : ℕ) : ℝ) < a := by
      have : j + 1 ≤ k - 1 := by omega
      have hle : ((j + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      dsimp only [a]; linarith
    have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hlt
      (fun x hx => (hderiv x (lt_of_le_of_lt hx.2 hj1_lt)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans hx.2 hj1_lt))
    have hdiff1 : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [hdiff1, div_one] at hslope
    rw [← hslope]
    exact hg_mono (j : ℝ) c hc.1.le (lt_trans hc.2 hj1_lt)
  have hstep_last : g ((k - 1 : ℕ) : ℝ) ≤ F (mean * γ) - F ((k - 1 : ℕ) : ℝ) := by
    have hmγ_lt_a : mean * γ < a := by dsimp only [a]; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hk_sub_lt
      (fun x hx => (hderiv x (lt_of_le_of_lt hx.2 hmγ_lt_a)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans hx.2 hmγ_lt_a))
    set θ : ℝ := mean * γ - ((k - 1 : ℕ) : ℝ)
    have hθ_pos : 0 < θ := sub_pos.mpr hk_sub_lt
    have hθ_le : θ ≤ 1 := by
      dsimp only [θ]
      rw [Nat.cast_sub hk1, Nat.cast_one]
      linarith
    have hFdiff : F (mean * γ) - F ((k - 1 : ℕ) : ℝ) = θ * g c := by
      rw [eq_div_iff hθ_pos.ne'] at hslope
      linarith
    rw [hFdiff]
    have hgc : g ((k - 1 : ℕ) : ℝ) ≤ g c := hg_mono _ _ hc.1.le (lt_trans hc.2 hmγ_lt_a)
    have hgk_nonpos : g ((k - 1 : ℕ) : ℝ) ≤ 0 := hg_nonpos _ hk_sub_lt.le
    calc g ((k - 1 : ℕ) : ℝ)
        ≤ θ * g ((k - 1 : ℕ) : ℝ) := by nlinarith
      _ ≤ θ * g c := mul_le_mul_of_nonneg_left hgc hθ_pos.le
  -- Telescope the sum over `Finset.range k = range (k - 1) ∪ {k - 1}`.
  have hsplit : ∑ j ∈ Finset.range k, g (j : ℝ) =
      (∑ j ∈ Finset.range (k - 1), g (j : ℝ)) + g ((k - 1 : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, Finset.sum_range_succ]
  have htelescope : ∑ j ∈ Finset.range (k - 1), (F ((j + 1 : ℕ) : ℝ) - F (j : ℝ)) =
      F ((k - 1 : ℕ) : ℝ) - F 0 := by
    have := Finset.sum_range_sub (fun j : ℕ => F (j : ℝ)) (k - 1)
    simpa using this
  have hsum_le : ∑ j ∈ Finset.range k, g (j : ℝ) ≤ F (mean * γ) - F 0 := by
    rw [hsplit]
    have hmid : ∑ j ∈ Finset.range (k - 1), g (j : ℝ) ≤ F ((k - 1 : ℕ) : ℝ) - F 0 := by
      rw [← htelescope]
      exact Finset.sum_le_sum fun j hj => hstep_mid j (Finset.mem_range.mp hj)
    linarith
  have hFval : F (mean * γ) - F 0 = mean * (γ - (1 + γ) * Real.log (1 + γ)) := by
    dsimp only [F, a]
    have h1 : (1 + γ) * mean - mean * γ = mean := by ring
    have h2 : (1 + γ) * mean - 0 = (1 + γ) * mean := sub_zero _
    rw [h1, h2, div_self hmean.ne', Real.log_one, mul_div_cancel_right₀ _ hmean.ne']
    ring
  simpa only [g, hFval] using hsum_le

/-- Schmidt–Siegel–Srinivasan Chernoff-style upper tail bound for general `[0, 1]`-valued
`d`-wise independent random variables `ω : ι → α` and functions `f i : α → ℝ` with mean
`μ = ∑ E[f i (ω i)] > 0`, `γ > 0`, and `μ * γ ≤ d`:
`Pr[∑ f i (ω i) ≥ (1 + γ) μ] ≤ exp(μ (γ - (1 + γ) log(1 + γ)))`. -/
theorem sss_tail_bound_real {ι α : Type*} [Fintype ι] [Fintype α]
    {d : ℕ} {μ : PMF (ι → α)} (hd : IsDWiseIndependent d μ)
    (f : ι → α → ℝ) (hf : ∀ i a, f i a ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hmean_pos : 0 < ∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a)
    (hd_ge : (∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a) * γ ≤ (d : ℝ)) :
    (μ.toOuterMeasure
        {ω | (1 + γ) * (∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a) ≤
          ∑ i : ι, f i (ω i)}).toReal ≤
      Real.exp ((∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a) *
        (γ - (1 + γ) * Real.log (1 + γ))) := by
  classical
  set mean := ∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a
  set a_thr := (1 + γ) * mean
  set k := ⌈mean * γ⌉₊
  have hmγ : 0 < mean * γ := mul_pos hmean_pos hγ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hmγ).ne'
  have hkd : k ≤ d := Nat.ceil_le.mpr hd_ge
  have hk_sub_lt : ((k - 1 : ℕ) : ℝ) < mean * γ := by
    have hlt : (k : ℝ) - 1 < mean * γ := by
      by_contra hge
      push Not at hge
      have hceil : k ≤ k - 1 := Nat.ceil_le.mpr (by rwa [Nat.cast_sub hk1, Nat.cast_one])
      omega
    rwa [Nat.cast_sub hk1, Nat.cast_one]
  have ha_ge : (k - 1 : ℝ) ≤ a_thr := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    dsimp only [a_thr]; linarith
  let Z (ω : ι → α) (i : ι) : ℝ := f i (ω i)
  let p (i : ι) : ℝ := ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a
  -- Step 1: By `d`-wise independence, `E[S_k(Z)] = S_k(p)`.
  have hexp_Sk : ∑ ω : ι → α, (μ ω).toReal * elemSymm k (Z ω) = elemSymm k p := by
    simp only [elemSymm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTcard : T.card ≤ d := (Finset.mem_powersetCard.mp hT).2.le.trans hkd
    have hind := hd T hTcard
    have hmap := Cslib.Probability.PMF.sum_map_mul μ T.restrict
      (fun v : T → α => ∏ i : T, f i.1 (v i))
    have hlhs :
        ∑ ω : ι → α, (μ ω).toReal * ∏ i ∈ T, Z ω i =
        ∑ ω : ι → α, (μ ω).toReal * ∏ i : T, f i.1 (T.restrict ω i) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      rw [← Finset.prod_coe_sort T (fun i => f i (ω i))]
      rfl
    rw [hlhs, ← hmap, hind]
    have hprod_sum :
        ∑ v : T → α, ((Cslib.Probability.PMF.pi fun i : T => μ.map (fun ω => ω i.1)) v).toReal *
          ∏ i : T, f i.1 (v i) =
        ∏ i : T, ∑ a : α, ((μ.map (fun ω => ω i.1)) a).toReal * f i.1 a := by
      simp_rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun (i : T) (a : α) =>
        ((μ.map (fun ω => ω i.1)) a).toReal * f i.1 a)).symm
    rw [hprod_sum, Finset.prod_coe_sort T p]
  -- Step 2: Upper bound `k! * E[S_k(Z)] ≤ mean^k`.
  have hupper : (k.factorial : ℝ) * ∑ ω : ι → α, (μ ω).toReal * elemSymm k (Z ω) ≤ mean ^ k := by
    rw [hexp_Sk]
    exact factorial_mul_elemSymm_le_pow k fun i =>
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf i a).1
  -- Step 3: Markov lower bound using `fallingProd_le_factorial_mul_elemSymm`.
  have hlower :
      (∏ j ∈ Finset.range k, (a_thr - (j : ℝ))) *
        (μ.toOuterMeasure {ω | a_thr ≤ ∑ i : ι, Z ω i}).toReal ≤
      (k.factorial : ℝ) * ∑ ω : ι → α, (μ ω).toReal * elemSymm k (Z ω) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · have hv := fallingProd_le_factorial_mul_elemSymm hk1 ha_ge (fun i => hf i (ω i)) hω
      rw [mul_comm (k.factorial : ℝ), mul_assoc, mul_comm (elemSymm k (Z ω)), mul_comm]
      exact mul_le_mul_of_nonneg_left hv ENNReal.toReal_nonneg
    · rw [mul_zero]
      have hSk_nn : 0 ≤ elemSymm k (Z ω) := Finset.sum_nonneg fun _ _ =>
        Finset.prod_nonneg fun i _ => (hf i (ω i)).1
      positivity
  -- Step 4: Divide by `∏_{j < k} (a_thr - j) > 0` and apply `sss_prod_le_exp`.
  have hfall_pos : 0 < ∏ j ∈ Finset.range k, (a_thr - (j : ℝ)) := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
    have hj_real : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
    dsimp only [a_thr]; linarith
  have hdiv :
      (μ.toOuterMeasure {ω | a_thr ≤ ∑ i : ι, Z ω i}).toReal ≤
      ∏ j ∈ Finset.range k, (mean / (a_thr - (j : ℝ))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      le_div_iff₀ hfall_pos, mul_comm]
    exact hlower.trans hupper
  exact hdiv.trans (sss_prod_le_exp hmean_pos hγ)

/-- Simplified `exp(-γ^2 μ / (2 + γ))` form of the Schmidt–Siegel–Srinivasan tail bound for
general `[0, 1]`-valued random variables. -/
theorem sss_tail_bound_real_exp_div {ι α : Type*} [Fintype ι] [Fintype α]
    {d : ℕ} {μ : PMF (ι → α)} (hd : IsDWiseIndependent d μ)
    (f : ι → α → ℝ) (hf : ∀ i a, f i a ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hmean_pos : 0 < ∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a)
    (hd_ge : (∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a) * γ ≤ (d : ℝ)) :
    (μ.toOuterMeasure
        {ω | (1 + γ) * (∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a) ≤
          ∑ i : ι, f i (ω i)}).toReal ≤
      Real.exp (-(γ ^ 2 * (∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a) /
        (2 + γ))) := by
  set mean := ∑ i : ι, ∑ a : α, ((μ.map (fun ω => ω i)) a).toReal * f i a
  refine (sss_tail_bound_real hd f hf hγ hmean_pos hd_ge).trans (Real.exp_le_exp.mpr ?_)
  calc mean * (γ - (1 + γ) * Real.log (1 + γ))
      ≤ mean * (γ - (1 + γ) * (2 * γ / (γ + 2))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hγ.le) (by linarith)) γ)
          hmean_pos.le
    _ = -(γ ^ 2 * mean / (2 + γ)) := by
        have h2γ : (0 : ℝ) < 2 + γ := by linarith
        field_simp [h2γ.ne']
        ring

/-- Weighted Boolean form of the Schmidt–Siegel–Srinivasan tail bound: specialization of
`sss_tail_bound_real` to weighted Boolean indicators `w i * 1[ω i = true]`. -/
theorem sss_tail_bound_weighted {ι : Type*} [Fintype ι]
    {d : ℕ} {μ : PMF (ι → Bool)} (hd : IsDWiseIndependent d μ)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hmean_pos : 0 < ∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i)
    (hd_ge : (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i) * γ ≤ (d : ℝ)) :
    (μ.toOuterMeasure
        {ω | (1 + γ) * (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i) ≤
          ∑ i : ι, if ω i then w i else 0}).toReal ≤
      Real.exp ((∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i) *
        (γ - (1 + γ) * Real.log (1 + γ))) := by
  have hmean_eq :
      ∑ i : ι, ∑ b : Bool, ((μ.map (fun ω => ω i)) b).toReal * (if b then w i else 0) =
      ∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp
  have h := sss_tail_bound_real hd (fun i b => if b then w i else 0)
    (fun i b => by cases b with | false => exact ⟨le_rfl, zero_le_one⟩ | true => exact hw i) hγ
    (hmean_eq.symm ▸ hmean_pos) (hmean_eq.symm ▸ hd_ge)
  simpa only [hmean_eq] using h

/-- Simplified `exp(-γ^2 μ / (2 + γ))` form of the weighted Boolean Schmidt–Siegel–Srinivasan tail
bound. -/
theorem sss_tail_bound_weighted_exp_div {ι : Type*} [Fintype ι]
    {d : ℕ} {μ : PMF (ι → Bool)} (hd : IsDWiseIndependent d μ)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hmean_pos : 0 < ∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i)
    (hd_ge : (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i) * γ ≤ (d : ℝ)) :
    (μ.toOuterMeasure
        {ω | (1 + γ) * (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i) ≤
          ∑ i : ι, if ω i then w i else 0}).toReal ≤
      Real.exp (-(γ ^ 2 * (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i) / (2 + γ))) := by
  have hmean_eq :
      ∑ i : ι, ∑ b : Bool, ((μ.map (fun ω => ω i)) b).toReal * (if b then w i else 0) =
      ∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp
  have h := sss_tail_bound_real_exp_div hd (fun i b => if b then w i else 0)
    (fun i b => by cases b with | false => exact ⟨le_rfl, zero_le_one⟩ | true => exact hw i) hγ
    (hmean_eq.symm ▸ hmean_pos) (hmean_eq.symm ▸ hd_ge)
  simpa only [hmean_eq] using h

/-- Schmidt–Siegel–Srinivasan tail bound: unweighted
Chernoff-style upper tail for `d`-wise independent `{0, 1}` random variables. -/
theorem sss_tail_bound {ι : Type*} [Fintype ι]
    {d : ℕ} {μ : PMF (ι → Bool)} (hd : IsDWiseIndependent d μ)
    {γ : ℝ} (hγ : 0 < γ)
    (hmean_pos : 0 < ∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal)
    (hd_ge : (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal) * γ ≤ (d : ℝ)) :
    (μ.toOuterMeasure
        {ω | (1 + γ) * (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal) ≤
          ∑ i : ι, if ω i then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(γ ^ 2 * (∑ i : ι, ((μ.map (fun ω => ω i)) true).toReal) / (2 + γ))) := by
  simpa using sss_tail_bound_weighted_exp_div hd (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    hγ (by simpa using hmean_pos) (by simpa using hd_ge)


end CslibFrontier.Probability.KWiseIndependent
