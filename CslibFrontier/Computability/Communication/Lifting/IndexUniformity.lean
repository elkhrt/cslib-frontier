/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Lifting.Volume
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.SmallBias.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index-gadget uniformity and density restoration

This module proves quantitative uniformity bounds for the coordinatewise index gadget
`IND_m^n : [m]^n × ({0, 1}^m)^n → {0, 1}^n` on dense rectangles `X × Y`, together with a
general density-restoration theorem for pointer sets.

Given a nonempty pointer set `X ⊆ [m]^n` that is `τ`-dense on the free coordinates of a partial
assignment `ρ` and fixed on the remaining coordinates, and a nonempty bit-table set
`Y ⊆ ({0, 1}^m)^n` of bounded min-entropy deficiency `D`, the `2t`-th moment method bounds every
nontrivial parity bias of `IND_m^n` on `X × Y` (`abs_parity_bias_ind_le`). Fourier inversion on
the free Boolean coordinates then yields:

* **Pointwise uniformity** (`index_gadget_pointwise_close`): `IND_m^n(X, Y)` is pointwise close
  to the uniform distribution over strings consistent with `ρ`.
* **Conditional marginal uniformity** (`index_gadget_marginal_X_tv_close`,
  `index_gadget_marginal_Y_tv_close`): for every consistent output string `z`, the marginals of
  the conditioned uniform distribution on `IND_m^n⁻¹(z) ∩ (X × Y)` are close in total variation
  distance to `Unif(X)` and `Unif(Y)`.
* **Density restoration** (`density_restoration_agreeOn`): every nonempty pointer set fixed
  outside `J` admits a `δ`-dense restriction on `J \ I` with
  `(1 - δ) * |I| * log₂ m ≤ projMinEntropyDeficiency J A`.
-/

public section

namespace CslibFrontier.Computability.Communication.Lifting

open Cslib Cslib.BitString Cslib.Communication.Lifting Cslib.Probability Finset

/-! ### Density, min-entropy deficiency, and statistical distance -/

/-- A pointer set `X ⊆ [m]^n` is `δ`-dense on coordinates `J` if it is
`m^δ`-dense in the sense of `Cslib.Communication.Lifting.IsDense`. -/
@[expose] public def IsDeltaDense {n m : ℕ} (δ : ℝ) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : Prop :=
  IsDense ((m : ℝ) ^ δ) J X

/-- Min-entropy deficiency of the uniform distribution on a nonempty subset `S` of a finite
universe `α`: `D_∞(S) = log₂ |α| - log₂ |S|`. -/
@[expose] public noncomputable def minEntropyDeficiency {α : Type*} [Fintype α]
    (S : Finset α) : ℝ :=
  Real.logb 2 (Fintype.card α) - Real.logb 2 S.card

/-- Deficiency of the projection of `X ⊆ [m]^n` onto `J` (when `X` is fixed outside `J`,
this equals `|J| log₂ m - log₂ |X|`). -/
@[expose] public noncomputable def projMinEntropyDeficiency {n m : ℕ} (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : ℝ :=
  (J.card : ℝ) * Real.logb 2 m - Real.logb 2 X.card

theorem minEntropyDeficiency_le_iff {α : Type*} [Fintype α] [Nonempty α] {S : Finset α}
    (hS : S.Nonempty) {D : ℝ} :
    minEntropyDeficiency S ≤ D ↔ (Fintype.card α : ℝ) ≤ (2 : ℝ) ^ D * S.card := by
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold minEntropyDeficiency
  constructor
  · intro h
    have h1 : Real.logb 2 (Fintype.card α) ≤ Real.logb 2 ((2 : ℝ) ^ D * S.card) := by
      rw [Real.logb_mul (by positivity) hSpos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    exact (Real.logb_le_logb (by norm_num) hcard (by positivity)).mp h1
  · intro h
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hcard h
    rw [Real.logb_mul (by positivity) hSpos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at h1
    linarith

/-- A partial assignment `ρ ∈ {0, 1, *}^n`, where `none` represents `*`. -/
public abbrev PartialAssignment (n : ℕ) : Type :=
  Fin n → Option Bool

/-- The set of free (`*`) positions of a partial assignment `ρ`. -/
@[expose] public def freePos {n : ℕ} (ρ : PartialAssignment n) : Finset (Fin n) :=
  univ.filter fun i => ρ i = none

/-- The set of fixed (`0` or `1`) positions of a partial assignment `ρ`. -/
@[expose] public def fixPos {n : ℕ} (ρ : PartialAssignment n) : Finset (Fin n) :=
  univ.filter fun i => (ρ i).isSome

/-- A Boolean string `z ∈ {0, 1}^n` is consistent with a partial assignment `ρ`. -/
@[expose] public def ConsistentWith {n : ℕ} (z : Fin n → Bool)
    (ρ : PartialAssignment n) : Prop :=
  ∀ i b, ρ i = some b → z i = b

instance {n : ℕ} (z : Fin n → Bool) (ρ : PartialAssignment n) :
    Decidable (ConsistentWith z ρ) :=
  inferInstanceAs (Decidable (∀ i b, ρ i = some b → z i = b))

theorem fixPos_eq_compl_freePos {n : ℕ} (ρ : PartialAssignment n) :
    fixPos ρ = (freePos ρ)ᶜ := by
  ext i
  simp [fixPos, freePos, Option.isSome_iff_ne_none]

theorem freePos_eq_compl_fixPos {n : ℕ} (ρ : PartialAssignment n) :
    freePos ρ = (fixPos ρ)ᶜ := by
  rw [fixPos_eq_compl_freePos, compl_compl]

/-- Pointwise multiplicative closeness of probability mass functions. -/
@[expose] public def IsPointwiseClose {α : Type*} (ε : ℝ) (μ ν : PMF α) : Prop :=
  ∀ a, |(μ a).toReal - (ν a).toReal| ≤ ε * (ν a).toReal

/-- Total variation (statistical) distance bound `TV(μ, ν) ≤ ε`. -/
@[expose] public def IsTVClose {α : Type*} [Fintype α] (ε : ℝ) (μ ν : PMF α) : Prop :=
  (∑ a : α, |(μ a).toReal - (ν a).toReal|) / 2 ≤ ε

/-- Total variation distance is bounded by the maximum discrepancy over subsets. -/
theorem isTVClose_iff_forall_finset {α : Type*} [Fintype α] {ε : ℝ} {μ ν : PMF α} :
    IsTVClose ε μ ν ↔
      ∀ E : Finset α, (∑ a ∈ E, (μ a).toReal) - (∑ a ∈ E, (ν a).toReal) ≤ ε := by
  classical
  have hsum_eq : ∑ a : α, (μ a).toReal = ∑ a : α, (ν a).toReal := by
    have h1 : (∑ a : α, (μ a).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a)]
      have hts := μ.tsum_coe
      rw [tsum_fintype] at hts
      rw [hts, ENNReal.toReal_one]
    have h2 : (∑ a : α, (ν a).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun a _ => ν.apply_ne_top a)]
      have hts := ν.tsum_coe
      rw [tsum_fintype] at hts
      rw [hts, ENNReal.toReal_one]
    linarith
  set P := univ.filter fun a : α => (ν a).toReal ≤ (μ a).toReal
  have hP_pos :
      ∑ a ∈ P, |(μ a).toReal - (ν a).toReal| =
        (∑ a ∈ P, (μ a).toReal) - (∑ a ∈ P, (ν a).toReal) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a ha => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ha).2)
  have hPc_neg :
      ∑ a ∈ Pᶜ, |(μ a).toReal - (ν a).toReal| =
        (∑ a ∈ Pᶜ, (ν a).toReal) - (∑ a ∈ Pᶜ, (μ a).toReal) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    have h : (μ a).toReal < (ν a).toReal := by simpa [P] using ha
    rw [abs_of_neg (sub_neg.mpr h), neg_sub]
  have hsplit_abs := (sum_add_sum_compl P (fun a => |(μ a).toReal - (ν a).toReal|)).symm
  have hsplit_μ := sum_add_sum_compl P (fun a => (μ a).toReal)
  have hsplit_ν := sum_add_sum_compl P (fun a => (ν a).toReal)
  have htv_eq :
      (∑ a : α, |(μ a).toReal - (ν a).toReal|) / 2 =
        (∑ a ∈ P, (μ a).toReal) - (∑ a ∈ P, (ν a).toReal) := by linarith
  constructor
  · intro h E
    have hle : (∑ a ∈ E, (μ a).toReal) - (∑ a ∈ E, (ν a).toReal) ≤
        (∑ a ∈ P, (μ a).toReal) - (∑ a ∈ P, (ν a).toReal) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      have hdisj1 : Disjoint (E ∩ P) (E \ P) := by
        rw [disjoint_left]; intro a ha hb; exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
      have hdisj2 : Disjoint (E ∩ P) (P \ E) := by
        rw [disjoint_left]; intro a ha hb; exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).1
      have hE : ∑ a ∈ E, ((μ a).toReal - (ν a).toReal) =
          (∑ a ∈ E ∩ P, ((μ a).toReal - (ν a).toReal)) +
          (∑ a ∈ E \ P, ((μ a).toReal - (ν a).toReal)) := by
        rw [← sum_union hdisj1]
        congr 1; ext a; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hP' : ∑ a ∈ P, ((μ a).toReal - (ν a).toReal) =
          (∑ a ∈ E ∩ P, ((μ a).toReal - (ν a).toReal)) +
          (∑ a ∈ P \ E, ((μ a).toReal - (ν a).toReal)) := by
        rw [← sum_union hdisj2]
        congr 1; ext a; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have h1 : ∑ a ∈ E \ P, ((μ a).toReal - (ν a).toReal) ≤ 0 :=
        sum_nonpos fun a ha => by
          have : ¬ (ν a).toReal ≤ (μ a).toReal := by simpa [P] using (mem_sdiff.mp ha).2
          linarith
      have h2 : 0 ≤ ∑ a ∈ P \ E, ((μ a).toReal - (ν a).toReal) :=
        sum_nonneg fun a ha => by
          have := (mem_filter.mp (mem_sdiff.mp ha).1).2
          linarith
      linarith
    unfold IsTVClose at h
    linarith
  · intro h; unfold IsTVClose; rw [htv_eq]; exact h P

/-! ### Density restoration -/

/-- Density restoration: if `A ⊆ [m]^n` is nonempty and fixed outside `J`, then for any
`δ < 1` there exist `I ⊆ J` with `(1 - δ) * |I| * log₂ m ≤ projMinEntropyDeficiency J A` and a
nonempty restriction `agreeOn A I α ⊆ A` that is `δ`-dense on `J \ I`. -/
theorem density_restoration_agreeOn {n m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    {J : Finset (Fin n)} {A : Finset (Fin n → Fin m)} (hAne : A.Nonempty)
    (hAfix : ∀ x ∈ A, ∀ x' ∈ A, ∀ i ∉ J, x i = x' i) :
    ∃ (I : Finset (Fin n)) (α : Fin n → Fin m),
      I ⊆ J ∧
      (agreeOn A I α).Nonempty ∧
      IsDeltaDense δ (J \ I) (agreeOn A I α) ∧
      (1 - δ) * (I.card : ℝ) * Real.logb 2 m ≤ projMinEntropyDeficiency J A := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hτ : (0 : ℝ) < (m : ℝ) ^ δ := Real.rpow_pos_of_pos hm_pos _
  obtain ⟨I, α, hIJ, hne', _, _, hdense, hcard⟩ := exists_dense_agreeOn hτ J hAne
  refine ⟨I, α, hIJ, hne', hdense, ?_⟩
  have hfix' : ∀ x ∈ agreeOn A I α, ∀ x' ∈ agreeOn A I α, ∀ i ∈ (J \ I)ᶜ, x i = x' i := by
    intro x hx x' hx' i hi
    simp only [mem_compl, mem_sdiff, not_and, not_not] at hi
    by_cases hiJ : i ∈ J
    · rw [(mem_filter.mp hx).2 i (hi hiJ), (mem_filter.mp hx').2 i (hi hiJ)]
    · exact hAfix x (filter_subset _ _ hx) x' (filter_subset _ _ hx') i hiJ
  have hupper : ((agreeOn A I α).card : ℝ) ≤ (m : ℝ) ^ (J \ I).card := by
    have h := card_le_pow_of_fixed (J := (J \ I)ᶜ) hfix'
    simpa [compl_compl] using (Nat.cast_le (α := ℝ)).mpr h
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hcomb : (A.card : ℝ) ≤ (m : ℝ) ^ ((J \ I).card : ℝ) * (m : ℝ) ^ (δ * I.card) := by
    calc (A.card : ℝ)
        ≤ (agreeOn A I α).card * ((m : ℝ) ^ δ) ^ I.card := hcard
      _ ≤ (m : ℝ) ^ (J \ I).card * ((m : ℝ) ^ δ) ^ I.card := by gcongr
      _ = (m : ℝ) ^ ((J \ I).card : ℝ) * (m : ℝ) ^ (δ * I.card) := by
          rw [Real.rpow_natCast, ← Real.rpow_mul_natCast hm_pos.le]
  rw [← Real.rpow_add hm_pos] at hcomb
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hApos hcomb
  rw [Real.logb_rpow_eq_mul_logb_of_pos hm_pos] at hlog
  have hcard_sdiff : ((J \ I).card : ℝ) + (I.card : ℝ) = (J.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hIJ
  have hlogm_pos : 0 < Real.logb 2 m := Real.logb_pos (by norm_num) hm1
  unfold projMinEntropyDeficiency
  nlinarith

/-! ### `2t`-th moment parity-bias bound for the index gadget -/

/-- Even-power Jensen inequality for uniform averages over a nonempty `Finset`. -/
private theorem abs_avg_pow_two_mul_le {α : Type*} {Y : Finset α} (hY : Y.Nonempty)
    (f : α → ℝ) (t : ℕ) :
    |(∑ y ∈ Y, f y) / (Y.card : ℝ)| ^ (2 * t) ≤
      (∑ y ∈ Y, (f y) ^ (2 * t)) / (Y.card : ℝ) := by
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have h1 : |(∑ y ∈ Y, f y) / (Y.card : ℝ)| ≤ (∑ y ∈ Y, |f y|) / (Y.card : ℝ) := by
    rw [abs_div, abs_of_pos hYpos]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs f Y) hYpos.le
  have hconv := (convexOn_pow (2 * t)).map_sum_le (t := Y)
    (w := fun _ => (1 : ℝ) / Y.card) (p := fun y => |f y|)
    (fun _ _ => by positivity) (by simp [hYpos.ne']) (fun _ _ => abs_nonneg _)
  have h2 : ((∑ y ∈ Y, |f y|) / (Y.card : ℝ)) ^ (2 * t) ≤
      (∑ y ∈ Y, |f y| ^ (2 * t)) / (Y.card : ℝ) := by
    rw [sum_div, sum_div]
    simpa only [smul_eq_mul, one_div, inv_mul_eq_div] using hconv
  have h3 : (∑ y ∈ Y, |f y| ^ (2 * t)) = ∑ y ∈ Y, (f y) ^ (2 * t) :=
    sum_congr rfl fun y _ => by rw [pow_mul, sq_abs, ← pow_mul]
  calc |(∑ y ∈ Y, f y) / (Y.card : ℝ)| ^ (2 * t)
      ≤ ((∑ y ∈ Y, |f y|) / (Y.card : ℝ)) ^ (2 * t) := pow_le_pow_left₀ (abs_nonneg _) h1 _
    _ ≤ (∑ y ∈ Y, |f y| ^ (2 * t)) / (Y.card : ℝ) := h2
    _ = (∑ y ∈ Y, (f y) ^ (2 * t)) / (Y.card : ℝ) := by rw [h3]

/-- `signVal (parityOn S z)` equals `∏ i ∈ S, if z i then -1 else 1`. -/
private theorem signVal_parityOn_eq_prod {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Bool) :
    signVal (parityOn S z) = ∏ i ∈ S, (if z i then (-1 : ℝ) else 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp [parityOn, signVal]
  | insert a s ha ih =>
    rw [prod_insert ha, ← ih]
    simp only [parityOn, signVal, filter_insert]
    cases hza : z a
    · simp
    · simp only [↓reduceIte, card_insert_of_notMem (by simp [ha] : a ∉ s.filter _)]
      have hmod : (#(s.filter fun i => z i = true) + 1) % 2 = 1 ↔
          ¬ (#(s.filter fun i => z i = true) % 2 = 1) := by omega
      by_cases hp : #(s.filter fun i => z i = true) % 2 = 1
      · simp [hmod.not.mpr (not_not.mpr hp), hp]
      · simp [hmod.mpr hp, hp]

/-- Uniform sum over `y : Fin n → Fin m → Bool` of a product of `2t` characters equals
`2^(n*m)` when every `(i ∈ S, a)` has even multiplicity, and `0` otherwise. -/
private theorem sum_prod_signVal_ind_eq {n m t : ℕ} (S : Finset (Fin n))
    (xs : Fin (2 * t) → (Fin n → Fin m)) :
    (∑ y : Fin n → Fin m → Bool,
      ∏ j : Fin (2 * t), signVal (parityOn S (ind (xs j) y))) =
      if ∀ i ∈ S, ∀ a : Fin m, Even (univ.filter fun j => xs j i = a).card
      then (2 : ℝ) ^ (n * m) else 0 := by
  classical
  have hrewrite : ∀ y : Fin n → Fin m → Bool,
      (∏ j : Fin (2 * t), signVal (parityOn S (ind (xs j) y))) =
        ∏ p : Fin n × Fin m,
          if p.1 ∈ S then
            if y p.1 p.2 then (-1 : ℝ) ^ (univ.filter fun j => xs j p.1 = p.2).card else 1
          else 1 := by
    intro y
    simp_rw [signVal_parityOn_eq_prod, ind_apply]
    rw [prod_comm, Fintype.prod_prod_type]
    have hsplit : ∀ i : Fin n,
        (∏ a : Fin m,
          if i ∈ S then
            if y i a then (-1 : ℝ) ^ (univ.filter fun j => xs j i = a).card else 1
          else 1) =
        if i ∈ S then ∏ j : Fin (2 * t), (if y i (xs j i) then (-1 : ℝ) else 1) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hfib : (∏ j : Fin (2 * t), (if y i (xs j i) then (-1 : ℝ) else 1)) =
            ∏ a : Fin m, ∏ j ∈ univ.filter (fun j => xs j i = a),
              (if y i (xs j i) then (-1 : ℝ) else 1) :=
          (Finset.prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
        rw [hfib]
        refine prod_congr rfl fun a _ => ?_
        have heq : ∏ j ∈ univ.filter (fun j => xs j i = a),
            (if y i (xs j i) then (-1 : ℝ) else 1) =
            ∏ _j ∈ univ.filter (fun j => xs j i = a), (if y i a then (-1 : ℝ) else 1) :=
          prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
        rw [heq, prod_const]
        cases y i a <;> simp
      · simp [hi]
    simp_rw [hsplit]
    rw [← prod_filter]
    have hfilt : (univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [hfilt]
    rfl
  simp_rw [hrewrite]
  let e : (Fin n → Fin m → Bool) ≃ (Fin n × Fin m → Bool) :=
    (Equiv.curry (Fin n) (Fin m) Bool).symm
  have hsum_e :
      (∑ y : Fin n → Fin m → Bool, ∏ p : Fin n × Fin m,
        if p.1 ∈ S then
          if y p.1 p.2 then (-1 : ℝ) ^ (univ.filter fun j => xs j p.1 = p.2).card else 1
        else 1) =
      ∑ g : Fin n × Fin m → Bool, ∏ p : Fin n × Fin m,
        if p.1 ∈ S then
          if g p then (-1 : ℝ) ^ (univ.filter fun j => xs j p.1 = p.2).card else 1
        else 1 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hps := Fintype.prod_sum (fun (p : Fin n × Fin m) (b : Bool) =>
    if p.1 ∈ S then
      if b then (-1 : ℝ) ^ (univ.filter fun j => xs j p.1 = p.2).card else 1
    else 1)
  rw [hsum_e, ← hps]
  have hfactor : ∀ p : Fin n × Fin m,
      (∑ b : Bool,
        if p.1 ∈ S then
          if b then (-1 : ℝ) ^ (univ.filter fun j => xs j p.1 = p.2).card else 1
        else 1) =
      if p.1 ∈ S then
        if Even (univ.filter fun j => xs j p.1 = p.2).card then (2 : ℝ) else 0
      else 2 := by
    intro p
    by_cases hp : p.1 ∈ S
    · simp only [hp, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
      by_cases he : Even (univ.filter fun j => xs j p.1 = p.2).card
      · simp only [he, ↓reduceIte, he.neg_one_pow]; norm_num
      · simp only [he, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
    · simp only [hp, ↓reduceIte, Fintype.sum_bool]; norm_num
  simp_rw [hfactor]
  split_ifs with hall
  · have h2 : ∀ p : Fin n × Fin m,
        (if p.1 ∈ S then
          if Even (univ.filter fun j => xs j p.1 = p.2).card then (2 : ℝ) else 0
        else 2) = 2 := fun p => by
      by_cases hp : p.1 ∈ S
      · simp [hp, hall p.1 hp p.2]
      · simp [hp]
    simp [h2, pow_mul]
  · push Not at hall
    obtain ⟨i, hiS, a, hodd⟩ := hall
    exact prod_eq_zero (mem_univ (i, a)) (by simp [hiS, hodd])

/-- Pair consecutive elements of a list. -/
private def extractPairs {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: extractPairs rest
  | _ => []

private theorem extractPairs_length {α : Type*} :
    ∀ l : List α, Even l.length → 2 * (extractPairs l).length = l.length
  | [], _ => by simp [extractPairs]
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    simp only [extractPairs, List.length_cons] at h ⊢
    have hrest : Even rest.length := by obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩
    have := extractPairs_length rest hrest
    omega

private theorem extractPairs_mem {α : Type*} :
    ∀ (l : List α) (p : α × α), p ∈ extractPairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, hp => by simp [extractPairs] at hp
  | [_], _, hp => by simp [extractPairs] at hp
  | a :: b :: rest, p, hp => by
    simp only [extractPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by simp⟩
    · obtain ⟨h1, h2⟩ := extractPairs_mem rest p hp
      exact ⟨by simp [h1], by simp [h2]⟩

private theorem extractPairs_lt {α : Type*} [LT α] :
    ∀ (l : List α), l.Pairwise (· < ·) → ∀ p ∈ extractPairs l, p.1 < p.2
  | [], _, _, hp => by simp [extractPairs] at hp
  | [_], _, _, hp => by simp [extractPairs] at hp
  | a :: b :: rest, hpair, p, hp => by
    simp only [extractPairs, List.mem_cons] at hp
    have h1 := (List.pairwise_cons.mp hpair).1 b (by simp)
    have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
    rcases hp with rfl | hp
    · exact h1
    · exact extractPairs_lt rest h2 p hp

private theorem extractPairs_snd_nodup {α : Type*} :
    ∀ (l : List α), l.Nodup → ((extractPairs l).map Prod.snd).Nodup
  | [], _ => by simp [extractPairs]
  | [_], _ => by simp [extractPairs]
  | a :: b :: rest, hnd => by
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hb_not := (List.nodup_cons.mp hnd1).1
    have hnd2 := (List.nodup_cons.mp hnd1).2
    simp only [extractPairs, List.map_cons, List.nodup_cons]
    refine ⟨fun hb_in => ?_, extractPairs_snd_nodup rest hnd2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb_in
    exact hb_not (extractPairs_mem rest p hp).2

/-- Every sequence `v : Fin (2 * t) → Fin m` in which every value appears an even number of
times admits a canonical predecessor pair `(R, pred)` with `R.card = t`, `pred j = 0` outside
`R`, and `pred j < j ∧ v j = v (pred j)` for `j ∈ R`. -/
private theorem exists_pred_matching_of_even {m t : ℕ} (ht : 1 ≤ t)
    (v : Fin (2 * t) → Fin m)
    (heven : ∀ a : Fin m, Even (univ.filter fun j => v j = a).card) :
    ∃ (R : Finset (Fin (2 * t))) (pred : Fin (2 * t) → Fin (2 * t)),
      R.card = t ∧
      (∀ j ∉ R, pred j = ⟨0, by omega⟩) ∧
      (∀ j ∈ R, pred j < j ∧ v j = v (pred j)) := by
  classical
  let fib (a : Fin m) : List (Fin (2 * t)) := (univ.filter fun j => v j = a).sort (· ≤ ·)
  have hfib_nodup (a : Fin m) : (fib a).Nodup := sort_nodup _ _
  have hfib_sorted (a : Fin m) : (fib a).Pairwise (· < ·) := by
    have hle : (fib a).Pairwise (· ≤ ·) := pairwise_sort _ _
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun h => Nat.ne_of_lt hij
          (congrArg Fin.val (List.nodup_iff_injective_getElem.mp (hfib_nodup a)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)))
  have hfib_len (a : Fin m) : (fib a).length = (univ.filter fun j => v j = a).card :=
    length_sort _
  have hfib_mem (a : Fin m) (j : Fin (2 * t)) : j ∈ fib a ↔ v j = a := by simp [fib]
  let Ra (a : Fin m) : Finset (Fin (2 * t)) := ((extractPairs (fib a)).map Prod.snd).toFinset
  have hRa_card (a : Fin m) : 2 * (Ra a).card = (univ.filter fun j => v j = a).card := by
    rw [List.toFinset_card_of_nodup (extractPairs_snd_nodup (fib a) (hfib_nodup a)),
      List.length_map, extractPairs_length (fib a) (hfib_len a ▸ heven a), hfib_len]
  have hRa_sub (a : Fin m) : Ra a ⊆ univ.filter fun j => v j = a := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact mem_filter.mpr ⟨mem_univ _, (hfib_mem a p.2).mp (extractPairs_mem (fib a) p hp).2⟩
  let R : Finset (Fin (2 * t)) := univ.biUnion Ra
  have hR_disj : Set.PairwiseDisjoint (univ : Finset (Fin m)) Ra := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro j hja hjb
    exact hab (((mem_filter.mp (hRa_sub a hja)).2).symm.trans (mem_filter.mp (hRa_sub b hjb)).2)
  have hR_card : R.card = t := by
    have h2R : 2 * R.card = 2 * t := by
      rw [card_biUnion hR_disj, mul_sum]
      simp_rw [hRa_card]
      have htot := Finset.card_eq_sum_card_fiberwise (f := v) (s := univ) (t := univ)
        (fun _ _ => mem_univ _)
      simpa using htot.symm
    omega
  have hex_pred : ∀ j ∈ R, ∃ u : Fin (2 * t), u < j ∧ v j = v u := by
    intro j hj
    obtain ⟨a, -, hja⟩ := mem_biUnion.mp hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hja)
    have hlt := extractPairs_lt (fib a) (hfib_sorted a) p hp
    have hmem := extractPairs_mem (fib a) p hp
    exact ⟨p.1, hlt, ((hfib_mem a p.2).mp hmem.2).trans ((hfib_mem a p.1).mp hmem.1).symm⟩
  let pred : Fin (2 * t) → Fin (2 * t) := fun j =>
    if hj : j ∈ R then (hex_pred j hj).choose else ⟨0, by omega⟩
  refine ⟨R, pred, hR_card, fun j hj => by simp [pred, hj], fun j hj => ?_⟩
  simp only [pred, hj, ↓reduceDIte]
  exact (hex_pred j hj).choose_spec

/-- Canonical `(R, pred)` pairs for a single coordinate. -/
private def validPredPair (t : ℕ) (ht : 1 ≤ t) :
    Finset (Finset (Fin (2 * t)) × (Fin (2 * t) → Fin (2 * t))) :=
  univ.filter fun p =>
    p.1.card = t ∧ (∀ j ∉ p.1, p.2 j = ⟨0, by omega⟩) ∧ (∀ j ∈ p.1, p.2 j < j)

private theorem card_validPredPair_le (t : ℕ) (ht : 1 ≤ t) :
    (validPredPair t ht).card ≤ (8 * t) ^ t := by
  classical
  have hsub : validPredPair t ht ⊆
      (univ.filter fun R : Finset (Fin (2 * t)) => R.card = t).biUnion fun R =>
        (univ.filter fun pred : Fin (2 * t) → Fin (2 * t) =>
          ∀ j ∉ R, pred j = ⟨0, by omega⟩).image fun pred => (R, pred) := by
    intro ⟨R, pred⟩ hp
    simp only [validPredPair, mem_filter, mem_univ, true_and] at hp
    refine mem_biUnion.mpr ⟨R, mem_filter.mpr ⟨mem_univ _, hp.1⟩,
      mem_image.mpr ⟨pred, mem_filter.mpr ⟨mem_univ _, hp.2.1⟩, rfl⟩⟩
  have hfib_card : ∀ R : Finset (Fin (2 * t)), R.card = t →
      (univ.filter fun pred : Fin (2 * t) → Fin (2 * t) =>
        ∀ j ∉ R, pred j = ⟨0, by omega⟩).card ≤ (2 * t) ^ t := by
    intro R hR
    have hinj : Set.InjOn (fun (pred : Fin (2 * t) → Fin (2 * t)) (j : R) => pred j)
        ((univ.filter fun pred : Fin (2 * t) → Fin (2 * t) =>
          ∀ j ∉ R, pred j = ⟨0, by omega⟩) : Set _) := by
      intro f hf g hg hfg
      funext j
      by_cases hj : j ∈ R
      · exact congrFun hfg ⟨j, hj⟩
      · rw [(mem_filter.mp (mem_coe.mp hf)).2 j hj, (mem_filter.mp (mem_coe.mp hg)).2 j hj]
    calc (univ.filter fun pred : Fin (2 * t) → Fin (2 * t) =>
            ∀ j ∉ R, pred j = ⟨0, by omega⟩).card
        ≤ (univ : Finset (R → Fin (2 * t))).card :=
          card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
      _ = (2 * t) ^ t := by simp [hR]
  calc (validPredPair t ht).card
      ≤ ∑ R ∈ univ.filter (fun R : Finset (Fin (2 * t)) => R.card = t),
          ((univ.filter fun pred : Fin (2 * t) → Fin (2 * t) =>
            ∀ j ∉ R, pred j = ⟨0, by omega⟩).image fun pred => (R, pred)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _R ∈ univ.filter (fun R : Finset (Fin (2 * t)) => R.card = t), (2 * t) ^ t :=
        sum_le_sum fun R hR => card_image_le.trans (hfib_card R (mem_filter.mp hR).2)
    _ ≤ (univ : Finset (Finset (Fin (2 * t)))).card * (2 * t) ^ t := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_univ _)
    _ = 2 ^ (2 * t) * (2 * t) ^ t := by simp
    _ = (8 * t) ^ t := by rw [pow_mul, ← mul_pow]; norm_num; ring

/-- Inductive prefix bound for matching tuples in a `τ`-dense set `X`. -/
private theorem card_matching_tuples_prefix_le {n m t : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {J S : Finset (Fin n)} (hSJ : S ⊆ J) {X : Finset (Fin n → Fin m)}
    (hdense : IsDense τ J X)
    (R : Fin n → Finset (Fin (2 * t))) (pred : Fin n → Fin (2 * t) → Fin (2 * t))
    (hpred : ∀ i ∈ S, ∀ j ∈ R i, pred i j < j) :
    ∀ k (hk : k ≤ 2 * t),
      ((univ.filter fun xs : Fin k → (Fin n → Fin m) =>
        (∀ j : Fin k, xs j ∈ X) ∧
        (∀ i (hi : i ∈ S), ∀ j : Fin k, ∀ (hj : (⟨j.1, by omega⟩ : Fin (2 * t)) ∈ R i),
          xs j i = xs ⟨(pred i ⟨j.1, by omega⟩).1,
            lt_trans (hpred i hi _ hj) j.2⟩ i)).card : ℝ) *
        τ ^ (∑ j : Fin k, (S.filter fun i => (⟨j.1, by omega⟩ : Fin (2 * t)) ∈ R i).card) ≤
      (X.card : ℝ) ^ k := by
  classical
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    let Sj (j : Fin (k + 1)) : Finset (Fin n) :=
      S.filter fun i => (⟨j.1, by omega⟩ : Fin (2 * t)) ∈ R i
    let prevSet : Finset (Fin k → (Fin n → Fin m)) :=
      univ.filter fun xs =>
        (∀ j : Fin k, xs j ∈ X) ∧
        (∀ i (hi : i ∈ S), ∀ j : Fin k, ∀ (hj : (⟨j.1, by omega⟩ : Fin (2 * t)) ∈ R i),
          xs j i = xs ⟨(pred i ⟨j.1, by omega⟩).1,
            lt_trans (hpred i hi _ hj) j.2⟩ i)
    let curSet : Finset (Fin (k + 1) → (Fin n → Fin m)) :=
      univ.filter fun xs =>
        (∀ j : Fin (k + 1), xs j ∈ X) ∧
        (∀ i (hi : i ∈ S), ∀ j : Fin (k + 1), ∀ (hj : (⟨j.1, by omega⟩ : Fin (2 * t)) ∈ R i),
          xs j i = xs ⟨(pred i ⟨j.1, by omega⟩).1,
            lt_trans (hpred i hi _ hj) j.2⟩ i)
    let Slast : Finset (Fin n) := Sj (Fin.last k)
    let extOf (xs : Fin k → (Fin n → Fin m)) : Finset (Fin n → Fin m) :=
      X.filter fun x => ∀ i (hi : i ∈ Slast),
        x i = xs ⟨(pred i ⟨k, by omega⟩).1,
          hpred i (mem_filter.mp hi).1 ⟨k, by omega⟩ (mem_filter.mp hi).2⟩ i
    have hcard_cur : curSet.card ≤ ∑ xs ∈ prevSet, (extOf xs).card := by
      have hinj : Set.InjOn
          (fun xs : Fin (k + 1) → (Fin n → Fin m) =>
            (⟨Fin.init xs, xs (Fin.last k)⟩ : Σ _ : Fin k → (Fin n → Fin m), Fin n → Fin m))
          (curSet : Set _) := by
        intro a _ b _ hab
        have h1 : Fin.init a = Fin.init b := congrArg Sigma.fst hab
        have h2 : a (Fin.last k) = b (Fin.last k) := by
          simpa using congrArg Sigma.snd hab
        funext j
        refine Fin.lastCases h2 (fun j' => congrFun h1 j') j
      have hmaps : ∀ xs ∈ curSet,
          (⟨Fin.init xs, xs (Fin.last k)⟩ : Σ _ : Fin k → (Fin n → Fin m), Fin n → Fin m) ∈
            prevSet.sigma extOf := by
        intro xs hxs
        obtain ⟨hX, hM⟩ := (mem_filter.mp hxs).2
        refine mem_sigma.mpr ⟨?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, fun j => hX j.castSucc, fun i hi j hj => ?_⟩
          simpa [Fin.init] using hM i hi j.castSucc hj
        · refine mem_filter.mpr ⟨hX (Fin.last k), fun i hi => ?_⟩
          have hi' := mem_filter.mp hi
          simpa [Fin.init] using hM i hi'.1 (Fin.last k) hi'.2
      calc curSet.card
          ≤ (prevSet.sigma extOf).card := card_le_card_of_injOn _ hmaps hinj
        _ = ∑ xs ∈ prevSet, (extOf xs).card := card_sigma _ _
    have hext_le : ∀ xs ∈ prevSet, ((extOf xs).card : ℝ) * τ ^ Slast.card ≤ X.card := by
      intro xs _
      by_cases hne : Slast.Nonempty
      · by_cases hXne : X.Nonempty
        · let x0 := hXne.choose
          let α' : Fin n → Fin m := fun i =>
            if hi : i ∈ Slast then
              xs ⟨(pred i ⟨k, by omega⟩).1,
                hpred i (mem_filter.mp hi).1 ⟨k, by omega⟩ (mem_filter.mp hi).2⟩ i
            else x0 i
          have hfilt : extOf xs = X.filter fun x => ∀ i ∈ Slast, x i = α' i := by
            ext x
            simp only [extOf, mem_filter, α']
            exact ⟨fun ⟨hx, h⟩ => ⟨hx, fun i hi => by simpa [hi] using h i hi⟩,
              fun ⟨hx, h⟩ => ⟨hx, fun i hi => by simpa [hi] using h i hi⟩⟩
          rw [hfilt]
          exact hdense Slast ((filter_subset _ _).trans hSJ) hne α'
        · have hXemp : X = ∅ := not_nonempty_iff_eq_empty.mp hXne
          have hemp : extOf xs = ∅ := by simp [extOf, hXemp]
          rw [hemp, hXemp]; simp
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, pow_zero, mul_one]
        exact_mod_cast card_le_card (filter_subset _ _)
    have hsum_exp :
        (∑ j : Fin (k + 1), (Sj j).card) =
          (∑ j : Fin k, (S.filter fun i => (⟨j.1, by omega⟩ : Fin (2 * t)) ∈ R i).card) +
            Slast.card := by
      rw [Fin.sum_univ_castSucc]; rfl
    have h1 : (curSet.card : ℝ) * τ ^ Slast.card ≤ (prevSet.card : ℝ) * (X.card : ℝ) := by
      calc (curSet.card : ℝ) * τ ^ Slast.card
          ≤ (∑ xs ∈ prevSet, ((extOf xs).card : ℝ)) * τ ^ Slast.card := by
            gcongr; exact_mod_cast hcard_cur
        _ = ∑ xs ∈ prevSet, ((extOf xs).card : ℝ) * τ ^ Slast.card := sum_mul _ _ _
        _ ≤ ∑ _xs ∈ prevSet, (X.card : ℝ) := sum_le_sum hext_le
        _ = (prevSet.card : ℝ) * (X.card : ℝ) := by simp
    rw [hsum_exp, pow_add, pow_succ]
    calc (curSet.card : ℝ) * (τ ^ _ * τ ^ Slast.card)
        = ((curSet.card : ℝ) * τ ^ Slast.card) * τ ^ _ := by ring
      _ ≤ ((prevSet.card : ℝ) * (X.card : ℝ)) * τ ^ _ := by gcongr
      _ = ((prevSet.card : ℝ) * τ ^ _) * (X.card : ℝ) := by ring
      _ ≤ (X.card : ℝ) ^ k * (X.card : ℝ) := by gcongr; exact ih (by omega)

/-- Core `2t`-th moment bound on the parity bias of `ind(X, Y)` for any `S ⊆ J`. -/
theorem abs_parity_bias_ind_le {n m t : ℕ} (ht : 1 ≤ t) {τ D : ℝ} (hτ : 0 < τ)
    {J S : Finset (Fin n)} (hSJ : S ⊆ J)
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty) (hdense : IsDense τ J X)
    {Y : Finset (Fin n → Fin m → Bool)} (hY : Y.Nonempty)
    (hYD : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ D * Y.card) :
    |(∑ x ∈ X, ∑ y ∈ Y, signVal (parityOn S (ind x y))) / ((X.card : ℝ) * Y.card)| ≤
      (2 : ℝ) ^ (D / (2 * t : ℝ)) * ((8 * (t : ℝ)) / τ) ^ ((S.card : ℝ) / 2) := by
  classical
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  let W (y : Fin n → Fin m → Bool) : ℝ :=
    (∑ x ∈ X, signVal (parityOn S (ind x y))) / (X.card : ℝ)
  have havg :
      (∑ x ∈ X, ∑ y ∈ Y, signVal (parityOn S (ind x y))) / ((X.card : ℝ) * Y.card) =
        (∑ y ∈ Y, W y) / (Y.card : ℝ) := by
    rw [sum_comm]; simp only [W, ← sum_div, div_div]
  rw [havg]
  have hjensen :
      |(∑ y ∈ Y, W y) / (Y.card : ℝ)| ^ (2 * t) ≤
        (2 : ℝ) ^ D * ((∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) / (2 : ℝ) ^ (n * m)) := by
    have h1 := abs_avg_pow_two_mul_le hY W t
    have h2 : ∑ y ∈ Y, (W y) ^ (2 * t) ≤ ∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t) :=
      sum_le_univ_sum_of_nonneg fun y => by rw [pow_mul]; positivity
    have h3 : (1 : ℝ) / (Y.card : ℝ) ≤ (2 : ℝ) ^ D / (2 : ℝ) ^ (n * m) := by
      rw [div_le_div_iff₀ hYpos (by positivity), one_mul]; exact hYD
    calc |(∑ y ∈ Y, W y) / (Y.card : ℝ)| ^ (2 * t)
        ≤ (∑ y ∈ Y, (W y) ^ (2 * t)) / (Y.card : ℝ) := h1
      _ ≤ (∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) / (Y.card : ℝ) :=
          div_le_div_of_nonneg_right h2 hYpos.le
      _ = (∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) * (1 / (Y.card : ℝ)) := by ring
      _ ≤ (∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) * ((2 : ℝ) ^ D / (2 : ℝ) ^ (n * m)) :=
          mul_le_mul_of_nonneg_left h3 (sum_nonneg fun y _ => by rw [pow_mul]; positivity)
      _ = (2 : ℝ) ^ D * ((∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) / (2 : ℝ) ^ (n * m)) := by
          ring
  let evenTuples : Finset (Fin (2 * t) → (Fin n → Fin m)) :=
    univ.filter fun xs =>
      (∀ j, xs j ∈ X) ∧
      (∀ i ∈ S, ∀ a : Fin m, Even (univ.filter fun j => xs j i = a).card)
  have hmoment :
      (∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) / (2 : ℝ) ^ (n * m) =
        (evenTuples.card : ℝ) / (X.card : ℝ) ^ (2 * t) := by
    have hexpand : ∀ y : Fin n → Fin m → Bool,
        (W y) ^ (2 * t) =
          (∑ xs ∈ univ.filter (fun xs : Fin (2 * t) → (Fin n → Fin m) => ∀ j, xs j ∈ X),
            ∏ j : Fin (2 * t), signVal (parityOn S (ind (xs j) y))) / (X.card : ℝ) ^ (2 * t) := by
      intro y
      simp only [W, div_pow]
      congr 1
      have hpow : (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ (2 * t) =
          ∏ _j : Fin (2 * t), ∑ x ∈ X, signVal (parityOn S (ind x y)) := by simp
      rw [hpow]
      have hpi : (Fintype.piFinset fun _ : Fin (2 * t) => X) =
          univ.filter (fun xs : Fin (2 * t) → (Fin n → Fin m) => ∀ j, xs j ∈ X) := by
        ext xs; simp
      rw [← hpi]
      exact Finset.prod_univ_sum (fun _ : Fin (2 * t) => X)
        (fun _ x => signVal (parityOn S (ind x y)))
    have hsum_y :
        ∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t) =
          (∑ xs ∈ univ.filter (fun xs : Fin (2 * t) → (Fin n → Fin m) => ∀ j, xs j ∈ X),
            ∑ y : Fin n → Fin m → Bool,
              ∏ j : Fin (2 * t), signVal (parityOn S (ind (xs j) y))) / (X.card : ℝ) ^ (2 * t) := by
      simp_rw [hexpand]; rw [← sum_div, sum_comm]
    rw [hsum_y]
    simp_rw [sum_prod_signVal_ind_eq]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hfilt_eq :
        (univ.filter (fun xs : Fin (2 * t) → (Fin n → Fin m) => ∀ j, xs j ∈ X)).filter
          (fun xs => ∀ i ∈ S, ∀ a : Fin m, Even (univ.filter fun j => xs j i = a).card) =
        evenTuples := by ext xs; simp [evenTuples]
    rw [hfilt_eq]; field_simp
  have heven_card :
      (evenTuples.card : ℝ) * τ ^ (t * S.card) ≤
        ((8 * t : ℝ) ^ t) ^ S.card * (X.card : ℝ) ^ (2 * t) := by
    let PSet := Fintype.piFinset fun _ : S => validPredPair t ht
    let matched (cfg : S → Finset (Fin (2 * t)) × (Fin (2 * t) → Fin (2 * t))) :
        Finset (Fin (2 * t) → (Fin n → Fin m)) :=
      univ.filter fun xs =>
        (∀ j, xs j ∈ X) ∧
        (∀ i : S, ∀ j ∈ (cfg i).1, xs j i.1 = xs ((cfg i).2 j) i.1)
    have hcover : evenTuples ⊆ PSet.biUnion matched := by
      intro xs hxs
      obtain ⟨hXin, heven⟩ := (mem_filter.mp hxs).2
      choose R pred hRcard hpred0 hpred_lt using
        fun i : S => exists_pred_matching_of_even ht (fun j => xs j i.1) (heven i.1 i.2)
      refine mem_biUnion.mpr ⟨fun i => (R i, pred i), ?_, ?_⟩
      · simp only [PSet, Fintype.mem_piFinset, validPredPair, mem_filter, mem_univ, true_and]
        exact fun i => ⟨hRcard i, hpred0 i, fun j hj => (hpred_lt i j hj).1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hXin, fun i j hj => (hpred_lt i j hj).2⟩
    have hmatched_le : ∀ cfg ∈ PSet,
        ((matched cfg).card : ℝ) * τ ^ (t * S.card) ≤ (X.card : ℝ) ^ (2 * t) := by
      intro cfg hcfg
      let R' : Fin n → Finset (Fin (2 * t)) := fun i =>
        if hi : i ∈ S then (cfg ⟨i, hi⟩).1 else ∅
      let pred' : Fin n → Fin (2 * t) → Fin (2 * t) := fun i =>
        if hi : i ∈ S then (cfg ⟨i, hi⟩).2 else fun _ => ⟨0, by omega⟩
      have hpred'_lt : ∀ i ∈ S, ∀ j ∈ R' i, pred' i j < j := by
        intro i hi j hj
        have hc := (mem_filter.mp ((Fintype.mem_piFinset.mp hcfg) ⟨i, hi⟩)).2.2.2
        simp only [R', pred', hi, ↓reduceDIte] at hj ⊢
        exact hc j hj
      have hbound := card_matching_tuples_prefix_le hτ hSJ hdense R' pred' hpred'_lt (2 * t) le_rfl
      have hexp :
          (∑ j : Fin (2 * t), (S.filter fun i => j ∈ R' i).card) = t * S.card := by
        calc (∑ j : Fin (2 * t), (S.filter fun i => j ∈ R' i).card)
            = ∑ j : Fin (2 * t), ∑ i ∈ S, if j ∈ R' i then 1 else 0 := by
              refine sum_congr rfl fun j _ => ?_; rw [card_filter]
          _ = ∑ i ∈ S, ∑ j : Fin (2 * t), if j ∈ R' i then 1 else 0 := sum_comm
          _ = ∑ i ∈ S, (R' i).card := by
              refine sum_congr rfl fun i _ => ?_; rw [← card_filter]; simp
          _ = ∑ _i ∈ S, t := by
              refine sum_congr rfl fun i hi => ?_
              have hc := (mem_filter.mp ((Fintype.mem_piFinset.mp hcfg) ⟨i, hi⟩)).2.1
              simp only [R', hi, ↓reduceDIte, hc]
          _ = t * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hset_eq : matched cfg =
          univ.filter fun xs : Fin (2 * t) → (Fin n → Fin m) =>
            (∀ j : Fin (2 * t), xs j ∈ X) ∧
            (∀ i (hi : i ∈ S), ∀ j : Fin (2 * t), ∀ (hj : j ∈ R' i),
              xs j i = xs ⟨(pred' i j).1, lt_trans (hpred'_lt i hi j hj) j.2⟩ i) := by
        ext xs
        simp only [matched, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun i hi j hj => ?_⟩
          simp only [R', hi, ↓reduceDIte] at hj
          have := h2 ⟨i, hi⟩ j hj
          simpa [pred', hi] using this
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun i j hj => ?_⟩
          have hj' : j ∈ R' i.1 := by simpa [R', i.2] using hj
          have := h2 i.1 i.2 j hj'
          simpa [pred', i.2] using this
      rw [hset_eq]
      simpa only [hexp] using hbound
    have hPSet_card : (PSet.card : ℝ) ≤ ((8 * t : ℝ) ^ t) ^ S.card := by
      have h1 : PSet.card = (validPredPair t ht).card ^ S.card := by simp [PSet]
      rw [h1]; exact_mod_cast Nat.pow_le_pow_left (card_validPredPair_le t ht) S.card
    calc (evenTuples.card : ℝ) * τ ^ (t * S.card)
        ≤ (∑ cfg ∈ PSet, ((matched cfg).card : ℝ)) * τ ^ (t * S.card) := by
          gcongr; exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ = ∑ cfg ∈ PSet, ((matched cfg).card : ℝ) * τ ^ (t * S.card) := sum_mul _ _ _
      _ ≤ ∑ _cfg ∈ PSet, (X.card : ℝ) ^ (2 * t) := sum_le_sum hmatched_le
      _ = (PSet.card : ℝ) * (X.card : ℝ) ^ (2 * t) := by simp
      _ ≤ ((8 * t : ℝ) ^ t) ^ S.card * (X.card : ℝ) ^ (2 * t) := by gcongr
  have hpow_le :
      |(∑ y ∈ Y, W y) / (Y.card : ℝ)| ^ (2 * t) ≤
        ((2 : ℝ) ^ (D / (2 * t : ℝ)) * ((8 * (t : ℝ)) / τ) ^ ((S.card : ℝ) / 2)) ^ (2 * t) := by
    have hstep1 :
        (evenTuples.card : ℝ) / (X.card : ℝ) ^ (2 * t) ≤ ((8 * (t : ℝ)) / τ) ^ (t * S.card) := by
      rw [div_le_iff₀ (pow_pos hXpos _)]
      have hpow_div : ((8 * (t : ℝ)) / τ) ^ (t * S.card) * τ ^ (t * S.card) =
          ((8 * (t : ℝ)) ^ t) ^ S.card := by
        rw [← mul_pow, div_mul_cancel₀ _ hτ.ne', pow_mul]
      refine le_of_mul_le_mul_right ?_ (pow_pos hτ (t * S.card))
      calc (evenTuples.card : ℝ) * τ ^ (t * S.card)
          ≤ ((8 * (t : ℝ)) ^ t) ^ S.card * (X.card : ℝ) ^ (2 * t) := heven_card
        _ = ((8 * (t : ℝ)) / τ) ^ (t * S.card) * (X.card : ℝ) ^ (2 * t) * τ ^ (t * S.card) := by
            rw [← hpow_div]; ring
    have hcomb :
        |(∑ y ∈ Y, W y) / (Y.card : ℝ)| ^ (2 * t) ≤
          (2 : ℝ) ^ D * ((8 * (t : ℝ)) / τ) ^ (t * S.card) := by
      calc |(∑ y ∈ Y, W y) / (Y.card : ℝ)| ^ (2 * t)
          ≤ (2 : ℝ) ^ D * ((∑ y : Fin n → Fin m → Bool, (W y) ^ (2 * t)) / (2 : ℝ) ^ (n * m)) :=
            hjensen
        _ = (2 : ℝ) ^ D * ((evenTuples.card : ℝ) / (X.card : ℝ) ^ (2 * t)) := by rw [hmoment]
        _ ≤ (2 : ℝ) ^ D * ((8 * (t : ℝ)) / τ) ^ (t * S.card) := by gcongr
    have hrhs :
        ((2 : ℝ) ^ (D / (2 * t : ℝ)) * ((8 * (t : ℝ)) / τ) ^ ((S.card : ℝ) / 2)) ^ (2 * t) =
          (2 : ℝ) ^ D * ((8 * (t : ℝ)) / τ) ^ (t * S.card) := by
      rw [mul_pow]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; field_simp
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        congr 1; push_cast; ring
    rw [hrhs]; exact hcomb
  exact le_of_pow_le_pow_left₀ (by omega : 2 * t ≠ 0) (by positivity) hpow_le

/-! ### index-gadget uniformity(ii): Pointwise uniformity on `ρ`-structured rectangles -/

private theorem sum_nonempty_subsets_pow_le {α : Type*}
    (J : Finset α) {u : ℝ} (hu : 0 ≤ u) (hku : (J.card : ℝ) * u ≤ 1 / 2) :
    (∑ S ∈ J.powerset with S.Nonempty, u ^ S.card) ≤ 2 * (J.card : ℝ) * u := by
  classical
  have h1 : (∑ S ∈ J.powerset with S.Nonempty, u ^ S.card) = (1 + u) ^ J.card - 1 := by
    have htot : ∑ S ∈ J.powerset, u ^ S.card = (1 + u) ^ J.card := by
      rw [Finset.sum_powerset_apply_card]
      simpa [add_comm, one_pow, mul_one, mul_comm] using (add_pow u 1 J.card).symm
    have hsplit := sum_filter_add_sum_filter_not J.powerset Finset.Nonempty (fun S => u ^ S.card)
    have hempty : ∑ S ∈ J.powerset with ¬ S.Nonempty, u ^ S.card = 1 := by
      rw [sum_eq_single_of_mem ∅ (by simp) fun S hS hne =>
        absurd (not_nonempty_iff_eq_empty.mp (mem_filter.mp hS).2) hne]
      simp
    linarith
  rw [h1]
  suffices h : ∀ k : ℕ, (k : ℝ) * u ≤ 1 / 2 → (1 + u) ^ k - 1 ≤ 2 * (k : ℝ) * u from
    h J.card hku
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hku'
    have hku_prev : (k : ℝ) * u ≤ 1 / 2 := by push_cast at hku'; nlinarith
    have hpow : (1 + u) ^ k ≤ 1 + 2 * (k : ℝ) * u := by linarith [ih hku_prev]
    have hpow_le_two : (1 + u) ^ k ≤ 2 := by linarith
    rw [pow_succ]; push_cast; nlinarith

/-- General quantitative form of index-gadget uniformity(ii). -/
theorem index_gadget_pointwise_close {n m t : ℕ} (ht : 1 ≤ t) {τ D : ℝ} (hτ : 0 < τ)
    {ρ : PartialAssignment n}
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty) (hdense : IsDense τ (freePos ρ) X)
    {Y : Finset (Fin n → Fin m → Bool)} (hY : Y.Nonempty)
    (hYD : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ D * Y.card)
    (hcons : ∀ x ∈ X, ∀ y ∈ Y, ConsistentWith (ind x y) ρ)
    (hsmall : ((freePos ρ).card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / τ) ≤ 1 / 2)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    |(2 : ℝ) ^ (freePos ρ).card *
      (((X ×ˢ Y).filter fun p => ind p.1 p.2 = z).card : ℝ) / ((X.card : ℝ) * Y.card) - 1| ≤
      (2 : ℝ) ^ (D / (2 * t : ℝ)) *
        (2 * ((freePos ρ).card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / τ)) := by
  classical
  set J := freePos ρ
  let μX : PMF (Fin n → Fin m) := PMF.uniformOfFinset X hX
  let μY : PMF (Fin n → Fin m → Bool) := PMF.uniformOfFinset Y hY
  let F : (Fin n → Fin m) → (Fin n → Fin m → Bool) → (J → Bool) :=
    fun x y i => ind x y i.1
  let law : PMF (J → Bool) := μX.bind fun x => μY.map (F x)
  let zJ : J → Bool := fun i => z i.1
  have hlaw_zJ : (law zJ).toReal =
      (((X ×ˢ Y).filter fun p => ind p.1 p.2 = z).card : ℝ) / ((X.card : ℝ) * Y.card) := by
    have hmatch : ∀ x ∈ X, ∀ y ∈ Y, F x y = zJ ↔ ind x y = z := by
      intro x hx y hy
      constructor
      · intro h
        funext i
        by_cases hi : i ∈ J
        · exact congrFun h ⟨i, hi⟩
        · have hne : ρ i ≠ none := fun hnone => hi (mem_filter.mpr ⟨mem_univ _, hnone⟩)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
          rw [hcons x hx y hy i b hb, hz i b hb]
      · intro h; funext i; exact congrFun h i.1
    have h1 : law zJ = ∑ x ∈ X, (X.card : ENNReal)⁻¹ *
        ∑ y ∈ Y, if F x y = zJ then (Y.card : ENNReal)⁻¹ else 0 := by
      simp only [law, μX, μY, _root_.PMF.bind_apply, _root_.PMF.map_apply,
        PMF.uniformOfFinset_apply]
      rw [tsum_eq_sum (s := X) (fun x hx => by simp [hx])]
      refine sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceIte]
      congr 1
      rw [tsum_eq_sum (s := Y) (fun y hy => by simp [hy])]
      refine sum_congr rfl fun y hy => ?_
      by_cases hfy : zJ = F x y
      · simp [hfy, hy]
      · simp [hfy, Ne.symm hfy]
    rw [h1, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hX.card_pos.ne'))
        (ENNReal.sum_ne_top.mpr fun y _ => by split_ifs <;> simp [hY.card_pos.ne']))]
    have htoReal : ∀ x ∈ X,
        ((X.card : ENNReal)⁻¹ * ∑ y ∈ Y, if F x y = zJ then (Y.card : ENNReal)⁻¹ else 0).toReal =
          (∑ y ∈ Y, if ind x y = z then (1 : ℝ) else 0) / ((X.card : ℝ) * Y.card) := by
      intro x hx
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun y _ => by split_ifs <;> simp [hY.card_pos.ne'])]
      have hinner :
          (∑ y ∈ Y, (if F x y = zJ then (Y.card : ENNReal)⁻¹ else 0).toReal) =
            (∑ y ∈ Y, if ind x y = z then (1 : ℝ) else 0) / (Y.card : ℝ) := by
        rw [sum_div]
        refine sum_congr rfl fun y hy => ?_
        by_cases hfy : F x y = zJ
        · simp [hfy, (hmatch x hx y hy).mp hfy]
        · simp [hfy, mt (hmatch x hx y hy).mpr hfy]
      rw [hinner]; ring
    rw [sum_congr rfl htoReal, ← sum_div]
    congr 1
    rw [← sum_product', sum_boole]
  have hf := abs_mul_mass_sub_one_le_sum_abs_bias law zJ
  rw [Fintype.card_coe, hlaw_zJ, mul_div_assoc'] at hf
  refine hf.trans ?_
  have hbias_le : ∀ T : Finset J, T.Nonempty →
      |bias law T| ≤
        (2 : ℝ) ^ (D / (2 * t : ℝ)) * (Real.sqrt ((8 * (t : ℝ)) / τ)) ^ T.card := by
    intro T _
    let S : Finset (Fin n) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSJ : S ⊆ J := fun i hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp hi; exact j.2
    have hScard : S.card = T.card := card_map _
    have hbias_eq : bias law T =
        (∑ x ∈ X, ∑ y ∈ Y, signVal (parityOn S (ind x y))) / ((X.card : ℝ) * Y.card) := by
      rw [bias_bind_map_eq]
      have hpar : ∀ x y, parityOn T (F x y) = parityOn S (ind x y) := by
        intro x y
        simp only [parityOn, S, F]
        congr 2
        have hmap :
            (T.map ⟨Subtype.val, Subtype.val_injective⟩).filter (fun i => ind x y i = true) =
            (T.filter fun i => ind x y i.1 = true).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext i
          simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨j, ⟨hj, h⟩, rfl⟩
          · rintro ⟨j, ⟨hj, h⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, h⟩
        rw [hmap, card_map]
      simp_rw [hpar, μX, μY, PMF.uniformOfFinset_apply]
      rw [← sum_subset (subset_univ X) (fun x _ hx => by simp [hx])]
      trans (∑ x ∈ X, (∑ y ∈ Y, signVal (parityOn S (ind x y))) / ((X.card : ℝ) * Y.card))
      · refine sum_congr rfl fun x hx => ?_
        rw [← sum_subset (subset_univ Y) (fun y _ hy => by simp [hy]), sum_div]
        refine sum_congr rfl fun y hy => ?_
        simp only [hx, hy, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring
      · rw [← sum_div]
    rw [hbias_eq]
    have hb := abs_parity_bias_ind_le ht hτ hSJ hX hdense hY hYD
    rw [hScard] at hb
    refine hb.trans_eq ?_
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  calc (∑ T : Finset J with T.Nonempty, |bias law T|)
      ≤ ∑ T : Finset J with T.Nonempty,
          (2 : ℝ) ^ (D / (2 * t : ℝ)) * (Real.sqrt ((8 * (t : ℝ)) / τ)) ^ T.card :=
        sum_le_sum fun T hT => hbias_le T (mem_filter.mp hT).2
    _ = (2 : ℝ) ^ (D / (2 * t : ℝ)) *
          ∑ T : Finset J with T.Nonempty, (Real.sqrt ((8 * (t : ℝ)) / τ)) ^ T.card := by
        rw [← mul_sum]
    _ = (2 : ℝ) ^ (D / (2 * t : ℝ)) *
          ∑ S ∈ J.powerset with S.Nonempty, (Real.sqrt ((8 * (t : ℝ)) / τ)) ^ S.card := by
        congr 1
        refine sum_nbij'
          (fun T : Finset J => T.map ⟨Subtype.val, Subtype.val_injective⟩)
          (fun S : Finset (Fin n) => S.subtype (· ∈ J))
          ?_ ?_ ?_ ?_ ?_
        · intro T hT
          simp only [mem_filter, mem_powerset] at hT ⊢
          refine ⟨fun i hi => ?_, hT.2.map⟩
          obtain ⟨j, _, rfl⟩ := mem_map.mp hi; exact j.2
        · intro S hS
          simp only [mem_filter, mem_powerset, mem_univ, true_and] at hS ⊢
          obtain ⟨i, hi⟩ := hS.2; exact ⟨⟨i, hS.1 hi⟩, mem_subtype.mpr hi⟩
        · intro T _; ext ⟨i, hi⟩
          simp only [mem_subtype, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
          exact ⟨fun ⟨a, ha, h, heq⟩ => by subst heq; exact h, fun h => ⟨i, hi, h, rfl⟩⟩
        · intro S hS
          have hSJ : S ⊆ J := mem_powerset.mp (mem_filter.mp hS).1
          ext i
          simp only [mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists]
          exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hi => ⟨i, hSJ hi, hi, rfl⟩⟩
        · intro T _; simp
    _ ≤ (2 : ℝ) ^ (D / (2 * t : ℝ)) *
          (2 * (J.card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / τ)) := by
        gcongr; exact sum_nonempty_subsets_pow_le J (Real.sqrt_nonneg _) hsmall

/-! ### index-gadget uniformity(i): Marginals of uniform distribution on a slice -/

/-- Shared ratio arithmetic helper for proving `|cA / slice - a / total| ≤ 4 * δ`. -/
private theorem abs_ratio_sub_le_four_mul {cA slice a total s δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hslice : 0 < slice) (htot : 0 < total)
    (ha_nonneg0 : 0 ≤ a) (ha_le : a ≤ total) (hs : 0 < s)
    (hsl_lo : (1 - δ) * total * s ≤ slice) (hsl_hi : slice ≤ (1 + δ) * total * s)
    (hc_lo : (1 - δ) * a * s ≤ cA) (hc_hi : cA ≤ (1 + δ) * a * s) :
    |cA / slice - a / total| ≤ 4 * δ := by
  have ha_div : a / total ≤ 1 := (div_le_one htot).mpr ha_le
  have ha_nonneg : 0 ≤ a / total := div_nonneg ha_nonneg0 htot.le
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ'_pos : 0 < 1 + δ := by linarith
  have hhi : cA / slice - a / total ≤ 4 * δ := by
    have hratio : cA / slice ≤ ((1 + δ) / (1 - δ)) * (a / total) := by
      rw [div_le_iff₀ hslice]
      calc cA ≤ (1 + δ) * a * s := hc_hi
        _ = ((1 + δ) / (1 - δ)) * (a / total) * ((1 - δ) * total * s) := by
            field_simp [h1δ_pos.ne', htot.ne']
        _ ≤ ((1 + δ) / (1 - δ)) * (a / total) * slice := by gcongr
    have hfrac : (1 + δ) / (1 - δ) - 1 ≤ 4 * δ := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1δ_pos]; nlinarith
    nlinarith
  have hlo : -(4 * δ) ≤ cA / slice - a / total := by
    have hratio : ((1 - δ) / (1 + δ)) * (a / total) ≤ cA / slice := by
      rw [le_div_iff₀ hslice]
      calc ((1 - δ) / (1 + δ)) * (a / total) * slice
          ≤ ((1 - δ) / (1 + δ)) * (a / total) * ((1 + δ) * total * s) := by gcongr
        _ = (1 - δ) * a * s := by field_simp [h1δ'_pos.ne', htot.ne']
        _ ≤ cA := hc_lo
    have hfrac : 1 - (1 - δ) / (1 + δ) ≤ 4 * δ := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1δ'_pos]; nlinarith
    nlinarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Extract lower and upper cardinality bounds from pointwise closeness. -/
private theorem slice_bounds_of_pointwise {c x y p δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p)
    (h : |p * c / (x * y) - 1| ≤ δ) :
    (1 - δ) * x * (y / p) ≤ c ∧ c ≤ (1 + δ) * x * (y / p) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · have hlo : 1 - δ ≤ p * c / (x * y) := by linarith
    rw [le_div_iff₀ (mul_pos hx hy)] at hlo
    have : (1 - δ) * x * y ≤ p * c := by linarith
    calc (1 - δ) * x * (y / p) = ((1 - δ) * x * y) / p := by ring
      _ ≤ (p * c) / p := div_le_div_of_nonneg_right this hp.le
      _ = c := by field_simp [hp.ne']
  · have hhi : p * c / (x * y) ≤ 1 + δ := by linarith
    rw [div_le_iff₀ (mul_pos hx hy)] at hhi
    have : p * c ≤ (1 + δ) * x * y := by linarith
    calc c = (p * c) / p := by field_simp [hp.ne']
      _ ≤ ((1 + δ) * x * y) / p := div_le_div_of_nonneg_right this hp.le
      _ = (1 + δ) * x * (y / p) := by ring

/-- The `X`-marginal of the uniform distribution on a slice is TV-close to `Unif(X)`. -/
theorem index_gadget_marginal_X_tv_close {n m t : ℕ} (ht : 1 ≤ t) {τ D ε δ : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {ρ : PartialAssignment n}
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty) (hdense : IsDense τ (freePos ρ) X)
    {Y : Finset (Fin n → Fin m → Bool)} (hY : Y.Nonempty)
    (hYD : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ D * Y.card)
    (hcons : ∀ x ∈ X, ∀ y ∈ Y, ConsistentWith (ind x y) ρ)
    (hsmall : ((freePos ρ).card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / (τ * ε)) ≤ 1 / 2)
    (hbound : (2 : ℝ) ^ (D / (2 * t : ℝ)) *
      (2 * ((freePos ρ).card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / (τ * ε))) ≤ δ)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    let slice := (X ×ˢ Y).filter fun p => ind p.1 p.2 = z
    ∃ hne : slice.Nonempty,
      IsTVClose (4 * δ)
        ((PMF.uniformOfFinset slice hne).map Prod.fst)
        (PMF.uniformOfFinset X hX) := by
  classical
  intro slice
  set J := freePos ρ
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have h2Jpos : (0 : ℝ) < (2 : ℝ) ^ J.card := by positivity
  have hsqrt_mono : Real.sqrt ((8 * (t : ℝ)) / τ) ≤ Real.sqrt ((8 * (t : ℝ)) / (τ * ε)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right hτ.le (by linarith)))
  have hsmall_X : (J.card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / τ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsqrt_mono (Nat.cast_nonneg _)).trans hsmall
  have hpt_X : |(2 : ℝ) ^ J.card * (slice.card : ℝ) / ((X.card : ℝ) * Y.card) - 1| ≤ δ :=
    (index_gadget_pointwise_close ht hτ hX hdense hY hYD hcons hsmall_X z hz).trans
      ((by gcongr : _ ≤ _).trans hbound)
  obtain ⟨hsl_lo, hsl_hi⟩ := slice_bounds_of_pointwise hXpos hYpos h2Jpos hpt_X
  have hslice_pos : (0 : ℝ) < slice.card :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hXpos) (div_pos hYpos h2Jpos)) hsl_lo
  have hne : slice.Nonempty := card_pos.mp (Nat.cast_pos.mp hslice_pos)
  refine ⟨hne, isTVClose_iff_forall_finset.mpr fun E => ?_⟩
  set E' := E ∩ X
  have hμ_E :
      ∑ x ∈ E, (((PMF.uniformOfFinset slice hne).map Prod.fst) x).toReal =
        (((E' ×ˢ Y).filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) := by
    have hterm : ∀ x : Fin n → Fin m,
        (((PMF.uniformOfFinset slice hne).map Prod.fst) x).toReal =
          ((slice.filter fun p => p.1 = x).card : ℝ) / (slice.card : ℝ) := by
      intro x
      simp only [_root_.PMF.map_apply, PMF.uniformOfFinset_apply]
      rw [tsum_eq_sum (s := slice) (fun p hp => by simp [hp]),
        ENNReal.toReal_sum (fun p _ => by split_ifs <;> simp [hne.card_pos.ne'])]
      trans (∑ p ∈ slice, if p.1 = x then (slice.card : ℝ)⁻¹ else 0)
      · refine sum_congr rfl fun p hp => ?_
        by_cases hpx : p.1 = x
        · simp [hpx, hp]
        · simp [hpx, Ne.symm hpx]
      · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    simp_rw [hterm, ← sum_div]
    congr 1
    have hpart : (∑ x ∈ E, (slice.filter fun p => p.1 = x).card) =
        (slice.filter fun p => p.1 ∈ E).card := by
      rw [← card_biUnion]
      · congr 1; ext p; simp [and_comm]
      · intro a _ b _ hab; rw [Function.onFun, disjoint_left]; intro p hpa hpb
        exact hab ((mem_filter.mp hpa).2.symm.trans (mem_filter.mp hpb).2)
    have heq_set : (slice.filter fun p => p.1 ∈ E) = (E' ×ˢ Y).filter fun p => ind p.1 p.2 = z := by
      ext ⟨x, y⟩; simp only [slice, E', mem_filter, mem_product, mem_inter]; tauto
    exact_mod_cast hpart.trans (congrArg Finset.card heq_set)
  have hν_E :
      ∑ x ∈ E, ((PMF.uniformOfFinset X hX) x).toReal = (E'.card : ℝ) / (X.card : ℝ) := by
    have hterm : ∀ x, ((PMF.uniformOfFinset X hX) x).toReal =
        if x ∈ X then (X.card : ℝ)⁻¹ else 0 := fun x => by
      simp only [PMF.uniformOfFinset_apply]; split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv,
      filter_mem_eq_inter]
  rw [hμ_E, hν_E]
  have hlarge : ∀ A ⊆ X, ε * (X.card : ℝ) ≤ A.card →
      |(((A ×ˢ Y).filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) -
        (A.card : ℝ) / (X.card : ℝ)| ≤ 4 * δ := by
    intro A hAX hAsize
    have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos hε hXpos) hAsize
    have hAne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hApos)
    have hAdense : IsDense (τ * ε) J A := by
      have hc : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr (by linarith)
      have hcard : (X.card : ℝ) ≤ ε⁻¹ * A.card := by rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith
      simpa [div_inv_eq_mul] using hdense.of_subset hτ.le hc hAX hcard
    have hpt_A := (index_gadget_pointwise_close ht (mul_pos hτ hε) hAne hAdense hY hYD
      (fun x hx y hy => hcons x (hAX hx) y hy) hsmall z hz).trans hbound
    obtain ⟨hc_lo, hc_hi⟩ := slice_bounds_of_pointwise hApos hYpos h2Jpos hpt_A
    exact abs_ratio_sub_le_four_mul hδ hδ1 hslice_pos hXpos hApos.le
      (by exact_mod_cast card_le_card hAX) (div_pos hYpos h2Jpos) hsl_lo hsl_hi hc_lo hc_hi
  by_cases hbig : ε * (X.card : ℝ) ≤ E'.card
  · exact (abs_le.mp (hlarge E' inter_subset_right hbig)).2
  · have hadd : (E'.card : ℝ) + ((X \ E').card : ℝ) = X.card := by
      have hnat := card_sdiff_add_card_eq_card (show E' ⊆ X from inter_subset_right)
      exact_mod_cast (add_comm _ _).trans hnat
    have hcomp := (abs_le.mp (hlarge (X \ E') sdiff_subset (by nlinarith))).1
    have hadd_X : (E'.card : ℝ) / (X.card : ℝ) + ((X \ E').card : ℝ) / (X.card : ℝ) = 1 := by
      rw [← add_div, hadd, div_self hXpos.ne']
    have hadd_slice :
        (((E' ×ˢ Y).filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) +
        ((((X \ E') ×ˢ Y).filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hslice_pos.ne']
      have hdisj : Disjoint
          ((E' ×ˢ Y).filter fun p => ind p.1 p.2 = z)
          (((X \ E') ×ˢ Y).filter fun p => ind p.1 p.2 = z) := by
        rw [disjoint_left]; intro p hp1 hp2
        exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp2).1).1).2
          (mem_product.mp (mem_filter.mp hp1).1).1
      have hunion :
          ((E' ×ˢ Y).filter fun p => ind p.1 p.2 = z) ∪
          (((X \ E') ×ˢ Y).filter fun p => ind p.1 p.2 = z) = slice := by
        ext ⟨x, y⟩; simp only [slice, E', mem_union, mem_filter, mem_product, mem_inter, mem_sdiff]
        tauto
      exact_mod_cast (card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    linarith

/-- The `Y`-marginal of the uniform distribution on a slice is TV-close to `Unif(Y)`. -/
theorem index_gadget_marginal_Y_tv_close {n m t : ℕ} (ht : 1 ≤ t) {τ D ε δ : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {ρ : PartialAssignment n}
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty) (hdense : IsDense τ (freePos ρ) X)
    {Y : Finset (Fin n → Fin m → Bool)} (hY : Y.Nonempty)
    (hYD : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ D * Y.card)
    (hcons : ∀ x ∈ X, ∀ y ∈ Y, ConsistentWith (ind x y) ρ)
    (hsmall : ((freePos ρ).card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / τ) ≤ 1 / 2)
    (hbound : (2 : ℝ) ^ ((D + Real.logb 2 ε⁻¹) / (2 * t : ℝ)) *
      (2 * ((freePos ρ).card : ℝ) * Real.sqrt ((8 * (t : ℝ)) / τ)) ≤ δ)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    let slice := (X ×ˢ Y).filter fun p => ind p.1 p.2 = z
    ∃ hne : slice.Nonempty,
      IsTVClose (4 * δ)
        ((PMF.uniformOfFinset slice hne).map Prod.snd)
        (PMF.uniformOfFinset Y hY) := by
  classical
  intro slice
  set J := freePos ρ
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have h2Jpos : (0 : ℝ) < (2 : ℝ) ^ J.card := by positivity
  have hlog_pos : 0 ≤ Real.logb 2 ε⁻¹ :=
    Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr (by linarith))
  have hD_le : D / (2 * t : ℝ) ≤ (D + Real.logb 2 ε⁻¹) / (2 * t : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hpt_Y : |(2 : ℝ) ^ J.card * (slice.card : ℝ) / ((X.card : ℝ) * Y.card) - 1| ≤ δ :=
    (index_gadget_pointwise_close ht hτ hX hdense hY hYD hcons hsmall z hz).trans
      ((by gcongr; norm_num : _ ≤ _).trans hbound)
  obtain ⟨hsl_lo, hsl_hi⟩ := slice_bounds_of_pointwise hYpos hXpos h2Jpos
    (by simpa [mul_comm (X.card : ℝ)] using hpt_Y)
  have hslice_pos : (0 : ℝ) < slice.card :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hYpos) (div_pos hXpos h2Jpos)) hsl_lo
  have hne : slice.Nonempty := card_pos.mp (Nat.cast_pos.mp hslice_pos)
  refine ⟨hne, isTVClose_iff_forall_finset.mpr fun F => ?_⟩
  set F' := F ∩ Y
  have hμ_F :
      ∑ y ∈ F, (((PMF.uniformOfFinset slice hne).map Prod.snd) y).toReal =
        (((X ×ˢ F').filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) := by
    have hterm : ∀ y : Fin n → Fin m → Bool,
        (((PMF.uniformOfFinset slice hne).map Prod.snd) y).toReal =
          ((slice.filter fun p => p.2 = y).card : ℝ) / (slice.card : ℝ) := by
      intro y
      simp only [_root_.PMF.map_apply, PMF.uniformOfFinset_apply]
      rw [tsum_eq_sum (s := slice) (fun p hp => by simp [hp]),
        ENNReal.toReal_sum (fun p _ => by split_ifs <;> simp [hne.card_pos.ne'])]
      trans (∑ p ∈ slice, if p.2 = y then (slice.card : ℝ)⁻¹ else 0)
      · refine sum_congr rfl fun p hp => ?_
        by_cases hpy : p.2 = y
        · simp [hpy, hp]
        · simp [hpy, Ne.symm hpy]
      · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    simp_rw [hterm, ← sum_div]
    congr 1
    have hpart : (∑ y ∈ F, (slice.filter fun p => p.2 = y).card) =
        (slice.filter fun p => p.2 ∈ F).card := by
      rw [← card_biUnion]
      · congr 1; ext p; simp [and_comm]
      · intro a _ b _ hab; rw [Function.onFun, disjoint_left]; intro p hpa hpb
        exact hab ((mem_filter.mp hpa).2.symm.trans (mem_filter.mp hpb).2)
    have heq_set : (slice.filter fun p => p.2 ∈ F) = (X ×ˢ F').filter fun p => ind p.1 p.2 = z := by
      ext ⟨x, y⟩; simp only [slice, F', mem_filter, mem_product, mem_inter]; tauto
    exact_mod_cast hpart.trans (congrArg Finset.card heq_set)
  have hν_F :
      ∑ y ∈ F, ((PMF.uniformOfFinset Y hY) y).toReal = (F'.card : ℝ) / (Y.card : ℝ) := by
    have hterm : ∀ y, ((PMF.uniformOfFinset Y hY) y).toReal =
        if y ∈ Y then (Y.card : ℝ)⁻¹ else 0 := fun y => by
      simp only [PMF.uniformOfFinset_apply]; split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv,
      filter_mem_eq_inter]
  rw [hμ_F, hν_F]
  have hlarge : ∀ B ⊆ Y, ε * (Y.card : ℝ) ≤ B.card →
      |(((X ×ˢ B).filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) -
        (B.card : ℝ) / (Y.card : ℝ)| ≤ 4 * δ := by
    intro B hBY hBsize
    have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (mul_pos hε hYpos) hBsize
    have hBne : B.Nonempty := card_pos.mp (Nat.cast_pos.mp hBpos)
    have hBD : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (D + Real.logb 2 ε⁻¹) * B.card := by
      rw [Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε)]
      have hYle : (Y.card : ℝ) ≤ ε⁻¹ * B.card := by rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith
      calc (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ D * Y.card := hYD
        _ ≤ (2 : ℝ) ^ D * (ε⁻¹ * B.card) := by gcongr
        _ = (2 : ℝ) ^ D * ε⁻¹ * B.card := by ring
    have hpt_B := (index_gadget_pointwise_close ht hτ hX hdense hBne hBD
      (fun x hx y hy => hcons x hx y (hBY hy)) hsmall z hz).trans hbound
    obtain ⟨hc_lo, hc_hi⟩ := slice_bounds_of_pointwise hBpos hXpos h2Jpos
      (by simpa [mul_comm (X.card : ℝ)] using hpt_B)
    exact abs_ratio_sub_le_four_mul hδ hδ1 hslice_pos hYpos hBpos.le
      (by exact_mod_cast card_le_card hBY) (div_pos hXpos h2Jpos) hsl_lo hsl_hi hc_lo hc_hi
  by_cases hbig : ε * (Y.card : ℝ) ≤ F'.card
  · exact (abs_le.mp (hlarge F' inter_subset_right hbig)).2
  · have hadd : (F'.card : ℝ) + ((Y \ F').card : ℝ) = Y.card := by
      have hnat := card_sdiff_add_card_eq_card (show F' ⊆ Y from inter_subset_right)
      exact_mod_cast (add_comm _ _).trans hnat
    have hcomp := (abs_le.mp (hlarge (Y \ F') sdiff_subset (by nlinarith))).1
    have hadd_Y : (F'.card : ℝ) / (Y.card : ℝ) + ((Y \ F').card : ℝ) / (Y.card : ℝ) = 1 := by
      rw [← add_div, hadd, div_self hYpos.ne']
    have hadd_slice :
        (((X ×ˢ F').filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) +
        (((X ×ˢ (Y \ F')).filter fun p => ind p.1 p.2 = z).card : ℝ) / (slice.card : ℝ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hslice_pos.ne']
      have hdisj : Disjoint
          ((X ×ˢ F').filter fun p => ind p.1 p.2 = z)
          ((X ×ˢ (Y \ F')).filter fun p => ind p.1 p.2 = z) := by
        rw [disjoint_left]; intro p hp1 hp2
        exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hp2).1).2).2
          (mem_product.mp (mem_filter.mp hp1).1).2
      have hunion :
          ((X ×ˢ F').filter fun p => ind p.1 p.2 = z) ∪
          ((X ×ˢ (Y \ F')).filter fun p => ind p.1 p.2 = z) = slice := by
        ext ⟨x, y⟩; simp only [slice, F', mem_union, mem_filter, mem_product, mem_inter, mem_sdiff]
        tauto
      exact_mod_cast (card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    linarith


end CslibFrontier.Computability.Communication.Lifting
