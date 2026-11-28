module

public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.Extractor.GuvCondenser
public import CslibFrontier.Probability.Extractor.PolyWeakDesign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Condenser Composition Combinators and Standardized GUV / Trevisan Wrappers

Provides reusable probability combinators for composing condensers and strong seeded extractors,
together with standardized parameter wrappers `guvStd` and `trevStd` around `GuvCondenser` and
`PolyWeakDesign`.

## Main definitions

* `CslibFrontier.Probability.Extractor.splitEquiv`: splitting `BitString (a + b) ≃ BitString a ×
  BitString b`.
* `CslibFrontier.Probability.Extractor.guvStd`, `guvStdBits`: standardized GUV condenser.
* `CslibFrontier.Probability.Extractor.trevStd`, `trevStdBits`: standardized Trevisan strong
  extractor.

## Main results

* `CslibFrontier.Probability.Extractor.minEntropy_conditionalSnd_ge_of_joint`: joint-source chain
  rule.
* `CslibFrontier.Probability.Extractor.isSource_of_map_surjective`, `isSource_prod_uniform_left`,
  `isSource_bind_pair_of_close_uniform`: `IsSource` pullback, product, and staged conditioning.
* `CslibFrontier.Probability.Extractor.isStrongExtractor_comp_cond`, `isStrongExtractor_split`:
  condenser-extractor and split-and-seed composition.
* `CslibFrontier.Probability.Extractor.isSource_guvStd`, `isStrongExtractor_trevStd`: standardized
  bounds.
-/

public section

namespace CslibFrontier.Probability.Extractor

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal ENNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Bit-string splitting and min-entropy / `IsSource` combinators -/

/-- Split a bit string of length `a + b` into its `a`-bit prefix and `b`-bit suffix. -/
@[expose] def splitEquiv (a b : ℕ) : BitString (a + b) ≃ BitString a × BitString b where
  toFun x := (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨a + j.1, by omega⟩)
  invFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv x := by
    funext i
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    ext i
    · simp [i.2]
    · have h : ¬ a + i.1 < a := by omega
      simp [h]

/-- Prefix half of `splitEquiv` corresponds to `List.take`. -/
theorem ofFn_splitEquiv_fst {a b : ℕ} (x : BitString (a + b)) :
    List.ofFn (splitEquiv a b x).1 = (List.ofFn x).take a := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [splitEquiv]

/-- Suffix half of `splitEquiv` corresponds to `List.drop`. -/
theorem ofFn_splitEquiv_snd {a b : ℕ} (x : BitString (a + b)) :
    List.ofFn (splitEquiv a b x).2 = (List.ofFn x).drop a := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [splitEquiv]

/-- Inverse `splitEquiv.symm` corresponds to `List.append`. -/
theorem ofFn_splitEquiv_symm {a b : ℕ} (u : BitString a) (v : BitString b) :
    List.ofFn ((splitEquiv a b).symm (u, v)) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_ofFn, splitEquiv, Equiv.coe_fn_symm_mk]
  by_cases h : i < a
  · simp [h, List.getElem_append_left]
  · simp only [h, ↓reduceDIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp

/-- `log₂ |BitString n| = n`. -/
theorem card_bitString_logb (n : ℕ) :
    Real.logb 2 (Fintype.card (BitString n) : ℝ) = (n : ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Pointwise joint-source chain rule: if `J : PMF (L × α)` has min-entropy at least `H` and
observation `ℓ` has marginal probability at least `δ / |L|`, then `conditionalSnd J ℓ` has
min-entropy at least `H - log₂ |L| - log₂ δ⁻¹`. -/
theorem minEntropy_conditionalSnd_ge_of_joint {L α : Type*} [Fintype L]
    (J : PMF (L × α)) {H δ : ℝ} (hδ : 0 < δ) (hH : H ≤ minEntropy J)
    {ℓ : L} (hℓ : δ / (Fintype.card L : ℝ) ≤ ((J.map Prod.fst) ℓ).toReal) :
    H - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ ≤ minEntropy (conditionalSnd J ℓ) := by
  have : Nonempty L := ⟨ℓ⟩
  have hL_pos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hmarg_pos : 0 < ((J.map Prod.fst) ℓ).toReal := lt_of_lt_of_le (div_pos hδ hL_pos) hℓ
  rw [le_minEntropy_iff] at hH ⊢
  intro a
  have hmul : ((J.map Prod.fst) ℓ).toReal * (conditionalSnd J ℓ a).toReal = (J (ℓ, a)).toReal := by
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  have hdiv : (conditionalSnd J ℓ a).toReal ≤ (2 : ℝ) ^ (-H) / (δ / (Fintype.card L : ℝ)) := by
    calc (conditionalSnd J ℓ a).toReal
        = (J (ℓ, a)).toReal / ((J.map Prod.fst) ℓ).toReal := by
          rw [eq_div_iff hmarg_pos.ne', mul_comm, hmul]
      _ ≤ (2 : ℝ) ^ (-H) / (δ / (Fintype.card L : ℝ)) :=
          div_le_div₀ (by positivity) (hH (ℓ, a)) (div_pos hδ hL_pos) hℓ
  refine hdiv.trans_eq ?_
  rw [show -(H - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹) =
      (-H) + Real.logb 2 (Fintype.card L) + Real.logb 2 δ⁻¹ by ring,
    Real.rpow_add two_pos, Real.rpow_add two_pos,
    Real.rpow_logb two_pos (by norm_num) hL_pos,
    Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hδ)]
  field_simp

/-- Marginalizing out the second coordinate drops min-entropy by at most `log₂ |β|`. -/
theorem minEntropy_map_fst_ge_sub {α β : Type*} [Fintype β] [Nonempty β]
    (p : PMF (α × β)) {k : ℝ} (hk : k ≤ minEntropy p) :
    k - Real.logb 2 (Fintype.card β) ≤ minEntropy (p.map Prod.fst) := by
  classical
  have hβ_pos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [le_minEntropy_iff] at hk ⊢
  intro a
  have hmap : ((p.map Prod.fst) a).toReal = ∑ b : β, (p (a, b)).toReal := by
    rw [map_fst_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  rw [hmap]
  calc ∑ b : β, (p (a, b)).toReal
      ≤ ∑ _b : β, (2 : ℝ) ^ (-k) := Finset.sum_le_sum fun b _ => hk (a, b)
    _ = (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (-(k - Real.logb 2 (Fintype.card β))) := by
        rw [show -(k - Real.logb 2 (Fintype.card β)) = Real.logb 2 (Fintype.card β) + (-k) by ring,
          Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hβ_pos]

/-- `IsSource` pulls back along any surjective map between finite types. -/
theorem isSource_of_map_surjective {α β : Type*} [Fintype α] [Fintype β]
    (J : PMF α) {f : α → β} (hf : Function.Surjective f) {H : ℝ} {δ : ℝ≥0}
    (h : IsSource (J.map f) H δ) : IsSource J H δ := by
  classical
  obtain ⟨Q, hQ_ent, hQ_dist⟩ := h
  choose sec hsec using hf
  let w : α → ℝ := fun a =>
    if ((J.map f) (f a)).toReal = 0 then
      if a = sec (f a) then (Q (f a)).toReal else 0
    else (Q (f a)).toReal * ((J a).toReal / ((J.map f) (f a)).toReal)
  have hw_nonneg (a : α) : 0 ≤ w a := by
    dsimp only [w]
    split_ifs <;> positivity
  have hw_fiber (b : β) : (∑ a : α, if f a = b then w a else 0) = (Q b).toReal := by
    by_cases hb : ((J.map f) b).toReal = 0
    · calc (∑ a : α, if f a = b then w a else 0)
          = ∑ a : α, if a = sec b then (Q b).toReal else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases hfa : f a = b
              · have hne_false : (if a = sec b then (Q b).toReal else 0) =
                    if a = sec b then (Q b).toReal else 0 := rfl
                simp only [hfa, ↓reduceIte, w, hb]
              · have hne : a ≠ sec b := fun heq => hfa (by rw [heq, hsec])
                simp [hfa, hne]
        _ = (Q b).toReal := by simp
    · have hsum_J : (∑ a : α, if f a = b then (J a).toReal else 0) = ((J.map f) b).toReal := by
        rw [map_apply_toReal]
        refine Finset.sum_congr rfl fun a _ => by simp [eq_comm]
      have hterm (a : α) : (if f a = b then w a else 0) =
          ((Q b).toReal / ((J.map f) b).toReal) * (if f a = b then (J a).toReal else 0) := by
        by_cases hfa : f a = b
        · simp only [hfa, ↓reduceIte, w, hb]; ring
        · simp [hfa]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hsum_J, div_mul_cancel₀ _ hb]
  have hw_sum : ∑ a : α, w a = 1 := by
    calc ∑ a : α, w a
        = ∑ a : α, ∑ b : β, if f a = b then w a else 0 :=
            Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ b : β, ∑ a : α, if f a = b then w a else 0 := Finset.sum_comm
      _ = ∑ b : β, (Q b).toReal := Finset.sum_congr rfl fun b _ => hw_fiber b
      _ = 1 := PMF.sum_toReal Q
  let J' : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw_nonneg a), hw_sum, ENNReal.ofReal_one])
  have hJ'_toReal (a : α) : (J' a).toReal = w a := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg a)]
  refine ⟨J', ?_, ?_⟩
  · rw [le_minEntropy_iff] at hQ_ent ⊢
    intro a
    rw [hJ'_toReal]
    have hwa_le : w a ≤ (Q (f a)).toReal := by
      dsimp only [w]
      split_ifs with h0 _
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
      · have hle : (J a).toReal ≤ ((J.map f) (f a)).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_map_apply J f a)
        have hpos : 0 < ((J.map f) (f a)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg ((div_le_one hpos).mpr hle)
    exact hwa_le.trans (hQ_ent (f a))
  · change dist J J' ≤ (δ : ℝ)
    have hQ_dist' : dist (J.map f) Q ≤ (δ : ℝ) := hQ_dist
    refine le_trans ?_ hQ_dist'
    rw [dist_eq, dist_eq]
    have hfiber_abs (b : β) :
        (∑ a : α, if f a = b then |(J a).toReal - (J' a).toReal| else 0) =
          |((J.map f) b).toReal - (Q b).toReal| := by
      by_cases hb : ((J.map f) b).toReal = 0
      · have hJ0 : ∀ a, f a = b → (J a).toReal = 0 := fun a hfa => by
          have hle : (J a).toReal ≤ ((J.map f) b).toReal :=
            hfa ▸ ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_map_apply J f a)
          linarith [ENNReal.toReal_nonneg (a := J a)]
        calc (∑ a : α, if f a = b then |(J a).toReal - (J' a).toReal| else 0)
            = ∑ a : α, if f a = b then w a else 0 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases hfa : f a = b
                · simp [hfa, hJ0 a hfa, hJ'_toReal, abs_of_nonneg (hw_nonneg a)]
                · simp [hfa]
          _ = (Q b).toReal := hw_fiber b
          _ = |((J.map f) b).toReal - (Q b).toReal| := by
                rw [hb, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      · have hpos : 0 < ((J.map f) b).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
        have hsum_J : (∑ a : α, if f a = b then (J a).toReal else 0) = ((J.map f) b).toReal := by
          rw [map_apply_toReal]
          refine Finset.sum_congr rfl fun a _ => by simp [eq_comm]
        have hterm (a : α) :
            (if f a = b then |(J a).toReal - (J' a).toReal| else 0) =
              |1 - (Q b).toReal / ((J.map f) b).toReal| *
                (if f a = b then (J a).toReal else 0) := by
          by_cases hfa : f a = b
          · simp only [hfa, ↓reduceIte, hJ'_toReal, w, hb]
            have hfac : (J a).toReal - (Q b).toReal * ((J a).toReal / ((J.map f) b).toReal) =
                (1 - (Q b).toReal / ((J.map f) b).toReal) * (J a).toReal := by ring
            rw [hfac, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          · simp [hfa]
        simp_rw [hterm]
        rw [← Finset.mul_sum, hsum_J]
        have heq : |1 - (Q b).toReal / ((J.map f) b).toReal| * ((J.map f) b).toReal =
            |(1 - (Q b).toReal / ((J.map f) b).toReal) * ((J.map f) b).toReal| := by
          rw [abs_mul, abs_of_pos hpos]
        rw [heq, sub_mul, one_mul, div_mul_cancel₀ _ hb]
    have hsum_eq : (∑ a : α, |(J a).toReal - (J' a).toReal|) =
        ∑ b : β, |((J.map f) b).toReal - (Q b).toReal| := by
      calc (∑ a : α, |(J a).toReal - (J' a).toReal|)
          = ∑ a : α, ∑ b : β, if f a = b then |(J a).toReal - (J' a).toReal| else 0 :=
              Finset.sum_congr rfl fun a _ => by simp
        _ = ∑ b : β, ∑ a : α, if f a = b then |(J a).toReal - (J' a).toReal| else 0 :=
              Finset.sum_comm
        _ = ∑ b : β, |((J.map f) b).toReal - (Q b).toReal| :=
              Finset.sum_congr rfl fun b _ => hfiber_abs b
    rw [hsum_eq]

/-- Pairing an independent uniform draw on the left adds `log₂ |α|` to min-entropy. -/
theorem isSource_prod_uniform_left {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    {p : PMF β} {H : ℝ} {δ : ℝ≥0} (hp : IsSource p H δ) :
    IsSource ((PMF.uniformOfFintype α).bind fun a => p.map fun b => (a, b))
      (Real.logb 2 (Fintype.card α) + H) δ := by
  classical
  obtain ⟨Q, hQ_ent, hQ_dist⟩ := hp
  refine ⟨(PMF.uniformOfFintype α).bind fun a => Q.map fun b => (a, b), ?_, ?_⟩
  · have hα_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    rw [le_minEntropy_iff] at hQ_ent ⊢
    rintro ⟨a, b⟩
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc (Fintype.card α : ℝ)⁻¹ * (Q b).toReal
        ≤ (Fintype.card α : ℝ)⁻¹ * (2 : ℝ) ^ (-H) :=
          mul_le_mul_of_nonneg_left (hQ_ent b) (by positivity)
      _ = (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card α) + H)) := by
          rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
            Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hα_pos]
  · change dist _ _ ≤ (δ : ℝ)
    rw [dist_bind_pair]
    have hQ_dist' : dist p Q ≤ (δ : ℝ) := hQ_dist
    calc ∑ a : α, ((PMF.uniformOfFintype α) a).toReal * dist p Q
        = dist p Q := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      _ ≤ (δ : ℝ) := hQ_dist'

/-- A distribution within distance `ε` of uniform puts at most `4 * ε` mass on outcomes with
probability exceeding `2 / |L|`. -/
private theorem toOuterMeasure_overHeavy_le_four {L : Type*} [Fintype L] [Nonempty L]
    (μ : PMF L) {ε : ℝ} (hdist : dist μ (PMF.uniformOfFintype L) ≤ ε) :
    (μ.toOuterMeasure {ℓ : L | 2 / (Fintype.card L : ℝ) < (μ ℓ).toReal}).toReal ≤ 4 * ε := by
  classical
  have hL_pos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hinv_pos : (0 : ℝ) < 1 / (Fintype.card L : ℝ) := by positivity
  set E : Set L := {ℓ : L | 2 / (Fintype.card L : ℝ) < (μ ℓ).toReal}
  rw [toOuterMeasure_apply_toReal]
  have hpt (ℓ : L) : (if ℓ ∈ E then (μ ℓ).toReal else 0) ≤
      2 * |(μ ℓ).toReal - ((PMF.uniformOfFintype L) ℓ).toReal| := by
    by_cases hℓ : ℓ ∈ E
    · rw [ite_eq_left hℓ]
      have hgt : 2 / (Fintype.card L : ℝ) < (μ ℓ).toReal := hℓ
      have hgt2 : 2 * (1 / (Fintype.card L : ℝ)) < (μ ℓ).toReal := by
        have : 2 * (1 / (Fintype.card L : ℝ)) = 2 / (Fintype.card L : ℝ) := by ring
        linarith
      have hu : ((PMF.uniformOfFintype L) ℓ).toReal = 1 / (Fintype.card L : ℝ) := by
        simp [PMF.uniformOfFintype_apply, one_div]
      rw [hu, abs_of_pos (by linarith)]
      linarith
    · rw [ite_eq_right hℓ]; positivity
  calc (∑ ℓ : L, if ℓ ∈ E then (μ ℓ).toReal else 0)
      ≤ ∑ ℓ : L, 2 * |(μ ℓ).toReal - ((PMF.uniformOfFintype L) ℓ).toReal| :=
        Finset.sum_le_sum fun ℓ _ => hpt ℓ
    _ = 4 * dist μ (PMF.uniformOfFintype L) := by
        rw [← Finset.mul_sum, dist_eq]; ring
    _ ≤ 4 * ε := by linarith

/-- **Staged conditioning for `IsSource`**: if `J : PMF (L × α)` has first marginal `ε`-close to
uniform (`5 * ε < 1 / 2`), and for every non-negligible observation `ℓ` (`ε / |L| ≤ μ ℓ`), applying
kernel `K` to `conditionalSnd J ℓ` gives an `(H_tail, δ_tail)`-source, then pairing `p.1` with
`K p.2` gives a `(log₂ |L| - 2 + H_tail, 5 * ε + δ_tail)`-source. -/
theorem isSource_bind_pair_of_close_uniform {L α β : Type*}
    [Fintype L] [Nonempty L] [Fintype β]
    (J : PMF (L × α)) (K : α → PMF β) {H_tail ε δ_tail : ℝ}
    (hε : 0 < ε) (h5ε : 5 * ε < 1 / 2) (hδ_tail : 0 ≤ δ_tail)
    (hdist : dist (J.map Prod.fst) (PMF.uniformOfFintype L) ≤ ε)
    (hcond : ∀ ℓ : L, ε / (Fintype.card L : ℝ) ≤ ((J.map Prod.fst) ℓ).toReal →
      IsSource ((conditionalSnd J ℓ).bind K) H_tail ⟨δ_tail, hδ_tail⟩) :
    IsSource (J.bind fun p => (K p.2).map fun b => (p.1, b))
      (Real.logb 2 (Fintype.card L) - 2 + H_tail)
      ⟨5 * ε + δ_tail, by linarith⟩ := by
  classical
  set μ : PMF L := J.map Prod.fst
  have hL_pos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  set G_low : Set L := {ℓ : L | ε / (Fintype.card L : ℝ) ≤ (μ ℓ).toReal}
  set G_hi : Set L := {ℓ : L | (μ ℓ).toReal ≤ 2 / (Fintype.card L : ℝ)}
  set G : Set L := G_low ∩ G_hi
  have hbad_low : (μ.toOuterMeasure G_lowᶜ).toReal ≤ ε := by
    have hcompl : G_lowᶜ = {ℓ : L | (μ ℓ).toReal < ε / (Fintype.card L : ℝ)} := by
      ext ℓ; simp [G_low]
    rw [hcompl]
    exact toOuterMeasure_badLeak_le μ hε.le
  have hbad_hi : (μ.toOuterMeasure G_hiᶜ).toReal ≤ 4 * ε := by
    have hcompl : G_hiᶜ = {ℓ : L | 2 / (Fintype.card L : ℝ) < (μ ℓ).toReal} := by
      ext ℓ; simp [G_hi]
    rw [hcompl]
    exact toOuterMeasure_overHeavy_le_four μ hdist
  have hbad_G : (μ.toOuterMeasure Gᶜ).toReal ≤ 5 * ε := by
    have hsub : Gᶜ ⊆ G_lowᶜ ∪ G_hiᶜ := fun ℓ hℓ => by
      simp only [G, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hℓ
      exact hℓ
    have h1 : (μ.toOuterMeasure Gᶜ).toReal ≤ (μ.toOuterMeasure (G_lowᶜ ∪ G_hiᶜ)).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    have h2 : (μ.toOuterMeasure (G_lowᶜ ∪ G_hiᶜ)).toReal ≤
        (μ.toOuterMeasure G_lowᶜ).toReal + (μ.toOuterMeasure G_hiᶜ).toReal := by
      have hle := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
        (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) G_lowᶜ G_hiᶜ)
      rwa [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_ne_top _ _)] at hle
    linarith
  have hG_ge_half : (1 / 2 : ℝ) < (μ.toOuterMeasure G).toReal := by
    have hsum := toOuterMeasure_toReal_add_compl μ G
    linarith
  have hG_nonempty : ∃ ℓ ∈ G, ℓ ∈ μ.support :=
    (toOuterMeasure_toReal_pos_iff μ G).mp (by linarith)
  let μ' : PMF L := μ.filter G hG_nonempty
  have hdist_μ : dist μ μ' ≤ 5 * ε := by
    rw [dist_filter μ G hG_nonempty]
    exact hbad_G
  have hμ'_ent : ∀ ℓ : L, (μ' ℓ).toReal ≤ (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card L) - 2)) := by
    intro ℓ
    rw [filter_apply_toReal]
    by_cases hℓ : ℓ ∈ G
    · rw [ite_eq_left hℓ]
      have hle_hi : (μ ℓ).toReal ≤ 2 / (Fintype.card L : ℝ) := hℓ.2
      calc (μ ℓ).toReal / (μ.toOuterMeasure G).toReal
          ≤ (2 / (Fintype.card L : ℝ)) / (1 / 2) :=
            div_le_div₀ (by positivity) hle_hi (by norm_num) hG_ge_half.le
        _ = 4 / (Fintype.card L : ℝ) := by ring
        _ = (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card L) - 2)) := by
            rw [show -(Real.logb 2 (Fintype.card L) - 2) = 2 + (-Real.logb 2 (Fintype.card L)) by
                ring,
              Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
              Real.rpow_logb two_pos (by norm_num) hL_pos]
            norm_num; ring
    · rw [ite_eq_right hℓ]; positivity
  have hQ_ex (ℓ : L) : ∃ Q : PMF β,
      ℓ ∈ G → H_tail ≤ minEntropy Q ∧ dist ((conditionalSnd J ℓ).bind K) Q ≤ δ_tail := by
    by_cases hℓ : ℓ ∈ G
    · obtain ⟨Q, hQe, hQd⟩ := hcond ℓ hℓ.1
      exact ⟨Q, fun _ => ⟨hQe, hQd⟩⟩
    · exact ⟨(conditionalSnd J ℓ).bind K, fun h => absurd h hℓ⟩
  choose Q hQ using hQ_ex
  let Q_all : PMF (L × β) := μ'.bind fun ℓ => (Q ℓ).map fun b => (ℓ, b)
  refine ⟨Q_all, ?_, ?_⟩
  · rw [le_minEntropy_iff]
    rintro ⟨ℓ, b⟩
    rw [show Q_all (ℓ, b) = μ' ℓ * Q ℓ b from bind_map_prodMk_apply μ' Q (ℓ, b), ENNReal.toReal_mul]
    by_cases hℓ : ℓ ∈ G
    · have hQb : (Q ℓ b).toReal ≤ (2 : ℝ) ^ (-H_tail) :=
        ((le_minEntropy_iff (Q ℓ)).mp (hQ ℓ hℓ).1) b
      calc (μ' ℓ).toReal * (Q ℓ b).toReal
          ≤ (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card L) - 2)) * (2 : ℝ) ^ (-H_tail) :=
            mul_le_mul (hμ'_ent ℓ) hQb ENNReal.toReal_nonneg (by positivity)
        _ = (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card L) - 2 + H_tail)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
    · have h0 : (μ' ℓ).toReal = 0 := by rw [filter_apply_toReal, ite_eq_right hℓ]
      rw [h0, zero_mul]; positivity
  · change dist _ Q_all ≤ 5 * ε + δ_tail
    have hrew : (J.bind fun p => (K p.2).map fun b => (p.1, b)) =
        μ.bind fun ℓ => ((conditionalSnd J ℓ).bind K).map fun b => (ℓ, b) := by
      dsimp only [μ]
      conv_lhs => rw [← bind_conditionalSnd J]
      simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [hrew]
    let mid : PMF (L × β) := μ'.bind fun ℓ => ((conditionalSnd J ℓ).bind K).map fun b => (ℓ, b)
    have h1 : dist (μ.bind fun ℓ => ((conditionalSnd J ℓ).bind K).map fun b => (ℓ, b)) mid ≤
        5 * ε :=
      (dist_bind_le μ μ' _).trans hdist_μ
    have h2 : dist mid Q_all ≤ δ_tail := by
      dsimp only [mid, Q_all]
      rw [dist_bind_pair]
      calc ∑ ℓ : L, (μ' ℓ).toReal * dist ((conditionalSnd J ℓ).bind K) (Q ℓ)
          ≤ ∑ ℓ : L, (μ' ℓ).toReal * δ_tail := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            by_cases hℓ : ℓ ∈ G
            · exact mul_le_mul_of_nonneg_left (hQ ℓ hℓ).2 ENNReal.toReal_nonneg
            · have h0 : (μ' ℓ).toReal = 0 := by rw [filter_apply_toReal, ite_eq_right hℓ]
              simp [h0]
        _ = δ_tail := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    calc dist (μ.bind fun ℓ => ((conditionalSnd J ℓ).bind K).map fun b => (ℓ, b)) Q_all
        ≤ dist (μ.bind fun ℓ => ((conditionalSnd J ℓ).bind K).map fun b => (ℓ, b)) mid +
            dist mid Q_all := dist_triangle _ _ _
      _ ≤ 5 * ε + δ_tail := add_le_add h1 h2

/-- **Composing a condenser with a strong extractor**: if `cond` maps every `k`-source `src`
together with seed `s₁` to a `(log₂ |S₁| + k_c, 2 ^ (-e₁))`-source, and `inner` is a strong
`(k_c - e₁, ε₂)`-extractor, then `(s₁, s₂) ↦ inner (cond x s₁) s₂` is a strong
`(k, 3 * 2 ^ (-e₁) + ε₂)`-extractor. -/
theorem isStrongExtractor_comp_cond {X S₁ Y S₂ Z : Type*}
    [Fintype S₁] [Nonempty S₁] [Fintype Y]
    [Fintype S₂] [Nonempty S₂] [Fintype Z] [Nonempty Z]
    {cond : X → S₁ → Y} {inner : Y → S₂ → Z}
    {k k_c ε₂ : ℝ} {e₁ : ℕ} (hε₂ : 0 ≤ ε₂)
    (hcond : ∀ src : PMF X, k ≤ minEntropy src →
      IsSource (src.bind fun x => (PMF.uniformOfFintype S₁).map fun s₁ => (s₁, cond x s₁))
        (Real.logb 2 (Fintype.card S₁) + k_c) ⟨(2 : ℝ) ^ (-(e₁ : ℤ)), by positivity⟩)
    (hinner : IsStrongExtractor inner (k_c - (e₁ : ℝ)) ε₂) :
    IsStrongExtractor (fun x (s : S₁ × S₂) => inner (cond x s.1) s.2)
      k (3 * (2 : ℝ) ^ (-(e₁ : ℤ)) + ε₂) := by
  classical
  intro src hsrc
  set ε₁ : ℝ := (2 : ℝ) ^ (-(e₁ : ℤ))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hlog_ε₁ : Real.logb 2 ε₁⁻¹ = (e₁ : ℝ) := by
    simp only [ε₁, zpow_neg, zpow_natCast, inv_inv, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  set J : PMF (S₁ × Y) := src.bind fun x => (PMF.uniformOfFintype S₁).map fun s₁ => (s₁, cond x s₁)
  obtain ⟨Q, hQ_ent, hQ_dist⟩ := hcond src hsrc
  have hQ_dist' : dist J Q ≤ ε₁ := hQ_dist
  have hJ_fst : J.map Prod.fst = PMF.uniformOfFintype S₁ := by
    simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id _
  have hQf_dist : dist (Q.map Prod.fst) (PMF.uniformOfFintype S₁) ≤ ε₁ := by
    rw [← hJ_fst, dist_comm]
    exact (dist_map_le J Q Prod.fst).trans hQ_dist'
  let step : S₁ × Y → PMF ((S₁ × S₂) × Z) := fun p =>
    (PMF.uniformOfFintype S₂).map fun s₂ => ((p.1, s₂), inner p.2 s₂)
  have hreal_eq : (src.bind fun x => (PMF.uniformOfFintype (S₁ × S₂)).map fun s =>
        (s, inner (cond x s.1) s.2)) = J.bind step := by
    simp only [J, step, ← uniformOfFintype_prod, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
  rw [hreal_eq]
  have hd1 : dist (J.bind step) (Q.bind step) ≤ ε₁ := (dist_bind_le J Q step).trans hQ_dist'
  let e := Equiv.prodAssoc S₁ S₂ Z
  have hdist_e (p q : PMF ((S₁ × S₂) × Z)) : dist p q = dist (p.map e) (q.map e) := by
    apply le_antisymm
    · have hp : (p.map e).map e.symm = p := by rw [PMF.map_comp]; simp [PMF.map_id]
      have hq : (q.map e).map e.symm = q := by rw [PMF.map_comp]; simp [PMF.map_id]
      conv_lhs => rw [← hp, ← hq]
      exact dist_map_le _ _ e.symm
    · exact dist_map_le p q e
  have hQe : (Q.bind step).map e =
      (Q.map Prod.fst).bind fun s₁ =>
        ((conditionalSnd Q s₁).bind fun y =>
          (PMF.uniformOfFintype S₂).map fun s₂ => (s₂, inner y s₂)).map (s₁, ·) := by
    conv_lhs => rw [← bind_conditionalSnd Q]
    simp only [step, e, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      Equiv.prodAssoc_apply]
  have hUe : (PMF.uniformOfFintype ((S₁ × S₂) × Z)).map e =
      (PMF.uniformOfFintype S₁).bind fun s₁ =>
        (PMF.uniformOfFintype (S₂ × Z)).map (s₁, ·) := by
    rw [uniformOfFintype_map_equiv, ← uniformOfFintype_prod]
  let Qmid : PMF (S₁ × (S₂ × Z)) :=
    (Q.map Prod.fst).bind fun s₁ => (PMF.uniformOfFintype (S₂ × Z)).map (s₁, ·)
  have hd2 : dist ((Q.bind step).map e) Qmid ≤ ε₁ + ε₂ := by
    rw [hQe]
    set G : Set S₁ := {s₁ | ε₁ / (Fintype.card S₁ : ℝ) ≤ ((Q.map Prod.fst) s₁).toReal}
    have hbad : ((Q.map Prod.fst).toOuterMeasure Gᶜ).toReal ≤ ε₁ := by
      have hcompl : Gᶜ = {s₁ | ((Q.map Prod.fst) s₁).toReal < ε₁ / (Fintype.card S₁ : ℝ)} := by
        ext s₁; simp [G]
      rw [hcompl]
      exact toOuterMeasure_badLeak_le (Q.map Prod.fst) hε₁_pos.le
    refine dist_bind_pair_le_of_compl_le (Q.map Prod.fst) _ _ G hε₂ hbad fun s₁ hs₁ _ => ?_
    have hent := minEntropy_conditionalSnd_ge_of_joint Q hε₁_pos hQ_ent hs₁
    rw [hlog_ε₁] at hent
    exact hinner (conditionalSnd Q s₁) (by linarith)
  have hd3 : dist Qmid ((PMF.uniformOfFintype ((S₁ × S₂) × Z)).map e) ≤ ε₁ := by
    rw [hUe]
    exact (dist_bind_le (Q.map Prod.fst) (PMF.uniformOfFintype S₁) _).trans hQf_dist
  have hd23 : dist (Q.bind step) (PMF.uniformOfFintype ((S₁ × S₂) × Z)) ≤ 2 * ε₁ + ε₂ := by
    rw [hdist_e]
    calc dist ((Q.bind step).map e) ((PMF.uniformOfFintype ((S₁ × S₂) × Z)).map e)
        ≤ dist ((Q.bind step).map e) Qmid +
            dist Qmid ((PMF.uniformOfFintype ((S₁ × S₂) × Z)).map e) := dist_triangle _ _ _
      _ ≤ (ε₁ + ε₂) + ε₁ := add_le_add hd2 hd3
      _ = 2 * ε₁ + ε₂ := by ring
  calc dist (J.bind step) (PMF.uniformOfFintype ((S₁ × S₂) × Z))
      ≤ dist (J.bind step) (Q.bind step) +
          dist (Q.bind step) (PMF.uniformOfFintype ((S₁ × S₂) × Z)) := dist_triangle _ _ _
    _ ≤ ε₁ + (2 * ε₁ + ε₂) := add_le_add hd1 hd23
    _ = 3 * ε₁ + ε₂ := by ring

/-- **Split-and-seed composition**: given a split `(X₁, X₂)` with a strong extractor `ext₂` on `X₂`
generating the seed for a strong extractor `ext₁` on `X₁`, `(x₁, x₂) ↦ ext₁ x₁ (ext₂ x₂ s)` is a
strong extractor whenever `minEntropy ≥ max (k₁ + log₂ |X₂|, k₂ + log₂ |X₁| + e)`. -/
theorem isStrongExtractor_split {X₁ X₂ S D Z : Type*}
    [Fintype X₁] [Fintype X₂] [Nonempty X₂]
    [Fintype S] [Nonempty S] [Fintype D] [Nonempty D] [Fintype Z] [Nonempty Z]
    {ext₁ : X₁ → D → Z} {ext₂ : X₂ → S → D}
    {k k₁ k₂ ε₁ ε₂ : ℝ} {e : ℕ} (hε₂ : 0 ≤ ε₂)
    (hk₁ : k₁ + Real.logb 2 (Fintype.card X₂) ≤ k)
    (hk₂ : k₂ + Real.logb 2 (Fintype.card X₁) + (e : ℝ) ≤ k)
    (hext₁ : IsStrongExtractor ext₁ k₁ ε₁)
    (hext₂ : IsStrongExtractor ext₂ k₂ ε₂) :
    IsStrongExtractor (fun (p : X₁ × X₂) (s : S) => ext₁ p.1 (ext₂ p.2 s))
      k ((2 : ℝ) ^ (-(e : ℤ)) + ε₂ + ε₁) := by
  classical
  intro R hR
  set δ : ℝ := (2 : ℝ) ^ (-(e : ℤ))
  have hδ_pos : 0 < δ := by positivity
  have hlog_δ : Real.logb 2 δ⁻¹ = (e : ℝ) := by
    simp only [δ, zpow_neg, zpow_natCast, inv_inv, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  set R₁ : PMF X₁ := R.map Prod.fst
  have hR₁_ent : k₁ ≤ minEntropy R₁ := by
    have h := minEntropy_map_fst_ge_sub R hR
    linarith
  let realJoint : PMF (X₁ × (S × D)) :=
    R.bind fun p => (PMF.uniformOfFintype S).map fun s => (p.1, (s, ext₂ p.2 s))
  let idealJoint : PMF (X₁ × (S × D)) :=
    R₁.bind fun x₁ => (PMF.uniformOfFintype (S × D)).map (x₁, ·)
  have hreal_rew : realJoint = R₁.bind fun x₁ =>
      ((conditionalSnd R x₁).bind fun x₂ =>
        (PMF.uniformOfFintype S).map fun s => (s, ext₂ x₂ s)).map (x₁, ·) := by
    dsimp only [realJoint, R₁]
    conv_lhs => rw [← bind_conditionalSnd R]
    simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hd_joint : dist realJoint idealJoint ≤ δ + ε₂ := by
    rw [hreal_rew]
    set G₁ : Set X₁ := {x₁ | δ / (Fintype.card X₁ : ℝ) ≤ (R₁ x₁).toReal}
    have hbad : (R₁.toOuterMeasure G₁ᶜ).toReal ≤ δ := by
      have hcompl : G₁ᶜ = {x₁ | (R₁ x₁).toReal < δ / (Fintype.card X₁ : ℝ)} := by
        ext x₁; simp [G₁]
      rw [hcompl]
      exact toOuterMeasure_badLeak_le R₁ hδ_pos.le
    refine dist_bind_pair_le_of_compl_le R₁ _ _ G₁ hε₂ hbad fun x₁ hx₁ _ => ?_
    have hent := minEntropy_conditionalSnd_ge_of_joint R hδ_pos hR hx₁
    rw [hlog_δ] at hent
    exact hext₂ (conditionalSnd R x₁) (by linarith)
  let φ : X₁ × (S × D) → S × Z := fun t => (t.2.1, ext₁ t.1 t.2.2)
  have hmap_real : realJoint.map φ =
      R.bind fun p => (PMF.uniformOfFintype S).map fun s => (s, ext₁ p.1 (ext₂ p.2 s)) := by
    simp only [realJoint, φ, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hmap_ideal : idealJoint.map φ =
      (PMF.uniformOfFintype S).bind fun s =>
        (R₁.bind fun x₁ => (PMF.uniformOfFintype D).map fun d => ext₁ x₁ d).map (s, ·) := by
    simp only [idealJoint, φ, ← uniformOfFintype_prod, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rw [PMF.bind_comm]
  have hd_ideal : dist (idealJoint.map φ) (PMF.uniformOfFintype (S × Z)) ≤ ε₁ := by
    rw [hmap_ideal, ← uniformOfFintype_prod, dist_bind_pair]
    calc ∑ s : S, ((PMF.uniformOfFintype S) s).toReal *
            dist (R₁.bind fun x₁ => (PMF.uniformOfFintype D).map fun d => ext₁ x₁ d)
              (PMF.uniformOfFintype Z)
        = dist (R₁.bind fun x₁ => (PMF.uniformOfFintype D).map fun d => ext₁ x₁ d)
            (PMF.uniformOfFintype Z) := by
          rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      _ ≤ ε₁ := hext₁.isExtractor R₁ hR₁_ent
  rw [← hmap_real]
  calc dist (realJoint.map φ) (PMF.uniformOfFintype (S × Z))
      ≤ dist (realJoint.map φ) (idealJoint.map φ) +
          dist (idealJoint.map φ) (PMF.uniformOfFintype (S × Z)) := dist_triangle _ _ _
    _ ≤ dist realJoint idealJoint + ε₁ := add_le_add (dist_map_le _ _ φ) hd_ideal
    _ ≤ (δ + ε₂) + ε₁ := add_le_add hd_joint le_rfl

/-! ### 2. Standardized GUV condenser and Trevisan strong extractor wrappers -/

/-- Auxiliary width parameter `u` for the standardized GUV condenser. -/
@[expose] def guvStdU (n k eLog : ℕ) : ℕ :=
  Nat.clog 2 (n + 2) + Nat.clog 2 (k + 2) + eLog + 8

/-- Trinomial parameter `a` for the standardized GUV condenser. -/
@[expose] def guvStdA (n k eLog : ℕ) : ℕ :=
  Nat.clog 3 (10 * guvStdU n k eLog)

/-- Trinomial limb `3 ^ a` for the standardized GUV condenser. -/
@[expose] def guvStdLimb (n k eLog : ℕ) : ℕ :=
  3 ^ guvStdA n k eLog

/-- Seed length / block width `w = 2 * 3 ^ a` for the standardized GUV condenser. -/
@[expose] def guvStdW (n k eLog : ℕ) : ℕ :=
  2 * guvStdLimb n k eLog

/-- Exponent parameter `b = w - u` for the standardized GUV condenser. -/
@[expose] def guvStdB (n k eLog : ℕ) : ℕ :=
  guvStdW n k eLog - guvStdU n k eLog

/-- Extension degree exponent `r` for the standardized GUV condenser. -/
@[expose] def guvStdR (n k eLog : ℕ) : ℕ :=
  max (Nat.clog 3 ((n + guvStdW n k eLog - 1) / guvStdW n k eLog)) 1

/-- Extension degree `D = 3 ^ r` for the standardized GUV condenser. -/
@[expose] def guvStdD (n k eLog : ℕ) : ℕ :=
  3 ^ guvStdR n k eLog

/-- Number of output blocks `M` for the standardized GUV condenser. -/
@[expose] def guvStdM (n k eLog : ℕ) : ℕ :=
  (k - eLog - 2) / guvStdB n k eLog

/-- Total output bit-length `M * w` of the standardized GUV condenser. -/
@[expose] def guvStdOutLen (n k eLog : ℕ) : ℕ :=
  guvStdM n k eLog * guvStdW n k eLog

theorem guvStdU_ge_eight (n k eLog : ℕ) : 8 ≤ guvStdU n k eLog := by
  unfold guvStdU; omega

theorem guvStdW_ge (n k eLog : ℕ) : 20 * guvStdU n k eLog ≤ guvStdW n k eLog := by
  have hpow : 10 * guvStdU n k eLog ≤ 3 ^ guvStdA n k eLog :=
    Nat.le_pow_clog (by decide) _
  change 20 * guvStdU n k eLog ≤ 2 * 3 ^ guvStdA n k eLog
  omega

theorem guvStdW_le (n k eLog : ℕ) : guvStdW n k eLog ≤ 60 * guvStdU n k eLog := by
  have hu : 8 ≤ guvStdU n k eLog := guvStdU_ge_eight n k eLog
  have ha : 1 ≤ guvStdA n k eLog := Nat.clog_pos (by decide) (by omega)
  have hlt : 3 ^ (guvStdA n k eLog - 1) < 10 * guvStdU n k eLog := by
    simpa only [guvStdA, Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self 3 (show 1 < 10 * guvStdU n k eLog by omega)
  have hpow : 3 ^ guvStdA n k eLog = 3 * 3 ^ (guvStdA n k eLog - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  change 2 * 3 ^ guvStdA n k eLog ≤ 60 * guvStdU n k eLog
  linarith

theorem guvStdB_ge (n k eLog : ℕ) : 19 * guvStdU n k eLog ≤ guvStdB n k eLog := by
  have := guvStdW_ge n k eLog
  unfold guvStdB; omega

theorem guvStdOutLen_le (n k eLog : ℕ) : 19 * guvStdOutLen n k eLog ≤ 20 * k := by
  have hw := guvStdW_ge n k eLog
  have h19 : 19 * guvStdW n k eLog ≤ 20 * guvStdB n k eLog := by
    unfold guvStdB; omega
  have hMb : guvStdM n k eLog * guvStdB n k eLog ≤ k := by
    unfold guvStdM
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  unfold guvStdOutLen
  calc 19 * (guvStdM n k eLog * guvStdW n k eLog)
      = guvStdM n k eLog * (19 * guvStdW n k eLog) := by ring
    _ ≤ guvStdM n k eLog * (20 * guvStdB n k eLog) := Nat.mul_le_mul_left _ h19
    _ = 20 * (guvStdM n k eLog * guvStdB n k eLog) := by ring
    _ ≤ 20 * k := Nat.mul_le_mul_left 20 hMb

/-- Standardized mathematical GUV condenser `guvStd`. -/
@[expose] def guvStd (n k eLog : ℕ) (x : BitString n) (y : BitString (guvStdW n k eLog)) :
    BitString (guvStdOutLen n k eLog) :=
  guvCond n (guvStdA n k eLog) (guvStdR n k eLog) (guvStdB n k eLog) (guvStdM n k eLog) x y

/-- Executable bit-list realization of `guvStd`. -/
@[expose] def guvStdBits (n k eLog : ℕ) (x y : List Bool) : List Bool :=
  guvCondBits (guvStdLimb n k eLog) (guvStdD n k eLog) (guvStdB n k eLog)
    (guvStdM n k eLog) x y

theorem length_guvStdBits (n k eLog : ℕ) (x y : List Bool) :
    (guvStdBits n k eLog x y).length = guvStdOutLen n k eLog :=
  length_guvCondBits (Nat.one_le_pow _ 3 (by decide)) _ _ _ _ _

theorem guvStdBits_ofFn (n k eLog : ℕ) (x : BitString n) (y : BitString (guvStdW n k eLog)) :
    guvStdBits n k eLog (List.ofFn x) (List.ofFn y) = List.ofFn (guvStd n k eLog x y) :=
  guvCondBits_ofFn n (guvStdA n k eLog) (guvStdR n k eLog) (guvStdB n k eLog)
    (guvStdM n k eLog) x y

/-- Standardized GUV condensing theorem for all `n, k, eLog` with `1 ≤ eLog` and `eLog + 2 ≤ k`. -/
theorem isSource_guvStd {n k eLog : ℕ} (heLog : 1 ≤ eLog) (hk_lo : eLog + 2 ≤ k)
    (src : PMF (BitString n)) (hsrc : (k : ℝ) ≤ minEntropy src) :
    IsSource
      (src.bind fun x => (PMF.uniformOfFintype (BitString (guvStdW n k eLog))).map fun y =>
        (y, guvStd n k eLog x y))
      (Real.logb 2 (Fintype.card (BitString (guvStdW n k eLog))) +
        ((k : ℝ) - (guvStdB n k eLog : ℝ) - 2 * (eLog : ℝ) - 5))
      ⟨(2 : ℝ) ^ (-(eLog : ℤ)), by positivity⟩ := by
  set a := guvStdA n k eLog
  set r := guvStdR n k eLog
  set b := guvStdB n k eLog
  set M := guvStdM n k eLog
  set w := guvStdW n k eLog
  set u := guvStdU n k eLog
  have hu8 : 8 ≤ u := guvStdU_ge_eight n k eLog
  have hw_ge : 20 * u ≤ w := guvStdW_ge n k eLog
  have hw_pos : 0 < w := by omega
  have hb_pos : 0 < b := by have := guvStdB_ge n k eLog; omega
  have hr : 1 ≤ r := le_max_right _ _
  have hn_le : n ≤ 3 ^ r * (2 * 3 ^ a) := by
    set q := (n + w - 1) / w
    have hq_le : q ≤ 3 ^ r :=
      (Nat.le_pow_clog (by decide) q).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hmul_ge : n ≤ q * w := by
      have hdiv : w * q + (n + w - 1) % w = n + w - 1 := Nat.div_add_mod (n + w - 1) w
      have hmod : (n + w - 1) % w < w := Nat.mod_lt (n + w - 1) hw_pos
      have hcomm : w * q = q * w := Nat.mul_comm w q
      omega
    exact hmul_ge.trans (Nat.mul_le_mul_right w hq_le)
  have heLog_w : eLog + 2 ≤ 2 * 3 ^ a := by
    change eLog + 2 ≤ w
    have : eLog + 8 ≤ u := by unfold u guvStdU; omega
    omega
  have hM_k : ((M * b : ℕ) : ℝ) + (eLog : ℝ) + 2 ≤ (k : ℝ) := by
    have hnat : M * b + eLog + 2 ≤ k := by
      have hdm : M * b ≤ k - eLog - 2 := Nat.div_mul_le_self _ _
      omega
    exact_mod_cast hnat
  have h3r_le : 3 ^ r ≤ 3 * (n + 2) := by
    set q := (n + w - 1) / w
    by_cases hq : q ≤ 1
    · have hc0 : Nat.clog 3 q = 0 := Nat.clog_of_right_le_one hq 3
      have hr1 : r = 1 := by simp [r, guvStdR, w, q, hc0]
      rw [hr1]; omega
    · have hq2 : 2 ≤ q := by omega
      have hc1 : 1 ≤ Nat.clog 3 q := Nat.clog_pos (by decide) (by omega)
      have hrm : r = Nat.clog 3 q := Nat.max_eq_left hc1
      have hlt : 3 ^ (r - 1) < q := by
        rw [hrm]
        simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 3 (show 1 < q by omega)
      have hr1 : 1 ≤ r := hrm ▸ hc1
      have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      have hq_le_n : q ≤ n + 1 := by
        rw [show q = (n + w - 1) / w from rfl, Nat.div_le_iff_le_mul_add_pred hw_pos]
        have h1 : n ≤ n * w := Nat.le_mul_of_pos_right n hw_pos
        have h2 : w * (n + 1) = n * w + w := by ring
        omega
      omega
  have hM_le : M ≤ k := (Nat.div_le_self _ _).trans (by omega)
  have hw_bound : (M : ℝ) * (3 ^ r : ℝ) * (2 : ℝ) ^ b * (2 : ℝ) ^ (eLog + 2) ≤
      (2 : ℝ) ^ (2 * 3 ^ a) := by
    have hnat : M * 3 ^ r * 2 ^ (eLog + 2) ≤ 2 ^ u := by
      have hn_pow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) _
      have hk_pow : k + 2 ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog (by decide) _
      have h12 : 12 ≤ 2 ^ 8 := by decide
      calc M * 3 ^ r * 2 ^ (eLog + 2)
          ≤ (k + 2) * (3 * (n + 2)) * (4 * 2 ^ eLog) := by
            have h2e : 2 ^ (eLog + 2) = 4 * 2 ^ eLog := by rw [pow_add]; ring
            rw [h2e]
            exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h3r_le) le_rfl
        _ = 12 * ((n + 2) * (k + 2) * 2 ^ eLog) := by ring
        _ ≤ 2 ^ 8 * (2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (k + 2) * 2 ^ eLog) :=
            Nat.mul_le_mul h12 (Nat.mul_le_mul (Nat.mul_le_mul hn_pow hk_pow) le_rfl)
        _ = 2 ^ u := by
            unfold u guvStdU
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hfull : M * 3 ^ r * 2 ^ b * 2 ^ (eLog + 2) ≤ 2 ^ w := by
      have hwb : u + b = w := by unfold b guvStdB; omega
      calc M * 3 ^ r * 2 ^ b * 2 ^ (eLog + 2)
          = (M * 3 ^ r * 2 ^ (eLog + 2)) * 2 ^ b := by ring
        _ ≤ 2 ^ u * 2 ^ b := Nat.mul_le_mul_right _ hnat
        _ = 2 ^ w := by rw [← pow_add, hwb]
    have hcast : ((M * 3 ^ r * 2 ^ b * 2 ^ (eLog + 2) : ℕ) : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
      exact_mod_cast hfull
    simpa [w, guvStdW, guvStdLimb, a] using hcast
  have hbase := isSource_guvCond hr heLog hn_le heLog_w hM_k hw_bound src hsrc
  have hMb_ge : k - eLog - 2 < M * b + b := by
    have hmod : (k - eLog - 2) % b < b := Nat.mod_lt (k - eLog - 2) hb_pos
    have hdiv : b * ((k - eLog - 2) / b) + (k - eLog - 2) % b = k - eLog - 2 :=
      Nat.div_add_mod (k - eLog - 2) b
    have hMeq : M = (k - eLog - 2) / b := rfl
    have hcomm : b * M = M * b := Nat.mul_comm b M
    rw [← hMeq, hcomm] at hdiv
    omega
  have hMb_real : (k : ℝ) - (b : ℝ) - (eLog : ℝ) - 2 ≤ ((M * b : ℕ) : ℝ) := by
    have hnat : k ≤ M * b + b + eLog + 2 := by omega
    have hr : (k : ℝ) ≤ ((M * b : ℕ) : ℝ) + (b : ℝ) + (eLog : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  refine hbase.mono ?_ le_rfl
  rw [card_bitString_logb]
  have hw_eq : (w : ℝ) = ((2 * 3 ^ a : ℕ) : ℝ) := rfl
  have hadd : ((2 * 3 ^ a + M * b : ℕ) : ℝ) = ((2 * 3 ^ a : ℕ) : ℝ) + ((M * b : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hw_eq, hadd]
  linarith

theorem computableInPolyTime_guvStdU :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdU p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold guvStdU; fun_prop

theorem computableInPolyTime_guvStdLimb :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdLimb p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold guvStdLimb guvStdA
  exact unary_pow_clog_const (unary_mul' (const 10) computableInPolyTime_guvStdU) 3 3

theorem computableInPolyTime_guvStdW :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdW p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold guvStdW
  exact unary_mul' (const 2) computableInPolyTime_guvStdLimb

theorem computableInPolyTime_guvStdB :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdB p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold guvStdB
  simpa only [Function.comp_def] using
    unary_sub.comp (computableInPolyTime_guvStdW.prod computableInPolyTime_guvStdU)

theorem computableInPolyTime_guvStdD :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdD p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  set encP := encPair (encPair encUnary encUnary) encUnary
  let qf : (ℕ × ℕ) × ℕ → ℕ := fun p =>
    (p.1.1 + guvStdW p.1.1 p.1.2 p.2 - 1) / guvStdW p.1.1 p.1.2 p.2
  have hW := computableInPolyTime_guvStdW
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary := by fun_prop
  have hq : ComputableInPolyTime qf encP encUnary := by
    simpa only [qf, Function.comp_def] using
      unary_div.comp ((unary_sub.comp ((unary_add' hn hW).prod (const 1))).prod hW)
  have hpow : ComputableInPolyTime (fun p => 3 ^ Nat.clog 3 (qf p)) encP encUnary :=
    unary_pow_clog_const hq 3 3
  have hcmp : ComputableInPolyTime (fun p => decide (3 ^ Nat.clog 3 (qf p) ≤ 3)) encP encBool := by
    simpa only [Function.comp_def] using unary_le.comp (hpow.prod (const 3))
  have hite : ComputableInPolyTime
      (fun p => if decide (3 ^ Nat.clog 3 (qf p) ≤ 3) = true then 3 else 3 ^ Nat.clog 3 (qf p))
      encP encUnary :=
    ComputableInPolyTime.ite hcmp (const 3) hpow
  convert hite using 1
  funext p
  unfold guvStdD guvStdR
  change 3 ^ max (Nat.clog 3 (qf p)) 1 =
    if decide (3 ^ Nat.clog 3 (qf p) ≤ 3) = true then 3 else 3 ^ Nat.clog 3 (qf p)
  rcases le_total 1 (Nat.clog 3 (qf p)) with h | h
  · have h3 : 3 ≤ 3 ^ Nat.clog 3 (qf p) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) h
    rw [max_eq_left h]
    by_cases hle : 3 ^ Nat.clog 3 (qf p) ≤ 3
    · simp only [hle, decide_true, ↓reduceIte]; omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have h3 : 3 ^ Nat.clog 3 (qf p) ≤ 3 := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) h
    rw [max_eq_right h, pow_one]
    simp only [h3, decide_true, ↓reduceIte]

theorem computableInPolyTime_guvStdM :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdM p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold guvStdM
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
  have he : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary := by fun_prop
  simpa only [Function.comp_def] using
    unary_div.comp
      ((unary_sub.comp ((unary_sub.comp (hk.prod he)).prod (const 2))).prod
        computableInPolyTime_guvStdB)

theorem computableInPolyTime_guvStdOutLen :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdOutLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold guvStdOutLen
  exact unary_mul' computableInPolyTime_guvStdM computableInPolyTime_guvStdW

theorem computableInPolyTime_guvStdBits :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        guvStdBits p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits))
      encBits := by
  unfold guvStdBits
  set encP := encPair (encPair encUnary encUnary) encUnary
  set encIn := encPair encP (encPair encBits encBits)
  have hp1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1) encIn encP := fst _ _
  have hlimb := computableInPolyTime_guvStdLimb.comp hp1
  have hD := computableInPolyTime_guvStdD.comp hp1
  have hB := computableInPolyTime_guvStdB.comp hp1
  have hM := computableInPolyTime_guvStdM.comp hp1
  have hxy : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.2)
      encIn (encPair encBits encBits) := snd _ _
  simpa only [Function.comp_def] using
    computableInPolyTime_guvCondBits.comp (((hlimb.prod hD).prod (hB.prod hM)).prod hxy)

/-- Auxiliary parameter `u` for the standardized Trevisan strong extractor. -/
@[expose] def trevStdU (n m eLog : ℕ) : ℕ :=
  1 + Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (m + 2) + 2 * eLog

/-- Trinomial parameter `a` for the standardized Trevisan strong extractor. -/
@[expose] def trevStdA (n m eLog : ℕ) : ℕ :=
  Nat.clog 3 (trevStdU n m eLog)

/-- Trinomial limb `3 ^ a` for the standardized Trevisan strong extractor. -/
@[expose] def trevStdLimb (n m eLog : ℕ) : ℕ :=
  3 ^ trevStdA n m eLog

/-- Seed length of `trevStd`. -/
@[expose] def trevStdSeedLen (n m eLog : ℕ) : ℕ :=
  polyTrevisanSeedLen (trevStdA n m eLog)

theorem trevStdSeedLen_pos (n m eLog : ℕ) : 0 < trevStdSeedLen n m eLog :=
  polyTrevisanSeedLen_pos _

/-- Explicit sum expression for `guvStdU`. -/
theorem guvStdU_eq_sum (n k eLog : ℕ) :
    guvStdU n k eLog = Nat.clog 2 (n + 2) + Nat.clog 2 (k + 2) + eLog + 8 := rfl

/-- `guvStdB n k eLog ≤ guvStdW n k eLog`. -/
theorem guvStdB_le_guvStdW (n k eLog : ℕ) : guvStdB n k eLog ≤ guvStdW n k eLog := by
  unfold guvStdB; omega

/-- Explicit sum expression for `trevStdU`. -/
theorem trevStdU_eq_sum (n m eLog : ℕ) :
    trevStdU n m eLog = 1 + Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (m + 2) + 2 * eLog := rfl

theorem trevStdSeedLen_le (n m eLog : ℕ) :
    trevStdSeedLen n m eLog ≤ 576 * (trevStdU n m eLog) ^ 2 := by
  have hu : 1 ≤ trevStdU n m eLog := by unfold trevStdU; omega
  have h3a : 3 ^ trevStdA n m eLog ≤ 3 * trevStdU n m eLog := by
    by_cases h1 : trevStdU n m eLog ≤ 1
    · have : trevStdA n m eLog = 0 := Nat.clog_of_right_le_one h1 3
      rw [this]; omega
    · have ha : 1 ≤ trevStdA n m eLog := Nat.clog_pos (by decide) (by omega)
      have hlt : 3 ^ (trevStdA n m eLog - 1) < trevStdU n m eLog := by
        simpa only [trevStdA, Nat.pred_eq_sub_one] using
          Nat.pow_pred_clog_lt_self 3 (show 1 < trevStdU n m eLog by omega)
      have hpow : 3 ^ trevStdA n m eLog = 3 * 3 ^ (trevStdA n m eLog - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
      omega
  have hsq : 3 ^ (2 * trevStdA n m eLog) ≤ 9 * (trevStdU n m eLog) ^ 2 := by
    rw [mul_comm, pow_mul]
    calc (3 ^ trevStdA n m eLog) ^ 2
        ≤ (3 * trevStdU n m eLog) ^ 2 := Nat.pow_le_pow_left h3a 2
      _ = 9 * (trevStdU n m eLog) ^ 2 := by ring
  exact (polyTrevisanSeedLen_le _).trans (by omega)

/-- Standardized mathematical Trevisan strong extractor. -/
@[expose] noncomputable def trevStd (n m eLog : ℕ) (hm : 0 < m)
    (x : BitString n) (z : BitString (trevStdSeedLen n m eLog)) : BitString m :=
  polyTrevisanExt n m (trevStdA n m eLog) hm x z

/-- Executable bit-list realization of `trevStd`. -/
@[expose] def trevStdBits (n m eLog : ℕ) (x z : List Bool) : List Bool :=
  polyTrevisanBits m (trevStdLimb n m eLog) x z

/-- Output length of `trevStdBits` equals `m`. -/
theorem length_trevStdBits (n m eLog : ℕ) (x z : List Bool) :
    (trevStdBits n m eLog x z).length = m := by
  simp [trevStdBits]

theorem trevStdBits_ofFn (n m eLog : ℕ) (hm : 0 < m) (x : BitString n)
    (z : BitString (trevStdSeedLen n m eLog)) :
    trevStdBits n m eLog (List.ofFn x) (List.ofFn z) =
      List.ofFn (trevStd n m eLog hm x z) :=
  polyTrevisanBits_ofFn n m (trevStdA n m eLog) hm x z

/-- Strong extraction guarantee for `trevStd`. -/
theorem isStrongExtractor_trevStd {n m eLog : ℕ} (hm : 0 < m) {k : ℝ}
    (hk : 4 * (m : ℝ) + 3 * ((Nat.clog 2 (m + 2) : ℝ) + (eLog : ℝ)) + 2 ≤ k) :
    IsStrongExtractor (trevStd n m eLog hm) k ((2 : ℝ) ^ (-(eLog : ℤ))) := by
  set ε : ℝ := (2 : ℝ) ^ (-(eLog : ℤ))
  have hε : 0 < ε := by positivity
  have ha_bound : 2 * (n : ℝ) * (m : ℝ) ^ 2 ≤ ε ^ 2 * (2 : ℝ) ^ (2 * 3 ^ trevStdA n m eLog) := by
    have hnat : 2 * n * m ^ 2 * 2 ^ (2 * eLog) ≤ 2 ^ (2 * 3 ^ trevStdA n m eLog) := by
      have hn_le : n ≤ 2 ^ Nat.clog 2 (n + 2) :=
        (by omega : n ≤ n + 2).trans (Nat.le_pow_clog (by decide) _)
      have hm_le : m ≤ 2 ^ Nat.clog 2 (m + 2) :=
        (by omega : m ≤ m + 2).trans (Nat.le_pow_clog (by decide) _)
      have h3a : trevStdU n m eLog ≤ 2 * 3 ^ trevStdA n m eLog := by
        have := Nat.le_pow_clog (by decide : 1 < 3) (trevStdU n m eLog)
        unfold trevStdA; omega
      have hpow_eq :
          2 * 2 ^ Nat.clog 2 (n + 2) * (2 ^ Nat.clog 2 (m + 2)) ^ 2 * 2 ^ (2 * eLog) =
            2 ^ trevStdU n m eLog := by
        unfold trevStdU
        rw [← pow_mul, mul_comm (Nat.clog 2 (m + 2)) 2, ← pow_succ', ← pow_add, ← pow_add]
        congr 1; omega
      calc 2 * n * m ^ 2 * 2 ^ (2 * eLog)
          ≤ 2 * (2 ^ Nat.clog 2 (n + 2)) * (2 ^ Nat.clog 2 (m + 2)) ^ 2 * 2 ^ (2 * eLog) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn_le) (Nat.pow_le_pow_left hm_le 2))
        _ = 2 ^ trevStdU n m eLog := hpow_eq
        _ ≤ 2 ^ (2 * 3 ^ trevStdA n m eLog) := Nat.pow_le_pow_right (by decide) h3a
    have hcast : ((2 * n * m ^ 2 * 2 ^ (2 * eLog) : ℕ) : ℝ) ≤
        ((2 ^ (2 * 3 ^ trevStdA n m eLog) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hε2 : ε ^ 2 = ((2 : ℝ) ^ (2 * eLog))⁻¹ := by
      simp only [ε, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm eLog 2]
    rw [hε2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hlog : Real.logb 2 ((m : ℝ) / ε) ≤ (Nat.clog 2 (m + 2) : ℝ) + (eLog : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.logb_div hm_pos.ne' hε.ne']
    have h1 : Real.logb 2 (m : ℝ) ≤ (Nat.clog 2 (m + 2) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow one_lt_two hm_pos, Real.rpow_natCast]
      have : m ≤ 2 ^ Nat.clog 2 (m + 2) :=
        (by omega : m ≤ m + 2).trans (Nat.le_pow_clog (by decide) _)
      exact_mod_cast this
    have h2 : Real.logb 2 ε = -(eLog : ℝ) := by
      simp [ε, zpow_neg, zpow_natCast, Real.logb_inv, Real.logb_pow]
    linarith
  have hk_real : 4 * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2 ≤ k := by linarith
  exact (isLinearStrongExtractor_polyTrevisan hm hε ha_bound hk_real).1

theorem computableInPolyTime_trevStdLimb :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => trevStdLimb p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold trevStdLimb trevStdA trevStdU
  exact unary_pow_clog_const (by fun_prop) 3 3

theorem computableInPolyTime_trevStdSeedLen :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => trevStdSeedLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have ht := unary_mul' (const 4) computableInPolyTime_trevStdLimb
  have hq := unary_pow_clog_const (unary_mul' (const 2) ht) 2 2
  convert unary_mul' ht hq using 1
  funext p
  rw [show trevStdSeedLen p.1.1 p.1.2 p.2 = polyTrevisanSeedLen (trevStdA p.1.1 p.1.2 p.2) from rfl,
    polyTrevisanSeedLen_eq_mul_pow]
  rfl

theorem computableInPolyTime_trevStdBits :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        trevStdBits p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits))
      encBits := by
  unfold trevStdBits
  set encP := encPair (encPair encUnary encUnary) encUnary
  set encIn := encPair encP (encPair encBits encBits)
  have hp1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1) encIn encP := fst _ _
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.1.2) encIn encUnary := by fun_prop
  have hlimb := computableInPolyTime_trevStdLimb.comp hp1
  have hxy : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.2)
      encIn (encPair encBits encBits) := snd _ _
  simpa only [Function.comp_def] using
    computableInPolyTime_polyTrevisanBits.comp ((hm.prod hlimb).prod hxy)

end CslibFrontier.Probability.Extractor
