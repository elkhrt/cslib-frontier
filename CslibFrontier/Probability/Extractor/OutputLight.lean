module

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.Extractor.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Output-Light Seeded Extractors and Probabilistic Existence Bounds

This module defines `R`-output-lightness for two-argument functions (every output value is reachable
from strictly fewer than `R` source inputs over all seeds), establishes the pigeonhole lower bound
on `R`, and proves via the probabilistic method and multiplicative Chernoff bounds the existence of:

* Strong `(k, ε)`-seeded extractors with seed length `d` satisfying `6 n < 2 ^ d * ε ^ 2` and
  output length `m` satisfying `6 * 2 ^ m ≤ 2 ^ k * ε ^ 2`.
* `R`-output-light `(k, ε)`-seeded extractors with `6 (n + 1) < 2 ^ d * ε ^ 2`,
  `6 * 2 ^ m ≤ 2 ^ k * 2 ^ d * ε ^ 2`, and `R ≥ 2 * max (2 ^ n * 2 ^ d / 2 ^ m) (3 m + 4)`.

## Main definitions

* `CslibFrontier.Probability.IsOutputLight`: `R`-output-lightness predicate for a seeded function.

## Main results

* `CslibFrontier.Probability.card_lt_card_mul_of_isOutputLight`: pigeonhole lower bound on `R`.
* `CslibFrontier.Probability.not_isOutputLight_bitString_of_le`: no bit-string seeded function is
  `R`-output-light for `R ≤ 2 ^ (n - m)`.
* `CslibFrontier.Probability.exists_strong_seededExtractor`: probabilistic existence of optimal-seed
  strong seeded extractors.
* `CslibFrontier.Probability.exists_outputLight_seededExtractor`: probabilistic existence of
  output-light seeded extractors.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

section OutputLight

/-- A function `Ext : α → β → γ` is **`R`-output-light** if for every output `z : γ`, strictly
fewer than `R` source inputs `x : α` can map to `z` under some seed `y : β`. -/
@[expose] def IsOutputLight {α β γ : Type*} [Fintype α] [Fintype β]
    (Ext : α → β → γ) (R : ℕ) : Prop :=
  ∀ z : γ, (let _ := Classical.decEq γ;
    (univ.filter fun x : α => ∃ y : β, Ext x y = z)).card < R

/-- Pigeonhole lower bound on output-lightness: if `β` and `γ` are nonempty and `Ext` is
`R`-output-light, then `|α| < |γ| * R`. -/
theorem card_lt_card_mul_of_isOutputLight {α β γ : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] {Ext : α → β → γ} {R : ℕ} (h : IsOutputLight Ext R) :
    Fintype.card α < Fintype.card γ * R := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty β›
  have hsub : (univ : Finset α) ⊆ (univ : Finset γ).biUnion
      fun z => univ.filter fun x : α => ∃ y : β, Ext x y = z := by
    intro x _
    exact mem_biUnion.mpr ⟨Ext x y₀, mem_univ _, mem_filter.mpr ⟨mem_univ _, ⟨y₀, rfl⟩⟩⟩
  have hle : Fintype.card α ≤
      ∑ z : γ, (univ.filter fun x : α => ∃ y : β, Ext x y = z).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hlt : ∑ z : γ, (univ.filter fun x : α => ∃ y : β, Ext x y = z).card < ∑ _z : γ, R := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => ?_
    convert h z
  simpa [sum_const, smul_eq_mul] using hle.trans_lt hlt

/-- No function `Ext : BitString n → BitString d → BitString m` (`m ≤ n`) can be `R`-output-light
for `R ≤ 2 ^ (n - m)`. -/
theorem not_isOutputLight_bitString_of_le {n d m R : ℕ} (hm : m ≤ n) (hR : R ≤ 2 ^ (n - m))
    (Ext : BitString n → BitString d → BitString m) : ¬ IsOutputLight Ext R := by
  intro h
  have hlt := card_lt_card_mul_of_isOutputLight h
  rw [BitString.card, BitString.card] at hlt
  have hmul : 2 ^ m * R ≤ 2 ^ n := by
    calc 2 ^ m * R ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_left _ hR
      _ = 2 ^ (m + (n - m)) := (pow_add 2 m (n - m)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_of_le hm]
  omega

end OutputLight

section ProbabilisticExtractors

private theorem toOuterMeasure_map_toReal {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (s : Set β) :
    ((p.map f).toOuterMeasure s).toReal = (p.toOuterMeasure (f ⁻¹' s)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  have hmap : ∀ b : β, ((p.map f) b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> [exact PMF.apply_ne_top p _; simp])]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  trans ∑ b : β, ∑ a : α, if b ∈ s ∧ b = f a then (p a).toReal else 0
  · refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ s
    · rw [ite_eq_left hb, hmap b]
      refine sum_congr rfl fun a _ => ?_
      by_cases hbf : b = f a
      · subst hbf; simp [hb]
      · simp [hbf]
    · rw [ite_eq_right hb]
      symm
      refine sum_eq_zero fun a _ => ?_
      simp [hb]
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · by_cases hfa : f a ∈ s
      · have hmem : a ∈ f ⁻¹' s := hfa
        simp [hfa, hmem]
      · have hmem : a ∉ f ⁻¹' s := hfa
        simp [hfa, hmem]
    · intro b _ hne
      simp [hne]
    · intro h; exact absurd (mem_univ _) h

private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 : p.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i) ≤
        p.toOuterMeasure (E a) + p.toOuterMeasure (⋃ i ∈ s, E i) :=
      MeasureTheory.measure_union_le (E a) (⋃ i ∈ s, E i)
    have h2 : (p.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i)).toReal ≤
        (p.toOuterMeasure (E a)).toReal + (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal := by
      have hne : p.toOuterMeasure (E a) + p.toOuterMeasure (⋃ i ∈ s, E i) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩
      exact (ENNReal.toReal_mono hne h1).trans_eq
        (ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _))
    linarith

private theorem dist_le_of_forall_finset_sub_le {α : Type*} [Fintype α] (p q : PMF α) {ε : ℝ}
    (h : ∀ T : Finset α, (p.toOuterMeasure (T : Set α)).toReal -
      (q.toOuterMeasure (T : Set α)).toReal ≤ ε) : dist p q ≤ ε := by
  classical
  let T : Finset α := univ.filter fun a => (q a).toReal < (p a).toReal
  rw [dist_eq_sum_filter_lt]
  have hT : ∑ a ∈ T, ((p a).toReal - (q a).toReal) =
      (p.toOuterMeasure (T : Set α)).toReal - (q.toOuterMeasure (T : Set α)).toReal := by
    have hsum : ∀ r : PMF α, (r.toOuterMeasure (T : Set α)).toReal = ∑ a ∈ T, (r a).toReal := by
      intro r
      rw [toOuterMeasure_apply_toReal]
      trans ∑ a : α, if a ∈ T then (r a).toReal else 0
      · refine sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ T
        · have ha' : a ∈ (T : Set α) := ha; simp only [ha, ha', ↓reduceIte]
        · have ha' : a ∉ (T : Set α) := ha; simp only [ha, ha', ↓reduceIte]
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum p, hsum q, Finset.sum_sub_distrib]
  exact hT.le.trans (h T)

private theorem nat_choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b := by
  calc a.choose b ≤ a.descFactorial b := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact Nat.div_le_self _ _
    _ ≤ a ^ b := Nat.descFactorial_le_pow a b

private theorem pi_sum_ge_mean_add_card_mul_chernoff {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((PMF.pi p).toOuterMeasure {outcome |
      (∑ i, ∑ a, (p i a).toReal * score i a) + (Fintype.card ι : ℝ) * ε ≤
        ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-((Fintype.card ι : ℝ) * ε ^ 2 / 3)) := by
  classical
  set μ : ℝ := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ_nonneg : 0 ≤ μ := by
    refine sum_nonneg fun i _ => sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(p i).apply_eq_zero_iff a |>.mpr ha, ENNReal.toReal_zero, zero_mul]
  have hμ_le : μ ≤ (Fintype.card ι : ℝ) := by
    calc μ ≤ ∑ i : ι, ∑ a : α i, (p i a).toReal * 1 := by
          refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ (p i).support
          · exact mul_le_mul_of_nonneg_left (hscore i a ha).2 ENNReal.toReal_nonneg
          · rw [(p i).apply_eq_zero_iff a |>.mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
      _ = ∑ _i : ι, (1 : ℝ) := by simp [sum_toReal]
      _ = (Fintype.card ι : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases hμ_nonneg.eq_or_lt with hμ0 | hμ_pos
  · have hzero : ((PMF.pi p).toOuterMeasure {outcome |
        μ + (Fintype.card ι : ℝ) * ε ≤ ∑ i, score i (outcome i)}).toReal = 0 := by
      rw [toOuterMeasure_apply_toReal]
      refine sum_eq_zero fun outcome _ => ?_
      by_cases hmem : outcome ∈ {outcome |
          μ + (Fintype.card ι : ℝ) * ε ≤ ∑ i, score i (outcome i)}
      · rw [ite_eq_left hmem]
        by_cases hsupp : outcome ∈ (PMF.pi p).support
        · exfalso
          have hsc0 : ∀ i, score i (outcome i) = 0 := by
            intro i
            have hi_supp : outcome i ∈ (p i).support := (mem_support_pi_iff p outcome).mp hsupp i
            have hterm_nonneg : ∀ j : ι, 0 ≤ ∑ a, (p j a).toReal * score j a := fun j =>
              sum_nonneg fun a _ => by
                by_cases ha : a ∈ (p j).support
                · exact mul_nonneg ENNReal.toReal_nonneg (hscore j a ha).1
                · rw [(p j).apply_eq_zero_iff a |>.mpr ha, ENNReal.toReal_zero, zero_mul]
            have hsum_i : ∑ a, (p i a).toReal * score i a = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nonneg j).mp
                hμ0.symm i (mem_univ i)
            have hterm_a : (p i (outcome i)).toReal * score i (outcome i) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
                by_cases ha : a ∈ (p i).support
                · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
                · rw [(p i).apply_eq_zero_iff a |>.mpr ha, ENNReal.toReal_zero, zero_mul]).mp
                hsum_i (outcome i) (mem_univ _)
            have hp_pos : 0 < (p i (outcome i)).toReal :=
              ENNReal.toReal_pos hi_supp (PMF.apply_ne_top _ _)
            exact (mul_eq_zero.mp hterm_a).resolve_left hp_pos.ne'
          have hge : μ + (Fintype.card ι : ℝ) * ε ≤ ∑ i, score i (outcome i) := hmem
          simp only [hsc0, sum_const_zero, ← hμ0, zero_add] at hge
          nlinarith [mul_pos hcard_pos hε0]
        · rw [((PMF.pi p).apply_eq_zero_iff outcome).mpr hsupp, ENNReal.toReal_zero]
      · rw [ite_eq_right hmem]
    rw [hzero]
    positivity
  · set δ : ℝ := (Fintype.card ι : ℝ) * ε / μ
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have h1δ : (1 + δ) * μ = μ + (Fintype.card ι : ℝ) * ε := by
      dsimp only [δ]; field_simp
    have hch := pi_sum_ge_one_add_mul p score hscore (μ := μ) (δ := δ) le_rfl hδ_pos.le
    rw [h1δ] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    have hdenom_pos : 0 < 2 * μ + (Fintype.card ι : ℝ) * ε := by positivity
    have hrew : δ ^ 2 * μ / (2 + δ) =
        ((Fintype.card ι : ℝ) * ε) ^ 2 / (2 * μ + (Fintype.card ι : ℝ) * ε) := by
      dsimp only [δ]
      have h2δ : (2 : ℝ) + (Fintype.card ι : ℝ) * ε / μ =
          (2 * μ + (Fintype.card ι : ℝ) * ε) / μ := by field_simp
      rw [h2δ]
      field_simp
    rw [hrew, div_le_div_iff₀ (by norm_num) hdenom_pos]
    nlinarith [mul_le_mul_of_nonneg_left hε1 hcard_pos.le]

private theorem prob_strong_test_bad_le {n d m k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (S : Finset (BitString n)) (hS : S.card = 2 ^ k)
    (T : Finset (BitString d × BitString m)) :
    let hSne : S.Nonempty := card_pos.mp (hS.symm ▸ pow_pos two_pos k)
    ((PMF.uniformOfFintype (BitString n × BitString d → BitString m)).toOuterMeasure
      {f | ε ≤
        (((PMF.uniformOfFinset S hSne).bind fun x =>
          (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).toOuterMeasure
            (T : Set (BitString d × BitString m))).toReal -
        ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
            (T : Set (BitString d × BitString m))).toReal}).toReal ≤
      Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
  classical
  intro hSne
  let ι := S × BitString d
  have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have : Nonempty ι := ⟨(⟨hSne.choose, hSne.choose_spec⟩, 0)⟩
  let emb : ι ↪ BitString n × BitString d :=
    ⟨fun p => (p.1.1, p.2), fun p₁ p₂ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) h2⟩
  let res : (BitString n × BitString d → BitString m) → (ι → BitString m) :=
    fun f p => f (emb p)
  have hres_map :
      (PMF.uniformOfFintype (BitString n × BitString d → BitString m)).map res =
        PMF.pi (fun _ : ι => PMF.uniformOfFintype (BitString m)) := by
    rw [pi_uniformOfFintype]
    exact uniformOfFintype_pi_map_comp_embedding emb
  let score : ι → BitString m → ℝ := fun p z => if (p.2, z) ∈ T then 1 else 0
  have hscore_icc : ∀ p z, z ∈ (PMF.uniformOfFintype (BitString m)).support →
      score p z ∈ Set.Icc (0 : ℝ) 1 := fun p z _ => by
    dsimp only [score]; split_ifs <;> norm_num
  have hcard_ι : (Fintype.card ι : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ d := by
    rw [Fintype.card_prod, Fintype.card_coe, hS, BitString.card]
    push_cast; rfl
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by rw [hcard_ι]; positivity
  have hmean : ∑ p : ι, ∑ z : BitString m,
      ((PMF.uniformOfFintype (BitString m)) z).toReal * score p z =
      (Fintype.card ι : ℝ) *
        ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal := by
    have hU : ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
        (T : Set (BitString d × BitString m))).toReal =
        (T.card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ m) := by
      rw [toOuterMeasure_apply_toReal]
      have hc : (Fintype.card (BitString d × BitString m) : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ m := by
        rw [Fintype.card_prod, BitString.card, BitString.card]; push_cast; rfl
      trans ∑ q : BitString d × BitString m, if q ∈ T then ((2 : ℝ) ^ d * (2 : ℝ) ^ m)⁻¹ else 0
      · refine sum_congr rfl fun q _ => ?_
        by_cases hq : q ∈ T
        · have hq' : q ∈ (T : Set _) := hq
          simp only [hq, hq', ↓reduceIte, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, hc]
        · have hq' : q ∉ (T : Set _) := hq
          simp only [hq, hq', ↓reduceIte]
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, sum_const,
          nsmul_eq_mul, div_eq_mul_inv]
    rw [hU, hcard_ι]
    have hinner : ∑ s : BitString d, ∑ z : BitString m,
        ((PMF.uniformOfFintype (BitString m)) z).toReal * (if (s, z) ∈ T then (1 : ℝ) else 0) =
        (T.card : ℝ) / (2 : ℝ) ^ m := by
      have hm : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by
        rw [BitString.card]; push_cast; rfl
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hm]
      rw [← Fintype.sum_prod_type']
      trans ∑ q : BitString d × BitString m, if q ∈ T then ((2 : ℝ) ^ m)⁻¹ else 0
      · refine sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, sum_const,
          nsmul_eq_mul, div_eq_mul_inv]
    rw [Fintype.sum_prod_type]
    simp only [score, hinner, sum_const, card_univ, Fintype.card_coe, hS, nsmul_eq_mul]
    push_cast
    field_simp
  have hval : ∀ f : BitString n × BitString d → BitString m,
      (((PMF.uniformOfFinset S hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal =
      (∑ p : ι, score p (res f p)) / (Fintype.card ι : ℝ) := by
    intro f
    have hP : (PMF.uniformOfFinset S hSne).bind
        (fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))) =
        (PMF.uniformOfFintype ι).map fun p : ι => (p.2, f (p.1.1, p.2)) := by
      rw [← uniformOfFintype_finset_map_val S, PMF.bind_map]
      exact uniformOfFintype_bind_map (α := S) (β := BitString d)
        (fun x s => (s, f (x.1, s)))
    rw [hP, toOuterMeasure_map_toReal, toOuterMeasure_apply_toReal]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    have hemb : emb p = (p.1.1, p.2) := rfl
    dsimp only [score, res]
    rw [hemb]
    by_cases hp : (p.2, f (p.1.1, p.2)) ∈ T
    · have hp' : p ∈ (fun p : ι => (p.2, f (p.1.1, p.2))) ⁻¹' (T : Set _) := hp
      simp only [hp, hp', ↓reduceIte, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_mul]
    · have hp' : p ∉ (fun p : ι => (p.2, f (p.1.1, p.2))) ⁻¹' (T : Set _) := hp
      simp only [hp, hp', ↓reduceIte, zero_mul]
  let E_res : Set (ι → BitString m) :=
    {g | (∑ p : ι, ∑ z : BitString m,
        ((PMF.uniformOfFintype (BitString m)) z).toReal * score p z) +
        (Fintype.card ι : ℝ) * ε ≤ ∑ p : ι, score p (g p)}
  have hsub : {f : BitString n × BitString d → BitString m | ε ≤
      (((PMF.uniformOfFinset S hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal -
      ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal} ⊆ res ⁻¹' E_res := by
    intro f hf
    change (∑ p : ι, ∑ z : BitString m,
        ((PMF.uniformOfFintype (BitString m)) z).toReal * score p z) +
        (Fintype.card ι : ℝ) * ε ≤ ∑ p : ι, score p (res f p)
    rw [hmean]
    have hf' : ε ≤ (∑ p : ι, score p (res f p)) / (Fintype.card ι : ℝ) -
        ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal := by
      rw [← hval f]; exact hf
    have hmul := mul_le_mul_of_nonneg_left hf' hcard_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hcard_pos.ne'] at hmul
    linarith
  have hmono := toOuterMeasure_toReal_mono
    (PMF.uniformOfFintype (BitString n × BitString d → BitString m)) hsub
  rw [← toOuterMeasure_map_toReal, hres_map] at hmono
  refine hmono.trans ?_
  rw [← hcard_ι]
  exact pi_sum_ge_mean_add_card_mul_chernoff
    (fun _ : ι => PMF.uniformOfFintype (BitString m)) score hscore_icc hε0 hε1

private theorem prob_weak_test_bad_le {n d m k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (S : Finset (BitString n)) (hS : S.card = 2 ^ k) (T : Finset (BitString m)) :
    let hSne : S.Nonempty := card_pos.mp (hS.symm ▸ pow_pos two_pos k)
    ((PMF.uniformOfFintype (BitString n × BitString d → BitString m)).toOuterMeasure
      {f | ε ≤
        (((PMF.uniformOfFinset S hSne).bind fun x =>
          (PMF.uniformOfFintype (BitString d)).map fun s => f (x, s)).toOuterMeasure
            (T : Set (BitString m))).toReal -
        ((PMF.uniformOfFintype (BitString m)).toOuterMeasure
            (T : Set (BitString m))).toReal}).toReal ≤
      Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
  classical
  intro hSne
  let T' : Finset (BitString d × BitString m) := univ ×ˢ T
  have hsub : ∀ f : BitString n × BitString d → BitString m,
      (((PMF.uniformOfFinset S hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => f (x, s)).toOuterMeasure
          (T : Set (BitString m))).toReal =
      (((PMF.uniformOfFinset S hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).toOuterMeasure
          (T' : Set (BitString d × BitString m))).toReal := by
    intro f
    have hmap : ((PMF.uniformOfFinset S hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).map Prod.snd =
        (PMF.uniformOfFinset S hSne).bind fun x =>
          (PMF.uniformOfFintype (BitString d)).map fun s => f (x, s) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [← hmap, toOuterMeasure_map_toReal]
    congr 2
    ext ⟨s, z⟩
    simp [T']
  have hU : ((PMF.uniformOfFintype (BitString m)).toOuterMeasure (T : Set (BitString m))).toReal =
      ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
        (T' : Set (BitString d × BitString m))).toReal := by
    rw [← uniformOfFintype_prod_map_snd (α := BitString d) (β := BitString m),
      toOuterMeasure_map_toReal]
    congr 2
    ext ⟨s, z⟩
    simp [T']
  have heq : {f : BitString n × BitString d → BitString m | ε ≤
      (((PMF.uniformOfFinset S hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => f (x, s)).toOuterMeasure
          (T : Set (BitString m))).toReal -
      ((PMF.uniformOfFintype (BitString m)).toOuterMeasure (T : Set (BitString m))).toReal} =
      {f | ε ≤
        (((PMF.uniformOfFinset S hSne).bind fun x =>
          (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).toOuterMeasure
            (T' : Set (BitString d × BitString m))).toReal -
        ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
            (T' : Set (BitString d × BitString m))).toReal} := by
    ext f; simp only [Set.mem_ofPred_eq, hsub f, hU]
  rw [heq]
  exact prob_strong_test_bad_le hε0 hε1 S hS T'

private theorem prob_light_output_bad_le {n d m R : ℕ} {μ : ℝ}
    (hμ : (2 : ℝ) ^ n * (2 : ℝ) ^ d / (2 : ℝ) ^ m ≤ μ) (hR : 2 * μ ≤ (R : ℝ))
    (z : BitString m) :
    ((PMF.uniformOfFintype (BitString n × BitString d → BitString m)).toOuterMeasure
      {f | R ≤ (univ.filter fun x : BitString n => ∃ y : BitString d, f (x, y) = z).card}).toReal ≤
      Real.exp (-(μ / 3)) := by
  classical
  let e : (BitString n × BitString d → BitString m) ≃
      (BitString n → (BitString d → BitString m)) := Equiv.curry _ _ _
  have he_map : (PMF.uniformOfFintype (BitString n × BitString d → BitString m)).map e =
      PMF.pi (fun _ : BitString n => PMF.uniformOfFintype (BitString d → BitString m)) := by
    rw [pi_uniformOfFintype]
    ext g
    rw [PMF.map_apply, tsum_eq_single (e.symm g)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    · intro f hf
      have hne : g ≠ e f := fun h => hf (e.eq_symm_apply.mpr h.symm)
      simp only [hne, ↓reduceIte]
  let score : BitString n → (BitString d → BitString m) → ℝ :=
    fun _ row => if ∃ y : BitString d, row y = z then 1 else 0
  have hscore_icc : ∀ x row, row ∈ (PMF.uniformOfFintype (BitString d → BitString m)).support →
      score x row ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => by
    dsimp only [score]; split_ifs <;> norm_num
  have hrow_prob : ∀ x : BitString n,
      ∑ row : BitString d → BitString m,
        ((PMF.uniformOfFintype (BitString d → BitString m)) row).toReal * score x row ≤
        (2 : ℝ) ^ d / (2 : ℝ) ^ m := by
    intro x
    have hcard_pos : (0 : ℝ) < Fintype.card (BitString d → BitString m) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsingle : ∀ y : BitString d,
        (univ.filter fun row : BitString d → BitString m => row y = z).card * 2 ^ m =
          Fintype.card (BitString d → BitString m) := by
      intro y
      let fib := univ.filter fun row : BitString d → BitString m => row y = z
      let eqv : fib × BitString m ≃ (BitString d → BitString m) :=
        { toFun := fun p => Function.update p.1.1 y p.2
          invFun := fun row => (⟨Function.update row y z,
            mem_filter.mpr ⟨mem_univ _, Function.update_self y z row⟩⟩, row y)
          left_inv := fun ⟨⟨row, hrow⟩, w⟩ => by
            apply Prod.ext
            · apply Subtype.ext
              dsimp only
              rw [Function.update_idem,
                Function.update_eq_self_iff.mpr (mem_filter.mp hrow).2.symm]
            · exact Function.update_self y w row
          right_inv := fun row => by
            dsimp only
            rw [Function.update_idem, Function.update_eq_self] }
      have := Fintype.card_congr eqv
      rw [Fintype.card_prod, Fintype.card_coe, BitString.card] at this
      exact this
    have hsub_row : (univ.filter fun row : BitString d → BitString m => ∃ y, row y = z) ⊆
        (univ : Finset (BitString d)).biUnion fun y =>
          univ.filter fun row : BitString d → BitString m => row y = z := by
      intro row hrow
      obtain ⟨y, hy⟩ := (mem_filter.mp hrow).2
      exact mem_biUnion.mpr ⟨y, mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    have hcard_le :
        ((univ.filter fun row : BitString d → BitString m => ∃ y, row y = z).card : ℝ) *
          (2 : ℝ) ^ m ≤
        (2 : ℝ) ^ d * (Fintype.card (BitString d → BitString m) : ℝ) := by
      have hnat : (univ.filter fun row : BitString d → BitString m => ∃ y, row y = z).card *
          2 ^ m ≤ 2 ^ d * Fintype.card (BitString d → BitString m) := by
        calc (univ.filter fun row : BitString d → BitString m => ∃ y, row y = z).card * 2 ^ m
            ≤ (∑ y : BitString d,
                (univ.filter fun row : BitString d → BitString m => row y = z).card) * 2 ^ m :=
              Nat.mul_le_mul_right _ ((card_le_card hsub_row).trans card_biUnion_le)
          _ = ∑ y : BitString d,
                (univ.filter fun row : BitString d → BitString m => row y = z).card * 2 ^ m :=
              Finset.sum_mul ..
          _ = ∑ _y : BitString d, Fintype.card (BitString d → BitString m) :=
              sum_congr rfl fun y _ => hsingle y
          _ = 2 ^ d * Fintype.card (BitString d → BitString m) := by
              rw [sum_const, card_univ, BitString.card, smul_eq_mul]
      exact_mod_cast hnat
    have hsum_eq : ∑ row : BitString d → BitString m,
        ((PMF.uniformOfFintype (BitString d → BitString m)) row).toReal * score x row =
        ((univ.filter fun row : BitString d → BitString m => ∃ y, row y = z).card : ℝ) /
          (Fintype.card (BitString d → BitString m) : ℝ) := by
      trans ∑ row : BitString d → BitString m,
          if ∃ y : BitString d, row y = z then
            ((Fintype.card (BitString d → BitString m) : ℝ))⁻¹ else 0
      · refine sum_congr rfl fun row _ => ?_
        dsimp only [score]
        split_ifs <;> simp [PMF.uniformOfFintype_apply]
      · rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum_eq, div_le_div_iff₀ hcard_pos (by positivity)]
    linarith
  have hmean_le : ∑ x : BitString n, ∑ row : BitString d → BitString m,
      ((PMF.uniformOfFintype (BitString d → BitString m)) row).toReal * score x row ≤ μ := by
    calc ∑ x : BitString n, ∑ row : BitString d → BitString m,
          ((PMF.uniformOfFintype (BitString d → BitString m)) row).toReal * score x row
        ≤ ∑ _x : BitString n, (2 : ℝ) ^ d / (2 : ℝ) ^ m :=
          Finset.sum_le_sum fun x _ => hrow_prob x
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ d / (2 : ℝ) ^ m) := by
          rw [sum_const, card_univ, BitString.card, nsmul_eq_mul]; push_cast; rfl
      _ = (2 : ℝ) ^ n * (2 : ℝ) ^ d / (2 : ℝ) ^ m := by ring
      _ ≤ μ := hμ
  let E_e : Set (BitString n → (BitString d → BitString m)) :=
    {g | (1 + 1) * μ ≤ ∑ x : BitString n, score x (g x)}
  have hsub : {f : BitString n × BitString d → BitString m |
      R ≤ (univ.filter fun x : BitString n => ∃ y : BitString d, f (x, y) = z).card} ⊆
      e ⁻¹' E_e := by
    intro f hf
    change (1 + 1) * μ ≤ ∑ x : BitString n, score x (e f x)
    have hsum : ∑ x : BitString n, score x (e f x) =
        ((univ.filter fun x : BitString n => ∃ y : BitString d, f (x, y) = z).card : ℝ) := by
      dsimp only [score, e]
      simp only [Equiv.curry_apply, Function.curry_apply]
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hRf : (R : ℝ) ≤
        ((univ.filter fun x : BitString n => ∃ y : BitString d, f (x, y) = z).card : ℝ) := by
      exact_mod_cast hf
    linarith
  have hmono := toOuterMeasure_toReal_mono
    (PMF.uniformOfFintype (BitString n × BitString d → BitString m)) hsub
  rw [← toOuterMeasure_map_toReal, he_map] at hmono
  refine hmono.trans ?_
  have hch := pi_sum_ge_one_add_mul
    (fun _ : BitString n => PMF.uniformOfFintype (BitString d → BitString m))
    score hscore_icc hmean_le (δ := 1) zero_le_one
  dsimp only [E_e]
  exact hch.trans_eq (by congr 1; ring)

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have := Real.log_lt_log two_pos h
  rwa [Real.log_exp] at this

private theorem two_pow_mul_exp_neg_lt_one {A : ℕ} {B : ℝ} (hAB : (A : ℝ) < B) :
    ((2 : ℝ) ^ A) * Real.exp (-B) < 1 := by
  have h1 : (2 : ℝ) ^ A = Real.exp ((A : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  rw [h1, ← Real.exp_add]
  have hlt : (A : ℝ) * Real.log 2 + (-B) < 0 := by
    have hlog : (A : ℝ) * Real.log 2 ≤ (A : ℝ) := by
      nlinarith [log_two_lt_one, Nat.cast_nonneg (α := ℝ) A]
    linarith
  calc Real.exp ((A : ℝ) * Real.log 2 + -B) < Real.exp 0 := Real.exp_lt_exp.mpr hlt
    _ = 1 := Real.exp_zero

/-- **Probabilistic existence of optimal-seed strong seeded extractors**: for any `n d m k : ℕ`
and `0 < ε ≤ 1` satisfying `6 * n < 2 ^ d * ε ^ 2` and `6 * 2 ^ m ≤ 2 ^ k * ε ^ 2`, there exists
a strong `(k, ε)`-seeded extractor `Ext : BitString n → BitString d → BitString m`. -/
theorem exists_strong_seededExtractor {n d m k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 6 * (n : ℝ) < (2 : ℝ) ^ d * ε ^ 2)
    (hm : 6 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k * ε ^ 2) :
    ∃ Ext : BitString n → BitString d → BitString m, IsStrongExtractor Ext (k : ℝ) ε := by
  classical
  let K : ℕ := 2 ^ k
  let D : ℕ := 2 ^ d
  let M : ℕ := 2 ^ m
  let Flats := {S : Finset (BitString n) // S.card = K}
  let Tests := Finset (BitString d × BitString m)
  let μF := PMF.uniformOfFintype (BitString n × BitString d → BitString m)
  let badPair : Flats × Tests → Set (BitString n × BitString d → BitString m) := fun ⟨S, T⟩ =>
    let hSne : S.1.Nonempty := card_pos.mp (S.2.symm ▸ pow_pos two_pos k)
    {f | ε ≤
      (((PMF.uniformOfFinset S.1 hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => (s, f (x, s))).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal -
      ((PMF.uniformOfFintype (BitString d × BitString m)).toOuterMeasure
          (T : Set (BitString d × BitString m))).toReal}
  let bad : Set (BitString n × BitString d → BitString m) :=
    ⋃ p ∈ (univ : Finset (Flats × Tests)), badPair p
  have hcard_flats : Fintype.card Flats ≤ 2 ^ (n * K) := by
    have h1 : Fintype.card Flats = (2 ^ n).choose K := by
      have heq : Fintype.card Flats = (Finset.powersetCard K (univ : Finset (BitString n))).card :=
        Fintype.card_of_subtype _ fun S => by simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, card_univ, BitString.card]
    rw [h1, pow_mul]
    exact nat_choose_le_pow (2 ^ n) K
  have hcard_tests : Fintype.card Tests = 2 ^ (D * M) := by
    rw [Fintype.card_finset, Fintype.card_prod, BitString.card, BitString.card]
  have hbad_lt : (μF.toOuterMeasure bad).toReal < 1 := by
    have hsum := toOuterMeasure_biUnion_toReal_le μF (univ : Finset (Flats × Tests)) badPair
    have hterm : ∀ p : Flats × Tests, (μF.toOuterMeasure (badPair p)).toReal ≤
        Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := fun ⟨S, T⟩ =>
      prob_strong_test_bad_le hε0 hε1 S.1 S.2 T
    have hle : (μF.toOuterMeasure bad).toReal ≤
        (2 : ℝ) ^ (n * K + D * M) * Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
      calc (μF.toOuterMeasure bad).toReal
          ≤ ∑ p ∈ (univ : Finset (Flats × Tests)), (μF.toOuterMeasure (badPair p)).toReal := hsum
        _ ≤ ∑ _p ∈ (univ : Finset (Flats × Tests)),
              Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) :=
            Finset.sum_le_sum fun p _ => hterm p
        _ = (Fintype.card (Flats × Tests) : ℝ) *
              Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (n * K + D * M) *
              Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
            gcongr
            have hnat : Fintype.card (Flats × Tests) ≤ 2 ^ (n * K + D * M) := by
              rw [Fintype.card_prod, hcard_tests, pow_add]
              exact Nat.mul_le_mul_right _ hcard_flats
            exact_mod_cast hnat
    refine hle.trans_lt (two_pow_mul_exp_neg_lt_one ?_)
    have hK_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h1 : 6 * (n : ℝ) * (2 : ℝ) ^ k < (2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 := by
      have := mul_lt_mul_of_pos_left hd hK_pos
      linarith
    have h2 : 6 * ((2 : ℝ) ^ d * (2 : ℝ) ^ m) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm hD_pos.le
      linarith
    have hcast : ((n * K + D * M : ℕ) : ℝ) =
        (n : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ d * (2 : ℝ) ^ m := by
      dsimp only [K, D, M]; push_cast; ring
    rw [hcast]
    linarith
  have hcompl_pos : 0 < (μF.toOuterMeasure badᶜ).toReal := by
    have hadd := toOuterMeasure_toReal_add_compl μF bad
    linarith
  obtain ⟨f, hf_good, _⟩ := (toOuterMeasure_toReal_pos_iff μF badᶜ).mp hcompl_pos
  refine ⟨fun x s => f (x, s), fun source hsource => ?_⟩
  obtain ⟨mix, rfl⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy source hsource
  rw [PMF.bind_bind]
  refine dist_bind_left_le_of_le mix _ _ fun S _ => ?_
  refine dist_le_of_forall_finset_sub_le _ _ fun T => ?_
  have hnotbad : f ∉ badPair (S, T) := fun hmem =>
    hf_good (Set.mem_iUnion₂.mpr ⟨(S, T), mem_univ _, hmem⟩)
  exact le_of_not_ge hnotbad

/-- **Probabilistic existence of `R`-output-light seeded extractors**: if `0 < ε ≤ 1`,
`6 * (n + 1) < 2 ^ d * ε ^ 2`, `6 * 2 ^ m ≤ 2 ^ k * 2 ^ d * ε ^ 2`, and
`2 * max (2 ^ n * 2 ^ d / 2 ^ m) (3 * m + 4) ≤ R`, then there exists an `R`-output-light
`(k, ε)`-seeded extractor `Ext : BitString n → BitString d → BitString m`. -/
theorem exists_outputLight_seededExtractor {n d m k R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 6 * ((n : ℝ) + 1) < (2 : ℝ) ^ d * ε ^ 2)
    (hm : 6 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2)
    (hR_main : 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ d / (2 : ℝ) ^ m) ≤ (R : ℝ))
    (hR_tail : 2 * (3 * (m : ℝ) + 4) ≤ (R : ℝ)) :
    ∃ Ext : BitString n → BitString d → BitString m,
      IsExtractor Ext (k : ℝ) ε ∧ IsOutputLight Ext R := by
  classical
  let K : ℕ := 2 ^ k
  let M : ℕ := 2 ^ m
  let Flats := {S : Finset (BitString n) // S.card = K}
  let Tests := Finset (BitString m)
  let μF := PMF.uniformOfFintype (BitString n × BitString d → BitString m)
  let badExtPair : Flats × Tests → Set (BitString n × BitString d → BitString m) := fun ⟨S, T⟩ =>
    let hSne : S.1.Nonempty := card_pos.mp (S.2.symm ▸ pow_pos two_pos k)
    {f | ε ≤
      (((PMF.uniformOfFinset S.1 hSne).bind fun x =>
        (PMF.uniformOfFintype (BitString d)).map fun s => f (x, s)).toOuterMeasure
          (T : Set (BitString m))).toReal -
      ((PMF.uniformOfFintype (BitString m)).toOuterMeasure
          (T : Set (BitString m))).toReal}
  let badExt : Set (BitString n × BitString d → BitString m) :=
    ⋃ p ∈ (univ : Finset (Flats × Tests)), badExtPair p
  let badLightZ : BitString m → Set (BitString n × BitString d → BitString m) := fun z =>
    {f | R ≤ (univ.filter fun x : BitString n => ∃ y : BitString d, f (x, y) = z).card}
  let badLight : Set (BitString n × BitString d → BitString m) :=
    ⋃ z ∈ (univ : Finset (BitString m)), badLightZ z
  have hcard_flats : Fintype.card Flats ≤ 2 ^ (n * K) := by
    have h1 : Fintype.card Flats = (2 ^ n).choose K := by
      have heq : Fintype.card Flats = (Finset.powersetCard K (univ : Finset (BitString n))).card :=
        Fintype.card_of_subtype _ fun S => by simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, card_univ, BitString.card]
    rw [h1, pow_mul]
    exact nat_choose_le_pow (2 ^ n) K
  have hcard_tests : Fintype.card Tests = 2 ^ M := by
    rw [Fintype.card_finset, BitString.card]
  have hbadExt_lt : (μF.toOuterMeasure badExt).toReal < 1 / 2 := by
    have hsum := toOuterMeasure_biUnion_toReal_le μF (univ : Finset (Flats × Tests)) badExtPair
    have hle : (μF.toOuterMeasure badExt).toReal ≤
        (2 : ℝ) ^ (n * K + M) * Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
      calc (μF.toOuterMeasure badExt).toReal
          ≤ ∑ p ∈ (univ : Finset (Flats × Tests)),
              (μF.toOuterMeasure (badExtPair p)).toReal := hsum
        _ ≤ ∑ _p ∈ (univ : Finset (Flats × Tests)),
              Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) :=
            Finset.sum_le_sum fun ⟨S, T⟩ _ => prob_weak_test_bad_le hε0 hε1 S.1 S.2 T
        _ = (Fintype.card (Flats × Tests) : ℝ) *
              Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (n * K + M) *
              Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) := by
            gcongr
            have hnat : Fintype.card (Flats × Tests) ≤ 2 ^ (n * K + M) := by
              rw [Fintype.card_prod, hcard_tests, pow_add]
              exact Nat.mul_le_mul_right _ hcard_flats
            exact_mod_cast hnat
    have hmul2 : 2 * ((2 : ℝ) ^ (n * K + M) *
        Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3))) < 1 := by
      rw [show 2 * ((2 : ℝ) ^ (n * K + M) *
          Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3))) =
          (2 : ℝ) ^ (n * K + M + 1) *
            Real.exp (-((2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 / 3)) by
        rw [pow_succ]; ring]
      refine two_pow_mul_exp_neg_lt_one ?_
      have hK_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      have h1 : 6 * ((n : ℝ) + 1) * (2 : ℝ) ^ k < (2 : ℝ) ^ k * (2 : ℝ) ^ d * ε ^ 2 := by
        have := mul_lt_mul_of_pos_left hd (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
        linarith
      have hcast : ((n * K + M + 1 : ℕ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ m + 1 := by
        dsimp only [K, M]; push_cast; ring
      rw [hcast]
      linarith
    linarith
  have hbadLight_lt : (μF.toOuterMeasure badLight).toReal < 1 / 2 := by
    set μ : ℝ := max ((2 : ℝ) ^ n * (2 : ℝ) ^ d / (2 : ℝ) ^ m) (3 * (m : ℝ) + 4)
    have hμ_ge1 : (2 : ℝ) ^ n * (2 : ℝ) ^ d / (2 : ℝ) ^ m ≤ μ := le_max_left _ _
    have hμ_ge2 : 3 * (m : ℝ) + 4 ≤ μ := le_max_right _ _
    have hR_ge : 2 * μ ≤ (R : ℝ) := by
      dsimp only [μ]
      rw [mul_max_of_nonneg _ _ zero_le_two]
      exact max_le hR_main hR_tail
    have hsum := toOuterMeasure_biUnion_toReal_le μF (univ : Finset (BitString m)) badLightZ
    have hle : (μF.toOuterMeasure badLight).toReal ≤ (2 : ℝ) ^ m * Real.exp (-(μ / 3)) := by
      calc (μF.toOuterMeasure badLight).toReal
          ≤ ∑ z ∈ (univ : Finset (BitString m)), (μF.toOuterMeasure (badLightZ z)).toReal := hsum
        _ ≤ ∑ _z ∈ (univ : Finset (BitString m)), Real.exp (-(μ / 3)) :=
            Finset.sum_le_sum fun z _ => prob_light_output_bad_le hμ_ge1 hR_ge z
        _ = (2 : ℝ) ^ m * Real.exp (-(μ / 3)) := by
            rw [sum_const, card_univ, BitString.card, nsmul_eq_mul]; push_cast; rfl
    have hmul2 : 2 * ((2 : ℝ) ^ m * Real.exp (-(μ / 3))) < 1 := by
      rw [show 2 * ((2 : ℝ) ^ m * Real.exp (-(μ / 3))) =
          (2 : ℝ) ^ (m + 1) * Real.exp (-(μ / 3)) by rw [pow_succ]; ring]
      refine two_pow_mul_exp_neg_lt_one ?_
      push_cast
      linarith
    linarith
  have hunion_lt : (μF.toOuterMeasure (badExt ∪ badLight)).toReal < 1 := by
    have h1 : μF.toOuterMeasure (badExt ∪ badLight) ≤
        μF.toOuterMeasure badExt + μF.toOuterMeasure badLight :=
      MeasureTheory.measure_union_le badExt badLight
    have hne : μF.toOuterMeasure badExt + μF.toOuterMeasure badLight ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩
    have h2 : (μF.toOuterMeasure (badExt ∪ badLight)).toReal ≤
        (μF.toOuterMeasure badExt).toReal + (μF.toOuterMeasure badLight).toReal :=
      (ENNReal.toReal_mono hne h1).trans_eq
        (ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _))
    linarith
  have hcompl_pos : 0 < (μF.toOuterMeasure (badExt ∪ badLight)ᶜ).toReal := by
    have hadd := toOuterMeasure_toReal_add_compl μF (badExt ∪ badLight)
    linarith
  obtain ⟨f, hf_good, _⟩ := (toOuterMeasure_toReal_pos_iff μF (badExt ∪ badLight)ᶜ).mp hcompl_pos
  have hf_ext : f ∉ badExt := fun h => hf_good (Or.inl h)
  have hf_light : f ∉ badLight := fun h => hf_good (Or.inr h)
  refine ⟨fun x s => f (x, s), ?_, ?_⟩
  · intro source hsource
    obtain ⟨mix, rfl⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy source hsource
    rw [PMF.bind_bind]
    refine dist_bind_left_le_of_le mix _ _ fun S _ => ?_
    refine dist_le_of_forall_finset_sub_le _ _ fun T => ?_
    have hnotbad : f ∉ badExtPair (S, T) := fun hmem =>
      hf_ext (Set.mem_iUnion₂.mpr ⟨(S, T), mem_univ _, hmem⟩)
    exact le_of_not_ge hnotbad
  · intro z
    have hnotbad : f ∉ badLightZ z := fun hmem =>
      hf_light (Set.mem_iUnion₂.mpr ⟨z, mem_univ _, hmem⟩)
    have hlt : (univ.filter fun x : BitString n => ∃ y : BitString d, f (x, y) = z).card < R :=
      lt_of_not_ge hnotbad
    convert hlt

end ProbabilisticExtractors

end CslibFrontier.Probability
