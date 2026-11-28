/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread set families and robust sunflowers

An indexed family `S : ι → Finset α` over a finite index set `X` is `r`-*spread*
(`Cslib.IsSpreadDist`) when every nonempty subset `T` is contained in at most a `r ^ (-#T)`
fraction of the sets `S x` (`x ∈ X`). A plain set family `F : Finset (Finset α)` is `r`-spread
(`Cslib.IsSpread`) when the identity-indexed family `(F, id)` is `r`-spread.

A `p`-biased random subset `W ⊆ U` assigns weight `p ^ #W * (1 - p) ^ (#U - #W)`
(`Cslib.pBiasedWeight`). The *spread lemma* (`Cslib.spreadDist_pBiased_satisfiable`) bounds the
`p`-biased avoidance probability (`Cslib.pBiasedFailProb`) below `ε` whenever `r` exceeds a
near-logarithmic threshold in `w / ε` divided by `p`, where `w` bounds the set sizes in the family.
The proof combines an elementary fragment double-counting bound for a single `q`-biased draw with
an adaptive multi-round width reduction that preserves spreadness on the residual sets.

Extracting a link at a maximally violating subset (`Cslib.exists_spread_link`) yields the
*robust sunflower lemma* (`Cslib.exists_isRobustSunflower`): every `w`-bounded family over `U`
exceeding `r ^ w` sets contains a nonempty subfamily whose link over its common intersection
(`Cslib.familyCore`) is `κ`-satisfying at bias `1 / 2` (`Cslib.IsRobustSunflower`).

## Main definitions

* `Cslib.IsSpreadDist`, `Cslib.IsSpread`: `r`-spreadness for indexed and plain set families.
* `Cslib.pBiasedWeight`, `Cslib.pBiasedProb`, `Cslib.pBiasedFailProb`: `p`-biased subset weights
  and avoidance probabilities.
* `Cslib.familyCore`, `Cslib.familyLink`, `Cslib.IsRobustSunflower`: core, link, and robust
  sunflowers.
* `Cslib.spreadThreshold`: explicit spread threshold for `p`-biased hitting.

## Main results

* `Cslib.sum_pBiasedWeight_eq_one`, `Cslib.pBiasedFailProb_half_mul_two_pow`: normalization and
  exact uniform counting at `p = 1 / 2`.
* `Cslib.sum_pBiasedWeight_union`, `Cslib.pBiasedProb_unionBias_le_pow`,
  `Cslib.pBiasedFailProb_anti`: independent-union laws and monotonicity in the bias parameter.
* `Cslib.spreadDist_fragment_expected_le`: single-step fragment double-counting inequality.
* `Cslib.spreadDist_pBiased_satisfiable`: the spread lemma for indexed `r`-spread families.
* `Cslib.exists_spread_link`, `Cslib.exists_isRobustSunflower`: spread link extraction and the
  robust sunflower lemma.
-/

@[expose] public section

namespace Cslib

open Finset

section SpreadDefs

variable {ι α : Type*} [DecidableEq α]

/-- Distributional `r`-spreadness of an indexed set family `S : ι → Finset α` over `X`:
for every nonempty `T`, at most a `r ^ (-#T)` fraction of indices `x ∈ X` satisfy `T ⊆ S x`. -/
def IsSpreadDist (r : ℝ) (X : Finset ι) (S : ι → Finset α) : Prop :=
  ∀ T : Finset α, T.Nonempty → (#(X.filter fun x => T ⊆ S x) : ℝ) * r ^ #T ≤ #X

/-- `r`-spreadness of a set family `F : Finset (Finset α)`: for every nonempty `T`, at most a
`r ^ (-#T)` fraction of sets in `F` contain `T`. -/
def IsSpread (r : ℝ) (F : Finset (Finset α)) : Prop :=
  IsSpreadDist r F id

theorem IsSpreadDist.mono {r₁ r₂ : ℝ} {X : Finset ι} {S : ι → Finset α}
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (hsp : IsSpreadDist r₂ X S) :
    IsSpreadDist r₁ X S := by
  intro T hT
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle #T) (Nat.cast_nonneg _)).trans
    (hsp T hT)

theorem IsSpreadDist.of_subset {r c : ℝ} {X X' : Finset ι} {S : ι → Finset α}
    (hr : 0 ≤ r) (hc : 1 ≤ c) (hsub : X' ⊆ X) (hcard : (#X : ℝ) ≤ c * #X')
    (hsp : IsSpreadDist r X S) :
    IsSpreadDist (r / c) X' S := by
  intro T hT
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h1 := hsp T hT
  have h2 : (#(X'.filter fun x => T ⊆ S x) : ℝ) ≤ #(X.filter fun x => T ⊆ S x) := by
    exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  have hcT : c ≤ c ^ #T := le_self_pow₀ hc (card_ne_zero.mpr hT)
  have h3 : (r / c) ^ #T * c ≤ r ^ #T := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hcT (by positivity)
  have h4 : (0 : ℝ) ≤ (r / c) ^ #T := by positivity
  have h5 : (0 : ℝ) ≤ #(X'.filter fun x => T ⊆ S x) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_right h2 h4]

/-- Uniform-size lower bound: a nonempty `r`-spread family of `k`-element sets has size at least
`r ^ k`. -/
theorem pow_le_card_of_isSpread {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {F : Finset (Finset α)}
    (hF : F.Nonempty) (hunif : ∀ A ∈ F, #A = k) (hsp : IsSpread r F) :
    r ^ k ≤ #F := by
  rcases hF with ⟨A₀, hA₀⟩
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero]
    exact_mod_cast card_pos.mpr ⟨A₀, hA₀⟩
  · have hA₀ne : A₀.Nonempty := card_pos.mp (by rw [hunif A₀ hA₀]; omega)
    have h1 : (1 : ℝ) ≤ #(F.filter (A₀ ⊆ ·)) := by
      exact_mod_cast card_pos.mpr ⟨A₀, mem_filter.mpr ⟨hA₀, Subset.rfl⟩⟩
    have h2 := hsp A₀ hA₀ne
    rw [hunif A₀ hA₀] at h2
    calc r ^ k = 1 * r ^ k := (one_mul _).symm
      _ ≤ #(F.filter (A₀ ⊆ ·)) * r ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr k)
      _ ≤ #F := h2

end SpreadDefs

section PBiased

variable {α : Type*}

/-- The `p`-biased probability weight of a subset `W ⊆ U`. -/
def pBiasedWeight (U : Finset α) (p : ℝ) (W : Finset α) : ℝ :=
  p ^ #W * (1 - p) ^ (#U - #W)

/-- The `p`-biased probability of an event `P` over subsets of `U`. -/
def pBiasedProb (U : Finset α) (p : ℝ) (P : Finset α → Prop) [DecidablePred P] : ℝ :=
  ∑ W ∈ U.powerset, if P W then pBiasedWeight U p W else 0

/-- The `p`-biased probability that a random subset `W ⊆ U` avoids every set in `F`. -/
noncomputable def pBiasedFailProb (U : Finset α) (p : ℝ) (F : Finset (Finset α)) : ℝ :=
  open scoped Classical in
  pBiasedProb U p fun W => ∀ A ∈ F, ¬ A ⊆ W

theorem pBiasedWeight_nonneg {U W : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ pBiasedWeight U p W := by
  unfold pBiasedWeight
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- The `p`-biased weights over `U.powerset` sum to `1`. -/
theorem sum_pBiasedWeight_eq_one (U : Finset α) (p : ℝ) :
    ∑ W ∈ U.powerset, pBiasedWeight U p W = 1 := by
  have h := sum_pow_mul_eq_add_pow p (1 - p) U
  rw [add_sub_cancel, one_pow] at h
  simpa [pBiasedWeight] using h

theorem pBiasedWeight_half {U W : Finset α} (hW : W ⊆ U) :
    pBiasedWeight U (1 / 2) W = (1 / 2 : ℝ) ^ #U := by
  have hle : #W ≤ #U := card_le_card hW
  unfold pBiasedWeight
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← pow_add, Nat.add_sub_of_le hle]

/-- Every `p`-biased avoidance probability is at most `1`. -/
theorem pBiasedFailProb_le_one (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset α)) : pBiasedFailProb U p F ≤ 1 := by
  unfold pBiasedFailProb pBiasedProb
  refine (sum_le_sum fun W _ => ?_).trans (sum_pBiasedWeight_eq_one U p).le
  split_ifs
  · exact le_rfl
  · exact pBiasedWeight_nonneg hp0 hp1

/-- Exact counting identity at `p = 1 / 2`: `pBiasedFailProb U (1 / 2) F * 2 ^ #U` equals the
number of subsets `W ⊆ U` containing no member of `F`. -/
theorem pBiasedFailProb_half_mul_two_pow [DecidableEq α] (U : Finset α) (F : Finset (Finset α)) :
    pBiasedFailProb U (1 / 2) F * (2 : ℝ) ^ #U =
      (#(U.powerset.filter fun W => ∀ A ∈ F, ¬ A ⊆ W) : ℝ) := by
  unfold pBiasedFailProb pBiasedProb
  rw [sum_mul, ← mul_one (#(U.powerset.filter fun W => ∀ A ∈ F, ¬ A ⊆ W) : ℝ),
    ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun W hW => ?_
  by_cases h : ∀ A ∈ F, ¬ A ⊆ W
  · rw [ite_eq_left h, ite_eq_left h, pBiasedWeight_half (mem_powerset.mp hW),
      one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- Splitting a sum over `(insert a U).powerset` into subsets excluding and including `a`. -/
private theorem sum_powerset_insert [DecidableEq α] {a : α} {U : Finset α} (ha : a ∉ U)
    (f : Finset α → ℝ) :
    ∑ W ∈ (insert a U).powerset, f W =
      ∑ W ∈ U.powerset, f W + ∑ W ∈ U.powerset, f (insert a W) := by
  rw [powerset_insert, sum_union]
  · congr 1
    rw [sum_image]
    intro W₁ hW₁ W₂ hW₂ heq
    have ha₁ : a ∉ W₁ := fun h => ha (mem_powerset.mp hW₁ h)
    have ha₂ : a ∉ W₂ := fun h => ha (mem_powerset.mp hW₂ h)
    have := congrArg (fun s => s.erase a) heq
    simpa [erase_insert ha₁, erase_insert ha₂] using this
  · rw [disjoint_left]
    intro s hs₁ hs₂
    rcases mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact ha (mem_powerset.mp hs₁ (mem_insert_self a t))

private theorem pBiasedWeight_insert_of_notMem [DecidableEq α] {a : α} {U W : Finset α}
    (ha : a ∉ U) (hWU : W ⊆ U) (p : ℝ) :
    pBiasedWeight (insert a U) p W = (1 - p) * pBiasedWeight U p W ∧
      pBiasedWeight (insert a U) p (insert a W) = p * pBiasedWeight U p W := by
  have haW : a ∉ W := fun h => ha (hWU h)
  have hcardU : #(insert a U) = #U + 1 := card_insert_of_notMem ha
  have hcardW : #(insert a W) = #W + 1 := card_insert_of_notMem haW
  have hle : #W ≤ #U := card_le_card hWU
  constructor
  · unfold pBiasedWeight
    rw [hcardU, show #U + 1 - #W = (#U - #W) + 1 by omega, pow_succ]
    ring
  · unfold pBiasedWeight
    rw [hcardU, hcardW, show #U + 1 - (#W + 1) = #U - #W by omega, pow_succ]
    ring

/-- The union of independent `p₁`-biased and `p₂`-biased subsets of `U` is
`(p₁ + p₂ - p₁ * p₂)`-biased. -/
theorem sum_pBiasedWeight_union [DecidableEq α] (U : Finset α) (p₁ p₂ : ℝ) (f : Finset α → ℝ) :
    ∑ W₁ ∈ U.powerset, pBiasedWeight U p₁ W₁ *
        (∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (W₁ ∪ W₂)) =
      ∑ W ∈ U.powerset, pBiasedWeight U (p₁ + p₂ - p₁ * p₂) W * f W := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    simp [pBiasedWeight]
  | @insert a U ha ih =>
    rw [sum_powerset_insert ha, sum_powerset_insert ha]
    have hsplit_inner : ∀ W₁ ∈ U.powerset,
        (pBiasedWeight (insert a U) p₁ W₁ *
            ∑ W₂ ∈ (insert a U).powerset, pBiasedWeight (insert a U) p₂ W₂ * f (W₁ ∪ W₂)) =
          (1 - p₁) * (1 - p₂) * (pBiasedWeight U p₁ W₁ *
              ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (W₁ ∪ W₂)) +
          (1 - p₁) * p₂ * (pBiasedWeight U p₁ W₁ *
              ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (insert a (W₁ ∪ W₂))) := by
      intro W₁ hW₁
      have hw₁ := (pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW₁) p₁).1
      rw [hw₁, sum_powerset_insert ha]
      have hs1 : ∑ W₂ ∈ U.powerset, pBiasedWeight (insert a U) p₂ W₂ * f (W₁ ∪ W₂) =
          (1 - p₂) * ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (W₁ ∪ W₂) := by
        rw [mul_sum]
        refine sum_congr rfl fun W₂ hW₂ => ?_
        rw [(pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW₂) p₂).1]; ring
      have hs2 : ∑ W₂ ∈ U.powerset,
          pBiasedWeight (insert a U) p₂ (insert a W₂) * f (W₁ ∪ insert a W₂) =
          p₂ * ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (insert a (W₁ ∪ W₂)) := by
        rw [mul_sum]
        refine sum_congr rfl fun W₂ hW₂ => ?_
        rw [(pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW₂) p₂).2, union_insert]; ring
      rw [hs1, hs2]; ring
    have hsplit_inner2 : ∀ W₁ ∈ U.powerset,
        (pBiasedWeight (insert a U) p₁ (insert a W₁) *
            ∑ W₂ ∈ (insert a U).powerset,
              pBiasedWeight (insert a U) p₂ W₂ * f (insert a W₁ ∪ W₂)) =
          p₁ * (1 - p₂) * (pBiasedWeight U p₁ W₁ *
              ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (insert a (W₁ ∪ W₂))) +
          p₁ * p₂ * (pBiasedWeight U p₁ W₁ *
              ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (insert a (W₁ ∪ W₂))) := by
      intro W₁ hW₁
      have hw₁ := (pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW₁) p₁).2
      rw [hw₁, sum_powerset_insert ha]
      have hs1 : ∑ W₂ ∈ U.powerset, pBiasedWeight (insert a U) p₂ W₂ * f (insert a W₁ ∪ W₂) =
          (1 - p₂) * ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (insert a (W₁ ∪ W₂)) := by
        rw [mul_sum]
        refine sum_congr rfl fun W₂ hW₂ => ?_
        rw [(pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW₂) p₂).1, insert_union]; ring
      have hs2 : ∑ W₂ ∈ U.powerset,
          pBiasedWeight (insert a U) p₂ (insert a W₂) * f (insert a W₁ ∪ insert a W₂) =
          p₂ * ∑ W₂ ∈ U.powerset, pBiasedWeight U p₂ W₂ * f (insert a (W₁ ∪ W₂)) := by
        rw [mul_sum]
        refine sum_congr rfl fun W₂ hW₂ => ?_
        rw [(pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW₂) p₂).2,
          insert_union, union_insert, insert_idem]; ring
      rw [hs1, hs2]; ring
    rw [sum_congr rfl hsplit_inner, sum_congr rfl hsplit_inner2,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      ih f, ih (fun W => f (insert a W))]
    have hrhs1 : ∑ W ∈ U.powerset, pBiasedWeight (insert a U) (p₁ + p₂ - p₁ * p₂) W * f W =
        (1 - (p₁ + p₂ - p₁ * p₂)) *
          ∑ W ∈ U.powerset, pBiasedWeight U (p₁ + p₂ - p₁ * p₂) W * f W := by
      rw [mul_sum]
      refine sum_congr rfl fun W hW => ?_
      rw [(pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW) _).1]; ring
    have hrhs2 : ∑ W ∈ U.powerset,
        pBiasedWeight (insert a U) (p₁ + p₂ - p₁ * p₂) (insert a W) * f (insert a W) =
        (p₁ + p₂ - p₁ * p₂) *
          ∑ W ∈ U.powerset, pBiasedWeight U (p₁ + p₂ - p₁ * p₂) W * f (insert a W) := by
      rw [mul_sum]
      refine sum_congr rfl fun W hW => ?_
      rw [(pBiasedWeight_insert_of_notMem ha (mem_powerset.mp hW) _).2]; ring
    rw [hrhs1, hrhs2]
    ring

/-- Monotonicity of `pBiasedProb` for downward-closed events: larger inclusion bias `p`
cannot increase the probability of a downward-closed event. -/
theorem pBiasedProb_anti (U : Finset α) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    (P : Finset α → Prop) [DecidablePred P] (hdown : ∀ ⦃A B⦄, A ⊆ B → P B → P A) :
    pBiasedProb U p₂ P ≤ pBiasedProb U p₁ P := by
  classical
  by_cases h1 : p₁ = 1
  · have h2 : p₂ = 1 := le_antisymm hp₂ (h1 ▸ hle)
    rw [h1, h2]
  · have h1p₁ : 0 < 1 - p₁ := by
      have : p₁ < 1 := lt_of_le_of_ne (hle.trans hp₂) h1
      linarith
    let q : ℝ := (p₂ - p₁) / (1 - p₁)
    have hq0 : 0 ≤ q := div_nonneg (by linarith) h1p₁.le
    have hq1 : q ≤ 1 := (div_le_one h1p₁).mpr (by linarith)
    have hp2_eq : p₁ + q - p₁ * q = p₂ := by
      dsimp [q]; field_simp [h1p₁.ne']; ring
    let f : Finset α → ℝ := fun W => if P W then 1 else 0
    have hprob : ∀ p, pBiasedProb U p P = ∑ W ∈ U.powerset, pBiasedWeight U p W * f W := by
      intro p
      unfold pBiasedProb
      refine sum_congr rfl fun W _ => ?_
      simp [f]
    rw [hprob p₂, hprob p₁, ← hp2_eq, ← sum_pBiasedWeight_union U p₁ q f]
    refine sum_le_sum fun W₁ _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (pBiasedWeight_nonneg hp₁ (hle.trans hp₂))
    calc ∑ W₂ ∈ U.powerset, pBiasedWeight U q W₂ * f (W₁ ∪ W₂)
        ≤ ∑ W₂ ∈ U.powerset, pBiasedWeight U q W₂ * f W₁ := by
          refine sum_le_sum fun W₂ _ => mul_le_mul_of_nonneg_left ?_ (pBiasedWeight_nonneg hq0 hq1)
          dsimp [f]
          split_ifs with h12 h1'
          · exact le_rfl
          · exact absurd (hdown subset_union_left h12) h1'
          · exact zero_le_one
          · exact le_rfl
      _ = (∑ W₂ ∈ U.powerset, pBiasedWeight U q W₂) * f W₁ := (sum_mul _ _ _).symm
      _ = f W₁ := by rw [sum_pBiasedWeight_eq_one, one_mul]

/-- Avoidance probability is antitone in the bias parameter `p`. -/
theorem pBiasedFailProb_anti (U : Finset α) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂)
    (hp₂ : p₂ ≤ 1) (F : Finset (Finset α)) :
    pBiasedFailProb U p₂ F ≤ pBiasedFailProb U p₁ F := by
  classical
  exact pBiasedProb_anti U hp₁ hle hp₂ _ fun A B hAB hB C hC hCA => hB C hC (hCA.trans hAB)

/-- Bias of the union of `k` independent `q`-biased subsets: `1 - (1 - q) ^ k`. -/
def unionBias (q : ℝ) (k : ℕ) : ℝ :=
  1 - (1 - q) ^ k

theorem unionBias_zero (q : ℝ) : unionBias q 0 = 0 := by
  simp [unionBias]

theorem unionBias_add (q : ℝ) (k₁ k₂ : ℕ) :
    unionBias q (k₁ + k₂) =
      unionBias q k₁ + unionBias q k₂ - unionBias q k₁ * unionBias q k₂ := by
  unfold unionBias
  rw [pow_add]
  ring

theorem unionBias_succ (q : ℝ) (k : ℕ) :
    unionBias q (k + 1) = q + unionBias q k - q * unionBias q k := by
  have h := unionBias_add q 1 k
  rw [add_comm] at h
  simpa [unionBias] using h

theorem unionBias_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ unionBias q k := by
  unfold unionBias
  have : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem unionBias_le_one {q : ℝ} (hq1 : q ≤ 1) (k : ℕ) :
    unionBias q k ≤ 1 := by
  unfold unionBias
  have : 0 ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
  linarith

theorem unionBias_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    unionBias q k ≤ k * q := by
  induction k with
  | zero => simp [unionBias]
  | succ k ih =>
    rw [unionBias_succ]
    have hnn : 0 ≤ q * unionBias q k := mul_nonneg hq0 (unionBias_nonneg hq0 hq1 k)
    push_cast
    linarith

/-- If an event `E` is closed under supersets and `W₁, ..., W_k` are independent `q`-biased sets,
the probability that `W₁ ∪ ... ∪ W_k` avoids `E` is at most `(Pr[W avoids E]) ^ k`. -/
theorem pBiasedProb_unionBias_le_pow (U : Finset α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset α → Prop) [DecidablePred P] (hdown : ∀ ⦃A B⦄, A ⊆ B → P B → P A) (k : ℕ) :
    pBiasedProb U (unionBias q k) P ≤ (pBiasedProb U q P) ^ k := by
  classical
  induction k with
  | zero =>
    rw [unionBias_zero, pow_zero]
    unfold pBiasedProb
    calc ∑ W ∈ U.powerset, (if P W then pBiasedWeight U 0 W else 0)
        ≤ ∑ W ∈ U.powerset, pBiasedWeight U 0 W :=
          sum_le_sum fun W _ => by
            split_ifs
            · exact le_rfl
            · exact pBiasedWeight_nonneg le_rfl zero_le_one
      _ = 1 := sum_pBiasedWeight_eq_one U 0
  | succ k ih =>
    let f : Finset α → ℝ := fun W => if P W then 1 else 0
    have hprob : ∀ p, pBiasedProb U p P = ∑ W ∈ U.powerset, pBiasedWeight U p W * f W := by
      intro p
      unfold pBiasedProb
      refine sum_congr rfl fun W _ => ?_
      simp [f]
    rw [unionBias_succ, hprob, ← sum_pBiasedWeight_union U q (unionBias q k) f, pow_succ']
    calc ∑ W₁ ∈ U.powerset, pBiasedWeight U q W₁ *
            (∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q k) W₂ * f (W₁ ∪ W₂))
        ≤ ∑ W₁ ∈ U.powerset, pBiasedWeight U q W₁ *
            (f W₁ * ∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q k) W₂ * f W₂) := by
          refine sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_ (pBiasedWeight_nonneg hq0 hq1)
          rw [mul_sum]
          refine sum_le_sum fun W₂ _ => ?_
          have hw₂ := pBiasedWeight_nonneg (unionBias_nonneg hq0 hq1 k) (unionBias_le_one hq1 k)
            (U := U) (W := W₂)
          have hle : f (W₁ ∪ W₂) ≤ f W₁ * f W₂ := by
            dsimp [f]
            split_ifs with h12 h1 h2
            · norm_num
            · exact absurd (hdown subset_union_right h12) h2
            · exact absurd (hdown subset_union_left h12) h1
            · exact absurd (hdown subset_union_left h12) h1
            · norm_num
            · norm_num
            · norm_num
            · norm_num
          nlinarith
      _ = (∑ W₁ ∈ U.powerset, pBiasedWeight U q W₁ * f W₁) *
            (∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q k) W₂ * f W₂) := by
          rw [sum_mul]
          refine sum_congr rfl fun W₁ _ => by ring
      _ = pBiasedProb U q P * pBiasedProb U (unionBias q k) P := by rw [← hprob, ← hprob]
      _ ≤ pBiasedProb U q P * (pBiasedProb U q P) ^ k := by
          refine mul_le_mul_of_nonneg_left ih ?_
          unfold pBiasedProb
          exact sum_nonneg fun W _ => by
            split_ifs
            · exact pBiasedWeight_nonneg hq0 hq1
            · exact le_rfl

end PBiased

section FragmentLemma

variable {ι α : Type*} [DecidableEq α]

/-- Sum of `pBiasedWeight U q W` over all `W ⊆ U` satisfying `S ∪ W = Z` and `Disjoint T W`,
scaled by `q ^ w`, is at most `pBiasedWeight U q Z`. -/
private theorem mul_sum_pBiasedWeight_union_eq_disjoint_le
    {U Z S T : Finset α} {q : ℝ} {w : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hZU : Z ⊆ U) (hSZ : S ⊆ Z) (hTS : T ⊆ S) (hSw : #S ≤ w) :
    q ^ w * ∑ W ∈ U.powerset.filter (fun W => S ∪ W = Z ∧ Disjoint T W), pBiasedWeight U q W ≤
      pBiasedWeight U q Z := by
  have hdisj : Disjoint (Z \ S) (S \ T) := by
    rw [disjoint_left]
    intro a ha1 ha2
    exact (mem_sdiff.mp ha1).2 (mem_sdiff.mp ha2).1
  have hbij : U.powerset.filter (fun W => S ∪ W = Z ∧ Disjoint T W) =
      (S \ T).powerset.image (fun V => (Z \ S) ∪ V) := by
    ext W
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨_, hSW, hTW⟩
      refine ⟨W ∩ (S \ T), inter_subset_right, ?_⟩
      ext a
      simp only [mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro (⟨haZ, haS⟩ | ⟨haW, _, _⟩)
        · have : a ∈ S ∪ W := hSW.symm ▸ haZ
          exact (mem_union.mp this).resolve_left haS
        · exact haW
      · intro haW
        have haZ : a ∈ Z := hSW ▸ mem_union_right S haW
        by_cases haS : a ∈ S
        · exact Or.inr ⟨haW, haS, fun haT => disjoint_left.mp hTW haT haW⟩
        · exact Or.inl ⟨haZ, haS⟩
    · rintro ⟨V, hVsub, rfl⟩
      refine ⟨union_subset (sdiff_subset.trans hZU)
        ((hVsub.trans sdiff_subset).trans (hSZ.trans hZU)), ?_, ?_⟩
      · ext a
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (haS | (⟨haZ, _⟩ | haV))
          · exact hSZ haS
          · exact haZ
          · exact hSZ (mem_sdiff.mp (hVsub haV)).1
        · intro haZ
          by_cases haS : a ∈ S
          · exact Or.inl haS
          · exact Or.inr (Or.inl ⟨haZ, haS⟩)
      · rw [disjoint_left]
        intro a haT haU
        rcases mem_union.mp haU with haZS | haV
        · exact (mem_sdiff.mp haZS).2 (hTS haT)
        · exact (mem_sdiff.mp (hVsub haV)).2 haT
  rw [hbij, sum_image]
  swap
  · intro V₁ hV₁ V₂ hV₂ heq
    dsimp only at heq
    have hV₁' := mem_powerset.mp hV₁
    have hV₂' := mem_powerset.mp hV₂
    ext a
    constructor
    · intro ha₁
      have haU : a ∈ (Z \ S) ∪ V₂ := heq ▸ mem_union_right _ ha₁
      exact (mem_union.mp haU).resolve_left fun haZS =>
        disjoint_left.mp hdisj haZS (hV₁' ha₁)
    · intro ha₂
      have haU : a ∈ (Z \ S) ∪ V₁ := heq.symm ▸ mem_union_right _ ha₂
      exact (mem_union.mp haU).resolve_left fun haZS =>
        disjoint_left.mp hdisj haZS (hV₂' ha₂)
  rw [mul_sum]
  have hterm : ∀ V ∈ (S \ T).powerset,
      q ^ w * pBiasedWeight U q ((Z \ S) ∪ V) =
        pBiasedWeight U q Z * q ^ (w - #S) * (1 - q) ^ #T * pBiasedWeight (S \ T) q V := by
    intro V hV
    have hVsub := mem_powerset.mp hV
    have hdisjV : Disjoint (Z \ S) V := disjoint_of_subset_right hVsub hdisj
    have hcard_union : #((Z \ S) ∪ V) = #(Z \ S) + #V := card_union_of_disjoint hdisjV
    have hcard_ZS : #(Z \ S) = #Z - #S := card_sdiff_of_subset hSZ
    have hcard_ST : #(S \ T) = #S - #T := card_sdiff_of_subset hTS
    have hSZ_le : #S ≤ #Z := card_le_card hSZ
    have hZU_le : #Z ≤ #U := card_le_card hZU
    have hTS_le : #T ≤ #S := card_le_card hTS
    have hV_le : #V ≤ #S - #T := hcard_ST ▸ card_le_card hVsub
    have he1 : w + (#Z - #S + #V) = #Z + (w - #S) + #V := by omega
    have he2 : #U - (#Z - #S + #V) = (#U - #Z) + #T + (#S - #T - #V) := by omega
    unfold pBiasedWeight
    rw [hcard_union, hcard_ZS, hcard_ST, ← mul_assoc, ← pow_add, he1, he2,
      pow_add, pow_add, pow_add, pow_add]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_pBiasedWeight_eq_one, mul_one]
  have h1 : q ^ (w - #S) ≤ 1 := pow_le_one₀ hq0 hq1
  have h2 : (1 - q) ^ #T ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hwZ : 0 ≤ pBiasedWeight U q Z := pBiasedWeight_nonneg hq0 hq1
  have hprod : q ^ (w - #S) * (1 - q) ^ #T ≤ 1 := by
    calc q ^ (w - #S) * (1 - q) ^ #T ≤ 1 * 1 :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) #T) zero_le_one
      _ = 1 := one_mul 1
  calc pBiasedWeight U q Z * q ^ (w - #S) * (1 - q) ^ #T
      = pBiasedWeight U q Z * (q ^ (w - #S) * (1 - q) ^ #T) := by ring
    _ ≤ pBiasedWeight U q Z * 1 := mul_le_mul_of_nonneg_left hprod hwZ
    _ = pBiasedWeight U q Z := mul_one _

/-- **Single-step fragment double-counting lemma**: for an `r`-spread indexed family `(X, S)` of
subsets of `U` of size at most `w`, any deterministic selector `χ : Finset α → ι` picking an
index in `X` whose set lies in `Z` whenever one exists, and any `1 ≤ k`, the expected number of
indices `x ∈ X` whose residual fragment `S (χ (S x ∪ W)) \ W` has size at least `k` under a
`q`-biased random set `W ⊆ U` satisfies
`q ^ w * r ^ k * E_W[#{x ∈ X : k ≤ #(S (χ (S x ∪ W)) \ W)}] ≤ #X * 2 ^ w`. -/
theorem spreadDist_fragment_expected_le
    {U : Finset α} {X : Finset ι} {S : ι → Finset α} {w k : ℕ} {q r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr1 : 1 ≤ r) (hk : 1 ≤ k)
    (hSsub : ∀ x ∈ X, S x ⊆ U) (hw : ∀ x ∈ X, #(S x) ≤ w)
    (hsp : IsSpreadDist r X S)
    (χ : Finset α → ι)
    (hχ : ∀ Z ∈ U.powerset, (∃ x ∈ X, S x ⊆ Z) → χ Z ∈ X ∧ S (χ Z) ⊆ Z) :
    q ^ w * r ^ k *
        (∑ W ∈ U.powerset, pBiasedWeight U q W *
          (#(X.filter fun x => k ≤ #(S (χ (S x ∪ W)) \ W)) : ℝ)) ≤
      (#X : ℝ) * (2 : ℝ) ^ w := by
  classical
  -- Rewrite the LHS sum over `(W, x)` by grouping according to `Z = S x ∪ W`.
  have hreidx :
      ∑ W ∈ U.powerset, pBiasedWeight U q W *
          (#(X.filter fun x => k ≤ #(S (χ (S x ∪ W)) \ W)) : ℝ) =
        ∑ Z ∈ U.powerset,
          ∑ x ∈ X.filter (fun x => S x ⊆ Z),
            ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W)),
              pBiasedWeight U q W := by
    have hlhs :
        ∑ W ∈ U.powerset, pBiasedWeight U q W *
            (#(X.filter fun x => k ≤ #(S (χ (S x ∪ W)) \ W)) : ℝ) =
          ∑ x ∈ X, ∑ W ∈ U.powerset,
            if k ≤ #(S (χ (S x ∪ W)) \ W) then pBiasedWeight U q W else 0 := by
      have h1 : ∀ W ∈ U.powerset,
          pBiasedWeight U q W * (#(X.filter fun x => k ≤ #(S (χ (S x ∪ W)) \ W)) : ℝ) =
            ∑ x ∈ X, if k ≤ #(S (χ (S x ∪ W)) \ W) then pBiasedWeight U q W else 0 := by
        intro W _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rw [sum_congr rfl h1, sum_comm]
    rw [hlhs]
    calc (∑ x ∈ X, ∑ W ∈ U.powerset,
            if k ≤ #(S (χ (S x ∪ W)) \ W) then pBiasedWeight U q W else 0)
        = ∑ x ∈ X, ∑ W ∈ U.powerset, ∑ Z ∈ U.powerset,
            if S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W) then pBiasedWeight U q W else 0 := by
          refine sum_congr rfl fun x hx => sum_congr rfl fun W hW => ?_
          have hmemZ : S x ∪ W ∈ U.powerset :=
            mem_powerset.mpr (union_subset (hSsub x hx) (mem_powerset.mp hW))
          rw [sum_eq_single (S x ∪ W)]
          · simp
          · intro Z _ hne
            have hne' : S x ∪ W ≠ Z := hne.symm
            simp [hne']
          · intro hnot; exact absurd hmemZ hnot
      _ = ∑ Z ∈ U.powerset, ∑ x ∈ X, ∑ W ∈ U.powerset,
            if S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W) then pBiasedWeight U q W else 0 := by
          have h1 : ∑ x ∈ X, ∑ W ∈ U.powerset, ∑ Z ∈ U.powerset,
                (if S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W) then pBiasedWeight U q W else 0) =
              ∑ x ∈ X, ∑ Z ∈ U.powerset, ∑ W ∈ U.powerset,
                if S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W) then pBiasedWeight U q W else 0 :=
            sum_congr rfl fun _ _ => sum_comm
          rw [h1, sum_comm]
      _ = ∑ Z ∈ U.powerset, ∑ x ∈ X.filter (fun x => S x ⊆ Z),
            ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W)),
              pBiasedWeight U q W := by
          refine sum_congr rfl fun Z _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          by_cases hSZ : S x ⊆ Z
          · rw [ite_eq_left hSZ, sum_filter]
          · rw [ite_eq_right hSZ]
            refine sum_eq_zero fun W _ => ?_
            split_ifs with h
            · exact absurd (subset_union_left.trans h.1.le) hSZ
            · rfl
  rw [hreidx, mul_sum]
  -- Bound each `Z`-slice by `#X * 2 ^ w * pBiasedWeight U q Z`.
  have hZ_bound : ∀ Z ∈ U.powerset,
      q ^ w * r ^ k *
        (∑ x ∈ X.filter (fun x => S x ⊆ Z),
          ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W)),
            pBiasedWeight U q W) ≤
        (#X : ℝ) * (2 : ℝ) ^ w * pBiasedWeight U q Z := by
    intro Z hZ
    by_cases hex : ∃ x ∈ X, S x ⊆ Z
    · obtain ⟨hχX, hχZ⟩ := hχ Z hZ hex
      set Sstar := S (χ Z)
      have hSstar_w : #Sstar ≤ w := hw (χ Z) hχX
      have hinner :
          ∑ x ∈ X.filter (fun x => S x ⊆ Z),
            ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
              pBiasedWeight U q W ≤
          ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
            ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
              ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                pBiasedWeight U q W := by
        have hstep1 : ∀ x ∈ X.filter (fun x => S x ⊆ Z),
            ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
              pBiasedWeight U q W ≤
            ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
              if T ⊆ S x then
                ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                  pBiasedWeight U q W
              else 0 := by
          intro x _
          calc ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
                pBiasedWeight U q W
              ≤ ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
                  ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                    if T ⊆ S x ∧ Disjoint T W then pBiasedWeight U q W else 0 := by
                refine sum_le_sum fun W hW => ?_
                obtain ⟨_, hSW, hkW⟩ := mem_filter.mp hW
                set T₀ := Sstar \ W
                have hT₀_mem : T₀ ∈ Sstar.powerset.filter (fun T => k ≤ #T) :=
                  mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hkW⟩
                have hT₀_sub : T₀ ⊆ S x := by
                  intro a ha
                  obtain ⟨haS, haW⟩ := mem_sdiff.mp ha
                  have : a ∈ S x ∪ W := hSW.symm ▸ hχZ haS
                  exact (mem_union.mp this).resolve_right haW
                have hT₀_disj : Disjoint T₀ W := disjoint_sdiff_self_left
                have hle_single := single_le_sum (f := fun T =>
                    if T ⊆ S x ∧ Disjoint T W then pBiasedWeight U q W else 0)
                  (fun T _ => by
                    split_ifs
                    · exact pBiasedWeight_nonneg hq0 hq1
                    · exact le_rfl)
                  hT₀_mem
                simpa [hT₀_sub, hT₀_disj] using hle_single
            _ = ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                  ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
                    if T ⊆ S x ∧ Disjoint T W then pBiasedWeight U q W else 0 := sum_comm
            _ ≤ ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                  if T ⊆ S x then
                    ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                      pBiasedWeight U q W
                  else 0 := by
                refine sum_le_sum fun T _ => ?_
                by_cases hTSx : T ⊆ S x
                · rw [ite_eq_left hTSx, sum_filter, sum_filter]
                  refine sum_le_sum fun W _ => ?_
                  split_ifs with h1 h2 h3
                  · exact le_rfl
                  · exact absurd ⟨h1.1, h2.2⟩ h3
                  · exact pBiasedWeight_nonneg hq0 hq1
                  · exact le_rfl
                  · exact pBiasedWeight_nonneg hq0 hq1
                  · exact le_rfl
                · rw [ite_eq_right hTSx]
                  have : ∀ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
                      (if T ⊆ S x ∧ Disjoint T W then pBiasedWeight U q W else 0) = 0 := by
                    intro W _; simp [hTSx]
                  rw [sum_congr rfl this, sum_const_zero]
        calc ∑ x ∈ X.filter (fun x => S x ⊆ Z),
              ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
                pBiasedWeight U q W
            ≤ ∑ x ∈ X.filter (fun x => S x ⊆ Z),
                ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                  if T ⊆ S x then
                    ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                      pBiasedWeight U q W
                  else 0 := sum_le_sum hstep1
          _ = ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                ∑ x ∈ X.filter (fun x => S x ⊆ Z),
                  if T ⊆ S x then
                    ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                      pBiasedWeight U q W
                  else 0 := sum_comm
          _ = ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
                  ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                    pBiasedWeight U q W := by
                refine sum_congr rfl fun T _ => ?_
                rw [← sum_filter, filter_filter]
                refine sum_congr ?_ fun _ _ => rfl
                ext x; simp only [mem_filter]; tauto
      have hqr_nn : 0 ≤ q ^ w * r ^ k := by positivity
      calc q ^ w * r ^ k *
              (∑ x ∈ X.filter (fun x => S x ⊆ Z),
                ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(Sstar \ W)),
                  pBiasedWeight U q W)
          ≤ q ^ w * r ^ k *
              (∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
                ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
                  ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                    pBiasedWeight U q W) := mul_le_mul_of_nonneg_left hinner hqr_nn
        _ = ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
              r ^ k * ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
                (q ^ w * ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                  pBiasedWeight U q W) := by
              rw [mul_sum]
              refine sum_congr rfl fun T _ => ?_
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun x _ => by ring
        _ ≤ ∑ T ∈ Sstar.powerset.filter (fun T => k ≤ #T),
              (#X : ℝ) * pBiasedWeight U q Z := by
              refine sum_le_sum fun T hT => ?_
              have hkT : k ≤ #T := (mem_filter.mp hT).2
              have hTne : T.Nonempty := card_pos.mp (by omega)
              have hinner_x :
                  ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
                    (q ^ w * ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                      pBiasedWeight U q W) ≤
                  (#(X.filter fun x => T ⊆ S x ∧ S x ⊆ Z) : ℝ) * pBiasedWeight U q Z := by
                calc ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
                      (q ^ w * ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                        pBiasedWeight U q W)
                    ≤ ∑ _x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z), pBiasedWeight U q Z := by
                      refine sum_le_sum fun x hx => ?_
                      obtain ⟨hxX, hTSx, hSxZ⟩ := mem_filter.mp hx
                      exact mul_sum_pBiasedWeight_union_eq_disjoint_le hq0 hq1
                        (mem_powerset.mp hZ) hSxZ hTSx (hw x hxX)
                  _ = (#(X.filter fun x => T ⊆ S x ∧ S x ⊆ Z) : ℝ) * pBiasedWeight U q Z := by
                      rw [sum_const, nsmul_eq_mul]
              have hrk_le : r ^ k ≤ r ^ #T := pow_le_pow_right₀ hr1 hkT
              have hcard_le : (#(X.filter fun x => T ⊆ S x ∧ S x ⊆ Z) : ℝ) ≤
                  #(X.filter fun x => T ⊆ S x) := by
                exact_mod_cast card_le_card (fun x hx => by
                  obtain ⟨hxX, hTSx, _⟩ := mem_filter.mp hx
                  exact mem_filter.mpr ⟨hxX, hTSx⟩)
              have hsp_T := hsp T hTne
              have hrk_nn : 0 ≤ r ^ k := by positivity
              have hwZ_nn : 0 ≤ pBiasedWeight U q Z := pBiasedWeight_nonneg hq0 hq1
              calc r ^ k * ∑ x ∈ X.filter (fun x => T ⊆ S x ∧ S x ⊆ Z),
                    (q ^ w * ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ Disjoint T W),
                      pBiasedWeight U q W)
                  ≤ r ^ k * ((#(X.filter fun x => T ⊆ S x ∧ S x ⊆ Z) : ℝ) * pBiasedWeight U q Z) :=
                    mul_le_mul_of_nonneg_left hinner_x hrk_nn
                _ = ((#(X.filter fun x => T ⊆ S x ∧ S x ⊆ Z) : ℝ) * r ^ k) *
                      pBiasedWeight U q Z := by
                    ring
                _ ≤ ((#(X.filter fun x => T ⊆ S x) : ℝ) * r ^ #T) * pBiasedWeight U q Z := by
                    refine mul_le_mul_of_nonneg_right ?_ hwZ_nn
                    exact mul_le_mul hcard_le hrk_le hrk_nn (Nat.cast_nonneg _)
                _ ≤ (#X : ℝ) * pBiasedWeight U q Z :=
                    mul_le_mul_of_nonneg_right hsp_T hwZ_nn
        _ = (#(Sstar.powerset.filter (fun T => k ≤ #T)) : ℝ) *
              ((#X : ℝ) * pBiasedWeight U q Z) := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ w * ((#X : ℝ) * pBiasedWeight U q Z) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (Nat.cast_nonneg _) (pBiasedWeight_nonneg hq0 hq1))
              have hcard_pow : #(Sstar.powerset.filter (fun T => k ≤ #T)) ≤ 2 ^ w := by
                calc #(Sstar.powerset.filter (fun T => k ≤ #T))
                    ≤ #Sstar.powerset := card_le_card (filter_subset _ _)
                  _ = 2 ^ #Sstar := card_powerset Sstar
                  _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSstar_w
              exact_mod_cast hcard_pow
        _ = (#X : ℝ) * (2 : ℝ) ^ w * pBiasedWeight U q Z := by ring
    · have hemp : X.filter (fun x => S x ⊆ Z) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx hSZ
        exact hex ⟨x, hx, hSZ⟩
      rw [hemp, sum_empty, mul_zero]
      exact mul_nonneg (by positivity) (pBiasedWeight_nonneg hq0 hq1)
  calc ∑ Z ∈ U.powerset,
          q ^ w * r ^ k *
            (∑ x ∈ X.filter (fun x => S x ⊆ Z),
              ∑ W ∈ U.powerset.filter (fun W => S x ∪ W = Z ∧ k ≤ #(S (χ Z) \ W)),
                pBiasedWeight U q W)
      ≤ ∑ Z ∈ U.powerset, (#X : ℝ) * (2 : ℝ) ^ w * pBiasedWeight U q Z := sum_le_sum hZ_bound
    _ = (#X : ℝ) * (2 : ℝ) ^ w * ∑ Z ∈ U.powerset, pBiasedWeight U q Z := (mul_sum _ _ _).symm
    _ = (#X : ℝ) * (2 : ℝ) ^ w := by rw [sum_pBiasedWeight_eq_one, mul_one]

end FragmentLemma

section SpreadLemma

/-! ### Adaptive width-reduction schedule and multi-round spread lemma -/

/-- One width-reduction step at resolution parameter `B`: drops `w` by `max 1 (w / B)`. -/
private def stepDown (B w : ℕ) : ℕ :=
  w - max 1 (w / B)

private theorem stepDown_lt {B w : ℕ} (hw : 1 ≤ w) : stepDown B w < w := by
  unfold stepDown
  have h1 : 1 ≤ max 1 (w / B) := le_max_left _ _
  omega

/-- Key exponent inequality for `stepDown`: setting `k = stepDown B w + 1`, we always have
`(w - k) * B ≤ w`. -/
private theorem sub_stepDown_succ_mul_le (B : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    (w - (stepDown B w + 1)) * B ≤ w := by
  unfold stepDown
  by_cases h : w / B = 0
  · have hm : max 1 (w / B) = 1 := by omega
    rw [hm]
    have : w - (w - 1 + 1) = 0 := by omega
    rw [this, zero_mul]
    exact Nat.zero_le w
  · have hm : max 1 (w / B) = w / B := Nat.max_eq_right (Nat.pos_of_ne_zero h)
    rw [hm]
    have hle : w / B ≤ w := Nat.div_le_self w B
    have hsub : w - (w - w / B + 1) ≤ w / B := by omega
    exact (Nat.mul_le_mul_right B hsub).trans (Nat.div_mul_le_self w B)

/-- Number of `stepDown` steps from `w` to `0`. -/
private def redSteps (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => 1 + redSteps B (stepDown B (w + 1))
termination_by w => w
decreasing_by exact stepDown_lt (Nat.succ_pos w)

/-- Sum of reciprocals `∑ 1 / w_j` along the `stepDown` orbit from `w` to `0`. -/
private noncomputable def redInvSum (B : ℕ) : ℕ → ℝ
  | 0 => 0
  | w + 1 => (1 : ℝ) / (w + 1 : ℕ) + redInvSum B (stepDown B (w + 1))
termination_by w => w
decreasing_by exact stepDown_lt (Nat.succ_pos w)

private theorem redInvSum_nonneg (B : ℕ) : ∀ w : ℕ, 0 ≤ redInvSum B w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    cases w with
    | zero => simp [redInvSum]
    | succ w =>
      rw [redInvSum]
      have h1 : 0 ≤ (1 : ℝ) / (w + 1 : ℕ) := by positivity
      have h2 := ih (stepDown B (w + 1)) (stepDown_lt (Nat.succ_pos w))
      linarith

/-- Harmonic envelope `H(B) = (∑_{i=1}^B 1/i) + 2`. -/
private noncomputable def harmonicEnv (B : ℕ) : ℝ :=
  (∑ i ∈ Icc 1 B, (1 : ℝ) / (i : ℝ)) + 2

private theorem two_le_harmonicEnv (B : ℕ) : (2 : ℝ) ≤ harmonicEnv B := by
  unfold harmonicEnv
  have hnn : 0 ≤ ∑ i ∈ Icc 1 B, (1 : ℝ) / (i : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  linarith

private theorem harmonicEnv_le_log_add_three {B : ℕ} (hB : 1 ≤ B) :
    harmonicEnv B ≤ Real.log (B : ℝ) + 3 := by
  unfold harmonicEnv
  suffices hsum : ∑ i ∈ Icc 1 B, (1 : ℝ) / (i : ℝ) ≤ Real.log (B : ℝ) + 1 by linarith
  induction B with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hprev := ih hm1
      have hsplit : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 2 ∉ Icc 1 (m + 1) := by simp
      rw [hsplit, sum_insert hnot]
      -- `1 / (m + 2) ≤ log(m + 2) - log(m + 1)` via `log((m+1)/(m+2)) ≤ (m+1)/(m+2) - 1`
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hle := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hle
        have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos2.ne']
          ring
        linarith
      linarith

/-- Telescoping bound: `redInvSum B w ≤ harmonicEnv B` uniformly for all `w` (`B ≥ 2`). -/
private theorem redInvSum_le_harmonicEnv {B : ℕ} (hB : 2 ≤ B) (w : ℕ) :
    redInvSum B w ≤ harmonicEnv B := by
  -- Prove the stronger telescoping invariant:
  -- `redInvSum B w ≤ if w ≤ B then ∑_{i=1}^w 1/i else (∑_{i=1}^B 1/i) + 2 - 2 B / w`.
  suffices hinv : ∀ u : ℕ, redInvSum B u ≤
      if u ≤ B then ∑ i ∈ Icc 1 u, (1 : ℝ) / (i : ℝ)
      else (∑ i ∈ Icc 1 B, (1 : ℝ) / (i : ℝ)) + 2 - 2 * (B : ℝ) / (u : ℝ) by
    have h := hinv w
    unfold harmonicEnv
    split_ifs at h with hle
    · have hsub : Icc 1 w ⊆ Icc 1 B := fun x hx => by
        simp only [mem_Icc] at hx ⊢; omega
      have hsum_le : ∑ i ∈ Icc 1 w, (1 : ℝ) / (i : ℝ) ≤
          ∑ i ∈ Icc 1 B, (1 : ℝ) / (i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      linarith
    · have hnn : 0 ≤ 2 * (B : ℝ) / (w : ℝ) := by positivity
      linarith
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    cases u with
    | zero => simp [redInvSum]
    | succ m =>
      set w := m + 1
      have hw : 1 ≤ w := Nat.succ_pos m
      have hstep_lt : stepDown B w < w := stepDown_lt hw
      have hih := ih (stepDown B w) hstep_lt
      rw [redInvSum]
      by_cases hwB : w ≤ B
      · rw [ite_eq_left hwB]
        by_cases hltB : w < B
        · have hdiv0 : w / B = 0 := Nat.div_eq_of_lt hltB
          have hsd : stepDown B w = m := by unfold stepDown; simp [w, hdiv0]
          rw [hsd, ite_eq_left (by omega)] at hih
          rw [hsd]
          have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hnot : m + 1 ∉ Icc 1 m := by simp
          rw [hins, sum_insert hnot]
          linarith
        · have hweq : w = B := by omega
          have hdiv1 : w / B = 1 := by rw [hweq]; exact Nat.div_self (by omega)
          have hsd : stepDown B w = m := by unfold stepDown; simp [w, hdiv1]
          rw [hsd, ite_eq_left (by omega)] at hih
          rw [hsd]
          have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hnot : m + 1 ∉ Icc 1 m := by simp
          rw [hins, sum_insert hnot]
          linarith
      · rw [ite_eq_right hwB]
        have hgtB : B < w := by omega
        have hqpos : 1 ≤ w / B := Nat.div_pos hgtB.le (by omega)
        have hsd_eq : stepDown B w = w - w / B := by unfold stepDown; omega
        have hsd_ge_B : B ≤ stepDown B w := by
          rw [hsd_eq]
          have h2q : 2 * (w / B) ≤ w := by
            have := Nat.div_mul_le_self w B
            have : 2 * (w / B) ≤ (w / B) * B := by nlinarith
            omega
          by_cases h2B : 2 * B ≤ w
          · have : w / B ≤ w / 2 := Nat.div_le_div_left hB (by omega)
            omega
          · have hq1 : w / B = 1 := by
              have : w / B < 2 := Nat.div_lt_of_lt_mul (by omega)
              omega
            omega
        have hsd_pos : (0 : ℝ) < (stepDown B w : ℝ) := by
          exact_mod_cast (by omega : 0 < stepDown B w)
        have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        have hbound_sd :
            redInvSum B (stepDown B w) ≤
              (∑ i ∈ Icc 1 B, (1 : ℝ) / (i : ℝ)) + 2 - 2 * (B : ℝ) / (stepDown B w : ℝ) := by
          by_cases hsd_le : stepDown B w ≤ B
          · have hsd_eq_B : stepDown B w = B := by omega
            rw [ite_eq_left hsd_le, hsd_eq_B] at hih
            have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
            rw [hsd_eq_B, show 2 * (B : ℝ) / (B : ℝ) = 2 by field_simp [hBpos.ne']]
            linarith
          · rwa [ite_eq_right hsd_le] at hih
        -- Key telescoping step: `1 / w ≤ 2 B / stepDown B w - 2 B / w`
        have htel : (1 : ℝ) / (w : ℝ) ≤
            2 * (B : ℝ) / (stepDown B w : ℝ) - 2 * (B : ℝ) / (w : ℝ) := by
          have hsub_nat : w - stepDown B w = w / B := by
            rw [hsd_eq]
            have := Nat.div_le_self w B
            omega
          have h2B_ge : (w : ℝ) ≤ 2 * (B : ℝ) * ((w / B : ℕ) : ℝ) := by
            have hmod := Nat.div_add_mod w B
            have hlt_mod : w % B < B := Nat.mod_lt w (by omega)
            have hnat : w ≤ 2 * B * (w / B) := by nlinarith
            exact_mod_cast hnat
          have hsub_r : (w : ℝ) - (stepDown B w : ℝ) = ((w / B : ℕ) : ℝ) := by
            have hle : stepDown B w ≤ w := hstep_lt.le
            have : ((w - stepDown B w : ℕ) : ℝ) = ((w / B : ℕ) : ℝ) := by exact_mod_cast hsub_nat
            rwa [Nat.cast_sub hle] at this
          have hsd_lt_w : (stepDown B w : ℝ) ≤ (w : ℝ) := by exact_mod_cast hstep_lt.le
          have hdiff : 2 * (B : ℝ) / (stepDown B w : ℝ) - 2 * (B : ℝ) / (w : ℝ) =
              (2 * (B : ℝ) * ((w / B : ℕ) : ℝ)) / ((stepDown B w : ℝ) * (w : ℝ)) := by
            field_simp [hsd_pos.ne', hw_pos.ne']
            linarith [hsub_r]
          rw [hdiff, div_le_div_iff₀ hw_pos (mul_pos hsd_pos hw_pos)]
          nlinarith
        have hw_cast : ((m + 1 : ℕ) : ℝ) = (w : ℝ) := rfl
        rw [hw_cast]
        linarith

/-- Upper bound on the number of width-reduction steps: `redSteps B w ≤ B * (1 + 2 * log w)`
for all `1 ≤ w` and `2 ≤ B`. -/
private theorem redSteps_le {B : ℕ} (hB : 2 ≤ B) {w : ℕ} (hw : 1 ≤ w) :
    (redSteps B w : ℝ) ≤ (B : ℝ) + 2 * (B : ℝ) * Real.log (w : ℝ) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    cases w with
    | zero => omega
    | succ m =>
      set u := m + 1
      by_cases huB : u ≤ B
      · have hle_u : redSteps B u ≤ u := by
          have hgen : ∀ k : ℕ, redSteps B k ≤ k := by
            intro k
            induction k using Nat.strong_induction_on with
            | _ k ihk =>
              cases k with
              | zero => simp [redSteps]
              | succ j =>
                rw [redSteps]
                have h2 : stepDown B (j + 1) < j + 1 := stepDown_lt (w := j + 1) (by omega)
                have h1 := ihk (stepDown B (j + 1)) h2
                omega
          exact hgen u
        have hlog_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hw)
        have huB_r : (u : ℝ) ≤ (B : ℝ) := by exact_mod_cast huB
        have hsteps_r : (redSteps B u : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle_u
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
        nlinarith
      · have hgtB : B < u := by omega
        have hqpos : 1 ≤ u / B := Nat.div_pos hgtB.le (by omega)
        have hsd_eq : stepDown B u = u - u / B := by unfold stepDown; omega
        have hsd_pos_nat : 1 ≤ stepDown B u := by
          rw [hsd_eq]
          have hdiv_lt : u / B < u := Nat.div_lt_self (by omega) (by omega)
          omega
        have hih := ih (stepDown B u) (stepDown_lt (Nat.succ_pos m)) hsd_pos_nat
        rw [redSteps, Nat.cast_add, Nat.cast_one]
        have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
        have hsd_pos : (0 : ℝ) < (stepDown B u : ℝ) := by exact_mod_cast hsd_pos_nat
        have hlog_step : 1 ≤ 2 * (B : ℝ) * (Real.log (u : ℝ) - Real.log (stepDown B u : ℝ)) := by
          have hle := Real.log_le_sub_one_of_pos (div_pos hsd_pos hu_pos)
          rw [Real.log_div hsd_pos.ne' hu_pos.ne'] at hle
          have hsub_nat : u - stepDown B u = u / B := by
            rw [hsd_eq]; have := Nat.div_le_self u B; omega
          have hsub_r : (u : ℝ) - (stepDown B u : ℝ) = ((u / B : ℕ) : ℝ) := by
            have hle' : stepDown B u ≤ u := (stepDown_lt (Nat.succ_pos m)).le
            have : ((u - stepDown B u : ℕ) : ℝ) = ((u / B : ℕ) : ℝ) := by exact_mod_cast hsub_nat
            rwa [Nat.cast_sub hle'] at this
          have h2B_ge : (u : ℝ) ≤ 2 * (B : ℝ) * ((u / B : ℕ) : ℝ) := by
            have hmod := Nat.div_add_mod u B
            have hlt_mod : u % B < B := Nat.mod_lt u (by omega)
            have hnat : u ≤ 2 * B * (u / B) := by nlinarith
            exact_mod_cast hnat
          have hdiff : 1 - (stepDown B u : ℝ) / (u : ℝ) = ((u / B : ℕ) : ℝ) / (u : ℝ) := by
            field_simp [hu_pos.ne']; linarith [hsub_r]
          have hfrac : (1 : ℝ) ≤ 2 * (B : ℝ) * (((u / B : ℕ) : ℝ) / (u : ℝ)) := by
            rw [← mul_div_assoc, one_le_div hu_pos]
            exact h2B_ge
          nlinarith
        linarith

/-- Number of independent `q`-biased trials at width `w` to achieve failure probability
at most `2 ^ (-2 * D)`. -/
private def stageTrials (D w : ℕ) : ℕ :=
  (2 * D + w - 1) / w

private theorem mul_stageTrials_ge (D : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    2 * D ≤ w * stageTrials D w := by
  unfold stageTrials
  have hmod := Nat.div_add_mod (2 * D + w - 1) w
  have hlt : (2 * D + w - 1) % w < w := Nat.mod_lt _ (by omega)
  omega

private theorem stageTrials_le (D : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    (stageTrials D w : ℝ) ≤ 2 * (D : ℝ) / (w : ℝ) + 1 := by
  unfold stageTrials
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hdiv : ((2 * D + w - 1) / w) * w ≤ 2 * D + w - 1 := Nat.div_mul_le_self _ _
  have hcast : ((stageTrials D w : ℕ) : ℝ) * (w : ℝ) ≤ 2 * (D : ℝ) + (w : ℝ) := by
    have : ((2 * D + w - 1) / w) * w ≤ 2 * D + w := by omega
    exact_mod_cast this
  have : ((stageTrials D w : ℕ) : ℝ) * (w : ℝ) ≤ (2 * (D : ℝ) / (w : ℝ) + 1) * (w : ℝ) := by
    rw [add_mul, div_mul_cancel₀ _ hw_pos.ne', one_mul]
    exact hcast
  exact le_of_mul_le_mul_right this hw_pos

/-- Total number of `q`-biased trials across all stages from `w` down to `0`. -/
private def totalTrials (B D : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => stageTrials D (w + 1) + totalTrials B D (stepDown B (w + 1))
termination_by w => w
decreasing_by exact stepDown_lt (Nat.succ_pos w)

private theorem totalTrials_le (B D : ℕ) :
    ∀ w : ℕ, (totalTrials B D w : ℝ) ≤ 2 * (D : ℝ) * redInvSum B w + (redSteps B w : ℝ) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    cases w with
    | zero => simp [totalTrials, redInvSum, redSteps]
    | succ m =>
      rw [totalTrials, redInvSum, redSteps]
      push_cast
      have hih := ih (stepDown B (m + 1)) (stepDown_lt (Nat.succ_pos m))
      have hst := stageTrials_le D (Nat.succ_pos m)
      have hmul : 2 * (D : ℝ) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          2 * (D : ℝ) / ((m + 1 : ℕ) : ℝ) := by ring
      push_cast at hst hmul
      linarith

/-- Running spread retention factor `c(w) = 1 / 2 + redInvSum B w / (2 * harmonicEnv B)`. -/
private noncomputable def spreadFactor (B w : ℕ) : ℝ :=
  1 / 2 + redInvSum B w / (2 * harmonicEnv B)

private theorem spreadFactor_bounds {B : ℕ} (hB : 2 ≤ B) (w : ℕ) :
    1 / 2 ≤ spreadFactor B w ∧ spreadFactor B w ≤ 1 := by
  unfold spreadFactor
  have hH : (2 : ℝ) ≤ harmonicEnv B := two_le_harmonicEnv B
  have hnn : 0 ≤ redInvSum B w := redInvSum_nonneg B w
  have hle : redInvSum B w ≤ harmonicEnv B := redInvSum_le_harmonicEnv hB w
  constructor
  · have : 0 ≤ redInvSum B w / (2 * harmonicEnv B) := div_nonneg hnn (by linarith)
    linarith
  · have : redInvSum B w / (2 * harmonicEnv B) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

/-- Core multi-round induction: an `(spreadFactor B w * r)`-spread indexed family of `w`-bounded
subsets of `U` has avoidance probability at most `redSteps B w * (1 / 2) ^ (2 * D)` under
`totalTrials B D w` independent `q`-biased draws whenever `1 ≤ r ≤ 2 ^ B` and
`64 * harmonicEnv B ≤ q * r`. -/
private theorem spreadDist_unionBias_failProb_le
    {α : Type*} [DecidableEq α] (U : Finset α)
    {B D : ℕ} {q r : ℝ} (hB : 2 ≤ B) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hr1 : 1 ≤ r) (hrB : r ≤ (2 : ℝ) ^ B) (hqr : 64 * harmonicEnv B ≤ q * r) :
    ∀ (w : ℕ) {ι : Type*} (X : Finset ι) (S : ι → Finset α),
      X.Nonempty → (∀ x ∈ X, S x ⊆ U) → (∀ x ∈ X, #(S x) ≤ w) →
      IsSpreadDist (spreadFactor B w * r) X S →
      pBiasedFailProb U (unionBias q (totalTrials B D w)) (X.image S) ≤
        (redSteps B w : ℝ) * (1 / 2 : ℝ) ^ (2 * D) := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro ι X S hXne hSsub hw hsp
    cases w with
    | zero =>
      rcases hXne with ⟨x₀, hx₀⟩
      have h0 : S x₀ = ∅ := card_eq_zero.mp (Nat.le_zero.mp (hw x₀ hx₀))
      have h0mem : (∅ : Finset α) ∈ X.image S := mem_image.mpr ⟨x₀, hx₀, h0⟩
      rw [redSteps, Nat.cast_zero, zero_mul]
      unfold pBiasedFailProb pBiasedProb
      refine (sum_eq_zero fun W _ => ?_).le
      have hnot : ¬ ∀ A ∈ X.image S, ¬ A ⊆ W := fun h => h ∅ h0mem (empty_subset W)
      exact ite_eq_right hnot
    | succ m =>
      set w := m + 1
      have hw1 : 1 ≤ w := Nat.succ_pos m
      set w' := stepDown B w
      have hw'_lt : w' < w := stepDown_lt hw1
      set k := w' + 1
      set L := stageTrials D w
      set M' := totalTrials B D w'
      set H := harmonicEnv B
      have hH2 : (2 : ℝ) ≤ H := two_le_harmonicEnv B
      set αw : ℝ := 1 / (2 * H * (w : ℝ))
      have hαw_pos : 0 < αw := by dsimp [αw]; positivity
      have hαw_le : αw ≤ 1 / 4 := by
        dsimp [αw]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hw_r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
        nlinarith
      -- Canonical selector `χ Z` choosing `x* ∈ X` with `S x* ⊆ Z` whenever one exists.
      rcases hXne with ⟨x₀, hx₀⟩
      let χ : Finset α → ι := fun Z =>
        if h : ∃ x ∈ X, S x ⊆ Z then h.choose else x₀
      have hχ : ∀ Z ∈ U.powerset, (∃ x ∈ X, S x ⊆ Z) → χ Z ∈ X ∧ S (χ Z) ⊆ Z := by
        intro Z _ hex
        dsimp [χ]
        rw [dite_eq_left hex]
        exact hex.choose_spec
      let φ : Finset α → ι → Finset α := fun W x => S (χ (S x ∪ W)) \ W
      -- Predicate: `W₀` shrinks at least `(1 - αw)` of `X` to residual size `≤ w'`.
      let GoodOne : Finset α → Prop := fun W₀ =>
        (1 - αw) * (#X : ℝ) ≤ (#(X.filter fun x => #(φ W₀ x) ≤ w') : ℝ)
      let BadHead : Finset α → Prop := fun W => ∀ W₀ ∈ U.powerset, W₀ ⊆ W → ¬ GoodOne W₀
      have hBadDown : ∀ ⦃A B'⦄, A ⊆ B' → BadHead B' → BadHead A :=
        fun A B' hAB hB W₀ hW₀ hW₀A => hB W₀ hW₀ (hW₀A.trans hAB)
      -- Decompose `unionBias q (L + M')` into `W_head` (bias `unionBias q L`) and `W_tail`.
      have htot_eq : totalTrials B D w = L + M' := by
        rw [totalTrials]
      rw [htot_eq, unionBias_add]
      let avoidF : Finset α → ℝ := fun W => if ∀ A ∈ X.image S, ¬ A ⊆ W then 1 else 0
      have hfail_eq : pBiasedFailProb U
            (unionBias q L + unionBias q M' - unionBias q L * unionBias q M') (X.image S) =
          ∑ W₁ ∈ U.powerset, pBiasedWeight U (unionBias q L) W₁ *
            (∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂)) := by
        rw [sum_pBiasedWeight_union]
        unfold pBiasedFailProb pBiasedProb
        refine sum_congr rfl fun W _ => by simp [avoidF]
      rw [hfail_eq]
      have hL0 : 0 ≤ unionBias q L := unionBias_nonneg hq0.le hq1 L
      have hL1 : unionBias q L ≤ 1 := unionBias_le_one hq1 L
      have hM0 : 0 ≤ unionBias q M' := unionBias_nonneg hq0.le hq1 M'
      have hM1 : unionBias q M' ≤ 1 := unionBias_le_one hq1 M'
      -- Bound each `W₁`-slice: by the IH if `¬ BadHead W₁`, and by `1` if `BadHead W₁`.
      have hslice : ∀ W₁ ∈ U.powerset,
          ∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂) ≤
            (redSteps B w' : ℝ) * (1 / 2 : ℝ) ^ (2 * D) + if BadHead W₁ then (1 : ℝ) else 0 := by
        intro W₁ hW₁
        by_cases hbad : BadHead W₁
        · rw [ite_eq_left hbad]
          have hle1 :
              ∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂) ≤ 1 := by
            calc ∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂)
                ≤ ∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * 1 := by
                  refine sum_le_sum fun W₂ _ =>
                    mul_le_mul_of_nonneg_left ?_ (pBiasedWeight_nonneg hM0 hM1)
                  dsimp [avoidF]; split_ifs <;> norm_num
              _ = 1 := by simp [sum_pBiasedWeight_eq_one]
          have hnn : 0 ≤ (redSteps B w' : ℝ) * (1 / 2 : ℝ) ^ (2 * D) := by positivity
          linarith
        · rw [ite_eq_right hbad, add_zero]
          have hex_good : ∃ W₀ ∈ U.powerset, W₀ ⊆ W₁ ∧ GoodOne W₀ := by
            by_contra hno
            push Not at hno
            exact hbad hno
          rcases hex_good with ⟨W₀, hW₀U, hW₀W₁, hgood⟩
          set X' := X.filter fun x => #(φ W₀ x) ≤ w'
          have hX'ne : X'.Nonempty := by
            have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr ⟨x₀, hx₀⟩
            have hpos : (0 : ℝ) < (#X' : ℝ) := lt_of_lt_of_le (by nlinarith) hgood
            exact card_pos.mp (by exact_mod_cast hpos)
          have hφ_sub : ∀ x ∈ X, φ W₀ x ⊆ S x := by
            intro x hx
            have hZmem : S x ∪ W₀ ∈ U.powerset :=
              mem_powerset.mpr (union_subset (hSsub x hx) (mem_powerset.mp hW₀U))
            have hχ_sub : S (χ (S x ∪ W₀)) ⊆ S x ∪ W₀ := (hχ _ hZmem ⟨x, hx, subset_union_left⟩).2
            intro a ha
            obtain ⟨ha1, ha2⟩ := mem_sdiff.mp ha
            exact (mem_union.mp (hχ_sub ha1)).resolve_right ha2
          -- Spreadness of `(X', φ W₀)` at `spreadFactor B w' * r`.
          have hX'sp : IsSpreadDist (spreadFactor B w' * r) X' (φ W₀) := by
            have hφ_sp : IsSpreadDist (spreadFactor B w * r) X (φ W₀) := by
              intro T hT
              have hfilt : X.filter (fun x => T ⊆ φ W₀ x) ⊆ X.filter (fun x => T ⊆ S x) := by
                intro x hx
                obtain ⟨hxX, hTφ⟩ := mem_filter.mp hx
                exact mem_filter.mpr ⟨hxX, hTφ.trans (hφ_sub x hxX)⟩
              have hc : (#(X.filter fun x => T ⊆ φ W₀ x) : ℝ) ≤ #(X.filter fun x => T ⊆ S x) := by
                exact_mod_cast card_le_card hfilt
              have hr_nn : 0 ≤ (spreadFactor B w * r) ^ #T := by
                have := (spreadFactor_bounds hB w).1; positivity
              exact (mul_le_mul_of_nonneg_right hc hr_nn).trans (hsp T hT)
            have hc1 : 1 ≤ (1 - αw)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
            have hcard_inv : (#X : ℝ) ≤ (1 - αw)⁻¹ * (#X' : ℝ) := by
              rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
              linarith
            have hsp_sub := hφ_sp.of_subset
              (by have := (spreadFactor_bounds hB w).1; positivity)
              hc1 (filter_subset _ _) hcard_inv
            have hfac_le : spreadFactor B w' * r ≤ spreadFactor B w * r / (1 - αw)⁻¹ := by
              rw [div_inv_eq_mul]
              have hdiff : spreadFactor B w' = spreadFactor B w - αw := by
                unfold spreadFactor
                rw [redInvSum]
                have hw_eq : ((m + 1 : ℕ) : ℝ) = (w : ℝ) := rfl
                dsimp [w', H, αw]
                rw [add_div]
                have hdiv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) / (2 * harmonicEnv B) =
                    1 / (2 * harmonicEnv B * (w : ℝ)) := by
                  rw [hw_eq]; ring
                linarith
              have hsf_le1 : spreadFactor B w ≤ 1 := (spreadFactor_bounds hB w).2
              have hstep_fac : spreadFactor B w' ≤ spreadFactor B w * (1 - αw) := by
                rw [hdiff]
                nlinarith
              have hr_nn : 0 ≤ r := by linarith
              calc spreadFactor B w' * r ≤ (spreadFactor B w * (1 - αw)) * r :=
                    mul_le_mul_of_nonneg_right hstep_fac hr_nn
                _ = spreadFactor B w * r * (1 - αw) := by ring
            exact hsp_sub.mono (by have := (spreadFactor_bounds hB w').1; positivity) hfac_le
          have hIH := ih w' hw'_lt X' (φ W₀) hX'ne
            (fun x hx => (hφ_sub x (mem_filter.mp hx).1).trans (hSsub x (mem_filter.mp hx).1))
            (fun x hx => (mem_filter.mp hx).2) hX'sp
          -- Any `W₂` with `W₁ ∪ W₂` avoiding `X.image S` must avoid `X'.image (φ W₀)`.
          have hdom :
              ∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂) ≤
                pBiasedFailProb U (unionBias q M') (X'.image (φ W₀)) := by
            unfold pBiasedFailProb pBiasedProb
            refine sum_le_sum fun W₂ _ => ?_
            dsimp [avoidF]
            split_ifs with h12 h2
            · rw [mul_one]
            · exfalso
              apply h2
              intro B' hB' hB'W₂
              rcases mem_image.mp hB' with ⟨x, hxX', rfl⟩
              have hxX : x ∈ X := (mem_filter.mp hxX').1
              have hZmem : S x ∪ W₀ ∈ U.powerset :=
                mem_powerset.mpr (union_subset (hSsub x hxX) (mem_powerset.mp hW₀U))
              have hχ_mem : χ (S x ∪ W₀) ∈ X := (hχ _ hZmem ⟨x, hxX, subset_union_left⟩).1
              have hhit : S (χ (S x ∪ W₀)) ⊆ W₁ ∪ W₂ := by
                intro a ha
                by_cases haW₀ : a ∈ W₀
                · exact mem_union_left W₂ (hW₀W₁ haW₀)
                · exact mem_union_right W₁ (hB'W₂ (mem_sdiff.mpr ⟨ha, haW₀⟩))
              exact h12 (S (χ (S x ∪ W₀))) (mem_image.mpr ⟨_, hχ_mem, rfl⟩) hhit
            · rw [mul_zero]; exact pBiasedWeight_nonneg hM0 hM1
            · rw [mul_zero]
          exact hdom.trans hIH
      -- Sum `hslice` over `W₁ ∈ U.powerset`.
      have htotal_le :
          ∑ W₁ ∈ U.powerset, pBiasedWeight U (unionBias q L) W₁ *
            (∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂)) ≤
          (redSteps B w' : ℝ) * (1 / 2 : ℝ) ^ (2 * D) +
            pBiasedProb U (unionBias q L) BadHead := by
        calc ∑ W₁ ∈ U.powerset, pBiasedWeight U (unionBias q L) W₁ *
              (∑ W₂ ∈ U.powerset, pBiasedWeight U (unionBias q M') W₂ * avoidF (W₁ ∪ W₂))
            ≤ ∑ W₁ ∈ U.powerset, pBiasedWeight U (unionBias q L) W₁ *
                ((redSteps B w' : ℝ) * (1 / 2 : ℝ) ^ (2 * D) +
                  if BadHead W₁ then (1 : ℝ) else 0) :=
              sum_le_sum fun W₁ hW₁ =>
                mul_le_mul_of_nonneg_left (hslice W₁ hW₁) (pBiasedWeight_nonneg hL0 hL1)
          _ = (∑ W₁ ∈ U.powerset, pBiasedWeight U (unionBias q L) W₁) *
                ((redSteps B w' : ℝ) * (1 / 2 : ℝ) ^ (2 * D)) +
              ∑ W₁ ∈ U.powerset, if BadHead W₁ then pBiasedWeight U (unionBias q L) W₁ else 0 := by
              rw [sum_mul, ← sum_add_distrib]
              refine sum_congr rfl fun W₁ _ => ?_
              split_ifs <;> ring
          _ = (redSteps B w' : ℝ) * (1 / 2 : ℝ) ^ (2 * D) +
                pBiasedProb U (unionBias q L) BadHead := by
              rw [sum_pBiasedWeight_eq_one, one_mul]; rfl
      -- Bound `pBiasedProb U (unionBias q L) BadHead ≤ (pBiasedProb U q BadHead) ^ L`.
      have hbad_single : pBiasedProb U q BadHead ≤ (1 / 2 : ℝ) ^ w := by
        -- Every `W ∈ U.powerset` satisfying `BadHead W` satisfies `¬ GoodOne W`, hence
        -- `αw * #X < #(X.filter (k ≤ #(φ W ·)))`.
        have hmarkov : αw * (#X : ℝ) * pBiasedProb U q BadHead ≤
            ∑ W ∈ U.powerset, pBiasedWeight U q W *
              (#(X.filter fun x => k ≤ #(φ W x)) : ℝ) := by
          unfold pBiasedProb
          rw [mul_sum]
          refine sum_le_sum fun W hW => ?_
          by_cases hBW : BadHead W
          · rw [ite_eq_left hBW]
            have hnotG : ¬ GoodOne W := hBW W hW Subset.rfl
            have hlt : (#(X.filter fun x => #(φ W x) ≤ w') : ℝ) < (1 - αw) * (#X : ℝ) :=
              lt_of_not_ge hnotG
            have hpart : #(X.filter fun x => #(φ W x) ≤ w') +
                #(X.filter fun x => k ≤ #(φ W x)) = #X := by
              have h := card_filter_add_card_filter_not (s := X) (fun x => #(φ W x) ≤ w')
              have heq : X.filter (fun x => ¬ #(φ W x) ≤ w') =
                  X.filter (fun x => k ≤ #(φ W x)) := by
                ext x
                simp only [mem_filter]
                exact and_congr_right fun _ => by dsimp only [k]; omega
              rwa [heq] at h
            have hpart_r : (#(X.filter fun x => #(φ W x) ≤ w') : ℝ) +
                (#(X.filter fun x => k ≤ #(φ W x)) : ℝ) = (#X : ℝ) := by
              exact_mod_cast hpart
            have hbad_ge : αw * (#X : ℝ) ≤ (#(X.filter fun x => k ≤ #(φ W x)) : ℝ) := by linarith
            calc αw * (#X : ℝ) * pBiasedWeight U q W
                = pBiasedWeight U q W * (αw * (#X : ℝ)) := by ring
              _ ≤ pBiasedWeight U q W * (#(X.filter fun x => k ≤ #(φ W x)) : ℝ) :=
                  mul_le_mul_of_nonneg_left hbad_ge (pBiasedWeight_nonneg hq0.le hq1)
          · rw [ite_eq_right hBW, mul_zero]
            exact mul_nonneg (pBiasedWeight_nonneg hq0.le hq1) (Nat.cast_nonneg _)
        -- Apply the Fragment Lemma at spread `r' := spreadFactor B w * r`.
        set r' := spreadFactor B w * r
        have hsf_ge : 1 / 2 ≤ spreadFactor B w := (spreadFactor_bounds hB w).1
        have hsf_le : spreadFactor B w ≤ 1 := (spreadFactor_bounds hB w).2
        have hr'_ge : r / 2 ≤ r' := by dsimp [r']; nlinarith
        have hr'_le_r : r' ≤ r := by dsimp [r']; nlinarith
        have hr'_ge1 : 1 ≤ r' := by
          have hr_ge_128 : 128 ≤ r := by
            have h1 : 128 ≤ q * r := by linarith
            have h2 : q * r ≤ 1 * r := mul_le_mul_of_nonneg_right hq1 (by linarith)
            linarith
          linarith
        have hfrag := spreadDist_fragment_expected_le hq0.le hq1 hr'_ge1
          (Nat.succ_pos w') hSsub hw hsp χ hχ
        -- Bound `r' ^ (w - k) ≤ 2 ^ w` via `(w - k) * B ≤ w` and `r' ≤ 2 ^ B`.
        have hr'_pow_le : r' ^ (w - k) ≤ (2 : ℝ) ^ w := by
          have hexp : (w - k) * B ≤ w := sub_stepDown_succ_mul_le B hw1
          have hpowB : (r' ^ (w - k)) ^ B ≤ ((2 : ℝ) ^ w) ^ B := by
            calc (r' ^ (w - k)) ^ B = r' ^ ((w - k) * B) := (pow_mul _ _ _).symm
              _ ≤ r' ^ w := pow_le_pow_right₀ hr'_ge1 hexp
              _ ≤ ((2 : ℝ) ^ B) ^ w := pow_le_pow_left₀ (by linarith) (hr'_le_r.trans hrB) w
              _ = ((2 : ℝ) ^ w) ^ B := by rw [← pow_mul, ← pow_mul, mul_comm]
          by_contra hgt
          push Not at hgt
          have hltB : ((2 : ℝ) ^ w) ^ B < (r' ^ (w - k)) ^ B :=
            pow_lt_pow_left₀ hgt (by positivity) (by omega)
          linarith
        have hk_le_w : k ≤ w := by
          dsimp [k, w']; exact hw'_lt
        have hqr'_pow : q ^ w * r' ^ w = (q * r') ^ w := (mul_pow q r' w).symm
        have hE_bound : (q * r') ^ w *
            (∑ W ∈ U.powerset, pBiasedWeight U q W *
              (#(X.filter fun x => k ≤ #(φ W x)) : ℝ)) ≤ (#X : ℝ) * (4 : ℝ) ^ w := by
          have hr'_split : r' ^ w = r' ^ k * r' ^ (w - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_le_w]
          calc (q * r') ^ w *
                (∑ W ∈ U.powerset, pBiasedWeight U q W *
                  (#(X.filter fun x => k ≤ #(φ W x)) : ℝ))
              = r' ^ (w - k) * (q ^ w * r' ^ k *
                  ∑ W ∈ U.powerset, pBiasedWeight U q W *
                    (#(X.filter fun x => k ≤ #(φ W x)) : ℝ)) := by
                  rw [mul_pow, hr'_split]; ring
            _ ≤ (2 : ℝ) ^ w * ((#X : ℝ) * (2 : ℝ) ^ w) :=
                  mul_le_mul hr'_pow_le hfrag
                    (mul_nonneg (by positivity) (sum_nonneg fun W _ =>
                      mul_nonneg (pBiasedWeight_nonneg hq0.le hq1) (Nat.cast_nonneg _)))
                    (by positivity)
            _ = (#X : ℝ) * (4 : ℝ) ^ w := by
                  rw [show (4 : ℝ) ^ w = (2 : ℝ) ^ w * (2 : ℝ) ^ w by rw [← mul_pow]; norm_num]
                  ring
        -- Combine Markov and `hE_bound` using `q * r' ≥ 32 * H`.
        have hqr'_ge : 32 * H ≤ q * r' := by
          have : q * (r / 2) ≤ q * r' := mul_le_mul_of_nonneg_left hr'_ge hq0.le
          linarith
        have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr ⟨x₀, hx₀⟩
        have hcomb : (q * r') ^ w * (αw * (#X : ℝ) * pBiasedProb U q BadHead) ≤
            (#X : ℝ) * (4 : ℝ) ^ w :=
          (mul_le_mul_of_nonneg_left hmarkov (by positivity)).trans hE_bound
        -- Cancel `#X > 0` and verify `4 ^ w ≤ (q * r') ^ w * αw * (1 / 2) ^ w`.
        have hkey : (4 : ℝ) ^ w ≤ (q * r') ^ w * αw * (1 / 2 : ℝ) ^ w := by
          have h8_le : (16 * H) ^ w ≤ (q * r') ^ w * (1 / 2 : ℝ) ^ w := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by linarith) w
          have h2Hw : 2 * H * (w : ℝ) * (4 : ℝ) ^ w ≤ (16 * H) ^ w := by
            have hw_pow : (w : ℝ) ≤ (2 : ℝ) ^ w := by
              have hnat : w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
              exact_mod_cast hnat
            have hH_pow : H ≤ H ^ w := le_self_pow₀ (by linarith) (by omega)
            have h16 : (16 * H) ^ w = (2 : ℝ) ^ w * (2 : ℝ) ^ w * (4 : ℝ) ^ w * H ^ w := by
              rw [← mul_pow, ← mul_pow, ← mul_pow]
              norm_num
            rw [h16]
            have h2w : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
              have hnat : 2 ≤ 2 ^ w :=
                (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide) hw1
              exact_mod_cast hnat
            have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ w := by positivity
            have h1 : (2 : ℝ) * (w : ℝ) ≤ (2 : ℝ) ^ w * (2 : ℝ) ^ w :=
              mul_le_mul h2w hw_pow (Nat.cast_nonneg _) (by positivity)
            have h2 : (2 * (w : ℝ)) * (4 : ℝ) ^ w * H ≤
                ((2 : ℝ) ^ w * (2 : ℝ) ^ w) * (4 : ℝ) ^ w * H ^ w :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 h4nn) hH_pow (by positivity) (by positivity)
            linarith
          have hα_pos_den : (0 : ℝ) < 2 * H * (w : ℝ) := by positivity
          have hdiv_le : (4 : ℝ) ^ w ≤ (16 * H) ^ w * αw := by
            dsimp [αw]
            rw [mul_one_div, le_div_iff₀ hα_pos_den]
            linarith
          calc (4 : ℝ) ^ w ≤ (16 * H) ^ w * αw := hdiv_le
            _ ≤ ((q * r') ^ w * (1 / 2 : ℝ) ^ w) * αw := mul_le_mul_of_nonneg_right h8_le hαw_pos.le
            _ = (q * r') ^ w * αw * (1 / 2 : ℝ) ^ w := by ring
        have hpos_coeff : 0 < (q * r') ^ w * αw * (#X : ℝ) := by positivity
        refine le_of_mul_le_mul_left ?_ hpos_coeff
        calc (q * r') ^ w * αw * (#X : ℝ) * pBiasedProb U q BadHead
            = (q * r') ^ w * (αw * (#X : ℝ) * pBiasedProb U q BadHead) := by ring
          _ ≤ (#X : ℝ) * (4 : ℝ) ^ w := hcomb
          _ ≤ (#X : ℝ) * ((q * r') ^ w * αw * (1 / 2 : ℝ) ^ w) :=
              mul_le_mul_of_nonneg_left hkey hXpos.le
          _ = (q * r') ^ w * αw * (#X : ℝ) * (1 / 2 : ℝ) ^ w := by ring
      have hbad_L : pBiasedProb U (unionBias q L) BadHead ≤ (1 / 2 : ℝ) ^ (2 * D) := by
        have h1 := pBiasedProb_unionBias_le_pow U hq0.le hq1 BadHead hBadDown L
        have hprob_nn : 0 ≤ pBiasedProb U q BadHead := by
          unfold pBiasedProb
          exact sum_nonneg fun W _ => by
            split_ifs
            · exact pBiasedWeight_nonneg hq0.le hq1
            · exact le_rfl
        have h2 : (pBiasedProb U q BadHead) ^ L ≤ ((1 / 2 : ℝ) ^ w) ^ L :=
          pow_le_pow_left₀ hprob_nn hbad_single L
        have h3 : ((1 / 2 : ℝ) ^ w) ^ L ≤ (1 / 2 : ℝ) ^ (2 * D) := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mul_stageTrials_ge D hw1)
        exact (h1.trans h2).trans h3
      have hsteps_succ : (redSteps B w : ℝ) = (redSteps B w' : ℝ) + 1 := by
        rw [redSteps]; push_cast; ring
      rw [hsteps_succ]
      linarith

/-- Elementary bound `(Real.log x) ^ 2 ≤ 4 * x` for `1 ≤ x`. -/
private theorem sq_log_le_four_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 4 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  have hle := Real.log_le_sub_one_of_pos hs0
  rw [hlog_sq] at hle
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hsq := mul_self_le_mul_self hlog_nn hlog_le
  have hrhs : 2 * Real.sqrt x * (2 * Real.sqrt x) = 4 * (Real.sqrt x) ^ 2 := by ring
  rw [← sq, hrhs, Real.sq_sqrt hx0.le] at hsq
  exact hsq

/-- Self-referential log-squared absorption: for `1 ≤ K`, if
`256 * K * (Real.log (256 * K) + 5) ^ 2 ≤ r`, then `K * (Real.log (r + 2) + 5) ^ 2 ≤ r`. -/
private theorem mul_sq_log_le_of_ge {K r : ℝ} (hK : 1 ≤ K)
    (hr : 256 * K * (Real.log (256 * K) + 5) ^ 2 ≤ r) :
    K * (Real.log (r + 2) + 5) ^ 2 ≤ r := by
  have h256K_ge1 : (1 : ℝ) ≤ 256 * K := by linarith
  have h256K_pos : (0 : ℝ) < 256 * K := by linarith
  have hlogK_nn : 0 ≤ Real.log (256 * K) := Real.log_nonneg h256K_ge1
  have hsq_ge25 : (25 : ℝ) ≤ (Real.log (256 * K) + 5) ^ 2 := by nlinarith
  have hr_ge : 256 * K * 25 ≤ r := le_trans (mul_le_mul_of_nonneg_left hsq_ge25 h256K_pos.le) hr
  have hr_ge2 : (2 : ℝ) ≤ r := by linarith
  have hx_ge1 : (1 : ℝ) ≤ (r + 2) / (256 * K) := by
    rw [one_le_div h256K_pos]
    linarith
  set x := (r + 2) / (256 * K)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hlog_split : Real.log (r + 2) = Real.log (256 * K) + Real.log x := by
    have heq : 256 * K * x = r + 2 := by
      dsimp [x]
      field_simp [h256K_pos.ne']
    rw [← heq, Real.log_mul h256K_pos.ne' hx_pos.ne']
  have hsq_add : (Real.log (r + 2) + 5) ^ 2 ≤
      2 * (Real.log (256 * K) + 5) ^ 2 + 2 * (Real.log x) ^ 2 := by
    rw [hlog_split]
    nlinarith [sq_nonneg ((Real.log (256 * K) + 5) - Real.log x)]
  have hx_log : (Real.log x) ^ 2 ≤ 4 * x := sq_log_le_four_mul hx_ge1
  have hKx : 2 * K * (4 * x) ≤ r / 16 := by
    have h4x : 2 * K * (4 * x) = (r + 2) / 32 := by
      dsimp [x]
      field_simp [h256K_pos.ne']
      ring
    rw [h4x]
    linarith
  have hterm1 : 2 * K * (Real.log (256 * K) + 5) ^ 2 ≤ r / 128 := by linarith
  have hK_nn : 0 ≤ K := by linarith
  calc K * (Real.log (r + 2) + 5) ^ 2
      ≤ K * (2 * (Real.log (256 * K) + 5) ^ 2 + 2 * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_add hK_nn
    _ ≤ K * (2 * (Real.log (256 * K) + 5) ^ 2 + 2 * (4 * x)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK_nn
    _ = 2 * K * (Real.log (256 * K) + 5) ^ 2 + 2 * K * (4 * x) := by ring
    _ ≤ r / 128 + r / 16 := add_le_add hterm1 hKx
    _ ≤ r := by linarith

/-- Elementary lower bound `1 / 2 < Real.log 2`. -/
private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hm12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp12_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg] at hm12
  have hexp12_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hstrict : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hexp12_pos
    rw [mul_inv_cancel₀ hexp12_pos.ne'] at hmul
    linarith
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log hexp12_pos hexp12_lt

/-- Ceiling base-2 logarithm upper bound in terms of the natural logarithm. -/
private theorem clog_two_le_two_mul_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) + 1 := by
  by_cases hc : Nat.clog 2 k = 0
  · rw [hc, Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    linarith
  · have hc_pos : 1 ≤ Nat.clog 2 k := Nat.pos_of_ne_zero hc
    have hpow_lt : 2 ^ (Nat.clog 2 k - 1) < k := by
      by_contra hle
      push Not at hle
      have hc_le : Nat.clog 2 k ≤ Nat.clog 2 k - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    have hpow_lt_r : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by exact_mod_cast hpow_lt
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt_r
    rw [Real.log_pow] at hlog_lt
    have hhalf := half_lt_log_two
    have hsub_cast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hsub_cast] at hlog_lt
    have hnn : (0 : ℝ) ≤ (Nat.clog 2 k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Nat.clog 2 k : ℝ) := by exact_mod_cast hc_pos
      linarith
    nlinarith

/-- Explicit spread threshold sufficient for a `p`-biased random subset to hit a `w`-bounded
`r`-spread family with avoidance probability strictly below `ε`. -/
noncomputable def spreadThreshold (w : ℕ) (p ε : ℝ) : ℝ :=
  let A : ℝ := (Real.log (max ((w : ℝ) / ε) 1) + 5) / p
  (2 : ℝ) ^ 24 * A * (Real.log ((2 : ℝ) ^ 24 * A) + 5) ^ 2

theorem spreadThreshold_pos (w : ℕ) {p ε : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    0 < spreadThreshold w p ε := by
  unfold spreadThreshold
  have hlog_nn : 0 ≤ Real.log (max ((w : ℝ) / ε) 1) := Real.log_nonneg (le_max_right _ _)
  have hA : 5 ≤ (Real.log (max ((w : ℝ) / ε) 1) + 5) / p := by
    rw [le_div_iff₀ hp]; nlinarith
  have hlog2_nn : 0 ≤ Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / ε) 1) + 5) / p)) :=
    Real.log_nonneg (by linarith)
  positivity

theorem spreadThreshold_mono_w {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) {p ε : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    spreadThreshold w₁ p ε ≤ spreadThreshold w₂ p ε := by
  unfold spreadThreshold
  dsimp only
  have hmax : max ((w₁ : ℝ) / ε) 1 ≤ max ((w₂ : ℝ) / ε) 1 :=
    max_le_max (div_le_div_of_nonneg_right (Nat.cast_le.mpr hw) hε.le) le_rfl
  have hlog : Real.log (max ((w₁ : ℝ) / ε) 1) ≤ Real.log (max ((w₂ : ℝ) / ε) 1) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax
  have hA₁_ge : 5 ≤ (Real.log (max ((w₁ : ℝ) / ε) 1) + 5) / p := by
    have : 0 ≤ Real.log (max ((w₁ : ℝ) / ε) 1) := Real.log_nonneg (le_max_right _ _)
    rw [le_div_iff₀ hp]; nlinarith
  have hA_le : (Real.log (max ((w₁ : ℝ) / ε) 1) + 5) / p ≤
      (Real.log (max ((w₂ : ℝ) / ε) 1) + 5) / p :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hlogA₁ : 0 ≤ Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w₁ : ℝ) / ε) 1) + 5) / p)) :=
    Real.log_nonneg (by linarith)
  have hlogA_le : Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w₁ : ℝ) / ε) 1) + 5) / p)) ≤
      Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w₂ : ℝ) / ε) 1) + 5) / p)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq_le : (Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w₁ : ℝ) / ε) 1) + 5) / p)) + 5) ^ 2 ≤
      (Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w₂ : ℝ) / ε) 1) + 5) / p)) + 5) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact mul_le_mul (by linarith) hsq_le (by positivity) (by linarith)

theorem spreadThreshold_anti_eps (w : ℕ) {p ε₁ ε₂ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    spreadThreshold w p ε₂ ≤ spreadThreshold w p ε₁ := by
  unfold spreadThreshold
  dsimp only
  have hmax : max ((w : ℝ) / ε₂) 1 ≤ max ((w : ℝ) / ε₁) 1 :=
    max_le_max (div_le_div_of_nonneg_left (Nat.cast_nonneg w) hε₁ hε) le_rfl
  have hlog : Real.log (max ((w : ℝ) / ε₂) 1) ≤ Real.log (max ((w : ℝ) / ε₁) 1) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax
  have hA₂_ge : 5 ≤ (Real.log (max ((w : ℝ) / ε₂) 1) + 5) / p := by
    have : 0 ≤ Real.log (max ((w : ℝ) / ε₂) 1) := Real.log_nonneg (le_max_right _ _)
    rw [le_div_iff₀ hp]; nlinarith
  have hA_le : (Real.log (max ((w : ℝ) / ε₂) 1) + 5) / p ≤
      (Real.log (max ((w : ℝ) / ε₁) 1) + 5) / p :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hlogA₂ : 0 ≤ Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / ε₂) 1) + 5) / p)) :=
    Real.log_nonneg (by linarith)
  have hlogA_le : Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / ε₂) 1) + 5) / p)) ≤
      Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / ε₁) 1) + 5) / p)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq_le : (Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / ε₂) 1) + 5) / p)) + 5) ^ 2 ≤
      (Real.log ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / ε₁) 1) + 5) / p)) + 5) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact mul_le_mul (by linarith) hsq_le (by positivity) (by linarith)

/-- Parameter arithmetic for the spread lemma: given `1 ≤ w`, `0 < p ≤ 1`, `0 < ε ≤ 1`, and
`spreadThreshold w p ε ≤ r`, there exist schedule parameters `B, D` and single-trial bias `q`
satisfying all hypotheses of `spreadDist_unionBias_failProb_le`. -/
private theorem exists_spread_schedule {w : ℕ} {p ε r : ℝ}
    (hw1 : 1 ≤ w) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : spreadThreshold w p ε ≤ r) :
    ∃ (B D : ℕ) (q : ℝ),
      2 ≤ B ∧ 0 < q ∧ q ≤ 1 ∧ 1 ≤ r ∧ r ≤ (2 : ℝ) ^ B ∧
      64 * harmonicEnv B ≤ q * r ∧
      unionBias q (totalTrials B D w) ≤ p ∧
      (redSteps B w : ℝ) * (1 / 2 : ℝ) ^ (2 * D) < ε := by
  set L : ℝ := Real.log (max ((w : ℝ) / ε) 1) + 5
  set A : ℝ := L / p
  set K : ℝ := (2 : ℝ) ^ 16 * A
  have hlog_nn : 0 ≤ Real.log (max ((w : ℝ) / ε) 1) := Real.log_nonneg (le_max_right _ _)
  have hL5 : 5 ≤ L := by dsimp [L]; linarith
  have hA5 : 5 ≤ A := by
    dsimp [A]
    rw [le_div_iff₀ hp0]
    nlinarith
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hr_K : 256 * K * (Real.log (256 * K) + 5) ^ 2 ≤ r := by
    have h256K : 256 * K = (2 : ℝ) ^ 24 * A := by dsimp [K]; ring
    rw [h256K]
    exact hr
  have hK_abs : K * (Real.log (r + 2) + 5) ^ 2 ≤ r := mul_sq_log_le_of_ge hK1 hr_K
  have hlog256_nn : 0 ≤ Real.log (256 * K) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r := by
    have : 256 * K * 25 ≤ r :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) hr_K
    linarith
  set B : ℕ := Nat.clog 2 (Nat.ceil r) + 2
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB_r1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le zero_lt_one hB_r1
  have hrB : r ≤ (2 : ℝ) ^ B := by
    have h1 : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
    have h2 : Nat.ceil r ≤ 2 ^ Nat.clog 2 (Nat.ceil r) := Nat.le_pow_clog (by decide) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil r) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    exact h1.trans (by exact_mod_cast h2.trans h3)
  have hB_le : (B : ℝ) ≤ 2 * (Real.log (r + 2) + 5) := by
    have hceil_pos : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr fun h => by
      have := Nat.le_ceil r; rw [h, Nat.cast_zero] at this; linarith
    have hclog := clog_two_le_two_mul_log_add_one hceil_pos
    have hceil_lt : (Nat.ceil r : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
    have hlog_ceil : Real.log (Nat.ceil r : ℝ) ≤ Real.log (r + 2) :=
      Real.log_le_log (by exact_mod_cast hceil_pos) (by linarith)
    have hB_cast : (B : ℝ) = (Nat.clog 2 (Nat.ceil r) : ℝ) + 2 := by dsimp [B]; push_cast; rfl
    linarith
  have hsqrtB_ge1 : 1 ≤ Real.sqrt (B : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hB_pos.le]; norm_num; exact hB1
  have hsqrtB_leB : Real.sqrt (B : ℝ) ≤ (B : ℝ) := by
    have hsq : (Real.sqrt (B : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hB_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (B : ℝ)]
  have hlogB_le : Real.log (B : ℝ) ≤ 2 * Real.sqrt (B : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hB_pos)
    rw [Real.log_sqrt hB_pos.le] at h
    linarith
  have hH_le : harmonicEnv B ≤ 5 * Real.sqrt (B : ℝ) := by
    linarith [harmonicEnv_le_log_add_three hB1]
  have hlogw_le_L : Real.log (w : ℝ) ≤ L := by
    have hw_le : (w : ℝ) ≤ max ((w : ℝ) / ε) 1 := by
      refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ hε]
      exact mul_le_of_le_one_right (Nat.cast_nonneg w) hε1
    have h1 := Real.log_le_log (by exact_mod_cast hw1) hw_le
    dsimp [L]; linarith
  have hred_le_BL : (redSteps B w : ℝ) ≤ 3 * (B : ℝ) * L := by
    have h1 := redSteps_le hB2 hw1
    have h2 : 2 * (B : ℝ) * Real.log (w : ℝ) ≤ 2 * (B : ℝ) * L :=
      mul_le_mul_of_nonneg_left hlogw_le_L (by positivity)
    have h3 : (B : ℝ) ≤ (B : ℝ) * L := le_mul_of_one_le_right hB_pos.le (by linarith)
    linarith
  have hred_le_Bw : (redSteps B w : ℝ) ≤ 3 * (B : ℝ) * (w : ℝ) := by
    have h1 := redSteps_le hB2 hw1
    have hlogw_w : Real.log (w : ℝ) ≤ (w : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by exact_mod_cast hw1)
    have h2 : 2 * (B : ℝ) * Real.log (w : ℝ) ≤ 2 * (B : ℝ) * ((w : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlogw_w (by positivity)
    have h3 : (B : ℝ) ≤ (B : ℝ) * (w : ℝ) :=
      le_mul_of_one_le_right hB_pos.le (by exact_mod_cast hw1)
    linarith
  set D : ℕ := Nat.ceil (Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2) + 1
  have hD_ge1 : 1 ≤ D := by omega
  have hD_fail : (redSteps B w : ℝ) * (1 / 2 : ℝ) ^ (2 * D) < ε := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil_ge : Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2 ≤ (D : ℝ) - 1 := by
      have h := Nat.le_ceil (Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2)
      have hDcast : (D : ℝ) =
          (Nat.ceil (Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2) : ℝ) + 1 := by
        dsimp [D]; push_cast; rfl
      linarith
    have hlog_le : Real.log (max ((redSteps B w : ℝ) / ε) 1) ≤ ((D - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_sub hD_ge1, Nat.cast_one]
      exact (div_le_iff₀ hlog2_pos).mp hceil_ge
    rw [← Real.log_pow] at hlog_le
    have hpow_ge : max ((redSteps B w : ℝ) / ε) 1 ≤ (2 : ℝ) ^ (D - 1) := by
      by_contra hlt
      push Not at hlt
      exact not_le_of_gt (Real.log_lt_log (by positivity) hlt) hlog_le
    have hdiv_le : (redSteps B w : ℝ) / ε ≤ (2 : ℝ) ^ (D - 1) := (le_max_left _ _).trans hpow_ge
    have h2D_ge : 2 * (2 : ℝ) ^ (D - 1) ≤ (2 : ℝ) ^ (2 * D) := by
      have hexp : (D - 1) + 1 ≤ 2 * D := by omega
      have h1 : 2 * (2 : ℝ) ^ (D - 1) = (2 : ℝ) ^ ((D - 1) + 1) := by rw [pow_succ]; ring
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have hred_le_half : (redSteps B w : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (2 * D) := by
      have hmul := (div_le_iff₀ hε).mp hdiv_le
      have h2 := mul_le_mul_of_nonneg_left h2D_ge (by positivity : (0 : ℝ) ≤ ε / 2)
      linarith
    have hpow_inv : (1 / 2 : ℝ) ^ (2 * D) * (2 : ℝ) ^ (2 * D) = 1 := by
      rw [← mul_pow]; norm_num
    have hle_half : (redSteps B w : ℝ) * (1 / 2 : ℝ) ^ (2 * D) ≤ ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hred_le_half
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (2 * D))
      calc (redSteps B w : ℝ) * (1 / 2 : ℝ) ^ (2 * D)
          ≤ (ε / 2) * (2 : ℝ) ^ (2 * D) * (1 / 2 : ℝ) ^ (2 * D) := h1
        _ = (ε / 2) * ((1 / 2 : ℝ) ^ (2 * D) * (2 : ℝ) ^ (2 * D)) := by ring
        _ = ε / 2 := by rw [hpow_inv, mul_one]
    linarith
  have hD_le : (D : ℝ) ≤ 2 * (Real.log (B : ℝ) + L) + 2 := by
    have hmax_le : max ((redSteps B w : ℝ) / ε) 1 ≤ 3 * (B : ℝ) * max ((w : ℝ) / ε) 1 := by
      refine max_le ?_ ?_
      · calc (redSteps B w : ℝ) / ε
            ≤ (3 * (B : ℝ) * (w : ℝ)) / ε := div_le_div_of_nonneg_right hred_le_Bw hε.le
          _ = 3 * (B : ℝ) * ((w : ℝ) / ε) := by ring
          _ ≤ 3 * (B : ℝ) * max ((w : ℝ) / ε) 1 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · exact one_le_mul_of_one_le_of_one_le (by linarith) (le_max_right _ _)
    have hlog_max : Real.log (max ((redSteps B w : ℝ) / ε) 1) ≤ Real.log (B : ℝ) + L := by
      have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
      have h3B_pos : (0 : ℝ) < 3 * (B : ℝ) := by positivity
      have hm_pos : (0 : ℝ) < max ((w : ℝ) / ε) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Real.log_mul h3B_pos.ne' hm_pos.ne', Real.log_mul (by norm_num) hB_pos.ne'] at h1
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      dsimp [L]
      linarith
    have hlog_max_nn : 0 ≤ Real.log (max ((redSteps B w : ℝ) / ε) 1) :=
      Real.log_nonneg (le_max_right _ _)
    have hdiv_le : Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2 ≤
        2 * (Real.log (B : ℝ) + L) := by
      have hhalf := half_lt_log_two
      rw [div_le_iff₀ (by linarith)]
      have h1 : Real.log (max ((redSteps B w : ℝ) / ε) 1) ≤
          2 * (Real.log (B : ℝ) + L) * (1 / 2) := by linarith
      have h2 : 2 * (Real.log (B : ℝ) + L) * (1 / 2) ≤
          2 * (Real.log (B : ℝ) + L) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hhalf.le (by
          have : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB_r1; linarith)
      exact h1.trans h2
    have hceil_lt := Nat.ceil_lt_add_one
      (a := Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2)
      (div_nonneg hlog_max_nn (by linarith [half_lt_log_two]))
    have hDcast : (D : ℝ) =
        (Nat.ceil (Real.log (max ((redSteps B w : ℝ) / ε) 1) / Real.log 2) : ℝ) + 1 := by
      dsimp [D]; push_cast; rfl
    linarith
  have htot_le : (totalTrials B D w : ℝ) + 1 ≤ 37 * (B : ℝ) * L := by
    have h1 := totalTrials_le B D w
    have h2 := redInvSum_le_harmonicEnv hB2 w
    have hH_nn : 0 ≤ harmonicEnv B := by linarith [two_le_harmonicEnv B]
    have h2D_le : 2 * (D : ℝ) ≤ 8 * Real.sqrt (B : ℝ) + 5 * L := by linarith
    have h40 : 40 * (B : ℝ) ≤ 8 * (B : ℝ) * L := by
      have := mul_le_mul_of_nonneg_left hL5 (by positivity : (0 : ℝ) ≤ 8 * (B : ℝ))
      linarith
    have h25 : 25 * L * Real.sqrt (B : ℝ) ≤ 25 * (B : ℝ) * L := by
      have := mul_le_mul_of_nonneg_left hsqrtB_leB (by positivity : (0 : ℝ) ≤ 25 * L)
      linarith
    have h2DH : 2 * (D : ℝ) * harmonicEnv B ≤ 33 * (B : ℝ) * L := by
      calc 2 * (D : ℝ) * harmonicEnv B
          ≤ (8 * Real.sqrt (B : ℝ) + 5 * L) * (5 * Real.sqrt (B : ℝ)) :=
            mul_le_mul h2D_le hH_le hH_nn (by positivity)
        _ = 40 * (Real.sqrt (B : ℝ)) ^ 2 + 25 * L * Real.sqrt (B : ℝ) := by ring
        _ = 40 * (B : ℝ) + 25 * L * Real.sqrt (B : ℝ) := by rw [Real.sq_sqrt hB_pos.le]
        _ ≤ 8 * (B : ℝ) * L + 25 * (B : ℝ) * L := add_le_add h40 h25
        _ = 33 * (B : ℝ) * L := by ring
    have hBL_ge1 : (1 : ℝ) ≤ (B : ℝ) * L := one_le_mul_of_one_le_of_one_le hB_r1 (by linarith)
    have h3 : 2 * (D : ℝ) * redInvSum B w ≤ 2 * (D : ℝ) * harmonicEnv B :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  set M : ℕ := totalTrials B D w
  set q : ℝ := p / ((M : ℝ) + 1)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hq0 : 0 < q := div_pos hp0 hM1_pos
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hM1_pos]
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hqr : 64 * harmonicEnv B ≤ q * r := by
    have hB2_le : (B : ℝ) ^ 2 ≤ 4 * (Real.log (r + 2) + 5) ^ 2 := by
      have hsq := mul_self_le_mul_self hB_pos.le hB_le
      linarith [show 2 * (Real.log (r + 2) + 5) * (2 * (Real.log (r + 2) + 5)) =
        4 * (Real.log (r + 2) + 5) ^ 2 by ring, sq (B : ℝ)]
    have hBsq : (B : ℝ) * Real.sqrt (B : ℝ) ≤ (B : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hsqrtB_leB hB_pos.le
    have hLHS : 64 * harmonicEnv B * ((M : ℝ) + 1) ≤
        47360 * L * (Real.log (r + 2) + 5) ^ 2 := by
      calc 64 * harmonicEnv B * ((M : ℝ) + 1)
          ≤ (64 * (5 * Real.sqrt (B : ℝ))) * (37 * (B : ℝ) * L) :=
            mul_le_mul (by linarith) htot_le hM1_pos.le (by positivity)
        _ = 11840 * ((B : ℝ) * Real.sqrt (B : ℝ)) * L := by ring
        _ ≤ 11840 * (B : ℝ) ^ 2 * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBsq (by norm_num)) (by positivity)
        _ ≤ 11840 * (4 * (Real.log (r + 2) + 5) ^ 2) * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB2_le (by norm_num)) (by positivity)
        _ = 47360 * L * (Real.log (r + 2) + 5) ^ 2 := by ring
    have hK_p : p * (K * (Real.log (r + 2) + 5) ^ 2) =
        (2 : ℝ) ^ 16 * L * (Real.log (r + 2) + 5) ^ 2 := by
      dsimp [K, A]
      field_simp [hp0.ne']
    have hmul_p := mul_le_mul_of_nonneg_left hK_abs hp0.le
    rw [hK_p] at hmul_p
    have hprod : 64 * harmonicEnv B * ((M : ℝ) + 1) ≤ p * r := by
      have hcoeff : (47360 : ℝ) * (L * (Real.log (r + 2) + 5) ^ 2) ≤
          (2 : ℝ) ^ 16 * (L * (Real.log (r + 2) + 5) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hLHS, hcoeff, hmul_p]
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ hM1_pos]
    linarith only [hprod]
  have hub_le_p : unionBias q M ≤ p := by
    have h1 := unionBias_le_mul hq0.le hq1 M
    have h2 : (M : ℝ) * q ≤ p := by
      dsimp [q]
      rw [mul_div_assoc', div_le_iff₀ hM1_pos]
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith only [mul_le_mul_of_nonneg_right (show (M : ℝ) ≤ (M : ℝ) + 1 by linarith) hp0.le]
    exact h1.trans h2
  exact ⟨B, D, q, hB2, hq0, hq1, hr1, hrB, hqr, hub_le_p, hD_fail⟩

/-- **The spread lemma (indexed / distributional form)**: if an indexed family `S : ι → Finset α`
over a nonempty finite set `X` consists of subsets of `U` of size at most `w` and is `r`-spread
with `spreadThreshold w p ε ≤ r`, then a `p`-biased random subset of `U` fails to contain any
`S x` with probability strictly less than `ε`. -/
theorem spreadDist_pBiased_satisfiable {ι α : Type*} [DecidableEq α]
    (U : Finset α) (X : Finset ι) (S : ι → Finset α) (w : ℕ) {p ε r : ℝ}
    (hXne : X.Nonempty) (hSsub : ∀ x ∈ X, S x ⊆ U) (hw : ∀ x ∈ X, #(S x) ≤ w)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hsp : IsSpreadDist r X S) (hr : spreadThreshold w p ε ≤ r) :
    pBiasedFailProb U p (X.image S) < ε := by
  classical
  by_cases hε1 : 1 < ε
  · exact lt_of_le_of_lt (pBiasedFailProb_le_one U hp0.le hp1 (X.image S)) hε1
  push Not at hε1
  by_cases hw0 : w = 0
  · subst hw0
    rcases hXne with ⟨x₀, hx₀⟩
    have h0 : S x₀ = ∅ := card_eq_zero.mp (Nat.le_zero.mp (hw x₀ hx₀))
    have h0mem : (∅ : Finset α) ∈ X.image S := mem_image.mpr ⟨x₀, hx₀, h0⟩
    have hzero : pBiasedFailProb U p (X.image S) = 0 := by
      unfold pBiasedFailProb pBiasedProb
      refine sum_eq_zero fun W _ => ?_
      have hnot : ¬ ∀ A ∈ X.image S, ¬ A ⊆ W := fun h => h ∅ h0mem (empty_subset W)
      exact ite_eq_right hnot
    rw [hzero]
    exact hε
  obtain ⟨B, D, q, hB2, hq0, hq1, hr1, hrB, hqr, hub_le_p, hD_fail⟩ :=
    exists_spread_schedule (Nat.pos_of_ne_zero hw0) hp0 hp1 hε hε1 hr
  have hsp_sf : IsSpreadDist (spreadFactor B w * r) X S :=
    hsp.mono (by have := (spreadFactor_bounds hB2 w).1; positivity)
      (by have := (spreadFactor_bounds hB2 w).2; nlinarith)
  have hfail_ub := spreadDist_unionBias_failProb_le U (D := D) hB2 hq0 hq1 hr1 hrB hqr
    w X S hXne hSsub hw hsp_sf
  have hmono := pBiasedFailProb_anti U
    (unionBias_nonneg hq0.le hq1 (totalTrials B D w)) hub_le_p hp1 (X.image S)
  exact lt_of_le_of_lt (hmono.trans hfail_ub) hD_fail

/-- **The spread lemma (plain set-family form)**: a nonempty `r`-spread family `F` of `w`-bounded
subsets of `U` with `spreadThreshold w p ε ≤ r` has `p`-biased avoidance probability strictly below
`ε`. -/
theorem isSpread_pBiased_satisfiable {α : Type*} [DecidableEq α]
    (U : Finset α) (F : Finset (Finset α)) (w : ℕ) {p ε r : ℝ}
    (hFne : F.Nonempty) (hFsub : ∀ A ∈ F, A ⊆ U) (hw : ∀ A ∈ F, #A ≤ w)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hsp : IsSpread r F) (hr : spreadThreshold w p ε ≤ r) :
    pBiasedFailProb U p F < ε := by
  have him : F.image id = F := image_id
  simpa only [him] using spreadDist_pBiased_satisfiable U F id w hFne hFsub hw hp0 hp1 hε hsp hr

end SpreadLemma

section RobustSunflower

variable {α : Type*} [DecidableEq α]

/-- Common intersection (core) of a family `G` of subsets of `U`. -/
def familyCore (U : Finset α) (G : Finset (Finset α)) : Finset α :=
  U.filter fun a => ∀ A ∈ G, a ∈ A

/-- Link of a family `F` at a subset `T`: `{A \ T | A ∈ F, T ⊆ A}`. -/
def familyLink (F : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  (F.filter (T ⊆ ·)).image (· \ T)

/-- A family `G` of subsets of `U` is a `κ`-*robust sunflower* when it contains at least two
distinct sets and its link over its common intersection `familyCore U G` has `(1/2)`-biased
avoidance probability strictly below `κ` on `U \ familyCore U G`. -/
def IsRobustSunflower (U : Finset α) (κ : ℝ) (G : Finset (Finset α)) : Prop :=
  2 ≤ #G ∧ (∀ A ∈ G, A ⊆ U) ∧
    pBiasedFailProb (U \ familyCore U G) (1 / 2) (familyLink G (familyCore U G)) < κ

/-- **Spread link extraction**: every nonempty family `F` of subsets of `U` has a subset `T ⊆ U`
whose subfamily `G = F.filter (T ⊆ ·)` satisfies `#F ≤ #G * r ^ #T`, has exact common intersection
`familyCore U G = T` (for `1 < r`), and whose link `familyLink F T` is `r`-spread. -/
theorem exists_spread_link (U : Finset α) (F : Finset (Finset α)) {r : ℝ}
    (hr : 1 < r) (hFne : F.Nonempty) (hFsub : ∀ A ∈ F, A ⊆ U) :
    ∃ T ⊆ U,
      (F.filter (T ⊆ ·)).Nonempty ∧
      familyCore U (F.filter (T ⊆ ·)) = T ∧
      (#F : ℝ) ≤ (#(F.filter (T ⊆ ·)) : ℝ) * r ^ #T ∧
      IsSpread r (familyLink F T) := by
  classical
  set C : Finset (Finset α) :=
    U.powerset.filter fun T => (#F : ℝ) ≤ (#(F.filter (T ⊆ ·)) : ℝ) * r ^ #T
  have hCne : C.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), ?_⟩⟩
    simp
  obtain ⟨T, hTC, hTmax⟩ := exists_max_image C Finset.card hCne
  obtain ⟨hTU_mem, hTcard⟩ := mem_filter.mp hTC
  have hTU : T ⊆ U := mem_powerset.mp hTU_mem
  set G := F.filter (T ⊆ ·)
  have hGne : G.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, card_empty, Nat.cast_zero, zero_mul] at hTcard
    have hFpos : (0 : ℝ) < (#F : ℝ) := by exact_mod_cast card_pos.mpr hFne
    linarith
  have hcore : familyCore U G = T := by
    apply Subset.antisymm
    · intro a ha
      obtain ⟨haU, haAll⟩ := mem_filter.mp ha
      by_contra haT
      set T' := insert a T
      have hT'U : T' ⊆ U := insert_subset haU hTU
      have hGsub : G ⊆ F.filter (T' ⊆ ·) := fun A hA => by
        obtain ⟨hAF, hTA⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨hAF, insert_subset (haAll A hA) hTA⟩
      have hcard' : (#F : ℝ) ≤ (#(F.filter (T' ⊆ ·)) : ℝ) * r ^ #T' := by
        have hle : (#G : ℝ) ≤ (#(F.filter (T' ⊆ ·)) : ℝ) := by exact_mod_cast card_le_card hGsub
        have hpow : r ^ #T' = r ^ #T * r := by
          rw [card_insert_of_notMem haT, pow_succ]
        rw [hpow]
        have hrT_nn : 0 ≤ r ^ #T := by positivity
        have h1 : (#F : ℝ) ≤ (#G : ℝ) * r ^ #T * r := by
          calc (#F : ℝ) ≤ (#F : ℝ) * r := by
                have hFnn : (0 : ℝ) ≤ (#F : ℝ) := Nat.cast_nonneg _
                nlinarith
            _ ≤ (#G : ℝ) * r ^ #T * r := mul_le_mul_of_nonneg_right hTcard (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hrT_nn (by linarith : 0 ≤ r))]
      have hT'C : T' ∈ C := mem_filter.mpr ⟨mem_powerset.mpr hT'U, hcard'⟩
      have hle_max := hTmax T' hT'C
      rw [card_insert_of_notMem haT] at hle_max
      omega
    · intro a haT
      exact mem_filter.mpr ⟨hTU haT, fun A hA => (mem_filter.mp hA).2 haT⟩
  have hsp : IsSpread r (familyLink F T) := by
    intro S hSne
    dsimp only [id_eq]
    by_cases hdisj : Disjoint S T
    · by_cases hSU : S ⊆ U
      · set T' := T ∪ S
        have hT'U : T' ⊆ U := union_subset hTU hSU
        have hT'gt : #T < #T' := by
          rw [card_union_of_disjoint hdisj.symm]
          have := card_pos.mpr hSne
          omega
        have hnotC : T' ∉ C := fun hmem => absurd (hTmax T' hmem) (not_le_of_gt hT'gt)
        have hlt : (#(F.filter (T' ⊆ ·)) : ℝ) * r ^ #T' < (#F : ℝ) := by
          by_contra hge
          push Not at hge
          exact hnotC (mem_filter.mpr ⟨mem_powerset.mpr hT'U, hge⟩)
        have hcard_link : #(familyLink F T) = #G := by
          refine card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq => ?_
          have hT1 : T ⊆ A₁ := (mem_filter.mp hA₁).2
          have hT2 : T ⊆ A₂ := (mem_filter.mp hA₂).2
          rw [← sdiff_union_of_subset hT1, ← sdiff_union_of_subset hT2, heq]
        have hcard_filt : #((familyLink F T).filter (S ⊆ ·)) ≤ #(F.filter (T' ⊆ ·)) := by
          have hsub : (familyLink F T).filter (S ⊆ ·) ⊆ (F.filter (T' ⊆ ·)).image (· \ T) := by
            intro B hB
            obtain ⟨hBL, hSB⟩ := mem_filter.mp hB
            obtain ⟨A, hAG, rfl⟩ := mem_image.mp hBL
            obtain ⟨hAF, hTA⟩ := mem_filter.mp hAG
            exact mem_image.mpr
              ⟨A, mem_filter.mpr ⟨hAF, union_subset hTA (hSB.trans sdiff_subset)⟩, rfl⟩
          exact (card_le_card hsub).trans card_image_le
        have hr_pow : r ^ #T' = r ^ #T * r ^ #S := by
          rw [card_union_of_disjoint hdisj.symm, pow_add]
        have hrT_pos : 0 < r ^ #T := by positivity
        have hcast : (#((familyLink F T).filter (S ⊆ ·)) : ℝ) ≤ (#(F.filter (T' ⊆ ·)) : ℝ) := by
          exact_mod_cast hcard_filt
        have hstep : (#((familyLink F T).filter (S ⊆ ·)) : ℝ) * r ^ #S * r ^ #T ≤
            (#G : ℝ) * r ^ #T := by
          calc (#((familyLink F T).filter (S ⊆ ·)) : ℝ) * r ^ #S * r ^ #T
              ≤ (#(F.filter (T' ⊆ ·)) : ℝ) * r ^ #S * r ^ #T :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcast (by positivity)) hrT_pos.le
            _ = (#(F.filter (T' ⊆ ·)) : ℝ) * r ^ #T' := by rw [hr_pow]; ring
            _ ≤ (#F : ℝ) := hlt.le
            _ ≤ (#G : ℝ) * r ^ #T := hTcard
        rw [hcard_link]
        exact le_of_mul_le_mul_right hstep hrT_pos
      · have hemp : (familyLink F T).filter (S ⊆ ·) = ∅ := by
          rw [filter_eq_empty_iff]
          intro B hB hSB
          obtain ⟨A, hAG, rfl⟩ := mem_image.mp hB
          exact hSU (hSB.trans (sdiff_subset.trans (hFsub A (mem_filter.mp hAG).1)))
        rw [hemp, card_empty, Nat.cast_zero, zero_mul]
        exact Nat.cast_nonneg _
    · have hemp : (familyLink F T).filter (S ⊆ ·) = ∅ := by
        rw [filter_eq_empty_iff]
        intro B hB hSB
        obtain ⟨A, _, rfl⟩ := mem_image.mp hB
        exact hdisj (disjoint_of_subset_left hSB disjoint_sdiff_self_left)
      rw [hemp, card_empty, Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
  exact ⟨T, hTU, hGne, hcore, hTcard, hsp⟩

/-- **Robust sunflower lemma**: every family `F` of `w`-bounded subsets of `U` with
`(spreadThreshold w (1 / 2) κ) ^ w < #F` contains a `κ`-robust sunflower `G ⊆ F` (with at least
two sets). -/
theorem exists_isRobustSunflower (U : Finset α) (F : Finset (Finset α)) (w : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (hFsub : ∀ A ∈ F, A ⊆ U) (hw : ∀ A ∈ F, #A ≤ w)
    (hcard : (spreadThreshold w (1 / 2) κ) ^ w < (#F : ℝ)) :
    ∃ G ⊆ F, IsRobustSunflower U κ G := by
  set r := spreadThreshold w (1 / 2) κ
  have hr_gt1 : 1 < r := by
    dsimp [r, spreadThreshold]
    have hlog_nn : 0 ≤ Real.log (max ((w : ℝ) / κ) 1) := Real.log_nonneg (le_max_right _ _)
    have hA : 5 ≤ (Real.log (max ((w : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ) := by linarith
    have hlogA : 0 ≤ Real.log
        ((2 : ℝ) ^ 24 * ((Real.log (max ((w : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ))) :=
      Real.log_nonneg (by linarith)
    nlinarith
  have hFne : F.Nonempty := card_pos.mp (by
    have hpos : (0 : ℝ) < (#F : ℝ) := lt_of_le_of_lt (by positivity) hcard
    exact_mod_cast hpos)
  obtain ⟨T, hTU, hGne, hcore, hGcard, hLsp⟩ := exists_spread_link U F hr_gt1 hFne hFsub
  set G := F.filter (T ⊆ ·)
  have hGF : G ⊆ F := filter_subset _ _
  have hGsub : ∀ A ∈ G, A ⊆ U := fun A hA => hFsub A (hGF hA)
  have hG2 : 2 ≤ #G := by
    obtain ⟨A₀, hA₀⟩ := hGne
    have hTle : #T ≤ w := (card_le_card (mem_filter.mp hA₀).2).trans (hw A₀ (hGF hA₀))
    have hpow_le : r ^ #T ≤ r ^ w := pow_le_pow_right₀ hr_gt1.le hTle
    have h1lt : (1 : ℝ) < (#G : ℝ) := by
      have hrT_pos : 0 < r ^ #T := by positivity
      have : r ^ #T < (#G : ℝ) * r ^ #T := lt_of_le_of_lt hpow_le (lt_of_lt_of_le hcard hGcard)
      nlinarith
    have h1lt_nat : 1 < #G := by exact_mod_cast h1lt
    omega
  have hlink_eq : familyLink G T = familyLink F T := by
    unfold familyLink
    congr 1
    ext A
    simp only [G, mem_filter]
    tauto
  have hLne : (familyLink F T).Nonempty := by
    obtain ⟨A₀, hA₀⟩ := hGne
    exact ⟨A₀ \ T, mem_image.mpr ⟨A₀, hA₀, rfl⟩⟩
  have hLsub : ∀ B ∈ familyLink F T, B ⊆ U \ T := by
    intro B hB
    obtain ⟨A, hAG, rfl⟩ := mem_image.mp hB
    exact sdiff_subset_sdiff (hGsub A hAG) Subset.rfl
  have hLw : ∀ B ∈ familyLink F T, #B ≤ w := by
    intro B hB
    obtain ⟨A, hAG, rfl⟩ := mem_image.mp hB
    exact (card_le_card sdiff_subset).trans (hw A (hGF hAG))
  have hfail := isSpread_pBiased_satisfiable (U \ T) (familyLink F T) w
    hLne hLsub hLw (by norm_num) (by norm_num) hκ hLsp le_rfl
  refine ⟨G, hGF, hG2, hGsub, ?_⟩
  rwa [hcore, hlink_eq]

end RobustSunflower

section Examples

/-- Non-vacuity witness: the family of all singletons of `U` is `(#U)`-spread. -/
theorem isSpread_singletons {α : Type*} [DecidableEq α] (U : Finset α) :
    IsSpread (#U : ℝ) (U.image fun a => ({a} : Finset α)) := by
  intro T hT
  dsimp only [id_eq]
  by_cases hcard : #T = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    have hsub : (U.image fun b => ({b} : Finset α)).filter ({a} ⊆ ·) ⊆ {{a}} := by
      intro s hs
      obtain ⟨hsU, ha⟩ := mem_filter.mp hs
      obtain ⟨b, _, rfl⟩ := mem_image.mp hsU
      have hab : a = b := mem_singleton.mp (ha (mem_singleton_self a))
      subst hab
      exact mem_singleton_self _
    have h1 : (#((U.image fun b => ({b} : Finset α)).filter ({a} ⊆ ·)) : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hsub).trans (by simp)
    have h2 : #(U.image fun b => ({b} : Finset α)) = #U :=
      card_image_of_injective U singleton_injective
    rw [h2, card_singleton, pow_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) #U]
  · have hemp : (U.image fun b => ({b} : Finset α)).filter (T ⊆ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro s hs hTs
      obtain ⟨b, _, rfl⟩ := mem_image.mp hs
      have hle : #T ≤ 1 := (card_le_card hTs).trans (by simp)
      have hpos : 0 < #T := card_pos.mpr hT
      omega
    rw [hemp, card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _

end Examples

end Cslib
