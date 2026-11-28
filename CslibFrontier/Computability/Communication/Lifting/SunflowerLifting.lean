/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Lifting.Volume
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.DecisionTree.Certificate
public import CslibFrontier.Computability.DecisionTree.Parity
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Combinatorics.Sunflower.Spread
public import CslibFrontier.Foundations.Data.Finset.BigHalf
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.SmallBias.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.Janson
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-to-communication lifting with near-linear gadget size via spread families

This module develops query-to-communication lifting theorems for deterministic, real-valued, and
randomized communication protocols composed with the index gadget `Ind_m^n`, using spread-family
hitting bounds (`Cslib.spreadDist_pBiased_satisfiable`) and monotone pattern polarization
(`Cslib.card_filter_avoidsPatterns_le`).

## Main definitions

* `Cslib.Communication.Lifting.ptrSet`: block-respecting pointer set of a pointer vector on a
  coordinate subset.
* `Cslib.Communication.Lifting.deficiencyOn`: bit deficiency of Alice's pointer set on a set of
  free coordinates.
* `Cslib.Communication.Lifting.RealProtocol`: two-party real-valued comparison protocol trees,
  generalizing deterministic protocols (`RealProtocol.ofProtocol`).
* `Cslib.Communication.Lifting.nearLinearGadgetMin`: explicit near-linear gadget size threshold
  `Θ(n (log n) ^ 3)` sufficient for lifting.
* `Cslib.Communication.Lifting.IsNiceSearch`: width-bounded refutability for search problems.
* `Cslib.Communication.Lifting.ofRandomizedDecisionTree`: public-coin protocol simulation of a
  randomized decision tree.
* `Cslib.Communication.Lifting.PublicCoin.IsOneSidedFor`,
  `Cslib.Communication.Lifting.PrivateCoin.IsOneSidedFor`: one-sided error randomized protocols
  for lifted Boolean functions.

## Main results

* `Cslib.Communication.Lifting.isDense_iff_minEntropy`: exact equivalence between blockwise
  density `IsDense (2 ^ k)` and uniform marginal `PMF.minEntropy` bounds.
* `Cslib.Communication.Lifting.deficiencyOn_sdiff_le`: block-min-entropy deficiency drop under
  density-restoring conditioning.
* `Cslib.Communication.Lifting.exists_x_full_range_of_isDense`,
  `Cslib.Communication.Lifting.exists_x_d_full_range_of_isDense`: full-range and
  dimension-independent `d`-full-range lemmas via spread hitting bounds.
* `Cslib.Communication.Lifting.exists_goodPiece_of_sunflower`,
  `Cslib.Communication.Lifting.exists_goodPiece_graduated_of_sunflower`: good-piece extraction
  from density-restoring partitions.
* `Cslib.Communication.Lifting.exists_half_subrect_of_realSplit`,
  `Cslib.Communication.Lifting.exists_no_half_rect_three_by_three`: median half-subrectangle
  extraction for real comparison splits and its `3 × 3` sharpness witness.
* `Cslib.Communication.Lifting.exists_decisionTree_of_realProtocol_nearLinear`,
  `Cslib.Communication.Lifting.complexity_le_ecomplexityFun_lift_nearLinear`: near-linear gadget
  size lifting for real and deterministic protocols.
* `Cslib.Communication.Lifting.depth_mul_logb_le_of_sunflower`: polynomial gadget size
  logarithmic-factor lifting.
* `Cslib.Communication.Lifting.exists_decisionTree_of_nice_graduated`: dimension-independent
  graduated lifting for `W`-nice search problems.
* `Cslib.Communication.Lifting.publicCoin_ecomplexityFun_lift_le`,
  `Cslib.Communication.Lifting.complexity_le_publicCoin_zero_lift_nearLinear`,
  `Cslib.Communication.Lifting.certificateComplexityFor_le_of_oneSided_publicCoin_nearLinear`,
  `Cslib.Communication.Lifting.complexity_le_lasVegas_publicCoin_nearLinear`: randomized protocol
  simulation upper bounds and zero-error, one-sided, and Las Vegas near-linear lifting theorems.
* `Cslib.Communication.Lifting.ind_parityBias_le_of_isDense`: block-min-entropy Fourier
  parity-bias invariant on product rectangles.
* `Cslib.Communication.Lifting.full_range_fails_zeroBlockBob`,
  `Cslib.Communication.Lifting.parity_nearLinear_lifting`,
  `Cslib.Communication.Lifting.ind_one_parity_collapse`: concrete non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

namespace Cslib.Communication.Lifting

open Finset Probability BitString QueryComplexity
open scoped NNReal ENNReal

section BlockMinEntropy

variable {n m : ℕ}

/-- Real-valued probability mass of an outcome under a mapped uniform distribution on a nonempty
finite set. -/
private theorem toReal_map_uniformOfFinset {α β : Type*} [Finite α] [DecidableEq β]
    (X : Finset α) (hX : X.Nonempty) (f : α → β) (b : β) :
    (((PMF.uniformOfFinset X hX).map f) b).toReal =
      (#(X.filter fun x => f x = b) : ℝ) / (#X : ℝ) := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  trans ∑ x : α, if x ∈ X ∧ f x = b then ((#X : ℝ))⁻¹ else 0
  · refine sum_congr rfl fun x _ => ?_
    by_cases hfx : f x = b
    · have hbfx : b = f x := hfx.symm
      rw [ite_eq_left hbfx, PMF.uniformOfFinset_apply]
      by_cases hxX : x ∈ X
      · rw [ite_eq_left hxX, ite_eq_left ⟨hxX, hfx⟩, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · rw [ite_eq_right hxX, ite_eq_right (fun h => hxX h.1), ENNReal.toReal_zero]
    · have hbfx : b ≠ f x := Ne.symm hfx
      rw [ite_eq_right hbfx, ite_eq_right (fun h => hfx h.2), ENNReal.toReal_zero]
  · have hfilt : (univ.filter fun x : α => x ∈ X ∧ f x = b) = X.filter fun x => f x = b := by
      ext x; simp [mem_filter]
    rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Blockwise density equals marginal min-entropy**: a nonempty pointer set `X ⊆ [m]^n` is
`2 ^ k`-dense on `F` if and only if for every nonempty `I ⊆ F`, the projection of the uniform
distribution on `X` onto `I` has min-entropy at least `k * #I` bits. -/
theorem isDense_iff_minEntropy {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    (hX : X.Nonempty) (k : ℝ) :
    IsDense ((2 : ℝ) ^ k) F X ↔
      ∀ I ⊆ F, I.Nonempty →
        k * (#I : ℝ) ≤
          Probability.PMF.minEntropy
            ((PMF.uniformOfFinset X hX).map fun x (i : I) => x i) := by
  classical
  have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr hX
  have h2pow : ∀ I : Finset (Fin n),
      (2 : ℝ) ^ (-(k * (#I : ℝ))) = (((2 : ℝ) ^ k) ^ #I)⁻¹ := by
    intro I
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ k) #I,
      ← Real.rpow_mul (by norm_num)]
  constructor
  · intro hdense I hIF hIne
    rw [Probability.PMF.le_minEntropy_iff]
    intro β
    rw [toReal_map_uniformOfFinset, h2pow, div_le_iff₀ hXpos, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    rcases hX with ⟨x₀, _⟩
    let α : Fin n → Fin m := fun i => if hi : i ∈ I then β ⟨i, hi⟩ else x₀ i
    have hfilt : (X.filter fun x => (fun i : I => x i) = β) =
        X.filter fun x => ∀ i ∈ I, x i = α i := by
      ext x
      simp only [mem_filter, funext_iff, Subtype.forall, α]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [dite_eq_left hi]
    rw [hfilt]
    exact hdense I hIF hIne α
  · intro hmin I hIF hIne α
    have h1 := (Probability.PMF.le_minEntropy_iff _).mp (hmin I hIF hIne) (fun i : I => α i)
    rw [toReal_map_uniformOfFinset, h2pow, div_le_iff₀ hXpos, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)] at h1
    have hfilt : (X.filter fun x => (fun i : I => x i) = fun i : I => α i) =
        X.filter fun x => ∀ i ∈ I, x i = α i := by
      ext x
      simp only [mem_filter, funext_iff, Subtype.forall]
    rwa [hfilt] at h1

/-- The block-respecting pointer set `{(i, x i) | i ∈ U}` of `x : Fin n → Fin m` on `U`. -/
def ptrSet (U : Finset (Fin n)) (x : Fin n → Fin m) : Finset (Fin n × Fin m) :=
  U.image fun i => (i, x i)

theorem mem_ptrSet {U : Finset (Fin n)} {x : Fin n → Fin m} {p : Fin n × Fin m} :
    p ∈ ptrSet U x ↔ p.1 ∈ U ∧ x p.1 = p.2 := by
  simp only [ptrSet, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2⟩

theorem card_ptrSet (U : Finset (Fin n)) (x : Fin n → Fin m) :
    #(ptrSet U x) = #U :=
  card_image_of_injective U fun _ _ h => (Prod.mk.inj h).1

/-- Blockwise `r`-density of `X` on `U` implies distributional `r`-spreadness of the indexed
pointer-set family `x ↦ ptrSet U x` (without requiring `X` to be fixed outside `U`). -/
theorem isSpreadDist_ptrSet_of_isDense {r : ℝ} (hr : 0 ≤ r) {U : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (hdense : IsDense r U X) :
    IsSpreadDist r X (ptrSet U) := by
  classical
  intro T hT
  by_cases hex : ∃ x₀ ∈ X, T ⊆ ptrSet U x₀
  · rcases hex with ⟨x₀, _, hTx₀⟩
    set I : Finset (Fin n) := T.image Prod.fst
    have hIU : I ⊆ U := by
      intro i hi
      rcases mem_image.mp hi with ⟨p, hp, rfl⟩
      exact (mem_ptrSet.mp (hTx₀ hp)).1
    have hIne : I.Nonempty := hT.image Prod.fst
    have hIT : #I = #T := by
      refine card_image_of_injOn fun p hp q hq heq => ?_
      have hp' := (mem_ptrSet.mp (hTx₀ hp)).2
      have hq' := (mem_ptrSet.mp (hTx₀ hq)).2
      exact Prod.ext heq (by rw [← hp', ← hq', heq])
    have hsub : X.filter (fun x => T ⊆ ptrSet U x) ⊆ X.filter (fun x => ∀ i ∈ I, x i = x₀ i) := by
      intro x hx
      obtain ⟨hxX, hTx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxX, fun i hi => ?_⟩
      rcases mem_image.mp hi with ⟨p, hp, rfl⟩
      rw [(mem_ptrSet.mp (hTx hp)).2, (mem_ptrSet.mp (hTx₀ hp)).2]
    have hle : (#(X.filter fun x => T ⊆ ptrSet U x) : ℝ) ≤
        #(X.filter fun x => ∀ i ∈ I, x i = x₀ i) := by
      exact_mod_cast card_le_card hsub
    have h2 := hdense I hIU hIne x₀
    rw [hIT] at h2
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hr #T)).trans h2
  · have hemp : X.filter (fun x => T ⊆ ptrSet U x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx hTx
      exact hex ⟨x, hx, hTx⟩
    rw [hemp, card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _

/-- Bit deficiency `#F * log₂ m - log₂ #X` of Alice's pointer set `X` relative to `F`. -/
noncomputable def deficiencyOn (F : Finset (Fin n)) (X : Finset (Fin n → Fin m)) : ℝ :=
  (#F : ℝ) * Real.logb 2 (m : ℝ) - Real.logb 2 (#X : ℝ)

/-- A nonempty pointer set fixed outside `F` has nonnegative deficiency on `F`. -/
theorem deficiencyOn_nonneg_of_fixed {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty)
    (hfix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ F, x i = x' i) :
    0 ≤ deficiencyOn F X := by
  have hcard : #X ≤ m ^ #F := by
    have hfix' : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ Fᶜ, x i = x' i := fun x hx x' hx' i hi =>
      hfix x hx x' hx' i (mem_compl.mp hi)
    simpa only [compl_compl] using card_le_pow_of_fixed hfix'
  have hcard_r : (#X : ℝ) ≤ (m : ℝ) ^ #F := by exact_mod_cast hcard
  have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr hX
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hXpos hcard_r
  rw [Real.logb_pow] at hlog
  unfold deficiencyOn
  linarith

/-- **Block-min-entropy deficiency drop**: conditioning a nonempty set `X` onto a nonempty subset
`X'` with `#X ≤ c * #X' * r ^ #I` reduces deficiency on `F \ I` by at least
`#I * log₂ (m / r) - log₂ c`. -/
theorem deficiencyOn_sdiff_le {F I : Finset (Fin n)} {X X' : Finset (Fin n → Fin m)}
    {c r : ℝ} (hm : 1 ≤ m) (hc : 0 < c) (hr : 0 < r) (hIF : I ⊆ F)
    (hX : X.Nonempty) (hX' : X'.Nonempty) (hcard : (#X : ℝ) ≤ c * (#X' : ℝ) * r ^ #I) :
    deficiencyOn (F \ I) X' + (#I : ℝ) * Real.logb 2 ((m : ℝ) / r) ≤
      deficiencyOn F X + Real.logb 2 c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr hX
  have hX'pos : (0 : ℝ) < (#X' : ℝ) := by exact_mod_cast card_pos.mpr hX'
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hXpos hcard
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hc.ne' hX'pos.ne',
    Real.logb_pow] at hlog
  have hdiv : Real.logb 2 ((m : ℝ) / r) = Real.logb 2 (m : ℝ) - Real.logb 2 r :=
    Real.logb_div hm_pos.ne' hr.ne'
  have hsdiff : (#(F \ I) : ℝ) = (#F : ℝ) - (#I : ℝ) := by
    rw [card_sdiff_of_subset hIF, Nat.cast_sub (card_le_card hIF)]
  unfold deficiencyOn
  rw [hsdiff, hdiv]
  linarith

end BlockMinEntropy

section SunflowerFullRange

variable {n m : ℕ}

/-- Subset representation of Bob's input `y : Fin n → Fin m → Bool`. -/
private def onesOf (y : Fin n → Fin m → Bool) : Finset (Fin n × Fin m) :=
  univ.filter fun p => y p.1 p.2 = true

private theorem onesOf_injective : Function.Injective (onesOf (n := n) (m := m)) := by
  intro y₁ y₂ h
  funext i a
  have := congrArg (fun s => (i, a) ∈ s) h
  simp only [onesOf, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  cases hy₁ : y₁ i a <;> cases hy₂ : y₂ i a <;> simp_all

/-- **Monotone polarization to `(1/2)`-biased avoidance**: if every `(x, y) ∈ X × Y` disagrees
with a target assignment `β x` somewhere on `S x ⊆ Fin n × Fin m`, then `#Y` is bounded by the
`(1/2)`-biased avoidance probability of `X.image S` times `2 ^ (n * m)`. -/
theorem card_bob_le_pBiasedFailProb_mul_two_pow
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (S : (Fin n → Fin m) → Finset (Fin n × Fin m))
    (β : (Fin n → Fin m) → Fin n → Bool)
    (havoid : ∀ x ∈ X, ∀ y ∈ Y, ∃ p ∈ S x, y p.1 p.2 ≠ β x p.1) :
    (#Y : ℝ) ≤ pBiasedFailProb Finset.univ (1 / 2) (X.image S) * (2 : ℝ) ^ (n * m) := by
  classical
  have him : Y.image onesOf ⊆
      (univ : Finset (Finset (Fin n × Fin m))).filter
        (AvoidsPatterns X S fun x p => β x p.1) := by
    intro W hW
    rcases mem_image.mp hW with ⟨y, hy, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
    rcases havoid x hx y hy with ⟨p, hp, hne⟩
    refine ⟨p, hp, ?_⟩
    have hdec : decide (p ∈ onesOf y) = y p.1 p.2 := by
      simp only [onesOf, mem_filter, mem_univ, true_and]
      cases y p.1 p.2 <;> simp
    rwa [hdec]
  have hY_le : #Y ≤
      #((univ : Finset (Finset (Fin n × Fin m))).filter
        (AvoidsPatterns X S fun x p => β x p.1)) := by
    rw [← card_image_of_injective Y onesOf_injective]
    exact card_le_card him
  have hpol := card_filter_avoidsPatterns_le X S (fun x p => β x p.1)
  have hcard_univ : #(univ : Finset (Fin n × Fin m)) = n * m := by
    simp [Fintype.card_prod]
  have hprob := pBiasedFailProb_half_mul_two_pow (univ : Finset (Fin n × Fin m)) (X.image S)
  rw [hcard_univ] at hprob
  rw [hprob]
  refine Nat.cast_le.mpr ((hY_le.trans hpol).trans_eq ?_)
  congr 1
  ext W
  simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_univ,
    mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- **Sunflower full-range lemma**: if `X` is nonempty and `r₀`-dense on `U`, `Y` has density at
least `κ > 0`, and `spreadThreshold #U (1 / 2) κ ≤ r₀`, then some single `x ∈ X` realizes every
Boolean pattern on `U` across `Y`. -/
theorem exists_x_full_range_of_isDense {U : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} {r₀ κ : ℝ}
    (hX : X.Nonempty) (hdense : IsDense r₀ U X) (hκ : 0 < κ)
    (hY : κ * (2 : ℝ) ^ (n * m) ≤ (#Y : ℝ))
    (hr₀ : spreadThreshold #U (1 / 2) κ ≤ r₀) :
    ∃ x ∈ X, ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ U, ind x y i = β i := by
  classical
  have hr₀_pos : 0 < r₀ :=
    lt_of_lt_of_le (spreadThreshold_pos #U (by norm_num) (by norm_num)) hr₀
  by_contra hno
  push Not at hno
  choose! βbad hβbad using hno
  have havoid : ∀ x ∈ X, ∀ y ∈ Y, ∃ p ∈ ptrSet U x, y p.1 p.2 ≠ βbad x p.1 := by
    intro x hx y hy
    rcases hβbad x hx y hy with ⟨i, hiU, hne⟩
    exact ⟨(i, x i), mem_ptrSet.mpr ⟨hiU, rfl⟩, hne⟩
  have hY_ub := card_bob_le_pBiasedFailProb_mul_two_pow (ptrSet U) βbad havoid
  have hsp : IsSpreadDist r₀ X (ptrSet U) := isSpreadDist_ptrSet_of_isDense hr₀_pos.le hdense
  have hfail := spreadDist_pBiased_satisfiable (univ : Finset (Fin n × Fin m)) X (ptrSet U) #U
    hX (fun _ _ => subset_univ _) (fun x _ => (card_ptrSet U x).le)
    (by norm_num) (by norm_num) hκ hsp hr₀
  have hlt : (#Y : ℝ) < κ * (2 : ℝ) ^ (n * m) :=
    lt_of_le_of_lt hY_ub (mul_lt_mul_of_pos_right hfail (by positivity))
  linarith

/-- **Dimension-independent `d`-full-range lemma**: if `X` is nonempty and `r₀`-dense on `U`, `Y`
has density at least `κ > 0`, and `spreadThreshold d (1 / 2) κ ≤ r₀` (with zero dependence on the
ambient dimension `n`), then some single `x ∈ X` realizes every Boolean pattern on every subset
`S ⊆ U` of size at most `d` across `Y`. -/
theorem exists_x_d_full_range_of_isDense {U : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} {d : ℕ} {r₀ κ : ℝ}
    (hX : X.Nonempty) (hdense : IsDense r₀ U X) (hκ : 0 < κ)
    (hY : κ * (2 : ℝ) ^ (n * m) ≤ (#Y : ℝ))
    (hr₀ : spreadThreshold d (1 / 2) κ ≤ r₀) :
    ∃ x ∈ X, ∀ S ⊆ U, #S ≤ d → ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ S, ind x y i = β i := by
  classical
  have hr₀_pos : 0 < r₀ :=
    lt_of_lt_of_le (spreadThreshold_pos d (by norm_num) (by norm_num)) hr₀
  by_contra hno
  push Not at hno
  let Sbad : (Fin n → Fin m) → Finset (Fin n) := fun x =>
    if hx : x ∈ X then (hno x hx).choose else ∅
  let βbad : (Fin n → Fin m) → Fin n → Bool := fun x =>
    if hx : x ∈ X then ((hno x hx).choose_spec.2.2).choose else fun _ => false
  have hSbad_sub : ∀ x ∈ X, Sbad x ⊆ U := fun x hx => by
    dsimp [Sbad]; rw [dite_eq_left hx]; exact (hno x hx).choose_spec.1
  have hSbad_card : ∀ x ∈ X, #(Sbad x) ≤ d := fun x hx => by
    dsimp [Sbad]; rw [dite_eq_left hx]; exact (hno x hx).choose_spec.2.1
  have hbad_spec : ∀ x ∈ X, ∀ y ∈ Y, ∃ i ∈ Sbad x, ind x y i ≠ βbad x i := by
    intro x hx y hy
    dsimp [Sbad, βbad]
    rw [dite_eq_left hx, dite_eq_left hx]
    exact ((hno x hx).choose_spec.2.2).choose_spec y hy
  let Fset : (Fin n → Fin m) → Finset (Fin n × Fin m) := fun x => ptrSet (Sbad x) x
  have havoid : ∀ x ∈ X, ∀ y ∈ Y, ∃ p ∈ Fset x, y p.1 p.2 ≠ βbad x p.1 := by
    intro x hx y hy
    rcases hbad_spec x hx y hy with ⟨i, hiS, hne⟩
    exact ⟨(i, x i), mem_ptrSet.mpr ⟨hiS, rfl⟩, hne⟩
  have hY_ub := card_bob_le_pBiasedFailProb_mul_two_pow Fset βbad havoid
  have hsp_U : IsSpreadDist r₀ X (ptrSet U) := isSpreadDist_ptrSet_of_isDense hr₀_pos.le hdense
  have hsp_F : IsSpreadDist r₀ X Fset := by
    intro T hT
    have hsub : X.filter (fun x => T ⊆ Fset x) ⊆ X.filter (fun x => T ⊆ ptrSet U x) := by
      intro x hx
      obtain ⟨hxX, hTF⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxX, hTF.trans ?_⟩
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_ptrSet.mp hp
      exact mem_ptrSet.mpr ⟨hSbad_sub x hxX hp1, hp2⟩
    have hle : (#(X.filter fun x => T ⊆ Fset x) : ℝ) ≤ #(X.filter fun x => T ⊆ ptrSet U x) := by
      exact_mod_cast card_le_card hsub
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hr₀_pos.le #T)).trans (hsp_U T hT)
  have hfail := spreadDist_pBiased_satisfiable (univ : Finset (Fin n × Fin m)) X Fset d
    hX (fun _ _ => subset_univ _)
    (fun x hx => by dsimp [Fset]; rw [card_ptrSet]; exact hSbad_card x hx)
    (by norm_num) (by norm_num) hκ hsp_F hr₀
  have hlt : (#Y : ℝ) < κ * (2 : ℝ) ^ (n * m) :=
    lt_of_le_of_lt hY_ub (mul_lt_mul_of_pos_right hfail (by positivity))
  linarith

/-- Union cardinality bound for a list-indexed family of `Finset`s. -/
private theorem card_biUnion_toFinset_le_list {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Finset β) : ∀ L : List α,
      (#(L.toFinset.biUnion f) : ℝ) ≤ (L.map fun a => (#(f a) : ℝ)).sum
  | [] => by simp
  | a :: L => by
    have h := card_biUnion_toFinset_le_list f L
    have h' : (#(f a ∪ L.toFinset.biUnion f) : ℝ) ≤ #(f a) + #(L.toFinset.biUnion f) := by
      exact_mod_cast card_union_le (f a) (L.toFinset.biUnion f)
    simpa only [List.toFinset_cons, biUnion_insert, List.map_cons, List.sum_cons] using
      h'.trans (add_le_add le_rfl h)

/-- Helper for piece selection: if every piece in a `τ`-partition of `X` had a bad pattern `βq q`
with fewer than `#Y / (4 * τ) ^ #q.I` allowing inputs in `Y`, then removing all bad allowing sets
from `Y` retains at least half of `Y`, while the union of pieces retains at least half of `X`. -/
private theorem partition_bad_elimination {τ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)} {L : List (Piece n m)}
    (hτ : 0 < τ) (hL : IsPartition τ F X L) (hX : X.Nonempty)
    (βq : Piece n m → Fin n → Bool)
    (hbad : ∀ q ∈ L, (#(allowing Y q.I q.α (βq q)) : ℝ) * (4 * τ) ^ #q.I < #Y) :
    ∃ (X' : Finset (Fin n → Fin m)) (Ygood : Finset (Fin n → Fin m → Bool)),
      (∀ x ∈ X', ∃ q ∈ L, x ∈ q.P) ∧
      (∀ y ∈ Ygood, y ∈ Y ∧ ∀ q ∈ L, y ∉ allowing Y q.I q.α (βq q)) ∧
      X' ⊆ X ∧ X'.Nonempty ∧ (#X : ℝ) ≤ 2 * #X' ∧ (#Y : ℝ) ≤ 2 * #Ygood := by
  classical
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast card_pos.mpr hX
  set X' := L.toFinset.biUnion Piece.P
  set Ybad := L.toFinset.biUnion fun q => allowing Y q.I q.α (βq q)
  set Ygood := Y \ Ybad
  have hX'sub : X' ⊆ X := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    exact hL.subset q (List.mem_toFinset.mp hq) hxq
  have hX'big : (#X : ℝ) ≤ 2 * #X' := by
    have hsum : (L.map fun q => (#q.P : ℝ)).sum ≤ #X' :=
      sum_card_le_of_pairwise
        (fun q hq x hx => mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hx⟩) hL.pairwise
    linarith [hL.cover]
  have hX'ne : X'.Nonempty := card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < #X'))
  have hsmall : ∀ q ∈ L, (#(allowing Y q.I q.α (βq q)) : ℝ) ≤ #Y * #q.P / (2 * #X) := by
    intro q hq
    have h1 := hbad q hq
    have hIne : q.I.Nonempty := nonempty_iff_ne_empty.mpr fun h => by
      simp [h, allowing] at h1
    have h2 := hL.card_le q hq
    have h4 : (4 : ℝ) ≤ 4 ^ #q.I := le_self_pow₀ (by norm_num) (card_ne_zero.mpr hIne)
    have hτI : (0 : ℝ) < τ ^ #q.I := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hA : (0 : ℝ) ≤ #(allowing Y q.I q.α (βq q)) := by positivity
    have hYnn : (0 : ℝ) ≤ #Y := by positivity
    rw [mul_pow] at h1
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hA hτI.le),
      mul_le_mul_of_nonneg_left h2 hYnn, mul_le_mul_of_nonneg_left h2 hA]
  have hYbad_le : (#Ybad : ℝ) ≤ #Y / 2 := by
    refine (card_biUnion_toFinset_le_list _ _).trans ?_
    calc (L.map fun q => (#(allowing Y q.I q.α (βq q)) : ℝ)).sum
        ≤ (L.map fun q => (#Y * #q.P / (2 * #X) : ℝ)).sum := List.sum_le_sum hsmall
      _ = #Y / (2 * #X) * (L.map fun q => (#q.P : ℝ)).sum := by
          rw [← List.sum_map_mul_left]
          congr 1
          exact List.map_congr_left fun q _ => by ring
      _ ≤ #Y / (2 * #X) * #X := by
          gcongr
          exact sum_card_le_of_pairwise hL.subset hL.pairwise
      _ = #Y / 2 := by field_simp
  have hYsplit : (#Y : ℝ) ≤ #Ygood + #Ybad := by exact_mod_cast card_le_card_sdiff_add_card
  refine ⟨X', Ygood, fun x hx => ?_, fun y hy => ?_, hX'sub, hX'ne, hX'big, by linarith⟩
  · obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    exact ⟨q, List.mem_toFinset.mp hq, hxq⟩
  · obtain ⟨hyY, hyNot⟩ := mem_sdiff.mp hy
    refine ⟨hyY, fun q hq hyA => hyNot (mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hyA⟩)⟩

/-- **Sunflower good-piece lemma**: in any `τ`-partition `L` of an `r₀`-dense set `X` on `F`,
if `Y` has density at least `2 * κ` and `spreadThreshold #F (1 / 2) κ ≤ r₀ / 2`, then some piece
`q ∈ L` leaves every target value `β` on `q.I` possible for at least a `(4 * τ) ^ (-#q.I)`
fraction of `Y`. -/
theorem exists_goodPiece_of_sunflower {τ r₀ κ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)} {L : List (Piece n m)}
    (hτ : 0 < τ) (hr₀ : 0 < r₀) (hκ : 0 < κ) (hX : X.Nonempty)
    (hdense : IsDense r₀ F X) (hL : IsPartition τ F X L)
    (hY : 2 * κ * (2 : ℝ) ^ (n * m) ≤ (#Y : ℝ))
    (hsun : spreadThreshold #F (1 / 2) κ ≤ r₀ / 2) :
    ∃ q ∈ L, ∀ β : Fin n → Bool, (#Y : ℝ) ≤ #(allowing Y q.I q.α β) * (4 * τ) ^ #q.I := by
  classical
  by_contra hno
  push Not at hno
  choose! βq hβq using hno
  obtain ⟨X', Ygood, hX'mem, hYgood_mem, hX'sub, hX'ne, hX'big, hYgood_big⟩ :=
    partition_bad_elimination hτ hL hX βq hβq
  have hX'dense : IsDense (r₀ / 2) F X' :=
    hdense.of_subset hr₀.le (by norm_num) hX'sub hX'big
  have hYgood_κ : κ * (2 : ℝ) ^ (n * m) ≤ (#Ygood : ℝ) := by linarith
  obtain ⟨x, hx, hfull⟩ := exists_x_full_range_of_isDense hX'ne hX'dense hκ hYgood_κ hsun
  obtain ⟨q, hqL, hxq⟩ := hX'mem x hx
  obtain ⟨y, hygood, hxy⟩ := hfull (βq q)
  obtain ⟨hyY, hyNot⟩ := hYgood_mem y hygood
  refine hyNot q hqL (mem_filter.mpr ⟨hyY, fun i hi => ?_⟩)
  have h1 := hxy i (hL.I_subset q hqL hi)
  rwa [ind_apply, hL.fixed q hqL x hxq i hi] at h1

/-- **Graduated good-piece lemma**: when every piece `q ∈ L` fixes at most `K` coordinates,
good-piece extraction requires only the dimension-independent spread threshold
`spreadThreshold K (1 / 2) κ ≤ r₀ / 2`. -/
theorem exists_goodPiece_graduated_of_sunflower {τ r₀ κ : ℝ} {K : ℕ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)} {L : List (Piece n m)}
    (hτ : 0 < τ) (hr₀ : 0 < r₀) (hκ : 0 < κ) (hX : X.Nonempty)
    (hdense : IsDense r₀ F X) (hL : IsPartition τ F X L)
    (hK : ∀ q ∈ L, #q.I ≤ K)
    (hY : 2 * κ * (2 : ℝ) ^ (n * m) ≤ (#Y : ℝ))
    (hsun : spreadThreshold K (1 / 2) κ ≤ r₀ / 2) :
    ∃ q ∈ L, ∀ β : Fin n → Bool, (#Y : ℝ) ≤ #(allowing Y q.I q.α β) * (4 * τ) ^ #q.I := by
  classical
  by_contra hno
  push Not at hno
  choose! βq hβq using hno
  obtain ⟨X', Ygood, hX'mem, hYgood_mem, hX'sub, hX'ne, hX'big, hYgood_big⟩ :=
    partition_bad_elimination hτ hL hX βq hβq
  have hX'dense : IsDense (r₀ / 2) F X' :=
    hdense.of_subset hr₀.le (by norm_num) hX'sub hX'big
  have hYgood_κ : κ * (2 : ℝ) ^ (n * m) ≤ (#Ygood : ℝ) := by linarith
  obtain ⟨x, hx, hdfull⟩ := exists_x_d_full_range_of_isDense hX'ne hX'dense hκ hYgood_κ hsun
  obtain ⟨q, hqL, hxq⟩ := hX'mem x hx
  obtain ⟨y, hygood, hxy⟩ := hdfull q.I (hL.I_subset q hqL) (hK q hqL) (βq q)
  obtain ⟨hyY, hyNot⟩ := hYgood_mem y hygood
  refine hyNot q hqL (mem_filter.mpr ⟨hyY, fun i hi => ?_⟩)
  have h1 := hxy i hi
  rwa [ind_apply, hL.fixed q hqL x hxq i hi] at h1

/-- Bob inputs whose `i₀`-th block is identically `false`. -/
def zeroBlockBob (n m : ℕ) (i₀ : Fin n) : Finset (Fin n → Fin m → Bool) :=
  univ.filter fun y => ∀ a : Fin m, y i₀ a = false

theorem card_zeroBlockBob (n m : ℕ) (i₀ : Fin n) :
    #(zeroBlockBob n m i₀) = 2 ^ ((n - 1) * m) := by
  classical
  let Other := {i : Fin n // i ≠ i₀}
  let e : (Other → Fin m → Bool) ≃ {y : Fin n → Fin m → Bool // y ∈ zeroBlockBob n m i₀} :=
    { toFun := fun g => ⟨fun i a => if h : i = i₀ then false else g ⟨i, h⟩ a, by
        simp [zeroBlockBob]⟩
      invFun := fun y i a => y.1 i.1 a
      left_inv := fun g => by
        funext i a; dsimp; rw [dite_eq_right i.2]
      right_inv := fun ⟨y, hy⟩ => by
        ext i a; dsimp
        by_cases hi : i = i₀
        · subst hi; simpa [zeroBlockBob] using ((mem_filter.mp hy).2 a).symm
        · simp [hi] }
  have hcard_other : Fintype.card Other = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin n // i = i₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun ⟨_, hj⟩ => Subtype.ext hj⟩
    rw [h1]
  rw [← Fintype.card_coe, Fintype.card_congr e.symm, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, hcard_other, ← pow_mul, mul_comm]

/-- **Sharpness of super-linear gadget size for full range**: even when `X = univ` achieves the
maximum possible `m`-density, `zeroBlockBob n m ⟨0, hn⟩` has size `2 ^ ((n - 1) * m)` (missing
only `m` bits of entropy out of `n * m`), yet no pointer vector `x` attains the all-true output
pattern across `zeroBlockBob`. -/
theorem full_range_fails_zeroBlockBob {n m : ℕ} (hn : 1 ≤ n) :
    IsDense (m : ℝ) univ (univ : Finset (Fin n → Fin m)) ∧
      #(zeroBlockBob n m ⟨0, hn⟩) = 2 ^ ((n - 1) * m) ∧
      ¬ ∃ x : Fin n → Fin m, ∀ β : Fin n → Bool,
        ∃ y ∈ zeroBlockBob n m ⟨0, hn⟩, ind x y = β := by
  refine ⟨isDense_univ (Nat.cast_nonneg m) le_rfl univ, card_zeroBlockBob n m ⟨0, hn⟩, ?_⟩
  rintro ⟨x, hall⟩
  rcases hall (fun _ => true) with ⟨y, hy, heq⟩
  have hy0 : y ⟨0, hn⟩ (x ⟨0, hn⟩) = false := (mem_filter.mp hy).2 (x ⟨0, hn⟩)
  have htrue : y ⟨0, hn⟩ (x ⟨0, hn⟩) = true := congrFun heq ⟨0, hn⟩
  rw [hy0] at htrue
  exact Bool.false_ne_true htrue

end SunflowerFullRange

section RealProtocolAndSimulation

/-- A two-party real-valued comparison protocol: at each internal node Alice computes `alice x : ℝ`
and Bob computes `bob y : ℝ`, branching to `hi` if `bob y ≤ alice x` and `lo` otherwise. -/
inductive RealProtocol (X Y O : Type*) where
  /-- Output `out`. -/
  | leaf (out : O)
  /-- Compare `bob y ≤ alice x` and continue with `hi` (if true) or `lo` (if false). -/
  | split (alice : X → ℝ) (bob : Y → ℝ) (lo hi : RealProtocol X Y O)

namespace RealProtocol

variable {X Y O : Type*}

/-- Evaluate a real-valued comparison protocol on `(x, y)`. -/
noncomputable def run : RealProtocol X Y O → X → Y → O
  | leaf out, _, _ => out
  | split a b lo hi, x, y => by
      classical
      exact if b y ≤ a x then hi.run x y else lo.run x y

/-- Structural depth (worst-case number of comparisons) of a real-valued protocol. -/
def depth : RealProtocol X Y O → ℕ
  | leaf _ => 0
  | split _ _ lo hi => max lo.depth hi.depth + 1

@[simp] theorem run_leaf (out : O) (x : X) (y : Y) :
    (leaf out : RealProtocol X Y O).run x y = out := rfl

@[simp] theorem depth_leaf (out : O) : (leaf out : RealProtocol X Y O).depth = 0 := rfl

@[simp] theorem depth_split (a : X → ℝ) (b : Y → ℝ) (lo hi : RealProtocol X Y O) :
    (split a b lo hi).depth = max lo.depth hi.depth + 1 := rfl

/-- Lossless, depth-preserving embedding of a deterministic `Protocol` into `RealProtocol`. -/
noncomputable def ofProtocol : Protocol X Y O → RealProtocol X Y O
  | .output o => .leaf o
  | .alice s p₀ p₁ =>
      .split (fun x => if s x then (1 : ℝ) else 0) (fun _ => (1 / 2 : ℝ))
        (ofProtocol p₀) (ofProtocol p₁)
  | .bob s p₀ p₁ =>
      .split (fun _ => (1 / 2 : ℝ)) (fun y => if s y then (0 : ℝ) else 1)
        (ofProtocol p₀) (ofProtocol p₁)

@[simp] theorem depth_ofProtocol (p : Protocol X Y O) :
    (ofProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [ofProtocol, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [ofProtocol, ih₀, ih₁]

@[simp] theorem run_ofProtocol (p : Protocol X Y O) (x : X) (y : Y) :
    (ofProtocol p).run x y = p.run x y := by
  classical
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases hs : s x
    · simp only [ofProtocol, run, Protocol.run_alice, hs, Bool.false_eq_true, ↓reduceIte,
        Bool.cond_false]
      rw [ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0), ih₀]
    · simp only [ofProtocol, run, Protocol.run_alice, hs, ↓reduceIte, Bool.cond_true]
      rw [ite_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases hs : s y
    · simp only [ofProtocol, run, Protocol.run_bob, hs, Bool.false_eq_true, ↓reduceIte,
        Bool.cond_false]
      rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), ih₀]
    · simp only [ofProtocol, run, Protocol.run_bob, hs, ↓reduceIte, Bool.cond_true]
      rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), ih₁]

end RealProtocol

/-- **Universal median half-subrectangle lemma**: at any real comparison `(aFn, bFn)` on nonempty
finite sets `SX × SY`, choosing the median threshold of `aFn` on `SX` yields a subrectangle
`X' × Y' ⊆ SX × SY` with `#SX ≤ 2 * #X'`, `#SY ≤ 2 * #Y'`, and unanimous comparison outcome. -/
theorem exists_half_subrect_of_realSplit {X Y : Type*} (SX : Finset X) (SY : Finset Y)
    (hX : SX.Nonempty) (hY : SY.Nonempty) (aFn : X → ℝ) (bFn : Y → ℝ) :
    ∃ (goHi : Bool) (X' : Finset X) (Y' : Finset Y),
      X' ⊆ SX ∧ Y' ⊆ SY ∧ X'.Nonempty ∧ Y'.Nonempty ∧
      #SX ≤ 2 * #X' ∧ #SY ≤ 2 * #Y' ∧
      ∀ x ∈ X', ∀ y ∈ Y', (if goHi then bFn y ≤ aFn x else aFn x < bFn y) := by
  classical
  set vals := SX.image aFn
  have hvals : vals.Nonempty := hX.image aFn
  set vmax := vals.max' hvals
  set goodV := vals.filter fun v => #SX ≤ 2 * #(SX.filter fun x => aFn x ≤ v)
  have hvmax_in : vmax ∈ goodV := by
    refine mem_filter.mpr ⟨vals.max'_mem hvals, ?_⟩
    have hall : SX.filter (fun x => aFn x ≤ vmax) = SX := by
      ext x
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hx
      exact vals.le_max' (aFn x) (mem_image_of_mem aFn hx)
    rw [hall]
    omega
  set τ := goodV.min' ⟨vmax, hvmax_in⟩
  have hτ_mem : τ ∈ goodV := goodV.min'_mem ⟨vmax, hvmax_in⟩
  have hX_le_hi : #SX ≤ 2 * #(SX.filter fun x => aFn x ≤ τ) := (mem_filter.mp hτ_mem).2
  set X_lt := SX.filter fun x => aFn x < τ
  have hX_lt_small : 2 * #X_lt < #SX := by
    by_contra hge
    push Not at hge
    have hX_lt_ne : X_lt.Nonempty := card_pos.mp (by have := card_pos.mpr hX; omega)
    set v' := (X_lt.image aFn).max' (hX_lt_ne.image aFn)
    obtain ⟨x₀, hx₀, hv'_eq⟩ := mem_image.mp ((X_lt.image aFn).max'_mem (hX_lt_ne.image aFn))
    change aFn x₀ = v' at hv'_eq
    have hv'_lt_τ : v' < τ := by rw [← hv'_eq]; exact (mem_filter.mp hx₀).2
    have hv'_vals : v' ∈ vals := by rw [← hv'_eq]; exact mem_image_of_mem aFn (mem_filter.mp hx₀).1
    have hsub_lt : X_lt ⊆ SX.filter fun x => aFn x ≤ v' := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (X_lt.image aFn).le_max' (aFn x) (mem_image_of_mem aFn hx)⟩
    have hv'_good : v' ∈ goodV :=
      mem_filter.mpr ⟨hv'_vals, by have := card_le_card hsub_lt; omega⟩
    have hmin_le : τ ≤ v' := goodV.min'_le v' hv'_good
    linarith
  set X_ge := SX.filter fun x => τ ≤ aFn x
  have hX_ge_big : #SX ≤ 2 * #X_ge := by
    have hunion : X_lt ∪ X_ge = SX := by
      ext x
      simp only [X_lt, X_ge, mem_union, mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1),
        fun hx => (lt_or_ge (aFn x) τ).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    have hdisj : Disjoint X_lt X_ge := disjoint_left.mpr fun x h1 h2 => by
      linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    have hcard := card_union_of_disjoint hdisj
    rw [hunion] at hcard
    omega
  set Y_le := SY.filter fun y => bFn y ≤ τ
  set Y_gt := SY.filter fun y => τ < bFn y
  have hY_sum : #Y_le + #Y_gt = #SY := by
    have hunion : Y_le ∪ Y_gt = SY := by
      ext y
      simp only [Y_le, Y_gt, mem_union, mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1),
        fun hy => (le_or_gt (bFn y) τ).imp (⟨hy, ·⟩) (⟨hy, ·⟩)⟩
    have hdisj : Disjoint Y_le Y_gt := disjoint_left.mpr fun y h1 h2 => by
      linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    rw [← card_union_of_disjoint hdisj, hunion]
  have hXpos := card_pos.mpr hX
  have hYpos := card_pos.mpr hY
  by_cases hY_half : #SY ≤ 2 * #Y_le
  · refine ⟨true, X_ge, Y_le, filter_subset _ _, filter_subset _ _,
      card_pos.mp (by omega), card_pos.mp (by omega), hX_ge_big, hY_half, fun x hx y hy => ?_⟩
    exact le_trans (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · have hY_gt_half : #SY ≤ 2 * #Y_gt := by omega
    set X_le := SX.filter fun x => aFn x ≤ τ
    refine ⟨false, X_le, Y_gt, filter_subset _ _, filter_subset _ _,
      card_pos.mp (by omega), card_pos.mp (by omega), hX_le_hi, hY_gt_half, fun x hx y hy => ?_⟩
    exact lt_of_le_of_lt (mem_filter.mp hx).2 (mem_filter.mp hy).2

/-- **Sharpness witness for median selection**: on `Fin 3 × Fin 3` with `a = [0, 1, 2]` and
`b = [0, 2, 2]`, the upper comparison set `T = {(i, j) | b j ≤ a i}` has `5` of `9` pairs (strictly
more than half), yet contains no subrectangle `X' × Y'` with `3 ≤ 2 * #X'` and `3 ≤ 2 * #Y'`. -/
theorem exists_no_half_rect_three_by_three :
    let aNat : Fin 3 → ℕ := ![0, 1, 2]
    let bNat : Fin 3 → ℕ := ![0, 2, 2]
    let T : Finset (Fin 3 × Fin 3) := univ.filter fun p => bNat p.2 ≤ aNat p.1
    #T = 5 ∧ 9 < 2 * #T ∧
      ¬ ∃ (X' Y' : Finset (Fin 3)), 3 ≤ 2 * #X' ∧ 3 ≤ 2 * #Y' ∧ X' ×ˢ Y' ⊆ T := by
  decide

/-- Helper: Alice's cardinality invariant `(m : ℝ) ^ n ≤ 4 ^ t * r ^ #J * #X` on a set fixed on `J`
bounds `#J ≤ Kdt` whenever `4 ^ Tsteps < (m / r) ^ (Kdt + 1)` and `t ≤ Tsteps`. -/
private theorem card_fixed_le_of_alice_invariant {n m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr : 0 < r)
    (hrm : r ≤ (m : ℝ)) {Tsteps Kdt t : ℕ} (ht : t ≤ Tsteps)
    (hdef : (4 : ℝ) ^ Tsteps < ((m : ℝ) / r) ^ (Kdt + 1))
    {J : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    (hXfix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ J, x i = x' i)
    (hXcard : (m : ℝ) ^ n ≤ (4 : ℝ) ^ t * r ^ #J * (#X : ℝ)) :
    #J ≤ Kdt := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hXub : (#X : ℝ) ≤ (m : ℝ) ^ #Jᶜ := by exact_mod_cast card_le_pow_of_fixed hXfix
  have hexp : #J + #Jᶜ = n := by rw [card_add_card_compl, Fintype.card_fin]
  have h1 : (m : ℝ) ^ #J * (m : ℝ) ^ #Jᶜ ≤ ((4 : ℝ) ^ t * r ^ #J) * (m : ℝ) ^ #Jᶜ := by
    rw [← pow_add, hexp]
    exact hXcard.trans (mul_le_mul_of_nonneg_left hXub (by positivity))
  have h2 : (m : ℝ) ^ #J ≤ (4 : ℝ) ^ t * r ^ #J :=
    le_of_mul_le_mul_right h1 (by positivity)
  have h3 : ((m : ℝ) / r) ^ #J ≤ (4 : ℝ) ^ t := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact h2
  have h4 : (4 : ℝ) ^ t ≤ (4 : ℝ) ^ Tsteps := pow_le_pow_right₀ (by norm_num) ht
  have hlt : ((m : ℝ) / r) ^ #J < ((m : ℝ) / r) ^ (Kdt + 1) := (h3.trans h4).trans_lt hdef
  have hmr1 : (1 : ℝ) ≤ (m : ℝ) / r := (one_le_div hr).mpr hrm
  by_contra hgt
  exact not_le_of_gt hlt (pow_le_pow_right₀ hmr1 (by omega))

/-- **Unified real-protocol tree simulation engine**: under the spread threshold
`spreadThreshold n (1 / 2) κ ≤ r / 4`, deficiency budget `4 ^ Tsteps < (m / r) ^ (Kdt + 1)`, and
Bob density budget `2 ^ Tsteps * (4 * r) ^ Kdt * (2 * κ) ≤ 1`, any `RealProtocol` of depth at most
`Tsteps` is simulated by a `DecisionTree (Fin n) O` of depth at most `Kdt` whose output on every
`z : Fin n → Bool` is realized by some preimage `(x, y)` with `ind x y = z`. -/
theorem exists_decisionTree_of_realProtocol_engine {n m : ℕ} {O : Type*}
    {r κ : ℝ} (hm : 1 ≤ m) (hr : 0 < r) (h4r : 4 * r ≤ (m : ℝ)) (hκ : 0 < κ)
    (Tsteps Kdt : ℕ)
    (hdef : (4 : ℝ) ^ Tsteps < ((m : ℝ) / r) ^ (Kdt + 1))
    (hYbud : (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt * (2 * κ) ≤ 1)
    (hsun : spreadThreshold n (1 / 2) κ ≤ r / 4)
    (P : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (hP : P.depth ≤ Tsteps) :
    ∃ t : DecisionTree (Fin n) O, t.depth ≤ Kdt ∧
      ∀ z : Fin n → Bool, ∃ x y, ind x y = z ∧ P.run x y = t.eval z := by
  classical
  have h4r_ge1 : (1 : ℝ) ≤ 4 * r := by
    have hsp := spreadThreshold_pos n (p := 1 / 2) (ε := κ) (by norm_num) (by norm_num)
    have h1 : (1 : ℝ) ≤ spreadThreshold n (1 / 2) κ := by
      unfold spreadThreshold
      have hlog_nn : 0 ≤ Real.log (max ((n : ℝ) / κ) 1) := Real.log_nonneg (le_max_right _ _)
      have hA : 5 ≤ (Real.log (max ((n : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ) := by linarith
      have hlogA : 0 ≤ Real.log
          ((2 : ℝ) ^ 24 * ((Real.log (max ((n : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ))) :=
        Real.log_nonneg (by linarith)
      nlinarith
    linarith
  have hrm : r ≤ (m : ℝ) := by linarith
  suffices hwalk : ∀ (Q : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
      (s : ℕ) (J : Finset (Fin n)) (ρJ : Fin n → Bool)
      (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)),
      s + Q.depth ≤ Tsteps →
      X.Nonempty →
      (∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ J, x i = x' i) →
      (∀ x ∈ X, ∀ y ∈ Y, ∀ i ∈ J, ind x y i = ρJ i) →
      IsDense r Jᶜ X →
      (m : ℝ) ^ n ≤ (4 : ℝ) ^ s * r ^ #J * (#X : ℝ) →
      (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * (#Y : ℝ) →
      ∃ T : DecisionTree (Fin n) O, #J + T.depth ≤ Kdt ∧
        ∀ z : Fin n → Bool, (∀ i ∈ J, z i = ρJ i) →
          ∃ x ∈ X, ∃ y ∈ Y, ind x y = z ∧ Q.run x y = T.eval z by
    have hX0_ne : (univ : Finset (Fin n → Fin m)).Nonempty :=
      univ_nonempty_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    have hX0_card : (m : ℝ) ^ n ≤ (4 : ℝ) ^ 0 * r ^ #(∅ : Finset (Fin n)) *
        (#(univ : Finset (Fin n → Fin m)) : ℝ) := by
      simp
    have hY0_card : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ 0 * (4 * r) ^ #(∅ : Finset (Fin n)) *
        (#(univ : Finset (Fin n → Fin m → Bool)) : ℝ) := by
      simp [← pow_mul, mul_comm]
    obtain ⟨T, hTd, hTev⟩ := hwalk P 0 ∅ (fun _ => false) univ univ (by simpa using hP)
      hX0_ne (by simp) (by simp) (isDense_univ hr.le hrm _) hX0_card hY0_card
    refine ⟨T, by simpa using hTd, fun z => ?_⟩
    obtain ⟨x, _, y, _, hz, hev⟩ := hTev z (by simp)
    exact ⟨x, y, hz, hev⟩
  intro Q
  induction Q with
  | leaf out =>
    intro s J ρJ X Y hs hXne hXfix hXYfix hXdense hXcard hYcard
    have hs_le : s ≤ Tsteps := by simp only [RealProtocol.depth_leaf, add_zero] at hs; exact hs
    have hJ_le : #J ≤ Kdt := card_fixed_le_of_alice_invariant hm hr hrm hs_le hdef hXfix hXcard
    refine ⟨.leaf out, by simpa [DecisionTree.depth_leaf] using hJ_le, fun z hzJ => ?_⟩
    have hY_κ : κ * (2 : ℝ) ^ (n * m) ≤ (#Y : ℝ) := by
      have h1 : (2 : ℝ) ^ s * (4 * r) ^ #J ≤ (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hs_le) (pow_le_pow_right₀ h4r_ge1 hJ_le)
          (by positivity) (by positivity)
      have h2 : (2 : ℝ) ^ s * (4 * r) ^ #J * κ ≤ 1 := by
        have h3 : (2 : ℝ) ^ s * (4 * r) ^ #J * (2 * κ) ≤ 1 :=
          (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hYbud
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * κ by positivity]
      have hmul := mul_le_mul_of_nonneg_left hYcard hκ.le
      calc κ * (2 : ℝ) ^ (n * m)
          ≤ ((2 : ℝ) ^ s * (4 * r) ^ #J * κ) * (#Y : ℝ) := by linarith
        _ ≤ 1 * (#Y : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = (#Y : ℝ) := one_mul _
    have hJc_le : #Jᶜ ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have hsun_Jc : spreadThreshold #Jᶜ (1 / 2) κ ≤ r :=
      (spreadThreshold_mono_w hJc_le (by norm_num) (by norm_num) hκ).trans (by linarith)
    obtain ⟨x, hx, hfull⟩ := exists_x_full_range_of_isDense hXne hXdense hκ hY_κ hsun_Jc
    obtain ⟨y, hy, hxy⟩ := hfull z
    refine ⟨x, hx, y, hy, ?_, rfl⟩
    funext i
    by_cases hi : i ∈ J
    · rw [hXYfix x hx y hy i hi, hzJ i hi]
    · exact hxy i (mem_compl.mpr hi)
  | split aFn bFn lo hi ihLo ihHi =>
    intro s J ρJ X Y hs hXne hXfix hXYfix hXdense hXcard hYcard
    have hs1 : s + 1 ≤ Tsteps := by simp only [RealProtocol.depth_split] at hs; omega
    have hJ_le : #J ≤ Kdt :=
      card_fixed_le_of_alice_invariant hm hr hrm (by omega) hdef hXfix hXcard
    have hYne : Y.Nonempty := by
      have hpos : (0 : ℝ) < (#Y : ℝ) := by
        by_contra hle
        push Not at hle
        have h0 : (#Y : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hYcard
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (n * m) by positivity]
      exact card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨goHi, X₁, Y₁, hX₁_sub, hY₁_sub, hX₁_ne, _, hX₁_half, hY₁_half, hroute⟩ :=
      exists_half_subrect_of_realSplit X Y hXne hYne aFn bFn
    have hX₁_dense : IsDense (r / 2) Jᶜ X₁ :=
      hXdense.of_subset hr.le (by norm_num) hX₁_sub (by exact_mod_cast hX₁_half)
    have hY₁_card : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (#Y₁ : ℝ) := by
      have hY_r : (#Y : ℝ) ≤ 2 * (#Y₁ : ℝ) := by exact_mod_cast hY₁_half
      calc (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * (#Y : ℝ) := hYcard
        _ ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * (2 * (#Y₁ : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (#Y₁ : ℝ) := by rw [pow_succ]; ring
    have hY₁_2κ : 2 * κ * (2 : ℝ) ^ (n * m) ≤ (#Y₁ : ℝ) := by
      have h1 : (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J ≤ (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hs1) (pow_le_pow_right₀ h4r_ge1 hJ_le)
          (by positivity) (by positivity)
      have h2 : (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (2 * κ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hYbud
      have hmul := mul_le_mul_of_nonneg_left hY₁_card (by positivity : 0 ≤ 2 * κ)
      calc 2 * κ * (2 : ℝ) ^ (n * m)
          ≤ ((2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (2 * κ)) * (#Y₁ : ℝ) := by linarith
        _ ≤ 1 * (#Y₁ : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = (#Y₁ : ℝ) := one_mul _
    obtain ⟨L, hL⟩ := exists_pieces hr Jᶜ X₁
    have hJc_le : #Jᶜ ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have hsun_Jc : spreadThreshold #Jᶜ (1 / 2) κ ≤ (r / 2) / 2 :=
      (spreadThreshold_mono_w hJc_le (by norm_num) (by norm_num) hκ).trans (by linarith)
    obtain ⟨q, hqL, hqGood⟩ := exists_goodPiece_of_sunflower hr (by positivity) hκ hX₁_ne
      hX₁_dense hL hY₁_2κ hsun_Jc
    have hqsub : q.P ⊆ X₁ := hL.subset q hqL
    have hqIsub : q.I ⊆ Jᶜ := hL.I_subset q hqL
    have hdisj : Disjoint J q.I := subset_compl_iff_disjoint_left.mp hqIsub
    set J' := J ∪ q.I
    have hJ'_card : #J' = #J + #q.I := card_union_of_disjoint hdisj
    have hqP_ne : q.P.Nonempty := by
      have hX₁_pos : (0 : ℝ) < (#X₁ : ℝ) := by exact_mod_cast card_pos.mpr hX₁_ne
      have hc := hL.card_le q hqL
      refine card_pos.mp (Nat.cast_pos (α := ℝ).mp ?_)
      by_contra hle
      push Not at hle
      have h0 : (#q.P : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero, zero_mul] at hc
      linarith
    have hqP_fix : ∀ x ∈ q.P, ∀ x' ∈ q.P, ∀ i ∈ J', x i = x' i := by
      intro x hx x' hx' i hi
      rcases mem_union.mp hi with hiJ | hiI
      · exact hXfix x (hX₁_sub (hqsub hx)) x' (hX₁_sub (hqsub hx')) i hiJ
      · rw [hL.fixed q hqL x hx i hiI, hL.fixed q hqL x' hx' i hiI]
    have hqP_dense : IsDense r J'ᶜ q.P := by
      simpa only [J', compl_union, ← sdiff_eq_inter_compl] using hL.dense q hqL
    have hqP_card : (m : ℝ) ^ n ≤ (4 : ℝ) ^ (s + 1) * r ^ #J' * (#q.P : ℝ) := by
      have hX_r : (#X : ℝ) ≤ 2 * (#X₁ : ℝ) := by exact_mod_cast hX₁_half
      have hP_r : (#X₁ : ℝ) ≤ 2 * (#q.P : ℝ) * r ^ #q.I := hL.card_le q hqL
      calc (m : ℝ) ^ n ≤ (4 : ℝ) ^ s * r ^ #J * (#X : ℝ) := hXcard
        _ ≤ (4 : ℝ) ^ s * r ^ #J * (2 * (2 * (#q.P : ℝ) * r ^ #q.I)) := by
            gcongr; linarith
        _ = (4 : ℝ) ^ (s + 1) * r ^ #J' * (#q.P : ℝ) := by
            rw [hJ'_card, pow_succ, pow_add]; ring
    have hcont : ∀ β : Fin n → Bool,
        let ρ' : Fin n → Bool := fun i => if i ∈ J then ρJ i else β i
        ∃ T_β : DecisionTree (Fin n) O, #J' + T_β.depth ≤ Kdt ∧
          ∀ z : Fin n → Bool, (∀ i ∈ J', z i = ρ' i) →
            ∃ x ∈ q.P, ∃ y ∈ allowing Y₁ q.I q.α β, ind x y = z ∧
              (if goHi then hi.run x y else lo.run x y) = T_β.eval z := by
      intro β
      set Y_β := allowing Y₁ q.I q.α β
      set ρ' : Fin n → Bool := fun i => if i ∈ J then ρJ i else β i
      have hY_β_card : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J' * (#Y_β : ℝ) := by
        calc (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (#Y₁ : ℝ) := hY₁_card
          _ ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * ((#Y_β : ℝ) * (4 * r) ^ #q.I) := by
              gcongr; exact hqGood β
          _ = (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J' * (#Y_β : ℝ) := by
              rw [hJ'_card, pow_add]; ring
      have hXY_β_fix : ∀ x ∈ q.P, ∀ y ∈ Y_β, ∀ i ∈ J', ind x y i = ρ' i := by
        intro x hx y hy i hi
        rcases mem_union.mp hi with hiJ | hiI
        · rw [show ρ' i = ρJ i by simp [ρ', hiJ]]
          exact hXYfix x (hX₁_sub (hqsub hx)) y (hY₁_sub (mem_filter.mp hy).1) i hiJ
        · have hnotJ : i ∉ J := fun hJ => disjoint_left.mp hdisj hJ hiI
          rw [show ρ' i = β i by simp [ρ', hnotJ], ind_apply, hL.fixed q hqL x hx i hiI]
          exact (mem_filter.mp hy).2 i hiI
      cases hgo : goHi
      · have hs_lo : (s + 1) + lo.depth ≤ Tsteps := by
          simp only [RealProtocol.depth_split] at hs; omega
        simpa [hgo] using ihLo (s + 1) J' ρ' q.P Y_β hs_lo hqP_ne hqP_fix hXY_β_fix
          hqP_dense hqP_card hY_β_card
      · have hs_hi : (s + 1) + hi.depth ≤ Tsteps := by
          simp only [RealProtocol.depth_split] at hs; omega
        simpa [hgo] using ihHi (s + 1) J' ρ' q.P Y_β hs_hi hqP_ne hqP_fix hXY_β_fix
          hqP_dense hqP_card hY_β_card
    choose contTree hcont_spec using hcont
    let fullTree : DecisionTree (Fin n) O := DecisionTree.graft q.I.toList contTree ρJ
    refine ⟨fullTree, ?_, ?_⟩
    · have hmax_d : ∀ β, (contTree β).depth ≤ Kdt - #J' := fun β => by
        have := (hcont_spec β).1; omega
      have hJ'_le : #J' ≤ Kdt := by have := (hcont_spec ρJ).1; omega
      have hd := DecisionTree.depth_graft_le q.I.toList contTree ρJ hmax_d
      rw [length_toList] at hd
      dsimp [fullTree]
      omega
    · intro z hzJ
      set β : Fin n → Bool := fun j => if j ∈ q.I.toList then z j else ρJ j
      have hzJ' : ∀ i ∈ J', z i = if i ∈ J then ρJ i else β i := by
        intro i hi
        rcases mem_union.mp hi with hiJ | hiI
        · simp [hiJ, hzJ i hiJ]
        · have hnotJ : i ∉ J := fun hJ => disjoint_left.mp hdisj hJ hiI
          simp [hnotJ, β, hiI]
      obtain ⟨x, hxp, y, hyβ, hzind, hchild⟩ := (hcont_spec β).2 z hzJ'
      have hx₁ : x ∈ X₁ := hqsub hxp
      have hy₁ : y ∈ Y₁ := (mem_filter.mp hyβ).1
      refine ⟨x, hX₁_sub hx₁, y, hY₁_sub hy₁, hzind, ?_⟩
      dsimp only [fullTree]
      rw [DecisionTree.eval_graft]
      have hrt := hroute x hx₁ y hy₁
      cases hgo : goHi
      · rw [hgo] at hrt hchild
        simp only [Bool.false_eq_true, ↓reduceIte] at hrt hchild
        change (if bFn y ≤ aFn x then hi.run x y else lo.run x y) = (contTree β).eval z
        rw [ite_eq_right (not_le.mpr hrt)]
        exact hchild
      · rw [hgo] at hrt hchild
        simp only [↓reduceIte] at hrt hchild
        change (if bFn y ≤ aFn x then hi.run x y else lo.run x y) = (contTree β).eval z
        rw [ite_eq_left hrt]
        exact hchild

end RealProtocolAndSimulation

section NearLinearAndScalingLifting

/-- Elementary cube-logarithm inequality `(Real.log x) ^ 3 ≤ 64 * x` for `1 ≤ x`. -/
private theorem cube_log_le_sixtyFour_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 64 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hlog_eq : Real.log (Real.sqrt (Real.sqrt x)) = Real.log x / 4 := by
    rw [Real.log_sqrt hs1.le, Real.log_sqrt hx0.le]; ring
  have hle := Real.log_le_sub_one_of_pos hs2
  rw [hlog_eq] at hle
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith
  have hcube : (Real.log x) ^ 3 ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hlog_le 3
  have hs1_ge1 : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; exact hx
  have hs2_le : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
    have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
      rw [Real.sq_sqrt hs1.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (Real.sqrt x)]
  have hpow3 : (4 * Real.sqrt (Real.sqrt x)) ^ 3 ≤ 64 * x := by
    have h1 : (4 * Real.sqrt (Real.sqrt x)) ^ 3 =
        64 * ((Real.sqrt (Real.sqrt x)) ^ 2 * Real.sqrt (Real.sqrt x)) := by ring
    rw [h1, Real.sq_sqrt hs1.le]
    have h2 : Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hs2_le hs1.le
    rw [← sq, Real.sq_sqrt hx0.le] at h2
    linarith
  exact hcube.trans hpow3

/-- Explicit near-linear gadget size threshold `Θ(n (log n) ^ 3)` sufficient for lifting
deterministic, real-valued, zero-error randomized, and one-sided randomized protocols. -/
def nearLinearGadgetMin (n : ℕ) : ℕ :=
  2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3

/-- Every gadget size `m ≥ nearLinearGadgetMin n` satisfies `2 ^ 38 * (n + 1) * (log m) ^ 3 ≤ m`. -/
theorem nearLinearGadgetMin_log_cube_bound (n m : ℕ) (hm : nearLinearGadgetMin n ≤ m) :
    (2 : ℝ) ^ 38 * ((n + 1 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ 3 ≤ (m : ℝ) := by
  set C : ℝ := (2 : ℝ) ^ 38 * ((n + 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set B₀ : ℝ := 512 * C
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
  have hm_ge_nat : 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 ≤ m := hm
  have hm_ge_r : 8 * C * (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3 ≤ (m : ℝ) := by
    have h1 : (nearLinearGadgetMin n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [nearLinearGadgetMin, C] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  have hm_ge_B₀ : B₀ ≤ (m : ℝ) := by
    have h48 : (64 : ℝ) ≤ (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3 := by
      have h1 : (4 : ℝ) ≤ ((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ) := by
        have : 4 ≤ Nat.log 2 (n + 1) + 48 := by omega
        exact_mod_cast this
      calc (64 : ℝ) = 4 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 3
    have h1 : B₀ = 8 * C * 64 := by dsimp [B₀]; ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left h48 (by positivity)).trans hm_ge_r
  set x : ℝ := (m : ℝ) / B₀
  have hx1 : 1 ≤ x := (one_le_div hB₀_pos).mpr hm_ge_B₀
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlog_split : Real.log (m : ℝ) = Real.log B₀ + Real.log x := by
    have heq : B₀ * x = (m : ℝ) := by dsimp [x]; field_simp [hB₀_pos.ne']
    rw [← heq, Real.log_mul hB₀_pos.ne' hx_pos.ne']
  have hlogB₀_le : Real.log B₀ ≤ ((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ) := by
    have hn_lt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
    have hB₀_le : B₀ ≤ (2 : ℝ) ^ (Nat.log 2 (n + 1) + 48) := by
      have hn_r : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) := by
        exact_mod_cast hn_lt.le
      have hexp : 47 + (Nat.log 2 (n + 1) + 1) = Nat.log 2 (n + 1) + 48 := by omega
      dsimp [B₀, C]
      calc 512 * ((2 : ℝ) ^ 38 * ((n + 1 : ℕ) : ℝ))
          = (2 : ℝ) ^ 47 * ((n + 1 : ℕ) : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ 47 * (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) :=
            mul_le_mul_of_nonneg_left hn_r (by positivity)
        _ = (2 : ℝ) ^ (Nat.log 2 (n + 1) + 48) := by rw [← pow_add, hexp]
    have hll := Real.log_le_log hB₀_pos hB₀_le
    rw [Real.log_pow] at hll
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) h2_lt_e
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlogB₀_nn : 0 ≤ Real.log B₀ := Real.log_nonneg (by
    dsimp [B₀, C]; have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hcube_add : (Real.log (m : ℝ)) ^ 3 ≤ 4 * (Real.log B₀) ^ 3 + 4 * (Real.log x) ^ 3 := by
    rw [hlog_split]
    have hdiff : 0 ≤ (Real.log B₀ - Real.log x) ^ 2 * (Real.log B₀ + Real.log x) := by positivity
    nlinarith
  have hcx : C * (4 * (Real.log x) ^ 3) ≤ (m : ℝ) / 2 := by
    have h1 := cube_log_le_sixtyFour_mul hx1
    have h2 : C * (4 * (64 * x)) = (m : ℝ) / 2 := by
      dsimp [x, B₀]; field_simp [hC_pos.ne']; ring
    calc C * (4 * (Real.log x) ^ 3) ≤ C * (4 * (64 * x)) := by nlinarith
      _ = (m : ℝ) / 2 := h2
  have hcB : C * (4 * (Real.log B₀) ^ 3) ≤ (m : ℝ) / 2 := by
    have hpow : (Real.log B₀) ^ 3 ≤ (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlogB₀_nn hlogB₀_le 3
    nlinarith
  calc C * (Real.log (m : ℝ)) ^ 3
      ≤ C * (4 * (Real.log B₀) ^ 3 + 4 * (Real.log x) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube_add hC_pos.le
    _ = C * (4 * (Real.log B₀) ^ 3) + C * (4 * (Real.log x) ^ 3) := by ring
    _ ≤ (m : ℝ) / 2 + (m : ℝ) / 2 := add_le_add hcB hcx
    _ = (m : ℝ) := by ring

/-- Subquadratic growth witness: `nearLinearGadgetMin n < n ^ 2` for all `n ≥ 2 ^ 120`. -/
theorem nearLinearGadgetMin_lt_sq {n : ℕ} (hn : 2 ^ 120 ≤ n) :
    nearLinearGadgetMin n < n ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_120 : (2 : ℝ) ^ 120 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_n : (2 : ℝ) ^ 60 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) hn_pos.le]
    calc ((2 : ℝ) ^ 60) ^ 2 = (2 : ℝ) ^ 120 := by rw [← pow_mul]
      _ ≤ (n : ℝ) := h2_120
  have hhalf_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hstrict : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hexp_pos
    rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log hexp_pos (by linarith)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog_n1_ge : 60 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    have hle : (2 : ℝ) ^ 120 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hll := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hll
    have h120 : ((120 : ℕ) : ℝ) = 120 := by norm_num
    rw [h120] at hll
    nlinarith
  have hnatlog_le : (Nat.log 2 (n + 1) : ℝ) ≤ 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hll := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hll
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 1))]
  have hfac_le : ((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ) ≤ 3 * Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith
  -- Bound `(Real.log (n + 1)) ^ 3 ≤ 512 * Real.sqrt (n + 1)` using three iterated square roots.
  have hlog_cube : (Real.log ((n + 1 : ℕ) : ℝ)) ^ 3 ≤ 512 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    set x := ((n + 1 : ℕ) : ℝ)
    have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ n + 1)
    have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hn1_pos
    have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
    have hs3 : 0 < Real.sqrt (Real.sqrt (Real.sqrt x)) := Real.sqrt_pos.mpr hs2
    have hl8 : Real.log (Real.sqrt (Real.sqrt (Real.sqrt x))) = Real.log x / 8 := by
      rw [Real.log_sqrt hs2.le, Real.log_sqrt hs1.le, Real.log_sqrt hn1_pos.le]; ring
    have hle := Real.log_le_sub_one_of_pos hs3
    rw [hl8] at hle
    have hlog_le : Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by linarith
    have hc := pow_le_pow_left₀ (Real.log_nonneg hx1) hlog_le 3
    have hs1_ge1 : 1 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hn1_pos.le]; norm_num; exact hx1
    have hs2_ge1 : 1 ≤ Real.sqrt (Real.sqrt x) := by
      rw [Real.le_sqrt (by norm_num) hs1.le]; norm_num; exact hx1
    have hs3_le : Real.sqrt (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) := by
      have hsq : (Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 2 ≤ (Real.sqrt (Real.sqrt x)) ^ 2 := by
        rw [Real.sq_sqrt hs2.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (Real.sqrt (Real.sqrt x))]
    have h1 : (8 * Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 3 =
        512 * ((Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 2 *
          Real.sqrt (Real.sqrt (Real.sqrt x))) := by ring
    rw [h1, Real.sq_sqrt hs2.le] at hc
    have h2 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt (Real.sqrt x)) ≤
        Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs3_le hs2.le
    rw [← sq, Real.sq_sqrt hs1.le] at h2
    linarith
  have hsqrt_n1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn1_pos.le, mul_pow, Real.sq_sqrt hn_pos.le]
      push_cast; linarith
    nlinarith [Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ), Real.sqrt_nonneg (n : ℝ)]
  have hlt_r : (nearLinearGadgetMin n : ℝ) < (n : ℝ) ^ 2 := by
    have hpow3 : (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3 ≤
        27 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 3 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hfac_le 3
      linarith [show (3 * Real.log ((n + 1 : ℕ) : ℝ)) ^ 3 =
        27 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 3 by ring]
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hnsq : (n : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ 60 ≤ (n : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_n
        (by positivity : (0 : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ))
      have h2 : (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ 2 := by
        rw [mul_assoc, ← sq, Real.sq_sqrt hn_pos.le, sq]
      linarith
    have hcast : (nearLinearGadgetMin n : ℝ) =
        (2 : ℝ) ^ 41 * ((n + 1 : ℕ) : ℝ) * (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3 := by
      unfold nearLinearGadgetMin; push_cast; ring
    rw [hcast]
    calc (2 : ℝ) ^ 41 * ((n + 1 : ℕ) : ℝ) * (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3
        ≤ (2 : ℝ) ^ 41 * (2 * (n : ℝ)) * (27 * (512 * (2 * Real.sqrt (n : ℝ)))) := by
          have hA : (2 : ℝ) ^ 41 * ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 41 * (2 * (n : ℝ)) := by nlinarith
          have hB : (((Nat.log 2 (n + 1) + 48 : ℕ) : ℝ)) ^ 3 ≤
              27 * (512 * (2 * Real.sqrt (n : ℝ))) := by nlinarith
          exact mul_le_mul hA hB (by positivity) (by positivity)
      _ = (n : ℝ) * Real.sqrt (n : ℝ) * ((2 : ℝ) ^ 52 * 27) := by ring
      _ < (n : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ 60 := by
          refine mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ ≤ (n : ℝ) ^ 2 := hnsq
  exact_mod_cast hlt_r

/-- Helper: whenever `nearLinearGadgetMin n ≤ m`, any `κ > 0` with `(n : ℝ) / κ ≤ m ^ (2 * n + 2)`
satisfies `spreadThreshold n (1 / 2) κ ≤ (m : ℝ) / 16`. -/
private theorem spreadThreshold_le_div_sixteen_of_nearLinear {n m : ℕ}
    (hm_lin : nearLinearGadgetMin n ≤ m) {κ : ℝ}
    (hratio : (n : ℝ) / κ ≤ (m : ℝ) ^ (2 * n + 2)) :
    spreadThreshold n (1 / 2) κ ≤ (m : ℝ) / 16 := by
  have hm16 : 16 ≤ m := by
    have h0 : 16 ≤ nearLinearGadgetMin n := by
      unfold nearLinearGadgetMin
      have h16_le : 16 ≤ 2 ^ 41 :=
        (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) (by decide)
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h2 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      calc 16 = 16 * 1 * 1 := by ring
        _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul h16_le h1) h2
    exact h0.trans hm_lin
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    have hm12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at hm12
    have hexp12_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hexp12_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left hm12 hexp12_pos.le
      rw [mul_inv_cancel₀ hexp12_pos.ne'] at h; linarith
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith
    have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hmax_le : max ((n : ℝ) / κ) 1 ≤ (m : ℝ) ^ (2 * n + 2) :=
    max_le hratio (one_le_pow₀ (by exact_mod_cast hm1))
  have hL_le : Real.log (max ((n : ℝ) / κ) 1) + 5 ≤ 7 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
    have hll := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
    rw [Real.log_pow] at hll
    push_cast at hll ⊢
    nlinarith
  set A : ℝ := (Real.log (max ((n : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ)
  have hA_le : A ≤ 14 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
    dsimp [A]; linarith
  have h28_le_m : (2 : ℝ) ^ 28 * ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    have hnat : 2 ^ 28 * (n + 1) ≤ nearLinearGadgetMin n := by
      unfold nearLinearGadgetMin
      have h1 : 2 ^ 28 ≤ 2 ^ 41 := Nat.pow_le_pow_right (by decide) (by decide)
      have h2 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      calc 2 ^ 28 * (n + 1) = 2 ^ 28 * (n + 1) * 1 := by ring
        _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
    have hcast : (2 : ℝ) ^ 28 * ((n + 1 : ℕ) : ℝ) ≤ (nearLinearGadgetMin n : ℝ) := by
      exact_mod_cast hnat
    exact hcast.trans (by exact_mod_cast hm_lin)
  have h24A_le : (2 : ℝ) ^ 24 * A ≤ (2 : ℝ) ^ 28 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hA_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 24)
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by positivity
    linarith [show (2 : ℝ) ^ 24 * (14 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) =
      14 * (2 : ℝ) ^ 24 * (((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) by ring,
      show (2 : ℝ) ^ 28 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ) =
      16 * (2 : ℝ) ^ 24 * (((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) by ring]
  have h24A_le_msq : (2 : ℝ) ^ 24 * A ≤ (m : ℝ) ^ 2 := by
    have hlog_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hm_pos]
    calc (2 : ℝ) ^ 24 * A
        ≤ (2 : ℝ) ^ 28 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := h24A_le
      _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul h28_le_m hlog_le_m (by linarith) hm_pos.le
      _ = (m : ℝ) ^ 2 := (sq _).symm
  have h24A_pos : 0 < (2 : ℝ) ^ 24 * A := by
    have : 0 ≤ Real.log (max ((n : ℝ) / κ) 1) := Real.log_nonneg (le_max_right _ _)
    dsimp [A]; positivity
  have hlog24A_le : Real.log ((2 : ℝ) ^ 24 * A) + 5 ≤ 7 * Real.log (m : ℝ) := by
    have hll := Real.log_le_log h24A_pos h24A_le_msq
    rw [Real.log_pow] at hll
    push_cast at hll
    linarith
  have hlog24A_nn : 0 ≤ Real.log ((2 : ℝ) ^ 24 * A) + 5 := by
    have hA5 : 5 ≤ A := by
      have : 0 ≤ Real.log (max ((n : ℝ) / κ) 1) := Real.log_nonneg (le_max_right _ _)
      dsimp [A]; linarith
    have : 0 ≤ Real.log ((2 : ℝ) ^ 24 * A) := Real.log_nonneg (by linarith)
    linarith
  have hsq_le : (Real.log ((2 : ℝ) ^ 24 * A) + 5) ^ 2 ≤ 49 * (Real.log (m : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ hlog24A_nn hlog24A_le 2
    linarith [show (7 * Real.log (m : ℝ)) ^ 2 = 49 * (Real.log (m : ℝ)) ^ 2 by ring]
  have hmain := nearLinearGadgetMin_log_cube_bound n m hm_lin
  unfold spreadThreshold
  dsimp only
  calc (2 : ℝ) ^ 24 * A * (Real.log ((2 : ℝ) ^ 24 * A) + 5) ^ 2
      ≤ ((2 : ℝ) ^ 28 * ((n + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) * (49 * (Real.log (m : ℝ)) ^ 2) :=
        mul_le_mul h24A_le hsq_le (by positivity) (by positivity)
    _ = 49 * (2 : ℝ) ^ 28 * (((n + 1 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ 3) := by ring
    _ ≤ (2 : ℝ) ^ 34 * (((n + 1 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ 3) := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (m : ℝ) / 16 := by linarith

/-- **Near-linear gadget size lifting for search problems and real protocols**: for every gadget
size `m ≥ nearLinearGadgetMin n` (`= Θ(n (log n) ^ 3)`), any `RealProtocol` of depth at most `n`
solving `lift R` yields a `DecisionTree (Fin n) O` solving `R` of depth at most `P.depth`. -/
theorem exists_decisionTree_of_realProtocol_nearLinear {n m : ℕ} {O : Type*}
    (hm_lin : nearLinearGadgetMin n ≤ m) {R : (Fin n → Bool) → O → Prop}
    (P : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (hPn : P.depth ≤ n) (hsolv : ∀ x y, R (ind x y) (P.run x y)) :
    ∃ t : DecisionTree (Fin n) O, t.depth ≤ P.depth ∧ ∀ z : Fin n → Bool, R z (t.eval z) := by
  have hm2 : 2 ≤ m := by
    have h0 : 2 ≤ nearLinearGadgetMin n := by
      unfold nearLinearGadgetMin
      have h1 : 2 ≤ 2 ^ 41 := Nat.le_self_pow (by decide) 2
      have h2 : 1 ≤ n + 1 := Nat.succ_pos n
      have h3 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      calc 2 = 2 * 1 * 1 := by ring
        _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact h0.trans hm_lin
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set r : ℝ := (m : ℝ) / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have h4r : 4 * r ≤ (m : ℝ) := by dsimp [r]; linarith
  have hdef : (4 : ℝ) ^ P.depth < ((m : ℝ) / r) ^ (P.depth + 1) := by
    have hmr : (m : ℝ) / r = 4 := by dsimp [r]; field_simp [hm_pos.ne']
    rw [hmr]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self P.depth)
  set κ : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ P.depth * (m : ℝ) ^ P.depth)⁻¹
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hYbud : (2 : ℝ) ^ P.depth * (4 * r) ^ P.depth * (2 * κ) ≤ 1 := by
    have h4eq : 4 * r = (m : ℝ) := by dsimp [r]; ring
    rw [h4eq]
    dsimp [κ]
    have hne : (2 : ℝ) ^ P.depth * (m : ℝ) ^ P.depth ≠ 0 := by positivity
    field_simp [hne]
    exact le_rfl
  have hratio : (n : ℝ) / κ ≤ (m : ℝ) ^ (2 * n + 2) := by
    have hdiv : (n : ℝ) / κ = 2 * (n : ℝ) * (2 : ℝ) ^ P.depth * (m : ℝ) ^ P.depth := by
      dsimp [κ]
      have hne : (2 : ℝ) ^ P.depth * (m : ℝ) ^ P.depth ≠ 0 := by positivity
      field_simp [hne]
    rw [hdiv]
    have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
      have hnat : n ≤ nearLinearGadgetMin n := by
        unfold nearLinearGadgetMin
        have h1 : 1 ≤ 2 ^ 41 := Nat.one_le_pow 41 2 (by decide)
        have h2 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        calc n ≤ 1 * (n + 1) * 1 := by omega
          _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
      exact_mod_cast hnat.trans hm_lin
    have h2_le_m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h2n : 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h2P : (2 : ℝ) ^ P.depth ≤ (m : ℝ) ^ n :=
      (pow_le_pow_left₀ (by norm_num) h2_le_m P.depth).trans
        (pow_le_pow_right₀ (by exact_mod_cast hm1) hPn)
    have hmP : (m : ℝ) ^ P.depth ≤ (m : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hm1) hPn
    calc 2 * (n : ℝ) * (2 : ℝ) ^ P.depth * (m : ℝ) ^ P.depth
        ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ n * (m : ℝ) ^ n :=
          mul_le_mul (mul_le_mul h2n h2P (by positivity) (by positivity))
            hmP (by positivity) (by positivity)
      _ = (m : ℝ) ^ (2 * n + 2) := by rw [← pow_add, ← pow_add]; ring_nf
  have hsun : spreadThreshold n (1 / 2) κ ≤ r / 4 := by
    have h1 := spreadThreshold_le_div_sixteen_of_nearLinear hm_lin hratio
    dsimp [r]; linarith
  obtain ⟨t, htd, htev⟩ := exists_decisionTree_of_realProtocol_engine hm1 hr h4r hκ
    P.depth P.depth hdef hYbud hsun P le_rfl
  refine ⟨t, htd, fun z => ?_⟩
  obtain ⟨x, y, rfl, hev⟩ := htev z
  rw [← hev]
  exact hsolv x y

/-- **Near-linear gadget size lifting for real protocols computing functions**: for every
`m ≥ nearLinearGadgetMin n` and any total function `f : (Fin n → Bool) → O`, every `RealProtocol`
computing `f ∘ ind` has depth at least `DecisionTree.complexity f`. -/
theorem complexity_le_realProtocol_depth_nearLinear {n m : ℕ} {O : Type*}
    (hm_lin : nearLinearGadgetMin n ≤ m) (f : (Fin n → Bool) → O)
    (P : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (hcomp : ∀ x y, P.run x y = f (ind x y)) :
    DecisionTree.complexity f ≤ P.depth := by
  by_cases hPn : P.depth ≤ n
  · obtain ⟨t, htd, htev⟩ := exists_decisionTree_of_realProtocol_nearLinear hm_lin
      (R := fun z o => o = f z) P hPn (fun x y => hcomp x y)
    exact (DecisionTree.complexity_le_depth htev).trans htd
  · have hle_n : DecisionTree.complexity f ≤ n := by
      simpa only [Fintype.card_fin] using DecisionTree.complexity_le_card f
    omega

/-- **Near-linear gadget size deterministic lifting theorem**: for every `m ≥ nearLinearGadgetMin n`
and every `f : (Fin n → Bool) → O`,
`DecisionTree.complexity f ≤ Protocol.ecomplexityFun (f ∘ ind)`. -/
theorem complexity_le_ecomplexityFun_lift_nearLinear {n m : ℕ} {O : Type*}
    (hm_lin : nearLinearGadgetMin n ≤ m) (f : (Fin n → Bool) → O) :
    ((DecisionTree.complexity f : ℕ) : ℕ∞) ≤
      Protocol.ecomplexityFun
        (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => f (ind x y)) := by
  refine Protocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  have h := complexity_le_realProtocol_depth_nearLinear hm_lin f (RealProtocol.ofProtocol p)
    fun x y => by rw [RealProtocol.run_ofProtocol]; exact congrFun (congrFun hp x) y
  rw [RealProtocol.depth_ofProtocol] at h
  exact_mod_cast h

/-- **Scaling lifting theorem for arbitrary density exponent `δ ∈ (0, 1)`**: for any `δ ∈ (0, 1)`
with `4 ≤ m ^ δ` and spread threshold satisfied at `r = m ^ (1 - δ)`, any `RealProtocol` of depth
at most `Tsteps` with `4 ^ Tsteps < (m ^ δ) ^ (Kdt + 1)` solving `lift R` yields a decision tree
of depth at most `Kdt` solving `R`. -/
theorem exists_decisionTree_of_realProtocol_scaling {n m : ℕ} {O : Type*} (hm : 1 ≤ m)
    {δ : ℝ} (h4mδ : 4 ≤ (m : ℝ) ^ δ) (Tsteps Kdt : ℕ)
    (hstep : (4 : ℝ) ^ Tsteps < ((m : ℝ) ^ δ) ^ (Kdt + 1))
    (hsun : spreadThreshold n (1 / 2)
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ Tsteps * (4 * (m : ℝ) ^ (1 - δ)) ^ Kdt)⁻¹) ≤
      (m : ℝ) ^ (1 - δ) / 4)
    {R : (Fin n → Bool) → O → Prop}
    (P : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (hP : P.depth ≤ Tsteps) (hsolv : ∀ x y, R (ind x y) (P.run x y)) :
    ∃ t : DecisionTree (Fin n) O, t.depth ≤ Kdt ∧ ∀ z : Fin n → Bool, R z (t.eval z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set r : ℝ := (m : ℝ) ^ (1 - δ)
  have hr : 0 < r := Real.rpow_pos_of_pos hm_pos _
  have hmr_eq : (m : ℝ) / r = (m : ℝ) ^ δ := by
    dsimp [r]
    rw [div_eq_iff hr.ne', ← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
  have h4r : 4 * r ≤ (m : ℝ) := by
    have h1 : 4 ≤ (m : ℝ) / r := by rwa [hmr_eq]
    linarith [(le_div_iff₀ hr).mp h1]
  have hdef : (4 : ℝ) ^ Tsteps < ((m : ℝ) / r) ^ (Kdt + 1) := by rwa [hmr_eq]
  set κ : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt)⁻¹
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hYbud : (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt * (2 * κ) ≤ 1 := by
    dsimp [κ]
    have hne : (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt ≠ 0 := by positivity
    field_simp [hne]
    exact le_rfl
  obtain ⟨t, htd, htev⟩ := exists_decisionTree_of_realProtocol_engine hm hr h4r hκ
    Tsteps Kdt hdef hYbud hsun P hP
  refine ⟨t, htd, fun z => ?_⟩
  obtain ⟨x, y, rfl, hev⟩ := htev z
  rw [← hev]
  exact hsolv x y

/-- **Logarithmic-factor polynomial-gadget lifting**: for `m ≥ 2` and `δ ∈ (0, 1)` satisfying
`4 ≤ m ^ δ` and the spread threshold at `r = m ^ (1 - δ)`, every `RealProtocol` computing
`f ∘ ind` has depth at least `(δ / 4) * log₂ m * DecisionTree.complexity f`. -/
theorem depth_mul_logb_le_of_sunflower {n m : ℕ} {O : Type*} (hm : 2 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (h4mδ : 4 ≤ (m : ℝ) ^ δ)
    (hsun : spreadThreshold n (1 / 2)
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ (n * (Nat.clog 2 m + 1)) * (4 * (m : ℝ) ^ (1 - δ)) ^ n)⁻¹) ≤
      (m : ℝ) ^ (1 - δ) / 4)
    (f : (Fin n → Bool) → O)
    (P : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (hcomp : ∀ x y, P.run x y = f (ind x y)) :
    (δ / 4) * Real.logb 2 (m : ℝ) * (DecisionTree.complexity f : ℝ) ≤ (P.depth : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := Real.logb_pos (by norm_num) hm_gt1
  by_cases hdf0 : DecisionTree.complexity f = 0
  · rw [hdf0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  have hdf_pos : 1 ≤ DecisionTree.complexity f := Nat.pos_of_ne_zero hdf0
  have hdf_le_n : DecisionTree.complexity f ≤ n := by
    simpa only [Fintype.card_fin] using DecisionTree.complexity_le_card f
  by_cases hP_big : n * (Nat.clog 2 m + 1) < P.depth
  · have hclog_ge : Real.logb 2 (m : ℝ) ≤ (Nat.clog 2 m : ℝ) := by
      have hpow : (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 m := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
      have hll := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm_pos hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hll
    have h1 : (δ / 4) * Real.logb 2 (m : ℝ) * (DecisionTree.complexity f : ℝ) ≤
        1 * ((Nat.clog 2 m + 1 : ℕ) : ℝ) * (n : ℝ) := by
      have h12 : (δ / 4) * Real.logb 2 (m : ℝ) ≤ 1 * ((Nat.clog 2 m + 1 : ℕ) : ℝ) :=
        mul_le_mul (by linarith) (by push_cast; linarith) hlogm_pos.le zero_le_one
      exact mul_le_mul h12 (by exact_mod_cast hdf_le_n) (Nat.cast_nonneg _) (by positivity)
    have hP_r : ((n * (Nat.clog 2 m + 1) : ℕ) : ℝ) ≤ (P.depth : ℝ) := by exact_mod_cast hP_big.le
    push_cast at h1 hP_r
    linarith
  push Not at hP_big
  set Kdt := DecisionTree.complexity f - 1
  have hK1 : Kdt + 1 = DecisionTree.complexity f := by omega
  have hK_le_n : Kdt ≤ n := by omega
  by_contra hlt_P
  push Not at hlt_P
  have hstep : (4 : ℝ) ^ P.depth < ((m : ℝ) ^ δ) ^ (Kdt + 1) := by
    rw [hK1]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlhs : Real.log ((4 : ℝ) ^ P.depth) = 2 * (P.depth : ℝ) * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, Real.log_pow]
      push_cast; ring
    have hrhs : Real.log (((m : ℝ) ^ δ) ^ DecisionTree.complexity f) =
        δ * (DecisionTree.complexity f : ℝ) * Real.log (m : ℝ) := by
      rw [Real.log_pow, Real.log_rpow hm_pos]; ring
    have hlog_lt : Real.log ((4 : ℝ) ^ P.depth) <
        Real.log (((m : ℝ) ^ δ) ^ DecisionTree.complexity f) := by
      rw [hlhs, hrhs]
      rw [Real.logb] at hlt_P
      have hm1' := mul_lt_mul_of_pos_right hlt_P hlog2
      have heq : δ / 4 * (Real.log (m : ℝ) / Real.log 2) *
            (DecisionTree.complexity f : ℝ) * Real.log 2 =
          (1 / 4) * (δ * (DecisionTree.complexity f : ℝ) * Real.log (m : ℝ)) := by
        field_simp [hlog2.ne']
      rw [heq] at hm1'
      have hpos : 0 < δ * (DecisionTree.complexity f : ℝ) * Real.log (m : ℝ) :=
        mul_pos (mul_pos hδ0 (by exact_mod_cast hdf_pos)) (Real.log_pos hm_gt1)
      linarith
    by_contra hge
    push Not at hge
    exact not_le_of_gt hlog_lt (Real.log_le_log (by positivity) hge)
  have hκ_le :
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (n * (Nat.clog 2 m + 1)) * (4 * (m : ℝ) ^ (1 - δ)) ^ n)⁻¹ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ P.depth * (4 * (m : ℝ) ^ (1 - δ)) ^ Kdt)⁻¹ := by
    have h4m1 : (1 : ℝ) ≤ 4 * (m : ℝ) ^ (1 - δ) := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ (1 - δ) := Real.one_le_rpow (by exact_mod_cast hm1) (by linarith)
      linarith
    have hden : (2 : ℝ) ^ P.depth * (4 * (m : ℝ) ^ (1 - δ)) ^ Kdt ≤
        (2 : ℝ) ^ (n * (Nat.clog 2 m + 1)) * (4 * (m : ℝ) ^ (1 - δ)) ^ n :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hP_big)
        (pow_le_pow_right₀ h4m1 hK_le_n) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) hden) (by norm_num)
  have hsun_P := (spreadThreshold_anti_eps n (by norm_num) (by norm_num)
    (by positivity) hκ_le).trans hsun
  obtain ⟨t, htd, htev⟩ := exists_decisionTree_of_realProtocol_scaling hm1 h4mδ P.depth Kdt
    hstep hsun_P (R := fun z o => o = f z) P le_rfl (fun x y => hcomp x y)
  have hcomp_le := (DecisionTree.complexity_le_depth htev).trans htd
  omega

/-- A search problem `R : (Fin n → Bool) → O → Prop` is `W`-*nice* when every invalid output `o`
at `z` (given queried coordinates `J`) is refuted by revealing at most `W` additional coordinates
`J' ⊆ Jᶜ`. -/
def IsNiceSearch {n : ℕ} {O : Type*} (W : ℕ) (R : (Fin n → Bool) → O → Prop) : Prop :=
  ∀ (J : Finset (Fin n)) (z : Fin n → Bool) (o : O), ¬ R z o →
    ∃ J' ⊆ Jᶜ, #J' ≤ W ∧ ∀ z' : Fin n → Bool, (∀ i ∈ J ∪ J', z' i = z i) → ¬ R z' o

/-- **Dimension-independent graduated lifting for `W`-nice search problems**: the spread threshold
depends only on `max Kdt W`, `Tsteps`, and `Kdt` (with zero dependence on the ambient dimension
`n`), yet every `RealProtocol` of depth at most `Tsteps` solving `lift R` yields a decision tree
of depth at most `Kdt` solving `R`. -/
theorem exists_decisionTree_of_nice_graduated {n m : ℕ} {O : Type*} (hm : 1 ≤ m)
    (W : ℕ) {R : (Fin n → Bool) → O → Prop} (hnice : IsNiceSearch W R)
    {δ : ℝ} (h4mδ : 4 ≤ (m : ℝ) ^ δ) (Tsteps Kdt : ℕ)
    (hstep : (4 : ℝ) ^ Tsteps < ((m : ℝ) ^ δ) ^ (Kdt + 1))
    (hsun : spreadThreshold (max Kdt W) (1 / 2)
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ Tsteps * (4 * (m : ℝ) ^ (1 - δ)) ^ Kdt)⁻¹) ≤
      (m : ℝ) ^ (1 - δ) / 4)
    (P : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
    (hP : P.depth ≤ Tsteps) (hsolv : ∀ x y, R (ind x y) (P.run x y)) :
    ∃ t : DecisionTree (Fin n) O, t.depth ≤ Kdt ∧ ∀ z : Fin n → Bool, R z (t.eval z) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set r : ℝ := (m : ℝ) ^ (1 - δ)
  have hr : 0 < r := Real.rpow_pos_of_pos hm_pos _
  have hmr_eq : (m : ℝ) / r = (m : ℝ) ^ δ := by
    dsimp [r]
    rw [div_eq_iff hr.ne', ← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
  have h4r : 4 * r ≤ (m : ℝ) := by
    have h1 : 4 ≤ (m : ℝ) / r := by rwa [hmr_eq]
    linarith [(le_div_iff₀ hr).mp h1]
  have hrm : r ≤ (m : ℝ) := by linarith
  have hdef : (4 : ℝ) ^ Tsteps < ((m : ℝ) / r) ^ (Kdt + 1) := by rwa [hmr_eq]
  set κ : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt)⁻¹
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hYbud : (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt * (2 * κ) ≤ 1 := by
    dsimp [κ]
    have hne : (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt ≠ 0 := by positivity
    field_simp [hne]; exact le_rfl
  have h4r_ge1 : (1 : ℝ) ≤ 4 * r := by
    have h1 : (1 : ℝ) ≤ spreadThreshold (max Kdt W) (1 / 2) κ := by
      unfold spreadThreshold
      have hlog_nn : 0 ≤ Real.log (max (((max Kdt W : ℕ) : ℝ) / κ) 1) :=
        Real.log_nonneg (le_max_right _ _)
      have hA : 5 ≤ (Real.log (max (((max Kdt W : ℕ) : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ) := by
        linarith
      have hlogA : 0 ≤ Real.log
          ((2 : ℝ) ^ 24 * ((Real.log (max (((max Kdt W : ℕ) : ℝ) / κ) 1) + 5) / (1 / 2 : ℝ))) :=
        Real.log_nonneg (by linarith)
      nlinarith
    linarith
  suffices hwalk : ∀ (Q : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O)
      (s : ℕ) (J : Finset (Fin n)) (ρJ : Fin n → Bool)
      (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)),
      s + Q.depth ≤ Tsteps →
      (∀ x ∈ X, ∀ y ∈ Y, R (ind x y) (Q.run x y)) →
      X.Nonempty →
      (∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ J, x i = x' i) →
      (∀ x ∈ X, ∀ y ∈ Y, ∀ i ∈ J, ind x y i = ρJ i) →
      IsDense r Jᶜ X →
      (m : ℝ) ^ n ≤ (4 : ℝ) ^ s * r ^ #J * (#X : ℝ) →
      (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * (#Y : ℝ) →
      ∃ T : DecisionTree (Fin n) O, #J + T.depth ≤ Kdt ∧
        ∀ z : Fin n → Bool, (∀ i ∈ J, z i = ρJ i) → R z (T.eval z) by
    have hX0_ne : (univ : Finset (Fin n → Fin m)).Nonempty :=
      univ_nonempty_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    obtain ⟨T, hTd, hTev⟩ := hwalk P 0 ∅ (fun _ => false) univ univ (by simpa using hP)
      (fun x _ y _ => hsolv x y) hX0_ne (by simp) (by simp) (isDense_univ hr.le hrm _)
      (by simp) (by simp [← pow_mul, mul_comm])
    exact ⟨T, by simpa using hTd, fun z => hTev z (by simp)⟩
  intro Q
  induction Q with
  | leaf out =>
    intro s J ρJ X Y hs hQsolv hXne hXfix hXYfix hXdense hXcard hYcard
    have hs_le : s ≤ Tsteps := by simp only [RealProtocol.depth_leaf, add_zero] at hs; exact hs
    have hJ_le : #J ≤ Kdt := card_fixed_le_of_alice_invariant hm hr hrm hs_le hdef hXfix hXcard
    refine ⟨.leaf out, by simpa [DecisionTree.depth_leaf] using hJ_le, fun z hzJ => ?_⟩
    by_contra hnotR
    obtain ⟨J', hJ'sub, hJ'W, hblock⟩ := hnice J z out hnotR
    have hY_κ : κ * (2 : ℝ) ^ (n * m) ≤ (#Y : ℝ) := by
      have h1 : (2 : ℝ) ^ s * (4 * r) ^ #J ≤ (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hs_le) (pow_le_pow_right₀ h4r_ge1 hJ_le)
          (by positivity) (by positivity)
      have h2 : (2 : ℝ) ^ s * (4 * r) ^ #J * κ ≤ 1 := by
        have h3 := (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * κ)).trans hYbud
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * κ by positivity]
      have hmul := mul_le_mul_of_nonneg_left hYcard hκ.le
      calc κ * (2 : ℝ) ^ (n * m)
          ≤ ((2 : ℝ) ^ s * (4 * r) ^ #J * κ) * (#Y : ℝ) := by linarith
        _ ≤ 1 * (#Y : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = (#Y : ℝ) := one_mul _
    have hsun_W : spreadThreshold W (1 / 2) κ ≤ r :=
      (spreadThreshold_mono_w (le_max_right Kdt W) (by norm_num) (by norm_num) hκ).trans
        (by linarith)
    obtain ⟨x, hx, hdfull⟩ := exists_x_d_full_range_of_isDense hXne hXdense hκ hY_κ hsun_W
    obtain ⟨y, hy, hxy⟩ := hdfull J' hJ'sub hJ'W z
    have hag : ∀ i ∈ J ∪ J', ind x y i = z i := by
      intro i hi
      rcases mem_union.mp hi with hiJ | hiJ'
      · rw [hXYfix x hx y hy i hiJ, hzJ i hiJ]
      · exact hxy i hiJ'
    exact hblock (ind x y) hag (hQsolv x hx y hy)
  | split aFn bFn lo hi ihLo ihHi =>
    intro s J ρJ X Y hs hQsolv hXne hXfix hXYfix hXdense hXcard hYcard
    have hs1 : s + 1 ≤ Tsteps := by simp only [RealProtocol.depth_split] at hs; omega
    have hJ_le : #J ≤ Kdt :=
      card_fixed_le_of_alice_invariant hm hr hrm (by omega) hdef hXfix hXcard
    have hYne : Y.Nonempty := by
      have hpos : (0 : ℝ) < (#Y : ℝ) := by
        by_contra hle; push Not at hle
        have h0 : (#Y : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hYcard
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (n * m) by positivity]
      exact card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨goHi, X₁, Y₁, hX₁_sub, hY₁_sub, hX₁_ne, _, hX₁_half, hY₁_half, hroute⟩ :=
      exists_half_subrect_of_realSplit X Y hXne hYne aFn bFn
    have hX₁_dense : IsDense (r / 2) Jᶜ X₁ :=
      hXdense.of_subset hr.le (by norm_num) hX₁_sub (by exact_mod_cast hX₁_half)
    have hY₁_card : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (#Y₁ : ℝ) := by
      have hY_r : (#Y : ℝ) ≤ 2 * (#Y₁ : ℝ) := by exact_mod_cast hY₁_half
      calc (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * (#Y : ℝ) := hYcard
        _ ≤ (2 : ℝ) ^ s * (4 * r) ^ #J * (2 * (#Y₁ : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (#Y₁ : ℝ) := by rw [pow_succ]; ring
    have hY₁_2κ : 2 * κ * (2 : ℝ) ^ (n * m) ≤ (#Y₁ : ℝ) := by
      have h1 : (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J ≤ (2 : ℝ) ^ Tsteps * (4 * r) ^ Kdt :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hs1) (pow_le_pow_right₀ h4r_ge1 hJ_le)
          (by positivity) (by positivity)
      have h2 := (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * κ)).trans hYbud
      have hmul := mul_le_mul_of_nonneg_left hY₁_card (by positivity : 0 ≤ 2 * κ)
      calc 2 * κ * (2 : ℝ) ^ (n * m)
          ≤ ((2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (2 * κ)) * (#Y₁ : ℝ) := by linarith
        _ ≤ 1 * (#Y₁ : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = (#Y₁ : ℝ) := one_mul _
    obtain ⟨L, hL⟩ := exists_pieces hr Jᶜ X₁
    have hK_pieces : ∀ q ∈ L, #q.I ≤ Kdt := by
      intro q hqL
      have hdisj : Disjoint J q.I := subset_compl_iff_disjoint_left.mp (hL.I_subset q hqL)
      have hJp_card : #(J ∪ q.I) = #J + #q.I := card_union_of_disjoint hdisj
      have hJp_fix : ∀ x ∈ q.P, ∀ x' ∈ q.P, ∀ i ∈ J ∪ q.I, x i = x' i := by
        intro x hx x' hx' i hi
        rcases mem_union.mp hi with hiJ | hiI
        · exact hXfix x (hX₁_sub (hL.subset q hqL hx)) x' (hX₁_sub (hL.subset q hqL hx')) i hiJ
        · rw [hL.fixed q hqL x hx i hiI, hL.fixed q hqL x' hx' i hiI]
      have hJp_Xcard : (m : ℝ) ^ n ≤ (4 : ℝ) ^ (s + 1) * r ^ #(J ∪ q.I) * (#q.P : ℝ) := by
        have hX_r : (#X : ℝ) ≤ 2 * (#X₁ : ℝ) := by exact_mod_cast hX₁_half
        have hP_r : (#X₁ : ℝ) ≤ 2 * (#q.P : ℝ) * r ^ #q.I := hL.card_le q hqL
        calc (m : ℝ) ^ n ≤ (4 : ℝ) ^ s * r ^ #J * (#X : ℝ) := hXcard
          _ ≤ (4 : ℝ) ^ s * r ^ #J * (2 * (2 * (#q.P : ℝ) * r ^ #q.I)) := by gcongr; linarith
          _ = (4 : ℝ) ^ (s + 1) * r ^ #(J ∪ q.I) * (#q.P : ℝ) := by
              rw [hJp_card, pow_succ, pow_add]; ring
      have hle := card_fixed_le_of_alice_invariant hm hr hrm hs1 hdef hJp_fix hJp_Xcard
      omega
    have hsun_K : spreadThreshold Kdt (1 / 2) κ ≤ (r / 2) / 2 :=
      (spreadThreshold_mono_w (le_max_left Kdt W) (by norm_num) (by norm_num) hκ).trans
        (by linarith)
    obtain ⟨q, hqL, hqGood⟩ := exists_goodPiece_graduated_of_sunflower hr (by positivity) hκ
      hX₁_ne hX₁_dense hL hK_pieces hY₁_2κ hsun_K
    have hqsub : q.P ⊆ X₁ := hL.subset q hqL
    have hdisj : Disjoint J q.I := subset_compl_iff_disjoint_left.mp (hL.I_subset q hqL)
    set J' := J ∪ q.I
    have hJ'_card : #J' = #J + #q.I := card_union_of_disjoint hdisj
    have hqP_ne : q.P.Nonempty := by
      have hX₁_pos : (0 : ℝ) < (#X₁ : ℝ) := by exact_mod_cast card_pos.mpr hX₁_ne
      have hc := hL.card_le q hqL
      refine card_pos.mp (Nat.cast_pos (α := ℝ).mp ?_)
      by_contra hle; push Not at hle
      have h0 : (#q.P : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero, zero_mul] at hc; linarith
    have hqP_fix : ∀ x ∈ q.P, ∀ x' ∈ q.P, ∀ i ∈ J', x i = x' i := by
      intro x hx x' hx' i hi
      rcases mem_union.mp hi with hiJ | hiI
      · exact hXfix x (hX₁_sub (hqsub hx)) x' (hX₁_sub (hqsub hx')) i hiJ
      · rw [hL.fixed q hqL x hx i hiI, hL.fixed q hqL x' hx' i hiI]
    have hqP_dense : IsDense r J'ᶜ q.P := by
      simpa only [J', compl_union, ← sdiff_eq_inter_compl] using hL.dense q hqL
    have hqP_card : (m : ℝ) ^ n ≤ (4 : ℝ) ^ (s + 1) * r ^ #J' * (#q.P : ℝ) := by
      have hX_r : (#X : ℝ) ≤ 2 * (#X₁ : ℝ) := by exact_mod_cast hX₁_half
      have hP_r : (#X₁ : ℝ) ≤ 2 * (#q.P : ℝ) * r ^ #q.I := hL.card_le q hqL
      calc (m : ℝ) ^ n ≤ (4 : ℝ) ^ s * r ^ #J * (#X : ℝ) := hXcard
        _ ≤ (4 : ℝ) ^ s * r ^ #J * (2 * (2 * (#q.P : ℝ) * r ^ #q.I)) := by gcongr; linarith
        _ = (4 : ℝ) ^ (s + 1) * r ^ #J' * (#q.P : ℝ) := by
            rw [hJ'_card, pow_succ, pow_add]; ring
    have hcont : ∀ β : Fin n → Bool,
        let ρ' : Fin n → Bool := fun i => if i ∈ J then ρJ i else β i
        ∃ T_β : DecisionTree (Fin n) O, #J' + T_β.depth ≤ Kdt ∧
          ∀ z : Fin n → Bool, (∀ i ∈ J', z i = ρ' i) → R z (T_β.eval z) := by
      intro β
      set Y_β := allowing Y₁ q.I q.α β
      set ρ' : Fin n → Bool := fun i => if i ∈ J then ρJ i else β i
      have hY_β_card : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J' * (#Y_β : ℝ) := by
        calc (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * (#Y₁ : ℝ) := hY₁_card
          _ ≤ (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J * ((#Y_β : ℝ) * (4 * r) ^ #q.I) := by
              gcongr; exact hqGood β
          _ = (2 : ℝ) ^ (s + 1) * (4 * r) ^ #J' * (#Y_β : ℝ) := by
              rw [hJ'_card, pow_add]; ring
      have hXY_β_fix : ∀ x ∈ q.P, ∀ y ∈ Y_β, ∀ i ∈ J', ind x y i = ρ' i := by
        intro x hx y hy i hi
        rcases mem_union.mp hi with hiJ | hiI
        · rw [show ρ' i = ρJ i by simp [ρ', hiJ]]
          exact hXYfix x (hX₁_sub (hqsub hx)) y (hY₁_sub (mem_filter.mp hy).1) i hiJ
        · have hnotJ : i ∉ J := fun hJ => disjoint_left.mp hdisj hJ hiI
          rw [show ρ' i = β i by simp [ρ', hnotJ], ind_apply, hL.fixed q hqL x hx i hiI]
          exact (mem_filter.mp hy).2 i hiI
      cases hgo : goHi
      · have hs_lo : (s + 1) + lo.depth ≤ Tsteps := by
          simp only [RealProtocol.depth_split] at hs; omega
        have hlo_solv : ∀ x ∈ q.P, ∀ y ∈ Y_β, R (ind x y) (lo.run x y) := by
          intro x hx y hy
          have hrt := hroute x (hqsub hx) y (mem_filter.mp hy).1
          rw [hgo] at hrt
          simp only [Bool.false_eq_true, ↓reduceIte] at hrt
          have h1 := hQsolv x (hX₁_sub (hqsub hx)) y (hY₁_sub (mem_filter.mp hy).1)
          change R (ind x y) (if bFn y ≤ aFn x then hi.run x y else lo.run x y) at h1
          rwa [ite_eq_right (not_le.mpr hrt)] at h1
        exact ihLo (s + 1) J' ρ' q.P Y_β hs_lo hlo_solv hqP_ne hqP_fix hXY_β_fix
          hqP_dense hqP_card hY_β_card
      · have hs_hi : (s + 1) + hi.depth ≤ Tsteps := by
          simp only [RealProtocol.depth_split] at hs; omega
        have hhi_solv : ∀ x ∈ q.P, ∀ y ∈ Y_β, R (ind x y) (hi.run x y) := by
          intro x hx y hy
          have hrt := hroute x (hqsub hx) y (mem_filter.mp hy).1
          rw [hgo] at hrt
          simp only [↓reduceIte] at hrt
          have h1 := hQsolv x (hX₁_sub (hqsub hx)) y (hY₁_sub (mem_filter.mp hy).1)
          change R (ind x y) (if bFn y ≤ aFn x then hi.run x y else lo.run x y) at h1
          rwa [ite_eq_left hrt] at h1
        exact ihHi (s + 1) J' ρ' q.P Y_β hs_hi hhi_solv hqP_ne hqP_fix hXY_β_fix
          hqP_dense hqP_card hY_β_card
    choose contTree hcont_spec using hcont
    let fullTree : DecisionTree (Fin n) O := DecisionTree.graft q.I.toList contTree ρJ
    refine ⟨fullTree, ?_, ?_⟩
    · have hmax_d : ∀ β, (contTree β).depth ≤ Kdt - #J' := fun β => by
        have := (hcont_spec β).1; omega
      have hJ'_le : #J' ≤ Kdt := by have := (hcont_spec ρJ).1; omega
      have hd := DecisionTree.depth_graft_le q.I.toList contTree ρJ hmax_d
      rw [length_toList] at hd
      dsimp [fullTree]; omega
    · intro z hzJ
      set β : Fin n → Bool := fun j => if j ∈ q.I.toList then z j else ρJ j
      have hzJ' : ∀ i ∈ J', z i = if i ∈ J then ρJ i else β i := by
        intro i hi
        rcases mem_union.mp hi with hiJ | hiI
        · simp [hiJ, hzJ i hiJ]
        · have hnotJ : i ∉ J := fun hJ => disjoint_left.mp hdisj hJ hiI
          simp [hnotJ, β, hiI]
      dsimp only [fullTree]
      rw [DecisionTree.eval_graft]
      exact (hcont_spec β).2 z hzJ'

end NearLinearAndScalingLifting

section RandomizedLiftingAndFourier

variable {n m : ℕ} {O : Type*}

/-- Public-coin communication protocol simulating a randomized decision tree on `ind x y`:
Alice and Bob use public randomness to draw a decision tree `t` from `μ` and run
`ofDecisionTree t`. -/
noncomputable def ofRandomizedDecisionTree (μ : RandomizedDecisionTree (Fin n) O) :
    PublicCoin (Fin n → Fin m) (Fin n → Fin m → Bool) O :=
  (Probability.PMF.ofStdSimplex μ).map (ofDecisionTree (m := m))

theorem errorProb_ofRandomizedDecisionTree (μ : RandomizedDecisionTree (Fin n) O)
    (f : (Fin n → Bool) → O) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (ofRandomizedDecisionTree (m := m) μ).errorProb (fun x y o => f (ind x y) = o) x y =
      μ.errorProb f (ind x y) := by
  unfold PublicCoin.errorProb Probability.PMF.errorProb ofRandomizedDecisionTree
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : ofDecisionTree ⁻¹' {p : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) O |
        ¬ f (ind x y) = p.run x y} =
      {t : DecisionTree (Fin n) O | ¬ t.eval (ind x y) = f (ind x y)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, run_ofDecisionTree, eq_comm]
  rw [hpre, Probability.PMF.toOuterMeasure_toReal_ofStdSimplex_setOf]
  simp only [not_not]
  rfl

theorem depth_ofRandomizedDecisionTree_le (μ : RandomizedDecisionTree (Fin n) O) :
    (ofRandomizedDecisionTree (m := m) μ).depth ≤ (μ.depth * (Nat.clog 2 m + 1) : ℕ) := by
  refine Probability.PMF.maxCost_map_le_of_le Protocol.depth _ _ fun t ht => ?_
  have ht' : t ∈ μ.weights.support := by
    rw [PMF.mem_support_iff, Probability.PMF.ofStdSimplex_apply] at ht
    exact Finsupp.mem_support_iff.mpr fun h0 => ht (by rw [h0, ENNReal.ofReal_zero])
  exact (depth_ofDecisionTree_le t).trans
    (Nat.mul_le_mul_right _ (RandomizedDecisionTree.depth_le_depth ht'))

/-- **Bounded-error randomized simulation upper bound**: for any error budget `ε ≥ 0` and function
`f`, public-coin communication complexity of `f ∘ ind` is at most
`randomizedComplexity ε f * (⌈log₂ m⌉ + 1)`. -/
theorem publicCoin_ecomplexityFun_lift_le (ε : ℝ≥0) (f : (Fin n → Bool) → O) :
    PublicCoin.ecomplexityFun (ε : ℝ)
        (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => f (ind x y)) ≤
      (QueryComplexity.randomizedComplexity ε f * (Nat.clog 2 m + 1) : ℕ) := by
  obtain ⟨μ, hμ, hμd⟩ := QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) f
  have hsolv : (ofRandomizedDecisionTree (m := m) μ).Solves (ε : ℝ)
      (fun x y o => f (ind x y) = o) Set.univ Set.univ := fun x _ y _ => by
    rw [errorProb_ofRandomizedDecisionTree]
    exact hμ (ind x y)
  refine (PublicCoin.ecomplexity_le_depth hsolv).trans ?_
  rw [← hμd]
  exact depth_ofRandomizedDecisionTree_le μ

/-- **Zero-error public-coin near-linear lifting**: at near-linear gadget size
`m ≥ nearLinearGadgetMin n`, zero-error public-coin communication complexity of `f ∘ ind` is at
least `DecisionTree.complexity f`. -/
theorem complexity_le_publicCoin_zero_lift_nearLinear (hm_lin : nearLinearGadgetMin n ≤ m)
    (f : (Fin n → Bool) → O) :
    ((DecisionTree.complexity f : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun 0
        (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => f (ind x y)) := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  obtain ⟨p, hp⟩ := μ.support_nonempty
  have hp_comp : ∀ x y, p.run x y = f (ind x y) := by
    intro x y
    have h0 : μ.errorProb (fun x y o => f (ind x y) = o) x y = 0 :=
      le_antisymm (hμ x trivial y trivial) PublicCoin.errorProb_nonneg
    by_contra hne
    have hpos : 0 < μ.errorProb (fun x y o => f (ind x y) = o) x y := by
      unfold PublicCoin.errorProb Probability.PMF.errorProb
      exact (Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr ⟨p, Ne.symm hne, hp⟩
    linarith
  have h1 := complexity_le_realProtocol_depth_nearLinear hm_lin f (RealProtocol.ofProtocol p)
    fun x y => by rw [RealProtocol.run_ofProtocol]; exact hp_comp x y
  rw [RealProtocol.depth_ofProtocol] at h1
  exact (Nat.cast_le.mpr h1).trans (PublicCoin.depth_le_depth hp)

/-- **Zero-error private-coin near-linear lifting**: at near-linear gadget size
`m ≥ nearLinearGadgetMin n`, zero-error private-coin communication complexity of `f ∘ ind` is at
least `DecisionTree.complexity f`. -/
theorem complexity_le_privateCoin_zero_lift_nearLinear (hm_lin : nearLinearGadgetMin n ≤ m)
    (f : (Fin n → Bool) → O) :
    ((DecisionTree.complexity f : ℕ) : ℕ∞) ≤
      PrivateCoin.ecomplexityFun 0
        (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => f (ind x y)) :=
  (complexity_le_publicCoin_zero_lift_nearLinear hm_lin f).trans
    PublicCoin.ecomplexityFun_le_privateCoin

/-- **Monochromatic leaf-rectangle extraction**: for any deterministic protocol `p` on finite sets
`X × Y`, any `E ⊆ X × Y`, and any target output `b`, some `b`-monochromatic combinatorial rectangle
`X' × Y'` captures at least a `2 ^ (-p.depth)` fraction of the `b`-labelled pairs in `E`. -/
theorem Protocol.exists_monochromatic_rect {X Y Z : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p : Protocol X Y Z) (E : Finset (X × Y)) (b : Z) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      (∀ x ∈ X', ∀ y ∈ Y', p.run x y = b) ∧
      #(E.filter fun q => p.run q.1 q.2 = b) ≤ 2 ^ p.depth * #((X' ×ˢ Y') ∩ E) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  induction p generalizing E with
  | output z =>
    by_cases hzb : z = b
    · subst hzb
      refine ⟨univ, univ, fun _ _ _ _ => rfl, ?_⟩
      simp only [Protocol.run_output, Protocol.depth_output, pow_zero, one_mul, filter_true]
      have hinter : (univ ×ˢ univ) ∩ E = E := inter_eq_right.mpr (subset_univ _)
      rw [hinter]
    · refine ⟨∅, ∅, fun _ hx => absurd hx (notMem_empty _), ?_⟩
      simp [hzb]
  | alice send p₀ p₁ ih₀ ih₁ =>
    set E₀ := E.filter fun q => send q.1 = false
    set E₁ := E.filter fun q => send q.1 = true
    have hsplit : #(E.filter fun q => (Protocol.alice send p₀ p₁).run q.1 q.2 = b) =
        #(E₀.filter fun q => p₀.run q.1 q.2 = b) + #(E₁.filter fun q => p₁.run q.1 q.2 = b) := by
      have hpart := card_filter_add_card_filter_not
        (s := E.filter fun q => (Protocol.alice send p₀ p₁).run q.1 q.2 = b)
        (fun q => send q.1 = false)
      have h0 : (E.filter fun q => (Protocol.alice send p₀ p₁).run q.1 q.2 = b).filter
            (fun q => send q.1 = false) = E₀.filter fun q => p₀.run q.1 q.2 = b := by
        ext q; simp only [E₀, mem_filter, Protocol.run_alice]
        cases hsq : send q.1 <;> simp [hsq]
      have h1 : (E.filter fun q => (Protocol.alice send p₀ p₁).run q.1 q.2 = b).filter
            (fun q => ¬ send q.1 = false) = E₁.filter fun q => p₁.run q.1 q.2 = b := by
        ext q; simp only [E₁, mem_filter, Protocol.run_alice]
        cases hsq : send q.1 <;> simp [hsq]
      rw [h0, h1] at hpart
      exact hpart.symm
    by_cases hcmp : #(E₁.filter fun q => p₁.run q.1 q.2 = b) ≤
        #(E₀.filter fun q => p₀.run q.1 q.2 = b)
    · obtain ⟨X', Y', hmono, hcard⟩ := ih₀ E₀
      refine ⟨X'.filter fun x => send x = false, Y', fun x hx y hy => ?_, ?_⟩
      · obtain ⟨hx', hsx⟩ := mem_filter.mp hx
        simp only [Protocol.run_alice, hsx, Bool.cond_false]
        exact hmono x hx' y hy
      · have hsub : (X' ×ˢ Y') ∩ E₀ ⊆ ((X'.filter fun x => send x = false) ×ˢ Y') ∩ E := by
          intro q hq
          obtain ⟨hXY, hE₀⟩ := mem_inter.mp hq
          obtain ⟨hx', hy'⟩ := mem_product.mp hXY
          obtain ⟨hqE, hsq⟩ := mem_filter.mp hE₀
          exact mem_inter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx', hsq⟩, hy'⟩, hqE⟩
        have hpow : 2 * 2 ^ p₀.depth ≤ 2 ^ (Protocol.alice send p₀ p₁).depth := by
          rw [Protocol.depth_alice, pow_succ']
          exact Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _))
        have hc := card_le_card hsub
        calc #(E.filter fun q => (Protocol.alice send p₀ p₁).run q.1 q.2 = b)
            ≤ 2 * #(E₀.filter fun q => p₀.run q.1 q.2 = b) := by omega
          _ ≤ 2 * (2 ^ p₀.depth * #((X' ×ˢ Y') ∩ E₀)) := Nat.mul_le_mul_left 2 hcard
          _ = (2 * 2 ^ p₀.depth) * #((X' ×ˢ Y') ∩ E₀) := by ring
          _ ≤ 2 ^ (Protocol.alice send p₀ p₁).depth *
                #(((X'.filter fun x => send x = false) ×ˢ Y') ∩ E) := Nat.mul_le_mul hpow hc
    · obtain ⟨X', Y', hmono, hcard⟩ := ih₁ E₁
      refine ⟨X'.filter fun x => send x = true, Y', fun x hx y hy => ?_, ?_⟩
      · obtain ⟨hx', hsx⟩ := mem_filter.mp hx
        simp only [Protocol.run_alice, hsx, Bool.cond_true]
        exact hmono x hx' y hy
      · have hsub : (X' ×ˢ Y') ∩ E₁ ⊆ ((X'.filter fun x => send x = true) ×ˢ Y') ∩ E := by
          intro q hq
          obtain ⟨hXY, hE₁⟩ := mem_inter.mp hq
          obtain ⟨hx', hy'⟩ := mem_product.mp hXY
          obtain ⟨hqE, hsq⟩ := mem_filter.mp hE₁
          exact mem_inter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx', hsq⟩, hy'⟩, hqE⟩
        have hpow : 2 * 2 ^ p₁.depth ≤ 2 ^ (Protocol.alice send p₀ p₁).depth := by
          rw [Protocol.depth_alice, pow_succ']
          exact Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))
        have hc := card_le_card hsub
        calc #(E.filter fun q => (Protocol.alice send p₀ p₁).run q.1 q.2 = b)
            ≤ 2 * #(E₁.filter fun q => p₁.run q.1 q.2 = b) := by omega
          _ ≤ 2 * (2 ^ p₁.depth * #((X' ×ˢ Y') ∩ E₁)) := Nat.mul_le_mul_left 2 hcard
          _ = (2 * 2 ^ p₁.depth) * #((X' ×ˢ Y') ∩ E₁) := by ring
          _ ≤ 2 ^ (Protocol.alice send p₀ p₁).depth *
                #(((X'.filter fun x => send x = true) ×ˢ Y') ∩ E) := Nat.mul_le_mul hpow hc
  | bob send p₀ p₁ ih₀ ih₁ =>
    set E₀ := E.filter fun q => send q.2 = false
    set E₁ := E.filter fun q => send q.2 = true
    have hsplit : #(E.filter fun q => (Protocol.bob send p₀ p₁).run q.1 q.2 = b) =
        #(E₀.filter fun q => p₀.run q.1 q.2 = b) + #(E₁.filter fun q => p₁.run q.1 q.2 = b) := by
      have hpart := card_filter_add_card_filter_not
        (s := E.filter fun q => (Protocol.bob send p₀ p₁).run q.1 q.2 = b)
        (fun q => send q.2 = false)
      have h0 : (E.filter fun q => (Protocol.bob send p₀ p₁).run q.1 q.2 = b).filter
            (fun q => send q.2 = false) = E₀.filter fun q => p₀.run q.1 q.2 = b := by
        ext q; simp only [E₀, mem_filter, Protocol.run_bob]
        cases hsq : send q.2 <;> simp [hsq]
      have h1 : (E.filter fun q => (Protocol.bob send p₀ p₁).run q.1 q.2 = b).filter
            (fun q => ¬ send q.2 = false) = E₁.filter fun q => p₁.run q.1 q.2 = b := by
        ext q; simp only [E₁, mem_filter, Protocol.run_bob]
        cases hsq : send q.2 <;> simp [hsq]
      rw [h0, h1] at hpart
      exact hpart.symm
    by_cases hcmp : #(E₁.filter fun q => p₁.run q.1 q.2 = b) ≤
        #(E₀.filter fun q => p₀.run q.1 q.2 = b)
    · obtain ⟨X', Y', hmono, hcard⟩ := ih₀ E₀
      refine ⟨X', Y'.filter fun y => send y = false, fun x hx y hy => ?_, ?_⟩
      · obtain ⟨hy', hsy⟩ := mem_filter.mp hy
        simp only [Protocol.run_bob, hsy, Bool.cond_false]
        exact hmono x hx y hy'
      · have hsub : (X' ×ˢ Y') ∩ E₀ ⊆ (X' ×ˢ (Y'.filter fun y => send y = false)) ∩ E := by
          intro q hq
          obtain ⟨hXY, hE₀⟩ := mem_inter.mp hq
          obtain ⟨hx', hy'⟩ := mem_product.mp hXY
          obtain ⟨hqE, hsq⟩ := mem_filter.mp hE₀
          exact mem_inter.mpr ⟨mem_product.mpr ⟨hx', mem_filter.mpr ⟨hy', hsq⟩⟩, hqE⟩
        have hpow : 2 * 2 ^ p₀.depth ≤ 2 ^ (Protocol.bob send p₀ p₁).depth := by
          rw [Protocol.depth_bob, pow_succ']
          exact Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _))
        have hc := card_le_card hsub
        calc #(E.filter fun q => (Protocol.bob send p₀ p₁).run q.1 q.2 = b)
            ≤ 2 * #(E₀.filter fun q => p₀.run q.1 q.2 = b) := by omega
          _ ≤ 2 * (2 ^ p₀.depth * #((X' ×ˢ Y') ∩ E₀)) := Nat.mul_le_mul_left 2 hcard
          _ = (2 * 2 ^ p₀.depth) * #((X' ×ˢ Y') ∩ E₀) := by ring
          _ ≤ 2 ^ (Protocol.bob send p₀ p₁).depth *
                #((X' ×ˢ (Y'.filter fun y => send y = false)) ∩ E) := Nat.mul_le_mul hpow hc
    · obtain ⟨X', Y', hmono, hcard⟩ := ih₁ E₁
      refine ⟨X', Y'.filter fun y => send y = true, fun x hx y hy => ?_, ?_⟩
      · obtain ⟨hy', hsy⟩ := mem_filter.mp hy
        simp only [Protocol.run_bob, hsy, Bool.cond_true]
        exact hmono x hx y hy'
      · have hsub : (X' ×ˢ Y') ∩ E₁ ⊆ (X' ×ˢ (Y'.filter fun y => send y = true)) ∩ E := by
          intro q hq
          obtain ⟨hXY, hE₁⟩ := mem_inter.mp hq
          obtain ⟨hx', hy'⟩ := mem_product.mp hXY
          obtain ⟨hqE, hsq⟩ := mem_filter.mp hE₁
          exact mem_inter.mpr ⟨mem_product.mpr ⟨hx', mem_filter.mpr ⟨hy', hsq⟩⟩, hqE⟩
        have hpow : 2 * 2 ^ p₁.depth ≤ 2 ^ (Protocol.bob send p₀ p₁).depth := by
          rw [Protocol.depth_bob, pow_succ']
          exact Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))
        have hc := card_le_card hsub
        calc #(E.filter fun q => (Protocol.bob send p₀ p₁).run q.1 q.2 = b)
            ≤ 2 * #(E₁.filter fun q => p₁.run q.1 q.2 = b) := by omega
          _ ≤ 2 * (2 ^ p₁.depth * #((X' ×ˢ Y') ∩ E₁)) := Nat.mul_le_mul_left 2 hcard
          _ = (2 * 2 ^ p₁.depth) * #((X' ×ˢ Y') ∩ E₁) := by ring
          _ ≤ 2 ^ (Protocol.bob send p₀ p₁).depth *
                #((X' ×ˢ (Y'.filter fun y => send y = true)) ∩ E) := Nat.mul_le_mul hpow hc

/-- Exact fiber size of `ind x · = z`: for every pointer vector `x` and target `z`, exactly a
`2 ^ (-n)` fraction of Bob's tables satisfy `ind x y = z`. -/
private theorem two_pow_mul_card_bob_fiber (x : Fin n → Fin m) (z : Fin n → Bool) :
    2 ^ n * #(univ.filter fun y : Fin n → Fin m → Bool => ind x y = z) = 2 ^ (n * m) := by
  classical
  let e : (Fin n → Bool) × {y : Fin n → Fin m → Bool // ind x y = z} ≃
      (Fin n → Fin m → Bool) :=
    { toFun := fun p i a => if a = x i then p.1 i else p.2.1 i a
      invFun := fun w =>
        (fun i => w i (x i),
         ⟨fun i a => if a = x i then z i else w i a, by funext i; simp [ind]⟩)
      left_inv := fun ⟨u, ⟨y, hy⟩⟩ => by
        refine Prod.ext (by funext i; simp) (Subtype.ext ?_)
        funext i a
        by_cases ha : a = x i
        · subst ha; simpa [ind] using (congrFun hy i).symm
        · simp [ha]
      right_inv := fun w => by
        funext i a
        by_cases ha : a = x i
        · subst ha; simp
        · simp [ha] }
  have h1 := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm m n] at h1
  have hcoe : Fintype.card {y : Fin n → Fin m → Bool // ind x y = z} =
      #(univ.filter fun y : Fin n → Fin m → Bool => ind x y = z) := by
    rw [Fintype.card_subtype]
  rwa [hcoe] at h1

/-- A public-coin protocol decides `f ∘ ind` with one-sided error at most `ε` on `b`-inputs:
it outputs `b` with probability at least `1 - ε` whenever `f (ind x y) = b`, and never outputs
`b` whenever `f (ind x y) ≠ b`. -/
def PublicCoin.IsOneSidedFor (μ : PublicCoin (Fin n → Fin m) (Fin n → Fin m → Bool) Bool)
    (ε : ℝ) (f : BooleanFunction n) (b : Bool) : Prop :=
  (∀ x y, f (ind x y) = b → μ.errorProb (fun _ _ o => o = b) x y ≤ ε) ∧
  (∀ x y, f (ind x y) ≠ b → μ.errorProb (fun _ _ o => o = !b) x y = 0)

/-- A private-coin protocol decides `f ∘ ind` with one-sided error at most `ε` on `b`-inputs. -/
def PrivateCoin.IsOneSidedFor {a bBits : ℕ}
    (P : PrivateCoin a bBits (Fin n → Fin m) (Fin n → Fin m → Bool) Bool)
    (ε : ℝ) (f : BooleanFunction n) (b : Bool) : Prop :=
  PublicCoin.IsOneSidedFor P.toPublicCoin ε f b

/-- **One-sided randomized query-to-communication lifting**: if a public-coin protocol `μ` of depth
at most `c` decides `f ∘ ind` with one-sided error `ε ∈ [0, 1)` on `b`-inputs, and
`spreadThreshold n (1 / 2) ((1 - ε) / (2 * 2 ^ (c + n))) ≤ r`, then
`(m / r) ^ C_b(f) ≤ 2 ^ (c + 1) / (1 - ε)`. -/
theorem pow_certificateComplexityFor_le_of_oneSided_publicCoin
    {f : BooleanFunction n} {b : Bool} {ε r : ℝ} {c : ℕ}
    {μ : PublicCoin (Fin n → Fin m) (Fin n → Fin m → Bool) Bool}
    (hm : 1 ≤ m) (hr : 0 < r) (hrm : r ≤ (m : ℝ)) (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hdepth : μ.depth ≤ c) (hμ : PublicCoin.IsOneSidedFor μ ε f b)
    (hsun : spreadThreshold n (1 / 2) ((1 - ε) / (2 * (2 : ℝ) ^ (c + n))) ≤ r) :
    ((m : ℝ) / r) ^ (QueryComplexity.certificateComplexityFor f b) ≤
      (2 : ℝ) ^ (c + 1) / (1 - ε) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1ε : 0 < 1 - ε := by linarith
  have hmr1 : (1 : ℝ) ≤ (m : ℝ) / r := (one_le_div hr).mpr hrm
  suffices hpoint : ∀ z : BitString n, f z = b →
      ∃ I : Finset (Fin n), QueryComplexity.IsCertificate f z I ∧
        ((m : ℝ) / r) ^ #I ≤ (2 : ℝ) ^ (c + 1) / (1 - ε) by
    have hsup : ∀ z ∈ univ.filter fun z : BitString n => f z = b,
        ((m : ℝ) / r) ^ (QueryComplexity.certificateComplexityAt f z) ≤
          (2 : ℝ) ^ (c + 1) / (1 - ε) := by
      intro z hz
      obtain ⟨I, hI, hIbd⟩ := hpoint z (mem_filter.mp hz).2
      exact (pow_le_pow_right₀ hmr1 (QueryComplexity.certificateComplexityAt_le hI)).trans hIbd
    by_cases hne : (univ.filter fun z : BitString n => f z = b).Nonempty
    · obtain ⟨z₀, hz₀, hz₀max⟩ :=
        exists_mem_eq_sup _ hne (QueryComplexity.certificateComplexityAt f)
      rw [QueryComplexity.certificateComplexityFor, hz₀max]
      exact hsup z₀ hz₀
    · rw [QueryComplexity.certificateComplexityFor, not_nonempty_iff_eq_empty.mp hne,
        Finset.sup_empty]
      change ((m : ℝ) / r) ^ (0 : ℕ) ≤ _
      rw [pow_zero, one_le_div h1ε]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c + 1) := one_le_pow₀ (by norm_num)
      linarith
  intro z hz
  set Ez : Finset ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
    univ.filter fun q => ind q.1 q.2 = z
  have hEz_card_eq : 2 ^ n * #Ez = m ^ n * 2 ^ (n * m) := by
    have hsum : #Ez = ∑ x : Fin n → Fin m,
        #(univ.filter fun y : Fin n → Fin m → Bool => ind x y = z) := by
      have hbi : Ez = (univ : Finset (Fin n → Fin m)).biUnion fun x =>
          (univ.filter fun y : Fin n → Fin m → Bool => ind x y = z).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [Ez, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
        exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨_, _, h, hxy⟩ => by cases hxy; exact h⟩
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun x _ => card_map _
      · intro x₁ _ x₂ _ hne
        exact disjoint_left.mpr fun q h1 h2 => by
          rcases mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases mem_map.mp h2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
    rw [hsum, mul_sum]
    have hterm : ∀ x : Fin n → Fin m,
        2 ^ n * #(univ.filter fun y : Fin n → Fin m → Bool => ind x y = z) = 2 ^ (n * m) :=
      fun x => two_pow_mul_card_bob_fiber x z
    rw [sum_congr rfl fun x _ => hterm x, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  have hEz_ne : Ez.Nonempty := by
    refine card_pos.mp ?_
    have hpos : 0 < 2 ^ n * #Ez := by rw [hEz_card_eq]; positivity
    exact Nat.pos_of_mul_pos_left hpos
  -- Yao's averaging on `ν = uniformOfFinset Ez` for `R' x y o := f (ind x y) = b → o = b`.
  let R' : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Bool → Prop :=
    fun x y o => f (ind x y) = b → o = b
  have hsolv : μ.Solves ε R' Set.univ Set.univ := by
    intro x _ y _
    by_cases hfx : f (ind x y) = b
    · have hset : {p : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Bool |
            ¬ R' x y (p.run x y)} = {p | ¬ p.run x y = b} := by
        ext p; simp [R', hfx]
      have heq : μ.errorProb R' x y = μ.errorProb (fun _ _ o => o = b) x y := by
        unfold PublicCoin.errorProb Probability.PMF.errorProb
        rw [hset]
      rw [heq]
      exact hμ.1 x y hfx
    · have hset : {p : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Bool |
            ¬ R' x y (p.run x y)} = ∅ := by
        ext p; simp [R', hfx]
      unfold PublicCoin.errorProb Probability.PMF.errorProb
      rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact hε0
  set ν := PMF.uniformOfFinset Ez hEz_ne
  obtain ⟨p, hp_supp, hp_err⟩ :=
    hsolv.exists_distributionalError_le ν (fun _ _ => ⟨trivial, trivial⟩)
  have hp_depth : p.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_supp).trans hdepth)
  have hp_sound : ∀ x y, p.run x y = b → f (ind x y) = b := by
    intro x y hrun
    by_contra hne
    have h0 := hμ.2 x y hne
    have hpos : 0 < μ.errorProb (fun _ _ o => o = !b) x y := by
      unfold PublicCoin.errorProb Probability.PMF.errorProb
      refine (Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr ⟨p, ?_, hp_supp⟩
      simp [hrun]
    linarith
  -- Translate `p.distributionalError ν R' ≤ ε` into `#(Ez.filter (p.run = b)) ≥ (1 - ε) * #Ez`.
  have hEz_pos : (0 : ℝ) < (#Ez : ℝ) := by exact_mod_cast card_pos.mpr hEz_ne
  have herr_eq : p.distributionalError ν R' =
      (#(Ez.filter fun q => p.run q.1 q.2 ≠ b) : ℝ) / (#Ez : ℝ) := by
    unfold Protocol.distributionalError Probability.PMF.errorProb
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    trans ∑ q : (Fin n → Fin m) × (Fin n → Fin m → Bool),
        if q ∈ Ez ∧ p.run q.1 q.2 ≠ b then ((#Ez : ℝ))⁻¹ else 0
    · refine sum_congr rfl fun q _ => ?_
      by_cases hqEz : q ∈ Ez
      · have hfz : f (ind q.1 q.2) = b := by rw [(mem_filter.mp hqEz).2, hz]
        have hiff : q ∈ {q | ¬ R' q.1 q.2 (p.run q.1 q.2)} ↔ p.run q.1 q.2 ≠ b := by
          simp [R', hfz]
        by_cases hne : p.run q.1 q.2 ≠ b
        · rw [ite_eq_left (hiff.mpr hne), ite_eq_left ⟨hqEz, hne⟩,
            show ν q = (#Ez : ℝ≥0∞)⁻¹ by simp [ν, PMF.uniformOfFinset_apply, hqEz],
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · rw [ite_eq_right (fun h => hne (hiff.mp h)), ite_eq_right (fun h => hne h.2)]
      · have hν0 : (ν q).toReal = 0 := by
          rw [PMF.uniformOfFinset_apply, ite_eq_right hqEz, ENNReal.toReal_zero]
        rw [hν0, ite_self, ite_eq_right (fun h => hqEz h.1)]
    · have hfilt : (univ.filter fun q => q ∈ Ez ∧ p.run q.1 q.2 ≠ b) =
          Ez.filter fun q => p.run q.1 q.2 ≠ b := by ext q; simp
      rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [herr_eq, div_le_iff₀ hEz_pos] at hp_err
  have hEz_good : (1 - ε) * (#Ez : ℝ) ≤ (#(Ez.filter fun q => p.run q.1 q.2 = b) : ℝ) := by
    have hpart := card_filter_add_card_filter_not (s := Ez) (fun q => p.run q.1 q.2 = b)
    have hpart_r : (#(Ez.filter fun q => p.run q.1 q.2 = b) : ℝ) +
        (#(Ez.filter fun q => p.run q.1 q.2 ≠ b) : ℝ) = (#Ez : ℝ) := by exact_mod_cast hpart
    linarith
  -- Extract a heavy `b`-monochromatic rectangle `X_ℓ × Y_ℓ`.
  obtain ⟨X_ℓ, Y_ℓ, hmono, hrect_card⟩ := Protocol.exists_monochromatic_rect p Ez b
  have hrect_r : (1 - ε) * (#Ez : ℝ) ≤ (2 : ℝ) ^ c * (#((X_ℓ ×ˢ Y_ℓ) ∩ Ez) : ℝ) := by
    have h1 : (#(Ez.filter fun q => p.run q.1 q.2 = b) : ℝ) ≤
        (2 : ℝ) ^ p.depth * (#((X_ℓ ×ˢ Y_ℓ) ∩ Ez) : ℝ) := by exact_mod_cast hrect_card
    have h2 : (2 : ℝ) ^ p.depth ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hp_depth
    exact hEz_good.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
  -- Reverse Markov over `x ∈ X_ℓ` to extract `X_good` of size `≥ (1 - ε) / (2 * 2^c) * m^n`.
  let Fy : (Fin n → Fin m) → Finset (Fin n → Fin m → Bool) := fun x =>
    Y_ℓ.filter fun y => ind x y = z
  have hinter_sum : #((X_ℓ ×ˢ Y_ℓ) ∩ Ez) = ∑ x ∈ X_ℓ, #(Fy x) := by
    have hbi : (X_ℓ ×ˢ Y_ℓ) ∩ Ez = X_ℓ.biUnion fun x =>
        (Fy x).map ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨x, y⟩
      simp only [Ez, Fy, mem_inter, mem_product, mem_filter, mem_univ, true_and, mem_biUnion,
        mem_map]
      exact ⟨fun ⟨⟨hx, hy⟩, hind⟩ => ⟨x, hx, y, ⟨hy, hind⟩, rfl⟩,
        fun ⟨_, hx, _, ⟨hy, hind⟩, hxy⟩ => by cases hxy; exact ⟨⟨hx, hy⟩, hind⟩⟩
    rw [hbi, card_biUnion]
    · refine sum_congr rfl fun x _ => card_map _
    · intro x₁ _ x₂ _ hne
      exact disjoint_left.mpr fun q h1 h2 => by
        rcases mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases mem_map.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
  have hFy_ub : ∀ x : Fin n → Fin m, (2 : ℝ) ^ n * (#(Fy x) : ℝ) ≤ (2 : ℝ) ^ (n * m) := by
    intro x
    have hsub : Fy x ⊆ univ.filter fun y : Fin n → Fin m → Bool => ind x y = z := by
      intro y hy; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    have hnat : 2 ^ n * #(Fy x) ≤ 2 ^ (n * m) :=
      (Nat.mul_le_mul_left _ (card_le_card hsub)).trans_eq (two_pow_mul_card_bob_fiber x z)
    exact_mod_cast hnat
  set X_good := X_ℓ.filter fun x =>
    (1 - ε) * (2 : ℝ) ^ (n * m) ≤ 2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ)
  have hXgood_lb : (1 - ε) * (m : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ c * (#X_good : ℝ) := by
    have hEz_r : (2 : ℝ) ^ n * (#Ez : ℝ) = (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by
      exact_mod_cast hEz_card_eq
    have hmul_lhs : (1 - ε) * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) ≤
        (2 : ℝ) ^ c * ∑ x ∈ X_ℓ, (2 : ℝ) ^ n * (#(Fy x) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hrect_r (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have hsum_cast : (#((X_ℓ ×ˢ Y_ℓ) ∩ Ez) : ℝ) = ∑ x ∈ X_ℓ, (#(Fy x) : ℝ) := by
        rw [hinter_sum]; push_cast; rfl
      rw [hsum_cast] at h1
      calc (1 - ε) * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m)
          = (1 - ε) * ((m : ℝ) ^ n * (2 : ℝ) ^ (n * m)) := by ring
        _ = (1 - ε) * ((2 : ℝ) ^ n * (#Ez : ℝ)) := by rw [← hEz_r]
        _ = (2 : ℝ) ^ n * ((1 - ε) * (#Ez : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ c * ∑ x ∈ X_ℓ, (#(Fy x) : ℝ)) := h1
        _ = (2 : ℝ) ^ c * ∑ x ∈ X_ℓ, (2 : ℝ) ^ n * (#(Fy x) : ℝ) := by
            rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun x _ => by ring
    have hsum_ub : (2 : ℝ) ^ c * ∑ x ∈ X_ℓ, (2 : ℝ) ^ n * (#(Fy x) : ℝ) ≤
        ((2 : ℝ) ^ c * (#X_good : ℝ) + (1 - ε) / 2 * (m : ℝ) ^ n) * (2 : ℝ) ^ (n * m) := by
      have hsplit_sum : ∑ x ∈ X_ℓ, (2 : ℝ) ^ n * (#(Fy x) : ℝ) =
          (∑ x ∈ X_good, (2 : ℝ) ^ n * (#(Fy x) : ℝ)) +
            ∑ x ∈ X_ℓ.filter (fun x => ¬ (1 - ε) * (2 : ℝ) ^ (n * m) ≤
              2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ)), (2 : ℝ) ^ n * (#(Fy x) : ℝ) :=
        (sum_filter_add_sum_filter_not _ _ _).symm
      have hpart1 : ∑ x ∈ X_good, (2 : ℝ) ^ n * (#(Fy x) : ℝ) ≤
          (#X_good : ℝ) * (2 : ℝ) ^ (n * m) := by
        calc ∑ x ∈ X_good, (2 : ℝ) ^ n * (#(Fy x) : ℝ)
            ≤ ∑ _x ∈ X_good, (2 : ℝ) ^ (n * m) := sum_le_sum fun x _ => hFy_ub x
          _ = (#X_good : ℝ) * (2 : ℝ) ^ (n * m) := by rw [sum_const, nsmul_eq_mul]
      have hpart2 : (2 : ℝ) ^ c * ∑ x ∈ X_ℓ.filter (fun x => ¬ (1 - ε) * (2 : ℝ) ^ (n * m) ≤
            2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ)), (2 : ℝ) ^ n * (#(Fy x) : ℝ) ≤
          (1 - ε) / 2 * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by
        rw [mul_sum]
        have hterm : ∀ x ∈ X_ℓ.filter (fun x => ¬ (1 - ε) * (2 : ℝ) ^ (n * m) ≤
              2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ)),
            (2 : ℝ) ^ c * ((2 : ℝ) ^ n * (#(Fy x) : ℝ)) ≤ (1 - ε) / 2 * (2 : ℝ) ^ (n * m) := by
          intro x hx
          have hlt : 2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ) < (1 - ε) * (2 : ℝ) ^ (n * m) :=
            lt_of_not_ge (mem_filter.mp hx).2
          rw [pow_add] at hlt
          linarith
        have hle_sum := sum_le_sum hterm
        rw [sum_const, nsmul_eq_mul] at hle_sum
        have hcard_le : (#(X_ℓ.filter fun x => ¬ (1 - ε) * (2 : ℝ) ^ (n * m) ≤
            2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ)) : ℝ) ≤ (m : ℝ) ^ n := by
          have hnat : #(X_ℓ.filter fun x => ¬ (1 - ε) * (2 : ℝ) ^ (n * m) ≤
              2 * (2 : ℝ) ^ (c + n) * (#(Fy x) : ℝ)) ≤ m ^ n := by
            calc _ ≤ #(univ : Finset (Fin n → Fin m)) := card_le_univ _
              _ = m ^ n := by simp
          exact_mod_cast hnat
        calc _ ≤ _ := hle_sum
          _ ≤ (m : ℝ) ^ n * ((1 - ε) / 2 * (2 : ℝ) ^ (n * m)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (1 - ε) / 2 * (m : ℝ) ^ n * (2 : ℝ) ^ (n * m) := by ring
      rw [hsplit_sum, mul_add]
      have hpart1' := mul_le_mul_of_nonneg_left hpart1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)
      linarith
    have hcomb := hmul_lhs.trans hsum_ub
    have h2nm_pos : (0 : ℝ) < (2 : ℝ) ^ (n * m) := by positivity
    have hcancel := le_of_mul_le_mul_right hcomb h2nm_pos
    linarith
  have hXgood_ne : X_good.Nonempty := by
    refine card_pos.mp (Nat.cast_pos (α := ℝ).mp ?_)
    have hpos : 0 < (1 - ε) * (m : ℝ) ^ n := by positivity
    have : 0 < 2 * (2 : ℝ) ^ c * (#X_good : ℝ) := lt_of_lt_of_le hpos hXgood_lb
    by_contra hle; push Not at hle
    have h0 : (#X_good : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at this; linarith
  -- Restore `r`-density on `X_good` via `exists_dense_agreeOn`.
  obtain ⟨I, α, _, hPne, hPsub, hPfix, hPdense, hPcard⟩ := exists_dense_agreeOn hr univ hXgood_ne
  set P := agreeOn X_good I α
  have hI_bound : ((m : ℝ) / r) ^ #I ≤ (2 : ℝ) ^ (c + 1) / (1 - ε) := by
    have hPfix' : ∀ x ∈ P, ∀ x' ∈ P, ∀ i ∈ I, x i = x' i := fun x hx x' hx' i hi => by
      rw [hPfix x hx i hi, hPfix x' hx' i hi]
    have hPub : (#P : ℝ) ≤ (m : ℝ) ^ #Iᶜ := by exact_mod_cast card_le_pow_of_fixed hPfix'
    have hexp : #I + #Iᶜ = n := by rw [card_add_card_compl, Fintype.card_fin]
    have hstep : (1 - ε) * ((m : ℝ) ^ #I * (m : ℝ) ^ #Iᶜ) ≤
        (2 : ℝ) ^ (c + 1) * (r ^ #I * (m : ℝ) ^ #Iᶜ) := by
      rw [← pow_add, hexp, pow_succ]
      calc (1 - ε) * (m : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ c * (#X_good : ℝ) := hXgood_lb
        _ ≤ 2 * (2 : ℝ) ^ c * ((#P : ℝ) * r ^ #I) := by gcongr
        _ ≤ 2 * (2 : ℝ) ^ c * ((m : ℝ) ^ #Iᶜ * r ^ #I) := by gcongr
        _ = (2 : ℝ) ^ c * 2 * (r ^ #I * (m : ℝ) ^ #Iᶜ) := by ring
    have hcancel : (1 - ε) * (m : ℝ) ^ #I ≤ (2 : ℝ) ^ (c + 1) * r ^ #I := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (m : ℝ) ^ #Iᶜ)
      linarith
    rw [div_pow, div_le_div_iff₀ (by positivity) h1ε]
    linarith
  -- Apply the Sunflower Full-Range Lemma on `P × allowing Y_ℓ I α z` over `Iᶜ` to certify `f z`.
  refine ⟨I, ?_, hI_bound⟩
  obtain ⟨x₀, hx₀P⟩ := hPne
  have hx₀good : x₀ ∈ X_good := hPsub hx₀P
  set Y' := allowing Y_ℓ I α z
  have hFy_sub_Y' : Fy x₀ ⊆ Y' := by
    intro y hy
    obtain ⟨hyY, hind⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hyY, fun i hi => ?_⟩
    rw [← hPfix x₀ hx₀P i hi]
    exact congrFun hind i
  set κ : ℝ := (1 - ε) / (2 * (2 : ℝ) ^ (c + n))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hY'_κ : κ * (2 : ℝ) ^ (n * m) ≤ (#Y' : ℝ) := by
    have hx₀_lb := (mem_filter.mp hx₀good).2
    have hle : (#(Fy x₀) : ℝ) ≤ (#Y' : ℝ) := by exact_mod_cast card_le_card hFy_sub_Y'
    dsimp [κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (c + n))
    linarith
  have hPdense' : IsDense r Iᶜ P := by
    have : (univ : Finset (Fin n)) \ I = Iᶜ := by ext i; simp
    rwa [this] at hPdense
  have hsun_Ic : spreadThreshold #Iᶜ (1 / 2) κ ≤ r :=
    (spreadThreshold_mono_w ((card_le_univ _).trans_eq (Fintype.card_fin n))
      (by norm_num) (by norm_num) hκ).trans hsun
  obtain ⟨xStar, hxStarP, hfull⟩ :=
    exists_x_full_range_of_isDense ⟨x₀, hx₀P⟩ hPdense' hκ hY'_κ hsun_Ic
  intro w hw
  obtain ⟨yStar, hyStarY', hxy⟩ := hfull w
  have hind_eq : ind xStar yStar = w := by
    funext i
    by_cases hi : i ∈ I
    · rw [ind_apply, hPfix xStar hxStarP i hi, (mem_filter.mp hyStarY').2 i hi, hw i hi]
    · exact hxy i (mem_compl.mpr hi)
  have hxStar_ℓ : xStar ∈ X_ℓ := (mem_filter.mp (hPsub hxStarP)).1
  have hyStar_ℓ : yStar ∈ Y_ℓ := (mem_filter.mp hyStarY').1
  have hrun_b : p.run xStar yStar = b := hmono xStar hxStar_ℓ yStar hyStar_ℓ
  rw [hz, ← hind_eq]
  exact hp_sound xStar yStar hrun_b

/-- **Near-linear one-sided public-coin lifting**: at near-linear gadget size
`m ≥ nearLinearGadgetMin n`, any public-coin protocol of depth at most `c` deciding `f ∘ ind` with
one-sided error `ε ∈ [0, 1 / 2]` on `b`-inputs satisfies `C_b(f) ≤ c + 1` (and `2 * C_b(f) ≤ c + 2`
whenever `c ≤ n`). -/
theorem certificateComplexityFor_le_of_oneSided_publicCoin_nearLinear
    {f : BooleanFunction n} {b : Bool} {ε : ℝ} {c : ℕ}
    {μ : PublicCoin (Fin n → Fin m) (Fin n → Fin m → Bool) Bool}
    (hm_lin : nearLinearGadgetMin n ≤ m) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdepth : μ.depth ≤ c) (hμ : PublicCoin.IsOneSidedFor μ ε f b) :
    QueryComplexity.certificateComplexityFor f b ≤ c + 1 := by
  by_cases hcn : c ≤ n
  · have hm2 : 2 ≤ m := by
      have h0 : 2 ≤ nearLinearGadgetMin n := by
        unfold nearLinearGadgetMin
        have h1 : 2 ≤ 2 ^ 41 := Nat.le_self_pow (by decide) 2
        have h2 : 1 ≤ n + 1 := Nat.succ_pos n
        have h3 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        calc 2 = 2 * 1 * 1 := by ring
          _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      exact h0.trans hm_lin
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set r : ℝ := (m : ℝ) / 4
    have hr : 0 < r := by dsimp [r]; positivity
    have hrm : r ≤ (m : ℝ) := by dsimp [r]; linarith
    set κ : ℝ := (1 - ε) / (2 * (2 : ℝ) ^ (c + n))
    have h1ε_ge : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
    have hκ : 0 < κ := by dsimp [κ]; positivity
    have hratio : (n : ℝ) / κ ≤ (m : ℝ) ^ (2 * n + 2) := by
      have hdiv : (n : ℝ) / κ = (n : ℝ) * (2 * (2 : ℝ) ^ (c + n)) / (1 - ε) := by
        dsimp [κ]; rw [div_div_eq_mul_div]
      rw [hdiv, div_le_iff₀ (by linarith)]
      have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
        have hnat : n ≤ nearLinearGadgetMin n := by
          unfold nearLinearGadgetMin
          have h1 : 1 ≤ 2 ^ 41 := Nat.one_le_pow 41 2 (by decide)
          have h2 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
          calc n ≤ 1 * (n + 1) * 1 := by omega
            _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
        exact_mod_cast hnat.trans hm_lin
      have h2_le_m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h4n_le : 4 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
          have h0 : 4 ≤ nearLinearGadgetMin n := by
            unfold nearLinearGadgetMin
            have h1 : 4 ≤ 2 ^ 41 :=
              (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
            have h2 : 1 ≤ n + 1 := Nat.succ_pos n
            have h3 : 1 ≤ (Nat.log 2 (n + 1) + 48) ^ 3 := Nat.one_le_pow 3 _ (by omega)
            calc 4 = 4 * 1 * 1 := by ring
              _ ≤ 2 ^ 41 * (n + 1) * (Nat.log 2 (n + 1) + 48) ^ 3 :=
                Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          exact_mod_cast h0.trans hm_lin
        nlinarith
      have h2cn : (2 : ℝ) ^ (c + n) ≤ (m : ℝ) ^ (2 * n) :=
        (pow_le_pow_left₀ (by norm_num) h2_le_m (c + n)).trans
          (pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega))
      calc (n : ℝ) * (2 * (2 : ℝ) ^ (c + n))
          = (1 / 2 : ℝ) * (4 * (n : ℝ) * (2 : ℝ) ^ (c + n)) := by ring
        _ ≤ (1 - ε) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (2 * n)) :=
            mul_le_mul h1ε_ge (mul_le_mul h4n_le h2cn (by positivity) (by positivity))
              (by positivity) (by linarith)
        _ = (m : ℝ) ^ (2 * n + 2) * (1 - ε) := by rw [← pow_add, add_comm 2]; ring
    have hsun : spreadThreshold n (1 / 2) κ ≤ r := by
      have h1 := spreadThreshold_le_div_sixteen_of_nearLinear hm_lin hratio
      dsimp [r]; linarith
    have hpow := pow_certificateComplexityFor_le_of_oneSided_publicCoin hm1 hr hrm hε0
      (by linarith) hdepth hμ hsun
    have hmr : (m : ℝ) / r = 4 := by dsimp [r]; field_simp [hm_pos.ne']
    rw [hmr] at hpow
    have h2bound : (2 : ℝ) ^ (c + 1) / (1 - ε) ≤ (2 : ℝ) ^ (c + 2) := by
      rw [div_le_iff₀ (by linarith),
        show (2 : ℝ) ^ (c + 2) = 2 * (2 : ℝ) ^ (c + 1) by rw [pow_succ]; ring]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (c + 1) by positivity]
    have h2eq : (4 : ℝ) ^ QueryComplexity.certificateComplexityFor f b =
        (2 : ℝ) ^ (2 * QueryComplexity.certificateComplexityFor f b) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    rw [h2eq] at hpow
    have hexp := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hpow.trans h2bound)
    omega
  · have hle_n : QueryComplexity.certificateComplexityFor f b ≤ n := by
      refine (QueryComplexity.certificateComplexityFor_le_certificateComplexity f b).trans ?_
      simpa only [Fintype.card_fin] using QueryComplexity.certificateComplexity_le_card f
    omega

/-- **Near-linear one-sided private-coin lifting**: at near-linear gadget size
`m ≥ nearLinearGadgetMin n`, any private-coin protocol of depth `P.depth` deciding `f ∘ ind` with
one-sided error `ε ∈ [0, 1 / 2]` on `b`-inputs satisfies `C_b(f) ≤ P.depth + 1`. -/
theorem certificateComplexityFor_le_of_oneSided_privateCoin_nearLinear
    {a bBits : ℕ} {f : BooleanFunction n} {b : Bool} {ε : ℝ}
    {P : PrivateCoin a bBits (Fin n → Fin m) (Fin n → Fin m → Bool) Bool}
    (hm_lin : nearLinearGadgetMin n ≤ m) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hP : PrivateCoin.IsOneSidedFor P ε f b) :
    QueryComplexity.certificateComplexityFor f b ≤ P.depth + 1 :=
  certificateComplexityFor_le_of_oneSided_publicCoin_nearLinear hm_lin hε0 hε
    P.depth_toPublicCoin_le hP

/-- **Las Vegas (`ZPP`) near-linear lifting**: combining one-sided `false`-error and `true`-error
public-coin protocols at near-linear gadget size `m ≥ nearLinearGadgetMin n` yields a quadratic
lower bound on `DecisionTree.complexity f`. -/
theorem complexity_le_lasVegas_publicCoin_nearLinear
    {f : BooleanFunction n} {ε₀ ε₁ : ℝ} {c₀ c₁ : ℕ}
    {μ₀ μ₁ : PublicCoin (Fin n → Fin m) (Fin n → Fin m → Bool) Bool}
    (hm_lin : nearLinearGadgetMin n ≤ m)
    (hε₀0 : 0 ≤ ε₀) (hε₀ : ε₀ ≤ 1 / 2) (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 2)
    (hd₀ : μ₀.depth ≤ c₀) (hd₁ : μ₁.depth ≤ c₁)
    (hμ₀ : PublicCoin.IsOneSidedFor μ₀ ε₀ f false)
    (hμ₁ : PublicCoin.IsOneSidedFor μ₁ ε₁ f true) :
    DecisionTree.complexity f ≤ (c₀ + 1) * (c₁ + 1) :=
  (DecisionTree.complexity_le_certificateComplexityFor_mul f).trans
    (Nat.mul_le_mul
      (certificateComplexityFor_le_of_oneSided_publicCoin_nearLinear hm_lin hε₀0 hε₀ hd₀ hμ₀)
      (certificateComplexityFor_le_of_oneSided_publicCoin_nearLinear hm_lin hε₁0 hε₁ hd₁ hμ₁))

/-- **Block-min-entropy Fourier parity-bias invariant**: if `X ⊆ [m]^n` is nonempty and `r`-dense
on `U`, and `Y ⊆ ({0,1}^m)^n` is nonempty, then the uniform output distribution `ind x y` over
`X × Y` has squared parity bias at most `2 ^ (n * m) / (#Y * r ^ #S)` on every nonempty `S ⊆ U`. -/
theorem ind_parityBias_sq_le_of_isDense {U S : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} {r : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hr : 0 < r)
    (hdense : IsDense r U X) (hSU : S ⊆ U) (hSne : S.Nonempty) :
    |BitString.bias
        ((PMF.uniformOfFinset X hX).bind fun x => (PMF.uniformOfFinset Y hY).map (ind x)) S| ^ 2 *
        (#Y : ℝ) * r ^ #S ≤ (2 : ℝ) ^ (n * m) := by
  classical
  have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.mpr hX
  have hYpos : (0 : ℝ) < (#Y : ℝ) := by exact_mod_cast card_pos.mpr hY
  rw [BitString.bias_bind_map_eq]
  have hrewrite :
      ∑ x : Fin n → Fin m, ∑ y : Fin n → Fin m → Bool,
          (PMF.uniformOfFinset X hX x).toReal * (PMF.uniformOfFinset Y hY y).toReal *
            signVal (parityOn S (ind x y)) =
        (∑ y ∈ Y, ∑ x ∈ X, signVal (parityOn S (ind x y))) / ((#X : ℝ) * (#Y : ℝ)) := by
    have hinner : ∀ x : Fin n → Fin m,
        ∑ y : Fin n → Fin m → Bool,
            (PMF.uniformOfFinset X hX x).toReal * (PMF.uniformOfFinset Y hY y).toReal *
              signVal (parityOn S (ind x y)) =
          if x ∈ X then
            ((#X : ℝ) * (#Y : ℝ))⁻¹ * ∑ y ∈ Y, signVal (parityOn S (ind x y))
          else 0 := by
      intro x
      by_cases hxX : x ∈ X
      · rw [ite_eq_left hxX, mul_sum]
        rw [← sum_subset (subset_univ Y)]
        · refine sum_congr rfl fun y hy => ?_
          rw [PMF.uniformOfFinset_apply, ite_eq_left hxX, PMF.uniformOfFinset_apply,
            ite_eq_left hy, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_natCast]
          ring
        · intro y _ hyY
          rw [PMF.uniformOfFinset_apply (s := Y), ite_eq_right hyY, ENNReal.toReal_zero, mul_zero,
            zero_mul]
      · rw [ite_eq_right hxX]
        refine sum_eq_zero fun y _ => ?_
        rw [PMF.uniformOfFinset_apply, ite_eq_right hxX, ENNReal.toReal_zero, zero_mul, zero_mul]
    rw [sum_congr rfl fun x _ => hinner x, ← sum_filter]
    have hXfilt : (univ.filter fun x : Fin n → Fin m => x ∈ X) = X := by ext x; simp
    rw [hXfilt, ← mul_sum, sum_comm, div_eq_inv_mul]
  rw [hrewrite, sq_abs, div_pow, mul_pow]
  have hCS : (∑ y ∈ Y, ∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 ≤
      (#Y : ℝ) * ∑ y : Fin n → Fin m → Bool, (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 := by
    have h1 : (∑ y ∈ Y, ∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 ≤
        (#Y : ℝ) * ∑ y ∈ Y, (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 := by
      let g : (Fin n → Fin m → Bool) → ℝ := fun y => ∑ x ∈ X, signVal (parityOn S (ind x y))
      have hnn : (0 : ℝ) ≤ ∑ a ∈ Y, ∑ b ∈ Y, (g a - g b) ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have hinner : ∀ a ∈ Y, ∑ b ∈ Y, (g a - g b) ^ 2 =
          (#Y : ℝ) * (g a) ^ 2 - 2 * g a * (∑ b ∈ Y, g b) + ∑ b ∈ Y, (g b) ^ 2 := by
        intro a _
        simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      have hexp : ∑ a ∈ Y, ∑ b ∈ Y, (g a - g b) ^ 2 =
          2 * ((#Y : ℝ) * ∑ a ∈ Y, (g a) ^ 2) - 2 * (∑ a ∈ Y, g a) ^ 2 := by
        rw [sum_congr rfl hinner, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
          ← mul_sum, ← sum_mul, ← mul_sum, sq]
        ring
      linarith
    have h2 : ∑ y ∈ Y, (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 ≤
        ∑ y : Fin n → Fin m → Bool, (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have horth : ∀ x₁ x₂ : Fin n → Fin m,
      ∑ y : Fin n → Fin m → Bool,
          signVal (parityOn S (ind x₁ y)) * signVal (parityOn S (ind x₂ y)) =
        if ∀ i ∈ S, x₁ i = x₂ i then (2 : ℝ) ^ (n * m) else 0 := by
    intro x₁ x₂
    by_cases hag : ∀ i ∈ S, x₁ i = x₂ i
    · rw [ite_eq_left hag]
      have hterm : ∀ y : Fin n → Fin m → Bool,
          signVal (parityOn S (ind x₁ y)) * signVal (parityOn S (ind x₂ y)) = 1 := by
        intro y
        have hpeq : parityOn S (ind x₁ y) = parityOn S (ind x₂ y) :=
          parityOn_congr fun i hi => by simp only [ind_apply, hag i hi]
        rw [hpeq]
        cases parityOn S (ind x₂ y) <;> norm_num
      rw [sum_congr rfl fun y _ => hterm y, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← pow_mul, mul_comm]
      norm_cast
    · rw [ite_eq_right hag]
      push Not at hag
      obtain ⟨i₀, hi₀S, hne⟩ := hag
      let flip : (Fin n → Fin m → Bool) → (Fin n → Fin m → Bool) := fun y i a =>
        if i = i₀ ∧ a = x₁ i₀ then !(y i a) else y i a
      have hflip_inv : Function.Involutive flip := by
        intro y; funext i a; dsimp [flip]
        split_ifs <;> simp
      have hneg : ∀ y : Fin n → Fin m → Bool,
          signVal (parityOn S (ind x₁ (flip y))) * signVal (parityOn S (ind x₂ (flip y))) =
            -(signVal (parityOn S (ind x₁ y)) * signVal (parityOn S (ind x₂ y))) := by
        intro y
        have h1 : ind x₁ (flip y) = Function.update (ind x₁ y) i₀ (!(ind x₁ y i₀)) := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [ind, flip]
          · simp [ind, flip, hi]
        have h2 : ind x₂ (flip y) = ind x₂ y := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [ind, flip, Ne.symm hne]
          · simp [ind, flip, hi]
        rw [h1, h2, parityOn_update_not hi₀S]
        cases parityOn S (ind x₁ y) <;> cases parityOn S (ind x₂ y) <;> norm_num
      have hsum_eq : ∑ y : Fin n → Fin m → Bool,
            signVal (parityOn S (ind x₁ y)) * signVal (parityOn S (ind x₂ y)) =
          ∑ y : Fin n → Fin m → Bool,
            signVal (parityOn S (ind x₁ (flip y))) * signVal (parityOn S (ind x₂ (flip y))) :=
        (Fintype.sum_equiv hflip_inv.toPerm _ _ fun _ => rfl).symm
      rw [sum_congr rfl fun y _ => hneg y, sum_neg_distrib] at hsum_eq
      linarith
  have hexpand : ∑ y : Fin n → Fin m → Bool, (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 =
      (2 : ℝ) ^ (n * m) * ∑ x₁ ∈ X, (#(X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i) : ℝ) := by
    have hsq_eq : ∀ y : Fin n → Fin m → Bool,
        (∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 =
          ∑ x₁ ∈ X, ∑ x₂ ∈ X,
            signVal (parityOn S (ind x₁ y)) * signVal (parityOn S (ind x₂ y)) := by
      intro y; rw [sq, sum_mul_sum]
    rw [sum_congr rfl fun y _ => hsq_eq y, sum_comm]
    have hswap : ∀ x₁ ∈ X,
        ∑ y : Fin n → Fin m → Bool, ∑ x₂ ∈ X,
            signVal (parityOn S (ind x₁ y)) * signVal (parityOn S (ind x₂ y)) =
          (2 : ℝ) ^ (n * m) * (#(X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i) : ℝ) := by
      intro x₁ _
      rw [sum_comm]
      simp_rw [horth]
      have hfilt : (X.filter fun x₂ => ∀ i ∈ S, x₁ i = x₂ i) =
          X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i := by
        ext x₂; simp only [mem_filter, eq_comm]
      rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl hswap, ← mul_sum]
  have hdense_sum : (∑ x₁ ∈ X, (#(X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i) : ℝ)) * r ^ #S ≤
      (#X : ℝ) ^ 2 := by
    rw [sum_mul]
    calc ∑ x₁ ∈ X, (#(X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i) : ℝ) * r ^ #S
        ≤ ∑ _x₁ ∈ X, (#X : ℝ) := sum_le_sum fun x₁ _ => hdense S hSU hSne x₁
      _ = (#X : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, sq]
  rw [hexpand] at hCS
  have hden_pos : (0 : ℝ) < (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc (∑ y ∈ Y, ∑ x ∈ X, signVal (parityOn S (ind x y))) ^ 2 * (#Y : ℝ) * r ^ #S
      ≤ ((#Y : ℝ) * ((2 : ℝ) ^ (n * m) *
          ∑ x₁ ∈ X, (#(X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i) : ℝ))) * (#Y : ℝ) * r ^ #S := by
        gcongr
    _ = (2 : ℝ) ^ (n * m) * (#Y : ℝ) ^ 2 *
          ((∑ x₁ ∈ X, (#(X.filter fun x₂ => ∀ i ∈ S, x₂ i = x₁ i) : ℝ)) * r ^ #S) := by ring
    _ ≤ (2 : ℝ) ^ (n * m) * (#Y : ℝ) ^ 2 * (#X : ℝ) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (n * m) * ((#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2) := by ring

/-- Square-root form of the block-min-entropy Fourier parity-bias invariant. -/
theorem ind_parityBias_le_of_isDense {U S : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} {r : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hr : 0 < r)
    (hdense : IsDense r U X) (hSU : S ⊆ U) (hSne : S.Nonempty) :
    |BitString.bias
        ((PMF.uniformOfFinset X hX).bind fun x => (PMF.uniformOfFinset Y hY).map (ind x)) S| ≤
      Real.sqrt ((2 : ℝ) ^ (n * m) / ((#Y : ℝ) * r ^ #S)) := by
  have hYpos : (0 : ℝ) < (#Y : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hsq := ind_parityBias_sq_le_of_isDense hX hY hr hdense hSU hSne
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), le_div_iff₀ (by positivity)]
  linarith [show |BitString.bias
      ((PMF.uniformOfFinset X hX).bind fun x => (PMF.uniformOfFinset Y hY).map (ind x)) S| ^ 2 *
      ((#Y : ℝ) * r ^ #S) =
    |BitString.bias
      ((PMF.uniformOfFinset X hX).bind fun x => (PMF.uniformOfFinset Y hY).map (ind x)) S| ^ 2 *
      (#Y : ℝ) * r ^ #S by ring]

end RandomizedLiftingAndFourier

section ConcreteWitnesses

/-- **Concrete non-vacuity witness (lifted parity)**: at every near-linear gadget size
`m ≥ nearLinearGadgetMin n`, `parity n ∘ ind` has deterministic, zero-error public-coin, and
zero-error private-coin communication complexity at least `n` and at most `n * (⌈log₂ m⌉ + 1)`. -/
theorem parity_nearLinear_lifting {n m : ℕ} (hm_lin : nearLinearGadgetMin n ≤ m) :
    (n : ℕ∞) ≤ Protocol.ecomplexityFun
      (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => parity n (ind x y)) ∧
    (n : ℕ∞) ≤ PublicCoin.ecomplexityFun 0
      (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => parity n (ind x y)) ∧
    (n : ℕ∞) ≤ PrivateCoin.ecomplexityFun 0
      (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => parity n (ind x y)) ∧
    Protocol.ecomplexityFun
      (fun (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) => parity n (ind x y)) ≤
      (n * (Nat.clog 2 m + 1) : ℕ) := by
  have hpar : DecisionTree.complexity (parity n) = n := DecisionTree.complexity_parity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hpar] using complexity_le_ecomplexityFun_lift_nearLinear hm_lin (parity n)
  · simpa only [hpar] using complexity_le_publicCoin_zero_lift_nearLinear hm_lin (parity n)
  · simpa only [hpar] using complexity_le_privateCoin_zero_lift_nearLinear hm_lin (parity n)
  · obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity (parity n)
    have hub := ecomplexity_lift_le (m := m) (R := fun z o => parity n z = o)
      (t := t) (fun z => (ht z).symm)
    rw [hd, hpar] at hub
    exact hub

/-- **Concrete one-sided randomized lifting witness**: at every near-linear gadget size
`m ≥ nearLinearGadgetMin n` (`n ≥ 1`), any one-sided error `≤ 1 / 2` public-coin protocol for
`parity n ∘ ind` on `b`-inputs has depth at least `n - 1`. -/
theorem parity_oneSided_publicCoin_nearLinear {n m c : ℕ} {b : Bool} {ε : ℝ}
    {μ : PublicCoin (Fin n → Fin m) (Fin n → Fin m → Bool) Bool}
    (hn : 1 ≤ n) (hm_lin : nearLinearGadgetMin n ≤ m) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdepth : μ.depth ≤ c) (hμ : PublicCoin.IsOneSidedFor μ ε (parity n) b) :
    n ≤ c + 1 := by
  have hcert : QueryComplexity.certificateComplexityFor (parity n) b = n := by
    apply le_antisymm
    · refine (QueryComplexity.certificateComplexityFor_le_certificateComplexity _ _).trans ?_
      simpa only [Fintype.card_fin] using QueryComplexity.certificateComplexity_le_card (parity n)
    · have hex : ∃ z : BitString n, parity n z = b := by
        cases b
        · exact ⟨fun _ => false, by simp [parity, parityOn]⟩
        · refine ⟨Function.update (fun _ => false) ⟨0, hn⟩ true, ?_⟩
          rw [parity, show (true : Bool) = !false by rfl, parityOn_update_not (mem_univ _)]
          simp [parityOn]
      obtain ⟨z, hz⟩ := hex
      have h1 : BitString.sensitivityAt (parity n) z = n := BitString.sensitivityAt_parity z
      have h2 := (QueryComplexity.sensitivityAt_le_blockSensitivityAt (parity n) z).trans
        (QueryComplexity.blockSensitivityAt_le_certificateComplexityAt (parity n) z)
      exact (h1 ▸ h2).trans (QueryComplexity.certificateComplexityAt_le_certificateComplexityFor hz)
  have hle := certificateComplexityFor_le_of_oneSided_publicCoin_nearLinear hm_lin hε0 hε hdepth hμ
  rwa [hcert] at hle

/-- **Sharpness witness at gadget size `m = 1`**: when `m = 1`, Alice holds only a single possible
input, so Bob computes `parity n (ind x y)` locally and announces it in `1` bit, falsifying lifting
for every `n ≥ 2`. -/
theorem ind_one_parity_collapse (n : ℕ) :
    Protocol.ecomplexityFun
        (fun (x : Fin n → Fin 1) (y : Fin n → Fin 1 → Bool) => parity n (ind x y)) ≤ 1 ∧
      DecisionTree.complexity (parity n) = n := by
  refine ⟨?_, DecisionTree.complexity_parity⟩
  let p : Protocol (Fin n → Fin 1) (Fin n → Fin 1 → Bool) Bool :=
    Protocol.bob (fun y => parity n fun i => y i 0) (.output false) (.output true)
  have hrun : ∀ (x : Fin n → Fin 1) (y : Fin n → Fin 1 → Bool),
      p.run x y = parity n (ind x y) := by
    intro x y
    have hind : ind x y = fun i => y i 0 := funext fun i => by
      simp only [ind_apply, Fin.eq_zero (x i)]
    rw [hind]
    dsimp [p]
    cases parity n (fun i => y i 0) <;> rfl
  exact (Protocol.ecomplexity_le_depth (p := p) fun x _ y _ => (hrun x y).symm).trans
    (by simp [p])

end ConcreteWitnesses

end Cslib.Communication.Lifting
