module

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
# Hamming-Distance Fano Inequality and Markov-Chain Data Processing

This module provides two general finite information-theoretic inequalities in bits (`Real.logb 2`):

* **Markov-chain data processing inequality**: for a joint distribution `joint : PMF (α × β × γ)`
  satisfying conditional independence `I(X; Z | Y) = 0` (`IsMarkovChain`), mutual information
  satisfies `I(X; Z) ≤ I(X; Y)` (`mutualInfo_le_of_isMarkovChain`).
* **Hamming-distance Fano inequality**: if a distribution `W` over Boolean vectors `ι → Bool` has
  expected Hamming distance at most `ε * |ι|` from a fixed vector `v` for some `0 ≤ ε ≤ 1 / 2`,
  then its Shannon entropy satisfies `H(W) ≤ |ι| * H₂(ε)`, where `H₂(p) = Real.binEntropy p / log 2`
  (`entropy_le_card_mul_binEntropyBits_of_expected_hammingDist`).

## Main definitions

* `CslibFrontier.Probability.PMF.binEntropyBits`: binary entropy in bits.
* `CslibFrontier.Probability.PMF.IsMarkovChain`: Markov-chain conditional independence predicate.

## Main results

* `CslibFrontier.Probability.PMF.concaveOn_binEntropyBits`,
  `CslibFrontier.Probability.PMF.monotoneOn_binEntropyBits`: concavity on `[0, 1]` and
  monotonicity on `[0, 1 / 2]` of binary entropy in bits.
* `CslibFrontier.Probability.PMF.mutualInfo_le_of_isMarkovChain`: data processing inequality for
  Markov chains.
* `CslibFrontier.Probability.PMF.entropy_le_card_mul_binEntropyBits_of_expected_hammingDist`:
  Hamming-distance Fano upper bound on Shannon entropy of Boolean vector distributions.
-/

public section

namespace CslibFrontier.Probability.PMF

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

/-- Binary entropy function in bits: `H₂(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Binary entropy in bits is nonnegative on `[0, 1]`. -/
theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- Binary entropy in bits is strictly less than `1` away from `1 / 2`. -/
theorem binEntropyBits_lt_one {p : ℝ} (hp : p ≠ 2⁻¹) : binEntropyBits p < 1 :=
  (div_lt_one (Real.log_pos one_lt_two)).mpr (Real.binEntropy_lt_log_two.mpr hp)

/-- Binary entropy in bits is concave on `[0, 1]`. -/
theorem concaveOn_binEntropyBits : ConcaveOn ℝ (Set.Icc 0 1) binEntropyBits := by
  have hpos : 0 ≤ (Real.log 2)⁻¹ := (inv_pos.mpr (Real.log_pos one_lt_two)).le
  have hfun : binEntropyBits = fun x ↦ (Real.log 2)⁻¹ • Real.binEntropy x :=
    funext fun x ↦ by simp [binEntropyBits, div_eq_inv_mul]
  rw [hfun]
  exact Real.strictConcave_binEntropy.concaveOn.smul hpos

/-- Binary entropy in bits is monotone on `[0, 1 / 2]`. -/
theorem monotoneOn_binEntropyBits : MonotoneOn binEntropyBits (Set.Icc 0 2⁻¹) := by
  intro a ha b hb hab
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictMonoOn.monotoneOn ha hb hab) (Real.log_pos one_lt_two).le

/-- A triple of finite random variables `(X, Y, Z)` forms a Markov chain `X → Y → Z` when
`I(X; Z | Y) = 0`. -/
def IsMarkovChain {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) : Prop :=
  condMutualInfo (joint.map fun xyz ↦ (xyz.2.1, xyz.1, xyz.2.2)) = 0

/-- **Data processing inequality for Markov chains**: if `X → Y → Z` is a Markov chain, then
`I(X; Z) ≤ I(X; Y)`. -/
theorem mutualInfo_le_of_isMarkovChain {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) (hmc : IsMarkovChain joint) :
    mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.2)) ≤
      mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.1)) := by
  have h1 := mutualInfo_map_prodMk_eq_add joint (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
    (fun xyz ↦ xyz.1)
  have h2 := mutualInfo_map_prodMk_eq_add joint (fun xyz ↦ xyz.2.2) (fun xyz ↦ xyz.2.1)
    (fun xyz ↦ xyz.1)
  have hswapYZ : mutualInfo (joint.map fun xyz ↦ ((xyz.2.1, xyz.2.2), xyz.1)) =
      mutualInfo (joint.map fun xyz ↦ ((xyz.2.2, xyz.2.1), xyz.1)) :=
    mutualInfo_map_swap_left joint (fun xyz ↦ xyz.2.2) (fun xyz ↦ xyz.2.1)
      (fun xyz ↦ xyz.1)
  have hXY : mutualInfo (joint.map fun xyz ↦ (xyz.2.1, xyz.1)) =
      mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.1)) := by
    rw [← mutualInfo_map_swap (joint.map fun xyz ↦ (xyz.1, xyz.2.1)), PMF.map_comp]
    rfl
  have hXZ : mutualInfo (joint.map fun xyz ↦ (xyz.2.2, xyz.1)) =
      mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.2)) := by
    rw [← mutualInfo_map_swap (joint.map fun xyz ↦ (xyz.1, xyz.2.2)), PMF.map_comp]
    rfl
  have hmc' : condMutualInfo (joint.map fun xyz ↦ (xyz.2.1, xyz.2.2, xyz.1)) = 0 := by
    rw [condMutualInfo_map_swap joint (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2) (fun xyz ↦ xyz.1)]
    exact hmc
  have hnn : 0 ≤ condMutualInfo (joint.map fun xyz ↦ (xyz.2.2, xyz.2.1, xyz.1)) :=
    condMutualInfo_nonneg _
  linarith

/-- **Hamming-distance Fano inequality**: if a distribution `W` on `ι → Bool` has expected
Hamming distance at most `ε * |ι|` from a fixed vector `v` for `0 ≤ ε ≤ 1 / 2`, then
`H(W) ≤ |ι| * H₂(ε)`. -/
theorem entropy_le_card_mul_binEntropyBits_of_expected_hammingDist
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : PMF (ι → Bool))
    (v : ι → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2⁻¹)
    (hdist : (∑ w, (W w).toReal * (hammingDist w v : ℝ)) ≤ ε * (Fintype.card ι : ℝ)) :
    entropy W ≤ (Fintype.card ι : ℝ) * binEntropyBits ε := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hsub : W.support.Subsingleton := fun a _ b _ ↦ funext fun i ↦ isEmptyElim i
    rw [entropy_eq_zero_of_subsingleton_support W hsub, hcard, Nat.cast_zero, zero_mul]
  · have hcardR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
    let flip : (ι → Bool) → (ι → Bool) := fun w i ↦ xor (w i) (v i)
    have hflip_inj : Function.Injective flip := fun w₁ w₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> cases h3 : v i <;> simp_all [flip]
    let W' : PMF (ι → Bool) := W.map flip
    have hent_eq : entropy W = entropy W' := (entropy_map_of_injective W hflip_inj).symm
    let p : ι → ℝ := fun i ↦ ((W'.map fun w ↦ w i) true).toReal
    have hp_mem : ∀ i : ι, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩
    have hsum_p : ∑ i : ι, p i = ∑ w, (W w).toReal * (hammingDist w v : ℝ) := by
      have hcoord (i : ι) :
          p i = ∑ w, (W w).toReal * (if w i ≠ v i then (1 : ℝ) else 0) := by
        have hm : W'.map (fun w ↦ w i) = W.map (fun w ↦ xor (w i) (v i)) := by
          rw [PMF.map_comp]; rfl
        rw [show p i = ((W'.map fun w ↦ w i) true).toReal from rfl, hm, map_apply_toReal]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        cases w i <;> cases v i <;> simp
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, hammingDist]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : w i ≠ v i <;> simp [h]
    let pbar : ℝ := (∑ i : ι, p i) / (Fintype.card ι : ℝ)
    have hpbar0 : 0 ≤ pbar := div_nonneg (Finset.sum_nonneg fun i _ ↦ (hp_mem i).1) hcardR.le
    have hpbar_le : pbar ≤ ε := (div_le_iff₀ hcardR).mpr (hsum_p.symm ▸ hdist)
    have hjensen :
        (∑ i : ι, ((Fintype.card ι : ℝ)⁻¹ * binEntropyBits (p i))) ≤ binEntropyBits pbar := by
      have hj := concaveOn_binEntropyBits.le_map_sum (t := Finset.univ)
        (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := p)
        (fun _ _ ↦ inv_nonneg.mpr hcardR.le)
        (by simp [hcardR.ne'])
        (fun i _ ↦ hp_mem i)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have hpbar_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p i = pbar := by
        dsimp [pbar]; rw [div_eq_inv_mul]
      rw [hpbar_eq] at hj
      simpa only [← Finset.mul_sum] using hj
    have hsum_bin : ∑ i : ι, binEntropyBits (p i) ≤ (Fintype.card ι : ℝ) * binEntropyBits pbar := by
      rw [← Finset.mul_sum] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hcardR.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcardR.ne', one_mul] at hmul
    calc entropy W = entropy W' := hent_eq
      _ ≤ ∑ i : ι, entropy (W'.map fun w ↦ w i) := entropy_le_sum_entropy_map_eval W'
      _ = ∑ i : ι, binEntropyBits (p i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [entropy_bool, binEntropyBits]
      _ ≤ (Fintype.card ι : ℝ) * binEntropyBits pbar := hsum_bin
      _ ≤ (Fintype.card ι : ℝ) * binEntropyBits ε :=
        mul_le_mul_of_nonneg_left
          (monotoneOn_binEntropyBits ⟨hpbar0, hpbar_le.trans hε1⟩ ⟨hε0, hε1⟩ hpbar_le)
          hcardR.le

end CslibFrontier.Probability.PMF
