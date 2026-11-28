module

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Characterizations and Sampling Helpers for Public-Coin Communication Protocols

This module provides reusable communication-complexity primitives on top of
`Cslib.Communication.Protocol`, `Cslib.Communication.PublicCoin`, and `Cslib.DecisionTree`:

- Output distributions (`bobOutputDist`, `transcriptOutputDist`) and transcript-to-Bob-local
  embedding (`embedTranscriptProtocol`) for two-way public-coin protocols.
- Finite `ℓ₁` statistical distance (`l1Dist`) and its data-processing inequality (`l1Dist_map_le`).
- Combinatorial rectangle probabilities (`rectProb`), accepting leaf rectangles
  (`acceptLeafRect`, `acceptRects`), and the large-rectangle decomposition for bounded-depth
  public-coin two-outcome protocols (`publicCoin_rectangle_characterization`,
  `publicCoin_rectangle_characterization_transcript`).
- Explicit bit-string transmission (`sendBitString`) and 2-bit-per-query simulation of decision
  trees on XOR-split Boolean inputs (`simDecisionTreeXor`).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib Cslib.Communication Cslib.Probability

namespace CslibFrontier.Communication

/-! ### Output distributions for public-coin protocols -/

/-- Output distribution of a public-coin protocol with Bob-local output `PublicCoin X Y (Y → Z)`
on inputs `(x, y)`. -/
noncomputable def bobOutputDist {X Y Z : Type*} (μ : PublicCoin X Y (Y → Z)) (x : X) (y : Y) :
    PMF Z :=
  μ.map fun p => p.run x y y

/-- Pushforward formula for `bobOutputDist`. -/
theorem bobOutputDist_eq_map {X Y Z : Type*} (μ : PublicCoin X Y (Y → Z)) (x : X) (y : Y) :
    bobOutputDist μ x y = μ.map fun p => p.run x y y := by rfl

/-- Output distribution of a transcript-output public-coin protocol `PublicCoin X Y Z` on
`(x, y)`. -/
noncomputable def transcriptOutputDist {X Y Z : Type*} (μ : PublicCoin X Y Z) (x : X) (y : Y) :
    PMF Z :=
  μ.map fun p => p.run x y

/-- Pushforward formula for `transcriptOutputDist`. -/
theorem transcriptOutputDist_eq_map {X Y Z : Type*} (μ : PublicCoin X Y Z) (x : X) (y : Y) :
    transcriptOutputDist μ x y = μ.map fun p => p.run x y := by rfl

/-- Embed a transcript-output public-coin protocol into a Bob-local-output protocol without
changing its depth or output distribution. -/
noncomputable def embedTranscriptProtocol {X Y Z : Type*} (μ : PublicCoin X Y Z) :
    PublicCoin X Y (Y → Z) :=
  μ.map (Protocol.map fun z _ => z)

/-- Embedding a transcript-output protocol preserves its output distribution. -/
theorem bobOutputDist_embedTranscriptProtocol {X Y Z : Type*} (μ : PublicCoin X Y Z)
    (x : X) (y : Y) :
    bobOutputDist (embedTranscriptProtocol μ) x y = transcriptOutputDist μ x y := by
  unfold bobOutputDist embedTranscriptProtocol transcriptOutputDist
  rw [PMF.map_comp]
  congr 1
  funext p
  simp

/-- Embedding a transcript-output protocol does not increase its depth. -/
theorem depth_embedTranscriptProtocol_le {X Y Z : Type*} (μ : PublicCoin X Y Z) :
    (embedTranscriptProtocol μ).depth ≤ μ.depth := by
  rw [PublicCoin.depth_le_iff]
  intro q hq
  rw [embedTranscriptProtocol, PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  simpa only [Protocol.depth_map] using PublicCoin.depth_le_depth hp

/-! ### Finite `ℓ₁` distance and data-processing inequality -/

/-- The `ℓ₁` distance `‖p - q‖₁ = ∑ a, |p(a) - q(a)|` between two probability mass functions on a
finite type. -/
noncomputable def l1Dist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a : α, |(p a).toReal - (q a).toReal|

/-- Explicit sum formula for `l1Dist`. -/
theorem l1Dist_eq_sum {α : Type*} [Fintype α] (p q : PMF α) :
    l1Dist p q = ∑ a : α, |(p a).toReal - (q a).toReal| := by rfl

/-- The `ℓ₁` distance is nonnegative. -/
theorem l1Dist_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The `ℓ₁` distance is twice the finite statistical distance `dist p q`. -/
theorem l1Dist_eq_two_mul_dist {α : Type*} [Fintype α] (p q : PMF α) :
    l1Dist p q = 2 * dist p q := by
  rw [Cslib.Probability.PMF.dist_eq, l1Dist]
  ring

/-- The `ℓ₁` distance is symmetric. -/
theorem l1Dist_comm {α : Type*} [Fintype α] (p q : PMF α) : l1Dist p q = l1Dist q p := by
  rw [l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist, dist_comm]

/-- The `ℓ₁` distance between a distribution and itself is zero. -/
@[simp]
theorem l1Dist_self {α : Type*} [Fintype α] (p : PMF α) : l1Dist p p = 0 := by
  simp [l1Dist]

/-- Triangle inequality for `ℓ₁` distance. -/
theorem l1Dist_triangle {α : Type*} [Fintype α] (p q r : PMF α) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  rw [l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist]
  linarith [dist_triangle p q r]

/-- Data-processing inequality for `ℓ₁` distance under deterministic post-processing. -/
theorem l1Dist_map_le {α β : Type*} [Fintype α] [Fintype β] (p q : PMF α) (h : α → β) :
    l1Dist (p.map h) (q.map h) ≤ l1Dist p q := by
  classical
  rw [l1Dist_eq_sum, l1Dist_eq_sum]
  have hfiber (b : β) :
      |(p.map h b).toReal - (q.map h b).toReal| ≤
        ∑ a ∈ Finset.univ.filter (fun a => h a = b), |(p a).toReal - (q a).toReal| := by
    have hp : (p.map h b).toReal = ∑ a ∈ Finset.univ.filter (fun a => h a = b), (p a).toReal := by
      rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : h a = b
      · simp [hab]
      · have hba : b ≠ h a := Ne.symm hab
        simp [hab, hba]
    have hq : (q.map h b).toReal = ∑ a ∈ Finset.univ.filter (fun a => h a = b), (q a).toReal := by
      rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : h a = b
      · simp [hab]
      · have hba : b ≠ h a := Ne.symm hab
        simp [hab, hba]
    rw [hp, hq, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    ∑ b : β, |(p.map h b).toReal - (q.map h b).toReal|
        ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => h a = b), |(p a).toReal - (q a).toReal| :=
          Finset.sum_le_sum fun b _ => hfiber b
    _ = ∑ a : α, |(p a).toReal - (q a).toReal| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-! ### Large-rectangle characterization of public-coin two-outcome protocols -/

/-- The probability mass of a combinatorial rectangle `R = (A, B)` under a joint PMF `ν`. -/
noncomputable def rectProb {X Y : Type*} (ν : PMF (X × Y)) (R : Finset X × Finset Y) : ℝ :=
  ∑ x ∈ R.1, ∑ y ∈ R.2, (ν (x, y)).toReal

/-- `rectProb` is nonnegative. -/
theorem rectProb_nonneg {X Y : Type*} (ν : PMF (X × Y)) (R : Finset X × Finset Y) :
    0 ≤ rectProb ν R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Acceptance probability of a Bob-local-output two-outcome public-coin protocol `μ` on inputs
drawn from `ν`. -/
noncomputable def bobAcceptProb {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y (Y → Bool)) (ν : PMF (X × Y)) : ℝ :=
  ∑ xy : X × Y, (ν xy).toReal * ((bobOutputDist μ xy.1 xy.2) true).toReal

/-- Acceptance probability of a deterministic Bob-local-output protocol `p` on inputs drawn from
`ν`. -/
noncomputable def detAcceptProb {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) (ν : PMF (X × Y)) : ℝ :=
  ∑ xy : X × Y, (ν xy).toReal * (if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0)

/-- The accepting rectangle associated with leaf `i` of a Bob-local-output deterministic
protocol. -/
noncomputable def acceptLeafRect {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) (i : Fin p.leafCount) : Finset X × Finset Y := by
  classical
  exact
    (Finset.univ.filter fun x => x ∈ p.leafAlice i,
     Finset.univ.filter fun y => y ∈ p.leafBob i ∧ p.leafOutput i y = true)

/-- The finset of nonempty accepting rectangles of a deterministic Bob-local-output protocol. -/
noncomputable def acceptRects {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) : Finset (Finset X × Finset Y) := by
  classical
  exact (Finset.univ.filter fun i : Fin p.leafCount =>
      (acceptLeafRect p i).1.Nonempty ∧ (acceptLeafRect p i).2.Nonempty).image
    (acceptLeafRect p)

/-- A deterministic protocol of depth `d` has at most `2 ^ d` nonempty accepting rectangles. -/
theorem card_acceptRects_le_two_pow_depth {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) :
    (acceptRects p).card ≤ 2 ^ p.depth := by
  classical
  calc
    (acceptRects p).card
        ≤ (Finset.univ.filter fun i : Fin p.leafCount =>
            (acceptLeafRect p i).1.Nonempty ∧ (acceptLeafRect p i).2.Nonempty).card :=
          Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin p.leafCount)).card := Finset.card_filter_le _ _
    _ = p.leafCount := by simp
    _ ≤ 2 ^ p.depth := p.leafCount_le_two_pow_depth

/-- Distinct leaves with nonempty accepting rectangles produce distinct rectangles. -/
private theorem acceptLeafRect_injOn {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) :
    Set.InjOn (acceptLeafRect p)
      {i : Fin p.leafCount | (acceptLeafRect p i).1.Nonempty ∧
        (acceptLeafRect p i).2.Nonempty} := by
  classical
  intro i hi j hj heq
  obtain ⟨x, hx⟩ := hi.1
  obtain ⟨y, hy⟩ := hi.2
  have hxi : x ∈ p.leafAlice i := by simpa [acceptLeafRect] using hx
  have hyi : y ∈ p.leafBob i := by
    have : y ∈ p.leafBob i ∧ p.leafOutput i y = true := by simpa [acceptLeafRect] using hy
    exact this.1
  have hxj : x ∈ p.leafAlice j := by
    have hx' : x ∈ (acceptLeafRect p j).1 := heq ▸ hx
    simpa [acceptLeafRect] using hx'
  have hyj : y ∈ p.leafBob j := by
    have hy' : y ∈ (acceptLeafRect p j).2 := heq ▸ hy
    have : y ∈ p.leafBob j ∧ p.leafOutput j y = true := by simpa [acceptLeafRect] using hy'
    exact this.1
  exact (Protocol.leaf_eq_iff.mpr ⟨hxi, hyi⟩).symm.trans (Protocol.leaf_eq_iff.mpr ⟨hxj, hyj⟩)

/-- The acceptance probability of a deterministic protocol equals the sum of `rectProb ν R` over
its nonempty accepting rectangles. -/
theorem detAcceptProb_eq_sum_acceptRects {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y (Y → Bool)) (ν : PMF (X × Y)) :
    detAcceptProb p ν = ∑ R ∈ acceptRects p, rectProb ν R := by
  classical
  have hsum_leaves :
      detAcceptProb p ν = ∑ i : Fin p.leafCount, rectProb ν (acceptLeafRect p i) := by
    unfold detAcceptProb
    rw [Fintype.sum_prod_type, Protocol.sum_eq_sum_leaves p]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rectProb acceptLeafRect
    dsimp only
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxa : x ∈ p.leafAlice i := (Finset.mem_filter.mp hx).2
    have hfilt :
        (Finset.univ.filter fun y => y ∈ p.leafBob i ∧ p.leafOutput i y = true) =
          (Finset.univ.filter fun y => y ∈ p.leafBob i).filter fun y => p.leafOutput i y =
            true := by
      ext y; simp
    conv_rhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyb : y ∈ p.leafBob i := (Finset.mem_filter.mp hy).2
    rw [Protocol.run_eq_leafOutput hxa hyb]
    cases p.leafOutput i y <;> simp
  rw [hsum_leaves, acceptRects, Finset.sum_image]
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hnot : ¬ ((acceptLeafRect p i).1.Nonempty ∧ (acceptLeafRect p i).2.Nonempty) := by
      simpa using hi
    rcases not_and_or.mp hnot with h1 | h2
    · rw [rectProb, Finset.not_nonempty_iff_eq_empty.mp h1, Finset.sum_empty]
    · rw [rectProb]
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.sum_empty]
  · intro i hi j hj heq
    exact acceptLeafRect_injOn p (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 heq

private theorem bobAcceptProb_eq_tsum_detAcceptProb {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y (Y → Bool)) (ν : PMF (X × Y)) :
    bobAcceptProb μ ν = ∑' p : Protocol X Y (Y → Bool), (μ p).toReal * detAcceptProb p ν := by
  have hμ_sum : Summable fun p => (μ p).toReal := by
    have h1 : Summable fun p => (μ p).toNNReal :=
      ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    simpa [ENNReal.toReal] using NNReal.summable_coe.mpr h1
  have hpoint (x : X) (y : Y) :
      ((bobOutputDist μ x y) true).toReal =
        ∑' p : Protocol X Y (Y → Bool),
          (μ p).toReal * (if p.run x y y then (1 : ℝ) else 0) := by
    rw [bobOutputDist_eq_map, PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun p => by
        split_ifs
        · exact μ.apply_ne_top p
        · exact ENNReal.zero_ne_top)]
    refine tsum_congr fun p => ?_
    cases p.run x y y <;> simp
  unfold bobAcceptProb detAcceptProb
  simp_rw [hpoint, ← tsum_mul_left, Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (f := fun xy p =>
      (ν xy).toReal * ((μ p).toReal * if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0))]
  · refine tsum_congr fun p => ?_
    refine Finset.sum_congr rfl fun xy _ => by ring
  · intro xy _
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hμ_sum
    have hν1 : (ν xy).toReal ≤ 1 := by
      have h := PMF.coe_le_one ν xy
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
    have hite : (if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc
      (ν xy).toReal * ((μ p).toReal * if p.run xy.1 xy.2 xy.2 then (1 : ℝ) else 0)
          ≤ 1 * ((μ p).toReal * 1) := by gcongr
      _ = (μ p).toReal := by ring

/-- Rectangle decomposition for bounded-depth public-coin two-outcome communication protocols:
any protocol of depth at most `c` admits a nonnegative weight function `ρ` on rectangles such that
for every input distribution `ν`, its acceptance probability is `∑_R ρ(R) ν(R)` and equals
`η + ∑_{R : ν(R) ≥ 2^{-2c}} ρ(R) ν(R)` for some `η ∈ [0, 2^{-c})`. -/
theorem publicCoin_rectangle_characterization {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y (Y → Bool)) (c : ℕ) (hc : μ.depth ≤ c) :
    ∃ ρ : Finset X × Finset Y → ℝ,
      (∀ R, 0 ≤ ρ R) ∧
      ∀ ν : PMF (X × Y),
        bobAcceptProb μ ν = ∑ R : Finset X × Finset Y, ρ R * rectProb ν R ∧
        ∃ η : ℝ, 0 ≤ η ∧ η < ((2 ^ c : ℝ))⁻¹ ∧
          bobAcceptProb μ ν =
            η + ∑ R : Finset X × Finset Y with ((2 ^ (2 * c) : ℝ))⁻¹ ≤ rectProb ν R,
              ρ R * rectProb ν R := by
  classical
  have hμ_sum : Summable fun p => (μ p).toReal := by
    have h1 : Summable fun p => (μ p).toNNReal :=
      ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    simpa [ENNReal.toReal] using NNReal.summable_coe.mpr h1
  have hμ_tsum_one : ∑' p : Protocol X Y (Y → Bool), (μ p).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun p => μ.apply_ne_top p), μ.tsum_coe, ENNReal.toReal_one]
  let ρ : Finset X × Finset Y → ℝ := fun R =>
    ∑' p : Protocol X Y (Y → Bool), if R ∈ acceptRects p then (μ p).toReal else 0
  have hρ_summable (R : Finset X × Finset Y) :
      Summable fun p : Protocol X Y (Y → Bool) => if R ∈ acceptRects p then (μ p).toReal else 0 :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hμ_sum
  refine ⟨ρ, fun R => tsum_nonneg fun p => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl],
    fun ν => ?_⟩
  have htotal : bobAcceptProb μ ν = ∑ R : Finset X × Finset Y, ρ R * rectProb ν R := by
    rw [bobAcceptProb_eq_tsum_detAcceptProb]
    simp_rw [detAcceptProb_eq_sum_acceptRects]
    have hinner (p : Protocol X Y (Y → Bool)) :
        (μ p).toReal * ∑ R ∈ acceptRects p, rectProb ν R =
          ∑ R : Finset X × Finset Y,
            (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R := by
      rw [Finset.mul_sum]
      symm
      calc
        ∑ R : Finset X × Finset Y,
            (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R
            = ∑ R : Finset X × Finset Y,
                if R ∈ acceptRects p then (μ p).toReal * rectProb ν R else 0 :=
              Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
        _ = ∑ R ∈ Finset.univ.filter (fun R => R ∈ acceptRects p),
              (μ p).toReal * rectProb ν R := (Finset.sum_filter _ _).symm
        _ = ∑ R ∈ acceptRects p, (μ p).toReal * rectProb ν R := by
              congr 1; ext R; simp
    simp_rw [hinner]
    rw [Summable.tsum_finsetSum (fun R _ => (hρ_summable R).mul_right (rectProb ν R))]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [tsum_mul_right]
  refine ⟨htotal, ?_⟩
  let η : ℝ :=
    ∑ R : Finset X × Finset Y with rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹,
      ρ R * rectProb ν R
  have hsplit :
      bobAcceptProb μ ν =
        η + ∑ R : Finset X × Finset Y with ((2 ^ (2 * c) : ℝ))⁻¹ ≤ rectProb ν R,
          ρ R * rectProb ν R := by
    rw [htotal]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset X × Finset Y))
      (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹) (fun R => ρ R * rectProb ν R)).symm
    simpa only [not_lt] using hpart
  refine ⟨η, ?_, ?_, hsplit⟩
  · exact Finset.sum_nonneg fun R _ => mul_nonneg
      (tsum_nonneg fun p => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (rectProb_nonneg ν R)
  · have hη_eq :
        η = ∑' p : Protocol X Y (Y → Bool),
          (μ p).toReal *
            ∑ R ∈ (acceptRects p).filter (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹),
              rectProb ν R := by
      dsimp only [η, ρ]
      have hterm (R : Finset X × Finset Y) :
          (∑' p, if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R =
            ∑' p, (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R :=
        (tsum_mul_right).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun R _ => (hρ_summable R).mul_right (rectProb ν R))]
      refine tsum_congr fun p => ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      calc
        ∑ R : Finset X × Finset Y,
            (if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
              (if R ∈ acceptRects p then (μ p).toReal else 0) * rectProb ν R else 0)
            = ∑ R : Finset X × Finset Y,
                if R ∈ acceptRects p then
                  (if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                    (μ p).toReal * rectProb ν R else 0)
                else 0 :=
              Finset.sum_congr rfl fun R _ => by
                by_cases h1 : R ∈ acceptRects p <;>
                  by_cases h2 : rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ <;>
                  simp [h1, h2]
        _ = ∑ R ∈ Finset.univ.filter (fun R => R ∈ acceptRects p),
              if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                (μ p).toReal * rectProb ν R else 0 := (Finset.sum_filter _ _).symm
        _ = ∑ R ∈ acceptRects p,
              if rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹ then
                (μ p).toReal * rectProb ν R else 0 := by
              congr 1; ext R; simp
    rw [hη_eq]
    let g : Protocol X Y (Y → Bool) → ℝ := fun p =>
      ∑ R ∈ (acceptRects p).filter (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹), rectProb ν R
    have hg_lt (p : Protocol X Y (Y → Bool)) (hp : p ∈ μ.support) :
        g p < ((2 ^ c : ℝ))⁻¹ := by
      have hpdepth : p.depth ≤ c := by
        have h := (PublicCoin.depth_le_iff.mp hc) p hp
        exact_mod_cast h
      set S := (acceptRects p).filter (fun R => rectProb ν R < ((2 ^ (2 * c) : ℝ))⁻¹)
      by_cases hS : S.Nonempty
      · have hlt : ∑ R ∈ S, rectProb ν R < ∑ _R ∈ S, ((2 ^ (2 * c) : ℝ))⁻¹ :=
          Finset.sum_lt_sum_of_nonempty hS fun R hR => (Finset.mem_filter.mp hR).2
        have hcard : S.card ≤ 2 ^ c :=
          (Finset.card_filter_le _ _).trans ((card_acceptRects_le_two_pow_depth p).trans
            (Nat.pow_le_pow_right (by norm_num) hpdepth))
        have hle : (S.card : ℝ) * ((2 ^ (2 * c) : ℝ))⁻¹ ≤ ((2 ^ c : ℝ))⁻¹ := by
          calc
            (S.card : ℝ) * ((2 ^ (2 * c) : ℝ))⁻¹
                ≤ ((2 ^ c : ℝ)) * ((2 ^ (2 * c) : ℝ))⁻¹ := by
                  gcongr
                  exact_mod_cast hcard
            _ = ((2 ^ c : ℝ))⁻¹ := by
                  rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
                    one_mul]
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        exact lt_of_lt_of_le hlt hle
      · dsimp only [g]
        change ∑ R ∈ S, rectProb ν R < ((2 ^ c : ℝ))⁻¹
        rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
        positivity
    obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
    have hdiff_nonneg (p : Protocol X Y (Y → Bool)) :
        0 ≤ (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) := by
      by_cases hp : p ∈ μ.support
      · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg_lt p hp).le)
      · rw [(PMF.apply_eq_zero_iff μ p).mpr hp, ENNReal.toReal_zero, zero_mul]
    have hdiff_pos : 0 < (μ p₀).toReal * (((2 ^ c : ℝ))⁻¹ - g p₀) := by
      have hμp₀ : 0 < (μ p₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff μ p₀).mp hp₀) (μ.apply_ne_top p₀)
      exact mul_pos hμp₀ (sub_pos.mpr (hg_lt p₀ hp₀))
    have hsum_g : Summable fun p => (μ p).toReal * g p := by
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => rectProb_nonneg ν _))
        (fun p => ?_) (hμ_sum.mul_right (((2 ^ c : ℝ))⁻¹))
      by_cases hp : p ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hg_lt p hp).le ENNReal.toReal_nonneg
      · rw [(PMF.apply_eq_zero_iff μ p).mpr hp, ENNReal.toReal_zero, zero_mul, zero_mul]
    have hsum_diff : Summable fun p => (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) := by
      have heq : (fun p => (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p)) =
          fun p => (μ p).toReal * ((2 ^ c : ℝ))⁻¹ - (μ p).toReal * g p := by
        ext p; ring
      rw [heq]
      exact (hμ_sum.mul_right _).sub hsum_g
    have htsum_pos : 0 < ∑' p, (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) :=
      lt_of_lt_of_le hdiff_pos (hsum_diff.le_tsum p₀ fun p _ => hdiff_nonneg p)
    have htsum_eq :
        ∑' p, (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p) =
          ((2 ^ c : ℝ))⁻¹ - ∑' p, (μ p).toReal * g p := by
      have heq : (fun p => (μ p).toReal * (((2 ^ c : ℝ))⁻¹ - g p)) =
          fun p => (μ p).toReal * ((2 ^ c : ℝ))⁻¹ - (μ p).toReal * g p := by
        ext p; ring
      rw [heq, (hμ_sum.mul_right _).tsum_sub hsum_g, tsum_mul_right, hμ_tsum_one, one_mul]
    linarith

/-- Transcript-output specialization of `publicCoin_rectangle_characterization`. -/
theorem publicCoin_rectangle_characterization_transcript {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PublicCoin X Y Bool) (c : ℕ) (hc : μ.depth ≤ c) :
    ∃ ρ : Finset X × Finset Y → ℝ,
      (∀ R, 0 ≤ ρ R) ∧
      ∀ ν : PMF (X × Y),
        (∑ xy : X × Y, (ν xy).toReal * ((transcriptOutputDist μ xy.1 xy.2) true).toReal) =
          ∑ R : Finset X × Finset Y, ρ R * rectProb ν R ∧
        ∃ η : ℝ, 0 ≤ η ∧ η < ((2 ^ c : ℝ))⁻¹ ∧
          (∑ xy : X × Y, (ν xy).toReal * ((transcriptOutputDist μ xy.1 xy.2) true).toReal) =
            η + ∑ R : Finset X × Finset Y with ((2 ^ (2 * c) : ℝ))⁻¹ ≤ rectProb ν R,
              ρ R * rectProb ν R := by
  have hc' : (embedTranscriptProtocol μ).depth ≤ c :=
    (depth_embedTranscriptProtocol_le μ).trans hc
  obtain ⟨ρ, hρ, hmain⟩ := publicCoin_rectangle_characterization (embedTranscriptProtocol μ) c hc'
  refine ⟨ρ, hρ, fun ν => ?_⟩
  have heq :
      bobAcceptProb (embedTranscriptProtocol μ) ν =
        ∑ xy : X × Y, (ν xy).toReal * ((transcriptOutputDist μ xy.1 xy.2) true).toReal := by
    unfold bobAcceptProb
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [bobOutputDist_embedTranscriptProtocol]
  rw [← heq]
  exact hmain ν

/-! ### Bit-string transmission and XOR-lifted decision-tree simulation -/

/-- Alice sends a `k`-bit string `s x` bit-by-bit to Bob, then outputs `cont (s x)`. -/
def sendBitString {X Y β : Type*} :
    ∀ k : ℕ, (X → BitString k) → (BitString k → β) → Protocol X Y β
  | 0, _, cont => .output (cont Fin.elim0)
  | k + 1, s, cont =>
    .alice (fun x => s x 0)
      (sendBitString k (fun x i => s x i.succ) fun r => cont (Fin.cons false r))
      (sendBitString k (fun x i => s x i.succ) fun r => cont (Fin.cons true r))

/-- Running `sendBitString k s cont` produces `cont (s x)`. -/
theorem sendBitString_run {X Y β : Type*} :
    ∀ (k : ℕ) (s : X → BitString k) (cont : BitString k → β) (x : X) (y : Y),
      (sendBitString k s cont).run x y = cont (s x)
  | 0, s, cont, x, _ => by
      simp only [sendBitString, Protocol.run]
      congr 1
      funext i; exact Fin.elim0 i
  | k + 1, s, cont, x, y => by
      simp only [sendBitString, Protocol.run]
      cases h0 : s x 0
      · simp only [Bool.cond_false]
        rw [sendBitString_run k]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp
      · simp only [Bool.cond_true]
        rw [sendBitString_run k]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp

/-- Sending a `k`-bit string uses at most `k` bits of communication. -/
theorem sendBitString_depth_le {X Y β : Type*} :
    ∀ (k : ℕ) (s : X → BitString k) (cont : BitString k → β),
      (sendBitString (Y := Y) k s cont).depth ≤ k
  | 0, _, _ => by simp [sendBitString]
  | k + 1, s, cont => by
      simp only [sendBitString, Protocol.depth]
      have h0 := sendBitString_depth_le (Y := Y) k (fun x i => s x i.succ)
        fun r => cont (Fin.cons false r)
      have h1 := sendBitString_depth_le (Y := Y) k (fun x i => s x i.succ)
        fun r => cont (Fin.cons true r)
      omega

/-- Simulate a deterministic decision tree `t` on the pointwise XOR of Alice's and Bob's Boolean
inputs using two bits of communication per query. -/
def simDecisionTreeXor {ι β : Type*} :
    DecisionTree ι β → Protocol (ι → Bool) (ι → Bool) β
  | .leaf b => .output b
  | .node x t₀ t₁ =>
    .alice (fun f => f x)
      (.bob (fun g => g x) (simDecisionTreeXor t₀) (simDecisionTreeXor t₁))
      (.bob (fun g => g x) (simDecisionTreeXor t₁) (simDecisionTreeXor t₀))

/-- `simDecisionTreeXor t` evaluates `t` on `x ↦ xor (f x) (g x)`. -/
theorem simDecisionTreeXor_run {ι β : Type*} (t : DecisionTree ι β) (f g : ι → Bool) :
    (simDecisionTreeXor t).run f g = t.eval (fun x => xor (f x) (g x)) := by
  induction t with
  | leaf b => rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [simDecisionTreeXor, Protocol.run, DecisionTree.eval]
    cases hf : f x <;> cases hg : g x <;> simp [ih₀, ih₁]

/-- `simDecisionTreeXor t` communicates at most `2 * t.depth` bits. -/
theorem simDecisionTreeXor_depth_le {ι β : Type*} (t : DecisionTree ι β) :
    (simDecisionTreeXor t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf b => simp [simDecisionTreeXor, DecisionTree.depth]
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [simDecisionTreeXor, Protocol.depth, DecisionTree.depth_node]
    omega

end CslibFrontier.Communication
