module

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Probability.Concentration
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-Way and Simultaneous Message Passing Randomized Communication Complexity

This module defines deterministic and public-coin one-way communication protocols and simultaneous
message passing (SMP) protocols on `Cslib.RandomizedCost`, proves the linear `Ω(k)` public-coin
one-way communication lower bound for the Augmented-Index promise problem, and deduces the
`Ω(log n)` public-coin SMP lower bound for Greater-Than on `Fin n` via a binary suffix reduction.

## Main definitions

* `CslibFrontier.Communication.OneWayProtocol`: deterministic one-way communication protocols in
  which Alice sends a `cost`-bit message to Bob, with `run`, `randomizedCost`, and `runAll`.
* `CslibFrontier.Communication.SMPProtocol`: deterministic simultaneous message passing protocols
  in which Alice and Bob each send a `cost`-bit message to a referee, with `run`, `randomizedCost`,
  and `toOneWay`.
* `CslibFrontier.Communication.AugmentedIndexBob`,
  `CslibFrontier.Communication.makeAugmentedIndexBob`,
  `CslibFrontier.Communication.augmentedIndexPromise`,
  `CslibFrontier.Communication.augmentedIndexFun`,
  `CslibFrontier.Communication.augmentedIndexRel`: the Augmented-Index promise problem on `k`-bit
  strings.
* `CslibFrontier.Communication.chakrabartiBobBits`: binary suffix encoding reducing Augmented-Index
  to Greater-Than.

## Main results

* `CslibFrontier.Communication.oneWay_ecomplexity_le_smp`,
  `CslibFrontier.Communication.oneWay_ecomplexityFun_le_smp`: public-coin one-way complexity is at
  most public-coin SMP complexity.
* `CslibFrontier.Communication.div_le_oneWay_ecomplexity_augmentedIndex`: any public-coin one-way
  protocol solving Augmented-Index on `k` bits with error at most `1 / 3` sends at least `k / 400`
  bits.
* `CslibFrontier.Communication.greaterThan_chakrabarti_eq`: correctness of the binary suffix
  reduction from Augmented-Index to `greaterThan` on `Fin (2 ^ k)`.
* `CslibFrontier.Communication.log_div_le_smp_ecomplexityFun_greaterThan`: any public-coin SMP
  protocol computing `greaterThan` on `Fin n` with error at most `1 / 3` has message cost at least
  `Nat.log 2 n / 400`.
-/

public section

namespace CslibFrontier.Communication

open Finset Cslib Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### 1. One-Way and Simultaneous Message Passing Protocols -/

/-- A deterministic one-way communication protocol from Alice (`x : X`) to Bob (`y : Y`) with
output in `Z` and message length `cost`. -/
structure OneWayProtocol (X Y Z : Type*) where
  /-- Length in bits of Alice's message to Bob. -/
  cost : ℕ
  /-- Alice's message encoder. -/
  alice : X → BitString cost
  /-- Bob's output decoder given Alice's message and his own input. -/
  bob : BitString cost → Y → Z

namespace OneWayProtocol

variable {X Y Z : Type*}

/-- Evaluate a deterministic one-way protocol on inputs `x` and `y`. -/
@[expose]
def run (p : OneWayProtocol X Y Z) (x : X) (y : Y) : Z :=
  p.bob (p.alice x) y

/-- Deterministic one-way protocols packaged as a `Cslib.RandomizedCost` model on `X × Y`. -/
@[expose]
def randomizedCost (X Y Z : Type*) : RandomizedCost (OneWayProtocol X Y Z) (X × Y) Z where
  eval p q := p.run q.1 q.2
  cost := OneWayProtocol.cost

/-- Sequence `k` Boolean one-way protocols by zero-extending each message to the maximum message
length `c` and packing the `k` words into `k * c` bits. -/
def runAll {k : ℕ} (ms : Fin k → OneWayProtocol X Y Bool) (g : (Fin k → Bool) → Bool) :
    OneWayProtocol X Y Bool :=
  let c := Finset.univ.sup fun i ↦ (ms i).cost
  { cost := k * c
    alice := fun x idx ↦
      let ij := finProdFinEquiv.symm idx
      BitString.zeroExtend (d' := c) ((ms ij.1).alice x) ij.2
    bob := fun m y ↦
      g fun i ↦
        (ms i).bob
          (fun j ↦
            m (finProdFinEquiv
              (i, ⟨j.1, j.2.trans_le (Finset.le_sup (f := fun i ↦ (ms i).cost) (mem_univ i))⟩)))
          y }

/-- Running `OneWayProtocol.runAll` applies `g` to the outputs of the `k` component protocols. -/
@[simp]
theorem run_runAll {k : ℕ} (ms : Fin k → OneWayProtocol X Y Bool) (g : (Fin k → Bool) → Bool)
    (x : X) (y : Y) :
    (runAll ms g).run x y = g fun i ↦ (ms i).run x y := by
  dsimp only [run, runAll]
  congr 1
  funext i
  congr 1
  funext j
  rw [finProdFinEquiv.symm_apply_apply]
  simp [BitString.zeroExtend, j.isLt]

/-- If every protocol in `ms` sends at most `d` bits, `OneWayProtocol.runAll ms g` sends at most
`k * d` bits. -/
theorem cost_runAll_le {k d : ℕ} {ms : Fin k → OneWayProtocol X Y Bool}
    {g : (Fin k → Bool) → Bool} (h : ∀ i, (ms i).cost ≤ d) :
    (runAll ms g).cost ≤ k * d :=
  Nat.mul_le_mul_left k (Finset.sup_le fun i _ ↦ h i)

/-- Every input pair admits a zero-cost one-way protocol outputting `false`. -/
theorem exists_cost_zero (X Y : Type*) :
    ∃ p : OneWayProtocol X Y Bool, p.cost = 0 :=
  ⟨⟨0, fun _ i ↦ i.elim0, fun _ _ ↦ false⟩, rfl⟩

end OneWayProtocol

/-- A deterministic simultaneous message passing (SMP) protocol in which Alice and Bob each send a
`cost`-bit message to a third-party referee. -/
structure SMPProtocol (X Y Z : Type*) where
  /-- Length in bits of each player's message to the referee. -/
  cost : ℕ
  /-- Alice's message encoder. -/
  alice : X → BitString cost
  /-- Bob's message encoder. -/
  bob : Y → BitString cost
  /-- The referee's output decoder from the two messages. -/
  referee : BitString cost → BitString cost → Z

namespace SMPProtocol

variable {X Y Z : Type*}

/-- Evaluate a deterministic SMP protocol on inputs `x` and `y`. -/
@[expose]
def run (p : SMPProtocol X Y Z) (x : X) (y : Y) : Z :=
  p.referee (p.alice x) (p.bob y)

/-- Explicit evaluation formula for `SMPProtocol.run`. -/
theorem run_eq (p : SMPProtocol X Y Z) (x : X) (y : Y) :
    p.run x y = p.referee (p.alice x) (p.bob y) := rfl

/-- Deterministic SMP protocols packaged as a `Cslib.RandomizedCost` model on `X × Y`. -/
@[expose]
def randomizedCost (X Y Z : Type*) : RandomizedCost (SMPProtocol X Y Z) (X × Y) Z where
  eval p q := p.run q.1 q.2
  cost := SMPProtocol.cost

/-- Simulate an SMP protocol by a one-way protocol in which Bob evaluates the referee. -/
def toOneWay (p : SMPProtocol X Y Z) : OneWayProtocol X Y Z where
  cost := p.cost
  alice := p.alice
  bob m y := p.referee m (p.bob y)

/-- `SMPProtocol.toOneWay` computes the same output as `p` on every input pair. -/
@[simp]
theorem run_toOneWay (p : SMPProtocol X Y Z) (x : X) (y : Y) :
    p.toOneWay.run x y = p.run x y := by
  rfl

/-- `SMPProtocol.toOneWay` preserves the message cost of `p`. -/
@[simp]
theorem cost_toOneWay (p : SMPProtocol X Y Z) : p.toOneWay.cost = p.cost := by
  rfl

end SMPProtocol

/-- One-way public-coin communication complexity is at most SMP public-coin communication
complexity on any promise set `A`. -/
theorem oneWay_ecomplexity_le_smp {X Y Z : Type*} (ε : ℝ) (R : (X × Y) → Z → Prop)
    (A : Set (X × Y)) :
    (OneWayProtocol.randomizedCost X Y Z).ecomplexity ε R A ≤
      (SMPProtocol.randomizedCost X Y Z).ecomplexity ε R A :=
  RandomizedCost.ecomplexity_comap_le
    (C := OneWayProtocol.randomizedCost X Y Z) (C' := SMPProtocol.randomizedCost X Y Z)
    (S := R) (A := A) (B := A) (ε := ε)
    SMPProtocol.toOneWay id (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) fun _ hx ↦ hx

/-- Function-form specialization of `oneWay_ecomplexity_le_smp`. -/
theorem oneWay_ecomplexityFun_le_smp {X Y Z : Type*} (ε : ℝ) (f : X → Y → Z) :
    (OneWayProtocol.randomizedCost X Y Z).ecomplexityFun ε (fun q ↦ f q.1 q.2) ≤
      (SMPProtocol.randomizedCost X Y Z).ecomplexityFun ε (fun q ↦ f q.1 q.2) :=
  oneWay_ecomplexity_le_smp ε (fun q z ↦ f q.1 q.2 = z) Set.univ

/-! ### 2. Augmented-Index and the Miltersen–Nisan–Safra–Wigderson Lower Bound -/

/-- Bob's input type in Augmented-Index on `k` bits: a target index `i : Fin k` paired with the
suffix bits at positions `j > i`. -/
abbrev AugmentedIndexBob (k : ℕ) : Type :=
  Σ i : Fin k, {j : Fin k // i < j} → Bool

/-- Construct Bob's valid Augmented-Index input from Alice's bit string `x` and index `i`. -/
def makeAugmentedIndexBob {k : ℕ} (x : BitString k) (i : Fin k) : AugmentedIndexBob k :=
  ⟨i, fun j ↦ x j.1⟩

/-- Promise set of valid input pairs `(x, y)` for Augmented-Index: Bob's suffix bits agree with
Alice's bit string `x` on all coordinates `j > i`. -/
def augmentedIndexPromise (k : ℕ) : Set (BitString k × AugmentedIndexBob k) :=
  {q | q.2 = makeAugmentedIndexBob q.1 q.2.1}

/-- Target Boolean value of Augmented-Index: the `i`-th bit `x i` of Alice's string. -/
def augmentedIndexFun (k : ℕ) (q : BitString k × AugmentedIndexBob k) : Bool :=
  q.1 q.2.1

/-- Relation solved by Augmented-Index protocols. -/
def augmentedIndexRel (k : ℕ) (q : BitString k × AugmentedIndexBob k) (b : Bool) : Prop :=
  augmentedIndexFun k q = b

private def errVec {k : ℕ} (dec : AugmentedIndexBob k → Bool) (x : BitString k) : BitString k :=
  fun i ↦ decide (dec (makeAugmentedIndexBob x i) ≠ x i)

private theorem errVec_injective {k : ℕ} (dec : AugmentedIndexBob k → Bool) :
    Function.Injective (errVec dec) := by
  intro x x' hxx'
  by_contra hne
  have hD : (Finset.univ.filter fun i : Fin k ↦ x i ≠ x' i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := (Finset.univ.filter fun i : Fin k ↦ x i ≠ x' i).max' hD
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ x i ≠ x' i) := Finset.max'_mem _ hD
  have hi₀_ne : x i₀ ≠ x' i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hbob : makeAugmentedIndexBob x i₀ = makeAugmentedIndexBob x' i₀ := by
    unfold makeAugmentedIndexBob
    congr 1
    funext ⟨j, hj⟩
    by_contra hjne
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin k ↦ x i ≠ x' i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    exact not_le_of_gt hj (Finset.le_max' _ j hj_mem)
  have herr : errVec dec x i₀ = errVec dec x' i₀ := congrFun hxx' i₀
  simp only [errVec, hbob] at herr
  revert hi₀_ne herr
  cases dec (makeAugmentedIndexBob x' i₀) <;> cases x i₀ <;> cases x' i₀ <;> decide

private theorem card_low_weight_le (k : ℕ) :
    (#(Finset.univ.filter fun e : BitString k ↦
        ((Finset.univ.filter fun i : Fin k ↦ e i = true).card : ℝ) ≤ (3 / 10 : ℝ) * k) : ℝ) ≤
      (2 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) / 25) := by
  let score : Fin k → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ (i : Fin k) (b : Bool),
      b ∈ (PMF.uniformOfFintype Bool).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i b _
    cases b <;> simp [score]
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul
    (p := fun _ : Fin k ↦ PMF.uniformOfFintype Bool) (score := score) hscore
    (γ := (1 / 5 : ℝ)) (by norm_num)
  have hmean :
      (∑ _i : Fin k, ∑ b : Bool, ((PMF.uniformOfFintype Bool) b).toReal * score _i b) =
        (k : ℝ) / 2 := by
    have h1 : (∑ b : Bool, ((PMF.uniformOfFintype Bool) b).toReal * if b then (1 : ℝ) else 0) =
        1 / 2 := by
      simp [PMF.uniformOfFintype_apply]
    simp only [score, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_eq : ∀ e : BitString k,
      (∑ i : Fin k, score i (e i)) =
        ((Finset.univ.filter fun i : Fin k ↦ e i = true).card : ℝ) := by
    intro e
    simp [score, Finset.sum_boole]
  have hset :
      {e : Fin k → Bool |
        ∑ i : Fin k, score i (e i) ≤
          (∑ i : Fin k, ∑ b : Bool, ((PMF.uniformOfFintype Bool) b).toReal * score i b) -
            (Fintype.card (Fin k) : ℝ) * (1 / 5)} =
      {e : BitString k |
        ((Finset.univ.filter fun i : Fin k ↦ e i = true).card : ℝ) ≤ (3 / 10 : ℝ) * k} := by
    ext e
    simp only [Set.mem_ofPred_eq, hsum_eq, hmean, Fintype.card_fin]
    constructor <;> intro h <;> linarith
  rw [hset, Fintype.card_fin] at hhoeff
  have hbridge := PMF.card_filter_pi_le_of_toOuterMeasure_le
    (ι := Fin k) (β := Bool)
    (P := fun e : BitString k ↦
      ((Finset.univ.filter fun i : Fin k ↦ e i = true).card : ℝ) ≤ (3 / 10 : ℝ) * k)
    hhoeff
  rw [Fintype.card_bool, Nat.cast_ofNat, Fintype.card_fin] at hbridge
  refine hbridge.trans_eq ?_
  congr 1
  congr 1
  ring

private theorem two_mul_div_sub_two_lt_cost_of_distributionalError_le {k : ℕ} (hk : 0 < k)
    (p : OneWayProtocol (BitString k) (AugmentedIndexBob k) Bool)
    (herr :
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool).distributionalError p
        ((PMF.uniformOfFintype (BitString k × Fin k)).map
          fun q ↦ (q.1, makeAugmentedIndexBob q.1 q.2))
        (augmentedIndexRel k) ≤ 1 / 5) :
    2 * (k : ℝ) / 25 - 2 < (p.cost : ℝ) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let badPair : BitString k × Fin k → Prop :=
    fun q ↦ ¬p.run q.1 (makeAugmentedIndexBob q.1 q.2) = q.1 q.2
  have herr_unif :
      ((PMF.uniformOfFintype (BitString k × Fin k)).toOuterMeasure {q | badPair q}).toReal ≤
        1 / 5 := by
    change (((PMF.uniformOfFintype (BitString k × Fin k)).map
      fun q ↦ (q.1, makeAugmentedIndexBob q.1 q.2)).toOuterMeasure
        {q' | ¬augmentedIndexRel k q' (p.run q'.1 q'.2)}).toReal ≤ 1 / 5 at herr
    rw [PMF.toOuterMeasure_map_apply] at herr
    convert herr using 3
    ext ⟨x, i⟩
    simp [badPair, augmentedIndexRel, augmentedIndexFun, makeAugmentedIndexBob, eq_comm]
  have hbad_card :
      (#(Finset.univ.filter badPair) : ℝ) ≤ ((2 : ℝ) ^ k * k) * (1 / 5) := by
    have h := PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le badPair herr_unif
    simpa [Fintype.card_prod, BitString.card, Fintype.card_fin] using h
  let wt : BitString k → ℕ := fun x ↦
    (Finset.univ.filter fun i : Fin k ↦ errVec (p.bob (p.alice x)) x i = true).card
  have hbad_eq_sum : #(Finset.univ.filter badPair) = ∑ x : BitString k, wt x := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [wt]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases heq : p.bob (p.alice x) (makeAugmentedIndexBob x i) = x i <;>
      simp [errVec, OneWayProtocol.run, heq]
  let goodSet : Finset (BitString k) :=
    Finset.univ.filter fun x : BitString k ↦ (wt x : ℝ) ≤ (3 / 10 : ℝ) * k
  let badSet : Finset (BitString k) :=
    Finset.univ.filter fun x : BitString k ↦ ¬(wt x : ℝ) ≤ (3 / 10 : ℝ) * k
  have hpart : goodSet.card + badSet.card = 2 ^ k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, BitString.card]
  have hbad_lower : (badSet.card : ℝ) * ((3 / 10 : ℝ) * k) ≤ ∑ x : BitString k, (wt x : ℝ) := by
    calc
      (badSet.card : ℝ) * ((3 / 10 : ℝ) * k)
          = ∑ _x ∈ badSet, ((3 / 10 : ℝ) * k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ badSet, (wt x : ℝ) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            exact (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ ≤ ∑ x ∈ Finset.univ, (wt x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Nat.cast_nonneg _
  have hsum_cast : (∑ x : BitString k, (wt x : ℝ)) ≤ ((2 : ℝ) ^ k * k) * (1 / 5) := by
    have hcast : (∑ x : BitString k, (wt x : ℝ)) = (#(Finset.univ.filter badPair) : ℝ) := by
      exact_mod_cast hbad_eq_sum.symm
    linarith
  have hbadSet_le : (badSet.card : ℝ) ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ k := by
    have hmul : (badSet.card : ℝ) * ((3 / 10 : ℝ) * k) ≤ ((2 / 3 : ℝ) * (2 : ℝ) ^ k) *
        ((3 / 10 : ℝ) * k) := by
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hgoodSet_ge : (1 / 3 : ℝ) * (2 : ℝ) ^ k ≤ (goodSet.card : ℝ) := by
    have hpR : (goodSet.card : ℝ) + (badSet.card : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast hpart
    linarith
  let lowWt : Finset (BitString k) :=
    Finset.univ.filter fun e : BitString k ↦
      ((Finset.univ.filter fun i : Fin k ↦ e i = true).card : ℝ) ≤ (3 / 10 : ℝ) * k
  have hfiber : ∀ m : BitString p.cost,
      (goodSet.filter fun x ↦ p.alice x = m).card ≤ lowWt.card := by
    intro m
    refine Finset.card_le_card_of_injOn (errVec (p.bob m)) (fun x hx ↦ ?_) ?_
    · obtain ⟨hxg, hxm⟩ := Finset.mem_filter.mp hx
      have hwt : (wt x : ℝ) ≤ (3 / 10 : ℝ) * k := (Finset.mem_filter.mp hxg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [wt, hxm] using hwt
    · intro x₁ _ x₂ _ heq
      exact errVec_injective (p.bob m) heq
  have hgood_le_msgs : goodSet.card ≤ 2 ^ p.cost * lowWt.card := by
    calc
      goodSet.card = ∑ m : BitString p.cost, (goodSet.filter fun x ↦ p.alice x = m).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := p.alice) (t := Finset.univ)]
        intro _ _
        exact Finset.mem_univ _
      _ ≤ ∑ _m : BitString p.cost, lowWt.card := Finset.sum_le_sum fun m _ ↦ hfiber m
      _ = 2 ^ p.cost * lowWt.card := by
        rw [Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul]
  have hgood_real :
      (1 / 3 : ℝ) * (2 : ℝ) ^ k ≤
        (2 : ℝ) ^ p.cost * ((2 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) / 25)) := by
    calc
      (1 / 3 : ℝ) * (2 : ℝ) ^ k ≤ (goodSet.card : ℝ) := hgoodSet_ge
      _ ≤ ((2 ^ p.cost * lowWt.card : ℕ) : ℝ) := Nat.cast_le.mpr hgood_le_msgs
      _ = (2 : ℝ) ^ p.cost * (lowWt.card : ℝ) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ p.cost * ((2 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) / 25)) :=
        mul_le_mul_of_nonneg_left (card_low_weight_le k) (by positivity)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcancel : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ p.cost * Real.exp (-2 * (k : ℝ) / 25) := by
    have hmul : (1 / 3 : ℝ) * (2 : ℝ) ^ k ≤
        ((2 : ℝ) ^ p.cost * Real.exp (-2 * (k : ℝ) / 25)) * (2 : ℝ) ^ k := by
      linarith
    exact le_of_mul_le_mul_right hmul h2k_pos
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow_le_exp : (2 : ℝ) ^ p.cost ≤ Real.exp (p.cost : ℝ) := by
    calc
      (2 : ℝ) ^ p.cost ≤ (Real.exp 1) ^ p.cost := pow_le_pow_left₀ (by norm_num) h2_le_exp1 p.cost
      _ = Real.exp (p.cost : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp ((p.cost : ℝ) - 2 * (k : ℝ) / 25) := by
    calc
      (1 / 3 : ℝ) ≤ (2 : ℝ) ^ p.cost * Real.exp (-2 * (k : ℝ) / 25) := hcancel
      _ ≤ Real.exp (p.cost : ℝ) * Real.exp (-2 * (k : ℝ) / 25) :=
        mul_le_mul_of_nonneg_right hpow_le_exp (Real.exp_nonneg _)
      _ = Real.exp ((p.cost : ℝ) - 2 * (k : ℝ) / 25) := by
        rw [← Real.exp_add]
        ring_nf
  by_contra hle
  push Not at hle
  have hexp_le : Real.exp ((p.cost : ℝ) - 2 * (k : ℝ) / 25) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  linarith

/-- any public-coin one-way protocol solving
Augmented-Index on `k` bits with error at most `1 / 3` has communication cost at least `k / 400`
(`Ω(k)`). -/
theorem div_le_oneWay_ecomplexity_augmentedIndex (k : ℕ) :
    ((k / 400 : ℕ) : ℕ∞) ≤
      (OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool).ecomplexity
        (1 / 3) (augmentedIndexRel k) (augmentedIndexPromise k) := by
  rcases lt_or_ge k 400 with hk_small | hk_big
  · simp [Nat.div_eq_of_lt hk_small]
  have hk_pos : 0 < k := by omega
  let _ : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  cases h :
      (OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool).ecomplexity
        (1 / 3) (augmentedIndexRel k) (augmentedIndexPromise k) using ENat.recTopCoe with
  | top => exact le_top
  | coe c =>
    have hamp := RandomizedCost.ecomplexity_le_two_mul_mul
      (C := OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool)
      (runAll := OneWayProtocol.runAll)
      (f := augmentedIndexFun k) (A := augmentedIndexPromise k) (ε := 1 / 3)
      (fun ms g q ↦ OneWayProtocol.run_runAll ms g q.1 q.2)
      (fun {_ _ _ g'} hcost ↦ OneWayProtocol.cost_runAll_le (g := g') hcost)
      (OneWayProtocol.exists_cost_zero _ _) (by norm_num) 15
    have herr_le : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 15 ≤ (1 / 5 : ℝ) := by norm_num
    have he15 :
        (OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool).ecomplexity
          (1 / 5) (augmentedIndexRel k) (augmentedIndexPromise k) ≤ (30 * c : ℕ) := by
      have hmono := RandomizedCost.ecomplexity_anti
        (C := OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool)
        (R := augmentedIndexRel k) (A := augmentedIndexPromise k) herr_le
      refine hmono.trans (hamp.trans ?_)
      change 2 * 15 *
        (OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool).ecomplexity
          (1 / 3) (augmentedIndexRel k) (augmentedIndexPromise k) ≤ ((30 * c : ℕ) : ℕ∞)
      rw [h]
      exact_mod_cast le_rfl
    let ν : PMF (BitString k × AugmentedIndexBob k) :=
      (PMF.uniformOfFintype (BitString k × Fin k)).map
        fun q ↦ (q.1, makeAugmentedIndexBob q.1 q.2)
    have hν : ∀ q ∈ ν.support, q ∈ augmentedIndexPromise k := by
      intro q hq
      obtain ⟨⟨x, i⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      rfl
    have hdist :
        (OneWayProtocol.randomizedCost (BitString k) (AugmentedIndexBob k)
          Bool).distributionalComplexity (1 / 5) (augmentedIndexRel k) ν ≤ (30 * c : ℕ) :=
      (RandomizedCost.distributionalComplexity_le_ecomplexity hν).trans he15
    obtain ⟨p, hp_err, hp_cost⟩ := RandomizedCost.distributionalComplexity_le_iff.mp hdist
    have hlt := two_mul_div_sub_two_lt_cost_of_distributionalError_le hk_pos p hp_err
    have hcost_real : (p.cost : ℝ) ≤ 30 * (c : ℝ) := by exact_mod_cast hp_cost
    have hc_nat : k / 400 ≤ c := by
      by_contra hlt_c
      push Not at hlt_c
      have h1 : 400 * (c + 1) ≤ k := by omega
      have h1R : 400 * ((c : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    exact_mod_cast hc_nat

/-! ### 3. Chakrabarti's Binary Suffix Reduction to SMP Greater-Than -/

/-- Bob's constructed `k`-bit string in Chakrabarti's reduction: agrees with Alice's suffix on
`j > i`, equals `false` at `i`, and equals `true` on `j < i`. -/
def chakrabartiBobBits {k : ℕ} (y : AugmentedIndexBob k) : BitString k :=
  fun j ↦ if h : y.1 < j then y.2 ⟨j, h⟩ else decide (j < y.1)

private theorem equivFin_lt_iff_of_chakrabarti :
    ∀ {k : ℕ} (u v : BitString k) (i : Fin k),
      (∀ j : Fin k, i < j → u j = v j) →
      u i = false →
      (∀ j : Fin k, j < i → u j = true) →
      (BitString.equivFin k u < BitString.equivFin k v ↔ v i = true)
  | 0, _, _, i, _, _, _ => i.elim0
  | n + 1, u, v, i, hgt, hi, hlt => by
    rw [Fin.lt_def, BitString.val_equivFin_succ, BitString.val_equivFin_succ]
    by_cases hlast : i = Fin.last n
    · subst hlast
      rw [hi]
      cases hv : v (Fin.last n)
      · simp only [Bool.toNat_false, zero_mul, add_zero, Bool.false_eq_true, iff_false, not_lt]
        rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
        refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ ?_
        have huj : Fin.init u j = true := hlt j.castSucc (Fin.castSucc_lt_last j)
        rw [huj]
        cases Fin.init v j <;> decide
      · simp only [Bool.toNat_false, zero_mul, add_zero, Bool.toNat_true, one_mul, iff_true]
        have hu_lt := (BitString.equivFin n (Fin.init u)).isLt
        omega
    · have hi_lt : i < Fin.last n := Fin.lt_last_iff_ne_last.mpr hlast
      have hlast_eq : u (Fin.last n) = v (Fin.last n) := hgt (Fin.last n) hi_lt
      let i' : Fin n := ⟨i.1, hi_lt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have hih := equivFin_lt_iff_of_chakrabarti (Fin.init u) (Fin.init v) i'
        (fun j hj ↦ hgt j.castSucc (by simpa [hi_eq] using hj))
        (by simpa [Fin.init, hi_eq] using hi)
        (fun j hj ↦ hlt j.castSucc (by simpa [hi_eq] using hj))
      rw [Fin.lt_def] at hih
      rw [hlast_eq, Nat.add_lt_add_iff_right]
      simpa [Fin.init, hi_eq] using hih

/-- On every valid Augmented-Index input `(x, y)`, comparing Alice's binary number against Bob's
Chakrabarti string computes `x y.1`. -/
theorem greaterThan_chakrabarti_eq {k : ℕ} {q : BitString k × AugmentedIndexBob k}
    (hq : q ∈ augmentedIndexPromise k) :
    greaterThan (BitString.equivFin k q.1) (BitString.equivFin k (chakrabartiBobBits q.2)) =
      augmentedIndexFun k q := by
  rcases q with ⟨x, y⟩
  have hy : y = makeAugmentedIndexBob x y.1 := hq
  rw [hy]
  have hiff := equivFin_lt_iff_of_chakrabarti
    (chakrabartiBobBits (makeAugmentedIndexBob x y.1)) x y.1
    (fun j hj ↦ by simp [chakrabartiBobBits, makeAugmentedIndexBob, hj])
    (by simp [chakrabartiBobBits, makeAugmentedIndexBob])
    (fun j hj ↦ by simp [chakrabartiBobBits, makeAugmentedIndexBob, not_lt_of_gt hj, hj])
  simp only [greaterThan, augmentedIndexFun, makeAugmentedIndexBob]
  cases hx : x y.1
  · simp only [hx, Bool.false_eq_true, iff_false] at hiff
    exact decide_eq_false hiff
  · simp only [hx, iff_true] at hiff
    exact decide_eq_true hiff

private theorem smp_ecomplexity_comap_le {X Y X' Y' Z : Type} (ε : ℝ) (f : X → Y → Z)
    (a : X' → X) (b : Y' → Y) (A : Set (X' × Y')) :
    (SMPProtocol.randomizedCost X' Y' Z).ecomplexity ε (fun q z ↦ f (a q.1) (b q.2) = z) A ≤
      (SMPProtocol.randomizedCost X Y Z).ecomplexityFun ε (fun q ↦ f q.1 q.2) :=
  RandomizedCost.ecomplexity_comap_le
    (C := SMPProtocol.randomizedCost X' Y' Z) (C' := SMPProtocol.randomizedCost X Y Z)
    (S := fun q z ↦ f q.1 q.2 = z) (A := A) (B := Set.univ) (ε := ε)
    (fun p ↦ ⟨p.cost, fun x ↦ p.alice (a x), fun y ↦ p.bob (b y), p.referee⟩)
    (fun q ↦ (a q.1, b q.2)) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ trivial)

private theorem ecomplexity_congr_on {M Q Z : Type} (C : RandomizedCost M Q Z) (ε : ℝ)
    {R₁ R₂ : Q → Z → Prop} {A : Set Q} (h : ∀ q ∈ A, ∀ z, R₁ q z ↔ R₂ q z) :
    C.ecomplexity ε R₁ A ≤ C.ecomplexity ε R₂ A := by
  refine ENat.iInf_subtype_mono fun μ hμ q hq ↦ ?_
  have hset : {m : M | ¬R₁ q (C.eval m q)} = {m : M | ¬R₂ q (C.eval m q)} :=
    Set.ext fun m ↦ not_congr (h q hq (C.eval m q))
  refine le_of_eq_of_le ?_ (hμ q hq)
  rw [RandomizedCost.errorProb, RandomizedCost.errorProb, PMF.errorProb, PMF.errorProb, hset]

private theorem le_smp_ecomplexityFun_greaterThan_of_two_pow_le {k n : ℕ} (hpow : 2 ^ k ≤ n) :
    ((k / 400 : ℕ) : ℕ∞) ≤
      (SMPProtocol.randomizedCost (Fin n) (Fin n) Bool).ecomplexityFun (1 / 3)
        (fun q ↦ greaterThan q.1 q.2) := by
  let emb : Fin (2 ^ k) → Fin n := fun a ↦ ⟨a.1, a.2.trans_le hpow⟩
  let aliceMap : BitString k → Fin n := fun x ↦ emb (BitString.equivFin k x)
  let bobMap : AugmentedIndexBob k → Fin n := fun y ↦
    emb (BitString.equivFin k (chakrabartiBobBits y))
  have hred := smp_ecomplexity_comap_le (1 / 3) (greaterThan (X := Fin n)) aliceMap bobMap
    (augmentedIndexPromise k)
  have hcongr := ecomplexity_congr_on
    (SMPProtocol.randomizedCost (BitString k) (AugmentedIndexBob k) Bool) (1 / 3)
    (R₁ := augmentedIndexRel k)
    (R₂ := fun q z ↦ greaterThan (aliceMap q.1) (bobMap q.2) = z)
    (A := augmentedIndexPromise k) fun q hq z ↦ by
      have hemb :
          greaterThan (aliceMap q.1) (bobMap q.2) =
            greaterThan (BitString.equivFin k q.1) (BitString.equivFin k (chakrabartiBobBits q.2))
              := by
        simp only [greaterThan, aliceMap, bobMap, emb, Fin.lt_def]
      rw [hemb, greaterThan_chakrabarti_eq hq, augmentedIndexRel]
  exact (div_le_oneWay_ecomplexity_augmentedIndex k).trans
    ((oneWay_ecomplexity_le_smp (1 / 3) (augmentedIndexRel k) (augmentedIndexPromise k)).trans
      (hcongr.trans hred))

/-- **Public-coin SMP lower bound for Greater-Than**: any public-coin SMP protocol computing
`greaterThan` on `Fin n` with error at most `1 / 3` sends at least `Nat.log 2 n / 400` bits
(`Ω(log n)`). -/
theorem log_div_le_smp_ecomplexityFun_greaterThan (n : ℕ) :
    ((Nat.log 2 n / 400 : ℕ) : ℕ∞) ≤
      (SMPProtocol.randomizedCost (Fin n) (Fin n) Bool).ecomplexityFun (1 / 3)
        (fun q ↦ greaterThan q.1 q.2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact le_smp_ecomplexityFun_greaterThan_of_two_pow_le (Nat.pow_log_le_self 2 hn)

end CslibFrontier.Communication
