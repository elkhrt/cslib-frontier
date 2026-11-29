/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.CliqueSensitivity
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.ErdosRenyi
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.FanInReduction
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.PairSwitching
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.RandomMaskCoupling
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Erdős–Rényi random graphs, `k`-clique sensitivity, and `AC⁰` lower bounds

This module combines the critical-threshold Erdős–Rényi random graph analysis (`ErdosRenyi`),
clique-sensitive cores and the circuit/decision-tree counting bounds (`CliqueSensitivity`),
balanced `B`-ary fan-in reduction and mask restriction circuits (`FanInReduction`), the two-stage
random-mask / partial-assignment coupling (`RandomMaskCoupling`), and the coupled switching-lemma
pair-counting bound (`PairSwitching`) to prove `Ω(n ^ (k / 4))` (and in fact `ω(n ^ (k / 4))`)
lower bounds for constant-depth Boolean circuits computing `k`-clique.

## Proof overview

1. For `k ≥ 3` and depth bound `d`, let `s = max 2 (k / 2)`, `p = criticalProb n k =
   n ^ (-2 / (k - 1))`, and `B = max 2 ⌈n ^ (1 / (20 * k))⌉`.
2. For a random `k`-vertex set `A` and random graph `G ~ G(n, p)`, with probability at least `1/2`,
   `G` has no `k`-clique and planting any subclique of size at most `s` inside `A` creates no
   `k`-clique, while planting `A` creates a `k`-clique. By the circuit lemma
   (`circuit_eval_plantClique_eq`) and pair decomposition
   (`exists_pair_of_lt_card_boundedCore`), every circuit `C` computing `clique n k` has some gate
   `j` of depth at most `C.depth` whose node tuple has a pair `(B', D')` of fully clique-sensitive
   subsets of `A` with `#B' = a ≤ s`, `#D' = b ≤ s`, `#(B' ∩ D') = c`, and `v = a + b - c ≥ s + 1`.
3. By the coupled switching-lemma bound (`erExpect_card_fullyCliqueSensitive_pairs_le`) and the
   subgraph potential inequality `Φ_k(v, e) = v - (2 / (k - 1)) * e ≥ (k + 1) / 4`
   (`subgraphPotential_twoCliqueUnion_ge`), summing over all gates of depth at most `C.depth` and
   all valid triples `(a, b, c)` yields a contradiction whenever `C.size ≤ n ^ (k / 4 + 1 / 10)` and
   `C.FanInAtMost B`.
4. Combining with balanced `B`-ary fan-in reduction (`exists_fanInAtMost_circuit`) yields the
   `ω(n ^ (k / 4))` wire-size lower bound for arbitrary unbounded fan-in constant-depth circuits
   (`wireSize_gt_pow_of_computes_clique`, `wireSize_gt_of_computes_clique`), and combining with
   wire deduplication (`Unbounded.dedup`) yields an unconditional gate-count lower bound for
   unbounded fan-in circuits (`size_gt_of_computes_clique_unbounded`).

## Main definitions

* `Cslib.Circuits.Boolean.RossmanKClique.subpolyFanInBound`: the subpolynomial fan-in threshold
  `max 2 ⌈n ^ (1 / (20 * k))⌉` used in the bounded-fan-in lower bound and `B`-ary fan-in reduction.
* `Cslib.Circuits.Boolean.RossmanKClique.CliquePairTriple` and `cliquePairTriples`: cardinality
  profiles `(a, b, c)` of overlapping clique-sensitive subset pairs `(B', D')` and the finset of
  valid profiles at threshold `s`.
* `Cslib.Circuits.Boolean.RossmanKClique.shallowCircuitGates`: the finset of circuit gates at depth
  at most `C.depth`.
* `Cslib.Circuits.Boolean.RossmanKClique.plantedDistinguishAdvantage`: distinguishing advantage
  between the planted `k`-clique distribution and `G(n, p)`.

## Main results

* `Cslib.Circuits.Boolean.RossmanKClique.plantedDistinguishAdvantage_clique_critical_ge`:
  `clique n k` achieves planted-vs-random advantage at least `1 - 1 / k!` at `criticalProb n k`.
* `Cslib.Circuits.Boolean.RossmanKClique.size_gt_pow_of_computes_clique_of_fanInAtMost`:
  `n ^ (k / 4 + 1 / 10) < C.size` for constant-depth circuits with fan-in at most
  `subpolyFanInBound n k` (`k ≥ 3`).
* `Cslib.Circuits.Boolean.RossmanKClique.size_gt_of_computes_clique_of_fanInAtMost` and
  `Cslib.Circuits.Boolean.RossmanKClique.size_gt_of_computes_clique_of_const_fanIn`:
  `Ω(n ^ (k / 4))` gate-count lower bounds for bounded- and subpolynomial-fan-in constant-depth
  circuits (`k ≥ 3`).
* `Cslib.Circuits.Boolean.RossmanKClique.wireSize_gt_pow_of_computes_clique` and
  `Cslib.Circuits.Boolean.RossmanKClique.wireSize_gt_of_computes_clique`: `ω(n ^ (k / 4))` and
  `Ω(n ^ (k / 4))` wire-size lower bounds for arbitrary unbounded fan-in constant-depth circuits
  (`k ≥ 3` and `k ≥ 2`, respectively).
* `Cslib.Circuits.Boolean.RossmanKClique.size_gt_of_computes_clique_unbounded`: unconditional
  gate-count lower bound for arbitrary unbounded fan-in constant-depth circuits (`k ≥ 9`).
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.RossmanKClique

open Cslib.BitString Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Circuits.Clique Cslib.DecisionTree Finset
open scoped BigOperators

section MainLowerBounds

/-- Canonical subpolynomial fan-in bound `max 2 ⌈n ^ (1 / (20 * k))⌉` used for bounded-fan-in
`AC⁰` lower bounds on `k`-clique detection and balanced `B`-ary fan-in reduction. -/
noncomputable def subpolyFanInBound (n k : ℕ) : ℕ :=
  max 2 (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))))

/-- The subpolynomial fan-in bound is always at least `2`. -/
theorem two_le_subpolyFanInBound (n k : ℕ) : 2 ≤ subpolyFanInBound n k :=
  le_max_left _ _

/-- Distinguishing advantage `Pr[f(G_planted) = true] - Pr[f(G(n, p)) = true]` of a graph property
`f` between the planted `k`-clique distribution and the Erdős–Rényi random graph `G(n, p)`. -/
noncomputable def plantedDistinguishAdvantage (n k : ℕ) (p : ℝ)
    (f : BitString (edgeCount n) → Bool) : ℝ :=
  plantedProb n k p f - erProb n p f

/-- At the critical threshold `criticalProb n k`, `clique n k` distinguishes the planted `k`-clique
distribution from `G(n, p)` with advantage at least `1 - 1 / k!`. -/
theorem plantedDistinguishAdvantage_clique_critical_ge {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    1 - 1 / (k.factorial : ℝ) ≤
      plantedDistinguishAdvantage n k (criticalProb n k) (clique n k) :=
  plantedProb_sub_erProb_clique_ge hk hkn

/-- Cardinality profile `(a, b, c)` of a pair `(B', D')` of vertex subsets with `#B' = a`,
`#D' = b`, and `#(B' ∩ D') = c`. -/
@[ext]
structure CliquePairTriple where
  /-- Cardinality of the first vertex subset `B'`. -/
  leftCard : ℕ
  /-- Cardinality of the second vertex subset `D'`. -/
  rightCard : ℕ
  /-- Cardinality of the intersection `B' ∩ D'`. -/
  interCard : ℕ
  deriving DecidableEq

/-- Number of vertices `a + b - c` in the union of a pair with cardinality profile `t`. -/
def CliquePairTriple.unionCard (t : CliquePairTriple) : ℕ :=
  t.leftCard + t.rightCard - t.interCard

/-- Number of edges `C(a, 2) + C(b, 2) - C(c, 2)` in the union of two cliques with profile `t`. -/
def CliquePairTriple.edgeCard (t : CliquePairTriple) : ℕ :=
  t.leftCard.choose 2 + t.rightCard.choose 2 - t.interCard.choose 2

/-- A cardinality profile `t` is valid for `k`-clique pair decomposition at threshold `s` when
`t.interCard ≤ t.leftCard`, `t.interCard ≤ t.rightCard`, and `s + 1 ≤ t.unionCard ≤ k`. -/
def CliquePairTriple.IsValid (k s : ℕ) (t : CliquePairTriple) : Prop :=
  t.interCard ≤ t.leftCard ∧ t.interCard ≤ t.rightCard ∧
    s + 1 ≤ t.unionCard ∧ t.unionCard ≤ k

/-- Decidability of `CliquePairTriple.IsValid`. -/
instance (k s : ℕ) : DecidablePred (CliquePairTriple.IsValid k s) := fun t => by
  unfold CliquePairTriple.IsValid
  infer_instance

/-- The finite set of valid cardinality profiles `t` with `leftCard, rightCard, interCard ≤ s`
arising from pairs `(B', D')` of `s`-bounded clique-sensitive subsets whose union has size in
`[s + 1, k]`. -/
def cliquePairTriples (k s : ℕ) : Finset CliquePairTriple :=
  ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).image fun p =>
    (⟨p.1, p.2.1, p.2.2⟩ : CliquePairTriple)).filter (CliquePairTriple.IsValid k s)

/-- Membership characterization for `cliquePairTriples`. -/
theorem mem_cliquePairTriples {k s : ℕ} {t : CliquePairTriple} :
    t ∈ cliquePairTriples k s ↔
      t.leftCard ≤ s ∧ t.rightCard ≤ s ∧ t.interCard ≤ s ∧ t.IsValid k s := by
  simp only [cliquePairTriples, mem_filter, mem_image, mem_product, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩, hval⟩
    exact ⟨ha, hb, hc, hval⟩
  · rintro ⟨ha, hb, hc, hval⟩
    exact ⟨⟨(t.leftCard, t.rightCard, t.interCard), ⟨ha, hb, hc⟩, rfl⟩, hval⟩

/-- There are at most `(s + 1) ^ 3` valid cardinality profiles at threshold `s`. -/
theorem card_cliquePairTriples_le (k s : ℕ) : (cliquePairTriples k s).card ≤ (s + 1) ^ 3 := by
  calc (cliquePairTriples k s).card
      ≤ ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).image fun p =>
          (⟨p.1, p.2.1, p.2.2⟩ : CliquePairTriple)).card := card_filter_le _ _
    _ ≤ (range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).card := card_image_le
    _ = (s + 1) ^ 3 := by
        rw [card_product, card_product, card_range]
        ring

/-- The finset of gate indices in `C` whose program depth is at most `C.depth`. -/
def shallowCircuitGates {n : ℕ} (C : Circuit Unbounded.signature (edgeCount n) 1) :
    Finset (Fin C.size) :=
  Finset.univ.filter fun j : Fin C.size => C.program.depths j ≤ C.depth

private noncomputable def pairInA {n : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) (x : BitString (edgeCount n))
    (A : Finset (Fin n)) (j : Fin C.size) (q : Finset (Fin n) × Finset (Fin n)) : ℝ :=
  if q.1 ∪ q.2 ⊆ A ∧
      IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
      IsFullyCliqueSensitive (nodeTuple C j) x q.2
  then 1 else 0

private theorem pairInA_nonneg {n : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) (x : BitString (edgeCount n))
    (A : Finset (Fin n)) (j : Fin C.size) (q : Finset (Fin n) × Finset (Fin n)) :
    0 ≤ pairInA C x A j q := by
  unfold pairInA
  split_ifs <;> norm_num

private theorem avg_lower_of_computes_clique {k s n : ℕ}
    (hk : 3 ≤ k) (hs2 : 2 ≤ s) (hsk : s < k)
    (hn_1n : 1 ≤ n) (hn_sub : 6 * (4 ^ k * k ^ k) ≤ n) (hn_2k : 2 * k ≤ n)
    (hp_pos : 0 < criticalProb n k) (hp1 : criticalProb n k ≤ 1)
    (C : Circuit Unbounded.signature (edgeCount n) 1)
    (hCcomp : C.Computes Unbounded.interpretation (single (clique n k))) :
    (1 : ℝ) / 2 ≤
      ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
        (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) /
          ((n.choose k : ℕ) : ℝ) *
        erExpect n (criticalProb n k) (fun x =>
          (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
              IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
              IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) := by
  classical
  set p : ℝ := criticalProb n k
  have hn_R : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let goodEv : Finset (Fin n) → BitString (edgeCount n) → Prop := fun A x =>
    clique n k x = false ∧ ∀ D ⊆ A, D.card ≤ s → clique n k (plantClique x D) = false
  have hgood_prob : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (1 : ℝ) / 2 ≤ erProb n p (fun x => decide (goodEv A x)) := by
    intro A hA
    have hAcard : A.card = k := (mem_powersetCard.1 hA).2
    have hclique_le : erProb n p (clique n k) ≤ 1 / 6 := by
      calc erProb n p (clique n k) ≤ 1 / (k.factorial : ℝ) :=
            erProb_clique_critical_le hn_1n (by omega)
        _ ≤ 1 / 6 := by
            have hkfac : (6 : ℝ) ≤ (k.factorial : ℝ) := by
              have : 6 ≤ k.factorial := by
                have h3 : Nat.factorial 3 = 6 := by decide
                exact h3 ▸ Nat.factorial_le hk
              exact_mod_cast this
            exact one_div_le_one_div_of_le (by norm_num) hkfac
    have hsub_le : erExpect n p (fun x =>
        if clique n k x = false ∧
            ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
        then (1 : ℝ) else 0) ≤ 1 / 6 := by
      calc erExpect n p (fun x =>
              if clique n k x = false ∧
                  ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
              then (1 : ℝ) else 0)
          ≤ ((4 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) :=
            erProb_exists_subclique_creates_kClique_le hn_1n (by omega) hsk A hAcard
        _ ≤ 1 / 6 := by
            rw [div_le_div_iff₀ hn_R (by norm_num)]
            have hR : ((6 * (4 ^ k * k ^ k) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_sub
            rw [Nat.cast_mul, Nat.cast_ofNat] at hR
            linarith
    have hpt : ∀ x : BitString (edgeCount n),
        (1 : ℝ) - bitVal ℝ (clique n k x) -
          (if clique n k x = false ∧
              ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
            then 1 else 0) ≤
          bitVal ℝ (decide (goodEv A x)) := by
      intro x
      by_cases h1 : clique n k x = true
      · have hnotgood : ¬ goodEv A x := fun h => Bool.noConfusion (h1.symm.trans h.1)
        simp only [h1, hnotgood, bitVal_true, Bool.true_eq_false, false_and, decide_false,
          bitVal_false, ite_false]
        norm_num
      · have h1f : clique n k x = false := Bool.eq_false_iff.2 h1
        by_cases h2 : ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
        · have hnotgood : ¬ goodEv A x := by
            rintro ⟨_, h⟩
            obtain ⟨D, hDA, hDs, hDt⟩ := h2
            rw [h D hDA hDs] at hDt
            exact Bool.noConfusion hDt
          simp only [h1f, h2, hnotgood, bitVal_false, true_and, decide_false, ite_true]
          norm_num
        · have hgood : goodEv A x := by
            refine ⟨h1f, fun D hDA hDs => ?_⟩
            exact Bool.eq_false_iff.2 fun ht => h2 ⟨D, hDA, hDs, ht⟩
          simp only [h1f, h2, hgood, bitVal_false, and_false, decide_true, bitVal_true, ite_false]
          norm_num
    have havg : (1 : ℝ) - erProb n p (clique n k) -
        erExpect n p (fun x =>
          if clique n k x = false ∧
              ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
          then (1 : ℝ) else 0) ≤
        erProb n p (fun x => decide (goodEv A x)) := by
      simp only [erProb, erExpect]
      calc (1 : ℝ) - bernoulliAverage p (fun x => bitVal ℝ (clique n k x)) -
            bernoulliAverage p (fun x =>
              if clique n k x = false ∧
                  ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
              then (1 : ℝ) else 0)
          = bernoulliAverage p (fun _ : BitString (edgeCount n) => (1 : ℝ)) -
            bernoulliAverage p (fun x => bitVal ℝ (clique n k x)) -
            bernoulliAverage p (fun x =>
              if clique n k x = false ∧
                  ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
              then (1 : ℝ) else 0) := by
            rw [bernoulliAverage_const]
        _ = bernoulliAverage p (fun x =>
              (1 : ℝ) - bitVal ℝ (clique n k x) -
                if clique n k x = false ∧
                    ∃ D ⊆ A, D.card ≤ s ∧ clique n k (plantClique x D) = true
                then (1 : ℝ) else 0) := by
            rw [← bernoulliAverage_sub, ← bernoulliAverage_sub]
        _ ≤ bernoulliAverage p (fun x => bitVal ℝ (decide (goodEv A x))) :=
            bernoulliAverage_mono hp_pos.le hp1 hpt
    linarith
  have hpointwise_witness : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∀ x : BitString (edgeCount n), goodEv A x →
      ∃ j ∈ shallowCircuitGates C, ∃ t ∈ cliquePairTriples k s,
        ∃ q ∈ vertexPairs n t.leftCard t.rightCard t.interCard,
          q.1 ∪ q.2 ⊆ A ∧
          IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
          IsFullyCliqueSensitive (nodeTuple C j) x q.2 := by
    intro A hA x hgood
    have hAcard : A.card = k := (mem_powersetCard.1 hA).2
    have hEval_eq : (fun y => C.eval Unbounded.interpretation y 0) = clique n k :=
      funext fun y => by simpa only [single_apply] using congrFun (hCcomp y) 0
    have hout_empty : boundedCliqueSensitiveCore s
        (fun y => C.eval Unbounded.interpretation y 0) x A = ∅ := by
      rw [hEval_eq]
      exact boundedCliqueSensitiveCore_clique_eq_empty hgood.2
    have hdiff : C.eval Unbounded.interpretation (plantClique x A) 0 ≠
        C.eval Unbounded.interpretation x 0 := by
      rw [congrFun hEval_eq (plantClique x A), congrFun hEval_eq x, hgood.1]
      have htrue : clique n k (plantClique x A) = true := by
        rw [clique, decide_eq_true_iff]
        exact ⟨A, hAcard, contains_plantClique x A⟩
      rw [htrue]
      decide
    have hex_j : ∃ j ∈ shallowCircuitGates C,
        s < (boundedCliqueSensitiveCore s (nodeTuple C j) x A).card := by
      by_contra hall
      push Not at hall
      exact hdiff (circuit_eval_plantClique_eq hs2 C x A
        (fun j hj => hall j (mem_filter.2 ⟨mem_univ j, hj⟩)) hout_empty)
    obtain ⟨j, hj, hbig⟩ := hex_j
    obtain ⟨B', hB'A, D', hD'A, hB's, hD's, hunion_gt, hB'full, hD'full⟩ :=
      exists_pair_of_lt_card_boundedCore hbig
    set a := B'.card
    set b := D'.card
    set c := (B' ∩ D').card
    have hca : c ≤ a := card_le_card inter_subset_left
    have hcb : c ≤ b := card_le_card inter_subset_right
    have hunion_card : (B' ∪ D').card = a + b - c := by
      have := card_union_add_card_inter B' D'
      omega
    have hunion_sub : B' ∪ D' ⊆ A := union_subset hB'A hD'A
    have hunion_le_k : a + b - c ≤ k := by
      rw [← hunion_card, ← hAcard]
      exact card_le_card hunion_sub
    have hv_ge' : s + 1 ≤ a + b - c := by omega
    refine ⟨j, hj, ⟨a, b, c⟩, ?_, (B', D'), ?_, hunion_sub, hB'full, hD'full⟩
    · exact mem_cliquePairTriples.2 ⟨hB's, hD's, hca.trans hB's, hca, hcb, hv_ge', hunion_le_k⟩
    · exact mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, rfl⟩,
        mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩, rfl⟩
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have h1 : (1 : ℝ) / 2 ≤ ((n.choose k : ℕ) : ℝ)⁻¹ *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        erProb n p (fun x => decide (goodEv A x)) := by
    calc (1 : ℝ) / 2 = ((n.choose k : ℕ) : ℝ)⁻¹ *
            ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((1 : ℝ) / 2) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hck_pos.ne']
      _ ≤ ((n.choose k : ℕ) : ℝ)⁻¹ *
            ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              erProb n p (fun x => decide (goodEv A x)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hgood_prob) (by positivity)
  have h2 : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        erProb n p (fun x => decide (goodEv A x)) ≤
      ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
        (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) *
        erExpect n p (fun x =>
          (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
              IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
              IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) := by
    simp only [erProb, erExpect]
    rw [← bernoulliAverage_sum]
    have hrhs_avg :
        ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
          (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) *
          bernoulliAverage p (fun x =>
            (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) =
        bernoulliAverage p (fun x =>
          ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
            (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) *
            (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) := by
      simp_rw [← bernoulliAverage_const_mul, ← bernoulliAverage_sum]
    rw [hrhs_avg]
    refine bernoulliAverage_mono hp_pos.le hp1 fun x => ?_
    have hpt_A : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        bitVal ℝ (decide (goodEv A x)) ≤
        ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
          ∑ q ∈ vertexPairs n t.leftCard t.rightCard t.interCard, pairInA C x A j q := by
      intro A hA
      by_cases hgood : goodEv A x
      · simp only [hgood, decide_true, bitVal_true]
        obtain ⟨j, hj, t, ht, q, hq, hqA, h1, h2⟩ := hpointwise_witness A hA x hgood
        have hterm : (1 : ℝ) = pairInA C x A j q := by
          simp only [pairInA, hqA, h1, h2, and_self, ite_true]
        rw [hterm]
        have hq_le : pairInA C x A j q ≤
            ∑ q' ∈ vertexPairs n t.leftCard t.rightCard t.interCard, pairInA C x A j q' :=
          single_le_sum (f := fun q' : Finset (Fin n) × Finset (Fin n) => pairInA C x A j q')
            (fun q' _ => pairInA_nonneg C x A j q') hq
        have ht_le : (∑ q' ∈ vertexPairs n t.leftCard t.rightCard t.interCard,
              pairInA C x A j q') ≤
            ∑ t' ∈ cliquePairTriples k s,
              ∑ q' ∈ vertexPairs n t'.leftCard t'.rightCard t'.interCard, pairInA C x A j q' :=
          single_le_sum (f := fun t' : CliquePairTriple =>
              ∑ q' ∈ vertexPairs n t'.leftCard t'.rightCard t'.interCard, pairInA C x A j q')
            (fun t' _ => sum_nonneg fun q' _ => pairInA_nonneg C x A j q') ht
        have hj_le : (∑ t' ∈ cliquePairTriples k s,
              ∑ q' ∈ vertexPairs n t'.leftCard t'.rightCard t'.interCard, pairInA C x A j q') ≤
            ∑ j' ∈ shallowCircuitGates C, ∑ t' ∈ cliquePairTriples k s,
              ∑ q' ∈ vertexPairs n t'.leftCard t'.rightCard t'.interCard, pairInA C x A j' q' :=
          single_le_sum (f := fun j' : Fin C.size => ∑ t' ∈ cliquePairTriples k s,
              ∑ q' ∈ vertexPairs n t'.leftCard t'.rightCard t'.interCard, pairInA C x A j' q')
            (fun j' _ => sum_nonneg fun t' _ =>
              sum_nonneg fun q' _ => pairInA_nonneg C x A j' q') hj
        exact hq_le.trans (ht_le.trans hj_le)
      · simp only [hgood, decide_false, bitVal_false]
        exact sum_nonneg fun j _ => sum_nonneg fun t _ =>
          sum_nonneg fun q _ => pairInA_nonneg C x A j q
    calc ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            bitVal ℝ (decide (goodEv A x))
        ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
              ∑ q ∈ vertexPairs n t.leftCard t.rightCard t.interCard, pairInA C x A j q :=
          sum_le_sum hpt_A
      _ = ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
            ∑ q ∈ vertexPairs n t.leftCard t.rightCard t.interCard,
              ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, pairInA C x A j q := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_comm]
      _ = ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
            (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) *
            (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun t ht => ?_
          have ht_val : t.IsValid k s := (mem_cliquePairTriples.1 ht).2.2.2
          have hinner : ∀ q ∈ vertexPairs n t.leftCard t.rightCard t.interCard,
              (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, pairInA C x A j q) =
              if IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                  IsFullyCliqueSensitive (nodeTuple C j) x q.2
              then (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ)
              else 0 := by
            intro q hq
            obtain ⟨hqprod, hqinter⟩ := mem_filter.1 hq
            obtain ⟨hq1, hq2⟩ := mem_product.1 hqprod
            have hunion : (q.1 ∪ q.2).card = t.unionCard := by
              have h1 := card_union_add_card_inter q.1 q.2
              have h2 := (mem_powersetCard.1 hq1).2
              have h3 := (mem_powersetCard.1 hq2).2
              unfold CliquePairTriple.unionCard
              omega
            unfold pairInA
            by_cases hsens : IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2
            · simp only [hsens, and_true, ite_true]
              rw [sum_boole, card_powersetCard_filter_supset (q.1 ∪ q.2)
                (hunion.symm ▸ ht_val.2.2.2), hunion]
            · simp only [hsens, and_false, ite_false, sum_const_zero]
          rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
            mul_comm]
  calc (1 : ℝ) / 2 ≤ ((n.choose k : ℕ) : ℝ)⁻¹ *
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            erProb n p (fun x => decide (goodEv A x)) := h1
    _ ≤ ((n.choose k : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
            (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) *
            erExpect n p (fun x =>
              (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                  IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                  IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
          (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) /
            ((n.choose k : ℕ) : ℝ) *
          erExpect n p (fun x =>
            (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [div_eq_mul_inv]
        ring

private theorem single_triple_sum_le {k d n : ℕ}
    (hk : 3 ≤ k)
    (hn_m_lt : 32 * (6 * k + 2 * k ^ 2 + 3) * (96 * k + 33) ^ (d + 1) *
      (Nat.clog 2 n + 1) ^ (d + 2) < n)
    (hn_20k : 2 ^ (20 * k) ≤ n) (hn_k2 : 8 * k ^ 2 + 128 ≤ n) (hn_2k : 2 * k ≤ n)
    (C : Circuit Unbounded.signature (edgeCount n) 1) (hCdepth : C.depth ≤ d)
    (hCfan : C.FanInAtMost (subpolyFanInBound n k))
    (hCsize_not : (C.size : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10))
    {t : CliquePairTriple} (ht : t ∈ cliquePairTriples k (max 2 (k / 2))) :
    ∑ j ∈ shallowCircuitGates C,
      (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) /
        ((n.choose k : ℕ) : ℝ) *
      erExpect n (criticalProb n k) (fun x =>
        (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
            IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
            IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) ≤
    ((2 * (2 ^ k * k.factorial) *
        (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
        (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) +
      4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ (2 * k + k ^ 2 * (d + 1)) * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
  classical
  set s : ℕ := max 2 (k / 2)
  set p : ℝ := criticalProb n k
  set B : ℕ := subpolyFanInBound n k
  set L : ℕ := Nat.clog 2 n + 1
  set w : ℕ := 6 * k * L + 2
  set Q : ℕ := (16 * w + 1) ^ (d + 1)
  set Q_C : ℕ := (16 * w + 1) ^ (C.depth + 1)
  set m₀ : ℕ := (w + 2 * k ^ 2 + 1) * Q
  set E_fin : ℕ := 2 * k + k ^ 2 * (d + 1)
  have hn_pos : 0 < n := by omega
  have hn_1n : 1 ≤ n := by omega
  have hn_R : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_1n
  have hn_2k_pow : 2 ^ k ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 20 * k)).trans hn_20k
  have hp_pos : 0 < p := criticalProb_pos hn_pos
  have hp2 : 2 * p ≤ 1 := two_mul_criticalProb_le_one (by omega) hn_2k_pow
  have hw2 : 2 ≤ w := by omega
  have hQC_le_Q : Q_C ≤ Q :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hCdepth 1)
  have hL_pos : 1 ≤ L := by omega
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hw_le : w ≤ (6 * k + 2) * L := by
    dsimp only [w]
    nlinarith only [hL_pos]
  have h16w_le : 16 * w + 1 ≤ (96 * k + 33) * L := by
    nlinarith only [hw_le, hL_pos]
  have hQ_le : Q ≤ (96 * k + 33) ^ (d + 1) * L ^ (d + 1) := by
    calc Q = (16 * w + 1) ^ (d + 1) := rfl
      _ ≤ ((96 * k + 33) * L) ^ (d + 1) := Nat.pow_le_pow_left h16w_le _
      _ = (96 * k + 33) ^ (d + 1) * L ^ (d + 1) := Nat.mul_pow _ _ _
  have hm₀_lt : 32 * m₀ < n := by
    have h1 : w + 2 * k ^ 2 + 1 ≤ (6 * k + 2 * k ^ 2 + 3) * L := by
      have hk2L : 2 * k ^ 2 ≤ 2 * k ^ 2 * L := Nat.le_mul_of_pos_right _ hL_pos
      nlinarith only [hw_le, hL_pos, hk2L]
    have h2 : 32 * m₀ ≤ 32 * (6 * k + 2 * k ^ 2 + 3) * (96 * k + 33) ^ (d + 1) * L ^ (d + 2) := by
      calc 32 * m₀ = 32 * ((w + 2 * k ^ 2 + 1) * Q) := rfl
        _ ≤ 32 * (((6 * k + 2 * k ^ 2 + 3) * L) * ((96 * k + 33) ^ (d + 1) * L ^ (d + 1))) :=
            Nat.mul_le_mul_left 32 (Nat.mul_le_mul h1 hQ_le)
        _ = 32 * (6 * k + 2 * k ^ 2 + 3) * (96 * k + 33) ^ (d + 1) * L ^ (d + 2) := by
            simp only [pow_succ]
            ring
    exact lt_of_le_of_lt h2 hn_m_lt
  have hB_le : (B : ℝ) + 1 ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ))) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ))) := by
      have hcast : ((2 ^ (20 * k) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_20k
      rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
      have h20k : (0 : ℝ) < 20 * (k : ℝ) := by positivity
      have h1 := Real.rpow_le_rpow (by positivity) hcast (inv_nonneg.2 h20k.le)
      rw [← Real.rpow_natCast (2 : ℝ) (20 * k), ← Real.rpow_mul (by norm_num)] at h1
      have hmul : ((20 * k : ℕ) : ℝ) * (20 * (k : ℝ))⁻¹ = 1 := by
        push_cast
        exact mul_inv_cancel₀ h20k.ne'
      rw [hmul, Real.rpow_one, ← one_div] at h1
      exact h1
    have hceil_ge : 2 ≤ Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) := by
      have h2ceil : (2 : ℝ) ≤ (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) : ℝ) :=
        h2le.trans (Nat.le_ceil _)
      exact_mod_cast h2ceil
    have hBeq : B = Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) := by
      dsimp only [B, subpolyFanInBound]
      exact max_eq_right hceil_ge
    rw [hBeq]
    have hceil_lt : (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) : ℝ) <
        (n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ))) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have h2w_ge : (n : ℝ) ^ (6 * k) ≤ (2 : ℝ) ^ w := by
    have hn_le_2L : n ≤ 2 ^ L := by
      have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    have hpow : n ^ (6 * k) ≤ 2 ^ w := by
      calc n ^ (6 * k) ≤ (2 ^ L) ^ (6 * k) := Nat.pow_le_pow_left hn_le_2L _
        _ = 2 ^ (6 * k * L) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hpow
  have hCsize_le_nk : (C.size : ℝ) ≤ (n : ℝ) ^ k := by
    refine hCsize_not.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hn_1 ?_
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨ha_le, hb_le, _hc_le, hca, hcb, hv_ge, hv_le⟩ := mem_cliquePairTriples.1 ht
  set a := t.leftCard
  set b := t.rightCard
  set c := t.interCard
  set v := t.unionCard
  set e := t.edgeCard
  have hv_def : v = a + b - c := rfl
  have he_def : e = a.choose 2 + b.choose 2 - c.choose 2 := rfl
  have he_le_k2 : e ≤ k ^ 2 := by
    have ha2 : a.choose 2 ≤ s * s := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul ha_le ((Nat.sub_le a 1).trans ha_le))
    have hb2 : b.choose 2 ≤ s * s := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hb_le ((Nat.sub_le b 1).trans hb_le))
    have h2s2 : 2 * (s * s) ≤ k * k := by
      by_cases hk3 : k = 3
      · subst hk3; simp only [s]; decide
      · have h2s : 2 * s ≤ k := by simp only [s]; omega
        nlinarith only [h2s]
    have he_le : e ≤ a.choose 2 + b.choose 2 := he_def ▸ Nat.sub_le _ _
    have hsq : k ^ 2 = k * k := sq k
    omega
  have hNp_ge : (n : ℝ) / 8 ≤ ((edgeCount n - e : ℕ) : ℝ) * p := by
    have hec_ge : n * n / 4 ≤ edgeCount n := by
      rw [edgeCount_eq_choose, Nat.choose_two_right]
      have : n * n ≤ 2 * (n * (n - 1)) := by
        have h : n ≤ 2 * (n - 1) := by omega
        nlinarith only [h]
      omega
    have hp_ge_inv : (n : ℝ)⁻¹ ≤ p := by
      unfold p criticalProb
      rw [← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le hn_1 ?_
      have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [neg_div, neg_le_neg_iff, div_le_one hk1]
      linarith
    have hsub_direct : (n : ℝ) ^ 2 / 8 ≤ ((edgeCount n - e : ℕ) : ℝ) := by
      have he_le_ec : e ≤ edgeCount n := by
        have hkn : 8 * k ^ 2 ≤ n := by omega
        have hsq : n ≤ n * n := Nat.le_mul_self n
        omega
      rw [Nat.cast_sub he_le_ec, edgeCount_eq_choose, Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn_1n,
        Nat.cast_one, Nat.cast_ofNat]
      have heR : (e : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast he_le_k2
      have hnkR : 8 * (k : ℝ) ^ 2 + 128 ≤ (n : ℝ) := by exact_mod_cast hn_k2
      nlinarith only [heR, hnkR, sq_nonneg (k : ℝ)]
    calc (n : ℝ) / 8 = ((n : ℝ) ^ 2 / 8) * (n : ℝ)⁻¹ := by field_simp [hn_R.ne']
      _ ≤ ((edgeCount n - e : ℕ) : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hsub_direct (by positivity)
      _ ≤ ((edgeCount n - e : ℕ) : ℝ) * p :=
          mul_le_mul_of_nonneg_left hp_ge_inv (Nat.cast_nonneg _)
  have hm₀_w : w * Q_C ≤ m₀ := Nat.mul_le_mul (by omega) hQC_le_Q
  have hm₀_e : 2 * e * Q_C + Q_C ≤ m₀ := by
    calc 2 * e * Q_C + Q_C = (2 * e + 1) * Q_C := by ring
      _ ≤ (w + 2 * k ^ 2 + 1) * Q := Nat.mul_le_mul (by omega) hQC_le_Q
  have hm₀_p : 4 * (m₀ : ℝ) ≤ ((edgeCount n - e : ℕ) : ℝ) * p := by
    have h1 : 32 * (m₀ : ℝ) < (n : ℝ) := by exact_mod_cast hm₀_lt
    linarith
  have hNp16 : 16 ≤ ((edgeCount n - e : ℕ) : ℝ) * p := by
    have h1 : (128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 128 ≤ n)
    linarith
  have hcoeff_pos : 0 < (1 : ℝ) / 2 * (p / (4 * (Q_C : ℝ))) ^ e := by
    have hQC_pos : (0 : ℝ) < (Q_C : ℝ) := by
      exact_mod_cast Nat.one_le_pow (C.depth + 1) (16 * w + 1) (by omega)
    positivity
  have hper_j : ∀ j ∈ shallowCircuitGates C,
      erExpect n p (fun x =>
        (#{q ∈ vertexPairs n a b c |
            IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
            IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) ≤
      2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
        ((((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) +
          ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ)) := by
    intro j hj
    have hj_d : C.program.depths j ≤ C.depth := (mem_filter.1 hj).2
    have hstep := erExpect_card_fullyCliqueSensitive_pairs_le hp_pos.le hp2 hw2 C hCfan j
      hj_d hm₀_w hm₀_e hm₀_p hNp16
    have hinv_eq : ((1 : ℝ) / 2 * (p / (4 * (Q_C : ℝ))) ^ e)⁻¹ =
        2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ := by
      have hQC_pos : (0 : ℝ) < (Q_C : ℝ) := by
        exact_mod_cast Nat.one_le_pow (C.depth + 1) (16 * w + 1) (by omega)
      rw [div_pow]
      field_simp [hp_pos.ne', hQC_pos.ne']
    calc erExpect n p (fun x =>
            (#{q ∈ vertexPairs n a b c |
                IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ))
        = ((1 : ℝ) / 2 * (p / (4 * (Q_C : ℝ))) ^ e)⁻¹ *
            ((1 : ℝ) / 2 * (p / (4 * (Q_C : ℝ))) ^ e *
              erExpect n p (fun x =>
                (#{q ∈ vertexPairs n a b c |
                    IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                    IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ))) := by
          rw [inv_mul_cancel_left₀ hcoeff_pos.ne']
      _ ≤ ((1 : ℝ) / 2 * (p / (4 * (Q_C : ℝ))) ^ e)⁻¹ *
            ((((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) +
              ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
            ((((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) +
              ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ)) := by
          rw [hinv_eq]
  have h4Qe : (4 * (Q_C : ℝ)) ^ e ≤
      ((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) ^ (k ^ 2) * (L : ℝ) ^ (k ^ 2 * (d + 1)) := by
    have hQC_R : (Q_C : ℝ) ≤ ((96 * k + 33) ^ (d + 1) : ℕ) * (L : ℝ) ^ (d + 1) := by
      have : Q_C ≤ (96 * k + 33) ^ (d + 1) * L ^ (d + 1) := hQC_le_Q.trans hQ_le
      exact_mod_cast this
    have hbase_ge1 :
        (1 : ℝ) ≤ ((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) * (L : ℝ) ^ (d + 1) := by
      have h1 : (1 : ℝ) ≤ ((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by norm_num) (Nat.one_le_pow (d + 1) (96 * k + 33) (by omega))
      have h2 : (1 : ℝ) ≤ (L : ℝ) ^ (d + 1) := one_le_pow₀ (by exact_mod_cast hL_pos)
      nlinarith only [h1, h2]
    calc (4 * (Q_C : ℝ)) ^ e
        ≤ (4 * (((96 * k + 33) ^ (d + 1) : ℕ) * (L : ℝ) ^ (d + 1))) ^ e := by gcongr
      _ = (((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) * (L : ℝ) ^ (d + 1)) ^ e := by
          push_cast; ring
      _ ≤ (((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) * (L : ℝ) ^ (d + 1)) ^ (k ^ 2) :=
          pow_le_pow_right₀ hbase_ge1 he_le_k2
      _ = ((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) ^ (k ^ 2) * (L : ℝ) ^ (k ^ 2 * (d + 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (d + 1) (k ^ 2)]
  have hp_inv_e : (p ^ e)⁻¹ = (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1) * (e : ℝ)) := by
    rw [criticalProb_pow, Real.rpow_neg hn_R.le, inv_inv]
  have hpot : ((k : ℝ) + 1) / 4 ≤ (v : ℝ) - (2 : ℝ) / ((k : ℝ) - 1) * (e : ℝ) := by
    simpa only [subgraphPotential, hv_def, he_def] using
      subgraphPotential_twoCliqueUnion_ge hk hca hcb ha_le hb_le hv_ge
  have hnv_pe : (n : ℝ) ^ (-(v : ℝ)) * (p ^ e)⁻¹ ≤ (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) := by
    rw [hp_inv_e, ← Real.rpow_add hn_R]
    refine Real.rpow_le_rpow_of_exponent_le hn_1 ?_
    linarith
  have hab_le_2k : a + b ≤ 2 * k := by omega
  have hgood_trees :
      (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) ≤
      ((2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k) : ℕ) : ℝ) *
        (L : ℝ) ^ (2 * k) * (n : ℝ) ^ ((1 : ℝ) / 15) := by
    have hcast :
        (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) =
        (2 : ℝ) ^ (a * a + b * b) * ((B : ℝ) + 1) ^ (a + b) * (w : ℝ) ^ (a + b) := by
      push_cast
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, pow_add]
      ring
    rw [hcast]
    have h2_le : (2 : ℝ) ^ (a * a + b * b) ≤ (2 : ℝ) ^ (2 * k ^ 2) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have ha_k : a ≤ k := by omega
      have hb_k : b ≤ k := by omega
      nlinarith only [ha_k, hb_k]
    have hB_pow : ((B : ℝ) + 1) ^ (a + b) ≤ (3 : ℝ) ^ (2 * k) * (n : ℝ) ^ ((1 : ℝ) / 15) := by
      have hexp_le : ((a + b : ℕ) : ℝ) / (20 * (k : ℝ)) ≤ 1 / 15 := by
        have hab_2s : a + b ≤ 2 * s := by omega
        have h2s_le : 3 * (2 * s) ≤ 4 * k := by
          by_cases hk3 : k = 3
          · subst hk3; simp only [s]; decide
          · have : s = k / 2 := max_eq_right (by omega)
            omega
        have h1 : 3 * ((a + b : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
          exact_mod_cast (by omega : 3 * (a + b) ≤ 4 * k)
        have h20k : (0 : ℝ) < 20 * (k : ℝ) := by positivity
        rw [div_le_div_iff₀ h20k (by norm_num)]
        linarith
      calc ((B : ℝ) + 1) ^ (a + b)
          ≤ (3 * (n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) ^ (a + b) :=
            pow_le_pow_left₀ (by positivity) hB_le _
        _ = (3 : ℝ) ^ (a + b) * ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) ^ (a + b) := mul_pow _ _ _
        _ = (3 : ℝ) ^ (a + b) * (n : ℝ) ^ (((a + b : ℕ) : ℝ) / (20 * (k : ℝ))) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_R.le]
            congr 2; ring
        _ ≤ (3 : ℝ) ^ (2 * k) * (n : ℝ) ^ ((1 : ℝ) / 15) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hab_le_2k)
              (Real.rpow_le_rpow_of_exponent_le hn_1 hexp_le) (by positivity) (by positivity)
    have hw_pow : (w : ℝ) ^ (a + b) ≤ ((6 * k + 2 : ℕ) : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) := by
      have hwR : (w : ℝ) ≤ ((6 * k + 2 : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast hw_le
      have h1 : (1 : ℝ) ≤ ((6 * k + 2 : ℕ) : ℝ) * (L : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < 6 * k + 2) hL_pos
      calc (w : ℝ) ^ (a + b) ≤ (((6 * k + 2 : ℕ) : ℝ) * (L : ℝ)) ^ (a + b) :=
            pow_le_pow_left₀ (by positivity) hwR _
        _ ≤ (((6 * k + 2 : ℕ) : ℝ) * (L : ℝ)) ^ (2 * k) := pow_le_pow_right₀ h1 hab_le_2k
        _ = ((6 * k + 2 : ℕ) : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) := mul_pow _ _ _
    have hcast_rhs :
        ((2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k) : ℕ) : ℝ) *
          (L : ℝ) ^ (2 * k) * (n : ℝ) ^ ((1 : ℝ) / 15) =
        (2 : ℝ) ^ (2 * k ^ 2) * ((3 : ℝ) ^ (2 * k) * (n : ℝ) ^ ((1 : ℝ) / 15)) *
          (((6 * k + 2 : ℕ) : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) := by
      push_cast; ring
    rw [hcast_rhs]
    exact mul_le_mul (mul_le_mul h2_le hB_pow (by positivity) (by positivity)) hw_pow
      (by positivity) (by positivity)
  have hgood_part :
      ((shallowCircuitGates C).card : ℝ) *
        ((((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
        (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
          (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ)) ≤
      ((2 * (2 ^ k * k.factorial) *
          (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
          (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
        (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
    have hsh_le : ((shallowCircuitGates C).card : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) := by
      have : ((shallowCircuitGates C).card : ℝ) ≤ (C.size : ℝ) := by
        exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
      exact this.trans hCsize_not
    have hWv := choose_sub_div_choose_le hv_le hn_2k
    have hn_exp :
        (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) *
          (n : ℝ) ^ ((1 : ℝ) / 15) = (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
      rw [← Real.rpow_add hn_R, ← Real.rpow_add hn_R]
      congr 1; ring
    have hL_exp : (L : ℝ) ^ (k ^ 2 * (d + 1)) * (L : ℝ) ^ (2 * k) = (L : ℝ) ^ E_fin := by
      rw [← pow_add, add_comm]
    calc ((shallowCircuitGates C).card : ℝ) *
            ((((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
            (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
              (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ))
        ≤ (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) *
            (((2 ^ k * k.factorial : ℕ) : ℝ) * (n : ℝ) ^ (-(v : ℝ))) *
            (2 * (((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) ^ (k ^ 2) *
              (L : ℝ) ^ (k ^ 2 * (d + 1))) * (p ^ e)⁻¹ *
              (((2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k) : ℕ) : ℝ) *
                (L : ℝ) ^ (2 * k) * (n : ℝ) ^ ((1 : ℝ) / 15))) := by
          gcongr
      _ = ((2 * (2 ^ k * k.factorial) *
              (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
              (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
            ((L : ℝ) ^ (k ^ 2 * (d + 1)) * (L : ℝ) ^ (2 * k)) *
            ((n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) * ((n : ℝ) ^ (-(v : ℝ)) * (p ^ e)⁻¹) *
              (n : ℝ) ^ ((1 : ℝ) / 15)) := by
          push_cast; ring
      _ ≤ ((2 * (2 ^ k * k.factorial) *
              (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
              (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
            (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
          rw [hL_exp, ← hn_exp]
          gcongr
  have hbad_part :
      ((shallowCircuitGates C).card : ℝ) *
        ((((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
        (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
          (((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ))) ≤
      ((4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
        (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
    have hWv_le1 : (((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hck_pos]
      have haux : ∀ r : ℕ, r ≤ k → (n - r).choose (k - r) ≤ n.choose k := by
        intro r
        induction r with
        | zero => intro _; exact le_rfl
        | succ r ih =>
          intro hr
          have h1 : (n - (r + 1)).choose (k - (r + 1)) ≤ (n - r).choose (k - r) := by
            have hnr : n - r = (n - (r + 1)) + 1 := by omega
            have hkr : k - r = (k - (r + 1)) + 1 := by omega
            rw [hnr, hkr, Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
          exact h1.trans (ih (by omega))
      exact_mod_cast haux v hv_le
    have hsh_le_nk : ((shallowCircuitGates C).card : ℝ) ≤ (n : ℝ) ^ k := by
      have : ((shallowCircuitGates C).card : ℝ) ≤ (C.size : ℝ) := by
        exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
      exact this.trans hCsize_le_nk
    have h1C_le : ((1 + C.size : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn_1
      push_cast
      linarith
    have hnab_le : ((n ^ a * n ^ b : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * k) := by
      have : n ^ a * n ^ b ≤ n ^ (2 * k) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right hn_pos hab_le_2k
      exact_mod_cast this
    have hpe_le : (p ^ e)⁻¹ ≤ (n : ℝ) ^ k := by
      rw [hp_inv_e, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hn_1 ?_
      have h2e : 2 * e ≤ k * (k - 1) := by
        have ha2 : 2 * a.choose 2 ≤ s * (s - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
          exact Nat.mul_le_mul ha_le (Nat.sub_le_sub_right ha_le 1)
        have hb2 : 2 * b.choose 2 ≤ s * (s - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
          exact Nat.mul_le_mul hb_le (Nat.sub_le_sub_right hb_le 1)
        have h2ss : 2 * (s * (s - 1)) ≤ k * (k - 1) := by
          by_cases hk3 : k = 3
          · subst hk3; simp only [s]; decide
          · have h2s : 2 * s ≤ k := by simp only [s]; omega
            simpa only [mul_assoc] using Nat.mul_le_mul h2s (by omega : s - 1 ≤ k - 1)
        have : e ≤ a.choose 2 + b.choose 2 := he_def ▸ Nat.sub_le _ _
        omega
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h2eR : 2 * (e : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast h2e
      rw [div_mul_eq_mul_div, div_le_iff₀ hk1]
      exact h2eR
    have hratio_n : (n : ℝ) ^ k * (n : ℝ) ^ k * (2 * (n : ℝ) ^ k) * (n : ℝ) ^ (2 * k) /
        (2 : ℝ) ^ w ≤ 2 * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
      have hnum : (n : ℝ) ^ k * (n : ℝ) ^ k * (2 * (n : ℝ) ^ k) * (n : ℝ) ^ (2 * k) =
          2 * (n : ℝ) ^ (5 * k) := by
        have : (n : ℝ) ^ (5 * k) =
            (n : ℝ) ^ k * (n : ℝ) ^ k * (n : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        rw [this]; ring
      rw [hnum]
      calc 2 * (n : ℝ) ^ (5 * k) / (2 : ℝ) ^ w
          ≤ 2 * (n : ℝ) ^ (5 * k) / (n : ℝ) ^ (6 * k) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2w_ge
        _ = 2 * (n : ℝ) ^ (-(k : ℝ)) := by
            rw [Real.rpow_neg hn_R.le, Real.rpow_natCast]
            have h65 : (n : ℝ) ^ (6 * k) = (n : ℝ) ^ (5 * k) * (n : ℝ) ^ k := by
              rw [← pow_add]; congr 1; omega
            rw [h65]
            have h5pos : (n : ℝ) ^ (5 * k) ≠ 0 := by positivity
            have hkpos : (n : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h5pos, hkpos]
        _ ≤ 2 * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_1 ?_)
              (by norm_num)
            have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
    have hL_le : (L : ℝ) ^ (k ^ 2 * (d + 1)) ≤ (L : ℝ) ^ E_fin :=
      pow_le_pow_right₀ (by exact_mod_cast hL_pos) (by omega)
    calc ((shallowCircuitGates C).card : ℝ) *
            ((((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
            (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
              (((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ)))
        ≤ (n : ℝ) ^ k * 1 *
            (2 * (((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) ^ (k ^ 2) *
              (L : ℝ) ^ (k ^ 2 * (d + 1))) * (n : ℝ) ^ k *
              (2 * (n : ℝ) ^ k / (2 : ℝ) ^ w * (n : ℝ) ^ (2 * k))) := by
          gcongr
      _ = 2 * ((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) ^ (k ^ 2) *
            (L : ℝ) ^ (k ^ 2 * (d + 1)) *
            ((n : ℝ) ^ k * (n : ℝ) ^ k * (2 * (n : ℝ) ^ k) * (n : ℝ) ^ (2 * k) /
              (2 : ℝ) ^ w) := by ring
      _ ≤ 2 * ((4 * (96 * k + 33) ^ (d + 1) : ℕ) : ℝ) ^ (k ^ 2) *
            (L : ℝ) ^ E_fin * (2 * (n : ℝ) ^ (-((1 : ℝ) / 12))) := by
          gcongr
      _ = ((4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
            (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
          push_cast; ring
  calc ∑ j ∈ shallowCircuitGates C,
          (((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) *
          erExpect n p (fun x =>
            (#{q ∈ vertexPairs n a b c |
                IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ))
      ≤ ∑ _j ∈ shallowCircuitGates C,
          (((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) *
          (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
            ((((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) +
              ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ))) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hper_j j hj) (by positivity)
    _ = ((shallowCircuitGates C).card : ℝ) *
          ((((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
          (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
            (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ)) +
        ((shallowCircuitGates C).card : ℝ) *
          ((((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
          (2 * (4 * (Q_C : ℝ)) ^ e * (p ^ e)⁻¹ *
            (((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ((2 * (2 ^ k * k.factorial) *
            (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
            (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
          (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) +
        ((4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
          (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := add_le_add hgood_part hbad_part
    _ = ((2 * (2 ^ k * k.factorial) *
            (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
            (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) +
          4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
          (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
        push_cast; ring

/-- **Core bounded-fan-in `AC⁰` lower bound for `k`-clique (`k ≥ 3`)**: for every `k ≥ 3` and
depth bound `d`, any depth-`≤ d` Boolean circuit with fan-in at most `subpolyFanInBound n k` that
computes `clique n k` has strictly more than `n ^ (k / 4 + 1 / 10)` gates for all sufficiently
large `n`. -/
theorem size_gt_pow_of_computes_clique_of_fanInAtMost {k d : ℕ} (hk : 3 ≤ k) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.depth ≤ d →
      C.FanInAtMost (subpolyFanInBound n k) →
      C.Computes Unbounded.interpretation (single (clique n k)) →
      (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) < (C.size : ℝ) := by
  classical
  set s : ℕ := max 2 (k / 2)
  have hs2 : 2 ≤ s := le_max_left 2 (k / 2)
  have hsk : s < k := by
    simp only [s]
    omega
  set K_m : ℕ := 32 * (6 * k + 2 * k ^ 2 + 3) * (96 * k + 33) ^ (d + 1)
  obtain ⟨N_m, hN_m⟩ := exists_mul_clog_pow_lt K_m (d + 2)
  set E_fin : ℕ := 2 * k + k ^ 2 * (d + 1)
  set K_good : ℕ :=
    (k + 1) ^ 3 * 2 * (2 ^ k * k.factorial) *
      (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
      (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2)
  set K_bad : ℕ := (k + 1) ^ 3 * 4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2)
  set K_tot : ℕ := K_good + K_bad
  obtain ⟨N_fin, hN_fin⟩ := exists_mul_clog_pow_lt ((2 * K_tot + 1) ^ 12) (12 * E_fin)
  set N₀ : ℕ := max (max N_m N_fin)
    (max (2 ^ (20 * k)) (max (6 * (4 ^ k * k ^ k)) (max (8 * k ^ 2 + 128) (2 * k))))
  refine ⟨N₀, fun n hn C hCdepth hCfan hCcomp => ?_⟩
  by_contra hCsize_not
  push Not at hCsize_not
  have hn_m : N_m ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_fin : N_fin ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_20k : 2 ^ (20 * k) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_sub : 6 * (4 ^ k * k ^ k) ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_k2 : 8 * k ^ 2 + 128 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_2k : 2 * k ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_pos : 0 < n := by omega
  have hn_1n : 1 ≤ n := by omega
  have hn_R : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_2k_pow : 2 ^ k ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 20 * k)).trans hn_20k
  have hp_pos : 0 < criticalProb n k := criticalProb_pos hn_pos
  have hp2 : 2 * criticalProb n k ≤ 1 := two_mul_criticalProb_le_one (by omega) hn_2k_pow
  have hp1 : criticalProb n k ≤ 1 := by linarith
  set L : ℕ := Nat.clog 2 n + 1
  have hL_pos : 1 ≤ L := by omega
  have havg_lower :=
    avg_lower_of_computes_clique hk hs2 hsk hn_1n hn_sub hn_2k hp_pos hp1 C hCcomp
  have hterm_bound : ∀ t ∈ cliquePairTriples k s,
      ∑ j ∈ shallowCircuitGates C,
        (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) /
          ((n.choose k : ℕ) : ℝ) *
        erExpect n (criticalProb n k) (fun x =>
          (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
              IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
              IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) ≤
      ((2 * (2 ^ k * k.factorial) *
          (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
          (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) +
        4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
      (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := fun t ht =>
    single_triple_sum_le hk (hN_m n hn_m) hn_20k hn_k2 hn_2k C hCdepth hCfan hCsize_not ht
  have htriples_card : (cliquePairTriples k s).card ≤ (k + 1) ^ 3 :=
    (card_cliquePairTriples_le k s).trans (Nat.pow_le_pow_left (by omega) 3)
  have htotal_le :
      (1 : ℝ) / 2 ≤ (K_tot : ℝ) * (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
    calc (1 : ℝ) / 2
        ≤ ∑ j ∈ shallowCircuitGates C, ∑ t ∈ cliquePairTriples k s,
            (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) /
              ((n.choose k : ℕ) : ℝ) *
            erExpect n (criticalProb n k) (fun x =>
              (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                  IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                  IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) := havg_lower
      _ = ∑ t ∈ cliquePairTriples k s, ∑ j ∈ shallowCircuitGates C,
            (((n - t.unionCard).choose (k - t.unionCard) : ℕ) : ℝ) /
              ((n.choose k : ℕ) : ℝ) *
            erExpect n (criticalProb n k) (fun x =>
              (#{q ∈ vertexPairs n t.leftCard t.rightCard t.interCard |
                  IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                  IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) := sum_comm
      _ ≤ ∑ _t ∈ cliquePairTriples k s,
            ((2 * (2 ^ k * k.factorial) *
                (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
                (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) +
              4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
            (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := sum_le_sum hterm_bound
      _ = ((cliquePairTriples k s).card : ℝ) *
            (((2 * (2 ^ k * k.factorial) *
                (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
                (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) +
              4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
            (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((k + 1) ^ 3 : ℝ) *
            (((2 * (2 ^ k * k.factorial) *
                (2 ^ (2 * k ^ 2) * 3 ^ (2 * k) * (6 * k + 2) ^ (2 * k)) *
                (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) +
              4 * (4 * (96 * k + 33) ^ (d + 1)) ^ (k ^ 2) : ℕ) : ℝ) *
            (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast htriples_card
      _ = (K_tot : ℝ) * (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) := by
          simp only [K_tot, K_good, K_bad]
          push_cast; ring
  have hlt_n : ((2 * K_tot + 1) ^ 12 * L ^ (12 * E_fin) : ℕ) < n := hN_fin n hn_fin
  have hlt_R : (((2 * (K_tot : ℝ) + 1) * (L : ℝ) ^ E_fin) ^ 12) < (n : ℝ) := by
    have h1 : (((2 * K_tot + 1) ^ 12 * L ^ (12 * E_fin) : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast hlt_n
    have h2 : (((2 * K_tot + 1) ^ 12 * L ^ (12 * E_fin) : ℕ) : ℝ) =
        ((2 * (K_tot : ℝ) + 1) * (L : ℝ) ^ E_fin) ^ 12 := by
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm E_fin 12]
    rwa [h2] at h1
  have hroot : (2 * (K_tot : ℝ) + 1) * (L : ℝ) ^ E_fin < (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hlt_R (by norm_num : (0 : ℝ) < 1 / 12)
    rw [← Real.rpow_natCast ((2 * (K_tot : ℝ) + 1) * (L : ℝ) ^ E_fin) 12,
      ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have hlt_half : (K_tot : ℝ) * (L : ℝ) ^ E_fin * (n : ℝ) ^ (-((1 : ℝ) / 12)) < 1 / 2 := by
    rw [Real.rpow_neg hn_R.le, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ E_fin := one_le_pow₀ (by exact_mod_cast hL_pos)
    linarith
  linarith

/-- **`Ω(n ^ (k / 4))` gate-count lower bound with subpolynomial fan-in (`k ≥ 3`)**: for every
`k ≥ 3`, depth `d`, and constant `c > 0`, any depth-`≤ d` circuit with fan-in at most
`subpolyFanInBound n k` computing `clique n k` has strictly more than `c * n ^ (k / 4)` gates
for all sufficiently large `n`. -/
theorem size_gt_of_computes_clique_of_fanInAtMost {k d : ℕ} (hk : 3 ≤ k)
    {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.depth ≤ d →
      C.FanInAtMost (subpolyFanInBound n k) →
      C.Computes Unbounded.interpretation (single (clique n k)) →
      c * (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := size_gt_pow_of_computes_clique_of_fanInAtMost (d := d) hk
  refine ⟨max N₁ (Nat.ceil (c ^ 10) + 1), fun n hn C hCd hCf hCc => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hnc : c ^ 10 < (n : ℝ) := by
    have h1 : (Nat.ceil (c ^ 10) + 1 : ℕ) ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil (c ^ 10) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (c ^ 10)]
  have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hnc
  have hc_lt : c < (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hnc (by norm_num : (0 : ℝ) < 1 / 10)
    rw [← Real.rpow_natCast c 10, ← Real.rpow_mul hc.le] at h1
    norm_num at h1
    exact h1
  calc c * (n : ℝ) ^ ((k : ℝ) / 4)
      < (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((k : ℝ) / 4) :=
        mul_lt_mul_of_pos_right hc_lt (by positivity)
    _ = (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    _ < (C.size : ℝ) := hN₁ n hn1 C hCd hCf hCc

/-- **`Ω(n ^ (k / 4))` gate-count lower bound for bounded fan-in constant-depth circuits**:
for every `k ≥ 3`, depth `d`, fan-in bound `B`, and constant `c > 0`, every depth-`≤ d`
circuit of fan-in at most `B` computing `clique n k` has more than `c * n ^ (k / 4)` gates for all
sufficiently large `n`. -/
theorem size_gt_of_computes_clique_of_const_fanIn {k d B : ℕ} (hk : 3 ≤ k)
    {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.depth ≤ d → C.FanInAtMost B →
      C.Computes Unbounded.interpretation (single (clique n k)) →
      c * (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := size_gt_of_computes_clique_of_fanInAtMost (d := d) hk hc
  refine ⟨max N₁ (B ^ (20 * k) + 1), fun n hn C hCd hCf hCc => ?_⟩
  have hBle : B ≤ subpolyFanInBound n k := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 : ((B ^ (20 * k) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((Nat.le_succ _).trans ((le_max_right _ _).trans hn))
    rw [Nat.cast_pow] at h1
    have h20k : (0 : ℝ) < 20 * (k : ℝ) := by positivity
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 h20k.le)
    rw [← Real.rpow_natCast (B : ℝ) (20 * k), ← Real.rpow_mul (Nat.cast_nonneg B)] at h2
    have hmul : ((20 * k : ℕ) : ℝ) * (20 * (k : ℝ))⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ h20k.ne'
    rw [hmul, Real.rpow_one, ← one_div] at h2
    have h3 : (B : ℝ) ≤ (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ)))) : ℝ) :=
      h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hCf' : C.FanInAtMost (subpolyFanInBound n k) :=
    Program.fanInAtMost_iff.2 fun j => (Program.fanInAtMost_iff.1 hCf j).trans hBle
  exact hN₁ n ((le_max_left _ _).trans hn) C hCd hCf' hCc

/-- **`ω(n ^ (k / 4))` wire-size lower bound for unbounded fan-in `AC⁰` circuits (`k ≥ 3`)**:
for every `k ≥ 3` and depth `d`, every unbounded fan-in depth-`≤ d` Boolean circuit computing
`clique n k` has wire size strictly exceeding `n ^ (k / 4 + 1 / 10)` for all sufficiently large
`n`. -/
theorem wireSize_gt_pow_of_computes_clique {k d : ℕ} (hk : 3 ≤ k) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.depth ≤ d → C.Computes Unbounded.interpretation (single (clique n k)) →
      (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) < (wireSize C : ℝ) := by
  set h : ℕ := 20 * k ^ 2
  have hh : 1 ≤ h := by
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
    dsimp only [h]
    omega
  obtain ⟨N₁, hN₁⟩ := size_gt_pow_of_computes_clique_of_fanInAtMost (d := h * d) hk
  refine ⟨max N₁ 2, fun n hn C hCd hCc => ?_⟩
  by_contra hW_le
  push Not at hW_le
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set B : ℕ := subpolyFanInBound n k
  have hB2 : 2 ≤ B := two_le_subpolyFanInBound n k
  have hBh_ge : n ^ k ≤ B ^ h := by
    have hB_ge : (n : ℝ) ^ ((1 : ℝ) / (20 * (k : ℝ))) ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 2 _))
    have hpow := pow_le_pow_left₀ (by positivity) hB_ge h
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) h, ← Real.rpow_mul hn_pos.le] at hpow
    have hexp : (1 : ℝ) / (20 * (k : ℝ)) * (h : ℝ) = (k : ℝ) := by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hhR : (h : ℝ) = 20 * (k : ℝ) ^ 2 := by simp only [h]; push_cast; ring
      rw [hhR]
      field_simp [hk0]
    rw [hexp, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  have hW_le_nk : wireSize C ≤ n ^ k := by
    have h1 : (wireSize C : ℝ) ≤ (n : ℝ) ^ k := by
      refine hW_le.trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hn_1 ?_
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact_mod_cast h1
  have hmax_arity : ∀ j : Fin C.size, (C.program.lines j).op.arity ≤ B ^ h := by
    intro j
    exact ((arity_lines_le_totalFanIn C j).trans (Nat.le_add_left _ _)).trans
      (hW_le_nk.trans hBh_ge)
  obtain ⟨C', hC'eval, hC'size, hC'depth, hC'fan⟩ := exists_fanInAtMost_circuit C hB2 hh hmax_arity
  have hC'comp : C'.Computes Unbounded.interpretation (single (clique n k)) := by
    intro x
    rw [congrFun hC'eval x, hCc x]
  have hlt := hN₁ n hn1 C' (hC'depth.trans (Nat.mul_le_mul_left h hCd)) hC'fan hC'comp
  have hC'size_R : (C'.size : ℝ) ≤ (wireSize C : ℝ) := by exact_mod_cast hC'size
  linarith

/-- **`Ω(n ^ (k / 4))` wire-size lower bound for unbounded fan-in `AC⁰` circuits (`k ≥ 2`)**:
for every `k ≥ 2`, depth `d`, and constant `c > 0`, every unbounded fan-in depth-`≤ d` Boolean
circuit computing `clique n k` has wire size strictly exceeding `c * n ^ (k / 4)` for all
sufficiently large `n`. -/
theorem wireSize_gt_of_computes_clique {k d : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.depth ≤ d → C.Computes Unbounded.interpretation (single (clique n k)) →
      c * (n : ℝ) ^ ((k : ℝ) / 4) < (wireSize C : ℝ) := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨max 4 (Nat.ceil (4 * c) + 2), fun n hn C _ hCc => ?_⟩
    have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
    have hnc : 4 * c + 1 < (n : ℝ) := by
      have h1 : Nat.ceil (4 * c) + 2 ≤ n := (le_max_right _ _).trans hn
      have h2 : (Nat.ceil (4 * c) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (4 * c)]
    have hn_1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have htf : n.choose 2 ≤ wireSize C :=
      (choose_two_le_totalFanIn_of_computes_clique_two (by omega) C hCc).trans
        (Nat.le_add_left _ _)
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one, Nat.cast_ofNat]
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 4) ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn_1 (by norm_num : (2 : ℝ) / 4 ≤ 1)
    have hW_ge : (n.choose 2 : ℝ) ≤ (wireSize C : ℝ) := by exact_mod_cast htf
    calc c * (n : ℝ) ^ ((2 : ℝ) / 4) ≤ c * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le hc.le
      _ < (n : ℝ) ^ 2 / 4 := by nlinarith
      _ ≤ (n.choose 2 : ℝ) := hchoose_ge
      _ ≤ (wireSize C : ℝ) := hW_ge
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨N₁, hN₁⟩ := wireSize_gt_pow_of_computes_clique (d := d) hk3
    refine ⟨max N₁ (Nat.ceil (c ^ 10) + 1), fun n hn C hCd hCc => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hnc : c ^ 10 < (n : ℝ) := by
      have h1 : Nat.ceil (c ^ 10) + 1 ≤ n := (le_max_right _ _).trans hn
      have h2 : (Nat.ceil (c ^ 10) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (c ^ 10)]
    have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hnc
    have hc_lt : c < (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hnc (by norm_num : (0 : ℝ) < 1 / 10)
      rw [← Real.rpow_natCast c 10, ← Real.rpow_mul hc.le] at h1
      norm_num at h1
      exact h1
    calc c * (n : ℝ) ^ ((k : ℝ) / 4)
        < (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((k : ℝ) / 4) :=
          mul_lt_mul_of_pos_right hc_lt (by positivity)
      _ = (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ < (wireSize C : ℝ) := hN₁ n hn1 C hCd hCc

/-- **Unconditional gate-count lower bound for unbounded fan-in `AC⁰` circuits (`k ≥ 9`)**:
via wire deduplication (`Unbounded.dedup`), every unbounded fan-in depth-`≤ d` Boolean circuit
computing `clique n k` has gate count strictly exceeding
`c * n ^ (min (k / 8) (k / 4 - 2))` for all sufficiently large `n`. -/
theorem size_gt_of_computes_clique_unbounded {k d : ℕ} (hk : 9 ≤ k) {c : ℝ}
    (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.depth ≤ d → C.Computes Unbounded.interpretation (single (clique n k)) →
      c * (n : ℝ) ^ (min ((k : ℝ) / 8) ((k : ℝ) / 4 - 2)) < (C.size : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := wireSize_gt_pow_of_computes_clique (d := d) (by omega : 3 ≤ k)
  set M : ℝ := 3 * max c (c ^ 2) + 1
  refine ⟨max N₁ (max 2 (Nat.ceil (M ^ 10) + 1)), fun n hn C hCd hCc => ?_⟩
  by_contra hle
  push Not at hle
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hM_pos : 0 < M := by positivity
  have hnM : M ^ 10 < (n : ℝ) := by
    have h1 : Nat.ceil (M ^ 10) + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have h2 : (Nat.ceil (M ^ 10) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (M ^ 10)]
  have hM_lt : M < (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hnM (by norm_num : (0 : ℝ) < 1 / 10)
    rw [← Real.rpow_natCast M 10, ← Real.rpow_mul hM_pos.le] at h1
    norm_num at h1
    exact h1
  set α : ℝ := min ((k : ℝ) / 8) ((k : ℝ) / 4 - 2)
  have hdedup_comp :
      (Unbounded.dedup C).Computes Unbounded.interpretation (single (clique n k)) := by
    intro x
    rw [Unbounded.eval_dedup, hCc x]
  have hlt_wire :=
    hN₁ n hn1 (Unbounded.dedup C) ((Unbounded.depth_dedup_le C).trans hCd) hdedup_comp
  have hwire_le : (wireSize (Unbounded.dedup C) : ℝ) ≤
      (C.size : ℝ) + (C.size : ℝ) * ((n : ℝ) ^ 2 + (C.size : ℝ)) := by
    have h1 : (wireSize (Unbounded.dedup C) : ℝ) ≤
        ((C.size + C.size * (edgeCount n + C.size) : ℕ) : ℝ) := by
      exact_mod_cast wireSize_dedup_le C
    have hec : (edgeCount n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : edgeCount n ≤ n * n := by
        rw [edgeCount_eq_choose, Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have hR : (edgeCount n : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR
      linarith [sq (n : ℝ)]
    push_cast at h1
    nlinarith
  have hS_le_k4 : (C.size : ℝ) ≤ c * (n : ℝ) ^ ((k : ℝ) / 4) := by
    refine hle.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_1 ?_) hc.le)
    have hkR : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact (min_le_left _ _).trans (by linarith)
  have hSN_le : (C.size : ℝ) * (n : ℝ) ^ 2 ≤ c * (n : ℝ) ^ ((k : ℝ) / 4) := by
    calc (C.size : ℝ) * (n : ℝ) ^ 2
        ≤ (c * (n : ℝ) ^ α) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = c * ((n : ℝ) ^ α * (n : ℝ) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = c * (n : ℝ) ^ (α + 2) := by rw [← Real.rpow_add hn_pos]
      _ ≤ c * (n : ℝ) ^ ((k : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_1 ?_) hc.le
          linarith [min_le_right ((k : ℝ) / 8) ((k : ℝ) / 4 - 2)]
  have hSS_le : (C.size : ℝ) * (C.size : ℝ) ≤ c ^ 2 * (n : ℝ) ^ ((k : ℝ) / 4) := by
    calc (C.size : ℝ) * (C.size : ℝ)
        ≤ (c * (n : ℝ) ^ α) * (c * (n : ℝ) ^ α) :=
          mul_le_mul hle hle (Nat.cast_nonneg _) (by positivity)
      _ = c ^ 2 * ((n : ℝ) ^ α * (n : ℝ) ^ α) := by ring
      _ = c ^ 2 * (n : ℝ) ^ (α + α) := by rw [← Real.rpow_add hn_pos]
      _ ≤ c ^ 2 * (n : ℝ) ^ ((k : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_1 ?_) (by positivity)
          linarith [min_le_left ((k : ℝ) / 8) ((k : ℝ) / 4 - 2)]
  have hsum_le : (wireSize (Unbounded.dedup C) : ℝ) ≤ M * (n : ℝ) ^ ((k : ℝ) / 4) := by
    have hmc : c ≤ max c (c ^ 2) := le_max_left _ _
    have hmc2 : c ^ 2 ≤ max c (c ^ 2) := le_max_right _ _
    have hnk_pos : 0 < (n : ℝ) ^ ((k : ℝ) / 4) := by positivity
    have hbound : (C.size : ℝ) + (C.size : ℝ) * ((n : ℝ) ^ 2 + (C.size : ℝ)) ≤
        (2 * c + c ^ 2) * (n : ℝ) ^ ((k : ℝ) / 4) := by linarith
    calc (wireSize (Unbounded.dedup C) : ℝ)
        ≤ (2 * c + c ^ 2) * (n : ℝ) ^ ((k : ℝ) / 4) := hwire_le.trans hbound
      _ ≤ M * (n : ℝ) ^ ((k : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ hnk_pos.le
          dsimp only [M]
          linarith
  have hM_mul : M * (n : ℝ) ^ ((k : ℝ) / 4) < (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) := by
    calc M * (n : ℝ) ^ ((k : ℝ) / 4)
        < (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((k : ℝ) / 4) :=
          mul_lt_mul_of_pos_right hM_lt (by positivity)
      _ = (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 10) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  linarith

end MainLowerBounds

section ConcreteExamples

/-- Non-vacuity witness for `k = 2`: `cliqueTwoCircuit n` computes `clique n 2` in depth `1` with
only `1` gate, yet its wire size is `1 + n.choose 2`. -/
theorem cliqueTwoCircuit_witness (n : ℕ) :
    (cliqueTwoCircuit n).Computes Unbounded.interpretation (single (clique n 2)) ∧
      (cliqueTwoCircuit n).size = 1 ∧
      (cliqueTwoCircuit n).depth = 1 ∧
      wireSize (cliqueTwoCircuit n) = 1 + n.choose 2 := by
  obtain ⟨hs, hd, htf⟩ := cliqueTwoCircuit_metrics n
  exact ⟨cliqueTwoCircuit_computes n, hs, hd, by rw [wireSize, hs, htf]⟩

/-- Non-vacuity witness for `subgraphPotential`: on a 3-vertex, 2-edge subgraph at `k = 4`, the
potential equals `5 / 3`. -/
theorem subgraphPotential_example : subgraphPotential 4 3 2 = 5 / 3 := by
  unfold subgraphPotential
  norm_num

/-- Non-vacuity witness for `erProb` and `plantedDistinguishAdvantage`: in `G(3, 1 / 2)`, the
triangle probability is `1 / 8` and the planted-vs-random distinguishing advantage is `7 / 8`. -/
theorem erProb_triangle_one_half : erProb 3 (1 / 2) (clique 3 3) = 1 / 8 := by
  have heq : (fun x : BitString (edgeCount 3) =>
      if clique 3 3 x = true then (1 : ℝ) else 0) =
      fun x => if Contains x (Finset.univ : Finset (Fin 3)) then (1 : ℝ) else 0 := by
    funext x
    refine if_congr ?_ rfl rfl
    simp only [clique, decide_eq_true_iff]
    constructor
    · rintro ⟨S, hScard, hS⟩
      have hSu : S = Finset.univ := eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
      rwa [← hSu]
    · intro h
      exact ⟨Finset.univ, by rw [card_univ, Fintype.card_fin], h⟩
  change erExpect 3 (1 / 2) (fun x => if clique 3 3 x = true then (1 : ℝ) else 0) = 1 / 8
  rw [heq, erProb_contains]
  have hcard : (Finset.univ : Finset (Fin 3)).card.choose 2 = 3 := by decide
  rw [hcard]
  norm_num

/-- Non-vacuity witness for `plantedDistinguishAdvantage`: at `n = k = 3` and `p = 1 / 2`, the
planted-triangle distinguishing advantage equals `7 / 8`. -/
theorem plantedDistinguishAdvantage_triangle_one_half :
    plantedDistinguishAdvantage 3 3 (1 / 2) (clique 3 3) = 7 / 8 := by
  rw [plantedDistinguishAdvantage, plantedProb_clique le_rfl, erProb_triangle_one_half]
  norm_num

/-- Non-vacuity witness for `cliqueSensitiveCore` and `boundedCliqueSensitiveCore`: on the empty
3-vertex graph, every vertex is clique-sensitive for triangle detection, whereas the `2`-bounded
clique-sensitive core is empty. -/
theorem cliqueSensitiveCore_triangle_emptyGraph :
    cliqueSensitiveCore (clique 3 3) (fun _ => false) (Finset.univ : Finset (Fin 3)) =
        Finset.univ ∧
      boundedCliqueSensitiveCore 2 (clique 3 3) (fun _ => false) (Finset.univ : Finset (Fin 3)) =
        ∅ := by
  constructor
  · refine subset_antisymm (cliqueSensitiveCore_subset _ _ _) fun a _ => ?_
    refine mem_cliqueSensitiveCore.2 ⟨mem_univ a, Finset.univ, Subset.rfl, ?_⟩
    have h1 : clique 3 3 (plantClique (fun _ => false) (Finset.univ : Finset (Fin 3))) = true := by
      rw [clique, decide_eq_true_iff]
      exact ⟨Finset.univ, by decide, contains_plantClique _ _⟩
    have h2 : clique 3 3 (plantClique (fun _ => false)
        ((Finset.univ : Finset (Fin 3)).erase a)) = false := by
      rw [← Bool.not_eq_true, clique, decide_eq_true_iff]
      rintro ⟨S, hScard, hS⟩
      have hSu : S = Finset.univ := eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
      subst hSu
      -- Pick `b ≠ a`; the edge `{a, b}` is absent in `plantClique false (univ.erase a)`.
      have hcard_er : ((Finset.univ : Finset (Fin 3)).erase a).card = 2 := by
        rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < ((Finset.univ : Finset (Fin 3)).erase a).card)
      have hba : b ≠ a := (mem_erase.1 hb).1
      have hedge := hS (edge hba) (subset_univ _)
      rw [plantClique_edgeEquiv, Bool.false_or, decide_eq_true_iff] at hedge
      have ha_mem : a ∈ (edge hba).1.toFinset := by simp [toFinset_edge]
      exact (mem_erase.1 (hedge ha_mem)).1 rfl
    rw [h1, h2]
    decide
  · refine boundedCliqueSensitiveCore_clique_eq_empty fun B _ hB => ?_
    rw [← Bool.not_eq_true, clique, decide_eq_true_iff]
    rintro ⟨S, hScard, hS⟩
    have hSu : S = Finset.univ := eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
    subst hSu
    have hnot_sub : ¬ ((Finset.univ : Finset (Fin 3)) ⊆ B) := fun h => by
      have := card_le_card h
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨a, _, haB⟩ := not_subset.1 hnot_sub
    have hcard_er : ((Finset.univ : Finset (Fin 3)).erase a).card = 2 := by
      rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < ((Finset.univ : Finset (Fin 3)).erase a).card)
    have hba : b ≠ a := (mem_erase.1 hb).1
    have hedge := hS (edge hba) (subset_univ _)
    rw [plantClique_edgeEquiv, Bool.false_or, decide_eq_true_iff] at hedge
    have ha_mem : a ∈ (edge hba).1.toFinset := by simp [toFinset_edge]
    exact haB (hedge ha_mem)

end ConcreteExamples

end Cslib.Circuits.Boolean.RossmanKClique
