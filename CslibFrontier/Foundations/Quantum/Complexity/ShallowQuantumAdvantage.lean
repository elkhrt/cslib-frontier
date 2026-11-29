/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-depth quantum versus classical circuits, light cones, and nonlocal parity games

This module formalizes the separation between constant-depth bounded-fan-in quantum circuits
(`QNC⁰`) and constant-depth bounded-fan-in classical circuits (`NC⁰`) on search relations, via
light-cone locality and nonlocal parity games.

## Main definitions

* `Cslib.Quantum.Complexity.backwardLightCone`, `Cslib.Quantum.Complexity.forwardLightCone`:
  input–output dependency light cones of a classical circuit (`Cslib.Circuits.Circuit`).
* `Cslib.Quantum.Complexity.siteBackwardCone`, `Cslib.Quantum.Complexity.closedSiteBackwardCone`,
  `Cslib.Quantum.Complexity.DisjointForwardCones`: site-level light cones and causal separation
  for circuits acting on multi-bit sites.
* `Cslib.Quantum.Complexity.ghzValid`, `Cslib.Quantum.Complexity.ghzWin`:
  the three-player GHZ parity game.
* `Cslib.Quantum.Complexity.magicSquareWin`, `Cslib.Quantum.Complexity.PauliFrame`,
  `Cslib.Quantum.Complexity.magicSquareFrameSign`:
  the two-player Magic-Square parity game and its Pauli-frame sign transformation.
* `Cslib.Quantum.Complexity.QuantumLayer`, `Cslib.Quantum.Complexity.LayeredQuantumCircuit`:
  parallel layered quantum circuits of explicit depth and bounded gate arity over
  `Cslib.Quantum.Circuit`.
* `Cslib.Quantum.Complexity.SearchRelationFamily`, `Cslib.Quantum.Complexity.SolvedByNC0`,
  `Cslib.Quantum.Complexity.SolvedByQNC0`, `Cslib.Quantum.Complexity.magicSquareChainRel`:
  search-relation complexity classes and the entanglement-swapping Magic-Square chain relation.

## Main results

* `Cslib.Quantum.Complexity.card_backwardLightCone_le_two_pow`:
  every output wire of a depth-`d` fan-in-2 classical circuit has backward light cone of size at
  most `2 ^ d`.
* `Cslib.Quantum.Complexity.sum_card_forwardLightCone_le`:
  double-counting bound on forward light cones.
* `Cslib.Quantum.Complexity.exists_disjoint_closedForwardCones`:
  in any sufficiently large chain of sites, every depth-`d` fan-in-2 classical circuit has two
  sites `u < v` with disjoint closed forward light cones.
* `Cslib.Quantum.Complexity.ghz_local_win_card_le`,
  `Cslib.Quantum.Complexity.ghz_local_win_prob_le`,
  `Cslib.Quantum.Complexity.exists_ghz_local_win_three`:
  the `3 / 4` classical local bound for the GHZ parity game and a matching witness.
* `Cslib.Quantum.Complexity.magicSquare_local_win_card_le`,
  `Cslib.Quantum.Complexity.magicSquare_local_win_prob_le`,
  `Cslib.Quantum.Complexity.exists_magicSquare_local_win_eight`,
  `Cslib.Quantum.Complexity.magicSquare_frameShifted_win_card_le`:
  the `8 / 9` classical local bound for the Magic-Square game, its tightness, and its invariance
  under factorized Pauli-frame shifts.
* `Cslib.Quantum.Complexity.ghzCircuit_measureProb_eq_one`:
  a fixed depth-5, arity-2 quantum circuit winning the GHZ parity game with probability `1`.
* `Cslib.Quantum.Complexity.magicSquareChainRel_solvedByQNC0`,
  `Cslib.Quantum.Complexity.magicSquareChainRel_classical_win_prob_le`,
  `Cslib.Quantum.Complexity.magicSquareChainRel_not_solvedByNC0`,
  `Cslib.Quantum.Complexity.exists_searchRelation_QNC0_not_NC0`:
  constant-depth quantum certainty (`1`), classical `NC⁰` winning upper bounds, and the
  unconditional separation of `QNC⁰` from `NC⁰` on search relations.
-/

public section

namespace Cslib.Quantum.Complexity

open Finset Matrix Cslib.Circuits Cslib.Quantum

/-! ### : Classical `NC⁰` light cones and causal separation -/

section LightCones

variable {σ : Signature} {U : Type*} {n m : ℕ}

/-- The backward light cone of output wire `o` in a classical circuit `c`: the set of input wires
that can structurally influence `o`. -/
@[expose] def backwardLightCone (c : Cslib.Circuits.Circuit σ n m) (o : Fin m) : Finset (Fin n) :=
  c.outputSupport o

/-- The forward light cone of input wire `i` in a classical circuit `c`: the set of output wires
structurally reachable from `i`. -/
@[expose] def forwardLightCone (c : Cslib.Circuits.Circuit σ n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun o => i ∈ backwardLightCone c o

@[simp] theorem mem_forwardLightCone_iff (c : Cslib.Circuits.Circuit σ n m) (i : Fin n)
    (o : Fin m) : o ∈ forwardLightCone c i ↔ i ∈ backwardLightCone c o := by
  simp [forwardLightCone]

/-- An output wire of a circuit of fan-in at most `r` and depth at most `d` has backward light cone
of cardinality at most `(max 1 r) ^ d`. -/
theorem card_backwardLightCone_le_pow (c : Cslib.Circuits.Circuit σ n m) {r d : ℕ}
    (hr : c.FanInAtMost r) (hd : c.depth ≤ d) (o : Fin m) :
    (backwardLightCone c o).card ≤ max 1 r ^ d := by
  have h1 : (c.program.wireSupport (c.outputs o)).card ≤
      max 1 r ^ c.program.wireDepths (c.outputs o) :=
    c.program.card_wireSupport_le_pow hr (c.outputs o)
  have h2 : c.program.wireDepths (c.outputs o) ≤ d :=
    (c.outputDepths_le_depth o).trans hd
  exact h1.trans (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r)) h2)

/-- An output wire of a fan-in-2 classical circuit of depth at most `d` has backward light cone of
cardinality at most `2 ^ d`. -/
theorem card_backwardLightCone_le_two_pow (c : Cslib.Circuits.Circuit σ n m) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d) (o : Fin m) :
    (backwardLightCone c o).card ≤ 2 ^ d := by
  simpa using card_backwardLightCone_le_pow c hr hd o

/-- Every output wire of a depth-`d` Boolean De Morgan circuit has backward light cone of
cardinality at most `2 ^ d`. -/
theorem card_backwardLightCone_boolean_le_two_pow
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n m) {d : ℕ}
    (hd : c.depth ≤ d) (o : Fin m) :
    (backwardLightCone c o).card ≤ 2 ^ d :=
  card_backwardLightCone_le_two_pow c c.fanInAtMost_two hd o

/-- **Output locality**: an output wire depends only on the input wires in its backward light
cone. -/
theorem eval_output_eq_of_eqOn_backwardLightCone (c : Cslib.Circuits.Circuit σ n m)
    (I : Interpretation σ U) {x y : Fin n → U} (o : Fin m)
    (h : ∀ i ∈ backwardLightCone c o, x i = y i) :
    c.eval I x o = c.eval I y o :=
  c.program.trace_congr I x y (c.outputs o) h

/-- Double counting between forward and backward light cones. -/
theorem sum_card_forwardLightCone_eq (c : Cslib.Circuits.Circuit σ n m) :
    ∑ i : Fin n, (forwardLightCone c i).card = ∑ o : Fin m, (backwardLightCone c o).card := by
  simp_rw [Finset.card_eq_sum_ones]
  calc ∑ i : Fin n, ∑ _o ∈ forwardLightCone c i, (1 : ℕ)
      = ∑ i : Fin n, ∑ o : Fin m, if i ∈ backwardLightCone c o then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [forwardLightCone, Finset.sum_filter]
    _ = ∑ o : Fin m, ∑ i : Fin n, if i ∈ backwardLightCone c o then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ o : Fin m, ∑ _i ∈ backwardLightCone c o, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The total cardinality of all forward light cones of a depth-`d` fan-in-2 circuit with `m`
outputs is at most `m * 2 ^ d`. -/
theorem sum_card_forwardLightCone_le (c : Cslib.Circuits.Circuit σ n m) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d) :
    ∑ i : Fin n, (forwardLightCone c i).card ≤ m * 2 ^ d := by
  rw [sum_card_forwardLightCone_eq]
  calc ∑ o : Fin m, (backwardLightCone c o).card
      ≤ ∑ _o : Fin m, 2 ^ d := Finset.sum_le_sum fun o _ =>
          card_backwardLightCone_le_two_pow c hr hd o
    _ = m * 2 ^ d := by simp

/-! #### Site-level light cones and conflict-free pairs -/

variable {N cIn cOut : ℕ}

/-- The input wire index corresponding to site `t` and local input bit `k`. -/
@[expose] def siteWire {N k : ℕ} (t : Fin N) (j : Fin k) : Fin (N * k) :=
  finProdFinEquiv (t, j)

/-- The site owning a wire `w : Fin (N * k)`. -/
@[expose] def wireSite {N k : ℕ} (w : Fin (N * k)) : Fin N :=
  (finProdFinEquiv.symm w).1

@[simp] theorem wireSite_siteWire {N k : ℕ} (t : Fin N) (j : Fin k) :
    wireSite (siteWire t j) = t := by
  simp [wireSite, siteWire]

/-- The set of input sites that structurally influence at least one output wire of site `w`. -/
@[expose] def siteBackwardCone (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut))
    (w : Fin N) : Finset (Fin N) :=
  Finset.univ.biUnion fun j : Fin cOut => (backwardLightCone c (siteWire w j)).image wireSite

/-- The closed backward light cone of site `w`, including `w` itself. -/
@[expose] def closedSiteBackwardCone (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut))
    (w : Fin N) : Finset (Fin N) :=
  insert w (siteBackwardCone c w)

theorem mem_siteBackwardCone_of_mem_backwardLightCone
    (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) {w : Fin N} {j : Fin cOut}
    {i : Fin (N * cIn)} (hi : i ∈ backwardLightCone c (siteWire w j)) :
    wireSite i ∈ siteBackwardCone c w :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem wireSite hi⟩

theorem self_mem_closedSiteBackwardCone (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut))
    (w : Fin N) : w ∈ closedSiteBackwardCone c w :=
  Finset.mem_insert_self w _

theorem siteBackwardCone_subset_closed (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut))
    (w : Fin N) : siteBackwardCone c w ⊆ closedSiteBackwardCone c w :=
  Finset.subset_insert w _

/-- Each site's backward light cone touches at most `cOut * 2 ^ d` input sites in a depth-`d`
fan-in-2 circuit. -/
theorem card_siteBackwardCone_le (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d) (w : Fin N) :
    (siteBackwardCone c w).card ≤ cOut * 2 ^ d := by
  calc (siteBackwardCone c w).card
      ≤ ∑ j : Fin cOut, ((backwardLightCone c (siteWire w j)).image wireSite).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin cOut, 2 ^ d := Finset.sum_le_sum fun j _ =>
        Finset.card_image_le.trans (card_backwardLightCone_le_two_pow c hr hd (siteWire w j))
    _ = cOut * 2 ^ d := by simp

/-- Each site's closed backward light cone has size at most `cOut * 2 ^ d + 1`. -/
theorem card_closedSiteBackwardCone_le (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d) (w : Fin N) :
    (closedSiteBackwardCone c w).card ≤ cOut * 2 ^ d + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_siteBackwardCone_le c hr hd w) 1)

/-- If two inputs agree on all wires of every site in `siteBackwardCone c w`, then all outputs at
site `w` agree. -/
theorem eval_siteOut_eq_of_eqOn_siteBackwardCone
    (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) (I : Interpretation σ U)
    {x y : Fin (N * cIn) → U} (w : Fin N)
    (h : ∀ u ∈ siteBackwardCone c w, ∀ k : Fin cIn, x (siteWire u k) = y (siteWire u k))
    (j : Fin cOut) :
    c.eval I x (siteWire w j) = c.eval I y (siteWire w j) := by
  refine eval_output_eq_of_eqOn_backwardLightCone c I (siteWire w j) fun i hi => ?_
  have hw : wireSite i ∈ siteBackwardCone c w := mem_siteBackwardCone_of_mem_backwardLightCone c hi
  have hi_eq : siteWire (wireSite i) (finProdFinEquiv.symm i).2 = i :=
    finProdFinEquiv.apply_symm_apply i
  rw [← hi_eq]
  exact h (wireSite i) hw (finProdFinEquiv.symm i).2

/-- Two sites `u, v` have **disjoint closed forward light cones** when no site `w` contains both
`u` and `v` in its closed backward light cone. -/
@[expose] def DisjointForwardCones (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut))
    (u v : Fin N) : Prop :=
  ∀ w : Fin N, ¬(u ∈ closedSiteBackwardCone c w ∧ v ∈ closedSiteBackwardCone c w)

instance (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) (u v : Fin N) :
    Decidable (DisjointForwardCones c u v) := by
  unfold DisjointForwardCones; infer_instance

theorem DisjointForwardCones.symm {c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)} {u v : Fin N}
    (h : DisjointForwardCones c u v) : DisjointForwardCones c v u :=
  fun w ⟨hv, hu⟩ => h w ⟨hu, hv⟩

theorem DisjointForwardCones.ne {c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)} {u v : Fin N}
    (h : DisjointForwardCones c u v) : u ≠ v := by
  rintro rfl
  exact h u ⟨self_mem_closedSiteBackwardCone c u, self_mem_closedSiteBackwardCone c u⟩

theorem DisjointForwardCones.not_mem_left {c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)}
    {u v : Fin N} (h : DisjointForwardCones c u v) : v ∉ siteBackwardCone c u :=
  fun hv => h u ⟨self_mem_closedSiteBackwardCone c u, siteBackwardCone_subset_closed c u hv⟩

theorem DisjointForwardCones.not_mem_right {c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)}
    {u v : Fin N} (h : DisjointForwardCones c u v) : u ∉ siteBackwardCone c v :=
  h.symm.not_mem_left

theorem DisjointForwardCones.not_both_mem {c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)}
    {u v : Fin N} (h : DisjointForwardCones c u v) (w : Fin N) :
    u ∉ siteBackwardCone c w ∨ v ∉ siteBackwardCone c w := by
  by_contra hboth
  push Not at hboth
  exact h w ⟨siteBackwardCone_subset_closed c w hboth.1,
    siteBackwardCone_subset_closed c w hboth.2⟩

/-- The set of strictly ordered pairs `(u, v)` with `u < v` in `Fin N`. -/
@[expose] def ltPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Twice the number of strictly ordered pairs `u < v` in `Fin N` equals `N * (N - 1)`. -/
theorem two_mul_card_ltPairs (N : ℕ) : 2 * (ltPairs N).card = N * (N - 1) := by
  have hoff : ((Finset.univ : Finset (Fin N)).offDiag).card = N * (N - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases N with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add_one, Nat.add_sub_cancel]
  let gtPairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.2 < p.1
  have hdisj : Disjoint (ltPairs N) gtPairs := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion : ltPairs N ∪ gtPairs = (Finset.univ : Finset (Fin N)).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hswap : gtPairs.card = (ltPairs N).card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa [gtPairs, ltPairs] using hp, Prod.swap_swap p⟩
  rw [← hoff, ← hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]

/-- The number of strictly ordered conflicting pairs `(u, v)` (`u < v` without disjoint closed
forward light cones) satisfies `2 * |bad| ≤ N * (K + 1) * K` where `K = cOut * 2 ^ d`. -/
theorem two_mul_card_conflictingLtPairs_le
    (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d) :
    2 * ((ltPairs N).filter fun p => ¬DisjointForwardCones c p.1 p.2).card ≤
      N * ((cOut * 2 ^ d + 1) * (cOut * 2 ^ d)) := by
  let badLt := (ltPairs N).filter fun p => ¬DisjointForwardCones c p.1 p.2
  let badGt := (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1).filter
    fun p => ¬DisjointForwardCones c p.1 p.2
  let badAll := Finset.univ.biUnion fun w : Fin N => (closedSiteBackwardCone c w).offDiag
  have hdisj : Disjoint badLt badGt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
  have hswap : badGt.card = badLt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [badGt, badLt, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, fun h => hp.2 h.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [badGt, badLt, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, fun h => hp.2 h.symm⟩
  have hsub : badLt ∪ badGt ⊆ badAll := by
    intro p hp
    have hne : p.1 ≠ p.2 ∧ ¬DisjointForwardCones c p.1 p.2 := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨hlt, hnd⟩ := Finset.mem_filter.mp h1
        exact ⟨ne_of_lt (Finset.mem_filter.mp hlt).2, hnd⟩
      · obtain ⟨hgt, hnd⟩ := Finset.mem_filter.mp h2
        exact ⟨ne_of_gt (Finset.mem_filter.mp hgt).2, hnd⟩
    unfold DisjointForwardCones at hne
    push Not at hne
    obtain ⟨hneq, w, hu, hv⟩ := hne
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w,
      Finset.mem_offDiag.mpr ⟨hu, hv, hneq⟩⟩
  have hbadAll : badAll.card ≤ N * ((cOut * 2 ^ d + 1) * (cOut * 2 ^ d)) := by
    calc badAll.card
        ≤ ∑ w : Fin N, ((closedSiteBackwardCone c w).offDiag).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : Fin N, (cOut * 2 ^ d + 1) * (cOut * 2 ^ d) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.offDiag_card]
          have hc := card_closedSiteBackwardCone_le c hr hd w
          have hsq : (closedSiteBackwardCone c w).card * (closedSiteBackwardCone c w).card -
              (closedSiteBackwardCone c w).card =
              (closedSiteBackwardCone c w).card * ((closedSiteBackwardCone c w).card - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          rw [hsq]
          exact Nat.mul_le_mul hc (Nat.sub_le_sub_right hc 1)
      _ = N * ((cOut * 2 ^ d + 1) * (cOut * 2 ^ d)) := by simp
  calc 2 * badLt.card
      = badLt.card + badGt.card := by rw [hswap, two_mul]
    _ = (badLt ∪ badGt).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ badAll.card := Finset.card_le_card hsub
    _ ≤ N * ((cOut * 2 ^ d + 1) * (cOut * 2 ^ d)) := hbadAll

/-- Lower bound on the number of strictly ordered pairs `u < v` with disjoint closed forward
light cones. -/
theorem two_mul_card_disjointLtPairs_ge
    (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d) :
    N * (N - 1) ≤
      2 * ((ltPairs N).filter fun p => DisjointForwardCones c p.1 p.2).card +
        N * ((cOut * 2 ^ d + 1) * (cOut * 2 ^ d)) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := ltPairs N)
    (p := fun p => DisjointForwardCones c p.1 p.2)
  have htot := two_mul_card_ltPairs N
  have hbad := two_mul_card_conflictingLtPairs_le c hr hd
  omega

/-- **Existence of causally separated sites**: whenever
`(cOut * 2 ^ d + 1) * (cOut * 2 ^ d) + 1 < N`, every depth-`d` fan-in-2 circuit on `N` sites
has a pair `u < v` whose closed forward light cones are disjoint. -/
theorem exists_disjoint_closedForwardCones
    (c : Cslib.Circuits.Circuit σ (N * cIn) (N * cOut)) {d : ℕ}
    (hr : c.FanInAtMost 2) (hd : c.depth ≤ d)
    (hN : (cOut * 2 ^ d + 1) * (cOut * 2 ^ d) + 1 < N) :
    ∃ u v : Fin N, u < v ∧ DisjointForwardCones c u v := by
  have hge := two_mul_card_disjointLtPairs_ge c hr hd
  have hpos : 0 < ((ltPairs N).filter fun p => DisjointForwardCones c p.1 p.2).card := by
    have hmul : N * ((cOut * 2 ^ d + 1) * (cOut * 2 ^ d)) < N * (N - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  obtain ⟨⟨u, v⟩, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hlt, hdisj⟩ := Finset.mem_filter.mp hp
  exact ⟨u, v, (Finset.mem_filter.mp hlt).2, hdisj⟩

end LightCones

/-! ### : Nonlocal parity games — GHZ (`≤ 3 / 4`) and Magic Square (`≤ 8 / 9`) -/

section NonlocalGames

/-- A three-bit input `x : Fin 3 → Bool` is valid for the three-player GHZ parity game when it has
even parity: `x 0 ⊕ x 1 ⊕ x 2 = false`. -/
@[expose] def ghzValid (x : Fin 3 → Bool) : Prop :=
  xor (xor (x 0) (x 1)) (x 2) = false

instance (x : Fin 3 → Bool) : Decidable (ghzValid x) := by
  unfold ghzValid; infer_instance

/-- Winning condition for the three-player GHZ parity game:
`y 0 ⊕ y 1 ⊕ y 2 = (x 0 ∨ x 1 ∨ x 2)`. -/
@[expose] def ghzWin (x y : Fin 3 → Bool) : Prop :=
  xor (xor (y 0) (y 1)) (y 2) = (x 0 || x 1 || x 2)

instance (x y : Fin 3 → Bool) : Decidable (ghzWin x y) := by
  unfold ghzWin; infer_instance

/-- The four valid input triples of the GHZ parity game. -/
@[expose] def ghzValidInputs : Finset (Fin 3 → Bool) :=
  Finset.univ.filter ghzValid

theorem card_ghzValidInputs : ghzValidInputs.card = 4 := by
  decide

/-- **Strict classical bound for the GHZ parity game**: no local deterministic strategy wins on
all four valid inputs; at most `3` of the `4` valid inputs are won. -/
theorem ghz_local_win_card_le (f : Fin 3 → Bool → Bool) :
    (ghzValidInputs.filter fun x => ghzWin x (fun p => f p (x p))).card ≤ 3 := by
  have hne : ghzValidInputs.filter (fun x => ghzWin x (fun p => f p (x p))) ≠ ghzValidInputs := by
    intro heq
    have hwin : ∀ x : Fin 3 → Bool, ghzValid x → ghzWin x (fun p => f p (x p)) := by
      intro x hx
      have hmem : x ∈ ghzValidInputs.filter (fun x => ghzWin x (fun p => f p (x p))) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      exact (Finset.mem_filter.mp hmem).2
    have h000 := hwin ![false, false, false] (by decide)
    have h011 := hwin ![false, true, true] (by decide)
    have h101 := hwin ![true, false, true] (by decide)
    have h110 := hwin ![true, true, false] (by decide)
    simp only [ghzWin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Bool.false_or, Bool.true_or, Bool.or_true] at h000 h011 h101 h110
    cases h0f : f 0 false <;> cases h0t : f 0 true <;>
      cases h1f : f 1 false <;> cases h1t : f 1 true <;>
      cases h2f : f 2 false <;> cases h2t : f 2 true <;>
      simp_all
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩)
  rw [card_ghzValidInputs] at hlt
  omega

/-- Every local deterministic strategy wins the GHZ parity game with probability at most `3 / 4`
under the uniform distribution over the four valid inputs. -/
theorem ghz_local_win_prob_le (f : Fin 3 → Bool → Bool) :
    ((ghzValidInputs.filter fun x => ghzWin x (fun p => f p (x p))).card : ℝ) /
      (ghzValidInputs.card : ℝ) ≤ 3 / 4 := by
  rw [card_ghzValidInputs]
  have h : ((ghzValidInputs.filter fun x => ghzWin x (fun p => f p (x p))).card : ℝ) ≤ 3 := by
    exact_mod_cast ghz_local_win_card_le f
  linarith

/-- Every randomized (shared-randomness) local strategy over a finite seed space `ι` wins the GHZ
parity game with probability at most `3 / 4`. -/
theorem ghz_randomized_local_win_prob_le {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : ι, w r = 1) (f : ι → Fin 3 → Bool → Bool) :
    ∑ r : ι, w r *
      (((ghzValidInputs.filter fun x => ghzWin x (fun p => f r p (x p))).card : ℝ) /
        (ghzValidInputs.card : ℝ)) ≤ 3 / 4 := by
  calc ∑ r : ι, w r *
        (((ghzValidInputs.filter fun x => ghzWin x (fun p => f r p (x p))).card : ℝ) /
          (ghzValidInputs.card : ℝ))
      ≤ ∑ r : ι, w r * (3 / 4) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (ghz_local_win_prob_le (f r)) (hw_nonneg r)
    _ = (∑ r : ι, w r) * (3 / 4) := (Finset.sum_mul _ _ _).symm
    _ = 3 / 4 := by rw [hw_sum, one_mul]

/-- **Tightness witness for GHZ**: there exists a local deterministic strategy winning `3` of the
`4` valid GHZ inputs. -/
theorem exists_ghz_local_win_three :
    ∃ f : Fin 3 → Bool → Bool,
      (ghzValidInputs.filter fun x => ghzWin x (fun p => f p (x p))).card = 3 := by
  refine ⟨fun p b => if p = 0 then b else false, ?_⟩
  decide

/-! #### Magic-Square nonlocal game and Pauli-frame invariance -/

/-- Winning condition for the two-player `3 × 3` Magic-Square game on row `r` and column `c`:
Alice's row `a` has even parity, Bob's column `b` has odd parity iff `c = 2`, and their outputs
agree at the intersection cell `(r, c)`. -/
@[expose] def magicSquareWin (r c : Fin 3) (a b : Fin 3 → Bool) : Prop :=
  xor (xor (a 0) (a 1)) (a 2) = false ∧
    xor (xor (b 0) (b 1)) (b 2) = decide (c = 2) ∧
    a c = b r

instance (r c : Fin 3) (a b : Fin 3 → Bool) : Decidable (magicSquareWin r c a b) := by
  unfold magicSquareWin; infer_instance

/-- **Strict classical bound for the Magic-Square game**: no local deterministic strategy wins on
all `9` row–column pairs; at most `8` of the `9` pairs are won. -/
theorem magicSquare_local_win_card_le (alice bob : Fin 3 → Fin 3 → Bool) :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p => magicSquareWin p.1 p.2 (alice p.1) (bob p.2)).card ≤ 8 := by
  have hne : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      magicSquareWin p.1 p.2 (alice p.1) (bob p.2)) ≠ Finset.univ := by
    intro heq
    have hwin : ∀ r c : Fin 3, magicSquareWin r c (alice r) (bob c) := by
      intro r c
      have hmem : (r, c) ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
          magicSquareWin p.1 p.2 (alice p.1) (bob p.2)) := by
        rw [heq]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
    have hr0 := (hwin 0 0).1
    have hr1 := (hwin 1 0).1
    have hr2 := (hwin 2 0).1
    have hc0 := (hwin 0 0).2.1
    have hc1 := (hwin 0 1).2.1
    have hc2 := (hwin 0 2).2.1
    have heq00 := (hwin 0 0).2.2
    have heq01 := (hwin 0 1).2.2
    have heq02 := (hwin 0 2).2.2
    have heq10 := (hwin 1 0).2.2
    have heq11 := (hwin 1 1).2.2
    have heq12 := (hwin 1 2).2.2
    have heq20 := (hwin 2 0).2.2
    have heq21 := (hwin 2 1).2.2
    have heq22 := (hwin 2 2).2.2
    rw [← heq00, ← heq10, ← heq20] at hc0
    rw [← heq01, ← heq11, ← heq21] at hc1
    rw [← heq02, ← heq12, ← heq22] at hc2
    have hrow : xor (xor (xor (xor (alice 0 0) (alice 0 1)) (alice 0 2))
        (xor (xor (alice 1 0) (alice 1 1)) (alice 1 2)))
        (xor (xor (alice 2 0) (alice 2 1)) (alice 2 2)) = false := by
      rw [hr0, hr1, hr2]; rfl
    have hcol : xor (xor (xor (xor (alice 0 0) (alice 1 0)) (alice 2 0))
        (xor (xor (alice 0 1) (alice 1 1)) (alice 2 1)))
        (xor (xor (alice 0 2) (alice 1 2)) (alice 2 2)) = true := by
      rw [hc0, hc1, hc2]; decide
    have hcomm : xor (xor (xor (xor (alice 0 0) (alice 0 1)) (alice 0 2))
        (xor (xor (alice 1 0) (alice 1 1)) (alice 1 2)))
        (xor (xor (alice 2 0) (alice 2 1)) (alice 2 2)) =
      xor (xor (xor (xor (alice 0 0) (alice 1 0)) (alice 2 0))
        (xor (xor (alice 0 1) (alice 1 1)) (alice 2 1)))
        (xor (xor (alice 0 2) (alice 1 2)) (alice 2 2)) := by
      cases alice 0 0 <;> cases alice 0 1 <;> cases alice 0 2 <;>
        cases alice 1 0 <;> cases alice 1 1 <;> cases alice 1 2 <;>
        cases alice 2 0 <;> cases alice 2 1 <;> cases alice 2 2 <;> rfl
    rw [hcomm, hcol] at hrow
    exact Bool.noConfusion hrow
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩)
  have hcard : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  rw [hcard] at hlt
  omega

/-- Every local deterministic strategy wins the Magic-Square game with probability at most `8 / 9`
under the uniform distribution over the `9` row–column pairs. -/
theorem magicSquare_local_win_prob_le (alice bob : Fin 3 → Fin 3 → Bool) :
    (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p => magicSquareWin p.1 p.2 (alice p.1) (bob p.2)).card : ℝ) / 9 ≤ 8 / 9 := by
  have h : (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p => magicSquareWin p.1 p.2 (alice p.1) (bob p.2)).card : ℝ) ≤ 8 := by
    exact_mod_cast magicSquare_local_win_card_le alice bob
  linarith

/-- **Tightness witness for Magic Square**: there exists a local deterministic strategy winning
`8` of the `9` row–column pairs. -/
theorem exists_magicSquare_local_win_eight :
    ∃ alice bob : Fin 3 → Fin 3 → Bool,
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
        fun p => magicSquareWin p.1 p.2 (alice p.1) (bob p.2)).card = 8 := by
  refine ⟨fun _ _ => false, fun c r => decide (c = 2 ∧ r = 2), ?_⟩
  decide

/-- A two-qubit Pauli frame `(X^{x1} Z^{z1}) ⊗ (X^{x2} Z^{z2})` accumulated by Bell-basis
entanglement swapping along two parallel Bell-pair tracks. -/
@[ext]
structure PauliFrame where
  /-- Phase-flip (`Z`) syndrome on track 1. -/
  z1 : Bool
  /-- Bit-flip (`X`) syndrome on track 1. -/
  x1 : Bool
  /-- Phase-flip (`Z`) syndrome on track 2. -/
  z2 : Bool
  /-- Bit-flip (`X`) syndrome on track 2. -/
  x2 : Bool
  deriving DecidableEq

namespace PauliFrame

/-- The trivial Pauli frame (all zero bits). -/
@[expose] def zero : PauliFrame := ⟨false, false, false, false⟩

/-- Componentwise XOR composition of two Pauli frames. -/
@[expose] def xor (F G : PauliFrame) : PauliFrame :=
  ⟨Bool.xor F.z1 G.z1, Bool.xor F.x1 G.x1, Bool.xor F.z2 G.z2, Bool.xor F.x2 G.x2⟩

instance : Zero PauliFrame := ⟨PauliFrame.zero⟩

instance : Add PauliFrame := ⟨PauliFrame.xor⟩

theorem add_def (F G : PauliFrame) : F + G = F.xor G := rfl

theorem zero_def : (0 : PauliFrame) = PauliFrame.zero := rfl

instance : AddCommMonoid PauliFrame where
  add_assoc a b c := by
    cases a; cases b; cases c
    simp only [add_def, PauliFrame.xor, Bool.xor_assoc]
  zero_add a := by
    cases a
    simp only [add_def, zero_def, PauliFrame.xor, PauliFrame.zero, Bool.false_xor]
  add_zero a := by
    cases a
    simp only [add_def, zero_def, PauliFrame.xor, PauliFrame.zero, Bool.xor_false]
  add_comm a b := by
    cases a; cases b
    simp only [add_def, PauliFrame.xor, Bool.xor_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

@[simp] theorem add_z1 (F G : PauliFrame) : (F + G).z1 = Bool.xor F.z1 G.z1 := rfl
@[simp] theorem add_x1 (F G : PauliFrame) : (F + G).x1 = Bool.xor F.x1 G.x1 := rfl
@[simp] theorem add_z2 (F G : PauliFrame) : (F + G).z2 = Bool.xor F.z2 G.z2 := rfl
@[simp] theorem add_x2 (F G : PauliFrame) : (F + G).x2 = Bool.xor F.x2 G.x2 := rfl
@[simp] theorem zero_z1 : (0 : PauliFrame).z1 = false := rfl
@[simp] theorem zero_x1 : (0 : PauliFrame).x1 = false := rfl
@[simp] theorem zero_z2 : (0 : PauliFrame).z2 = false := rfl
@[simp] theorem zero_x2 : (0 : PauliFrame).x2 = false := rfl

end PauliFrame

/-- The sign-flip bit induced by a two-qubit Pauli frame `F = (X^{x1} Z^{z1}) ⊗ (X^{x2} Z^{z2})`
on cell `(r, c)` of the `3 × 3` Magic-Square Pauli table:
* Row 0 (`X⊗I`, `I⊗X`, `X⊗X`): `z1`, `z2`, `z1 ⊕ z2`.
* Row 1 (`I⊗Z`, `Z⊗I`, `Z⊗Z`): `x2`, `x1`, `x1 ⊕ x2`.
* Row 2 (`X⊗Z`, `Z⊗X`, `Y⊗Y`): `z1 ⊕ x2`, `x1 ⊕ z2`, `(z1 ⊕ x1) ⊕ (z2 ⊕ x2)`. -/
@[expose] def magicSquareFrameSign (r c : Fin 3) (F : PauliFrame) : Bool :=
  match r, c with
  | 0, 0 => F.z1
  | 0, 1 => F.z2
  | 0, 2 => xor F.z1 F.z2
  | 1, 0 => F.x2
  | 1, 1 => F.x1
  | 1, 2 => xor F.x1 F.x2
  | 2, 0 => xor F.z1 F.x2
  | 2, 1 => xor F.x1 F.z2
  | 2, 2 => xor (xor F.z1 F.x1) (xor F.z2 F.x2)

/-- The Magic-Square Pauli-frame sign is additive under frame composition. -/
theorem magicSquareFrameSign_add (r c : Fin 3) (F G : PauliFrame) :
    magicSquareFrameSign r c (F + G) =
      xor (magicSquareFrameSign r c F) (magicSquareFrameSign r c G) := by
  fin_cases r <;> fin_cases c <;>
    simp [magicSquareFrameSign, Bool.xor_comm, Bool.xor_left_comm]

/-- Every row of the Magic-Square Pauli-frame sign table has identically zero XOR parity. -/
theorem magicSquareFrameSign_row_parity (r : Fin 3) (F : PauliFrame) :
    xor (xor (magicSquareFrameSign r 0 F) (magicSquareFrameSign r 1 F))
      (magicSquareFrameSign r 2 F) = false := by
  cases F with | mk z1 x1 z2 x2 =>
  fin_cases r <;> cases z1 <;> cases x1 <;> cases z2 <;> cases x2 <;> rfl

/-- Every column of the Magic-Square Pauli-frame sign table has identically zero XOR parity. -/
theorem magicSquareFrameSign_col_parity (c : Fin 3) (F : PauliFrame) :
    xor (xor (magicSquareFrameSign 0 c F) (magicSquareFrameSign 1 c F))
      (magicSquareFrameSign 2 c F) = false := by
  cases F with | mk z1 x1 z2 x2 =>
  fin_cases c <;> cases z1 <;> cases x1 <;> cases z2 <;> cases x2 <;> rfl

/-- Frame-shifted Magic-Square winning condition with Pauli frame `F`. -/
@[expose] def magicSquareWinWithFrame (r c : Fin 3) (F : PauliFrame)
    (a b : Fin 3 → Bool) : Prop :=
  xor (xor (a 0) (a 1)) (a 2) = false ∧
    xor (xor (b 0) (b 1)) (b 2) = decide (c = 2) ∧
    xor (a c) (b r) = magicSquareFrameSign r c F

instance (r c : Fin 3) (F : PauliFrame) (a b : Fin 3 → Bool) :
    Decidable (magicSquareWinWithFrame r c F a b) := by
  unfold magicSquareWinWithFrame; infer_instance

/-- **Factorized Pauli-frame absorption**: if the Pauli frame splits additively as
`frameA r + frameB c`, then local strategies `(alice, bob)` still win at most `8` of the `9`
Magic-Square pairs, because `frameA r` absorbs into Alice's row and `frameB c` absorbs into Bob's
column while preserving all row and column parities. -/
theorem magicSquare_frameShifted_win_card_le
    (alice bob : Fin 3 → Fin 3 → Bool) (frameA frameB : Fin 3 → PauliFrame) :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
      magicSquareWinWithFrame p.1 p.2 (frameA p.1 + frameB p.2) (alice p.1) (bob p.2)).card ≤
      8 := by
  let alice' : Fin 3 → Fin 3 → Bool := fun r c =>
    xor (alice r c) (magicSquareFrameSign r c (frameA r))
  let bob' : Fin 3 → Fin 3 → Bool := fun c r =>
    xor (bob c r) (magicSquareFrameSign r c (frameB c))
  refine (Finset.card_le_card ?_).trans (magicSquare_local_win_card_le alice' bob')
  intro ⟨r, c⟩ hp
  obtain ⟨ha, hb, hab⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · have hfp := magicSquareFrameSign_row_parity r (frameA r)
    dsimp only [alice']
    cases h0 : alice r 0 <;> cases h1 : alice r 1 <;> cases h2 : alice r 2 <;>
      cases s0 : magicSquareFrameSign r 0 (frameA r) <;>
      cases s1 : magicSquareFrameSign r 1 (frameA r) <;>
      cases s2 : magicSquareFrameSign r 2 (frameA r) <;> simp_all
  · have hfp := magicSquareFrameSign_col_parity c (frameB c)
    dsimp only [bob']
    cases h0 : bob c 0 <;> cases h1 : bob c 1 <;> cases h2 : bob c 2 <;>
      cases s0 : magicSquareFrameSign 0 c (frameB c) <;>
      cases s1 : magicSquareFrameSign 1 c (frameB c) <;>
      cases s2 : magicSquareFrameSign 2 c (frameB c) <;> simp_all
  · rw [magicSquareFrameSign_add] at hab
    dsimp only [alice', bob']
    cases h1 : alice r c <;> cases h2 : bob c r <;>
      cases s1 : magicSquareFrameSign r c (frameA r) <;>
      cases s2 : magicSquareFrameSign r c (frameB c) <;> simp_all

end NonlocalGames

/-! ### : Layered constant-depth quantum circuits (`QNC⁰`) -/

section LayeredQuantum

/-- A single parallel layer of placed quantum gates on `n` qubits acting on pairwise disjoint
qubit subsets. -/
structure QuantumLayer (n : ℕ) where
  /-- The placed gates executed in parallel in this layer. -/
  gates : List (Cslib.Quantum.PlacedGate n)
  /-- Distinct gates in the layer act on pairwise disjoint wire ranges. -/
  disjoint : gates.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j

/-- Every gate in a layer acts on at most `r` qubits. -/
@[expose] def QuantumLayer.MaxArity {n : ℕ} (r : ℕ) (L : QuantumLayer n) : Prop :=
  ∀ g ∈ L.gates, g.arity ≤ r

/-- A layered quantum circuit on `n` qubits: a list of parallel gate layers applied in order. -/
structure LayeredQuantumCircuit (n : ℕ) where
  /-- The parallel gate layers, applied from first to last. -/
  layers : List (QuantumLayer n)

/-- The depth of a layered quantum circuit is its number of parallel layers. -/
@[expose] def LayeredQuantumCircuit.depth {n : ℕ} (C : LayeredQuantumCircuit n) : ℕ :=
  C.layers.length

/-- Flattening a layered quantum circuit into a `Cslib.Quantum.Circuit n`. -/
@[expose] def LayeredQuantumCircuit.toCircuit {n : ℕ} (C : LayeredQuantumCircuit n) :
    Cslib.Quantum.Circuit n :=
  C.layers.flatMap QuantumLayer.gates

/-- Every gate in every layer of a layered quantum circuit acts on at most `r` qubits. -/
@[expose] def LayeredQuantumCircuit.MaxArity {n : ℕ} (r : ℕ) (C : LayeredQuantumCircuit n) : Prop :=
  ∀ L ∈ C.layers, L.MaxArity r

/-- Sequential composition of two layered quantum circuits. -/
@[expose] def LayeredQuantumCircuit.append {n : ℕ} (C D : LayeredQuantumCircuit n) :
    LayeredQuantumCircuit n :=
  ⟨C.layers ++ D.layers⟩

@[simp] theorem LayeredQuantumCircuit.depth_append {n : ℕ} (C D : LayeredQuantumCircuit n) :
    (C.append D).depth = C.depth + D.depth :=
  List.length_append

@[simp] theorem LayeredQuantumCircuit.toCircuit_append {n : ℕ} (C D : LayeredQuantumCircuit n) :
    (C.append D).toCircuit = C.toCircuit ++ D.toCircuit :=
  List.flatMap_append

theorem LayeredQuantumCircuit.maxArity_append {n r : ℕ} {C D : LayeredQuantumCircuit n}
    (hC : C.MaxArity r) (hD : D.MaxArity r) : (C.append D).MaxArity r := by
  intro L hL
  rcases List.mem_append.mp hL with h | h
  · exact hC L h
  · exact hD L h

/-- A single-qubit wire embedding `0 ↦ a`. -/
@[expose] def wireEmb1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wireEmb1_apply {n : ℕ} (a : Fin n) (i : Fin 1) : wireEmb1 a i = a := rfl

/-- A two-qubit wire embedding `0 ↦ a`, `1 ↦ b` for distinct wires `a ≠ b`. -/
@[expose] def wireEmb2 {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩

@[simp] theorem wireEmb2_apply_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    wireEmb2 hab 0 = a := rfl

@[simp] theorem wireEmb2_apply_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    wireEmb2 hab 1 = b := rfl

/-- Place a single-qubit gate `U` on wire `a`. -/
@[expose] def place1 {n : ℕ} (U : Cslib.Quantum.Gate 1) (a : Fin n) :
    Cslib.Quantum.PlacedGate n :=
  ⟨1, U, wireEmb1 a⟩

/-- Place a two-qubit gate `U` on distinct wires `a` (first) and `b` (second). -/
@[expose] def place2 {n : ℕ} (U : Cslib.Quantum.Gate 2) {a b : Fin n} (hab : a ≠ b) :
    Cslib.Quantum.PlacedGate n :=
  ⟨2, U, wireEmb2 hab⟩

/-- A diagonal single-qubit phase gate `diag(1, ζ)` for any unit-modulus complex phase `ζ`. -/
noncomputable def phaseGate (ζ : ℂ) (hζ : ζ * star ζ = 1) : Cslib.Quantum.Gate 1 :=
  ⟨Matrix.of fun y x => if y 0 = x 0 then (if x 0 then ζ else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then ζ else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then ζ else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then ζ else 1) else 0) *
            star (if x 0 = b then (if b then ζ else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0
    · simp
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero]
      exact hζ⟩

@[simp] theorem phaseGate_apply (ζ : ℂ) (hζ : ζ * star ζ = 1) (y x : Fin 1 → Bool) :
    (phaseGate ζ hζ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then ζ else 1) else 0 := by
  rfl

/-- Single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def phaseS : Cslib.Quantum.Gate 1 :=
  phaseGate Complex.I (by simp)

/-- Single-qubit inverse phase gate `S† = diag(1, -i)`. -/
noncomputable def phaseSDag : Cslib.Quantum.Gate 1 :=
  phaseGate (-Complex.I) (by simp)

/-- Two-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)`. -/
noncomputable def gateCZ : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.controlled Cslib.Quantum.Gate.pauliZ

/-- Two-qubit controlled-`S` gate. -/
noncomputable def gateControlledS : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.controlled phaseS

/-- Two-qubit controlled-`S†` gate. -/
noncomputable def gateControlledSDag : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.controlled phaseSDag

/-- Two-qubit controlled-Hadamard gate `CH`. -/
noncomputable def gateControlledH : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.controlled Cslib.Quantum.Gate.hadamard

private theorem not_exists_wireEmb1_iff {n : ℕ} (a j : Fin n) :
    (¬∃ i : Fin 1, wireEmb1 a i = j) ↔ j ≠ a := by
  constructor
  · intro h hja; exact h ⟨0, hja.symm⟩
  · rintro h ⟨i, hi⟩; exact h hi.symm

private theorem not_exists_wireEmb2_iff {n : ℕ} {a b : Fin n} (hab : a ≠ b) (j : Fin n) :
    (¬∃ i : Fin 2, wireEmb2 hab i = j) ↔ j ≠ a ∧ j ≠ b := by
  constructor
  · intro h
    exact ⟨fun hj => h ⟨0, hj.symm⟩, fun hj => h ⟨1, hj.symm⟩⟩
  · rintro ⟨ha, hb⟩ ⟨i, hi⟩
    fin_cases i
    · exact ha hi.symm
    · exact hb hi.symm

/-- Action of a placed Hadamard gate on a computational basis state `|x⟩`. -/
theorem eval_place1_hadamard_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (place1 Cslib.Quantum.Gate.hadamard a).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x a false) +
          (if x a then (-1 : ℂ) else 1) • ket (Function.update x a true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wireEmb1 a i = j) → y j = x j then
      (Cslib.Quantum.Gate.hadamard : Matrix _ _ ℂ) (y ∘ wireEmb1 a) (x ∘ wireEmb1 a) else 0) = _
  simp_rw [not_exists_wireEmb1_iff]
  simp only [Cslib.Quantum.Gate.hadamard_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket_apply, smul_eq_mul]
  change (if ∀ j : Fin n, j ≠ a → y j = x j then
      (if y a && x a then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) else 0) = _
  by_cases hrest : ∀ j : Fin n, j ≠ a → y j = x j
  · rw [ite_eq_left hrest]
    have hyf : (y = Function.update x a false) ↔ y a = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro ha; funext j; by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [Function.update_of_ne hja, hrest j hja]
    have hyt : (y = Function.update x a true) ↔ y a = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro ha; funext j; by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [Function.update_of_ne hja, hrest j hja]
    rw [if_congr hyf rfl rfl, if_congr hyt rfl rfl]
    cases y a <;> cases x a <;> simp
  · rw [ite_eq_right hrest]
    have hnf : y ≠ Function.update x a false := fun h =>
      hrest fun j hj => by rw [h, Function.update_of_ne hj]
    have hnt : y ≠ Function.update x a true := fun h =>
      hrest fun j hj => by rw [h, Function.update_of_ne hj]
    simp [hnf, hnt]

/-- Action of a placed Hadamard gate on an arbitrary state `ψ` at amplitude `y`. -/
theorem eval_place1_hadamard_apply {n : ℕ} (a : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((place1 Cslib.Quantum.Gate.hadamard a).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y a false) +
          (if y a then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y a true)) := by
  have h1 := congrArg (fun φ : Qubits n => φ.ofLp y)
    (congrArg (place1 Cslib.Quantum.Gate.hadamard a).eval (sum_smul_ket ψ).symm)
  rw [map_sum] at h1
  simp only [map_smul, eval_place1_hadamard_ket, WithLp.ofLp_sum, WithLp.ofLp_smul,
    WithLp.ofLp_add, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul] at h1
  rw [h1]
  have hne_ft : Function.update y a false ≠ Function.update y a true := fun h => by
    have := congrFun h a; simp at this
  have hterm (x : Fin n → Bool) :
      ψ.ofLp x * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if y = Function.update x a false then (1 : ℂ) else 0) +
          (if x a then -1 else 1) * (if y = Function.update x a true then 1 else 0))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if x = Function.update y a false then ψ.ofLp x else 0) +
          (if x = Function.update y a true then (if y a then -1 else 1) * ψ.ofLp x else 0)) := by
    have heq_f : (y = Function.update x a false) ↔
        (y a = false ∧ (x = Function.update y a false ∨ x = Function.update y a true)) := by
      constructor
      · intro hy
        refine ⟨by rw [hy, Function.update_self], ?_⟩
        cases hxa : x a
        · left; funext j; by_cases hja : j = a
          · subst hja; simp [hxa]
          · rw [Function.update_of_ne hja, hy, Function.update_of_ne hja]
        · right; funext j; by_cases hja : j = a
          · subst hja; simp [hxa]
          · rw [Function.update_of_ne hja, hy, Function.update_of_ne hja]
      · rintro ⟨hya, hx | hx⟩
        · funext j; by_cases hja : j = a
          · subst hja; simp [hya]
          · rw [Function.update_of_ne hja, hx, Function.update_of_ne hja]
        · funext j; by_cases hja : j = a
          · subst hja; simp [hya]
          · rw [Function.update_of_ne hja, hx, Function.update_of_ne hja]
    have heq_t : (y = Function.update x a true) ↔
        (y a = true ∧ (x = Function.update y a false ∨ x = Function.update y a true)) := by
      constructor
      · intro hy
        refine ⟨by rw [hy, Function.update_self], ?_⟩
        cases hxa : x a
        · left; funext j; by_cases hja : j = a
          · subst hja; simp [hxa]
          · rw [Function.update_of_ne hja, hy, Function.update_of_ne hja]
        · right; funext j; by_cases hja : j = a
          · subst hja; simp [hxa]
          · rw [Function.update_of_ne hja, hy, Function.update_of_ne hja]
      · rintro ⟨hya, hx | hx⟩
        · funext j; by_cases hja : j = a
          · subst hja; simp [hya]
          · rw [Function.update_of_ne hja, hx, Function.update_of_ne hja]
        · funext j; by_cases hja : j = a
          · subst hja; simp [hya]
          · rw [Function.update_of_ne hja, hx, Function.update_of_ne hja]
    by_cases hxf : x = Function.update y a false
    · subst hxf
      rw [if_congr heq_f rfl rfl, if_congr heq_t rfl rfl]
      simp only [hne_ft, true_or, and_true, ↓reduceIte, Function.update_self, Bool.false_eq_true,
        one_mul, add_zero]
      cases y a <;> simp [mul_comm]
    · by_cases hxt : x = Function.update y a true
      · subst hxt
        rw [if_congr heq_f rfl rfl, if_congr heq_t rfl rfl]
        simp only [hne_ft.symm, or_true, and_true, ↓reduceIte, Function.update_self, zero_add]
        cases y a <;> simp <;> ring
      · rw [if_congr heq_f rfl rfl, if_congr heq_t rfl rfl]
        simp [hxf, hxt]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp

/-- Action of a placed diagonal phase gate on a computational basis state `|x⟩`. -/
theorem eval_place1_phaseGate_ket {n : ℕ} (ζ : ℂ) (hζ : ζ * star ζ = 1) (a : Fin n)
    (x : Fin n → Bool) :
    (place1 (phaseGate ζ hζ) a).eval (ket x) = (if x a then ζ else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wireEmb1 a i = j) → y j = x j then
      (phaseGate ζ hζ : Matrix _ _ ℂ) (y ∘ wireEmb1 a) (x ∘ wireEmb1 a) else 0) = _
  simp_rw [not_exists_wireEmb1_iff]
  simp only [phaseGate_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  change (if ∀ j : Fin n, j ≠ a → y j = x j then
      if y a = x a then (if x a then ζ else 1) else 0 else 0) = _
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (fun _ _ => rfl)]
    simp
  · have hcond : ¬((∀ j, j ≠ a → y j = x j) ∧ y a = x a) := fun ⟨h1, h2⟩ =>
      hyx (funext fun j => if hja : j = a then hja ▸ h2 else h1 j hja)
    rw [ite_eq_right hyx, mul_zero]
    by_cases h1 : ∀ j, j ≠ a → y j = x j
    · by_cases h2 : y a = x a
      · exact absurd ⟨h1, h2⟩ hcond
      · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- Action of a placed diagonal phase gate on an arbitrary state `ψ`. -/
theorem eval_place1_phaseGate_apply {n : ℕ} (ζ : ℂ) (hζ : ζ * star ζ = 1) (a : Fin n)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((place1 (phaseGate ζ hζ) a).eval ψ).ofLp y = (if y a then ζ else 1) * ψ.ofLp y := by
  have h1 := congrArg (fun φ : Qubits n => φ.ofLp y)
    (congrArg (place1 (phaseGate ζ hζ) a).eval (sum_smul_ket ψ).symm)
  rw [map_sum] at h1
  simp only [map_smul, eval_place1_phaseGate_ket, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, ket_apply, smul_eq_mul] at h1
  rw [h1, Finset.sum_eq_single y]
  · simp [mul_comm]
  · intro x _ hxy; simp [Ne.symm hxy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of a placed `Z` gate on a computational basis state `|x⟩`. -/
theorem eval_place1_pauliZ_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (place1 Cslib.Quantum.Gate.pauliZ a).eval (ket x) = (if x a then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wireEmb1 a i = j) → y j = x j then
      (Cslib.Quantum.Gate.pauliZ : Matrix _ _ ℂ) (y ∘ wireEmb1 a) (x ∘ wireEmb1 a) else 0) = _
  simp_rw [not_exists_wireEmb1_iff]
  simp only [Cslib.Quantum.Gate.pauliZ_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  change (if ∀ j : Fin n, j ≠ a → y j = x j then
      if y a = x a then (if y a then (-1 : ℂ) else 1) else 0 else 0) = _
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (fun _ _ => rfl)]
    simp
  · have hcond : ¬((∀ j, j ≠ a → y j = x j) ∧ y a = x a) := fun ⟨h1, h2⟩ =>
      hyx (funext fun j => if hja : j = a then hja ▸ h2 else h1 j hja)
    rw [ite_eq_right hyx, mul_zero]
    by_cases h1 : ∀ j, j ≠ a → y j = x j
    · by_cases h2 : y a = x a
      · exact absurd ⟨h1, h2⟩ hcond
      · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- Action of a placed `CNOT` gate (control `a`, target `b`) on a basis state `|x⟩`. -/
theorem eval_place2_cnot_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (place2 Cslib.Quantum.Gate.cnot hab).eval (ket x) =
      ket (Function.update x b (xor (x b) (x a))) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, wireEmb2 hab i = j) → y j = x j then
      (Cslib.Quantum.Gate.cnot : Matrix _ _ ℂ) (y ∘ wireEmb2 hab) (x ∘ wireEmb2 hab) else 0) = _
  simp_rw [not_exists_wireEmb2_iff]
  simp only [ket_apply, Cslib.Quantum.Gate.cnot,
    Cslib.Quantum.Gate.ofInvolutive, Cslib.Quantum.Gate.ofPerm_apply]
  have hiff : ((∀ j, j ≠ a ∧ j ≠ b → y j = x j) ∧
      y ∘ wireEmb2 hab =
        Function.update (x ∘ wireEmb2 hab) 1
          (xor ((x ∘ wireEmb2 hab) 1) ((x ∘ wireEmb2 hab) 0))) ↔
      y = Function.update x b (xor (x b) (x a)) := by
    constructor
    · rintro ⟨hrest, hpair⟩
      funext j
      by_cases hjb : j = b
      · subst hjb
        have h1 := congrFun hpair 1
        simpa [Function.update] using h1
      · by_cases hja : j = a
        · subst hja
          have h0 := congrFun hpair 0
          simpa [Function.update, hjb] using h0
        · rw [Function.update_of_ne hjb]
          exact hrest j ⟨hja, hjb⟩
    · intro hy
      subst hy
      refine ⟨fun j ⟨_, hjb⟩ => Function.update_of_ne hjb _ _, ?_⟩
      funext i
      fin_cases i
      · simp [Function.update, hab]
      · simp [Function.update]
  by_cases h1 : ∀ j, j ≠ a ∧ j ≠ b → y j = x j
  · rw [ite_eq_left h1]
    refine if_congr ?_ rfl rfl
    change (y ∘ wireEmb2 hab =
      Function.update (x ∘ wireEmb2 hab) 1
        (xor ((x ∘ wireEmb2 hab) 1) ((x ∘ wireEmb2 hab) 0))) ↔ _
    exact ⟨fun h2 => hiff.mp ⟨h1, h2⟩, fun hy => (hiff.mpr hy).2⟩
  · rw [ite_eq_right h1]
    exact (ite_eq_right_iff.mpr fun hy => absurd (hiff.mpr hy).1 h1).symm

/-- Action of a placed `CNOT` gate on an arbitrary state `ψ`. -/
theorem eval_place2_cnot_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((place2 Cslib.Quantum.Gate.cnot hab).eval ψ).ofLp y =
      ψ.ofLp (Function.update y b (xor (y b) (y a))) := by
  refine PlacedGate.eval_apply_of_involutive _ ?_ (eval_place2_cnot_ket hab) ψ y
  intro x
  funext j
  dsimp only
  by_cases hjb : j = b
  · subst hjb
    rw [Function.update_self, Function.update_self, Function.update_of_ne hab]
    simp
  · rw [Function.update_of_ne hjb, Function.update_of_ne hjb]

/-- Action of a placed controlled single-qubit gate `controlled V` on `|x⟩`: identity when `x a =
false`, and `place1 V b` when `x a = true`. -/
theorem eval_place2_controlled_ket {n : ℕ} (V : Cslib.Quantum.Gate 1) {a b : Fin n}
    (hab : a ≠ b) (x : Fin n → Bool) :
    (place2 (Cslib.Quantum.Gate.controlled V) hab).eval (ket x) =
      if x a then (place1 V b).eval (ket x) else ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, wireEmb2 hab i = j) → y j = x j then
      (Cslib.Quantum.Gate.controlled V : Matrix _ _ ℂ)
        (y ∘ wireEmb2 hab) (x ∘ wireEmb2 hab) else 0) = _
  simp_rw [not_exists_wireEmb2_iff]
  simp only [Cslib.Quantum.Gate.controlled_apply, Function.comp_apply,
    wireEmb2_apply_zero, wireEmb2_apply_one]
  by_cases hxa : x a = true
  · simp only [hxa, ↓reduceIte]
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    change _ = if ∀ j, (¬∃ i : Fin 1, wireEmb1 b i = j) → y j = x j then
      (V : Matrix _ _ ℂ) (y ∘ wireEmb1 b) (x ∘ wireEmb1 b) else 0
    simp_rw [not_exists_wireEmb1_iff]
    have hiff : ((∀ j, j ≠ a ∧ j ≠ b → y j = x j) ∧ y a = true) ↔ ∀ j, j ≠ b → y j = x j := by
      constructor
      · rintro ⟨h1, h2⟩ j hjb
        by_cases hja : j = a
        · subst hja; rw [h2, hxa]
        · exact h1 j ⟨hja, hjb⟩
      · intro h
        exact ⟨fun j ⟨_, hjb⟩ => h j hjb, by rw [h a hab, hxa]⟩
    have hV : (fun _ : Fin 1 => y b) = y ∘ wireEmb1 b := rfl
    have hVx : (fun _ : Fin 1 => x b) = x ∘ wireEmb1 b := rfl
    rw [hV, hVx]
    by_cases h1 : ∀ j, j ≠ a ∧ j ≠ b → y j = x j
    · rw [ite_eq_left h1]
      refine if_congr ?_ rfl rfl
      exact ⟨fun h2 => hiff.mp ⟨h1, h2⟩, fun h3 => (hiff.mpr h3).2⟩
    · rw [ite_eq_right h1]
      exact (ite_eq_right_iff.mpr fun h3 => absurd (hiff.mpr h3).1 h1).symm
  · simp only [Bool.not_eq_true] at hxa
    simp only [hxa, Bool.false_eq_true, ↓reduceIte, ket_apply]
    have hiff : ((∀ j, j ≠ a ∧ j ≠ b → y j = x j) ∧ y a = false ∧ y b = x b) ↔ y = x := by
      constructor
      · rintro ⟨h1, ha, hb⟩
        funext j
        by_cases hja : j = a
        · subst hja; rw [ha, hxa]
        · by_cases hjb : j = b
          · subst hjb; exact hb
          · exact h1 j ⟨hja, hjb⟩
      · intro h; subst h; exact ⟨fun _ _ => rfl, hxa, rfl⟩
    by_cases h1 : ∀ j, j ≠ a ∧ j ≠ b → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y a = false
      · rw [ite_eq_left h2]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h3 => hiff.mp ⟨h1, h2, h3⟩, fun h4 => (hiff.mpr h4).2.2⟩
      · rw [ite_eq_right h2]
        exact (ite_eq_right_iff.mpr fun h4 => absurd (hiff.mpr h4).2.1 h2).symm
    · rw [ite_eq_right h1]
      exact (ite_eq_right_iff.mpr fun h4 => absurd (hiff.mpr h4).1 h1).symm

theorem eval_place2_controlled_phaseGate_ket {n : ℕ} (ζ : ℂ) (hζ : ζ * star ζ = 1)
    {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (place2 (Cslib.Quantum.Gate.controlled (phaseGate ζ hζ)) hab).eval (ket x) =
      (if x a && x b then ζ else 1) • ket x := by
  rw [eval_place2_controlled_ket]
  cases hxa : x a
  · simp
  · simp [eval_place1_phaseGate_ket]

theorem eval_place2_controlled_phaseGate_apply {n : ℕ} (ζ : ℂ) (hζ : ζ * star ζ = 1)
    {a b : Fin n} (hab : a ≠ b) (ψ : Qubits n) (y : Fin n → Bool) :
    ((place2 (Cslib.Quantum.Gate.controlled (phaseGate ζ hζ)) hab).eval ψ).ofLp y =
      (if y a && y b then ζ else 1) * ψ.ofLp y := by
  have h1 := congrArg (fun φ : Qubits n => φ.ofLp y)
    (congrArg (place2 (Cslib.Quantum.Gate.controlled (phaseGate ζ hζ)) hab).eval
      (sum_smul_ket ψ).symm)
  rw [map_sum] at h1
  simp only [map_smul, eval_place2_controlled_phaseGate_ket, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, ket_apply, smul_eq_mul] at h1
  rw [h1, Finset.sum_eq_single y]
  · simp [mul_comm]
  · intro x _ hxy; simp [Ne.symm hxy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem eval_place2_cz_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (place2 gateCZ hab).eval (ket x) = (if x a && x b then (-1 : ℂ) else 1) • ket x := by
  rw [gateCZ, eval_place2_controlled_ket]
  cases hxa : x a
  · simp
  · simp [eval_place1_pauliZ_ket]

theorem eval_place2_cz_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((place2 gateCZ hab).eval ψ).ofLp y = (if y a && y b then (-1 : ℂ) else 1) * ψ.ofLp y := by
  have h1 := congrArg (fun φ : Qubits n => φ.ofLp y)
    (congrArg (place2 gateCZ hab).eval (sum_smul_ket ψ).symm)
  rw [map_sum] at h1
  simp only [map_smul, eval_place2_cz_ket, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, ket_apply, smul_eq_mul] at h1
  rw [h1, Finset.sum_eq_single y]
  · simp [mul_comm]
  · intro x _ hxy; simp [Ne.symm hxy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! #### Exact 2-qubit decompositions of `CCZ` (5 gates) and `Toffoli` (7 gates) -/

/-- Exact 5-gate decomposition of `CCZ(a, b, c)` using only two-qubit gates (`C-S`, `CNOT`,
`C-S†`, `CNOT`, `C-S`). -/
noncomputable def cczGates {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Cslib.Quantum.Circuit n :=
  [ place2 gateControlledS hbc,
    place2 Cslib.Quantum.Gate.cnot hab,
    place2 gateControlledSDag hbc,
    place2 Cslib.Quantum.Gate.cnot hab,
    place2 gateControlledS hac ]

/-- `cczGates` acts as `diag(1, ..., 1, -1)` on the triple `(a, b, c)`: multiplying `|x⟩` by
`-1` iff `x a = x b = x c = true`. -/
theorem eval_cczGates_ket {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval (cczGates hab hac hbc) (ket x) =
      (if x a && x b && x c then (-1 : ℂ) else 1) • ket x := by
  simp only [cczGates, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
    gateControlledS, gateControlledSDag, phaseS, phaseSDag,
    eval_place2_controlled_phaseGate_ket, map_smul, eval_place2_cnot_ket,
    Function.update_self, Function.update_of_ne hab, Function.update_of_ne hbc.symm, smul_smul]
  have hupd : Function.update (Function.update x b (xor (x b) (x a))) b
      (xor (xor (x b) (x a)) (x a)) = x := by
    funext j
    by_cases hjb : j = b
    · subst hjb; simp
    · simp [Function.update_of_ne hjb]
  rw [hupd]
  cases x a <;> cases x b <;> cases x c <;> simp

/-- Exact 7-gate decomposition of `Toffoli(a, b → c)` using only 1- and 2-qubit gates:
`H(c) · CCZ(a, b, c) · H(c)`. -/
noncomputable def toffoliGates {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Cslib.Quantum.Circuit n :=
  [place1 Cslib.Quantum.Gate.hadamard c] ++ cczGates hab hac hbc ++
    [place1 Cslib.Quantum.Gate.hadamard c]

/-- `toffoliGates` flips qubit `c` iff both control qubits `a` and `b` are `true`. -/
theorem eval_toffoliGates_ket {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval (toffoliGates hab hac hbc) (ket x) =
      ket (Function.update x c (xor (x c) (x a && x b))) := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsq' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by rw [sq, hsq]
  have ha0 : Function.update x c false a = x a := Function.update_of_ne hac _ _
  have hb0 : Function.update x c false b = x b := Function.update_of_ne hbc _ _
  have ha1 : Function.update x c true a = x a := Function.update_of_ne hac _ _
  have hb1 : Function.update x c true b = x b := Function.update_of_ne hbc _ _
  have huf : Function.update (Function.update x c false) c false = Function.update x c false := by
    simp
  have huf' : Function.update (Function.update x c false) c true = Function.update x c true := by
    simp
  have hut : Function.update (Function.update x c true) c false = Function.update x c false := by
    simp
  have hut' : Function.update (Function.update x c true) c true = Function.update x c true := by
    simp
  simp only [toffoliGates, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_cons,
    Cslib.Quantum.Circuit.eval_nil, eval_place1_hadamard_ket, map_smul, map_add,
    eval_cczGates_ket, ha0, hb0, ha1, hb1, Function.update_self, huf, huf', hut, hut']
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c
  all_goals
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, mul_add, ← mul_assoc, hsq]
    ring_nf
  all_goals
    simp only [hsq']
    ring

/-! #### Disjoint-wire commutation and active-subcircuit factorization -/

/-- Two placed gates acting on disjoint wire sets commute. -/
theorem placedGate_matrix_commute_of_disjoint {n : ℕ} (g₁ g₂ : Cslib.Quantum.PlacedGate n)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  let z₁₂ : Fin n → Bool := fun k =>
    if ∃ i, g₂.wires i = k then y k else x k
  let z₂₁ : Fin n → Bool := fun k =>
    if ∃ i, g₁.wires i = k then y k else x k
  have hnot1 : ∀ k, (¬∃ i, g₁.wires i = k) → z₂₁ k = x k := fun k hk => by
    simp [z₂₁, hk]
  have hnot2 : ∀ k, (¬∃ i, g₂.wires i = k) → z₁₂ k = x k := fun k hk => by
    simp [z₁₂, hk]
  have hon1 : ∀ i, z₂₁ (g₁.wires i) = y (g₁.wires i) := fun i => by
    simp [z₂₁]
  have hon2 : ∀ j, z₁₂ (g₂.wires j) = y (g₂.wires j) := fun j => by
    simp [z₁₂]
  have hon1_of2 : ∀ i, z₁₂ (g₁.wires i) = x (g₁.wires i) := fun i => by
    have h : ¬∃ j, g₂.wires j = g₁.wires i := fun ⟨j, hj⟩ => hdisj i j hj.symm
    simp [z₁₂, h]
  have hon2_of1 : ∀ j, z₂₁ (g₂.wires j) = x (g₂.wires j) := fun j => by
    have h : ¬∃ i, g₁.wires i = g₂.wires j := fun ⟨i, hi⟩ => hdisj i j hi
    simp [z₂₁, h]
  have hL : (∑ z : Fin n → Bool,
      (if ∀ k, (¬∃ i, g₁.wires i = k) → y k = z k then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) else 0) *
      (if ∀ k, (¬∃ i, g₂.wires i = k) → z k = x k then
          (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0)) =
      if ∀ k, (¬∃ i, g₁.wires i = k) → (¬∃ j, g₂.wires j = k) → y k = x k then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
    rw [Finset.sum_eq_single z₁₂]
    · have hz12_c1 : (∀ k, (¬∃ i, g₁.wires i = k) → y k = z₁₂ k) ↔
          ∀ k, (¬∃ i, g₁.wires i = k) → (¬∃ j, g₂.wires j = k) → y k = x k := by
        constructor
        · intro h k hk1 hk2
          rw [h k hk1, hnot2 k hk2]
        · intro h k hk1
          by_cases hk2 : ∃ j, g₂.wires j = k
          · simp [z₁₂, hk2]
          · rw [hnot2 k hk2]; exact h k hk1 hk2
      rw [ite_eq_left hnot2, if_congr hz12_c1 rfl rfl]
      have hc1 : z₁₂ ∘ g₁.wires = x ∘ g₁.wires := funext hon1_of2
      have hc2 : z₁₂ ∘ g₂.wires = y ∘ g₂.wires := funext hon2
      rw [hc1, hc2, ite_mul, zero_mul]
    · intro z _ hz
      split_ifs with h1 h2
      · exfalso; apply hz; funext k
        by_cases hk2 : ∃ j, g₂.wires j = k
        · obtain ⟨j, rfl⟩ := hk2
          have hk1 : ¬∃ i, g₁.wires i = g₂.wires j := fun ⟨i, hi⟩ => hdisj i j hi
          rw [← h1 _ hk1, hon2]
        · rw [h2 k hk2, hnot2 k hk2]
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ z : Fin n → Bool,
      (if ∀ k, (¬∃ i, g₂.wires i = k) → y k = z k then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) else 0) *
      (if ∀ k, (¬∃ i, g₁.wires i = k) → z k = x k then
          (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0)) =
      if ∀ k, (¬∃ i, g₁.wires i = k) → (¬∃ j, g₂.wires j = k) → y k = x k then
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires) *
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires)
      else 0 := by
    rw [Finset.sum_eq_single z₂₁]
    · have hz21_c2 : (∀ k, (¬∃ j, g₂.wires j = k) → y k = z₂₁ k) ↔
          ∀ k, (¬∃ i, g₁.wires i = k) → (¬∃ j, g₂.wires j = k) → y k = x k := by
        constructor
        · intro h k hk1 hk2
          rw [h k hk2, hnot1 k hk1]
        · intro h k hk2
          by_cases hk1 : ∃ i, g₁.wires i = k
          · simp [z₂₁, hk1]
          · rw [hnot1 k hk1]; exact h k hk1 hk2
      rw [ite_eq_left hnot1, if_congr hz21_c2 rfl rfl]
      have hc1 : z₂₁ ∘ g₁.wires = y ∘ g₁.wires := funext hon1
      have hc2 : z₂₁ ∘ g₂.wires = x ∘ g₂.wires := funext hon2_of1
      rw [hc1, hc2, ite_mul, zero_mul]
    · intro z _ hz
      split_ifs with h1 h2
      · exfalso; apply hz; funext k
        by_cases hk1 : ∃ i, g₁.wires i = k
        · obtain ⟨i, rfl⟩ := hk1
          have hk2 : ¬∃ j, g₂.wires j = g₁.wires i := fun ⟨j, hj⟩ => hdisj i j hj.symm
          rw [← h1 _ hk2, hon1]
        · rw [h2 k hk1, hnot1 k hk1]
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  split_ifs
  · ring
  · rfl

/-- A circuit disjoint from every wire in `range e` leaves all wires in `range e` unchanged. -/
theorem circuit_matrix_eq_zero_of_disjoint_ne {m N : ℕ} (e : Fin m ↪ Fin N)
    (C : Cslib.Quantum.Circuit N) (hdisj : ∀ g ∈ C, ∀ i j, g.wires i ≠ e j)
    {y x : Fin N → Bool} (hne : y ∘ e ≠ x ∘ e) :
    (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ) y x = 0 := by
  induction C generalizing y x with
  | nil =>
    simp only [Cslib.Quantum.Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    exact ite_eq_right_iff.mpr fun h => absurd (congrArg (· ∘ e) h) hne
  | cons g C ih =>
    rw [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hze : z ∘ e = x ∘ e
    · have hyz : y ∘ e ≠ z ∘ e := hze ▸ hne
      rw [ih (fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg')) hyz, zero_mul]
    · have hg0 : (g.matrix : Matrix _ _ ℂ) z x = 0 := by
        rw [PlacedGate.matrix_apply]
        refine ite_eq_right_iff.mpr fun h => absurd (funext fun j => ?_) hze
        exact h (e j) fun ⟨i, hi⟩ => hdisj g List.mem_cons_self i j hi
      rw [hg0, mul_zero]

/-- **Active-subcircuit factorization**: if `C_rest` never touches any wire in `range e`, then in
`C_act.mapWires e ++ C_rest`, the matrix entry `(y, x₀)` factors cleanly as the product of the
entry of `C_act` on `(y ∘ e, x₀ ∘ e)` and the entry of `C_rest` on `(y, glue e (y ∘ e) x₀)`. -/
theorem circuit_matrix_mapWires_append_of_disjoint {m N : ℕ} (e : Fin m ↪ Fin N)
    (C_act : Cslib.Quantum.Circuit m) (C_rest : Cslib.Quantum.Circuit N)
    (hdisj : ∀ g ∈ C_rest, ∀ i j, g.wires i ≠ e j) (y x₀ : Fin N → Bool) :
    (Cslib.Quantum.Circuit.matrix (C_act.mapWires e ++ C_rest) : Matrix _ _ ℂ) y x₀ =
      (Cslib.Quantum.Circuit.matrix C_rest : Matrix _ _ ℂ) y (glue e (y ∘ e) x₀) *
        (Cslib.Quantum.Circuit.matrix C_act : Matrix _ _ ℂ) (y ∘ e) (x₀ ∘ e) := by
  rw [Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (glue e (y ∘ e) x₀)]
  · rw [Cslib.Quantum.Circuit.matrix_mapWires, ite_eq_left (agreeOff_glue e _ _), glue_comp]
  · intro z _ hz
    by_cases hze : y ∘ e = z ∘ e
    · by_cases hag : AgreeOff e z x₀
      · exfalso
        apply hz
        rw [← glue_comp_of_agreeOff hag, hze]
      · rw [Cslib.Quantum.Circuit.matrix_mapWires, ite_eq_right hag, mul_zero]
    · rw [circuit_matrix_eq_zero_of_disjoint_ne e C_rest hdisj hze, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any circuit whose gates are either mapped through `e` or disjoint from `range e` commutes
past the disjoint gates to put all active gates first. -/
theorem circuit_matrix_commute_of_disjoint {N : ℕ} (C₁ C₂ : Cslib.Quantum.Circuit N)
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Cslib.Quantum.Circuit.matrix (C₁ ++ C₂) = Cslib.Quantum.Circuit.matrix (C₂ ++ C₁) := by
  induction C₁ with
  | nil => simp
  | cons g C₁ ih =>
    have hdisjC₁ : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j :=
      fun g₁ hg₁ => hdisj g₁ (List.mem_cons_of_mem g hg₁)
    have hcomm_g : ∀ D : Cslib.Quantum.Circuit N,
        (∀ g₂ ∈ D, ∀ i j, g.wires i ≠ g₂.wires j) →
        g.matrix * Cslib.Quantum.Circuit.matrix D = Cslib.Quantum.Circuit.matrix D * g.matrix := by
      intro D hD
      induction D with
      | nil => simp
      | cons g₂ D ihD =>
        simp only [Cslib.Quantum.Circuit.matrix_cons]
        rw [← mul_assoc, ihD (fun d hd => hD d (List.mem_cons_of_mem g₂ hd)), mul_assoc,
          placedGate_matrix_commute_of_disjoint g g₂ (hD g₂ List.mem_cons_self), ← mul_assoc]
    simp only [List.cons_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_append] at ih ⊢
    rw [ih hdisjC₁, mul_assoc, ← hcomm_g C₂ (hdisj g List.mem_cons_self), ← mul_assoc]

/-- If a unit pure state has zero amplitude on every outcome outside a predicate `P`, then
measuring it satisfies `P` with probability `1`. -/
theorem measureProb_filter_eq_one_of_eq_zero {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (P : ι → Prop) [DecidablePred P]
    (hzero : ∀ y, ¬P y → ψ.ofLp y = 0) :
    measureProb ψ (Finset.univ.filter P) = 1 := by
  have h1 : measureProb ψ (Finset.univ.filter P) = measureProb ψ Finset.univ := by
    rw [measureProb, measureProb]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
    have hny : ¬P y := fun hp => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hp⟩)
    rw [hzero y hny, norm_zero, zero_pow two_ne_zero]
  rw [h1, measureProb_univ, hψ, one_pow]

end LayeredQuantum

/-! ### : Depth-5, arity-2 `QNC⁰` circuit winning the GHZ parity game with certainty `1` -/

section GHZQuantum

/-- Input padding for the 6-qubit GHZ circuit: input bits `x` on qubits `0, 1, 2` and `|000⟩` on
ancilla qubits `3, 4, 5`. -/
@[expose] def ghzPad (x : Fin 3 → Bool) : Fin 6 → Bool :=
  fun i => if h : i.1 < 3 then x ⟨i.1, h⟩ else false

/-- The three designated output qubits `3, 4, 5` of the 6-qubit GHZ circuit. -/
@[expose] def ghzOutWire : Fin 3 ↪ Fin 6 :=
  ⟨fun i => ⟨i.1 + 3, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Fixed depth-5, arity-2 layered quantum circuit for the three-player GHZ parity game:
* Layers 1–3 prepare `|GHZ₃⟩ = (|000⟩ + |111⟩) / √2` on qubits `(3, 4, 5)` via `H(3)`,
  `CNOT(3 → 4)`, `CNOT(3 → 5)`.
* Layer 4 applies `controlled S†` from each input qubit `i ∈ {0, 1, 2}` to GHZ qubit `i + 3`.
* Layer 5 applies `H` to each GHZ qubit `3, 4, 5`. -/
noncomputable def ghzCircuit : LayeredQuantumCircuit 6 where
  layers :=
    [ ⟨[place1 Cslib.Quantum.Gate.hadamard 3], List.pairwise_singleton _ _⟩,
      ⟨[place2 Cslib.Quantum.Gate.cnot (by decide : (3 : Fin 6) ≠ 4)],
        List.pairwise_singleton _ _⟩,
      ⟨[place2 Cslib.Quantum.Gate.cnot (by decide : (3 : Fin 6) ≠ 5)],
        List.pairwise_singleton _ _⟩,
      ⟨[ place2 gateControlledSDag (by decide : (0 : Fin 6) ≠ 3),
         place2 gateControlledSDag (by decide : (1 : Fin 6) ≠ 4),
         place2 gateControlledSDag (by decide : (2 : Fin 6) ≠ 5) ], by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
        · intro g hg i j
          rcases List.mem_cons.mp hg with rfl | hmem
          · fin_cases i <;> fin_cases j <;> decide
          · rcases List.mem_singleton.mp hmem with rfl
            fin_cases i <;> fin_cases j <;> decide
        · intro g hg i j
          rcases List.mem_singleton.mp hg with rfl
          fin_cases i <;> fin_cases j <;> decide⟩,
      ⟨[ place1 Cslib.Quantum.Gate.hadamard 3,
         place1 Cslib.Quantum.Gate.hadamard 4,
         place1 Cslib.Quantum.Gate.hadamard 5 ], by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
        · intro g hg i j
          rcases List.mem_cons.mp hg with rfl | hmem
          · fin_cases i; fin_cases j; decide
          · rcases List.mem_singleton.mp hmem with rfl
            fin_cases i; fin_cases j; decide
        · intro g hg i j
          rcases List.mem_singleton.mp hg with rfl
          fin_cases i; fin_cases j; decide⟩ ]

theorem ghzCircuit_depth : ghzCircuit.depth = 5 := by rfl

theorem ghzCircuit_maxArity : ghzCircuit.MaxArity 2 := by
  intro L hL g hg
  simp only [ghzCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl <;> decide

private theorem ghzCircuit_toCircuit :
    ghzCircuit.toCircuit =
      [ place1 Cslib.Quantum.Gate.hadamard 3,
        place2 Cslib.Quantum.Gate.cnot (by decide : (3 : Fin 6) ≠ 4),
        place2 Cslib.Quantum.Gate.cnot (by decide : (3 : Fin 6) ≠ 5),
        place2 gateControlledSDag (by decide : (0 : Fin 6) ≠ 3),
        place2 gateControlledSDag (by decide : (1 : Fin 6) ≠ 4),
        place2 gateControlledSDag (by decide : (2 : Fin 6) ≠ 5),
        place1 Cslib.Quantum.Gate.hadamard 3,
        place1 Cslib.Quantum.Gate.hadamard 4,
        place1 Cslib.Quantum.Gate.hadamard 5 ] := by
  rfl

/-- Exact final state amplitude of `ghzCircuit` on a valid GHZ input `x`: every outcome violating
`ghzWin x` has amplitude `0`. -/
theorem ghzCircuit_run_apply_eq_zero_of_not_ghzWin {x : Fin 3 → Bool} (hx : ghzValid x)
    {y : Fin 6 → Bool} (hfail : ¬ghzWin x (y ∘ ghzOutWire)) :
    (ghzCircuit.toCircuit.run (ghzPad x)).ofLp y = 0 := by
  let s0 : Fin 6 → Bool := ghzPad x
  let s1 : Fin 6 → Bool := fun i => if h : i.1 < 3 then x ⟨i.1, h⟩ else true
  let preH : Qubits 6 :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket s0 + (if x 0 || x 1 || x 2 then (-1 : ℂ) else 1) • ket s1)
  have hs0_eq : Function.update s0 3 false = s0 := by
    funext i; fin_cases i <;> simp [s0, ghzPad, Function.update]
  have hs1_step1 : Function.update (Function.update s0 3 true) 4
      (xor (Function.update s0 3 true 4) (Function.update s0 3 true 3)) =
      Function.update (Function.update s0 3 true) 4 true := by
    funext i; fin_cases i <;> simp [s0, ghzPad, Function.update]
  have hs1_step2 : Function.update (Function.update (Function.update s0 3 true) 4 true) 5
      (xor (Function.update (Function.update s0 3 true) 4 true 5)
        (Function.update (Function.update s0 3 true) 4 true 3)) = s1 := by
    funext i; fin_cases i <;> simp [s0, s1, ghzPad, Function.update]
  have hs0_step1 : Function.update s0 4 (xor (s0 4) (s0 3)) = s0 := by
    funext i; fin_cases i <;> simp [s0, ghzPad, Function.update]
  have hs0_step2 : Function.update s0 5 (xor (s0 5) (s0 3)) = s0 := by
    funext i; fin_cases i <;> simp [s0, ghzPad, Function.update]
  have hphase_sign :
      ((if s1 0 && s1 3 then -Complex.I else 1) *
        (if s1 1 && s1 4 then -Complex.I else 1)) *
          (if s1 2 && s1 5 then -Complex.I else 1) =
      if x 0 || x 1 || x 2 then (-1 : ℂ) else 1 := by
    have h0 : s1 0 = x 0 := rfl
    have h1 : s1 1 = x 1 := rfl
    have h2 : s1 2 = x 2 := rfl
    have h3 : s1 3 = true := rfl
    have h4 : s1 4 = true := rfl
    have h5 : s1 5 = true := rfl
    rw [h0, h1, h2, h3, h4, h5]
    unfold ghzValid at hx
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp_all
  have hrun : ghzCircuit.toCircuit.run (ghzPad x) =
      (place1 Cslib.Quantum.Gate.hadamard 5).eval
        ((place1 Cslib.Quantum.Gate.hadamard 4).eval
          ((place1 Cslib.Quantum.Gate.hadamard 3).eval preH)) := by
    rw [Cslib.Quantum.Circuit.run, ghzCircuit_toCircuit]
    simp only [Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
    congr 3
    change (place2 gateControlledSDag (by decide : (2 : Fin 6) ≠ 5)).eval
        ((place2 gateControlledSDag (by decide : (1 : Fin 6) ≠ 4)).eval
          ((place2 gateControlledSDag (by decide : (0 : Fin 6) ≠ 3)).eval
            ((place2 Cslib.Quantum.Gate.cnot (by decide : (3 : Fin 6) ≠ 5)).eval
              ((place2 Cslib.Quantum.Gate.cnot (by decide : (3 : Fin 6) ≠ 4)).eval
                ((place1 Cslib.Quantum.Gate.hadamard 3).eval (ket s0)))))) = preH
    have hs03 : s0 3 = false := rfl
    have hs04 : s0 4 = false := rfl
    have hs05 : s0 5 = false := rfl
    rw [eval_place1_hadamard_ket, hs0_eq, hs03]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, map_add]
    rw [eval_place2_cnot_ket, hs0_step1, eval_place2_cnot_ket, hs0_step2,
      eval_place2_cnot_ket, hs1_step1, eval_place2_cnot_ket, hs1_step2]
    simp only [gateControlledSDag, phaseSDag, eval_place2_controlled_phaseGate_ket,
      map_smul, smul_smul, hs03, hs04, hs05, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      one_smul, hphase_sign, preH]
  rw [hrun]
  simp only [eval_place1_hadamard_apply]
  have hup_s0 (b5 b4 b3 : Bool) :
      (Function.update (Function.update (Function.update y 5 b5) 4 b4) 3 b3 = s0) ↔
      (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ b3 = false ∧ b4 = false ∧ b5 = false) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [s0, ghzPad, Function.update] using congrFun h 0
      · simpa [s0, ghzPad, Function.update] using congrFun h 1
      · simpa [s0, ghzPad, Function.update] using congrFun h 2
      · simpa [s0, ghzPad, Function.update] using congrFun h 3
      · simpa [s0, ghzPad, Function.update] using congrFun h 4
      · simpa [s0, ghzPad, Function.update] using congrFun h 5
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      funext i
      fin_cases i <;> simp [s0, ghzPad, Function.update, h0, h1, h2, h3, h4, h5]
  have hup_s1 (b5 b4 b3 : Bool) :
      (Function.update (Function.update (Function.update y 5 b5) 4 b4) 3 b3 = s1) ↔
      (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ b3 = true ∧ b4 = true ∧ b5 = true) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [s1, Function.update] using congrFun h 0
      · simpa [s1, Function.update] using congrFun h 1
      · simpa [s1, Function.update] using congrFun h 2
      · simpa [s1, Function.update] using congrFun h 3
      · simpa [s1, Function.update] using congrFun h 4
      · simpa [s1, Function.update] using congrFun h 5
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      funext i
      fin_cases i <;> simp [s1, Function.update, h0, h1, h2, h3, h4, h5]
  have hpreH (b5 b4 b3 : Bool) :
      preH.ofLp (Function.update (Function.update (Function.update y 5 b5) 4 b4) 3 b3) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ b3 = false ∧ b4 = false ∧ b5 = false
            then (1 : ℂ) else 0) +
          (if x 0 || x 1 || x 2 then (-1 : ℂ) else 1) *
            (if y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ b3 = true ∧ b4 = true ∧ b5 = true
              then (1 : ℂ) else 0)) := by
    simp only [preH, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
      smul_eq_mul, hup_s0, hup_s1]
  have h4f : Function.update y 5 false 4 = y 4 := Function.update_of_ne (by decide) _ _
  have h4t : Function.update y 5 true 4 = y 4 := Function.update_of_ne (by decide) _ _
  have h3ff : Function.update (Function.update y 5 false) 4 false 3 = y 3 := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have h3ft : Function.update (Function.update y 5 false) 4 true 3 = y 3 := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have h3tf : Function.update (Function.update y 5 true) 4 false 3 = y 3 := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have h3tt : Function.update (Function.update y 5 true) 4 true 3 = y 3 := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  rw [h4f, h4t, h3ff, h3ft, h3tf, h3tt]
  simp only [hpreH]
  by_cases h012 : y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2
  · simp only [h012, and_self, Bool.false_eq_true, Bool.true_eq_false, and_false,
      false_and, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    unfold ghzWin at hfail
    simp only [Function.comp_apply, ghzOutWire] at hfail
    change xor (xor (y 3) (y 4)) (y 5) ≠ (x 0 || x 1 || x 2) at hfail
    cases hy3 : y 3 <;> cases hy4 : y 4 <;> cases hy5 : y 5 <;> cases hxor : (x 0 || x 1 || x 2)
    all_goals
      simp only [hy3, hy4, hy5, hxor, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
        ↓reduceIte] at hfail ⊢
      first | exact absurd rfl hfail | ring
  · have hnot (p : Prop) : ¬(y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ p) :=
      fun ⟨h0, h1, h2, _⟩ => h012 ⟨h0, h1, h2⟩
    simp only [hnot, ↓reduceIte, mul_zero, add_zero]

/-- **Certainty `1` for the GHZ `QNC⁰` circuit**: on every valid GHZ input `x`, measuring the
fixed depth-5, arity-2 circuit `ghzCircuit` wins the GHZ parity game with probability `1`. -/
theorem ghzCircuit_measureProb_eq_one {x : Fin 3 → Bool} (hx : ghzValid x) :
    measureProb (ghzCircuit.toCircuit.run (ghzPad x))
      (Finset.univ.filter fun y => ghzWin x (y ∘ ghzOutWire)) = 1 :=
  measureProb_filter_eq_one_of_eq_zero _ (Cslib.Quantum.Circuit.norm_run _ _) _
    fun _ hfail => ghzCircuit_run_apply_eq_zero_of_not_ghzWin hx hfail

end GHZQuantum

/-! ### : Search relations, the Magic-Square chain relation, and `NC⁰` lower bounds -/

section SearchRelations

/-- Pad a classical input string `x : Fin n → Bool` with `anc` zero-initialized ancilla qubits. -/
@[expose] def padInputZero {n : ℕ} (anc : ℕ) (x : Fin n → Bool) : Fin (n + anc) → Bool :=
  fun i => if h : i.1 < n then x ⟨i.1, h⟩ else false

/-- A family of search relations on Boolean strings parameterized by a size index `N : ℕ`. -/
structure SearchRelationFamily where
  /-- Input bit-length at size parameter `N`. -/
  inLen : ℕ → ℕ
  /-- Output bit-length at size parameter `N`. -/
  outLen : ℕ → ℕ
  /-- Valid (promise) input strings at size parameter `N`. -/
  valid : (N : ℕ) → (Fin (inLen N) → Bool) → Prop
  /-- Acceptance relation on input–output pairs at size parameter `N`. -/
  rel : (N : ℕ) → (Fin (inLen N) → Bool) → (Fin (outLen N) → Bool) → Prop

/-- A search relation family is solved by constant-depth fan-in-2 classical circuits over a basis
`I : Interpretation σ Bool` (with no restriction on circuit size). -/
@[expose] def SolvedByConstDepthFanInTwo {σ : Signature} (I : Interpretation σ Bool)
    (R : SearchRelationFamily) : Prop :=
  ∃ d : ℕ, ∀ N : ℕ,
    ∃ C : Cslib.Circuits.Circuit σ (R.inLen N) (R.outLen N),
      C.FanInAtMost 2 ∧ C.depth ≤ d ∧
        ∀ x, R.valid N x → R.rel N x (C.eval I x)

/-- Exact classical `NC⁰` for search relations: constant-depth De Morgan Boolean circuits (arbitrary
size) solving every valid input. -/
@[expose] def SolvedByNC0 (R : SearchRelationFamily) : Prop :=
  SolvedByConstDepthFanInTwo Cslib.Circuits.Boolean.interpretation R

/-- Exact certainty-`1` `QNC⁰` for search relations: a fixed constant-depth layered quantum circuit
of gate arity at most `2` starting from `|x, 0^anc⟩` whose computational-basis measurement on
designated output wires satisfies the relation with probability `1` on every valid input. -/
@[expose] def SolvedByQNC0 (R : SearchRelationFamily) : Prop :=
  ∃ d : ℕ, ∀ N : ℕ,
    ∃ (anc : ℕ) (Q : LayeredQuantumCircuit (R.inLen N + anc))
      (outWires : Fin (R.outLen N) ↪ Fin (R.inLen N + anc)),
      Q.depth ≤ d ∧ Q.MaxArity 2 ∧
        ∀ x, R.valid N x →
          letI : DecidablePred (fun y : Fin (R.inLen N + anc) → Bool => R.rel N x (y ∘ outWires)) :=
            Classical.decPred _
          measureProb (Q.toCircuit.run (padInputZero anc x))
            (Finset.univ.filter fun y => R.rel N x (y ∘ outWires)) = 1

/-! #### The `M`-site entanglement-swapping Magic-Square chain relation -/

/-- Local role assigned to each site along the entanglement-swapping chain. -/
inductive ChainRole where
  /-- Entanglement-swapping Bell-basis measurement on both parallel tracks. -/
  | swap
  /-- Alice's Magic-Square row measurement `r ∈ {0, 1, 2}` on her right-facing pair. -/
  | alice (r : Fin 3)
  /-- Bob's Magic-Square column measurement `c ∈ {0, 1, 2}` on his left-facing pair. -/
  | bob (c : Fin 3)
  deriving DecidableEq

/-- Seven-bit local control encoding `(c_swap, c_cz, c_cnotB, c_Hl1, c_Hl2, c_Hr1, c_Hr2)` of
each `ChainRole`. -/
@[expose] def roleBits : ChainRole → Fin 7 → Bool
  | .swap =>    ![true,  false, false, true,  true,  false, false]
  | .alice 0 => ![false, false, false, false, false, true,  true ]
  | .alice 1 => ![false, false, false, false, false, false, false]
  | .alice 2 => ![false, true,  false, false, false, true,  true ]
  | .bob 0 =>   ![false, false, false, true,  false, false, false]
  | .bob 1 =>   ![false, false, false, false, true,  false, false]
  | .bob 2 =>   ![false, false, true,  true,  false, false, false]

theorem roleBits_injective : Function.Injective roleBits := by
  intro a b hab
  cases a with
  | swap =>
    cases b with
    | swap => rfl
    | alice r => fin_cases r <;> cases congrFun hab 0
    | bob c => fin_cases c <;> cases congrFun hab 0
  | alice r₁ =>
    cases b with
    | swap => fin_cases r₁ <;> cases congrFun hab 0
    | alice r₂ =>
      fin_cases r₁ <;> fin_cases r₂
      · rfl
      · cases congrFun hab 5
      · cases congrFun hab 1
      · cases congrFun hab 5
      · rfl
      · cases congrFun hab 1
      · cases congrFun hab 1
      · cases congrFun hab 1
      · rfl
    | bob c =>
      fin_cases r₁ <;> fin_cases c
      · cases congrFun hab 3
      · cases congrFun hab 4
      · cases congrFun hab 2
      · cases congrFun hab 3
      · cases congrFun hab 4
      · cases congrFun hab 2
      · cases congrFun hab 1
      · cases congrFun hab 1
      · cases congrFun hab 1
  | bob c₁ =>
    cases b with
    | swap => fin_cases c₁ <;> cases congrFun hab 0
    | alice r =>
      fin_cases c₁ <;> fin_cases r
      · cases congrFun hab 3
      · cases congrFun hab 3
      · cases congrFun hab 1
      · cases congrFun hab 4
      · cases congrFun hab 4
      · cases congrFun hab 1
      · cases congrFun hab 2
      · cases congrFun hab 2
      · cases congrFun hab 1
    | bob c₂ =>
      fin_cases c₁ <;> fin_cases c₂
      · rfl
      · cases congrFun hab 3
      · cases congrFun hab 2
      · cases congrFun hab 3
      · rfl
      · cases congrFun hab 2
      · cases congrFun hab 2
      · cases congrFun hab 2
      · rfl

/-- The `7 * M`-bit input string encoding Alice with row `r` at site `u`, Bob with column `c` at
site `v`, and entanglement-swapping at all other sites. -/
@[expose] def chainRoleInput (M : ℕ) (u v : Fin M) (r c : Fin 3) : Fin (M * 7) → Bool :=
  fun i =>
    let t := wireSite i
    let k := (finProdFinEquiv.symm i).2
    if t = u then roleBits (.alice r) k
    else if t = v then roleBits (.bob c) k
    else roleBits .swap k

theorem chainRoleInput_siteWire {M : ℕ} (u v : Fin M) (r c : Fin 3) (t : Fin M) (k : Fin 7) :
    chainRoleInput M u v r c (siteWire t k) =
      if t = u then roleBits (.alice r) k
      else if t = v then roleBits (.bob c) k
      else roleBits .swap k := by
  simp [chainRoleInput, siteWire, wireSite]

/-- The valid encoding `chainRoleInput M u v r c` uniquely determines `(u, v, r, c)` whenever
`u < v`. -/
theorem chainRoleInput_injective_of_lt {M : ℕ} {u₁ v₁ u₂ v₂ : Fin M} {r₁ c₁ r₂ c₂ : Fin 3}
    (h₁ : u₁ < v₁) (h₂ : u₂ < v₂)
    (heq : chainRoleInput M u₁ v₁ r₁ c₁ = chainRoleInput M u₂ v₂ r₂ c₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  have hat (t : Fin M) :
      (if t = u₁ then roleBits (.alice r₁)
        else if t = v₁ then roleBits (.bob c₁) else roleBits .swap) =
      (if t = u₂ then roleBits (.alice r₂)
        else if t = v₂ then roleBits (.bob c₂) else roleBits .swap) := by
    funext k
    have hk := congrFun heq (siteWire t k)
    simpa only [chainRoleInput_siteWire, apply_ite (fun f : Fin 7 → Bool => f k)] using hk
  have hu : u₁ = u₂ ∧ r₁ = r₂ := by
    have h := hat u₁
    simp only [↓reduceIte] at h
    by_cases h12 : u₁ = u₂
    · simp only [h12, ↓reduceIte] at h
      exact ⟨h12, ChainRole.alice.inj (roleBits_injective h)⟩
    · simp only [h12, ↓reduceIte] at h
      split_ifs at h
      · exact absurd (roleBits_injective h) (by simp)
      · exact absurd (roleBits_injective h) (by simp)
  obtain ⟨rfl, rfl⟩ := hu
  have hv : v₁ = v₂ ∧ c₁ = c₂ := by
    have h := hat v₁
    have hne : v₁ ≠ u₁ := ne_of_gt h₁
    simp only [hne, ↓reduceIte] at h
    by_cases hv12 : v₁ = v₂
    · simp only [hv12, ↓reduceIte] at h
      exact ⟨hv12, ChainRole.bob.inj (roleBits_injective h)⟩
    · simp only [hv12, ↓reduceIte] at h
      exact absurd (roleBits_injective h) (by simp)
  exact ⟨rfl, hv.1, rfl, hv.2⟩

/-- The two-track Pauli frame read from the four output bits `(l₁, l₂, r₁, r₂)` of site `t`.
In a Bell measurement `H(l) · CNOT(l → r)`, the `l` bit records the `Z` syndrome and the `r` bit
records the `X` syndrome. -/
@[expose] def siteSwapFrame {M : ℕ} (y : Fin (M * 4) → Bool) (t : Fin M) : PauliFrame :=
  ⟨y (siteWire t 0), y (siteWire t 2), y (siteWire t 1), y (siteWire t 3)⟩

/-- Total accumulated Pauli frame strictly between sites `u` and `v`. -/
@[expose] def chainFrame {M : ℕ} (y : Fin (M * 4) → Bool) (u v : Fin M) : PauliFrame :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin M => u < t ∧ t < v), siteSwapFrame y t

/-- Alice's three-bit Magic-Square row decoded from the two right-pair measurement bits
`(m₁, m₂)` for row `r`. -/
@[expose] def aliceRowOfBits (r : Fin 3) (m₁ m₂ : Bool) : Fin 3 → Bool :=
  match r with
  | 0 => ![m₁, m₂, xor m₁ m₂]
  | 1 => ![m₂, m₁, xor m₁ m₂]
  | 2 => ![m₁, m₂, xor m₁ m₂]

/-- Bob's three-bit Magic-Square column decoded from the two left-pair measurement bits
`(n₁, n₂)` for column `c`. -/
@[expose] def bobColOfBits (c : Fin 3) (n₁ n₂ : Bool) : Fin 3 → Bool :=
  match c with
  | 0 => ![n₁, n₂, xor n₁ n₂]
  | 1 => ![n₂, n₁, xor n₁ n₂]
  | 2 => ![n₁, n₂, !(xor n₁ n₂)]

theorem aliceRowOfBits_parity (r : Fin 3) (m₁ m₂ : Bool) :
    xor (xor (aliceRowOfBits r m₁ m₂ 0) (aliceRowOfBits r m₁ m₂ 1))
      (aliceRowOfBits r m₁ m₂ 2) = false := by
  fin_cases r <;> cases m₁ <;> cases m₂ <;> rfl

theorem bobColOfBits_parity (c : Fin 3) (n₁ n₂ : Bool) :
    xor (xor (bobColOfBits c n₁ n₂ 0) (bobColOfBits c n₁ n₂ 1))
      (bobColOfBits c n₁ n₂ 2) = decide (c = 2) := by
  fin_cases c <;> cases n₁ <;> cases n₂ <;> rfl

/-- Acceptance predicate on an `M`-site output `y` for the Magic-Square chain instance
`(u, v, r, c)`. -/
@[expose] def magicSquareChainAccept (M : ℕ) (u v : Fin M) (r c : Fin 3)
    (y : Fin (M * 4) → Bool) : Prop :=
  magicSquareWinWithFrame r c (chainFrame y u v)
    (aliceRowOfBits r (y (siteWire u 2)) (y (siteWire u 3)))
    (bobColOfBits c (y (siteWire v 0)) (y (siteWire v 1)))

instance (M : ℕ) (u v : Fin M) (r c : Fin 3) (y : Fin (M * 4) → Bool) :
    Decidable (magicSquareChainAccept M u v r c y) := by
  unfold magicSquareChainAccept; infer_instance

/-- The scalable entanglement-swapping Magic-Square chain search relation family on `M = N + 2`
sites (`7 * (N + 2)` input bits, `4 * (N + 2)` output bits). -/
@[expose] def magicSquareChainRel : SearchRelationFamily where
  inLen N := (N + 2) * 7
  outLen N := (N + 2) * 4
  valid N x := ∃ u v : Fin (N + 2), ∃ r c : Fin 3,
    u < v ∧ x = chainRoleInput (N + 2) u v r c
  rel N x y := ∀ u v : Fin (N + 2), ∀ r c : Fin 3,
    u < v → x = chainRoleInput (N + 2) u v r c → magicSquareChainAccept (N + 2) u v r c y

/-- Non-vacuity: at every size parameter `N`, `magicSquareChainRel` admits valid inputs. -/
theorem magicSquareChainRel_valid_nonempty (N : ℕ) :
    ∃ x, magicSquareChainRel.valid N x :=
  ⟨chainRoleInput (N + 2) ⟨0, by omega⟩ ⟨1, by omega⟩ 0 0,
    ⟨0, by omega⟩, ⟨1, by omega⟩, 0, 0, by simp, rfl⟩

/-- On a valid input `chainRoleInput (N + 2) u v r c` (`u < v`), `magicSquareChainRel.rel`
simplifies to `magicSquareChainAccept`. -/
theorem magicSquareChainRel_rel_iff {N : ℕ} {u v : Fin (N + 2)} {r c : Fin 3} (huv : u < v)
    (y : Fin ((N + 2) * 4) → Bool) :
    magicSquareChainRel.rel N (chainRoleInput (N + 2) u v r c) y ↔
      magicSquareChainAccept (N + 2) u v r c y := by
  constructor
  · intro h; exact h u v r c huv rfl
  · intro h u' v' r' c' huv' heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := chainRoleInput_injective_of_lt huv huv' heq
    exact h

/-! #### Classical `NC⁰` lower bounds on `magicSquareChainRel` -/

/-- **Local-light-cone reduction for the Magic-Square chain**: if a classical circuit `C` has
disjoint closed forward light cones at `u < v`, then varying `(r, c) ∈ Fin 3 × Fin 3` at `(u, v)`
yields at most `8` winning instances out of `9`. -/
theorem magicSquareChain_win_card_le_of_disjoint {σ : Signature} (I : Interpretation σ Bool)
    {M : ℕ} (C : Cslib.Circuits.Circuit σ (M * 7) (M * 4)) {u v : Fin M}
    (huv : u < v) (hdisj : DisjointForwardCones C u v) :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
      magicSquareChainAccept M u v p.1 p.2
        (C.eval I (chainRoleInput M u v p.1 p.2))).card ≤ 8 := by
  have hne : u ≠ v := ne_of_lt huv
  let y : Fin 3 → Fin 3 → Fin (M * 4) → Bool := fun r c => C.eval I (chainRoleInput M u v r c)
  let mid : Finset (Fin M) := Finset.univ.filter fun t => u < t ∧ t < v
  let midA : Finset (Fin M) := mid.filter fun t => u ∈ siteBackwardCone C t
  let midB : Finset (Fin M) := mid.filter fun t => u ∉ siteBackwardCone C t
  let alice : Fin 3 → Fin 3 → Bool := fun r =>
    aliceRowOfBits r (y r 0 (siteWire u 2)) (y r 0 (siteWire u 3))
  let bob : Fin 3 → Fin 3 → Bool := fun c =>
    bobColOfBits c (y 0 c (siteWire v 0)) (y 0 c (siteWire v 1))
  let frameA : Fin 3 → PauliFrame := fun r => ∑ t ∈ midA, siteSwapFrame (y r 0) t
  let frameB : Fin 3 → PauliFrame := fun c => ∑ t ∈ midB, siteSwapFrame (y 0 c) t
  -- Site `u` does not depend on `c`
  have hu_indep (r c : Fin 3) (j : Fin 4) : y r c (siteWire u j) = y r 0 (siteWire u j) := by
    refine eval_siteOut_eq_of_eqOn_siteBackwardCone C I u (fun t ht k => ?_) j
    have htv : t ≠ v := fun h => hdisj.not_mem_left (h ▸ ht)
    simp [chainRoleInput_siteWire, htv]
  -- Site `v` does not depend on `r`
  have hv_indep (r c : Fin 3) (j : Fin 4) : y r c (siteWire v j) = y 0 c (siteWire v j) := by
    refine eval_siteOut_eq_of_eqOn_siteBackwardCone C I v (fun t ht k => ?_) j
    have htu : t ≠ u := fun h => hdisj.not_mem_right (h ▸ ht)
    simp [chainRoleInput_siteWire, htu]
  -- Every site `t ∈ midA` does not depend on `c`
  have hmidA_indep (r c : Fin 3) {t : Fin M} (ht : t ∈ midA) :
      siteSwapFrame (y r c) t = siteSwapFrame (y r 0) t := by
    have htv_not : v ∉ siteBackwardCone C t := by
      rcases hdisj.not_both_mem t with hu_not | hv_not
      · exact absurd (Finset.mem_filter.mp ht).2 hu_not
      · exact hv_not
    have hbit (j : Fin 4) : y r c (siteWire t j) = y r 0 (siteWire t j) := by
      refine eval_siteOut_eq_of_eqOn_siteBackwardCone C I t (fun s hs k => ?_) j
      have hsv : s ≠ v := fun h => htv_not (h ▸ hs)
      simp [chainRoleInput_siteWire, hsv]
    simp only [siteSwapFrame, hbit]
  -- Every site `t ∈ midB` does not depend on `r`
  have hmidB_indep (r c : Fin 3) {t : Fin M} (ht : t ∈ midB) :
      siteSwapFrame (y r c) t = siteSwapFrame (y 0 c) t := by
    have htu_not : u ∉ siteBackwardCone C t := (Finset.mem_filter.mp ht).2
    have hbit (j : Fin 4) : y r c (siteWire t j) = y 0 c (siteWire t j) := by
      refine eval_siteOut_eq_of_eqOn_siteBackwardCone C I t (fun s hs k => ?_) j
      have hsu : s ≠ u := fun h => htu_not (h ▸ hs)
      simp [chainRoleInput_siteWire, hsu]
    simp only [siteSwapFrame, hbit]
  -- Therefore the chain frame factorizes as `frameA r + frameB c`
  have hframe (r c : Fin 3) : chainFrame (y r c) u v = frameA r + frameB c := by
    rw [chainFrame]
    change ∑ t ∈ mid, siteSwapFrame (y r c) t = _
    rw [← Finset.sum_filter_add_sum_filter_not mid (fun t => u ∈ siteBackwardCone C t)]
    congr 1
    · exact Finset.sum_congr rfl fun t ht => hmidA_indep r c ht
    · exact Finset.sum_congr rfl fun t ht => hmidB_indep r c ht
  refine (Finset.card_le_card ?_).trans
    (magicSquare_frameShifted_win_card_le alice bob frameA frameB)
  intro ⟨r, c⟩ hp
  have hacc := (Finset.mem_filter.mp hp).2
  unfold magicSquareChainAccept at hacc
  change magicSquareWinWithFrame r c (chainFrame (y r c) u v)
    (aliceRowOfBits r (y r c (siteWire u 2)) (y r c (siteWire u 3)))
    (bobColOfBits c (y r c (siteWire v 0)) (y r c (siteWire v 1))) at hacc
  rw [hframe r c, hu_indep r c 2, hu_indep r c 3, hv_indep r c 0, hv_indep r c 1] at hacc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩

/-- Total number of winning valid instances `(u, v, r, c)` (`u < v`) of `magicSquareChainRel`
achieved by a classical circuit `C` at size parameter `N`. -/
@[expose] def magicSquareChainWinCount {σ : Signature} (I : Interpretation σ Bool) {N : ℕ}
    (C : Cslib.Circuits.Circuit σ ((N + 2) * 7) ((N + 2) * 4)) : ℕ :=
  ∑ p ∈ ltPairs (N + 2),
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun q =>
      magicSquareChainAccept (N + 2) p.1 p.2 q.1 q.2
        (C.eval I (chainRoleInput (N + 2) p.1 p.2 q.1 q.2))).card

/-- Uniform winning fraction of a classical circuit `C` over all `9 * ((N + 2) * (N + 1) / 2)`
valid Magic-Square chain instances at size parameter `N`. -/
@[expose] noncomputable def magicSquareChainWinProb {σ : Signature} (I : Interpretation σ Bool)
    {N : ℕ} (C : Cslib.Circuits.Circuit σ ((N + 2) * 7) ((N + 2) * 4)) : ℝ :=
  (magicSquareChainWinCount I C : ℝ) / (9 * (ltPairs (N + 2)).card : ℝ)

/-- **Quantitative distributional `NC⁰` upper bound**: for every fan-in-2 classical circuit of
depth at most `d` over any Boolean basis `(σ, I)`, its winning fraction over the uniform
distribution on valid Magic-Square chain instances at size `N` is at most
`8 / 9 + (4 * 2 ^ d + 1) * (4 * 2 ^ d) / (9 * (N + 1))`. -/
theorem magicSquareChainRel_classical_win_prob_le {σ : Signature} (I : Interpretation σ Bool)
    {N d : ℕ} (C : Cslib.Circuits.Circuit σ ((N + 2) * 7) ((N + 2) * 4))
    (hr : C.FanInAtMost 2) (hd : C.depth ≤ d) :
    magicSquareChainWinProb I C ≤
      8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / (9 * ((N + 1 : ℕ) : ℝ)) := by
  let good := (ltPairs (N + 2)).filter fun p => DisjointForwardCones C p.1 p.2
  let bad := (ltPairs (N + 2)).filter fun p => ¬DisjointForwardCones C p.1 p.2
  have hcount : magicSquareChainWinCount I C ≤ 8 * (ltPairs (N + 2)).card + bad.card := by
    rw [magicSquareChainWinCount, ← Finset.sum_filter_add_sum_filter_not (ltPairs (N + 2))
      (fun p => DisjointForwardCones C p.1 p.2)]
    have hgood : ∑ p ∈ good, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun q =>
        magicSquareChainAccept (N + 2) p.1 p.2 q.1 q.2
          (C.eval I (chainRoleInput (N + 2) p.1 p.2 q.1 q.2))).card ≤ 8 * good.card := by
      calc _ ≤ ∑ _p ∈ good, 8 := Finset.sum_le_sum fun p hp =>
              magicSquareChain_win_card_le_of_disjoint I C
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                (Finset.mem_filter.mp hp).2
        _ = 8 * good.card := by simp [mul_comm]
    have hbad : ∑ p ∈ bad, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun q =>
        magicSquareChainAccept (N + 2) p.1 p.2 q.1 q.2
          (C.eval I (chainRoleInput (N + 2) p.1 p.2 q.1 q.2))).card ≤ 9 * bad.card := by
      calc _ ≤ ∑ _p ∈ bad, 9 := Finset.sum_le_sum fun p _ =>
              (Finset.card_filter_le _ _).trans_eq (by decide)
        _ = 9 * bad.card := by simp [mul_comm]
    have hpart : good.card + bad.card = (ltPairs (N + 2)).card :=
      Finset.card_filter_add_card_filter_not _
    calc (∑ p ∈ good, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun q =>
            magicSquareChainAccept (N + 2) p.1 p.2 q.1 q.2
              (C.eval I (chainRoleInput (N + 2) p.1 p.2 q.1 q.2))).card) +
          (∑ p ∈ bad, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun q =>
            magicSquareChainAccept (N + 2) p.1 p.2 q.1 q.2
              (C.eval I (chainRoleInput (N + 2) p.1 p.2 q.1 q.2))).card)
        ≤ 8 * good.card + 9 * bad.card := Nat.add_le_add hgood hbad
      _ = 8 * (ltPairs (N + 2)).card + bad.card := by omega
  have htot : 2 * (ltPairs (N + 2)).card = (N + 2) * (N + 1) := by
    simpa using two_mul_card_ltPairs (N + 2)
  have hbad_le : 2 * bad.card ≤ (N + 2) * ((4 * 2 ^ d + 1) * (4 * 2 ^ d)) :=
    two_mul_card_conflictingLtPairs_le C hr hd
  have hlt_pos : (0 : ℝ) < (ltPairs (N + 2)).card := by
    have hprod_pos : 0 < (N + 2) * (N + 1) := by positivity
    have : 0 < (ltPairs (N + 2)).card := by omega
    exact_mod_cast this
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hN2_pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
  have hbad_ratio : (bad.card : ℝ) / ((ltPairs (N + 2)).card : ℝ) ≤
      (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hlt_pos hN1_pos]
    have htotR : (2 : ℝ) * (ltPairs (N + 2)).card = ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast htot
    have hbadR : (2 : ℝ) * bad.card ≤
        ((N + 2 : ℕ) : ℝ) * (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) := by
      exact_mod_cast hbad_le
    nlinarith
  rw [magicSquareChainWinProb]
  have hcountR : (magicSquareChainWinCount I C : ℝ) ≤
      8 * ((ltPairs (N + 2)).card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast hcount
  calc (magicSquareChainWinCount I C : ℝ) / (9 * ((ltPairs (N + 2)).card : ℝ))
      ≤ (8 * ((ltPairs (N + 2)).card : ℝ) + (bad.card : ℝ)) /
          (9 * ((ltPairs (N + 2)).card : ℝ)) := by
        exact div_le_div_of_nonneg_right hcountR (by positivity)
    _ = 8 / 9 + (bad.card : ℝ) / ((ltPairs (N + 2)).card : ℝ) / 9 := by
        field_simp
    _ ≤ 8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) / 9 := by
        gcongr
    _ = 8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / (9 * ((N + 1 : ℕ) : ℝ)) := by
        ring

/-- **Randomized `NC⁰` upper bound**: any finite convex mixture (randomized depth-`d` fan-in-2
classical circuit) over an arbitrary Boolean basis `(σ, I)` satisfies the same strict upper bound
on `magicSquareChainRel`. -/
theorem magicSquareChainRel_randomized_classical_win_prob_le {σ : Signature}
    (I : Interpretation σ Bool) {N d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : ι, w s = 1)
    (C : ι → Cslib.Circuits.Circuit σ ((N + 2) * 7) ((N + 2) * 4))
    (hr : ∀ s, (C s).FanInAtMost 2) (hd : ∀ s, (C s).depth ≤ d) :
    ∑ s : ι, w s * magicSquareChainWinProb I (C s) ≤
      8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / (9 * ((N + 1 : ℕ) : ℝ)) := by
  calc ∑ s : ι, w s * magicSquareChainWinProb I (C s)
      ≤ ∑ s : ι, w s *
          (8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / (9 * ((N + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left
            (magicSquareChainRel_classical_win_prob_le I (C s) (hr s) (hd s)) (hw_nonneg s)
    _ = (∑ s : ι, w s) *
          (8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / (9 * ((N + 1 : ℕ) : ℝ))) :=
        (Finset.sum_mul _ _ _).symm
    _ = 8 / 9 + (((4 * 2 ^ d + 1) * (4 * 2 ^ d) : ℕ) : ℝ) / (9 * ((N + 1 : ℕ) : ℝ)) := by
        rw [hw_sum, one_mul]

/-- **Impossibility over any fan-in-2 classical basis**: no constant-depth fan-in-2 classical
circuit family (of any size, over any signature and Boolean interpretation) solves
`magicSquareChainRel`. -/
theorem magicSquareChainRel_not_solvedByConstDepthFanInTwo {σ : Signature}
    (I : Interpretation σ Bool) :
    ¬SolvedByConstDepthFanInTwo I magicSquareChainRel := by
  rintro ⟨d, hC⟩
  let N := (4 * 2 ^ d + 1) * (4 * 2 ^ d)
  obtain ⟨C, hr, hd, hsol⟩ := hC N
  dsimp only [magicSquareChainRel] at C hsol
  obtain ⟨u, v, huv, hdisj⟩ :=
    exists_disjoint_closedForwardCones C hr hd (show (4 * 2 ^ d + 1) * (4 * 2 ^ d) + 1 < N + 2 by
      omega)
  have hle := magicSquareChain_win_card_le_of_disjoint I C huv hdisj
  have hall : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p : Fin 3 × Fin 3 =>
      magicSquareChainAccept (N + 2) u v p.1 p.2
        (C.eval I (chainRoleInput (N + 2) u v p.1 p.2))) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro p _
    have hval : magicSquareChainRel.valid N (chainRoleInput (N + 2) u v p.1 p.2) :=
      ⟨u, v, p.1, p.2, huv, rfl⟩
    exact (magicSquareChainRel_rel_iff huv _).mp (hsol _ hval)
  rw [hall] at hle
  have h9 : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  omega

/-- **`magicSquareChainRel` is not in `NC⁰`**: no constant-depth De Morgan Boolean circuit family
(of any size) solves `magicSquareChainRel`. -/
theorem magicSquareChainRel_not_solvedByNC0 : ¬SolvedByNC0 magicSquareChainRel :=
  magicSquareChainRel_not_solvedByConstDepthFanInTwo Cslib.Circuits.Boolean.interpretation

end SearchRelations

/-! ### : Constant-depth `QNC⁰` circuit for `magicSquareChainRel` and separation -/

section MagicSquareQuantum

/-- The `±1` complex phase `(-1)^b` associated with a Boolean bit `b`. -/
@[expose] noncomputable def signOf (b : Bool) : ℂ :=
  if b then -1 else 1

theorem signOf_false : signOf false = 1 := rfl
theorem signOf_true : signOf true = -1 := rfl

theorem signOf_xor (a b : Bool) : signOf (xor a b) = signOf a * signOf b := by
  cases a <;> cases b <;> simp [signOf]

theorem signOf_not (a : Bool) : signOf (!a) = -signOf a := by
  cases a <;> simp [signOf]

theorem signOf_mul_self (a : Bool) : signOf a * signOf a = 1 := by
  cases a <;> simp [signOf]

private theorem one_add_signOf_eq_zero {a b : Bool} (hne : a ≠ b) :
    1 + signOf (xor a b) = 0 := by
  cases a <;> cases b <;> simp_all [signOf]

/-! #### Parallel block layers and `embedState` control elimination -/

/-- Arrange a family of length-`L` gate sequences acting on pairwise disjoint wire sets into `L`
parallel quantum layers of depth `L`. -/
def parallelBlockLayers {α : Type*} {n L : ℕ} (S : List α)
    (f : α → Fin L → Cslib.Quantum.PlacedGate n)
    (hdisj : S.Pairwise fun a b => ∀ ℓ₁ ℓ₂ i j, (f a ℓ₁).wires i ≠ (f b ℓ₂).wires j) :
    LayeredQuantumCircuit n where
  layers := List.ofFn fun ℓ : Fin L =>
    ⟨S.map fun a => f a ℓ, List.pairwise_map.mpr (hdisj.imp fun h => h ℓ ℓ)⟩

theorem depth_parallelBlockLayers {α : Type*} {n L : ℕ} (S : List α)
    (f : α → Fin L → Cslib.Quantum.PlacedGate n)
    (hdisj : S.Pairwise fun a b => ∀ ℓ₁ ℓ₂ i j, (f a ℓ₁).wires i ≠ (f b ℓ₂).wires j) :
    (parallelBlockLayers S f hdisj).depth = L := by
  simp [parallelBlockLayers, LayeredQuantumCircuit.depth]

theorem maxArity_parallelBlockLayers {α : Type*} {n L r : ℕ} (S : List α)
    (f : α → Fin L → Cslib.Quantum.PlacedGate n)
    (hdisj : S.Pairwise fun a b => ∀ ℓ₁ ℓ₂ i j, (f a ℓ₁).wires i ≠ (f b ℓ₂).wires j)
    (harity : ∀ a ∈ S, ∀ ℓ, (f a ℓ).arity ≤ r) :
    (parallelBlockLayers S f hdisj).MaxArity r := by
  intro layer hlayer g hg
  simp only [parallelBlockLayers, List.mem_ofFn] at hlayer
  obtain ⟨ℓ, rfl⟩ := hlayer
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact harity a ha ℓ

private theorem flatMap_cons_commute_matrix {α β : Type*} {n : ℕ} (ls : List α) (S : List β)
    (g : α → Cslib.Quantum.PlacedGate n) (h : α → β → Cslib.Quantum.PlacedGate n)
    (hdisj : ∀ a₁ ∈ ls, ∀ a₂ ∈ ls, ∀ b ∈ S, ∀ i j, (g a₁).wires i ≠ (h a₂ b).wires j) :
    Cslib.Quantum.Circuit.matrix (ls.flatMap fun a => g a :: S.map (h a)) =
      Cslib.Quantum.Circuit.matrix ((ls.map g) ++ ls.flatMap fun a => S.map (h a)) := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    have hdisj' : ∀ a₁ ∈ ls, ∀ a₂ ∈ ls, ∀ b ∈ S, ∀ i j, (g a₁).wires i ≠ (h a₂ b).wires j :=
      fun a₁ ha₁ a₂ ha₂ => hdisj a₁ (List.mem_cons_of_mem a ha₁) a₂ (List.mem_cons_of_mem a ha₂)
    have h1 := ih hdisj'
    have hcomm : Cslib.Quantum.Circuit.matrix (S.map (h a) ++ ls.map g) =
        Cslib.Quantum.Circuit.matrix (ls.map g ++ S.map (h a)) := by
      refine circuit_matrix_commute_of_disjoint _ _ ?_
      intro g₁ hg₁ g₂ hg₂ i j
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp hg₂
      exact (hdisj a₁ (List.mem_cons_of_mem a ha₁) a List.mem_cons_self b hb j i).symm
    calc Cslib.Quantum.Circuit.matrix ((g a :: S.map (h a)) ++
            ls.flatMap fun a' => g a' :: S.map (h a'))
        = Cslib.Quantum.Circuit.matrix (ls.flatMap fun a' => g a' :: S.map (h a')) *
            Cslib.Quantum.Circuit.matrix (g a :: S.map (h a)) :=
          Cslib.Quantum.Circuit.matrix_append _ _
      _ = Cslib.Quantum.Circuit.matrix (ls.map g ++ ls.flatMap fun a' => S.map (h a')) *
            (Cslib.Quantum.Circuit.matrix (S.map (h a)) * (g a).matrix) := by
          rw [h1, Cslib.Quantum.Circuit.matrix_cons]
      _ = Cslib.Quantum.Circuit.matrix (ls.flatMap fun a' => S.map (h a')) *
            (Cslib.Quantum.Circuit.matrix (ls.map g) *
              Cslib.Quantum.Circuit.matrix (S.map (h a))) * (g a).matrix := by
          rw [Cslib.Quantum.Circuit.matrix_append]; group
      _ = Cslib.Quantum.Circuit.matrix (ls.flatMap fun a' => S.map (h a')) *
            Cslib.Quantum.Circuit.matrix (S.map (h a) ++ ls.map g) * (g a).matrix := by
          rw [Cslib.Quantum.Circuit.matrix_append]
      _ = Cslib.Quantum.Circuit.matrix (ls.flatMap fun a' => S.map (h a')) *
            Cslib.Quantum.Circuit.matrix (ls.map g ++ S.map (h a)) * (g a).matrix := by
          rw [hcomm]
      _ = Cslib.Quantum.Circuit.matrix
            (g a :: (ls.map g ++ (S.map (h a) ++ ls.flatMap fun a' => S.map (h a')))) := by
          simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_append]
          group

/-- Running `L` parallel layers across disjoint blocks has the exact same unitary matrix as
running each block's `L`-gate sequence sequentially. -/
theorem matrix_parallelBlockLayers_eq_flatMap {α : Type*} {n L : ℕ} (S : List α)
    (f : α → Fin L → Cslib.Quantum.PlacedGate n)
    (hdisj : S.Pairwise fun a b => ∀ ℓ₁ ℓ₂ i j, (f a ℓ₁).wires i ≠ (f b ℓ₂).wires j) :
    Cslib.Quantum.Circuit.matrix (parallelBlockLayers S f hdisj).toCircuit =
      Cslib.Quantum.Circuit.matrix (S.flatMap fun a => List.ofFn (f a)) := by
  have hto : ∀ (T : List α)
      (hT : T.Pairwise fun a b => ∀ ℓ₁ ℓ₂ i j, (f a ℓ₁).wires i ≠ (f b ℓ₂).wires j),
      (parallelBlockLayers T f hT).toCircuit =
        (List.finRange L).flatMap fun ℓ => T.map fun a => f a ℓ := fun T hT => by
    simp [parallelBlockLayers, LayeredQuantumCircuit.toCircuit, List.ofFn_eq_map,
      List.flatMap_map]
  rw [hto S hdisj]
  induction S with
  | nil =>
    have hnil : ((List.finRange L).flatMap fun _ : Fin L => ([] : List (PlacedGate n))) = [] := by
      simp
    simp [hnil]
  | cons a S ih =>
    obtain ⟨ha, hS⟩ := List.pairwise_cons.mp hdisj
    simp only [List.map_cons, List.flatMap_cons]
    have hstep := flatMap_cons_commute_matrix (List.finRange L) S (f a) (fun ℓ b => f b ℓ)
      (fun ℓ₁ _ ℓ₂ _ b hb i j => ha b hb ℓ₁ ℓ₂ i j)
    rw [hstep, Cslib.Quantum.Circuit.matrix_append, ih hS, ← Cslib.Quantum.Circuit.matrix_append,
      List.ofFn_eq_map]

/-- Control elimination for `gateControlledH` on a control wire `c` outside the embedded working
register `e`. -/
theorem eval_place2_controlledH_embedState {p N : ℕ} (e : Fin p ↪ Fin N) (z : Fin N → Bool)
    {c : Fin N} (hc : ∀ i, e i ≠ c) (q : Fin p) (φ : Qubits p) :
    (place2 gateControlledH (show c ≠ e q from (hc q).symm)).eval (embedState e z φ) =
      embedState e z (if z c then (place1 Cslib.Quantum.Gate.hadamard q).eval φ else φ) := by
  rw [← sum_smul_ket φ]
  simp only [map_sum, map_smul, embedState_ket]
  have hstep (w : Fin p → Bool) :
      (place2 gateControlledH (show c ≠ e q from (hc q).symm)).eval (ket (glue e w z)) =
        embedState e z (if z c then (place1 Cslib.Quantum.Gate.hadamard q).eval (ket w)
          else ket w) := by
    rw [gateControlledH, eval_place2_controlled_ket, glue_of_not e w z hc]
    cases hzc : z c
    · simp
    · simp only [↓reduceIte, eval_place1_hadamard_ket, glue_apply_emb, map_smul, map_add,
        embedState_ket]
      have hupd (b : Bool) : Function.update (glue e w z) (e q) b =
          glue e (Function.update w q b) z := by
        funext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          by_cases hiq : i = q
          · subst hiq; simp
          · rw [Function.update_of_ne (fun h => hiq (e.injective h)), glue_apply_emb,
              glue_apply_emb, Function.update_of_ne hiq]
        · push Not at hj
          rw [Function.update_of_ne (hj q).symm, glue_of_not e w z hj, glue_of_not e _ z hj]
      rw [hupd false, hupd true]
  simp only [hstep]
  cases z c <;> simp

/-- Control elimination for `cczGates` on a control wire `c` outside the embedded working register
`e`. -/
theorem eval_cczGates_embedState {p N : ℕ} (e : Fin p ↪ Fin N) (z : Fin N → Bool)
    {c : Fin N} (hc : ∀ i, e i ≠ c) {q₁ q₂ : Fin p} (hq : q₁ ≠ q₂) (φ : Qubits p) :
    Cslib.Quantum.Circuit.eval
        (cczGates (show c ≠ e q₁ from (hc q₁).symm) (show c ≠ e q₂ from (hc q₂).symm)
          (show e q₁ ≠ e q₂ from fun h => hq (e.injective h)))
        (embedState e z φ) =
      embedState e z (if z c then (place2 gateCZ hq).eval φ else φ) := by
  rw [← sum_smul_ket φ]
  simp only [map_sum, map_smul, embedState_ket]
  have hstep (w : Fin p → Bool) :
      Cslib.Quantum.Circuit.eval
          (cczGates (show c ≠ e q₁ from (hc q₁).symm) (show c ≠ e q₂ from (hc q₂).symm)
            (show e q₁ ≠ e q₂ from fun h => hq (e.injective h)))
          (ket (glue e w z)) =
        embedState e z (if z c then (place2 gateCZ hq).eval (ket w) else ket w) := by
    rw [eval_cczGates_ket, glue_of_not e w z hc, glue_apply_emb, glue_apply_emb]
    cases hzc : z c
    · simp
    · simp only [Bool.true_and, ↓reduceIte, eval_place2_cz_ket]
      cases w q₁ <;> cases w q₂ <;> simp
  simp only [hstep]
  cases z c <;> simp

/-- Control elimination for `toffoliGates` on a control wire `c` outside the embedded working
register `e`. -/
theorem eval_toffoliGates_embedState {p N : ℕ} (e : Fin p ↪ Fin N) (z : Fin N → Bool)
    {c : Fin N} (hc : ∀ i, e i ≠ c) {q₁ q₂ : Fin p} (hq : q₁ ≠ q₂) (φ : Qubits p) :
    Cslib.Quantum.Circuit.eval
        (toffoliGates (show c ≠ e q₁ from (hc q₁).symm) (show c ≠ e q₂ from (hc q₂).symm)
          (show e q₁ ≠ e q₂ from fun h => hq (e.injective h)))
        (embedState e z φ) =
      embedState e z (if z c then (place2 Cslib.Quantum.Gate.cnot hq).eval φ else φ) := by
  rw [← sum_smul_ket φ]
  simp only [map_sum, map_smul, embedState_ket]
  have hstep (w : Fin p → Bool) :
      Cslib.Quantum.Circuit.eval
          (toffoliGates (show c ≠ e q₁ from (hc q₁).symm) (show c ≠ e q₂ from (hc q₂).symm)
            (show e q₁ ≠ e q₂ from fun h => hq (e.injective h)))
          (ket (glue e w z)) =
        embedState e z
          (if z c then (place2 Cslib.Quantum.Gate.cnot hq).eval (ket w) else ket w) := by
    rw [eval_toffoliGates_ket, glue_of_not e w z hc, glue_apply_emb, glue_apply_emb]
    cases hzc : z c
    · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, embedState_ket]
      rw [← glue_apply_emb e w z q₂, Function.update_eq_self]
    · simp only [Bool.true_and, ↓reduceIte, eval_place2_cnot_ket, embedState_ket]
      congr 1
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        by_cases hi2 : i = q₂
        · subst hi2; simp
        · rw [Function.update_of_ne (fun h => hi2 (e.injective h)), glue_apply_emb,
            glue_apply_emb, Function.update_of_ne hi2]
      · push Not at hj
        rw [Function.update_of_ne (hj q₂).symm, glue_of_not e w z hj, glue_of_not e _ z hj]
  simp only [hstep]
  cases z c <;> simp

theorem eval_flatMap_embedState {α : Type*} {p N : ℕ} (e : Fin p ↪ Fin N) (z : Fin N → Bool)
    (S : List α) (ctrl : α → Cslib.Quantum.Circuit N) (work : α → Cslib.Quantum.Circuit p)
    (hstep : ∀ a ∈ S, ∀ φ : Qubits p,
      Cslib.Quantum.Circuit.eval (ctrl a) (embedState e z φ) =
        embedState e z (Cslib.Quantum.Circuit.eval (work a) φ))
    (φ : Qubits p) :
    Cslib.Quantum.Circuit.eval (S.flatMap ctrl) (embedState e z φ) =
      embedState e z (Cslib.Quantum.Circuit.eval (S.flatMap work) φ) := by
  induction S generalizing φ with
  | nil => simp
  | cons a S ih =>
    simp only [List.flatMap_cons, Cslib.Quantum.Circuit.eval_append]
    rw [hstep a List.mem_cons_self, ih (fun b hb => hstep b (List.mem_cons_of_mem a hb))]

/-- Partition a list of circuit blocks into active blocks (lifted along `e`) and disjoint blocks
(touching no wire in `range e`), commuting all active blocks to the front. -/
theorem circuit_matrix_partition_flatMap {α : Type*} {m N : ℕ} (e : Fin m ↪ Fin N)
    (S : List α) (p : α → Bool)
    (C : α → Cslib.Quantum.Circuit N) (A : α → Cslib.Quantum.Circuit m)
    (hact : ∀ a ∈ S, p a = true → C a = Cslib.Quantum.Circuit.mapWires e (A a))
    (hrest : ∀ a ∈ S, p a = false → ∀ g ∈ C a, ∀ i j, g.wires i ≠ e j) :
    Cslib.Quantum.Circuit.matrix (S.flatMap C) =
      Cslib.Quantum.Circuit.matrix
        (Cslib.Quantum.Circuit.mapWires e ((S.filter p).flatMap A) ++
          (S.filter (fun a => !p a)).flatMap C) ∧
      ∀ g ∈ (S.filter (fun a => !p a)).flatMap C, ∀ i j, g.wires i ≠ e j := by
  have hmap_append (X Y : Cslib.Quantum.Circuit m) :
      Cslib.Quantum.Circuit.mapWires e (X ++ Y) =
        Cslib.Quantum.Circuit.mapWires e X ++ Cslib.Quantum.Circuit.mapWires e Y :=
    List.map_append
  have hdisj_of_rest : ∀ g₁ ∈ (S.filter (fun a => !p a)).flatMap C, ∀ i j, g₁.wires i ≠ e j := by
    intro g₁ hg₁ i j
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg₁
    obtain ⟨haS, hpa⟩ := List.mem_filter.mp ha
    exact hrest a haS (by simpa using hpa) g₁ hg i j
  refine ⟨?_, hdisj_of_rest⟩
  clear hdisj_of_rest
  induction S with
  | nil => simp
  | cons a S ih =>
    have hact' : ∀ b ∈ S, p b = true → C b = Cslib.Quantum.Circuit.mapWires e (A b) :=
      fun b hb => hact b (List.mem_cons_of_mem a hb)
    have hrest' : ∀ b ∈ S, p b = false → ∀ g ∈ C b, ∀ i j, g.wires i ≠ e j :=
      fun b hb => hrest b (List.mem_cons_of_mem a hb)
    have hih := ih hact' hrest'
    cases hpa : p a
    · simp only [List.flatMap_cons, List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false]
      rw [Cslib.Quantum.Circuit.matrix_append, hih, ← Cslib.Quantum.Circuit.matrix_append]
      have hcomm : Cslib.Quantum.Circuit.matrix
          (C a ++ Cslib.Quantum.Circuit.mapWires e ((S.filter p).flatMap A)) =
          Cslib.Quantum.Circuit.matrix
            (Cslib.Quantum.Circuit.mapWires e ((S.filter p).flatMap A) ++ C a) := by
        refine circuit_matrix_commute_of_disjoint _ _ ?_
        intro g₁ hg₁ g₂ hg₂ i j
        obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂
        exact hrest a List.mem_cons_self hpa g₁ hg₁ i (g₂'.wires j)
      simp only [Cslib.Quantum.Circuit.matrix_append] at hcomm ⊢
      rw [mul_assoc, hcomm, ← mul_assoc]
    · simp only [List.flatMap_cons, List.filter_cons, hpa, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true]
      rw [hact a List.mem_cons_self hpa, Cslib.Quantum.Circuit.matrix_append, hih, hmap_append]
      simp only [Cslib.Quantum.Circuit.matrix_append, mul_assoc]

/-! #### Single-track `k`-hop entanglement-swapping chain -/

/-- Recursive `k`-hop single-track entanglement-swapping circuit on `2 * (k + 1)` qubits:
prepares `k + 1` Bell pairs on `(2i, 2i + 1)` and performs `k` intermediate Bell measurements
`H(2t + 1) · CNOT(2t + 1 → 2t + 2)` on pairs `(2t + 1, 2t + 2)`. -/
noncomputable def swapChainCircuit : (k : ℕ) → Cslib.Quantum.Circuit (2 * (k + 1))
  | 0 =>
    [ place1 Cslib.Quantum.Gate.hadamard 0,
      place2 Cslib.Quantum.Gate.cnot (by decide : (0 : Fin 2) ≠ 1) ]
  | k + 1 =>
    (swapChainCircuit k).mapWires (Fin.castLEEmb (by omega : 2 * (k + 1) ≤ 2 * (k + 2))) ++
      [ place1 Cslib.Quantum.Gate.hadamard ⟨2 * k + 2, by omega⟩,
        place2 Cslib.Quantum.Gate.cnot (show (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) ≠
          ⟨2 * k + 3, by omega⟩ by intro h; simp at h),
        place2 Cslib.Quantum.Gate.cnot (show (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠
          ⟨2 * k + 2, by omega⟩ by intro h; simp at h),
        place1 Cslib.Quantum.Gate.hadamard ⟨2 * k + 1, by omega⟩ ]

/-- Accumulated `Z`-syndrome parity `⨁_{t < k} y(2t + 1)` along a `k`-hop single-track chain. -/
@[expose] def swapChainZSum : (k : ℕ) → (Fin (2 * (k + 1)) → Bool) → Bool
  | 0, _ => false
  | k + 1, y =>
    xor (swapChainZSum k (fun i => y ⟨i.1, by omega⟩)) (y ⟨2 * k + 1, by omega⟩)

/-- Accumulated `X`-syndrome parity `⨁_{t < k} y(2t + 2)` along a `k`-hop single-track chain. -/
@[expose] def swapChainXSum : (k : ℕ) → (Fin (2 * (k + 1)) → Bool) → Bool
  | 0, _ => false
  | k + 1, y =>
    xor (swapChainXSum k (fun i => y ⟨i.1, by omega⟩)) (y ⟨2 * k + 2, by omega⟩)

/-- Replace the two endpoint bits `0` and `2 * k + 1` of a `k`-hop chain string `y` with
`bL` and `bR`. -/
@[expose] def setChainEnds {k : ℕ} (y : Fin (2 * (k + 1)) → Bool) (bL bR : Bool) :
    Fin (2 * (k + 1)) → Bool :=
  Function.update (Function.update y ⟨0, by omega⟩ bL) ⟨2 * k + 1, by omega⟩ bR

/-- **Exact entanglement-swapping induction on a `k`-hop chain**: for any fixed intermediate
Bell-measurement outcomes, the conditional unnormalized state on the two endpoints `(0, 2k + 1)`
is proportional to `(I ⊗ X^{xSum} Z^{zSum}) |Φ⁺⟩`. -/
theorem eval_swapChainCircuit_zero (k : ℕ) (y : Fin (2 * (k + 1)) → Bool) :
    ∃ c : ℂ, ∀ bL bR : Bool,
      ((swapChainCircuit k).run (fun _ => false)).ofLp (setChainEnds y bL bR) =
        if bR = xor bL (swapChainXSum k y) then c * signOf (bL && swapChainZSum k y) else 0 := by
  induction k with
  | zero =>
    refine ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), fun bL bR => ?_⟩
    simp only [swapChainCircuit, Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_cons,
      Cslib.Quantum.Circuit.eval_nil, eval_place2_cnot_apply, eval_place1_hadamard_apply,
      ket_apply, swapChainXSum, swapChainZSum, Bool.xor_false, Bool.and_false, signOf_false,
      mul_one]
    have h0 : setChainEnds y bL bR 0 = bL := by
      simp [setChainEnds, Function.update]
    have h1 : setChainEnds y bL bR 1 = bR := by
      simp [setChainEnds, Function.update]
    have huf : Function.update (Function.update (setChainEnds y bL bR) 1 (xor bR bL)) 0 false =
        (fun _ => false) ↔ bR = bL := by
      constructor
      · intro h
        have h1' := congrFun h 1
        simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self] at h1'
        cases bL <;> cases bR <;> simp_all
      · intro h; subst h; funext i; fin_cases i <;> simp [Function.update]
    have hut : Function.update (Function.update (setChainEnds y bL bR) 1 (xor bR bL)) 0 true ≠
        (fun _ => false) := by
      intro h; have h0' := congrFun h 0; simp at h0'
    rw [h0, h1, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), h0]
    rw [if_congr huf rfl rfl, ite_eq_right hut]
    cases bL <;> cases bR <;> simp
  | succ k ih =>
    let ePref : Fin (2 * (k + 1)) ↪ Fin (2 * (k + 2)) :=
      Fin.castLEEmb (by omega : 2 * (k + 1) ≤ 2 * (k + 2))
    let yPref : Fin (2 * (k + 1)) → Bool := fun i => y (ePref i)
    obtain ⟨c, hc⟩ := ih yPref
    let ak : Bool := y ⟨2 * k + 1, by omega⟩
    let bk : Bool := y ⟨2 * k + 2, by omega⟩
    refine ⟨c * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        signOf (swapChainXSum k yPref && ak), fun bL bR => ?_⟩
    set w := setChainEnds y bL bR with hw_def
    have hrun : (swapChainCircuit (k + 1)).run (fun _ => false) =
        (place1 Cslib.Quantum.Gate.hadamard ⟨2 * k + 1, by omega⟩).eval
          ((place2 Cslib.Quantum.Gate.cnot (show (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠
              ⟨2 * k + 2, by omega⟩ by intro h; simp at h)).eval
            ((place2 Cslib.Quantum.Gate.cnot (show (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) ≠
                ⟨2 * k + 3, by omega⟩ by intro h; simp at h)).eval
              ((place1 Cslib.Quantum.Gate.hadamard ⟨2 * k + 2, by omega⟩).eval
                (((swapChainCircuit k).mapWires ePref).run (fun _ => false))))) := by
      simp only [swapChainCircuit, Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_append,
        Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
      rfl
    rw [hrun]
    simp only [eval_place1_hadamard_apply, eval_place2_cnot_apply]
    have hpref_eval (z : Fin (2 * (k + 2)) → Bool) :
        (((swapChainCircuit k).mapWires ePref).run (fun _ => false)).ofLp z =
          if (z ⟨2 * k + 2, by omega⟩ = false ∧ z ⟨2 * k + 3, by omega⟩ = false) then
            ((swapChainCircuit k).run (fun _ => false)).ofLp (z ∘ ePref)
          else 0 := by
      rw [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_ket_apply,
        Cslib.Quantum.Circuit.matrix_mapWires, Cslib.Quantum.Circuit.run,
        Cslib.Quantum.Circuit.eval_ket_apply]
      have hag : AgreeOff ePref z (fun _ => false) ↔
          (z ⟨2 * k + 2, by omega⟩ = false ∧ z ⟨2 * k + 3, by omega⟩ = false) := by
        constructor
        · intro h
          refine ⟨h ⟨2 * k + 2, by omega⟩ (fun i hi => by
              have := congrArg Fin.val hi; simp [ePref] at this; omega),
            h ⟨2 * k + 3, by omega⟩ (fun i hi => by
              have := congrArg Fin.val hi; simp [ePref] at this; omega)⟩
        · rintro ⟨h2, h3⟩ j hj
          have hge : 2 * (k + 1) ≤ j.1 := by
            by_contra hlt
            exact hj ⟨j.1, by omega⟩ (Fin.ext rfl)
          have hcases : j = ⟨2 * k + 2, by omega⟩ ∨ j = ⟨2 * k + 3, by omega⟩ := by
            rcases (show j.1 = 2 * k + 2 ∨ j.1 = 2 * k + 3 by omega) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          rcases hcases with h | h <;> rwa [h]
      rw [if_congr hag rfl rfl]
      rfl
    have hne_1_end : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * (k + 1) + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne_1_0 : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne_2_end : (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * (k + 1) + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne_2_0 : (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hw_2k1 : w ⟨2 * k + 1, by omega⟩ = ak := by
      rw [hw_def, setChainEnds, Function.update_of_ne hne_1_end, Function.update_of_ne hne_1_0]
    have hw_2k2 : w ⟨2 * k + 2, by omega⟩ = bk := by
      rw [hw_def, setChainEnds, Function.update_of_ne hne_2_end, Function.update_of_ne hne_2_0]
    have hw_2k3 : w ⟨2 * k + 3, by omega⟩ = bR := by
      have hidx : (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 2))) = ⟨2 * (k + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hw_def, setChainEnds, Function.update_self]
    have hcomp (bit1 bit2 : Bool) :
        let u1 := Function.update w ⟨2 * k + 1, by omega⟩ bit1
        let u2 := Function.update u1 ⟨2 * k + 2, by omega⟩
          (xor (u1 ⟨2 * k + 2, by omega⟩) (u1 ⟨2 * k + 1, by omega⟩))
        let u3 := Function.update u2 ⟨2 * k + 3, by omega⟩
          (xor (u2 ⟨2 * k + 3, by omega⟩) (u2 ⟨2 * k + 2, by omega⟩))
        let u4 := Function.update u3 ⟨2 * k + 2, by omega⟩ bit2
        u4 ∘ ePref = setChainEnds yPref bL bit1 ∧
          u4 ⟨2 * k + 2, by omega⟩ = bit2 ∧
          u4 ⟨2 * k + 3, by omega⟩ = xor bR (xor bk bit1) ∧
          u3 ⟨2 * k + 2, by omega⟩ = xor bk bit1 := by
      dsimp only
      have hu1_2 : Function.update w ⟨2 * k + 1, by omega⟩ bit1 ⟨2 * k + 2, by omega⟩ = bk := by
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this), hw_2k2]
      have hu1_1 : Function.update w ⟨2 * k + 1, by omega⟩ bit1 ⟨2 * k + 1, by omega⟩ = bit1 :=
        Function.update_self ..
      have hu2_2 : Function.update (Function.update w ⟨2 * k + 1, by omega⟩ bit1)
          ⟨2 * k + 2, by omega⟩ (xor bk bit1) ⟨2 * k + 2, by omega⟩ = xor bk bit1 :=
        Function.update_self ..
      have hu2_3 : Function.update (Function.update w ⟨2 * k + 1, by omega⟩ bit1)
          ⟨2 * k + 2, by omega⟩ (xor bk bit1) ⟨2 * k + 3, by omega⟩ = bR := by
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this),
          Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this), hw_2k3]
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i
        have hi2 : ePref i ≠ ⟨2 * k + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [ePref] at this; omega
        have hi3 : ePref i ≠ ⟨2 * k + 3, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [ePref] at this; omega
        simp only [Function.comp_apply, Function.update_of_ne hi2, Function.update_of_ne hi3]
        by_cases hlast : i = ⟨2 * k + 1, by omega⟩
        · subst hlast
          have he : ePref ⟨2 * k + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩ := rfl
          rw [he, Function.update_self]; simp [setChainEnds]
        · have hne1 : ePref i ≠ ⟨2 * k + 1, by omega⟩ := fun h =>
            hlast (Fin.ext (by simpa [ePref] using congrArg Fin.val h))
          rw [Function.update_of_ne hne1]
          by_cases h0 : i = ⟨0, by omega⟩
          · subst h0
            have hneR : (⟨0, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * (k + 1) + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp at this
            rw [hw_def, setChainEnds, setChainEnds, Function.update_of_ne hlast]
            change Function.update (Function.update y ⟨0, by omega⟩ bL)
                ⟨2 * (k + 1) + 1, by omega⟩ bR ⟨0, by omega⟩ = _
            rw [Function.update_of_ne hneR, Function.update_self, Function.update_self]
          · have hne0 : ePref i ≠ ⟨0, by omega⟩ := fun h =>
              h0 (Fin.ext (by simpa [ePref] using congrArg Fin.val h))
            have hneR : ePref i ≠ ⟨2 * (k + 1) + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp [ePref] at this; omega
            rw [hw_def, setChainEnds, setChainEnds, Function.update_of_ne hneR,
              Function.update_of_ne hne0, Function.update_of_ne hlast, Function.update_of_ne h0]
      · exact Function.update_self ..
      · rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this),
          Function.update_self, hu1_2, hu1_1, hu2_3, hu2_2]
      · rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this),
          hu1_2, hu1_1, Function.update_self]
    simp only [hpref_eval, (hcomp false false).1, (hcomp false false).2.1,
      (hcomp false false).2.2.1, (hcomp false false).2.2.2, (hcomp false true).1,
      (hcomp false true).2.1, (hcomp false true).2.2.1, (hcomp true false).1,
      (hcomp true false).2.1, (hcomp true false).2.2.1, (hcomp true false).2.2.2,
      (hcomp true true).1, (hcomp true true).2.1, (hcomp true true).2.2.1, hw_2k1, hc]
    simp only [swapChainXSum, swapChainZSum]
    change _ = if bR = xor bL (xor (swapChainXSum k yPref) bk) then
        c * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          signOf (swapChainXSum k yPref && ak) * signOf (bL && xor (swapChainZSum k yPref) ak)
      else 0
    cases bL <;> cases bR <;> cases ak <;> cases bk <;>
      cases swapChainXSum k yPref <;> cases swapChainZSum k yPref <;>
      simp [signOf] <;> ring

/-- Staged Bell-preparation circuit for a `k`-hop single-track chain. -/
noncomputable def swapChainBellPrep (k : ℕ) : Cslib.Quantum.Circuit (2 * (k + 1)) :=
  (List.finRange (k + 1)).flatMap fun i =>
    [ place1 Cslib.Quantum.Gate.hadamard ⟨2 * i.1, by omega⟩,
      place2 Cslib.Quantum.Gate.cnot
        (show (⟨2 * i.1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * i.1 + 1, by omega⟩ by
          intro h; simp at h) ]

/-- Staged intermediate swap CNOTs for a `k`-hop single-track chain. -/
noncomputable def swapChainCNOTs (k : ℕ) : Cslib.Quantum.Circuit (2 * (k + 1)) :=
  (List.finRange k).map fun t =>
    place2 Cslib.Quantum.Gate.cnot
      (show (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * t.1 + 2, by omega⟩ by
        intro h; simp at h)

/-- Staged intermediate swap Hadamards for a `k`-hop single-track chain. -/
noncomputable def swapChainHs (k : ℕ) : Cslib.Quantum.Circuit (2 * (k + 1)) :=
  (List.finRange k).map fun t =>
    place1 Cslib.Quantum.Gate.hadamard ⟨2 * t.1 + 1, by omega⟩

/-- The recursive `swapChainCircuit k` has the exact same unitary matrix as running all Bell
preparations first, then all swap CNOTs, then all swap Hadamards. -/
theorem matrix_swapChainCircuit_eq_staged (k : ℕ) :
    Cslib.Quantum.Circuit.matrix (swapChainCircuit k) =
      Cslib.Quantum.Circuit.matrix (swapChainBellPrep k ++ swapChainCNOTs k ++ swapChainHs k) := by
  induction k with
  | zero =>
    simp [swapChainCircuit, swapChainBellPrep, swapChainCNOTs, swapChainHs, List.finRange_succ]
  | succ k ih =>
    let e : Fin (2 * (k + 1)) ↪ Fin (2 * (k + 2)) :=
      Fin.castLEEmb (by omega : 2 * (k + 1) ≤ 2 * (k + 2))
    let bellNew : Cslib.Quantum.Circuit (2 * (k + 2)) :=
      [ place1 Cslib.Quantum.Gate.hadamard ⟨2 * k + 2, by omega⟩,
        place2 Cslib.Quantum.Gate.cnot
          (show (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * k + 3, by omega⟩ by
            intro h; simp at h) ]
    let cnotNew : Cslib.Quantum.Circuit (2 * (k + 2)) :=
      [ place2 Cslib.Quantum.Gate.cnot
          (show (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * k + 2, by omega⟩ by
            intro h; simp at h) ]
    let hNew : Cslib.Quantum.Circuit (2 * (k + 2)) :=
      [ place1 Cslib.Quantum.Gate.hadamard ⟨2 * k + 1, by omega⟩ ]
    have hmap_mat (C₁ C₂ : Cslib.Quantum.Circuit (2 * (k + 1)))
        (h : Cslib.Quantum.Circuit.matrix C₁ = Cslib.Quantum.Circuit.matrix C₂) :
        Cslib.Quantum.Circuit.matrix (C₁.mapWires e) =
          Cslib.Quantum.Circuit.matrix (C₂.mapWires e) := by
      apply Subtype.ext; ext y x
      rw [Cslib.Quantum.Circuit.matrix_mapWires, Cslib.Quantum.Circuit.matrix_mapWires, h]
    have hbell_eq : swapChainBellPrep (k + 1) = (swapChainBellPrep k).mapWires e ++ bellNew := by
      conv_lhs => rw [swapChainBellPrep, List.finRange_succ_last, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
      rw [swapChainBellPrep, Cslib.Quantum.Circuit.mapWires, List.map_flatMap]
      congr 1
      · refine List.flatMap_congr fun i _ => ?_
        simp only [List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires,
          place1, place2, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
        constructor
        · ext j; fin_cases j; rfl
        · ext j; fin_cases j <;> rfl
    have hcnot_eq : swapChainCNOTs (k + 1) = (swapChainCNOTs k).mapWires e ++ cnotNew := by
      conv_lhs => rw [swapChainCNOTs, List.finRange_succ_last, List.map_append, List.map_cons,
        List.map_nil, List.map_map]
      rw [swapChainCNOTs, Cslib.Quantum.Circuit.mapWires, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, PlacedGate.mapWires, place2, PlacedGate.mk.injEq,
        heq_eq_eq, true_and]
      ext j; fin_cases j <;> rfl
    have hh_eq : swapChainHs (k + 1) = (swapChainHs k).mapWires e ++ hNew := by
      conv_lhs => rw [swapChainHs, List.finRange_succ_last, List.map_append, List.map_cons,
        List.map_nil, List.map_map]
      rw [swapChainHs, Cslib.Quantum.Circuit.mapWires, List.map_map]
      congr 1
    have hcomm_bell : Cslib.Quantum.Circuit.matrix
        (((swapChainCNOTs k).mapWires e ++ (swapChainHs k).mapWires e) ++ bellNew) =
        Cslib.Quantum.Circuit.matrix
          (bellNew ++ ((swapChainCNOTs k).mapWires e ++ (swapChainHs k).mapWires e)) := by
      refine circuit_matrix_commute_of_disjoint _ _ ?_
      intro g₁ hg₁ g₂ hg₂ i j
      have h1 : (g₁.wires i).1 < 2 * (k + 1) := by
        rcases List.mem_append.mp hg₁ with h | h <;>
          (obtain ⟨g', _, rfl⟩ := List.mem_map.mp h; exact (g'.wires i).2)
      have h2 : 2 * k + 2 ≤ (g₂.wires j).1 := by
        simp only [bellNew, List.mem_cons, List.not_mem_nil, or_false] at hg₂
        rcases hg₂ with rfl | rfl
        · fin_cases j
          change 2 * k + 2 ≤ 2 * k + 2
          omega
        · fin_cases j
          · change 2 * k + 2 ≤ 2 * k + 2
            omega
          · change 2 * k + 2 ≤ 2 * k + 3
            omega
      intro heq; have := congrArg Fin.val heq; omega
    have hcomm_cnot : Cslib.Quantum.Circuit.matrix ((swapChainHs k).mapWires e ++ cnotNew) =
        Cslib.Quantum.Circuit.matrix (cnotNew ++ (swapChainHs k).mapWires e) := by
      refine circuit_matrix_commute_of_disjoint _ _ ?_
      intro g₁ hg₁ g₂ hg₂ i j
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
      simp only [cnotNew, List.mem_singleton] at hg₂
      subst hg₂
      have ht := t.2
      have h1 :
          (((place1 Cslib.Quantum.Gate.hadamard ⟨2 * t.1 + 1, by omega⟩).mapWires e).wires i).1 =
            2 * t.1 + 1 := by
        fin_cases i; rfl
      have h2 : ((place2 Cslib.Quantum.Gate.cnot
          (show (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * k + 2, by omega⟩ by
            intro h; simp at h)).wires j).1 = 2 * k + 1 ∨
          ((place2 Cslib.Quantum.Gate.cnot
          (show (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 2))) ≠ ⟨2 * k + 2, by omega⟩ by
            intro h; simp at h)).wires j).1 = 2 * k + 2 := by
        fin_cases j
        · left; rfl
        · right; rfl
      intro heq
      have hval := congrArg Fin.val heq
      omega
    have hstep_append : swapChainCircuit (k + 1) =
        (swapChainCircuit k).mapWires e ++ (bellNew ++ cnotNew ++ hNew) := rfl
    have ih_map := hmap_mat _ _ ih
    rw [hstep_append, hbell_eq, hcnot_eq, hh_eq]
    simp only [Cslib.Quantum.Circuit.matrix_append] at hcomm_bell hcomm_cnot ⊢
    rw [ih_map]
    have hmap_app (X Y : Cslib.Quantum.Circuit (2 * (k + 1))) :
        (X ++ Y).mapWires e = X.mapWires e ++ Y.mapWires e := List.map_append
    simp only [hmap_app, Cslib.Quantum.Circuit.matrix_append]
    calc Cslib.Quantum.Circuit.matrix hNew *
          (Cslib.Quantum.Circuit.matrix cnotNew * Cslib.Quantum.Circuit.matrix bellNew) *
          (Cslib.Quantum.Circuit.matrix ((swapChainHs k).mapWires e) *
            (Cslib.Quantum.Circuit.matrix ((swapChainCNOTs k).mapWires e) *
              Cslib.Quantum.Circuit.matrix ((swapChainBellPrep k).mapWires e)))
        = Cslib.Quantum.Circuit.matrix hNew * Cslib.Quantum.Circuit.matrix cnotNew *
            (Cslib.Quantum.Circuit.matrix bellNew *
              (Cslib.Quantum.Circuit.matrix ((swapChainHs k).mapWires e) *
                Cslib.Quantum.Circuit.matrix ((swapChainCNOTs k).mapWires e))) *
            Cslib.Quantum.Circuit.matrix ((swapChainBellPrep k).mapWires e) := by group
      _ = Cslib.Quantum.Circuit.matrix hNew *
            (Cslib.Quantum.Circuit.matrix cnotNew *
              Cslib.Quantum.Circuit.matrix ((swapChainHs k).mapWires e)) *
            Cslib.Quantum.Circuit.matrix ((swapChainCNOTs k).mapWires e) *
            (Cslib.Quantum.Circuit.matrix bellNew *
              Cslib.Quantum.Circuit.matrix ((swapChainBellPrep k).mapWires e)) := by
          rw [hcomm_bell]; group
      _ = Cslib.Quantum.Circuit.matrix hNew *
            (Cslib.Quantum.Circuit.matrix ((swapChainHs k).mapWires e) *
              Cslib.Quantum.Circuit.matrix cnotNew) *
            Cslib.Quantum.Circuit.matrix ((swapChainCNOTs k).mapWires e) *
            (Cslib.Quantum.Circuit.matrix bellNew *
              Cslib.Quantum.Circuit.matrix ((swapChainBellPrep k).mapWires e)) := by
          rw [hcomm_cnot]
      _ = _ := by group

/-! #### Exact 4-qubit Magic-Square measurement with arbitrary Pauli frame -/

/-- Unnormalized 4-qubit Pauli-frame Bell state
`∑_{a, b} (-1)^{a F.z1 ⊕ b F.z2} |a, b, a ⊕ F.x1, b ⊕ F.x2⟩`. -/
noncomputable def frameBellState (F : PauliFrame) : Qubits 4 :=
  WithLp.toLp 2 fun w =>
    if w 2 = xor (w 0) F.x1 ∧ w 3 = xor (w 1) F.x2 then
      signOf (xor (w 0 && F.z1) (w 1 && F.z2))
    else 0

theorem frameBellState_apply (F : PauliFrame) (w : Fin 4 → Bool) :
    (frameBellState F).ofLp w =
      if w 2 = xor (w 0) F.x1 ∧ w 3 = xor (w 1) F.x2 then
        signOf (xor (w 0 && F.z1) (w 1 && F.z2))
      else 0 := by
  rfl

private theorem frameBellState_vec4 (F : PauliFrame) (a b c d : Bool) :
    (frameBellState F).ofLp ![a, b, c, d] =
      if c = xor a F.x1 ∧ d = xor b F.x2 then
        signOf (xor (a && F.z1) (b && F.z2))
      else 0 := by
  rfl

/-- Alice's two-qubit Magic-Square measurement unitary for row `r` on wires `(0, 1)`. -/
noncomputable def aliceMeasCircuit (r : Fin 3) : Cslib.Quantum.Circuit 4 :=
  match r with
  | 0 => [place1 Cslib.Quantum.Gate.hadamard 0, place1 Cslib.Quantum.Gate.hadamard 1]
  | 1 => []
  | 2 => [place2 gateCZ (by decide : (0 : Fin 4) ≠ 1),
          place1 Cslib.Quantum.Gate.hadamard 0,
          place1 Cslib.Quantum.Gate.hadamard 1]

/-- Bob's two-qubit Magic-Square measurement unitary for column `c` on wires `(2, 3)`. -/
noncomputable def bobMeasCircuit (c : Fin 3) : Cslib.Quantum.Circuit 4 :=
  match c with
  | 0 => [place1 Cslib.Quantum.Gate.hadamard 2]
  | 1 => [place1 Cslib.Quantum.Gate.hadamard 3]
  | 2 => [place2 Cslib.Quantum.Gate.cnot (by decide : (2 : Fin 4) ≠ 3),
          place1 Cslib.Quantum.Gate.hadamard 2]

/-- Combined 4-qubit Magic-Square measurement circuit for `(r, c)`. -/
noncomputable def msMeasCircuit (r c : Fin 3) : Cslib.Quantum.Circuit 4 :=
  aliceMeasCircuit r ++ bobMeasCircuit c

private theorem eval_aliceMeasCircuit_apply (r : Fin 3) (ψ : Qubits 4) (w : Fin 4 → Bool) :
    ((aliceMeasCircuit r).eval ψ).ofLp w =
      match r with
      | 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 *
          ∑ a : Bool, ∑ b : Bool,
            signOf (xor (w 0 && a) (w 1 && b)) * ψ.ofLp ![a, b, w 2, w 3]
      | 1 => ψ.ofLp ![w 0, w 1, w 2, w 3]
      | 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 *
          ∑ a : Bool, ∑ b : Bool,
            signOf (xor (xor (w 0 && a) (w 1 && b)) (a && b)) * ψ.ofLp ![a, b, w 2, w 3] := by
  have heq4 (a b : Bool) : Function.update (Function.update w 1 b) 0 a = ![a, b, w 2, w 3] := by
    funext i; fin_cases i <;> simp [Function.update]
  have hw4 : w = ![w 0, w 1, w 2, w 3] := by
    funext i; fin_cases i <;> rfl
  fin_cases r
  · simp only [aliceMeasCircuit, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
      eval_place1_hadamard_apply, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), heq4,
      Fintype.sum_bool, signOf_xor]
    cases w 0 <;> cases w 1 <;> simp [signOf] <;> ring
  · simp only [aliceMeasCircuit, Cslib.Quantum.Circuit.eval_nil]
    exact congrArg ψ.ofLp hw4
  · simp only [aliceMeasCircuit, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
      eval_place1_hadamard_apply, eval_place2_cz_apply,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), heq4, Fintype.sum_bool, signOf_xor,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    cases w 0 <;> cases w 1 <;> simp [signOf] <;> ring

private theorem eval_msMeasCircuit_apply (r c : Fin 3) (F : PauliFrame) (w : Fin 4 → Bool) :
    ((msMeasCircuit r c).eval (frameBellState F)).ofLp w =
      match c with
      | 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ∑ d : Bool, signOf (w 2 && d) *
            ((aliceMeasCircuit r).eval (frameBellState F)).ofLp ![w 0, w 1, d, w 3]
      | 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ∑ d : Bool, signOf (w 3 && d) *
            ((aliceMeasCircuit r).eval (frameBellState F)).ofLp ![w 0, w 1, w 2, d]
      | 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ∑ d : Bool, signOf (w 2 && d) *
            ((aliceMeasCircuit r).eval (frameBellState F)).ofLp ![w 0, w 1, d, xor (w 3) d] := by
  rw [msMeasCircuit, Cslib.Quantum.Circuit.eval_append]
  have hu2 (d : Bool) : Function.update w 2 d = ![w 0, w 1, d, w 3] := by
    funext i; fin_cases i <;> simp [Function.update]
  have hu3 (d : Bool) : Function.update w 3 d = ![w 0, w 1, w 2, d] := by
    funext i; fin_cases i <;> simp [Function.update]
  have hu23 (d : Bool) :
      Function.update (Function.update w 2 d) 3
        (xor (Function.update w 2 d 3) (Function.update w 2 d 2)) =
      ![w 0, w 1, d, xor (w 3) d] := by
    funext i; fin_cases i <;> simp [Function.update]
  fin_cases c
  · simp only [bobMeasCircuit, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
      eval_place1_hadamard_apply, hu2, Fintype.sum_bool]
    cases w 2 <;> simp [signOf] <;> ring
  · simp only [bobMeasCircuit, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
      eval_place1_hadamard_apply, hu3, Fintype.sum_bool]
    cases w 3 <;> simp [signOf] <;> ring
  · simp only [bobMeasCircuit, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
      eval_place1_hadamard_apply, eval_place2_cnot_apply, hu23, Fintype.sum_bool]
    cases w 2 <;> simp [signOf] <;> ring

private theorem vec4_0 (a b c d : Bool) : (![a, b, c, d] : Fin 4 → Bool) 0 = a := rfl
private theorem vec4_1 (a b c d : Bool) : (![a, b, c, d] : Fin 4 → Bool) 1 = b := rfl
private theorem vec4_2 (a b c d : Bool) : (![a, b, c, d] : Fin 4 → Bool) 2 = c := rfl
private theorem vec4_3 (a b c d : Bool) : (![a, b, c, d] : Fin 4 → Bool) 3 = d := rfl

private theorem sum_collapse_c0 (C : ℂ) (g1 : Bool → ℂ) (g2 g3 : Bool → Bool → ℂ)
    (w3 x1 x2 : Bool) :
    (∑ d : Bool, g1 d * (C * ∑ a : Bool, ∑ b : Bool, g2 a b *
      if d = xor a x1 ∧ w3 = xor b x2 then g3 a b else 0)) =
    C * (g1 (xor false x1) * g2 false (xor w3 x2) * g3 false (xor w3 x2) +
         g1 (xor true x1) * g2 true (xor w3 x2) * g3 true (xor w3 x2)) := by
  have hterm (d a b : Bool) :
      g1 d * (g2 a b * (if d = xor a x1 ∧ w3 = xor b x2 then g3 a b else 0)) =
        if d = xor a x1 ∧ b = xor w3 x2 then g1 d * g2 a b * g3 a b else 0 := by
    have hiff : (d = xor a x1 ∧ w3 = xor b x2) ↔ (d = xor a x1 ∧ b = xor w3 x2) := by
      revert d a b w3 x1 x2; decide
    rw [if_congr hiff rfl rfl]
    split_ifs <;> ring
  have hpull : (∑ d : Bool, g1 d * (C * ∑ a : Bool, ∑ b : Bool, g2 a b *
        if d = xor a x1 ∧ w3 = xor b x2 then g3 a b else 0)) =
      C * ∑ a : Bool, ∑ d : Bool, ∑ b : Bool,
        if d = xor a x1 ∧ b = xor w3 x2 then g1 d * g2 a b * g3 a b else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, mul_comm (g1 d), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => hterm d a b
  rw [hpull]
  congr 1
  have hinner (a : Bool) :
      (∑ d : Bool, ∑ b : Bool,
        if d = xor a x1 ∧ b = xor w3 x2 then g1 d * g2 a b * g3 a b else 0) =
      g1 (xor a x1) * g2 a (xor w3 x2) * g3 a (xor w3 x2) := by
    rw [Finset.sum_eq_single (xor a x1)]
    · rw [Finset.sum_eq_single (xor w3 x2)]
      · simp
      · intro b _ hb; exact ite_eq_right (fun h => hb h.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d _ hd; refine Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => hd h.1)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Fintype.sum_bool, add_comm]

private theorem sum_collapse_c1 (C : ℂ) (g1 : Bool → ℂ) (g2 g3 : Bool → Bool → ℂ)
    (w2 x1 x2 : Bool) :
    (∑ d : Bool, g1 d * (C * ∑ a : Bool, ∑ b : Bool, g2 a b *
      if w2 = xor a x1 ∧ d = xor b x2 then g3 a b else 0)) =
    C * (g1 (xor false x2) * g2 (xor w2 x1) false * g3 (xor w2 x1) false +
         g1 (xor true x2) * g2 (xor w2 x1) true * g3 (xor w2 x1) true) := by
  have hterm (d a b : Bool) :
      g1 d * (g2 a b * (if w2 = xor a x1 ∧ d = xor b x2 then g3 a b else 0)) =
        if a = xor w2 x1 ∧ d = xor b x2 then g1 d * g2 a b * g3 a b else 0 := by
    have hiff : (w2 = xor a x1 ∧ d = xor b x2) ↔ (a = xor w2 x1 ∧ d = xor b x2) := by
      revert d a b w2 x1 x2; decide
    rw [if_congr hiff rfl rfl]
    split_ifs <;> ring
  have hpull : (∑ d : Bool, g1 d * (C * ∑ a : Bool, ∑ b : Bool, g2 a b *
        if w2 = xor a x1 ∧ d = xor b x2 then g3 a b else 0)) =
      C * ∑ d : Bool, ∑ a : Bool, ∑ b : Bool,
        if a = xor w2 x1 ∧ d = xor b x2 then g1 d * g2 a b * g3 a b else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, mul_comm (g1 d), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => hterm d a b
  rw [hpull]
  congr 1
  have hswap : (∑ d : Bool, ∑ a : Bool, ∑ b : Bool,
        if a = xor w2 x1 ∧ d = xor b x2 then g1 d * g2 a b * g3 a b else 0) =
      ∑ b : Bool, ∑ d : Bool, ∑ a : Bool,
        if a = xor w2 x1 ∧ d = xor b x2 then g1 d * g2 a b * g3 a b else 0 := by
    calc _ = ∑ d : Bool, ∑ b : Bool, ∑ a : Bool,
            if a = xor w2 x1 ∧ d = xor b x2 then g1 d * g2 a b * g3 a b else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  have hinner (b : Bool) :
      (∑ d : Bool, ∑ a : Bool,
        if a = xor w2 x1 ∧ d = xor b x2 then g1 d * g2 a b * g3 a b else 0) =
      g1 (xor b x2) * g2 (xor w2 x1) b * g3 (xor w2 x1) b := by
    rw [Finset.sum_eq_single (xor b x2)]
    · rw [Finset.sum_eq_single (xor w2 x1)]
      · simp
      · intro a _ ha; exact ite_eq_right (fun h => ha h.1)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d _ hd; refine Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hd h.2)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Fintype.sum_bool, add_comm]

private theorem sum_collapse_c2 (C : ℂ) (g1 : Bool → ℂ) (g2 g3 : Bool → Bool → ℂ)
    (w3 x1 x2 : Bool) :
    (∑ d : Bool, g1 d * (C * ∑ a : Bool, ∑ b : Bool, g2 a b *
      if d = xor a x1 ∧ xor w3 d = xor b x2 then g3 a b else 0)) =
    C * (g1 (xor false x1) * g2 false (xor (xor w3 (xor false x1)) x2) *
          g3 false (xor (xor w3 (xor false x1)) x2) +
         g1 (xor true x1) * g2 true (xor (xor w3 (xor true x1)) x2) *
          g3 true (xor (xor w3 (xor true x1)) x2)) := by
  have hterm (d a b : Bool) :
      g1 d * (g2 a b * (if d = xor a x1 ∧ xor w3 d = xor b x2 then g3 a b else 0)) =
        if d = xor a x1 ∧ b = xor (xor w3 (xor a x1)) x2 then g1 d * g2 a b * g3 a b else 0 := by
    have hiff : (d = xor a x1 ∧ xor w3 d = xor b x2) ↔
        (d = xor a x1 ∧ b = xor (xor w3 (xor a x1)) x2) := by
      revert d a b w3 x1 x2; decide
    rw [if_congr hiff rfl rfl]
    split_ifs <;> ring
  have hpull : (∑ d : Bool, g1 d * (C * ∑ a : Bool, ∑ b : Bool, g2 a b *
        if d = xor a x1 ∧ xor w3 d = xor b x2 then g3 a b else 0)) =
      C * ∑ a : Bool, ∑ d : Bool, ∑ b : Bool,
        if d = xor a x1 ∧ b = xor (xor w3 (xor a x1)) x2 then
          g1 d * g2 a b * g3 a b else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, mul_comm (g1 d), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => hterm d a b
  rw [hpull]
  congr 1
  have hinner (a : Bool) :
      (∑ d : Bool, ∑ b : Bool,
        if d = xor a x1 ∧ b = xor (xor w3 (xor a x1)) x2 then
          g1 d * g2 a b * g3 a b else 0) =
      g1 (xor a x1) * g2 a (xor (xor w3 (xor a x1)) x2) * g3 a (xor (xor w3 (xor a x1)) x2) := by
    rw [Finset.sum_eq_single (xor a x1)]
    · rw [Finset.sum_eq_single (xor (xor w3 (xor a x1)) x2)]
      · simp
      · intro b _ hb; exact ite_eq_right (fun h => hb h.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d _ hd; refine Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => hd h.1)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Fintype.sum_bool, add_comm]

private theorem signOf_triple_cancel (p0 q0 r0 p1 q1 r1 : Bool)
    (h : xor (xor (xor p0 q0) r0) (xor (xor p1 q1) r1) = true) :
    signOf p0 * signOf q0 * signOf r0 + signOf p1 * signOf q1 * signOf r1 = 0 := by
  simp only [← signOf_xor]
  cases hx : xor (xor p0 q0) r0 <;> cases hy : xor (xor p1 q1) r1 <;> simp_all [signOf]

/-- **4-qubit Magic-Square certainty with arbitrary Pauli frame**: every outcome `w` violating
`magicSquareWinWithFrame r c F (aliceRowOfBits r (w 0) (w 1)) (bobColOfBits c (w 2) (w 3))`
has amplitude `0` after `msMeasCircuit r c` on `frameBellState F`. -/
theorem eval_msMeasCircuit_frameBellState_eq_zero (r c : Fin 3) (F : PauliFrame)
    (w : Fin 4 → Bool)
    (hfail : ¬magicSquareWinWithFrame r c F
      (aliceRowOfBits r (w 0) (w 1)) (bobColOfBits c (w 2) (w 3))) :
    ((msMeasCircuit r c).eval (frameBellState F)).ofLp w = 0 := by
  have hneq : xor (aliceRowOfBits r (w 0) (w 1) c) (bobColOfBits c (w 2) (w 3) r) ≠
      magicSquareFrameSign r c F := fun heq =>
    hfail ⟨aliceRowOfBits_parity r (w 0) (w 1), bobColOfBits_parity c (w 2) (w 3), heq⟩
  clear hfail
  cases F with | mk z1 x1 z2 x2 =>
  rw [eval_msMeasCircuit_apply]
  fin_cases r <;> fin_cases c
  · -- (r=0, c=0)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [sum_collapse_c0]
    rw [signOf_triple_cancel]
    · simp
    · change xor (w 0) (w 2) ≠ z1 at hneq
      generalize w 0 = w0, w 1 = w1, w 2 = w2, w 3 = w3 at hneq ⊢
      revert w0 w1 w2 w3 z1 x1 z2 x2 hneq; decide
  · -- (r=0, c=1)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [sum_collapse_c1]
    rw [signOf_triple_cancel]
    · simp
    · change xor (w 1) (w 3) ≠ z2 at hneq
      generalize w 0 = w0, w 1 = w1, w 2 = w2, w 3 = w3 at hneq ⊢
      revert w0 w1 w2 w3 z1 x1 z2 x2 hneq; decide
  · -- (r=0, c=2)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [sum_collapse_c2]
    rw [signOf_triple_cancel]
    · simp
    · change xor (xor (w 0) (w 1)) (w 2) ≠ xor z1 z2 at hneq
      generalize w 0 = w0, w 1 = w1, w 2 = w2, w 3 = w3 at hneq ⊢
      revert w0 w1 w2 w3 z1 x1 z2 x2 hneq; decide
  · -- (r=1, c=0)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    change xor (w 1) (w 3) ≠ x2 at hneq
    have hsum : (∑ d : Bool, signOf (w 2 && d) *
        if d = xor (w 0) x1 ∧ w 3 = xor (w 1) x2 then
          signOf (xor (w 0 && z1) (w 1 && z2)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have hne3 : w 3 ≠ xor (w 1) x2 := by
        generalize w 1 = w1, w 3 = w3 at hneq ⊢
        revert w1 w3 x2 hneq; decide
      simp [hne3]
    rw [hsum, mul_zero]
  · -- (r=1, c=1)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    change xor (w 0) (w 2) ≠ x1 at hneq
    have hsum : (∑ d : Bool, signOf (w 3 && d) *
        if w 2 = xor (w 0) x1 ∧ d = xor (w 1) x2 then
          signOf (xor (w 0 && z1) (w 1 && z2)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have hne2 : w 2 ≠ xor (w 0) x1 := by
        generalize w 0 = w0, w 2 = w2 at hneq ⊢
        revert w0 w2 x1 hneq; decide
      simp [hne2]
    rw [hsum, mul_zero]
  · -- (r=1, c=2)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    change xor (xor (w 0) (w 1)) (w 3) ≠ xor x1 x2 at hneq
    have hsum : (∑ d : Bool, signOf (w 2 && d) *
        if d = xor (w 0) x1 ∧ xor (w 3) d = xor (w 1) x2 then
          signOf (xor (w 0 && z1) (w 1 && z2)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have hne23 : ¬(d = xor (w 0) x1 ∧ xor (w 3) d = xor (w 1) x2) := by
        generalize w 0 = w0, w 1 = w1, w 3 = w3 at hneq ⊢
        revert d w0 w1 w3 x1 x2 hneq; decide
      simp [hne23]
    rw [hsum, mul_zero]
  · -- (r=2, c=0)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [sum_collapse_c0]
    rw [signOf_triple_cancel]
    · simp
    · change xor (w 0) (xor (w 2) (w 3)) ≠ xor z1 x2 at hneq
      generalize w 0 = w0, w 1 = w1, w 2 = w2, w 3 = w3 at hneq ⊢
      revert w0 w1 w2 w3 z1 x1 z2 x2 hneq; decide
  · -- (r=2, c=1)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [sum_collapse_c1]
    rw [signOf_triple_cancel]
    · simp
    · change xor (w 1) (xor (w 2) (w 3)) ≠ xor x1 z2 at hneq
      generalize w 0 = w0, w 1 = w1, w 2 = w2, w 3 = w3 at hneq ⊢
      revert w0 w1 w2 w3 z1 x1 z2 x2 hneq; decide
  · -- (r=2, c=2)
    simp only [eval_aliceMeasCircuit_apply, frameBellState_vec4, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [sum_collapse_c2]
    rw [signOf_triple_cancel]
    · simp
    · change xor (xor (w 0) (w 1)) (!(xor (w 2) (w 3))) ≠ xor (xor z1 x1) (xor z2 x2) at hneq
      generalize w 0 = w0, w 1 = w1, w 2 = w2, w 3 = w3 at hneq ⊢
      revert w0 w1 w2 w3 z1 x1 z2 x2 hneq; decide

/-! #### Two-track active chain circuit and exact zero-amplitude theorem -/

/-- Applying a mapped subcircuit `C.mapWires e` evaluates at outcome `w` by summing over the
active-register basis strings `b` glued onto `w`. -/
theorem eval_mapWires_apply {m n : ℕ} (e : Fin m ↪ Fin n) (C : Cslib.Quantum.Circuit m)
    (ψ : Qubits n) (w : Fin n → Bool) :
    ((C.mapWires e).eval ψ).ofLp w =
      ∑ b : Fin m → Bool, (C.matrix : Matrix _ _ ℂ) (w ∘ e) b * ψ.ofLp (glue e b w) := by
  rw [Cslib.Quantum.Circuit.eval, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.Circuit.matrix_mapWires, ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun z => AgreeOff e w z)]
  symm
  refine Finset.sum_nbij (fun b => glue e b w) ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (agreeOff_glue e b w).symm⟩
  · intro b₁ _ b₂ _ heq
    have h1 := congrArg (· ∘ e) heq
    simpa only [glue_comp] using h1
  · intro z hz
    obtain ⟨_, hag⟩ := Finset.mem_filter.mp hz
    exact ⟨z ∘ e, Finset.mem_univ _, glue_comp_of_agreeOff hag.symm⟩
  · intro b _
    rw [glue_comp]

/-- First-track wire embedding into the `4 * (k + 1)`-qubit two-track chain. -/
@[expose] def track1Emb (k : ℕ) : Fin (2 * (k + 1)) ↪ Fin (4 * (k + 1)) :=
  ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem track1Emb_val (k : ℕ) (i : Fin (2 * (k + 1))) : (track1Emb k i).1 = i.1 := rfl

/-- Second-track wire embedding into the `4 * (k + 1)`-qubit two-track chain. -/
@[expose] def track2Emb (k : ℕ) : Fin (2 * (k + 1)) ↪ Fin (4 * (k + 1)) :=
  ⟨fun i => ⟨2 * (k + 1) + i.1, by omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

private theorem track2Emb_val (k : ℕ) (i : Fin (2 * (k + 1))) :
    (track2Emb k i).1 = 2 * (k + 1) + i.1 := rfl

/-- Endpoint embedding `(0, 1, 2, 3) ↦ (track1 0, track2 0, track1 (2k+1), track2 (2k+1))`
mapping the 4-qubit Magic-Square register onto the four endpoints of the `k`-hop chain. -/
@[expose] def endsEmb (k : ℕ) : Fin 4 ↪ Fin (4 * (k + 1)) :=
  ⟨fun q =>
    match q with
    | 0 => track1Emb k ⟨0, by omega⟩
    | 1 => track2Emb k ⟨0, by omega⟩
    | 2 => track1Emb k ⟨2 * k + 1, by omega⟩
    | 3 => track2Emb k ⟨2 * k + 1, by omega⟩,
   by
    intro a b h
    have hv := congrArg Fin.val h
    fin_cases a <;> fin_cases b
    all_goals
      first
      | rfl
      | (change _ = _ at hv; simp only [track1Emb_val, track2Emb_val] at hv; omega)⟩

private theorem endsEmb_val_0 (k : ℕ) : (endsEmb k 0).1 = 0 := rfl
private theorem endsEmb_val_1 (k : ℕ) : (endsEmb k 1).1 = 2 * (k + 1) := rfl
private theorem endsEmb_val_2 (k : ℕ) : (endsEmb k 2).1 = 2 * k + 1 := rfl
private theorem endsEmb_val_3 (k : ℕ) : (endsEmb k 3).1 = 2 * (k + 1) + (2 * k + 1) := rfl

/-- Two-track `k`-hop entanglement-swapping chain followed by the 4-qubit Magic-Square measurement
`msMeasCircuit r c` on the four endpoints. -/
noncomputable def activeChainCircuit (k : ℕ) (r c : Fin 3) :
    Cslib.Quantum.Circuit (4 * (k + 1)) :=
  (swapChainCircuit k).mapWires (track1Emb k) ++
    (swapChainCircuit k).mapWires (track2Emb k) ++
    (msMeasCircuit r c).mapWires (endsEmb k)

/-- Combined two-track Pauli frame accumulated across intermediate swaps on `4 * (k + 1)` wires. -/
@[expose] def activeChainFrame (k : ℕ) (w : Fin (4 * (k + 1)) → Bool) : PauliFrame :=
  ⟨swapChainZSum k (w ∘ track1Emb k), swapChainXSum k (w ∘ track1Emb k),
   swapChainZSum k (w ∘ track2Emb k), swapChainXSum k (w ∘ track2Emb k)⟩

/-- **Exact zero-amplitude theorem for the two-track active chain**: every outcome `w` violating
the Pauli-frame-shifted Magic-Square winning condition on the endpoints has amplitude `0`. -/
theorem eval_activeChainCircuit_eq_zero (k : ℕ) (r c : Fin 3) (w : Fin (4 * (k + 1)) → Bool)
    (hfail : ¬magicSquareWinWithFrame r c (activeChainFrame k w)
      (aliceRowOfBits r (w (endsEmb k 0)) (w (endsEmb k 1)))
      (bobColOfBits c (w (endsEmb k 2)) (w (endsEmb k 3)))) :
    ((activeChainCircuit k r c).run (fun _ => false)).ofLp w = 0 := by
  let prep : Cslib.Quantum.Circuit (4 * (k + 1)) :=
    (swapChainCircuit k).mapWires (track1Emb k) ++ (swapChainCircuit k).mapWires (track2Emb k)
  obtain ⟨c₁, hc₁⟩ := eval_swapChainCircuit_zero k (w ∘ track1Emb k)
  obtain ⟨c₂, hc₂⟩ := eval_swapChainCircuit_zero k (w ∘ track2Emb k)
  have htrack_disj : ∀ i j : Fin (2 * (k + 1)), track1Emb k i ≠ track2Emb k j := by
    intro i j h
    have hv := congrArg Fin.val h
    rw [track1Emb_val, track2Emb_val] at hv
    omega
  have hprep_apply (w' : Fin (4 * (k + 1)) → Bool) :
      (prep.run (fun _ => false)).ofLp w' =
        ((swapChainCircuit k).run (fun _ => false)).ofLp (w' ∘ track1Emb k) *
          ((swapChainCircuit k).run (fun _ => false)).ofLp (w' ∘ track2Emb k) := by
    rw [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_ket_apply]
    have hdisj : ∀ g ∈ (swapChainCircuit k).mapWires (track2Emb k),
        ∀ i j, g.wires i ≠ track1Emb k j := by
      intro g hg i j
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      exact (htrack_disj j (g'.wires i)).symm
    rw [circuit_matrix_mapWires_append_of_disjoint (track1Emb k) (swapChainCircuit k)
      ((swapChainCircuit k).mapWires (track2Emb k)) hdisj w' (fun _ => false)]
    rw [Cslib.Quantum.Circuit.matrix_mapWires]
    have hag : AgreeOff (track2Emb k) w'
        (glue (track1Emb k) (w' ∘ track1Emb k) (fun _ => false)) := by
      intro q hq
      have hlt : q.1 < 2 * (k + 1) := by
        by_contra hge
        exact hq ⟨q.1 - 2 * (k + 1), by omega⟩
          (Fin.ext (by rw [track2Emb_val]; dsimp only; omega))
      have hq1 : q = track1Emb k ⟨q.1, hlt⟩ := Fin.ext rfl
      rw [hq1, glue_apply_emb]
      rfl
    have hcomp2 : glue (track1Emb k) (w' ∘ track1Emb k) (fun _ => false) ∘ track2Emb k =
        (fun _ => false) := by
      funext i
      exact glue_of_not _ _ _ fun j h => htrack_disj j i h
    rw [ite_eq_left hag]
    have hf1 : ((swapChainCircuit k).matrix : Matrix _ _ ℂ) (w' ∘ track1Emb k)
        ((fun _ => false) ∘ track1Emb k) =
        ((swapChainCircuit k).run (fun _ => false)).ofLp (w' ∘ track1Emb k) := by
      rw [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_ket_apply]; rfl
    have hf2 : ((swapChainCircuit k).matrix : Matrix _ _ ℂ) (w' ∘ track2Emb k)
        (glue (track1Emb k) (w' ∘ track1Emb k) (fun _ => false) ∘ track2Emb k) =
        ((swapChainCircuit k).run (fun _ => false)).ofLp (w' ∘ track2Emb k) := by
      rw [hcomp2, Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_ket_apply]
    rw [hf2, hf1]
    exact mul_comm _ _
  have hglue1 (b : Fin 4 → Bool) :
      glue (endsEmb k) b w ∘ track1Emb k = setChainEnds (w ∘ track1Emb k) (b 0) (b 2) := by
    funext i
    simp only [Function.comp_apply, setChainEnds]
    by_cases hiR : i = ⟨2 * k + 1, by omega⟩
    · subst hiR
      have he : track1Emb k ⟨2 * k + 1, by omega⟩ = endsEmb k 2 := rfl
      rw [he, glue_apply_emb, Function.update_self]
    · rw [Function.update_of_ne hiR]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        have he : track1Emb k ⟨0, by omega⟩ = endsEmb k 0 := rfl
        rw [he, glue_apply_emb, Function.update_self]
      · rw [Function.update_of_ne hi0]
        refine glue_of_not _ _ _ fun q hq => ?_
        have hv := congrArg Fin.val hq
        rw [track1Emb_val] at hv
        fin_cases q
        · change 0 = i.1 at hv; exact hi0 (Fin.ext hv.symm)
        · change 2 * (k + 1) = i.1 at hv; omega
        · change 2 * k + 1 = i.1 at hv; exact hiR (Fin.ext hv.symm)
        · change 2 * (k + 1) + (2 * k + 1) = i.1 at hv; omega
  have hglue2 (b : Fin 4 → Bool) :
      glue (endsEmb k) b w ∘ track2Emb k = setChainEnds (w ∘ track2Emb k) (b 1) (b 3) := by
    funext i
    simp only [Function.comp_apply, setChainEnds]
    by_cases hiR : i = ⟨2 * k + 1, by omega⟩
    · subst hiR
      have he : track2Emb k ⟨2 * k + 1, by omega⟩ = endsEmb k 3 := rfl
      rw [he, glue_apply_emb, Function.update_self]
    · rw [Function.update_of_ne hiR]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        have he : track2Emb k ⟨0, by omega⟩ = endsEmb k 1 := rfl
        rw [he, glue_apply_emb, Function.update_self]
      · rw [Function.update_of_ne hi0]
        refine glue_of_not _ _ _ fun q hq => ?_
        have hv := congrArg Fin.val hq
        rw [track2Emb_val] at hv
        fin_cases q
        · change 0 = 2 * (k + 1) + i.1 at hv; omega
        · change 2 * (k + 1) = 2 * (k + 1) + i.1 at hv; exact hi0 (Fin.ext (by dsimp only; omega))
        · change 2 * k + 1 = 2 * (k + 1) + i.1 at hv; omega
        · change 2 * (k + 1) + (2 * k + 1) = 2 * (k + 1) + i.1 at hv
          exact hiR (Fin.ext (by dsimp only; omega))
  have hprep_glue (b : Fin 4 → Bool) :
      (prep.run (fun _ => false)).ofLp (glue (endsEmb k) b w) =
        (c₁ * c₂) * (frameBellState (activeChainFrame k w)).ofLp b := by
    rw [hprep_apply, hglue1, hglue2, hc₁, hc₂, frameBellState_apply]
    simp only [activeChainFrame]
    by_cases h1 : b 2 = xor (b 0) (swapChainXSum k (w ∘ track1Emb k))
    · by_cases h2 : b 3 = xor (b 1) (swapChainXSum k (w ∘ track2Emb k))
      · simp only [h1, h2, and_self, ↓reduceIte, signOf_xor]; ring
      · simp [h1, h2]
    · simp [h1]
  have hrun : (activeChainCircuit k r c).run (fun _ => false) =
      ((msMeasCircuit r c).mapWires (endsEmb k)).eval (prep.run (fun _ => false)) := by
    simp [activeChainCircuit, prep, Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_append]
  rw [hrun, eval_mapWires_apply]
  have hsum : (∑ b : Fin 4 → Bool, ((msMeasCircuit r c).matrix : Matrix _ _ ℂ) (w ∘ endsEmb k) b *
        (prep.run (fun _ => false)).ofLp (glue (endsEmb k) b w)) =
      (c₁ * c₂) * ((msMeasCircuit r c).eval (frameBellState (activeChainFrame k w))).ofLp
        (w ∘ endsEmb k) := by
    rw [Cslib.Quantum.Circuit.eval, unitaryEquiv_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hprep_glue]
    ring
  rw [hsum, eval_msMeasCircuit_frameBellState_eq_zero r c (activeChainFrame k w) (w ∘ endsEmb k)
    hfail, mul_zero]

/-! #### Staged active-chain equivalence -/

private noncomputable def aliceCZCircuit : Fin 3 → Cslib.Quantum.Circuit 4
  | 0 => []
  | 1 => []
  | 2 => [place2 gateCZ (by decide : (0 : Fin 4) ≠ 1)]

private noncomputable def bobCNOTCircuit : Fin 3 → Cslib.Quantum.Circuit 4
  | 0 => []
  | 1 => []
  | 2 => [place2 Cslib.Quantum.Gate.cnot (by decide : (2 : Fin 4) ≠ 3)]

private noncomputable def bobH0Circuit : Fin 3 → Cslib.Quantum.Circuit 4
  | 0 => [place1 Cslib.Quantum.Gate.hadamard 2]
  | 1 => []
  | 2 => [place1 Cslib.Quantum.Gate.hadamard 2]

private noncomputable def bobH1Circuit : Fin 3 → Cslib.Quantum.Circuit 4
  | 0 => []
  | 1 => [place1 Cslib.Quantum.Gate.hadamard 3]
  | 2 => []

private noncomputable def aliceH0Circuit : Fin 3 → Cslib.Quantum.Circuit 4
  | 0 => [place1 Cslib.Quantum.Gate.hadamard 0]
  | 1 => []
  | 2 => [place1 Cslib.Quantum.Gate.hadamard 0]

private noncomputable def aliceH1Circuit : Fin 3 → Cslib.Quantum.Circuit 4
  | 0 => [place1 Cslib.Quantum.Gate.hadamard 1]
  | 1 => []
  | 2 => [place1 Cslib.Quantum.Gate.hadamard 1]

/-- The staged active-chain gate sequence (matching the six-stage order of the full `QNC⁰`
circuit) has the exact same unitary matrix as `activeChainCircuit k r c`. -/
private theorem matrix_stagedActiveChain_eq_activeChainCircuit (k : ℕ) (r c : Fin 3) :
    Cslib.Quantum.Circuit.matrix
      ((swapChainBellPrep k).mapWires (track1Emb k) ++
        (swapChainBellPrep k).mapWires (track2Emb k) ++
        (swapChainCNOTs k).mapWires (track1Emb k) ++
        (swapChainCNOTs k).mapWires (track2Emb k) ++
        (aliceCZCircuit r).mapWires (endsEmb k) ++
        (bobCNOTCircuit c).mapWires (endsEmb k) ++
        (swapChainHs k).mapWires (track1Emb k) ++
        (bobH0Circuit c).mapWires (endsEmb k) ++
        (swapChainHs k).mapWires (track2Emb k) ++
        (bobH1Circuit c).mapWires (endsEmb k) ++
        (aliceH0Circuit r).mapWires (endsEmb k) ++
        (aliceH1Circuit r).mapWires (endsEmb k)) =
      Cslib.Quantum.Circuit.matrix (activeChainCircuit k r c) := by
  have hq4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  have hmap_mat {m n : ℕ} (e : Fin m ↪ Fin n) (C₁ C₂ : Cslib.Quantum.Circuit m)
      (h : C₁.matrix = C₂.matrix) : (C₁.mapWires e).matrix = (C₂.mapWires e).matrix := by
    apply Subtype.ext; ext y x
    rw [Cslib.Quantum.Circuit.matrix_mapWires, Cslib.Quantum.Circuit.matrix_mapWires, h]
  have hmap_app {m n : ℕ} (e : Fin m ↪ Fin n) (X Y : Cslib.Quantum.Circuit m) :
      (X ++ Y).mapWires e = X.mapWires e ++ Y.mapWires e := List.map_append
  have hcomm_tracks (X Y : Cslib.Quantum.Circuit (2 * (k + 1))) :
      (X.mapWires (track1Emb k)).matrix * (Y.mapWires (track2Emb k)).matrix =
        (Y.mapWires (track2Emb k)).matrix * (X.mapWires (track1Emb k)).matrix := by
    have h := circuit_matrix_commute_of_disjoint (Y.mapWires (track2Emb k))
      (X.mapWires (track1Emb k)) (by
        intro g₁ hg₁ g₂ hg₂ i j
        obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂
        intro heq
        have hv := congrArg Fin.val heq
        change (track2Emb k (g₁'.wires i)).1 = (track1Emb k (g₂'.wires j)).1 at hv
        rw [track2Emb_val, track1Emb_val] at hv
        omega)
    simpa [Cslib.Quantum.Circuit.matrix_append] using h
  have hcomm_h1_ends (D : Cslib.Quantum.Circuit 4) :
      ((swapChainHs k).mapWires (track1Emb k)).matrix * (D.mapWires (endsEmb k)).matrix =
        (D.mapWires (endsEmb k)).matrix * ((swapChainHs k).mapWires (track1Emb k)).matrix := by
    have h := circuit_matrix_commute_of_disjoint (D.mapWires (endsEmb k))
      ((swapChainHs k).mapWires (track1Emb k)) (by
        intro g₁ hg₁ g₂ hg₂ i j
        obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨g₂', hg₂', rfl⟩ := List.mem_map.mp hg₂
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg₂'
        have ht := t.2
        have hj : (((place1 Cslib.Quantum.Gate.hadamard ⟨2 * t.1 + 1, by omega⟩).mapWires
            (track1Emb k)).wires j).1 = 2 * t.1 + 1 := by
          fin_cases j; rfl
        intro heq
        have hv := congrArg Fin.val heq
        rw [hj] at hv
        change (endsEmb k (g₁'.wires i)).1 = 2 * t.1 + 1 at hv
        rcases hq4 (g₁'.wires i) with hq | hq | hq | hq <;> rw [hq] at hv
        · rw [endsEmb_val_0] at hv; omega
        · rw [endsEmb_val_1] at hv; omega
        · rw [endsEmb_val_2] at hv; omega
        · rw [endsEmb_val_3] at hv; omega)
    simpa [Cslib.Quantum.Circuit.matrix_append] using h
  have hcomm_h2_ends (D : Cslib.Quantum.Circuit 4) :
      ((swapChainHs k).mapWires (track2Emb k)).matrix * (D.mapWires (endsEmb k)).matrix =
        (D.mapWires (endsEmb k)).matrix * ((swapChainHs k).mapWires (track2Emb k)).matrix := by
    have h := circuit_matrix_commute_of_disjoint (D.mapWires (endsEmb k))
      ((swapChainHs k).mapWires (track2Emb k)) (by
        intro g₁ hg₁ g₂ hg₂ i j
        obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨g₂', hg₂', rfl⟩ := List.mem_map.mp hg₂
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg₂'
        have ht := t.2
        have hj : (((place1 Cslib.Quantum.Gate.hadamard ⟨2 * t.1 + 1, by omega⟩).mapWires
            (track2Emb k)).wires j).1 = 2 * (k + 1) + (2 * t.1 + 1) := by
          fin_cases j; rfl
        intro heq
        have hv := congrArg Fin.val heq
        rw [hj] at hv
        change (endsEmb k (g₁'.wires i)).1 = 2 * (k + 1) + (2 * t.1 + 1) at hv
        rcases hq4 (g₁'.wires i) with hq | hq | hq | hq <;> rw [hq] at hv
        · rw [endsEmb_val_0] at hv; omega
        · rw [endsEmb_val_1] at hv; omega
        · rw [endsEmb_val_2] at hv; omega
        · rw [endsEmb_val_3] at hv; omega)
    simpa [Cslib.Quantum.Circuit.matrix_append] using h
  have hms_eq :
      (aliceCZCircuit r ++ bobCNOTCircuit c ++ bobH0Circuit c ++ bobH1Circuit c ++
        aliceH0Circuit r ++ aliceH1Circuit r).matrix = (msMeasCircuit r c).matrix := by
    have hbob : bobCNOTCircuit c ++ bobH0Circuit c ++ bobH1Circuit c = bobMeasCircuit c := by
      fin_cases c <;> rfl
    have halice :
        aliceCZCircuit r ++ aliceH0Circuit r ++ aliceH1Circuit r = aliceMeasCircuit r := by
      fin_cases r <;> rfl
    have hcomm_ab : (aliceH0Circuit r ++ aliceH1Circuit r).matrix * (bobMeasCircuit c).matrix =
        (bobMeasCircuit c).matrix * (aliceH0Circuit r ++ aliceH1Circuit r).matrix := by
      have h := circuit_matrix_commute_of_disjoint (bobMeasCircuit c)
        (aliceH0Circuit r ++ aliceH1Circuit r) (by
          intro g₁ hg₁ g₂ hg₂ i j
          have h1 : (g₁.wires i).1 ≥ 2 := by
            fin_cases c
            · simp only [bobMeasCircuit, List.mem_singleton] at hg₁
              subst hg₁; fin_cases i; decide
            · simp only [bobMeasCircuit, List.mem_singleton] at hg₁
              subst hg₁; fin_cases i; decide
            · simp only [bobMeasCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg₁
              rcases hg₁ with rfl | rfl <;> fin_cases i <;> decide
          have h2 : (g₂.wires j).1 < 2 := by
            fin_cases r
            · simp only [aliceH0Circuit, aliceH1Circuit, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false] at hg₂
              rcases hg₂ with rfl | rfl <;> fin_cases j <;> decide
            · simp [aliceH0Circuit, aliceH1Circuit] at hg₂
            · simp only [aliceH0Circuit, aliceH1Circuit, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false] at hg₂
              rcases hg₂ with rfl | rfl <;> fin_cases j <;> decide
          intro heq; have := congrArg Fin.val heq; omega)
      simpa only [Cslib.Quantum.Circuit.matrix_append] using h
    have h1 : aliceCZCircuit r ++ bobCNOTCircuit c ++ bobH0Circuit c ++ bobH1Circuit c ++
        aliceH0Circuit r ++ aliceH1Circuit r =
        aliceCZCircuit r ++ bobMeasCircuit c ++ (aliceH0Circuit r ++ aliceH1Circuit r) := by
      rw [← hbob]; simp [List.append_assoc]
    have h2 : msMeasCircuit r c =
        (aliceCZCircuit r ++ (aliceH0Circuit r ++ aliceH1Circuit r)) ++ bobMeasCircuit c := by
      rw [msMeasCircuit, ← halice]; simp [List.append_assoc]
    rw [h1, h2]
    simp only [Cslib.Quantum.Circuit.matrix_append] at hcomm_ab ⊢
    calc (aliceH1Circuit r).matrix * (aliceH0Circuit r).matrix *
            ((bobMeasCircuit c).matrix * (aliceCZCircuit r).matrix)
        = ((aliceH1Circuit r).matrix * (aliceH0Circuit r).matrix * (bobMeasCircuit c).matrix) *
            (aliceCZCircuit r).matrix := by group
      _ = ((bobMeasCircuit c).matrix * ((aliceH1Circuit r).matrix * (aliceH0Circuit r).matrix)) *
            (aliceCZCircuit r).matrix := by rw [hcomm_ab]
      _ = _ := by group
  have h1 : ((swapChainCircuit k).mapWires (track1Emb k)).matrix =
      ((swapChainHs k).mapWires (track1Emb k)).matrix *
        (((swapChainCNOTs k).mapWires (track1Emb k)).matrix *
          ((swapChainBellPrep k).mapWires (track1Emb k)).matrix) := by
    rw [hmap_mat (track1Emb k) _ _ (matrix_swapChainCircuit_eq_staged k), hmap_app, hmap_app]
    simp only [Cslib.Quantum.Circuit.matrix_append]
  have h2 : ((swapChainCircuit k).mapWires (track2Emb k)).matrix =
      ((swapChainHs k).mapWires (track2Emb k)).matrix *
        (((swapChainCNOTs k).mapWires (track2Emb k)).matrix *
          ((swapChainBellPrep k).mapWires (track2Emb k)).matrix) := by
    rw [hmap_mat (track2Emb k) _ _ (matrix_swapChainCircuit_eq_staged k), hmap_app, hmap_app]
    simp only [Cslib.Quantum.Circuit.matrix_append]
  have hms_map := hmap_mat (endsEmb k) _ _ hms_eq
  simp only [hmap_app, Cslib.Quantum.Circuit.matrix_append] at hms_map
  simp only [activeChainCircuit, Cslib.Quantum.Circuit.matrix_append]
  rw [← hms_map, h1, h2]
  set B1 := ((swapChainBellPrep k).mapWires (track1Emb k)).matrix
  set B2 := ((swapChainBellPrep k).mapWires (track2Emb k)).matrix
  set C1 := ((swapChainCNOTs k).mapWires (track1Emb k)).matrix
  set C2 := ((swapChainCNOTs k).mapWires (track2Emb k)).matrix
  set H1 := ((swapChainHs k).mapWires (track1Emb k)).matrix
  set H2 := ((swapChainHs k).mapWires (track2Emb k)).matrix
  set E_cz := ((aliceCZCircuit r).mapWires (endsEmb k)).matrix
  set E_cn := ((bobCNOTCircuit c).mapWires (endsEmb k)).matrix
  set E_b0 := ((bobH0Circuit c).mapWires (endsEmb k)).matrix
  set E_b1 := ((bobH1Circuit c).mapWires (endsEmb k)).matrix
  set E_a0 := ((aliceH0Circuit r).mapWires (endsEmb k)).matrix
  set E_a1 := ((aliceH1Circuit r).mapWires (endsEmb k)).matrix
  have hC1_B2 : C1 * B2 = B2 * C1 := hcomm_tracks _ _
  have hH1_B2 : H1 * B2 = B2 * H1 := hcomm_tracks _ _
  have hH1_C2 : H1 * C2 = C2 * H1 := hcomm_tracks _ _
  have hH1_Ecz : H1 * E_cz = E_cz * H1 := hcomm_h1_ends _
  have hH1_Ecn : H1 * E_cn = E_cn * H1 := hcomm_h1_ends _
  have hH2_Ecz : H2 * E_cz = E_cz * H2 := hcomm_h2_ends _
  have hH2_Ecn : H2 * E_cn = E_cn * H2 := hcomm_h2_ends _
  have hH2_Eb0 : H2 * E_b0 = E_b0 * H2 := hcomm_h2_ends _
  have hH1_E : H1 * (E_cn * E_cz) = (E_cn * E_cz) * H1 := by
    calc H1 * (E_cn * E_cz) = (H1 * E_cn) * E_cz := by group
      _ = (E_cn * H1) * E_cz := by rw [hH1_Ecn]
      _ = E_cn * (H1 * E_cz) := by group
      _ = E_cn * (E_cz * H1) := by rw [hH1_Ecz]
      _ = (E_cn * E_cz) * H1 := by group
  have hH2_E : H2 * (E_cn * E_cz) = (E_cn * E_cz) * H2 := by
    calc H2 * (E_cn * E_cz) = (H2 * E_cn) * E_cz := by group
      _ = (E_cn * H2) * E_cz := by rw [hH2_Ecn]
      _ = E_cn * (H2 * E_cz) := by group
      _ = E_cn * (E_cz * H2) := by rw [hH2_Ecz]
      _ = (E_cn * E_cz) * H2 := by group
  have hHC_B2 : (H1 * C1) * B2 = B2 * (H1 * C1) := by
    calc (H1 * C1) * B2 = H1 * (C1 * B2) := by group
      _ = H1 * (B2 * C1) := by rw [hC1_B2]
      _ = (H1 * B2) * C1 := by group
      _ = (B2 * H1) * C1 := by rw [hH1_B2]
      _ = B2 * (H1 * C1) := by group
  calc E_a1 * (E_a0 * (E_b1 * (H2 * (E_b0 * (H1 * (E_cn * (E_cz * (C2 * (C1 * (B2 * B1))))))))))
      = E_a1 * E_a0 * E_b1 * (H2 * E_b0) *
          (H1 * (E_cn * E_cz)) * C2 * C1 * B2 * B1 := by group
    _ = E_a1 * E_a0 * E_b1 * (E_b0 * H2) *
          ((E_cn * E_cz) * H1) * C2 * C1 * B2 * B1 := by rw [hH2_Eb0, hH1_E]
    _ = E_a1 * E_a0 * E_b1 * E_b0 * (H2 * (E_cn * E_cz)) *
          (H1 * C2) * C1 * B2 * B1 := by group
    _ = E_a1 * E_a0 * E_b1 * E_b0 * ((E_cn * E_cz) * H2) *
          (C2 * H1) * C1 * B2 * B1 := by rw [hH2_E, hH1_C2]
    _ = E_a1 * E_a0 * E_b1 * E_b0 * E_cn * E_cz * H2 * C2 *
          ((H1 * C1) * B2) * B1 := by group
    _ = E_a1 * E_a0 * E_b1 * E_b0 * E_cn * E_cz * H2 * C2 *
          (B2 * (H1 * C1)) * B1 := by rw [hHC_B2]
    _ = _ := by group

/-! #### Fixed depth-29, arity-2 `QNC⁰` circuit for the `M`-site Magic-Square chain -/

/-- Input-register embedding `Fin (M * 7) ↪ Fin (M * 7 + M * 4)`. -/
@[expose] def chainInEmb (M : ℕ) : Fin (M * 7) ↪ Fin (M * 7 + M * 4) :=
  Fin.castAddEmb (M * 4)

/-- Working-register (output) embedding `Fin (M * 4) ↪ Fin (M * 7 + M * 4)`. -/
@[expose] def chainWorkEmb (M : ℕ) : Fin (M * 4) ↪ Fin (M * 7 + M * 4) :=
  Fin.natAddEmb (M * 7)

/-- Input qubit `k` of site `t` in the `(M * 7 + M * 4)`-qubit circuit. -/
@[expose] def chainInQubit {M : ℕ} (t : Fin M) (k : Fin 7) : Fin (M * 7 + M * 4) :=
  chainInEmb M (siteWire t k)

/-- Working qubit `q` of site `t` in the `(M * 7 + M * 4)`-qubit circuit. -/
@[expose] def chainWorkQubit {M : ℕ} (t : Fin M) (q : Fin 4) : Fin (M * 7 + M * 4) :=
  chainWorkEmb M (siteWire t q)

private theorem chainInQubit_ne_chainWorkQubit {M : ℕ} (t₁ t₂ : Fin M) (k : Fin 7) (q : Fin 4) :
    chainInQubit t₁ k ≠ chainWorkQubit t₂ q := by
  intro h
  have hv := congrArg Fin.val h
  simp only [chainInQubit, chainWorkQubit, chainInEmb, chainWorkEmb, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
  have hlt := (siteWire t₁ k).2
  omega

private theorem chainInQubit_injective {M : ℕ} {t₁ t₂ : Fin M} {k₁ k₂ : Fin 7}
    (h : chainInQubit t₁ k₁ = chainInQubit t₂ k₂) : t₁ = t₂ ∧ k₁ = k₂ := by
  have h1 := (chainInEmb M).injective h
  have h2 := finProdFinEquiv.injective h1
  exact Prod.mk.inj h2

private theorem chainWorkQubit_injective {M : ℕ} {t₁ t₂ : Fin M} {q₁ q₂ : Fin 4}
    (h : chainWorkQubit t₁ q₁ = chainWorkQubit t₂ q₂) : t₁ = t₂ ∧ q₁ = q₂ := by
  have h1 := (chainWorkEmb M).injective h
  have h2 := finProdFinEquiv.injective h1
  exact Prod.mk.inj h2

private theorem chainWorkEmb_ne_inQubit {M : ℕ} (t : Fin M) (k : Fin 7) (i : Fin (M * 4)) :
    chainWorkEmb M i ≠ chainInQubit t k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [chainInQubit, chainInEmb, chainWorkEmb, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
    Fin.val_castAdd, Fin.val_natAdd] at hv
  have hlt := (siteWire t k).2
  omega

private noncomputable def cczGateFn {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Fin 5 → Cslib.Quantum.PlacedGate n
  | 0 => place2 gateControlledS hbc
  | 1 => place2 Cslib.Quantum.Gate.cnot hab
  | 2 => place2 gateControlledSDag hbc
  | 3 => place2 Cslib.Quantum.Gate.cnot hab
  | 4 => place2 gateControlledS hac

private theorem list_ofFn_cczGateFn {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    List.ofFn (cczGateFn hab hac hbc) = cczGates hab hac hbc := by
  simp [List.ofFn_succ, cczGateFn, cczGates]

private theorem wireEmb1_eq {n : ℕ} (a : Fin n) (i : Fin 1) : wireEmb1 a i = a := rfl

private theorem wireEmb2_mem {n : ℕ} {a b : Fin n} (hab : a ≠ b) (i : Fin 2) :
    wireEmb2 hab i = a ∨ wireEmb2 hab i = b := by
  fin_cases i
  · left; rfl
  · right; rfl

private theorem cczGateFn_wires_mem {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ℓ : Fin 5) (i : Fin (cczGateFn hab hac hbc ℓ).arity) :
    (cczGateFn hab hac hbc ℓ).wires i = a ∨
      (cczGateFn hab hac hbc ℓ).wires i = b ∨
      (cczGateFn hab hac hbc ℓ).wires i = c := by
  fin_cases ℓ
  · change wireEmb2 hbc i = a ∨ wireEmb2 hbc i = b ∨ wireEmb2 hbc i = c
    rcases wireEmb2_mem hbc i with h | h <;> simp [h]
  · change wireEmb2 hab i = a ∨ wireEmb2 hab i = b ∨ wireEmb2 hab i = c
    rcases wireEmb2_mem hab i with h | h <;> simp [h]
  · change wireEmb2 hbc i = a ∨ wireEmb2 hbc i = b ∨ wireEmb2 hbc i = c
    rcases wireEmb2_mem hbc i with h | h <;> simp [h]
  · change wireEmb2 hab i = a ∨ wireEmb2 hab i = b ∨ wireEmb2 hab i = c
    rcases wireEmb2_mem hab i with h | h <;> simp [h]
  · change wireEmb2 hac i = a ∨ wireEmb2 hac i = b ∨ wireEmb2 hac i = c
    rcases wireEmb2_mem hac i with h | h <;> simp [h]

private theorem cczGateFn_arity {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ℓ : Fin 5) : (cczGateFn hab hac hbc ℓ).arity ≤ 2 := by
  fin_cases ℓ <;> simp [cczGateFn, place2]

private noncomputable def toffoliGateFn {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Fin 7 → Cslib.Quantum.PlacedGate n
  | 0 => place1 Cslib.Quantum.Gate.hadamard c
  | 1 => place2 gateControlledS hbc
  | 2 => place2 Cslib.Quantum.Gate.cnot hab
  | 3 => place2 gateControlledSDag hbc
  | 4 => place2 Cslib.Quantum.Gate.cnot hab
  | 5 => place2 gateControlledS hac
  | 6 => place1 Cslib.Quantum.Gate.hadamard c

private theorem list_ofFn_toffoliGateFn {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    List.ofFn (toffoliGateFn hab hac hbc) = toffoliGates hab hac hbc := by
  simp [List.ofFn_succ, toffoliGateFn, toffoliGates, cczGates]

private theorem toffoliGateFn_wires_mem {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ℓ : Fin 7) (i : Fin (toffoliGateFn hab hac hbc ℓ).arity) :
    (toffoliGateFn hab hac hbc ℓ).wires i = a ∨
      (toffoliGateFn hab hac hbc ℓ).wires i = b ∨
      (toffoliGateFn hab hac hbc ℓ).wires i = c := by
  fin_cases ℓ
  · right; right; exact wireEmb1_eq c i
  · change wireEmb2 hbc i = a ∨ wireEmb2 hbc i = b ∨ wireEmb2 hbc i = c
    rcases wireEmb2_mem hbc i with h | h <;> simp [h]
  · change wireEmb2 hab i = a ∨ wireEmb2 hab i = b ∨ wireEmb2 hab i = c
    rcases wireEmb2_mem hab i with h | h <;> simp [h]
  · change wireEmb2 hbc i = a ∨ wireEmb2 hbc i = b ∨ wireEmb2 hbc i = c
    rcases wireEmb2_mem hbc i with h | h <;> simp [h]
  · change wireEmb2 hab i = a ∨ wireEmb2 hab i = b ∨ wireEmb2 hab i = c
    rcases wireEmb2_mem hab i with h | h <;> simp [h]
  · change wireEmb2 hac i = a ∨ wireEmb2 hac i = b ∨ wireEmb2 hac i = c
    rcases wireEmb2_mem hac i with h | h <;> simp [h]
  · right; right; exact wireEmb1_eq c i

private theorem toffoliGateFn_arity {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ℓ : Fin 7) : (toffoliGateFn hab hac hbc ℓ).arity ≤ 2 := by
  fin_cases ℓ <;> simp [toffoliGateFn, place1, place2]

private noncomputable def bellEdgeGateFn (M : ℕ) (p : Fin (M - 1) × Fin 2) :
    Fin 2 → Cslib.Quantum.PlacedGate (M * 7 + M * 4)
  | 0 => place1 Cslib.Quantum.Gate.hadamard
      (chainWorkQubit ⟨p.1.1, by omega⟩ (if p.2 = 0 then 2 else 3))
  | 1 => place2 Cslib.Quantum.Gate.cnot (show
      chainWorkQubit ⟨p.1.1, by omega⟩ (if p.2 = 0 then 2 else 3) ≠
      chainWorkQubit ⟨p.1.1 + 1, by omega⟩ (if p.2 = 0 then 0 else 1) by
        intro h; have h1 := (chainWorkQubit_injective h).2; split_ifs at h1 <;> simp at h1)

private def bellEdgeList (M : ℕ) : List (Fin (M - 1) × Fin 2) :=
  ((List.finRange (M - 1)).map fun t => (t, (0 : Fin 2))) ++
    ((List.finRange (M - 1)).map fun t => (t, (1 : Fin 2)))

private theorem bellEdgeList_nodup (M : ℕ) : (bellEdgeList M).Nodup := by
  rw [bellEdgeList, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).1),
    (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
  intro a ha b hb hab
  obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hb
  exact absurd (Prod.mk.inj hab).2 (by decide)

private noncomputable def chainBellStage (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  parallelBlockLayers (bellEdgeList M) (bellEdgeGateFn M) (by
    refine (bellEdgeList_nodup M).imp fun {a b} hab ℓ₁ ℓ₂ i j h => ?_
    have hw (p : Fin (M - 1) × Fin 2) (ℓ : Fin 2)
        (idx : Fin (bellEdgeGateFn M p ℓ).arity) :
        (bellEdgeGateFn M p ℓ).wires idx =
          chainWorkQubit ⟨p.1.1, by omega⟩ (if p.2 = 0 then 2 else 3) ∨
        (bellEdgeGateFn M p ℓ).wires idx =
          chainWorkQubit ⟨p.1.1 + 1, by omega⟩ (if p.2 = 0 then 0 else 1) := by
      fin_cases ℓ
      · left; exact wireEmb1_eq _ idx
      · exact wireEmb2_mem (show chainWorkQubit ⟨p.1.1, by omega⟩ (if p.2 = 0 then 2 else 3) ≠
          chainWorkQubit ⟨p.1.1 + 1, by omega⟩ (if p.2 = 0 then 0 else 1) by
            intro h; have h1 := (chainWorkQubit_injective h).2; split_ifs at h1 <;> simp at h1)
          idx
    rcases hw a ℓ₁ i with h1 | h1 <;> rcases hw b ℓ₂ j with h2 | h2 <;> rw [h1, h2] at h
    · obtain ⟨ht, hq⟩ := chainWorkQubit_injective h
      have ht' : a.1 = b.1 := Fin.ext (by simpa using congrArg Fin.val ht)
      have hq' : a.2 = b.2 := by
        cases ha2 : a.2 using Fin.cases with
        | zero =>
          cases hb2 : b.2 using Fin.cases with
          | zero => rfl
          | succ k => fin_cases k; simp [ha2, hb2] at hq
        | succ k =>
          fin_cases k
          cases hb2 : b.2 using Fin.cases with
          | zero => simp [ha2, hb2] at hq
          | succ k' => fin_cases k'; rfl
      exact hab (Prod.ext ht' hq')
    · have hq := (chainWorkQubit_injective h).2
      split_ifs at hq <;> simp at hq
    · have hq := (chainWorkQubit_injective h).2
      split_ifs at hq <;> simp at hq
    · obtain ⟨ht, hq⟩ := chainWorkQubit_injective h
      have ht' : a.1 = b.1 := Fin.ext (by have := congrArg Fin.val ht; dsimp only at this; omega)
      have hq' : a.2 = b.2 := by
        cases ha2 : a.2 using Fin.cases with
        | zero =>
          cases hb2 : b.2 using Fin.cases with
          | zero => rfl
          | succ k => fin_cases k; simp [ha2, hb2] at hq
        | succ k =>
          fin_cases k
          cases hb2 : b.2 using Fin.cases with
          | zero => simp [ha2, hb2] at hq
          | succ k' => fin_cases k'; rfl
      exact hab (Prod.ext ht' hq'))

private noncomputable def chainSwap1Stage (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  parallelBlockLayers (List.finRange M)
    (fun t => toffoliGateFn
      (chainInQubit_ne_chainWorkQubit t t 0 0)
      (chainInQubit_ne_chainWorkQubit t t 0 2)
      (show chainWorkQubit t 0 ≠ chainWorkQubit t 2 by
        intro h; exact absurd (chainWorkQubit_injective h).2 (by decide)))
    (by
      refine (List.nodup_finRange M).imp fun {t₁ t₂} hne ℓ₁ ℓ₂ i j h => ?_
      rcases toffoliGateFn_wires_mem _ _ _ ℓ₁ i with h1 | h1 | h1 <;>
        rcases toffoliGateFn_wires_mem _ _ _ ℓ₂ j with h2 | h2 | h2 <;>
        rw [h1, h2] at h
      · exact hne (chainInQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1)

private noncomputable def chainSwap2Stage (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  parallelBlockLayers (List.finRange M)
    (fun t => toffoliGateFn
      (chainInQubit_ne_chainWorkQubit t t 0 1)
      (chainInQubit_ne_chainWorkQubit t t 0 3)
      (show chainWorkQubit t 1 ≠ chainWorkQubit t 3 by
        intro h; exact absurd (chainWorkQubit_injective h).2 (by decide)))
    (by
      refine (List.nodup_finRange M).imp fun {t₁ t₂} hne ℓ₁ ℓ₂ i j h => ?_
      rcases toffoliGateFn_wires_mem _ _ _ ℓ₁ i with h1 | h1 | h1 <;>
        rcases toffoliGateFn_wires_mem _ _ _ ℓ₂ j with h2 | h2 | h2 <;>
        rw [h1, h2] at h
      · exact hne (chainInQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1)

private noncomputable def chainAliceCZStage (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  parallelBlockLayers (List.finRange M)
    (fun t => cczGateFn
      (chainInQubit_ne_chainWorkQubit t t 1 2)
      (chainInQubit_ne_chainWorkQubit t t 1 3)
      (show chainWorkQubit t 2 ≠ chainWorkQubit t 3 by
        intro h; exact absurd (chainWorkQubit_injective h).2 (by decide)))
    (by
      refine (List.nodup_finRange M).imp fun {t₁ t₂} hne ℓ₁ ℓ₂ i j h => ?_
      rcases cczGateFn_wires_mem _ _ _ ℓ₁ i with h1 | h1 | h1 <;>
        rcases cczGateFn_wires_mem _ _ _ ℓ₂ j with h2 | h2 | h2 <;>
        rw [h1, h2] at h
      · exact hne (chainInQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1)

private noncomputable def chainBobCNOTStage (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  parallelBlockLayers (List.finRange M)
    (fun t => toffoliGateFn
      (chainInQubit_ne_chainWorkQubit t t 2 0)
      (chainInQubit_ne_chainWorkQubit t t 2 1)
      (show chainWorkQubit t 0 ≠ chainWorkQubit t 1 by
        intro h; exact absurd (chainWorkQubit_injective h).2 (by decide)))
    (by
      refine (List.nodup_finRange M).imp fun {t₁ t₂} hne ℓ₁ ℓ₂ i j h => ?_
      rcases toffoliGateFn_wires_mem _ _ _ ℓ₁ i with h1 | h1 | h1 <;>
        rcases toffoliGateFn_wires_mem _ _ _ ℓ₂ j with h2 | h2 | h2 <;>
        rw [h1, h2] at h
      · exact hne (chainInQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1
      · exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · exact hne (chainWorkQubit_injective h).1
      · exact hne (chainWorkQubit_injective h).1)

private def hadamardSiteList (M : ℕ) : List (Fin M × Fin 4) :=
  ((List.finRange M).map fun t => (t, (0 : Fin 4))) ++
    ((List.finRange M).map fun t => (t, (1 : Fin 4))) ++
    ((List.finRange M).map fun t => (t, (2 : Fin 4))) ++
    ((List.finRange M).map fun t => (t, (3 : Fin 4)))

private theorem hadamardSiteList_nodup (M : ℕ) : (hadamardSiteList M).Nodup := by
  have hmap (q : Fin 4) : ((List.finRange M).map fun t => (t, q)).Nodup :=
    (List.nodup_finRange M).map fun _ _ h => (Prod.mk.inj h).1
  have hdisj (q₁ q₂ : Fin 4) (hq : q₁ ≠ q₂) :
      ∀ a ∈ (List.finRange M).map (fun t => (t, q₁)),
        ∀ b ∈ (List.finRange M).map (fun t => (t, q₂)), a ≠ b := by
    intro a ha b hb hab
    obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hb
    exact hq (Prod.mk.inj hab).2
  simp only [hadamardSiteList, List.nodup_append, List.mem_append]
  refine ⟨⟨⟨hmap 0, hmap 1, hdisj 0 1 (by decide)⟩, hmap 2, ?_⟩, hmap 3, ?_⟩
  · intro a ha b hb
    rcases ha with ha | ha
    · exact hdisj 0 2 (by decide) a ha b hb
    · exact hdisj 1 2 (by decide) a ha b hb
  · intro a ha b hb
    rcases ha with (ha | ha) | ha
    · exact hdisj 0 3 (by decide) a ha b hb
    · exact hdisj 1 3 (by decide) a ha b hb
    · exact hdisj 2 3 (by decide) a ha b hb

private def hadamardCtrlIdx (q : Fin 4) : Fin 7 := ⟨q.1 + 3, by omega⟩

private noncomputable def chainHadamardStage (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  parallelBlockLayers (hadamardSiteList M)
    (fun p (_ : Fin 1) => place2 gateControlledH
      (chainInQubit_ne_chainWorkQubit p.1 p.1 (hadamardCtrlIdx p.2) p.2))
    (by
      refine (hadamardSiteList_nodup M).imp fun {a b} hab _ _ i j h => ?_
      fin_cases i <;> fin_cases j
      · change chainInQubit a.1 (hadamardCtrlIdx a.2) =
          chainInQubit b.1 (hadamardCtrlIdx b.2) at h
        obtain ⟨ht, hk⟩ := chainInQubit_injective h
        exact hab (Prod.ext ht (Fin.ext (by
          have := congrArg Fin.val hk; simp [hadamardCtrlIdx] at this; omega)))
      · change chainInQubit a.1 (hadamardCtrlIdx a.2) = chainWorkQubit b.1 b.2 at h
        exact chainInQubit_ne_chainWorkQubit _ _ _ _ h
      · change chainWorkQubit a.1 a.2 = chainInQubit b.1 (hadamardCtrlIdx b.2) at h
        exact chainInQubit_ne_chainWorkQubit _ _ _ _ h.symm
      · change chainWorkQubit a.1 a.2 = chainWorkQubit b.1 b.2 at h
        obtain ⟨ht, hq⟩ := chainWorkQubit_injective h
        exact hab (Prod.ext ht hq))

/-- **Fixed depth-29, arity-2 `QNC⁰` circuit for the `M`-site Magic-Square chain**:
1. Depth 2 (`chainBellStage`): prepares `2 * (M - 1)` Bell pairs `|Φ⁺⟩` along both parallel tracks.
2. Depth 7 (`chainSwap1Stage`): input-controlled `CNOT(l₁ → r₁)` via 7-gate `Toffoli`.
3. Depth 7 (`chainSwap2Stage`): input-controlled `CNOT(l₂ → r₂)` via 7-gate `Toffoli`.
4. Depth 5 (`chainAliceCZStage`): input-controlled `CZ(r₁, r₂)` via 5-gate `CCZ`.
5. Depth 7 (`chainBobCNOTStage`): input-controlled `CNOT(l₁ → l₂)` via 7-gate `Toffoli`.
6. Depth 1 (`chainHadamardStage`): input-controlled `H` on every working qubit via `CH`. -/
noncomputable def magicSquareChainCircuit (M : ℕ) : LayeredQuantumCircuit (M * 7 + M * 4) :=
  (((((chainBellStage M).append (chainSwap1Stage M)).append
      (chainSwap2Stage M)).append (chainAliceCZStage M)).append
      (chainBobCNOTStage M)).append (chainHadamardStage M)

theorem magicSquareChainCircuit_depth (M : ℕ) : (magicSquareChainCircuit M).depth = 29 := by
  simp [magicSquareChainCircuit, LayeredQuantumCircuit.depth_append, chainBellStage,
    chainSwap1Stage, chainSwap2Stage, chainAliceCZStage, chainBobCNOTStage, chainHadamardStage,
    depth_parallelBlockLayers]

theorem magicSquareChainCircuit_maxArity (M : ℕ) :
    (magicSquareChainCircuit M).MaxArity 2 := by
  refine LayeredQuantumCircuit.maxArity_append
    (LayeredQuantumCircuit.maxArity_append
      (LayeredQuantumCircuit.maxArity_append
        (LayeredQuantumCircuit.maxArity_append
          (LayeredQuantumCircuit.maxArity_append ?_ ?_) ?_) ?_) ?_) ?_
  · refine maxArity_parallelBlockLayers _ _ _ fun p _ ℓ => ?_
    fin_cases ℓ <;> simp [bellEdgeGateFn, place1, place2]
  · exact maxArity_parallelBlockLayers _ _ _ fun _ _ ℓ => toffoliGateFn_arity _ _ _ ℓ
  · exact maxArity_parallelBlockLayers _ _ _ fun _ _ ℓ => toffoliGateFn_arity _ _ _ ℓ
  · exact maxArity_parallelBlockLayers _ _ _ fun _ _ ℓ => cczGateFn_arity _ _ _ ℓ
  · exact maxArity_parallelBlockLayers _ _ _ fun _ _ ℓ => toffoliGateFn_arity _ _ _ ℓ
  · exact maxArity_parallelBlockLayers _ _ _ fun _ _ _ => by simp [place2]

/-! #### Control elimination onto the working register -/

private theorem padInputZero_chainInQubit {M : ℕ} (x : Fin (M * 7) → Bool) (t : Fin M) (k : Fin 7) :
    padInputZero (M * 4) x (chainInQubit t k) = x (siteWire t k) := by
  simp [padInputZero, chainInQubit, chainInEmb]

private theorem ket_padInputZero_eq_embedState {M : ℕ} (x : Fin (M * 7) → Bool) :
    ket (padInputZero (M * 4) x) =
      embedState (chainWorkEmb M) (padInputZero (M * 4) x) (ket (fun _ => false)) := by
  rw [embedState_ket]
  congr 1
  funext i
  by_cases hi : ∃ j, chainWorkEmb M j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [glue_apply_emb]
    have hge : ¬(chainWorkEmb M j).1 < M * 7 := by
      simp only [chainWorkEmb, Fin.natAddEmb_apply, Fin.val_natAdd]; omega
    simp [padInputZero, hge]
  · push Not at hi
    rw [glue_of_not _ _ _ hi]

private theorem circuit_eval_eq_of_matrix_eq {n : ℕ} {C₁ C₂ : Cslib.Quantum.Circuit n}
    (h : C₁.matrix = C₂.matrix) (ψ : Qubits n) : C₁.eval ψ = C₂.eval ψ := by
  rw [Cslib.Quantum.Circuit.eval, Cslib.Quantum.Circuit.eval, h]

private theorem siteWire_ne_of_snd_ne {M K : ℕ} (t : Fin M) {q₁ q₂ : Fin K} (hq : q₁ ≠ q₂) :
    siteWire t q₁ ≠ siteWire t q₂ := fun h => hq (Prod.mk.inj (finProdFinEquiv.injective h)).2

private noncomputable def workBellTrackCircuit (M : ℕ) (tr : Fin 2) :
    Cslib.Quantum.Circuit (M * 4) :=
  (List.finRange (M - 1)).flatMap fun t =>
    [ place1 Cslib.Quantum.Gate.hadamard (siteWire ⟨t.1, by omega⟩ (if tr = 0 then 2 else 3)),
      place2 Cslib.Quantum.Gate.cnot (show
        siteWire ⟨t.1, by omega⟩ (if tr = 0 then 2 else 3) ≠
        siteWire ⟨t.1 + 1, by omega⟩ (if tr = 0 then 0 else 1) by
          intro h
          have hq := (Prod.mk.inj (finProdFinEquiv.injective h)).2
          split_ifs at hq <;> simp at hq) ]

private noncomputable def workSwap1Circuit (M : ℕ) (x : Fin (M * 7) → Bool) :
    Cslib.Quantum.Circuit (M * 4) :=
  (List.finRange M).flatMap fun t =>
    if x (siteWire t 0) then
      [place2 Cslib.Quantum.Gate.cnot (siteWire_ne_of_snd_ne t (by decide : (0 : Fin 4) ≠ 2))]
    else []

private noncomputable def workSwap2Circuit (M : ℕ) (x : Fin (M * 7) → Bool) :
    Cslib.Quantum.Circuit (M * 4) :=
  (List.finRange M).flatMap fun t =>
    if x (siteWire t 0) then
      [place2 Cslib.Quantum.Gate.cnot (siteWire_ne_of_snd_ne t (by decide : (1 : Fin 4) ≠ 3))]
    else []

private noncomputable def workAliceCZCircuit (M : ℕ) (x : Fin (M * 7) → Bool) :
    Cslib.Quantum.Circuit (M * 4) :=
  (List.finRange M).flatMap fun t =>
    if x (siteWire t 1) then
      [place2 gateCZ (siteWire_ne_of_snd_ne t (by decide : (2 : Fin 4) ≠ 3))]
    else []

private noncomputable def workBobCNOTCircuit (M : ℕ) (x : Fin (M * 7) → Bool) :
    Cslib.Quantum.Circuit (M * 4) :=
  (List.finRange M).flatMap fun t =>
    if x (siteWire t 2) then
      [place2 Cslib.Quantum.Gate.cnot (siteWire_ne_of_snd_ne t (by decide : (0 : Fin 4) ≠ 1))]
    else []

private noncomputable def workHadamardSubCircuit (M : ℕ) (x : Fin (M * 7) → Bool) (q : Fin 4) :
    Cslib.Quantum.Circuit (M * 4) :=
  (List.finRange M).flatMap fun t =>
    if x (siteWire t (hadamardCtrlIdx q)) then
      [place1 Cslib.Quantum.Gate.hadamard (siteWire t q)]
    else []

private noncomputable def workChainCircuit (M : ℕ) (x : Fin (M * 7) → Bool) :
    Cslib.Quantum.Circuit (M * 4) :=
  workBellTrackCircuit M 0 ++ workBellTrackCircuit M 1 ++
    workSwap1Circuit M x ++ workSwap2Circuit M x ++
    workAliceCZCircuit M x ++ workBobCNOTCircuit M x ++
    workHadamardSubCircuit M x 0 ++ workHadamardSubCircuit M x 1 ++
    workHadamardSubCircuit M x 2 ++ workHadamardSubCircuit M x 3

private theorem eval_magicSquareChainCircuit_eq_embedState (M : ℕ) (x : Fin (M * 7) → Bool) :
    (magicSquareChainCircuit M).toCircuit.run (padInputZero (M * 4) x) =
      embedState (chainWorkEmb M) (padInputZero (M * 4) x)
        ((workChainCircuit M x).run (fun _ => false)) := by
  let z := padInputZero (M * 4) x
  have hbell (φ : Qubits (M * 4)) :
      (chainBellStage M).toCircuit.eval (embedState (chainWorkEmb M) z φ) =
        embedState (chainWorkEmb M) z
          ((workBellTrackCircuit M 0 ++ workBellTrackCircuit M 1).eval φ) := by
    rw [chainBellStage, circuit_eval_eq_of_matrix_eq (matrix_parallelBlockLayers_eq_flatMap _ _ _)]
    have heq : ((bellEdgeList M).flatMap fun p => List.ofFn (bellEdgeGateFn M p)) =
        (workBellTrackCircuit M 0 ++ workBellTrackCircuit M 1).mapWires (chainWorkEmb M) := by
      rw [bellEdgeList, List.flatMap_append, List.flatMap_map, List.flatMap_map,
        Cslib.Quantum.Circuit.mapWires, List.map_append, workBellTrackCircuit, workBellTrackCircuit,
        List.map_flatMap, List.map_flatMap]
      congr 1 <;>
      · refine List.flatMap_congr fun t _ => ?_
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
          bellEdgeGateFn, List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires,
          place1, place2, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
        constructor <;> (ext j; fin_cases j <;> rfl)
    rw [heq, Cslib.Quantum.Circuit.eval_mapWires_embedState]
  have hswap1 (φ : Qubits (M * 4)) :
      (chainSwap1Stage M).toCircuit.eval (embedState (chainWorkEmb M) z φ) =
        embedState (chainWorkEmb M) z ((workSwap1Circuit M x).eval φ) := by
    rw [chainSwap1Stage, circuit_eval_eq_of_matrix_eq (matrix_parallelBlockLayers_eq_flatMap _ _ _)]
    refine eval_flatMap_embedState (chainWorkEmb M) z (List.finRange M) _ _ (fun t _ ψ => ?_) φ
    rw [list_ofFn_toffoliGateFn]
    have hstep := eval_toffoliGates_embedState (chainWorkEmb M) z
      (chainWorkEmb_ne_inQubit t 0) (siteWire_ne_of_snd_ne t (by decide : (0 : Fin 4) ≠ 2)) ψ
    refine hstep.trans ?_
    rw [show z (chainInQubit t 0) = x (siteWire t 0) from padInputZero_chainInQubit x t 0]
    cases x (siteWire t 0) <;> simp
  have hswap2 (φ : Qubits (M * 4)) :
      (chainSwap2Stage M).toCircuit.eval (embedState (chainWorkEmb M) z φ) =
        embedState (chainWorkEmb M) z ((workSwap2Circuit M x).eval φ) := by
    rw [chainSwap2Stage, circuit_eval_eq_of_matrix_eq (matrix_parallelBlockLayers_eq_flatMap _ _ _)]
    refine eval_flatMap_embedState (chainWorkEmb M) z (List.finRange M) _ _ (fun t _ ψ => ?_) φ
    rw [list_ofFn_toffoliGateFn]
    have hstep := eval_toffoliGates_embedState (chainWorkEmb M) z
      (chainWorkEmb_ne_inQubit t 0) (siteWire_ne_of_snd_ne t (by decide : (1 : Fin 4) ≠ 3)) ψ
    refine hstep.trans ?_
    rw [show z (chainInQubit t 0) = x (siteWire t 0) from padInputZero_chainInQubit x t 0]
    cases x (siteWire t 0) <;> simp
  have hcz (φ : Qubits (M * 4)) :
      (chainAliceCZStage M).toCircuit.eval (embedState (chainWorkEmb M) z φ) =
        embedState (chainWorkEmb M) z ((workAliceCZCircuit M x).eval φ) := by
    rw [chainAliceCZStage,
      circuit_eval_eq_of_matrix_eq (matrix_parallelBlockLayers_eq_flatMap _ _ _)]
    refine eval_flatMap_embedState (chainWorkEmb M) z (List.finRange M) _ _ (fun t _ ψ => ?_) φ
    rw [list_ofFn_cczGateFn]
    have hstep := eval_cczGates_embedState (chainWorkEmb M) z
      (chainWorkEmb_ne_inQubit t 1) (siteWire_ne_of_snd_ne t (by decide : (2 : Fin 4) ≠ 3)) ψ
    refine hstep.trans ?_
    rw [show z (chainInQubit t 1) = x (siteWire t 1) from padInputZero_chainInQubit x t 1]
    cases x (siteWire t 1) <;> simp
  have hbob (φ : Qubits (M * 4)) :
      (chainBobCNOTStage M).toCircuit.eval (embedState (chainWorkEmb M) z φ) =
        embedState (chainWorkEmb M) z ((workBobCNOTCircuit M x).eval φ) := by
    rw [chainBobCNOTStage,
      circuit_eval_eq_of_matrix_eq (matrix_parallelBlockLayers_eq_flatMap _ _ _)]
    refine eval_flatMap_embedState (chainWorkEmb M) z (List.finRange M) _ _ (fun t _ ψ => ?_) φ
    rw [list_ofFn_toffoliGateFn]
    have hstep := eval_toffoliGates_embedState (chainWorkEmb M) z
      (chainWorkEmb_ne_inQubit t 2) (siteWire_ne_of_snd_ne t (by decide : (0 : Fin 4) ≠ 1)) ψ
    refine hstep.trans ?_
    rw [show z (chainInQubit t 2) = x (siteWire t 2) from padInputZero_chainInQubit x t 2]
    cases x (siteWire t 2) <;> simp
  have hhad (φ : Qubits (M * 4)) :
      (chainHadamardStage M).toCircuit.eval (embedState (chainWorkEmb M) z φ) =
        embedState (chainWorkEmb M) z
          ((workHadamardSubCircuit M x 0 ++ workHadamardSubCircuit M x 1 ++
            workHadamardSubCircuit M x 2 ++ workHadamardSubCircuit M x 3).eval φ) := by
    rw [chainHadamardStage,
      circuit_eval_eq_of_matrix_eq (matrix_parallelBlockLayers_eq_flatMap _ _ _)]
    have hsub (q : Fin 4) (ψ : Qubits (M * 4)) :
        Cslib.Quantum.Circuit.eval
            (((List.finRange M).map fun t => (t, q)).flatMap fun p =>
              List.ofFn fun (_ : Fin 1) =>
                place2 gateControlledH
                  (chainInQubit_ne_chainWorkQubit p.1 p.1 (hadamardCtrlIdx p.2) p.2))
            (embedState (chainWorkEmb M) z ψ) =
          embedState (chainWorkEmb M) z ((workHadamardSubCircuit M x q).eval ψ) := by
      rw [List.flatMap_map]
      refine eval_flatMap_embedState (chainWorkEmb M) z (List.finRange M) _ _ (fun t _ χ => ?_) ψ
      simp only [List.ofFn_succ, List.ofFn_zero, Cslib.Quantum.Circuit.eval_cons,
        Cslib.Quantum.Circuit.eval_nil]
      have hstep := eval_place2_controlledH_embedState (chainWorkEmb M) z
        (chainWorkEmb_ne_inQubit t (hadamardCtrlIdx q)) (siteWire t q) χ
      refine hstep.trans ?_
      rw [show z (chainInQubit t (hadamardCtrlIdx q)) = x (siteWire t (hadamardCtrlIdx q)) from
          padInputZero_chainInQubit x t (hadamardCtrlIdx q)]
      cases x (siteWire t (hadamardCtrlIdx q)) <;> simp
    simp only [hadamardSiteList, List.flatMap_append, Cslib.Quantum.Circuit.eval_append]
    rw [hsub 0, hsub 1, hsub 2, hsub 3]
  simp only [magicSquareChainCircuit, workChainCircuit, Cslib.Quantum.Circuit.run,
    LayeredQuantumCircuit.toCircuit_append, Cslib.Quantum.Circuit.eval_append]
  rw [ket_padInputZero_eq_embedState x, hbell, hswap1, hswap2, hcz, hbob, hhad]
  simp only [Cslib.Quantum.Circuit.eval_append]
  rfl

/-! #### Active-chain embedding, partitioning, and `QNC⁰` certainty -/

private def chainTrackEmb (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) (tr : Fin 2) :
    Fin (2 * (k + 1)) ↪ Fin (M * 4) :=
  ⟨fun j =>
    if j.1 % 2 = 0 then
      siteWire ⟨u.1 + j.1 / 2, by omega⟩ (if tr = 0 then 2 else 3)
    else
      siteWire ⟨u.1 + j.1 / 2 + 1, by omega⟩ (if tr = 0 then 0 else 1),
   by
    intro j₁ j₂ h
    by_cases h1 : j₁.1 % 2 = 0 <;> by_cases h2 : j₂.1 % 2 = 0
    · simp only [h1, h2, ↓reduceIte] at h
      have ht := (Prod.mk.inj (finProdFinEquiv.injective h)).1
      have hv := congrArg Fin.val ht
      dsimp only at hv
      exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceIte] at h
      have hq := (Prod.mk.inj (finProdFinEquiv.injective h)).2
      split_ifs at hq <;> simp at hq
    · simp only [h1, h2, ↓reduceIte] at h
      have hq := (Prod.mk.inj (finProdFinEquiv.injective h)).2
      split_ifs at hq <;> simp at hq
    · simp only [h1, h2, ↓reduceIte] at h
      have ht := (Prod.mk.inj (finProdFinEquiv.injective h)).1
      have hv := congrArg Fin.val ht
      dsimp only at hv
      exact Fin.ext (by omega)⟩

private theorem chainTrackEmb_even (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (tr : Fin 2) (i : ℕ) (hi : 2 * i < 2 * (k + 1)) :
    chainTrackEmb M u k huk tr ⟨2 * i, hi⟩ =
      siteWire ⟨u.1 + i, by omega⟩ (if tr = 0 then 2 else 3) := by
  have hev : (2 * i) % 2 = 0 := Nat.mul_mod_right 2 i
  have hdiv : (2 * i) / 2 = i := Nat.mul_div_right i (by decide)
  change (if (2 * i) % 2 = 0 then _ else _) = _
  rw [ite_eq_left hev]
  congr 1; exact Fin.ext (by dsimp only; omega)

private theorem chainTrackEmb_odd (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (tr : Fin 2) (i : ℕ) (hi : 2 * i + 1 < 2 * (k + 1)) :
    chainTrackEmb M u k huk tr ⟨2 * i + 1, hi⟩ =
      siteWire ⟨u.1 + i + 1, by omega⟩ (if tr = 0 then 0 else 1) := by
  have hodd : (2 * i + 1) % 2 ≠ 0 := by omega
  change (if (2 * i + 1) % 2 = 0 then _ else _) = _
  rw [ite_eq_right hodd]
  congr 1; exact Fin.ext (by dsimp only; omega)

private def activeChainEmb (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    Fin (4 * (k + 1)) ↪ Fin (M * 4) :=
  ⟨fun j =>
    if h : j.1 < 2 * (k + 1) then
      chainTrackEmb M u k huk 0 ⟨j.1, h⟩
    else
      chainTrackEmb M u k huk 1 ⟨j.1 - 2 * (k + 1), by omega⟩,
   by
    intro j₁ j₂ h
    have hdisj : ∀ a b, chainTrackEmb M u k huk 0 a ≠ chainTrackEmb M u k huk 1 b := by
      intro a b hab
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      change (if a.1 % 2 = 0 then _ else _) = (if b.1 % 2 = 0 then _ else _) at hab
      simp only [↓reduceIte, h10] at hab
      split_ifs at hab <;>
        exact absurd (Prod.mk.inj (finProdFinEquiv.injective hab)).2 (by decide)
    by_cases h1 : j₁.1 < 2 * (k + 1) <;> by_cases h2 : j₂.1 < 2 * (k + 1)
    · simp only [h1, h2, ↓reduceDIte] at h
      have := (chainTrackEmb M u k huk 0).injective h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [h1, h2, ↓reduceDIte] at h
      exact absurd h (hdisj _ _)
    · simp only [h1, h2, ↓reduceDIte] at h
      exact absurd h.symm (hdisj _ _)
    · simp only [h1, h2, ↓reduceDIte] at h
      have := (chainTrackEmb M u k huk 1).injective h
      have hv := congrArg Fin.val this
      dsimp only at hv
      exact Fin.ext (by omega)⟩

private theorem activeChainEmb_track1 (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (i : Fin (2 * (k + 1))) :
    activeChainEmb M u k huk (track1Emb k i) = chainTrackEmb M u k huk 0 i := by
  have hi : (track1Emb k i).1 < 2 * (k + 1) := i.2
  change (if h : (track1Emb k i).1 < 2 * (k + 1) then _ else _) = _
  rw [dite_eq_left hi]
  rfl

private theorem activeChainEmb_track2 (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (i : Fin (2 * (k + 1))) :
    activeChainEmb M u k huk (track2Emb k i) = chainTrackEmb M u k huk 1 i := by
  have hi : ¬(track2Emb k i).1 < 2 * (k + 1) := by rw [track2Emb_val]; omega
  change (if h : (track2Emb k i).1 < 2 * (k + 1) then _ else _) = _
  rw [dite_eq_right hi]
  congr 1; exact Fin.ext (by dsimp only; rw [track2Emb_val]; omega)

private theorem activeChainEmb_ends0 (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    activeChainEmb M u k huk (endsEmb k 0) = siteWire u 2 := by
  change activeChainEmb M u k huk (track1Emb k ⟨0, by omega⟩) = _
  rw [activeChainEmb_track1, show (⟨0, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * 0, by omega⟩ from rfl,
    chainTrackEmb_even]
  simp

private theorem activeChainEmb_ends1 (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    activeChainEmb M u k huk (endsEmb k 1) = siteWire u 3 := by
  change activeChainEmb M u k huk (track2Emb k ⟨0, by omega⟩) = _
  rw [activeChainEmb_track2, show (⟨0, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * 0, by omega⟩ from rfl,
    chainTrackEmb_even]
  simp

private theorem activeChainEmb_ends2 (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    activeChainEmb M u k huk (endsEmb k 2) = siteWire ⟨u.1 + k + 1, huk⟩ 0 := by
  change activeChainEmb M u k huk (track1Emb k ⟨2 * k + 1, by omega⟩) = _
  rw [activeChainEmb_track1, chainTrackEmb_odd]
  simp

private theorem activeChainEmb_ends3 (M : ℕ) (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    activeChainEmb M u k huk (endsEmb k 3) = siteWire ⟨u.1 + k + 1, huk⟩ 1 := by
  change activeChainEmb M u k huk (track2Emb k ⟨2 * k + 1, by omega⟩) = _
  rw [activeChainEmb_track2, chainTrackEmb_odd]
  simp

private theorem siteWire_ne_activeChainEmb_left {M : ℕ} {u t : Fin M} {k : ℕ}
    (huk : u.1 + k + 1 < M) {q : Fin 4} (hq : q = 0 ∨ q = 1)
    (hout : ¬(u.1 < t.1 ∧ t.1 ≤ u.1 + k + 1)) (j : Fin (4 * (k + 1))) :
    siteWire t q ≠ activeChainEmb M u k huk j := by
  intro heq
  have htr : ∀ (tr : Fin 2) (a : Fin (2 * (k + 1))),
      siteWire t q ≠ chainTrackEmb M u k huk tr a := by
    intro tr a h
    change siteWire t q = (if a.1 % 2 = 0 then _ else _) at h
    by_cases hev : a.1 % 2 = 0
    · rw [ite_eq_left hev] at h
      have hq' := (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rcases hq with rfl | rfl <;> split_ifs at hq' <;> simp at hq'
    · rw [ite_eq_right hev] at h
      have ht := (Prod.mk.inj (finProdFinEquiv.injective h)).1
      have hv := congrArg Fin.val ht
      dsimp only at hv
      have ha := a.2
      exact hout ⟨by omega, by omega⟩
  change siteWire t q = (if h : j.1 < 2 * (k + 1) then _ else _) at heq
  split_ifs at heq
  · exact htr 0 _ heq
  · exact htr 1 _ heq

private theorem siteWire_ne_activeChainEmb_right {M : ℕ} {u t : Fin M} {k : ℕ}
    (huk : u.1 + k + 1 < M) {q : Fin 4} (hq : q = 2 ∨ q = 3)
    (hout : ¬(u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1)) (j : Fin (4 * (k + 1))) :
    siteWire t q ≠ activeChainEmb M u k huk j := by
  intro heq
  have htr : ∀ (tr : Fin 2) (a : Fin (2 * (k + 1))),
      siteWire t q ≠ chainTrackEmb M u k huk tr a := by
    intro tr a h
    change siteWire t q = (if a.1 % 2 = 0 then _ else _) at h
    by_cases hev : a.1 % 2 = 0
    · rw [ite_eq_left hev] at h
      have ht := (Prod.mk.inj (finProdFinEquiv.injective h)).1
      have hv := congrArg Fin.val ht
      dsimp only at hv
      have ha := a.2
      exact hout ⟨by omega, by omega⟩
    · rw [ite_eq_right hev] at h
      have hq' := (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rcases hq with rfl | rfl <;> split_ifs at hq' <;> simp at hq'
  change siteWire t q = (if h : j.1 < 2 * (k + 1) then _ else _) at heq
  split_ifs at heq
  · exact htr 0 _ heq
  · exact htr 1 _ heq

private theorem activeChainFrame_comp_activeChainEmb {M : ℕ} (y : Fin (M * 4) → Bool)
    (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    activeChainFrame k (y ∘ activeChainEmb M u k huk) =
      chainFrame y u ⟨u.1 + k + 1, huk⟩ := by
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun t : Fin M => u < t ∧ t < ⟨u.1 + 0 + 1, huk⟩) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def]
      omega
    simp [activeChainFrame, swapChainZSum, swapChainXSum, chainFrame, hempty]
    rfl
  | succ k ih =>
    have huk' : u.1 + k + 1 < M := by omega
    have hsplit : Finset.univ.filter (fun t : Fin M => u < t ∧ t < ⟨u.1 + (k + 1) + 1, huk⟩) =
        insert ⟨u.1 + k + 1, huk'⟩
          (Finset.univ.filter (fun t : Fin M => u < t ∧ t < ⟨u.1 + k + 1, huk'⟩)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff]
      omega
    have hnotmem : (⟨u.1 + k + 1, huk'⟩ : Fin M) ∉
        Finset.univ.filter (fun t : Fin M => u < t ∧ t < ⟨u.1 + k + 1, huk'⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    rw [chainFrame, hsplit, Finset.sum_insert hnotmem, ← chainFrame, ← ih huk']
    have hp0 :
        (fun i : Fin (2 * (k + 1)) =>
          (y ∘ activeChainEmb M u (k + 1) huk ∘ track1Emb (k + 1)) ⟨i.1, by omega⟩) =
        (y ∘ activeChainEmb M u k huk' ∘ track1Emb k) := by
      funext i
      simp only [Function.comp_apply, activeChainEmb_track1]
      rfl
    have hp1 :
        (fun i : Fin (2 * (k + 1)) =>
          (y ∘ activeChainEmb M u (k + 1) huk ∘ track2Emb (k + 1)) ⟨i.1, by omega⟩) =
        (y ∘ activeChainEmb M u k huk' ∘ track2Emb k) := by
      funext i
      simp only [Function.comp_apply, activeChainEmb_track2]
      rfl
    have h1z : activeChainEmb M u (k + 1) huk (track1Emb (k + 1) ⟨2 * k + 1, by omega⟩) =
        siteWire ⟨u.1 + k + 1, huk'⟩ 0 := by
      rw [activeChainEmb_track1, chainTrackEmb_odd]; simp
    have h1x : activeChainEmb M u (k + 1) huk (track1Emb (k + 1) ⟨2 * k + 2, by omega⟩) =
        siteWire ⟨u.1 + k + 1, huk'⟩ 2 := by
      rw [activeChainEmb_track1,
        show (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) = ⟨2 * (k + 1), by omega⟩ from
          Fin.ext (by dsimp only; omega),
        chainTrackEmb_even]
      simp [Nat.add_assoc]
    have h2z : activeChainEmb M u (k + 1) huk (track2Emb (k + 1) ⟨2 * k + 1, by omega⟩) =
        siteWire ⟨u.1 + k + 1, huk'⟩ 1 := by
      rw [activeChainEmb_track2, chainTrackEmb_odd]; simp
    have h2x : activeChainEmb M u (k + 1) huk (track2Emb (k + 1) ⟨2 * k + 2, by omega⟩) =
        siteWire ⟨u.1 + k + 1, huk'⟩ 3 := by
      rw [activeChainEmb_track2,
        show (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 2))) = ⟨2 * (k + 1), by omega⟩ from
          Fin.ext (by dsimp only; omega),
        chainTrackEmb_even]
      simp [Nat.add_assoc]
    ext <;> simp only [activeChainFrame, swapChainZSum, swapChainXSum, siteSwapFrame,
      PauliFrame.add_def, Function.comp_apply, h1z, h1x, h2z, h2x]
    · rw [Bool.xor_comm]; congr 1; exact congrArg (swapChainZSum k) hp0
    · rw [Bool.xor_comm]; congr 1; exact congrArg (swapChainXSum k) hp0
    · rw [Bool.xor_comm]; congr 1; exact congrArg (swapChainZSum k) hp1
    · rw [Bool.xor_comm]; congr 1; exact congrArg (swapChainXSum k) hp1

private theorem list_range_filter_Ico {M a len : ℕ} (hle : a + len ≤ M) :
    (List.range M).filter (fun t => decide (a ≤ t ∧ t < a + len)) =
      (List.range len).map (a + ·) := by
  induction M generalizing len with
  | zero =>
    have : len = 0 := by omega
    subst this; simp
  | succ M ih =>
    by_cases hlen : len = 0
    · subst hlen
      simp [List.filter_eq_nil_iff]
    · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hlt : a + len ≤ M
      · have hf : decide (a ≤ M ∧ M < a + len) = false := decide_eq_false (by omega)
        rw [hf, ih hlt]
        simp
      · obtain ⟨len', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlen
        have heq : a + (len' + 1) = M + 1 := by omega
        have ht : decide (a ≤ M ∧ M < a + (len' + 1)) = true := decide_eq_true (by omega)
        have hfl : (List.range M).filter (fun t => decide (a ≤ t ∧ t < a + (len' + 1))) =
            (List.range M).filter (fun t => decide (a ≤ t ∧ t < a + len')) := by
          refine List.filter_congr fun t ht' => ?_
          have htm := List.mem_range.mp ht'
          simp only [decide_eq_decide]
          omega
        rw [ht, hfl, ih (by omega), List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp only [↓reduceIte]
        congr 2; omega

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.range_succ]
    simp [Function.comp_def, ih]

private theorem finRange_filter_Ico {M a len : ℕ} (hle : a + len ≤ M) :
    (List.finRange M).filter (fun t => decide (a ≤ t.1 ∧ t.1 < a + len)) =
      (List.finRange len).map fun i => (⟨a + i.1, by omega⟩ : Fin M) := by
  have hval : List.map Fin.val ((List.finRange M).filter
        (fun t => decide (a ≤ t.1 ∧ t.1 < a + len))) =
      List.map Fin.val ((List.finRange len).map fun i => (⟨a + i.1, by omega⟩ : Fin M)) := by
    change List.map Fin.val (List.filter ((fun t => decide (a ≤ t ∧ t < a + len)) ∘ Fin.val)
      (List.finRange M)) = _
    rw [← List.filter_map, map_val_finRange, list_range_filter_Ico hle, ← map_val_finRange len,
      List.map_map, List.map_map]
    rfl
  exact List.map_injective_iff.mpr Fin.val_injective hval

private theorem finRange_filter_eq {M : ℕ} (u : Fin M) :
    (List.finRange M).filter (fun t => decide (t = u)) = [u] := by
  have h1 : (List.finRange M).filter (fun t => decide (t = u)) =
      (List.finRange M).filter (fun t => decide (u.1 ≤ t.1 ∧ t.1 < u.1 + 1)) := by
    refine List.filter_congr fun t _ => ?_
    simp only [decide_eq_decide, Fin.ext_iff]
    omega
  rw [h1, finRange_filter_Ico (by omega : u.1 + 1 ≤ M)]
  simp [List.finRange_succ]

private theorem circuit_matrix_merge_active_rest {m N : ℕ} (e : Fin m ↪ Fin N)
    (A₁ A₂ : Cslib.Quantum.Circuit m) (R₁ R₂ : Cslib.Quantum.Circuit N)
    (hR₁ : ∀ g ∈ R₁, ∀ i j, g.wires i ≠ e j) :
    Cslib.Quantum.Circuit.matrix ((A₁.mapWires e ++ R₁) ++ (A₂.mapWires e ++ R₂)) =
      Cslib.Quantum.Circuit.matrix ((A₁ ++ A₂).mapWires e ++ (R₁ ++ R₂)) := by
  have hcomm : Cslib.Quantum.Circuit.matrix (R₁ ++ A₂.mapWires e) =
      Cslib.Quantum.Circuit.matrix (A₂.mapWires e ++ R₁) := by
    refine circuit_matrix_commute_of_disjoint _ _ ?_
    intro g₁ hg₁ g₂ hg₂ i j
    obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂
    exact hR₁ g₁ hg₁ i (g₂'.wires j)
  have hmap_app : (A₁ ++ A₂).mapWires e = A₁.mapWires e ++ A₂.mapWires e := List.map_append
  rw [hmap_app]
  simp only [Cslib.Quantum.Circuit.matrix_append] at hcomm ⊢
  calc R₂.matrix * (A₂.mapWires e).matrix * (R₁.matrix * (A₁.mapWires e).matrix)
      = R₂.matrix * ((A₂.mapWires e).matrix * R₁.matrix) * (A₁.mapWires e).matrix := by group
    _ = R₂.matrix * (R₁.matrix * (A₂.mapWires e).matrix) * (A₁.mapWires e).matrix := by
        rw [hcomm]
    _ = (R₂.matrix * R₁.matrix) * ((A₂.mapWires e).matrix * (A₁.mapWires e).matrix) := by group

private theorem place1_eq_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (U : Cslib.Quantum.Gate 1)
    {a : Fin n} {b : Fin m} (h : a = e b) :
    [place1 U a] = Cslib.Quantum.Circuit.mapWires e [place1 U b] := by
  simp only [Cslib.Quantum.Circuit.mapWires, List.map_cons, List.map_nil, List.cons.injEq,
    PlacedGate.mapWires, place1, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  apply Function.Embedding.ext; intro j; fin_cases j; exact h

private theorem place2_eq_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (U : Cslib.Quantum.Gate 2)
    {a₁ a₂ : Fin n} (ha : a₁ ≠ a₂) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    (h₁ : a₁ = e b₁) (h₂ : a₂ = e b₂) :
    [place2 U ha] = Cslib.Quantum.Circuit.mapWires e [place2 U hb] := by
  simp only [Cslib.Quantum.Circuit.mapWires, List.map_cons, List.map_nil, List.cons.injEq,
    PlacedGate.mapWires, place2, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  apply Function.Embedding.ext; intro j; fin_cases j
  · exact h₁
  · exact h₂

private theorem mapWires_mapWires {a b c : ℕ} (e₁ : Fin a ↪ Fin b) (e₂ : Fin b ↪ Fin c)
    (C : Cslib.Quantum.Circuit a) :
    Cslib.Quantum.Circuit.mapWires e₂ (Cslib.Quantum.Circuit.mapWires e₁ C) =
      Cslib.Quantum.Circuit.mapWires (e₁.trans e₂) C := by
  simp [Cslib.Quantum.Circuit.mapWires, List.map_map, PlacedGate.mapWires,
    Function.Embedding.trans_assoc, Function.comp_def]

private theorem flatMap_singleton_eq_map {α β : Type*} (L : List α) (f : α → β) :
    L.flatMap (fun i => [f i]) = L.map f := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem partition_workBellTrack0 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    ∃ R, (workBellTrackCircuit M 0).matrix =
      (((swapChainBellPrep k).mapWires (track1Emb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let E := activeChainEmb M u k huk
  let p : Fin (M - 1) → Bool := fun t => decide (u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1)
  let C : Fin (M - 1) → Cslib.Quantum.Circuit (M * 4) := fun t =>
    [ place1 Cslib.Quantum.Gate.hadamard
        (siteWire ⟨t.1, by omega⟩ (if (0 : Fin 2) = 0 then 2 else 3)),
      place2 Cslib.Quantum.Gate.cnot (show
        siteWire ⟨t.1, by omega⟩ (if (0 : Fin 2) = 0 then 2 else 3) ≠
        siteWire ⟨t.1 + 1, by omega⟩ (if (0 : Fin 2) = 0 then 0 else 1) by
          intro h; have hq := (Prod.mk.inj (finProdFinEquiv.injective h)).2
          split_ifs at hq <;> simp at hq) ]
  let A : Fin (M - 1) → Cslib.Quantum.Circuit (4 * (k + 1)) := fun t =>
    if ht : t.1 - u.1 < k + 1 then
      Cslib.Quantum.Circuit.mapWires (track1Emb k)
        [ place1 Cslib.Quantum.Gate.hadamard ⟨2 * (t.1 - u.1), by omega⟩,
          place2 Cslib.Quantum.Gate.cnot (show (⟨2 * (t.1 - u.1), by omega⟩ : Fin (2 * (k + 1))) ≠
            ⟨2 * (t.1 - u.1) + 1, by omega⟩ by intro h; simp at h) ]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange (M - 1)) p C A
    (by
      intro t _ hpt
      have htb : u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1 := of_decide_eq_true hpt
      have ht : t.1 - u.1 < k + 1 := by omega
      have h1 : siteWire ⟨t.1, by omega⟩ 2 = E (track1Emb k ⟨2 * (t.1 - u.1), by omega⟩) := by
        rw [activeChainEmb_track1, chainTrackEmb_even]
        simp only [↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      have h2 : siteWire ⟨t.1 + 1, by omega⟩ 0 =
          E (track1Emb k ⟨2 * (t.1 - u.1) + 1, by omega⟩) := by
        rw [activeChainEmb_track1, chainTrackEmb_odd]
        simp only [↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      simp only [C, A, ht, ↓reduceDIte, ↓reduceIte, Cslib.Quantum.Circuit.mapWires, List.map_cons,
        List.map_nil, List.cons.injEq, PlacedGate.mapWires, place1, place2, PlacedGate.mk.injEq,
        heq_eq_eq, true_and, and_true]
      constructor
      · apply Function.Embedding.ext; intro j; fin_cases j; exact h1
      · apply Function.Embedding.ext; intro j; fin_cases j
        · exact h1
        · exact h2)
    (by
      intro t _ hpt g hg i j
      have hout : ¬(u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1) := of_decide_eq_false hpt
      simp only [C, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · fin_cases i; exact siteWire_ne_activeChainEmb_right huk (Or.inl rfl) hout j
      · fin_cases i
        · exact siteWire_ne_activeChainEmb_right huk (Or.inl rfl) hout j
        · exact siteWire_ne_activeChainEmb_left huk (Or.inl rfl) (by dsimp only; omega) j)
  refine ⟨_, ?_, hd⟩
  rw [workBellTrackCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange (M - 1)).flatMap C) =
    (Cslib.Quantum.Circuit.mapWires E ((swapChainBellPrep k).mapWires (track1Emb k)) ++ _).matrix
  rw [hm]
  congr 3
  have hfilt : (List.finRange (M - 1)).filter p =
      (List.finRange (k + 1)).map fun i => (⟨u.1 + i.1, by omega⟩ : Fin (M - 1)) := by
    simpa only [p, Nat.add_assoc] using
      finRange_filter_Ico (M := M - 1) (a := u.1) (len := k + 1) (by omega)
  rw [hfilt, List.flatMap_map, swapChainBellPrep, Cslib.Quantum.Circuit.mapWires, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  have hi : u.1 + i.1 - u.1 < k + 1 := by omega
  simp only [A, hi, ↓reduceDIte, Cslib.Quantum.Circuit.mapWires,
    List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires, place1, place2,
    PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  constructor
  · apply Function.Embedding.ext; intro j; fin_cases j
    change track1Emb k ⟨2 * (u.1 + i.1 - u.1), _⟩ = track1Emb k ⟨2 * i.1, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)
  · apply Function.Embedding.ext; intro j; fin_cases j
    · change track1Emb k ⟨2 * (u.1 + i.1 - u.1), _⟩ = track1Emb k ⟨2 * i.1, _⟩
      congr 1; exact Fin.ext (by dsimp only; omega)
    · change track1Emb k ⟨2 * (u.1 + i.1 - u.1) + 1, _⟩ = track1Emb k ⟨2 * i.1 + 1, _⟩
      congr 1; exact Fin.ext (by dsimp only; omega)

private theorem partition_workBellTrack1 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M) :
    ∃ R, (workBellTrackCircuit M 1).matrix =
      (((swapChainBellPrep k).mapWires (track2Emb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let E := activeChainEmb M u k huk
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let p : Fin (M - 1) → Bool := fun t => decide (u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1)
  let C : Fin (M - 1) → Cslib.Quantum.Circuit (M * 4) := fun t =>
    [ place1 Cslib.Quantum.Gate.hadamard
        (siteWire ⟨t.1, by omega⟩ (if (1 : Fin 2) = 0 then 2 else 3)),
      place2 Cslib.Quantum.Gate.cnot (show
        siteWire ⟨t.1, by omega⟩ (if (1 : Fin 2) = 0 then 2 else 3) ≠
        siteWire ⟨t.1 + 1, by omega⟩ (if (1 : Fin 2) = 0 then 0 else 1) by
          intro h; have hq := (Prod.mk.inj (finProdFinEquiv.injective h)).2
          split_ifs at hq <;> simp at hq) ]
  let A : Fin (M - 1) → Cslib.Quantum.Circuit (4 * (k + 1)) := fun t =>
    if ht : t.1 - u.1 < k + 1 then
      Cslib.Quantum.Circuit.mapWires (track2Emb k)
        [ place1 Cslib.Quantum.Gate.hadamard ⟨2 * (t.1 - u.1), by omega⟩,
          place2 Cslib.Quantum.Gate.cnot (show (⟨2 * (t.1 - u.1), by omega⟩ : Fin (2 * (k + 1))) ≠
            ⟨2 * (t.1 - u.1) + 1, by omega⟩ by intro h; simp at h) ]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange (M - 1)) p C A
    (by
      intro t _ hpt
      have htb : u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1 := of_decide_eq_true hpt
      have ht : t.1 - u.1 < k + 1 := by omega
      have h1 : siteWire ⟨t.1, by omega⟩ 3 = E (track2Emb k ⟨2 * (t.1 - u.1), by omega⟩) := by
        rw [activeChainEmb_track2, chainTrackEmb_even]
        simp only [h10, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      have h2 : siteWire ⟨t.1 + 1, by omega⟩ 1 =
          E (track2Emb k ⟨2 * (t.1 - u.1) + 1, by omega⟩) := by
        rw [activeChainEmb_track2, chainTrackEmb_odd]
        simp only [h10, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      simp only [C, A, ht, ↓reduceDIte, h10, ↓reduceIte, Cslib.Quantum.Circuit.mapWires,
        List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires, place1, place2,
        PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
      constructor
      · apply Function.Embedding.ext; intro j; fin_cases j; exact h1
      · apply Function.Embedding.ext; intro j; fin_cases j
        · exact h1
        · exact h2)
    (by
      intro t _ hpt g hg i j
      have hout : ¬(u.1 ≤ t.1 ∧ t.1 < u.1 + k + 1) := of_decide_eq_false hpt
      simp only [C, h10, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · fin_cases i; exact siteWire_ne_activeChainEmb_right huk (Or.inr rfl) hout j
      · fin_cases i
        · exact siteWire_ne_activeChainEmb_right huk (Or.inr rfl) hout j
        · exact siteWire_ne_activeChainEmb_left huk (Or.inr rfl) (by dsimp only; omega) j)
  refine ⟨_, ?_, hd⟩
  rw [workBellTrackCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange (M - 1)).flatMap C) =
    (Cslib.Quantum.Circuit.mapWires E ((swapChainBellPrep k).mapWires (track2Emb k)) ++ _).matrix
  rw [hm]
  congr 3
  have hfilt : (List.finRange (M - 1)).filter p =
      (List.finRange (k + 1)).map fun i => (⟨u.1 + i.1, by omega⟩ : Fin (M - 1)) := by
    simpa only [p, Nat.add_assoc] using
      finRange_filter_Ico (M := M - 1) (a := u.1) (len := k + 1) (by omega)
  rw [hfilt, List.flatMap_map, swapChainBellPrep, Cslib.Quantum.Circuit.mapWires, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  have hi : u.1 + i.1 - u.1 < k + 1 := by omega
  simp only [A, hi, ↓reduceDIte, Cslib.Quantum.Circuit.mapWires,
    List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires, place1, place2,
    PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  constructor
  · apply Function.Embedding.ext; intro j; fin_cases j
    change track2Emb k ⟨2 * (u.1 + i.1 - u.1), _⟩ = track2Emb k ⟨2 * i.1, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)
  · apply Function.Embedding.ext; intro j; fin_cases j
    · change track2Emb k ⟨2 * (u.1 + i.1 - u.1), _⟩ = track2Emb k ⟨2 * i.1, _⟩
      congr 1; exact Fin.ext (by dsimp only; omega)
    · change track2Emb k ⟨2 * (u.1 + i.1 - u.1) + 1, _⟩ = track2Emb k ⟨2 * i.1 + 1, _⟩
      congr 1; exact Fin.ext (by dsimp only; omega)

private theorem partition_workSwap1 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workSwap1Circuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c)).matrix =
      (((swapChainCNOTs k).mapWires (track1Emb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  have huv_ne : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  let p : Fin M → Bool := fun t => decide (u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + k)
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t 0) then
      [place2 Cslib.Quantum.Gate.cnot (siteWire_ne_of_snd_ne t (by decide : (0 : Fin 4) ≠ 2))]
    else []
  let A : Fin M → Cslib.Quantum.Circuit (4 * (k + 1)) := fun t =>
    if ht : t.1 - (u.1 + 1) < k then
      Cslib.Quantum.Circuit.mapWires (track1Emb k)
        [place2 Cslib.Quantum.Gate.cnot
          (show (⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩ : Fin (2 * (k + 1))) ≠
            ⟨2 * (t.1 - (u.1 + 1)) + 2, by omega⟩ by intro h; simp at h)]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M) p C A
    (by
      intro t _ hpt
      have htb : u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + k := of_decide_eq_true hpt
      have htu : t ≠ u := by intro h; subst h; omega
      have htv : t ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
      have hx0 : x (siteWire t 0) = true := by
        simp [x, chainRoleInput_siteWire, htu, htv, roleBits]
      have ht : t.1 - (u.1 + 1) < k := by omega
      have h1 : siteWire t 0 = E (track1Emb k ⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩) := by
        rw [activeChainEmb_track1, chainTrackEmb_odd]
        simp only [↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      have h2 : siteWire t 2 = E (track1Emb k ⟨2 * (t.1 - (u.1 + 1)) + 2, by omega⟩) := by
        rw [activeChainEmb_track1,
          show (⟨2 * (t.1 - (u.1 + 1)) + 2, by omega⟩ : Fin (2 * (k + 1))) =
            ⟨2 * (t.1 - (u.1 + 1) + 1), by omega⟩ from Fin.ext (by dsimp only; omega),
          chainTrackEmb_even]
        simp only [↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      simp only [C, hx0, ↓reduceIte, A, ht, ↓reduceDIte, mapWires_mapWires]
      exact place2_eq_mapWires ((track1Emb k).trans E) Cslib.Quantum.Gate.cnot _ _ h1 h2)
    (by
      intro t _ hpt g hg i j
      have hout : ¬(u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + k) := of_decide_eq_false hpt
      by_cases htu : t = u
      · subst htu
        have hx0 : x (siteWire t 0) = false := by
          simp only [x, chainRoleInput_siteWire, ↓reduceIte]; fin_cases r <;> rfl
        simp [C, hx0] at hg
      · by_cases htv : t = v
        · have hx0 : x (siteWire t 0) = false := by
            rw [htv]; simp only [x, chainRoleInput_siteWire, huv_ne.symm, ↓reduceIte]
            fin_cases c <;> rfl
          simp [C, hx0] at hg
        · have hv_ne : t.1 ≠ u.1 + k + 1 := fun h => htv (Fin.ext h)
          have hu_ne : t.1 ≠ u.1 := fun h => htu (Fin.ext h)
          dsimp only [C] at hg
          split_ifs at hg
          · simp only [List.mem_singleton] at hg; subst hg
            fin_cases i
            · exact siteWire_ne_activeChainEmb_left huk (Or.inl rfl) (by omega) j
            · exact siteWire_ne_activeChainEmb_right huk (Or.inl rfl) (by omega) j
          · simp at hg)
  refine ⟨_, ?_, hd⟩
  rw [workSwap1Circuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) =
    (Cslib.Quantum.Circuit.mapWires E ((swapChainCNOTs k).mapWires (track1Emb k)) ++ _).matrix
  rw [hm]
  congr 3
  have hfilt : (List.finRange M).filter p =
      (List.finRange k).map fun i => (⟨u.1 + 1 + i.1, by omega⟩ : Fin M) :=
    finRange_filter_Ico (by omega)
  rw [hfilt, List.flatMap_map, swapChainCNOTs, Cslib.Quantum.Circuit.mapWires, List.map_map,
    ← flatMap_singleton_eq_map]
  refine List.flatMap_congr fun i _ => ?_
  have hi : u.1 + 1 + i.1 - (u.1 + 1) < k := by omega
  simp only [Function.comp_apply, A, hi, ↓reduceDIte, Cslib.Quantum.Circuit.mapWires,
    List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires, place2,
    PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  apply Function.Embedding.ext; intro j; fin_cases j
  · change track1Emb k ⟨2 * (u.1 + 1 + i.1 - (u.1 + 1)) + 1, _⟩ = track1Emb k ⟨2 * i.1 + 1, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)
  · change track1Emb k ⟨2 * (u.1 + 1 + i.1 - (u.1 + 1)) + 2, _⟩ = track1Emb k ⟨2 * i.1 + 2, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem partition_workSwap2 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workSwap2Circuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c)).matrix =
      (((swapChainCNOTs k).mapWires (track2Emb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have huv_ne : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  let p : Fin M → Bool := fun t => decide (u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + k)
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t 0) then
      [place2 Cslib.Quantum.Gate.cnot (siteWire_ne_of_snd_ne t (by decide : (1 : Fin 4) ≠ 3))]
    else []
  let A : Fin M → Cslib.Quantum.Circuit (4 * (k + 1)) := fun t =>
    if ht : t.1 - (u.1 + 1) < k then
      Cslib.Quantum.Circuit.mapWires (track2Emb k)
        [place2 Cslib.Quantum.Gate.cnot
          (show (⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩ : Fin (2 * (k + 1))) ≠
            ⟨2 * (t.1 - (u.1 + 1)) + 2, by omega⟩ by intro h; simp at h)]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M) p C A
    (by
      intro t _ hpt
      have htb : u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + k := of_decide_eq_true hpt
      have htu : t ≠ u := by intro h; subst h; omega
      have htv : t ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
      have hx0 : x (siteWire t 0) = true := by
        simp [x, chainRoleInput_siteWire, htu, htv, roleBits]
      have ht : t.1 - (u.1 + 1) < k := by omega
      have h1 : siteWire t 1 = E (track2Emb k ⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩) := by
        rw [activeChainEmb_track2, chainTrackEmb_odd]
        simp only [h10, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      have h2 : siteWire t 3 = E (track2Emb k ⟨2 * (t.1 - (u.1 + 1)) + 2, by omega⟩) := by
        rw [activeChainEmb_track2,
          show (⟨2 * (t.1 - (u.1 + 1)) + 2, by omega⟩ : Fin (2 * (k + 1))) =
            ⟨2 * (t.1 - (u.1 + 1) + 1), by omega⟩ from Fin.ext (by dsimp only; omega),
          chainTrackEmb_even]
        simp only [h10, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      simp only [C, hx0, ↓reduceIte, A, ht, ↓reduceDIte, mapWires_mapWires]
      exact place2_eq_mapWires ((track2Emb k).trans E) Cslib.Quantum.Gate.cnot _ _ h1 h2)
    (by
      intro t _ hpt g hg i j
      have hout : ¬(u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + k) := of_decide_eq_false hpt
      by_cases htu : t = u
      · subst htu
        have hx0 : x (siteWire t 0) = false := by
          simp only [x, chainRoleInput_siteWire, ↓reduceIte]; fin_cases r <;> rfl
        simp [C, hx0] at hg
      · by_cases htv : t = v
        · have hx0 : x (siteWire t 0) = false := by
            rw [htv]; simp only [x, chainRoleInput_siteWire, huv_ne.symm, ↓reduceIte]
            fin_cases c <;> rfl
          simp [C, hx0] at hg
        · have hv_ne : t.1 ≠ u.1 + k + 1 := fun h => htv (Fin.ext h)
          have hu_ne : t.1 ≠ u.1 := fun h => htu (Fin.ext h)
          dsimp only [C] at hg
          split_ifs at hg
          · simp only [List.mem_singleton] at hg; subst hg
            fin_cases i
            · exact siteWire_ne_activeChainEmb_left huk (Or.inr rfl) (by omega) j
            · exact siteWire_ne_activeChainEmb_right huk (Or.inr rfl) (by omega) j
          · simp at hg)
  refine ⟨_, ?_, hd⟩
  rw [workSwap2Circuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) =
    (Cslib.Quantum.Circuit.mapWires E ((swapChainCNOTs k).mapWires (track2Emb k)) ++ _).matrix
  rw [hm]
  congr 3
  have hfilt : (List.finRange M).filter p =
      (List.finRange k).map fun i => (⟨u.1 + 1 + i.1, by omega⟩ : Fin M) :=
    finRange_filter_Ico (by omega)
  rw [hfilt, List.flatMap_map, swapChainCNOTs, Cslib.Quantum.Circuit.mapWires, List.map_map,
    ← flatMap_singleton_eq_map]
  refine List.flatMap_congr fun i _ => ?_
  have hi : u.1 + 1 + i.1 - (u.1 + 1) < k := by omega
  simp only [Function.comp_apply, A, hi, ↓reduceDIte, Cslib.Quantum.Circuit.mapWires,
    List.map_cons, List.map_nil, List.cons.injEq, PlacedGate.mapWires, place2,
    PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  apply Function.Embedding.ext; intro j; fin_cases j
  · change track2Emb k ⟨2 * (u.1 + 1 + i.1 - (u.1 + 1)) + 1, _⟩ = track2Emb k ⟨2 * i.1 + 1, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)
  · change track2Emb k ⟨2 * (u.1 + 1 + i.1 - (u.1 + 1)) + 2, _⟩ = track2Emb k ⟨2 * i.1 + 2, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem partition_workAliceCZ {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workAliceCZCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c)).matrix =
      (((aliceCZCircuit r).mapWires (endsEmb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t 1) then
      [place2 gateCZ (siteWire_ne_of_snd_ne t (by decide : (2 : Fin 4) ≠ 3))]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M)
    (fun t => decide (t = u)) C (fun _ => (aliceCZCircuit r).mapWires (endsEmb k))
    (by
      intro t _ htu
      have htu' : t = u := of_decide_eq_true htu
      subst htu'
      fin_cases r
      · have hx1 : x (siteWire t 1) = false := by simp [x, chainRoleInput_siteWire, roleBits]
        simp [C, hx1, aliceCZCircuit]
      · have hx1 : x (siteWire t 1) = false := by simp [x, chainRoleInput_siteWire, roleBits]
        simp [C, hx1, aliceCZCircuit]
      · have hx1 : x (siteWire t 1) = true := by simp [x, chainRoleInput_siteWire, roleBits]
        simp only [C, hx1, ↓reduceIte, aliceCZCircuit, mapWires_mapWires]
        exact place2_eq_mapWires ((endsEmb k).trans E) gateCZ _ _
          (activeChainEmb_ends0 M t k huk).symm (activeChainEmb_ends1 M t k huk).symm)
    (by
      intro t _ htu g hg i j
      have htu' : t ≠ u := of_decide_eq_false htu
      have hx1 : x (siteWire t 1) = false := by
        simp only [x, chainRoleInput_siteWire, htu', ↓reduceIte]
        split_ifs
        · fin_cases c <;> rfl
        · rfl
      simp [C, hx1] at hg)
  refine ⟨_, ?_, hd⟩
  rw [workAliceCZCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) = _
  rw [hm, finRange_filter_eq u]
  simp
  rfl

private theorem partition_workBobCNOT {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workBobCNOTCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c)).matrix =
      (((bobCNOTCircuit c).mapWires (endsEmb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  have huv_ne : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t 2) then
      [place2 Cslib.Quantum.Gate.cnot (siteWire_ne_of_snd_ne t (by decide : (0 : Fin 4) ≠ 1))]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M)
    (fun t => decide (t = v)) C (fun _ => (bobCNOTCircuit c).mapWires (endsEmb k))
    (by
      intro t _ htv
      have htv' : t = v := of_decide_eq_true htv
      subst htv'
      fin_cases c
      · have hx2 : x (siteWire v 2) = false := by
          simp [x, chainRoleInput_siteWire, huv_ne.symm, roleBits]
        simp [C, hx2, bobCNOTCircuit]
      · have hx2 : x (siteWire v 2) = false := by
          simp [x, chainRoleInput_siteWire, huv_ne.symm, roleBits]
        simp [C, hx2, bobCNOTCircuit]
      · have hx2 : x (siteWire v 2) = true := by
          simp [x, chainRoleInput_siteWire, huv_ne.symm, roleBits]
        simp only [C, hx2, ↓reduceIte, bobCNOTCircuit, mapWires_mapWires]
        exact place2_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.cnot _ _
          (activeChainEmb_ends2 M u k huk).symm (activeChainEmb_ends3 M u k huk).symm)
    (by
      intro t _ htv g hg i j
      have htv' : t ≠ v := of_decide_eq_false htv
      have hx2 : x (siteWire t 2) = false := by
        simp only [x, chainRoleInput_siteWire, htv', ↓reduceIte]
        split_ifs
        · fin_cases r <;> rfl
        · rfl
      simp [C, hx2] at hg)
  refine ⟨_, ?_, hd⟩
  rw [workBobCNOTCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) = _
  rw [hm, finRange_filter_eq v]
  simp
  rfl

private theorem partition_workH0 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workHadamardSubCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c) 0).matrix =
      ((((swapChainHs k).mapWires (track1Emb k) ++
        (bobH0Circuit c).mapWires (endsEmb k))).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  have huv_ne : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  let p : Fin M → Bool := fun t => decide (u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + (k + 1))
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t (hadamardCtrlIdx 0)) then
      [place1 Cslib.Quantum.Gate.hadamard (siteWire t 0)]
    else []
  let A : Fin M → Cslib.Quantum.Circuit (4 * (k + 1)) := fun t =>
    if ht : t.1 - (u.1 + 1) < k then
      Cslib.Quantum.Circuit.mapWires (track1Emb k)
        [place1 Cslib.Quantum.Gate.hadamard ⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩]
    else (bobH0Circuit c).mapWires (endsEmb k)
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M) p C A
    (by
      intro t _ hpt
      have htb : u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + (k + 1) := of_decide_eq_true hpt
      have htu : t ≠ u := by intro h; subst h; omega
      by_cases hlt : t.1 - (u.1 + 1) < k
      · have htv : t ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
        have hx3 : x (siteWire t (hadamardCtrlIdx 0)) = true := by
          simp [x, chainRoleInput_siteWire, htu, htv, hadamardCtrlIdx, roleBits]
        have h1 : siteWire t 0 = E (track1Emb k ⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩) := by
          rw [activeChainEmb_track1, chainTrackEmb_odd]
          simp only [↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
        simp only [C, hx3, ↓reduceIte, A, hlt, ↓reduceDIte, mapWires_mapWires]
        exact place1_eq_mapWires ((track1Emb k).trans E) Cslib.Quantum.Gate.hadamard h1
      · have htv : t = v := Fin.ext (by dsimp [v]; omega)
        subst htv
        simp only [A, hlt, ↓reduceDIte]
        fin_cases c
        · have hx3 : x (siteWire v (hadamardCtrlIdx 0)) = true := by
            simp [x, chainRoleInput_siteWire, huv_ne.symm, hadamardCtrlIdx, roleBits]
          simp only [C, hx3, ↓reduceIte, bobH0Circuit, mapWires_mapWires]
          exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
            (activeChainEmb_ends2 M u k huk).symm
        · have hx3 : x (siteWire v (hadamardCtrlIdx 0)) = false := by
            simp [x, chainRoleInput_siteWire, huv_ne.symm, hadamardCtrlIdx, roleBits]
          simp [C, hx3, bobH0Circuit]
        · have hx3 : x (siteWire v (hadamardCtrlIdx 0)) = true := by
            simp [x, chainRoleInput_siteWire, huv_ne.symm, hadamardCtrlIdx, roleBits]
          simp only [C, hx3, ↓reduceIte, bobH0Circuit, mapWires_mapWires]
          exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
            (activeChainEmb_ends2 M u k huk).symm)
    (by
      intro t _ hpt g hg i j
      have hout : ¬(u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + (k + 1)) := of_decide_eq_false hpt
      dsimp only [C] at hg
      split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg
        fin_cases i; exact siteWire_ne_activeChainEmb_left huk (Or.inl rfl) (by omega) j
      · simp at hg)
  refine ⟨_, ?_, hd⟩
  rw [workHadamardSubCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) =
    (Cslib.Quantum.Circuit.mapWires E ((swapChainHs k).mapWires (track1Emb k) ++
      (bobH0Circuit c).mapWires (endsEmb k)) ++ _).matrix
  rw [hm]
  congr 3
  have hfilt : (List.finRange M).filter p =
      (List.finRange (k + 1)).map fun i => (⟨u.1 + 1 + i.1, by omega⟩ : Fin M) :=
    finRange_filter_Ico (by omega)
  rw [hfilt, List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map,
    List.flatMap_map]
  congr 1
  · rw [swapChainHs, Cslib.Quantum.Circuit.mapWires, List.map_map, ← flatMap_singleton_eq_map]
    refine List.flatMap_congr fun i _ => ?_
    have hi : u.1 + 1 + i.1 - (u.1 + 1) < k := by omega
    simp only [Function.comp_apply, Fin.val_castSucc, A, hi, ↓reduceDIte,
      Cslib.Quantum.Circuit.mapWires, List.map_cons, List.map_nil, List.cons.injEq,
      PlacedGate.mapWires, place1, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
    apply Function.Embedding.ext; intro j; fin_cases j
    change track1Emb k ⟨2 * (u.1 + 1 + i.1 - (u.1 + 1)) + 1, _⟩ = track1Emb k ⟨2 * i.1 + 1, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)
  · simp [A]

private theorem partition_workH1 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workHadamardSubCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c) 1).matrix =
      ((((swapChainHs k).mapWires (track2Emb k) ++
        (bobH1Circuit c).mapWires (endsEmb k))).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have huv_ne : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  let p : Fin M → Bool := fun t => decide (u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + (k + 1))
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t (hadamardCtrlIdx 1)) then
      [place1 Cslib.Quantum.Gate.hadamard (siteWire t 1)]
    else []
  let A : Fin M → Cslib.Quantum.Circuit (4 * (k + 1)) := fun t =>
    if ht : t.1 - (u.1 + 1) < k then
      Cslib.Quantum.Circuit.mapWires (track2Emb k)
        [place1 Cslib.Quantum.Gate.hadamard ⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩]
    else (bobH1Circuit c).mapWires (endsEmb k)
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M) p C A
    (by
      intro t _ hpt
      have htb : u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + (k + 1) := of_decide_eq_true hpt
      have htu : t ≠ u := by intro h; subst h; omega
      by_cases hlt : t.1 - (u.1 + 1) < k
      · have htv : t ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
        have hx4 : x (siteWire t (hadamardCtrlIdx 1)) = true := by
          simp [x, chainRoleInput_siteWire, htu, htv, hadamardCtrlIdx, roleBits]
        have h1 : siteWire t 1 = E (track2Emb k ⟨2 * (t.1 - (u.1 + 1)) + 1, by omega⟩) := by
          rw [activeChainEmb_track2, chainTrackEmb_odd]
          simp only [h10, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
        simp only [C, hx4, ↓reduceIte, A, hlt, ↓reduceDIte, mapWires_mapWires]
        exact place1_eq_mapWires ((track2Emb k).trans E) Cslib.Quantum.Gate.hadamard h1
      · have htv : t = v := Fin.ext (by dsimp [v]; omega)
        subst htv
        simp only [A, hlt, ↓reduceDIte]
        fin_cases c
        · have hx4 : x (siteWire v (hadamardCtrlIdx 1)) = false := by
            simp [x, chainRoleInput_siteWire, huv_ne.symm, hadamardCtrlIdx, roleBits]
          simp [C, hx4, bobH1Circuit]
        · have hx4 : x (siteWire v (hadamardCtrlIdx 1)) = true := by
            simp [x, chainRoleInput_siteWire, huv_ne.symm, hadamardCtrlIdx, roleBits]
          simp only [C, hx4, ↓reduceIte, bobH1Circuit, mapWires_mapWires]
          exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
            (activeChainEmb_ends3 M u k huk).symm
        · have hx4 : x (siteWire v (hadamardCtrlIdx 1)) = false := by
            simp [x, chainRoleInput_siteWire, huv_ne.symm, hadamardCtrlIdx, roleBits]
          simp [C, hx4, bobH1Circuit])
    (by
      intro t _ hpt g hg i j
      have hout : ¬(u.1 + 1 ≤ t.1 ∧ t.1 < u.1 + 1 + (k + 1)) := of_decide_eq_false hpt
      dsimp only [C] at hg
      split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg
        fin_cases i; exact siteWire_ne_activeChainEmb_left huk (Or.inr rfl) (by omega) j
      · simp at hg)
  refine ⟨_, ?_, hd⟩
  rw [workHadamardSubCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) =
    (Cslib.Quantum.Circuit.mapWires E ((swapChainHs k).mapWires (track2Emb k) ++
      (bobH1Circuit c).mapWires (endsEmb k)) ++ _).matrix
  rw [hm]
  congr 3
  have hfilt : (List.finRange M).filter p =
      (List.finRange (k + 1)).map fun i => (⟨u.1 + 1 + i.1, by omega⟩ : Fin M) :=
    finRange_filter_Ico (by omega)
  rw [hfilt, List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map,
    List.flatMap_map]
  congr 1
  · rw [swapChainHs, Cslib.Quantum.Circuit.mapWires, List.map_map, ← flatMap_singleton_eq_map]
    refine List.flatMap_congr fun i _ => ?_
    have hi : u.1 + 1 + i.1 - (u.1 + 1) < k := by omega
    simp only [Function.comp_apply, Fin.val_castSucc, A, hi, ↓reduceDIte,
      Cslib.Quantum.Circuit.mapWires, List.map_cons, List.map_nil, List.cons.injEq,
      PlacedGate.mapWires, place1, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
    apply Function.Embedding.ext; intro j; fin_cases j
    change track2Emb k ⟨2 * (u.1 + 1 + i.1 - (u.1 + 1)) + 1, _⟩ = track2Emb k ⟨2 * i.1 + 1, _⟩
    congr 1; exact Fin.ext (by dsimp only; omega)
  · simp [A]

private theorem partition_workH2 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workHadamardSubCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c) 2).matrix =
      (((aliceH0Circuit r).mapWires (endsEmb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t (hadamardCtrlIdx 2)) then
      [place1 Cslib.Quantum.Gate.hadamard (siteWire t 2)]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M)
    (fun t => decide (t = u)) C (fun _ => (aliceH0Circuit r).mapWires (endsEmb k))
    (by
      intro t _ htu
      have htu' : t = u := of_decide_eq_true htu
      subst htu'
      fin_cases r
      · have hx5 : x (siteWire t (hadamardCtrlIdx 2)) = true := by
          simp [x, chainRoleInput_siteWire, hadamardCtrlIdx, roleBits]
        simp only [C, hx5, ↓reduceIte, aliceH0Circuit, mapWires_mapWires]
        exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
          (activeChainEmb_ends0 M t k huk).symm
      · have hx5 : x (siteWire t (hadamardCtrlIdx 2)) = false := by
          simp [x, chainRoleInput_siteWire, hadamardCtrlIdx, roleBits]
        simp [C, hx5, aliceH0Circuit]
      · have hx5 : x (siteWire t (hadamardCtrlIdx 2)) = true := by
          simp [x, chainRoleInput_siteWire, hadamardCtrlIdx, roleBits]
        simp only [C, hx5, ↓reduceIte, aliceH0Circuit, mapWires_mapWires]
        exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
          (activeChainEmb_ends0 M t k huk).symm)
    (by
      intro t _ htu g hg i j
      have htu' : t ≠ u := of_decide_eq_false htu
      have hx5 : x (siteWire t (hadamardCtrlIdx 2)) = false := by
        simp only [x, chainRoleInput_siteWire, htu', ↓reduceIte, hadamardCtrlIdx]
        split_ifs
        · fin_cases c <;> rfl
        · rfl
      simp [C, hx5] at hg)
  refine ⟨_, ?_, hd⟩
  rw [workHadamardSubCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) = _
  rw [hm, finRange_filter_eq u]
  simp
  rfl

private theorem partition_workH3 {M : ℕ} (u : Fin M) (k : ℕ) (huk : u.1 + k + 1 < M)
    (r c : Fin 3) :
    ∃ R, (workHadamardSubCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c) 3).matrix =
      (((aliceH1Circuit r).mapWires (endsEmb k)).mapWires
        (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  let v : Fin M := ⟨u.1 + k + 1, huk⟩
  let x := chainRoleInput M u v r c
  let E := activeChainEmb M u k huk
  let C : Fin M → Cslib.Quantum.Circuit (M * 4) := fun t =>
    if x (siteWire t (hadamardCtrlIdx 3)) then
      [place1 Cslib.Quantum.Gate.hadamard (siteWire t 3)]
    else []
  obtain ⟨hm, hd⟩ := circuit_matrix_partition_flatMap E (List.finRange M)
    (fun t => decide (t = u)) C (fun _ => (aliceH1Circuit r).mapWires (endsEmb k))
    (by
      intro t _ htu
      have htu' : t = u := of_decide_eq_true htu
      subst htu'
      fin_cases r
      · have hx6 : x (siteWire t (hadamardCtrlIdx 3)) = true := by
          simp [x, chainRoleInput_siteWire, hadamardCtrlIdx, roleBits]
        simp only [C, hx6, ↓reduceIte, aliceH1Circuit, mapWires_mapWires]
        exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
          (activeChainEmb_ends1 M t k huk).symm
      · have hx6 : x (siteWire t (hadamardCtrlIdx 3)) = false := by
          simp [x, chainRoleInput_siteWire, hadamardCtrlIdx, roleBits]
        simp [C, hx6, aliceH1Circuit]
      · have hx6 : x (siteWire t (hadamardCtrlIdx 3)) = true := by
          simp [x, chainRoleInput_siteWire, hadamardCtrlIdx, roleBits]
        simp only [C, hx6, ↓reduceIte, aliceH1Circuit, mapWires_mapWires]
        exact place1_eq_mapWires ((endsEmb k).trans E) Cslib.Quantum.Gate.hadamard
          (activeChainEmb_ends1 M t k huk).symm)
    (by
      intro t _ htu g hg i j
      have htu' : t ≠ u := of_decide_eq_false htu
      have hx6 : x (siteWire t (hadamardCtrlIdx 3)) = false := by
        simp only [x, chainRoleInput_siteWire, htu', ↓reduceIte, hadamardCtrlIdx]
        split_ifs
        · fin_cases c <;> rfl
        · rfl
      simp [C, hx6] at hg)
  refine ⟨_, ?_, hd⟩
  rw [workHadamardSubCircuit]
  change Cslib.Quantum.Circuit.matrix ((List.finRange M).flatMap C) = _
  rw [hm, finRange_filter_eq u]
  simp
  rfl

private theorem circuit_matrix_merge_step {m N : ℕ} (e : Fin m ↪ Fin N)
    {C₁ C₂ : Cslib.Quantum.Circuit N} {A₁ A₂ : Cslib.Quantum.Circuit m}
    (h₁ : ∃ R₁, C₁.matrix = (A₁.mapWires e ++ R₁).matrix ∧ ∀ g ∈ R₁, ∀ i j, g.wires i ≠ e j)
    (h₂ : ∃ R₂, C₂.matrix = (A₂.mapWires e ++ R₂).matrix ∧ ∀ g ∈ R₂, ∀ i j, g.wires i ≠ e j) :
    ∃ R, (C₁ ++ C₂).matrix = ((A₁ ++ A₂).mapWires e ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ e j := by
  obtain ⟨R₁, hR₁, hd₁⟩ := h₁
  obtain ⟨R₂, hR₂, hd₂⟩ := h₂
  refine ⟨R₁ ++ R₂, ?_, fun g hg => (List.mem_append.mp hg).elim (hd₁ g) (hd₂ g)⟩
  rw [Cslib.Quantum.Circuit.matrix_append, hR₁, hR₂, ← Cslib.Quantum.Circuit.matrix_append]
  exact circuit_matrix_merge_active_rest e A₁ A₂ R₁ R₂ hd₁

private theorem circuit_matrix_replace_active {m N : ℕ} (e : Fin m ↪ Fin N)
    {C : Cslib.Quantum.Circuit N} {A B : Cslib.Quantum.Circuit m}
    (h : ∃ R, C.matrix = (A.mapWires e ++ R).matrix ∧ ∀ g ∈ R, ∀ i j, g.wires i ≠ e j)
    (hAB : A.matrix = B.matrix) :
    ∃ R, C.matrix = (B.mapWires e ++ R).matrix ∧ ∀ g ∈ R, ∀ i j, g.wires i ≠ e j := by
  obtain ⟨R, hR, hd⟩ := h
  refine ⟨R, ?_, hd⟩
  rw [hR, Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_append]
  have hmap : (A.mapWires e).matrix = (B.mapWires e).matrix := by
    apply Subtype.ext; ext y z
    rw [Cslib.Quantum.Circuit.matrix_mapWires, Cslib.Quantum.Circuit.matrix_mapWires, hAB]
  rw [hmap]

private theorem workChainCircuit_matrix_eq_activeChain {M : ℕ} (u : Fin M) (k : ℕ)
    (huk : u.1 + k + 1 < M) (r c : Fin 3) :
    ∃ R : Cslib.Quantum.Circuit (M * 4),
      (workChainCircuit M (chainRoleInput M u ⟨u.1 + k + 1, huk⟩ r c)).matrix =
        ((activeChainCircuit k r c).mapWires (activeChainEmb M u k huk) ++ R).matrix ∧
      ∀ g ∈ R, ∀ i j, g.wires i ≠ activeChainEmb M u k huk j := by
  have hmerge_all :=
    circuit_matrix_merge_step (activeChainEmb M u k huk)
      (circuit_matrix_merge_step (activeChainEmb M u k huk)
        (circuit_matrix_merge_step (activeChainEmb M u k huk)
          (circuit_matrix_merge_step (activeChainEmb M u k huk)
            (circuit_matrix_merge_step (activeChainEmb M u k huk)
              (circuit_matrix_merge_step (activeChainEmb M u k huk)
                (circuit_matrix_merge_step (activeChainEmb M u k huk)
                  (circuit_matrix_merge_step (activeChainEmb M u k huk)
                    (circuit_matrix_merge_step (activeChainEmb M u k huk)
                      (partition_workBellTrack0 u k huk)
                      (partition_workBellTrack1 u k huk))
                    (partition_workSwap1 u k huk r c))
                  (partition_workSwap2 u k huk r c))
                (partition_workAliceCZ u k huk r c))
              (partition_workBobCNOT u k huk r c))
            (partition_workH0 u k huk r c))
          (partition_workH1 u k huk r c))
        (partition_workH2 u k huk r c))
      (partition_workH3 u k huk r c)
  rw [workChainCircuit]
  refine circuit_matrix_replace_active (activeChainEmb M u k huk) hmerge_all ?_
  simpa only [List.append_assoc] using matrix_stagedActiveChain_eq_activeChainCircuit k r c

/-- Every output string `y` violating `magicSquareChainAccept` on the designated working wires has
zero amplitude after running `magicSquareChainCircuit M`. -/
theorem magicSquareChainCircuit_run_apply_eq_zero_of_not_accept {M : ℕ} {u v : Fin M}
    (huv : u < v) (r c : Fin 3) {y : Fin (M * 7 + M * 4) → Bool}
    (hfail : ¬magicSquareChainAccept M u v r c (y ∘ chainWorkEmb M)) :
    ((magicSquareChainCircuit M).toCircuit.run
      (padInputZero (M * 4) (chainRoleInput M u v r c))).ofLp y = 0 := by
  rw [eval_magicSquareChainCircuit_eq_embedState, embedState_apply]
  split_ifs with hag
  · let k := v.1 - u.1 - 1
    have huk : u.1 + k + 1 < M := by have := v.2; have : u.1 < v.1 := huv; dsimp only [k]; omega
    have hv : v = ⟨u.1 + k + 1, huk⟩ := Fin.ext (by have : u.1 < v.1 := huv; dsimp only [k]; omega)
    obtain ⟨R, hmat, hdisj⟩ := workChainCircuit_matrix_eq_activeChain u k huk r c
    rw [hv] at hfail ⊢
    rw [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_ket_apply, hmat,
      circuit_matrix_mapWires_append_of_disjoint (activeChainEmb M u k huk)
        (activeChainCircuit k r c) R hdisj]
    have hact_zero : ((activeChainCircuit k r c).matrix : Matrix _ _ ℂ)
        ((y ∘ chainWorkEmb M) ∘ activeChainEmb M u k huk)
        ((fun _ => false) ∘ activeChainEmb M u k huk) = 0 := by
      rw [← Cslib.Quantum.Circuit.eval_ket_apply]
      change ((activeChainCircuit k r c).run (fun _ => false)).ofLp
        ((y ∘ chainWorkEmb M) ∘ activeChainEmb M u k huk) = 0
      refine eval_activeChainCircuit_eq_zero k r c
        ((y ∘ chainWorkEmb M) ∘ activeChainEmb M u k huk) ?_
      intro hwin
      apply hfail
      rw [magicSquareChainAccept,
        ← activeChainFrame_comp_activeChainEmb (y ∘ chainWorkEmb M) u k huk]
      simpa only [Function.comp_apply, activeChainEmb_ends0, activeChainEmb_ends1,
        activeChainEmb_ends2, activeChainEmb_ends3] using hwin
    rw [hact_zero, mul_zero]
  · rfl

/-- **Certainty `1` for the depth-29 `QNC⁰` Magic-Square chain circuit**: on every valid input
`(u, v, r, c)` with `u < v`, measuring `magicSquareChainCircuit M` satisfies
`magicSquareChainAccept` on the designated output register `chainWorkEmb M` with probability `1`. -/
theorem magicSquareChainCircuit_measureProb_eq_one {M : ℕ} {u v : Fin M} (huv : u < v)
    (r c : Fin 3) :
    measureProb
      ((magicSquareChainCircuit M).toCircuit.run
        (padInputZero (M * 4) (chainRoleInput M u v r c)))
      (Finset.univ.filter fun y => magicSquareChainAccept M u v r c (y ∘ chainWorkEmb M)) = 1 :=
  measureProb_filter_eq_one_of_eq_zero _ (Cslib.Quantum.Circuit.norm_run _ _) _
    fun _ hfail => magicSquareChainCircuit_run_apply_eq_zero_of_not_accept huv r c hfail

/-- **Upper bound (`magicSquareChainRel ∈ QNC⁰`)**: the scalable Magic-Square chain search relation
family is solved with certainty `1` by the fixed depth-29, arity-2 quantum circuit family
`magicSquareChainCircuit (N + 2)`. -/
theorem magicSquareChainRel_solvedByQNC0 : SolvedByQNC0 magicSquareChainRel := by
  refine ⟨29, fun N => ⟨(N + 2) * 4, magicSquareChainCircuit (N + 2), chainWorkEmb (N + 2),
    le_of_eq (magicSquareChainCircuit_depth (N + 2)),
    magicSquareChainCircuit_maxArity (N + 2), fun x hx => ?_⟩⟩
  dsimp only [magicSquareChainRel] at hx ⊢
  obtain ⟨u, v, r, c, huv, rfl⟩ := hx
  refine @measureProb_filter_eq_one_of_eq_zero _ _ _ (Cslib.Quantum.Circuit.norm_run _ _) _
    (Classical.decPred _) fun y hfail =>
      magicSquareChainCircuit_run_apply_eq_zero_of_not_accept huv r c fun hacc =>
        hfail ((magicSquareChainRel_rel_iff (r := r) (c := c) huv
          (y ∘ chainWorkEmb (N + 2))).mpr hacc)

/-- **Unconditional separation `QNC⁰ ⊄ ConstDepthFanInTwo`**: over ANY bounded-fan-in-2 classical
gate basis `I : Interpretation σ Bool`, there is a non-vacuous search relation family solved with
certainty `1` in `QNC⁰` (depth `29`, gate arity `≤ 2`) that no constant-depth fan-in-2 classical
circuit family (of arbitrary size) can solve. -/
theorem exists_searchRelation_QNC0_not_constDepthFanInTwo {σ : Signature}
    (I : Interpretation σ Bool) :
    ∃ R : SearchRelationFamily,
      (∀ N, ∃ x, R.valid N x) ∧ SolvedByQNC0 R ∧ ¬SolvedByConstDepthFanInTwo I R :=
  ⟨magicSquareChainRel, magicSquareChainRel_valid_nonempty,
    magicSquareChainRel_solvedByQNC0, magicSquareChainRel_not_solvedByConstDepthFanInTwo I⟩

/-- **Unconditional separation `QNC⁰ ⊄ NC⁰` on search relations**: there exists a non-vacuous
search relation family solved with certainty `1` by constant-depth arity-2 quantum circuits
(`QNC⁰`) that cannot be solved by any constant-depth bounded-fan-in De Morgan Boolean circuit
family (`NC⁰`). -/
theorem exists_searchRelation_QNC0_not_NC0 :
    ∃ R : SearchRelationFamily,
      (∀ N, ∃ x, R.valid N x) ∧ SolvedByQNC0 R ∧ ¬SolvedByNC0 R :=
  exists_searchRelation_QNC0_not_constDepthFanInTwo Cslib.Circuits.Boolean.interpretation

end MagicSquareQuantum

end Cslib.Quantum.Complexity
