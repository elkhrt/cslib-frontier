/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import CslibFrontier.Computability.Complexity.FineGrained.PermutationIndependentSet
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic

/-!
# Linear-Treewidth Gadget Reduction to Directed Feedback Vertex Set

Constructs a polynomial-time many-one reduction `bpisToDFVS` from
`Cslib.Complexity.BipartitePermutationIndependentSet` to `Cslib.Complexity.FeedbackVertexSet`
using a hub of $6n + 2$ fencepost/item-pair vertices and pairwise-disjoint bidirectional leaf
cliques enforcing slot separation, surjectivity, and conflict avoidance.

## Main definitions
* `bpisCoreGraph`, `bpisToDFVS`, `bpisClique`: hub-and-clique gadget construction.

## Main results
* `computableInPolyTime_bpisToDFVS`: polynomial-time computability of `bpisToDFVS`.
* `bpisClique_pairwise_disjoint`, `sum_bpisClique_card_sub_one`, `bpisClique_internal_dirAdj`,
  `bpisCoreGraph_edge_props`, `bpisToDFVS_edge_valid`: clique and edge structural invariants.
-/

public section

namespace CslibFrontier.Computability.Complexity.FineGrained.FeedbackVertexSet

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Vertex layout, valid conflict filtering, and arc constructors -/

section GadgetConstruction

/-- Valid conflict edges of a `BipartitePermutationGraph` `G = (n, E)`: pairs
`((u₁, u₂), (v₁, v₂)) ∈ E` whose four coordinates lie below `n`. -/
@[expose] def bpisValidEdges (G : BipartitePermutationGraph) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  G.2.filter fun e =>
    decide (e.1.1 < G.1) && decide (e.1.2 < G.1) &&
    decide (e.2.1 < G.1) && decide (e.2.2 < G.1)

theorem mem_bpisValidEdges {G : BipartitePermutationGraph} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ bpisValidEdges G ↔
      e ∈ G.2 ∧ e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2.1 < G.1 ∧ e.2.2 < G.1 := by
  simp only [bpisValidEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- Left fencepost vertex `p_s` (`0 ≤ s ≤ n`). -/
@[expose] def pVert (_n s : ℕ) : ℕ := s
theorem pVert_val (n s : ℕ) : pVert n s = s := rfl

/-- Left lower item vertex `a_i` (`0 ≤ i < n`). -/
@[expose] def aVert (n i : ℕ) : ℕ := (n + 1) + i
theorem aVert_val (n i : ℕ) : aVert n i = (n + 1) + i := rfl

/-- Left upper item vertex `a'_i` (`0 ≤ i < n`). -/
@[expose] def aPrimeVert (n i : ℕ) : ℕ := (2 * n + 1) + i
theorem aPrimeVert_val (n i : ℕ) : aPrimeVert n i = (2 * n + 1) + i := rfl

/-- Right fencepost vertex `q_s` (`0 ≤ s ≤ n`). -/
@[expose] def qVert (n s : ℕ) : ℕ := (3 * n + 1) + s
theorem qVert_val (n s : ℕ) : qVert n s = (3 * n + 1) + s := rfl

/-- Right lower item vertex `b_i` (`0 ≤ i < n`). -/
@[expose] def bVert (n i : ℕ) : ℕ := (4 * n + 2) + i
theorem bVert_val (n i : ℕ) : bVert n i = (4 * n + 2) + i := rfl

/-- Right upper item vertex `b'_i` (`0 ≤ i < n`). -/
@[expose] def bPrimeVert (n i : ℕ) : ℕ := (5 * n + 2) + i
theorem bPrimeVert_val (n i : ℕ) : bPrimeVert n i = (5 * n + 2) + i := rfl

/-- Hub cardinality `6 * n + 2` for `n ≥ 1`. -/
@[expose] def bpisHubCard (n : ℕ) : ℕ := 6 * n + 2
theorem bpisHubCard_val (n : ℕ) : bpisHubCard n = 6 * n + 2 := rfl

/-- Offset of left slot-separation 2-cliques `S^L_{i, d}`. -/
@[expose] def baseSL (n : ℕ) : ℕ := bpisHubCard n
theorem baseSL_val (n : ℕ) : baseSL n = bpisHubCard n := rfl

/-- Offset of right slot-separation 2-cliques `S^R_{i, d}`. -/
@[expose] def baseSR (n : ℕ) : ℕ := baseSL n + 2 * (n * (n - 1))
theorem baseSR_val (n : ℕ) : baseSR n = baseSL n + 2 * (n * (n - 1)) := rfl

/-- Offset of left surjectivity `n`-cliques `M^L_s`. -/
@[expose] def baseML (n : ℕ) : ℕ := baseSR n + 2 * (n * (n - 1))
theorem baseML_val (n : ℕ) : baseML n = baseSR n + 2 * (n * (n - 1)) := rfl

/-- Offset of right surjectivity `n`-cliques `M^R_s`. -/
@[expose] def baseMR (n : ℕ) : ℕ := baseML n + n * n
theorem baseMR_val (n : ℕ) : baseMR n = baseML n + n * n := rfl

/-- Offset of conflict 4-cliques `K_r`. -/
@[expose] def baseK (n : ℕ) : ℕ := baseMR n + n * n
theorem baseK_val (n : ℕ) : baseK n = baseMR n + n * n := rfl

/-- Left slot-separation clique vertex `x^L_{i, d, bit}` (`i < n`, `d < n - 1`, `bit < 2`,
representing internal fencepost `j = d + 1`). -/
@[expose] def xLVert (n i d bit : ℕ) : ℕ := baseSL n + 2 * (i * (n - 1) + d) + bit
theorem xLVert_val (n i d bit : ℕ) : xLVert n i d bit = baseSL n + 2 * (i * (n - 1) + d) + bit :=
  rfl

/-- Right slot-separation clique vertex `x^R_{i, d, bit}` (`i < n`, `d < n - 1`, `bit < 2`,
representing internal fencepost `j = d + 1`). -/
@[expose] def xRVert (n i d bit : ℕ) : ℕ := baseSR n + 2 * (i * (n - 1) + d) + bit
theorem xRVert_val (n i d bit : ℕ) : xRVert n i d bit = baseSR n + 2 * (i * (n - 1) + d) + bit :=
  rfl

/-- Left surjectivity clique vertex `m^L_{s, i}` (`s < n`, `i < n`). -/
@[expose] def mLVert (n s i : ℕ) : ℕ := baseML n + s * n + i
theorem mLVert_val (n s i : ℕ) : mLVert n s i = baseML n + s * n + i := rfl

/-- Right surjectivity clique vertex `m^R_{s, i}` (`s < n`, `i < n`). -/
@[expose] def mRVert (n s i : ℕ) : ℕ := baseMR n + s * n + i
theorem mRVert_val (n s i : ℕ) : mRVert n s i = baseMR n + s * n + i := rfl

/-- Conflict 4-clique vertex `c_{r, k}` (`r < L`, `k < 4`). -/
@[expose] def cVert (n r k : ℕ) : ℕ := baseK n + 4 * r + k
theorem cVert_val (n r k : ℕ) : cVert n r k = baseK n + 4 * r + k := rfl

/-- Total vertex count of the non-trivial gadget for `(n, validE)` (`n ≥ 1`). -/
@[expose] def bpisTotalVertsAux (n L : ℕ) : ℕ := baseK n + 4 * L
theorem bpisTotalVertsAux_val (n L : ℕ) : bpisTotalVertsAux n L = baseK n + 4 * L := rfl

/-- Deletion budget `4 * (n * (n - 1)) + 3 * L` for `(n, validE)` (`n ≥ 1`). -/
@[expose] def bpisBudgetAux (n L : ℕ) : ℕ := 4 * (n * (n - 1)) + 3 * L
theorem bpisBudgetAux_val (n L : ℕ) : bpisBudgetAux n L = 4 * (n * (n - 1)) + 3 * L := rfl

/-- Pair constructor fixing operand encodings for polynomial-time synthesis. -/
@[expose] def mkArc (u v : ℕ) : ℕ × ℕ := (u, v)
theorem mkArc_val (u v : ℕ) : mkArc u v = (u, v) := rfl

/-- All ordered pairs of distinct vertices in `vs`, forming a bidirectional clique. -/
@[expose] def biCliqueEdges (vs : List ℕ) : List (ℕ × ℕ) :=
  vs.flatMap fun u => (vs.filter fun v => !(u == v)).map fun v => mkArc u v

@[simp]
theorem mem_biCliqueEdges {vs : List ℕ} {e : ℕ × ℕ} :
    e ∈ biCliqueEdges vs ↔ e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2 := by
  rcases e with ⟨a, b⟩
  simp only [biCliqueEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, mkArc, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hne⟩, rfl, rfl⟩
    exact ⟨hu, hv, hne⟩
  · rintro ⟨ha, hb, hne⟩
    exact ⟨a, ha, b, ⟨hb, hne⟩, rfl, rfl⟩

/-- Hub-internal directed arcs on `X_0`. -/
@[expose] def bpisHubEdges (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).map fun s => mkArc (pVert n s) (pVert n (s + 1))) ++
  ((List.range n).flatMap fun i =>
    [mkArc (pVert n 0) (aVert n i),
     mkArc (aVert n i) (aPrimeVert n i),
     mkArc (aPrimeVert n i) (pVert n n)]) ++
  ((List.range n).map fun s => mkArc (qVert n s) (qVert n (s + 1))) ++
  ((List.range n).flatMap fun i =>
    [mkArc (qVert n 0) (bVert n i),
     mkArc (bVert n i) (bPrimeVert n i),
     mkArc (bPrimeVert n i) (qVert n n)])

/-- Left slot-separation clique arcs for all `i < n` and `d < n - 1` (`j = d + 1`). -/
@[expose] def bpisSlotLEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    (List.range (n - 1)).flatMap fun d =>
      let x₀ := xLVert n i d 0
      let x₁ := xLVert n i d 1
      biCliqueEdges [x₀, x₁] ++
        [mkArc (aPrimeVert n i) x₀, mkArc x₀ (pVert n (d + 1)),
         mkArc (pVert n (d + 1)) x₁, mkArc x₁ (aVert n i)]

/-- Right slot-separation clique arcs for all `i < n` and `d < n - 1` (`j = d + 1`). -/
@[expose] def bpisSlotREdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    (List.range (n - 1)).flatMap fun d =>
      let x₀ := xRVert n i d 0
      let x₁ := xRVert n i d 1
      biCliqueEdges [x₀, x₁] ++
        [mkArc (bPrimeVert n i) x₀, mkArc x₀ (qVert n (d + 1)),
         mkArc (qVert n (d + 1)) x₁, mkArc x₁ (bVert n i)]

/-- Left surjectivity clique arcs for all slots `s < n`. -/
@[expose] def bpisSurjLEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun s =>
    biCliqueEdges ((List.range n).map (mLVert n s)) ++
      (List.range n).flatMap fun i =>
        let m := mLVert n s i
        [mkArc (pVert n s) m, mkArc (aVert n i) m,
         mkArc m (aPrimeVert n i), mkArc m (pVert n (s + 1))]

/-- Right surjectivity clique arcs for all slots `s < n`. -/
@[expose] def bpisSurjREdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun s =>
    biCliqueEdges ((List.range n).map (mRVert n s)) ++
      (List.range n).flatMap fun i =>
        let m := mRVert n s i
        [mkArc (qVert n s) m, mkArc (bVert n i) m,
         mkArc m (bPrimeVert n i), mkArc m (qVert n (s + 1))]

/-- Conflict 4-clique arcs for all valid edges `(e, r) ∈ validE.zipIdx`. -/
@[expose] def bpisConflictEdges (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℕ) :=
  validE.zipIdx.flatMap fun er =>
    let e := er.1
    let r := er.2
    let c₀ := cVert n r 0
    let c₁ := cVert n r 1
    let c₂ := cVert n r 2
    let c₃ := cVert n r 3
    biCliqueEdges [c₀, c₁, c₂, c₃] ++
      [mkArc (aPrimeVert n e.1.1) c₀, mkArc c₀ (pVert n e.1.2),
       mkArc (pVert n (e.1.2 + 1)) c₁, mkArc c₁ (aVert n e.1.1),
       mkArc (bPrimeVert n e.2.1) c₂, mkArc c₂ (qVert n e.2.2),
       mkArc (qVert n (e.2.2 + 1)) c₃, mkArc c₃ (bVert n e.2.1)]

/-- Assembled directed graph for `n ≥ 1` and `validE = bpisValidEdges G`. -/
@[expose, simps] def bpisCoreGraph (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) : Graph where
  vertices := List.range (bpisTotalVertsAux n validE.length)
  edges :=
    bpisHubEdges n ++ bpisSlotLEdges n ++ bpisSlotREdges n ++
    bpisSurjLEdges n ++ bpisSurjREdges n ++ bpisConflictEdges n validE

/-- Polynomial-time reduction from `BipartitePermutationIndependentSet` to `FeedbackVertexSet`
(`Cslib.Complexity.FeedbackVertexSet`). -/
@[expose] def bpisToDFVS (G : BipartitePermutationGraph) : FeedbackVertexSetInstance :=
  if G.1 == 0 then
    ⟨⟨[], []⟩, 0⟩
  else
    let validE := bpisValidEdges G
    ⟨bpisCoreGraph G.1 validE, bpisBudgetAux G.1 validE.length⟩

theorem bpisToDFVS_of_zero {G : BipartitePermutationGraph} (h0 : G.1 = 0) :
    bpisToDFVS G = ⟨⟨[], []⟩, 0⟩ := by
  simp [bpisToDFVS, h0]

theorem bpisToDFVS_of_pos {G : BipartitePermutationGraph} (hn : 1 ≤ G.1) :
    bpisToDFVS G = ⟨bpisCoreGraph G.1 (bpisValidEdges G),
      bpisBudgetAux G.1 (bpisValidEdges G).length⟩ := by
  have hne : (G.1 == 0) = false := beq_false_of_ne (by omega)
  simp [bpisToDFVS, hne]

theorem nodup_biCliqueEdges {vs : List ℕ} (hnd : vs.Nodup) : (biCliqueEdges vs).Nodup := by
  unfold biCliqueEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (hnd.filter _).map fun _ _ hab => (Prod.mk.inj hab).2,
    hnd.imp_of_mem fun _ _ hne e he₁ he₂ => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₁
  obtain ⟨_, _, h2⟩ := List.mem_map.mp he₂
  exact hne (Prod.mk.inj h2).1.symm

theorem bpisHubEdges_props {n : ℕ} (hn : 1 ≤ n) {e : ℕ × ℕ} (he : e ∈ bpisHubEdges n) :
    e.1 < bpisHubCard n ∧ e.2 < bpisHubCard n ∧ e.1 ≠ e.2 := by
  unfold bpisHubEdges at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ((⟨s, hs, rfl⟩ | ⟨i, hi, rfl | rfl | rfl⟩) | ⟨s, hs, rfl⟩) |
    ⟨i, hi, rfl | rfl | rfl⟩ <;>
    (dsimp only [mkArc, pVert, aVert, aPrimeVert, qVert, bVert, bPrimeVert, bpisHubCard]; omega)

theorem bpisHubEdges_nodup {n : ℕ} (hn : 1 ≤ n) : (bpisHubEdges n).Nodup := by
  unfold bpisHubEdges
  have hp1 : ((List.range n).map fun s => mkArc (pVert n s) (pVert n (s + 1))).Nodup :=
    List.nodup_range.map fun _ _ h => (Prod.mk.inj h).1
  have hp2 : ((List.range n).flatMap fun i =>
      [mkArc (pVert n 0) (aVert n i), mkArc (aVert n i) (aPrimeVert n i),
       mkArc (aPrimeVert n i) (pVert n n)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => ?_, List.nodup_range.imp_of_mem fun hi hj hne e h₁ h₂ => ?_⟩
    · have := List.mem_range.mp hi
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_or, not_false_eq_true, mkArc, Prod.mk.injEq, pVert, aVert, aPrimeVert]
      (repeat' constructor) <;> omega
    · have := List.mem_range.mp hi; have := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h <;>
        (simp only [mkArc, Prod.mk.injEq, pVert, aVert, aPrimeVert] at h; omega)
  have hq1 : ((List.range n).map fun s => mkArc (qVert n s) (qVert n (s + 1))).Nodup :=
    List.nodup_range.map fun _ _ h => by simp only [mkArc, Prod.mk.injEq, qVert] at h; omega
  have hq2 : ((List.range n).flatMap fun i =>
      [mkArc (qVert n 0) (bVert n i), mkArc (bVert n i) (bPrimeVert n i),
       mkArc (bPrimeVert n i) (qVert n n)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => ?_, List.nodup_range.imp_of_mem fun hi hj hne e h₁ h₂ => ?_⟩
    · have := List.mem_range.mp hi
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_or, not_false_eq_true, mkArc, Prod.mk.injEq, qVert, bVert, bPrimeVert]
      (repeat' constructor) <;> omega
    · have := List.mem_range.mp hi; have := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h <;>
        (simp only [mkArc, Prod.mk.injEq, qVert, bVert, bPrimeVert] at h; omega)
  have hL : (((List.range n).map fun s => mkArc (pVert n s) (pVert n (s + 1))) ++
      ((List.range n).flatMap fun i => [mkArc (pVert n 0) (aVert n i),
        mkArc (aVert n i) (aPrimeVert n i), mkArc (aPrimeVert n i) (pVert n n)])).Nodup := by
    refine List.nodup_append.mpr ⟨hp1, hp2, fun e₁ h₁ e₂ h₂ heq => ?_⟩
    subst heq; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h₂
    have := List.mem_range.mp hs; have := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq, pVert, aVert,
      aPrimeVert] at hm; omega
  have hR : (((List.range n).map fun s => mkArc (qVert n s) (qVert n (s + 1))) ++
      ((List.range n).flatMap fun i => [mkArc (qVert n 0) (bVert n i),
        mkArc (bVert n i) (bPrimeVert n i), mkArc (bPrimeVert n i) (qVert n n)])).Nodup := by
    refine List.nodup_append.mpr ⟨hq1, hq2, fun e₁ h₁ e₂ h₂ heq => ?_⟩
    subst heq; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h₂
    have := List.mem_range.mp hs; have := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq, qVert, bVert,
      bPrimeVert] at hm; omega
  rw [List.append_assoc]
  refine List.nodup_append.mpr ⟨hL, hR, fun e₁ h₁ e₂ h₂ heq => ?_⟩
  subst heq
  have hlt : e₁.1 < 3 * n + 1 := by
    rcases List.mem_append.mp h₁ with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h; have := List.mem_range.mp hs
      dsimp only [mkArc, pVert]; omega
    · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h; have := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> (dsimp only [mkArc, pVert, aVert, aPrimeVert]; omega)
  rcases List.mem_append.mp h₂ with h | h
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; dsimp only [mkArc, qVert] at hlt; omega
  · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> (dsimp only [mkArc, qVert, bVert, bPrimeVert] at hlt; omega)

theorem mem_bpisHubEdges {n : ℕ} {e : ℕ × ℕ} :
    e ∈ bpisHubEdges n ↔
      (∃ s < n, e = mkArc (pVert n s) (pVert n (s + 1))) ∨
      (∃ i < n, e ∈ [mkArc (pVert n 0) (aVert n i),
        mkArc (aVert n i) (aPrimeVert n i), mkArc (aPrimeVert n i) (pVert n n)]) ∨
      (∃ s < n, e = mkArc (qVert n s) (qVert n (s + 1))) ∨
      (∃ i < n, e ∈ [mkArc (qVert n 0) (bVert n i),
        mkArc (bVert n i) (bPrimeVert n i), mkArc (bPrimeVert n i) (qVert n n)]) := by
  unfold bpisHubEdges
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm, or_assoc]

theorem mem_bpisSlotLEdges {n : ℕ} {e : ℕ × ℕ} :
    e ∈ bpisSlotLEdges n ↔
      ∃ i < n, ∃ d < n - 1,
        e ∈ biCliqueEdges [xLVert n i d 0, xLVert n i d 1] ∨
        e ∈ [mkArc (aPrimeVert n i) (xLVert n i d 0), mkArc (xLVert n i d 0) (pVert n (d + 1)),
          mkArc (pVert n (d + 1)) (xLVert n i d 1), mkArc (xLVert n i d 1) (aVert n i)] := by
  simp only [bpisSlotLEdges, List.mem_flatMap, List.mem_range, List.mem_append]

theorem mem_bpisSlotREdges {n : ℕ} {e : ℕ × ℕ} :
    e ∈ bpisSlotREdges n ↔
      ∃ i < n, ∃ d < n - 1,
        e ∈ biCliqueEdges [xRVert n i d 0, xRVert n i d 1] ∨
        e ∈ [mkArc (bPrimeVert n i) (xRVert n i d 0), mkArc (xRVert n i d 0) (qVert n (d + 1)),
          mkArc (qVert n (d + 1)) (xRVert n i d 1), mkArc (xRVert n i d 1) (bVert n i)] := by
  simp only [bpisSlotREdges, List.mem_flatMap, List.mem_range, List.mem_append]

theorem mem_bpisSurjLEdges {n : ℕ} {e : ℕ × ℕ} :
    e ∈ bpisSurjLEdges n ↔
      ∃ s < n,
        e ∈ biCliqueEdges ((List.range n).map (mLVert n s)) ∨
        ∃ i < n, e ∈ [mkArc (pVert n s) (mLVert n s i), mkArc (aVert n i) (mLVert n s i),
          mkArc (mLVert n s i) (aPrimeVert n i), mkArc (mLVert n s i) (pVert n (s + 1))] := by
  simp only [bpisSurjLEdges, List.mem_flatMap, List.mem_range, List.mem_append]

theorem mem_bpisSurjREdges {n : ℕ} {e : ℕ × ℕ} :
    e ∈ bpisSurjREdges n ↔
      ∃ s < n,
        e ∈ biCliqueEdges ((List.range n).map (mRVert n s)) ∨
        ∃ i < n, e ∈ [mkArc (qVert n s) (mRVert n s i), mkArc (bVert n i) (mRVert n s i),
          mkArc (mRVert n s i) (bPrimeVert n i), mkArc (mRVert n s i) (qVert n (s + 1))] := by
  simp only [bpisSurjREdges, List.mem_flatMap, List.mem_range, List.mem_append]

theorem mem_bpisConflictEdges {n : ℕ} {validE : List ((ℕ × ℕ) × (ℕ × ℕ))} {e : ℕ × ℕ} :
    e ∈ bpisConflictEdges n validE ↔
      ∃ er ∈ validE.zipIdx,
        e ∈ biCliqueEdges [cVert n er.2 0, cVert n er.2 1, cVert n er.2 2, cVert n er.2 3] ∨
        e ∈ [mkArc (aPrimeVert n er.1.1.1) (cVert n er.2 0),
          mkArc (cVert n er.2 0) (pVert n er.1.1.2),
          mkArc (pVert n (er.1.1.2 + 1)) (cVert n er.2 1),
          mkArc (cVert n er.2 1) (aVert n er.1.1.1),
          mkArc (bPrimeVert n er.1.2.1) (cVert n er.2 2),
          mkArc (cVert n er.2 2) (qVert n er.1.2.2),
          mkArc (qVert n (er.1.2.2 + 1)) (cVert n er.2 3),
          mkArc (cVert n er.2 3) (bVert n er.1.2.1)] := by
  simp only [bpisConflictEdges, List.mem_flatMap, List.mem_append]

theorem bpisSlotLEdges_eq_flatMap (n : ℕ) :
    bpisSlotLEdges n = (List.range n).flatMap fun i => (List.range (n - 1)).flatMap fun d =>
      biCliqueEdges [xLVert n i d 0, xLVert n i d 1] ++
        [mkArc (aPrimeVert n i) (xLVert n i d 0), mkArc (xLVert n i d 0) (pVert n (d + 1)),
         mkArc (pVert n (d + 1)) (xLVert n i d 1), mkArc (xLVert n i d 1) (aVert n i)] := rfl

theorem bpisSlotREdges_eq_flatMap (n : ℕ) :
    bpisSlotREdges n = (List.range n).flatMap fun i => (List.range (n - 1)).flatMap fun d =>
      biCliqueEdges [xRVert n i d 0, xRVert n i d 1] ++
        [mkArc (bPrimeVert n i) (xRVert n i d 0), mkArc (xRVert n i d 0) (qVert n (d + 1)),
         mkArc (qVert n (d + 1)) (xRVert n i d 1), mkArc (xRVert n i d 1) (bVert n i)] := rfl

theorem bpisSurjLEdges_eq_flatMap (n : ℕ) :
    bpisSurjLEdges n = (List.range n).flatMap fun s =>
      biCliqueEdges ((List.range n).map (mLVert n s)) ++
        (List.range n).flatMap fun i =>
          [mkArc (pVert n s) (mLVert n s i), mkArc (aVert n i) (mLVert n s i),
           mkArc (mLVert n s i) (aPrimeVert n i), mkArc (mLVert n s i) (pVert n (s + 1))] := rfl

theorem bpisSurjREdges_eq_flatMap (n : ℕ) :
    bpisSurjREdges n = (List.range n).flatMap fun s =>
      biCliqueEdges ((List.range n).map (mRVert n s)) ++
        (List.range n).flatMap fun i =>
          [mkArc (qVert n s) (mRVert n s i), mkArc (bVert n i) (mRVert n s i),
           mkArc (mRVert n s i) (bPrimeVert n i), mkArc (mRVert n s i) (qVert n (s + 1))] := rfl

theorem bpisConflictEdges_eq_flatMap (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    bpisConflictEdges n validE = validE.zipIdx.flatMap fun er =>
      biCliqueEdges [cVert n er.2 0, cVert n er.2 1, cVert n er.2 2, cVert n er.2 3] ++
        [mkArc (aPrimeVert n er.1.1.1) (cVert n er.2 0),
         mkArc (cVert n er.2 0) (pVert n er.1.1.2),
         mkArc (pVert n (er.1.1.2 + 1)) (cVert n er.2 1),
         mkArc (cVert n er.2 1) (aVert n er.1.1.1),
         mkArc (bPrimeVert n er.1.2.1) (cVert n er.2 2),
         mkArc (cVert n er.2 2) (qVert n er.1.2.2),
         mkArc (qVert n (er.1.2.2 + 1)) (cVert n er.2 3),
         mkArc (cVert n er.2 3) (bVert n er.1.2.1)] := rfl

/-! ### Polynomial-time computability of `bpisToDFVS` -/

@[local fun_prop]
private theorem computableInPolyTime_mkArc {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => mkArc (u x) (v x)) encIn (encPair encNat encNat) :=
  (unary_to_binary.comp hu).prod (unary_to_binary.comp hv)

private theorem computableInPolyTime_biCliqueEdges :
    ComputableInPolyTime biCliqueEdges (encList encUnary) (encList (encPair encNat encNat)) := by
  unfold biCliqueEdges
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_biCliqueEdges_comp {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => biCliqueEdges (f x)) encIn
      (encList (encPair encNat encNat)) :=
  computableInPolyTime_biCliqueEdges.comp hf

theorem computableInPolyTime_bpisValidEdges_u :
    ComputableInPolyTime bpisValidEdges encBipartitePermutationGraph
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  unfold bpisValidEdges encBipartitePermutationGraph; fun_prop

theorem computableInPolyTime_biCliqueEdges_u :
    ComputableInPolyTime biCliqueEdges (encList encUnary) (encList (encPair encUnary encUnary))
      := by
  unfold biCliqueEdges mkArc; fun_prop

theorem computableInPolyTime_bpisHubEdges_u :
    ComputableInPolyTime bpisHubEdges encUnary (encList (encPair encUnary encUnary)) := by
  unfold bpisHubEdges mkArc pVert aVert aPrimeVert qVert bVert bPrimeVert
  let enc2 := encPair encUnary encUnary
  let encE := encPair encUnary encUnary
  have h1 : ComputableInPolyTime (fun n : ℕ => (List.range n).map fun s => (s, s + 1))
      encUnary (encList encE) :=
    mapWithInput range ((snd encUnary encUnary).prod (by fun_prop))
  have h2 : ComputableInPolyTime (fun n : ℕ => (List.range n).flatMap fun i =>
      [(0, n + 1 + i), (n + 1 + i, 2 * n + 1 + i), (2 * n + 1 + i, n)])
      encUnary (encList encE) := by
    refine flatMapWithInput range ?_
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1 + p.2) enc2 encUnary := by fun_prop
    have hap : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 1 + p.2) enc2 encUnary := by
      fun_prop
    exact cons' ((const 0).prod ha)
      (cons' (ha.prod hap) (cons' (hap.prod (fst encUnary encUnary)) (const [])))
  have h3 : ComputableInPolyTime (fun n : ℕ =>
      (List.range n).map fun s => (3 * n + 1 + s, 3 * n + 1 + (s + 1)))
      encUnary (encList encE) :=
    mapWithInput range ((by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1 + 1 + p.2)
      enc2 encUnary).prod (by fun_prop))
  have h4 : ComputableInPolyTime (fun n : ℕ => (List.range n).flatMap fun i =>
      [(3 * n + 1 + 0, 4 * n + 2 + i), (4 * n + 2 + i, 5 * n + 2 + i),
       (5 * n + 2 + i, 3 * n + 1 + n)])
      encUnary (encList encE) := by
    refine flatMapWithInput range ?_
    have hq0 : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1 + 1 + 0) enc2 encUnary := by fun_prop
    have hb : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 + 2 + p.2) enc2 encUnary := by fun_prop
    have hbp : ComputableInPolyTime (fun p : ℕ × ℕ => 5 * p.1 + 2 + p.2) enc2 encUnary := by
      fun_prop
    have hqn : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1 + 1 + p.1) enc2 encUnary := by
      fun_prop
    exact cons' (hq0.prod hb) (cons' (hb.prod hbp) (cons' (hbp.prod hqn) (const [])))
  exact listAppend' (listAppend' (listAppend' h1 h2) h3) h4

private theorem computableInPolyTime_bpisHubEdges :
    ComputableInPolyTime bpisHubEdges encUnary (encList (encPair encNat encNat)) := by
  unfold bpisHubEdges pVert aVert aPrimeVert qVert bVert bPrimeVert
  fun_prop

private theorem computableInPolyTime_bpisSlotLEdges :
    ComputableInPolyTime bpisSlotLEdges encUnary (encList (encPair encNat encNat)) := by
  refine flatMapWithInput range ?_
  have hnm1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1)
      (encPair encUnary encUnary) encUnary := by fun_prop
  refine flatMapWithInput (range.comp hnm1) ?_
  let enc3 := encPair (encPair encUnary encUnary) encUnary
  have hx0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xLVert x.1.1 x.1.2 x.2 0)
      enc3 encUnary := by unfold enc3 xLVert baseSL bpisHubCard; fun_prop
  have hx1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xLVert x.1.1 x.1.2 x.2 1)
      enc3 encUnary := by unfold enc3 xLVert baseSL bpisHubCard; fun_prop
  have hap : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aPrimeVert x.1.1 x.1.2)
      enc3 encUnary := by unfold enc3 aPrimeVert; fun_prop
  have hp1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => pVert x.1.1 (x.2 + 1))
      enc3 encUnary := by unfold enc3 pVert; fun_prop
  have ha : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aVert x.1.1 x.1.2)
      enc3 encUnary := by unfold enc3 aVert; fun_prop
  exact listAppend' (computableInPolyTime_biCliqueEdges.comp (cons' hx0 (cons' hx1 (const []))))
    (cons' (computableInPolyTime_mkArc hap hx0)
      (cons' (computableInPolyTime_mkArc hx0 hp1)
        (cons' (computableInPolyTime_mkArc hp1 hx1)
          (cons' (computableInPolyTime_mkArc hx1 ha) (const [])))))

private theorem computableInPolyTime_bpisSlotREdges :
    ComputableInPolyTime bpisSlotREdges encUnary (encList (encPair encNat encNat)) := by
  refine flatMapWithInput range ?_
  have hnm1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1)
      (encPair encUnary encUnary) encUnary := by fun_prop
  refine flatMapWithInput (range.comp hnm1) ?_
  let enc3 := encPair (encPair encUnary encUnary) encUnary
  have hx0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xRVert x.1.1 x.1.2 x.2 0)
      enc3 encUnary := by unfold enc3 xRVert baseSR baseSL bpisHubCard; fun_prop
  have hx1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xRVert x.1.1 x.1.2 x.2 1)
      enc3 encUnary := by unfold enc3 xRVert baseSR baseSL bpisHubCard; fun_prop
  have hbp : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bPrimeVert x.1.1 x.1.2)
      enc3 encUnary := by unfold enc3 bPrimeVert; fun_prop
  have hq1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => qVert x.1.1 (x.2 + 1))
      enc3 encUnary := by unfold enc3 qVert; fun_prop
  have hb : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bVert x.1.1 x.1.2)
      enc3 encUnary := by unfold enc3 bVert; fun_prop
  exact listAppend' (computableInPolyTime_biCliqueEdges.comp (cons' hx0 (cons' hx1 (const []))))
    (cons' (computableInPolyTime_mkArc hbp hx0)
      (cons' (computableInPolyTime_mkArc hx0 hq1)
        (cons' (computableInPolyTime_mkArc hq1 hx1)
          (cons' (computableInPolyTime_mkArc hx1 hb) (const [])))))

private theorem computableInPolyTime_bpisSurjLEdges :
    ComputableInPolyTime bpisSurjLEdges encUnary (encList (encPair encNat encNat)) := by
  refine flatMapWithInput range ?_
  let enc2 := encPair encUnary encUnary
  let enc3 := encPair enc2 encUnary
  have hn2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc2 encUnary := fst _ _
  have hm_map : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map (mLVert p.1 p.2)) enc2 (encList encUnary) := by
    refine mapWithInput (range.comp hn2) ?_
    unfold enc2 mLVert baseML baseSR baseSL bpisHubCard; fun_prop
  have hconn : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        let m := mLVert p.1 p.2 i
        [mkArc (pVert p.1 p.2) m, mkArc (aVert p.1 i) m,
         mkArc m (aPrimeVert p.1 i), mkArc m (pVert p.1 (p.2 + 1))])
      enc2 (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hn2) ?_
    have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => mLVert x.1.1 x.1.2 x.2)
        enc3 encUnary := by unfold enc3 enc2 mLVert baseML baseSR baseSL bpisHubCard; fun_prop
    have hps : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => pVert x.1.1 x.1.2)
        enc3 encUnary := by unfold enc3 enc2 pVert; fun_prop
    have hai : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aVert x.1.1 x.2)
        enc3 encUnary := by unfold enc3 enc2 aVert; fun_prop
    have hap : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aPrimeVert x.1.1 x.2)
        enc3 encUnary := by unfold enc3 enc2 aPrimeVert; fun_prop
    have hps1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => pVert x.1.1 (x.1.2 + 1))
        enc3 encUnary := by unfold enc3 enc2 pVert; fun_prop
    exact cons' (computableInPolyTime_mkArc hps hm)
      (cons' (computableInPolyTime_mkArc hai hm)
        (cons' (computableInPolyTime_mkArc hm hap)
          (cons' (computableInPolyTime_mkArc hm hps1) (const []))))
  exact listAppend' (computableInPolyTime_biCliqueEdges.comp hm_map) hconn

private theorem computableInPolyTime_bpisSurjREdges :
    ComputableInPolyTime bpisSurjREdges encUnary (encList (encPair encNat encNat)) := by
  refine flatMapWithInput range ?_
  let enc2 := encPair encUnary encUnary
  let enc3 := encPair enc2 encUnary
  have hn2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc2 encUnary := fst _ _
  have hm_map : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map (mRVert p.1 p.2)) enc2 (encList encUnary) := by
    refine mapWithInput (range.comp hn2) ?_
    unfold enc2 mRVert baseMR baseML baseSR baseSL bpisHubCard; fun_prop
  have hconn : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        let m := mRVert p.1 p.2 i
        [mkArc (qVert p.1 p.2) m, mkArc (bVert p.1 i) m,
         mkArc m (bPrimeVert p.1 i), mkArc m (qVert p.1 (p.2 + 1))])
      enc2 (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hn2) ?_
    have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => mRVert x.1.1 x.1.2 x.2)
        enc3 encUnary := by
          unfold enc3 enc2 mRVert baseMR baseML baseSR baseSL bpisHubCard; fun_prop
    have hqs : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => qVert x.1.1 x.1.2)
        enc3 encUnary := by unfold enc3 enc2 qVert; fun_prop
    have hbi : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bVert x.1.1 x.2)
        enc3 encUnary := by unfold enc3 enc2 bVert; fun_prop
    have hbp : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bPrimeVert x.1.1 x.2)
        enc3 encUnary := by unfold enc3 enc2 bPrimeVert; fun_prop
    have hqs1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => qVert x.1.1 (x.1.2 + 1))
        enc3 encUnary := by unfold enc3 enc2 qVert; fun_prop
    exact cons' (computableInPolyTime_mkArc hqs hm)
      (cons' (computableInPolyTime_mkArc hbi hm)
        (cons' (computableInPolyTime_mkArc hm hbp)
          (cons' (computableInPolyTime_mkArc hm hqs1) (const []))))
  exact listAppend' (computableInPolyTime_biCliqueEdges.comp hm_map) hconn

private theorem computableInPolyTime_bpisConflictStep :
    let encE4 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
    ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        let n := x.1.1
        let e := x.2.1
        let r := x.2.2
        let c₀ := cVert n r 0
        let c₁ := cVert n r 1
        let c₂ := cVert n r 2
        let c₃ := cVert n r 3
        biCliqueEdges [c₀, c₁, c₂, c₃] ++
          [mkArc (aPrimeVert n e.1.1) c₀, mkArc c₀ (pVert n e.1.2),
           mkArc (pVert n (e.1.2 + 1)) c₁, mkArc c₁ (aVert n e.1.1),
           mkArc (bPrimeVert n e.2.1) c₂, mkArc c₂ (qVert n e.2.2),
           mkArc (qVert n (e.2.2 + 1)) c₃, mkArc c₃ (bVert n e.2.1)])
      (encPair encBipartitePermutationGraph (encPair encE4 encUnary))
      (encList (encPair encNat encNat)) := by
  intro encE4
  let encIn := encPair encBipartitePermutationGraph (encPair encE4 encUnary)
  have hn : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => x.1.1)
      encIn encUnary := by unfold encIn encBipartitePermutationGraph; fun_prop
  have hr : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => x.2.2)
      encIn encUnary := by unfold encIn; fun_prop
  have hu1 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => x.2.1.1.1)
      encIn encUnary := by unfold encIn encE4; fun_prop
  have hu2 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => x.2.1.1.2)
      encIn encUnary := by unfold encIn encE4; fun_prop
  have hv1 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => x.2.1.2.1)
      encIn encUnary := by unfold encIn encE4; fun_prop
  have hv2 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => x.2.1.2.2)
      encIn encUnary := by unfold encIn encE4; fun_prop
  have hcBase : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        baseK x.1.1 + 4 * x.2.2) encIn encUnary := by
    have hK : ComputableInPolyTime (baseK : ℕ → ℕ) encUnary encUnary := by
      unfold baseK baseMR baseML baseSR baseSL bpisHubCard; fun_prop
    have hk_comp := hK.comp hn
    fun_prop
  have hc : ∀ j : ℕ, ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => cVert x.1.1 x.2.2 j)
      encIn encUnary := fun j =>
    (by fun_prop : ComputableInPolyTime (fun b : ℕ => b + j) encUnary encUnary).comp hcBase
  have hap : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        aPrimeVert x.1.1 x.2.1.1.1) encIn encUnary := by unfold aPrimeVert; fun_prop
  have hp0 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        pVert x.1.1 x.2.1.1.2) encIn encUnary := hu2
  have hp1 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        pVert x.1.1 (x.2.1.1.2 + 1)) encIn encUnary := by unfold pVert; fun_prop
  have ha : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        aVert x.1.1 x.2.1.1.1) encIn encUnary := by unfold aVert; fun_prop
  have hbp : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        bPrimeVert x.1.1 x.2.1.2.1) encIn encUnary := by unfold bPrimeVert; fun_prop
  have hq0 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        qVert x.1.1 x.2.1.2.2) encIn encUnary := by unfold qVert; fun_prop
  have hq1 : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        qVert x.1.1 (x.2.1.2.2 + 1)) encIn encUnary := by unfold qVert; fun_prop
  have hb : ComputableInPolyTime
      (fun x : BipartitePermutationGraph × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        bVert x.1.1 x.2.1.2.1) encIn encUnary := by unfold bVert; fun_prop
  exact listAppend'
    (computableInPolyTime_biCliqueEdges.comp
      (cons' (hc 0) (cons' (hc 1) (cons' (hc 2) (cons' (hc 3) (const []))))))
    (cons' (computableInPolyTime_mkArc hap (hc 0))
      (cons' (computableInPolyTime_mkArc (hc 0) hp0)
        (cons' (computableInPolyTime_mkArc hp1 (hc 1))
          (cons' (computableInPolyTime_mkArc (hc 1) ha)
            (cons' (computableInPolyTime_mkArc hbp (hc 2))
              (cons' (computableInPolyTime_mkArc (hc 2) hq0)
                (cons' (computableInPolyTime_mkArc hq1 (hc 3))
                  (cons' (computableInPolyTime_mkArc (hc 3) hb) (const [])))))))))

theorem computableInPolyTime_bpisToDFVS :
    ComputableInPolyTime bpisToDFVS encBipartitePermutationGraph encFeedbackVertexSet := by
  let encE4 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hvalid : ComputableInPolyTime bpisValidEdges encBipartitePermutationGraph
      (encList encE4) := by
    unfold bpisValidEdges encBipartitePermutationGraph
    fun_prop
  have hn : ComputableInPolyTime (fun G : BipartitePermutationGraph => G.1)
      encBipartitePermutationGraph encUnary := by
    unfold encBipartitePermutationGraph
    fun_prop
  have hL : ComputableInPolyTime (fun G : BipartitePermutationGraph => (bpisValidEdges G).length)
      encBipartitePermutationGraph encUnary :=
    (length_list encE4).comp hvalid
  have htot : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => bpisTotalVertsAux G.1 (bpisValidEdges G).length)
      encBipartitePermutationGraph encUnary := by
    unfold bpisTotalVertsAux baseK baseMR baseML baseSR baseSL bpisHubCard
    fun_prop
  have hverts : ComputableInPolyTime
      (fun G : BipartitePermutationGraph =>
        List.range (bpisTotalVertsAux G.1 (bpisValidEdges G).length))
      encBipartitePermutationGraph (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun G : BipartitePermutationGraph =>
          (List.range (bpisTotalVertsAux G.1 (bpisValidEdges G).length)).map fun v => v)
        encBipartitePermutationGraph (encList encNat) :=
      mapWithInput (range.comp htot) (unary_to_binary.comp (snd _ _))
    simpa only [List.map_id'] using hmap
  have hhub := computableInPolyTime_bpisHubEdges.comp hn
  have hslL := computableInPolyTime_bpisSlotLEdges.comp hn
  have hslR := computableInPolyTime_bpisSlotREdges.comp hn
  have hsuL := computableInPolyTime_bpisSurjLEdges.comp hn
  have hsuR := computableInPolyTime_bpisSurjREdges.comp hn
  have hzip : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => (bpisValidEdges G).zipIdx)
      encBipartitePermutationGraph (encList (encPair encE4 encUnary)) :=
    (zipIdx encE4).comp hvalid
  have hconf : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => bpisConflictEdges G.1 (bpisValidEdges G))
      encBipartitePermutationGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput hzip computableInPolyTime_bpisConflictStep
  have hedges :=
    listAppend' (listAppend' (listAppend' (listAppend' (listAppend' hhub hslL) hslR) hsuL) hsuR)
      hconf
  have hgraph := encGraph_mk_polyTime hverts hedges
  have hbud_unary : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => bpisBudgetAux G.1 (bpisValidEdges G).length)
      encBipartitePermutationGraph encUnary := by
    dsimp only [bpisBudgetAux]
    fun_prop
  have hbud := unary_to_binary.comp hbud_unary
  have helse := encFeedbackVertexSet_mk_polyTime hgraph hbud
  have hcond : ComputableInPolyTime (fun G : BipartitePermutationGraph => G.1 == 0)
      encBipartitePermutationGraph encBool := by
    fun_prop
  exact ite' hcond (const _) helse

/-! ### Indexed leaf cliques, disjointness, budget identity, and star tree decomposition -/

/-- Total number of leaf cliques in `bpisCoreGraph n validE` (`L = validE.length`). -/
@[expose] def bpisNumCliques (n L : ℕ) : ℕ :=
  2 * (n * (n - 1)) + 2 * n + L

theorem bpisNumCliques_val (n L : ℕ) : bpisNumCliques n L = 2 * (n * (n - 1)) + 2 * n + L := rfl

/-- The `k`-th leaf clique (`k < bpisNumCliques n L`) as a `Finset ℕ`. -/
@[expose] def bpisClique (n L : ℕ) (k : Fin (bpisNumCliques n L)) : Finset ℕ :=
  let m := n * (n - 1)
  if k.1 < m then
    let i := k.1 / (n - 1)
    let d := k.1 % (n - 1)
    {xLVert n i d 0, xLVert n i d 1}
  else if k.1 < 2 * m then
    let q := k.1 - m
    let i := q / (n - 1)
    let d := q % (n - 1)
    {xRVert n i d 0, xRVert n i d 1}
  else if k.1 < 2 * m + n then
    let s := k.1 - 2 * m
    (Finset.range n).image (mLVert n s)
  else if k.1 < 2 * m + 2 * n then
    let s := k.1 - (2 * m + n)
    (Finset.range n).image (mRVert n s)
  else
    let r := k.1 - (2 * m + 2 * n)
    {cVert n r 0, cVert n r 1, cVert n r 2, cVert n r 3}

theorem bpisClique_slotL {n L : ℕ} {k : Fin (bpisNumCliques n L)} (hk : k.1 < n * (n - 1)) :
    bpisClique n L k = {xLVert n (k.1 / (n - 1)) (k.1 % (n - 1)) 0,
      xLVert n (k.1 / (n - 1)) (k.1 % (n - 1)) 1} := by
  simp [bpisClique, hk]

theorem bpisClique_slotR {n L : ℕ} {k : Fin (bpisNumCliques n L)}
    (hk₁ : ¬ k.1 < n * (n - 1)) (hk₂ : k.1 < 2 * (n * (n - 1))) :
    bpisClique n L k =
      {(xRVert n ((k.1 - n * (n - 1)) / (n - 1)) ((k.1 - n * (n - 1)) % (n - 1)) 0),
       (xRVert n ((k.1 - n * (n - 1)) / (n - 1)) ((k.1 - n * (n - 1)) % (n - 1)) 1)} := by
  simp [bpisClique, hk₁, hk₂]

theorem bpisClique_surjL {n L : ℕ} {k : Fin (bpisNumCliques n L)}
    (hk₁ : ¬ k.1 < n * (n - 1)) (hk₂ : ¬ k.1 < 2 * (n * (n - 1)))
    (hk₃ : k.1 < 2 * (n * (n - 1)) + n) :
    bpisClique n L k = (Finset.range n).image (mLVert n (k.1 - 2 * (n * (n - 1)))) := by
  simp [bpisClique, hk₁, hk₂, hk₃]

theorem bpisClique_surjR {n L : ℕ} {k : Fin (bpisNumCliques n L)}
    (hk₁ : ¬ k.1 < n * (n - 1)) (hk₂ : ¬ k.1 < 2 * (n * (n - 1)))
    (hk₃ : ¬ k.1 < 2 * (n * (n - 1)) + n) (hk₄ : k.1 < 2 * (n * (n - 1)) + 2 * n) :
    bpisClique n L k = (Finset.range n).image (mRVert n (k.1 - (2 * (n * (n - 1)) + n))) := by
  simp [bpisClique, hk₁, hk₂, hk₃, hk₄]

theorem bpisClique_conflict {n L : ℕ} {k : Fin (bpisNumCliques n L)}
    (hk₁ : ¬ k.1 < n * (n - 1)) (hk₂ : ¬ k.1 < 2 * (n * (n - 1)))
    (hk₃ : ¬ k.1 < 2 * (n * (n - 1)) + n) (hk₄ : ¬ k.1 < 2 * (n * (n - 1)) + 2 * n) :
    bpisClique n L k = {cVert n (k.1 - (2 * (n * (n - 1)) + 2 * n)) 0,
      cVert n (k.1 - (2 * (n * (n - 1)) + 2 * n)) 1,
      cVert n (k.1 - (2 * (n * (n - 1)) + 2 * n)) 2,
      cVert n (k.1 - (2 * (n * (n - 1)) + 2 * n)) 3} := by
  simp [bpisClique, hk₁, hk₂, hk₃, hk₄]

private theorem div_mod_reconstruct (q b : ℕ) :
    (q / b) * b + q % b = q := by
  have := Nat.div_add_mod q b
  nlinarith

theorem bpis_div_lt_of_lt_mul {q a b : ℕ} (hq : q < a * b) : q / b < a := by
  have hb : 0 < b := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hq
  exact (Nat.div_lt_iff_lt_mul hb).mpr hq

/-- Bounds and exact interval membership of each `bpisClique n L k` for `n ≥ 1`. -/
theorem bpisClique_bounds {n L : ℕ} (_hn : 1 ≤ n) (k : Fin (bpisNumCliques n L))
    {v : ℕ} (hv : v ∈ bpisClique n L k) :
    bpisHubCard n ≤ v ∧ v < bpisTotalVertsAux n L := by
  have hk := k.2
  dsimp only [bpisClique, bpisNumCliques] at hv hk
  split_ifs at hv with h1 h2 h3 h4
  · have hrec := div_mod_reconstruct k.1 (n - 1)
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · dsimp only [xLVert, baseSL, bpisTotalVertsAux, baseK, baseMR, baseML, baseSR]
      omega
    · rw [Finset.mem_singleton] at hv'; subst hv'
      dsimp only [xLVert, baseSL, bpisTotalVertsAux, baseK, baseMR, baseML, baseSR]
      omega
  · have hrec := div_mod_reconstruct (k.1 - n * (n - 1)) (n - 1)
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · dsimp only [xRVert, baseSR, baseSL, bpisTotalVertsAux, baseK, baseMR, baseML]
      omega
    · rw [Finset.mem_singleton] at hv'; subst hv'
      dsimp only [xRVert, baseSR, baseSL, bpisTotalVertsAux, baseK, baseMR, baseML]
      omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi
    have hs_lt : k.1 - 2 * (n * (n - 1)) < n := by omega
    have hsn : (k.1 - 2 * (n * (n - 1))) * n + i < n * n := by
      calc (k.1 - 2 * (n * (n - 1))) * n + i < (k.1 - 2 * (n * (n - 1))) * n + n := by omega
        _ = (k.1 - 2 * (n * (n - 1)) + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hs_lt
    dsimp only [mLVert, baseML, baseSR, baseSL, bpisTotalVertsAux, baseK, baseMR]
    omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi
    have hs_lt : k.1 - (2 * (n * (n - 1)) + n) < n := by omega
    have hsn : (k.1 - (2 * (n * (n - 1)) + n)) * n + i < n * n := by
      calc (k.1 - (2 * (n * (n - 1)) + n)) * n + i
          < (k.1 - (2 * (n * (n - 1)) + n)) * n + n := by omega
        _ = (k.1 - (2 * (n * (n - 1)) + n) + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hs_lt
    dsimp only [mRVert, baseMR, baseML, baseSR, baseSL, bpisTotalVertsAux, baseK]
    omega
  · have hr_lt : k.1 - (2 * (n * (n - 1)) + 2 * n) < L := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      · dsimp only [cVert, baseK, baseMR, baseML, baseSR, baseSL, bpisTotalVertsAux]
        omega

/-- Pairwise disjointness of the `bpisNumCliques n L` leaf cliques (`n ≥ 1`). -/
theorem bpisClique_pairwise_disjoint {n L : ℕ} (hn : 1 ≤ n)
    {k₁ k₂ : Fin (bpisNumCliques n L)} {v : ℕ}
    (hv₁ : v ∈ bpisClique n L k₁) (hv₂ : v ∈ bpisClique n L k₂) : k₁ = k₂ := by
  ext
  have hzone : ∀ (k : Fin (bpisNumCliques n L)) {w : ℕ}, w ∈ bpisClique n L k →
      (k.1 < n * (n - 1) → baseSL n ≤ w ∧ w < baseSR n ∧
        (w - baseSL n = 2 * k.1 ∨ w - baseSL n = 2 * k.1 + 1)) ∧
      (n * (n - 1) ≤ k.1 ∧ k.1 < 2 * (n * (n - 1)) → baseSR n ≤ w ∧ w < baseML n ∧
        (w - baseSR n = 2 * (k.1 - n * (n - 1)) ∨ w - baseSR n = 2 * (k.1 - n * (n - 1)) + 1)) ∧
      (2 * (n * (n - 1)) ≤ k.1 ∧ k.1 < 2 * (n * (n - 1)) + n → baseML n ≤ w ∧ w < baseMR n ∧
        (w - baseML n) / n = k.1 - 2 * (n * (n - 1))) ∧
      (2 * (n * (n - 1)) + n ≤ k.1 ∧ k.1 < 2 * (n * (n - 1)) + 2 * n →
        baseMR n ≤ w ∧ w < baseK n ∧
        (w - baseMR n) / n = k.1 - (2 * (n * (n - 1)) + n)) ∧
      (2 * (n * (n - 1)) + 2 * n ≤ k.1 →
        baseK n ≤ w ∧ (w - baseK n) / 4 = k.1 - (2 * (n * (n - 1)) + 2 * n)) := by
    intro k w hw
    have hk := k.2
    dsimp only [bpisClique, bpisNumCliques] at hw hk
    split_ifs at hw with c1 c2 c3 c4
    · have hrec := div_mod_reconstruct k.1 (n - 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;>
        · dsimp only [xLVert, baseSR, baseSL]
          refine ⟨fun _ => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
    · have hrec := div_mod_reconstruct (k.1 - n * (n - 1)) (n - 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;>
        · dsimp only [xRVert, baseML, baseSR, baseSL]
          refine ⟨fun h => (c1 h).elim, fun _ => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_range] at hi
      have hs_lt : k.1 - 2 * (n * (n - 1)) < n := by omega
      have hsn : (k.1 - 2 * (n * (n - 1))) * n + i < n * n := by
        calc (k.1 - 2 * (n * (n - 1))) * n + i < (k.1 - 2 * (n * (n - 1))) * n + n := by omega
          _ = (k.1 - 2 * (n * (n - 1)) + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hs_lt
      have hdiv : ((k.1 - 2 * (n * (n - 1))) * n + i) / n = k.1 - 2 * (n * (n - 1)) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
      have hsub_eq : mLVert n (k.1 - 2 * (n * (n - 1))) i - baseML n =
          (k.1 - 2 * (n * (n - 1))) * n + i := by dsimp [mLVert]; omega
      refine ⟨fun h => (c1 h).elim, fun h => (c2 h.2).elim,
        fun _ => ⟨by dsimp [mLVert]; omega, by dsimp [mLVert, baseMR]; omega,
          by rw [hsub_eq, hdiv]⟩,
        fun h => by omega, fun h => by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_range] at hi
      have hs_lt : k.1 - (2 * (n * (n - 1)) + n) < n := by omega
      have hsn : (k.1 - (2 * (n * (n - 1)) + n)) * n + i < n * n := by
        calc (k.1 - (2 * (n * (n - 1)) + n)) * n + i
            < (k.1 - (2 * (n * (n - 1)) + n)) * n + n := by omega
          _ = (k.1 - (2 * (n * (n - 1)) + n) + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hs_lt
      have hdiv : ((k.1 - (2 * (n * (n - 1)) + n)) * n + i) / n =
          k.1 - (2 * (n * (n - 1)) + n) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
      have hsub_eq : mRVert n (k.1 - (2 * (n * (n - 1)) + n)) i - baseMR n =
          (k.1 - (2 * (n * (n - 1)) + n)) * n + i := by dsimp [mRVert]; omega
      refine ⟨fun h => (c1 h).elim, fun h => (c2 h.2).elim, fun h => (c3 h.2).elim,
        fun _ => ⟨by dsimp [mRVert]; omega, by dsimp [mRVert, baseK]; omega,
          by rw [hsub_eq, hdiv]⟩,
        fun h => by omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        · dsimp only [cVert, baseK, baseMR, baseML, baseSR, baseSL]
          refine ⟨fun h => (c1 h).elim, fun h => (c2 h.2).elim, fun h => (c3 h.2).elim,
            fun h => (c4 h.2).elim, fun _ => ⟨by omega, by omega⟩⟩
  have hz₁ := hzone k₁ hv₁
  have hz₂ := hzone k₂ hv₂
  dsimp only [baseK, baseMR, baseML, baseSR, baseSL] at hz₁ hz₂
  set m := n * (n - 1)
  by_cases a1 : k₁.1 < m <;> by_cases b1 : k₂.1 < m
  · have := hz₁.1 a1; have := hz₂.1 b1; omega
  · have := hz₁.1 a1
    by_cases b2 : k₂.1 < 2 * m
    · have := hz₂.2.1 ⟨by omega, b2⟩; omega
    by_cases b3 : k₂.1 < 2 * m + n
    · have := hz₂.2.2.1 ⟨by omega, b3⟩; omega
    by_cases b4 : k₂.1 < 2 * m + 2 * n
    · have := hz₂.2.2.2.1 ⟨by omega, b4⟩; omega
    · have := hz₂.2.2.2.2 (by omega); omega
  · have := hz₂.1 b1
    by_cases a2 : k₁.1 < 2 * m
    · have := hz₁.2.1 ⟨by omega, a2⟩; omega
    by_cases a3 : k₁.1 < 2 * m + n
    · have := hz₁.2.2.1 ⟨by omega, a3⟩; omega
    by_cases a4 : k₁.1 < 2 * m + 2 * n
    · have := hz₁.2.2.2.1 ⟨by omega, a4⟩; omega
    · have := hz₁.2.2.2.2 (by omega); omega
  · by_cases a2 : k₁.1 < 2 * m <;> by_cases b2 : k₂.1 < 2 * m
    · have := hz₁.2.1 ⟨by omega, a2⟩; have := hz₂.2.1 ⟨by omega, b2⟩; omega
    · have := hz₁.2.1 ⟨by omega, a2⟩
      by_cases b3 : k₂.1 < 2 * m + n
      · have := hz₂.2.2.1 ⟨by omega, b3⟩; omega
      by_cases b4 : k₂.1 < 2 * m + 2 * n
      · have := hz₂.2.2.2.1 ⟨by omega, b4⟩; omega
      · have := hz₂.2.2.2.2 (by omega); omega
    · have := hz₂.2.1 ⟨by omega, b2⟩
      by_cases a3 : k₁.1 < 2 * m + n
      · have := hz₁.2.2.1 ⟨by omega, a3⟩; omega
      by_cases a4 : k₁.1 < 2 * m + 2 * n
      · have := hz₁.2.2.2.1 ⟨by omega, a4⟩; omega
      · have := hz₁.2.2.2.2 (by omega); omega
    · by_cases a3 : k₁.1 < 2 * m + n <;> by_cases b3 : k₂.1 < 2 * m + n
      · have := hz₁.2.2.1 ⟨by omega, a3⟩; have := hz₂.2.2.1 ⟨by omega, b3⟩; omega
      · have := hz₁.2.2.1 ⟨by omega, a3⟩
        by_cases b4 : k₂.1 < 2 * m + 2 * n
        · have := hz₂.2.2.2.1 ⟨by omega, b4⟩; omega
        · have := hz₂.2.2.2.2 (by omega); omega
      · have := hz₂.2.2.1 ⟨by omega, b3⟩
        by_cases a4 : k₁.1 < 2 * m + 2 * n
        · have := hz₁.2.2.2.1 ⟨by omega, a4⟩; omega
        · have := hz₁.2.2.2.2 (by omega); omega
      · by_cases a4 : k₁.1 < 2 * m + 2 * n <;> by_cases b4 : k₂.1 < 2 * m + 2 * n
        · have := hz₁.2.2.2.1 ⟨by omega, a4⟩; have := hz₂.2.2.2.1 ⟨by omega, b4⟩; omega
        · have := hz₁.2.2.2.1 ⟨by omega, a4⟩; have := hz₂.2.2.2.2 (by omega); omega
        · have := hz₂.2.2.2.1 ⟨by omega, b4⟩; have := hz₁.2.2.2.2 (by omega); omega
        · have := hz₁.2.2.2.2 (by omega); have := hz₂.2.2.2.2 (by omega); omega

/-- Every non-hub vertex `v ∈ [bpisHubCard n, bpisTotalVertsAux n L)` lies in some `bpisClique`. -/
theorem exists_mem_bpisClique {n L : ℕ} (hn : 1 ≤ n) {v : ℕ}
    (hlo : bpisHubCard n ≤ v) (hhi : v < bpisTotalVertsAux n L) :
    ∃ k : Fin (bpisNumCliques n L), v ∈ bpisClique n L k := by
  by_cases hSR : v < baseSR n
  · set q := (v - baseSL n) / 2
    have hq : q < n * (n - 1) := by dsimp only [q, baseSR, baseSL] at hSR ⊢; omega
    have hrec := div_mod_reconstruct q (n - 1)
    refine ⟨⟨q, by dsimp only [bpisNumCliques]; omega⟩, ?_⟩
    simp only [bpisClique, hq, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, xLVert]
    dsimp only [q, baseSL] at hlo hrec ⊢
    omega
  by_cases hML : v < baseML n
  · set q := (v - baseSR n) / 2
    have hq : q < n * (n - 1) := by dsimp only [q, baseML, baseSR] at hML hSR ⊢; omega
    have hrec := div_mod_reconstruct q (n - 1)
    refine ⟨⟨n * (n - 1) + q, by dsimp only [bpisNumCliques]; omega⟩, ?_⟩
    have h1 : ¬ n * (n - 1) + q < n * (n - 1) := by omega
    have h2 : n * (n - 1) + q < 2 * (n * (n - 1)) := by omega
    simp only [bpisClique, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left,
      Finset.mem_insert, Finset.mem_singleton, xRVert]
    dsimp only [q, baseSR] at hSR hrec ⊢
    omega
  by_cases hMR : v < baseMR n
  · have hs : (v - baseML n) / n < n :=
      bpis_div_lt_of_lt_mul (by dsimp only [baseMR, baseML] at hMR hML ⊢; omega)
    have hi : (v - baseML n) % n < n := Nat.mod_lt _ hn
    have hrec := div_mod_reconstruct (v - baseML n) n
    generalize (v - baseML n) / n = s at hs hrec
    generalize (v - baseML n) % n = i at hi hrec
    refine ⟨⟨2 * (n * (n - 1)) + s, by dsimp only [bpisNumCliques]; omega⟩, ?_⟩
    have h1 : ¬ 2 * (n * (n - 1)) + s < n * (n - 1) := by omega
    have h2 : ¬ 2 * (n * (n - 1)) + s < 2 * (n * (n - 1)) := by omega
    have h3 : 2 * (n * (n - 1)) + s < 2 * (n * (n - 1)) + n := by omega
    simp only [bpisClique, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    dsimp only [mLVert]
    omega
  by_cases hK : v < baseK n
  · have hs : (v - baseMR n) / n < n :=
      bpis_div_lt_of_lt_mul (by dsimp only [baseK, baseMR] at hK hMR ⊢; omega)
    have hi : (v - baseMR n) % n < n := Nat.mod_lt _ hn
    have hrec := div_mod_reconstruct (v - baseMR n) n
    generalize (v - baseMR n) / n = s at hs hrec
    generalize (v - baseMR n) % n = i at hi hrec
    refine ⟨⟨2 * (n * (n - 1)) + n + s, by dsimp only [bpisNumCliques]; omega⟩, ?_⟩
    have h1 : ¬ 2 * (n * (n - 1)) + n + s < n * (n - 1) := by omega
    have h2 : ¬ 2 * (n * (n - 1)) + n + s < 2 * (n * (n - 1)) := by omega
    have h3 : ¬ 2 * (n * (n - 1)) + n + s < 2 * (n * (n - 1)) + n := by omega
    have h4 : 2 * (n * (n - 1)) + n + s < 2 * (n * (n - 1)) + 2 * n := by omega
    simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    dsimp only [mRVert]
    omega
  · set r := (v - baseK n) / 4
    have hr : r < L := by dsimp only [r, bpisTotalVertsAux] at hhi hK ⊢; omega
    refine ⟨⟨2 * (n * (n - 1)) + 2 * n + r, by dsimp only [bpisNumCliques]; omega⟩, ?_⟩
    have h1 : ¬ 2 * (n * (n - 1)) + 2 * n + r < n * (n - 1) := by omega
    have h2 : ¬ 2 * (n * (n - 1)) + 2 * n + r < 2 * (n * (n - 1)) := by omega
    have h3 : ¬ 2 * (n * (n - 1)) + 2 * n + r < 2 * (n * (n - 1)) + n := by omega
    have h4 : ¬ 2 * (n * (n - 1)) + 2 * n + r < 2 * (n * (n - 1)) + 2 * n := by omega
    simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left,
      Finset.mem_insert, Finset.mem_singleton, cVert]
    dsimp only [r] at hK ⊢
    omega

/-- Exact cardinality of every leaf clique `bpisClique n L k` (`n ≥ 1`). -/
theorem bpisClique_card {n L : ℕ} (hn : 1 ≤ n) (k : Fin (bpisNumCliques n L)) :
    1 ≤ (bpisClique n L k).card ∧ (bpisClique n L k).card ≤ n + 4 ∧
    (bpisClique n L k).card - 1 =
      if k.1 < 2 * (n * (n - 1)) then 1
      else if k.1 < 2 * (n * (n - 1)) + 2 * n then n - 1
      else 3 := by
  by_cases h1 : k.1 < n * (n - 1)
  · have h2 : k.1 < 2 * (n * (n - 1)) := by omega
    simp only [bpisClique, h1, h2, ↓reduceIte]
    have hne : xLVert n (k.1 / (n - 1)) (k.1 % (n - 1)) 0 ≠
        xLVert n (k.1 / (n - 1)) (k.1 % (n - 1)) 1 := by dsimp [xLVert]; omega
    rw [Finset.card_pair hne]
    omega
  by_cases h2 : k.1 < 2 * (n * (n - 1))
  · simp only [bpisClique, h1, h2, ↓reduceIte]
    have hne : xRVert n ((k.1 - n * (n - 1)) / (n - 1)) ((k.1 - n * (n - 1)) % (n - 1)) 0 ≠
        xRVert n ((k.1 - n * (n - 1)) / (n - 1)) ((k.1 - n * (n - 1)) % (n - 1)) 1 := by
      dsimp [xRVert]; omega
    rw [Finset.card_pair hne]
    omega
  by_cases h3 : k.1 < 2 * (n * (n - 1)) + n
  · have h4 : k.1 < 2 * (n * (n - 1)) + 2 * n := by omega
    simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte]
    have hinj : Function.Injective (mLVert n (k.1 - 2 * (n * (n - 1)))) := fun a b h => by
      dsimp [mLVert] at h; omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  by_cases h4 : k.1 < 2 * (n * (n - 1)) + 2 * n
  · simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte]
    have hinj : Function.Injective (mRVert n (k.1 - (2 * (n * (n - 1)) + n))) := fun a b h => by
      dsimp [mRVert] at h; omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  · simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte]
    set r := k.1 - (2 * (n * (n - 1)) + 2 * n)
    have hn0 : cVert n r 0 ∉ ({cVert n r 1, cVert n r 2, cVert n r 3} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, cVert]; omega
    have hn1 : cVert n r 1 ∉ ({cVert n r 2, cVert n r 3} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, cVert]; omega
    have hn2 : cVert n r 2 ≠ cVert n r 3 := by dsimp [cVert]; omega
    have hcard4 : ({cVert n r 0, cVert n r 1, cVert n r 2, cVert n r 3} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1, Finset.card_pair hn2]
    rw [hcard4]
    omega

/-- Sum of `(|g| - 1)` across all `bpisNumCliques n L` leaf cliques equals `bpisBudgetAux n L`. -/
theorem sum_bpisClique_card_sub_one {n L : ℕ} (hn : 1 ≤ n) :
    (∑ k : Fin (bpisNumCliques n L), ((bpisClique n L k).card - 1)) = bpisBudgetAux n L := by
  have hcongr : (∑ k : Fin (bpisNumCliques n L), ((bpisClique n L k).card - 1)) =
      ∑ k ∈ Finset.range (bpisNumCliques n L),
        (if k < 2 * (n * (n - 1)) then 1
         else if k < 2 * (n * (n - 1)) + 2 * n then n - 1
         else 3) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => (bpisClique_card hn k).2.2
  rw [hcongr]
  set A := 2 * (n * (n - 1))
  set B := 2 * n
  have htot_eq : bpisNumCliques n L = A + B + L := rfl
  rw [htot_eq, Finset.sum_range_add, Finset.sum_range_add]
  have hs1 : (∑ x ∈ Finset.range A,
      (if x < A then 1 else if x < A + B then n - 1 else 3)) = A := by
    have : ∀ x ∈ Finset.range A,
        (if x < A then 1 else if x < A + B then n - 1 else 3) = 1 := by
      intro x hx; rw [Finset.mem_range] at hx; simp [hx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hs2 : (∑ x ∈ Finset.range B,
      (if A + x < A then 1 else if A + x < A + B then n - 1 else 3)) = B * (n - 1) := by
    have : ∀ x ∈ Finset.range B,
        (if A + x < A then 1 else if A + x < A + B then n - 1 else 3) = n - 1 := by
      intro x hx; rw [Finset.mem_range] at hx
      have h1 : ¬ A + x < A := by omega
      have h2 : A + x < A + B := by omega
      simp [h1, h2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hs3 : (∑ x ∈ Finset.range L,
      (if A + B + x < A then 1 else if A + B + x < A + B then n - 1 else 3)) = L * 3 := by
    have : ∀ x ∈ Finset.range L,
        (if A + B + x < A then 1 else if A + B + x < A + B then n - 1 else 3) = 3 := by
      intro x _
      have h1 : ¬ A + B + x < A := by omega
      have h2 : ¬ A + B + x < A + B := by omega
      simp [h1, h2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hs1, hs2, hs3]
  dsimp [A, B, bpisBudgetAux]
  ring

/-- Every distinct pair inside `bpisClique n L k` is joined by a directed arc in
`bpisCoreGraph n validE` (`L = validE.length`). -/
theorem bpisClique_internal_dirAdj {n : ℕ} (hn : 1 ≤ n)
    (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) (k : Fin (bpisNumCliques n validE.length))
    {u v : ℕ} (hu : u ∈ bpisClique n validE.length k) (hv : v ∈ bpisClique n validE.length k)
    (hne : u ≠ v) :
    (bpisCoreGraph n validE).DirAdj u v := by
  have hu_lt := (bpisClique_bounds hn k hu).2
  have hv_lt := (bpisClique_bounds hn k hv).2
  refine ⟨List.mem_range.mpr hu_lt, List.mem_range.mpr hv_lt, ?_⟩
  have hk := k.2
  dsimp only [bpisClique, bpisNumCliques] at hu hv hk
  dsimp only [bpisCoreGraph]
  simp only [List.mem_append]
  split_ifs at hu hv with h1 h2 h3 h4
  · left; left; left; left; right
    have hm_pos : 0 < n - 1 := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h1
    have hi : k.1 / (n - 1) < n := bpis_div_lt_of_lt_mul h1
    have hd : k.1 % (n - 1) < n - 1 := Nat.mod_lt _ hm_pos
    simp only [bpisSlotLEdges, List.mem_flatMap, List.mem_range]
    refine ⟨k.1 / (n - 1), hi, k.1 % (n - 1), hd, List.mem_append_left _ ?_⟩
    rw [mem_biCliqueEdges]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    exact ⟨by simpa using hu, by simpa using hv, hne⟩
  · left; left; left; right
    have hq_lt : k.1 - n * (n - 1) < n * (n - 1) := by omega
    have hm_pos : 0 < n - 1 := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hq_lt
    have hi : (k.1 - n * (n - 1)) / (n - 1) < n := bpis_div_lt_of_lt_mul hq_lt
    have hd : (k.1 - n * (n - 1)) % (n - 1) < n - 1 := Nat.mod_lt _ hm_pos
    simp only [bpisSlotREdges, List.mem_flatMap, List.mem_range]
    refine ⟨(k.1 - n * (n - 1)) / (n - 1), hi, (k.1 - n * (n - 1)) % (n - 1), hd,
      List.mem_append_left _ ?_⟩
    rw [mem_biCliqueEdges]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    exact ⟨by simpa using hu, by simpa using hv, hne⟩
  · left; left; right
    have hs : k.1 - 2 * (n * (n - 1)) < n := by omega
    simp only [bpisSurjLEdges, List.mem_flatMap, List.mem_range]
    refine ⟨k.1 - 2 * (n * (n - 1)), hs, List.mem_append_left _ ?_⟩
    rw [mem_biCliqueEdges]
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi₁)),
      List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi₂)), hne⟩
  · left; right
    have hs : k.1 - (2 * (n * (n - 1)) + n) < n := by omega
    simp only [bpisSurjREdges, List.mem_flatMap, List.mem_range]
    refine ⟨k.1 - (2 * (n * (n - 1)) + n), hs, List.mem_append_left _ ?_⟩
    rw [mem_biCliqueEdges]
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi₁)),
      List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi₂)), hne⟩
  · right
    have hr : k.1 - (2 * (n * (n - 1)) + 2 * n) < validE.length := by omega
    set r := k.1 - (2 * (n * (n - 1)) + 2 * n)
    simp only [bpisConflictEdges, List.mem_flatMap]
    refine ⟨(validE[r], r), ?_, List.mem_append_left _ ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨r, by simp [hr], ?_⟩
      simp
    · rw [mem_biCliqueEdges]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      exact ⟨by simpa using hu, by simpa using hv, hne⟩

/-- Every arc `(u, v) ∈ (bpisCoreGraph n validE).edges` (when `validE` has coordinates `< n` and
`n ≥ 1`) is loopless, stays within `bpisTotalVertsAux n validE.length`, and either lies inside the
hub `[0, 6n+2)` or has at least one endpoint in a clique while the other lies in the same clique or
in `[0, 6n+2)`. -/
theorem bpisCoreGraph_edge_props {n : ℕ} (hn : 1 ≤ n)
    {validE : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hvalid : ∀ e ∈ validE, e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n)
    {u v : ℕ} (huv : (u, v) ∈ (bpisCoreGraph n validE).edges) :
    u ≠ v ∧ u < bpisTotalVertsAux n validE.length ∧ v < bpisTotalVertsAux n validE.length ∧
      ((u < bpisHubCard n ∧ v < bpisHubCard n) ∨
        ∃ k : Fin (bpisNumCliques n validE.length),
          (u < bpisHubCard n ∨ u ∈ bpisClique n validE.length k) ∧
          (v < bpisHubCard n ∨ v ∈ bpisClique n validE.length k)) := by
  have hub_sub : bpisHubCard n ≤ bpisTotalVertsAux n validE.length := by
    dsimp [bpisTotalVertsAux, baseK, baseMR, baseML, baseSR, baseSL]; omega
  suffices u ≠ v ∧ ((u < bpisHubCard n ∧ v < bpisHubCard n) ∨
      ∃ w, bpisHubCard n ≤ w ∧ w < bpisTotalVertsAux n validE.length ∧
        (u < bpisHubCard n ∨ (∃ k, w ∈ bpisClique n validE.length k ∧
          u ∈ bpisClique n validE.length k)) ∧
        (v < bpisHubCard n ∨ (∃ k, w ∈ bpisClique n validE.length k ∧
          v ∈ bpisClique n validE.length k))) by
    obtain ⟨hne, hhub | ⟨w, hwlo, hwhi, hu_c, hv_c⟩⟩ := this
    · exact ⟨hne, hhub.1.trans_le hub_sub, hhub.2.trans_le hub_sub, Or.inl hhub⟩
    · obtain ⟨k₀, hwk₀⟩ := exists_mem_bpisClique hn hwlo hwhi
      have hu_k₀ : u < bpisHubCard n ∨ u ∈ bpisClique n validE.length k₀ := by
        rcases hu_c with hlt | ⟨k₁, hwk₁, huk₁⟩
        · exact Or.inl hlt
        · exact Or.inr (bpisClique_pairwise_disjoint hn hwk₁ hwk₀ ▸ huk₁)
      have hv_k₀ : v < bpisHubCard n ∨ v ∈ bpisClique n validE.length k₀ := by
        rcases hv_c with hlt | ⟨k₂, hwk₂, hvk₂⟩
        · exact Or.inl hlt
        · exact Or.inr (bpisClique_pairwise_disjoint hn hwk₂ hwk₀ ▸ hvk₂)
      have hu_tot : u < bpisTotalVertsAux n validE.length := by
        rcases hu_k₀ with hlt | hmem
        · exact hlt.trans_le hub_sub
        · exact (bpisClique_bounds hn k₀ hmem).2
      have hv_tot : v < bpisTotalVertsAux n validE.length := by
        rcases hv_k₀ with hlt | hmem
        · exact hlt.trans_le hub_sub
        · exact (bpisClique_bounds hn k₀ hmem).2
      exact ⟨hne, hu_tot, hv_tot, Or.inr ⟨k₀, hu_k₀, hv_k₀⟩⟩
  have hmk_hc : ∀ {h c : ℕ} {k : Fin (bpisNumCliques n validE.length)},
      h < bpisHubCard n → c ∈ bpisClique n validE.length k →
      h ≠ c ∧ ((h < bpisHubCard n ∧ c < bpisHubCard n) ∨
        ∃ w, bpisHubCard n ≤ w ∧ w < bpisTotalVertsAux n validE.length ∧
          (h < bpisHubCard n ∨ ∃ k', w ∈ bpisClique n validE.length k' ∧
            h ∈ bpisClique n validE.length k') ∧
          (c < bpisHubCard n ∨ ∃ k', w ∈ bpisClique n validE.length k' ∧
            c ∈ bpisClique n validE.length k')) := fun {h c k} hh hc => by
    have hbd := bpisClique_bounds hn k hc
    exact ⟨by omega, Or.inr ⟨c, hbd.1, hbd.2, Or.inl hh, Or.inr ⟨k, hc, hc⟩⟩⟩
  have hmk_ch : ∀ {c h : ℕ} {k : Fin (bpisNumCliques n validE.length)},
      c ∈ bpisClique n validE.length k → h < bpisHubCard n →
      c ≠ h ∧ ((c < bpisHubCard n ∧ h < bpisHubCard n) ∨
        ∃ w, bpisHubCard n ≤ w ∧ w < bpisTotalVertsAux n validE.length ∧
          (c < bpisHubCard n ∨ ∃ k', w ∈ bpisClique n validE.length k' ∧
            c ∈ bpisClique n validE.length k') ∧
          (h < bpisHubCard n ∨ ∃ k', w ∈ bpisClique n validE.length k' ∧
            h ∈ bpisClique n validE.length k')) := fun {c h k} hc hh => by
    have hbd := bpisClique_bounds hn k hc
    exact ⟨by omega, Or.inr ⟨c, hbd.1, hbd.2, Or.inr ⟨k, hc, hc⟩, Or.inl hh⟩⟩
  dsimp only [bpisCoreGraph] at huv
  simp only [List.mem_append] at huv
  rcases huv with ((((hhub | hslL) | hslR) | hsuL) | hsuR) | hconf
  · dsimp only [bpisHubEdges] at hhub
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq] at hhub
    rcases hhub with ((⟨s, hs, rfl, rfl⟩ | ⟨i, hi, hpair⟩) | ⟨s, hs, rfl, rfl⟩) | ⟨i, hi, hpair⟩
    · dsimp [pVert, bpisHubCard]; omega
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · dsimp [pVert, aVert, aPrimeVert, bpisHubCard]; omega
    · dsimp [qVert, bpisHubCard]; omega
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · dsimp [qVert, bVert, bPrimeVert, bpisHubCard]; omega
  · simp only [bpisSlotLEdges, List.mem_flatMap, List.mem_range, List.mem_append] at hslL
    obtain ⟨i, hi, d, hd, hbi | hhub_clq⟩ := hslL
    · rw [mem_biCliqueEdges] at hbi
      let k : Fin (bpisNumCliques n validE.length) :=
        ⟨i * (n - 1) + d, by
          have : i * (n - 1) + d < n * (n - 1) := by
            calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
              _ = (i + 1) * (n - 1) := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
          dsimp [bpisNumCliques]; omega⟩
      have hk_mem : ∀ z ∈ [xLVert n i d 0, xLVert n i d 1],
          z ∈ bpisClique n validE.length k := by
        intro z hz
        have hk_lt : k.1 < n * (n - 1) := by
          dsimp [k]
          calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
            _ = (i + 1) * (n - 1) := by ring
            _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
        have hdiv : k.1 / (n - 1) = i := by
          dsimp [k]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
        have hmod : k.1 % (n - 1) = d := by
          dsimp [k]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
        simp only [bpisClique, hk_lt, ↓reduceIte, hdiv, hmod]
        simpa using hz
      have hu_k := hk_mem u hbi.1
      have hv_k := hk_mem v hbi.2.1
      have hbd := bpisClique_bounds hn k hu_k
      exact ⟨hbi.2.2, Or.inr ⟨u, hbd.1, hbd.2, Or.inr ⟨k, hu_k, hu_k⟩, Or.inr ⟨k, hu_k, hv_k⟩⟩⟩
    · let k : Fin (bpisNumCliques n validE.length) :=
        ⟨i * (n - 1) + d, by
          have : i * (n - 1) + d < n * (n - 1) := by
            calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
              _ = (i + 1) * (n - 1) := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
          dsimp [bpisNumCliques]; omega⟩
      have hk_lt : k.1 < n * (n - 1) := by
        dsimp [k]
        calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
          _ = (i + 1) * (n - 1) := by ring
          _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
      have hdiv : k.1 / (n - 1) = i := by
        dsimp [k]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
      have hmod : k.1 % (n - 1) = d := by
        dsimp [k]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
      have hx0 : xLVert n i d 0 ∈ bpisClique n validE.length k := by
        simp [bpisClique, hk_lt, hdiv, hmod]
      have hx1 : xLVert n i d 1 ∈ bpisClique n validE.length k := by
        simp [bpisClique, hk_lt, hdiv, hmod]
      simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq] at hhub_clq
      rcases hhub_clq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmk_hc (by dsimp [aPrimeVert, bpisHubCard]; omega) hx0
      · exact hmk_ch hx0 (by dsimp [pVert, bpisHubCard]; omega)
      · exact hmk_hc (by dsimp [pVert, bpisHubCard]; omega) hx1
      · exact hmk_ch hx1 (by dsimp [aVert, bpisHubCard]; omega)
  · simp only [bpisSlotREdges, List.mem_flatMap, List.mem_range, List.mem_append] at hslR
    obtain ⟨i, hi, d, hd, hcase⟩ := hslR
    have hq : i * (n - 1) + d < n * (n - 1) := by
      calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
        _ = (i + 1) * (n - 1) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
    let k : Fin (bpisNumCliques n validE.length) :=
      ⟨n * (n - 1) + (i * (n - 1) + d), by dsimp [bpisNumCliques]; omega⟩
    have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
    have h2 : k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
    have hsub : k.1 - n * (n - 1) = i * (n - 1) + d := by dsimp [k]; omega
    have hdiv : (i * (n - 1) + d) / (n - 1) = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
    have hmod : (i * (n - 1) + d) % (n - 1) = d := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    have hk_mem : ∀ z ∈ [xRVert n i d 0, xRVert n i d 1], z ∈ bpisClique n validE.length k := by
      intro z hz; simp only [bpisClique, h1, h2, ↓reduceIte, hsub, hdiv, hmod]; simpa using hz
    rcases hcase with hbi | hhub_clq
    · rw [mem_biCliqueEdges] at hbi
      have hu_k := hk_mem u hbi.1; have hv_k := hk_mem v hbi.2.1
      have hbd := bpisClique_bounds hn k hu_k
      exact ⟨hbi.2.2, Or.inr ⟨u, hbd.1, hbd.2, Or.inr ⟨k, hu_k, hu_k⟩, Or.inr ⟨k, hu_k, hv_k⟩⟩⟩
    · have hx0 := hk_mem _ (.head _); have hx1 := hk_mem _ (.tail _ (.head _))
      simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq] at hhub_clq
      rcases hhub_clq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmk_hc (by dsimp [bPrimeVert, bpisHubCard]; omega) hx0
      · exact hmk_ch hx0 (by dsimp [qVert, bpisHubCard]; omega)
      · exact hmk_hc (by dsimp [qVert, bpisHubCard]; omega) hx1
      · exact hmk_ch hx1 (by dsimp [bVert, bpisHubCard]; omega)
  · simp only [bpisSurjLEdges, List.mem_flatMap, List.mem_range, List.mem_append] at hsuL
    obtain ⟨s, hs, hcase⟩ := hsuL
    let k : Fin (bpisNumCliques n validE.length) :=
      ⟨2 * (n * (n - 1)) + s, by dsimp [bpisNumCliques]; omega⟩
    have hm_mem : ∀ j < n, mLVert n s j ∈ bpisClique n validE.length k := by
      intro j hj
      have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
      have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
      have h3 : k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
      have hsub : k.1 - 2 * (n * (n - 1)) = s := by dsimp [k]; omega
      simp only [bpisClique, h1, h2, h3, ↓reduceIte, hsub]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
    rcases hcase with hbi | ⟨i, hi, hhub_clq⟩
    · rw [mem_biCliqueEdges] at hbi
      obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hbi.1
      obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hbi.2.1
      have hu_k := hm_mem j₁ (List.mem_range.mp hj₁); have hv_k := hm_mem j₂ (List.mem_range.mp hj₂)
      have hbd := bpisClique_bounds hn k hu_k
      exact ⟨hbi.2.2, Or.inr ⟨_, hbd.1, hbd.2, Or.inr ⟨k, hu_k, hu_k⟩, Or.inr ⟨k, hu_k, hv_k⟩⟩⟩
    · have hm_k := hm_mem i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq] at hhub_clq
      rcases hhub_clq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmk_hc (by dsimp [pVert, bpisHubCard]; omega) hm_k
      · exact hmk_hc (by dsimp [aVert, bpisHubCard]; omega) hm_k
      · exact hmk_ch hm_k (by dsimp [aPrimeVert, bpisHubCard]; omega)
      · exact hmk_ch hm_k (by dsimp [pVert, bpisHubCard]; omega)
  · simp only [bpisSurjREdges, List.mem_flatMap, List.mem_range, List.mem_append] at hsuR
    obtain ⟨s, hs, hcase⟩ := hsuR
    let k : Fin (bpisNumCliques n validE.length) :=
      ⟨2 * (n * (n - 1)) + n + s, by dsimp [bpisNumCliques]; omega⟩
    have hm_mem : ∀ j < n, mRVert n s j ∈ bpisClique n validE.length k := by
      intro j hj
      have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
      have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
      have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
      have h4 : k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
      have hsub : k.1 - (2 * (n * (n - 1)) + n) = s := by dsimp [k]; omega
      simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte, hsub]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
    rcases hcase with hbi | ⟨i, hi, hhub_clq⟩
    · rw [mem_biCliqueEdges] at hbi
      obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hbi.1
      obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hbi.2.1
      have hu_k := hm_mem j₁ (List.mem_range.mp hj₁); have hv_k := hm_mem j₂ (List.mem_range.mp hj₂)
      have hbd := bpisClique_bounds hn k hu_k
      exact ⟨hbi.2.2, Or.inr ⟨_, hbd.1, hbd.2, Or.inr ⟨k, hu_k, hu_k⟩, Or.inr ⟨k, hu_k, hv_k⟩⟩⟩
    · have hm_k := hm_mem i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq] at hhub_clq
      rcases hhub_clq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmk_hc (by dsimp [qVert, bpisHubCard]; omega) hm_k
      · exact hmk_hc (by dsimp [bVert, bpisHubCard]; omega) hm_k
      · exact hmk_ch hm_k (by dsimp [bPrimeVert, bpisHubCard]; omega)
      · exact hmk_ch hm_k (by dsimp [qVert, bpisHubCard]; omega)
  · simp only [bpisConflictEdges, List.mem_flatMap, List.mem_append] at hconf
    obtain ⟨⟨e, r⟩, her, hcase⟩ := hconf
    obtain ⟨idx, hidx, heq_er⟩ := List.mem_iff_getElem.mp her
    simp only [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq_er
    obtain ⟨rfl, rfl⟩ := heq_er
    let k : Fin (bpisNumCliques n validE.length) :=
      ⟨2 * (n * (n - 1)) + 2 * n + idx, by dsimp [bpisNumCliques]; omega⟩
    have hk_mem : ∀ z ∈ [cVert n idx 0, cVert n idx 1, cVert n idx 2, cVert n idx 3],
        z ∈ bpisClique n validE.length k := by
      intro z hz
      have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
      have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
      have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
      have h4 : ¬ k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
      have hsub : k.1 - (2 * (n * (n - 1)) + 2 * n) = idx := by dsimp [k]; omega
      simp only [bpisClique, h1, h2, h3, h4, ↓reduceIte, hsub]
      simpa using hz
    rcases hcase with hbi | hhub_clq
    · rw [mem_biCliqueEdges] at hbi
      have hu_k := hk_mem u hbi.1; have hv_k := hk_mem v hbi.2.1
      have hbd := bpisClique_bounds hn k hu_k
      exact ⟨hbi.2.2, Or.inr ⟨u, hbd.1, hbd.2, Or.inr ⟨k, hu_k, hu_k⟩, Or.inr ⟨k, hu_k, hv_k⟩⟩⟩
    · obtain ⟨hu₁, hu₂, hv₁, hv₂⟩ := hvalid validE[idx] (List.getElem_mem hidx)
      have hc0 := hk_mem _ (.head _); have hc1 := hk_mem _ (.tail _ (.head _))
      have hc2 := hk_mem _ (.tail _ (.tail _ (.head _)))
      have hc3 := hk_mem _ (.tail _ (.tail _ (.tail _ (.head _))))
      simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc, Prod.mk.injEq] at hhub_clq
      rcases hhub_clq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmk_hc (by dsimp [aPrimeVert, bpisHubCard]; omega) hc0
      · exact hmk_ch hc0 (by dsimp [pVert, bpisHubCard]; omega)
      · exact hmk_hc (by dsimp [pVert, bpisHubCard]; omega) hc1
      · exact hmk_ch hc1 (by dsimp [aVert, bpisHubCard]; omega)
      · exact hmk_hc (by dsimp [bPrimeVert, bpisHubCard]; omega) hc2
      · exact hmk_ch hc2 (by dsimp [qVert, bpisHubCard]; omega)
      · exact hmk_hc (by dsimp [qVert, bpisHubCard]; omega) hc3
      · exact hmk_ch hc3 (by dsimp [bVert, bpisHubCard]; omega)

/-- Every arc of `(bpisToDFVS G).graph` is loopless and connects declared vertices. -/
theorem bpisToDFVS_edge_valid (G : BipartitePermutationGraph) {u v : ℕ}
    (huv : (u, v) ∈ (bpisToDFVS G).graph.edges) :
    u ≠ v ∧ u ∈ (bpisToDFVS G).graph.vertices ∧ v ∈ (bpisToDFVS G).graph.vertices := by
  unfold bpisToDFVS at huv ⊢
  by_cases h0 : G.1 == 0
  · simp [h0] at huv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at huv ⊢
    have hn : 1 ≤ G.1 := by simp at h0; omega
    have hval : ∀ e ∈ bpisValidEdges G,
        e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2.1 < G.1 ∧ e.2.2 < G.1 :=
      fun _ he => (mem_bpisValidEdges.mp he).2
    obtain ⟨hne, hu, hv, _⟩ := bpisCoreGraph_edge_props hn hval huv
    exact ⟨hne, List.mem_range.mpr hu, List.mem_range.mpr hv⟩

end GadgetConstruction

end CslibFrontier.Computability.Complexity.FineGrained.FeedbackVertexSet
