/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.VertexCoverPacking
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.Vars
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-`d` OR-packing and sparsification lower bounds for `d`-SAT

For every clause width `d ≥ 3`, this module constructs a polynomial-time degree-`d` OR-packing from
`IndependentSet` into `KSAT d` (satisfiable CNF formulas of clause width at most `d`), compressing
`r ^ d` pairwise equivalent `IndependentSet` instances of vertex count `m` into a single `d`-CNF
formula on at most `(3 * d + 4) * r * (m + 1) ^ 2` distinct variables.

## Construction

Given a nonempty list `l` of pairwise `indepSetEquiv`-related instances with common vertex count
`m` and target `1 ≤ q ≤ m`, let `r = ceilRoot d l.length` so that `l.length ≤ r ^ d`. The formula
`packKSAT d l` uses six disjoint contiguous blocks of variables:

1. **Prefix selectors** `y_{p, i}` (`p < d - 1`, `i < r`) with `3`-CNF at-least-one chains
   enforcing at least one true selector per coordinate, selecting a `(d - 1)`-tuple
   `J' ∈ [r]^{d-1}`.
2. **Row selector** `s_j` (`j < r`) with a `3`-CNF at-least-one chain selecting the final
   coordinate `j ∈ [r]`.
3. **Adjacency copies** `X^{(j)}_{u, v}` (`j < r`, `u, v < m`) constrained by `d`-clauses
   `¬y_{0, J'_0} ∨ ⋯ ∨ ¬y_{d-2, J'_{d-2}} ∨ (X^{(j)}_{u, v} = adj_{J', j}(u, v))` of width `d`.
4. **Active adjacency variables** `X_{u, v}` (`u, v < m`) linked to `X^{(j)}_{u, v}` under `s_j` via
   `3`-clauses `¬s_j ∨ (X_{u, v} ↔ X^{(j)}_{u, v})`.
5. **Universal independent-set verifier** `P_{a, u}` (`a < q`, `u < m`) with `3`-CNF at-least-one
   chains, pairwise distinctness `2`-clauses `¬P_{a, u} ∨ ¬P_{b, u}`, and non-adjacency `3`-clauses
   `¬P_{a, u} ∨ ¬P_{b, v} ∨ ¬X_{u, v}`.

Combining this packing with the real-exponent packing threshold and oracle-protocol collapse
framework shows that for every `d ≥ 3` and every real `e < d`, any `O(n ^ e)`-bit oracle
communication protocol, compression, or kernelization for `KSAT d` parameterized by `CNF.numVars`
collapses `coNP ⊆ NP/poly` and `PH = Σ₃`.

## Main definitions

* `Cslib.Complexity.KSATPack.tuplesBelow`: polynomial-time enumeration of `k`-tuples in `[0, r)`.
* `Cslib.Complexity.KSATPack.atLeastOneClauses`: `3`-CNF Tseitin chain enforcing `∃ i < len, v i`.
* `Cslib.Complexity.packKSAT`: polynomial-time degree-`d` OR-packing into `KSAT d`.

## Main results

* `Cslib.Complexity.packKSAT_mem_iff`: exact OR-packing correctness for every `d ≥ 3`.
* `Cslib.Complexity.packKSAT_numVars_le`: variable-count bound `(3 * d + 4) * r * (m + 1) ^ 2`.
* `Cslib.Complexity.computableInPolyTime_packKSAT`: `packKSAT d` is polynomial-time.
* `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_KSAT`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_KSAT`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_KSAT`,
  `Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_KSAT`: for every `d ≥ 3` and every real
  `e < d`, `O(n ^ e)` sparsification / oracle communication / kernelization for `KSAT d` collapses
  `coNP ⊆ NP/poly` and `PH = Σ₃`.
* `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_ThreeSAT`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_ThreeSAT`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_ThreeSAT`: specializations to `ThreeSAT`.
* `Cslib.Complexity.KSAT_hasExpCompression_self`,
  `Cslib.Complexity.KSAT_hasExpOracleProtocol_self`,
  `Cslib.Complexity.ThreeSAT_hasExpCompression_three`,
  `Cslib.Complexity.ThreeSAT_hasExpOracleProtocol_three`: matching `O(n ^ d)` upper bounds
  witnessing non-vacuity and sharpness of the threshold exponent `d`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace KSATPack

/-! ### Tuple enumeration -/

/-- All `k`-tuples of natural numbers `< r`, represented as lists of length `k`. -/
@[expose] def tuplesBelow (r : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range r).flatMap fun i => (tuplesBelow r k).map fun t => i :: t

theorem length_tuplesBelow (r : ℕ) : ∀ k, (tuplesBelow r k).length = r ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [tuplesBelow, List.length_flatMap, List.length_map, length_tuplesBelow r k,
      List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, pow_succ']

theorem mem_tuplesBelow_iff (r : ℕ) :
    ∀ k (t : List ℕ), t ∈ tuplesBelow r k ↔ t.length = k ∧ ∀ i ∈ t, i < r
  | 0, t => by
    cases t with
    | nil => simp [tuplesBelow]
    | cons _ _ => simp [tuplesBelow]
  | k + 1, t => by
    simp only [tuplesBelow, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, t', ht', rfl⟩
      obtain ⟨hlen, hall⟩ := (mem_tuplesBelow_iff r k t').1 ht'
      exact ⟨by simp [hlen], fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hi
        · exact hall x hx'⟩
    · rintro ⟨hlen, hall⟩
      cases t with
      | nil => simp at hlen
      | cons i t' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨i, hall i List.mem_cons_self, t', (mem_tuplesBelow_iff r k t').2
          ⟨hlen, fun x hx => hall x (List.mem_cons_of_mem i hx)⟩, rfl⟩

theorem nodup_tuplesBelow (r : ℕ) : ∀ k, (tuplesBelow r k).Nodup
  | 0 => by simp [tuplesBelow]
  | k + 1 => by
    simp only [tuplesBelow]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (nodup_tuplesBelow r k).map fun _ _ h => (List.cons.inj h).2, ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht₁
      obtain ⟨_, _, hEq⟩ := List.mem_map.1 ht₂
      exact hij (List.cons.inj hEq).1.symm

theorem computableInPolyTime_tuplesBelow :
    ∀ k, ComputableInPolyTime (fun r : ℕ => tuplesBelow r k) encUnary (encList (encList encUnary))
  | 0 => const [[]]
  | k + 1 => by
    have ih := computableInPolyTime_tuplesBelow k
    refine flatMapWithInput range ?_
    refine mapWithInput (ih.comp (fst encUnary encUnary)) ?_
    exact (cons encUnary).comp
      (((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) (encList encUnary))).prod
        (snd (encPair encUnary encUnary) (encList encUnary)))

/-! ### `3`-CNF at-least-one chain -/

/-- `3`-CNF Tseitin chain asserting `∃ i < len, σ (v i) = true` using auxiliary variables
`c 0, …, c len`. -/
@[expose] def atLeastOneClauses (v c : ℕ → ℕ) (len : ℕ) : CNF ℕ :=
  [[(c 0, false)], [(c len, true)]] ++
    (List.range len).map fun i => [(c (i + 1), false), (c i, true), (v i, true)]

theorem atLeastOneClauses_width_le (v c : ℕ → ℕ) (len : ℕ) :
    ∀ cl ∈ atLeastOneClauses v c len, cl.length ≤ 3 := by
  intro cl hcl
  simp only [atLeastOneClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hcl
  rcases hcl with (rfl | rfl) | ⟨_, _, rfl⟩ <;> simp

theorem atLeastOneClauses_sound {v c : ℕ → ℕ} {len : ℕ} {σ : ℕ → Bool}
    (h : (atLeastOneClauses v c len).eval σ = true) : ∃ i < len, σ (v i) = true := by
  rw [CNF.eval_eq_true_iff] at h
  have h0 : σ (c 0) = false := by
    have hc := h [(c 0, false)] (by simp [atLeastOneClauses])
    simpa [Clause.eval_eq_true_iff] using hc
  have hlast : σ (c len) = true := by
    have hc := h [(c len, true)] (by simp [atLeastOneClauses])
    simpa [Clause.eval_eq_true_iff] using hc
  have hstep : ∀ k ≤ len, σ (c k) = true → ∃ i < k, σ (v i) = true := by
    intro k hk
    induction k with
    | zero => intro hc; rw [h0] at hc; exact absurd hc Bool.false_ne_true
    | succ k ih =>
      intro hck
      have hcl := h [(c (k + 1), false), (c k, true), (v k, true)]
        (by
          simp only [atLeastOneClauses, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨k, by omega, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      rcases hcl with ⟨lit, hlit, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · rw [hck] at hval; exact Bool.noConfusion hval
      · obtain ⟨i, hi, hvi⟩ := ih (by omega) hval
        exact ⟨i, by omega, hvi⟩
      · exact ⟨k, Nat.lt_succ_self k, hval⟩
  exact hstep len le_rfl hlast

theorem atLeastOneClauses_complete {v c : ℕ → ℕ} {len i₀ : ℕ} {σ : ℕ → Bool}
    (hi₀ : i₀ < len) (hvi : σ (v i₀) = true) (hc : ∀ k ≤ len, σ (c k) = decide (i₀ < k)) :
    (atLeastOneClauses v c len).eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  simp only [atLeastOneClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hcl
  rcases hcl with (rfl | rfl) | ⟨i, hi, rfl⟩
  · rw [Clause.eval_eq_true_iff]
    exact ⟨(c 0, false), List.mem_cons_self, by simpa using hc 0 (Nat.zero_le _)⟩
  · rw [Clause.eval_eq_true_iff]
    exact ⟨(c len, true), List.mem_cons_self, by simpa [hi₀] using hc len le_rfl⟩
  · rw [Clause.eval_eq_true_iff]
    by_cases h1 : i₀ < i + 1
    · by_cases h2 : i₀ < i
      · exact ⟨(c i, true), by simp, by simpa [h2] using hc i (by omega)⟩
      · have heq : i = i₀ := by omega
        subst heq
        exact ⟨(v i, true), by simp, hvi⟩
    · exact ⟨(c (i + 1), false), List.mem_cons_self, by simpa [h1] using hc (i + 1) (by omega)⟩

/-! ### Disjoint variable blocks -/

@[expose] def off1 (d r : ℕ) : ℕ := (d - 1) * r
@[expose] def off2 (d r : ℕ) : ℕ := off1 d r + (d - 1) * (r + 1)
@[expose] def off3 (d r : ℕ) : ℕ := off2 d r + 2 * r + 1
@[expose] def off4 (d r m : ℕ) : ℕ := off3 d r + r * m * m
@[expose] def off5 (d r m : ℕ) : ℕ := off4 d r m + m * m
@[expose] def off6 (d q r m : ℕ) : ℕ := off5 d r m + q * m
@[expose] def totalVars (d q r m : ℕ) : ℕ := off6 d q r m + q * (m + 1)

@[expose] def varY (r p i : ℕ) : ℕ := p * r + i
@[expose] def varTY (d r p i : ℕ) : ℕ := off1 d r + p * (r + 1) + i
@[expose] def varS (d r j : ℕ) : ℕ := off2 d r + j
@[expose] def varTS (d r j : ℕ) : ℕ := off2 d r + r + j
@[expose] def varXCopy (d r m j u v : ℕ) : ℕ := off3 d r + (j * m + u) * m + v
@[expose] def varX (d r m u v : ℕ) : ℕ := off4 d r m + u * m + v
@[expose] def varP (d r m a u : ℕ) : ℕ := off5 d r m + a * m + u
@[expose] def varTP (d q r m a u : ℕ) : ℕ := off6 d q r m + a * (m + 1) + u

theorem varY_lt (d r : ℕ) {p i : ℕ} (hp : p < d - 1) (hi : i < r) : varY r p i < off1 d r := by
  unfold varY off1; nlinarith

theorem varTY_bounds (d r : ℕ) {p i : ℕ} (hp : p < d - 1) (hi : i ≤ r) :
    off1 d r ≤ varTY d r p i ∧ varTY d r p i < off2 d r := by
  unfold varTY off2; constructor <;> nlinarith

theorem varS_bounds (d r : ℕ) {j : ℕ} (hj : j < r) :
    off2 d r ≤ varS d r j ∧ varS d r j < off2 d r + r := by
  unfold varS; omega

theorem varTS_bounds (d r : ℕ) {j : ℕ} (hj : j ≤ r) :
    off2 d r + r ≤ varTS d r j ∧ varTS d r j < off3 d r := by
  unfold varTS off3; omega

theorem varXCopy_bounds (d r m : ℕ) {j u v : ℕ} (hj : j < r) (hu : u < m) (hv : v < m) :
    off3 d r ≤ varXCopy d r m j u v ∧ varXCopy d r m j u v < off4 d r m := by
  unfold varXCopy off4
  have h1 : j * m + u + 1 ≤ r * m := by nlinarith
  have h2 : (j * m + u) * m + v < (j * m + u + 1) * m := by nlinarith
  have h3 : (j * m + u + 1) * m ≤ r * m * m := Nat.mul_le_mul_right m h1
  omega

theorem varX_bounds (d r m : ℕ) {u v : ℕ} (hu : u < m) (hv : v < m) :
    off4 d r m ≤ varX d r m u v ∧ varX d r m u v < off5 d r m := by
  unfold varX off5; constructor <;> nlinarith

theorem varP_bounds (d q r m : ℕ) {a u : ℕ} (ha : a < q) (hu : u < m) :
    off5 d r m ≤ varP d r m a u ∧ varP d r m a u < off6 d q r m := by
  unfold varP off6; constructor <;> nlinarith

theorem varTP_bounds (d q r m : ℕ) {a u : ℕ} (ha : a < q) (hu : u ≤ m) :
    off6 d q r m ≤ varTP d q r m a u ∧ varTP d q r m a u < totalVars d q r m := by
  unfold varTP totalVars; constructor <;> nlinarith

/-! ### Formula assembly -/

/-- Triples `(j, (u, v))` with `j < r`, `u < m`, `v < m`. -/
@[expose] def gridTriples (r m : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range r).flatMap fun j =>
    (List.range m).flatMap fun u =>
      (List.range m).map fun v => (j, (u, v))

theorem mem_gridTriples_iff {r m j u v : ℕ} :
    (j, (u, v)) ∈ gridTriples r m ↔ j < r ∧ u < m ∧ v < m := by
  simp only [gridTriples, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j', hj', u', hu', v', hv', h⟩
    obtain ⟨rfl, rfl, rfl⟩ : j' = j ∧ u' = u ∧ v' = v := by simpa using h
    exact ⟨hj', hu', hv'⟩
  · rintro ⟨hj, hu, hv⟩
    exact ⟨j, hj, u, hu, v, hv, rfl⟩

/-- Distinct ordered pairs `(a, b)` with `a < q`, `b < q`, `a ≠ b`. -/
@[expose] def distinctPairs (q : ℕ) : List (ℕ × ℕ) :=
  (List.range q).flatMap fun a =>
    ((List.range q).filter fun b => decide (a ≠ b)).map fun b => (a, b)

theorem mem_distinctPairs_iff {q a b : ℕ} :
    (a, b) ∈ distinctPairs q ↔ a < q ∧ b < q ∧ a ≠ b := by
  simp only [distinctPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hne⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨ha', hb', hne⟩
  · rintro ⟨ha, hb, hne⟩
    exact ⟨a, ha, b, ⟨hb, hne⟩, rfl⟩

/-- All ordered pairs `(u, v)` with `u < m`, `v < m`. -/
@[expose] def pairsBelow (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun u => (List.range m).map fun v => (u, v)

theorem mem_pairsBelow_iff {m u v : ℕ} :
    (u, v) ∈ pairsBelow m ↔ u < m ∧ v < m := by
  simp only [pairsBelow, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u', hu', v', hv', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hu', hv'⟩
  · rintro ⟨hu, hv⟩
    exact ⟨u, hu, v, hv, rfl⟩

/-- (C1) Prefix selector at-least-one clauses. -/
@[expose] def selectorYClauses (d r : ℕ) : CNF ℕ :=
  (List.range (d - 1)).flatMap fun p => atLeastOneClauses (varY r p) (varTY d r p) r

/-- (C2) Row selector at-least-one clauses. -/
@[expose] def selectorSClauses (d r : ℕ) : CNF ℕ :=
  atLeastOneClauses (varS d r) (varTS d r) r

/-- (C3) Degree-`d` packing clauses fixing `X^{(j)}_{u, v}` to instance `(idx', j)`. -/
@[expose] def packingClauses (l : List IndependentSetInstance) (d r m : ℕ) : CNF ℕ :=
  let x₀ := l.headD default
  ((tuplesBelow r (d - 1)).zipIdx).flatMap fun jp =>
    (gridTriples r m).map fun g =>
      let x := l.getD (jp.2 * r + g.1) x₀
      let bit := x.graph.adjBool
        (x.graph.distinctVertices.getD g.2.1 0)
        (x.graph.distinctVertices.getD g.2.2 0)
      (jp.1.zipIdx.map fun ip => (varY r ip.2 ip.1, false)) ++
        [(varXCopy d r m g.1 g.2.1 g.2.2, bit)]

/-- (C4) Routing `3`-clauses linking `X_{u, v}` to `X^{(j)}_{u, v}` under `s_j`. -/
@[expose] def routingClauses (d r m : ℕ) : CNF ℕ :=
  (gridTriples r m).flatMap fun g =>
    [[(varS d r g.1, false), (varX d r m g.2.1 g.2.2, false),
        (varXCopy d r m g.1 g.2.1 g.2.2, true)],
     [(varS d r g.1, false), (varX d r m g.2.1 g.2.2, true),
        (varXCopy d r m g.1 g.2.1 g.2.2, false)]]

/-- (C5) Universal `3`-CNF verifying that the adjacency matrix `X` has an independent set of
size `q`. -/
@[expose] def verifierClauses (d q r m : ℕ) : CNF ℕ :=
  ((List.range q).flatMap fun a => atLeastOneClauses (varP d r m a) (varTP d q r m a) m) ++
  ((distinctPairs q).flatMap fun ab =>
    (List.range m).map fun u => [(varP d r m ab.1 u, false), (varP d r m ab.2 u, false)]) ++
  ((distinctPairs q).flatMap fun ab =>
    (pairsBelow m).map fun uv =>
      [(varP d r m ab.1 uv.1, false), (varP d r m ab.2 uv.2, false),
        (varX d r m uv.1 uv.2, false)])

/-- Combined `d`-CNF formula for parameters `(d, q, r, m)`. -/
@[expose] def packedCNF (l : List IndependentSetInstance) (d q r m : ℕ) : CNF ℕ :=
  selectorYClauses d r ++ selectorSClauses d r ++ packingClauses l d r m ++
    routingClauses d r m ++ verifierClauses d q r m

/-! ### Width and variable-count bounds -/

theorem packedCNF_width_le (l : List IndependentSetInstance) {d : ℕ} (hd : 3 ≤ d) (q r m : ℕ) :
    ∀ cl ∈ packedCNF l d q r m, cl.length ≤ d := by
  intro cl hcl
  simp only [packedCNF, List.mem_append] at hcl
  rcases hcl with ((((h | h) | h) | h) | h)
  · simp only [selectorYClauses, List.mem_flatMap, List.mem_range] at h
    obtain ⟨p, _, hp⟩ := h
    exact (atLeastOneClauses_width_le _ _ _ cl hp).trans hd
  · exact (atLeastOneClauses_width_le _ _ _ cl h).trans hd
  · simp only [packingClauses, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨J', idx⟩, hJ', _, _, rfl⟩ := h
    have hmem : J' ∈ tuplesBelow r (d - 1) := by
      have := List.mem_zipIdx hJ'
      have hlt : idx < (tuplesBelow r (d - 1)).length := by omega
      have heq := List.mem_zipIdx_iff_getElem?.1 hJ'
      exact List.mem_of_getElem? heq
    have hlen := (mem_tuplesBelow_iff r (d - 1) J').1 hmem
    simp only [List.length_append, List.length_map, List.length_zipIdx, List.length_singleton,
      hlen.1]
    omega
  · simp only [routingClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨_, _, rfl | rfl⟩ := h <;> simp <;> omega
  · simp only [verifierClauses, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at h
    rcases h with (⟨a, _, ha⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩
    · exact (atLeastOneClauses_width_le _ _ _ cl ha).trans hd
    · simp; omega
    · simp; omega

private theorem var_lt_totalVars_of_mem_atLeastOne {v c : ℕ → ℕ} {len N : ℕ}
    (hv : ∀ i < len, v i < N) (hc : ∀ k ≤ len, c k < N) :
    ∀ cl ∈ atLeastOneClauses v c len, ∀ lit ∈ cl, lit.1 < N := by
  intro cl hcl lit hlit
  simp only [atLeastOneClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hcl
  rcases hcl with (rfl | rfl) | ⟨i, hi, rfl⟩
  · simp only [List.mem_singleton] at hlit; subst hlit; exact hc 0 (Nat.zero_le _)
  · simp only [List.mem_singleton] at hlit; subst hlit; exact hc len le_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
    rcases hlit with rfl | rfl | rfl
    · exact hc (i + 1) (by omega)
    · exact hc i (by omega)
    · exact hv i hi

theorem packedCNF_vars_lt (l : List IndependentSetInstance) (d q r m : ℕ) :
    ∀ w ∈ (packedCNF l d q r m).vars, w < totalVars d q r m := by
  intro w hw
  obtain ⟨cl, hcl, pol, hlit⟩ := CNF.mem_vars.1 hw
  have ho12 : off1 d r ≤ off2 d r := by unfold off2; omega
  have ho23 : off2 d r + r ≤ off3 d r := by unfold off3; omega
  have ho34 : off3 d r ≤ off4 d r m := by unfold off4; omega
  have ho45 : off4 d r m ≤ off5 d r m := by unfold off5; omega
  have ho56 : off5 d r m ≤ off6 d q r m := by unfold off6; omega
  have ho6t : off6 d q r m ≤ totalVars d q r m := by unfold totalVars; omega
  simp only [packedCNF, List.mem_append] at hcl
  rcases hcl with ((((h | h) | h) | h) | h)
  · simp only [selectorYClauses, List.mem_flatMap, List.mem_range] at h
    obtain ⟨p, hp, hcl'⟩ := h
    exact var_lt_totalVars_of_mem_atLeastOne
      (fun i hi => by have := varY_lt d r hp hi; omega)
      (fun k hk => by have := (varTY_bounds d r hp hk).2; omega) cl hcl' (w, pol) hlit
  · exact var_lt_totalVars_of_mem_atLeastOne
      (fun j hj => by have := (varS_bounds d r hj).2; omega)
      (fun k hk => by have := (varTS_bounds d r hk).2; omega) cl h (w, pol) hlit
  · simp only [packingClauses, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨J', idx⟩, hJ', ⟨j, u, v⟩, hg, rfl⟩ := h
    obtain ⟨hj, hu, hv⟩ := mem_gridTriples_iff.1 hg
    have hJmem : J' ∈ tuplesBelow r (d - 1) :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hJ')
    obtain ⟨hJlen, hJlt⟩ := (mem_tuplesBelow_iff r (d - 1) J').1 hJmem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hlit
    rcases hlit with ⟨⟨i, p⟩, hip, heq⟩ | heq
    · have hp : p < d - 1 := by
        have := List.mem_zipIdx hip
        omega
      have hi : i < r := hJlt i (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hip))
      have hw' : w = varY r p i := (Prod.mk.inj heq).1.symm
      rw [hw']
      have := varY_lt d r hp hi
      omega
    · have hw' : w = varXCopy d r m j u v := (Prod.mk.inj heq).1
      rw [hw']
      have := (varXCopy_bounds d r m hj hu hv).2
      omega
  · simp only [routingClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨⟨j, u, v⟩, hg, rfl | rfl⟩ := h <;>
    · obtain ⟨hj, hu, hv⟩ := mem_gridTriples_iff.1 hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with h1 | h1 | h1 <;>
      · have hw' := (Prod.mk.inj h1).1
        rw [hw']
        have := (varS_bounds d r hj).2
        have := (varX_bounds d r m hu hv).2
        have := (varXCopy_bounds d r m hj hu hv).2
        omega
  · simp only [verifierClauses, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at h
    rcases h with (⟨a, ha, hcl'⟩ | ⟨⟨a, b⟩, hab, u, hu, rfl⟩) | ⟨⟨a, b⟩, hab, ⟨u, v⟩, huv, rfl⟩
    · exact var_lt_totalVars_of_mem_atLeastOne
        (fun u hu => by have := (varP_bounds d q r m ha hu).2; omega)
        (fun k hk => (varTP_bounds d q r m ha hk).2) cl hcl' (w, pol) hlit
    · obtain ⟨ha, hb, _⟩ := mem_distinctPairs_iff.1 hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with h1 | h1 <;>
      · have hw' := (Prod.mk.inj h1).1
        rw [hw']
        have := (varP_bounds d q r m ha hu).2
        have := (varP_bounds d q r m hb hu).2
        omega
    · obtain ⟨ha, hb, _⟩ := mem_distinctPairs_iff.1 hab
      obtain ⟨hu, hv⟩ := mem_pairsBelow_iff.1 huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with h1 | h1 | h1 <;>
      · have hw' := (Prod.mk.inj h1).1
        rw [hw']
        have := (varP_bounds d q r m ha hu).2
        have := (varP_bounds d q r m hb hv).2
        have := (varX_bounds d r m hu hv).2
        omega

theorem packedCNF_numVars_le (l : List IndependentSetInstance) (d q r m : ℕ) :
    (packedCNF l d q r m).numVars ≤ totalVars d q r m := by
  classical
  rw [← CNF.length_distinctVars]
  have hsub : (packedCNF l d q r m).distinctVars.toFinset ⊆ Finset.range (totalVars d q r m) := by
    intro w hw
    rw [List.mem_toFinset, CNF.mem_distinctVars] at hw
    exact Finset.mem_range.2 (packedCNF_vars_lt l d q r m w hw)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _), Finset.card_range] at hcard
  exact hcard

theorem totalVars_le {d q r m : ℕ} (hd : 3 ≤ d) (hqm : q ≤ m) (hr : 1 ≤ r) :
    totalVars d q r m ≤ (3 * d + 4) * r * (m + 1) ^ 2 := by
  unfold totalVars off6 off5 off4 off3 off2 off1
  have h1 : (d - 1) * r + (d - 1) * (r + 1) + 2 * r + 1 ≤ 2 * d * r + d := by
    have : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    nlinarith
  have h2 : d ≤ d * r := Nat.le_mul_of_pos_right d hr
  have h3 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  have h4 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos m)
  have h5 : r * m * m + m * m + q * m + q * (m + 1) ≤ 4 * r * (m + 1) ^ 2 := by
    have hrm : m * m ≤ r * (m * m) := Nat.le_mul_of_pos_left _ hr
    have hqm1 : q * m ≤ r * (m * m) := (Nat.mul_le_mul_right m hqm).trans hrm
    have hqm2 : q * (m + 1) ≤ r * (m * (m + 1)) :=
      (Nat.mul_le_mul_right (m + 1) hqm).trans (Nat.le_mul_of_pos_left _ hr)
    have h2m : r * (m * (m + 1)) ≤ r * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left r (by nlinarith)
    have hmm : r * (m * m) ≤ r * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left r (by nlinarith)
    have hrass : r * m * m = r * (m * m) := Nat.mul_assoc r m m
    nlinarith
  have h6 : 2 * d * r + d ≤ 3 * d * r * (m + 1) ^ 2 := by
    have : 2 * d * r + d ≤ 3 * d * r := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_right _ h4)
  nlinarith

/-! ### Soundness and completeness of `packedCNF` -/

/-- **Core correctness of `packedCNF`** when `d ≥ 3`, `1 ≤ q ≤ m`, `l.length ≤ r ^ d`, and every
entry of `l` has `m` distinct vertices and target `q`. -/
theorem packedCNF_satisfiable_iff {l : List IndependentSetInstance} {d q r m : ℕ}
    (hl : l ≠ []) (hd : 3 ≤ d) (hq : 1 ≤ q) (hqm : q ≤ m) (hr : 1 ≤ r) (hLr : l.length ≤ r ^ d)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q) :
    (packedCNF l d q r m).Satisfiable ↔ ∃ x ∈ l, x ∈ IndependentSet := by
  have hm : 1 ≤ m := le_trans hq hqm
  have hx₀_mem : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have hgetD_mem (idx : ℕ) : l.getD idx (l.headD default) ∈ l := by
    by_cases hlt : idx < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact hx₀_mem
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [packedCNF, CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨⟨⟨⟨hY, hS⟩, hPack⟩, hRoute⟩, hVer⟩ := hσ
    -- 1. Extract selected prefix tuple `J' ∈ tuplesBelow r (d - 1)`.
    have hexY : ∀ p < d - 1, ∃ i < r, σ (varY r p i) = true := fun p hp => by
      rw [CNF.eval_eq_true_iff] at hY
      refine atLeastOneClauses_sound
        ((CNF.eval_eq_true_iff σ (atLeastOneClauses (varY r p) (varTY d r p) r)).2
          fun cl hcl => hY cl ?_)
      simp only [selectorYClauses, List.mem_flatMap, List.mem_range]
      exact ⟨p, hp, hcl⟩
    choose ySel hyLt hyTrue using fun p : Fin (d - 1) => hexY p.1 p.2
    let J' : List ℕ := List.ofFn ySel
    have hJ'mem : J' ∈ tuplesBelow r (d - 1) := (mem_tuplesBelow_iff r (d - 1) J').2
      ⟨List.length_ofFn, fun i hi => by
        obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hi
        exact hyLt p⟩
    obtain ⟨idx', hidx'_lt, hidx'_eq⟩ := List.mem_iff_getElem.1 hJ'mem
    have hJ'zip : (J', idx') ∈ (tuplesBelow r (d - 1)).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hidx'_lt, hidx'_eq]
    -- 2. Extract selected final coordinate `j0 < r`.
    obtain ⟨j0, hj0_lt, hj0_true⟩ := atLeastOneClauses_sound hS
    -- 3. Selected instance `x := l.getD (idx' * r + j0) x₀`.
    let x := l.getD (idx' * r + j0) (l.headD default)
    have hxmem : x ∈ l := hgetD_mem (idx' * r + j0)
    obtain ⟨hxm, hxq⟩ := heq x hxmem
    -- 4. Packing clauses force `σ (varXCopy j0 u v) = adj_x(u, v)`.
    have hXCopy : ∀ u < m, ∀ v < m,
        σ (varXCopy d r m j0 u v) =
          x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0) := by
      intro u hu v hv
      rw [CNF.eval_eq_true_iff] at hPack
      have hcl := hPack
        ((J'.zipIdx.map fun ip => (varY r ip.2 ip.1, false)) ++
          [(varXCopy d r m j0 u v, x.graph.adjBool
            (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0))])
        (by
          simp only [packingClauses, List.mem_flatMap, List.mem_map]
          exact ⟨(J', idx'), hJ'zip, (j0, (u, v)), mem_gridTriples_iff.2 ⟨hj0_lt, hu, hv⟩, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨lit, hlit, hval⟩ := hcl
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hlit
      rcases hlit with ⟨⟨i, p⟩, hip, rfl⟩ | rfl
      · have hp : p < d - 1 := by
          have := List.mem_zipIdx hip
          simp only [J', List.length_ofFn] at this
          omega
        have hi_eq : i = ySel ⟨p, hp⟩ := by
          have hge := List.mem_zipIdx_iff_getElem?.1 hip
          simp only [J', List.getElem?_ofFn, hp, ↓reduceDIte, Option.some.injEq] at hge
          exact hge.symm
        rw [hi_eq, hyTrue ⟨p, hp⟩] at hval
        exact Bool.noConfusion hval
      · exact hval
    -- 5. Routing clauses force `σ (varX u v) = σ (varXCopy j0 u v)`.
    have hX : ∀ u < m, ∀ v < m,
        σ (varX d r m u v) =
          x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0) := by
      intro u hu v hv
      rw [CNF.eval_eq_true_iff] at hRoute
      have h1 := hRoute
        [(varS d r j0, false), (varX d r m u v, false), (varXCopy d r m j0 u v, true)]
        (by
          simp only [routingClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨(j0, (u, v)), mem_gridTriples_iff.2 ⟨hj0_lt, hu, hv⟩, Or.inl rfl⟩)
      have h2 := hRoute
        [(varS d r j0, false), (varX d r m u v, true), (varXCopy d r m j0 u v, false)]
        (by
          simp only [routingClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨(j0, (u, v)), mem_gridTriples_iff.2 ⟨hj0_lt, hu, hv⟩, Or.inr rfl⟩)
      rw [Clause.eval_eq_true_iff] at h1 h2
      have hEq : σ (varX d r m u v) = σ (varXCopy d r m j0 u v) := by
        cases hx1 : σ (varX d r m u v) <;> cases hx2 : σ (varXCopy d r m j0 u v)
        · rfl
        · exfalso
          rcases h2 with ⟨lit, hlit, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl <;> simp_all
        · exfalso
          rcases h1 with ⟨lit, hlit, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl <;> simp_all
        · rfl
      rw [hEq, hXCopy u hu v hv]
    -- 6. Verifier clauses yield an independent set of size `q` in `x`.
    simp only [verifierClauses, CNF.eval_append, Bool.and_eq_true] at hVer
    obtain ⟨⟨hVAt, hVDist⟩, hVInd⟩ := hVer
    have hexP : ∀ a < q, ∃ u < m, σ (varP d r m a u) = true := fun a ha => by
      rw [CNF.eval_eq_true_iff] at hVAt
      refine atLeastOneClauses_sound
        ((CNF.eval_eq_true_iff σ (atLeastOneClauses (varP d r m a) (varTP d q r m a) m)).2
          fun cl hcl => hVAt cl ?_)
      simp only [List.mem_flatMap, List.mem_range]
      exact ⟨a, ha, hcl⟩
    choose uSel huLt huTrue using fun a : Fin q => hexP a.1 a.2
    refine ⟨x, hxmem, (mem_IndependentSet_iff_exists_fin x).2 ?_⟩
    refine ⟨fun a => uSel ⟨a.1, hxq ▸ a.2⟩, fun a => by rw [hxm]; exact huLt _,
      fun a b hab => ?_, fun a b hab => ?_⟩
    · by_contra hne
      have hab' : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
      rw [CNF.eval_eq_true_iff] at hVDist
      have hcl := hVDist
        [(varP d r m a.1 (uSel ⟨a.1, hxq ▸ a.2⟩), false),
         (varP d r m b.1 (uSel ⟨a.1, hxq ▸ a.2⟩), false)]
        (by
          simp only [List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨(a.1, b.1), mem_distinctPairs_iff.2 ⟨hxq ▸ a.2, hxq ▸ b.2, hab'⟩,
            uSel ⟨a.1, hxq ▸ a.2⟩, huLt _, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      rcases hcl with ⟨lit, hlit, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · rw [huTrue ⟨a.1, hxq ▸ a.2⟩] at hval; exact Bool.noConfusion hval
      · dsimp only at hab
        rw [hab, huTrue ⟨b.1, hxq ▸ b.2⟩] at hval
        exact Bool.noConfusion hval
    · have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rw [CNF.eval_eq_true_iff] at hVInd
      have hcl := hVInd
        [(varP d r m a.1 (uSel ⟨a.1, hxq ▸ a.2⟩), false),
         (varP d r m b.1 (uSel ⟨b.1, hxq ▸ b.2⟩), false),
         (varX d r m (uSel ⟨a.1, hxq ▸ a.2⟩) (uSel ⟨b.1, hxq ▸ b.2⟩), false)]
        (by
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨(a.1, b.1), mem_distinctPairs_iff.2 ⟨hxq ▸ a.2, hxq ▸ b.2, hab'⟩,
            (uSel ⟨a.1, hxq ▸ a.2⟩, uSel ⟨b.1, hxq ▸ b.2⟩),
            mem_pairsBelow_iff.2 ⟨huLt _, huLt _⟩, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      rcases hcl with ⟨lit, hlit, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · rw [huTrue ⟨a.1, hxq ▸ a.2⟩] at hval; exact Bool.noConfusion hval
      · rw [huTrue ⟨b.1, hxq ▸ b.2⟩] at hval; exact Bool.noConfusion hval
      · rw [hX _ (huLt _) _ (huLt _)] at hval
        exact hval
  · -- Completeness
    rintro ⟨x, hxl, hxInd⟩
    obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.1 hxl
    have hpow : r ^ d = r ^ (d - 1) * r := by
      have : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [this, pow_succ]
    have hpos_lt' : pos < r ^ (d - 1) * r := by omega
    let idx0 := pos / r
    let j0 := pos % r
    have hidx0_lt : idx0 < r ^ (d - 1) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj0_lt : j0 < r := Nat.mod_lt pos (by omega)
    have hpos_decomp : idx0 * r + j0 = pos := by
      rw [mul_comm idx0 r]; exact Nat.div_add_mod pos r
    have hxget : l.getD (idx0 * r + j0) (l.headD default) = x := by
      rw [hpos_decomp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_lt,
        Option.getD_some, hpos_eq]
    have hlenT : (tuplesBelow r (d - 1)).length = r ^ (d - 1) := length_tuplesBelow r (d - 1)
    let J0 : List ℕ := (tuplesBelow r (d - 1))[idx0]'(by omega)
    have hJ0_mem : J0 ∈ tuplesBelow r (d - 1) := List.getElem_mem (by omega)
    obtain ⟨hJ0_len, hJ0_lt⟩ := (mem_tuplesBelow_iff r (d - 1) J0).1 hJ0_mem
    have hJ0_get_lt (p : ℕ) (hp : p < d - 1) : J0.getD p 0 < r := by
      have hp' : p < J0.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some]
      exact hJ0_lt _ (List.getElem_mem hp')
    obtain ⟨hxm, hxq⟩ := heq x hxl
    obtain ⟨f, hflt, hfinj, hnonadj⟩ := (mem_IndependentSet_iff_exists_fin x).1 hxInd
    let u0 : Fin q → ℕ := fun a => f ⟨a.1, hxq.symm ▸ a.2⟩
    have hu0_lt (a : Fin q) : u0 a < m := hxm ▸ hflt _
    have hu0_inj : Function.Injective u0 := fun a b hab =>
      Fin.ext (congrArg (fun z : Fin x.m => z.1) (hfinj hab))
    -- Define the satisfying assignment `σ` piecewise across the 8 contiguous variable ranges.
    let σ : ℕ → Bool := fun w =>
      if w < off1 d r then
        decide (w % r = J0.getD (w / r) 0)
      else if w < off2 d r then
        let w' := w - off1 d r
        decide (J0.getD (w' / (r + 1)) 0 < w' % (r + 1))
      else if w < off2 d r + r then
        decide (w - off2 d r = j0)
      else if w < off3 d r then
        decide (j0 < w - (off2 d r + r))
      else if w < off4 d r m then
        let w' := w - off3 d r
        let jm := w' / m
        let xj := l.getD (idx0 * r + jm / m) (l.headD default)
        xj.graph.adjBool
          (xj.graph.distinctVertices.getD (jm % m) 0)
          (xj.graph.distinctVertices.getD (w' % m) 0)
      else if w < off5 d r m then
        let w' := w - off4 d r m
        x.graph.adjBool
          (x.graph.distinctVertices.getD (w' / m) 0)
          (x.graph.distinctVertices.getD (w' % m) 0)
      else if w < off6 d q r m then
        let w' := w - off5 d r m
        if ha : w' / m < q then decide (w' % m = u0 ⟨w' / m, ha⟩) else false
      else
        let w' := w - off6 d q r m
        if ha : w' / (m + 1) < q then decide (u0 ⟨w' / (m + 1), ha⟩ < w' % (m + 1)) else false
    have ho12 : off1 d r ≤ off2 d r := by unfold off2; omega
    have ho23 : off2 d r + r ≤ off3 d r := by unfold off3; omega
    have ho34 : off3 d r ≤ off4 d r m := by unfold off4; omega
    have ho45 : off4 d r m ≤ off5 d r m := by unfold off5; omega
    have ho56 : off5 d r m ≤ off6 d q r m := by unfold off6; omega
    have ho6t : off6 d q r m ≤ totalVars d q r m := by unfold totalVars; omega
    -- Evaluation lemmas for `σ` on each variable block.
    have hσY {p i : ℕ} (hp : p < d - 1) (hi : i < r) :
        σ (varY r p i) = decide (i = J0.getD p 0) := by
      have hlt := varY_lt d r hp hi
      simp only [σ, hlt, ↓reduceIte]
      unfold varY
      have hd1 : (p * r + i) / r = p := by
        rw [mul_comm p r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
      have hm1 : (p * r + i) % r = i := by
        rw [mul_comm p r, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      rw [hd1, hm1]
    have hσTY {p i : ℕ} (hp : p < d - 1) (hi : i ≤ r) :
        σ (varTY d r p i) = decide (J0.getD p 0 < i) := by
      obtain ⟨hge, hlt⟩ := varTY_bounds d r hp hi
      have h1 : ¬ varTY d r p i < off1 d r := by omega
      simp only [σ, h1, hlt, ↓reduceIte]
      have hsub : varTY d r p i - off1 d r = p * (r + 1) + i := by unfold varTY; omega
      rw [hsub]
      have hd1 : (p * (r + 1) + i) / (r + 1) = p := by
        rw [mul_comm p (r + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hm1 : (p * (r + 1) + i) % (r + 1) = i := by
        rw [mul_comm p (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hd1, hm1]
    have hσS {j : ℕ} (hj : j < r) : σ (varS d r j) = decide (j = j0) := by
      obtain ⟨hge, hlt⟩ := varS_bounds d r hj
      have h1 : ¬ varS d r j < off1 d r := by omega
      have h2 : ¬ varS d r j < off2 d r := by omega
      simp only [σ, h1, h2, hlt, ↓reduceIte]
      have hsub : varS d r j - off2 d r = j := by unfold varS; omega
      rw [hsub]
    have hσTS {j : ℕ} (hj : j ≤ r) : σ (varTS d r j) = decide (j0 < j) := by
      obtain ⟨hge, hlt⟩ := varTS_bounds d r hj
      have h1 : ¬ varTS d r j < off1 d r := by omega
      have h2 : ¬ varTS d r j < off2 d r := by omega
      have h3 : ¬ varTS d r j < off2 d r + r := by omega
      simp only [σ, h1, h2, h3, hlt, ↓reduceIte]
      have hsub : varTS d r j - (off2 d r + r) = j := by unfold varTS; omega
      rw [hsub]
    have hσXCopy {j u v : ℕ} (hj : j < r) (hu : u < m) (hv : v < m) :
        σ (varXCopy d r m j u v) =
          let xj := l.getD (idx0 * r + j) (l.headD default)
          xj.graph.adjBool (xj.graph.distinctVertices.getD u 0)
            (xj.graph.distinctVertices.getD v 0) := by
      obtain ⟨hge, hlt⟩ := varXCopy_bounds d r m hj hu hv
      have h1 : ¬ varXCopy d r m j u v < off1 d r := by omega
      have h2 : ¬ varXCopy d r m j u v < off2 d r := by omega
      have h3 : ¬ varXCopy d r m j u v < off2 d r + r := by omega
      have h4 : ¬ varXCopy d r m j u v < off3 d r := by omega
      simp only [σ, h1, h2, h3, h4, hlt, ↓reduceIte]
      have hsub : varXCopy d r m j u v - off3 d r = (j * m + u) * m + v := by
        unfold varXCopy; omega
      rw [hsub]
      have hd1 : ((j * m + u) * m + v) / m = j * m + u := by
        rw [mul_comm (j * m + u) m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
      have hm1 : ((j * m + u) * m + v) % m = v := by
        rw [mul_comm (j * m + u) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      have hd2 : (j * m + u) / m = j := by
        rw [mul_comm j m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
      have hm2 : (j * m + u) % m = u := by
        rw [mul_comm j m, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      rw [hd1, hm1, hd2, hm2]
    have hσX {u v : ℕ} (hu : u < m) (hv : v < m) :
        σ (varX d r m u v) =
          x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0) := by
      obtain ⟨hge, hlt⟩ := varX_bounds d r m hu hv
      have h1 : ¬ varX d r m u v < off1 d r := by omega
      have h2 : ¬ varX d r m u v < off2 d r := by omega
      have h3 : ¬ varX d r m u v < off2 d r + r := by omega
      have h4 : ¬ varX d r m u v < off3 d r := by omega
      have h5 : ¬ varX d r m u v < off4 d r m := by omega
      simp only [σ, h1, h2, h3, h4, h5, hlt, ↓reduceIte]
      have hsub : varX d r m u v - off4 d r m = u * m + v := by unfold varX; omega
      rw [hsub]
      have hd1 : (u * m + v) / m = u := by
        rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
      have hm1 : (u * m + v) % m = v := by
        rw [mul_comm u m, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      rw [hd1, hm1]
    have hσP {a u : ℕ} (ha : a < q) (hu : u < m) :
        σ (varP d r m a u) = decide (u = u0 ⟨a, ha⟩) := by
      obtain ⟨hge, hlt⟩ := varP_bounds d q r m ha hu
      have h1 : ¬ varP d r m a u < off1 d r := by omega
      have h2 : ¬ varP d r m a u < off2 d r := by omega
      have h3 : ¬ varP d r m a u < off2 d r + r := by omega
      have h4 : ¬ varP d r m a u < off3 d r := by omega
      have h5 : ¬ varP d r m a u < off4 d r m := by omega
      have h6 : ¬ varP d r m a u < off5 d r m := by omega
      simp only [σ, h1, h2, h3, h4, h5, h6, hlt, ↓reduceIte]
      have hsub : varP d r m a u - off5 d r m = a * m + u := by unfold varP; omega
      rw [hsub]
      have hd1 : (a * m + u) / m = a := by
        rw [mul_comm a m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
      have hm1 : (a * m + u) % m = u := by
        rw [mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      simp [hd1, hm1, ha]
    have hσTP {a u : ℕ} (ha : a < q) (hu : u ≤ m) :
        σ (varTP d q r m a u) = decide (u0 ⟨a, ha⟩ < u) := by
      obtain ⟨hge, hlt⟩ := varTP_bounds d q r m ha hu
      have h1 : ¬ varTP d q r m a u < off1 d r := by omega
      have h2 : ¬ varTP d q r m a u < off2 d r := by omega
      have h3 : ¬ varTP d q r m a u < off2 d r + r := by omega
      have h4 : ¬ varTP d q r m a u < off3 d r := by omega
      have h5 : ¬ varTP d q r m a u < off4 d r m := by omega
      have h6 : ¬ varTP d q r m a u < off5 d r m := by omega
      have h7 : ¬ varTP d q r m a u < off6 d q r m := by omega
      simp only [σ, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      have hsub : varTP d q r m a u - off6 d q r m = a * (m + 1) + u := by unfold varTP; omega
      rw [hsub]
      have hd1 : (a * (m + 1) + u) / (m + 1) = a := by
        rw [mul_comm a (m + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hm1 : (a * (m + 1) + u) % (m + 1) = u := by
        rw [mul_comm a (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp [hd1, hm1, ha]
    refine ⟨σ, ?_⟩
    simp only [packedCNF, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- (C1) selectorYClauses
      rw [CNF.eval_eq_true_iff]
      intro cl hcl
      simp only [selectorYClauses, List.mem_flatMap, List.mem_range] at hcl
      obtain ⟨p, hp, hclp⟩ := hcl
      exact (CNF.eval_eq_true_iff σ _).1
        (atLeastOneClauses_complete (hJ0_get_lt p hp)
          (by rw [hσY hp (hJ0_get_lt p hp)]; simp)
          (fun k hk => hσTY hp hk)) cl hclp
    · -- (C2) selectorSClauses
      exact atLeastOneClauses_complete hj0_lt (by rw [hσS hj0_lt]; simp) (fun k hk => hσTS hk)
    · -- (C3) packingClauses
      rw [CNF.eval_eq_true_iff]
      intro cl hcl
      simp only [packingClauses, List.mem_flatMap, List.mem_map] at hcl
      obtain ⟨⟨J', idx⟩, hJ', ⟨j, u, v⟩, hg, rfl⟩ := hcl
      obtain ⟨hj, hu, hv⟩ := mem_gridTriples_iff.1 hg
      have hJ'_get := List.mem_zipIdx_iff_getElem?.1 hJ'
      have hJ'_mem : J' ∈ tuplesBelow r (d - 1) := List.mem_of_getElem? hJ'_get
      obtain ⟨hJ'_len, hJ'_lt⟩ := (mem_tuplesBelow_iff r (d - 1) J').1 hJ'_mem
      rw [Clause.eval_eq_true_iff]
      by_cases hEqJ : J' = J0
      · have hidx_eq : idx = idx0 := by
          have hlt_idx : idx < (tuplesBelow r (d - 1)).length := by
            have := List.mem_zipIdx hJ'; omega
          have h1 : (tuplesBelow r (d - 1))[idx]'hlt_idx =
              (tuplesBelow r (d - 1))[idx0]'(by omega) := by
            have h2 := Option.some.inj ((List.getElem?_eq_getElem hlt_idx).symm.trans hJ'_get)
            exact h2.trans hEqJ
          exact (List.Nodup.getElem_inj_iff (nodup_tuplesBelow r (d - 1))).1 h1
        subst hidx_eq
        refine ⟨(varXCopy d r m j u v,
          (l.getD (idx0 * r + j) (l.headD default)).graph.adjBool
            ((l.getD (idx0 * r + j) (l.headD default)).graph.distinctVertices.getD u 0)
            ((l.getD (idx0 * r + j) (l.headD default)).graph.distinctVertices.getD v 0)),
          List.mem_append_right _ List.mem_cons_self, ?_⟩
        exact hσXCopy hj hu hv
      · have hexDiff : ∃ p < d - 1, J'.getD p 0 ≠ J0.getD p 0 := by
          by_contra hall
          push Not at hall
          apply hEqJ
          apply List.ext_getElem (by omega)
          intro p hp1 hp2
          have h1 := hall p (by omega)
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
            List.getElem?_eq_getElem hp2] using h1
        obtain ⟨p, hp, hdiff⟩ := hexDiff
        have hp' : p < J'.length := by omega
        let i := J'[p]'hp'
        have hi_lt : i < r := hJ'_lt i (List.getElem_mem hp')
        have hip : (i, p) ∈ J'.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hp', i]
        have hi_ne : i ≠ J0.getD p 0 := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', i] using hdiff
        refine ⟨(varY r p i, false),
          List.mem_append_left _ (List.mem_map.2 ⟨(i, p), hip, rfl⟩), ?_⟩
        rw [hσY hp hi_lt]
        simp only [decide_eq_false_iff_not]
        exact hi_ne
    · -- (C4) routingClauses
      rw [CNF.eval_eq_true_iff]
      intro cl hcl
      simp only [routingClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcl
      obtain ⟨⟨j, u, v⟩, hg, rfl | rfl⟩ := hcl
      · obtain ⟨hj, hu, hv⟩ := mem_gridTriples_iff.1 hg
        rw [Clause.eval_eq_true_iff]
        by_cases hjEq : j = j0
        · subst hjEq
          have hEqX : σ (varX d r m u v) = σ (varXCopy d r m j0 u v) := by
            rw [hσX hu hv, hσXCopy hj hu hv, hxget]
          cases hxval : σ (varX d r m u v)
          · exact ⟨(varX d r m u v, false), by simp, hxval⟩
          · exact ⟨(varXCopy d r m j0 u v, true), by simp, hEqX.symm.trans hxval⟩
        · exact ⟨(varS d r j, false), List.mem_cons_self, by rw [hσS hj]; simp [hjEq]⟩
      · obtain ⟨hj, hu, hv⟩ := mem_gridTriples_iff.1 hg
        rw [Clause.eval_eq_true_iff]
        by_cases hjEq : j = j0
        · subst hjEq
          have hEqX : σ (varX d r m u v) = σ (varXCopy d r m j0 u v) := by
            rw [hσX hu hv, hσXCopy hj hu hv, hxget]
          cases hxval : σ (varX d r m u v)
          · exact ⟨(varXCopy d r m j0 u v, false), by simp, hEqX.symm.trans hxval⟩
          · exact ⟨(varX d r m u v, true), by simp, hxval⟩
        · exact ⟨(varS d r j, false), List.mem_cons_self, by rw [hσS hj]; simp [hjEq]⟩
    · -- (C5) verifierClauses
      simp only [verifierClauses, CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [CNF.eval_eq_true_iff]
        intro cl hcl
        simp only [List.mem_flatMap, List.mem_range] at hcl
        obtain ⟨a, ha, hcla⟩ := hcl
        exact (CNF.eval_eq_true_iff σ _).1
          (atLeastOneClauses_complete (hu0_lt ⟨a, ha⟩)
            (by rw [hσP ha (hu0_lt ⟨a, ha⟩)]; simp)
            (fun k hk => hσTP ha hk)) cl hcla
      · rw [CNF.eval_eq_true_iff]
        intro cl hcl
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcl
        obtain ⟨⟨a, b⟩, hab, u, hu, rfl⟩ := hcl
        obtain ⟨ha, hb, hne⟩ := mem_distinctPairs_iff.1 hab
        rw [Clause.eval_eq_true_iff]
        by_cases huEq : u = u0 ⟨a, ha⟩
        · have huNe : u ≠ u0 ⟨b, hb⟩ := fun h =>
            hne (congrArg Fin.val (hu0_inj (huEq.symm.trans h)))
          exact ⟨(varP d r m b u, false), by simp, by rw [hσP hb hu]; simp [huNe]⟩
        · exact ⟨(varP d r m a u, false), List.mem_cons_self, by rw [hσP ha hu]; simp [huEq]⟩
      · rw [CNF.eval_eq_true_iff]
        intro cl hcl
        simp only [List.mem_flatMap, List.mem_map] at hcl
        obtain ⟨⟨a, b⟩, hab, ⟨u, v⟩, huv, rfl⟩ := hcl
        obtain ⟨ha, hb, hne⟩ := mem_distinctPairs_iff.1 hab
        obtain ⟨hu, hv⟩ := mem_pairsBelow_iff.1 huv
        rw [Clause.eval_eq_true_iff]
        by_cases huEq : u = u0 ⟨a, ha⟩
        · by_cases hvEq : v = u0 ⟨b, hb⟩
          · refine ⟨(varX d r m u v, false), by simp, ?_⟩
            rw [hσX hu hv, huEq, hvEq]
            exact hnonadj ⟨a, hxq.symm ▸ ha⟩ ⟨b, hxq.symm ▸ hb⟩
              (fun h => hne (congrArg (fun z : Fin x.m => z.1) h))
          · exact ⟨(varP d r m b v, false), by simp, by rw [hσP hb hv]; simp [hvEq]⟩
        · exact ⟨(varP d r m a u, false), List.mem_cons_self, by rw [hσP ha hu]; simp [huEq]⟩

end KSATPack

/-- **Degree-`d` OR-packing of `IndependentSet` into `KSAT d`.**
On a nonempty list of equivalent instances with common `(m, q)`:
- if `q = 0`, outputs the empty satisfiable formula `[]`;
- if `q > m`, outputs the unsatisfiable empty-clause formula `[[]]`;
- if `1 ≤ q ≤ m`, outputs `KSATPack.packedCNF l d q (ceilRoot d l.length) m`. -/
@[expose] def packKSAT (d : ℕ) (l : List IndependentSetInstance) : CNF ℕ :=
  let x₀ := l.headD default
  let m := x₀.graph.distinctVertices.length
  let q := indepSetCap x₀
  if q = 0 then []
  else if m < q then [[]]
  else KSATPack.packedCNF l d q (ceilRoot d l.length) m

/-- Correctness of `packKSAT d` on nonempty lists of `indepSetEquiv`-related instances (`d ≥ 3`). -/
theorem packKSAT_mem_iff {d : ℕ} (hd : 3 ≤ d) {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packKSAT d l ∈ KSAT d ↔ ∃ x ∈ l, x ∈ IndependentSet := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have hall : ∀ x ∈ l,
      x.graph.distinctVertices.length = (l.headD default).graph.distinctVertices.length ∧
        indepSetCap x = indepSetCap (l.headD default) := fun x hx =>
    indepSetEquiv_eq_true_iff.1 (hrel x hx _ hx₀)
  unfold packKSAT
  dsimp only
  split_ifs with hq0 hmq
  · refine ⟨fun _ => ⟨l.headD default, hx₀, ?_⟩, fun _ => ⟨by simp, ⟨fun _ => false, rfl⟩⟩⟩
    have hm0 : (l.headD default).m = 0 := by unfold indepSetCap at hq0; omega
    rw [mem_IndependentSet_iff]
    exact ⟨∅, by simp, ⟨fun _ hv => by simp at hv, by rw [hm0]; simp⟩⟩
  · refine ⟨fun h => ?_, fun ⟨x, hx, hxInd⟩ => ?_⟩
    · obtain ⟨_, ⟨σ, hσ⟩⟩ := h
      simp [CNF.eval] at hσ
    · obtain ⟨hxm, hxq⟩ := hall x hx
      have hgt : x.graph.distinctVertices.length < x.m := by
        unfold indepSetCap at hxq hmq; omega
      rw [mem_IndependentSet_iff] at hxInd
      obtain ⟨S, hSV, _, hcard⟩ := hxInd
      have hsub : S ⊆ x.graph.vertices.toFinset := fun v hv => List.mem_toFinset.2 (hSV v hv)
      have hle := Finset.card_le_card hsub
      rw [← Graph.length_distinctVertices, hcard] at hle
      omega
  · have hq1 : 1 ≤ indepSetCap (l.headD default) := by omega
    have hqm : indepSetCap (l.headD default) ≤ (l.headD default).graph.distinctVertices.length := by
      omega
    have hL1 : 1 ≤ l.length := List.length_pos_iff.2 hl
    have hr1 : 1 ≤ ceilRoot d l.length := ceilRoot_pos (by omega) hL1
    have hLr : l.length ≤ (ceilRoot d l.length) ^ d := le_ceilRoot_pow (by omega)
    have hwidth := KSATPack.packedCNF_width_le l hd (indepSetCap (l.headD default))
      (ceilRoot d l.length) (l.headD default).graph.distinctVertices.length
    have hsat := KSATPack.packedCNF_satisfiable_iff hl hd hq1 hqm hr1 hLr fun x hx => by
      obtain ⟨hxm, hxq⟩ := hall x hx
      refine ⟨hxm, ?_⟩
      have hxq' : min ((l.headD default).graph.distinctVertices.length + 1) x.m =
          indepSetCap (l.headD default) := by
        unfold indepSetCap at hxq; rwa [hxm] at hxq
      omega
    exact ⟨fun h => hsat.1 h.2, fun h => ⟨hwidth, hsat.2 h⟩⟩

/-- Variable-count bound for `packKSAT d` (`d ≥ 3`). -/
theorem packKSAT_numVars_le {d : ℕ} (hd : 3 ≤ d) (l : List IndependentSetInstance) :
    (packKSAT d l).numVars ≤
      (3 * d + 4) * ceilRoot d l.length *
        ((l.headD default).graph.distinctVertices.length + 1) ^ 2 := by
  unfold packKSAT
  dsimp only
  split_ifs with hq0 hmq
  · have : CNF.numVars ([] : CNF ℕ) = 0 := by simp [CNF.numVars, CNF.vars]
    simp only [this, Nat.zero_le]
  · have : CNF.numVars ([[]] : CNF ℕ) = 0 := by simp [CNF.numVars, CNF.vars]
    simp only [this, Nat.zero_le]
  · by_cases hL : l = []
    · subst hL
      have hq0' : indepSetCap ([].headD default) = 0 := by decide
      exact absurd hq0' hq0
    · have hr1 : 1 ≤ ceilRoot d l.length := ceilRoot_pos (by omega) (List.length_pos_iff.2 hL)
      have hqm : indepSetCap (l.headD default) ≤ (l.headD default).graph.distinctVertices.length :=
        by omega
      exact (KSATPack.packedCNF_numVars_le l d _ _ _).trans (KSATPack.totalVars_le hd hqm hr1)

/-! ### Polynomial-time computability of `packKSAT d` -/

section PolyTime

private abbrev encLit : Literal ℕ ↪ List Bool := encPair encNat encBool
private abbrev encClause : Clause ℕ ↪ List Bool := encList encLit
private abbrev encCNFList : CNF ℕ ↪ List Bool := encList encClause

private theorem computableInPolyTime_atLeastOneClauses {γ : Type} {enc : γ ↪ List Bool}
    {v c : γ → ℕ → ℕ} {len : γ → ℕ}
    (hv : ComputableInPolyTime (fun p : γ × ℕ => v p.1 p.2) (encPair enc encUnary) encUnary)
    (hc : ComputableInPolyTime (fun p : γ × ℕ => c p.1 p.2) (encPair enc encUnary) encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x => KSATPack.atLeastOneClauses (v x) (c x) (len x))
      enc encCNFList := by
  unfold KSATPack.atLeastOneClauses
  have hc0 : ComputableInPolyTime (fun x => c x 0) enc encNat :=
    unary_to_binary.comp (hc.comp (id'.prod (const 0)))
  have hclen : ComputableInPolyTime (fun x => c x (len x)) enc encNat :=
    unary_to_binary.comp (hc.comp (id'.prod hlen))
  have hhead1 : ComputableInPolyTime (fun x => [(c x 0, false)]) enc encClause :=
    (hc0.prod (const false)).cons' (const [])
  have hhead2 : ComputableInPolyTime (fun x => [(c x (len x), true)]) enc encClause :=
    (hclen.prod (const true)).cons' (const [])
  have hhead : ComputableInPolyTime (fun x => [[(c x 0, false)], [(c x (len x), true)]])
      enc encCNFList :=
    hhead1.cons' (hhead2.cons' (const []))
  have hbody : ComputableInPolyTime
      (fun x => (List.range (len x)).map fun i =>
        [(c x (i + 1), false), (c x i, true), (v x i, true)]) enc encCNFList := by
    refine mapWithInput (range.comp hlen) ?_
    have hc1 : ComputableInPolyTime (fun p : γ × ℕ => c p.1 (p.2 + 1))
        (encPair enc encUnary) encNat :=
      unary_to_binary.comp (hc.comp ((fst enc encUnary).prod
        (unary_add.comp ((snd enc encUnary).prod (const 1)))))
    have hc2 : ComputableInPolyTime (fun p : γ × ℕ => c p.1 p.2) (encPair enc encUnary) encNat :=
      unary_to_binary.comp hc
    have hv1 : ComputableInPolyTime (fun p : γ × ℕ => v p.1 p.2) (encPair enc encUnary) encNat :=
      unary_to_binary.comp hv
    exact (hc1.prod (const false)).cons'
      ((hc2.prod (const true)).cons' ((hv1.prod (const true)).cons' (const [])))
  exact hhead.listAppend' hbody

private theorem computableInPolyTime_gridTriples :
    ComputableInPolyTime (fun p : ℕ × ℕ => KSATPack.gridTriples p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encUnary (encPair encUnary encUnary))) := by
  let encIn := encPair encUnary encUnary
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  unfold KSATPack.gridTriples
  refine flatMapWithInput (range.comp (fst encUnary encUnary)) ?_
  refine flatMapWithInput (range.comp ((snd encUnary encUnary).comp (fst encIn encUnary))) ?_
  refine mapWithInput (range.comp ((snd encUnary encUnary).comp
    ((fst encIn encUnary).comp (fst enc1 encUnary)))) ?_
  exact ((snd encIn encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))).prod
    (((snd enc1 encUnary).comp (fst enc2 encUnary)).prod (snd enc2 encUnary))

private theorem computableInPolyTime_distinctPairs :
    ComputableInPolyTime KSATPack.distinctPairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold KSATPack.distinctPairs
  refine flatMapWithInput range ?_
  have hflt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).filter fun b => decide (p.2 ≠ b))
      (encPair encUnary encUnary) (encList encUnary) := by
    refine filterWithInput (range.comp (fst encUnary encUnary)) ?_
    exact ComputableInPolyTime.of_enc_eq
      (ite' (decide_eq' ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
        (snd (encPair encUnary encUnary) encUnary)) (const false) (const true))
      (fun s => congrArg encBool (by by_cases h : s.1.2 = s.2 <;> simp [h]))
  refine mapWithInput hflt ?_
  exact ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)).prod
    (snd (encPair encUnary encUnary) encUnary)

private theorem computableInPolyTime_pairsBelow :
    ComputableInPolyTime KSATPack.pairsBelow encUnary (encList (encPair encUnary encUnary)) := by
  unfold KSATPack.pairsBelow
  refine flatMapWithInput range ?_
  refine mapWithInput (range.comp (fst encUnary encUnary)) ?_
  exact ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)).prod
    (snd (encPair encUnary encUnary) encUnary)

private theorem computableInPolyTime_selectorYClauses (d : ℕ) :
    ComputableInPolyTime (KSATPack.selectorYClauses d) encUnary encCNFList := by
  unfold KSATPack.selectorYClauses
  refine flatMapWithInput
    (const (encIn := encUnary) (encOut := encList encUnary) (List.range (d - 1))) ?_
  let encRP := encPair encUnary encUnary
  refine computableInPolyTime_atLeastOneClauses (enc := encRP)
    (v := fun rp i => KSATPack.varY rp.1 rp.2 i)
    (c := fun rp i => KSATPack.varTY d rp.1 rp.2 i)
    (len := fun rp => rp.1) ?_ ?_ (fst encUnary encUnary)
  · exact unary_add.comp ((unary_mul.comp
      (((snd encUnary encUnary).comp (fst encRP encUnary)).prod
        ((fst encUnary encUnary).comp (fst encRP encUnary)))).prod (snd encRP encUnary))
  · have hr := (fst encUnary encUnary).comp (fst encRP encUnary)
    have hp := (snd encUnary encUnary).comp (fst encRP encUnary)
    have hi := snd encRP encUnary
    have hoff1 := unary_mul.comp ((const (d - 1)).prod hr)
    exact unary_add.comp ((unary_add.comp (hoff1.prod
      (unary_mul.comp (hp.prod (unary_add.comp (hr.prod (const 1))))))).prod hi)

private theorem computableInPolyTime_selectorSClauses (d : ℕ) :
    ComputableInPolyTime (KSATPack.selectorSClauses d) encUnary encCNFList := by
  unfold KSATPack.selectorSClauses
  refine computableInPolyTime_atLeastOneClauses (enc := encUnary)
    (v := fun r j => KSATPack.varS d r j)
    (c := fun r j => KSATPack.varTS d r j)
    (len := id) ?_ ?_ id'
  · have hr := fst encUnary encUnary
    have hj := snd encUnary encUnary
    have hoff2 := unary_add.comp
      ((unary_mul.comp ((const (d - 1)).prod hr)).prod
        (unary_mul.comp ((const (d - 1)).prod (unary_add.comp (hr.prod (const 1))))))
    exact unary_add.comp (hoff2.prod hj)
  · have hr := fst encUnary encUnary
    have hj := snd encUnary encUnary
    have hoff2 := unary_add.comp
      ((unary_mul.comp ((const (d - 1)).prod hr)).prod
        (unary_mul.comp ((const (d - 1)).prod (unary_add.comp (hr.prod (const 1))))))
    exact unary_add.comp ((unary_add.comp (hoff2.prod hr)).prod hj)

private theorem computableInPolyTime_packingClauses (d : ℕ) :
    ComputableInPolyTime
      (fun p : List IndependentSetInstance × (ℕ × ℕ) =>
        KSATPack.packingClauses p.1 d p.2.1 p.2.2)
      (encPair (encList encIndependentSetInstance) (encPair encUnary encUnary)) encCNFList := by
  let encL := encList encIndependentSetInstance
  let encRM := encPair encUnary encUnary
  let encIn := encPair encL encRM
  let encJP := encPair (encList encUnary) encUnary
  let encG := encPair encUnary (encPair encUnary encUnary)
  unfold KSATPack.packingClauses
  have hzip : ComputableInPolyTime
      (fun p : List IndependentSetInstance × (ℕ × ℕ) =>
        (KSATPack.tuplesBelow p.2.1 (d - 1)).zipIdx) encIn (encList encJP) :=
    (zipIdx (encList encUnary)).comp
      ((KSATPack.computableInPolyTime_tuplesBelow (d - 1)).comp
        ((fst encUnary encUnary).comp (snd encL encRM)))
  refine flatMapWithInput hzip ?_
  have hgrid : ComputableInPolyTime
      (fun q : (List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ) =>
        KSATPack.gridTriples q.1.2.1 q.1.2.2) (encPair encIn encJP) (encList encG) :=
    computableInPolyTime_gridTriples.comp ((snd encL encRM).comp (fst encIn encJP))
  refine mapWithInput hgrid ?_
  let encS := encPair (encPair encIn encJP) encG
  have hl : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.1)
      encS encL := (fst encL encRM).comp ((fst encIn encJP).comp (fst (encPair encIn encJP) encG))
  have hr : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.2.1)
      encS encUnary :=
    (fst encUnary encUnary).comp ((snd encL encRM).comp
      ((fst encIn encJP).comp (fst (encPair encIn encJP) encG)))
  have hm : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.1.2.2)
      encS encUnary :=
    (snd encUnary encUnary).comp ((snd encL encRM).comp
      ((fst encIn encJP).comp (fst (encPair encIn encJP) encG)))
  have hJ : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.2.1)
      encS (encList encUnary) :=
    (fst (encList encUnary) encUnary).comp ((snd encIn encJP).comp (fst (encPair encIn encJP) encG))
  have hidx' : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.1.2.2)
      encS encUnary :=
    (snd (encList encUnary) encUnary).comp ((snd encIn encJP).comp (fst (encPair encIn encJP) encG))
  have hj : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2.1)
      encS encUnary :=
    (fst encUnary (encPair encUnary encUnary)).comp (snd (encPair encIn encJP) encG)
  have hu : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2.2.1)
      encS encUnary :=
    (fst encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd (encPair encIn encJP) encG))
  have hv : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) => s.2.2.2)
      encS encUnary :=
    (snd encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd (encPair encIn encJP) encG))
  have hpos : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.2.2 * s.1.1.2.1 + s.2.1) encS encUnary :=
    unary_add.comp ((unary_mul.comp (hidx'.prod hr)).prod hj)
  have hx : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.1.1.getD (s.1.2.2 * s.1.1.2.1 + s.2.1) (s.1.1.1.headD default))
      encS encIndependentSetInstance := by
    have hget := listGetDWithInput hl hpos default
    have hlen := (length_list encIndependentSetInstance).comp hl
    have hhd := (headD (encA := encIndependentSetInstance) default).comp hl
    have heq :
        (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          s.1.1.1.getD (s.1.2.2 * s.1.1.2.1 + s.2.1) (s.1.1.1.headD default)) =
        fun s =>
          if decide (s.1.2.2 * s.1.1.2.1 + s.2.1 < s.1.1.1.length) then
            s.1.1.1.getD (s.1.2.2 * s.1.1.2.1 + s.2.1) default
          else s.1.1.1.headD default := by
      funext s
      split_ifs with h
      · rw [decide_eq_true_eq] at h
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      · rw [Bool.not_eq_true, decide_eq_false_iff_not, not_lt] at h
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    rw [heq]
    exact ite' (unary_lt' hpos hlen) hget hhd
  have hG := encIndependentSetInstance_graph_polyTime hx
  have hdV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hbit := Graph.computableInPolyTime_adjBool_comp hG
    (listGetDWithInput hdV hu 0) (listGetDWithInput hdV hv 0)
  have hprefix : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.2.1.zipIdx.map fun ip => (KSATPack.varY s.1.1.2.1 ip.2 ip.1, false))
      encS encClause := by
    refine mapWithInput ((zipIdx encUnary).comp hJ) ?_
    have hr' := hr.comp (fst encS (encPair encUnary encUnary))
    have hi' := (fst encUnary encUnary).comp (snd encS (encPair encUnary encUnary))
    have hp' := (snd encUnary encUnary).comp (snd encS (encPair encUnary encUnary))
    exact (unary_to_binary.comp (unary_add.comp ((unary_mul.comp (hp'.prod hr')).prod hi'))).prod
      (const false)
  have hoff3 : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        KSATPack.off3 d s.1.1.2.1) encS encUnary := by
    unfold KSATPack.off3 KSATPack.off2 KSATPack.off1
    exact unary_add.comp ((unary_add.comp ((unary_add.comp
      ((unary_mul.comp ((const (d - 1)).prod hr)).prod
        (unary_mul.comp ((const (d - 1)).prod (unary_add.comp (hr.prod (const 1))))))).prod
      (unary_mul.comp ((const 2).prod hr)))).prod (const 1))
  have hvarXC : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        KSATPack.varXCopy d s.1.1.2.1 s.1.1.2.2 s.2.1 s.2.2.1 s.2.2.2) encS encNat :=
    unary_to_binary.comp (unary_add.comp ((unary_add.comp (hoff3.prod
      (unary_mul.comp ((unary_add.comp ((unary_mul.comp (hj.prod hm)).prod hu)).prod hm)))).prod
      hv))
  have htail : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × (ℕ × ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        [(KSATPack.varXCopy d s.1.1.2.1 s.1.1.2.2 s.2.1 s.2.2.1 s.2.2.2,
          (s.1.1.1.getD (s.1.2.2 * s.1.1.2.1 + s.2.1) (s.1.1.1.headD default)).graph.adjBool
            ((s.1.1.1.getD (s.1.2.2 * s.1.1.2.1 + s.2.1)
              (s.1.1.1.headD default)).graph.distinctVertices.getD s.2.2.1 0)
            ((s.1.1.1.getD (s.1.2.2 * s.1.1.2.1 + s.2.1)
              (s.1.1.1.headD default)).graph.distinctVertices.getD s.2.2.2 0))])
      encS encClause :=
    (hvarXC.prod hbit).cons' (const [])
  exact hprefix.listAppend' htail

private theorem computableInPolyTime_routingClauses (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => KSATPack.routingClauses d p.1 p.2)
      (encPair encUnary encUnary) encCNFList := by
  let encIn := encPair encUnary encUnary
  let encG := encPair encUnary (encPair encUnary encUnary)
  unfold KSATPack.routingClauses
  refine flatMapWithInput computableInPolyTime_gridTriples ?_
  let encS := encPair encIn encG
  have hr : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => s.1.1) encS encUnary :=
    (fst encUnary encUnary).comp (fst encIn encG)
  have hm : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => s.1.2) encS encUnary :=
    (snd encUnary encUnary).comp (fst encIn encG)
  have hj : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => s.2.1) encS encUnary :=
    (fst encUnary (encPair encUnary encUnary)).comp (snd encIn encG)
  have hu : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => s.2.2.1) encS encUnary :=
    (fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp (snd encIn encG))
  have hv : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => s.2.2.2) encS encUnary :=
    (snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp (snd encIn encG))
  have hoff2 : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => KSATPack.off2 d s.1.1)
      encS encUnary := by
    unfold KSATPack.off2 KSATPack.off1
    exact unary_add.comp ((unary_mul.comp ((const (d - 1)).prod hr)).prod
      (unary_mul.comp ((const (d - 1)).prod (unary_add.comp (hr.prod (const 1))))))
  have hoff3 : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => KSATPack.off3 d s.1.1)
      encS encUnary :=
    unary_add.comp ((unary_add.comp (hoff2.prod (unary_mul.comp ((const 2).prod hr)))).prod
      (const 1))
  have hoff4 : ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => KSATPack.off4 d s.1.1 s.1.2)
      encS encUnary :=
    unary_add.comp (hoff3.prod (unary_mul.comp ((unary_mul.comp (hr.prod hm)).prod hm)))
  have hS : ComputableInPolyTime
      (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => KSATPack.varS d s.1.1 s.2.1) encS encNat :=
    unary_to_binary.comp (unary_add.comp (hoff2.prod hj))
  have hX : ComputableInPolyTime
      (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => KSATPack.varX d s.1.1 s.1.2 s.2.2.1 s.2.2.2)
      encS encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_add.comp (hoff4.prod (unary_mul.comp (hu.prod hm)))).prod hv))
  have hXC : ComputableInPolyTime
      (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => KSATPack.varXCopy d s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2)
      encS encNat :=
    unary_to_binary.comp (unary_add.comp ((unary_add.comp (hoff3.prod
      (unary_mul.comp ((unary_add.comp ((unary_mul.comp (hj.prod hm)).prod hu)).prod hm)))).prod
      hv))
  have hc1 : ComputableInPolyTime
      (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        [(KSATPack.varS d s.1.1 s.2.1, false), (KSATPack.varX d s.1.1 s.1.2 s.2.2.1 s.2.2.2, false),
          (KSATPack.varXCopy d s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2, true)]) encS encClause :=
    (hS.prod (const false)).cons'
      ((hX.prod (const false)).cons' ((hXC.prod (const true)).cons' (const [])))
  have hc2 : ComputableInPolyTime
      (fun s : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        [(KSATPack.varS d s.1.1 s.2.1, false), (KSATPack.varX d s.1.1 s.1.2 s.2.2.1 s.2.2.2, true),
          (KSATPack.varXCopy d s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2, false)]) encS encClause :=
    (hS.prod (const false)).cons'
      ((hX.prod (const true)).cons' ((hXC.prod (const false)).cons' (const [])))
  exact hc1.cons' (hc2.cons' (const []))

private theorem computableInPolyTime_verifierClauses (d : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => KSATPack.verifierClauses d p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encCNFList := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encUU := encPair encUnary encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encUnary).comp (fst encUU encUnary)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd encUnary encUnary).comp (fst encUU encUnary)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    snd encUU encUnary
  have hoff5_base : ∀ {γ : Type} {enc : γ ↪ List Bool} {rf mf : γ → ℕ},
      ComputableInPolyTime rf enc encUnary → ComputableInPolyTime mf enc encUnary →
      ComputableInPolyTime (fun x => KSATPack.off5 d (rf x) (mf x)) enc encUnary := by
    intro γ enc rf mf hrf hmf
    unfold KSATPack.off5 KSATPack.off4 KSATPack.off3 KSATPack.off2 KSATPack.off1
    have ho2 := unary_add.comp ((unary_mul.comp ((const (d - 1)).prod hrf)).prod
      (unary_mul.comp ((const (d - 1)).prod (unary_add.comp (hrf.prod (const 1))))))
    have ho3 := unary_add.comp
      ((unary_add.comp (ho2.prod (unary_mul.comp ((const 2).prod hrf)))).prod (const 1))
    have ho4 := unary_add.comp
      (ho3.prod (unary_mul.comp ((unary_mul.comp (hrf.prod hmf)).prod hmf)))
    exact unary_add.comp (ho4.prod (unary_mul.comp (hmf.prod hmf)))
  have hc1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (List.range p.1.1).flatMap fun a =>
        KSATPack.atLeastOneClauses (KSATPack.varP d p.1.2 p.2 a)
          (KSATPack.varTP d p.1.1 p.1.2 p.2 a) p.2) encIn encCNFList := by
    refine flatMapWithInput (range.comp hq) ?_
    let encQA := encPair encIn encUnary
    refine computableInPolyTime_atLeastOneClauses (enc := encQA)
      (v := fun qa u => KSATPack.varP d qa.1.1.2 qa.1.2 qa.2 u)
      (c := fun qa u => KSATPack.varTP d qa.1.1.1 qa.1.1.2 qa.1.2 qa.2 u)
      (len := fun qa => qa.1.2) ?_ ?_ (hm.comp (fst encIn encUnary))
    · have hr' := hr.comp ((fst encIn encUnary).comp (fst encQA encUnary))
      have hm' := hm.comp ((fst encIn encUnary).comp (fst encQA encUnary))
      have ha' := (snd encIn encUnary).comp (fst encQA encUnary)
      have hu' := snd encQA encUnary
      exact unary_add.comp ((unary_add.comp
        ((hoff5_base hr' hm').prod (unary_mul.comp (ha'.prod hm')))).prod hu')
    · have hq' := hq.comp ((fst encIn encUnary).comp (fst encQA encUnary))
      have hr' := hr.comp ((fst encIn encUnary).comp (fst encQA encUnary))
      have hm' := hm.comp ((fst encIn encUnary).comp (fst encQA encUnary))
      have ha' := (snd encIn encUnary).comp (fst encQA encUnary)
      have hu' := snd encQA encUnary
      have hoff6 := unary_add.comp ((hoff5_base hr' hm').prod (unary_mul.comp (hq'.prod hm')))
      exact unary_add.comp ((unary_add.comp
        (hoff6.prod (unary_mul.comp (ha'.prod (unary_add.comp (hm'.prod (const 1))))))).prod hu')
  have hc2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (KSATPack.distinctPairs p.1.1).flatMap fun ab =>
        (List.range p.2).map fun u =>
          [(KSATPack.varP d p.1.2 p.2 ab.1 u, false),
            (KSATPack.varP d p.1.2 p.2 ab.2 u, false)]) encIn encCNFList := by
    refine flatMapWithInput (computableInPolyTime_distinctPairs.comp hq) ?_
    refine mapWithInput (range.comp (hm.comp (fst encIn encUU))) ?_
    let encS := encPair (encPair encIn encUU) encUnary
    have hr' := hr.comp ((fst encIn encUU).comp (fst (encPair encIn encUU) encUnary))
    have hm' := hm.comp ((fst encIn encUU).comp (fst (encPair encIn encUU) encUnary))
    have ha' := (fst encUnary encUnary).comp
      ((snd encIn encUU).comp (fst (encPair encIn encUU) encUnary))
    have hb' := (snd encUnary encUnary).comp
      ((snd encIn encUU).comp (fst (encPair encIn encUU) encUnary))
    have hu' := snd (encPair encIn encUU) encUnary
    have ho5 := hoff5_base hr' hm'
    have hPa : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => KSATPack.varP d s.1.1.1.2 s.1.1.2 s.1.2.1 s.2)
        encS encNat :=
      unary_to_binary.comp
        (unary_add.comp ((unary_add.comp (ho5.prod (unary_mul.comp (ha'.prod hm')))).prod hu'))
    have hPb : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => KSATPack.varP d s.1.1.1.2 s.1.1.2 s.1.2.2 s.2)
        encS encNat :=
      unary_to_binary.comp
        (unary_add.comp ((unary_add.comp (ho5.prod (unary_mul.comp (hb'.prod hm')))).prod hu'))
    exact (hPa.prod (const false)).cons' ((hPb.prod (const false)).cons' (const []))
  have hc3 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (KSATPack.distinctPairs p.1.1).flatMap fun ab =>
        (KSATPack.pairsBelow p.2).map fun uv =>
          [(KSATPack.varP d p.1.2 p.2 ab.1 uv.1, false),
           (KSATPack.varP d p.1.2 p.2 ab.2 uv.2, false),
           (KSATPack.varX d p.1.2 p.2 uv.1 uv.2, false)]) encIn encCNFList := by
    refine flatMapWithInput (computableInPolyTime_distinctPairs.comp hq) ?_
    refine mapWithInput (computableInPolyTime_pairsBelow.comp (hm.comp (fst encIn encUU))) ?_
    let encS := encPair (encPair encIn encUU) encUU
    have hr' := hr.comp ((fst encIn encUU).comp (fst (encPair encIn encUU) encUU))
    have hm' := hm.comp ((fst encIn encUU).comp (fst (encPair encIn encUU) encUU))
    have ha' := (fst encUnary encUnary).comp
      ((snd encIn encUU).comp (fst (encPair encIn encUU) encUU))
    have hb' := (snd encUnary encUnary).comp
      ((snd encIn encUU).comp (fst (encPair encIn encUU) encUU))
    have hu' := (fst encUnary encUnary).comp (snd (encPair encIn encUU) encUU)
    have hv' := (snd encUnary encUnary).comp (snd (encPair encIn encUU) encUU)
    have ho5 := hoff5_base hr' hm'
    have ho4 : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => KSATPack.off4 d s.1.1.1.2 s.1.1.2)
        encS encUnary := by
      unfold KSATPack.off4 KSATPack.off3 KSATPack.off2 KSATPack.off1
      have ho2 := unary_add.comp ((unary_mul.comp ((const (d - 1)).prod hr')).prod
        (unary_mul.comp ((const (d - 1)).prod (unary_add.comp (hr'.prod (const 1))))))
      have ho3 := unary_add.comp
        ((unary_add.comp (ho2.prod (unary_mul.comp ((const 2).prod hr')))).prod (const 1))
      exact unary_add.comp (ho3.prod (unary_mul.comp ((unary_mul.comp (hr'.prod hm')).prod hm')))
    have hPa : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          KSATPack.varP d s.1.1.1.2 s.1.1.2 s.1.2.1 s.2.1) encS encNat :=
      unary_to_binary.comp
        (unary_add.comp ((unary_add.comp (ho5.prod (unary_mul.comp (ha'.prod hm')))).prod hu'))
    have hPb : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          KSATPack.varP d s.1.1.1.2 s.1.1.2 s.1.2.2 s.2.2) encS encNat :=
      unary_to_binary.comp
        (unary_add.comp ((unary_add.comp (ho5.prod (unary_mul.comp (hb'.prod hm')))).prod hv'))
    have hX : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          KSATPack.varX d s.1.1.1.2 s.1.1.2 s.2.1 s.2.2) encS encNat :=
      unary_to_binary.comp
        (unary_add.comp ((unary_add.comp (ho4.prod (unary_mul.comp (hu'.prod hm')))).prod hv'))
    exact (hPa.prod (const false)).cons'
      ((hPb.prod (const false)).cons' ((hX.prod (const false)).cons' (const [])))
  unfold KSATPack.verifierClauses
  exact (hc1.listAppend' hc2).listAppend' hc3

/-- `packKSAT d` is computable in polynomial time for every fixed width `d`. -/
theorem computableInPolyTime_packKSAT (d : ℕ) :
    ComputableInPolyTime (packKSAT d) (encList encIndependentSetInstance) encCNF := by
  let encL := encList encIndependentSetInstance
  have hx₀ : ComputableInPolyTime (fun l : List IndependentSetInstance => l.headD default)
      encL encIndependentSetInstance := headD (encA := encIndependentSetInstance) default
  have hm : ComputableInPolyTime
      (fun l : List IndependentSetInstance => (l.headD default).graph.distinctVertices.length)
      encL encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp
        (encIndependentSetInstance_graph_polyTime hx₀))
  have hq : ComputableInPolyTime
      (fun l : List IndependentSetInstance => indepSetCap (l.headD default)) encL encUnary :=
    computableInPolyTime_indepSetCap.comp hx₀
  have hr : ComputableInPolyTime
      (fun l : List IndependentSetInstance => ceilRoot d l.length) encL encUnary :=
    (computableInPolyTime_ceilRoot d).comp (length_list encIndependentSetInstance)
  have hc1 := (computableInPolyTime_selectorYClauses d).comp hr
  have hc2 := (computableInPolyTime_selectorSClauses d).comp hr
  have hc3 := (computableInPolyTime_packingClauses d).comp (id'.prod (hr.prod hm))
  have hc4 := (computableInPolyTime_routingClauses d).comp (hr.prod hm)
  have hc5 := (computableInPolyTime_verifierClauses d).comp ((hq.prod hr).prod hm)
  have hbody : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        KSATPack.packedCNF l d (indepSetCap (l.headD default)) (ceilRoot d l.length)
          (l.headD default).graph.distinctVertices.length) encL encCNFList := by
    unfold KSATPack.packedCNF
    exact (((hc1.listAppend' hc2).listAppend' hc3).listAppend' hc4).listAppend' hc5
  have heq : packKSAT d = fun l =>
      if decide (indepSetCap (l.headD default) = 0) then []
      else if decide
        ((l.headD default).graph.distinctVertices.length < indepSetCap (l.headD default))
        then [[]]
      else KSATPack.packedCNF l d (indepSetCap (l.headD default)) (ceilRoot d l.length)
        (l.headD default).graph.distinctVertices.length := by
    funext l
    simp only [packKSAT, decide_eq_true_eq]
  rw [heq]
  exact ComputableInPolyTime.of_enc_eq
    (ite' (decide_eq' hq (const 0)) (const (encOut := encCNFList) [])
      (ite' (unary_lt' hm hq) (const (encOut := encCNFList) [[]]) hbody))
    (fun _ => rfl)

end PolyTime

/-! ### Conditional `O(n ^ (d - ε))` sparsification and kernelization lower bounds for `d`-SAT -/

private theorem head_distinctVertices_le_of_mem_len' {l : List IndependentSetInstance} {n : ℕ}
    (hl : l ≠ []) (hlen : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (l.headD default).graph.distinctVertices.length ≤ n := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have h1 := (l.headD default).graph.length_distinctVertices_le
  have h2 : (encGraph (l.headD default).graph).length ≤
      (encIndependentSetInstance (l.headD default)).length := by
    rw [encIndependentSetInstance_apply]
    exact length_le_encPair_left encGraph encNat ((l.headD default).graph, (l.headD default).m)
  exact (h1.trans h2).trans (hlen _ hx₀)

/-- **`d`-SAT sparsification lower bound (oracle communication protocols).**
For every clause width `d ≥ 3` and every real `e < d`, if `KSAT d` parameterized by the number of
distinct variables has an oracle communication protocol of cost `O(n ^ e)` bits, then
`coNP ⊆ NP/poly` for every encoding. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : HasExpOracleProtocol encCNF CNF.numVars (KSAT d) e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  refine coNP_subset_NPPoly_of_expOracleProtocol_packing (d := d) (by omega) he
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv (computableInPolyTime_packKSAT d)
    (fun l hl hrel => packKSAT_mem_iff hd hl hrel) (K := 3 * d + 4) (E := 2)
    (fun n s l hs hlen hl _ => ?_) h encC
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len' hlne hl
  have hV := packKSAT_numVars_le hd l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hV
  exact hV.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2))

/-- **`d`-SAT sparsification lower bound (compressions).**
For every `d ≥ 3` and every real `e < d`, any compression of `KSAT d` of bit-size `O(n ^ e)` in
the number of distinct variables collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expCompression_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : HasExpCompression encCNF CNF.numVars (KSAT d) e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  have hκ : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) CNF.numVars :=
    PolyBounded.self.mono fun φ => φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  exact coNP_subset_NPPoly_of_expOracleProtocol_KSAT hd he
    (h.hasExpOracleProtocol_of_polyBounded_param hκ) encC

/-- **`d`-SAT sparsification lower bound (kernelizations).**
For every `d ≥ 3` and every real `e < d`, any kernelization of `KSAT d` of bit-size `O(n ^ e)` in
the number of distinct variables collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expKernel_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : HasExpKernel encCNF CNF.numVars (KSAT d) e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_KSAT hd he h.hasExpOracleProtocol encC

/-- Polynomial-hierarchy collapse `PH = Σ₃` from any `O(n ^ e)` (`e < d`, `d ≥ 3`) oracle
communication protocol for `KSAT d`. -/
theorem PH_eq_SigmaP_three_of_expOracleProtocol_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : HasExpOracleProtocol encCNF CNF.numVars (KSAT d) e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly (coNP_subset_NPPoly_of_expOracleProtocol_KSAT hd he h)

/-- Polynomial-hierarchy collapse `PH = Σ₃` from any `O(n ^ e)` (`e < d`, `d ≥ 3`) compression of
`KSAT d`. -/
theorem PH_eq_SigmaP_three_of_expCompression_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : HasExpCompression encCNF CNF.numVars (KSAT d) e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly (coNP_subset_NPPoly_of_expCompression_KSAT hd he h)

/-- Polynomial-hierarchy collapse `PH = Σ₃` from any `O(n ^ e)` (`e < d`, `d ≥ 3`) kernelization of
`KSAT d`. -/
theorem PH_eq_SigmaP_three_of_expKernel_KSAT {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e < d)
    (h : HasExpKernel encCNF CNF.numVars (KSAT d) e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly (coNP_subset_NPPoly_of_expKernel_KSAT hd he h)

/-- **`ThreeSAT` sparsification lower bound (oracle communication protocols).** -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_ThreeSAT {e : ℝ} (he : e < 3)
    (h : HasExpOracleProtocol encCNF CNF.numVars ThreeSAT e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_KSAT (d := 3) le_rfl (by exact_mod_cast he) h encC

/-- **`ThreeSAT` sparsification lower bound (compressions).** -/
theorem coNP_subset_NPPoly_of_expCompression_ThreeSAT {e : ℝ} (he : e < 3)
    (h : HasExpCompression encCNF CNF.numVars ThreeSAT e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expCompression_KSAT (d := 3) le_rfl (by exact_mod_cast he) h encC

/-- **`ThreeSAT` sparsification lower bound (kernelizations).** -/
theorem coNP_subset_NPPoly_of_expKernel_ThreeSAT {e : ℝ} (he : e < 3)
    (h : HasExpKernel encCNF CNF.numVars ThreeSAT e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expKernel_KSAT (d := 3) le_rfl (by exact_mod_cast he) h encC

/-! ### Matching `O(n ^ d)` upper bounds (non-vacuity and sharpness at exponent `d`) -/

private def encodeLitIdx (vs : List ℕ) (lit : Literal ℕ) : ℕ :=
  2 * vs.idxOf lit.1 + lit.2.toNat

private def encodeClauseTuple (d : ℕ) (vs : List ℕ) (c : Clause ℕ) : List ℕ :=
  c.map (encodeLitIdx vs) ++ List.replicate (d - c.length) (2 * vs.length)

/-- Bit-vector representation of a `d`-CNF formula of length at most `(2 * n + 1) ^ d + 1` in the
number `n = φ.numVars` of distinct variables: the leading bit checks clause width `≤ d`, and each
remaining bit records whether the corresponding padded `d`-tuple of literal indices over
`φ.distinctVars` occurs as a clause of `φ`. -/
def ksatTupleCode (d : ℕ) (φ : CNF ℕ) : List Bool :=
  if φ.all (fun c => decide (c.length ≤ d)) then
    let vs := φ.distinctVars
    let n := vs.length
    let codes := φ.map (encodeClauseTuple d vs)
    true :: (KSATPack.tuplesBelow (2 * n + 1) d).map fun t => codes.any fun u => decide (u = t)
  else
    [false]

theorem length_ksatTupleCode_le (d : ℕ) (φ : CNF ℕ) :
    (ksatTupleCode d φ).length ≤ (2 ^ d + 1) * (φ.numVars + 1) ^ d := by
  unfold ksatTupleCode
  split_ifs
  · dsimp only
    rw [List.length_cons, List.length_map, KSATPack.length_tuplesBelow, CNF.length_distinctVars]
    have h1 : 2 * φ.numVars + 1 ≤ 2 * (φ.numVars + 1) := by omega
    have h2 : (2 * φ.numVars + 1) ^ d ≤ 2 ^ d * (φ.numVars + 1) ^ d := by
      calc (2 * φ.numVars + 1) ^ d
          ≤ (2 * (φ.numVars + 1)) ^ d := Nat.pow_le_pow_left h1 d
        _ = 2 ^ d * (φ.numVars + 1) ^ d := Nat.mul_pow 2 (φ.numVars + 1) d
    have h3 : 1 ≤ (φ.numVars + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have h4 : (2 ^ d + 1) * (φ.numVars + 1) ^ d =
        2 ^ d * (φ.numVars + 1) ^ d + (φ.numVars + 1) ^ d := by ring
    omega
  · simp only [List.length_singleton]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))

private theorem sat_of_ksatTupleCode_match {d : ℕ} {φ ψ : CNF ℕ}
    (hψw : ∀ c ∈ ψ, c.length ≤ d) (hn : φ.distinctVars.length = ψ.distinctVars.length)
    (hmatch : ∀ t ∈ KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d,
      t ∈ φ.map (encodeClauseTuple d φ.distinctVars) ↔
        t ∈ ψ.map (encodeClauseTuple d ψ.distinctVars))
    (hsat : φ.Satisfiable) : ψ.Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨fun v => σ (φ.distinctVars.getD (ψ.distinctVars.idxOf v) 0), ?_⟩
  rw [CNF.eval_eq_true_iff] at hσ ⊢
  intro c₂ hc₂
  have hc₂len : c₂.length ≤ d := hψw c₂ hc₂
  have htmem : encodeClauseTuple d ψ.distinctVars c₂ ∈
      KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d := by
    rw [KSATPack.mem_tuplesBelow_iff, encodeClauseTuple]
    refine ⟨by simp [hc₂len], fun z hz => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hz
    rcases hz with ⟨⟨v, b⟩, hvb, rfl⟩ | ⟨_, rfl⟩
    · have hv : v ∈ ψ.distinctVars :=
        CNF.mem_distinctVars.2 (CNF.mem_vars.2 ⟨c₂, hc₂, b, hvb⟩)
      have hidx : ψ.distinctVars.idxOf v < ψ.distinctVars.length := List.idxOf_lt_length_iff.2 hv
      have hb : b.toNat ≤ 1 := Bool.toNat_le b
      dsimp only [encodeLitIdx]
      omega
    · omega
  have hcodeIn : encodeClauseTuple d ψ.distinctVars c₂ ∈
      φ.map (encodeClauseTuple d φ.distinctVars) :=
    (hmatch _ htmem).2 (List.mem_map.2 ⟨c₂, hc₂, rfl⟩)
  obtain ⟨c₁, hc₁, hce⟩ := List.mem_map.1 hcodeIn
  obtain ⟨⟨v₁, b₁⟩, hlit₁, hσ₁⟩ := (Clause.eval_eq_true_iff σ c₁).1 (hσ c₁ hc₁)
  have hv₁ : v₁ ∈ φ.distinctVars :=
    CNF.mem_distinctVars.2 (CNF.mem_vars.2 ⟨c₁, hc₁, b₁, hlit₁⟩)
  have hidx₁ : φ.distinctVars.idxOf v₁ < φ.distinctVars.length := List.idxOf_lt_length_iff.2 hv₁
  have hlt₁ : encodeLitIdx φ.distinctVars (v₁, b₁) < 2 * φ.distinctVars.length := by
    have hb₁ : b₁.toNat ≤ 1 := Bool.toNat_le b₁
    dsimp only [encodeLitIdx]
    omega
  have hmemCode : encodeLitIdx φ.distinctVars (v₁, b₁) ∈ encodeClauseTuple d ψ.distinctVars c₂ := by
    rw [← hce, encodeClauseTuple]
    exact List.mem_append_left _ (List.mem_map.2 ⟨(v₁, b₁), hlit₁, rfl⟩)
  rw [encodeClauseTuple, List.mem_append] at hmemCode
  rcases hmemCode with hmap | hrep
  · obtain ⟨⟨v₂, b₂⟩, hlit₂, heqLit⟩ := List.mem_map.1 hmap
    unfold encodeLitIdx at heqLit
    have hidxEq : ψ.distinctVars.idxOf v₂ = φ.distinctVars.idxOf v₁ := by
      cases b₁ <;> cases b₂ <;> simp at heqLit <;> omega
    have hbEq : b₂ = b₁ := by
      cases b₁ <;> cases b₂ <;> simp at heqLit ⊢ <;> omega
    rw [Clause.eval_eq_true_iff]
    refine ⟨(v₂, b₂), hlit₂, ?_⟩
    dsimp only
    rw [hidxEq, List.getD_eq_getElem _ _ hidx₁, List.getElem_idxOf hidx₁, hσ₁, hbEq]
  · exfalso
    have heqPad := (List.mem_replicate.1 hrep).2
    omega

theorem mem_KSAT_iff_of_ksatTupleCode_eq {d : ℕ} (hd : 1 ≤ d) {φ ψ : CNF ℕ}
    (h : ksatTupleCode d φ = ksatTupleCode d ψ) : φ ∈ KSAT d ↔ ψ ∈ KSAT d := by
  unfold ksatTupleCode at h
  by_cases hφ : φ.all (fun c => decide (c.length ≤ d)) = true <;>
    by_cases hψ : ψ.all (fun c => decide (c.length ≤ d)) = true
  · simp only [hφ, hψ, ↓reduceIte, List.cons.injEq, true_and] at h
    have hlenEq := congrArg List.length h
    simp only [List.length_map, KSATPack.length_tuplesBelow] at hlenEq
    have hbase : 2 * φ.distinctVars.length + 1 = 2 * ψ.distinctVars.length + 1 :=
      Nat.pow_left_injective (by omega : d ≠ 0) hlenEq
    have hn : φ.distinctVars.length = ψ.distinctVars.length := by omega
    have hmatch : ∀ t ∈ KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d,
        t ∈ φ.map (encodeClauseTuple d φ.distinctVars) ↔
          t ∈ ψ.map (encodeClauseTuple d ψ.distinctVars) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
      have hi₁ : i < ((KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d).map
          fun t => (φ.map (encodeClauseTuple d φ.distinctVars)).any fun u =>
            decide (u = t)).length := by
        simpa using hi
      have hget := congrArg (fun l => l.getD i false) h
      have hi₂ : i < (KSATPack.tuplesBelow (2 * ψ.distinctVars.length + 1) d).length := by
        rwa [← hn]
      rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ (by simpa using hi₂),
        List.getElem_map, List.getElem_map] at hget
      have hteq : (KSATPack.tuplesBelow (2 * ψ.distinctVars.length + 1) d)[i]'hi₂ =
          (KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d)[i]'hi := by
        simp only [hn]
      rw [hteq] at hget
      have hiff : ((φ.map (encodeClauseTuple d φ.distinctVars)).any fun u =>
          decide (u = (KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d)[i]'hi)) = true ↔
        ((ψ.map (encodeClauseTuple d ψ.distinctVars)).any fun u =>
          decide (u = (KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d)[i]'hi)) = true :=
        by rw [hget]
      simpa only [List.any_eq_true, decide_eq_true_eq, exists_eq_right] using hiff
    have hφw : ∀ c ∈ φ, c.length ≤ d := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hφ
    have hψw : ∀ c ∈ ψ, c.length ≤ d := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hψ
    refine ⟨fun h1 => ⟨hψw, sat_of_ksatTupleCode_match hψw hn hmatch h1.2⟩, fun h2 => ⟨hφw, ?_⟩⟩
    exact sat_of_ksatTupleCode_match hφw hn.symm
      (fun t ht => (hmatch t (by rwa [hn])).symm) h2.2
  · simp only [hφ, hψ, ↓reduceIte] at h
    exact absurd (List.cons.inj h).1 Bool.noConfusion
  · simp only [hφ, hψ, ↓reduceIte] at h
    exact absurd (List.cons.inj h).1 Bool.noConfusion
  · have hnoφ : φ ∉ KSAT d := fun h1 =>
      hφ (by simp only [List.all_eq_true, decide_eq_true_eq]; exact h1.1)
    have hnoψ : ψ ∉ KSAT d := fun h2 =>
      hψ (by simp only [List.all_eq_true, decide_eq_true_eq]; exact h2.1)
    exact iff_of_false hnoφ hnoψ

theorem computableInPolyTime_ksatTupleCode (d : ℕ) :
    ComputableInPolyTime (ksatTupleCode d) encCNF encBits := by
  let encL := encList encNat
  let encCL := encList (encPair encNat encBool)
  let encU := encList encUnary
  have hvs : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF encL :=
    SAT.computableInPolyTime_distinctVars
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    (length_list encNat).comp hvs
  have hcodes : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.map (encodeClauseTuple d φ.distinctVars)) encCNF (encList encU) := by
    have hself : ComputableInPolyTime (fun φ : CNF ℕ => φ) encCNF (encList encCL) :=
      ComputableInPolyTime.of_enc_eq id' fun _ => rfl
    refine mapWithInput hself ?_
    let encP := encPair encCNF encCL
    unfold encodeClauseTuple
    have hlits : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ => p.2.map (encodeLitIdx p.1.distinctVars)) encP encU := by
      refine mapWithInput (snd encCNF encCL) ?_
      let encQ := encPair encP (encPair encNat encBool)
      have hvs' : ComputableInPolyTime
          (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.1.1.distinctVars) encQ encL :=
        hvs.comp ((fst encCNF encCL).comp (fst encP (encPair encNat encBool)))
      have hv : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.2.1)
          encQ encNat := (fst encNat encBool).comp (snd encP (encPair encNat encBool))
      have hb : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.2.2)
          encQ encBool := (snd encNat encBool).comp (snd encP (encPair encNat encBool))
      have hidx : ComputableInPolyTime
          (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.1.1.distinctVars.idxOf q.2.1)
          encQ encUnary := idxOfWithInput hvs' hv
      have hbNat : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.2.2.toNat)
          encQ encUnary :=
        (of_finite (encIn := encBool) (encOut := encUnary) Bool.toNat).comp hb
      unfold encodeLitIdx
      exact unary_add.comp ((unary_mul.comp ((const 2).prod hidx)).prod hbNat)
    have hpad : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ =>
          List.replicate (d - p.2.length) (2 * p.1.distinctVars.length)) encP encU :=
      replicate
        (unary_sub.comp ((const d).prod ((length_list (encPair encNat encBool)).comp
          (snd encCNF encCL))))
        (unary_mul.comp ((const 2).prod (hn.comp (fst encCNF encCL))))
    exact hlits.listAppend' hpad
  have htuples : ComputableInPolyTime
      (fun φ : CNF ℕ => KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d)
      encCNF (encList encU) :=
    (KSATPack.computableInPolyTime_tuplesBelow d).comp
      (unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod (const 1)))
  have hbitsList : ComputableInPolyTime
      (fun φ : CNF ℕ => (KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d).map fun t =>
        (φ.map (encodeClauseTuple d φ.distinctVars)).any fun u => decide (u = t))
      encCNF (encList encBool) := by
    refine mapWithInput htuples ?_
    let encT := encPair encCNF encU
    refine anyWithInput (hcodes.comp (fst encCNF encU)) ?_
    exact decide_eq' (snd encT encU) ((snd encCNF encU).comp (fst encT encU))
  have hbranch : ComputableInPolyTime
      (fun φ : CNF ℕ => true ::
        (KSATPack.tuplesBelow (2 * φ.distinctVars.length + 1) d).map fun t =>
          (φ.map (encodeClauseTuple d φ.distinctVars)).any fun u => decide (u = t))
      encCNF encBits :=
    bitsAppend (const [true]) ((bits_encList_polyTime encBool).2.comp hbitsList)
  unfold ksatTupleCode
  exact ite' (computableInPolyTime_all_length_le d) hbranch (const [false])

/-- **Tight `O(n ^ d)` compression upper bound for `KSAT d` (`d ≥ 1`)** parameterized by
`CNF.numVars`, witnessing non-vacuity and sharpness of the `O(n ^ (d - ε))` lower bound. -/
theorem KSAT_hasExpCompression_self {d : ℕ} (hd : 1 ≤ d) :
    HasExpCompression encCNF CNF.numVars (KSAT d) d := by
  refine ⟨ksatTupleCode d '' KSAT d, ksatTupleCode d,
    fun n => (2 ^ d + 1) * (n + 1) ^ d, ((2 ^ d + 1 : ℕ) : ℝ), ?_, fun n => ?_⟩
  · obtain ⟨t, s, ht, hs, hcomp⟩ := computableInPolyTime_ksatTupleCode d
    obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.1 (ht.add hs)
    refine ⟨⟨fun m => c * (m + 1) ^ e, by fun_prop, hcomp.mono (fun φ => ?_) (fun φ => ?_)⟩,
      fun φ => ?_, fun φ => length_ksatTupleCode_le d φ⟩
    · have h1 := hce (encCNF φ).length
      have h2 : (encCNF φ).length + 1 ≤ (encCNF φ).length + φ.numVars + 1 := by omega
      have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 e)
      dsimp only
      omega
    · have h1 := hce (encCNF φ).length
      have h2 : (encCNF φ).length + 1 ≤ (encCNF φ).length + φ.numVars + 1 := by omega
      have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 e)
      dsimp only
      omega
    · constructor
      · rintro ⟨ψ, hψ, hEq⟩
        exact (mem_KSAT_iff_of_ksatTupleCode_eq hd hEq).1 hψ
      · intro hφ
        exact ⟨φ, hφ, rfl⟩
  · rw [Real.rpow_natCast]
    exact_mod_cast le_rfl

/-- **Tight `O(n ^ d)` oracle communication protocol for `KSAT d` (`d ≥ 1`)** parameterized by
`CNF.numVars`. -/
theorem KSAT_hasExpOracleProtocol_self {d : ℕ} (hd : 1 ≤ d) :
    HasExpOracleProtocol encCNF CNF.numVars (KSAT d) d :=
  (KSAT_hasExpCompression_self hd).hasExpOracleProtocol_of_polyBounded_param
    (PolyBounded.self.mono fun φ => φ.numVars_le_length_vars.trans (SAT.length_vars_le φ))

/-- **Tight cubic compression upper bound for `ThreeSAT`** parameterized by `CNF.numVars`. -/
theorem ThreeSAT_hasExpCompression_three :
    HasExpCompression encCNF CNF.numVars ThreeSAT 3 := by
  have h := KSAT_hasExpCompression_self (d := 3) (by omega)
  norm_num at h
  exact h

/-- **Tight cubic oracle communication protocol for `ThreeSAT`** parameterized by `CNF.numVars`. -/
theorem ThreeSAT_hasExpOracleProtocol_three :
    HasExpOracleProtocol encCNF CNF.numVars ThreeSAT 3 := by
  have h := KSAT_hasExpOracleProtocol_self (d := 3) (by omega)
  norm_num at h
  exact h

end Cslib.Complexity
