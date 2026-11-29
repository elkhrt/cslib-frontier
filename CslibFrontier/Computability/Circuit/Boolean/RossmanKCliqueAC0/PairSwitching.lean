/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.CliqueSensitivity
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.ErdosRenyi
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.FanInReduction
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.RandomMaskCoupling
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-gate pair-sensitivity bounds via coupled random restrictions and switching

This module combines the random-mask / partial-assignment coupling (`RandomMaskCoupling`),
Håstad's switching lemma (`Hastad`), and the decision-tree pair-counting bound
(`CliqueSensitivity`) to upper-bound the expected number of pairs `(B', D')` of fully
clique-sensitive vertex subsets at any fixed gate of a bounded fan-in constant-depth Boolean
circuit under `G(n, p)`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanKClique.vertexPairs`: pairs `(B, D)` of vertex subsets of sizes
  `a` and `b` with intersection size `c`.
* `Cslib.Circuits.Boolean.RossmanKClique.pairFreeIn`: predicate that all edges in
  `cliqueEdges n q.1 ∪ cliqueEdges n q.2` lie inside a mask `M` and are left free by a restriction
  `ρ`.
* `Cslib.Circuits.Boolean.RossmanKClique.pairHit`: coupled hit event combining `pairFreeIn` with
  full clique-sensitivity of both components at `extendZero M M.equivFin (ρ.fill z)`.

## Main results

* `Cslib.Circuits.Boolean.RossmanKClique.plantClique_eq_extendZero_fill`: planting a subclique
  whose edges lie inside `M` and are free in `ρ` stays inside the fiber of `ρ`.
* `Cslib.Circuits.Boolean.RossmanKClique.card_hit_pairs_le_of_shallow`: under a restriction making
  all shallow gates `w`-shallow, at most `(2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b`
  pairs trigger `pairHit`.
* `Cslib.Circuits.Boolean.RossmanKClique.erExpect_card_fullyCliqueSensitive_pairs_le`: per-gate
  coupled switching-lemma upper bound under `G(n, p)`.
* `Cslib.Circuits.Boolean.RossmanKClique.choose_sub_div_choose_le`: inclusion probability upper
  bound `(n - v).choose (k - v) / n.choose k ≤ 2 ^ k * k! * n ^ (-v)`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.RossmanKClique

open Cslib.BitString Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Circuits.Clique Cslib.DecisionTree Finset
open scoped BigOperators

section PairCountingUnderRestriction

variable {n : ℕ}

/-- Monotonicity of `cliqueEdges` in the vertex subset. -/
theorem cliqueEdges_mono {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    cliqueEdges n A ⊆ cliqueEdges n B := by
  intro i hi
  exact mem_cliqueEdges.2 ((mem_cliqueEdges.1 hi).trans hAB)

/-- Pairs `(B, D)` of subsets of `Fin n` with `#B = a`, `#D = b`, and `#(B ∩ D) = c`. -/
def vertexPairs (n a b c : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
    (Finset.univ : Finset (Fin n)).powersetCard b).filter fun p => (p.1 ∩ p.2).card = c

/-- Elementary binomial upper bound `n.choose r ≤ n ^ r`. -/
private theorem choose_le_pow_nat (n r : ℕ) : n.choose r ≤ n ^ r := by
  have h1 : n.choose r ≤ r.factorial * n.choose r :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n r)

/-- Cardinality upper bound `#(vertexPairs n a b c) ≤ n ^ a * n ^ b`. -/
theorem card_vertexPairs_le (n a b c : ℕ) : (vertexPairs n a b c).card ≤ n ^ a * n ^ b := by
  calc (vertexPairs n a b c).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
          (Finset.univ : Finset (Fin n)).powersetCard b).card := card_filter_le _ _
    _ = n.choose a * n.choose b := by
        rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ n ^ a * n ^ b := Nat.mul_le_mul (choose_le_pow_nat n a) (choose_le_pow_nat n b)

/-- Predicate stating that all edges in `cliqueEdges n q.1 ∪ cliqueEdges n q.2` belong to the mask
`M` and are left free by the partial assignment `ρ` on `M`. -/
def pairFreeIn (M : Finset (Fin (edgeCount n))) (ρ : PartialAssignment (Fin M.card))
    (q : Finset (Fin n) × Finset (Fin n)) : Prop :=
  cliqueEdges n q.1 ∪ cliqueEdges n q.2 ⊆ M ∧
    ∀ (i : Fin (edgeCount n)), i ∈ cliqueEdges n q.1 ∪ cliqueEdges n q.2 →
      ∀ (hM : i ∈ M), M.equivFin ⟨i, hM⟩ ∈ ρ.free

/-- Classical decidability of `pairFreeIn`. -/
noncomputable instance (M : Finset (Fin (edgeCount n))) (ρ : PartialAssignment (Fin M.card))
    (q : Finset (Fin n) × Finset (Fin n)) : Decidable (pairFreeIn M ρ q) :=
  Classical.propDecidable _

/-- Coupled hit event for a pair `q` at gate `j` under `(M, ρ, z)`. -/
def pairHit (C : Circuit Unbounded.signature (edgeCount n) 1) (j : Fin C.size)
    (M : Finset (Fin (edgeCount n))) (ρ : PartialAssignment (Fin M.card))
    (z : BitString M.card) (q : Finset (Fin n) × Finset (Fin n)) : Prop :=
  pairFreeIn M ρ q ∧
    IsFullyCliqueSensitive (nodeTuple C j) (extendZero M M.equivFin (ρ.fill z)) q.1 ∧
    IsFullyCliqueSensitive (nodeTuple C j) (extendZero M M.equivFin (ρ.fill z)) q.2

/-- Classical decidability of `pairHit`. -/
noncomputable instance (C : Circuit Unbounded.signature (edgeCount n) 1) (j : Fin C.size)
    (M : Finset (Fin (edgeCount n))) (ρ : PartialAssignment (Fin M.card))
    (z : BitString M.card) (q : Finset (Fin n) × Finset (Fin n)) :
    Decidable (pairHit C j M ρ z q) :=
  Classical.propDecidable _

/-- If `cliqueEdges n D ⊆ E ⊆ M` and every edge of `E` is left free by `ρ`, then planting `D`
into `x = extendZero M M.equivFin (ρ.fill z)` corresponds to a bit string `yD` on `M` that agrees
with `ρ` and extends by zero to `plantClique x D`. -/
theorem plantClique_eq_extendZero_fill (M : Finset (Fin (edgeCount n)))
    (ρ : PartialAssignment (Fin M.card)) (z : BitString M.card)
    {E : Finset (Fin (edgeCount n))} {D : Finset (Fin n)}
    (hDE : cliqueEdges n D ⊆ E) (hEM : E ⊆ M)
    (hfree : ∀ i : Fin (edgeCount n), i ∈ E → ∀ hM : i ∈ M, M.equivFin ⟨i, hM⟩ ∈ ρ.free) :
    let x := extendZero M M.equivFin (ρ.fill z)
    let yD : BitString M.card := fun t => plantClique x D (M.equivFin.symm t).1
    extendZero M M.equivFin yD = plantClique x D ∧ ρ.fill yD = yD := by
  intro x yD
  constructor
  · funext i
    by_cases hiM : i ∈ M
    · simp only [extendZero_of_mem hiM, yD, Equiv.symm_apply_apply]
    · rw [extendZero_of_notMem hiM]
      have hiD : i ∉ cliqueEdges n D := fun h => hiM (hEM (hDE h))
      have hnot : ¬ (((edgeEquiv n).symm i).1.toFinset ⊆ D) := fun h =>
        hiD (mem_cliqueEdges.2 h)
      have hx0 : x i = false := extendZero_of_notMem hiM
      simp only [plantClique, Clique.ofFinset, hx0, hnot, decide_false, Bool.or_false]
  · refine PartialAssignment.agrees_iff_fill_eq.1 fun t b ht => ?_
    have ht_notFree : t ∉ ρ.free := by
      simp only [PartialAssignment.mem_free, ht, reduceCtorEq, not_false_eq_true]
    have hiE : (M.equivFin.symm t).1 ∉ E := by
      intro hmem
      have h1 := hfree (M.equivFin.symm t).1 hmem (M.equivFin.symm t).2
      rw [Subtype.coe_eta, Equiv.apply_symm_apply] at h1
      exact ht_notFree h1
    have hiD : (M.equivFin.symm t).1 ∉ cliqueEdges n D := fun h => hiE (hDE h)
    have hnot : ¬ (((edgeEquiv n).symm (M.equivFin.symm t).1).1.toFinset ⊆ D) := fun h =>
      hiD (mem_cliqueEdges.2 h)
    have hxt : x (M.equivFin.symm t).1 = b := by
      simp only [x, extendZero_of_mem (M.equivFin.symm t).2, Subtype.coe_eta,
        Equiv.apply_symm_apply, PartialAssignment.fill_of_eq_some ht]
    simp only [yD, plantClique, Clique.ofFinset, hxt, hnot, decide_false, Bool.or_false]

/-- Under a restriction `ρ` making every shallow gate of `restrictToMask C M M.equivFin`
`w`-shallow, the number of pairs `q ∈ vertexPairs n a b c` satisfying `pairHit C j M ρ z q` is at
most `(2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b`. -/
theorem card_hit_pairs_le_of_shallow {B w a b c : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) (hB : C.FanInAtMost B)
    (j : Fin C.size) (hj : C.program.depths j ≤ C.depth)
    (M : Finset (Fin (edgeCount n))) (hw : 2 ≤ w)
    (ρ : PartialAssignment (Fin M.card))
    (hgood : ∀ k : Fin (restrictToMask C M M.equivFin).size,
      (restrictToMask C M M.equivFin).program.depths k ≤ C.depth + 1 →
      Shallow w ρ fun y =>
        (restrictToMask C M M.equivFin).program.eval Unbounded.interpretation y k)
    (z : BitString M.card) :
    #{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} ≤
      (2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b := by
  set x := extendZero M M.equivFin (ρ.fill z)
  obtain ⟨hsh_gate, hsh_child⟩ :=
    shallow_restrictToMask_gate_and_children C M M.equivFin hw hgood hj
  obtain ⟨t₀, ht₀_eval, ht₀_depth⟩ := hsh_gate.exists_tree
  choose tc htc_eval htc_depth using fun idx => (hsh_child idx).exists_tree
  let lift : DecisionTree (Fin M.card) Bool → DecisionTree (Fin (edgeCount n)) Bool :=
    DecisionTree.mapQueries fun t => (M.equivFin.symm t).1
  let F : Fin ((C.program.lines j).op.arity + 1) → DecisionTree (Fin (edgeCount n)) Bool :=
    Fin.cases (lift t₀) (fun idx => lift (tc idx))
  have hF_depth : ∀ r : Fin ((C.program.lines j).op.arity + 1), (F r).depth ≤ w := by
    intro r
    refine Fin.cases ?_ (fun idx => ?_) r
    · simp only [F, Fin.cases_zero, lift, DecisionTree.depth_mapQueries]
      exact ht₀_depth.le
    · simp only [F, Fin.cases_succ, lift, DecisionTree.depth_mapQueries]
      exact (htc_depth idx).le
  have hcongr_set : ∀ {E : Finset (Fin (edgeCount n))} {A : Finset (Fin n)},
      cliqueEdges n A ⊆ E → E ⊆ M →
      (∀ i : Fin (edgeCount n), i ∈ E → ∀ hM : i ∈ M, M.equivFin ⟨i, hM⟩ ∈ ρ.free) →
      IsFullyCliqueSensitive (nodeTuple C j) x A →
      IsFullyCliqueSensitive (evalTrees F) x A := by
    intro E A hAE hEM hfree hAfull
    refine (isFullyCliqueSensitive_congr (f := nodeTuple C j) (g := evalTrees F) ?_).1 hAfull
    intro D₁ hD₁ D₂ hD₂
    have heval_D : ∀ D ⊆ A,
        evalTrees F (plantClique x D) =
          Fin.cases (nodeTuple C j (plantClique x D)).1
            (fun idx => (nodeTuple C j (plantClique x D)).2 idx) := by
      intro D hDA
      have hDE : cliqueEdges n D ⊆ E := (cliqueEdges_mono hDA).trans hAE
      obtain ⟨hext, hfill⟩ := plantClique_eq_extendZero_fill M ρ z hDE hEM hfree
      funext r
      refine Fin.cases ?_ (fun idx => ?_) r
      · simp only [evalTrees, F, Fin.cases_zero, lift, DecisionTree.eval_mapQueries]
        have hcomp : (plantClique x D ∘ fun t : Fin M.card => (M.equivFin.symm t).1) =
            fun t => plantClique x D (M.equivFin.symm t).1 := rfl
        rw [hcomp, ht₀_eval, hfill, hext]
        rfl
      · simp only [evalTrees, F, Fin.cases_succ, lift, DecisionTree.eval_mapQueries]
        have hcomp : (plantClique x D ∘ fun t : Fin M.card => (M.equivFin.symm t).1) =
            fun t => plantClique x D (M.equivFin.symm t).1 := rfl
        rw [hcomp, htc_eval idx, hfill, hext]
        rfl
    rw [heval_D D₁ hD₁, heval_D D₂ hD₂]
    constructor
    · intro h; rw [h]
    · intro h
      refine Prod.ext ?_ (funext fun idx => ?_)
      · simpa only [Fin.cases_zero] using congrFun h 0
      · simpa only [Fin.cases_succ] using congrFun h idx.succ
  have hsub :
      {q ∈ vertexPairs n a b c | pairHit C j M ρ z q} ⊆
      {q ∈ (Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
          (Finset.univ : Finset (Fin n)).powersetCard b |
          IsFullyCliqueSensitive (evalTrees F) x q.1 ∧
          IsFullyCliqueSensitive (evalTrees F) x q.2} := by
    intro q hq
    obtain ⟨hqV, ⟨hEM, hfree⟩, h1, h2⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨(mem_filter.1 hqV).1,
      hcongr_set subset_union_left hEM hfree h1,
      hcongr_set subset_union_right hEM hfree h2⟩
  have harity : (C.program.lines j).op.arity ≤ B := Program.fanInAtMost_iff.1 hB j
  calc #{q ∈ vertexPairs n a b c | pairHit C j M ρ z q}
      ≤ #{q ∈ (Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
            (Finset.univ : Finset (Fin n)).powersetCard b |
            IsFullyCliqueSensitive (evalTrees F) x q.1 ∧
            IsFullyCliqueSensitive (evalTrees F) x q.2} := card_le_card hsub
    _ ≤ (2 ^ a * ((C.program.lines j).op.arity + 1) * w) ^ a *
          (2 ^ b * ((C.program.lines j).op.arity + 1) * w) ^ b :=
        card_fullyCliqueSensitive_evalTrees_pair_le F hF_depth x a b
    _ ≤ (2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b := by
        gcongr

/-- Collapsing nested identical-else conditionals into a conjunction. -/
private theorem ite_ite_eq_ite_and {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : R ↔ P ∧ Q) (a b : ℝ) :
    (if P then if Q then a else b else b) = if R then a else b := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hR : R := h.2 ⟨hP, hQ⟩
    simp only [hP, hQ, hR, ite_true]
  · have hR : ¬ R := fun hr => hQ (h.1 hr).2
    simp only [hP, hQ, hR, ite_true, ite_false]
  · have hR : ¬ R := fun hr => hP (h.1 hr).1
    simp only [hP, hR, ite_false]
  · have hR : ¬ R := fun hr => hP (h.1 hr).1
    simp only [hP, hR, ite_false]

/-- Per-gate coupled switching-lemma upper bound on the expected number of fully clique-sensitive
pairs `(B', D') ∈ vertexPairs n a b c` under `G(n, p)`. -/
theorem erExpect_card_fullyCliqueSensitive_pairs_le {B w m₀ a b c : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1) (hw : 2 ≤ w)
    (C : Circuit Unbounded.signature (edgeCount n) 1) (hB : C.FanInAtMost B)
    (j : Fin C.size) (hj : C.program.depths j ≤ C.depth)
    (hm₀_w : w * (16 * w + 1) ^ (C.depth + 1) ≤ m₀)
    (hm₀_e : 2 * (a.choose 2 + b.choose 2 - c.choose 2) * (16 * w + 1) ^ (C.depth + 1) +
      (16 * w + 1) ^ (C.depth + 1) ≤ m₀)
    (hm₀_p : 4 * (m₀ : ℝ) ≤
      ((edgeCount n - (a.choose 2 + b.choose 2 - c.choose 2) : ℕ) : ℝ) * p)
    (hNp : 16 ≤ ((edgeCount n - (a.choose 2 + b.choose 2 - c.choose 2) : ℕ) : ℝ) * p) :
    let e := a.choose 2 + b.choose 2 - c.choose 2
    let Q := (16 * w + 1) ^ (C.depth + 1)
    (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ e *
      erExpect n p (fun x =>
        (#{q ∈ vertexPairs n a b c |
            IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
            IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) ≤
      (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ) +
        ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ) := by
  intro e Q
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  set bigMasks : Finset (Finset (Fin (edgeCount n))) :=
    Finset.univ.filter fun M : Finset (Fin (edgeCount n)) => m₀ ≤ M.card
  set GoodConst : ℝ := (((2 ^ a * (B + 1) * w) ^ a * (2 ^ b * (B + 1) * w) ^ b : ℕ) : ℝ)
  set BadConst : ℝ := ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w * ((n ^ a * n ^ b : ℕ) : ℝ)
  -- Express LHS as a sum over `q ∈ vertexPairs n a b c`.
  have hlhs_eq :
      (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ e *
        erExpect n p (fun x =>
          (#{q ∈ vertexPairs n a b c |
              IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
              IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) =
      ∑ q ∈ vertexPairs n a b c,
        (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ e *
          bernoulliAverage p (fun x =>
            if IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                IsFullyCliqueSensitive (nodeTuple C j) x q.2
            then (1 : ℝ) else 0) := by
    simp only [erExpect]
    have hcard_fn : (fun x : BitString (edgeCount n) =>
        (#{q ∈ vertexPairs n a b c |
            IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
            IsFullyCliqueSensitive (nodeTuple C j) x q.2} : ℝ)) =
        fun x => ∑ q ∈ vertexPairs n a b c,
          if IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
              IsFullyCliqueSensitive (nodeTuple C j) x q.2
          then (1 : ℝ) else 0 := funext fun x => (sum_boole _ _).symm
    rw [hcard_fn, bernoulliAverage_sum, mul_sum]
  -- Apply `mask_restriction_coupling_le` to each `q ∈ vertexPairs n a b c`.
  have hcouple_q : ∀ q ∈ vertexPairs n a b c,
      (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ e *
        bernoulliAverage p (fun x =>
          if IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
              IsFullyCliqueSensitive (nodeTuple C j) x q.2
          then (1 : ℝ) else 0) ≤
      ∑ M ∈ bigMasks,
        maskWeight (edgeCount n) (2 * p) M *
          (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
            (2 : ℝ) ^ M.card)⁻¹ *
            ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
              ∑ z : BitString M.card, if pairHit C j M ρ z q then (1 : ℝ) else 0) := by
    intro q hq
    obtain ⟨hqprod, hqinter⟩ := mem_filter.1 hq
    obtain ⟨hq1, hq2⟩ := mem_product.1 hqprod
    have hq1c : q.1.card = a := (mem_powersetCard.1 hq1).2
    have hq2c : q.2.card = b := (mem_powersetCard.1 hq2).2
    have hEcard : (cliqueEdges n q.1 ∪ cliqueEdges n q.2).card = e := by
      rw [card_cliqueEdges_union, hq1c, hq2c, hqinter]
    have hstep := mask_restriction_coupling_le (N := edgeCount n) (Q := Q) (m₀ := m₀) hp0 hp2 hQ
      (cliqueEdges n q.1 ∪ cliqueEdges n q.2) (hEcard.symm ▸ hm₀_e) (hEcard.symm ▸ hm₀_p)
      (hEcard.symm ▸ hNp) (f := fun x =>
        if IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
            IsFullyCliqueSensitive (nodeTuple C j) x q.2
        then (1 : ℝ) else 0) (fun x => by split_ifs <;> norm_num)
    rw [hEcard] at hstep
    refine hstep.trans (le_of_eq (sum_congr rfl fun M _ => ?_))
    congr 1; congr 1
    refine sum_congr rfl fun ρ _ => sum_congr rfl fun z _ => ?_
    refine ite_ite_eq_ite_and ?_ (1 : ℝ) 0
    exact Iff.rfl
  -- Swap sums so `q` is innermost inside `(M, ρ, z)`.
  have hsum_swap :
      ∑ q ∈ vertexPairs n a b c, ∑ M ∈ bigMasks,
        maskWeight (edgeCount n) (2 * p) M *
          (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
            (2 : ℝ) ^ M.card)⁻¹ *
            ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
              ∑ z : BitString M.card, if pairHit C j M ρ z q then (1 : ℝ) else 0) =
      ∑ M ∈ bigMasks,
        maskWeight (edgeCount n) (2 * p) M *
          (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
            (2 : ℝ) ^ M.card)⁻¹ *
            ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
              ∑ z : BitString M.card,
                (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ)) := by
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    rw [← mul_sum, ← mul_sum]
    congr 1; congr 1
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_boole]
  -- Bound the inner `(ρ, z)` average for each fixed mask `M ∈ bigMasks`.
  have hmask_bound : ∀ M ∈ bigMasks,
      (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
        (2 : ℝ) ^ M.card)⁻¹ *
        ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
          ∑ z : BitString M.card,
            (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ)) ≤
      GoodConst + BadConst := by
    intro M hM
    have hmM : m₀ ≤ M.card := (mem_filter.1 hM).2
    set m := M.card
    set ℓ := m / Q
    set W := PartialAssignment.withFree (Fin m) ℓ
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
      have hℓm : ℓ ≤ m := Nat.div_le_self m Q
      have hnat : 0 < W.card := by
        rw [PartialAssignment.card_withFree, Fintype.card_fin]
        exact Nat.mul_pos (Nat.choose_pos hℓm) (by positivity)
      exact_mod_cast hnat
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let isBad : PartialAssignment (Fin m) → Prop := fun ρ =>
      ∃ k : Fin (restrictToMask C M M.equivFin).size,
        (restrictToMask C M M.equivFin).program.depths k ≤ C.depth + 1 ∧
        ¬ Shallow w ρ fun y =>
          (restrictToMask C M M.equivFin).program.eval Unbounded.interpretation y k
    have hhastad :
        (2 : ℝ) ^ w * (#{ρ ∈ W | isBad ρ} : ℝ) ≤ ((1 + C.size : ℕ) : ℝ) * (W.card : ℝ) := by
      have hnat := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
        (p := (restrictToMask C M M.equivFin).program) hw (d := C.depth + 1)
        (hm₀_w.trans hmM) (C.depth + 1) le_rfl
      have hG : #{k : Fin (restrictToMask C M M.equivFin).size |
          (restrictToMask C M M.equivFin).program.depths k ≤ C.depth + 1} ≤ 1 + C.size :=
        (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin, size_restrictToMask])
      have hcomb : 2 ^ w * #{ρ ∈ W | isBad ρ} ≤ (1 + C.size) * W.card :=
        hnat.trans (Nat.mul_le_mul_right W.card hG)
      exact_mod_cast hcomb
    have hpt : ∀ ρ ∈ W,
        ∑ z : BitString m, (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ) ≤
        (2 : ℝ) ^ m * (if isBad ρ then ((n ^ a * n ^ b : ℕ) : ℝ) else GoodConst) := by
      intro ρ _
      have hcardZ : (Finset.univ : Finset (BitString m)).card = 2 ^ m := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      by_cases hbad : isBad ρ
      · simp only [hbad, ite_true]
        calc ∑ z : BitString m, (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ)
            ≤ ∑ _z : BitString m, ((n ^ a * n ^ b : ℕ) : ℝ) :=
              sum_le_sum fun z _ => by
                exact_mod_cast (card_filter_le _ _).trans (card_vertexPairs_le n a b c)
          _ = (2 : ℝ) ^ m * ((n ^ a * n ^ b : ℕ) : ℝ) := by
              rw [sum_const, hcardZ, nsmul_eq_mul]; push_cast; rfl
      · simp only [hbad, ite_false]
        have hgood : ∀ k : Fin (restrictToMask C M M.equivFin).size,
            (restrictToMask C M M.equivFin).program.depths k ≤ C.depth + 1 →
            Shallow w ρ fun y =>
              (restrictToMask C M M.equivFin).program.eval Unbounded.interpretation y k := by
          intro k hk
          by_contra hdeep
          exact hbad ⟨k, hk, hdeep⟩
        calc ∑ z : BitString m, (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ)
            ≤ ∑ _z : BitString m, GoodConst :=
              sum_le_sum fun z _ =>
                Nat.cast_le.2 (card_hit_pairs_le_of_shallow C hB j hj M hw ρ hgood z)
          _ = (2 : ℝ) ^ m * GoodConst := by
              rw [sum_const, hcardZ, nsmul_eq_mul]; push_cast; rfl
    calc (((W.card : ℝ) * (2 : ℝ) ^ m)⁻¹ *
            ∑ ρ ∈ W, ∑ z : BitString m,
              (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ))
        ≤ (((W.card : ℝ) * (2 : ℝ) ^ m)⁻¹ *
            ∑ ρ ∈ W, (2 : ℝ) ^ m *
              (if isBad ρ then ((n ^ a * n ^ b : ℕ) : ℝ) else GoodConst)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity)
      _ = (W.card : ℝ)⁻¹ *
            ∑ ρ ∈ W, (if isBad ρ then ((n ^ a * n ^ b : ℕ) : ℝ) else GoodConst) := by
          rw [← mul_sum]
          field_simp [hW_pos.ne', h2m_pos.ne']
      _ ≤ (W.card : ℝ)⁻¹ *
            ∑ ρ ∈ W, (GoodConst + if isBad ρ then ((n ^ a * n ^ b : ℕ) : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ => ?_) (by positivity)
          split_ifs <;> linarith [show (0 : ℝ) ≤ GoodConst by positivity]
      _ = GoodConst + ((#{ρ ∈ W | isBad ρ} : ℝ) / (W.card : ℝ)) * ((n ^ a * n ^ b : ℕ) : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
            sum_const, nsmul_eq_mul]
          field_simp [hW_pos.ne']
      _ ≤ GoodConst + BadConst := by
          have hfrac : (#{ρ ∈ W | isBad ρ} : ℝ) / (W.card : ℝ) ≤
              ((1 + C.size : ℕ) : ℝ) / (2 : ℝ) ^ w := by
            rw [div_le_div_iff₀ hW_pos (by positivity)]
            linarith
          have hmul : (#{ρ ∈ W | isBad ρ} : ℝ) / (W.card : ℝ) * ((n ^ a * n ^ b : ℕ) : ℝ) ≤
              BadConst := mul_le_mul_of_nonneg_right hfrac (by positivity)
          linarith
  have hmask_sum_le : ∑ M ∈ bigMasks, maskWeight (edgeCount n) (2 * p) M ≤ 1 := by
    calc ∑ M ∈ bigMasks, maskWeight (edgeCount n) (2 * p) M
        ≤ ∑ M : Finset (Fin (edgeCount n)), maskWeight (edgeCount n) (2 * p) M :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun M _ _ => maskWeight_nonneg (by linarith) hp2 M
      _ = ∑ M ∈ (Finset.univ : Finset (Fin (edgeCount n))).powerset,
            (2 * p) ^ M.card * (1 - 2 * p) ^ ((Finset.univ : Finset (Fin (edgeCount n))).card -
              M.card) := by
          rw [powerset_univ]
          refine sum_congr rfl fun M _ => ?_
          simp only [maskWeight, card_univ, Fintype.card_fin]
      _ = (2 * p + (1 - 2 * p)) ^ (Finset.univ : Finset (Fin (edgeCount n))).card :=
          sum_powerset_pow_mul_pow _ _ _
      _ = 1 := by
          have : 2 * p + (1 - 2 * p) = 1 := by ring
          rw [this, one_pow]
  rw [hlhs_eq]
  calc ∑ q ∈ vertexPairs n a b c,
          (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ e *
            bernoulliAverage p (fun x =>
              if IsFullyCliqueSensitive (nodeTuple C j) x q.1 ∧
                  IsFullyCliqueSensitive (nodeTuple C j) x q.2
              then (1 : ℝ) else 0)
      ≤ ∑ q ∈ vertexPairs n a b c, ∑ M ∈ bigMasks,
          maskWeight (edgeCount n) (2 * p) M *
            (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
              (2 : ℝ) ^ M.card)⁻¹ *
              ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
                ∑ z : BitString M.card, if pairHit C j M ρ z q then (1 : ℝ) else 0) :=
        sum_le_sum hcouple_q
    _ = ∑ M ∈ bigMasks,
          maskWeight (edgeCount n) (2 * p) M *
            (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
              (2 : ℝ) ^ M.card)⁻¹ *
              ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
                ∑ z : BitString M.card,
                  (#{q ∈ vertexPairs n a b c | pairHit C j M ρ z q} : ℝ)) := hsum_swap
    _ ≤ ∑ M ∈ bigMasks, maskWeight (edgeCount n) (2 * p) M * (GoodConst + BadConst) :=
        sum_le_sum fun M hM =>
          mul_le_mul_of_nonneg_left (hmask_bound M hM) (maskWeight_nonneg (by linarith) hp2 M)
    _ = (∑ M ∈ bigMasks, maskWeight (edgeCount n) (2 * p) M) * (GoodConst + BadConst) :=
        (sum_mul _ _ _).symm
    _ ≤ 1 * (GoodConst + BadConst) :=
        mul_le_mul_of_nonneg_right hmask_sum_le (by positivity)
    _ = GoodConst + BadConst := one_mul _

/-- Multiplicativity of descending factorials: `n.descFactorial (a + b) = n.descFactorial a *
(n - a).descFactorial b`. -/
private theorem descFactorial_add_nat (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_add_eq]
    ring

/-- Upper bound on the inclusion probability `(n - v).choose (k - v) / n.choose k` for `v ≤ k`
and `2 * k ≤ n`. -/
theorem choose_sub_div_choose_le {n k v : ℕ} (hvk : v ≤ k) (hn : 2 * k ≤ n) :
    (((n - v).choose (k - v) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) ≤
      ((2 ^ k * k.factorial : ℕ) : ℝ) * (n : ℝ) ^ (-(v : ℝ)) := by
  have hkn : k ≤ n := by omega
  have hdesc : n.descFactorial k = n.descFactorial v * (n - v).descFactorial (k - v) := by
    have h := descFactorial_add_nat n v (k - v)
    rwa [Nat.add_sub_of_le hvk] at h
  have hdesc_eq :
      k.factorial * n.choose k =
        n.descFactorial v * (k - v).factorial * (n - v).choose (k - v) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose n k, hdesc,
      Nat.descFactorial_eq_factorial_mul_choose (n - v) (k - v)]
    ring
  have hdesc_R :
      ((k.factorial : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) =
        ((n.descFactorial v : ℕ) : ℝ) * ((k - v).factorial : ℝ) *
          (((n - v).choose (k - v) : ℕ) : ℝ) := by
    exact_mod_cast hdesc_eq
  have hdesc_ge : (n - k) ^ v ≤ n.descFactorial v := by
    have haux : ∀ r : ℕ, r ≤ v → (n - k) ^ r ≤ n.descFactorial r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (by omega) (ih (by omega))
    exact haux v le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hk0 : k = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hk0; subst hv0
    norm_num
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn]
      have : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hdesc_R_ge : ((n : ℝ) / 2) ^ v ≤ ((n.descFactorial v : ℕ) : ℝ) := by
      calc ((n : ℝ) / 2) ^ v ≤ ((n - k : ℕ) : ℝ) ^ v := pow_le_pow_left₀ (by positivity) hnk_ge v
        _ = (((n - k) ^ v : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((n.descFactorial v : ℕ) : ℝ) := by exact_mod_cast hdesc_ge
    have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hkv_pos : (1 : ℝ) ≤ ((k - v).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - v)
    have h2v : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hvk
    have hinv : (n : ℝ) ^ (-(v : ℝ)) = ((n : ℝ) ^ v)⁻¹ := by
      rw [Real.rpow_neg hn0.le, Real.rpow_natCast]
    rw [hinv, div_le_iff₀ hck_pos]
    have h1 : ((n : ℝ) / 2) ^ v * (((n - v).choose (k - v) : ℕ) : ℝ) ≤
        ((k.factorial : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := by
      calc ((n : ℝ) / 2) ^ v * (((n - v).choose (k - v) : ℕ) : ℝ)
          ≤ ((n.descFactorial v : ℕ) : ℝ) * (((n - v).choose (k - v) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hdesc_R_ge (Nat.cast_nonneg _)
        _ ≤ ((n.descFactorial v : ℕ) : ℝ) * ((k - v).factorial : ℝ) *
              (((n - v).choose (k - v) : ℕ) : ℝ) := by
            have h2 : ((n.descFactorial v : ℕ) : ℝ) * 1 ≤
                ((n.descFactorial v : ℕ) : ℝ) * ((k - v).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hkv_pos (Nat.cast_nonneg _)
            rw [mul_one] at h2
            exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = ((k.factorial : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) := hdesc_R.symm
    have h2 : (((n - v).choose (k - v) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ v * ((k.factorial : ℕ) : ℝ) * ((n : ℝ) ^ v)⁻¹ * ((n.choose k : ℕ) : ℝ) := by
      rw [div_pow] at h1
      have hnv_pos : (0 : ℝ) < (n : ℝ) ^ v := by positivity
      have h2v_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ v * ((n : ℝ) ^ v)⁻¹ by
        positivity)
      have hsimp : (2 : ℝ) ^ v * ((n : ℝ) ^ v)⁻¹ *
          ((n : ℝ) ^ v / (2 : ℝ) ^ v * (((n - v).choose (k - v) : ℕ) : ℝ)) =
          (((n - v).choose (k - v) : ℕ) : ℝ) := by
        field_simp [hnv_pos.ne', h2v_pos.ne']
      rw [hsimp] at hmul
      linarith
    have hcast : ((2 ^ k * k.factorial : ℕ) : ℝ) = (2 : ℝ) ^ k * ((k.factorial : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    calc (((n - v).choose (k - v) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ v * ((k.factorial : ℕ) : ℝ) * ((n : ℝ) ^ v)⁻¹ * ((n.choose k : ℕ) : ℝ) := h2
      _ ≤ (2 : ℝ) ^ k * ((k.factorial : ℕ) : ℝ) * ((n : ℝ) ^ v)⁻¹ * ((n.choose k : ℕ) : ℝ) := by
          gcongr

end PairCountingUnderRestriction

end Cslib.Circuits.Boolean.RossmanKClique
