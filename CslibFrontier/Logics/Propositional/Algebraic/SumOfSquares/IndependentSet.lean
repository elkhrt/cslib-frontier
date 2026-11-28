/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-of-Squares Axioms and `p`-Biased Fourier Factorization for Independent Set

Defines the standard polynomial system encoding `0`–`1` independent-set indicators of a finite
simple graph `G : SimpleGraph (Fin n)` over `ℝ`, links independent sets to
`Cslib.Logic.PL.SOS.PseudoExpectation` and `Cslib.Logic.PL.SOS.RefutableInDegree`, and proves the
exact `p`-biased Fourier-character subset-sum factorization yielding the independent-set indicator.

## Main definitions

* `CslibFrontier.Logic.PL.SOS.indSetAxioms`: Booleanity (`x_i² - x_i`) and edge-exclusion
  (`x_i · x_j`) polynomial axioms for independent sets of `G`.
* `CslibFrontier.Logic.PL.SOS.pBiasedChar`: the `p`-biased Fourier character on a Boolean edge
  indicator.

## Main results

* `CslibFrontier.Logic.PL.SOS.eval_indSetAxioms_eq_zero_of_isIndepSet`: every independent set is a
  common zero of `indSetAxioms G`.
* `CslibFrontier.Logic.PL.SOS.indSetPseudoExpectation_of_isIndepSet`: degree-`d`
  `PseudoExpectation` induced by an independent set, with objective value `|I|`
  (`indSetPseudoExpectation_objective`) and refutation lower bound
  (`not_refutableInDegree_indSetAxioms`).
* `CslibFrontier.Logic.PL.SOS.sum_edgesWithin_pBiased_eq_indSetIndicator`: exact `p`-biased
  Fourier sum over all edge subsets within `S` equals
  `(1 - p)^{-|binom(S, 2)|} · 1[S is an independent set in G]`.
-/

public section

namespace CslibFrontier.Logic.PL.SOS

open MvPolynomial

/-- Polynomial axioms encoding `0`–`1` indicators of independent sets in a finite simple graph `G`:
`x_i² - x_i = 0` for every vertex `i` and `x_i · x_j = 0` for every adjacent pair `(i, j)`. -/
noncomputable def indSetAxioms {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (MvPolynomial (Fin n) ℝ) := by
  classical
  let boolAxioms : List (MvPolynomial (Fin n) ℝ) :=
    (List.finRange n).map fun i => X i ^ 2 - X i
  let edgeAxioms : List (MvPolynomial (Fin n) ℝ) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j =>
        if G.Adj i j then some (X i * X j) else none
  exact boolAxioms ++ edgeAxioms

/-- The `0`–`1` indicator vector `Fin n → ℝ` of a vertex subset `I`. -/
def indSetIndicatorVec {n : ℕ} (I : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ I then 1 else 0

/-- Every independent set `I` of `G` is a common zero of `indSetAxioms G`. -/
theorem eval_indSetAxioms_eq_zero_of_isIndepSet {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    ∀ f ∈ indSetAxioms G, MvPolynomial.eval (indSetIndicatorVec I) f = 0 := by
  classical
  intro f hf
  simp only [indSetAxioms, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filterMap] at hf
  rcases hf with ⟨i, rfl⟩ | ⟨i, j, hij⟩
  · simp only [map_sub, map_pow, eval_X, indSetIndicatorVec]
    by_cases hi : i ∈ I <;> simp [hi]
  · split_ifs at hij with hadj
    injection hij with hEq
    subst hEq
    simp only [map_mul, eval_X, indSetIndicatorVec]
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · exact False.elim (hI hi hj (G.ne_of_adj hadj) hadj)
      · simp [hi, hj]
    · simp [hi]

/-- Degree-`d` sum-of-squares pseudo-expectation for `indSetAxioms G` induced by an independent
set `I`. -/
noncomputable def indSetPseudoExpectation_of_isIndepSet {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) (d : ℕ) :
    Cslib.Logic.PL.SOS.PseudoExpectation (indSetAxioms G) d :=
  Cslib.Logic.PL.SOS.PseudoExpectation.ofEval (indSetIndicatorVec I)
    (eval_indSetAxioms_eq_zero_of_isIndepSet hI)

/-- Objective value `Ẽ[∑_i x_i]` of the independent-set pseudo-expectation equals `|I|`. -/
theorem indSetPseudoExpectation_objective {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) (d : ℕ) :
    (indSetPseudoExpectation_of_isIndepSet G hI d).toLinearMap
      (∑ i : Fin n, MvPolynomial.X i) = (I.card : ℝ) := by
  simp only [indSetPseudoExpectation_of_isIndepSet,
    Cslib.Logic.PL.SOS.PseudoExpectation.ofEval_apply, map_sum, eval_X, indSetIndicatorVec,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Existence of an independent set rules out any degree-`d` SoS refutation of `indSetAxioms G`. -/
theorem not_refutableInDegree_indSetAxioms {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) (d : ℕ) :
    ¬ Cslib.Logic.PL.SOS.RefutableInDegree (indSetAxioms G) d :=
  (indSetPseudoExpectation_of_isIndepSet G hI d).not_refutableInDegree

/-- The `p`-biased Fourier character on a Boolean indicator:
`χ(true) = √((1 - p) / p)` and `χ(false) = -√(p / (1 - p))`. -/
noncomputable def pBiasedChar (p : ℝ) (b : Bool) : ℝ :=
  if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

/-- Product of `p`-biased Fourier characters over an edge subset `H` in a simple graph `G`. -/
noncomputable def pBiasedEdgeSetChar {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n))
    (H : Finset (Sym2 (Fin n))) : ℝ := by
  classical
  exact ∏ e ∈ H, pBiasedChar p (decide (e ∈ G.edgeSet))

/-- Non-diagonal unordered vertex pairs contained inside `S`, i.e. `binom(S, 2)`. -/
def edgesWithin {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S

/-- Exact `p`-biased Fourier-basis factorization over `binom(S, 2)`:
`∑_{H ⊆ binom(S, 2)} (-√(p / (1 - p)))^{|H|} χ_H(G) = (1 - p)^{-|binom(S, 2)|} · 1[S is IS]`. -/
theorem sum_edgesWithin_pBiased_eq_indSetIndicator {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∑ H ∈ (edgesWithin S).powerset,
        (-Real.sqrt (p / (1 - p))) ^ H.card * pBiasedEdgeSetChar p G H =
      (1 - p)⁻¹ ^ (edgesWithin S).card *
        by classical exact if G.IsIndepSet (S : Set (Fin n)) then (1 : ℝ) else 0 := by
  classical
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let f : Sym2 (Fin n) → ℝ := fun e =>
    (-Real.sqrt (p / (1 - p))) * pBiasedChar p (decide (e ∈ G.edgeSet))
  have hterm : ∀ H ∈ (edgesWithin S).powerset,
      (-Real.sqrt (p / (1 - p))) ^ H.card * pBiasedEdgeSetChar p G H = ∏ e ∈ H, f e := by
    intro H _
    rw [pBiasedEdgeSetChar, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add]
  have hfactor : ∀ e ∈ edgesWithin S,
      1 + f e = if e ∈ G.edgeSet then 0 else (1 - p)⁻¹ := by
    intro e _
    simp only [f, pBiasedChar]
    by_cases he : e ∈ G.edgeSet
    · simp only [he, decide_true, ↓reduceIte, neg_mul]
      rw [← Real.sqrt_mul (div_nonneg hp0.le h1p.le)]
      have hprod : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp
      rw [hprod, Real.sqrt_one, add_neg_cancel]
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul_neg]
      rw [Real.mul_self_sqrt (div_nonneg hp0.le h1p.le)]
      field_simp
      ring
  rw [Finset.prod_congr rfl hfactor]
  by_cases hIS : G.IsIndepSet (S : Set (Fin n))
  · simp only [hIS, ↓reduceIte, mul_one]
    have hnone : ∀ e ∈ edgesWithin S, e ∉ G.edgeSet := by
      intro e he hmem
      simp only [edgesWithin, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine Sym2.ind (fun u v => ?_) e he.1 he.2 hmem
      intro hnd huv hadj
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      exact hIS (huv u (Sym2.mem_mk_left u v)) (huv v (Sym2.mem_mk_right u v)) hne hadj
    rw [Finset.prod_congr rfl fun e he =>
        ite_eq_right_iff.mpr fun h => absurd h (hnone e he),
      Finset.prod_const]
  · simp only [hIS, ↓reduceIte, mul_zero]
    have hex : ∃ e ∈ edgesWithin S, e ∈ G.edgeSet := by
      rw [SimpleGraph.IsIndepSet, Set.Pairwise] at hIS
      push Not at hIS
      obtain ⟨u, hu, v, hv, hne, hadj⟩ := hIS
      refine ⟨s(u, v), ?_, hadj⟩
      simp only [edgesWithin, Finset.mem_filter, Finset.mem_univ, true_and,
        Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨hne, hu, hv⟩
    obtain ⟨e₀, he₀, he₀G⟩ := hex
    exact Finset.prod_eq_zero he₀ (ite_eq_left_iff.mpr fun h => absurd he₀G h)

end CslibFrontier.Logic.PL.SOS
