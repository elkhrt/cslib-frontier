/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams refutations, pseudo-expectations, and local-consistency distributions

The **Sherali–Adams** lift-and-project proof system refutes a system of polynomial inequalities
`f ≥ 0` (`f ∈ I`) and polynomial equations `g = 0` (`g ∈ E`, typically the Boolean axioms
`X v ^ 2 - X v = 0`) over a linearly ordered commutative ring `R` by exhibiting an identity

`∑ⱼ hⱼ gⱼ + ∑ₖ cₖ · J(Aₖ, Bₖ) · pₖ = -1`

where `gⱼ ∈ E`, `cₖ ≥ 0`, `Aₖ` and `Bₖ` are disjoint finite sets of variables forming the
**conical junta** `J(Aₖ, Bₖ) = (∏ v ∈ Aₖ, X v) * (∏ v ∈ Bₖ, (1 - X v))`, and each `pₖ` is either
`1` or a constraint `f ∈ I`. The formal degree of a term is `#Aₖ + #Bₖ` for a pure junta and
`#Aₖ + #Bₖ + deg f` for a lifted constraint, and every equation term `hⱼ gⱼ` has total degree at
most `d`. The **size** of a refutation counts its conical-junta terms.

The dual objects are degree-`d` **Sherali–Adams pseudo-expectations**
(`Cslib.Logic.PL.SheraliAdams.PseudoExpectation`): linear functionals `Ẽ : MvPolynomial V R →ₗ[R] R`
with `Ẽ 1 = 1`, `Ẽ (J(A, B)) ≥ 0` for disjoint `A, B` with `#A + #B ≤ d`,
`Ẽ (J(A, B) * f) ≥ 0` for `f ∈ I` with `#A + #B + deg f ≤ d`, and `Ẽ (q * g) = 0` for `g ∈ E`
with `deg (q * g) ≤ d`. Existence of a degree-`d` pseudo-expectation rules out degree-`d`
refutations (`PseudoExpectation.not_refutableInDegree`), and evaluating at a feasible point yields
soundness for polynomial systems and CNF formulas (`RefutableInDegree.not_exists_eval`,
`not_satisfiable_of_refutableInDegree`).

On the Boolean hypercube `{0, 1}^V`, multilinear reduction modulo `X v ^ 2 - X v` preserves total
degree and shows that every polynomial vanishing on `{0, 1}^V` is a degree-preserving linear
combination of the Boolean axioms (`exists_eqTerms_of_eval_bitPoint_eq_zero`). This yields a
semantic characterization of Sherali–Adams refutations over `{0, 1}^V`
(`RefutableInDegree.of_eval_bitPoint`).

This module establishes the exact bridges between Sherali–Adams and Sum-of-Squares:
* When box constraints `X v, 1 - X v` lie in `I`, degree-`d` Positivstellensatz / Sum-of-Squares
  simulates degree-`d` Sherali–Adams with no degree overhead (`RefutableInDegree.psatz`), and every
  degree-`d` Positivstellensatz pseudo-expectation induces a degree-`d` Sherali–Adams
  pseudo-expectation (`PseudoExpectation.ofPsatz`).
* Over pure polynomial equations containing the Boolean axioms, degree-`2d` Sum-of-Squares
  simulates degree-`d` Sherali–Adams (`RefutableInDegree.toSOS_of_boolAxioms`), and every
  degree-`2d` Sum-of-Squares pseudo-expectation induces a degree-`d` Sherali–Adams
  pseudo-expectation (`PseudoExpectation.ofSOS`).

Finally, **locally consistent distribution families** (`LocalDistFamily V R d`) — families of
probability distributions on assignments to subsets of at most `d` variables that agree on all
marginals — exactly characterize degree-`d` Sherali–Adams pseudo-expectations on the Boolean
hypercube:
* Every `LocalDistFamily` defines a multilinear linear functional `toLinearMap` agreeing with local
  expectations on all polynomials supported on at most `d` variables (`toLinearMap_eq_expect`),
  unconditionally annihilating the Boolean axioms (`toLinearMap_mul_boolAxiom`), and producing valid
  Sherali–Adams pseudo-expectations under local nonnegativity criteria
  (`LocalDistFamily.toSAPseudoExpectation`, `LocalDistFamily.toSAPseudoExpectation_of_localNonneg`,
  `LocalDistFamily.toSAPseudoExpectation_cnf`).
* Conversely, every degree-`d` Sherali–Adams pseudo-expectation over the Boolean axioms induces a
  `LocalDistFamily` (`PseudoExpectation.toLocalDistFamily`) whose canonical linear map agrees with
  it on all polynomials of degree at most `d`
  (`PseudoExpectation.toLocalDistFamily_toLinearMap_eq`).
* When the multilinear moment matrix of a `LocalDistFamily` is positive semidefinite on subsets of
  size at most `d / 2`, `toLinearMap` yields a degree-`d` Sum-of-Squares pseudo-expectation
  (`LocalDistFamily.toSOSPseudoExpectation`).

## Main definitions

* `Cslib.Logic.PL.SheraliAdams.junta`: the Boolean conical junta
  `(∏ v ∈ A, X v) * ∏ v ∈ B, (1 - X v)`.
* `Cslib.Logic.PL.SheraliAdams.multilinearize`: multilinear reduction of polynomials on `{0, 1}^V`.
* `Cslib.Logic.PL.SheraliAdams.Term`, `Cslib.Logic.PL.SheraliAdams.Refutation`,
  `Cslib.Logic.PL.SheraliAdams.RefutableInDegree`, `Cslib.Logic.PL.SheraliAdams.RefutableInSize`:
  Sherali–Adams refutations, degree, and term-count size.
* `Cslib.Logic.PL.SheraliAdams.PseudoExpectation`: degree-`d` Sherali–Adams pseudo-expectations.
* `Cslib.Logic.PL.SheraliAdams.LocalDistFamily`: `d`-wise locally consistent distribution families.

## Main results

* `Cslib.Logic.PL.SheraliAdams.exists_eqTerms_of_eval_bitPoint_eq_zero`: degree-preserving Boolean
  ideal membership for polynomials vanishing on `{0, 1}^V`.
* `Cslib.Logic.PL.SheraliAdams.PseudoExpectation.not_refutableInDegree`,
  `Cslib.Logic.PL.SheraliAdams.RefutableInDegree.not_exists_eval`,
  `Cslib.Logic.PL.SheraliAdams.not_satisfiable_of_refutableInDegree`: weak duality and soundness.
* `Cslib.Logic.PL.SheraliAdams.RefutableInDegree.psatz`,
  `Cslib.Logic.PL.SheraliAdams.PseudoExpectation.ofPsatz`,
  `Cslib.Logic.PL.SheraliAdams.RefutableInDegree.toSOS_of_boolAxioms`,
  `Cslib.Logic.PL.SheraliAdams.PseudoExpectation.ofSOS`: simulations and pseudo-expectation bridges
  between Sherali–Adams and Sum-of-Squares.
* `Cslib.Logic.PL.SheraliAdams.LocalDistFamily.toLinearMap_eq_expect`,
  `Cslib.Logic.PL.SheraliAdams.LocalDistFamily.toSAPseudoExpectation_of_localNonneg`,
  `Cslib.Logic.PL.SheraliAdams.PseudoExpectation.toLocalDistFamily`,
  `Cslib.Logic.PL.SheraliAdams.PseudoExpectation.toLocalDistFamily_toLinearMap_eq`,
  `Cslib.Logic.PL.SheraliAdams.LocalDistFamily.toSOSPseudoExpectation`: local-consistency criteria
  for Sherali–Adams and Sum-of-Squares pseudo-expectations.
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset Cslib.BitString

/-! ### Boolean conical juntas -/

section Junta

variable {V R : Type*} [CommRing R]

/-- The **Boolean conical junta** (extended monomial) associated to positive variables `A` and
negative variables `B`: `(∏ v ∈ A, X v) * ∏ v ∈ B, (1 - X v)`. -/
@[expose] noncomputable def junta (A B : Finset V) : MvPolynomial V R :=
  (∏ v ∈ A, X v) * ∏ v ∈ B, (1 - X v)

/-- The conical junta on empty sets is `1`. -/
@[simp] theorem junta_empty_empty : (junta (∅ : Finset V) ∅ : MvPolynomial V R) = 1 := by
  simp [junta]

/-- Value of a conical junta at any point `z : V → R`. -/
theorem eval_junta (z : V → R) (A B : Finset V) :
    eval z (junta A B : MvPolynomial V R) = (∏ v ∈ A, z v) * ∏ v ∈ B, (1 - z v) := by
  simp [junta, map_mul, map_prod]

/-- On the Boolean hypercube `{0, 1}^V`, `junta A B` is the indicator of the partial assignment
setting every `v ∈ A` to `true` and every `v ∈ B` to `false`. -/
theorem eval_bitPoint_junta (x : V → Bool) (A B : Finset V) :
    eval (bitPoint x) (junta A B : MvPolynomial V R) =
      if (∀ v ∈ A, x v = true) ∧ (∀ v ∈ B, x v = false) then 1 else 0 := by
  classical
  rw [eval_junta]
  split_ifs with h
  · rw [Finset.prod_eq_one fun v hv => by simp [bitPoint, h.1 v hv],
        Finset.prod_eq_one fun v hv => by simp [bitPoint, h.2 v hv], mul_one]
  · rw [not_and_or] at h
    rcases h with hA | hB
    · push Not at hA
      obtain ⟨v, hv, hxv⟩ := hA
      have hfalse : x v = false := by cases hx : x v <;> simp_all
      rw [Finset.prod_eq_zero hv (by simp [bitPoint, hfalse]), zero_mul]
    · push Not at hB
      obtain ⟨v, hv, hxv⟩ := hB
      have htrue : x v = true := by cases hx : x v <;> simp_all
      rw [Finset.prod_eq_zero hv (by simp [bitPoint, htrue]), mul_zero]

/-- On the unit cube `[0, 1]^V` of an ordered ring, every conical junta is nonnegative. -/
theorem eval_junta_nonneg [LinearOrder R] [IsOrderedRing R] {z : V → R}
    (hz0 : ∀ v, 0 ≤ z v) (hz1 : ∀ v, z v ≤ 1) (A B : Finset V) :
    0 ≤ eval z (junta A B : MvPolynomial V R) := by
  rw [eval_junta]
  exact mul_nonneg (Finset.prod_nonneg fun v _ => hz0 v)
    (Finset.prod_nonneg fun v _ => sub_nonneg.2 (hz1 v))

/-- The total degree of `junta A B` is at most `#A + #B`. -/
theorem totalDegree_junta_le (A B : Finset V) :
    (junta A B : MvPolynomial V R).totalDegree ≤ #A + #B := by
  have hX (v : V) : (X v : MvPolynomial V R).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans (by simp)
  have h1X (v : V) : (1 - X v : MvPolynomial V R).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (hX v))
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => hX v).trans (by simp)
  · exact (totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => h1X v).trans (by simp)

private theorem vars_X_le {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).vars ⊆ {v} := by
  classical
  intro u hu
  obtain ⟨m, hm, hum⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [X, support_monomial] at hm
  split_ifs at hm with h1
  · exact absurd hm (Finset.notMem_empty m)
  · obtain rfl := Finset.mem_singleton.1 hm
    exact Finset.mem_singleton.2 ((Finsupp.mem_support_single u v 1).1 hum).1

/-- Every variable appearing in `junta A B` belongs to `A ∪ B`. -/
theorem vars_junta_subset [DecidableEq V] (A B : Finset V) :
    (junta A B : MvPolynomial V R).vars ⊆ A ∪ B := by
  refine (vars_mul _ _).trans (union_subset_union ?_ ?_)
  · refine (vars_prod (s := A) _).trans (biUnion_subset.2 fun v hv => ?_)
    exact (vars_X_le v).trans (singleton_subset_iff.2 hv)
  · refine (vars_prod (s := B) _).trans (biUnion_subset.2 fun v hv => ?_)
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · simp
    · exact (vars_X_le v).trans (singleton_subset_iff.2 hv)

/-- The variables of `S` assigned `true` by a local assignment `α : S → Bool`. -/
@[expose] def posSet [DecidableEq V] (S : Finset V) (α : S → Bool) : Finset V :=
  S.attach.filter (fun v => α v = true) |>.map ⟨Subtype.val, Subtype.val_injective⟩

/-- The variables of `S` assigned `false` by a local assignment `α : S → Bool`. -/
@[expose] def negSet [DecidableEq V] (S : Finset V) (α : S → Bool) : Finset V :=
  S.attach.filter (fun v => α v = false) |>.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_posSet [DecidableEq V] {S : Finset V} {α : S → Bool} {v : V} :
    v ∈ posSet S α ↔ ∃ h : v ∈ S, α ⟨v, h⟩ = true := by
  simp [posSet]

theorem mem_negSet [DecidableEq V] {S : Finset V} {α : S → Bool} {v : V} :
    v ∈ negSet S α ↔ ∃ h : v ∈ S, α ⟨v, h⟩ = false := by
  simp [negSet]

theorem disjoint_posSet_negSet [DecidableEq V] (S : Finset V) (α : S → Bool) :
    Disjoint (posSet S α) (negSet S α) := by
  rw [Finset.disjoint_left]
  intro v hp hn
  obtain ⟨h, h1⟩ := mem_posSet.1 hp
  obtain ⟨_, h2⟩ := mem_negSet.1 hn
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem posSet_union_negSet [DecidableEq V] (S : Finset V) (α : S → Bool) :
    posSet S α ∪ negSet S α = S := by
  ext v
  simp only [mem_union, mem_posSet, mem_negSet]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hv
    cases h : α ⟨v, hv⟩
    · exact Or.inr ⟨hv, h⟩
    · exact Or.inl ⟨hv, h⟩

theorem card_posSet_add_card_negSet [DecidableEq V] (S : Finset V) (α : S → Bool) :
    #(posSet S α) + #(negSet S α) = #S := by
  rw [← Finset.card_union_of_disjoint (disjoint_posSet_negSet S α), posSet_union_negSet]

/-- The junta of a local assignment `α : S → Bool` written as a product over `S`. -/
theorem junta_posSet_negSet_eq_prod [DecidableEq V] (S : Finset V) (α : S → Bool) :
    (junta (posSet S α) (negSet S α) : MvPolynomial V R) =
      ∏ v ∈ S.attach, if α v then X v.1 else 1 - X v.1 := by
  rw [junta, posSet, negSet, prod_map, prod_map]
  simp only [Function.Embedding.coeFn_mk]
  have hdisj : Disjoint (S.attach.filter fun v => α v = true)
      (S.attach.filter fun v => α v = false) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  have hunion : S.attach.filter (fun v => α v = true) ∪
      S.attach.filter (fun v => α v = false) = S.attach := by
    ext v
    simp only [mem_union, mem_filter, mem_attach, true_and]
    cases α v <;> simp
  have h1 : ∏ v ∈ S.attach.filter (fun v => α v = true), (X v.1 : MvPolynomial V R) =
      ∏ v ∈ S.attach.filter (fun v => α v = true), if α v then X v.1 else 1 - X v.1 :=
    prod_congr rfl fun v hv => by simp [(mem_filter.1 hv).2]
  have h2 : ∏ v ∈ S.attach.filter (fun v => α v = false), (1 - X v.1 : MvPolynomial V R) =
      ∏ v ∈ S.attach.filter (fun v => α v = false), if α v then X v.1 else 1 - X v.1 :=
    prod_congr rfl fun v hv => by simp [(mem_filter.1 hv).2]
  rw [h1, h2, ← prod_union hdisj, hunion]

/-- **Partition of unity**: summing the conical juntas of all local assignments to `S` gives `1`
identically in `MvPolynomial V R`. -/
theorem sum_junta_eq_one [DecidableEq V] (S : Finset V) :
    ∑ α : S → Bool, (junta (posSet S α) (negSet S α) : MvPolynomial V R) = 1 := by
  simp_rw [junta_posSet_negSet_eq_prod]
  have h := (Fintype.prod_sum (fun (v : S) (b : Bool) =>
    (if b then X v.1 else 1 - X v.1 : MvPolynomial V R))).symm
  rw [← univ_eq_attach]
  exact h.trans (Finset.prod_eq_one fun v _ => by simp)

/-- Restrict a local assignment `α : S → Bool` to a subset `T ⊆ S`. -/
@[expose] def restrictLocal {T S : Finset V} (hTS : T ⊆ S) (α : S → Bool) : T → Bool :=
  fun t => α ⟨t.1, hTS t.2⟩

/-- **Marginalization identity for conical juntas**: summing the conical juntas on `S` over all
local assignments extending `β : T → Bool` gives the conical junta of `β` identically in
`MvPolynomial V R`. -/
theorem sum_junta_marginal [DecidableEq V] {T S : Finset V} (hTS : T ⊆ S) (β : T → Bool) :
    ∑ α : S → Bool with restrictLocal hTS α = β,
        (junta (posSet S α) (negSet S α) : MvPolynomial V R) =
      junta (posSet T β) (negSet T β) := by
  let D : Finset V := S \ T
  let e : (D → Bool) ≃ {α : S → Bool // restrictLocal hTS α = β} :=
    { toFun := fun γ =>
        ⟨fun s => if h : s.1 ∈ T then β ⟨s.1, h⟩ else γ ⟨s.1, mem_sdiff.2 ⟨s.2, h⟩⟩, by
          funext t
          simp [restrictLocal, t.2]⟩
      invFun := fun α d => α.1 ⟨d.1, (mem_sdiff.1 d.2).1⟩
      left_inv := fun γ => by
        funext d
        simp [(mem_sdiff.1 d.2).2]
      right_inv := fun α => by
        ext s
        by_cases h : s.1 ∈ T
        · have := congrFun α.2 ⟨s.1, h⟩
          simpa [restrictLocal, h] using this.symm
        · simp [h] }
  rw [← Finset.sum_coe_sort (univ.filter fun α : S → Bool => restrictLocal hTS α = β)]
  let e' : (D → Bool) ≃ {α // α ∈ univ.filter fun α : S → Bool => restrictLocal hTS α = β} :=
    e.trans (Equiv.subtypeEquivRight fun _ => by simp)
  rw [← Equiv.sum_comp e']
  have hterm (γ : D → Bool) :
      (junta (posSet S (e' γ).1) (negSet S (e' γ).1) : MvPolynomial V R) =
        junta (posSet T β) (negSet T β) * junta (posSet D γ) (negSet D γ) := by
    rw [junta_posSet_negSet_eq_prod, junta_posSet_negSet_eq_prod, junta_posSet_negSet_eq_prod]
    have hsplit : S = T ∪ D := (Finset.union_sdiff_of_subset hTS).symm
    have hdisj : Disjoint T D := disjoint_sdiff
    have hS : ∏ v ∈ S.attach, (if (e' γ).1 v then X v.1 else 1 - X v.1 : MvPolynomial V R) =
        ∏ v ∈ S, if h : v ∈ T then (if β ⟨v, h⟩ then X v else 1 - X v)
          else if hD : v ∈ D then (if γ ⟨v, hD⟩ then X v else 1 - X v) else 1 := by
      rw [← Finset.prod_attach (s := S)]
      refine prod_congr rfl fun v _ => ?_
      change (if (if h : v.1 ∈ T then β ⟨v.1, h⟩ else γ ⟨v.1, mem_sdiff.2 ⟨v.2, h⟩⟩)
        then X v.1 else 1 - X v.1) = _
      by_cases hv : v.1 ∈ T
      · simp [hv]
      · have hvD : v.1 ∈ D := mem_sdiff.2 ⟨v.2, hv⟩
        simp [hv, hvD]
    rw [hS, hsplit, prod_union hdisj]
    congr 1
    · rw [← Finset.prod_attach (s := T)]
      exact prod_congr rfl fun v _ => by simp [v.2]
    · rw [← Finset.prod_attach (s := D)]
      exact prod_congr rfl fun v _ => by
        have hvT : v.1 ∉ T := (mem_sdiff.1 v.2).2
        simp [hvT, v.2]
  simp_rw [hterm, ← mul_sum, sum_junta_eq_one, mul_one]

/-- The local assignment on `A ∪ B` (for disjoint `A, B`) mapping `A` to `true` and `B` to
`false`. -/
@[expose] def juntaAssign [DecidableEq V] (A B : Finset V) : (A ∪ B : Finset V) → Bool :=
  fun v => decide (v.1 ∈ A)

theorem posSet_juntaAssign [DecidableEq V] {A B : Finset V} :
    posSet (A ∪ B) (juntaAssign A B) = A := by
  ext v
  simp only [mem_posSet, juntaAssign, decide_eq_true_eq]
  exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨mem_union_left B hv, hv⟩⟩

theorem negSet_juntaAssign [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) :
    negSet (A ∪ B) (juntaAssign A B) = B := by
  ext v
  simp only [mem_negSet, juntaAssign, decide_eq_false_iff_not, mem_union]
  constructor
  · rintro ⟨hv | hv, hnot⟩
    · exact absurd hv hnot
    · exact hv
  · intro hv
    exact ⟨Or.inr hv, Finset.disjoint_right.1 hAB hv⟩

/-- **Complement of a conical junta**: for disjoint `A` and `B`, `1 - junta A B` is the sum of the
conical juntas of all other local assignments to `A ∪ B`. -/
theorem one_sub_junta_eq_sum [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) :
    (1 - junta A B : MvPolynomial V R) =
      ∑ α ∈ univ.erase (juntaAssign A B), junta (posSet (A ∪ B) α) (negSet (A ∪ B) α) := by
  have h1 := sum_junta_eq_one (R := R) (A ∪ B)
  rw [← Finset.add_sum_erase _ _ (mem_univ (juntaAssign A B)),
    posSet_juntaAssign, negSet_juntaAssign hAB] at h1
  exact (eq_sub_of_add_eq' h1).symm

end Junta

/-! ### Multilinearization and degree-preserving Boolean ideal membership -/

section Multilinear

variable {V R : Type*} [CommRing R]

/-- The squarefree reduction of a monomial exponent `m : V →₀ ℕ`: keep each variable in
`m.support` with exponent `1`. -/
@[expose] noncomputable def squarefreeMonomial (m : V →₀ ℕ) : V →₀ ℕ :=
  ∑ v ∈ m.support, Finsupp.single v 1

theorem squarefreeMonomial_apply [DecidableEq V] (m : V →₀ ℕ) (v : V) :
    squarefreeMonomial m v = if v ∈ m.support then 1 else 0 := by
  rw [squarefreeMonomial]
  induction m.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases h : a = v
    · subst h
      simp [ha]
    · simp [h, Ne.symm h]

theorem support_squarefreeMonomial (m : V →₀ ℕ) : (squarefreeMonomial m).support = m.support := by
  classical
  ext v
  simp [Finsupp.mem_support_iff, squarefreeMonomial_apply]

theorem squarefreeMonomial_le_one (m : V →₀ ℕ) (v : V) : squarefreeMonomial m v ≤ 1 := by
  classical
  rw [squarefreeMonomial_apply]
  split_ifs <;> omega

theorem squarefreeMonomial_eq_self_of_le_one {m : V →₀ ℕ} (hm : ∀ v, m v ≤ 1) :
    squarefreeMonomial m = m := by
  classical
  ext v
  rw [squarefreeMonomial_apply]
  by_cases hv : v ∈ m.support
  · rw [ite_eq_left hv]
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    have hle := hm v
    omega
  · rw [ite_eq_right hv]
    exact (Finsupp.notMem_support_iff.1 hv).symm

theorem degree_squarefreeMonomial (m : V →₀ ℕ) : (squarefreeMonomial m).degree = #m.support := by
  simp [squarefreeMonomial, map_sum]

theorem degree_squarefreeMonomial_le (m : V →₀ ℕ) : (squarefreeMonomial m).degree ≤ m.degree := by
  rw [degree_squarefreeMonomial]
  change #m.support ≤ ∑ v ∈ m.support, m v
  calc #m.support = ∑ _v ∈ m.support, 1 := by simp
    _ ≤ ∑ v ∈ m.support, m v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

private theorem prod_X_eq_monomial (S : Finset V) :
    (∏ v ∈ S, (X v : MvPolynomial V R)) = monomial (∑ v ∈ S, Finsupp.single v 1) 1 := by
  rw [monomial_sum_one]; rfl

/-- **Multilinearization** on `MvPolynomial V R`: reduce every monomial `X ^ m` modulo the Boolean
axioms `X v ^ 2 - X v` to the squarefree monomial `∏ v ∈ m.support, X v`. -/
noncomputable def multilinearize : MvPolynomial V R →ₗ[R] MvPolynomial V R :=
  (basisMonomials V R).constr R fun m => monomial (squarefreeMonomial m) (1 : R)

theorem multilinearize_monomial (m : V →₀ ℕ) (c : R) :
    multilinearize (monomial m c) = monomial (squarefreeMonomial m) c := by
  rw [show monomial m c = c • basisMonomials V R m by simp [smul_monomial],
    map_smul, multilinearize, Module.Basis.constr_basis, smul_monomial, smul_eq_mul, mul_one]

theorem multilinearize_eq_sum (p : MvPolynomial V R) :
    multilinearize p = ∑ m ∈ p.support, monomial (squarefreeMonomial m) (p.coeff m) := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => multilinearize_monomial m _

/-- Every monomial in the support of `multilinearize p` is squarefree (exponent at most `1` in
every variable). -/
theorem coeff_multilinearize_eq_zero_of_gt_one (p : MvPolynomial V R) {n : V →₀ ℕ} {v : V}
    (hv : 1 < n v) : (multilinearize p).coeff n = 0 := by
  classical
  rw [multilinearize_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_monomial, ite_eq_right]
  intro h
  have := squarefreeMonomial_le_one m v
  rw [h] at this
  omega

/-- On the Boolean hypercube `{0, 1}^V`, `multilinearize p` agrees with `p` pointwise. -/
theorem eval_bitPoint_multilinearize (x : V → Bool) (p : MvPolynomial V R) :
    eval (bitPoint x) (multilinearize p) = eval (bitPoint x) p := by
  rw [multilinearize_eq_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [eval_monomial, Finsupp.prod]
  congr 1
  rw [support_squarefreeMonomial]
  refine Finset.prod_congr rfl fun v hv => ?_
  classical
  rw [squarefreeMonomial_apply, ite_eq_left hv, pow_one,
    bitVal_pow _ (Finsupp.mem_support_iff.1 hv)]

/-- **Uniqueness of multilinear polynomials on `{0, 1}^V`**: over any commutative ring, a
multilinear polynomial that vanishes at every Boolean point is identically zero. -/
theorem eq_zero_of_eval_bitPoint_eq_zero_of_multilinear {q : MvPolynomial V R}
    (hml : ∀ m ∈ q.support, ∀ v, m v ≤ 1) (hz : ∀ x : V → Bool, eval (bitPoint x) q = 0) :
    q = 0 := by
  classical
  by_contra hne
  have hsupp : q.support.Nonempty := support_nonempty.2 hne
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image q.support (fun n => #n.support) hsupp
  let x : V → Bool := fun v => decide (v ∈ m.support)
  have hzero := hz x
  rw [q.as_sum, map_sum] at hzero
  have heval_term (n : V →₀ ℕ) (hn : n ∈ q.support) :
      eval (bitPoint x) (monomial n (q.coeff n)) = if n = m then q.coeff m else 0 := by
    rw [eval_monomial]
    by_cases hsub : n.support ⊆ m.support
    · have hcard : #m.support ≤ #n.support := hmin n hn
      have hsuppeq : n.support = m.support := Finset.eq_of_subset_of_card_le hsub hcard
      have hnm : n = m := by
        rw [← squarefreeMonomial_eq_self_of_le_one (hml n hn),
          ← squarefreeMonomial_eq_self_of_le_one (hml m hm),
          squarefreeMonomial, squarefreeMonomial, hsuppeq]
      subst hnm
      rw [ite_eq_left rfl, Finsupp.prod, Finset.prod_eq_one fun v hv => ?_, mul_one]
      have hxv : x v = true := decide_eq_true hv
      simp [bitPoint, hxv]
    · rw [Finset.not_subset] at hsub
      obtain ⟨v, hvn, hvm⟩ := hsub
      have hne' : n ≠ m := fun h => hvm (h ▸ hvn)
      have hxv : x v = false := decide_eq_false hvm
      rw [ite_eq_right hne', Finsupp.prod, Finset.prod_eq_zero hvn ?_, mul_zero]
      simp [bitPoint, hxv, zero_pow (Finsupp.mem_support_iff.1 hvn)]
  rw [Finset.sum_congr rfl heval_term, Finset.sum_ite_eq', ite_eq_left hm] at hzero
  exact (mem_support_iff.1 hm) hzero

private theorem exists_eqTerms_monomial_sub_squarefree (m : V →₀ ℕ) (c : R) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (L.map fun p => p.1 * p.2).sum = monomial m c - monomial (squarefreeMonomial m) c ∧
      (∀ p ∈ L, p.2 ∈ SOS.Psatz.booleanAxioms V R) ∧
      (∀ p ∈ L, (p.1 * p.2).totalDegree ≤ m.degree) := by
  classical
  induction hd : m.degree using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hle : ∀ v, m v ≤ 1
    · refine ⟨[], ?_, by simp, by simp⟩
      simp [squarefreeMonomial_eq_self_of_le_one hle]
    · push Not at hle
      obtain ⟨v, hv⟩ := hle
      let m' : V →₀ ℕ := m - Finsupp.single v 2
      have hm_eq : m' + Finsupp.single v 2 = m := by
        ext u
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      let m1 : V →₀ ℕ := m' + Finsupp.single v 1
      have hsupp : m1.support = m.support := by
        ext u
        rw [← hm_eq]
        simp only [m1, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hsq : squarefreeMonomial m1 = squarefreeMonomial m := by
        simp only [squarefreeMonomial, hsupp]
      have hm1_deg : m1.degree < k := by
        rw [← hd, ← hm_eq]
        simp [m1, map_add]
      obtain ⟨L, hLsum, hLmem, hLdeg⟩ := ih m1.degree hm1_deg m1 rfl
      have hstep : monomial m' c * (X v ^ 2 - X v) = monomial m c - monomial m1 c := by
        rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
          mul_one, hm_eq]
      refine ⟨(monomial m' c, X v ^ 2 - X v) :: L, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, hLsum, hsq, hstep]
        ring
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v
        · exact hLmem p hp
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rw [hstep]
          have hdm : (monomial m c).totalDegree ≤ k :=
            (totalDegree_monomial_le m c).trans_eq hd
          have hdm1 : (monomial m1 c).totalDegree ≤ k :=
            (totalDegree_monomial_le m1 c).trans hm1_deg.le
          exact (totalDegree_sub _ _).trans (max_le hdm hdm1)
        · exact (hLdeg p hp).trans (by omega)

private theorem list_map_flatMap_sum {α β M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **Degree-preserving multilinear reduction**: for any polynomial `p`, `p - multilinearize p` is a
linear combination of the Boolean axioms `X v ^ 2 - X v` with every term of total degree at most
`p.totalDegree`. -/
theorem exists_eqTerms_sub_multilinearize (p : MvPolynomial V R) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (L.map fun q => q.1 * q.2).sum = p - multilinearize p ∧
      (∀ q ∈ L, q.2 ∈ SOS.Psatz.booleanAxioms V R) ∧
      (∀ q ∈ L, (q.1 * q.2).totalDegree ≤ p.totalDegree) := by
  classical
  have hpiece : ∀ m ∈ p.support, ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (L.map fun q => q.1 * q.2).sum = monomial m (p.coeff m) -
        monomial (squarefreeMonomial m) (p.coeff m) ∧
      (∀ q ∈ L, q.2 ∈ SOS.Psatz.booleanAxioms V R) ∧
      (∀ q ∈ L, (q.1 * q.2).totalDegree ≤ p.totalDegree) := fun m hm => by
    obtain ⟨L, hsum, hmem, hdeg⟩ := exists_eqTerms_monomial_sub_squarefree m (p.coeff m)
    exact ⟨L, hsum, hmem, fun q hq => (hdeg q hq).trans (le_totalDegree hm)⟩
  choose f hfsum hfmem hfdeg using hpiece
  let L := p.support.attach.toList.flatMap fun m => f m.1 m.2
  refine ⟨L, ?_, ?_, ?_⟩
  · have hmap : (L.map fun q => q.1 * q.2).sum =
        ∑ m ∈ p.support.attach, ((f m.1 m.2).map fun q => q.1 * q.2).sum := by
      rw [list_map_flatMap_sum, ← Finset.sum_map_toList]
    rw [hmap, Finset.sum_congr rfl fun m _ => hfsum m.1 m.2, Finset.sum_sub_distrib,
      Finset.sum_attach (f := fun m => monomial m (p.coeff m)),
      Finset.sum_attach (f := fun m => monomial (squarefreeMonomial m) (p.coeff m)),
      ← p.as_sum, ← multilinearize_eq_sum]
  · intro q hq
    obtain ⟨m, -, hqm⟩ := List.mem_flatMap.1 hq
    exact hfmem m.1 m.2 q hqm
  · intro q hq
    obtain ⟨m, -, hqm⟩ := List.mem_flatMap.1 hq
    exact hfdeg m.1 m.2 q hqm

/-- **Degree-preserving Boolean ideal membership**: over any commutative ring, every polynomial `p`
that vanishes on the Boolean hypercube `{0, 1}^V` is a linear combination of the Boolean axioms
`X v ^ 2 - X v` with every product of total degree at most `p.totalDegree`. -/
theorem exists_eqTerms_of_eval_bitPoint_eq_zero {p : MvPolynomial V R}
    (hp : ∀ x : V → Bool, eval (bitPoint x) p = 0) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (L.map fun q => q.1 * q.2).sum = p ∧
      (∀ q ∈ L, q.2 ∈ SOS.Psatz.booleanAxioms V R) ∧
      (∀ q ∈ L, (q.1 * q.2).totalDegree ≤ p.totalDegree) := by
  have hml0 : multilinearize p = 0 := by
    refine eq_zero_of_eval_bitPoint_eq_zero_of_multilinear (fun m hm v => ?_) fun x => ?_
    · by_contra hgt
      have hgt' : 1 < m v := by omega
      exact (mem_support_iff.1 hm) (coeff_multilinearize_eq_zero_of_gt_one p hgt')
    · rw [eval_bitPoint_multilinearize, hp x]
  obtain ⟨L, hsum, hmem, hdeg⟩ := exists_eqTerms_sub_multilinearize p
  rw [hml0, sub_zero] at hsum
  exact ⟨L, hsum, hmem, hdeg⟩

end Multilinear

/-! ### Sherali–Adams refutations and pseudo-expectations -/

section Refutation

variable {V R : Type*} [CommRing R]

private theorem totalDegree_listSum_le {L : List (MvPolynomial V R)} {d : ℕ}
    (hL : ∀ p ∈ L, p.totalDegree ≤ d) : L.sum.totalDegree ≤ d := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (hL p List.mem_cons_self)
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq)))

/-- One **Sherali–Adams term** `c · J(A, B) · p`: a pair of disjoint finite variable sets `(A, B)`,
a weight `c`, and an optional inequality factor `f ∈ I` (`none` represents the pure conical junta
`c · J(A, B)`). -/
structure Term (V R : Type*) [CommRing R] where
  /-- Positive variables `A` multiplied as `X v`. -/
  pos : Finset V
  /-- Negative variables `B` multiplied as `1 - X v`. -/
  neg : Finset V
  /-- `A` and `B` are disjoint. -/
  disjoint : Disjoint pos neg
  /-- The nonnegative scalar weight `c`. -/
  weight : R
  /-- Optional inequality constraint factor `f ∈ I` (`none` stands for `1`). -/
  factor : Option (MvPolynomial V R)

namespace Term

/-- The polynomial `C c * junta pos neg * f` (or `C c * junta pos neg` when `factor = none`). -/
@[expose] noncomputable def toPoly (t : Term V R) : MvPolynomial V R :=
  match t.factor with
  | none => C t.weight * junta t.pos t.neg
  | some f => C t.weight * junta t.pos t.neg * f

/-- The number of literals `#pos + #neg` in the conical junta factor of `t`. -/
@[expose] def juntaDegree (t : Term V R) : ℕ :=
  #t.pos + #t.neg

/-- The formal degree `#pos + #neg + deg f` of a Sherali–Adams term. -/
@[expose] def degree (t : Term V R) : ℕ :=
  match t.factor with
  | none => #t.pos + #t.neg
  | some f => #t.pos + #t.neg + f.totalDegree

@[simp] theorem toPoly_none (pos neg : Finset V) (h : Disjoint pos neg) (w : R) :
    (Term.mk pos neg h w none).toPoly = C w * junta pos neg := rfl

@[simp] theorem toPoly_some (pos neg : Finset V) (h : Disjoint pos neg) (w : R)
    (f : MvPolynomial V R) :
    (Term.mk pos neg h w (some f)).toPoly = C w * junta pos neg * f := rfl

@[simp] theorem degree_none (pos neg : Finset V) (h : Disjoint pos neg) (w : R) :
    (Term.mk pos neg h w none).degree = #pos + #neg := rfl

@[simp] theorem degree_some (pos neg : Finset V) (h : Disjoint pos neg) (w : R)
    (f : MvPolynomial V R) :
    (Term.mk pos neg h w (some f)).degree = #pos + #neg + f.totalDegree := rfl

/-- The formal degree of a Sherali–Adams term bounds the total degree of its polynomial. -/
theorem totalDegree_toPoly_le (t : Term V R) : t.toPoly.totalDegree ≤ t.degree := by
  cases hf : t.factor with
  | none =>
    simp only [toPoly, degree, hf]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_junta_le t.pos t.neg
  | some f =>
    simp only [toPoly, degree, hf]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ le_rfl)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_junta_le t.pos t.neg

end Term

variable [LinearOrder R]

/-- A **Sherali–Adams refutation of degree at most `d`** of the inequality constraints `f ≥ 0`
(`f ∈ I`) and equation constraints `g = 0` (`g ∈ E`). -/
structure Refutation (I E : Set (MvPolynomial V R)) (d : ℕ) where
  /-- Equation terms `(h, g)` representing `h * g` with `g ∈ E`. -/
  eqTerms : List (MvPolynomial V R × MvPolynomial V R)
  /-- Conical-junta terms `c · J(A, B)` and lifted constraints `c · J(A, B) · f`. -/
  terms : List (Term V R)
  /-- The refutation identity `∑ h * g + ∑ t.toPoly = -1`. -/
  eq : (eqTerms.map fun p => p.1 * p.2).sum + (terms.map Term.toPoly).sum = -1
  /-- Every equation term multiplies a member of `E`. -/
  eqTerm_mem : ∀ p ∈ eqTerms, p.2 ∈ E
  /-- Every equation term has total degree at most `d`. -/
  totalDegree_eqTerm_le : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d
  /-- Every constraint factor lies in `I`. -/
  factor_mem : ∀ t ∈ terms, ∀ f, t.factor = some f → f ∈ I
  /-- Every weight is nonnegative. -/
  weight_nonneg : ∀ t ∈ terms, 0 ≤ t.weight
  /-- Every term has formal degree at most `d`. -/
  degree_le : ∀ t ∈ terms, t.degree ≤ d

/-- The number of conical-junta terms in a Sherali–Adams refutation. -/
@[expose] def Refutation.size {I E : Set (MvPolynomial V R)} {d : ℕ} (r : Refutation I E d) : ℕ :=
  r.terms.length

/-- The constraints `(I, E)` have a Sherali–Adams refutation of degree at most `d`. -/
def RefutableInDegree (I E : Set (MvPolynomial V R)) (d : ℕ) : Prop :=
  Nonempty (Refutation I E d)

/-- The constraints `(I, E)` have a Sherali–Adams refutation (of some degree) with at most `s`
conical-junta terms. -/
def RefutableInSize (I E : Set (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ d : ℕ, ∃ r : Refutation I E d, r.size ≤ s

theorem refutableInDegree_iff {I E : Set (MvPolynomial V R)} {d : ℕ} :
    RefutableInDegree I E d ↔ Nonempty (Refutation I E d) := Iff.rfl

theorem refutableInSize_iff {I E : Set (MvPolynomial V R)} {s : ℕ} :
    RefutableInSize I E s ↔ ∃ d : ℕ, ∃ r : Refutation I E d, r.size ≤ s := Iff.rfl

theorem Refutation.refutableInDegree {I E : Set (MvPolynomial V R)} {d : ℕ}
    (r : Refutation I E d) : RefutableInDegree I E d := ⟨r⟩

/-- Refutability is monotone in the constraints and the degree. -/
theorem RefutableInDegree.mono {I I' E E' : Set (MvPolynomial V R)} {d d' : ℕ}
    (h : RefutableInDegree I E d) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    RefutableInDegree I' E' d' :=
  let ⟨r⟩ := h
  ⟨{ r with
    eqTerm_mem := fun p hp => hE (r.eqTerm_mem p hp)
    totalDegree_eqTerm_le := fun p hp => (r.totalDegree_eqTerm_le p hp).trans hd
    factor_mem := fun t ht f hf => hI (r.factor_mem t ht f hf)
    degree_le := fun t ht => (r.degree_le t ht).trans hd }⟩

/-- **Boolean hypercube characterization of degree-`d` Sherali–Adams refutations**: to build a
degree-`d` refutation of `(I, booleanAxioms V R)`, it suffices to supply nonnegative terms of
degree at most `d` whose sum evaluates to `-1` at every point of `{0, 1}^V`. -/
theorem RefutableInDegree.of_eval_bitPoint {I : Set (MvPolynomial V R)} {d : ℕ}
    (terms : List (Term V R))
    (hfac : ∀ t ∈ terms, ∀ f, t.factor = some f → f ∈ I)
    (hw : ∀ t ∈ terms, 0 ≤ t.weight)
    (hdeg : ∀ t ∈ terms, t.degree ≤ d)
    (heval : ∀ x : V → Bool, eval (bitPoint x) (terms.map Term.toPoly).sum = -1) :
    RefutableInDegree I (SOS.Psatz.booleanAxioms V R) d := by
  let P : MvPolynomial V R := -1 - (terms.map Term.toPoly).sum
  have hP0 : ∀ x : V → Bool, eval (bitPoint x) P = 0 := fun x => by
    simp [P, heval x]
  have hPdeg : P.totalDegree ≤ d := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine totalDegree_listSum_le fun p hp => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact t.totalDegree_toPoly_le.trans (hdeg t ht)
  obtain ⟨L, hLsum, hLmem, hLdeg⟩ := exists_eqTerms_of_eval_bitPoint_eq_zero hP0
  refine ⟨⟨L, terms, ?_, hLmem, fun p hp => (hLdeg p hp).trans hPdeg, hfac, hw, hdeg⟩⟩
  rw [hLsum]
  simp [P]

/-- A **degree-`d` Sherali–Adams pseudo-expectation** for the constraints `f ≥ 0` (`f ∈ I`) and
`g = 0` (`g ∈ E`): a linear map `Ẽ : MvPolynomial V R →ₗ[R] R` with `Ẽ 1 = 1`, `Ẽ (J(A, B)) ≥ 0`
for disjoint `A, B` with `#A + #B ≤ d`, `Ẽ (J(A, B) * f) ≥ 0` for `f ∈ I` with
`#A + #B + deg f ≤ d`, and `Ẽ (q * g) = 0` for `g ∈ E` with `deg (q * g) ≤ d`. -/
structure PseudoExpectation (I E : Set (MvPolynomial V R)) (d : ℕ) where
  /-- The underlying linear functional. -/
  toLinearMap : MvPolynomial V R →ₗ[R] R
  /-- Normalization `Ẽ 1 = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- Positivity on conical juntas of degree at most `d`. -/
  map_junta_nonneg : ∀ (A B : Finset V), Disjoint A B → #A + #B ≤ d →
    0 ≤ toLinearMap (junta A B)
  /-- Positivity on lifted inequality constraints of degree at most `d`. -/
  map_junta_mul_nonneg : ∀ (A B : Finset V) (f : MvPolynomial V R), Disjoint A B → f ∈ I →
    #A + #B + f.totalDegree ≤ d → 0 ≤ toLinearMap (junta A B * f)
  /-- Annihilation of degree-bounded multiples of equations in `E`. -/
  map_mul_eq_zero : ∀ g ∈ E, ∀ q : MvPolynomial V R, (q * g).totalDegree ≤ d →
    toLinearMap (q * g) = 0

namespace PseudoExpectation

variable {I E : Set (MvPolynomial V R)} {d : ℕ}

/-- **Weak duality**: over a strictly ordered commutative ring, a degree-`d` Sherali–Adams
pseudo-expectation rules out degree-`d` Sherali–Adams refutations. -/
theorem not_refutableInDegree [IsStrictOrderedRing R] (P : PseudoExpectation I E d) :
    ¬ RefutableInDegree I E d := fun ⟨r⟩ => by
  have h := congrArg P.toLinearMap r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg, P.map_one] at h
  dsimp only [Function.comp_def] at h
  rw [List.sum_eq_zero (List.forall_mem_map.2 fun p hp =>
      P.map_mul_eq_zero _ (r.eqTerm_mem p hp) _ (r.totalDegree_eqTerm_le p hp)),
    zero_add] at h
  have h2 : 0 ≤ (r.terms.map fun t => P.toLinearMap t.toPoly).sum :=
    List.sum_nonneg <| List.forall_mem_map.2 fun t ht => by
      cases hf : t.factor with
      | none =>
        have hd : #t.pos + #t.neg ≤ d := by simpa [Term.degree, hf] using r.degree_le t ht
        rw [Term.toPoly, hf]
        dsimp only
        rw [C_mul', map_smul, smul_eq_mul]
        exact mul_nonneg (r.weight_nonneg t ht) (P.map_junta_nonneg _ _ t.disjoint hd)
      | some f =>
        have hd : #t.pos + #t.neg + f.totalDegree ≤ d := by
          simpa [Term.degree, hf] using r.degree_le t ht
        rw [Term.toPoly, hf]
        dsimp only
        rw [mul_assoc, C_mul', map_smul, smul_eq_mul]
        exact mul_nonneg (r.weight_nonneg t ht)
          (P.map_junta_mul_nonneg _ _ f t.disjoint (r.factor_mem t ht f hf) hd)
  linarith [zero_lt_one (α := R)]

/-- Evaluation at a point of `[0, 1]^V` satisfying all inequalities `I` and annihilating
degree-bounded multiples of `E` is a Sherali–Adams pseudo-expectation of degree `d`. -/
noncomputable def ofEval [IsOrderedRing R] (x : V → R)
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∀ v, x v ≤ 1)
    (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial V R, (q * g).totalDegree ≤ d → eval x (q * g) = 0) :
    PseudoExpectation I E d where
  toLinearMap := (aeval x).toLinearMap
  map_one := by simp
  map_junta_nonneg A B _ _ := eval_junta_nonneg hx0 hx1 A B
  map_junta_mul_nonneg A B f _ hf _ := by
    change 0 ≤ eval x (junta A B * f)
    rw [map_mul]
    exact mul_nonneg (eval_junta_nonneg hx0 hx1 A B) (hI f hf)
  map_mul_eq_zero g hg q hq := hE g hg q hq

end PseudoExpectation

/-- **Soundness of Sherali–Adams refutations**: over a strictly ordered commutative ring, a
Sherali–Adams refutable system has no common solution in `[0, 1]^V`. -/
theorem RefutableInDegree.not_exists_eval [IsStrictOrderedRing R]
    {I E : Set (MvPolynomial V R)} {d : ℕ} (h : RefutableInDegree I E d) :
    ¬ ∃ x : V → R, (∀ v, 0 ≤ x v) ∧ (∀ v, x v ≤ 1) ∧
      (∀ f ∈ I, 0 ≤ eval x f) ∧ (∀ g ∈ E, eval x g = 0) := by
  rintro ⟨x, hx0, hx1, hI, hE⟩
  exact (PseudoExpectation.ofEval (d := d) x hx0 hx1 hI fun g hg q _ => by
    rw [map_mul, hE g hg, mul_zero]).not_refutableInDegree h

/-- **Soundness of Sherali–Adams refutations for CNF formulas**: a CNF formula whose cutting-planes
inequalities and Boolean axioms have a Sherali–Adams refutation is unsatisfiable. -/
theorem not_satisfiable_of_refutableInDegree [DecidableEq V] [IsStrictOrderedRing R]
    {φ : CNF V} {d : ℕ}
    (h : RefutableInDegree (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) d) :
    ¬ φ.Satisfiable := by
  intro hsat
  obtain ⟨x, hI, hE⟩ := (SOS.Psatz.exists_feasible_iff (R := R) φ).2 hsat
  refine h.not_exists_eval ⟨x, fun v => ?_, fun v => ?_, hI, hE⟩
  · simpa using hI _ (SOS.Psatz.X_mem_cnfIneqs φ v)
  · have := hI _ (SOS.Psatz.one_sub_X_mem_cnfIneqs φ v)
    simp only [map_sub, map_one, eval_X, sub_nonneg] at this
    exact this

end Refutation

/-! ### Exact bridges between Sherali–Adams and Sum-of-Squares -/

section Bridges

variable {V R : Type*} [CommRing R]

private theorem X_ne_one_sub_X [Nontrivial R] (u v : V) :
    (X u : MvPolynomial V R) ≠ 1 - X v := fun h => by
  have := congrArg constantCoeff h
  simp at this

private theorem one_sub_X_injective [Nontrivial R] :
    Function.Injective (fun v : V => (1 - X v : MvPolynomial V R)) := by
  intro u v h
  have hX : (X u : MvPolynomial V R) = X v := by
    have := congrArg (fun p : MvPolynomial V R => 1 - p) h
    simpa using this
  exact X_injective hX

private theorem totalDegree_one_sub_X [Nontrivial R] (v : V) :
    (1 - X v : MvPolynomial V R).totalDegree = 1 := by
  classical
  refine le_antisymm ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) ?_
  have hne : ((1 - X v : MvPolynomial V R).coeff (Finsupp.single v 1)) ≠ 0 := by
    rw [coeff_sub, coeff_one, ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm,
      coeff_X, ite_eq_left rfl, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  simpa using le_totalDegree (mem_support_iff.2 hne)

private theorem junta_as_psatz_summand [Nontrivial R]
    {I : Set (MvPolynomial V R)} (hX : ∀ v, (X v : MvPolynomial V R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial V R) ∈ I) (t : Term V R)
    (hfac : ∀ f, t.factor = some f → f ∈ I) :
    ∃ s : SOS.Psatz.Summand V R,
      s.toPoly = t.toPoly ∧ ↑s.factors ⊆ I ∧ s.weight = t.weight ∧ s.degree ≤ t.degree := by
  classical
  let SA : Finset (MvPolynomial V R) := t.pos.image X
  let SB : Finset (MvPolynomial V R) := t.neg.image fun v => 1 - X v
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hpA
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 hpB
    exact X_ne_one_sub_X u v hv.symm
  have hprod : ∏ p ∈ SA ∪ SB, p = junta t.pos t.neg := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => X_injective h),
      Finset.prod_image (fun _ _ _ _ h => one_sub_X_injective h), junta]
  have hsubAB : ↑(SA ∪ SB) ⊆ I := by
    intro p hp
    rcases Finset.mem_union.1 hp with hpA | hpB
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hpA
      exact hX v
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hpB
      exact h1X v
  have hdegAB : ∑ p ∈ SA ∪ SB, p.totalDegree = #t.pos + #t.neg := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => X_injective h),
      Finset.sum_image (fun _ _ _ _ h => one_sub_X_injective h)]
    simp [totalDegree_X, totalDegree_one_sub_X]
  cases hf : t.factor with
  | none =>
    refine ⟨⟨SA ∪ SB, t.weight, 1⟩, ?_, hsubAB, rfl, ?_⟩
    · simp [SOS.Psatz.Summand.toPoly_def, hprod, Term.toPoly, hf]
    · simp [SOS.Psatz.Summand.degree_def, hdegAB, Term.degree, hf]
  | some f =>
    by_cases hmem : f ∈ SA ∪ SB
    · have hfdeg : f.totalDegree = 1 := by
        rcases Finset.mem_union.1 hmem with hfA | hfB
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hfA
          exact totalDegree_X v
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hfB
          exact totalDegree_one_sub_X v
      refine ⟨⟨(SA ∪ SB).erase f, t.weight, f⟩, ?_, ?_, rfl, ?_⟩
      · rw [SOS.Psatz.Summand.toPoly_def, Term.toPoly, hf]
        dsimp only
        rw [← hprod, ← Finset.mul_prod_erase (SA ∪ SB) (fun p => p) hmem]
        ring
      · exact (Finset.coe_subset.2 (Finset.erase_subset f (SA ∪ SB))).trans hsubAB
      · rw [SOS.Psatz.Summand.degree_def, Term.degree, hf]
        dsimp only
        have hsum : ∑ p ∈ (SA ∪ SB).erase f, p.totalDegree + f.totalDegree = #t.pos + #t.neg := by
          rw [Finset.sum_erase_add _ _ hmem, hdegAB]
        omega
    · refine ⟨⟨insert f (SA ∪ SB), t.weight, 1⟩, ?_, ?_, rfl, ?_⟩
      · rw [SOS.Psatz.Summand.toPoly_def, Term.toPoly, hf]
        dsimp only
        rw [Finset.prod_insert hmem, hprod]
        ring
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hfac f hf, hsubAB⟩
      · rw [SOS.Psatz.Summand.degree_def, Term.degree, hf]
        dsimp only
        rw [Finset.sum_insert hmem, hdegAB]
        simp [add_comm]

/-- **Positivstellensatz / Sum-of-Squares simulates Sherali–Adams with zero degree overhead**:
whenever the box constraints `X v` and `1 - X v` belong to `I`, every degree-`d` Sherali–Adams
refutation is a degree-`d` Positivstellensatz refutation. -/
theorem RefutableInDegree.psatz [LinearOrder R] [IsStrictOrderedRing R]
    {I E : Set (MvPolynomial V R)} {d : ℕ}
    (hX : ∀ v, (X v : MvPolynomial V R) ∈ I) (h1X : ∀ v, (1 - X v : MvPolynomial V R) ∈ I)
    (h : RefutableInDegree I E d) :
    SOS.Psatz.RefutableInDegree I E d := by
  classical
  obtain ⟨r⟩ := h
  have hmap : ∀ t ∈ r.terms, ∃ s : SOS.Psatz.Summand V R,
      s.toPoly = t.toPoly ∧ ↑s.factors ⊆ I ∧ s.weight = t.weight ∧ s.degree ≤ t.degree :=
    fun t ht => junta_as_psatz_summand hX h1X t (r.factor_mem t ht)
  choose g hgp hgf hgw hgd using hmap
  let summands : List (SOS.Psatz.Summand V R) := r.terms.attach.map fun t => g t.1 t.2
  refine SOS.Psatz.refutableInDegree_iff.2
    ⟨⟨r.eqTerms, summands, ?_, r.eqTerm_mem, r.totalDegree_eqTerm_le, ?_, ?_, ?_⟩⟩
  · rw [← r.eq]
    congr 1
    simp only [summands, List.map_map, Function.comp_def]
    rw [List.map_congr_left fun t _ => hgp t.1 t.2, List.map_attach_eq_pmap]
    simp
  · intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    exact hgf t.1 t.2
  · intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    rw [hgw t.1 t.2]
    exact r.weight_nonneg t.1 t.2
  · intro s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    exact (hgd t.1 t.2).trans (r.degree_le t.1 t.2)

/-- Every degree-`d` Positivstellensatz pseudo-expectation (for a system containing the box
constraints) restricts to a degree-`d` Sherali–Adams pseudo-expectation with the same linear
functional. -/
def PseudoExpectation.ofPsatz [LinearOrder R] [IsStrictOrderedRing R]
    {I E : Set (MvPolynomial V R)} {d : ℕ}
    (hX : ∀ v, (X v : MvPolynomial V R) ∈ I) (h1X : ∀ v, (1 - X v : MvPolynomial V R) ∈ I)
    (P : SOS.Psatz.PseudoExpectation I E d) :
    PseudoExpectation I E d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_junta_nonneg A B hAB hd := by
    classical
    obtain ⟨s, hpoly, hfac, hw, hdeg⟩ :=
      junta_as_psatz_summand (R := R) hX h1X ⟨A, B, hAB, 1, none⟩ (by simp)
    simp only [Term.toPoly_none, C_1, one_mul, Term.degree_none] at hpoly hdeg
    rw [SOS.Psatz.Summand.degree_def] at hdeg
    rw [← hpoly, SOS.Psatz.Summand.toPoly_def, hw, C_1, one_mul]
    exact P.map_sq_mul_prod_nonneg s.factors s.base hfac (hdeg.trans hd)
  map_junta_mul_nonneg A B f hAB hf hd := by
    classical
    obtain ⟨s, hpoly, hfac, hw, hdeg⟩ :=
      junta_as_psatz_summand (R := R) hX h1X ⟨A, B, hAB, 1, some f⟩ (by rintro _ ⟨⟩; exact hf)
    simp only [Term.toPoly_some, C_1, one_mul, Term.degree_some] at hpoly hdeg
    rw [SOS.Psatz.Summand.degree_def] at hdeg
    rw [← hpoly, SOS.Psatz.Summand.toPoly_def, hw, C_1, one_mul]
    exact P.map_sq_mul_prod_nonneg s.factors s.base hfac (hdeg.trans hd)
  map_mul_eq_zero := P.map_mul_eq_zero

/-- On `{0, 1}^V`, `junta A B - (junta A B) ^ 2` vanishes everywhere and therefore lies in the
Boolean ideal with multipliers of degree at most `2 * (#A + #B)`. -/
theorem exists_eqTerms_junta_sub_sq (A B : Finset V) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (L.map fun p => p.1 * p.2).sum = junta A B - (junta A B : MvPolynomial V R) ^ 2 ∧
      (∀ p ∈ L, p.2 ∈ SOS.Psatz.booleanAxioms V R) ∧
      (∀ p ∈ L, (p.1 * p.2).totalDegree ≤ 2 * (#A + #B)) := by
  classical
  have hzero : ∀ x : V → Bool, eval (bitPoint x) (junta A B - (junta A B : MvPolynomial V R) ^ 2) =
      0 := fun x => by
    rw [map_sub, map_pow, eval_bitPoint_junta]
    split_ifs <;> simp
  have hdeg : (junta A B - (junta A B : MvPolynomial V R) ^ 2).totalDegree ≤ 2 * (#A + #B) := by
    have hj := totalDegree_junta_le (R := R) A B
    have hsq : ((junta A B : MvPolynomial V R) ^ 2).totalDegree ≤ 2 * (#A + #B) :=
      (totalDegree_pow _ 2).trans (by omega)
    exact (totalDegree_sub _ _).trans (max_le (by omega) hsq)
  obtain ⟨L, hsum, hmem, hLdeg⟩ := exists_eqTerms_of_eval_bitPoint_eq_zero hzero
  exact ⟨L, hsum, hmem, fun p hp => (hLdeg p hp).trans hdeg⟩

private theorem list_sum_scale_pairs (c : MvPolynomial V R)
    (L : List (MvPolynomial V R × MvPolynomial V R)) :
    ((L.map fun p => (c * p.1, p.2)).map fun p => p.1 * p.2).sum =
      c * (L.map fun p => p.1 * p.2).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc]
    rw [ih]

private theorem list_sum_sub_add_sq {α : Type*} (l : List α) (f g : α → MvPolynomial V R) :
    (l.map fun a => f a - g a).sum + (l.map g).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

/-- **Pure-equation Sum-of-Squares simulates Sherali–Adams at twice the degree**: when `F` contains
all Boolean axioms, every degree-`d` Sherali–Adams refutation of `(∅, F)` yields a degree-`2d`
Sum-of-Squares refutation of `F`. -/
theorem RefutableInDegree.toSOS_of_boolAxioms [LinearOrder R] {F : List (MvPolynomial V R)} {d : ℕ}
    (hbool : ∀ v, (X v ^ 2 - X v : MvPolynomial V R) ∈ F)
    (h : RefutableInDegree ∅ {g | g ∈ F} d) :
    SOS.RefutableInDegree F (2 * d) := by
  classical
  obtain ⟨r⟩ := h
  have hfac_none (t) (ht : t ∈ r.terms) : t.factor = none := by
    cases hf : t.factor with
    | none => rfl
    | some f => exact absurd (r.factor_mem t ht f hf) (Set.notMem_empty f)
  have hpiece : ∀ t ∈ r.terms, ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (L.map fun p => p.1 * p.2).sum =
        C t.weight * junta t.pos t.neg - C t.weight * (junta t.pos t.neg) ^ 2 ∧
      (∀ p ∈ L, p.2 ∈ F ∧ (p.1 * p.2).totalDegree ≤ 2 * d) := fun t ht => by
    obtain ⟨L, hsum, hmem, hdeg⟩ := exists_eqTerms_junta_sub_sq (R := R) t.pos t.neg
    refine ⟨L.map fun p => (C t.weight * p.1, p.2), ?_, ?_⟩
    · rw [list_sum_scale_pairs, hsum, mul_sub]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨v, hv⟩ := SOS.Psatz.mem_booleanAxioms.1 (hmem q hq)
      have htd : #t.pos + #t.neg ≤ d := by
        simpa [Term.degree, hfac_none t ht] using r.degree_le t ht
      refine ⟨hv ▸ hbool v, ?_⟩
      rw [mul_assoc]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hdeg q hq).trans (by omega)
  choose g hgsum hgmem using hpiece
  let extraEqs : List (MvPolynomial V R × MvPolynomial V R) :=
    r.terms.attach.flatMap fun t => g t.1 t.2
  refine SOS.RefutableInDegree.of_list (r.eqTerms ++ extraEqs) ?_
    (r.terms.map fun t => (t.weight, junta t.pos t.neg)) ?_ ?_ ?_
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨r.eqTerm_mem p hp, (r.totalDegree_eqTerm_le p hp).trans (by omega)⟩
    · obtain ⟨t, -, hpt⟩ := List.mem_flatMap.1 hp
      exact hgmem t.1 t.2 p hpt
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact r.weight_nonneg t ht
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    have htd : #t.pos + #t.neg ≤ d := by
      simpa [Term.degree, hfac_none t ht] using r.degree_le t ht
    have hj := totalDegree_junta_le (R := R) t.pos t.neg
    dsimp only
    omega
  · rw [List.map_append, List.sum_append, add_assoc]
    have hextra : (extraEqs.map fun p => p.1 * p.2).sum =
        (r.terms.attach.map fun t => C t.1.weight * junta t.1.pos t.1.neg -
          C t.1.weight * (junta t.1.pos t.1.neg) ^ 2).sum := by
      rw [list_map_flatMap_sum]
      exact congrArg List.sum (List.map_congr_left fun t _ => hgsum t.1 t.2)
    have hsq_eq : ((r.terms.map fun t => (t.weight, junta t.pos t.neg)).map
        fun p => C p.1 * p.2 ^ 2).sum =
        (r.terms.attach.map fun t => C t.1.weight * (junta t.1.pos t.1.neg) ^ 2).sum := by
      rw [List.map_map, List.map_attach_eq_pmap]
      simp [Function.comp_def]
    have hpoly_eq : (r.terms.map Term.toPoly).sum =
        (r.terms.attach.map fun t => C t.1.weight * junta t.1.pos t.1.neg).sum := by
      rw [List.map_attach_eq_pmap]
      have : ∀ t ∈ r.terms, t.toPoly = C t.weight * junta t.pos t.neg := fun t ht => by
        rw [Term.toPoly, hfac_none t ht]
      simpa [List.pmap_eq_map] using congrArg List.sum (List.map_congr_left this)
    rw [hextra, hsq_eq, list_sum_sub_add_sq, ← hpoly_eq]
    exact r.eq

/-- Every degree-`2d` pure-equation Sum-of-Squares pseudo-expectation (for a system containing the
Boolean axioms) induces a degree-`d` Sherali–Adams pseudo-expectation for the same equations. -/
def PseudoExpectation.ofSOS [LinearOrder R] {F : List (MvPolynomial V R)} {d : ℕ}
    (hbool : ∀ v, (X v ^ 2 - X v : MvPolynomial V R) ∈ F)
    (P : SOS.PseudoExpectation F (2 * d)) :
    PseudoExpectation ∅ {g | g ∈ F} d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_junta_nonneg A B _ hd := by
    obtain ⟨L, hsum, hmem, hdeg⟩ := exists_eqTerms_junta_sub_sq (R := R) A B
    have h0 : P.toLinearMap (junta A B - (junta A B) ^ 2) = 0 := by
      rw [← hsum, map_list_sum, List.map_map]
      refine List.sum_eq_zero (List.forall_mem_map.2 fun p hp => ?_)
      obtain ⟨v, hv⟩ := SOS.Psatz.mem_booleanAxioms.1 (hmem p hp)
      exact P.map_mul_eq_zero p.2 (hv ▸ hbool v) p.1 ((hdeg p hp).trans (by omega))
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    have hj := totalDegree_junta_le (R := R) A B
    exact P.map_sq_nonneg (junta A B) (by omega)
  map_junta_mul_nonneg _ _ f _ hf _ := absurd hf (Set.notMem_empty f)
  map_mul_eq_zero g hg q hq := P.map_mul_eq_zero g hg q (hq.trans (by omega))

end Bridges

/-! ### Locally consistent distribution families and pseudo-expectation criteria -/

section LocalDist

variable {V R : Type*} [DecidableEq V] [CommRing R] [LinearOrder R]

/-- A **`d`-wise locally consistent distribution family** over the Boolean hypercube `{0, 1}^V`:
for every finite variable set `S` with `#S ≤ d`, a nonnegative normalized weight function
`prob S hS : (S → Bool) → R` whose marginals agree on every subset `T ⊆ S`. -/
structure LocalDistFamily (V R : Type*) [DecidableEq V] [CommRing R] [LinearOrder R] (d : ℕ) where
  /-- Local distribution weights on assignments to `S`, for `#S ≤ d`. -/
  prob : ∀ (S : Finset V), #S ≤ d → (S → Bool) → R
  /-- Every probability weight is nonnegative. -/
  nonneg : ∀ (S : Finset V) (hS : #S ≤ d) (α : S → Bool), 0 ≤ prob S hS α
  /-- Local probabilities sum to `1`. -/
  sum_eq_one : ∀ (S : Finset V) (hS : #S ≤ d), ∑ α : S → Bool, prob S hS α = 1
  /-- Marginal consistency: summing `prob S` over extensions of `β : T → Bool` gives `prob T β`. -/
  consistent : ∀ {T S : Finset V} (hTS : T ⊆ S) (hS : #S ≤ d) (β : T → Bool),
    ∑ α : S → Bool with restrictLocal hTS α = β, prob S hS α =
      prob T ((Finset.card_le_card hTS).trans hS) β

/-- Extend a local assignment `α : S → Bool` to a total Boolean assignment by setting coordinates
outside `S` to `false`. -/
@[expose] def extendLocal {S : Finset V} (α : S → Bool) : V → Bool :=
  fun v => if h : v ∈ S then α ⟨v, h⟩ else false

omit [LinearOrder R] in
theorem eval_bitPoint_extendLocal_congr {S : Finset V} (α : S → Bool)
    (x : V → Bool) (h : ∀ v : S, x v.1 = α v) {p : MvPolynomial V R} (hp : p.vars ⊆ S) :
    eval (bitPoint x) p = eval (bitPoint (extendLocal α)) p := by
  change eval₂Hom (RingHom.id R) (bitPoint x) p =
    eval₂Hom (RingHom.id R) (bitPoint (extendLocal α)) p
  refine eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
  have hvS : v ∈ S := hp hv
  simp [bitPoint, extendLocal, hvS, h ⟨v, hvS⟩]

namespace LocalDistFamily

variable {d : ℕ}

/-- The canonical multilinear linear functional `MvPolynomial V R →ₗ[R] R` of a `d`-local
consistent distribution family: a monomial `X ^ m` with `#m.support ≤ d` maps to
`prob m.support _ (fun _ => true)`, and monomials with `#m.support > d` map to `0`. -/
noncomputable def toLinearMap (μ : LocalDistFamily V R d) : MvPolynomial V R →ₗ[R] R :=
  (basisMonomials V R).constr R fun m =>
    if h : #m.support ≤ d then μ.prob m.support h (fun _ => true) else 0

theorem toLinearMap_monomial (μ : LocalDistFamily V R d) (m : V →₀ ℕ) (c : R) :
    μ.toLinearMap (monomial m c) =
      c * if h : #m.support ≤ d then μ.prob m.support h (fun _ => true) else 0 := by
  rw [show monomial m c = c • basisMonomials V R m by simp [smul_monomial],
    map_smul, toLinearMap, Module.Basis.constr_basis, smul_eq_mul]

/-- `μ.toLinearMap 1 = 1`. -/
@[simp] theorem toLinearMap_one (μ : LocalDistFamily V R d) : μ.toLinearMap 1 = 1 := by
  rw [← C_1, ← monomial_zero', toLinearMap_monomial, one_mul,
    dite_eq_left (by simp : #(0 : V →₀ ℕ).support ≤ d)]
  have h1 := μ.sum_eq_one ∅ (by simp)
  have huniq : (Finset.univ : Finset ((∅ : Finset V) → Bool)) = {fun _ => true} := by
    ext α
    simp only [mem_univ, mem_singleton, true_iff]
    funext ⟨v, hv⟩
    exact absurd hv (Finset.notMem_empty v)
  rw [huniq, Finset.sum_singleton] at h1
  simpa only [Finsupp.support_zero] using h1

/-- **Unconditional annihilation of Boolean axioms**: `μ.toLinearMap (q * (X v ^ 2 - X v)) = 0` for
every variable `v` and every polynomial `q`, with no degree bound needed. -/
theorem toLinearMap_mul_boolAxiom (μ : LocalDistFamily V R d) (v : V) (q : MvPolynomial V R) :
    μ.toLinearMap (q * (X v ^ 2 - X v)) = 0 := by
  conv_lhs => rw [q.as_sum, sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_sub, map_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
    mul_one, toLinearMap_monomial, toLinearMap_monomial, sub_eq_zero]
  have hsupp : (m + Finsupp.single v 2).support = (m + Finsupp.single v 1).support := by
    ext u
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  generalize (m + Finsupp.single v 2).support = A at hsupp ⊢
  subst hsupp
  rfl

/-- **Local expectation agreement**: for any variable set `S` of size at most `d` and any
polynomial `p` whose variables all lie in `S`, `μ.toLinearMap p` equals the expectation of `p`
under the local distribution `μ.prob S hS`. -/
theorem toLinearMap_eq_expect (μ : LocalDistFamily V R d) {S : Finset V}
    (hS : #S ≤ d) {p : MvPolynomial V R} (hp : p.vars ⊆ S) :
    μ.toLinearMap p = ∑ α : S → Bool, μ.prob S hS α * eval (bitPoint (extendLocal α)) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs =>
    arg 2; ext α
    rw [p.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmS : m.support ⊆ S := fun v hv => hp ((mem_vars_iff_mem_support v).2 ⟨m, hm, hv⟩)
  have hmd : #m.support ≤ d := (Finset.card_le_card hmS).trans hS
  rw [toLinearMap_monomial, dite_eq_left hmd]
  have heval_m (α : S → Bool) :
      eval (bitPoint (extendLocal α)) (monomial m (p.coeff m)) =
        if restrictLocal hmS α = (fun _ => true) then p.coeff m else 0 := by
    rw [eval_monomial]
    split_ifs with h
    · rw [Finsupp.prod, Finset.prod_eq_one fun v hv => ?_, mul_one]
      have hα := congrFun h ⟨v, hv⟩
      dsimp only [restrictLocal] at hα
      simp [bitPoint, extendLocal, hmS hv, hα]
    · obtain ⟨⟨v, hv⟩, hne⟩ : ∃ t : m.support, restrictLocal hmS α t ≠ true := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      have hfalse : α ⟨v, hmS hv⟩ = false := by
        cases hα : α ⟨v, hmS hv⟩ <;> simp_all [restrictLocal]
      rw [Finsupp.prod, Finset.prod_eq_zero hv (by
        simp [bitPoint, extendLocal, hmS hv, hfalse,
          zero_pow (Finsupp.mem_support_iff.1 hv)]), mul_zero]
  simp_rw [heval_m, mul_ite, mul_zero, ← Finset.sum_filter,
    show ∀ x : S → Bool, μ.prob S hS x * p.coeff m = p.coeff m * μ.prob S hS x from
      fun _ => mul_comm _ _,
    ← Finset.mul_sum, μ.consistent hmS hS (fun _ => true)]

/-- On a conical junta `junta A B` with disjoint `A, B` and `#A + #B ≤ d`, `μ.toLinearMap`
evaluates to the local probability weight `μ.prob (A ∪ B) _ (juntaAssign A B)`. -/
theorem toLinearMap_junta (μ : LocalDistFamily V R d) {A B : Finset V}
    (hAB : Disjoint A B) (hd : #A + #B ≤ d) :
    μ.toLinearMap (junta A B) =
      μ.prob (A ∪ B) ((Finset.card_union_of_disjoint hAB).symm ▸ hd) (juntaAssign A B) := by
  have hS : #(A ∪ B) ≤ d := (Finset.card_union_of_disjoint hAB).symm ▸ hd
  rw [μ.toLinearMap_eq_expect hS (vars_junta_subset A B)]
  have hiff (α : (A ∪ B : Finset V) → Bool) :
      ((∀ v ∈ A, extendLocal α v = true) ∧ (∀ v ∈ B, extendLocal α v = false)) ↔
        α = juntaAssign A B := by
    constructor
    · rintro ⟨hA, hB⟩
      funext ⟨v, hv⟩
      rcases Finset.mem_union.1 hv with hvA | hvB
      · have := hA v hvA
        simp only [extendLocal, hv, dite_true] at this
        simp [juntaAssign, hvA, this]
      · have := hB v hvB
        have hvA : v ∉ A := Finset.disjoint_right.1 hAB hvB
        simp only [extendLocal, hv, dite_true] at this
        simp [juntaAssign, hvA, this]
    · rintro rfl
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simp [extendLocal, Finset.mem_union_left B hv, juntaAssign, hv]
      · simp [extendLocal, Finset.mem_union_right A hv, juntaAssign,
          Finset.disjoint_right.1 hAB hv]
  have hterm (α : (A ∪ B : Finset V) → Bool) :
      μ.prob (A ∪ B) hS α * eval (bitPoint (extendLocal α)) (junta A B) =
        if α = juntaAssign A B then μ.prob (A ∪ B) hS (juntaAssign A B) else 0 := by
    rw [eval_bitPoint_junta]
    by_cases hα : α = juntaAssign A B
    · rw [ite_eq_left (hiff α |>.2 hα), ite_eq_left hα, hα, mul_one]
    · rw [ite_eq_right (fun h => hα (hiff α |>.1 h)), ite_eq_right hα, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Nonnegativity of `μ.toLinearMap` on all conical juntas of degree at most `d`. -/
theorem toLinearMap_junta_nonneg (μ : LocalDistFamily V R d) {A B : Finset V}
    (hAB : Disjoint A B) (hd : #A + #B ≤ d) :
    0 ≤ μ.toLinearMap (junta A B) := by
  rw [μ.toLinearMap_junta hAB hd]
  exact μ.nonneg _ _ _

/-- **General local-consistency construction of a Sherali–Adams pseudo-expectation**: a `d`-local
consistent distribution family whose canonical functional is nonnegative on lifted constraints of
degree at most `d` yields a valid degree-`d` Sherali–Adams pseudo-expectation. -/
noncomputable def toSAPseudoExpectation (μ : LocalDistFamily V R d)
    {I : Set (MvPolynomial V R)}
    (hI : ∀ (A B : Finset V) (f : MvPolynomial V R), Disjoint A B → f ∈ I →
      #A + #B + f.totalDegree ≤ d → 0 ≤ μ.toLinearMap (junta A B * f)) :
    PseudoExpectation I (SOS.Psatz.booleanAxioms V R) d where
  toLinearMap := μ.toLinearMap
  map_one := μ.toLinearMap_one
  map_junta_nonneg A B hAB hd := μ.toLinearMap_junta_nonneg hAB hd
  map_junta_mul_nonneg := hI
  map_mul_eq_zero g hg q _ := by
    obtain ⟨v, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hg
    exact μ.toLinearMap_mul_boolAxiom v q

/-- **Local-support criterion for bounded-arity polynomial systems**: if every constraint `f ∈ I`
satisfies `#f.vars ≤ k + f.totalDegree` and `μ` is a `(d + k)`-local consistent distribution family
such that every local assignment in the support of `μ` makes every constraint supported on its
domain nonnegative, then `μ` yields a degree-`d` Sherali–Adams pseudo-expectation for
`(I, booleanAxioms V R)`. -/
noncomputable def toSAPseudoExpectation_of_localNonneg [IsOrderedRing R]
    {k : ℕ} {I : Set (MvPolynomial V R)}
    (μ : LocalDistFamily V R (d + k))
    (hvars : ∀ f ∈ I, #f.vars ≤ k + f.totalDegree)
    (hsupp : ∀ (S : Finset V) (hS : #S ≤ d + k) (α : S → Bool), 0 < μ.prob S hS α →
      ∀ f ∈ I, f.vars ⊆ S → 0 ≤ eval (bitPoint (extendLocal α)) f) :
    PseudoExpectation I (SOS.Psatz.booleanAxioms V R) d where
  toLinearMap := μ.toLinearMap
  map_one := μ.toLinearMap_one
  map_junta_nonneg A B hAB hd := μ.toLinearMap_junta_nonneg hAB (hd.trans (Nat.le_add_right d k))
  map_junta_mul_nonneg A B f hAB hf hd := by
    let S : Finset V := A ∪ B ∪ f.vars
    have hS : #S ≤ d + k := by
      calc #(A ∪ B ∪ f.vars)
          ≤ #(A ∪ B) + #f.vars := Finset.card_union_le _ _
        _ = #A + #B + #f.vars := by rw [Finset.card_union_of_disjoint hAB]
        _ ≤ #A + #B + (k + f.totalDegree) := Nat.add_le_add_left (hvars f hf) _
        _ ≤ d + k := by omega
    have hvars_mul : (junta A B * f).vars ⊆ S :=
      (vars_mul _ _).trans (union_subset_union (vars_junta_subset A B) subset_rfl)
    rw [μ.toLinearMap_eq_expect hS hvars_mul]
    refine Finset.sum_nonneg fun α _ => ?_
    rcases lt_or_eq_of_le (μ.nonneg S hS α) with hpos | hzero
    · rw [map_mul]
      refine mul_nonneg hpos.le (mul_nonneg ?_ (hsupp S hS α hpos f hf subset_union_right))
      rw [eval_bitPoint_junta]
      split_ifs <;> simp
    · rw [← hzero, zero_mul]
  map_mul_eq_zero g hg q _ := by
    obtain ⟨v, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hg
    exact μ.toLinearMap_mul_boolAxiom v q

/-- **Local-consistency criterion for bounded-width CNF formulas**: if every clause of `φ` has at
most `k` literals and `μ` is a `(d + k)`-local consistent distribution family whose support
satisfies every clause contained in its domain, then `μ` yields a degree-`d` Sherali–Adams
pseudo-expectation for `(cnfIneqs φ, booleanAxioms V R)`. -/
noncomputable def toSAPseudoExpectation_cnf [IsStrictOrderedRing R]
    {k : ℕ} {φ : CNF V}
    (μ : LocalDistFamily V R (d + k))
    (hk : ∀ c ∈ φ, c.length ≤ k)
    (hsupp : ∀ (S : Finset V) (hS : #S ≤ d + k) (α : S → Bool), 0 < μ.prob S hS α →
      ∀ c ∈ φ, (∀ l ∈ c, l.1 ∈ S) → c.eval (extendLocal α) = true) :
    PseudoExpectation (SOS.Psatz.cnfIneqs φ) (SOS.Psatz.booleanAxioms V R) d := by
  have hvars_clause (c : Clause V) :
      (c.toIneq.toPoly : MvPolynomial V R).vars ⊆ c.toFinset.image Prod.fst := by
    rw [Clause.toPoly_toIneq]
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    refine (vars_sum_subset _ _).trans (biUnion_subset.2 fun l hl => ?_)
    have hmem : l.1 ∈ c.toFinset.image Prod.fst := Finset.mem_image_of_mem Prod.fst hl
    cases l.2
    · exact (vars_sub_subset _).trans
        (union_subset (by simp) ((vars_X_le _).trans (singleton_subset_iff.2 hmem)))
    · exact (vars_X_le _).trans (singleton_subset_iff.2 hmem)
  refine μ.toSAPseudoExpectation_of_localNonneg ?_ ?_
  · refine SOS.Psatz.forall_mem_cnfIneqs_iff.2 ⟨fun c hc' => ?_, fun v => ?_, fun v => ?_⟩
    · calc #(c.toIneq.toPoly : MvPolynomial V R).vars
          ≤ #(c.toFinset.image Prod.fst) := Finset.card_le_card (hvars_clause c)
        _ ≤ #c.toFinset := Finset.card_image_le
        _ ≤ c.length := List.toFinset_card_le c
        _ ≤ k := hk c hc'
        _ ≤ k + (c.toIneq.toPoly : MvPolynomial V R).totalDegree := Nat.le_add_right _ _
    · rw [vars_X, totalDegree_X]
      simp
    · have hv1 : #(1 - X v : MvPolynomial V R).vars ≤ 1 := by
        refine (Finset.card_le_card ((vars_sub_subset _).trans
          (union_subset (by simp) (vars_X_le v)))).trans ?_
        simp
      have hdeg1 := totalDegree_one_sub_X (R := R) v
      omega
  · intro S hS α hpos
    refine SOS.Psatz.forall_mem_cnfIneqs_iff.2 ⟨fun c hc' hfv => ?_, fun v _ => ?_,
      fun v _ => ?_⟩
    · have hbit : (fun u => ((extendLocal α u).toInt : R)) = bitPoint (extendLocal α) := by
        funext u
        cases h : extendLocal α u <;> simp [bitPoint, Bool.toInt, h]
      by_cases htaut : ∃ v, (v, true) ∈ c ∧ (v, false) ∈ c
      · obtain ⟨v, ht, hf'⟩ := htaut
        have hsat : c.eval (extendLocal α) = true := by
          rw [Clause.eval_eq_true_iff]
          cases hx : extendLocal α v
          · exact ⟨(v, false), hf', hx⟩
          · exact ⟨(v, true), ht, hx⟩
        rw [← hbit]
        exact (Ineq.holds_iff_eval_toPoly_nonneg (R := R) _ _).1
          ((Clause.holds_toIneq_iff (extendLocal α) c).2 hsat)
      · push Not at htaut
        have hall : ∀ l ∈ c, l.1 ∈ S := fun l hl => by
          apply hfv
          rw [Clause.toPoly_toIneq]
          refine (mem_vars_iff_mem_support l.1).2
            ⟨Finsupp.single l.1 1, mem_support_iff.2 ?_, by simp⟩
          rw [coeff_sub, coeff_sum, coeff_one,
            ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero]
          have honly : ∀ l' ∈ c.toFinset,
              ((bif l'.2 then X l'.1 else 1 - X l'.1 : MvPolynomial V R).coeff
                (Finsupp.single l.1 1)) =
                if l' = l then (if l.2 then 1 else -1) else 0 := fun l' hl' => by
            by_cases heq : l'.1 = l.1
            · have hl'eq : l' = l := by
                refine Prod.ext heq ?_
                have hl'c : (l.1, l'.2) ∈ c := by
                  rw [← heq]
                  exact List.mem_toFinset.1 hl'
                have hlc : (l.1, l.2) ∈ c := hl
                cases hb : l.2 <;> cases hb' : l'.2
                · rfl
                · rw [hb'] at hl'c; rw [hb] at hlc
                  exact absurd hlc (htaut l.1 hl'c)
                · rw [hb'] at hl'c; rw [hb] at hlc
                  exact absurd hl'c (htaut l.1 hlc)
                · rfl
              rw [hl'eq, ite_eq_left rfl]
              cases l.2
              · simp [coeff_one, coeff_X,
                  ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm]
              · simp [coeff_X]
            · rw [ite_eq_right (fun h => heq (congrArg Prod.fst h))]
              cases l'.2
              · simp [coeff_one, coeff_X, Finsupp.single_eq_single_iff,
                  (Finsupp.single_ne_zero.2 one_ne_zero).symm, heq]
              · simp [coeff_X, Finsupp.single_eq_single_iff, heq]
          rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq',
            ite_eq_left (List.mem_toFinset.2 hl)]
          cases l.2 <;> simp
        rw [← hbit]
        exact (Ineq.holds_iff_eval_toPoly_nonneg (R := R) _ _).1
          ((Clause.holds_toIneq_iff (extendLocal α) c).2 (hsupp S hS α hpos c hc' hall))
    · rw [eval_X]
      cases h : extendLocal α v <;> simp [bitPoint, h]
    · rw [map_sub, map_one, eval_X]
      cases h : extendLocal α v <;> simp [bitPoint, h]

/-- **Local-consistency + PSD moment matrix criterion for Sum-of-Squares**: if a `d`-local
consistent distribution family `μ` has a positive semidefinite multilinear moment matrix on sets
of size at most `d / 2` and locally annihilates degree-bounded multiples of every `f ∈ F`, then
`μ.toLinearMap` is a degree-`d` Sum-of-Squares pseudo-expectation for `F ++ boolAxioms V R`. -/
noncomputable def toSOSPseudoExpectation [Fintype V] (μ : LocalDistFamily V R d)
    {F : List (MvPolynomial V R)}
    (hpsd : ∀ (s : Finset (Finset V)) (a : Finset V → R),
      (∀ A ∈ s, 2 * #A ≤ d) →
      0 ≤ ∑ A ∈ s, ∑ B ∈ s, a A * a B *
        μ.toLinearMap ((∏ v ∈ A, X v) * ∏ v ∈ B, X v))
    (hF : ∀ f ∈ F, ∀ q : MvPolynomial V R, (q * f).totalDegree ≤ d →
      μ.toLinearMap (q * f) = 0) :
    SOS.PseudoExpectation (F ++ Algebraic.boolAxioms V R) d where
  toLinearMap := μ.toLinearMap
  map_one := μ.toLinearMap_one
  map_sq_nonneg s hs := by
    have hsq_eq : μ.toLinearMap (s ^ 2) =
        ∑ m ∈ s.support, ∑ n ∈ s.support,
          s.coeff m * s.coeff n *
            μ.toLinearMap ((∏ v ∈ m.support, X v) * ∏ v ∈ n.support, X v) := by
      rw [sq]
      conv_lhs => rw [s.as_sum, Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [monomial_mul_monomial, toLinearMap_monomial]
      have hprod : (∏ v ∈ m.support, (X v : MvPolynomial V R)) *
          ∏ v ∈ n.support, X v = monomial (squarefreeMonomial m + squarefreeMonomial n) 1 := by
        rw [prod_X_eq_monomial, prod_X_eq_monomial, monomial_mul_monomial, mul_one]
        rfl
      rw [hprod, toLinearMap_monomial, one_mul]
      have hsupp : (m + n).support = (squarefreeMonomial m + squarefreeMonomial n).support := by
        ext v
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
          squarefreeMonomial_apply, squarefreeMonomial_apply]
        by_cases hm : v ∈ m.support <;> by_cases hn : v ∈ n.support
        · have h1 := Finsupp.mem_support_iff.1 hm
          rw [ite_eq_left hm, ite_eq_left hn]
          omega
        · have h1 := Finsupp.mem_support_iff.1 hm
          have h2 := Finsupp.notMem_support_iff.1 hn
          rw [ite_eq_left hm, ite_eq_right hn]
          omega
        · have h1 := Finsupp.notMem_support_iff.1 hm
          have h2 := Finsupp.mem_support_iff.1 hn
          rw [ite_eq_right hm, ite_eq_left hn]
          omega
        · have h1 := Finsupp.notMem_support_iff.1 hm
          have h2 := Finsupp.notMem_support_iff.1 hn
          rw [ite_eq_right hm, ite_eq_right hn]
          omega
      generalize (m + n).support = A at hsupp ⊢
      subst hsupp
      rfl
    rw [hsq_eq]
    let S : Finset (Finset V) := s.support.image Finsupp.support
    let a : Finset V → R := fun A => ∑ m ∈ s.support with m.support = A, s.coeff m
    have hrewrite : ∑ m ∈ s.support, ∑ n ∈ s.support,
          s.coeff m * s.coeff n *
            μ.toLinearMap ((∏ v ∈ m.support, X v) * ∏ v ∈ n.support, X v) =
        ∑ A ∈ S, ∑ B ∈ S, a A * a B * μ.toLinearMap ((∏ v ∈ A, X v) * ∏ v ∈ B, X v) := by
      have hinner (m : V →₀ ℕ) :
          ∑ n ∈ s.support, s.coeff m * s.coeff n *
            μ.toLinearMap ((∏ v ∈ m.support, X v) * ∏ v ∈ n.support, X v) =
          ∑ B ∈ S, s.coeff m * a B *
            μ.toLinearMap ((∏ v ∈ m.support, X v) * ∏ v ∈ B, X v) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finsupp.support)
          (fun n hn => Finset.mem_image_of_mem _ hn)]
        refine Finset.sum_congr rfl fun B _ => ?_
        simp only [a, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.1 hn).2]
      simp_rw [hinner]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finsupp.support)
        (fun m hm => Finset.mem_image_of_mem _ hm)]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]
    rw [hrewrite]
    refine hpsd S a fun A hA => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hA
    have hle : #m.support ≤ s.totalDegree := by
      calc #m.support = (squarefreeMonomial m).degree := (degree_squarefreeMonomial m).symm
        _ ≤ m.degree := degree_squarefreeMonomial_le m
        _ ≤ s.totalDegree := le_totalDegree hm
    omega
  map_mul_eq_zero f hf q hq := by
    rcases List.mem_append.1 hf with hf | hf
    · exact hF f hf q hq
    · obtain ⟨v, rfl⟩ := Algebraic.mem_boolAxioms.1 hf
      exact μ.toLinearMap_mul_boolAxiom v q

end LocalDistFamily

/-! ### Converse: Sherali–Adams pseudo-expectations induce locally consistent distributions -/

namespace PseudoExpectation

variable {I : Set (MvPolynomial V R)} {d : ℕ}

/-- **Converse characterization**: every degree-`d` Sherali–Adams pseudo-expectation over the
Boolean axioms induces a `d`-wise locally consistent distribution family via
`prob S hS α = Ẽ (junta (posSet S α) (negSet S α))`. -/
noncomputable def toLocalDistFamily
    (P : PseudoExpectation I (SOS.Psatz.booleanAxioms V R) d) :
    LocalDistFamily V R d where
  prob S _ α := P.toLinearMap (junta (posSet S α) (negSet S α))
  nonneg S hS α :=
    P.map_junta_nonneg _ _ (disjoint_posSet_negSet S α)
      ((card_posSet_add_card_negSet S α).trans_le hS)
  sum_eq_one S _ := by
    rw [← map_sum, sum_junta_eq_one, P.map_one]
  consistent hTS _ β := by
    rw [← map_sum, sum_junta_marginal hTS β]

/-- **Round-trip on distributions**: converting a `d`-local consistent distribution family to a
Sherali–Adams pseudo-expectation and back recovers the exact same local probabilities. -/
theorem toLocalDistFamily_toSAPseudoExpectation
    (μ : LocalDistFamily V R d) {I : Set (MvPolynomial V R)}
    (hI : ∀ (A B : Finset V) (f : MvPolynomial V R), Disjoint A B → f ∈ I →
      #A + #B + f.totalDegree ≤ d → 0 ≤ μ.toLinearMap (junta A B * f))
    (S : Finset V) (hS : #S ≤ d) (α : S → Bool) :
    (μ.toSAPseudoExpectation hI).toLocalDistFamily.prob S hS α = μ.prob S hS α := by
  change μ.toLinearMap (junta (posSet S α) (negSet S α)) = μ.prob S hS α
  rw [μ.toLinearMap_eq_expect hS ((vars_junta_subset _ _).trans (by rw [posSet_union_negSet]))]
  have hiff (β : S → Bool) :
      ((∀ v ∈ posSet S α, extendLocal β v = true) ∧
        (∀ v ∈ negSet S α, extendLocal β v = false)) ↔ β = α := by
    constructor
    · rintro ⟨h1, h2⟩
      funext ⟨v, hv⟩
      cases hα : α ⟨v, hv⟩
      · have := h2 v (mem_negSet.2 ⟨hv, hα⟩)
        simpa [extendLocal, hv] using this
      · have := h1 v (mem_posSet.2 ⟨hv, hα⟩)
        simpa [extendLocal, hv] using this
    · rintro rfl
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · obtain ⟨hS', hα⟩ := mem_posSet.1 hv
        simp [extendLocal, hS', hα]
      · obtain ⟨hS', hα⟩ := mem_negSet.1 hv
        simp [extendLocal, hS', hα]
  have hterm (β : S → Bool) :
      μ.prob S hS β * eval (bitPoint (extendLocal β)) (junta (posSet S α) (negSet S α)) =
        if β = α then μ.prob S hS α else 0 := by
    rw [eval_bitPoint_junta]
    by_cases hβα : β = α
    · rw [ite_eq_left (hiff β |>.2 hβα), ite_eq_left hβα, hβα, mul_one]
    · rw [ite_eq_right (fun h => hβα (hiff β |>.1 h)), ite_eq_right hβα, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Round-trip on low-degree polynomials**: the canonical linear map of `P.toLocalDistFamily`
agrees with `P.toLinearMap` on every polynomial of total degree at most `d`. -/
theorem toLocalDistFamily_toLinearMap_eq
    (P : PseudoExpectation I (SOS.Psatz.booleanAxioms V R) d)
    {p : MvPolynomial V R} (hp : p.totalDegree ≤ d) :
    P.toLocalDistFamily.toLinearMap p = P.toLinearMap p := by
  obtain ⟨L, hLsum, hLmem, hLdeg⟩ := exists_eqTerms_sub_multilinearize p
  have hPsub : P.toLinearMap (p - multilinearize p) = 0 := by
    rw [← hLsum, map_list_sum, List.map_map]
    exact List.sum_eq_zero (List.forall_mem_map.2 fun q hq =>
      P.map_mul_eq_zero q.2 (hLmem q hq) q.1 ((hLdeg q hq).trans hp))
  rw [map_sub, sub_eq_zero] at hPsub
  rw [hPsub, multilinearize_eq_sum]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : #m.support ≤ d := by
    calc #m.support = (squarefreeMonomial m).degree := (degree_squarefreeMonomial m).symm
      _ ≤ m.degree := degree_squarefreeMonomial_le m
      _ ≤ p.totalDegree := le_totalDegree hm
      _ ≤ d := hp
  rw [LocalDistFamily.toLinearMap_monomial, dite_eq_left hmd]
  have hpos : posSet m.support (fun _ => true) = m.support := by
    ext v; simp [mem_posSet]
  have hneg : negSet m.support (fun _ => true) = ∅ := by
    ext v; simp [mem_negSet]
  change p.coeff m * P.toLinearMap (junta (posSet m.support fun _ => true)
      (negSet m.support fun _ => true)) =
    P.toLinearMap (monomial (squarefreeMonomial m) (p.coeff m))
  rw [hpos, hneg, junta, Finset.prod_empty, mul_one]
  have hmon : monomial (squarefreeMonomial m) (p.coeff m) =
      p.coeff m • (∏ v ∈ m.support, (X v : MvPolynomial V R)) := by
    rw [prod_X_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
    rfl
  rw [hmon, map_smul, smul_eq_mul]

end PseudoExpectation

end LocalDist

end Cslib.Logic.PL.SheraliAdams
