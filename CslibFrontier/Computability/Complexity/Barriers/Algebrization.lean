/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Algebraic Oracle Extensions, Interactive Sumcheck, and the Algebrization Barrier

This module develops a standalone formalization of algebraic oracle extensions, the interactive
sumcheck protocol over commutative rings and finite fields, the algebrization barrier framework
with concrete relativizing and algebrizing collapse/separation witnesses, and algebraic lower-bound
barriers (algebraic natural proofs and shifted partial derivatives).

## Main definitions

* `Cslib.Complexity.Algebrization.BoolAssignment`, `BoolLiteral`, `BoolClause`, `BoolCNF`:
  Boolean formulas in conjunctive normal form on `Fin n` and their arithmetization (`cnfArith`).
* `Cslib.Complexity.Algebrization.SumcheckProver`, `sumcheckVerifyAux`, `sumcheckVerifyWithBounds`,
  `sumcheckVerify`, `honestSumcheckProver`: the interactive sumcheck protocol with per-variable
  degree bounds and single-point final evaluation.
* `Cslib.Complexity.Algebrization.IsAlgebraicExtension`, `lagrangeCube`, `multilinearExt`:
  low-degree algebraic extensions of Boolean oracle slices and the canonical multilinear extension.
* `Cslib.Complexity.Algebrization.algebrizingVerify`, `AlgebrizingInclusion`,
  `AlgebrizingSeparation`, `BoolQueryTree`: the algebrization barrier framework and adaptive
  Boolean query trees.
* `Cslib.Complexity.Algebrization.BoundedExp`, `AlgebraicNaturalProperty`, `IsAlgHittingSetGen`,
  `IsAlgPRG`: algebraic natural properties and algebraic hitting-set / pseudorandom generators.
* `Cslib.Complexity.Algebrization.iterPDeriv`, `shiftedPartialSpan`, `shiftedPartialDim`:
  iterated partial derivatives and shifted-partial-derivative dimension.

## Main results

* `cnfArith_eval_bool`, `cnfArith_degreeOf_le`, `cnf_modelCount_eq_hypercubeSum`: exact
  arithmetization of CNF evaluation and model counting on `{0, 1}^n`.
* `sumcheck_completeness`, `sumcheck_soundness`, `sumcheck_soundness_prob`: perfect completeness
  and soundness error bound `(∑ i, deg_i g) / |Fq|` for interactive sumcheck over any finite field.
* `multilinearExt_agrees`, `multilinearExt_degreeOf_le`, `multilinearExt_unique`,
  `nonunique_quadratic_extension`: existence and uniqueness of multilinear extensions, contrasted
  with non-uniqueness for degree `≥ 2`.
* `algebrizing_sumcheck_unsat`: single-query algebrizing sumcheck protocol deciding whether a
  Boolean oracle slice is identically `false`, with soundness error `≤ m / |Fq|`.
* `algebrization_inclusion_barrier`, `algebrization_separation_barrier`,
  `boolQueryTree_cannot_decide_unsat`, `algebrizing_collapse_witness`,
  `multilinear_vanishing_on_few_points`: barrier meta-theorems and concrete collapse/separation
  witnesses contrasting Boolean oracle queries against algebraic oracle access.
* `alg_natural_breaks_alg_prg`: an algebraic natural property refutes every algebraic hitting-set
  generator and algebraic pseudorandom generator in its target class.
* `shiftedPartialDim_subadditive`, `shiftedPartialDim_padded_le`: subadditivity and padding-order
  independence `≤ C(N + m + ℓ, m + ℓ)` for shifted-partial-derivative dimension.
-/

public section

namespace Cslib.Complexity.Algebrization

noncomputable section

/-! ## 1. Boolean Hypercube and Arithmetization of CNF Formulas -/

/-- A Boolean truth assignment to `n` variables. -/
abbrev BoolAssignment (n : ℕ) : Type := Fin n → Bool

/-- A propositional literal over `Fin n`: a variable index and a polarity flag (`true` for
positive, `false` for negated). -/
structure BoolLiteral (n : ℕ) where
  /-- The variable index of the literal. -/
  var : Fin n
  /-- Polarity: `true` for `x_i`, `false` for `¬x_i`. -/
  positive : Bool
  deriving DecidableEq

/-- Evaluate a literal under a Boolean truth assignment. -/
def BoolLiteral.eval {n : ℕ} (l : BoolLiteral n) (x : BoolAssignment n) : Bool :=
  if l.positive then x l.var else !(x l.var)

/-- Logical negation of a literal. -/
def BoolLiteral.neg {n : ℕ} (l : BoolLiteral n) : BoolLiteral n :=
  ⟨l.var, !l.positive⟩

/-- Evaluating a negated literal negates the evaluation of the original literal. -/
theorem BoolLiteral.eval_neg {n : ℕ} (l : BoolLiteral n) (x : BoolAssignment n) :
    l.neg.eval x = !(l.eval x) := by
  cases l with
  | mk v p => cases p <;> cases hx : x v <;> simp [BoolLiteral.eval, BoolLiteral.neg, hx]

/-- A disjunctive clause over `Fin n`. -/
abbrev BoolClause (n : ℕ) : Type := List (BoolLiteral n)

/-- Evaluate a clause (disjunction of literals) under a Boolean truth assignment. -/
def BoolClause.eval {n : ℕ} (C : BoolClause n) (x : BoolAssignment n) : Bool :=
  C.any (fun l => l.eval x)

/-- A conjunctive normal form (CNF) formula over `Fin n`. -/
abbrev BoolCNF (n : ℕ) : Type := List (BoolClause n)

/-- Evaluate a CNF formula (conjunction of clauses) under a Boolean truth assignment. -/
def BoolCNF.eval {n : ℕ} (F : BoolCNF n) (x : BoolAssignment n) : Bool :=
  F.all (fun C => C.eval x)

/-- Number of satisfying assignments of a CNF formula `F` over `{0, 1}^n`. -/
def BoolCNF.modelCount {n : ℕ} (F : BoolCNF n) : ℕ :=
  (Finset.univ.filter fun x : BoolAssignment n => F.eval x = true).card

/-- Embed `Bool` into any type with `0` and `1` via `false ↦ 0`, `true ↦ 1`. -/
def boolToRing {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Map a Boolean truth assignment `x : BoolAssignment n` to `{0, 1}^n ⊆ R^n`. -/
def assignToPoint {R : Type*} [Zero R] [One R] {n : ℕ} (x : BoolAssignment n) : Fin n → R :=
  fun i => boolToRing (x i)

/-- Sum of evaluations of a multivariate polynomial over the Boolean hypercube `{0, 1}^n`. -/
def hypercubeSum {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin n) R) : R :=
  ∑ x : BoolAssignment n, MvPolynomial.eval (assignToPoint x) g

/-! ### Elementary Individual-Degree Helpers on `MvPolynomial` -/

/-- A constant multivariate polynomial has degree `0` in every variable. -/
theorem degreeOf_C_eq_zero {R σ : Type*} [CommSemiring R] (c : R) (i : σ) :
    (MvPolynomial.C c : MvPolynomial σ R).degreeOf i = 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · subst h0; simp
  · exact absurd rfl hm

/-- The degree of variable `X j` in variable `i` is at most `1` if `j = i`, and `0` otherwise. -/
theorem degreeOf_X_le {R σ : Type*} [CommSemiring R] [DecidableEq σ] (j i : σ) :
    (MvPolynomial.X j : MvPolynomial σ R).degreeOf i ≤ if j = i then 1 else 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hs
  · subst hs
    by_cases hji : j = i <;> simp [hji]
  · exact absurd rfl hm

/-- Individual degree of a sum is at most the maximum of the individual degrees. -/
theorem degreeOf_add_le_max {R σ : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (i : σ) :
    (p + q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  have hsub := MvPolynomial.support_add (p := p) (q := q) hm
  rw [Finset.mem_union] at hsub
  rcases hsub with hp | hq
  · exact le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hq) (le_max_right _ _)

/-- Individual degree of `1 - p` is at most the individual degree of `p`. -/
theorem degreeOf_one_sub_le {R σ : Type*} [CommRing R]
    (p : MvPolynomial σ R) (i : σ) :
    (1 - p).degreeOf i ≤ p.degreeOf i := by
  have hrw : (1 - p : MvPolynomial σ R) = MvPolynomial.C 1 + MvPolynomial.C (-1) * p := by
    simp [sub_eq_add_neg]
  rw [hrw]
  calc
    (MvPolynomial.C 1 + MvPolynomial.C (-1) * p).degreeOf i
        ≤ max ((MvPolynomial.C (1 : R)).degreeOf i) ((MvPolynomial.C (-1) * p).degreeOf i) :=
      degreeOf_add_le_max _ _ _
    _ ≤ max 0 ((MvPolynomial.C (-1 : R)).degreeOf i + p.degreeOf i) := by
      rw [degreeOf_C_eq_zero]
      exact max_le_max le_rfl (MvPolynomial.degreeOf_mul_le i _ _)
    _ = p.degreeOf i := by
      rw [degreeOf_C_eq_zero, zero_add, Nat.zero_max]

/-- Polynomial indicator of `l.eval x = false`: `1 - X_{l.var}` for positive literals,
`X_{l.var}` for negative literals. -/
def litFalsePoly {R : Type*} [CommRing R] {n : ℕ}
    (l : BoolLiteral n) : MvPolynomial (Fin n) R :=
  if l.positive then 1 - MvPolynomial.X l.var else MvPolynomial.X l.var

/-- On `{0, 1}^n`, `litFalsePoly l` evaluates to `0` when `l` is satisfied and `1` otherwise. -/
theorem litFalsePoly_eval_bool {R : Type*} [CommRing R] {n : ℕ}
    (l : BoolLiteral n) (x : BoolAssignment n) :
    MvPolynomial.eval (assignToPoint x) (litFalsePoly (R := R) l) =
      if l.eval x then 0 else 1 := by
  unfold litFalsePoly BoolLiteral.eval
  cases l.positive <;> cases hx : x l.var <;>
    simp [assignToPoint, boolToRing, hx]

/-- Individual degree bound for `litFalsePoly l`. -/
theorem litFalsePoly_degreeOf_le {R : Type*} [CommRing R] {n : ℕ}
    (l : BoolLiteral n) (i : Fin n) :
    (litFalsePoly (R := R) l).degreeOf i ≤ if l.var = i then 1 else 0 := by
  unfold litFalsePoly
  by_cases hp : l.positive = true
  · simp only [hp, ↓reduceIte]
    exact le_trans (degreeOf_one_sub_le _ _) (degreeOf_X_le l.var i)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact degreeOf_X_le l.var i

/-- Check whether clause `C` contains both a literal and its negation (tautological clause). -/
def clauseIsTaut {n : ℕ} (C : BoolClause n) : Bool :=
  C.any fun l => decide (l.neg ∈ C)

/-- Multilinear clause arithmetization: `1` if `C` is tautological, otherwise
`1 - ∏_{l ∈ C.toFinset} litFalsePoly l`. Deduplicating via `C.toFinset` and detecting opposite
literals ensures individual degree `≤ 1` in every variable for every clause. -/
def clauseArith {R : Type*} [CommRing R] {n : ℕ}
    (C : BoolClause n) : MvPolynomial (Fin n) R :=
  if clauseIsTaut C then 1 else 1 - ∏ l ∈ C.toFinset, litFalsePoly l

/-- On `{0, 1}^n`, `clauseArith C` agrees with `boolToRing (C.eval x)`. -/
theorem clauseArith_eval_bool {R : Type*} [CommRing R] {n : ℕ}
    (C : BoolClause n) (x : BoolAssignment n) :
    MvPolynomial.eval (assignToPoint x) (clauseArith (R := R) C) =
      boolToRing (C.eval x) := by
  unfold clauseArith
  by_cases htaut : clauseIsTaut C = true
  · have htrue : C.eval x = true := by
      simp only [clauseIsTaut, List.any_eq_true, decide_eq_true_eq] at htaut
      rcases htaut with ⟨l, hl, hlneg⟩
      simp only [BoolClause.eval, List.any_eq_true]
      cases hleval : l.eval x
      · exact ⟨l.neg, hlneg, by simp [BoolLiteral.eval_neg, hleval]⟩
      · exact ⟨l, hl, hleval⟩
    simp [htaut, htrue, boolToRing]
  · have htaut_f : clauseIsTaut C = false := Bool.eq_false_iff.mpr htaut
    simp only [htaut_f, Bool.false_eq_true, ↓reduceIte, map_sub, map_one, map_prod]
    by_cases hce : C.eval x = true
    · have hce' := hce
      simp only [BoolClause.eval, List.any_eq_true] at hce'
      rcases hce' with ⟨l₀, hl₀, hl₀eval⟩
      have hzero : (∏ l ∈ C.toFinset,
          MvPolynomial.eval (assignToPoint (R := R) x) (litFalsePoly l)) = 0 := by
        refine Finset.prod_eq_zero (List.mem_toFinset.mpr hl₀) ?_
        rw [litFalsePoly_eval_bool, hl₀eval]
        simp
      rw [hzero, hce]
      simp [boolToRing]
    · have hcfalse : C.eval x = false := Bool.eq_false_iff.mpr hce
      have hallfalse : ∀ l ∈ C.toFinset, l.eval x = false := by
        intro l hl
        rw [List.mem_toFinset] at hl
        have hcfalse' := hcfalse
        simp only [BoolClause.eval, List.any_eq_false] at hcfalse'
        simpa using hcfalse' l hl
      have hone : (∏ l ∈ C.toFinset,
          MvPolynomial.eval (assignToPoint (R := R) x) (litFalsePoly l)) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        rw [litFalsePoly_eval_bool, hallfalse l hl]
        simp
      rw [hone, hcfalse]
      simp [boolToRing]

private theorem prod_litFalsePoly_degreeOf_le {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (BoolLiteral n)) (i : Fin n) :
    (∏ l ∈ S, litFalsePoly (R := R) l).degreeOf i ≤ (S.filter fun l => l.var = i).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s hnotmem ih =>
      rw [Finset.prod_insert hnotmem, Finset.filter_insert]
      have hmul := MvPolynomial.degreeOf_mul_le i (litFalsePoly (R := R) a)
        (∏ l ∈ s, litFalsePoly (R := R) l)
      have ha := litFalsePoly_degreeOf_le (R := R) a i
      split_ifs with hvar
      · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
        simp only [hvar, ↓reduceIte] at ha
        omega
      · simp only [hvar, ↓reduceIte] at ha
        omega

/-- Every clause arithmetization is multilinear (individual degree `≤ 1` in each variable). -/
theorem clauseArith_degreeOf_le {R : Type*} [CommRing R] {n : ℕ}
    (C : BoolClause n) (i : Fin n) :
    (clauseArith (R := R) C).degreeOf i ≤ 1 := by
  unfold clauseArith
  by_cases htaut : clauseIsTaut C = true
  · simp [htaut]
  · simp only [htaut, Bool.false_eq_true, ↓reduceIte]
    refine le_trans (degreeOf_one_sub_le _ _) ?_
    refine le_trans (prod_litFalsePoly_degreeOf_le C.toFinset i) ?_
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    simp only [Finset.mem_filter, List.mem_toFinset] at hl₁ hl₂
    rcases l₁ with ⟨v₁, p₁⟩
    rcases l₂ with ⟨v₂, p₂⟩
    dsimp only at hl₁ hl₂
    have hv : v₁ = v₂ := hl₁.2.trans hl₂.2.symm
    subst hv
    by_cases hp : p₁ = p₂
    · subst hp; rfl
    · exfalso
      apply htaut
      simp only [clauseIsTaut, List.any_eq_true, decide_eq_true_eq]
      refine ⟨⟨v₁, p₁⟩, hl₁.1, ?_⟩
      have hneg : (BoolLiteral.mk v₁ p₁).neg = ⟨v₁, p₂⟩ := by
        cases p₁ <;> cases p₂ <;> simp [BoolLiteral.neg] at hp ⊢
      rw [hneg]
      exact hl₂.1

/-- Canonical arithmetization `P_F ∈ MvPolynomial (Fin n) R` of a CNF formula `F : BoolCNF n`. -/
def cnfArith {R : Type*} [CommRing R] {n : ℕ}
    (F : BoolCNF n) : MvPolynomial (Fin n) R :=
  (F.map clauseArith).prod

/-- Individual degree bound: `deg_{x_i}(P_F) ≤ |F|` for every `i : Fin n`. -/
theorem cnfArith_degreeOf_le {R : Type*} [CommRing R] {n : ℕ}
    (F : BoolCNF n) (i : Fin n) :
    (cnfArith (R := R) F).degreeOf i ≤ F.length := by
  induction F with
  | nil => simp [cnfArith]
  | cons C Fs ih =>
      change (clauseArith (R := R) C * cnfArith (R := R) Fs).degreeOf i ≤ Fs.length + 1
      have hmul := MvPolynomial.degreeOf_mul_le i (clauseArith (R := R) C)
        (cnfArith (R := R) Fs)
      have hC := clauseArith_degreeOf_le (R := R) C i
      omega

/-- `cnfArith F` agrees with `F.eval` at every point of the Boolean hypercube `{0, 1}^n`. -/
theorem cnfArith_eval_bool {R : Type*} [CommRing R] {n : ℕ}
    (F : BoolCNF n) (x : BoolAssignment n) :
    MvPolynomial.eval (assignToPoint x) (cnfArith (R := R) F) =
      boolToRing (F.eval x) := by
  induction F with
  | nil => simp [cnfArith, BoolCNF.eval, boolToRing]
  | cons C Fs ih =>
      change MvPolynomial.eval (assignToPoint x)
          (clauseArith (R := R) C * cnfArith (R := R) Fs) =
        boolToRing (C.eval x && BoolCNF.eval Fs x)
      rw [map_mul, clauseArith_eval_bool, ih]
      cases C.eval x <;> cases BoolCNF.eval Fs x <;> simp [boolToRing]

/-- Summing `cnfArith F` over `{0, 1}^n` yields `(F.modelCount : R)`. -/
theorem cnf_modelCount_eq_hypercubeSum {R : Type*} [CommRing R] {n : ℕ} (F : BoolCNF n) :
    hypercubeSum (cnfArith (R := R) F) = (F.modelCount : R) := by
  unfold hypercubeSum BoolCNF.modelCount
  simp_rw [cnfArith_eval_bool, boolToRing]
  rw [Finset.sum_boole]

/-! ## 2. Interactive Sumcheck Protocol -/

/-- Specialize variable `0` of an `(n + 1)`-variate polynomial `g` to `a : R`, shifting
variables `1..n` to `0..n-1`. -/
def fixFirstVar {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) (a : R) : MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂ MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X) g

/-- Evaluating `fixFirstVar g a` at `y` equals evaluating `g` at `Fin.cons a y`. -/
theorem eval_fixFirstVar {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) (a : R) (y : Fin n → R) :
    MvPolynomial.eval y (fixFirstVar g a) = MvPolynomial.eval (Fin.cons a y) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [fixFirstVar]
  | add p q ihp ihq =>
      unfold fixFirstVar at ihp ihq ⊢
      simp [MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p i ih =>
      unfold fixFirstVar at ih ⊢
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X, ih]
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp

/-- Fixing variable `0` does not increase individual degree in any remaining variable. -/
theorem fixFirstVar_degreeOf_le {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) (a : R) (j : Fin n) :
    (fixFirstVar g a).degreeOf j ≤ g.degreeOf j.succ := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum g]
  have hsum : fixFirstVar (∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s)) a =
      ∑ s ∈ g.support, fixFirstVar (MvPolynomial.monomial s (g.coeff s)) a := by
    unfold fixFirstVar
    exact map_sum (MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.cons (MvPolynomial.C a) MvPolynomial.X)) _ _
  rw [hsum]
  have hsup : ∀ (S : Finset (Fin (n + 1) →₀ ℕ))
      (f : (Fin (n + 1) →₀ ℕ) → MvPolynomial (Fin n) R),
      (∀ s ∈ S, (f s).degreeOf j ≤ g.degreeOf j.succ) →
      (∑ s ∈ S, f s).degreeOf j ≤ g.degreeOf j.succ := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert s₀ s' hnm ihs =>
        rw [Finset.sum_insert hnm]
        exact le_trans (degreeOf_add_le_max _ _ _)
          (max_le (hf s₀ (Finset.mem_insert_self _ _))
            (ihs fun s hs => hf s (Finset.mem_insert_of_mem hs)))
  refine hsup g.support _ fun s hs => ?_
  have hs_le : s j.succ ≤ g.degreeOf j.succ := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ => m j.succ) hs
  have hmono : fixFirstVar (MvPolynomial.monomial s (g.coeff s)) a =
      MvPolynomial.C (g.coeff s * a ^ (s 0)) *
        ∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) R) ^ (s k.succ) := by
    unfold fixFirstVar
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rw [Fin.prod_univ_succ]
    simp [MvPolynomial.C_pow, mul_assoc, MvPolynomial.C_mul]
  rw [hmono]
  refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
  rw [degreeOf_C_eq_zero, zero_add]
  have hprod : ∀ (T : Finset (Fin n)),
      (∏ k ∈ T, (MvPolynomial.X k : MvPolynomial (Fin n) R) ^ (s k.succ)).degreeOf j ≤
        ∑ k ∈ T, if k = j then s k.succ else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k₀ T' hk ihT =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk]
        refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) (Nat.add_le_add ?_ ihT)
        have hpow : ∀ m : ℕ, ((MvPolynomial.X k₀ : MvPolynomial (Fin n) R) ^ m).degreeOf j ≤
            m * (if k₀ = j then 1 else 0) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [pow_succ, Nat.succ_mul]
              refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) (Nat.add_le_add ihm ?_)
              exact degreeOf_X_le k₀ j
        have hp := hpow (s k₀.succ)
        split_ifs at hp ⊢ <;> omega
  refine le_trans (hprod Finset.univ) ?_
  simpa using hs_le

/-- Univariate polynomial obtained from `g(X, y)` by summing `y` over `{0, 1}^n`. -/
def partialUniPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) : Polynomial R :=
  ∑ y : BoolAssignment n,
    MvPolynomial.eval₂ Polynomial.C
      (Fin.cons Polynomial.X (fun k => Polynomial.C (assignToPoint y k))) g

/-- Evaluating `partialUniPoly g` at `a` equals the hypercube sum of `fixFirstVar g a`. -/
theorem eval_partialUniPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) (a : R) :
    (partialUniPoly g).eval a = hypercubeSum (fixFirstVar g a) := by
  unfold partialUniPoly hypercubeSum
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [eval_fixFirstVar]
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
        map_mul, MvPolynomial.eval_X] at ih ⊢
      rw [ih]
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k; simp

/-- Summing `partialUniPoly g` at `0` and `1` recovers `hypercubeSum g`. -/
theorem partialUniPoly_eval_zero_add_one {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) :
    (partialUniPoly g).eval 0 + (partialUniPoly g).eval 1 = hypercubeSum g := by
  rw [eval_partialUniPoly, eval_partialUniPoly]
  unfold hypercubeSum
  simp_rw [eval_fixFirstVar]
  have hbij : (∑ x : BoolAssignment (n + 1), MvPolynomial.eval (assignToPoint x) g) =
      ∑ b : Bool, ∑ y : BoolAssignment n, MvPolynomial.eval (assignToPoint (Fin.cons b y)) g := by
    have h1 : (∑ x : BoolAssignment (n + 1), MvPolynomial.eval (assignToPoint x) g) =
        ∑ p : Bool × BoolAssignment n,
          MvPolynomial.eval (assignToPoint (Fin.cons p.1 p.2)) g := by
      refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) _ _ ?_).symm
      intro p; rfl
    rw [h1, Fintype.sum_prod_type]
  rw [hbij, Fintype.sum_bool, add_comm]
  have hc0 : ∀ y : BoolAssignment n,
      Fin.cons (0 : R) (assignToPoint y) = assignToPoint (Fin.cons false y) := by
    intro y; funext i; refine Fin.cases ?_ ?_ i <;> simp [assignToPoint, boolToRing]
  have hc1 : ∀ y : BoolAssignment n,
      Fin.cons (1 : R) (assignToPoint y) = assignToPoint (Fin.cons true y) := by
    intro y; funext i; refine Fin.cases ?_ ?_ i <;> simp [assignToPoint, boolToRing]
  simp_rw [hc0, hc1]

/-- The degree of `partialUniPoly g` is at most the degree of `g` in variable `0`. -/
theorem partialUniPoly_natDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) R) :
    (partialUniPoly g).natDegree ≤ g.degreeOf 0 := by
  classical
  unfold partialUniPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  conv_lhs => rw [MvPolynomial.as_sum g]
  let v : Fin (n + 1) → Polynomial R :=
    @Fin.cons n (fun _ => Polynomial R) Polynomial.X
      (fun k => Polynomial.C (assignToPoint y k))
  have hsum : MvPolynomial.eval₂ Polynomial.C v
      (∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s)) =
      ∑ s ∈ g.support, MvPolynomial.eval₂ Polynomial.C v
        (MvPolynomial.monomial s (g.coeff s)) :=
    map_sum (MvPolynomial.eval₂Hom Polynomial.C v) _ _
  rw [hsum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hs0 : s 0 ≤ g.degreeOf 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ => m 0) hs
  rw [MvPolynomial.eval₂_monomial]
  have hfinsupp : s.prod (fun i e => v i ^ e) = ∏ i : Fin (n + 1), v i ^ (s i) :=
    Finsupp.prod_fintype s (fun i e => v i ^ e) (fun i => pow_zero (v i))
  rw [hfinsupp, Fin.prod_univ_succ]
  have hv0 : v 0 = Polynomial.X :=
    @Fin.cons_zero n (fun _ => Polynomial R) Polynomial.X _
  have hvs : ∀ i : Fin n, v i.succ = Polynomial.C (assignToPoint (R := R) y i) :=
    fun i => @Fin.cons_succ n (fun _ => Polynomial R) Polynomial.X _ i
  simp only [hv0, hvs]
  have hconst : (∏ i : Fin n, (Polynomial.C (assignToPoint (R := R) y i)) ^ (s i.succ)) =
      Polynomial.C (∏ i : Fin n, (assignToPoint (R := R) y i) ^ (s i.succ)) := by
    have hfin : ∀ (T : Finset (Fin n)),
        (∏ i ∈ T, (Polynomial.C (assignToPoint (R := R) y i)) ^ (s i.succ)) =
          Polynomial.C (∏ i ∈ T, (assignToPoint (R := R) y i) ^ (s i.succ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert k₀ T' hk ihT =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk, ihT, ← Polynomial.C_pow,
            ← Polynomial.C_mul]
    exact hfin Finset.univ
  rw [hconst]
  calc
    (Polynomial.C (g.coeff s) *
        (Polynomial.X ^ (s 0) * Polynomial.C (∏ i : Fin n, assignToPoint y i ^ s i.succ))).natDegree
        ≤ (Polynomial.C (g.coeff s)).natDegree +
            (Polynomial.X ^ (s 0) *
              Polynomial.C (∏ i : Fin n, assignToPoint y i ^ s i.succ)).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + ((Polynomial.X : Polynomial R) ^ (s 0)).natDegree +
          (Polynomial.C (∏ i : Fin n, assignToPoint y i ^ s i.succ)).natDegree := by
      have hm := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial R) ^ (s 0))
        (q := Polynomial.C (∏ i : Fin n, assignToPoint y i ^ s i.succ))
      have hc1 := Polynomial.natDegree_C (g.coeff s)
      omega
    _ ≤ s 0 := by
      have hx := Polynomial.natDegree_X_pow_le (R := R) (s 0)
      have hc2 := Polynomial.natDegree_C (∏ i : Fin n, assignToPoint (R := R) y i ^ s i.succ)
      omega
    _ ≤ g.degreeOf 0 := hs0

/-- An `n`-round interactive sumcheck prover over `Fq`: in round `j : Fin n`, given the
prior challenges `Fin j → Fq`, the prover sends a univariate polynomial `Polynomial Fq`. -/
def SumcheckProver (Fq : Type*) [Semiring Fq] (n : ℕ) : Type _ :=
  (j : Fin n) → (Fin j → Fq) → Polynomial Fq

/-- Core single-query sumcheck verifier: inspects only the degree bounds `d : Fin n → ℕ`,
the single scalar evaluation `finalVal = g(r)` at the random point `r : Fin n → Fq`,
claimed sum `c`, and the prover's round polynomials. -/
def sumcheckVerifyAux {Fq : Type*} [Semiring Fq] [DecidableEq Fq] :
    (n : ℕ) → (Fin n → ℕ) → Fq → Fq → SumcheckProver Fq n → (Fin n → Fq) → Bool
  | 0, _, finalVal, c, _, _ => decide (c = finalVal)
  | n + 1, d, finalVal, c, P, r =>
      let s₀ := P 0 Fin.elim0
      decide (s₀.natDegree ≤ d 0 ∧ s₀.eval 0 + s₀.eval 1 = c) &&
        sumcheckVerifyAux n (Fin.tail d) finalVal (s₀.eval (r 0))
          (fun j pref => P j.succ (Fin.cons (r 0) pref)) (Fin.tail r)

/-- Sumcheck verifier with explicit per-variable degree bounds `d`. -/
def sumcheckVerifyWithBounds {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq]
    {n : ℕ} (d : Fin n → ℕ) (g : MvPolynomial (Fin n) Fq) (c : Fq)
    (P : SumcheckProver Fq n) (r : Fin n → Fq) : Bool :=
  sumcheckVerifyAux n d (MvPolynomial.eval r g) c P r

/-- Canonical `n`-round sumcheck verifier for `g : MvPolynomial (Fin n) Fq` and claim `c`. -/
def sumcheckVerify {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq]
    {n : ℕ} (g : MvPolynomial (Fin n) Fq) (c : Fq)
    (P : SumcheckProver Fq n) (r : Fin n → Fq) : Bool :=
  sumcheckVerifyWithBounds (fun i => g.degreeOf i) g c P r

/-- Honest sumcheck prover computing partial hypercube sums round by round. -/
def honestSumcheckProver {Fq : Type*} [CommSemiring Fq] :
    {n : ℕ} → MvPolynomial (Fin n) Fq → SumcheckProver Fq n
  | 0, _, j => j.elim0
  | _ + 1, g, j =>
      Fin.cases (fun _ => partialUniPoly g)
        (fun j' pref =>
          honestSumcheckProver (fixFirstVar g (pref ⟨0, Nat.succ_pos _⟩)) j'
            (fun k => pref k.succ)) j

/-- Completeness of sumcheck with explicit per-variable degree bounds `d`. -/
theorem sumcheck_completeness_withBounds {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq] :
    ∀ {n : ℕ} (d : Fin n → ℕ) (g : MvPolynomial (Fin n) Fq)
      (_hd : ∀ i : Fin n, g.degreeOf i ≤ d i) (r : Fin n → Fq),
      sumcheckVerifyWithBounds d g (hypercubeSum g) (honestSumcheckProver g) r = true
  | 0, _, g, _, r => by
      have hr : r = assignToPoint Fin.elim0 := by funext i; exact i.elim0
      have hsum : hypercubeSum g = MvPolynomial.eval r g := by
        unfold hypercubeSum
        rw [Fintype.sum_subsingleton _ Fin.elim0, hr]
      simp [sumcheckVerifyWithBounds, sumcheckVerifyAux, hsum]
  | n + 1, d, g, hd, r => by
      unfold sumcheckVerifyWithBounds sumcheckVerifyAux
      have hs0 : honestSumcheckProver g 0 Fin.elim0 = partialUniPoly g := rfl
      rw [hs0]
      dsimp only
      have hdeg : (partialUniPoly g).natDegree ≤ d 0 :=
        le_trans (partialUniPoly_natDegree_le g) (hd 0)
      have hsum01 : (partialUniPoly g).eval 0 + (partialUniPoly g).eval 1 = hypercubeSum g :=
        partialUniPoly_eval_zero_add_one g
      have heval_r0 : (partialUniPoly g).eval (r 0) = hypercubeSum (fixFirstVar g (r 0)) :=
        eval_partialUniPoly g (r 0)
      have hprov : (fun (j : Fin n) (pref : Fin j → Fq) =>
          honestSumcheckProver g j.succ (Fin.cons (r 0) pref)) =
          honestSumcheckProver (fixFirstVar g (r 0)) := by
        funext j pref
        simp only [honestSumcheckProver, Fin.cases_succ]
        let pref' : Fin (j.val + 1) → Fq := @Fin.cons j.val (fun _ => Fq) (r 0) pref
        change honestSumcheckProver (fixFirstVar g (pref' ⟨0, Nat.succ_pos j.val⟩)) j
            (fun k => pref' k.succ) =
          honestSumcheckProver (fixFirstVar g (r 0)) j pref
        have hidx : (⟨0, Nat.succ_pos j.val⟩ : Fin (j.val + 1)) = 0 := rfl
        have h0 : pref' 0 = r 0 := @Fin.cons_zero j.val (fun _ => Fq) (r 0) pref
        have htl : (fun k : Fin j.val => pref' k.succ) = pref := by
          funext k
          exact @Fin.cons_succ j.val (fun _ => Fq) (r 0) pref k
        rw [hidx, h0, htl]
      have hfinal : MvPolynomial.eval r g =
          MvPolynomial.eval (Fin.tail r) (fixFirstVar g (r 0)) := by
        rw [eval_fixFirstVar, Fin.cons_self_tail]
      have hd' : ∀ j : Fin n, (fixFirstVar g (r 0)).degreeOf j ≤ Fin.tail d j := by
        intro j
        exact le_trans (fixFirstVar_degreeOf_le g (r 0) j) (hd j.succ)
      rw [heval_r0, hprov, hfinal]
      simp only [hdeg, hsum01, and_self, decide_true, Bool.true_and]
      exact sumcheck_completeness_withBounds (Fin.tail d) (fixFirstVar g (r 0)) hd' (Fin.tail r)

/-- Perfect completeness of interactive sumcheck: for every polynomial `g` and every verifier
challenge tuple `r : Fin n → Fq`, the honest prover is accepted. -/
theorem sumcheck_completeness {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq]
    {n : ℕ} (g : MvPolynomial (Fin n) Fq) (r : Fin n → Fq) :
    sumcheckVerify g (hypercubeSum g) (honestSumcheckProver g) r = true :=
  sumcheck_completeness_withBounds (fun i => g.degreeOf i) g (fun _ => le_rfl) r

/-- Root-counting helper: two distinct univariate polynomials of degree `≤ D` over a finite field
agree on at most `D` points. -/
theorem card_eq_eval_le_of_ne {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {s h : Polynomial Fq} {D : ℕ} (hne : s ≠ h) (hs : s.natDegree ≤ D) (hh : h.natDegree ≤ D) :
    (Finset.univ.filter fun a : Fq => s.eval a = h.eval a).card ≤ D := by
  have hsub_ne : s - h ≠ 0 := sub_ne_zero.mpr hne
  have hsub_sub : (Finset.univ.filter fun a : Fq => s.eval a = h.eval a) ⊆
      (s - h).roots.toFinset := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, sub_eq_zero]
    exact ha
  calc
    (Finset.univ.filter fun a : Fq => s.eval a = h.eval a).card
        ≤ (s - h).roots.toFinset.card := Finset.card_le_card hsub_sub
    _ ≤ (s - h).roots.card := Multiset.toFinset_card_le _
    _ ≤ (s - h).natDegree := Polynomial.card_roots' (s - h)
    _ ≤ max s.natDegree h.natDegree := Polynomial.natDegree_sub_le s h
    _ ≤ D := max_le hs hh

/-- General sumcheck soundness with explicit individual degree bounds `d : Fin n → ℕ`. -/
theorem sumcheck_soundness_withBounds {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    ∀ {n : ℕ} (d : Fin n → ℕ) (g : MvPolynomial (Fin n) Fq)
      (_hd : ∀ i : Fin n, g.degreeOf i ≤ d i) (c : Fq) (_hc : c ≠ hypercubeSum g)
      (P : SumcheckProver Fq n),
      (Finset.univ.filter fun r : Fin n → Fq =>
        sumcheckVerifyWithBounds d g c P r = true).card ≤
        (∑ i : Fin n, d i) * (Fintype.card Fq) ^ (n - 1)
  | 0, d, g, _, c, hc, P => by
      have hpt : assignToPoint (R := Fq) Fin.elim0 = Fin.elim0 := by
        funext i; exact i.elim0
      have hsum : hypercubeSum g = MvPolynomial.eval Fin.elim0 g := by
        unfold hypercubeSum
        rw [Fintype.sum_subsingleton _ Fin.elim0, hpt]
      have hempty : (Finset.univ.filter fun r : Fin 0 → Fq =>
          sumcheckVerifyWithBounds d g c P r = true) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        have hr0 : r = Fin.elim0 := by funext i; exact i.elim0
        subst hr0
        simp [sumcheckVerifyWithBounds, sumcheckVerifyAux, ← hsum, hc] at hr
      rw [hempty]
      simp
  | n + 1, d, g, hd, c, hc, P => by
      let s₀ := P 0 Fin.elim0
      let h₀ := partialUniPoly g
      by_cases hhead : s₀.natDegree ≤ d 0 ∧ s₀.eval 0 + s₀.eval 1 = c
      · have hs_ne_h : s₀ ≠ h₀ := by
          intro heq
          apply hc
          rw [← hhead.2, heq, partialUniPoly_eval_zero_add_one]
        have hh₀_deg : h₀.natDegree ≤ d 0 :=
          le_trans (partialUniPoly_natDegree_le g) (hd 0)
        have hbad_card : (Finset.univ.filter fun a : Fq => s₀.eval a = h₀.eval a).card ≤ d 0 :=
          card_eq_eval_le_of_ne hs_ne_h hhead.1 hh₀_deg
        let tailCount (a : Fq) : ℕ :=
          (Finset.univ.filter fun r' : Fin n → Fq =>
            sumcheckVerifyWithBounds (Fin.tail d) (fixFirstVar g a) (s₀.eval a)
              (fun j pref => P j.succ (Fin.cons a pref)) r' = true).card
        have hsplit : (Finset.univ.filter fun r : Fin (n + 1) → Fq =>
            sumcheckVerifyWithBounds d g c P r = true).card = ∑ a : Fq, tailCount a := by
          have heq_pred : ∀ (a : Fq) (r' : Fin n → Fq),
              sumcheckVerifyWithBounds d g c P (Fin.cons a r') =
                sumcheckVerifyWithBounds (Fin.tail d) (fixFirstVar g a) (s₀.eval a)
                  (fun j pref => P j.succ (Fin.cons a pref)) r' := by
            intro a r'
            unfold sumcheckVerifyWithBounds sumcheckVerifyAux
            have hfin : MvPolynomial.eval (Fin.cons a r') g =
                MvPolynomial.eval r' (fixFirstVar g a) := (eval_fixFirstVar g a r').symm
            change (decide (s₀.natDegree ≤ d 0 ∧ s₀.eval 0 + s₀.eval 1 = c) && _) = _
            simp [s₀, hhead, hfin]
          have h1 : (Finset.univ.filter fun r : Fin (n + 1) → Fq =>
              sumcheckVerifyWithBounds d g c P r = true).card =
              ∑ r : Fin (n + 1) → Fq,
                if sumcheckVerifyWithBounds d g c P r = true then (1 : ℕ) else 0 := by
            simp [Finset.sum_boole]
          have h2 : (∑ r : Fin (n + 1) → Fq,
              if sumcheckVerifyWithBounds d g c P r = true then (1 : ℕ) else 0) =
              ∑ p : Fq × (Fin n → Fq),
                if sumcheckVerifyWithBounds d g c P (Fin.cons p.1 p.2) = true
                then (1 : ℕ) else 0 := by
            refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fq)) _ _ ?_).symm
            intro p; rfl
          rw [h1, h2, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [heq_pred a]
          simp [tailCount, Finset.sum_boole]
        rw [hsplit]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun a : Fq => s₀.eval a = h₀.eval a)]
        have hbad_sum : (∑ a ∈ Finset.univ.filter (fun a : Fq => s₀.eval a = h₀.eval a),
            tailCount a) ≤ d 0 * (Fintype.card Fq) ^ n := by
          have hle_each : ∀ a ∈ Finset.univ.filter (fun a : Fq => s₀.eval a = h₀.eval a),
              tailCount a ≤ (Fintype.card Fq) ^ n := by
            intro a _
            calc
              tailCount a ≤ (Finset.univ : Finset (Fin n → Fq)).card := Finset.card_filter_le _ _
              _ = Fintype.card (Fin n → Fq) := Finset.card_univ
              _ = (Fintype.card Fq) ^ n := by simp
          calc
            (∑ a ∈ Finset.univ.filter (fun a : Fq => s₀.eval a = h₀.eval a), tailCount a)
                ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fq => s₀.eval a = h₀.eval a),
                    (Fintype.card Fq) ^ n := Finset.sum_le_sum hle_each
            _ = (Finset.univ.filter (fun a : Fq => s₀.eval a = h₀.eval a)).card *
                  (Fintype.card Fq) ^ n := by simp
            _ ≤ d 0 * (Fintype.card Fq) ^ n := Nat.mul_le_mul_right _ hbad_card
        have hgood_each : ∀ a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a),
            tailCount a ≤ (∑ j : Fin n, d j.succ) * (Fintype.card Fq) ^ (n - 1) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have hc_a : s₀.eval a ≠ hypercubeSum (fixFirstVar g a) := by
            rwa [← eval_partialUniPoly]
          have hd_a : ∀ j : Fin n, (fixFirstVar g a).degreeOf j ≤ Fin.tail d j :=
            fun j => le_trans (fixFirstVar_degreeOf_le g a j) (hd j.succ)
          exact sumcheck_soundness_withBounds (Fin.tail d) (fixFirstVar g a) hd_a
            (s₀.eval a) hc_a (fun j pref => P j.succ (Fin.cons a pref))
        cases n with
        | zero =>
            have hgood_zero : (∑ a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a),
                tailCount a) = 0 := by
              apply Nat.eq_zero_of_le_zero
              calc
                (∑ a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a), tailCount a)
                    ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a), 0 := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  simpa using hgood_each a ha
                _ = 0 := by simp
            rw [hgood_zero, add_zero]
            simpa using hbad_sum
        | succ m =>
            have hgood_sum : (∑ a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a),
                tailCount a) ≤ (∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ (m + 1) := by
              have hcard_le : (Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a)).card ≤
                  Fintype.card Fq := by
                simpa using Finset.card_filter_le (Finset.univ : Finset Fq)
                  (fun a : Fq => ¬s₀.eval a = h₀.eval a)
              calc
                (∑ a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a), tailCount a)
                    ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a),
                        ((∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ m) := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  simpa using hgood_each a ha
                _ = (Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a)).card *
                      ((∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ m) := by simp
                _ ≤ Fintype.card Fq *
                      ((∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ m) :=
                  Nat.mul_le_mul_right _ hcard_le
                _ = (∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ (m + 1) := by
                  rw [pow_succ]
                  ring
            calc
              (∑ a ∈ Finset.univ.filter (fun a : Fq => s₀.eval a = h₀.eval a), tailCount a) +
                  (∑ a ∈ Finset.univ.filter (fun a : Fq => ¬s₀.eval a = h₀.eval a), tailCount a)
                  ≤ d 0 * (Fintype.card Fq) ^ (m + 1) +
                      (∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ (m + 1) :=
                Nat.add_le_add hbad_sum hgood_sum
              _ = (d 0 + ∑ j : Fin (m + 1), d j.succ) * (Fintype.card Fq) ^ (m + 1) := by
                rw [Nat.add_mul]
              _ = (∑ i : Fin (m + 2), d i) * (Fintype.card Fq) ^ ((m + 2) - 1) := by
                rw [← Fin.sum_univ_succ d]
                rfl
      · have hempty : (Finset.univ.filter fun r : Fin (n + 1) → Fq =>
            sumcheckVerifyWithBounds d g c P r = true) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          rw [Finset.mem_filter] at hr
          have hr' := hr.2
          unfold sumcheckVerifyWithBounds sumcheckVerifyAux at hr'
          change (decide (s₀.natDegree ≤ d 0 ∧ s₀.eval 0 + s₀.eval 1 = c) && _) = true at hr'
          simp [hhead] at hr'
        rw [hempty]
        simp

/-- Soundness of interactive sumcheck: over any finite field `Fq`, if `c ≠ hypercubeSum g`,
then every adaptive prover `P` is accepted by at most `(∑ i, g.degreeOf i) * |Fq|^(n - 1)`
challenge tuples `r : Fin n → Fq`. -/
theorem sumcheck_soundness {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : ℕ} (g : MvPolynomial (Fin n) Fq) {c : Fq} (hc : c ≠ hypercubeSum g)
    (P : SumcheckProver Fq n) :
    (Finset.univ.filter fun r : Fin n → Fq => sumcheckVerify g c P r = true).card ≤
      (∑ i : Fin n, g.degreeOf i) * (Fintype.card Fq) ^ (n - 1) :=
  sumcheck_soundness_withBounds (fun i => g.degreeOf i) g (fun _ => le_rfl) c hc P

/-- Fractional soundness probability bound `≤ (∑ i, g.degreeOf i) / |Fq|` over `ℝ`. -/
theorem sumcheck_soundness_prob {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : ℕ} (g : MvPolynomial (Fin n) Fq) {c : Fq} (hc : c ≠ hypercubeSum g)
    (P : SumcheckProver Fq n) :
    ((Finset.univ.filter fun r : Fin n → Fq => sumcheckVerify g c P r = true).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ n) ≤
      (∑ i : Fin n, (g.degreeOf i : ℝ)) / (Fintype.card Fq : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  cases n with
  | zero =>
      have hcard := sumcheck_soundness g hc P
      simp at hcard
      simp [hcard]
  | succ m =>
      have hcard : ((Finset.univ.filter fun r : Fin (m + 1) → Fq =>
          sumcheckVerify g c P r = true).card : ℝ) ≤
          (∑ i : Fin (m + 1), (g.degreeOf i : ℝ)) * ((Fintype.card Fq : ℝ) ^ m) := by
        exact_mod_cast sumcheck_soundness g hc P
      have hpow_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ m := pow_pos hq_pos m
      rw [pow_succ', div_le_iff₀ (mul_pos hq_pos hpow_pos)]
      calc
        ((Finset.univ.filter fun r : Fin (m + 1) → Fq =>
            sumcheckVerify g c P r = true).card : ℝ)
            ≤ (∑ i : Fin (m + 1), (g.degreeOf i : ℝ)) * ((Fintype.card Fq : ℝ) ^ m) := hcard
        _ = (∑ i : Fin (m + 1), (g.degreeOf i : ℝ)) / (Fintype.card Fq : ℝ) *
              ((Fintype.card Fq : ℝ) * (Fintype.card Fq : ℝ) ^ m) := by
          field_simp [ne_of_gt hq_pos]

/-! ## 3. Algebraic Oracle Extensions and Uniqueness -/

/-- A Boolean oracle slice on `m`-bit strings. -/
abbrev BoolOracleSlice (m : ℕ) : Type := BoolAssignment m → Bool

/-- A polynomial `P ∈ MvPolynomial (Fin m) R` is a degree-`d` algebraic extension of a Boolean
oracle slice `A` if it agrees with `A` on `{0, 1}^m` and has individual degree at most `d` in
every variable. -/
def IsAlgebraicExtension {R : Type*} [CommRing R] {m : ℕ} (d : ℕ)
    (A : BoolOracleSlice m) (P : MvPolynomial (Fin m) R) : Prop :=
  (∀ x : BoolAssignment m, MvPolynomial.eval (assignToPoint x) P = boolToRing (A x)) ∧
  (∀ i : Fin m, P.degreeOf i ≤ d)

/-- Multilinear Lagrange basis polynomial for `w : BoolAssignment m` on `{0, 1}^m`:
`∏_{i < m} (X_i if w_i else (1 - X_i))`. -/
def lagrangeCube {R : Type*} [CommRing R] {m : ℕ}
    (w : BoolAssignment m) : MvPolynomial (Fin m) R :=
  ∏ i : Fin m, if w i then MvPolynomial.X i else (1 - MvPolynomial.X i)

/-- `lagrangeCube w` evaluates to `1` at `w` and `0` at every other Boolean point. -/
theorem lagrangeCube_eval_bool {R : Type*} [CommRing R] {m : ℕ}
    (w x : BoolAssignment m) :
    MvPolynomial.eval (assignToPoint x) (lagrangeCube (R := R) w) =
      if x = w then 1 else 0 := by
  unfold lagrangeCube
  rw [map_prod]
  by_cases hxw : x = w
  · subst hxw
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hxi : x i <;> simp [assignToPoint, boolToRing, hxi]
  · simp only [hxw, ↓reduceIte]
    have hdiff : ∃ i : Fin m, x i ≠ w i := by
      by_contra hall
      push Not at hall
      exact hxw (funext hall)
    rcases hdiff with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hwi : w i₀ <;> cases hxi : x i₀ <;>
      simp [assignToPoint, boolToRing, hwi, hxi] at hi₀ ⊢

/-- Every individual degree of `lagrangeCube w` is at most `1`. -/
theorem lagrangeCube_degreeOf_le {R : Type*} [CommRing R] {m : ℕ}
    (w : BoolAssignment m) (i : Fin m) :
    (lagrangeCube (R := R) w).degreeOf i ≤ 1 := by
  unfold lagrangeCube
  have hprod : ∀ (S : Finset (Fin m)),
      (∏ j ∈ S, (if w j then (MvPolynomial.X j : MvPolynomial (Fin m) R)
        else (1 - MvPolynomial.X j))).degreeOf i ≤
        ∑ j ∈ S, if j = i then 1 else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j₀ S' hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) (Nat.add_le_add ?_ ih)
        by_cases hwj : w j₀ = true
        · simp only [hwj, ↓reduceIte]
          exact degreeOf_X_le j₀ i
        · simp only [hwj, Bool.false_eq_true, ↓reduceIte]
          exact le_trans (degreeOf_one_sub_le _ _) (degreeOf_X_le j₀ i)
  simpa using hprod Finset.univ

/-- Unique multilinear extension `Ã_m ∈ MvPolynomial (Fin m) R` of any Boolean oracle
slice `A_m : BoolOracleSlice m`. -/
def multilinearExt {R : Type*} [CommRing R] {m : ℕ}
    (A_m : BoolOracleSlice m) : MvPolynomial (Fin m) R :=
  ∑ w : BoolAssignment m, if A_m w then lagrangeCube w else 0

/-- Every individual variable degree of `multilinearExt A_m` is at most `1`. -/
theorem multilinearExt_degreeOf_le {R : Type*} [CommRing R] {m : ℕ}
    (A_m : BoolOracleSlice m) (i : Fin m) :
    (multilinearExt (R := R) A_m).degreeOf i ≤ 1 := by
  unfold multilinearExt
  have h0_deg : (0 : MvPolynomial (Fin m) R).degreeOf i ≤ 1 := by simp
  have hsum : ∀ (S : Finset (BoolAssignment m)),
      (∑ w ∈ S, (if A_m w then lagrangeCube (R := R) w else 0)).degreeOf i ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert w₀ S' hw ih =>
        rw [Finset.sum_insert hw]
        refine le_trans (degreeOf_add_le_max _ _ _) (max_le ?_ ih)
        by_cases hw0 : A_m w₀ = true
        · simp only [hw0, ↓reduceIte]; exact lagrangeCube_degreeOf_le w₀ i
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte]; exact h0_deg
  exact hsum Finset.univ

/-- `multilinearExt A_m` agrees with `A_m` at every Boolean input `x ∈ {0, 1}^m`. -/
theorem multilinearExt_agrees {R : Type*} [CommRing R] {m : ℕ}
    (A_m : BoolOracleSlice m) (x : BoolAssignment m) :
    MvPolynomial.eval (assignToPoint x) (multilinearExt (R := R) A_m) =
      boolToRing (A_m x) := by
  unfold multilinearExt
  rw [map_sum]
  have hterm : ∀ w : BoolAssignment m,
      MvPolynomial.eval (assignToPoint (R := R) x) (if A_m w then lagrangeCube w else 0) =
        if w = x then boolToRing (A_m x) else 0 := by
    intro w
    by_cases hw : A_m w = true
    · simp only [hw, ↓reduceIte, lagrangeCube_eval_bool]
      by_cases hwx : w = x
      · subst hwx; simp [hw, boolToRing]
      · have hxw : x ≠ w := Ne.symm hwx
        simp [hwx, hxw]
    · have hwf : A_m w = false := Bool.eq_false_iff.mpr hw
      simp only [hw, Bool.false_eq_true, ↓reduceIte, map_zero]
      by_cases hwx : w = x
      · subst hwx; simp [hwf, boolToRing]
      · simp [hwx]
  simp_rw [hterm]
  simp

/-- `multilinearExt A_m` is a degree-`1` algebraic extension of `A_m`. -/
theorem multilinearExt_isAlgebraicExtension {R : Type*} [CommRing R] {m : ℕ}
    (A_m : BoolOracleSlice m) :
    IsAlgebraicExtension 1 A_m (multilinearExt (R := R) A_m) :=
  ⟨multilinearExt_agrees A_m, multilinearExt_degreeOf_le A_m⟩

/-- Any multilinear polynomial vanishing on `{0, 1}^m` is identically zero. -/
theorem multilinear_eq_zero_of_eval_bool_zero {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (D : MvPolynomial (Fin m) R),
      (∀ i : Fin m, D.degreeOf i ≤ 1) →
      (∀ x : BoolAssignment m, MvPolynomial.eval (assignToPoint x) D = 0) →
      D = 0
  | 0, D, _, hzero => by
      have h0 : MvPolynomial.eval (assignToPoint (R := R) Fin.elim0) D = 0 := hzero Fin.elim0
      have heq : D = MvPolynomial.C (MvPolynomial.eval (assignToPoint (R := R) Fin.elim0) D) := by
        let S_D : MvPolynomial (Fin 0) R := ∑ s ∈ D.support, MvPolynomial.monomial s (D.coeff s)
        have hDS : D = S_D := MvPolynomial.as_sum D
        rw [hDS]
        dsimp only [S_D]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs0 : s = 0 := by ext i; exact i.elim0
        subst hs0
        simp
      rw [heq, h0, map_zero]
  | m + 1, D, hdeg, hzero => by
      classical
      let D₀ : MvPolynomial (Fin m) R := fixFirstVar D 0
      let D₁ : MvPolynomial (Fin m) R :=
        fixFirstVar D 1 + MvPolynomial.C (-1) * fixFirstVar D 0
      have hD₀_deg : ∀ j : Fin m, D₀.degreeOf j ≤ 1 :=
        fun j => le_trans (fixFirstVar_degreeOf_le D 0 j) (hdeg j.succ)
      have hD₁_deg : ∀ j : Fin m, D₁.degreeOf j ≤ 1 := by
        intro j
        refine le_trans (degreeOf_add_le_max _ _ _) (max_le ?_ ?_)
        · exact le_trans (fixFirstVar_degreeOf_le D 1 j) (hdeg j.succ)
        · refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
          rw [degreeOf_C_eq_zero, zero_add]
          exact le_trans (fixFirstVar_degreeOf_le D 0 j) (hdeg j.succ)
      have hD₀_eval : ∀ y : BoolAssignment m, MvPolynomial.eval (assignToPoint y) D₀ = 0 := by
        intro y
        rw [eval_fixFirstVar]
        have hc : Fin.cons (0 : R) (assignToPoint y) = assignToPoint (Fin.cons false y) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [assignToPoint, boolToRing]
        rw [hc]
        exact hzero (Fin.cons false y)
      have hD₁_eval : ∀ y : BoolAssignment m, MvPolynomial.eval (assignToPoint y) D₁ = 0 := by
        intro y
        simp only [D₁, map_add, map_mul, MvPolynomial.eval_C, eval_fixFirstVar]
        have hc0 : Fin.cons (0 : R) (assignToPoint y) = assignToPoint (Fin.cons false y) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [assignToPoint, boolToRing]
        have hc1 : Fin.cons (1 : R) (assignToPoint y) = assignToPoint (Fin.cons true y) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [assignToPoint, boolToRing]
        rw [hc0, hc1, hzero (Fin.cons true y), hzero (Fin.cons false y)]
        ring
      have hD₀_zero : D₀ = 0 := multilinear_eq_zero_of_eval_bool_zero D₀ hD₀_deg hD₀_eval
      have hD₁_zero : D₁ = 0 := multilinear_eq_zero_of_eval_bool_zero D₁ hD₁_deg hD₁_eval
      have hdecomp : D = MvPolynomial.rename Fin.succ D₀ +
          MvPolynomial.X 0 * MvPolynomial.rename Fin.succ D₁ := by
        let φ (a : R) : MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin (m + 1)) R :=
          (MvPolynomial.rename Fin.succ).toRingHom.comp
            (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X))
        have hφ0 : MvPolynomial.rename Fin.succ D₀ = φ 0 D := rfl
        have hφ1 : MvPolynomial.rename Fin.succ D₁ = φ 1 D - φ 0 D := by
          simp only [D₁, φ, RingHom.comp_apply]
          change (MvPolynomial.rename Fin.succ)
              (fixFirstVar D 1 + MvPolynomial.C (-1) * fixFirstVar D 0) =
            (MvPolynomial.rename Fin.succ) (fixFirstVar D 1) -
              (MvPolynomial.rename Fin.succ) (fixFirstVar D 0)
          rw [map_add, map_mul, MvPolynomial.rename_C]
          simp [sub_eq_add_neg]
        rw [hφ0, hφ1]
        let S_D : MvPolynomial (Fin (m + 1)) R :=
          ∑ s ∈ D.support, MvPolynomial.monomial s (D.coeff s)
        have hDS : D = S_D := MvPolynomial.as_sum D
        rw [hDS]
        dsimp only [S_D]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs0_le : s 0 ≤ 1 := by
          have hle : s 0 ≤ D.degreeOf 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ => u 0) hs
          exact le_trans hle (hdeg 0)
        have hmono_eq : MvPolynomial.monomial s (D.coeff s) =
            MvPolynomial.C (D.coeff s) *
              ((MvPolynomial.X 0) ^ (s 0) *
                ∏ j : Fin m,
                  (MvPolynomial.X j.succ : MvPolynomial (Fin (m + 1)) R) ^ (s j.succ)) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
        have hφ_mono : ∀ a : R, φ a (MvPolynomial.monomial s (D.coeff s)) =
            MvPolynomial.C (D.coeff s) *
              ((MvPolynomial.C a) ^ (s 0) *
                ∏ j : Fin m,
                  (MvPolynomial.X j.succ : MvPolynomial (Fin (m + 1)) R) ^ (s j.succ)) := by
          intro a
          rw [hmono_eq, map_mul, map_mul, map_pow, map_prod]
          simp [φ, MvPolynomial.rename_X]
        rw [hφ_mono 0, hφ_mono 1, hmono_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs0_le with hs0 | hs1
        · rw [hs0]; simp
        · rw [hs1]; simp; ring
      rw [hdecomp, hD₀_zero, hD₁_zero]
      simp

/-- Uniqueness of the multilinear extension: over any commutative ring `R`, any two multilinear
polynomials (`∀ i, degreeOf i ≤ 1`) agreeing on `{0, 1}^m` are identically equal. -/
theorem multilinearExt_unique {R : Type*} [CommRing R] {m : ℕ}
    {P Q : MvPolynomial (Fin m) R}
    (hP : ∀ i : Fin m, P.degreeOf i ≤ 1)
    (hQ : ∀ i : Fin m, Q.degreeOf i ≤ 1)
    (heval : ∀ x : BoolAssignment m,
      MvPolynomial.eval (assignToPoint x) P = MvPolynomial.eval (assignToPoint x) Q) :
    P = Q := by
  let D := P + MvPolynomial.C (-1) * Q
  have hD_deg : ∀ i : Fin m, D.degreeOf i ≤ 1 := by
    intro i
    refine le_trans (degreeOf_add_le_max _ _ _) (max_le (hP i) ?_)
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
    rw [degreeOf_C_eq_zero, zero_add]
    exact hQ i
  have hD_eval : ∀ x : BoolAssignment m, MvPolynomial.eval (assignToPoint x) D = 0 := by
    intro x
    simp [D, heval x]
  have hD0 : D = 0 := multilinear_eq_zero_of_eval_bool_zero D hD_deg hD_eval
  have hsub : P - Q = D := by simp [D, sub_eq_add_neg]
  exact sub_eq_zero.mp (hsub.trans hD0)

/-- Non-uniqueness of higher-degree algebraic extensions: for `m ≥ 1` and any nontrivial
commutative ring `R`, every Boolean oracle slice admits two distinct degree-`2` algebraic
extensions (differing by `X_0^2 - X_0`). -/
theorem nonunique_quadratic_extension {R : Type*} [CommRing R] [Nontrivial R]
    {m : ℕ} [NeZero m] (A_m : BoolOracleSlice m) :
    ∃ P Q : MvPolynomial (Fin m) R,
      IsAlgebraicExtension 2 A_m P ∧ IsAlgebraicExtension 2 A_m Q ∧ P ≠ Q := by
  let P : MvPolynomial (Fin m) R := multilinearExt A_m
  let bump : MvPolynomial (Fin m) R :=
    (MvPolynomial.X 0) * (MvPolynomial.X 0) + MvPolynomial.C (-1) * MvPolynomial.X 0
  let Q : MvPolynomial (Fin m) R := P + bump
  have hbump_eval : ∀ x : BoolAssignment m, MvPolynomial.eval (assignToPoint x) bump = 0 := by
    intro x
    simp only [bump, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, assignToPoint]
    cases x 0 <;> simp [boolToRing]
  have hbump_deg : ∀ i : Fin m, bump.degreeOf i ≤ 2 := by
    intro i
    refine le_trans (degreeOf_add_le_max _ _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
      have hx := degreeOf_X_le (R := R) (0 : Fin m) i
      split_ifs at hx <;> omega
    · refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
      rw [degreeOf_C_eq_zero, zero_add]
      have hx := degreeOf_X_le (R := R) (0 : Fin m) i
      split_ifs at hx <;> omega
  have hP : IsAlgebraicExtension 2 A_m P :=
    ⟨multilinearExt_agrees A_m, fun i => le_trans (multilinearExt_degreeOf_le A_m i) (by decide)⟩
  have hQ : IsAlgebraicExtension 2 A_m Q := by
    refine ⟨fun x => ?_, fun i => ?_⟩
    · simp [Q, P, hbump_eval x, multilinearExt_agrees]
    · exact le_trans (degreeOf_add_le_max P bump i)
        (max_le (hP.2 i) (hbump_deg i))
  have hne : P ≠ Q := by
    intro hPQ
    have hbump0 : bump = 0 := by
      have : P + bump = P + 0 := by simpa [Q] using hPQ.symm
      exact add_left_cancel this
    have hcoeff : bump.coeff (Finsupp.single (0 : Fin m) 2) = 1 := by
      have hsq : (MvPolynomial.X (0 : Fin m) : MvPolynomial (Fin m) R) * MvPolynomial.X 0 =
          MvPolynomial.monomial (Finsupp.single 0 2) (1 : R) := by
        rw [← sq, MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul]
      simp [bump, hsq, MvPolynomial.coeff_monomial]
    rw [hbump0] at hcoeff
    simp at hcoeff
  exact ⟨P, Q, hP, hQ, hne⟩

/-! ## 4. Single-Query Algebrizing Sumcheck and Algebrization Barrier Framework -/

/-- Number of satisfying `m`-bit oracle witnesses `#{w ∈ {0,1}^m | A_m w = true}`. -/
def oracleWitnessCount {m : ℕ} (A_m : BoolOracleSlice m) : ℕ :=
  (Finset.univ.filter fun w : BoolAssignment m => A_m w = true).card

/-- The number of satisfying witnesses of an `m`-bit oracle slice is at most `2^m`. -/
theorem oracleWitnessCount_le_two_pow {m : ℕ} (A_m : BoolOracleSlice m) :
    oracleWitnessCount A_m ≤ 2 ^ m := by
  unfold oracleWitnessCount
  calc
    (Finset.univ.filter fun w : BoolAssignment m => A_m w = true).card
        ≤ (Finset.univ : Finset (BoolAssignment m)).card := Finset.card_filter_le _ _
    _ = Fintype.card (BoolAssignment m) := Finset.card_univ
    _ = 2 ^ m := by simp [BoolAssignment]

/-- Summing `multilinearExt A_m` over `{0, 1}^m` yields `(oracleWitnessCount A_m : Fq)`. -/
theorem hypercubeSum_multilinearExt {Fq : Type*} [CommRing Fq] {m : ℕ}
    (A_m : BoolOracleSlice m) :
    hypercubeSum (multilinearExt (R := Fq) A_m) = (oracleWitnessCount A_m : Fq) := by
  unfold hypercubeSum oracleWitnessCount
  simp_rw [multilinearExt_agrees, boolToRing]
  rw [Finset.sum_boole]

/-- Single-query algebrizing sumcheck verifier for testing `∀ w ∈ {0,1}^m, A_m w = false`:
receives only the single scalar evaluation `oracleAtR = Ã_m(r)` at the random challenge
`r ∈ Fq^m`, prover messages `P`, and checks multilinear (`degree ≤ 1`) sumcheck for sum `0`. -/
def algebrizingVerify {Fq : Type*} [Semiring Fq] [DecidableEq Fq]
    (m : ℕ) (oracleAtR : Fq) (P : SumcheckProver Fq m) (r : Fin m → Fq) : Bool :=
  sumcheckVerifyAux m (fun _ => 1) oracleAtR 0 P r

/-- Single-query algebrizing sumcheck for universal Boolean oracle emptiness:
for any Boolean oracle slice `A_m : BoolOracleSlice m` and any finite field `Fq` whose
characteristic is either `0` or `> 2^m`:
1. `∀ w ∈ {0,1}^m, A_m w = false` iff `hypercubeSum (multilinearExt A_m) = 0`.
2. (Completeness) When `∀ w, A_m w = false`, the honest prover passes `algebrizingVerify` on
   every challenge tuple `r : Fin m → Fq`.
3. (Soundness) When `∃ w, A_m w = true`, every adaptive prover `P` is accepted by
   `algebrizingVerify` (which queries `Ã_m` only at `r`) on at most `m * |Fq|^(m - 1)` challenge
   tuples `r : Fin m → Fq`. -/
theorem algebrizing_sumcheck_unsat {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {m : ℕ} (A_m : BoolOracleSlice m)
    (hchar : ringChar Fq = 0 ∨ 2 ^ m < ringChar Fq) :
    ((∀ w : BoolAssignment m, A_m w = false) ↔
        hypercubeSum (multilinearExt (R := Fq) A_m) = 0) ∧
    ((∀ w : BoolAssignment m, A_m w = false) →
        ∀ r : Fin m → Fq,
          algebrizingVerify m (MvPolynomial.eval r (multilinearExt A_m))
            (honestSumcheckProver (multilinearExt A_m)) r = true) ∧
    ((∃ w : BoolAssignment m, A_m w = true) →
        ∀ P : SumcheckProver Fq m,
          (Finset.univ.filter fun r : Fin m → Fq =>
            algebrizingVerify m (MvPolynomial.eval r (multilinearExt A_m)) P r = true).card ≤
              m * (Fintype.card Fq) ^ (m - 1)) := by
  have hcast_zero : (oracleWitnessCount A_m : Fq) = 0 ↔ oracleWitnessCount A_m = 0 := by
    rw [CharP.cast_eq_zero_iff Fq (ringChar Fq)]
    constructor
    · intro hdvd
      by_contra hpos
      have hk_pos : 0 < oracleWitnessCount A_m := Nat.pos_of_ne_zero hpos
      have hk_le : oracleWitnessCount A_m ≤ 2 ^ m := oracleWitnessCount_le_two_pow A_m
      rcases hchar with hc0 | hcgt
      · rw [hc0, zero_dvd_iff] at hdvd
        exact hpos hdvd
      · have hle := Nat.le_of_dvd hk_pos hdvd
        omega
    · intro h0; rw [h0]; exact dvd_zero _
  have hzero_iff : (∀ w : BoolAssignment m, A_m w = false) ↔ oracleWitnessCount A_m = 0 := by
    unfold oracleWitnessCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro hall w _; simp [hall w]
    · intro hall w
      have := hall (Finset.mem_univ w)
      exact Bool.eq_false_iff.mpr this
  have hred : (∀ w : BoolAssignment m, A_m w = false) ↔
      hypercubeSum (multilinearExt (R := Fq) A_m) = 0 := by
    rw [hypercubeSum_multilinearExt, hcast_zero, hzero_iff]
  refine ⟨hred, ?_, ?_⟩
  · intro hall r
    have hsum0 : hypercubeSum (multilinearExt (R := Fq) A_m) = 0 := hred.mp hall
    unfold algebrizingVerify
    change sumcheckVerifyWithBounds (fun _ => 1) (multilinearExt A_m) 0
      (honestSumcheckProver (multilinearExt A_m)) r = true
    rw [← hsum0]
    exact sumcheck_completeness_withBounds (fun _ => 1) (multilinearExt A_m)
      (multilinearExt_degreeOf_le A_m) r
  · rintro ⟨w₀, hw₀⟩ P
    have hnotall : ¬∀ w : BoolAssignment m, A_m w = false := by
      intro hall; rw [hall w₀] at hw₀; simp at hw₀
    have hsum_ne : (0 : Fq) ≠ hypercubeSum (multilinearExt (R := Fq) A_m) := by
      intro heq
      exact hnotall (hred.mpr heq.symm)
    have hbound := sumcheck_soundness_withBounds (fun _ : Fin m => 1)
      (multilinearExt (R := Fq) A_m) (multilinearExt_degreeOf_le A_m) 0 hsum_ne P
    have hsum1 : (∑ _i : Fin m, (1 : ℕ)) = m := by simp
    rw [hsum1] at hbound
    exact hbound

/-! ### Algebrization Barrier Framework -/

/-- An inclusion between a Boolean-oracle class family `C₁` and an algebraic-oracle class family
`C₂` algebrizes at degree `d` over `R` if `C₁ A ⊆ C₂ Ã` holds for every Boolean oracle slice `A`
and every degree-`d` algebraic extension `Ã` of `A`. -/
def AlgebrizingInclusion {R : Type*} [CommRing R] {m : ℕ} {L : Type*} (d : ℕ)
    (C₁ : BoolOracleSlice m → Set L)
    (C₂ : MvPolynomial (Fin m) R → Set L) : Prop :=
  ∀ (A : BoolOracleSlice m) (Ã : MvPolynomial (Fin m) R),
    IsAlgebraicExtension d A Ã → C₁ A ⊆ C₂ Ã

/-- A separation between an algebraic-oracle class family `C₁` and a Boolean-oracle class family
`C₂` algebrizes at degree `d` over `R` if `¬(C₁ Ã ⊆ C₂ A)` holds for every Boolean oracle slice
`A` and every degree-`d` algebraic extension `Ã` of `A`. -/
def AlgebrizingSeparation {R : Type*} [CommRing R] {m : ℕ} {L : Type*} (d : ℕ)
    (C₁ : MvPolynomial (Fin m) R → Set L)
    (C₂ : BoolOracleSlice m → Set L) : Prop :=
  ∀ (A : BoolOracleSlice m) (Ã : MvPolynomial (Fin m) R),
    IsAlgebraicExtension d A Ã → ¬(C₁ Ã ⊆ C₂ A)

/-- Algebrization barrier for inclusions: exhibiting a single Boolean oracle slice `A` and a
degree-`d` algebraic extension `Ã` with `¬(C₁ A ⊆ C₂ Ã)` refutes any algebrizing inclusion
`C₁ ⊆ C₂`. -/
theorem algebrization_inclusion_barrier {R : Type*} [CommRing R] {m : ℕ} {L : Type*} (d : ℕ)
    (C₁ : BoolOracleSlice m → Set L)
    (C₂ : MvPolynomial (Fin m) R → Set L)
    (hsep : ∃ (A : BoolOracleSlice m) (Ã : MvPolynomial (Fin m) R),
      IsAlgebraicExtension d A Ã ∧ ¬(C₁ A ⊆ C₂ Ã)) :
    ¬AlgebrizingInclusion d C₁ C₂ := by
  intro halg
  rcases hsep with ⟨A, Ã, hext, hnot⟩
  exact hnot (halg A Ã hext)

/-- Algebrization barrier for separations: exhibiting a single Boolean oracle slice `A` and a
degree-`d` algebraic extension `Ã` with `C₁ Ã ⊆ C₂ A` refutes any algebrizing separation
`C₁ ⊈ C₂`. -/
theorem algebrization_separation_barrier {R : Type*} [CommRing R] {m : ℕ} {L : Type*} (d : ℕ)
    (C₁ : MvPolynomial (Fin m) R → Set L)
    (C₂ : BoolOracleSlice m → Set L)
    (hcol : ∃ (A : BoolOracleSlice m) (Ã : MvPolynomial (Fin m) R),
      IsAlgebraicExtension d A Ã ∧ C₁ Ã ⊆ C₂ A) :
    ¬AlgebrizingSeparation d C₁ C₂ := by
  intro halg
  rcases hcol with ⟨A, Ã, hext, hsub⟩
  exact halg A Ã hext hsub

/-! ### Concrete Relativizing vs. Algebrizing Collapse and Separation Witnesses -/

/-- Adaptive deterministic Boolean oracle query tree on `m`-bit queries returning a value in `α`. -/
inductive BoolQueryTree (m : ℕ) (α : Type*) where
  /-- Return a value without further queries. -/
  | leaf (val : α) : BoolQueryTree m α
  /-- Query the oracle at `q`, branching on the Boolean answer. -/
  | branch (q : BoolAssignment m) (onFalse onTrue : BoolQueryTree m α) : BoolQueryTree m α

/-- Evaluate an adaptive Boolean query tree against an oracle slice `A`. -/
def BoolQueryTree.eval {m : ℕ} {α : Type*} (A : BoolOracleSlice m) : BoolQueryTree m α → α
  | .leaf v => v
  | .branch q f t => if A q then t.eval A else f.eval A

/-- Worst-case query depth of an adaptive Boolean query tree. -/
def BoolQueryTree.depth {m : ℕ} {α : Type*} : BoolQueryTree m α → ℕ
  | .leaf _ => 0
  | .branch _ f t => 1 + max f.depth t.depth

/-- List of queries made by a Boolean query tree along its execution on `A`. -/
def BoolQueryTree.trace {m : ℕ} {α : Type*} (A : BoolOracleSlice m) :
    BoolQueryTree m α → List (BoolAssignment m)
  | .leaf _ => []
  | .branch q f t => q :: if A q then t.trace A else f.trace A

/-- The number of queries made along any execution is at most the tree's depth. -/
theorem BoolQueryTree.trace_length_le_depth {m : ℕ} {α : Type*} (A : BoolOracleSlice m) :
    ∀ T : BoolQueryTree m α, (T.trace A).length ≤ T.depth
  | .leaf _ => le_rfl
  | .branch q f t => by
      simp only [trace, depth, List.length_cons]
      split_ifs
      · have := trace_length_le_depth A t; omega
      · have := trace_length_le_depth A f; omega

/-- If two Boolean oracles agree on every query in `T.trace A`, then `T` returns the same answer
on both oracles. -/
theorem BoolQueryTree.eval_congr_of_trace {m : ℕ} {α : Type*} {A B : BoolOracleSlice m} :
    ∀ T : BoolQueryTree m α, (∀ q ∈ T.trace A, B q = A q) → T.eval B = T.eval A
  | .leaf _, _ => rfl
  | .branch q f t, h => by
      simp only [eval]
      have hq : B q = A q := h q (List.mem_cons_self ..)
      rw [hq]
      split_ifs with hAq
      · refine eval_congr_of_trace t fun r hr => h r ?_
        simp [trace, hAq, hr]
      · refine eval_congr_of_trace f fun r hr => h r ?_
        simp [trace, hAq, hr]

/-- Relativizing Boolean query separation witness: any adaptive Boolean query tree of depth
`< 2^m` fails to distinguish the all-false oracle from some single-witness oracle, and therefore
cannot decide `∀ w, A w = false`. -/
theorem boolQueryTree_cannot_decide_unsat {m : ℕ} (T : BoolQueryTree m Bool)
    (hdepth : T.depth < 2 ^ m) :
    ∃ A : BoolOracleSlice m,
      T.eval A ≠ decide (∀ w : BoolAssignment m, A w = false) := by
  let A₀ : BoolOracleSlice m := fun _ => false
  by_cases h0 : T.eval A₀ = true
  · have hlen : (T.trace A₀).toFinset.card < (Finset.univ : Finset (BoolAssignment m)).card := by
      calc
        (T.trace A₀).toFinset.card ≤ (T.trace A₀).length := List.toFinset_card_le _
        _ ≤ T.depth := T.trace_length_le_depth A₀
        _ < 2 ^ m := hdepth
        _ = Fintype.card (BoolAssignment m) := by simp [BoolAssignment]
        _ = (Finset.univ : Finset (BoolAssignment m)).card := Finset.card_univ.symm
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlen
    let A₁ : BoolOracleSlice m := fun w => decide (w = w₀)
    have heq : T.eval A₁ = T.eval A₀ := by
      refine T.eval_congr_of_trace fun q hq => ?_
      have hne : q ≠ w₀ := by
        intro heq_qw
        subst heq_qw
        exact hw₀ (List.mem_toFinset.mpr hq)
      simp [A₀, A₁, hne]
    refine ⟨A₁, ?_⟩
    rw [heq, h0]
    have hnotall : ¬∀ w : BoolAssignment m, A₁ w = false := by
      intro hall
      have := hall w₀
      simp [A₁] at this
    simp [hnotall]
  · refine ⟨A₀, ?_⟩
    have hA₀ : ∀ w : BoolAssignment m, A₀ w = false := fun _ => rfl
    simp [hA₀, h0]

/-- Concrete algebraic oracle collapse witness on `ZMod 5` with `m = 2`:
1. Every Boolean query tree of depth `< 4` fails to decide `∀ w : BoolAssignment 2, A w = false`.
2. Over `ZMod 5`, the single-query algebrizing sumcheck verifier decides `∀ w, A w = false` with
   perfect completeness and soundness error at most `2 / 5 < 1 / 2`. -/
theorem algebrizing_collapse_witness :
    (∀ T : BoolQueryTree 2 Bool, T.depth < 4 →
      ∃ A : BoolOracleSlice 2, T.eval A ≠ decide (∀ w : BoolAssignment 2, A w = false)) ∧
    (∀ A : BoolOracleSlice 2,
      ((∀ w, A w = false) →
        ∀ r : Fin 2 → ZMod 5,
          algebrizingVerify 2 (MvPolynomial.eval r (multilinearExt A))
            (honestSumcheckProver (multilinearExt A)) r = true) ∧
      ((∃ w, A w = true) →
        ∀ P : SumcheckProver (ZMod 5) 2,
          ((Finset.univ.filter fun r : Fin 2 → ZMod 5 =>
            algebrizingVerify 2 (MvPolynomial.eval r (multilinearExt A)) P r = true).card : ℝ) /
              ((Fintype.card (ZMod 5) : ℝ) ^ 2) ≤ (2 : ℝ) / 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun T hT => boolQueryTree_cannot_decide_unsat T hT, fun A => ?_⟩
  have hchar : ringChar (ZMod 5) = 0 ∨ 2 ^ 2 < ringChar (ZMod 5) := by
    right
    rw [ZMod.ringChar_zmod_n]
    decide
  have hsc := algebrizing_sumcheck_unsat (Fq := ZMod 5) A hchar
  refine ⟨hsc.2.1, fun hex P => ?_⟩
  have hcard : ((Finset.univ.filter fun r : Fin 2 → ZMod 5 =>
      algebrizingVerify 2 (MvPolynomial.eval r (multilinearExt A)) P r = true).card : ℝ) ≤
      (2 : ℝ) * (5 : ℝ) := by
    have hnat := hsc.2.2 hex P
    simp only [ZMod.card, Nat.reduceSub, pow_one] at hnat
    exact_mod_cast hnat
  simp only [ZMod.card, Nat.cast_ofNat]
  linarith

/-- Algebraic query-count interpolation barrier: over any field `Fq`, for any collection of
`q < 2^m` evaluation points `pts : Fin q → (Fin m → Fq)`, there exists a nonzero multilinear
polynomial `P` (`∀ i, P.degreeOf i ≤ 1`, `P ≠ 0`) vanishing at all `q` points. -/
theorem multilinear_vanishing_on_few_points {Fq : Type*} [Field Fq] {m q : ℕ}
    (hq : q < 2 ^ m) (pts : Fin q → (Fin m → Fq)) :
    ∃ P : MvPolynomial (Fin m) Fq,
      P ≠ 0 ∧ (∀ i : Fin m, P.degreeOf i ≤ 1) ∧
      (∀ j : Fin q, MvPolynomial.eval (pts j) P = 0) := by
  let coeffToPoly : (BoolAssignment m → Fq) →ₗ[Fq] MvPolynomial (Fin m) Fq :=
    { toFun := fun c => ∑ w : BoolAssignment m, MvPolynomial.C (c w) * lagrangeCube w
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← MvPolynomial.C_mul', mul_assoc] }
  let evalMap : (BoolAssignment m → Fq) →ₗ[Fq] (Fin q → Fq) :=
    { toFun := fun c j => MvPolynomial.eval (pts j) (coeffToPoly c)
      map_add' := fun c₁ c₂ => by
        funext j; simp [map_add]
      map_smul' := fun a c => by
        funext j; simp [map_smul] }
  have hdim_lt : Module.finrank Fq (Fin q → Fq) < Module.finrank Fq (BoolAssignment m → Fq) := by
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact hq
  have hnotinj : ¬Function.Injective evalMap := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨c, hc_eval, hc_ne⟩ := hnotinj
  refine ⟨coeffToPoly c, ?_, ?_, fun j => congr_fun hc_eval j⟩
  · intro hP0
    apply hc_ne
    funext x
    have hevalx : MvPolynomial.eval (assignToPoint (R := Fq) x) (coeffToPoly c) = c x := by
      simp only [coeffToPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
        MvPolynomial.eval_C, lagrangeCube_eval_bool]
      have hterm : ∀ w : BoolAssignment m,
          c w * (if x = w then (1 : Fq) else 0) = if w = x then c x else 0 := by
        intro w
        by_cases hwx : w = x
        · subst hwx; simp
        · have hxw : x ≠ w := Ne.symm hwx
          simp [hwx, hxw]
      simp_rw [hterm]
      simp
    rw [hP0, map_zero] at hevalx
    exact hevalx.symm
  · intro i
    have hsum : ∀ (S : Finset (BoolAssignment m)),
        (∑ w ∈ S, MvPolynomial.C (c w) * lagrangeCube (R := Fq) w).degreeOf i ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert w₀ S' hw ih =>
          rw [Finset.sum_insert hw]
          refine le_trans (degreeOf_add_le_max _ _ _) (max_le ?_ ih)
          refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
          rw [degreeOf_C_eq_zero, zero_add]
          exact lagrangeCube_degreeOf_le w₀ i
    exact hsum Finset.univ

/-! ## 5. Algebraic Natural Proofs and Shifted-Partial-Derivatives Barrier -/

/-- Exponent tuples of `n`-variate monomials of total degree at most `d`, equipped with
`Fintype` and `DecidableEq`. -/
abbrev BoundedExp (n d : ℕ) : Type :=
  { α : Fin n → Fin (d + 1) // (∑ i : Fin n, (α i).val) ≤ d }

/-- Convert a bounded exponent `α : BoundedExp n d` to `Fin n →₀ ℕ`. -/
def boundedExpToFinsupp {n d : ℕ} (α : BoundedExp n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.val i).val)

/-- Evaluation of `boundedExpToFinsupp` at coordinate `i`. -/
theorem boundedExpToFinsupp_apply {n d : ℕ} (α : BoundedExp n d) (i : Fin n) :
    boundedExpToFinsupp α i = (α.val i).val := by
  rfl

/-- `boundedExpToFinsupp` is injective. -/
theorem boundedExpToFinsupp_injective {n d : ℕ} :
    Function.Injective (@boundedExpToFinsupp n d) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congr_fun (congr_arg Finsupp.equivFunOnFinite h) i

/-- Exact dimension count of `n`-variate monomials of degree `≤ d`: `C(n + d, d)`. -/
theorem card_boundedExp : ∀ (n d : ℕ), Fintype.card (BoundedExp n d) = Nat.choose (n + d) d
  | 0, d => by
      rw [zero_add, Nat.choose_self, Fintype.card_eq_one_iff]
      refine ⟨⟨Fin.elim0, by simp⟩, fun a => Subtype.ext ?_⟩
      funext i; exact i.elim0
  | n + 1, 0 => by
      rw [add_zero, Nat.choose_zero_right, Fintype.card_eq_one_iff]
      refine ⟨⟨fun _ => 0, by simp⟩, fun a => ?_⟩
      apply Subtype.ext; funext i; apply Fin.ext
      have := Fin.is_lt (a.val i)
      omega
  | n + 1, d + 1 => by
      let S₀ := (Finset.univ : Finset (BoundedExp (n + 1) (d + 1))).filter
        fun α => (α.val 0).val = 0
      let S₁ := (Finset.univ : Finset (BoundedExp (n + 1) (d + 1))).filter
        fun α => ¬(α.val 0).val = 0
      have htot : Fintype.card (BoundedExp (n + 1) (d + 1)) = S₀.card + S₁.card := by
        rw [← Finset.card_univ]
        exact (Finset.card_filter_add_card_filter_not
          (fun α : BoundedExp (n + 1) (d + 1) => (α.val 0).val = 0)).symm
      have hcard0 : S₀.card = Fintype.card (BoundedExp n (d + 1)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun α _ => (⟨fun j => α.val j.succ, by
            have hsum := α.property
            rw [Fin.sum_univ_succ] at hsum
            dsimp only
            omega⟩ : BoundedExp n (d + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun α₁ h₁ α₂ h₂ heq => by
            simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            apply Subtype.ext; funext i
            refine Fin.cases ?_ ?_ i
            · exact Fin.ext (h₁.trans h₂.symm)
            · intro j
              exact congr_fun (congr_arg Subtype.val heq) j)
          (fun β _ => by
            let α : BoundedExp (n + 1) (d + 1) :=
              ⟨Fin.cons 0 β.val, by rw [Fin.sum_univ_succ]; simpa using β.property⟩
            refine ⟨α, ?_, ?_⟩
            · simp [S₀, α]
            · apply Subtype.ext; funext j; simp [α])
      have hcard1 : S₁.card = Fintype.card (BoundedExp (n + 1) d) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun α hα => (⟨Fin.cons
              ⟨(α.val 0).val - 1, by have := (α.val 0).isLt; omega⟩
              (fun j => ⟨(α.val j.succ).val, by
                have hpos : 1 ≤ (α.val 0).val := by
                  simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hα
                  omega
                have hsum := α.property
                rw [Fin.sum_univ_succ] at hsum
                have hj : (α.val j.succ).val ≤ ∑ k : Fin n, (α.val k.succ).val :=
                  Finset.single_le_sum (f := fun k : Fin n => (α.val k.succ).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                omega⟩),
            by
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hα
              have hsum := α.property
              rw [Fin.sum_univ_succ] at hsum ⊢
              simp only [Fin.cons_zero, Fin.cons_succ]
              omega⟩ : BoundedExp (n + 1) d))
          (fun _ _ => Finset.mem_univ _)
          (fun α₁ h₁ α₂ h₂ heq => by
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            have hval := congr_arg Subtype.val heq
            apply Subtype.ext; funext i
            refine Fin.cases ?_ ?_ i
            · have h0 := congr_arg Fin.val (congr_fun hval 0)
              simp only [Fin.cons_zero] at h0
              apply Fin.ext; omega
            · intro j
              have hj := congr_arg Fin.val (congr_fun hval j.succ)
              simp only [Fin.cons_succ] at hj
              exact Fin.ext hj)
          (fun γ _ => by
            let α : BoundedExp (n + 1) (d + 1) :=
              ⟨Fin.cons ⟨(γ.val 0).val + 1, by have := (γ.val 0).isLt; omega⟩
                (fun j => ⟨(γ.val j.succ).val, by have := (γ.val j.succ).isLt; omega⟩),
               by
                 have hsum := γ.property
                 rw [Fin.sum_univ_succ] at hsum ⊢
                 simp only [Fin.cons_zero, Fin.cons_succ]
                 omega⟩
            refine ⟨α, ?_, ?_⟩
            · simp [S₁, α]
            · apply Subtype.ext; funext i
              refine Fin.cases ?_ ?_ i <;> simp [α])
      rw [htot, hcard0, hcard1, card_boundedExp n (d + 1), card_boundedExp (n + 1) d]
      have harg : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
      have harg0 : n + (d + 1) = n + 1 + d := by omega
      rw [harg, harg0, Nat.choose_succ_succ (n + 1 + d) d, add_comm]

/-- Extract the coefficient vector `BoundedExp n d → Fq` of a polynomial `P`. -/
def coeffVec {Fq : Type*} [CommSemiring Fq] (n d : ℕ)
    (P : MvPolynomial (Fin n) Fq) : BoundedExp n d → Fq :=
  fun α => P.coeff (boundedExpToFinsupp α)

/-- Reconstruct an `n`-variate polynomial of degree `≤ d` from its coefficient vector. -/
def polyOfCoeffVec {Fq : Type*} [CommSemiring Fq] (n d : ℕ)
    (v : BoundedExp n d → Fq) : MvPolynomial (Fin n) Fq :=
  ∑ α : BoundedExp n d, MvPolynomial.monomial (boundedExpToFinsupp α) (v α)

/-- `polyOfCoeffVec n d v` has total degree at most `d`. -/
theorem polyOfCoeffVec_totalDegree_le {Fq : Type*} [CommSemiring Fq] (n d : ℕ)
    (v : BoundedExp n d → Fq) :
    (polyOfCoeffVec n d v).totalDegree ≤ d := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs
  unfold polyOfCoeffVec at hs
  rw [MvPolynomial.coeff_sum] at hs
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [MvPolynomial.coeff_monomial] at hα
  split_ifs at hα with heq
  · subst heq
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [boundedExpToFinsupp_apply] using α.property
  · exact absurd rfl hα

/-- Extracting coefficients after `polyOfCoeffVec` recovers the original vector. -/
@[simp]
theorem coeffVec_polyOfCoeffVec {Fq : Type*} [CommSemiring Fq] (n d : ℕ)
    (v : BoundedExp n d → Fq) :
    coeffVec n d (polyOfCoeffVec n d v) = v := by
  funext α
  unfold coeffVec polyOfCoeffVec
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ β : BoundedExp n d,
      (MvPolynomial.monomial (boundedExpToFinsupp β) (v β)).coeff (boundedExpToFinsupp α) =
        if β = α then v α else 0 := by
    intro β
    rw [MvPolynomial.coeff_monomial]
    by_cases hβα : β = α
    · subst hβα; simp
    · have hne : boundedExpToFinsupp β ≠ boundedExpToFinsupp α :=
        fun h => hβα (boundedExpToFinsupp_injective h)
      simp [hβα, hne]
  simp_rw [hterm]
  simp

/-- Reconstructing from `coeffVec` recovers any polynomial of total degree `≤ d`. -/
theorem polyOfCoeffVec_coeffVec {Fq : Type*} [CommSemiring Fq] (n d : ℕ)
    {P : MvPolynomial (Fin n) Fq} (hdeg : P.totalDegree ≤ d) :
    polyOfCoeffVec n d (coeffVec n d P) = P := by
  ext s
  unfold polyOfCoeffVec coeffVec
  rw [MvPolynomial.coeff_sum]
  by_cases hs : (∑ i : Fin n, s i) ≤ d
  · let α₀ : BoundedExp n d :=
      ⟨fun i => ⟨s i, by
          have hi : s i ≤ ∑ j : Fin n, s j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega⟩, hs⟩
    have hα₀ : boundedExpToFinsupp α₀ = s := by
      ext i; simp [boundedExpToFinsupp_apply, α₀]
    have hterm : ∀ β : BoundedExp n d,
        (MvPolynomial.monomial (boundedExpToFinsupp β)
          (P.coeff (boundedExpToFinsupp β))).coeff s =
          if β = α₀ then P.coeff s else 0 := by
      intro β
      rw [MvPolynomial.coeff_monomial]
      by_cases hβ : β = α₀
      · subst hβ; simp [hα₀]
      · have hne : boundedExpToFinsupp β ≠ s := by
          rw [← hα₀]; exact fun h => hβ (boundedExpToFinsupp_injective h)
        simp [hβ, hne]
    simp_rw [hterm]
    simp
  · have hcoeff0 : P.coeff s = 0 := by
      by_contra hne
      have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : s.sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hmem
      rw [Finsupp.sum_fintype _ _ (by simp)] at hle
      exact hs (le_trans hle hdeg)
    rw [hcoeff0]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · subst heq
      exfalso; apply hs
      simpa [boundedExpToFinsupp_apply] using β.property
    · rfl

/-- An algebraic natural property of degree-`≤ d` `n`-variate polynomials over `Fq` with
meta-polynomial class `Γ`, usefulness against `C`, and largeness `δ > 0`. -/
structure AlgebraicNaturalProperty {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (n d : ℕ) (Γ : Set (MvPolynomial (BoundedExp n d) Fq))
    (C : Set (MvPolynomial (Fin n) Fq)) (δ : ℝ) where
  /-- The polynomial property being certified. -/
  prop : Set (MvPolynomial (Fin n) Fq)
  /-- The meta-polynomial witness in the coefficient variables. -/
  testPoly : MvPolynomial (BoundedExp n d) Fq
  /-- Constructivity: the meta-polynomial belongs to `Γ`. -/
  testPoly_mem : testPoly ∈ Γ
  /-- Nonvanishing of `testPoly` on a degree-`≤ d` polynomial's coefficients certifies `prop`. -/
  constructive : ∀ P : MvPolynomial (Fin n) Fq, P.totalDegree ≤ d →
    MvPolynomial.eval (coeffVec n d P) testPoly ≠ 0 → P ∈ prop
  /-- Usefulness: `prop` is disjoint from the target class `C`. -/
  useful : ∀ P ∈ C, P ∉ prop
  /-- Strictly positive largeness parameter `δ`. -/
  delta_pos : 0 < δ
  /-- Largeness: at least a `δ`-fraction of coefficient vectors evaluate `testPoly` to nonzero. -/
  large : δ * ((Fintype.card Fq : ℝ) ^ Fintype.card (BoundedExp n d)) ≤
    ((Finset.univ.filter fun v : BoundedExp n d → Fq =>
      MvPolynomial.eval v testPoly ≠ 0).card : ℝ)

/-- The meta-polynomial of an algebraic natural property vanishes on every degree-`≤ d` polynomial
in the class `C`. -/
theorem AlgebraicNaturalProperty.vanishes_on_class
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n d : ℕ} {Γ : Set (MvPolynomial (BoundedExp n d) Fq)}
    {C : Set (MvPolynomial (Fin n) Fq)} {δ : ℝ}
    (N : AlgebraicNaturalProperty n d Γ C δ)
    {P : MvPolynomial (Fin n) Fq} (hP : P ∈ C) (hdeg : P.totalDegree ≤ d) :
    MvPolynomial.eval (coeffVec n d P) N.testPoly = 0 := by
  by_contra hne
  exact N.useful P hP (N.constructive P hdeg hne)

/-- The meta-polynomial of an algebraic natural property is nonzero. -/
theorem AlgebraicNaturalProperty.testPoly_ne_zero
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n d : ℕ} {Γ : Set (MvPolynomial (BoundedExp n d) Fq)}
    {C : Set (MvPolynomial (Fin n) Fq)} {δ : ℝ}
    (N : AlgebraicNaturalProperty n d Γ C δ) :
    N.testPoly ≠ 0 := by
  intro h0
  have hpos : (0 : ℝ) < δ * ((Fintype.card Fq : ℝ) ^ Fintype.card (BoundedExp n d)) :=
    mul_pos N.delta_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have hempty : (Finset.univ.filter fun v : BoundedExp n d → Fq =>
      MvPolynomial.eval v N.testPoly ≠ 0) = ∅ := by
    simp [h0]
  have hle := N.large
  rw [hempty] at hle
  simp at hle
  linarith

/-- A `C`-valued algebraic hitting-set generator against meta-polynomial class `Γ` with seed
length `s`. -/
def IsAlgHittingSetGen {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (n d : ℕ) (Γ : Set (MvPolynomial (BoundedExp n d) Fq))
    (C : Set (MvPolynomial (Fin n) Fq)) {s : ℕ}
    (G : BoundedExp n d → MvPolynomial (Fin s) Fq) : Prop :=
  (∀ z : Fin s → Fq, polyOfCoeffVec n d (fun α => MvPolynomial.eval z (G α)) ∈ C) ∧
  (∀ T ∈ Γ, T ≠ 0 → ∃ z : Fin s → Fq,
    MvPolynomial.eval (fun α => MvPolynomial.eval z (G α)) T ≠ 0)

/-- Quantitative `< δ`-pseudorandom algebraic polynomial generator `G` against `Γ`. -/
def IsAlgPRG {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (n d : ℕ) (Γ : Set (MvPolynomial (BoundedExp n d) Fq))
    (C : Set (MvPolynomial (Fin n) Fq)) (δ : ℝ) {s : ℕ}
    (G : BoundedExp n d → MvPolynomial (Fin s) Fq) : Prop :=
  (∀ z : Fin s → Fq, polyOfCoeffVec n d (fun α => MvPolynomial.eval z (G α)) ∈ C) ∧
  (∀ T ∈ Γ,
    |(((Finset.univ.filter fun v : BoundedExp n d → Fq =>
          MvPolynomial.eval v T ≠ 0).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ Fintype.card (BoundedExp n d))) -
      (((Finset.univ.filter fun z : Fin s → Fq =>
          MvPolynomial.eval (fun α => MvPolynomial.eval z (G α)) T ≠ 0).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ s))| < δ)

/-- Algebraic natural proofs barrier: an algebraic natural property against `C` refutes every
`C`-valued algebraic hitting-set generator and every `< δ` algebraic pseudorandom generator
against `Γ`. -/
theorem alg_natural_breaks_alg_prg
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n d s : ℕ} {Γ : Set (MvPolynomial (BoundedExp n d) Fq)}
    {C : Set (MvPolynomial (Fin n) Fq)} {δ : ℝ}
    (N : AlgebraicNaturalProperty n d Γ C δ)
    (G : BoundedExp n d → MvPolynomial (Fin s) Fq) :
    ¬IsAlgHittingSetGen n d Γ C G ∧ ¬IsAlgPRG n d Γ C δ G := by
  have hvanish_seed : (∀ z : Fin s → Fq,
      polyOfCoeffVec n d (fun α => MvPolynomial.eval z (G α)) ∈ C) →
      ∀ z : Fin s → Fq,
        MvPolynomial.eval (fun α => MvPolynomial.eval z (G α)) N.testPoly = 0 := by
    intro himg z
    let v : BoundedExp n d → Fq := fun α => MvPolynomial.eval z (G α)
    let Pz := polyOfCoeffVec n d v
    have hPz_mem : Pz ∈ C := himg z
    have hPz_deg : Pz.totalDegree ≤ d := polyOfCoeffVec_totalDegree_le n d v
    have hzero := N.vanishes_on_class hPz_mem hPz_deg
    simpa [Pz, coeffVec_polyOfCoeffVec] using hzero
  refine ⟨?_, ?_⟩
  · rintro ⟨himg, hhit⟩
    obtain ⟨z, hz⟩ := hhit N.testPoly N.testPoly_mem N.testPoly_ne_zero
    exact hz (hvanish_seed himg z)
  · rintro ⟨himg, hprg⟩
    have hseed_empty : (Finset.univ.filter fun z : Fin s → Fq =>
        MvPolynomial.eval (fun α => MvPolynomial.eval z (G α)) N.testPoly ≠ 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hz (hvanish_seed himg z)
    have herr := hprg N.testPoly N.testPoly_mem
    rw [hseed_empty] at herr
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero] at herr
    have hpow_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ Fintype.card (BoundedExp n d) :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
    have hdens_ge : δ ≤ ((Finset.univ.filter fun v : BoundedExp n d → Fq =>
        MvPolynomial.eval v N.testPoly ≠ 0).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ Fintype.card (BoundedExp n d)) := by
      rw [le_div_iff₀ hpow_pos]
      exact N.large
    have hnonneg : 0 ≤ ((Finset.univ.filter fun v : BoundedExp n d → Fq =>
        MvPolynomial.eval v N.testPoly ≠ 0).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ Fintype.card (BoundedExp n d)) :=
      le_trans (le_of_lt N.delta_pos) hdens_ge
    rw [abs_of_nonneg hnonneg] at herr
    linarith

/-! ### Shifted Partial Derivatives and the Padded-Polynomial Barrier -/

/-- Total order `|α| = ∑_i α_i` of a multi-index `α : Fin N →₀ ℕ`. -/
def multiIdxWeight {N : ℕ} (α : Fin N →₀ ℕ) : ℕ :=
  ∑ i : Fin N, α i

/-- Iterate a `K`-linear endomorphism `c` times. -/
def iterLinear {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (f : M →ₗ[K] M) : ℕ → (M →ₗ[K] M)
  | 0 => LinearMap.id
  | c + 1 => f.comp (iterLinear f c)

/-- Iterated `K`-linear partial differential operator `∂^α` on `MvPolynomial (Fin N) K`. -/
def iterPDeriv {K : Type*} [CommSemiring K] {N : ℕ}
    (α : Fin N →₀ ℕ) : MvPolynomial (Fin N) K →ₗ[K] MvPolynomial (Fin N) K :=
  (List.finRange N).foldl
    (fun L i => (iterLinear (MvPolynomial.pderiv i).toLinearMap (α i)).comp L)
    LinearMap.id

/-- Generating set `{ x^β · ∂^α P : |α| = k, |β| ≤ ℓ }` of shifted partial derivatives. -/
def shiftedPartialGenSet {K : Type*} [CommSemiring K] {N : ℕ}
    (k ℓ : ℕ) (P : MvPolynomial (Fin N) K) : Set (MvPolynomial (Fin N) K) :=
  { R | ∃ (α β : Fin N →₀ ℕ),
      multiIdxWeight α = k ∧ multiIdxWeight β ≤ ℓ ∧
      R = MvPolynomial.monomial β 1 * iterPDeriv α P }

/-- Shifted-partial-derivative subspace `span_K { x^β · ∂^α P : |α| = k, |β| ≤ ℓ }`. -/
def shiftedPartialSpan {K : Type*} [CommSemiring K] {N : ℕ}
    (k ℓ : ℕ) (P : MvPolynomial (Fin N) K) : Submodule K (MvPolynomial (Fin N) K) :=
  Submodule.span K (shiftedPartialGenSet k ℓ P)

/-- Dimension `dim_K shiftedPartialSpan k ℓ P` of the shifted-partial-derivative space. -/
def shiftedPartialDim {K : Type*} [Field K] {N : ℕ}
    (k ℓ : ℕ) (P : MvPolynomial (Fin N) K) : ℕ :=
  Module.finrank K (shiftedPartialSpan k ℓ P)

/-- The generating set of shifted partial derivatives is finite. -/
theorem shiftedPartialGenSet_finite {K : Type*} [CommSemiring K] {N : ℕ}
    (k ℓ : ℕ) (P : MvPolynomial (Fin N) K) :
    (shiftedPartialGenSet k ℓ P).Finite := by
  let dom := BoundedExp N k × BoundedExp N ℓ
  refine Set.Finite.subset (Set.finite_range fun p : dom =>
      MvPolynomial.monomial (boundedExpToFinsupp p.2) 1 *
        iterPDeriv (boundedExpToFinsupp p.1) P) ?_
  rintro R ⟨α, β, hα, hβ, rfl⟩
  unfold multiIdxWeight at hα hβ
  have hα_le : (∑ i : Fin N, α i) ≤ k := le_of_eq hα
  let aExp : BoundedExp N k :=
    ⟨fun i => ⟨α i, by
        have hi : α i ≤ ∑ j : Fin N, α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩, hα_le⟩
  let bExp : BoundedExp N ℓ :=
    ⟨fun i => ⟨β i, by
        have hi : β i ≤ ∑ j : Fin N, β j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩, hβ⟩
  have ha : boundedExpToFinsupp aExp = α := by ext i; simp [boundedExpToFinsupp_apply, aExp]
  have hb : boundedExpToFinsupp bExp = β := by ext i; simp [boundedExpToFinsupp_apply, bExp]
  exact ⟨(aExp, bExp), by simp [ha, hb]⟩

/-- The shifted-partial-derivative space is finite-dimensional. -/
instance shiftedPartialSpan_finiteDimensional {K : Type*} [Field K] {N : ℕ}
    (k ℓ : ℕ) (P : MvPolynomial (Fin N) K) :
    FiniteDimensional K (shiftedPartialSpan k ℓ P) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_def.mpr
    ⟨shiftedPartialGenSet k ℓ P, shiftedPartialGenSet_finite k ℓ P, rfl⟩)

/-- Subadditivity of shifted-partial-derivative dimension. -/
theorem shiftedPartialDim_subadditive {K : Type*} [Field K] {N : ℕ}
    (k ℓ : ℕ) (P Q : MvPolynomial (Fin N) K) :
    shiftedPartialDim k ℓ (P + Q) ≤ shiftedPartialDim k ℓ P + shiftedPartialDim k ℓ Q := by
  have hsub : shiftedPartialSpan k ℓ (P + Q) ≤
      shiftedPartialSpan k ℓ P ⊔ shiftedPartialSpan k ℓ Q := by
    rw [shiftedPartialSpan, Submodule.span_le]
    rintro R ⟨α, β, hα, hβ, rfl⟩
    rw [map_add, mul_add]
    exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨α, β, hα, hβ, rfl⟩)
      (Submodule.subset_span ⟨α, β, hα, hβ, rfl⟩)
  have hmono := Submodule.finrank_mono hsub
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (shiftedPartialSpan k ℓ P) (shiftedPartialSpan k ℓ Q)
  unfold shiftedPartialDim
  omega

/-- Subspace `(X i₀)^r · Poly_{≤ D}(N)` spanned by `x_{i₀}^r · x^γ` (`|γ| ≤ D`). -/
def paddedDegLeSubspace (K : Type*) [CommSemiring K] {N : ℕ}
    (i₀ : Fin N) (r D : ℕ) : Submodule K (MvPolynomial (Fin N) K) :=
  Submodule.span K (Set.range fun γ : BoundedExp N D =>
    (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ r *
      MvPolynomial.monomial (boundedExpToFinsupp γ) (1 : K))

private theorem mul_mem_paddedDegLeSubspace {K : Type*} [CommSemiring K] {N : ℕ}
    (i₀ : Fin N) (r D : ℕ) {P : MvPolynomial (Fin N) K} (hdeg : P.totalDegree ≤ D) :
    (MvPolynomial.X i₀) ^ r * P ∈ paddedDegLeSubspace K i₀ r D := by
  rw [← polyOfCoeffVec_coeffVec N D hdeg]
  unfold polyOfCoeffVec
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun γ _ => ?_
  have hsmul : (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ r *
      MvPolynomial.monomial (boundedExpToFinsupp γ) (coeffVec N D P γ) =
      (coeffVec N D P γ) • ((MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ r *
        MvPolynomial.monomial (boundedExpToFinsupp γ) (1 : K)) := by
    rw [← smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]
    simp [MvPolynomial.smul_monomial]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)

private theorem pderiv_eq_zero_of_totalDegree_zero {K : Type*} [CommSemiring K] {N : ℕ}
    (i : Fin N) {R : MvPolynomial (Fin N) K} (hR : R.totalDegree = 0) :
    MvPolynomial.pderiv i R = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hR]
  exact Derivation.map_algebraMap (MvPolynomial.pderiv i) _

private theorem totalDegree_finset_sum_le {K σ ι : Type*} [CommSemiring K]
    (S : Finset ι) (f : ι → MvPolynomial σ K) (B : ℕ)
    (hf : ∀ x ∈ S, (f x).totalDegree ≤ B) :
    (∑ x ∈ S, f x).totalDegree ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private theorem totalDegree_pderiv_le {K : Type*} [CommSemiring K] {N : ℕ}
    (i : Fin N) (R : MvPolynomial (Fin N) K) :
    (MvPolynomial.pderiv i R).totalDegree ≤ R.totalDegree - 1 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum R]
  rw [map_sum]
  refine totalDegree_finset_sum_le R.support _ _ fun s hs => ?_
  have hs_le : s.sum (fun _ e => e) ≤ R.totalDegree :=
    Finset.le_sup (f := fun m : Fin N →₀ ℕ => m.sum fun _ e => e) hs
  rw [MvPolynomial.pderiv_monomial]
  by_cases hsi : s i = 0
  · simp [hsi]
  · refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    let s' : Fin N →₀ ℕ := s - Finsupp.single i 1
    change s'.sum (fun _ e => e) ≤ R.totalDegree - 1
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rw [Finsupp.sum_fintype _ _ (by simp)] at hs_le
    have hsub : (∑ j : Fin N, s' j) + 1 = ∑ j : Fin N, s j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ s (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, s' j =
          ∑ j ∈ Finset.univ.erase i, s j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [s', hne.symm]
      rw [herase]
      have hsi_eq : s' i = s i - 1 := by simp [s']
      rw [hsi_eq]
      omega
    omega

private def paddedStageSubspace (K : Type*) [CommSemiring K] {N : ℕ}
    (i₀ : Fin N) (a m s : ℕ) : Submodule K (MvPolynomial (Fin N) K) :=
  Submodule.span K { P | ∃ (j : ℕ) (R : MvPolynomial (Fin N) K),
    j ≤ s ∧ s - j ≤ m ∧ R.totalDegree ≤ m - (s - j) ∧
    P = (MvPolynomial.X i₀) ^ (a - j) * R }

private theorem monomial_single_eq_X_pow {K : Type*} [CommSemiring K] {N : ℕ}
    (i : Fin N) (r : ℕ) :
    MvPolynomial.monomial (Finsupp.single i r) (1 : K) = (MvPolynomial.X i) ^ r := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul]

private theorem pderiv_paddedStage_le {K : Type*} [CommSemiring K] {N : ℕ}
    (i₀ i : Fin N) (a m s : ℕ) :
    Submodule.map (MvPolynomial.pderiv i).toLinearMap (paddedStageSubspace K i₀ a m s) ≤
      paddedStageSubspace K i₀ a m (s + 1) := by
  rw [Submodule.map_le_iff_le_comap, paddedStageSubspace, Submodule.span_le]
  rintro P ⟨j, R, hjs, hsjm, hRdeg, rfl⟩
  change MvPolynomial.pderiv i ((MvPolynomial.X i₀) ^ (a - j) * R) ∈
    paddedStageSubspace K i₀ a m (s + 1)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · by_cases hrem : m - (s - j) = 0
    · have hR0 : R.totalDegree = 0 := Nat.eq_zero_of_le_zero (hrem ▸ hRdeg)
      rw [pderiv_eq_zero_of_totalDegree_zero i hR0, mul_zero]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨j, MvPolynomial.pderiv i R, by omega, by omega, ?_, rfl⟩
      have hpd := totalDegree_pderiv_le i R
      omega
  · rw [mul_comm]
    by_cases hii : i = i₀
    · subst hii
      cases h_aj : a - j with
      | zero =>
          have hp0 : MvPolynomial.pderiv i
              ((MvPolynomial.X i : MvPolynomial (Fin N) K) ^ 0) = 0 := by
            rw [← monomial_single_eq_X_pow i 0, MvPolynomial.pderiv_monomial]
            simp
          rw [hp0, zero_mul]
          exact Submodule.zero_mem _
      | succ r =>
          have hp : MvPolynomial.pderiv i
              ((MvPolynomial.X i : MvPolynomial (Fin N) K) ^ (r + 1)) =
              ((r + 1 : ℕ) : K) • (MvPolynomial.X i) ^ r := by
            rw [← monomial_single_eq_X_pow i (r + 1), ← monomial_single_eq_X_pow i r,
              MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial]
            have hsub : Finsupp.single i (r + 1) - Finsupp.single i 1 = Finsupp.single i r := by
              ext u
              by_cases hu : u = i <;> simp [hu]
            rw [hsub, Finsupp.single_eq_same, one_mul, smul_eq_mul, mul_one]
          rw [hp, smul_mul_assoc]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          refine ⟨j + 1, R, by omega, by omega, by simpa using hRdeg, ?_⟩
          have hr : a - (j + 1) = r := by omega
          rw [hr]
    · have hp0 : MvPolynomial.pderiv i
          ((MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ (a - j)) = 0 := by
        rw [← monomial_single_eq_X_pow i₀ (a - j), MvPolynomial.pderiv_monomial]
        have hne : i₀ ≠ i := Ne.symm hii
        simp [hne]
      rw [hp0, zero_mul]
      exact Submodule.zero_mem _

private theorem iterLinear_pderiv_paddedStage_le {K : Type*} [CommSemiring K] {N : ℕ}
    (i₀ i : Fin N) (a m : ℕ) :
    ∀ (c s : ℕ) {P : MvPolynomial (Fin N) K},
      P ∈ paddedStageSubspace K i₀ a m s →
      (iterLinear (MvPolynomial.pderiv i).toLinearMap c P) ∈
        paddedStageSubspace K i₀ a m (s + c)
  | 0, s, P, hP => by simpa [iterLinear] using hP
  | c + 1, s, P, hP => by
      simp only [iterLinear, LinearMap.comp_apply]
      have h1 := iterLinear_pderiv_paddedStage_le i₀ i a m c s hP
      have h2 : ((MvPolynomial.pderiv i).toLinearMap)
          (iterLinear (MvPolynomial.pderiv i).toLinearMap c P) ∈
          paddedStageSubspace K i₀ a m ((s + c) + 1) :=
        pderiv_paddedStage_le i₀ i a m (s + c) ⟨_, h1, rfl⟩
      simpa [Nat.add_assoc] using h2

private theorem iterPDeriv_mem_paddedStage {K : Type*} [CommSemiring K] {N : ℕ}
    (i₀ : Fin N) (a m : ℕ) (α : Fin N →₀ ℕ)
    {Q : MvPolynomial (Fin N) K} (hQ : Q.totalDegree ≤ m) :
    iterPDeriv α ((MvPolynomial.X i₀) ^ a * Q) ∈
      paddedStageSubspace K i₀ a m (multiIdxWeight α) := by
  have hinit : ((MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ a * Q) ∈
      paddedStageSubspace K i₀ a m 0 :=
    Submodule.subset_span ⟨0, Q, le_rfl, Nat.zero_le m, by simpa using hQ, by simp⟩
  have hfold : ∀ (l : List (Fin N)) (s : ℕ)
      (L : MvPolynomial (Fin N) K →ₗ[K] MvPolynomial (Fin N) K),
      L ((MvPolynomial.X i₀) ^ a * Q) ∈ paddedStageSubspace K i₀ a m s →
      (l.foldl (fun M i => (iterLinear (MvPolynomial.pderiv i).toLinearMap (α i)).comp M) L)
        ((MvPolynomial.X i₀) ^ a * Q) ∈
        paddedStageSubspace K i₀ a m (s + (l.map fun i => α i).sum) := by
    intro l
    induction l with
    | nil => intro s L hL; simpa using hL
    | cons hd tl ih =>
        intro s L hL
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hstep : ((iterLinear (MvPolynomial.pderiv hd).toLinearMap (α hd)).comp L)
            ((MvPolynomial.X i₀) ^ a * Q) ∈ paddedStageSubspace K i₀ a m (s + α hd) := by
          simpa using iterLinear_pderiv_paddedStage_le i₀ hd a m (α hd) s hL
        have hrec := ih (s + α hd) _ hstep
        simpa [Nat.add_assoc] using hrec
  have hres := hfold (List.finRange N) 0 LinearMap.id (by simpa using hinit)
  have hsum_eq : ((List.finRange N).map fun i => α i).sum = multiIdxWeight α := by
    unfold multiIdxWeight
    rw [← List.sum_toFinset _ (List.nodup_finRange N)]
    congr 1
    ext i; simp
  simpa [iterPDeriv, hsum_eq] using hres

private theorem totalDegree_X_pow_le {K : Type*} [CommSemiring K] {N : ℕ} (i₀ : Fin N) (r : ℕ) :
    ((MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ r).totalDegree ≤ r := by
  rw [← monomial_single_eq_X_pow i₀ r]
  refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i₀ r) (1 : K)) ?_
  simp

/-- Structural containment for padded polynomials: for every `x_{i₀}^a · Q` (`deg Q ≤ m`), every
shifted partial derivative in `shiftedPartialSpan k ℓ (x_{i₀}^a · Q)` is divisible by
`x_{i₀}^{a - k}` with cofactor of total degree at most `m + ℓ`. -/
theorem shiftedPartialSpan_padded_le {K : Type*} [CommSemiring K] {N : ℕ}
    (i₀ : Fin N) (a k ℓ m : ℕ) {Q : MvPolynomial (Fin N) K} (hQ : Q.totalDegree ≤ m) :
    shiftedPartialSpan k ℓ ((MvPolynomial.X i₀) ^ a * Q) ≤
      paddedDegLeSubspace K i₀ (a - k) (m + ℓ) := by
  rw [shiftedPartialSpan, Submodule.span_le]
  rintro P ⟨α, β, hα, hβ, rfl⟩
  have hderiv := iterPDeriv_mem_paddedStage i₀ a m α hQ
  rw [hα] at hderiv
  let shiftMap : MvPolynomial (Fin N) K →ₗ[K] MvPolynomial (Fin N) K :=
    { toFun := fun S => MvPolynomial.monomial β 1 * S
      map_add' := fun S₁ S₂ => mul_add _ S₁ S₂
      map_smul' := fun c S => by simp }
  suffices hmap : Submodule.map shiftMap (paddedStageSubspace K i₀ a m k) ≤
      paddedDegLeSubspace K i₀ (a - k) (m + ℓ) from
    hmap ⟨iterPDeriv α ((MvPolynomial.X i₀) ^ a * Q), hderiv, rfl⟩
  rw [Submodule.map_le_iff_le_comap, paddedStageSubspace, Submodule.span_le]
  rintro S ⟨j, R, hjk, hkjm, hRdeg, rfl⟩
  change MvPolynomial.monomial β (1 : K) * ((MvPolynomial.X i₀) ^ (a - j) * R) ∈
    paddedDegLeSubspace K i₀ (a - k) (m + ℓ)
  set rem := (a - j) - (a - k)
  have haj_split : a - j = (a - k) + rem := by omega
  have hrem_le : rem ≤ k - j := by omega
  let cofac : MvPolynomial (Fin N) K :=
    MvPolynomial.monomial β 1 * ((MvPolynomial.X i₀) ^ rem * R)
  have hprod_eq : MvPolynomial.monomial β (1 : K) * ((MvPolynomial.X i₀) ^ (a - j) * R) =
      (MvPolynomial.X i₀) ^ (a - k) * cofac := by
    dsimp only [cofac]
    rw [haj_split, pow_add]
    ring
  rw [hprod_eq]
  refine mul_mem_paddedDegLeSubspace i₀ (a - k) (m + ℓ) ?_
  have hβ_deg : (MvPolynomial.monomial β (1 : K)).totalDegree ≤ ℓ := by
    refine le_trans (MvPolynomial.totalDegree_monomial_le β (1 : K)) ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact hβ
  have hx_deg := totalDegree_X_pow_le (K := K) i₀ rem
  calc
    cofac.totalDegree
        ≤ (MvPolynomial.monomial β (1 : K)).totalDegree +
            (((MvPolynomial.X i₀) ^ rem * R)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ ℓ + (((MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ rem).totalDegree +
          R.totalDegree) :=
      Nat.add_le_add hβ_deg (MvPolynomial.totalDegree_mul _ _)
    _ ≤ ℓ + (rem + (m - (k - j))) :=
      Nat.add_le_add_left (Nat.add_le_add hx_deg hRdeg) ℓ
    _ ≤ m + ℓ := by omega

/-- Padded-polynomial shifted-partial-derivative barrier: for any polynomial `Q` of total degree
`≤ m` in `N` variables, any padding exponent `a`, any derivative order `k`, and any shift bound
`ℓ`, `shiftedPartialDim k ℓ (x_{i₀}^a · Q) ≤ C(N + m + ℓ, m + ℓ)`, independent of `a` and `k`. -/
theorem shiftedPartialDim_padded_le {K : Type*} [Field K] {N : ℕ}
    (i₀ : Fin N) (a k ℓ m : ℕ) {Q : MvPolynomial (Fin N) K} (hQ : Q.totalDegree ≤ m) :
    shiftedPartialDim k ℓ ((MvPolynomial.X i₀) ^ a * Q) ≤ Nat.choose (N + m + ℓ) (m + ℓ) := by
  classical
  have finInst : FiniteDimensional K (paddedDegLeSubspace K i₀ (a - k) (m + ℓ)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_def.mpr
      ⟨_, Set.finite_range _, rfl⟩)
  have hsub := shiftedPartialSpan_padded_le i₀ a k ℓ m hQ
  let genFn : BoundedExp N (m + ℓ) → MvPolynomial (Fin N) K := fun γ =>
    (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) ^ (a - k) *
      MvPolynomial.monomial (boundedExpToFinsupp γ) (1 : K)
  have hcard : (Set.range genFn).toFinset.card ≤ Fintype.card (BoundedExp N (m + ℓ)) := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  have hchoose : Nat.choose (N + (m + ℓ)) (m + ℓ) = Nat.choose (N + m + ℓ) (m + ℓ) := by
    rw [Nat.add_assoc]
  calc
    shiftedPartialDim k ℓ ((MvPolynomial.X i₀) ^ a * Q)
        ≤ Module.finrank K ↥(paddedDegLeSubspace K i₀ (a - k) (m + ℓ)) :=
      Submodule.finrank_mono hsub
    _ ≤ (Set.range genFn).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (BoundedExp N (m + ℓ)) := hcard
    _ = Nat.choose (N + (m + ℓ)) (m + ℓ) := card_boundedExp N (m + ℓ)
    _ = Nat.choose (N + m + ℓ) (m + ℓ) := hchoose

/-- Specialization of `shiftedPartialDim_padded_le` to padding variable `x_0` (`0 : Fin N`). -/
theorem shiftedPartialDim_padded_x0_le {K : Type*} [Field K] {N : ℕ} [NeZero N]
    (a k ℓ m : ℕ) {Q : MvPolynomial (Fin N) K} (hQ : Q.totalDegree ≤ m) :
    shiftedPartialDim k ℓ ((MvPolynomial.X (0 : Fin N)) ^ a * Q) ≤
      Nat.choose (N + m + ℓ) (m + ℓ) :=
  shiftedPartialDim_padded_le 0 a k ℓ m hQ

end

end Cslib.Complexity.Algebrization
