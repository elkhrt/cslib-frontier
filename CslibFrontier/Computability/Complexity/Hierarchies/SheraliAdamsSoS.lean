/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Propositional.ParitySystem.Tseitin
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.Finsupp.OddSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams LP and Sum-of-Squares (Lasserre) SDP Relaxation Hierarchies for CSPs

This module formalizes the level-`r` **Sherali–Adams** local-distribution linear programming
hierarchy and the degree-`2d` **Sum-of-Squares (Lasserre)** semidefinite programming hierarchy
for constraint satisfaction problems (`Cslib.Logic.PL.CSP`) over arbitrary finite domains `D` and
ordered commutative rings `R`.

## Mathematical Overview

* **Local distributions (`SheraliAdams V D R r`)**: for every variable subset `S` of cardinality
  at most `r`, a probability distribution on local assignments `S → D` (nonnegative entries summing
  to `1`), satisfying marginal consistency whenever `T ⊆ S`. Each constraint `c` whose scope has at
  most `r` distinct variables receives a local satisfaction probability, and summing over the
  constraints of a CSP instance `F` defines its level-`r` Sherali–Adams objective value.
* **Sum-of-Squares pseudo-expectations (`SoSPseudoExpectation V D R d`)**: an `R`-linear functional
  `Ẽ : MvPolynomial (V × D) R →ₗ[R] R` on one-hot indicator variables `X (v, a)` that is
  normalized (`Ẽ[1] = 1`), positive semidefinite on squares (`Ẽ[p ^ 2] ≥ 0` whenever
  `p.totalDegree ≤ d`), and vanishes on degree-bounded multiples of the one-hot domain axioms
  `X (v, a) ^ 2 - X (v, a)`, `X (v, a) * X (v, b)` (`a ≠ b`), and `(∑ a, X (v, a)) - 1`.
* **Lasserre moment-matrix characterization**: the positive semidefiniteness condition on squares of
  degree at most `d` is equivalent to `Matrix.PosSemidef` of the degree-`d` monomial moment matrix
  (`posSemidef_monomialMomentMatrix_iff`), and implies positive semidefiniteness of the local
  indicator moment matrix (`posSemidef_localMomentMatrix`), together with the pseudo-expectation
  Jensen and Cauchy–Schwarz inequalities.
* **Soundness**: every deterministic assignment, finitely supported global distribution
  (`FiniteDistribution`), and probability mass function (`PMF`) induces valid `SoSPseudoExpectation`
  and `SheraliAdams` solutions of every level whose CSP objective equals the true expectation.
* **Hierarchy monotonicity and exactness**: every degree-`2d` `SoSPseudoExpectation` restricts via
  local indicator polynomials to a level-`d` `SheraliAdams` solution preserving CSP objective values
  and satisfaction (`SoSPseudoExpectation.toSheraliAdams`). Over `ℝ`, the optimal values satisfy
  `cspOpt sem F ≤ sosOpt sem F d ≤ saOpt sem F d hF`, are antitone in the level, and collapse to
  `cspOpt sem F` once the level reaches `Fintype.card V`.
* **Local-consistency criteria and integrality gaps**:
  1. **Uniform-extension local consistency (`UniformLocalFamily`)**: any downward-closed family of
     locally valid partial assignments up to size `r` with uniform positive one-step extension
     counts defines a level-`r` Sherali–Adams solution (`UniformLocalFamily.toSheraliAdams`),
     yielding an integrality gap whenever it locally satisfies an unsatisfiable or bounded-value
     CSP.
  2. **Bounded-width parity local consistency (`SoSPseudoExpectation.ofParitySystem`)**: pulling
     back a bounded-width parity pseudo-expectation along the degree-preserving `±1`-to-one-hot
     homomorphism yields a degree-`2d` `SoSPseudoExpectation` (and hence a level-`d`
     `SheraliAdams` solution) satisfying every parity constraint of width at most `2d` whenever
     width-`2d` derivations do not reach `0 = 1`. Applied to expander Tseitin parity systems, this
     produces linear-level `Ω(n)` integrality gaps for both hierarchies on bounded-arity CSPs.
  3. **Concrete strict separation (`k3CSP`)**: on the 3-variable triangle inequality CSP,
     `cspOpt = 2 < 9 / 4 = sosOpt 1 < 3 = saOpt 2 ≤ saOpt 1`, witnessing both an explicit
     degree-`2` Sum-of-Squares integrality gap and strict separation between `SoS` and
     Sherali–Adams, followed by exact collapse `sosOpt 3 = saOpt 3 = 2`.

## Main definitions

* `Cslib.Complexity.Hierarchies.FiniteDistribution`: finitely supported distributions over an
  ordered ring `R`.
* `Cslib.Complexity.Hierarchies.SheraliAdams`: level-`r` Sherali–Adams local-distribution LP
  relaxation.
* `Cslib.Complexity.Hierarchies.SoSPseudoExpectation`: degree-`2d` Sum-of-Squares (Lasserre)
  pseudo-expectation functional over one-hot domain variables.
* `Cslib.Complexity.Hierarchies.cspOpt`, `Cslib.Complexity.Hierarchies.saOpt`,
  `Cslib.Complexity.Hierarchies.sosOpt`: optimal integer, Sherali–Adams, and Sum-of-Squares values
  of a CSP instance over `ℝ`.
* `Cslib.Complexity.Hierarchies.UniformLocalFamily`: uniform-extension local-consistency family
  producing level-`r` Sherali–Adams solutions.
* `Cslib.Complexity.Hierarchies.oneHotToSignHom`, `Cslib.Complexity.Hierarchies.paritySystemToCSP`:
  degree-preserving `±1`-to-one-hot algebra homomorphism and parity-system CSP translation.
* `Cslib.Complexity.Hierarchies.k3CSP`: the 3-variable triangle inequality CSP witness.

## Main results

* `Cslib.Complexity.Hierarchies.SoSPseudoExpectation.posSemidef_monomialMomentMatrix_iff`:
  equivalence between `Ẽ[p ^ 2] ≥ 0` for `deg p ≤ d` and positive semidefiniteness of the
  degree-`d` monomial moment matrix.
* `Cslib.Complexity.Hierarchies.SoSPseudoExpectation.sq_map_mul_le`: Sum-of-Squares Cauchy–Schwarz
  inequality.
* `Cslib.Complexity.Hierarchies.SoSPseudoExpectation.ofDistribution_cspValue`,
  `Cslib.Complexity.Hierarchies.SheraliAdams.ofDistribution_cspValue`: soundness for global
  distributions.
* `Cslib.Complexity.Hierarchies.SoSPseudoExpectation.toSheraliAdams`,
  `Cslib.Complexity.Hierarchies.SoSPseudoExpectation.toSheraliAdams_cspValue`,
  `Cslib.Complexity.Hierarchies.sosOpt_le_saOpt`: hierarchy monotonicity (`SoS_d` refines `SA_d`).
* `Cslib.Complexity.Hierarchies.saOpt_eq_cspOpt_of_card_le`,
  `Cslib.Complexity.Hierarchies.sosOpt_eq_cspOpt_of_card_le`: exactness at level `Fintype.card V`.
* `Cslib.Complexity.Hierarchies.UniformLocalFamily.toSheraliAdams`,
  `Cslib.Complexity.Hierarchies.UniformLocalFamily.integrality_gap_real`: general uniform-extension
  local-consistency criterion for Sherali–Adams integrality gaps.
* `Cslib.Complexity.Hierarchies.SoSPseudoExpectation.ofParitySystem_cspValue`,
  `Cslib.Complexity.Hierarchies.exists_linear_level_sos_and_sa_integrality_gap`: bounded-width
  parity local-consistency criterion and linear-level `Ω(n)` integrality gaps for both `SoS` and
  Sherali–Adams.
* `Cslib.Complexity.Hierarchies.k3_cspOpt_eq_two`, `Cslib.Complexity.Hierarchies.k3_sosOpt_one_eq`,
  `Cslib.Complexity.Hierarchies.k3_saOpt_two_eq_three`,
  `Cslib.Complexity.Hierarchies.k3_sosOpt_one_lt_saOpt_two`: exact values, integrality gaps, and
  strict separation `SoS_1 < SA_2` on the triangle CSP.
-/

public section

namespace Cslib.Complexity.Hierarchies

open Cslib.Logic.PL Finset MvPolynomial

/-! ### Local CSP evaluation and Max-CSP objective -/

section CSPObjective

variable {Rel V D : Type*}

/-- Restrict a local assignment on `S` to a subset `T ⊆ S`. -/
@[expose] def restrictLocal {S T : Finset V} (hTS : T ⊆ S) (α : S → D) : T → D :=
  fun i => α ⟨i.1, hTS i.2⟩

@[simp] theorem restrictLocal_rfl {S : Finset V} (α : S → D) :
    restrictLocal (Subset.refl S) α = α :=
  rfl

theorem restrictLocal_trans {U T S : Finset V} (hUT : U ⊆ T) (hTS : T ⊆ S) (α : S → D) :
    restrictLocal hUT (restrictLocal hTS α) = restrictLocal (hUT.trans hTS) α :=
  rfl

/-- Evaluate a constraint `c` on a local assignment `α : S → D` whose domain covers `c.scope`. -/
@[expose] def evalLocal [DecidableEq V] (sem : Rel → List D → Bool) (c : Constraint Rel V)
    {S : Finset V} (hS : c.scope.toFinset ⊆ S) (α : S → D) : Bool :=
  sem c.rel (c.scope.attach.map fun ⟨v, hv⟩ => α ⟨v, hS (List.mem_toFinset.2 hv)⟩)

/-- Local constraint evaluation on the restriction of a global assignment agrees with
`Constraint.eval`. -/
theorem evalLocal_restrict [DecidableEq V] (sem : Rel → List D → Bool) (c : Constraint Rel V)
    {S : Finset V} (hS : c.scope.toFinset ⊆ S) (σ : V → D) :
    evalLocal sem c hS (fun i => σ i.1) = c.eval sem σ := by
  unfold evalLocal Constraint.eval
  congr 1
  change c.scope.attach.map (fun x => σ x.1) = c.scope.map σ
  induction c.scope with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    congr 1

/-- Restricting a local assignment preserves `evalLocal`. -/
theorem evalLocal_restrictLocal [DecidableEq V] (sem : Rel → List D → Bool) (c : Constraint Rel V)
    {T S : Finset V} (hT : c.scope.toFinset ⊆ T) (hTS : T ⊆ S) (α : S → D) :
    evalLocal sem c hT (restrictLocal hTS α) = evalLocal sem c (hT.trans hTS) α :=
  rfl

/-- The number of constraints of `F` satisfied by `σ`, valued in a semiring `R`. -/
@[expose] def cspValue (R : Type*) [Semiring R] (sem : Rel → List D → Bool)
    (F : CSP Rel V) (σ : V → D) : R :=
  (F.map fun c => if c.eval sem σ then (1 : R) else 0).sum

theorem cspValue_nil (R : Type*) [Semiring R] (sem : Rel → List D → Bool) (σ : V → D) :
    cspValue R sem ([] : CSP Rel V) σ = 0 :=
  rfl

theorem cspValue_cons (R : Type*) [Semiring R] (sem : Rel → List D → Bool)
    (c : Constraint Rel V) (F : CSP Rel V) (σ : V → D) :
    cspValue R sem (c :: F) σ =
      (if c.eval sem σ then (1 : R) else 0) + cspValue R sem F σ :=
  rfl

theorem cspValue_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] (sem : Rel → List D → Bool) (F : CSP Rel V) (σ : V → D) :
    0 ≤ cspValue R sem F σ := by
  unfold cspValue
  exact List.sum_nonneg fun x hx => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp

theorem cspValue_le_length {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] (sem : Rel → List D → Bool) (F : CSP Rel V) (σ : V → D) :
    cspValue R sem F σ ≤ (F.length : R) := by
  induction F with
  | nil => simp [cspValue]
  | cons c F ih =>
    rw [cspValue_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (F.length : R)]
    refine add_le_add ?_ ih
    split_ifs <;> simp

/-- `cspValue R sem F σ` equals the number of constraints iff `σ` satisfies every constraint of
`F`. -/
theorem cspValue_eq_length_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (sem : Rel → List D → Bool) (F : CSP Rel V) (σ : V → D) :
    cspValue R sem F σ = (F.length : R) ↔ CSP.eval sem σ F = true := by
  induction F with
  | nil => simp [cspValue, CSP.eval]
  | cons c F ih =>
    rw [cspValue_cons, List.length_cons, Nat.cast_add, Nat.cast_one, CSP.eval, List.all_cons,
      Bool.and_eq_true]
    have hle := cspValue_le_length (R := R) sem F σ
    constructor
    · intro heq
      cases hc : c.eval sem σ
      · rw [hc] at heq
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at heq
        linarith [zero_lt_one (α := R)]
      · rw [hc] at heq
        simp only [↓reduceIte] at heq
        exact ⟨rfl, ih.1 (by linarith)⟩
    · rintro ⟨hc, hF⟩
      rw [hc, ih.2 hF]
      simp only [↓reduceIte]
      ring

private theorem cspValue_le_length_sub_one_of_eval_ne_true {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {sem : Rel → List D → Bool} {F : CSP Rel V} {σ : V → D}
    (hne : CSP.eval sem σ F ≠ true) :
    cspValue R sem F σ ≤ (F.length : R) - 1 := by
  induction F with
  | nil => exact absurd rfl hne
  | cons c F ih =>
    rw [cspValue_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases hc : c.eval sem σ
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      linarith [cspValue_le_length (R := R) sem F σ]
    · simp only [↓reduceIte]
      have hne' : CSP.eval sem σ F ≠ true := fun h => by
        apply hne
        simp only [CSP.eval, List.all_cons, hc] at h ⊢
        simpa only [Bool.true_and] using h
      linarith [ih hne']

/-- Every assignment satisfies at most `F.length - 1` constraints of an unsatisfiable CSP. -/
theorem cspValue_le_length_sub_one_of_not_satisfiable {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {sem : Rel → List D → Bool} {F : CSP Rel V}
    (hunsat : ¬ CSP.Satisfiable sem F) (σ : V → D) :
    cspValue R sem F σ ≤ (F.length : R) - 1 :=
  cspValue_le_length_sub_one_of_eval_ne_true fun h => hunsat ⟨σ, h⟩

end CSPObjective

/-! ### Finitely supported probability distributions -/

section Distributions

/-- A finitely supported probability distribution on `α` with weights in an ordered commutative
ring `R`. -/
structure FiniteDistribution (α R : Type*) [CommRing R] [LinearOrder R] where
  /-- The finite-support probability mass function. -/
  weight : α →₀ R
  /-- All probability weights are nonnegative. -/
  nonneg : ∀ a, 0 ≤ weight a
  /-- Total probability mass equals `1`. -/
  sum_eq_one : weight.sum (fun _ p => p) = 1

namespace FiniteDistribution

variable {α R : Type*} [CommRing R] [LinearOrder R]

/-- The expectation `∑ a, weight a * f a` of `f : α → R` under `ν`. -/
@[expose] def expect (ν : FiniteDistribution α R) (f : α → R) : R :=
  ν.weight.sum fun a p => p * f a

theorem expect_const (ν : FiniteDistribution α R) (c : R) :
    ν.expect (fun _ => c) = c := by
  change ∑ a ∈ ν.weight.support, ν.weight a * c = c
  rw [← Finset.sum_mul]
  have h1 : ∑ a ∈ ν.weight.support, ν.weight a = 1 := ν.sum_eq_one
  rw [h1, one_mul]

theorem expect_add (ν : FiniteDistribution α R) (f g : α → R) :
    ν.expect (fun a => f a + g a) = ν.expect f + ν.expect g := by
  change ∑ a ∈ ν.weight.support, ν.weight a * (f a + g a) =
    (∑ a ∈ ν.weight.support, ν.weight a * f a) + ∑ a ∈ ν.weight.support, ν.weight a * g a
  simp only [mul_add]
  exact Finset.sum_add_distrib

theorem expect_smul (ν : FiniteDistribution α R) (c : R) (f : α → R) :
    ν.expect (fun a => c * f a) = c * ν.expect f := by
  change ∑ a ∈ ν.weight.support, ν.weight a * (c * f a) =
    c * ∑ a ∈ ν.weight.support, ν.weight a * f a
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem expect_list_sum {ι : Type*} (ν : FiniteDistribution α R) (L : List ι) (f : ι → α → R) :
    ν.expect (fun a => (L.map fun i => f i a).sum) = (L.map fun i => ν.expect (f i)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ν.expect_const 0
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expect_add, ih]

theorem expect_nonneg [IsOrderedRing R] (ν : FiniteDistribution α R) {f : α → R}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ ν.expect f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (ν.nonneg a) (hf a)

theorem expect_le_of_forall_le [IsOrderedRing R] (ν : FiniteDistribution α R) {f : α → R} {B : R}
    (hB : ∀ a, f a ≤ B) : ν.expect f ≤ B := by
  have h1 : ∑ a ∈ ν.weight.support, ν.weight a = 1 := ν.sum_eq_one
  calc
    ν.expect f = ∑ a ∈ ν.weight.support, ν.weight a * f a := rfl
    _ ≤ ∑ a ∈ ν.weight.support, ν.weight a * B :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hB a) (ν.nonneg a)
    _ = (∑ a ∈ ν.weight.support, ν.weight a) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [h1, one_mul]

/-- The point-mass (Dirac) distribution concentrated at `a`. -/
noncomputable def pure [IsOrderedRing R] (a : α) : FiniteDistribution α R :=
  open scoped Classical in
  { weight := Finsupp.single a 1
    nonneg := fun x => by
      by_cases h : a = x
      · subst h
        simp only [Finsupp.single_eq_same]
        exact zero_le_one
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    sum_eq_one := Finsupp.sum_single_index rfl }

@[simp] theorem expect_pure [IsOrderedRing R] (a : α) (f : α → R) :
    (pure (R := R) a).expect f = f a := by
  unfold expect pure
  rw [Finsupp.sum_single_index (zero_mul (f a)), one_mul]

/-- Convert a probability mass function `PMF α` on a finite type `α` into a real-valued
`FiniteDistribution α ℝ`. -/
noncomputable def ofPMF [Fintype α] (μ : PMF α) : FiniteDistribution α ℝ where
  weight := Finsupp.onFinset Finset.univ (fun a => (μ a).toReal) (fun _ _ => Finset.mem_univ _)
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.onFinset_apply]
    have hfin : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ => μ.apply_ne_top a
    have htsum : ∑ a : α, μ a = ∑' a : α, μ a :=
      (tsum_eq_sum (s := Finset.univ) fun a h => (h (Finset.mem_univ a)).elim).symm
    rw [← ENNReal.toReal_sum hfin, htsum, μ.tsum_coe, ENNReal.toReal_one]

theorem expect_ofPMF [Fintype α] (μ : PMF α) (f : α → ℝ) :
    (ofPMF μ).expect f = ∑ a : α, (μ a).toReal * f a := by
  unfold expect ofPMF
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [Finsupp.onFinset_apply]

end FiniteDistribution

end Distributions

/-! ### Level-`r` Sherali–Adams local-distribution LP relaxation -/

section SheraliAdams

variable {V D R : Type*} [DecidableEq V] [Fintype D] [DecidableEq D]
  [CommRing R] [LinearOrder R]

/-- A **level-`r` Sherali–Adams local-distribution LP relaxation** on variables `V` over finite
domain `D` with probabilities in `R`: for every subset `S` of at most `r` variables, a
probability distribution `prob S hS : (S → D) → R` satisfying marginal consistency across all
subsets `T ⊆ S`. -/
structure SheraliAdams (V D R : Type*) [DecidableEq V] [Fintype D] [DecidableEq D]
    [CommRing R] [LinearOrder R] (r : ℕ) where
  /-- The local probability mass assigned to `α : S → D` for `#S ≤ r`. -/
  prob : ∀ (S : Finset V), S.card ≤ r → (S → D) → R
  /-- Every local probability is nonnegative. -/
  nonneg : ∀ (S : Finset V) (hS : S.card ≤ r) (α : S → D), 0 ≤ prob S hS α
  /-- Local probabilities on each `S` sum to `1`. -/
  sum_eq_one : ∀ (S : Finset V) (hS : S.card ≤ r), ∑ α : S → D, prob S hS α = 1
  /-- Marginal consistency: for `T ⊆ S` with `#S ≤ r`, marginalizing `prob S hS` onto `T`
  recovers `prob T`. -/
  marginal_eq : ∀ {T S : Finset V} (hTS : T ⊆ S) (hS : S.card ≤ r) (β : T → D),
    ∑ α ∈ Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β),
      prob S hS α = prob T ((Finset.card_le_card hTS).trans hS) β

namespace SheraliAdams

variable {r r' : ℕ}

/-- Every local probability is at most `1`. -/
theorem prob_le_one [IsOrderedRing R] (μ : SheraliAdams V D R r)
    (S : Finset V) (hS : S.card ≤ r) (α : S → D) :
    μ.prob S hS α ≤ 1 := by
  rw [← μ.sum_eq_one S hS]
  exact Finset.single_le_sum (f := μ.prob S hS) (fun β _ => μ.nonneg S hS β) (Finset.mem_univ α)

/-- The empty scope always has local probability `1` on the unique empty assignment. -/
@[simp] theorem prob_empty (μ : SheraliAdams V D R r) (α : (∅ : Finset V) → D) :
    μ.prob ∅ (Nat.zero_le r) α = 1 := by
  have h := μ.sum_eq_one ∅ (Nat.zero_le r)
  have hsub : Subsingleton ((∅ : Finset V) → D) :=
    ⟨fun _ _ => funext fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  rw [Finset.sum_eq_single α
    (fun β _ hne => absurd (Subsingleton.elim β α) hne)
    (fun hmem => (hmem (Finset.mem_univ α)).elim)] at h
  exact h

/-- **Sherali–Adams level monotonicity**: restricting a level-`r'` solution to level `r ≤ r'`. -/
def restrictLevel (μ : SheraliAdams V D R r') (h : r ≤ r') : SheraliAdams V D R r where
  prob S hS := μ.prob S (hS.trans h)
  nonneg S hS := μ.nonneg S (hS.trans h)
  sum_eq_one S hS := μ.sum_eq_one S (hS.trans h)
  marginal_eq hTS hS β := μ.marginal_eq hTS (hS.trans h) β

@[simp] theorem restrictLevel_prob (μ : SheraliAdams V D R r') (h : r ≤ r')
    (S : Finset V) (hS : S.card ≤ r) (α : S → D) :
    (μ.restrictLevel h).prob S hS α = μ.prob S (hS.trans h) α := by
  simp [restrictLevel]

/-- Local satisfaction probability of a single constraint `c` under a Sherali–Adams solution. -/
def constraintProb {Rel : Type*} (μ : SheraliAdams V D R r) (sem : Rel → List D → Bool)
    (c : Constraint Rel V) (hc : c.scope.toFinset.card ≤ r) : R :=
  ∑ α : c.scope.toFinset → D,
    if evalLocal sem c Subset.rfl α then μ.prob c.scope.toFinset hc α else 0

theorem constraintProb_nonneg [IsOrderedRing R] {Rel : Type*} (μ : SheraliAdams V D R r)
    (sem : Rel → List D → Bool) (c : Constraint Rel V) (hc : c.scope.toFinset.card ≤ r) :
    0 ≤ μ.constraintProb sem c hc :=
  Finset.sum_nonneg fun α _ => by
    split_ifs
    · exact μ.nonneg _ hc α
    · exact le_rfl

theorem constraintProb_le_one [IsOrderedRing R] {Rel : Type*} (μ : SheraliAdams V D R r)
    (sem : Rel → List D → Bool) (c : Constraint Rel V) (hc : c.scope.toFinset.card ≤ r) :
    μ.constraintProb sem c hc ≤ 1 := by
  rw [constraintProb, ← μ.sum_eq_one c.scope.toFinset hc]
  exact Finset.sum_le_sum fun α _ => by
    split_ifs
    · exact le_rfl
    · exact μ.nonneg _ hc α

/-- A constraint has local satisfaction probability `1` iff every violating local assignment has
probability `0`. -/
theorem constraintProb_eq_one_iff [IsOrderedRing R] {Rel : Type*} (μ : SheraliAdams V D R r)
    (sem : Rel → List D → Bool) (c : Constraint Rel V) (hc : c.scope.toFinset.card ≤ r) :
    μ.constraintProb sem c hc = 1 ↔
      ∀ α : c.scope.toFinset → D, evalLocal sem c Subset.rfl α = false →
        μ.prob c.scope.toFinset hc α = 0 := by
  have hsplit :
      μ.constraintProb sem c hc +
        ∑ α : c.scope.toFinset → D,
          (if evalLocal sem c Subset.rfl α = false then
            μ.prob c.scope.toFinset hc α else 0) = 1 := by
    rw [constraintProb, ← Finset.sum_add_distrib, ← μ.sum_eq_one c.scope.toFinset hc]
    exact Finset.sum_congr rfl fun α _ => by
      cases evalLocal sem c Subset.rfl α <;> simp
  constructor
  · intro h1 α hα
    have hzero :
        ∑ β : c.scope.toFinset → D,
          (if evalLocal sem c Subset.rfl β = false then
            μ.prob c.scope.toFinset hc β else 0) = 0 := by
      rw [h1] at hsplit
      exact add_left_cancel (hsplit.trans (add_zero (1 : R)).symm)
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => by
      split_ifs
      · exact μ.nonneg _ hc β
      · exact le_rfl)).1 hzero α (Finset.mem_univ α)
    simpa [hα] using hmem
  · intro h0
    have hzero :
        ∑ β : c.scope.toFinset → D,
          (if evalLocal sem c Subset.rfl β = false then μ.prob c.scope.toFinset hc β else 0) = 0 :=
      Finset.sum_eq_zero fun β _ => by
        split_ifs with hβ
        · exact h0 β hβ
        · rfl
    rw [hzero, add_zero] at hsplit
    exact hsplit

/-- A Sherali–Adams solution **satisfies** a CSP `F` when every constraint of `F` has local
satisfaction probability `1`. -/
def Satisfies {Rel : Type*} (μ : SheraliAdams V D R r) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) : Prop :=
  ∀ c (hc : c ∈ F), μ.constraintProb sem c (hF c hc) = 1

/-- The Sherali–Adams relaxation objective value on a CSP instance `F`. -/
def cspValue {Rel : Type*} (μ : SheraliAdams V D R r) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) : R :=
  (F.attach.map fun c => μ.constraintProb sem c.1 (hF c.1 c.2)).sum

theorem cspValue_nonneg [IsOrderedRing R] {Rel : Type*} (μ : SheraliAdams V D R r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    0 ≤ μ.cspValue sem F hF := by
  unfold cspValue
  exact List.sum_nonneg fun x hx => by
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.1 hx
    exact μ.constraintProb_nonneg sem c (hF c hc)

theorem cspValue_le_length [IsOrderedRing R] {Rel : Type*} (μ : SheraliAdams V D R r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    μ.cspValue sem F hF ≤ (F.length : R) := by
  unfold cspValue
  have hlen : (F.length : R) = (F.attach.map fun _ => (1 : R)).sum := by simp
  rw [hlen]
  exact List.sum_le_sum fun c _ => μ.constraintProb_le_one sem c.1 (hF c.1 c.2)

theorem cspValue_eq_length_iff [IsOrderedRing R] {Rel : Type*} (μ : SheraliAdams V D R r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    μ.cspValue sem F hF = (F.length : R) ↔ μ.Satisfies sem F hF := by
  unfold cspValue Satisfies
  induction F with
  | nil => simp
  | cons c F ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    have hc_le : μ.constraintProb sem c (hF c List.mem_cons_self) ≤ 1 :=
      μ.constraintProb_le_one sem c (hF c List.mem_cons_self)
    have hF_le :
        (F.attach.map fun x => μ.constraintProb sem x.1 (hF x.1 (List.mem_cons_of_mem c x.2))).sum ≤
          (F.length : R) :=
      μ.cspValue_le_length sem F (fun c' hc' => hF c' (List.mem_cons_of_mem c hc'))
    constructor
    · intro heq c' hc'
      have hsub1 : 0 ≤ (1 : R) - μ.constraintProb sem c (hF c List.mem_cons_self) :=
        sub_nonneg.2 hc_le
      have hsub2 : 0 ≤ (F.length : R) -
          (F.attach.map fun x =>
            μ.constraintProb sem x.1 (hF x.1 (List.mem_cons_of_mem c x.2))).sum :=
        sub_nonneg.2 hF_le
      have hsum0 :
          ((1 : R) - μ.constraintProb sem c (hF c List.mem_cons_self)) +
          ((F.length : R) - (F.attach.map fun x =>
            μ.constraintProb sem x.1 (hF x.1 (List.mem_cons_of_mem c x.2))).sum) = 0 := by
        have h' :
            (1 - μ.constraintProb sem c (hF c List.mem_cons_self)) +
            ((F.length : R) - (F.attach.map fun x =>
              μ.constraintProb sem x.1 (hF x.1 (List.mem_cons_of_mem c x.2))).sum) =
            ((F.length : R) + 1) - (μ.constraintProb sem c (hF c List.mem_cons_self) +
              (F.attach.map fun x =>
                μ.constraintProb sem x.1 (hF x.1 (List.mem_cons_of_mem c x.2))).sum) := by ring
        rw [h', heq, sub_self]
      have hboth := (add_eq_zero_iff_of_nonneg hsub1 hsub2).1 hsum0
      have hc1 : μ.constraintProb sem c (hF c List.mem_cons_self) = 1 :=
        (sub_eq_zero.1 hboth.1).symm
      have hF1 :
          (F.attach.map fun x =>
            μ.constraintProb sem x.1 (hF x.1 (List.mem_cons_of_mem c x.2))).sum =
              (F.length : R) :=
        (sub_eq_zero.1 hboth.2).symm
      rcases List.mem_cons.1 hc' with rfl | hmem
      · exact hc1
      · exact (ih (fun c'' hc'' => hF c'' (List.mem_cons_of_mem c hc''))).1 hF1 c' hmem
    · intro hsat
      have hc1 := hsat c List.mem_cons_self
      have hF1 := (ih (fun c'' hc'' => hF c'' (List.mem_cons_of_mem c hc''))).2
        (fun c'' hc'' => hsat c'' (List.mem_cons_of_mem c hc''))
      rw [hc1, hF1, add_comm]

theorem restrictLevel_cspValue {Rel : Type*} (μ : SheraliAdams V D R r') (h : r ≤ r')
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    (μ.restrictLevel h).cspValue sem F hF =
      μ.cspValue sem F (fun c hc => (hF c hc).trans h) := by
  simp [cspValue, constraintProb, restrictLevel]

/-! #### Soundness of Sherali–Adams -/

/-- Marginalizing any global finite distribution `ν` on `V → D` yields a valid level-`r`
Sherali–Adams local-distribution solution. -/
noncomputable def ofDistribution [IsOrderedRing R] (ν : FiniteDistribution (V → D) R) (r : ℕ) :
    SheraliAdams V D R r where
  prob S _ α := ν.weight.sum fun σ p => if (fun i : S => σ i.1) = α then p else 0
  nonneg S _ α :=
    Finset.sum_nonneg fun σ _ => by
      dsimp only
      split_ifs
      · exact ν.nonneg σ
      · exact le_rfl
  sum_eq_one S _ := by
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    calc
      ∑ σ ∈ ν.weight.support, ∑ α : S → D,
          (if (fun i : S => σ i.1) = α then ν.weight σ else 0)
        = ∑ σ ∈ ν.weight.support, ν.weight σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = 1 := ν.sum_eq_one
  marginal_eq {T S} hTS _ β := by
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hβ : (fun i : T => σ i.1) = β
    · simp only [hβ, ↓reduceIte]
      have hmem : (fun i : S => σ i.1) ∈
          Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hβ
      simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
    · simp only [hβ, ↓reduceIte]
      have hnot : (fun i : S => σ i.1) ∉
          Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hβ
      simp only [Finset.sum_ite_eq, hnot, ↓reduceIte]

/-- **Soundness of Sherali–Adams for a single constraint**: the local satisfaction probability of
`c` under `ofDistribution ν r` equals the true probability under `ν` that `c` is satisfied. -/
theorem ofDistribution_constraintProb [IsOrderedRing R] {Rel : Type*}
    (ν : FiniteDistribution (V → D) R) (sem : Rel → List D → Bool)
    (c : Constraint Rel V) (hc : c.scope.toFinset.card ≤ r) :
    (ofDistribution ν r).constraintProb sem c hc =
      ν.expect fun σ => if c.eval sem σ then 1 else 0 := by
  unfold constraintProb ofDistribution FiniteDistribution.expect
  simp only [Finsupp.sum]
  calc
    ∑ α : c.scope.toFinset → D,
        (if evalLocal sem c Subset.rfl α then
          ∑ σ ∈ ν.weight.support, if (fun i : c.scope.toFinset => σ i.1) = α then ν.weight σ else 0
        else 0)
      = ∑ α : c.scope.toFinset → D, ∑ σ ∈ ν.weight.support,
          if evalLocal sem c Subset.rfl α then
            (if (fun i : c.scope.toFinset => σ i.1) = α then ν.weight σ else 0)
          else 0 :=
        Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
    _ = ∑ σ ∈ ν.weight.support, ∑ α : c.scope.toFinset → D,
          if evalLocal sem c Subset.rfl α then
            (if (fun i : c.scope.toFinset => σ i.1) = α then ν.weight σ else 0)
          else 0 := Finset.sum_comm
    _ = ∑ σ ∈ ν.weight.support, ν.weight σ * (if c.eval sem σ then 1 else 0) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hstep :
            (∑ α : c.scope.toFinset → D,
              if evalLocal sem c Subset.rfl α then
                (if (fun i : c.scope.toFinset => σ i.1) = α then ν.weight σ else 0)
              else 0) =
            if evalLocal sem c Subset.rfl (fun i : c.scope.toFinset => σ i.1) then ν.weight σ
            else 0 := by
          rw [Finset.sum_eq_single (fun i : c.scope.toFinset => σ i.1)]
          · simp
          · intro α _ hne
            have hne' : (fun i : c.scope.toFinset => σ i.1) ≠ α := Ne.symm hne
            simp [hne']
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hstep, evalLocal_restrict]
        split_ifs <;> simp

/-- **Soundness of Sherali–Adams for CSPs**: the relaxation objective of `ofDistribution ν r`
equals the expected number of satisfied constraints under `ν`. -/
theorem ofDistribution_cspValue [IsOrderedRing R] {Rel : Type*} (ν : FiniteDistribution (V → D) R)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    (ofDistribution ν r).cspValue sem F hF = ν.expect (Hierarchies.cspValue R sem F) := by
  unfold cspValue Hierarchies.cspValue
  rw [FiniteDistribution.expect_list_sum]
  induction F with
  | nil => simp
  | cons c F ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
    rw [ofDistribution_constraintProb, ih (fun c' hc' => hF c' (List.mem_cons_of_mem c hc'))]

/-- Every deterministic assignment `σ : V → D` defines a valid level-`r` Sherali–Adams solution. -/
noncomputable def ofAssignment [IsOrderedRing R] (σ : V → D) (r : ℕ) : SheraliAdams V D R r :=
  ofDistribution (FiniteDistribution.pure σ) r

theorem ofAssignment_cspValue [IsOrderedRing R] {Rel : Type*} (σ : V → D)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    (ofAssignment (R := R) σ r).cspValue sem F hF = Hierarchies.cspValue R sem F σ := by
  rw [ofAssignment, ofDistribution_cspValue, FiniteDistribution.expect_pure]

theorem ofAssignment_satisfies [IsStrictOrderedRing R] {Rel : Type*} {σ : V → D}
    {sem : Rel → List D → Bool} {F : CSP Rel V} (hσ : CSP.eval sem σ F = true)
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    (ofAssignment (R := R) σ r).Satisfies sem F hF := by
  rw [← cspValue_eq_length_iff, ofAssignment_cspValue, Hierarchies.cspValue_eq_length_iff]
  exact hσ

/-- Soundness for Mathlib's `PMF` over `ℝ` on a finite variable type. -/
noncomputable def ofPMF [Fintype V] (μ : PMF (V → D)) (r : ℕ) : SheraliAdams V D ℝ r :=
  ofDistribution (FiniteDistribution.ofPMF μ) r

theorem ofPMF_cspValue [Fintype V] {Rel : Type*} (μ : PMF (V → D))
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    (ofPMF μ r).cspValue sem F hF = ∑ σ : V → D, (μ σ).toReal * Hierarchies.cspValue ℝ sem F σ := by
  rw [ofPMF, ofDistribution_cspValue, FiniteDistribution.expect_ofPMF]

/-! #### Exactness (completeness) of Sherali–Adams at level `r ≥ |V|` -/

/-- When `r ≥ Fintype.card V`, the top-level local distribution `μ.prob Finset.univ` defines a
true global `FiniteDistribution (V → D) R`. -/
noncomputable def toGlobalDistribution [Fintype V] (μ : SheraliAdams V D R r)
    (hr : Fintype.card V ≤ r) : FiniteDistribution (V → D) R where
  weight := Finsupp.onFinset Finset.univ
    (fun σ => μ.prob Finset.univ (by simpa using hr) (fun i => σ i.1))
    (fun _ _ => Finset.mem_univ _)
  nonneg σ := by
    simp only [Finsupp.onFinset_apply]
    exact μ.nonneg Finset.univ _ _
  sum_eq_one := by
    have huniv : (Finset.univ : Finset V).card ≤ r := by simpa using hr
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.onFinset_apply]
    let e : (V → D) ≃ (↥(Finset.univ : Finset V) → D) :=
      { toFun := fun σ i => σ i.1
        invFun := fun α v => α ⟨v, Finset.mem_univ v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum : (∑ σ : V → D, μ.prob Finset.univ huniv (e σ)) =
        ∑ α : ↥(Finset.univ : Finset V) → D, μ.prob Finset.univ huniv α :=
      Fintype.sum_equiv e (fun σ => μ.prob Finset.univ huniv (e σ))
        (fun α => μ.prob Finset.univ huniv α) (fun _ => rfl)
    exact hsum.trans (μ.sum_eq_one Finset.univ huniv)

/-- At level `r ≥ Fintype.card V`, every Sherali–Adams solution is the marginal family of its
top-level global distribution. -/
theorem ofDistribution_toGlobalDistribution_prob [Fintype V] [IsOrderedRing R]
    (μ : SheraliAdams V D R r) (hr : Fintype.card V ≤ r) (S : Finset V) (hS : S.card ≤ r)
    (α : S → D) :
    (ofDistribution (μ.toGlobalDistribution hr) r).prob S hS α = μ.prob S hS α := by
  have huniv : (Finset.univ : Finset V).card ≤ r := by simpa using hr
  unfold ofDistribution toGlobalDistribution
  dsimp only
  rw [Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> rfl)]
  simp only [Finsupp.onFinset_apply]
  let e : (V → D) ≃ (↥(Finset.univ : Finset V) → D) :=
    { toFun := fun σ i => σ i.1
      invFun := fun β v => β ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 :
      (∑ σ : V → D, if (fun i : S => σ i.1) = α then
          μ.prob Finset.univ huniv (e σ) else 0) =
      ∑ β : ↥(Finset.univ : Finset V) → D,
        if restrictLocal (Finset.subset_univ S) β = α then
          μ.prob Finset.univ huniv β else 0 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  change (∑ σ : V → D, if (fun i : S => σ i.1) = α then
      μ.prob Finset.univ huniv (e σ) else 0) = μ.prob S hS α
  rw [h1, ← Finset.sum_filter]
  exact μ.marginal_eq (Finset.subset_univ S) huniv α

/-- **Exactness of level-`n` Sherali–Adams**: for `Fintype.card V ≤ r`, the Sherali–Adams
objective value equals the expectation of `cspValue` under the top-level global distribution. -/
theorem cspValue_eq_expect_toGlobalDistribution [Fintype V] [IsOrderedRing R] {Rel : Type*}
    (μ : SheraliAdams V D R r) (hr : Fintype.card V ≤ r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    μ.cspValue sem F hF = (μ.toGlobalDistribution hr).expect (Hierarchies.cspValue R sem F) := by
  rw [← ofDistribution_cspValue (μ.toGlobalDistribution hr) sem F hF]
  unfold cspValue constraintProb
  congr 1
  refine List.map_congr_left fun ⟨c, hc⟩ _ => Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · exact (ofDistribution_toGlobalDistribution_prob μ hr c.scope.toFinset (hF c hc) α).symm
  · rfl

/-- If `Fintype.card V ≤ r` and `D` is nonempty, every level-`r` Sherali–Adams solution has
objective value bounded above by some deterministic assignment. -/
theorem exists_assignment_cspValue_ge_of_card_le [Fintype V] [Nonempty D] [IsOrderedRing R]
    {Rel : Type*} (μ : SheraliAdams V D R r) (hr : Fintype.card V ≤ r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    ∃ σ : V → D, μ.cspValue sem F hF ≤ Hierarchies.cspValue R sem F σ := by
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V → D))
    (Hierarchies.cspValue R sem F) Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  rw [μ.cspValue_eq_expect_toGlobalDistribution hr sem F hF]
  exact (μ.toGlobalDistribution hr).expect_le_of_forall_le fun τ => hmax τ (Finset.mem_univ τ)

/-- **Completeness of level-`n` Sherali–Adams for satisfiability**: if `Fintype.card V ≤ r` and
`D` is nonempty, any level-`r` Sherali–Adams solution satisfying `F` implies `F` is satisfiable. -/
theorem satisfiable_of_satisfies_of_card_le [Fintype V] [Nonempty D] [IsStrictOrderedRing R]
    {Rel : Type*} (μ : SheraliAdams V D R r) (hr : Fintype.card V ≤ r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r)
    (hsat : μ.Satisfies sem F hF) :
    CSP.Satisfiable sem F := by
  obtain ⟨σ, hσ⟩ := μ.exists_assignment_cspValue_ge_of_card_le hr sem F hF
  rw [(μ.cspValue_eq_length_iff sem F hF).2 hsat] at hσ
  have hle := Hierarchies.cspValue_le_length (R := R) sem F σ
  exact ⟨σ, (Hierarchies.cspValue_eq_length_iff sem F σ).1 (le_antisymm hle hσ)⟩

end SheraliAdams

end SheraliAdams

/-! ### One-hot polynomial encoding and degree-`2d` Sum-of-Squares (Lasserre) relaxations -/

section OneHotEncoding

variable {V D R : Type*} [CommRing R]

/-- The `0/1` one-hot indicator vector of an assignment `σ : V → D` in `R`. -/
@[expose] def oneHotPoint [DecidableEq D] (σ : V → D) : V × D → R :=
  fun p => if σ p.1 = p.2 then 1 else 0

/-- Boolean idempotence axiom `X (v, a) ^ 2 - X (v, a)` for one-hot encoding. -/
@[expose] noncomputable def oneHotBoolAxiom (v : V) (a : D) : MvPolynomial (V × D) R :=
  X (v, a) ^ 2 - X (v, a)

/-- Mutual exclusion axiom `X (v, a) * X (v, b)` for `a ≠ b`. -/
@[expose] noncomputable def oneHotExclAxiom (v : V) (a b : D) : MvPolynomial (V × D) R :=
  X (v, a) * X (v, b)

/-- The polynomial `∑ a : D, X (v, a)`. -/
@[expose] noncomputable def oneHotSum [Fintype D] (v : V) : MvPolynomial (V × D) R :=
  ∑ a : D, X (v, a)

/-- Completeness (partition-of-unity) axiom `(∑ a : D, X (v, a)) - 1`. -/
@[expose] noncomputable def oneHotSumAxiom [Fintype D] (v : V) : MvPolynomial (V × D) R :=
  oneHotSum v - 1

@[simp] theorem eval_oneHotBoolAxiom [DecidableEq D] (σ : V → D) (v : V) (a : D) :
    eval (oneHotPoint (R := R) σ) (oneHotBoolAxiom v a) = 0 := by
  simp only [oneHotBoolAxiom, oneHotPoint, map_sub, map_pow, eval_X]
  split_ifs <;> ring

@[simp] theorem eval_oneHotExclAxiom [DecidableEq D] (σ : V → D) (v : V) {a b : D} (hab : a ≠ b) :
    eval (oneHotPoint (R := R) σ) (oneHotExclAxiom v a b) = 0 := by
  simp only [oneHotExclAxiom, oneHotPoint, map_mul, eval_X]
  split_ifs with h1 h2
  · exact (hab (h1.symm.trans h2)).elim
  · simp
  · simp
  · simp

@[simp] theorem eval_oneHotSumAxiom [Fintype D] [DecidableEq D] (σ : V → D) (v : V) :
    eval (oneHotPoint (R := R) σ) (oneHotSumAxiom v) = 0 := by
  simp only [oneHotSumAxiom, oneHotSum, oneHotPoint, map_sub, map_sum, map_one, eval_X,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]

theorem totalDegree_oneHotBoolAxiom_le (v : V) (a : D) :
    (oneHotBoolAxiom (R := R) v a).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by
      have hX : (X (v, a) : MvPolynomial (V × D) R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      omega)
  · exact (totalDegree_monomial_le _ _).trans (by simp)

theorem totalDegree_oneHotSum_le [Fintype D] (v : V) :
    (oneHotSum (D := D) (R := R) v).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun a _ => ?_
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem totalDegree_oneHotSumAxiom_le [Fintype D] (v : V) :
    (oneHotSumAxiom (D := D) (R := R) v).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_oneHotSum_le (D := D) v) ?_)
  rw [totalDegree_one]
  exact Nat.zero_le 1

/-- The explicit list of one-hot domain axioms on a finite variable type `V`, matching the format
of `Cslib.Logic.PL.SOS.PseudoExpectation`. -/
noncomputable def oneHotAxioms (V D R : Type*) [Fintype V] [Fintype D] [DecidableEq D]
    [CommRing R] : List (MvPolynomial (V × D) R) :=
  (Finset.univ.toList.flatMap fun v : V =>
    Finset.univ.toList.map fun a : D => oneHotBoolAxiom v a) ++
  (Finset.univ.toList.flatMap fun v : V =>
    (Finset.univ.toList.flatMap fun a : D =>
      (Finset.univ.toList.filter fun b : D => a ≠ b).map fun b => oneHotExclAxiom v a b)) ++
  (Finset.univ.toList.map fun v : V => oneHotSumAxiom v)

theorem mem_oneHotAxioms [Fintype V] [Fintype D] [DecidableEq D] {f : MvPolynomial (V × D) R} :
    f ∈ oneHotAxioms V D R ↔
      (∃ v a, oneHotBoolAxiom v a = f) ∨
      (∃ v a b, a ≠ b ∧ oneHotExclAxiom v a b = f) ∨
      (∃ v, oneHotSumAxiom v = f) := by
  simp only [oneHotAxioms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq, or_assoc]

/-- The **local indicator polynomial** `∏_{i ∈ S} X (i, α i)` of a partial assignment `α : S → D`.
-/
@[expose] noncomputable def localIndicator (S : Finset V) (α : S → D) : MvPolynomial (V × D) R :=
  ∏ i ∈ S.attach, X (i.1, α i)

@[simp] theorem localIndicator_empty (α : (∅ : Finset V) → D) :
    localIndicator (R := R) ∅ α = 1 := by
  simp [localIndicator]

theorem eval_localIndicator [DecidableEq D] (S : Finset V) (α : S → D) (σ : V → D) :
    eval (oneHotPoint (R := R) σ) (localIndicator S α) =
      if (fun i : S => σ i.1) = α then 1 else 0 := by
  classical
  unfold localIndicator oneHotPoint
  rw [map_prod]
  simp only [eval_X]
  by_cases h : (fun i : S => σ i.1) = α
  · simp only [h, ↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by
      have hi : σ i.1 = α i := congrFun h i
      simp [hi]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_attach S i) (by simp [hi])

theorem totalDegree_localIndicator_le (S : Finset V) (α : S → D) :
    (localIndicator (R := R) S α).totalDegree ≤ S.card := by
  unfold localIndicator
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ S.attach, (X (i.1, α i) : MvPolynomial (V × D) R).totalDegree
      ≤ ∑ _i ∈ S.attach, 1 := Finset.sum_le_sum fun i _ =>
        (totalDegree_monomial_le _ _).trans (by simp)
    _ = S.card := by simp

/-- Pure polynomial identity: summing `localIndicator S α` over all extensions `α : S → D` of
`β : T → D` factors as `localIndicator T β * ∏_{v ∈ S \ T} (∑ a : D, X (v, a))`. -/
theorem sum_localIndicator_filter [DecidableEq V] [Fintype D] [DecidableEq D]
    {T S : Finset V} (hTS : T ⊆ S) (β : T → D) :
    ∑ α ∈ Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β),
      localIndicator (R := R) S α =
      localIndicator T β * ∏ v ∈ S \ T, oneHotSum v := by
  let ext : ((S \ T : Finset V) → D) → (S → D) := fun γ i =>
    if hi : i.1 ∈ T then β ⟨i.1, hi⟩ else γ ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, hi⟩⟩
  have hbij :
      ∑ α ∈ Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β),
        localIndicator (R := R) S α =
      ∑ γ : (S \ T : Finset V) → D, localIndicator S (ext γ) := by
    symm
    refine Finset.sum_nbij ext ?_ ?_ ?_ (fun _ _ => rfl)
    · intro γ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      simp only [restrictLocal, ext, i.2, ↓reduceDIte]
    · intro γ₁ _ γ₂ _ h
      funext j
      have hj : j.1 ∈ S ∧ j.1 ∉ T := Finset.mem_sdiff.1 j.2
      have hval := congrFun h ⟨j.1, hj.1⟩
      simpa [ext, hj.2] using hval
    · intro α hα
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      refine ⟨fun j => α ⟨j.1, (Finset.mem_sdiff.1 j.2).1⟩,
        Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      funext i
      dsimp only [ext]
      split_ifs with hi
      · exact (congrFun hα ⟨i.1, hi⟩).symm
      · rfl
  rw [hbij]
  have hsplit (γ : (S \ T : Finset V) → D) :
      localIndicator (R := R) S (ext γ) =
        localIndicator T β * ∏ j ∈ (S \ T).attach, X (j.1, γ j) := by
    unfold localIndicator
    have hTprod :
        ∏ i ∈ S.attach.filter (fun i => i.1 ∈ T), X (i.1, ext γ i) =
          ∏ i ∈ T.attach, (X (i.1, β i) : MvPolynomial (V × D) R) := by
      refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_attach T ⟨i.1, (Finset.mem_filter.1 hi).2⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro i _
        refine ⟨⟨i.1, hTS i.2⟩, ?_, by ext; rfl⟩
        simp [i.2]
      · intro i hi
        have hmem : i.1 ∈ T := (Finset.mem_filter.1 hi).2
        simp [ext, hmem]
    have hSTprod :
        ∏ i ∈ S.attach.filter (fun i => i.1 ∉ T), X (i.1, ext γ i) =
          ∏ j ∈ (S \ T).attach, (X (j.1, γ j) : MvPolynomial (V × D) R) := by
      refine Finset.prod_bij
        (fun i hi => ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, (Finset.mem_filter.1 hi).2⟩⟩) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_attach (S \ T) _
      · intro i₁ _ i₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro j _
        have hj := Finset.mem_sdiff.1 j.2
        refine ⟨⟨j.1, hj.1⟩, ?_, by ext; rfl⟩
        simp [hj.2]
      · intro i hi
        have hnot : i.1 ∉ T := (Finset.mem_filter.1 hi).2
        simp [ext, hnot]
    rw [← Finset.prod_filter_mul_prod_filter_not S.attach (fun i => i.1 ∈ T), hTprod, hSTprod]
  simp_rw [hsplit, ← Finset.mul_sum]
  congr 1
  unfold oneHotSum
  rw [← Finset.prod_attach (s := S \ T)
    (f := fun v => ∑ a : D, (X (v, a) : MvPolynomial (V × D) R))]
  exact (Fintype.prod_sum (fun (j : {x // x ∈ S \ T}) (a : D) =>
    (X (j.1, a) : MvPolynomial (V × D) R))).symm

/-- The one-hot indicator polynomial of a single constraint `c`. -/
@[expose] noncomputable def constraintPoly [DecidableEq V] [Fintype D] {Rel : Type*}
    (sem : Rel → List D → Bool) (c : Constraint Rel V) : MvPolynomial (V × D) R :=
  ∑ α : c.scope.toFinset → D,
    if evalLocal sem c Subset.rfl α then localIndicator c.scope.toFinset α else 0

theorem eval_constraintPoly [DecidableEq V] [Fintype D] [DecidableEq D] {Rel : Type*}
    (sem : Rel → List D → Bool) (c : Constraint Rel V) (σ : V → D) :
    eval (oneHotPoint (R := R) σ) (constraintPoly sem c) =
      if c.eval sem σ then 1 else 0 := by
  unfold constraintPoly
  rw [map_sum]
  rw [Finset.sum_eq_single (fun i : c.scope.toFinset => σ i.1)]
  · rw [evalLocal_restrict]
    by_cases h : c.eval sem σ = true
    · simp [h, eval_localIndicator]
    · simp [h]
  · intro α _ hne
    split_ifs
    · rw [eval_localIndicator]
      simp [Ne.symm hne]
    · rw [map_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

theorem totalDegree_constraintPoly_le [DecidableEq V] [Fintype D] {Rel : Type*}
    (sem : Rel → List D → Bool) (c : Constraint Rel V) :
    (constraintPoly (R := R) sem c).totalDegree ≤ c.scope.toFinset.card := by
  refine totalDegree_finsetSum_le fun α _ => ?_
  split_ifs
  · exact totalDegree_localIndicator_le _ _
  · simp

/-- The one-hot objective polynomial of a CSP instance `F`. -/
@[expose] noncomputable def cspPoly [DecidableEq V] [Fintype D] {Rel : Type*}
    (sem : Rel → List D → Bool) (F : CSP Rel V) : MvPolynomial (V × D) R :=
  (F.map (constraintPoly sem)).sum

theorem eval_cspPoly [DecidableEq V] [Fintype D] [DecidableEq D] {Rel : Type*}
    (sem : Rel → List D → Bool) (F : CSP Rel V) (σ : V → D) :
    eval (oneHotPoint (R := R) σ) (cspPoly sem F) = cspValue R sem F σ := by
  unfold cspPoly cspValue
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => eval_constraintPoly sem c σ

end OneHotEncoding

section SoS

variable {V D R : Type*} [Fintype D] [DecidableEq D] [CommRing R] [LinearOrder R]

/-- A **degree-`2d` Sum-of-Squares (Lasserre) pseudo-expectation** for CSPs on variables `V` over
finite domain `D` with values in `R`: an `R`-linear functional `Ẽ` satisfying normalization
(`Ẽ 1 = 1`), positive semidefiniteness on squares (`Ẽ (p ^ 2) ≥ 0` for `deg p ≤ d`), and
annihilation of degree-bounded multiples of the one-hot domain axioms up to total degree `2d`. -/
structure SoSPseudoExpectation (V D R : Type*) [Fintype D] [DecidableEq D]
    [CommRing R] [LinearOrder R] (d : ℕ) where
  /-- The underlying `R`-linear functional `Ẽ`. -/
  toLinearMap : MvPolynomial (V × D) R →ₗ[R] R
  /-- Normalization: `Ẽ[1] = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- Positive semidefiniteness: `Ẽ[p ^ 2] ≥ 0` whenever `p.totalDegree ≤ d`. -/
  map_sq_nonneg : ∀ p : MvPolynomial (V × D) R, p.totalDegree ≤ d → 0 ≤ toLinearMap (p ^ 2)
  /-- Idempotence ideal condition up to degree `2d`. -/
  map_mul_bool_eq_zero : ∀ (v : V) (a : D) (q : MvPolynomial (V × D) R),
    (q * oneHotBoolAxiom (R := R) v a).totalDegree ≤ 2 * d →
    toLinearMap (q * oneHotBoolAxiom v a) = 0
  /-- Mutual exclusion ideal condition up to degree `2d`. -/
  map_mul_excl_eq_zero : ∀ (v : V) {a b : D}, a ≠ b → ∀ (q : MvPolynomial (V × D) R),
    (q * oneHotExclAxiom (R := R) v a b).totalDegree ≤ 2 * d →
    toLinearMap (q * oneHotExclAxiom v a b) = 0
  /-- Domain completeness ideal condition up to degree `2d`. -/
  map_mul_sum_eq_zero : ∀ (v : V) (q : MvPolynomial (V × D) R),
    (q * oneHotSumAxiom (R := R) v).totalDegree ≤ 2 * d →
    toLinearMap (q * oneHotSumAxiom v) = 0

namespace SoSPseudoExpectation

variable {d d' : ℕ}

instance : CoeFun (SoSPseudoExpectation V D R d) (fun _ => MvPolynomial (V × D) R → R) where
  coe E := E.toLinearMap

@[simp] theorem coe_toLinearMap (E : SoSPseudoExpectation V D R d) (p : MvPolynomial (V × D) R) :
    E.toLinearMap p = E p :=
  rfl

@[simp] theorem map_zero (E : SoSPseudoExpectation V D R d) : E 0 = 0 :=
  LinearMap.map_zero E.toLinearMap

@[simp] theorem map_add (E : SoSPseudoExpectation V D R d) (p q : MvPolynomial (V × D) R) :
    E (p + q) = E p + E q :=
  LinearMap.map_add E.toLinearMap p q

@[simp] theorem map_sub (E : SoSPseudoExpectation V D R d) (p q : MvPolynomial (V × D) R) :
    E (p - q) = E p - E q :=
  LinearMap.map_sub E.toLinearMap p q

@[simp] theorem map_neg (E : SoSPseudoExpectation V D R d) (p : MvPolynomial (V × D) R) :
    E (-p) = -E p :=
  LinearMap.map_neg E.toLinearMap p

@[simp] theorem map_smul (E : SoSPseudoExpectation V D R d) (c : R) (p : MvPolynomial (V × D) R) :
    E (c • p) = c * E p :=
  LinearMap.map_smul E.toLinearMap c p

@[simp] theorem map_C_mul (E : SoSPseudoExpectation V D R d) (c : R) (p : MvPolynomial (V × D) R) :
    E (C c * p) = c * E p := by
  rw [C_mul', map_smul]

@[simp] theorem map_C (E : SoSPseudoExpectation V D R d) (c : R) :
    E (C c) = c := by
  rw [← mul_one (C c), map_C_mul, E.map_one, mul_one]

theorem map_sum {ι : Type*} (E : SoSPseudoExpectation V D R d) (s : Finset ι)
    (f : ι → MvPolynomial (V × D) R) :
    E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) :=
  _root_.map_sum E.toLinearMap f s

theorem map_list_sum (E : SoSPseudoExpectation V D R d) (L : List (MvPolynomial (V × D) R)) :
    E L.sum = (L.map E).sum :=
  _root_.map_list_sum E.toLinearMap L

/-- **SoS degree monotonicity**: every degree-`2d'` pseudo-expectation restricts to degree `2d`
for `d ≤ d'`. -/
def restrictDegree (E : SoSPseudoExpectation V D R d') (h : d ≤ d') :
    SoSPseudoExpectation V D R d where
  toLinearMap := E.toLinearMap
  map_one := E.map_one
  map_sq_nonneg p hp := E.map_sq_nonneg p (hp.trans h)
  map_mul_bool_eq_zero v a q hq := E.map_mul_bool_eq_zero v a q (hq.trans (by omega))
  map_mul_excl_eq_zero v {_ _} hab q hq := E.map_mul_excl_eq_zero v hab q (hq.trans (by omega))
  map_mul_sum_eq_zero v q hq := E.map_mul_sum_eq_zero v q (hq.trans (by omega))

@[simp] theorem restrictDegree_apply (E : SoSPseudoExpectation V D R d') (h : d ≤ d')
    (p : MvPolynomial (V × D) R) :
    (E.restrictDegree h) p = E p := by
  simp [restrictDegree]

/-- Bridge to `Cslib.Logic.PL.SOS.PseudoExpectation` on the one-hot axioms list. -/
noncomputable def toLogicPseudoExpectation [Fintype V] (E : SoSPseudoExpectation V D R d) :
    SOS.PseudoExpectation (oneHotAxioms V D R) (2 * d) where
  toLinearMap := E.toLinearMap
  map_one := E.map_one
  map_sq_nonneg s hs := E.map_sq_nonneg s (by omega)
  map_mul_eq_zero f hf q hq := by
    rcases mem_oneHotAxioms.1 hf with ⟨v, a, rfl⟩ | ⟨v, a, b, hab, rfl⟩ | ⟨v, rfl⟩
    · exact E.map_mul_bool_eq_zero v a q hq
    · exact E.map_mul_excl_eq_zero v hab q hq
    · exact E.map_mul_sum_eq_zero v q hq

/-- Inverse bridge from `Cslib.Logic.PL.SOS.PseudoExpectation` on `oneHotAxioms V D R`. -/
def ofLogicPseudoExpectation [Fintype V]
    (E : SOS.PseudoExpectation (oneHotAxioms V D R) (2 * d)) :
    SoSPseudoExpectation V D R d where
  toLinearMap := E.toLinearMap
  map_one := E.map_one
  map_sq_nonneg p hp := E.map_sq_nonneg p (by omega)
  map_mul_bool_eq_zero v a q hq :=
    E.map_mul_eq_zero _ (mem_oneHotAxioms.2 (.inl ⟨v, a, rfl⟩)) q hq
  map_mul_excl_eq_zero v {a b} hab q hq :=
    E.map_mul_eq_zero _ (mem_oneHotAxioms.2 (.inr (.inl ⟨v, a, b, hab, rfl⟩))) q hq
  map_mul_sum_eq_zero v q hq :=
    E.map_mul_eq_zero _ (mem_oneHotAxioms.2 (.inr (.inr ⟨v, rfl⟩))) q hq

/-- **Nonnegativity of weighted sums of squares** under `E`. -/
theorem map_weighted_sq_sum_nonneg [IsOrderedRing R] {ι : Type*} (E : SoSPseudoExpectation V D R d)
    (s : Finset ι) (w : ι → R) (p : ι → MvPolynomial (V × D) R)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, (p i).totalDegree ≤ d) :
    0 ≤ E (∑ i ∈ s, C (w i) * (p i) ^ 2) := by
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => by
    rw [map_C_mul]
    exact mul_nonneg (hw i hi) (E.map_sq_nonneg (p i) (hp i hi))

/-- **Sum-of-Squares Jensen / variance inequality**: `(Ẽ[p]) ^ 2 ≤ Ẽ[p ^ 2]` whenever
`p.totalDegree ≤ d`. -/
theorem sq_map_le_map_sq [IsOrderedRing R] (E : SoSPseudoExpectation V D R d)
    {p : MvPolynomial (V × D) R} (hp : p.totalDegree ≤ d) :
    (E p) ^ 2 ≤ E (p ^ 2) := by
  have hdeg : (p - C (E p)).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le hp (by rw [totalDegree_C]; exact Nat.zero_le d))
  have hnn := E.map_sq_nonneg (p - C (E p)) hdeg
  have hexp : (p - C (E p)) ^ 2 = p ^ 2 - C (2 * E p) * p + C ((E p) ^ 2) := by
    rw [sub_sq, map_mul, map_ofNat, map_pow]
    ring
  rw [hexp, map_add, map_sub, map_C_mul, map_C] at hnn
  have hdiff : E (p ^ 2) - 2 * E p * E p + (E p) ^ 2 = E (p ^ 2) - (E p) ^ 2 := by ring
  rw [hdiff] at hnn
  exact sub_nonneg.1 hnn

/-- **Sum-of-Squares Cauchy–Schwarz inequality**: over a linearly ordered field,
`(Ẽ[p * q]) ^ 2 ≤ Ẽ[p ^ 2] * Ẽ[q ^ 2]` for polynomials `p, q` of total degree at most `d`. -/
theorem sq_map_mul_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : SoSPseudoExpectation V D K d) {p q : MvPolynomial (V × D) K}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (E (p * q)) ^ 2 ≤ E (p ^ 2) * E (q ^ 2) := by
  have hcomb : ∀ t : K, 0 ≤ t ^ 2 * E (p ^ 2) + 2 * t * E (p * q) + E (q ^ 2) := fun t => by
    have hdeg : (C t * p + q).totalDegree ≤ d :=
      (totalDegree_add _ _).trans
        (max_le ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hp)) hq)
    have hnn := E.map_sq_nonneg (C t * p + q) hdeg
    have hexp : (C t * p + q) ^ 2 = C (t ^ 2) * p ^ 2 + C (2 * t) * (p * q) + q ^ 2 := by
      rw [add_sq, map_pow, map_mul, map_ofNat]
      ring
    rw [hexp, map_add, map_add, map_C_mul, map_C_mul] at hnn
    exact hnn
  have hp_nn : 0 ≤ E (p ^ 2) := E.map_sq_nonneg p hp
  rcases hp_nn.eq_or_lt with hzero | hpos
  · have hpq : E (p * q) = 0 := by
      by_contra hne
      have h := hcomb (-(E (q ^ 2) + 1) / (2 * E (p * q)))
      rw [← hzero, mul_zero, zero_add] at h
      have h2 : (2 : K) * E (p * q) ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcancel : 2 * (-(E (q ^ 2) + 1) / (2 * E (p * q))) * E (p * q) = -(E (q ^ 2) + 1) := by
        calc
          2 * (-(E (q ^ 2) + 1) / (2 * E (p * q))) * E (p * q)
            = (-(E (q ^ 2) + 1) / (2 * E (p * q))) * (2 * E (p * q)) := by ring
          _ = -(E (q ^ 2) + 1) := div_mul_cancel₀ _ h2
      rw [hcancel] at h
      linarith
    rw [hpq, ← hzero]
    simp
  · have h := hcomb (-E (p * q) / E (p ^ 2))
    have hp_ne : E (p ^ 2) ≠ 0 := hpos.ne'
    have hmul : 0 ≤ E (p ^ 2) * ((-E (p * q) / E (p ^ 2)) ^ 2 * E (p ^ 2) +
        2 * (-E (p * q) / E (p ^ 2)) * E (p * q) + E (q ^ 2)) :=
      mul_nonneg hpos.le h
    have halg : E (p ^ 2) * ((-E (p * q) / E (p ^ 2)) ^ 2 * E (p ^ 2) +
        2 * (-E (p * q) / E (p ^ 2)) * E (p * q) + E (q ^ 2)) =
        E (p ^ 2) * E (q ^ 2) - (E (p * q)) ^ 2 := by
      have h1 : (-E (p * q) / E (p ^ 2)) * E (p ^ 2) = -E (p * q) := div_mul_cancel₀ _ hp_ne
      calc
        E (p ^ 2) * ((-E (p * q) / E (p ^ 2)) ^ 2 * E (p ^ 2) +
            2 * (-E (p * q) / E (p ^ 2)) * E (p * q) + E (q ^ 2))
          = ((-E (p * q) / E (p ^ 2)) * E (p ^ 2)) ^ 2 +
            2 * ((-E (p * q) / E (p ^ 2)) * E (p ^ 2)) * E (p * q) + E (p ^ 2) * E (q ^ 2) := by
            ring
        _ = (-E (p * q)) ^ 2 + 2 * (-E (p * q)) * E (p * q) + E (p ^ 2) * E (q ^ 2) := by
            rw [h1]
        _ = E (p ^ 2) * E (q ^ 2) - (E (p * q)) ^ 2 := by ring
    rw [halg] at hmul
    linarith

/-! #### Lasserre SDP moment-matrix characterization -/

/-- The Gram / moment matrix `M_{i, j} = L[f i * f j]` for a family `f` of polynomials. -/
noncomputable def momentMatrix {ι : Type*} (L : MvPolynomial (V × D) R →ₗ[R] R)
    (f : ι → MvPolynomial (V × D) R) : Matrix ι ι R :=
  Matrix.of fun i j => L (f i * f j)

/-- For any degree-`2d` SoS pseudo-expectation `E` and any family `f` of polynomials of degree
at most `d`, the moment matrix `M_{i, j} = Ẽ[f i * f j]` is positive semidefinite. -/
theorem posSemidef_momentMatrix [StarRing R] [TrivialStar R] {ι : Type*}
    (E : SoSPseudoExpectation V D R d) (f : ι → MvPolynomial (V × D) R)
    (hf : ∀ i, (f i).totalDegree ≤ d) :
    (momentMatrix E.toLinearMap f).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, momentMatrix, Matrix.of_apply, star_trivial, mul_comm]
  · let p : MvPolynomial (V × D) R := x.sum fun i c => C c * f i
    have hdeg : p.totalDegree ≤ d := by
      refine totalDegree_finsetSum_le fun i _ => ?_
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hf i)
    have heq :
        (x.sum fun i xi => x.sum fun j xj => star xi * momentMatrix E.toLinearMap f i j * xj) =
          E (p ^ 2) := by
      simp only [star_trivial, momentMatrix, Matrix.of_apply, Finsupp.sum]
      rw [sq, show p * p = ∑ i ∈ x.support, ∑ j ∈ x.support,
        C (x i * x j) * (f i * f j) by
          simp only [p, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_C_mul]
      ring
    rw [heq]
    exact E.map_sq_nonneg p hdeg

/-- The degree-`d` monomial basis index type for the Lasserre SDP moment matrix. -/
abbrev MonomialIndex (V D : Type*) (d : ℕ) : Type _ :=
  { m : (V × D) →₀ ℕ // m.degree ≤ d }

omit [Fintype D] [DecidableEq D] in
/-- The degree-`d` Lasserre monomial moment matrix `M_{m, n} = L[X ^ m * X ^ n]`. -/
noncomputable def monomialMomentMatrix (L : MvPolynomial (V × D) R →ₗ[R] R) (d : ℕ) :
    Matrix (MonomialIndex V D d) (MonomialIndex V D d) R :=
  Matrix.of fun m n => L (monomial m.1 1 * monomial n.1 1)

omit [Fintype D] [DecidableEq D] in
/-- **SDP equivalence**: for any linear functional `L : MvPolynomial (V × D) R →ₗ[R] R`, the
SoS positive semidefiniteness condition `L[p ^ 2] ≥ 0` for all `deg p ≤ d` holds if and only if
the degree-`d` Lasserre monomial moment matrix is `Matrix.PosSemidef`. -/
theorem posSemidef_monomialMomentMatrix_iff [StarRing R] [TrivialStar R]
    (L : MvPolynomial (V × D) R →ₗ[R] R) (d : ℕ) :
    (monomialMomentMatrix L d).PosSemidef ↔
      ∀ p : MvPolynomial (V × D) R, p.totalDegree ≤ d → 0 ≤ L (p ^ 2) := by
  classical
  constructor
  · intro hpsd p hp
    let x : MonomialIndex V D d →₀ R :=
      Finsupp.onFinset (p.support.attach.image fun m => ⟨m.1, (le_totalDegree m.2).trans hp⟩)
        (fun m => p.coeff m.1)
        (fun m hm => by
          refine Finset.mem_image.2 ⟨⟨m.1, mem_support_iff.2 hm⟩, Finset.mem_attach _ _, rfl⟩)
    have hq := hpsd.2 x
    have hp_eq : p = ∑ m ∈ x.support, C (x m) * monomial m.1 1 := by
      rw [p.as_sum]
      symm
      refine Finset.sum_nbij (fun m => m.1) ?_ ?_ ?_ ?_
      · intro m hm
        have hne : x m ≠ 0 := Finsupp.mem_support_iff.1 hm
        exact mem_support_iff.2 (by simpa [x] using hne)
      · intro m₁ _ m₂ _ h
        exact Subtype.ext h
      · intro m hm
        refine ⟨⟨m, (le_totalDegree hm).trans hp⟩, ?_, rfl⟩
        exact Finset.mem_coe.2
          (Finsupp.mem_support_iff.2 (by simpa [x] using mem_support_iff.1 hm))
      · intro m _
        simp [x, C_mul_monomial]
    have hx_eq :
        (x.sum fun i xi => x.sum fun j xj => star xi * monomialMomentMatrix L d i j * xj) =
          L (p ^ 2) := by
      simp only [star_trivial, monomialMomentMatrix, Matrix.of_apply, Finsupp.sum]
      conv_rhs => rw [sq, hp_eq]
      rw [show (∑ m ∈ x.support, C (x m) * monomial m.1 1) *
            (∑ n ∈ x.support, C (x n) * monomial n.1 1) =
          ∑ m ∈ x.support, ∑ n ∈ x.support,
            C (x m * x n) * (monomial m.1 1 * monomial n.1 1) by
        simp only [Finset.sum_mul, Finset.mul_sum, map_mul]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        ring]
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [C_mul', LinearMap.map_smul, smul_eq_mul]
      ring
    rw [hx_eq] at hq
    exact hq
  · intro hsq
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, monomialMomentMatrix, Matrix.of_apply,
        star_trivial, mul_comm]
    · let p : MvPolynomial (V × D) R := ∑ m ∈ x.support, C (x m) * monomial m.1 1
      have hdeg : p.totalDegree ≤ d := by
        refine totalDegree_finsetSum_le fun m _ => ?_
        exact (totalDegree_mul _ _).trans (by
          rw [totalDegree_C, zero_add]
          exact (totalDegree_monomial_le _ _).trans m.2)
      have heq :
          (x.sum fun i xi => x.sum fun j xj => star xi * monomialMomentMatrix L d i j * xj) =
            L (p ^ 2) := by
        simp only [star_trivial, monomialMomentMatrix, Matrix.of_apply, Finsupp.sum]
        rw [sq, show p * p = ∑ i ∈ x.support, ∑ j ∈ x.support,
          C (x i * x j) * (monomial i.1 1 * monomial j.1 1) by
            simp only [p, Finset.sum_mul, Finset.mul_sum, map_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring]
        rw [_root_.map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [C_mul', LinearMap.map_smul, smul_eq_mul]
        ring
      rw [heq]
      exact hsq p hdeg

/-- The index type of local assignments `(S, α)` of scope size at most `d`. -/
abbrev LocalIndex (V D : Type*) (d : ℕ) : Type _ :=
  Σ S : { S : Finset V // S.card ≤ d }, S.1 → D

/-- The level-`d` Lasserre local-indicator SDP moment matrix
`M_{(S, α), (T, β)} = Ẽ[localIndicator S α * localIndicator T β]`. -/
noncomputable def localMomentMatrix (E : SoSPseudoExpectation V D R d) :
    Matrix (LocalIndex V D d) (LocalIndex V D d) R :=
  momentMatrix E.toLinearMap fun idx => localIndicator idx.1.1 idx.2

/-- The level-`d` Lasserre local-indicator moment matrix is positive semidefinite. -/
theorem posSemidef_localMomentMatrix [StarRing R] [TrivialStar R]
    (E : SoSPseudoExpectation V D R d) :
    E.localMomentMatrix.PosSemidef := by
  unfold localMomentMatrix
  exact E.posSemidef_momentMatrix (fun idx : LocalIndex V D d => localIndicator idx.1.1 idx.2)
    fun idx => (totalDegree_localIndicator_le idx.1.1 idx.2).trans idx.1.2

/-! #### Ideal reduction lemmas and hierarchy monotonicity (`SoS_d` refines `SA_d`) -/

/-- Multiplying by `localIndicator S α ^ 2` agrees with multiplying by `localIndicator S α` under
a degree-`2d` SoS pseudo-expectation whenever `q.totalDegree + 2 * #S ≤ 2 * d`. -/
private theorem map_mul_localIndicator_sq (E : SoSPseudoExpectation V D R d)
    (S : Finset V) (α : S → D) (q : MvPolynomial (V × D) R)
    (hdeg : q.totalDegree + 2 * S.card ≤ 2 * d) :
    E (q * localIndicator S α ^ 2) = E (q * localIndicator S α) := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty =>
    simp [localIndicator]
  | @insert v S' hv ih =>
    have hcard : (insert v S').card = S'.card + 1 := Finset.card_insert_of_notMem hv
    let α' : S' → D := fun i => α ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    let a : D := α ⟨v, Finset.mem_insert_self v S'⟩
    have hfac : localIndicator (R := R) (insert v S') α = X (v, a) * localIndicator S' α' := by
      unfold localIndicator
      rw [Finset.attach_insert, Finset.prod_insert (by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
        have hval : j.1 = v := congrArg Subtype.val hj
        exact hv (hval ▸ j.2))]
      congr 1
      refine Finset.prod_bij (fun x hx => ⟨x.1, by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hx
        have hval : j.1 = x.1 := congrArg Subtype.val hj
        exact hval ▸ j.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_attach S' _
      · intro x₁ _ x₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro j _
        exact ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
          Finset.mem_image.2 ⟨j, Finset.mem_attach S' j, rfl⟩, rfl⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        rfl
    rw [hfac]
    have hsplit :
        q * (X (v, a) * localIndicator S' α') ^ 2 - q * (X (v, a) * localIndicator S' α') =
          (q * localIndicator S' α' ^ 2) * oneHotBoolAxiom v a +
          ((q * X (v, a)) * localIndicator S' α' ^ 2 - (q * X (v, a)) * localIndicator S' α') := by
      unfold oneHotBoolAxiom
      ring
    have hPdeg : (localIndicator (R := R) S' α').totalDegree ≤ S'.card :=
      totalDegree_localIndicator_le S' α'
    have h1deg :
        ((q * localIndicator S' α' ^ 2) * oneHotBoolAxiom (R := R) v a).totalDegree ≤ 2 * d := by
      have hsq : (localIndicator (R := R) S' α' ^ 2).totalDegree ≤ 2 * S'.card :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hPdeg)
      have hb := totalDegree_oneHotBoolAxiom_le (R := R) v a
      refine (totalDegree_mul _ _).trans ?_
      have hmul : (q * localIndicator (R := R) S' α' ^ 2).totalDegree ≤
          q.totalDegree + 2 * S'.card :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_left hsq q.totalDegree)
      omega
    have h2deg : (q * X (v, a)).totalDegree + 2 * S'.card ≤ 2 * d := by
      have hX : (X (v, a) : MvPolynomial (V × D) R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      have hmul : (q * X (v, a)).totalDegree ≤ q.totalDegree + 1 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_left hX q.totalDegree)
      omega
    have hzero1 : E ((q * localIndicator S' α' ^ 2) * oneHotBoolAxiom v a) = 0 :=
      E.map_mul_bool_eq_zero v a (q * localIndicator S' α' ^ 2) h1deg
    have hzero2 : E ((q * X (v, a)) * localIndicator S' α' ^ 2) =
        E ((q * X (v, a)) * localIndicator S' α') :=
      ih α' (q * X (v, a)) h2deg
    have hdiff := congrArg E hsplit
    rw [map_sub, map_add, hzero1, zero_add, map_sub, hzero2, sub_self] at hdiff
    exact sub_eq_zero.1 hdiff

/-- Every local indicator of scope size at most `d` satisfies `Ẽ[I²] = Ẽ[I]`. -/
theorem map_localIndicator_sq (E : SoSPseudoExpectation V D R d)
    {S : Finset V} (hS : S.card ≤ d) (α : S → D) :
    E (localIndicator S α ^ 2) = E (localIndicator S α) := by
  have h := E.map_mul_localIndicator_sq S α 1 (by rw [totalDegree_one, zero_add]; omega)
  simpa only [one_mul] using h

/-- Every local indicator of scope size at most `d` has nonnegative pseudo-expectation. -/
theorem map_localIndicator_nonneg (E : SoSPseudoExpectation V D R d)
    {S : Finset V} (hS : S.card ≤ d) (α : S → D) :
    0 ≤ E (localIndicator S α) := by
  rw [← E.map_localIndicator_sq hS α]
  exact E.map_sq_nonneg _ ((totalDegree_localIndicator_le S α).trans hS)

/-- Multiplying by `∏_{v ∈ U} (∑ a : D, X (v, a))` leaves `E` unchanged whenever
`q.totalDegree + #U ≤ 2 * d`. -/
private theorem map_mul_prod_oneHotSum (E : SoSPseudoExpectation V D R d)
    (U : Finset V) (q : MvPolynomial (V × D) R) (hdeg : q.totalDegree + U.card ≤ 2 * d) :
    E (q * ∏ v ∈ U, oneHotSum v) = E q := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp
  | @insert v U' hv ih =>
    have hcard : (insert v U').card = U'.card + 1 := Finset.card_insert_of_notMem hv
    rw [Finset.prod_insert hv]
    have hsplit :
        q * (oneHotSum v * ∏ u ∈ U', oneHotSum u) - q * ∏ u ∈ U', oneHotSum u =
          (q * ∏ u ∈ U', oneHotSum u) * oneHotSumAxiom v := by
      unfold oneHotSumAxiom oneHotSum
      ring
    have hprod_deg : (∏ u ∈ U', oneHotSum (D := D) (R := R) u).totalDegree ≤ U'.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc
        ∑ u ∈ U', (oneHotSum (D := D) (R := R) u).totalDegree ≤ ∑ _u ∈ U', 1 :=
          Finset.sum_le_sum fun u _ => totalDegree_oneHotSum_le (D := D) u
        _ = U'.card := by simp
    have hterm_deg :
        ((q * ∏ u ∈ U', oneHotSum (D := D) (R := R) u) * oneHotSumAxiom v).totalDegree ≤ 2 * d := by
      have h1 : (q * ∏ u ∈ U', oneHotSum (D := D) (R := R) u).totalDegree ≤
          q.totalDegree + U'.card :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_left hprod_deg q.totalDegree)
      have h2 := totalDegree_oneHotSumAxiom_le (D := D) (R := R) v
      refine (totalDegree_mul _ _).trans ?_
      omega
    have hzero : E ((q * ∏ u ∈ U', oneHotSum u) * oneHotSumAxiom v) = 0 :=
      E.map_mul_sum_eq_zero v _ hterm_deg
    have hdiff := congrArg E hsplit
    rw [map_sub, hzero] at hdiff
    rw [sub_eq_zero.1 hdiff]
    exact ih (by omega)

/-- Marginal consistency for `E` on local indicators up to scope size `2 * d`. -/
theorem sum_map_localIndicator_filter [DecidableEq V] (E : SoSPseudoExpectation V D R d)
    {T S : Finset V} (hTS : T ⊆ S) (hS : S.card ≤ 2 * d) (β : T → D) :
    ∑ α ∈ Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β),
      E (localIndicator S α) = E (localIndicator T β) := by
  rw [← E.map_sum, sum_localIndicator_filter hTS β]
  refine E.map_mul_prod_oneHotSum (S \ T) (localIndicator T β) ?_
  have hT := totalDegree_localIndicator_le (R := R) T β
  have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
  omega

/-- Normalization of local indicator pseudo-expectations up to scope size `2 * d`. -/
theorem sum_map_localIndicator [DecidableEq V] (E : SoSPseudoExpectation V D R d)
    {S : Finset V} (hS : S.card ≤ 2 * d) :
    ∑ α : S → D, E (localIndicator S α) = 1 := by
  have h := E.sum_map_localIndicator_filter (Finset.empty_subset S) hS
    (fun i => (Finset.notMem_empty i.1 i.2).elim)
  have hfilt : Finset.univ.filter
      (fun α : S → D => restrictLocal (Finset.empty_subset S) α =
        fun i => (Finset.notMem_empty i.1 i.2).elim) = Finset.univ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext i
    exact (Finset.notMem_empty i.1 i.2).elim
  rw [hfilt, localIndicator_empty, E.map_one] at h
  exact h

/-- **Hierarchy monotonicity (`SoS_d` refines `SA_d`)**: every degree-`2d` Sum-of-Squares
pseudo-expectation induces a valid level-`d` Sherali–Adams local-distribution solution via
local indicator polynomials. -/
noncomputable def toSheraliAdams [DecidableEq V] (E : SoSPseudoExpectation V D R d) :
    SheraliAdams V D R d where
  prob S _ α := E (localIndicator S α)
  nonneg S hS α := E.map_localIndicator_nonneg hS α
  sum_eq_one S hS := E.sum_map_localIndicator (by omega)
  marginal_eq hTS hS β := E.sum_map_localIndicator_filter hTS (by omega) β

@[simp] theorem toSheraliAdams_prob [DecidableEq V] (E : SoSPseudoExpectation V D R d)
    (S : Finset V) (hS : S.card ≤ d) (α : S → D) :
    E.toSheraliAdams.prob S hS α = E (localIndicator S α) := by
  simp [toSheraliAdams]

/-- `toSheraliAdams` preserves the satisfaction probability of every constraint of arity at most
`d`. -/
theorem toSheraliAdams_constraintProb [DecidableEq V] {Rel : Type*}
    (E : SoSPseudoExpectation V D R d) (sem : Rel → List D → Bool)
    (c : Constraint Rel V) (hc : c.scope.toFinset.card ≤ d) :
    E.toSheraliAdams.constraintProb sem c hc = E (constraintPoly sem c) := by
  unfold SheraliAdams.constraintProb constraintPoly
  rw [E.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp

/-- **Hierarchy monotonicity preserves CSP objectives**: for every CSP `F` of arity at most `d`,
the level-`d` Sherali–Adams solution extracted from `E` has the exact same CSP objective value as
`E`. -/
theorem toSheraliAdams_cspValue [DecidableEq V] {Rel : Type*}
    (E : SoSPseudoExpectation V D R d) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d) :
    E.toSheraliAdams.cspValue sem F hF = E (cspPoly sem F) := by
  unfold SheraliAdams.cspValue cspPoly
  rw [E.map_list_sum, List.map_map]
  induction F with
  | nil => simp
  | cons c F ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
    rw [toSheraliAdams_constraintProb]
    congr 1
    simpa only [Function.comp_def] using ih (fun c' hc' => hF c' (List.mem_cons_of_mem c hc'))

/-- A degree-`2d` SoS pseudo-expectation **satisfies** a CSP `F` when `Ẽ[constraintPoly c] = 1`
for every constraint `c ∈ F`. -/
def Satisfies [DecidableEq V] {Rel : Type*} (E : SoSPseudoExpectation V D R d)
    (sem : Rel → List D → Bool) (F : CSP Rel V) : Prop :=
  ∀ c ∈ F, E (constraintPoly sem c) = 1

theorem toSheraliAdams_satisfies [DecidableEq V] {Rel : Type*}
    (E : SoSPseudoExpectation V D R d) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d)
    (hsat : E.Satisfies sem F) :
    E.toSheraliAdams.Satisfies sem F hF := fun c hc => by
  rw [toSheraliAdams_constraintProb]
  exact hsat c hc

theorem map_cspPoly_le_length [DecidableEq V] [IsOrderedRing R] {Rel : Type*}
    (E : SoSPseudoExpectation V D R d) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d) :
    E (cspPoly sem F) ≤ (F.length : R) := by
  rw [← E.toSheraliAdams_cspValue sem F hF]
  exact E.toSheraliAdams.cspValue_le_length sem F hF

/-! #### Soundness of Sum-of-Squares -/

/-- **Soundness of Sum-of-Squares**: every true finitely supported distribution `ν` over global
assignments `V → D` defines a valid degree-`2d` SoS pseudo-expectation for every `d`. -/
noncomputable def ofDistribution [IsOrderedRing R] (ν : FiniteDistribution (V → D) R) (d : ℕ) :
    SoSPseudoExpectation V D R d where
  toLinearMap :=
    { toFun := fun p => ν.expect fun σ => eval (oneHotPoint σ) p
      map_add' := fun p q => by
        have h : (fun σ => eval (oneHotPoint (R := R) σ) (p + q)) =
            fun σ => eval (oneHotPoint σ) p + eval (oneHotPoint σ) q :=
          funext fun σ => _root_.map_add (eval (oneHotPoint σ)) p q
        rw [h]
        exact ν.expect_add _ _
      map_smul' := fun c p => by
        have h : (fun σ => eval (oneHotPoint (R := R) σ) (c • p)) =
            fun σ => c * eval (oneHotPoint σ) p :=
          funext fun σ => by
            rw [← C_mul', _root_.map_mul, eval_C]
        rw [h, RingHom.id_apply]
        exact ν.expect_smul c _ }
  map_one := by
    have h : (fun σ => eval (oneHotPoint (R := R) σ) (1 : MvPolynomial (V × D) R)) = fun _ => 1 :=
      funext fun σ => _root_.map_one (eval (oneHotPoint σ))
    change ν.expect (fun σ => eval (oneHotPoint σ) 1) = 1
    rw [h]
    exact ν.expect_const 1
  map_sq_nonneg p _ := by
    have h : (fun σ => eval (oneHotPoint (R := R) σ) (p ^ 2)) =
        fun σ => (eval (oneHotPoint σ) p) ^ 2 :=
      funext fun σ => _root_.map_pow (eval (oneHotPoint σ)) p 2
    change 0 ≤ ν.expect (fun σ => eval (oneHotPoint σ) (p ^ 2))
    rw [h]
    exact ν.expect_nonneg fun σ => sq_nonneg _
  map_mul_bool_eq_zero v a q _ := by
    have h : (fun σ => eval (oneHotPoint (R := R) σ) (q * oneHotBoolAxiom v a)) = fun _ => 0 :=
      funext fun σ => by rw [_root_.map_mul, eval_oneHotBoolAxiom, mul_zero]
    change ν.expect (fun σ => eval (oneHotPoint σ) (q * oneHotBoolAxiom v a)) = 0
    rw [h]
    exact ν.expect_const 0
  map_mul_excl_eq_zero v {_ _} hab q _ := by
    have h : (fun σ => eval (oneHotPoint (R := R) σ) (q * oneHotExclAxiom v _ _)) = fun _ => 0 :=
      funext fun σ => by rw [_root_.map_mul, eval_oneHotExclAxiom _ _ hab, mul_zero]
    change ν.expect (fun σ => eval (oneHotPoint σ) (q * oneHotExclAxiom v _ _)) = 0
    rw [h]
    exact ν.expect_const 0
  map_mul_sum_eq_zero v q _ := by
    have h : (fun σ => eval (oneHotPoint (R := R) σ) (q * oneHotSumAxiom v)) = fun _ => 0 :=
      funext fun σ => by rw [_root_.map_mul, eval_oneHotSumAxiom, mul_zero]
    change ν.expect (fun σ => eval (oneHotPoint σ) (q * oneHotSumAxiom v)) = 0
    rw [h]
    exact ν.expect_const 0

@[simp] theorem ofDistribution_apply [IsOrderedRing R] (ν : FiniteDistribution (V → D) R) (d : ℕ)
    (p : MvPolynomial (V × D) R) :
    (ofDistribution ν d) p = ν.expect fun σ => eval (oneHotPoint σ) p := by
  simp [ofDistribution]

/-- **Soundness for CSP objectives**: `ofDistribution ν d` evaluates `cspPoly sem F` to the true
expected number of satisfied constraints under `ν`. -/
theorem ofDistribution_cspValue [DecidableEq V] [IsOrderedRing R] {Rel : Type*}
    (ν : FiniteDistribution (V → D) R) (d : ℕ) (sem : Rel → List D → Bool) (F : CSP Rel V) :
    (ofDistribution ν d) (cspPoly sem F) = ν.expect (Hierarchies.cspValue R sem F) := by
  rw [ofDistribution_apply]
  congr 1
  funext σ
  exact eval_cspPoly sem F σ

/-- Soundness commutes with hierarchy projection: extracting the Sherali–Adams solution from
`ofDistribution ν d` recovers `SheraliAdams.ofDistribution ν d`. -/
theorem ofDistribution_toSheraliAdams_prob [DecidableEq V] [IsOrderedRing R]
    (ν : FiniteDistribution (V → D) R) (d : ℕ) (S : Finset V) (hS : S.card ≤ d) (α : S → D) :
    (ofDistribution ν d).toSheraliAdams.prob S hS α =
      (SheraliAdams.ofDistribution ν d).prob S hS α := by
  rw [toSheraliAdams_prob, ofDistribution_apply]
  unfold FiniteDistribution.expect SheraliAdams.ofDistribution
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_localIndicator]
  split_ifs <;> simp

/-- Every deterministic assignment `σ : V → D` defines a valid degree-`2d` SoS pseudo-expectation.
-/
noncomputable def ofAssignment [IsOrderedRing R] (σ : V → D) (d : ℕ) :
    SoSPseudoExpectation V D R d :=
  ofDistribution (FiniteDistribution.pure σ) d

@[simp] theorem ofAssignment_apply [IsOrderedRing R] (σ : V → D) (d : ℕ)
    (p : MvPolynomial (V × D) R) :
    (ofAssignment (R := R) σ d) p = eval (oneHotPoint σ) p := by
  rw [ofAssignment, ofDistribution_apply, FiniteDistribution.expect_pure]

theorem ofAssignment_cspValue [DecidableEq V] [IsOrderedRing R]
    {Rel : Type*} (σ : V → D) (d : ℕ) (sem : Rel → List D → Bool) (F : CSP Rel V) :
    (ofAssignment (R := R) σ d) (cspPoly sem F) = Hierarchies.cspValue R sem F σ := by
  rw [ofAssignment_apply, eval_cspPoly]

theorem ofAssignment_satisfies [DecidableEq V] [IsOrderedRing R]
    {Rel : Type*} {σ : V → D} (d : ℕ) {sem : Rel → List D → Bool} {F : CSP Rel V}
    (hσ : CSP.eval sem σ F = true) :
    (ofAssignment (R := R) σ d).Satisfies sem F := fun c hc => by
  rw [ofAssignment_apply, eval_constraintPoly]
  have hc' : c.eval sem σ = true := List.all_eq_true.1 hσ c hc
  simp [hc']

/-- Soundness for Mathlib's `PMF` over `ℝ` on a finite variable type. -/
noncomputable def ofPMF [Fintype V] [DecidableEq V] (μ : PMF (V → D)) (d : ℕ) :
    SoSPseudoExpectation V D ℝ d :=
  ofDistribution (FiniteDistribution.ofPMF μ) d

theorem ofPMF_cspValue [Fintype V] [DecidableEq V] {Rel : Type*} (μ : PMF (V → D)) (d : ℕ)
    (sem : Rel → List D → Bool) (F : CSP Rel V) :
    (ofPMF μ d) (cspPoly sem F) = ∑ σ : V → D, (μ σ).toReal * Hierarchies.cspValue ℝ sem F σ := by
  rw [ofPMF, ofDistribution_cspValue, FiniteDistribution.expect_ofPMF]

/-! #### Exactness of Sum-of-Squares at level `d ≥ |V|` -/

/-- **Exactness of degree-`2|V|` Sum-of-Squares**: when `Fintype.card V ≤ d` and `D` is nonempty,
every degree-`2d` SoS pseudo-expectation has CSP objective bounded above by some deterministic
assignment. -/
theorem exists_assignment_cspValue_ge_of_card_le [Fintype V] [DecidableEq V] [Nonempty D]
    [IsOrderedRing R] {Rel : Type*} (E : SoSPseudoExpectation V D R d) (hd : Fintype.card V ≤ d)
    (sem : Rel → List D → Bool) (F : CSP Rel V) :
    ∃ σ : V → D, E (cspPoly sem F) ≤ Hierarchies.cspValue R sem F σ := by
  have hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d := fun c _ =>
    (Finset.card_le_univ _).trans hd
  rw [← E.toSheraliAdams_cspValue sem F hF]
  exact E.toSheraliAdams.exists_assignment_cspValue_ge_of_card_le hd sem F hF

/-- **Completeness of degree-`2|V|` Sum-of-Squares for satisfiability**. -/
theorem satisfiable_of_satisfies_of_card_le [Fintype V] [DecidableEq V] [Nonempty D]
    [IsStrictOrderedRing R] {Rel : Type*} (E : SoSPseudoExpectation V D R d)
    (hd : Fintype.card V ≤ d) (sem : Rel → List D → Bool) (F : CSP Rel V)
    (hsat : E.Satisfies sem F) :
    CSP.Satisfiable sem F := by
  have hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d := fun c _ =>
    (Finset.card_le_univ _).trans hd
  exact E.toSheraliAdams.satisfiable_of_satisfies_of_card_le hd sem F hF
    (E.toSheraliAdams_satisfies sem F hF hsat)

end SoSPseudoExpectation

end SoS

/-! ### Real relaxation optima and full hierarchy monotonicity chain -/

section RealOptima

section IntegerOpt

variable {Rel V D : Type*}

/-- The optimal integer CSP value over `ℝ`: supremum of `cspValue ℝ sem F σ` over all global
assignments `σ : V → D`. -/
noncomputable def cspOpt (sem : Rel → List D → Bool) (F : CSP Rel V) : ℝ :=
  sSup (Set.range fun σ : V → D => cspValue ℝ sem F σ)

theorem cspValue_le_cspOpt (sem : Rel → List D → Bool) (F : CSP Rel V) (σ : V → D) :
    cspValue ℝ sem F σ ≤ cspOpt sem F :=
  le_csSup ⟨(F.length : ℝ), fun _ ⟨τ, hτ⟩ => hτ ▸ cspValue_le_length sem F τ⟩ ⟨σ, rfl⟩

theorem cspOpt_le_of_forall_le [Nonempty D] {sem : Rel → List D → Bool} {F : CSP Rel V} {B : ℝ}
    (hB : ∀ σ : V → D, cspValue ℝ sem F σ ≤ B) :
    cspOpt sem F ≤ B := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  exact csSup_le ⟨cspValue ℝ sem F (fun _ => d₀), ⟨fun _ => d₀, rfl⟩⟩
    fun _ ⟨σ, hσ⟩ => hσ ▸ hB σ

end IntegerOpt

variable {Rel V D : Type*} [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The level-`r` Sherali–Adams LP relaxation optimum over `ℝ`. -/
noncomputable def saOpt (sem : Rel → List D → Bool) (F : CSP Rel V) (r : ℕ)
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) : ℝ :=
  sSup { v : ℝ | ∃ μ : SheraliAdams V D ℝ r, μ.cspValue sem F hF = v }

/-- The degree-`2d` Sum-of-Squares (Lasserre) SDP relaxation optimum over `ℝ`. -/
noncomputable def sosOpt (sem : Rel → List D → Bool) (F : CSP Rel V) (d : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ E : SoSPseudoExpectation V D ℝ d, E (cspPoly sem F) = v }

theorem sa_cspValue_le_saOpt (sem : Rel → List D → Bool) (F : CSP Rel V) {r : ℕ}
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) (μ : SheraliAdams V D ℝ r) :
    μ.cspValue sem F hF ≤ saOpt sem F r hF :=
  le_csSup ⟨(F.length : ℝ), fun _ ⟨ν, hν⟩ => hν ▸ ν.cspValue_le_length sem F hF⟩ ⟨μ, rfl⟩

theorem saOpt_le_length [Nonempty D] (sem : Rel → List D → Bool) (F : CSP Rel V) {r : ℕ}
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    saOpt sem F r hF ≤ (F.length : ℝ) := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  exact csSup_le ⟨_, ⟨SheraliAdams.ofAssignment (fun _ => d₀) r, rfl⟩⟩
    fun _ ⟨μ, hμ⟩ => hμ ▸ μ.cspValue_le_length sem F hF

theorem sos_cspValue_le_sosOpt (sem : Rel → List D → Bool) (F : CSP Rel V) {d : ℕ}
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d) (E : SoSPseudoExpectation V D ℝ d) :
    E (cspPoly sem F) ≤ sosOpt sem F d :=
  le_csSup ⟨(F.length : ℝ), fun _ ⟨E', hE'⟩ => hE' ▸ E'.map_cspPoly_le_length sem F hF⟩ ⟨E, rfl⟩

/-- **Soundness of SoS optimum**: `cspOpt ≤ sosOpt d`. -/
theorem cspOpt_le_sosOpt [Nonempty D] (sem : Rel → List D → Bool) (F : CSP Rel V) {d : ℕ}
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d) :
    cspOpt sem F ≤ sosOpt sem F d := by
  refine cspOpt_le_of_forall_le fun σ => ?_
  rw [← SoSPseudoExpectation.ofAssignment_cspValue (R := ℝ) σ d sem F]
  exact sos_cspValue_le_sosOpt sem F hF (SoSPseudoExpectation.ofAssignment σ d)

/-- **Hierarchy monotonicity (`SoS_d` refines `SA_d`)**: `sosOpt d ≤ saOpt d`. -/
theorem sosOpt_le_saOpt [Nonempty D] (sem : Rel → List D → Bool) (F : CSP Rel V) {d : ℕ}
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d) :
    sosOpt sem F d ≤ saOpt sem F d hF := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  refine csSup_le ⟨_, ⟨SoSPseudoExpectation.ofAssignment (fun _ => d₀) d, rfl⟩⟩ ?_
  rintro v ⟨E, rfl⟩
  rw [← E.toSheraliAdams_cspValue sem F hF]
  exact sa_cspValue_le_saOpt sem F hF E.toSheraliAdams

/-- **Soundness of Sherali–Adams optimum**: `cspOpt ≤ saOpt r`. -/
theorem cspOpt_le_saOpt [Nonempty D] (sem : Rel → List D → Bool) (F : CSP Rel V) {r : ℕ}
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    cspOpt sem F ≤ saOpt sem F r hF :=
  (cspOpt_le_sosOpt sem F hF).trans (sosOpt_le_saOpt sem F hF)

/-- **SoS hierarchy monotonicity in degree**: `d₁ ≤ d₂ → sosOpt d₂ ≤ sosOpt d₁`. -/
theorem sosOpt_antitone [Nonempty D] (sem : Rel → List D → Bool) (F : CSP Rel V) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d₁) :
    sosOpt sem F d₂ ≤ sosOpt sem F d₁ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  refine csSup_le ⟨_, ⟨SoSPseudoExpectation.ofAssignment (fun _ => d₀) d₂, rfl⟩⟩ ?_
  rintro v ⟨E, rfl⟩
  exact sos_cspValue_le_sosOpt sem F hF (E.restrictDegree hd)

/-- **Sherali–Adams hierarchy monotonicity in level**: `r₁ ≤ r₂ → saOpt r₂ ≤ saOpt r₁`. -/
theorem saOpt_antitone [Nonempty D] (sem : Rel → List D → Bool) (F : CSP Rel V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hF₁ : ∀ c ∈ F, c.scope.toFinset.card ≤ r₁)
    (hF₂ : ∀ c ∈ F, c.scope.toFinset.card ≤ r₂) :
    saOpt sem F r₂ hF₂ ≤ saOpt sem F r₁ hF₁ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  refine csSup_le ⟨_, ⟨SheraliAdams.ofAssignment (fun _ => d₀) r₂, rfl⟩⟩ ?_
  rintro v ⟨μ, rfl⟩
  exact sa_cspValue_le_saOpt sem F hF₁ (μ.restrictLevel hr)

/-- **Exactness of level-`|V|` Sherali–Adams**: `saOpt |V| = cspOpt`. -/
theorem saOpt_eq_cspOpt_of_card_le [Fintype V] [Nonempty D] (sem : Rel → List D → Bool)
    (F : CSP Rel V) {r : ℕ} (hr : Fintype.card V ≤ r)
    (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r) :
    saOpt sem F r hF = cspOpt sem F := by
  refine le_antisymm ?_ (cspOpt_le_saOpt sem F hF)
  obtain ⟨d₀⟩ := ‹Nonempty D›
  refine csSup_le ⟨_, ⟨SheraliAdams.ofAssignment (fun _ => d₀) r, rfl⟩⟩ ?_
  rintro v ⟨μ, rfl⟩
  obtain ⟨σ, hσ⟩ := μ.exists_assignment_cspValue_ge_of_card_le hr sem F hF
  exact hσ.trans (cspValue_le_cspOpt sem F σ)

/-- **Exactness of degree-`2|V|` Sum-of-Squares**: `sosOpt |V| = cspOpt`. -/
theorem sosOpt_eq_cspOpt_of_card_le [Fintype V] [Nonempty D] (sem : Rel → List D → Bool)
    (F : CSP Rel V) {d : ℕ} (hd : Fintype.card V ≤ d) :
    sosOpt sem F d = cspOpt sem F := by
  have hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d := fun c _ => (Finset.card_le_univ _).trans hd
  refine le_antisymm ?_ (cspOpt_le_sosOpt sem F hF)
  calc
    sosOpt sem F d ≤ saOpt sem F d hF := sosOpt_le_saOpt sem F hF
    _ = cspOpt sem F := saOpt_eq_cspOpt_of_card_le sem F hd hF

end RealOptima

/-! ### Uniform-extension local-consistency criterion for Sherali–Adams integrality gaps -/

section UniformLocalConsistency

variable {V D : Type*} [DecidableEq V] [Fintype D] [DecidableEq D]

/-- A **uniform-extension local-consistency family** at level `r`: for every scope `S` of size at
most `r`, a finite set `allowed S hS` of locally valid partial assignments `S → D` that is nonempty
on `∅`, closed under restriction to subsets, and has a uniform positive one-step extension count
when adding any fresh variable `v ∉ S`. -/
structure UniformLocalFamily (V D : Type*) [DecidableEq V] [Fintype D] [DecidableEq D]
    (r : ℕ) where
  /-- Locally valid partial assignments on each scope of cardinality at most `r`. -/
  allowed : ∀ (S : Finset V), S.card ≤ r → Finset (S → D)
  /-- The empty scope admits at least one (hence the unique) partial assignment. -/
  empty_nonempty : (allowed ∅ (Nat.zero_le r)).Nonempty
  /-- Downward closure under restriction to subsets. -/
  restrict_mem : ∀ {T S : Finset V} (hTS : T ⊆ S) (hS : S.card ≤ r) {α : S → D},
    α ∈ allowed S hS → restrictLocal hTS α ∈ allowed T ((Finset.card_le_card hTS).trans hS)
  /-- Regular one-step extension: extending `S` by `v ∉ S` produces the same positive number of
  extensions for every `β ∈ allowed S`. -/
  uniform_extend : ∀ (S : Finset V) (v : V), v ∉ S → ∀ (hS : (insert v S).card ≤ r),
    ∃ k : ℕ, 0 < k ∧ ∀ β ∈ allowed S ((Finset.card_le_card (Finset.subset_insert v S)).trans hS),
      ((allowed (insert v S) hS).filter
        (fun α => restrictLocal (Finset.subset_insert v S) α = β)).card = k

namespace UniformLocalFamily

variable {r : ℕ}

/-- Every scope of size at most `r` has a nonempty set of locally valid partial assignments. -/
theorem card_pos (L : UniformLocalFamily V D r) (S : Finset V) (hS : S.card ≤ r) :
    0 < (L.allowed S hS).card := by
  induction S using Finset.induction_on with
  | empty =>
    exact Finset.card_pos.2 L.empty_nonempty
  | @insert v S' hv ih =>
    have hsub : S' ⊆ insert v S' := Finset.subset_insert v S'
    have hS' : S'.card ≤ r := (Finset.card_le_card hsub).trans hS
    obtain ⟨β, hβ⟩ := Finset.card_pos.1 (ih hS')
    obtain ⟨k, hk_pos, hk⟩ := L.uniform_extend S' v hv hS
    have hle :
        ((L.allowed (insert v S') hS).filter (fun α => restrictLocal hsub α = β)).card ≤
          (L.allowed (insert v S') hS).card :=
      Finset.card_filter_le _ _
    have heq := hk β hβ
    omega

private theorem card_insert_eq (L : UniformLocalFamily V D r) {S : Finset V} {v : V}
    (hS : (insert v S).card ≤ r) {k : ℕ}
    (hk : ∀ β ∈ L.allowed S ((Finset.card_le_card (Finset.subset_insert v S)).trans hS),
      ((L.allowed (insert v S) hS).filter
        (fun α => restrictLocal (Finset.subset_insert v S) α = β)).card = k) :
    (L.allowed (insert v S) hS).card =
      (L.allowed S ((Finset.card_le_card (Finset.subset_insert v S)).trans hS)).card * k := by
  have hsub : S ⊆ insert v S := Finset.subset_insert v S
  have hS' : S.card ≤ r := (Finset.card_le_card hsub).trans hS
  have hmaps : ∀ α ∈ L.allowed (insert v S) hS, restrictLocal hsub α ∈ L.allowed S hS' :=
    fun α hα => L.restrict_mem hsub hS hα
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ β ∈ L.allowed S hS',
        ((L.allowed (insert v S) hS).filter (fun α => restrictLocal hsub α = β)).card
      = ∑ _β ∈ L.allowed S hS', k := Finset.sum_congr rfl fun β hβ => hk β hβ
    _ = (L.allowed S hS').card * k := by simp

private theorem single_step_marginal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : UniformLocalFamily V D r) {S : Finset V} {v : V} (hv : v ∉ S)
    (hS : (insert v S).card ≤ r) (β : S → D) :
    ∑ α ∈ Finset.univ.filter
        (fun α : ↥(insert v S) → D => restrictLocal (Finset.subset_insert v S) α = β),
      (if α ∈ L.allowed (insert v S) hS then ((L.allowed (insert v S) hS).card : K)⁻¹ else 0) =
    if β ∈ L.allowed S ((Finset.card_le_card (Finset.subset_insert v S)).trans hS) then
      ((L.allowed S ((Finset.card_le_card (Finset.subset_insert v S)).trans hS)).card : K)⁻¹
    else 0 := by
  have hsub : S ⊆ insert v S := Finset.subset_insert v S
  have hS' : S.card ≤ r := (Finset.card_le_card hsub).trans hS
  have hfilt :
      ∑ α ∈ Finset.univ.filter (fun α : ↥(insert v S) → D => restrictLocal hsub α = β),
        (if α ∈ L.allowed (insert v S) hS then ((L.allowed (insert v S) hS).card : K)⁻¹ else 0) =
      (((L.allowed (insert v S) hS).filter (fun α => restrictLocal hsub α = β)).card : K) *
        ((L.allowed (insert v S) hS).card : K)⁻¹ := by
    rw [← Finset.sum_filter]
    have heq :
        (Finset.univ.filter (fun α : ↥(insert v S) → D => restrictLocal hsub α = β)).filter
          (fun α => α ∈ L.allowed (insert v S) hS) =
        (L.allowed (insert v S) hS).filter (fun α => restrictLocal hsub α = β) := by
      ext α
      simp [and_comm]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt]
  obtain ⟨k, hk_pos, hk⟩ := L.uniform_extend S v hv hS
  by_cases hβ : β ∈ L.allowed S hS'
  · simp only [hβ, ↓reduceIte]
    rw [hk β hβ, L.card_insert_eq hS hk, Nat.cast_mul]
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
    have hcard0 : ((L.allowed S hS').card : K) ≠ 0 :=
      Nat.cast_ne_zero.2 (L.card_pos S hS').ne'
    rw [mul_inv, mul_comm ((L.allowed S hS').card : K)⁻¹ (k : K)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hk0, one_mul]
  · simp only [hβ, ↓reduceIte]
    have hempty :
        (L.allowed (insert v S) hS).filter (fun α => restrictLocal hsub α = β) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro α hα hres
      exact hβ (hres ▸ L.restrict_mem hsub hS hα)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

private theorem marginal_of_sdiff_card {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (L : UniformLocalFamily V D r) :
    ∀ (n : ℕ) {T S : Finset V} (hTS : T ⊆ S) (hS : S.card ≤ r), (S \ T).card = n →
      ∀ (β : T → D),
        ∑ α ∈ Finset.univ.filter (fun α : S → D => restrictLocal hTS α = β),
          (if α ∈ L.allowed S hS then ((L.allowed S hS).card : K)⁻¹ else 0) =
        if β ∈ L.allowed T ((Finset.card_le_card hTS).trans hS) then
          ((L.allowed T ((Finset.card_le_card hTS).trans hS)).card : K)⁻¹
        else 0 := by
  intro n
  induction n with
  | zero =>
    intro T S hTS hS hcard β
    have hsdiff : S \ T = ∅ := Finset.card_eq_zero.1 hcard
    have heq : T = S := Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.1 hsdiff)
    subst heq
    have hfilt : Finset.univ.filter (fun α : T → D => restrictLocal hTS α = β) = {β} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rfl
    rw [hfilt, Finset.sum_singleton]
  | succ n ih =>
    intro T S hTS hS hcard β
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (S \ T).card)
    have hvS : v ∈ S := (Finset.mem_sdiff.1 hv).1
    have hvT : v ∉ T := (Finset.mem_sdiff.1 hv).2
    generalize hS'_eq : S.erase v = S'
    have hvS' : v ∉ S' := hS'_eq ▸ Finset.notMem_erase v S
    have hinsert : insert v S' = S := hS'_eq ▸ Finset.insert_erase hvS
    subst hinsert
    have hTS' : T ⊆ S' := fun x hx => by
      have hxS : x ∈ insert v S' := hTS hx
      rcases Finset.mem_insert.1 hxS with rfl | hx'
      · exact (hvT hx).elim
      · exact hx'
    have hsub : S' ⊆ insert v S' := Finset.subset_insert v S'
    have hS' : S'.card ≤ r := (Finset.card_le_card hsub).trans hS
    have hsdiff_card : (S' \ T).card = n := by
      have h1 : (insert v S' \ T) = insert v (S' \ T) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxT⟩
        · rintro (rfl | ⟨hx, hxT⟩)
          · exact ⟨Or.inl rfl, hvT⟩
          · exact ⟨Or.inr hx, hxT⟩
      have hv_not : v ∉ S' \ T := fun h => hvS' (Finset.mem_sdiff.1 h).1
      rw [h1, Finset.card_insert_of_notMem hv_not] at hcard
      omega
    have hmaps :
        ∀ α ∈ Finset.univ.filter (fun α : ↥(insert v S') → D => restrictLocal hTS α = β),
          restrictLocal hsub α ∈ Finset.univ.filter
            (fun γ : S' → D => restrictLocal hTS' γ = β) := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hinner :
        ∀ γ ∈ Finset.univ.filter (fun γ : S' → D => restrictLocal hTS' γ = β),
          ∑ α ∈ (Finset.univ.filter (fun α : ↥(insert v S') → D => restrictLocal hTS α = β)).filter
              (fun α => restrictLocal hsub α = γ),
            (if α ∈ L.allowed (insert v S') hS then
              ((L.allowed (insert v S') hS).card : K)⁻¹ else 0) =
          if γ ∈ L.allowed S' hS' then ((L.allowed S' hS').card : K)⁻¹ else 0 := by
      intro γ hγ
      have hγβ : restrictLocal hTS' γ = β := (Finset.mem_filter.1 hγ).2
      have hfeq :
          (Finset.univ.filter (fun α : ↥(insert v S') → D => restrictLocal hTS α = β)).filter
            (fun α => restrictLocal hsub α = γ) =
          Finset.univ.filter (fun α : ↥(insert v S') → D => restrictLocal hsub α = γ) := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hres
        calc
          restrictLocal hTS α = restrictLocal hTS' (restrictLocal hsub α) := rfl
          _ = restrictLocal hTS' γ := congrArg (restrictLocal hTS') hres
          _ = β := hγβ
      rw [hfeq]
      exact L.single_step_marginal hvS' hS γ
    rw [Finset.sum_congr rfl hinner]
    exact ih hTS' hS' hsdiff_card β

/-- **Uniform-extension local-consistency criterion for Sherali–Adams**: assigning the uniform
distribution on `L.allowed S hS` for every `#S ≤ r` yields a valid level-`r` Sherali–Adams LP
solution over any linearly ordered field `K`. -/
noncomputable def toSheraliAdams (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : UniformLocalFamily V D r) : SheraliAdams V D K r where
  prob S hS α := if α ∈ L.allowed S hS then ((L.allowed S hS).card : K)⁻¹ else 0
  nonneg S hS α := by
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  sum_eq_one S hS := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun α : S → D => α ∈ L.allowed S hS) = L.allowed S hS := by
      ext α; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (L.card_pos S hS).ne')
  marginal_eq hTS hS β := L.marginal_of_sdiff_card _ hTS hS rfl β

/-- If every locally allowed assignment on each constraint scope satisfies that constraint, then
`L.toSheraliAdams K` satisfies the CSP and achieves value `F.length`. -/
theorem toSheraliAdams_satisfies {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Rel : Type*} (L : UniformLocalFamily V D r) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r)
    (hloc : ∀ c (hc : c ∈ F), ∀ α ∈ L.allowed c.scope.toFinset (hF c hc),
      evalLocal sem c Subset.rfl α = true) :
    (L.toSheraliAdams K).Satisfies sem F hF := by
  intro c hc
  rw [(L.toSheraliAdams K).constraintProb_eq_one_iff]
  intro α hα
  unfold toSheraliAdams
  dsimp only
  split_ifs with hmem
  · exact absurd (hloc c hc α hmem) (by simp [hα])
  · rfl

theorem toSheraliAdams_cspValue {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Rel : Type*} (L : UniformLocalFamily V D r) (sem : Rel → List D → Bool)
    (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r)
    (hloc : ∀ c (hc : c ∈ F), ∀ α ∈ L.allowed c.scope.toFinset (hF c hc),
      evalLocal sem c Subset.rfl α = true) :
    (L.toSheraliAdams K).cspValue sem F hF = (F.length : K) :=
  ((L.toSheraliAdams K).cspValue_eq_length_iff sem F hF).2
    (L.toSheraliAdams_satisfies sem F hF hloc)

/-- **Local-consistency integrality gap theorem for Sherali–Adams over `ℝ`**: if a CSP has
integer value at most `B < F.length` yet admits a level-`r` uniform-extension family locally
satisfying every constraint, then `cspOpt sem F ≤ B < F.length = saOpt sem F r hF`. -/
theorem integrality_gap_real [Nonempty D] {Rel : Type*} (L : UniformLocalFamily V D r)
    (sem : Rel → List D → Bool) (F : CSP Rel V) (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ r)
    (hloc : ∀ c (hc : c ∈ F), ∀ α ∈ L.allowed c.scope.toFinset (hF c hc),
      evalLocal sem c Subset.rfl α = true)
    {B : ℝ} (hB : ∀ σ : V → D, cspValue ℝ sem F σ ≤ B) (hgap : B < (F.length : ℝ)) :
    cspOpt sem F ≤ B ∧ saOpt sem F r hF = (F.length : ℝ) ∧
      cspOpt sem F < saOpt sem F r hF := by
  have hcopt : cspOpt sem F ≤ B := cspOpt_le_of_forall_le hB
  have hsa : saOpt sem F r hF = (F.length : ℝ) := by
    refine le_antisymm (saOpt_le_length sem F hF) ?_
    rw [← L.toSheraliAdams_cspValue (K := ℝ) sem F hF hloc]
    exact sa_cspValue_le_saOpt sem F hF (L.toSheraliAdams ℝ)
  exact ⟨hcopt, hsa, by linarith⟩

end UniformLocalFamily

end UniformLocalConsistency

/-! ### Bounded-width parity local-consistency criterion and linear-level gaps -/

section ParityLocalConsistency

section SignPullback

section SignHom

variable {V K : Type*} [Field K]

/-- The degree-preserving `±1`-to-one-hot algebra homomorphism sending `X (v, false) ↦ (1 + X v)/2`
and `X (v, true) ↦ (1 - X v)/2`. -/
noncomputable def oneHotToSignHom (V K : Type*) [Field K] :
    MvPolynomial (V × Bool) K →ₐ[K] MvPolynomial V K :=
  MvPolynomial.aeval fun p =>
    if p.2 then C (2 : K)⁻¹ * (1 - X p.1) else C (2 : K)⁻¹ * (1 + X p.1)

@[simp] theorem oneHotToSignHom_X_false (v : V) :
    oneHotToSignHom V K (X (v, false)) = C (2 : K)⁻¹ * (1 + X v) := by
  simp [oneHotToSignHom]

@[simp] theorem oneHotToSignHom_X_true (v : V) :
    oneHotToSignHom V K (X (v, true)) = C (2 : K)⁻¹ * (1 - X v) := by
  simp [oneHotToSignHom]

theorem totalDegree_oneHotToSignHom_X_le (p : V × Bool) :
    (oneHotToSignHom V K (X p)).totalDegree ≤ 1 := by
  rcases p with ⟨v, b⟩
  have hX : (X v : MvPolynomial V K).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans (by simp)
  cases b
  · rw [oneHotToSignHom_X_false]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_add _ _).trans (max_le (by simp) hX)
  · rw [oneHotToSignHom_X_true]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (by simp) hX)

/-- `oneHotToSignHom` does not increase total degree. -/
theorem totalDegree_oneHotToSignHom_le (p : MvPolynomial (V × Bool) K) :
    (oneHotToSignHom V K p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [monomial_eq, map_mul, algHom_C, ← C_eq_algebraMap]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ x ∈ m.support, (oneHotToSignHom V K (X x ^ m x)).totalDegree
      ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum fun x _ => by
        rw [map_pow]
        exact (totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (m x) (totalDegree_oneHotToSignHom_X_le (K := K) x))
    _ = m.degree := by rfl
    _ ≤ p.totalDegree := le_totalDegree hm

end SignHom

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem oneHotToSignHom_boolAxiom (v : V) (b : Bool) :
    oneHotToSignHom V K (oneHotBoolAxiom v b) = C (4 : K)⁻¹ * (X v ^ 2 - 1) := by
  have h4 : (C (2 : K)⁻¹ : MvPolynomial V K) ^ 2 = C (4 : K)⁻¹ := by
    rw [← map_pow]
    congr 1
    norm_num
  have h24 : (C (2 : K)⁻¹ : MvPolynomial V K) = 2 * C (4 : K)⁻¹ := by
    rw [← map_ofNat C 2, ← map_mul]
    congr 1
    norm_num
  cases b
  · simp only [oneHotBoolAxiom, map_sub, map_pow, oneHotToSignHom_X_false]
    calc
      (C (2 : K)⁻¹ * (1 + X v)) ^ 2 - C (2 : K)⁻¹ * (1 + X v)
        = (C (2 : K)⁻¹) ^ 2 * (1 + X v) ^ 2 - C (2 : K)⁻¹ * (1 + X v) := by ring
      _ = C (4 : K)⁻¹ * (1 + X v) ^ 2 - (2 * C (4 : K)⁻¹) * (1 + X v) := by rw [h4, h24]
      _ = C (4 : K)⁻¹ * (X v ^ 2 - 1) := by ring
  · simp only [oneHotBoolAxiom, map_sub, map_pow, oneHotToSignHom_X_true]
    calc
      (C (2 : K)⁻¹ * (1 - X v)) ^ 2 - C (2 : K)⁻¹ * (1 - X v)
        = (C (2 : K)⁻¹) ^ 2 * (1 - X v) ^ 2 - C (2 : K)⁻¹ * (1 - X v) := by ring
      _ = C (4 : K)⁻¹ * (1 - X v) ^ 2 - (2 * C (4 : K)⁻¹) * (1 - X v) := by rw [h4, h24]
      _ = C (4 : K)⁻¹ * (X v ^ 2 - 1) := by ring

theorem oneHotToSignHom_exclAxiom (v : V) {a b : Bool} (hab : a ≠ b) :
    oneHotToSignHom V K (oneHotExclAxiom v a b) = -C (4 : K)⁻¹ * (X v ^ 2 - 1) := by
  have h4 : (C (2 : K)⁻¹ : MvPolynomial V K) ^ 2 = C (4 : K)⁻¹ := by
    rw [← map_pow]
    congr 1
    norm_num
  cases a <;> cases b
  · exact (hab rfl).elim
  · simp only [oneHotExclAxiom, map_mul, oneHotToSignHom_X_false, oneHotToSignHom_X_true]
    calc
      C (2 : K)⁻¹ * (1 + X v) * (C (2 : K)⁻¹ * (1 - X v))
        = (C (2 : K)⁻¹) ^ 2 * (1 - X v ^ 2) := by ring
      _ = C (4 : K)⁻¹ * (1 - X v ^ 2) := by rw [h4]
      _ = -C (4 : K)⁻¹ * (X v ^ 2 - 1) := by ring
  · simp only [oneHotExclAxiom, map_mul, oneHotToSignHom_X_true, oneHotToSignHom_X_false]
    calc
      C (2 : K)⁻¹ * (1 - X v) * (C (2 : K)⁻¹ * (1 + X v))
        = (C (2 : K)⁻¹) ^ 2 * (1 - X v ^ 2) := by ring
      _ = C (4 : K)⁻¹ * (1 - X v ^ 2) := by rw [h4]
      _ = -C (4 : K)⁻¹ * (X v ^ 2 - 1) := by ring
  · exact (hab rfl).elim

theorem oneHotToSignHom_sumAxiom (v : V) :
    oneHotToSignHom V K (oneHotSumAxiom v) = 0 := by
  have h2 : (C (2 : K)⁻¹ : MvPolynomial V K) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  simp only [oneHotSumAxiom, oneHotSum, Fintype.sum_bool, map_sub, map_add, map_one,
    oneHotToSignHom_X_true, oneHotToSignHom_X_false]
  calc
    C (2 : K)⁻¹ * (1 - X v) + C (2 : K)⁻¹ * (1 + X v) - 1
      = C (2 : K)⁻¹ * 2 - 1 := by ring
    _ = 0 := by rw [h2, sub_self]

/-- **Pullback of a `±1` Sum-of-Squares pseudo-expectation to one-hot variables**: any degree-`2d`
`Cslib.Logic.PL.SOS.PseudoExpectation` annihilating `X v ^ 2 - 1` pulls back along
`oneHotToSignHom` to a `SoSPseudoExpectation V Bool K d`. -/
noncomputable def SoSPseudoExpectation.ofSignPseudoExpectation {F : List (MvPolynomial V K)}
    {d : ℕ} (E : SOS.PseudoExpectation F (2 * d))
    (hsign : ∀ v : V, (X v ^ 2 - 1 : MvPolynomial V K) ∈ F) :
    SoSPseudoExpectation V Bool K d where
  toLinearMap := E.toLinearMap.comp (oneHotToSignHom V K).toLinearMap
  map_one := by
    change E.toLinearMap (oneHotToSignHom V K 1) = 1
    rw [_root_.map_one, E.map_one]
  map_sq_nonneg p hp := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_pow]
    exact E.map_sq_nonneg (oneHotToSignHom V K p)
      (Nat.mul_le_mul_left 2 ((totalDegree_oneHotToSignHom_le p).trans hp))
  map_mul_bool_eq_zero v a q hq := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    have heq :
        oneHotToSignHom V K (q * oneHotBoolAxiom v a) =
          (oneHotToSignHom V K q * C (4 : K)⁻¹) * (X v ^ 2 - 1) := by
      rw [map_mul, oneHotToSignHom_boolAxiom, mul_assoc]
    rw [heq]
    exact E.map_mul_eq_zero (X v ^ 2 - 1) (hsign v) _
      (heq ▸ (totalDegree_oneHotToSignHom_le _).trans hq)
  map_mul_excl_eq_zero v {a b} hab q hq := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    have heq :
        oneHotToSignHom V K (q * oneHotExclAxiom v a b) =
          (oneHotToSignHom V K q * (-C (4 : K)⁻¹)) * (X v ^ 2 - 1) := by
      rw [map_mul, oneHotToSignHom_exclAxiom v hab, mul_assoc]
    rw [heq]
    exact E.map_mul_eq_zero (X v ^ 2 - 1) (hsign v) _
      (heq ▸ (totalDegree_oneHotToSignHom_le _).trans hq)
  map_mul_sum_eq_zero v q _ := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      oneHotToSignHom_sumAxiom, mul_zero, LinearMap.map_zero]

@[simp] theorem SoSPseudoExpectation.ofSignPseudoExpectation_apply {F : List (MvPolynomial V K)}
    {d : ℕ} (E : SOS.PseudoExpectation F (2 * d))
    (hsign : ∀ v : V, (X v ^ 2 - 1 : MvPolynomial V K) ∈ F) (p : MvPolynomial (V × Bool) K) :
    SoSPseudoExpectation.ofSignPseudoExpectation E hsign p =
      E.toLinearMap (oneHotToSignHom V K p) := by
  simp [SoSPseudoExpectation.ofSignPseudoExpectation]

end SignPullback

/-! #### Parity systems as Boolean CSPs and bounded-width local consistency -/

section ParityCSP

section ParityCSPBasic

variable {V : Type*}

/-- View a parity equation `⊕_{i ∈ S} x_i = b` as a Boolean CSP constraint under `CSP.paritySem`.
-/
noncomputable def parityEquationToConstraint (e : ParityEquation V) : Constraint Bool V :=
  ⟨e.rhs, e.vars.toList⟩

/-- View a parity system `P` as a Boolean CSP instance under `CSP.paritySem`. -/
noncomputable def paritySystemToCSP (P : ParitySystem V) : CSP Bool V :=
  P.map parityEquationToConstraint

@[simp] theorem length_paritySystemToCSP (P : ParitySystem V) :
    (paritySystemToCSP P).length = P.length := by
  simp [paritySystemToCSP]

private theorem foldl_xor_init (b : Bool) (bs : List Bool) :
    bs.foldl Bool.xor b = (b ^^ bs.foldl Bool.xor false) := by
  induction bs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ x), ih x, Bool.xor_assoc]

private theorem foldl_xor_map_nodup [DecidableEq V] {l : List V} (hl : l.Nodup) (σ : V → Bool) :
    (l.map σ).foldl Bool.xor false = Cslib.parityOn l.toFinset σ := by
  induction l with
  | nil => simp [Cslib.parityOn]
  | cons v vs ih =>
    have hnot : v ∉ vs := (List.nodup_cons.1 hl).1
    have hvs : vs.Nodup := (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldl_cons, Bool.false_xor, List.toFinset_cons]
    rw [foldl_xor_init, ih hvs]
    have hnot' : v ∉ vs.toFinset := by simpa using hnot
    have hdisj : Disjoint ({v} : Finset V) vs.toFinset := Finset.disjoint_singleton_left.2 hnot'
    rw [← Finset.singleton_union, Cslib.parityOn_union hdisj, Cslib.parityOn_singleton]

/-- Evaluating `parityEquationToConstraint e` under `CSP.paritySem` checks `parityOn e.vars σ =
e.rhs`. -/
theorem eval_parityEquationToConstraint (e : ParityEquation V) (σ : V → Bool) :
    (parityEquationToConstraint e).eval CSP.paritySem σ =
      decide (Cslib.parityOn e.vars σ = e.rhs) := by
  classical
  unfold Constraint.eval CSP.paritySem parityEquationToConstraint
  rw [foldl_xor_map_nodup e.vars.nodup_toList, Finset.toList_toFinset]
  cases Cslib.parityOn e.vars σ <;> cases e.rhs <;> rfl

/-- `paritySystemToCSP P` is satisfiable under `CSP.paritySem` iff `P` has a solution. -/
theorem satisfiable_paritySystemToCSP_iff (P : ParitySystem V) :
    CSP.Satisfiable CSP.paritySem (paritySystemToCSP P) ↔ ∃ σ, P.Holds σ := by
  unfold CSP.Satisfiable CSP.eval ParitySystem.Holds paritySystemToCSP
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun e he => ?_⟩
    have hmem := List.all_eq_true.1 hσ _ (List.mem_map.2 ⟨e, he, rfl⟩)
    rw [eval_parityEquationToConstraint] at hmem
    exact of_decide_eq_true hmem
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, List.all_eq_true.2 fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    rw [eval_parityEquationToConstraint, hσ e he]
    simp

end ParityCSPBasic

variable {V : Type*} [DecidableEq V]

@[simp] theorem scope_toFinset_parityEquationToConstraint (e : ParityEquation V) :
    (parityEquationToConstraint e).scope.toFinset = e.vars := by
  simp [parityEquationToConstraint]

private theorem evalLocal_parityEquationToConstraint (e : ParityEquation V)
    (α : ↥(parityEquationToConstraint e).scope.toFinset → Bool) :
    evalLocal CSP.paritySem (parityEquationToConstraint e) Subset.rfl α =
      decide (Cslib.parityOn e.vars
        (fun v => if hv : v ∈ e.vars then
          α ⟨v, by simpa [scope_toFinset_parityEquationToConstraint] using hv⟩
        else false) = e.rhs) := by
  let σ : V → Bool := fun v =>
    if hv : v ∈ e.vars then
      α ⟨v, by simpa [scope_toFinset_parityEquationToConstraint] using hv⟩
    else false
  have hα : α = fun i : ↥(parityEquationToConstraint e).scope.toFinset => σ i.1 := by
    funext i
    have hi : i.1 ∈ e.vars := by simpa [scope_toFinset_parityEquationToConstraint] using i.2
    simp [σ, hi]
  conv_lhs => rw [hα]
  rw [evalLocal_restrict, eval_parityEquationToConstraint]

private theorem oneHotToSignHom_parityIndicatorSum {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (S : Finset V) (b : Bool) :
    oneHotToSignHom V K
      (∑ α : S → Bool,
        if Cslib.parityOn S (fun v => if hv : v ∈ S then α ⟨v, hv⟩ else false) = b then
          localIndicator (R := K) S α
        else 0) =
    C (2 : K)⁻¹ * (1 + C ((-1 : K) ^ b.toNat) * ∏ i ∈ S, X i) := by
  have h2 : (C (2 : K)⁻¹ : MvPolynomial V K) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  induction S using Finset.induction_on generalizing b with
  | empty =>
    have huniv : (Finset.univ : Finset (↥(∅ : Finset V) → Bool)) =
        {fun x => (Finset.notMem_empty x.1 x.2).elim} := by
      ext α
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext x
      exact (Finset.notMem_empty x.1 x.2).elim
    rw [huniv, Finset.sum_singleton, Cslib.parityOn_empty, Finset.prod_empty, mul_one]
    cases b
    · simp only [↓reduceIte, localIndicator_empty, map_one, Bool.toNat_false, pow_zero]
      calc
        (1 : MvPolynomial V K) = C (2 : K)⁻¹ * 2 := h2.symm
        _ = C (2 : K)⁻¹ * (1 + 1) := by ring
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, Bool.toNat_true, pow_one, map_neg,
        map_one]
      ring
  | @insert v S' hv ih =>
    let e : (Bool × (S' → Bool)) ≃ (↥(insert v S') → Bool) :=
      { toFun := fun p i =>
          if hi : i.1 = v then p.1
          else p.2 ⟨i.1, (Finset.mem_insert.1 i.2).resolve_left hi⟩
        invFun := fun α =>
          (α ⟨v, Finset.mem_insert_self v S'⟩, fun i => α ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun ⟨c, β⟩ => Prod.ext (by simp) (funext fun i => by
          have hne : i.1 ≠ v := fun h => hv (h ▸ i.2)
          simp [hne])
        right_inv := fun α => by
          funext i
          dsimp only
          split_ifs with hi
          · congr 1; exact Subtype.ext hi.symm
          · rfl }
    have hpar (c : Bool) (β : S' → Bool) :
        Cslib.parityOn (insert v S')
            (fun w => if hw : w ∈ insert v S' then e (c, β) ⟨w, hw⟩ else false) =
          (c ^^ Cslib.parityOn S' (fun w => if hw : w ∈ S' then β ⟨w, hw⟩ else false)) := by
      let σ : V → Bool := fun w => if hw : w ∈ insert v S' then e (c, β) ⟨w, hw⟩ else false
      have hdisj : Disjoint ({v} : Finset V) S' := Finset.disjoint_singleton_left.2 hv
      change Cslib.parityOn (insert v S') σ = _
      rw [← Finset.singleton_union, Cslib.parityOn_union hdisj, Cslib.parityOn_singleton]
      have hv_val : σ v = c := by simp [σ, e]
      rw [hv_val]
      congr 1
      refine Cslib.parityOn_congr fun w hw => ?_
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [σ, e, hw, hne]
    have hind (c : Bool) (β : S' → Bool) :
        localIndicator (R := K) (insert v S') (e (c, β)) =
          X (v, c) * localIndicator S' β := by
      unfold localIndicator
      rw [Finset.attach_insert, Finset.prod_insert (by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
        have hval : j.1 = v := congrArg Subtype.val hj
        exact hv (hval ▸ j.2))]
      have hv_eq : e (c, β) ⟨v, Finset.mem_insert_self v S'⟩ = c := by simp [e]
      rw [hv_eq]
      congr 1
      refine Finset.prod_bij (fun x hx => ⟨x.1, by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hx
        have hval : j.1 = x.1 := congrArg Subtype.val hj
        exact hval ▸ j.2⟩) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_attach S' _
      · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro j _
        exact ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
          Finset.mem_image.2 ⟨j, Finset.mem_attach S' j, rfl⟩, rfl⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        have hne : j.1 ≠ v := fun h => hv (h ▸ j.2)
        simp [e, hne]
    have hsplit :
        (∑ α : ↥(insert v S') → Bool,
          if Cslib.parityOn (insert v S')
              (fun w => if hw : w ∈ insert v S' then α ⟨w, hw⟩ else false) = b then
            localIndicator (R := K) (insert v S') α
          else 0) =
        X (v, false) * (∑ β : S' → Bool,
          if Cslib.parityOn S' (fun w => if hw : w ∈ S' then β ⟨w, hw⟩ else false) = b then
            localIndicator (R := K) S' β
          else 0) +
        X (v, true) * (∑ β : S' → Bool,
          if Cslib.parityOn S' (fun w => if hw : w ∈ S' then β ⟨w, hw⟩ else false) = !b then
            localIndicator (R := K) S' β
          else 0) := by
      have heqv := Fintype.sum_equiv e
        (fun p : Bool × (S' → Bool) =>
          if Cslib.parityOn (insert v S')
              (fun w => if hw : w ∈ insert v S' then e p ⟨w, hw⟩ else false) = b then
            localIndicator (R := K) (insert v S') (e p)
          else 0)
        (fun α : ↥(insert v S') → Bool =>
          if Cslib.parityOn (insert v S')
              (fun w => if hw : w ∈ insert v S' then α ⟨w, hw⟩ else false) = b then
            localIndicator (R := K) (insert v S') α
          else 0)
        (fun _ => rfl)
      rw [← heqv]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hpar false β, Bool.false_xor, hind false β]
        split_ifs <;> simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hpar true β, Bool.true_xor, hind true β]
        cases Cslib.parityOn S' (fun w => if hw : w ∈ S' then β ⟨w, hw⟩ else false) <;>
          cases b <;> simp
    rw [hsplit, map_add, map_mul, map_mul, oneHotToSignHom_X_false, oneHotToSignHom_X_true,
      ih b, ih (!b), Finset.prod_insert hv]
    have hnot : ((-1 : K) ^ (!b).toNat) = -((-1 : K) ^ b.toNat) := by
      cases b <;> norm_num
    rw [hnot, map_neg]
    set s : MvPolynomial V K := C ((-1 : K) ^ b.toNat)
    set M : MvPolynomial V K := ∏ i ∈ S', X i
    calc
      C (2 : K)⁻¹ * (1 + X v) * (C (2 : K)⁻¹ * (1 + s * M)) +
          C (2 : K)⁻¹ * (1 - X v) * (C (2 : K)⁻¹ * (1 + -s * M))
        = C (2 : K)⁻¹ * ((C (2 : K)⁻¹ * 2) * (1 + s * (X v * M))) := by ring
      _ = C (2 : K)⁻¹ * (1 + s * (X v * M)) := by rw [h2, one_mul]

/-- The image of a parity constraint polynomial under `oneHotToSignHom` is
`1/2 * (1 + (-1)^b * ∏_{i ∈ e.vars} X_i)`. -/
theorem oneHotToSignHom_constraintPoly_parity {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e : ParityEquation V) :
    oneHotToSignHom V K (constraintPoly (R := K) CSP.paritySem (parityEquationToConstraint e)) =
      C (2 : K)⁻¹ * (1 + C ((-1 : K) ^ e.rhs.toNat) * ∏ i ∈ e.vars, X i) := by
  unfold constraintPoly
  let eqv : (↥(parityEquationToConstraint e).scope.toFinset → Bool) ≃ (↥e.vars → Bool) :=
    { toFun := fun α i => α ⟨i.1, by simp [scope_toFinset_parityEquationToConstraint]⟩
      invFun := fun α i => α ⟨i.1, by simpa [scope_toFinset_parityEquationToConstraint] using i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum :
      (∑ α : ↥(parityEquationToConstraint e).scope.toFinset → Bool,
        if evalLocal CSP.paritySem (parityEquationToConstraint e) Subset.rfl α then
          localIndicator (R := K) (parityEquationToConstraint e).scope.toFinset α
        else 0) =
      ∑ α : e.vars → Bool,
        if Cslib.parityOn e.vars
            (fun v => if hv : v ∈ e.vars then α ⟨v, hv⟩ else false) = e.rhs then
          localIndicator (R := K) e.vars α
        else 0 := by
    refine Fintype.sum_equiv eqv _ _ fun α => ?_
    rw [evalLocal_parityEquationToConstraint]
    have hcond :
        (decide (Cslib.parityOn e.vars
            (fun v => if hv : v ∈ e.vars then
              α ⟨v, by simpa [scope_toFinset_parityEquationToConstraint] using hv⟩
            else false) = e.rhs) = true) ↔
        (Cslib.parityOn e.vars
            (fun v => if hv : v ∈ e.vars then eqv α ⟨v, hv⟩ else false) = e.rhs) :=
      decide_eq_true_iff
    simp only [hcond]
    split_ifs
    · unfold localIndicator
      refine Finset.prod_bij (fun i _ => ⟨i.1, by
        simpa [scope_toFinset_parityEquationToConstraint] using i.2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_attach e.vars _
      · intro i₁ _ i₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro j _
        exact ⟨⟨j.1, by simp [scope_toFinset_parityEquationToConstraint]⟩,
          Finset.mem_attach _ _, rfl⟩
      · intro i _; rfl
    · rfl
  rw [hsum]
  exact oneHotToSignHom_parityIndicatorSum e.vars e.rhs

/-- **Bounded-width local-consistency criterion for Sum-of-Squares**: if width-`2d` XOR
derivations from a parity system `P` do not derive `0 = 1`, then pulling back
`ParitySystem.pseudoExpectation` produces a valid degree-`2d` `SoSPseudoExpectation V Bool K d`. -/
noncomputable def SoSPseudoExpectation.ofParitySystem [Fintype V] {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {P : ParitySystem V} {d : ℕ}
    (hP : ¬ P.Derives (2 * d) ∅ true) :
    SoSPseudoExpectation V Bool K d :=
  SoSPseudoExpectation.ofSignPseudoExpectation
    (ParitySystem.pseudoExpectation (R := K) hP)
    (ParitySystem.X_sq_sub_one_mem_toPolys P)

/-- Every parity constraint of width at most `2d` has pseudo-expectation `1` under
`ofParitySystem hP`. -/
theorem SoSPseudoExpectation.ofParitySystem_constraintPoly [Fintype V] {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {P : ParitySystem V} {d : ℕ}
    (hP : ¬ P.Derives (2 * d) ∅ true) {e : ParityEquation V} (he : e ∈ P)
    (hw : e.vars.card ≤ 2 * d) :
    SoSPseudoExpectation.ofParitySystem (K := K) hP
      (constraintPoly CSP.paritySem (parityEquationToConstraint e)) = 1 := by
  rw [ofParitySystem, ofSignPseudoExpectation_apply, oneHotToSignHom_constraintPoly_parity]
  rw [C_mul', LinearMap.map_smul, smul_eq_mul, _root_.map_add,
    (ParitySystem.pseudoExpectation (R := K) hP).map_one, C_mul',
    LinearMap.map_smul, smul_eq_mul, ParitySystem.pseudoExpectation_prod_X hP e.vars]
  have hder : P.Derives (2 * d) e.vars e.rhs := ParitySystem.Derives.mem he hw
  rw [ParitySystem.parityValue_eq_of_derives hP hder]
  have hsq : ((-1 : K) ^ e.rhs.toNat) * ((-1 : K) ^ e.rhs.toNat) = 1 := by
    cases e.rhs <;> norm_num
  rw [hsq]
  have h2 : (2 : K)⁻¹ * (1 + 1) = 1 := by norm_num
  exact h2

/-- If width-`2d` derivations from `P` do not derive `0 = 1` and every equation of `P` has width at
most `2d`, then `ofParitySystem hP` satisfies `paritySystemToCSP P` and achieves objective value
`P.length`. -/
theorem SoSPseudoExpectation.ofParitySystem_satisfies [Fintype V] {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {P : ParitySystem V} {d : ℕ}
    (hP : ¬ P.Derives (2 * d) ∅ true) (hw : ∀ e ∈ P, e.vars.card ≤ 2 * d) :
    (SoSPseudoExpectation.ofParitySystem (K := K) hP).Satisfies CSP.paritySem
      (paritySystemToCSP P) := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  exact ofParitySystem_constraintPoly hP he (hw e he)

theorem SoSPseudoExpectation.ofParitySystem_cspValue [Fintype V] {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {P : ParitySystem V} {d : ℕ}
    (hP : ¬ P.Derives (2 * d) ∅ true) (hw : ∀ e ∈ P, e.vars.card ≤ 2 * d) :
    SoSPseudoExpectation.ofParitySystem (K := K) hP
      (cspPoly CSP.paritySem (paritySystemToCSP P)) = (P.length : K) := by
  unfold cspPoly
  rw [SoSPseudoExpectation.map_list_sum, List.map_map]
  have hmap :
      ((paritySystemToCSP P).map
          (⇑(ofParitySystem (K := K) hP).toLinearMap ∘ constraintPoly CSP.paritySem)) =
        List.replicate P.length (1 : K) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
      have hlen : i < (paritySystemToCSP P).length := by simpa using h₂
      have hmem : (paritySystemToCSP P)[i]'hlen ∈ paritySystemToCSP P := List.getElem_mem hlen
      exact ofParitySystem_satisfies hP hw _ hmem
  rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]

/-- **Tseitin local-consistency integrality gap for both `SoS_d` and `SA_d`**: on any connected
multigraph with odd total charge, degree at most `d`, and minimum balanced cut exceeding `2d`, the
Tseitin parity CSP is unsatisfiable (`cspOpt ≤ |V| - 1`) yet admits degree-`2d` SoS and level-`d`
Sherali–Adams solutions achieving `|V|`. -/
theorem tseitin_sos_and_sa_integrality_gap {W E : Type*} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 W} {χ : W → Bool} {d : ℕ}
    (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hodd : Cslib.parityOn Finset.univ χ = true)
    (hdeg : ∀ w, (Multigraph.incidence ends w).card ≤ d)
    (hcut : 2 * d < Multigraph.minBalancedCut ends) :
    let F := paritySystemToCSP (ParitySystem.tseitin ends χ)
    have hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d := fun c hc => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      obtain ⟨w, rfl⟩ := ParitySystem.mem_tseitin.1 he
      simpa [scope_toFinset_parityEquationToConstraint] using hdeg w
    ¬ CSP.Satisfiable CSP.paritySem F ∧
    cspOpt CSP.paritySem F ≤ (Fintype.card W : ℝ) - 1 ∧
    sosOpt CSP.paritySem F d = (Fintype.card W : ℝ) ∧
    saOpt CSP.paritySem F d hF = (Fintype.card W : ℝ) := by
  intro F hF
  have hunsat : ¬ CSP.Satisfiable CSP.paritySem F := by
    rw [satisfiable_paritySystemToCSP_iff]
    rintro ⟨σ, hσ⟩
    exact ParitySystem.not_holds_tseitin hodd σ hσ
  have hlen : F.length = Fintype.card W := by simp [F]
  have hcopt : cspOpt CSP.paritySem F ≤ (Fintype.card W : ℝ) - 1 := by
    refine cspOpt_le_of_forall_le fun σ => ?_
    have h := cspValue_le_length_sub_one_of_not_satisfiable (R := ℝ) hunsat σ
    rwa [hlen] at h
  have hnotder : ¬ (ParitySystem.tseitin ends χ).Derives (2 * d) ∅ true :=
    ParitySystem.not_derives_tseitin_empty_true hG hcut
  have hw2 : ∀ e ∈ ParitySystem.tseitin ends χ, e.vars.card ≤ 2 * d := fun e he => by
    obtain ⟨w, rfl⟩ := ParitySystem.mem_tseitin.1 he
    exact (hdeg w).trans (by omega)
  have hE_val :
      SoSPseudoExpectation.ofParitySystem (K := ℝ) hnotder (cspPoly CSP.paritySem F) =
        (Fintype.card W : ℝ) := by
    simpa [F] using SoSPseudoExpectation.ofParitySystem_cspValue (K := ℝ) hnotder hw2
  have hsos_ge : (Fintype.card W : ℝ) ≤ sosOpt CSP.paritySem F d := by
    rw [← hE_val]
    exact sos_cspValue_le_sosOpt CSP.paritySem F hF (SoSPseudoExpectation.ofParitySystem hnotder)
  have hsa_le : saOpt CSP.paritySem F d hF ≤ (Fintype.card W : ℝ) := by
    simpa [hlen] using saOpt_le_length CSP.paritySem F hF
  have hsos_le_sa : sosOpt CSP.paritySem F d ≤ saOpt CSP.paritySem F d hF :=
    sosOpt_le_saOpt CSP.paritySem F hF
  exact ⟨hunsat, hcopt, le_antisymm (hsos_le_sa.trans hsa_le) hsos_ge,
    le_antisymm hsa_le (hsos_ge.trans hsos_le_sa)⟩

/-- **Linear-level `Ω(n)` integrality gap for both `SoS` and Sherali–Adams**: for every `d ≥ 120`
and `n > 36000 * d`, there exists an unsatisfiable Boolean CSP on `m ≤ 120 * n` variables with `n`
parity constraints of arity at most `120` whose integer optimum is at most `n - 1`, yet both
`sosOpt d` and `saOpt d` equal `n`. -/
theorem exists_linear_level_sos_and_sa_integrality_gap {d n : ℕ}
    (hd : 120 ≤ d) (hn : 36000 * d < n) :
    ∃ (m : ℕ) (_hm : m ≤ 120 * n) (F : CSP Bool (Fin m))
      (hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d),
      F.length = n ∧
      (∀ c ∈ F, c.scope.toFinset.card ≤ 120) ∧
      ¬ CSP.Satisfiable CSP.paritySem F ∧
      cspOpt CSP.paritySem F ≤ (n : ℝ) - 1 ∧
      sosOpt CSP.paritySem F d = (n : ℝ) ∧
      saOpt CSP.paritySem F d hF = (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, hm, ends, hdeg, hG, hcut_real⟩ := Multigraph.exists_expander n hn2
  have hcut : 2 * d < Multigraph.minBalancedCut ends := by
    have hlt : ((2 * d : ℕ) : ℝ) < (n : ℝ) / 18000 := by
      have hn' : ((36000 * d : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn
      push_cast at hn' ⊢
      linarith
    have hlt' : ((2 * d : ℕ) : ℝ) < (Multigraph.minBalancedCut ends : ℝ) :=
      lt_of_lt_of_le hlt hcut_real
    exact Nat.cast_lt.1 hlt'
  have : NeZero n := ⟨by omega⟩
  let χ : Fin n → Bool := fun v => decide (v = 0)
  have hodd : Cslib.parityOn Finset.univ χ = true := by
    simp [χ, Cslib.parityOn, Finset.filter_eq']
  let F := paritySystemToCSP (ParitySystem.tseitin ends χ)
  have h120 : ∀ c ∈ F, c.scope.toFinset.card ≤ 120 := fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    obtain ⟨w, rfl⟩ := ParitySystem.mem_tseitin.1 he
    simpa [scope_toFinset_parityEquationToConstraint] using hdeg w
  have hF : ∀ c ∈ F, c.scope.toFinset.card ≤ d := fun c hc => (h120 c hc).trans hd
  have hgap := tseitin_sos_and_sa_integrality_gap hG hodd (fun w => (hdeg w).trans hd) hcut
  simp only [Fintype.card_fin] at hgap
  exact ⟨m, hm, F, hF, by simp [F], h120, hgap.1, hgap.2.1, hgap.2.2.1, hgap.2.2.2⟩

end ParityCSP

end ParityLocalConsistency

/-! ### Concrete triangle (`K₃`) witness: integrality gaps and strict separation `SoS₁ < SA₂` -/

section TriangleSeparation

/-- Binary inequality semantics (`x ≠ y`) for 2-CSP Max-Cut / 2-XOR examples. -/
@[expose] def neqSem : Unit → List Bool → Bool
  | (), [a, b] => a != b
  | _, _ => false

/-- The triangle (`K₃`) inequality CSP on `Fin 3`: `x₀ ≠ x₁`, `x₁ ≠ x₂`, `x₂ ≠ x₀`. -/
@[expose] def k3CSP : CSP Unit (Fin 3) :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [2, 0]⟩]

theorem k3CSP_arity_le_two : ∀ c ∈ k3CSP, c.scope.toFinset.card ≤ 2 := by
  intro c hc
  simp only [k3CSP, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

/-- Every Boolean assignment on `Fin 3` satisfies at most `2` of the `3` triangle inequalities. -/
theorem k3_cspValue_le_two {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (σ : Fin 3 → Bool) :
    cspValue R neqSem k3CSP σ ≤ 2 := by
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
    norm_num [cspValue, Constraint.eval, neqSem, k3CSP, h0, h1, h2]

/-- The integer optimum of the triangle CSP is exactly `2`. -/
theorem k3_cspOpt_eq_two : cspOpt neqSem k3CSP = 2 := by
  refine le_antisymm (cspOpt_le_of_forall_le k3_cspValue_le_two) ?_
  have hw : cspValue ℝ neqSem k3CSP (fun i : Fin 3 => decide (i = 0)) = 2 := by
    norm_num [cspValue, Constraint.eval, neqSem, k3CSP]
  rw [← hw]
  exact cspValue_le_cspOpt neqSem k3CSP _

/-- The level-`2` uniform-extension local-consistency family on `K₃`: injective local assignments
on every subset of size at most `2`. -/
def k3UniformLocal : UniformLocalFamily (Fin 3) Bool 2 where
  allowed S _ := Finset.univ.filter fun α : S → Bool => ∀ i j : S, i ≠ j → α i ≠ α j
  empty_nonempty := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact (Finset.notMem_empty i.1 i.2).elim⟩
  restrict_mem hTS _ _ hα := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    intro i j hij
    exact hα ⟨i.1, hTS i.2⟩ ⟨j.1, hTS j.2⟩ (fun h => hij (Subtype.ext (Subtype.mk.inj h)))
  uniform_extend S v hv hS := by
    have hcard : S.card ≤ 1 := by
      have := Finset.card_insert_of_notMem hv
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · refine ⟨2, by omega, fun β _ => ?_⟩
      have hSe : S = ∅ := Finset.card_eq_zero.1 h0
      subst hSe
      have heq :
          ((Finset.univ.filter
              (fun α : ↥(insert v (∅ : Finset (Fin 3))) → Bool =>
                ∀ i j, i ≠ j → α i ≠ α j)).filter
            (fun α => restrictLocal (Finset.subset_insert v ∅) α = β)) = Finset.univ := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨fun i j hij => ?_, ?_⟩
        · exfalso
          apply hij
          have hi : i.1 = v := by simpa using i.2
          have hj : j.1 = v := by simpa using j.2
          exact Subtype.ext (hi.trans hj.symm)
        · funext x
          exact (Finset.notMem_empty x.1 x.2).elim
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_insert_of_notMem hv, Finset.card_empty]
      norm_num
    · refine ⟨1, by omega, fun β _ => ?_⟩
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1
      have huv : v ≠ u := by simpa using hv
      let γ : ↥(insert v ({u} : Finset (Fin 3))) → Bool := fun x =>
        if x.1 = u then β ⟨u, Finset.mem_singleton_self u⟩
        else !(β ⟨u, Finset.mem_singleton_self u⟩)
      have heq :
          ((Finset.univ.filter
              (fun α : ↥(insert v ({u} : Finset (Fin 3))) → Bool =>
                ∀ i j, i ≠ j → α i ≠ α j)).filter
            (fun α => restrictLocal (Finset.subset_insert v {u}) α = β)) = {γ} := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hinj, hres⟩
          funext x
          dsimp only [γ]
          split_ifs with hxu
          · have hx : x = ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩ :=
              Subtype.ext hxu
            rw [hx]
            exact congrFun hres ⟨u, Finset.mem_singleton_self u⟩
          · have hne : x ≠ ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩ :=
              fun h => hxu (congrArg Subtype.val h)
            have hdiff := hinj x ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩ hne
            have hbu : α ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩ =
                β ⟨u, Finset.mem_singleton_self u⟩ :=
              congrFun hres ⟨u, Finset.mem_singleton_self u⟩
            rw [hbu] at hdiff
            cases h1 : α x <;> cases h2 : β ⟨u, Finset.mem_singleton_self u⟩ <;> simp_all
        · rintro rfl
          refine ⟨fun i j hij => ?_, ?_⟩
          · dsimp only [γ]
            have hi : i.1 = v ∨ i.1 = u :=
              (Finset.mem_insert.1 i.2).imp_right Finset.mem_singleton.1
            have hj : j.1 = v ∨ j.1 = u :=
              (Finset.mem_insert.1 j.2).imp_right Finset.mem_singleton.1
            rcases hi with h1 | h1 <;> rcases hj with h2 | h2
            · exact (hij (Subtype.ext (h1.trans h2.symm))).elim
            · simp [h1, h2, huv]
            · simp [h1, h2, huv]
            · exact (hij (Subtype.ext (h1.trans h2.symm))).elim
          · funext x
            have hxu : x.1 = u := Finset.mem_singleton.1 x.2
            have hx : x = ⟨u, Finset.mem_singleton_self u⟩ := Subtype.ext hxu
            subst hx
            simp [restrictLocal, γ]
      rw [heq, Finset.card_singleton]

private theorem k3UniformLocal_satisfies :
    ∀ c (hc : c ∈ k3CSP), ∀ α ∈ k3UniformLocal.allowed c.scope.toFinset (k3CSP_arity_le_two c hc),
      evalLocal neqSem c Subset.rfl α = true := by
  intro c hc α hα
  simp only [k3UniformLocal, Finset.mem_filter, Finset.mem_univ, true_and] at hα
  simp only [k3CSP, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have hne :
        (⟨0, by decide⟩ : ↥(([0, 1] : List (Fin 3)).toFinset)) ≠ ⟨1, by decide⟩ := by decide
    have hdiff := hα _ _ hne
    change (α ⟨0, by decide⟩ != α ⟨1, by decide⟩) = true
    simpa [bne_iff_ne] using hdiff
  · have hne :
        (⟨1, by decide⟩ : ↥(([1, 2] : List (Fin 3)).toFinset)) ≠ ⟨2, by decide⟩ := by decide
    have hdiff := hα _ _ hne
    change (α ⟨1, by decide⟩ != α ⟨2, by decide⟩) = true
    simpa [bne_iff_ne] using hdiff
  · have hne :
        (⟨2, by decide⟩ : ↥(([2, 0] : List (Fin 3)).toFinset)) ≠ ⟨0, by decide⟩ := by decide
    have hdiff := hα _ _ hne
    change (α ⟨2, by decide⟩ != α ⟨0, by decide⟩) = true
    simpa [bne_iff_ne] using hdiff

/-- **Level-`2` Sherali–Adams integrality gap on `K₃`**: `saOpt 2 = 3` (whereas `cspOpt = 2`). -/
theorem k3_saOpt_two_eq_three : saOpt neqSem k3CSP 2 k3CSP_arity_le_two = 3 := by
  have h := k3UniformLocal.integrality_gap_real neqSem k3CSP k3CSP_arity_le_two
    k3UniformLocal_satisfies (B := 2) k3_cspValue_le_two (by norm_num [k3CSP])
  simpa [k3CSP] using h.2.1

private theorem constraintPoly_neq_edge {K : Type*} [CommRing K] {i j : Fin 3} (hij : i ≠ j) :
    constraintPoly (R := K) neqSem ⟨(), [i, j]⟩ =
      X (i, false) * X (j, true) + X (i, true) * X (j, false) := by
  unfold constraintPoly
  let S : Finset (Fin 3) := ([i, j] : List (Fin 3)).toFinset
  have hiS : i ∈ S := by simp [S]
  have hjS : j ∈ S := by simp [S]
  let α₀ : S → Bool := fun x => if x.1 = i then false else true
  let α₁ : S → Bool := fun x => if x.1 = i then true else false
  have hS_eq : S = {i, j} := by
    ext x; simp [S]
  have hind (α : S → Bool) :
      localIndicator (R := K) S α = X (i, α ⟨i, hiS⟩) * X (j, α ⟨j, hjS⟩) := by
    unfold localIndicator
    have hatt : S.attach = {⟨i, hiS⟩, ⟨j, hjS⟩} := by
      ext x
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      simpa [S] using x.2
    rw [hatt, Finset.prod_pair (fun h => hij (Subtype.mk.inj h))]
  have heval (α : S → Bool) :
      evalLocal neqSem ⟨(), [i, j]⟩ Subset.rfl α = (α ⟨i, hiS⟩ != α ⟨j, hjS⟩) := rfl
  have h01 : α₀ ≠ α₁ := fun h => by
    have := congrFun h ⟨i, hiS⟩
    simp [α₀, α₁] at this
  have hsum :
      (∑ α : S → Bool, if evalLocal neqSem ⟨(), [i, j]⟩ Subset.rfl α then
          localIndicator (R := K) S α else 0) =
        localIndicator (R := K) S α₀ + localIndicator (R := K) S α₁ := by
    rw [← Finset.sum_filter]
    have hfilt :
        Finset.univ.filter (fun α : S → Bool => evalLocal neqSem ⟨(), [i, j]⟩ Subset.rfl α = true) =
          {α₀, α₁} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, heval, bne_iff_ne]
      constructor
      · intro hne
        cases hi : α ⟨i, hiS⟩ <;> cases hj : α ⟨j, hjS⟩
        · exact (hne (hi.trans hj.symm)).elim
        · left
          funext x
          have hx : x.1 = i ∨ x.1 = j := by simpa [S] using x.2
          rcases hx with h | h
          · have hx' : x = ⟨i, hiS⟩ := Subtype.ext h
            subst hx'; simp [α₀, hi]
          · have hx' : x = ⟨j, hjS⟩ := Subtype.ext h
            subst hx'; simp [α₀, hj, hij.symm]
        · right
          funext x
          have hx : x.1 = i ∨ x.1 = j := by simpa [S] using x.2
          rcases hx with h | h
          · have hx' : x = ⟨i, hiS⟩ := Subtype.ext h
            subst hx'; simp [α₁, hi]
          · have hx' : x = ⟨j, hjS⟩ := Subtype.ext h
            subst hx'; simp [α₁, hj, hij.symm]
        · exact (hne (hi.trans hj.symm)).elim
      · rintro (rfl | rfl) <;> simp [α₀, α₁, hij.symm]
    rw [hfilt, Finset.sum_pair h01]
  rw [hsum, hind α₀, hind α₁]
  simp [α₀, α₁, hij.symm]

/-- **Degree-`2` Sum-of-Squares upper bound on `K₃`**: every degree-`2` (`d = 1`) SoS
pseudo-expectation achieves value at most `9 / 4` on `k3CSP`. -/
theorem k3_sos1_cspValue_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : SoSPseudoExpectation (Fin 3) Bool K 1) :
    E (cspPoly neqSem k3CSP) ≤ 9 / 4 := by
  let y : Fin 3 → MvPolynomial (Fin 3 × Bool) K := fun i => X (i, true) - X (i, false)
  have hy_deg (i : Fin 3) : (y i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_monomial_le _ _).trans (by simp))
      ((totalDegree_monomial_le _ _).trans (by simp)))
  have hsum_deg : (y 0 + y 1 + y 2).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le (hy_deg 0) (hy_deg 1))) (hy_deg 2))
  have hsq_nn : 0 ≤ E ((y 0 + y 1 + y 2) ^ 2) := E.map_sq_nonneg _ hsum_deg
  have hy_sq (i : Fin 3) : E (y i ^ 2) = 1 := by
    have hid :
        y i ^ 2 =
          1 * oneHotBoolAxiom i true + 1 * oneHotBoolAxiom i false +
          (-C (2 : K)) * oneHotExclAxiom i true false +
          1 * oneHotSumAxiom i + 1 := by
      simp only [y, oneHotBoolAxiom, oneHotExclAxiom, oneHotSumAxiom, oneHotSum, Fintype.sum_bool,
        map_ofNat]
      ring
    have hdeg_excl :
        ((-C (2 : K)) * oneHotExclAxiom (R := K) i true false).totalDegree ≤ 2 * 1 := by
      unfold oneHotExclAxiom
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_neg, totalDegree_C, zero_add]
      have h1 : (X (i, true) : MvPolynomial (Fin 3 × Bool) K).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      have h2 : (X (i, false) : MvPolynomial (Fin 3 × Bool) K).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      have hmul := totalDegree_mul (X (i, true) : MvPolynomial (Fin 3 × Bool) K) (X (i, false))
      omega
    rw [hid, E.map_add, E.map_add, E.map_add, E.map_add,
      E.map_mul_bool_eq_zero i true 1 (by
        rw [one_mul]; exact totalDegree_oneHotBoolAxiom_le i true),
      E.map_mul_bool_eq_zero i false 1 (by
        rw [one_mul]; exact totalDegree_oneHotBoolAxiom_le i false),
      E.map_mul_excl_eq_zero i (by decide : true ≠ false) (-C 2) hdeg_excl,
      E.map_mul_sum_eq_zero i 1 (by
        rw [one_mul]; exact (totalDegree_oneHotSumAxiom_le i).trans (by omega)),
      E.map_one]
    ring
  have hedge {i j : Fin 3} (hij : i ≠ j) :
      2 * E (constraintPoly neqSem ⟨(), [i, j]⟩) + E (y i * y j) = 1 := by
    rw [constraintPoly_neq_edge hij]
    have hid :
        C (2 : K) * (X (i, false) * X (j, true) + X (i, true) * X (j, false)) + y i * y j =
          oneHotSum i * oneHotSumAxiom j + 1 * oneHotSumAxiom i + 1 := by
      simp only [y, oneHotSumAxiom, oneHotSum, Fintype.sum_bool, map_ofNat]
      ring
    have hdeg1 : (oneHotSum (D := Bool) (R := K) i * oneHotSumAxiom j).totalDegree ≤ 2 * 1 := by
      have h1 := totalDegree_oneHotSum_le (D := Bool) (R := K) i
      have h2 := totalDegree_oneHotSumAxiom_le (D := Bool) (R := K) j
      have hmul := totalDegree_mul (oneHotSum (D := Bool) (R := K) i) (oneHotSumAxiom j)
      omega
    have hdeg2 : (1 * oneHotSumAxiom (D := Bool) (R := K) i).totalDegree ≤ 2 * 1 := by
      rw [one_mul]
      exact (totalDegree_oneHotSumAxiom_le i).trans (by omega)
    have hE := congrArg E hid
    rw [E.map_add, E.map_C_mul, E.map_add (oneHotSum i * oneHotSumAxiom j + _),
      E.map_add (oneHotSum i * oneHotSumAxiom j),
      E.map_mul_sum_eq_zero j _ hdeg1, E.map_mul_sum_eq_zero i _ hdeg2, E.map_one] at hE
    linarith
  have h01 := hedge (by decide : (0 : Fin 3) ≠ 1)
  have h12 := hedge (by decide : (1 : Fin 3) ≠ 2)
  have h20 := hedge (by decide : (2 : Fin 3) ≠ 0)
  have hexp :
      (y 0 + y 1 + y 2) ^ 2 =
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + C (2 : K) * (y 0 * y 1 + y 1 * y 2 + y 2 * y 0) := by
    simp only [map_ofNat]
    ring
  rw [hexp, E.map_add, E.map_add, E.map_add, E.map_C_mul, E.map_add, E.map_add,
    hy_sq 0, hy_sq 1, hy_sq 2] at hsq_nn
  have hval :
      E (cspPoly neqSem k3CSP) =
        E (constraintPoly neqSem ⟨(), [0, 1]⟩) +
        E (constraintPoly neqSem ⟨(), [1, 2]⟩) +
        E (constraintPoly neqSem ⟨(), [2, 0]⟩) := by
    simp [cspPoly, k3CSP, add_assoc]
  linarith

/-- Explicit degree-`2` (`d = 1`) `±1` pseudo-expectation on `Fin 3` with pairwise correlations
`-1/2`, witnessing the tight `9/4` SoS optimum on `K₃`. -/
private noncomputable def k3SignPE (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SOS.PseudoExpectation
      ((Finset.univ : Finset (Fin 3)).toList.map fun i => (X i ^ 2 - 1 : MvPolynomial (Fin 3) K))
      2 := by
  let val : Finset (Fin 3) → K := fun S =>
    if S = ∅ then 1 else if S.card = 2 then -(2 : K)⁻¹ else 0
  let L : MvPolynomial (Fin 3) K →ₗ[K] K :=
    (basisMonomials (Fin 3) K).constr K fun m => val (Finsupp.oddSupport m)
  have hL_mon (m : Fin 3 →₀ ℕ) (c : K) : L (monomial m c) = c * val (Finsupp.oddSupport m) := by
    rw [show monomial m c = c • basisMonomials (Fin 3) K m by simp [smul_monomial],
      map_smul]
    dsimp only [L]
    rw [Module.Basis.constr_basis, smul_eq_mul]
  have hL_one : L 1 = 1 := by
    rw [← C_1, ← monomial_zero', hL_mon, Finsupp.oddSupport_zero, one_mul]
    simp [val]
  have hL_X (i : Fin 3) : L (X i) = 0 := by
    rw [X, hL_mon, one_mul]
    have hodd : Finsupp.oddSupport (Finsupp.single i 1) = {i} := by
      ext j
      simp
    rw [hodd]
    simp [val]
  have hL_X_sq (i : Fin 3) : L (X i ^ 2) = 1 := by
    rw [X_pow_eq_monomial, hL_mon, Finsupp.oddSupport_single_two, one_mul]
    simp [val]
  have hL_X_mul {i j : Fin 3} (hij : i ≠ j) : L (X i * X j) = -(2 : K)⁻¹ := by
    rw [X, X, monomial_mul_monomial, one_mul, hL_mon, one_mul]
    have hodd : Finsupp.oddSupport (Finsupp.single i 1 + Finsupp.single j 1) = {i, j} := by
      ext k
      simp only [Finsupp.mem_oddSupport, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hki : i = k
      · subst hki; simp [hij.symm]
      · by_cases hkj : j = k
        · subst hkj; simp [hki]
        · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
    rw [hodd]
    have hne : ({i, j} : Finset (Fin 3)) ≠ ∅ := Finset.insert_ne_empty _ _
    have hcard : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hij
    simp [val, hne, hcard]
  refine ⟨L, hL_one, ?_, ?_⟩
  · intro s hs
    have hs1 : s.totalDegree ≤ 1 := by omega
    let c : K := s.coeff 0
    let a0 : K := s.coeff (Finsupp.single 0 1)
    let a1 : K := s.coeff (Finsupp.single 1 1)
    let a2 : K := s.coeff (Finsupp.single 2 1)
    have hs_eq : s = C c + C a0 * X 0 + C a1 * X 1 + C a2 * X 2 := by
      ext m
      by_cases hdeg : m.degree ≤ 1
      · have hcases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨
            m = Finsupp.single 2 1 := by
          by_cases hm0 : m = 0
          · exact Or.inl hm0
          · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm0
            have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
            have hle_sum : m i ≤ m.degree :=
              Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
            have hmi1 : m i = 1 := by omega
            have hother : ∀ j, j ≠ i → m j = 0 := fun j hji => by
              by_contra hj0
              have hjmem : j ∈ m.support := Finsupp.mem_support_iff.2 hj0
              have hpair : m i + m j ≤ m.degree := by
                have hsub : ({i, j} : Finset (Fin 3)) ⊆ m.support := by
                  intro x hx
                  rcases Finset.mem_insert.1 hx with rfl | hx'
                  · exact hi
                  · exact (Finset.mem_singleton.1 hx') ▸ hjmem
                have := Finset.sum_le_sum_of_subset hsub (f := fun x => m x)
                rw [Finset.sum_pair (Ne.symm hji)] at this
                exact this
              have : 1 ≤ m j := Nat.pos_of_ne_zero hj0
              omega
            have hms : m = Finsupp.single i 1 := by
              ext j
              by_cases hji : j = i
              · subst hji; simp [hmi1]
              · rw [hother j hji, Finsupp.single_eq_of_ne hji]
            fin_cases i
            · exact Or.inr (Or.inl hms)
            · exact Or.inr (Or.inr (Or.inl hms))
            · exact Or.inr (Or.inr (Or.inr hms))
        have h0s (i : Fin 3) : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
          (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm
        rcases hcases with rfl | rfl | rfl | rfl <;>
          simp [c, a0, a1, a2, coeff_C, coeff_X, Finsupp.single_eq_single_iff, h0s]
      · have hm_zero : s.coeff m = 0 := by
          by_contra hne
          exact hdeg ((le_totalDegree (mem_support_iff.2 hne)).trans hs1)
        have hne0 : m ≠ 0 := fun h => hdeg (by simp [h])
        have hne_s (i : Fin 3) : m ≠ Finsupp.single i 1 := fun h => hdeg (by simp [h])
        simp [hm_zero, coeff_C, coeff_X, hne0.symm, (hne_s 0).symm, (hne_s 1).symm,
          (hne_s 2).symm]
    have hsq_exp :
        s ^ 2 =
          C (c ^ 2) * 1 + C (a0 ^ 2) * X 0 ^ 2 + C (a1 ^ 2) * X 1 ^ 2 + C (a2 ^ 2) * X 2 ^ 2 +
          C (2 * c * a0) * X 0 + C (2 * c * a1) * X 1 + C (2 * c * a2) * X 2 +
          C (2 * a0 * a1) * (X 0 * X 1) + C (2 * a1 * a2) * (X 1 * X 2) +
          C (2 * a2 * a0) * (X 2 * X 0) := by
      rw [hs_eq]
      simp only [map_pow, map_mul, map_ofNat]
      ring
    rw [hsq_exp]
    simp only [map_add, C_mul', LinearMap.map_smul, smul_eq_mul, hL_one, hL_X, hL_X_sq,
      hL_X_mul (by decide : (0 : Fin 3) ≠ 1),
      hL_X_mul (by decide : (1 : Fin 3) ≠ 2),
      hL_X_mul (by decide : (2 : Fin 3) ≠ 0)]
    have hform :
        c ^ 2 * 1 + a0 ^ 2 * 1 + a1 ^ 2 * 1 + a2 ^ 2 * 1 +
          2 * c * a0 * 0 + 2 * c * a1 * 0 + 2 * c * a2 * 0 +
          2 * a0 * a1 * -(2 : K)⁻¹ + 2 * a1 * a2 * -(2 : K)⁻¹ + 2 * a2 * a0 * -(2 : K)⁻¹ =
        c ^ 2 + (2 : K)⁻¹ * ((a0 - a1) ^ 2 + (a1 - a2) ^ 2 + (a2 - a0) ^ 2) := by
      have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
      calc
        c ^ 2 * 1 + a0 ^ 2 * 1 + a1 ^ 2 * 1 + a2 ^ 2 * 1 +
            2 * c * a0 * 0 + 2 * c * a1 * 0 + 2 * c * a2 * 0 +
            2 * a0 * a1 * -(2 : K)⁻¹ + 2 * a1 * a2 * -(2 : K)⁻¹ + 2 * a2 * a0 * -(2 : K)⁻¹
          = c ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) -
            (2 * (2 : K)⁻¹) * (a0 * a1 + a1 * a2 + a2 * a0) := by ring
        _ = c ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) - 1 * (a0 * a1 + a1 * a2 + a2 * a0) := by rw [h2]
        _ = c ^ 2 + (2 * (2 : K)⁻¹) *
            (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 - a0 * a1 - a1 * a2 - a2 * a0) := by rw [h2]; ring
        _ = c ^ 2 + (2 : K)⁻¹ * ((a0 - a1) ^ 2 + (a1 - a2) ^ 2 + (a2 - a0) ^ 2) := by ring
    rw [hform]
    exact add_nonneg (sq_nonneg c)
      (mul_nonneg (inv_nonneg.2 (by norm_num))
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  · intro f hf q _
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hf
    rw [mul_sub, mul_one, map_sub, X_pow_eq_monomial, sub_eq_zero]
    conv_lhs => rw [q.as_sum, Finset.sum_mul, map_sum]
    conv_rhs => rw [q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_mul_monomial, mul_one, hL_mon, hL_mon, Finsupp.oddSupport_add,
      Finsupp.oddSupport_single_two,
      show symmDiff m.oddSupport ∅ = m.oddSupport from symmDiff_bot _]

/-- An explicit rational degree-`2` (`d = 1`) SoS pseudo-expectation achieving `9 / 4` on `k3CSP`.
-/
noncomputable def k3SoS1Witness (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SoSPseudoExpectation (Fin 3) Bool K 1 :=
  SoSPseudoExpectation.ofSignPseudoExpectation (k3SignPE K) fun i =>
    List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩

/-- `k3SoS1Witness` achieves exact objective value `9 / 4` on `k3CSP`. -/
theorem k3SoS1Witness_cspValue {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    k3SoS1Witness K (cspPoly neqSem k3CSP) = 9 / 4 := by
  have hedge {i j : Fin 3} (hij : i ≠ j) :
      k3SoS1Witness K (constraintPoly neqSem ⟨(), [i, j]⟩) = 3 / 4 := by
    rw [k3SoS1Witness, SoSPseudoExpectation.ofSignPseudoExpectation_apply,
      constraintPoly_neq_edge hij]
    have h4 : (C (2 : K)⁻¹ : MvPolynomial (Fin 3) K) ^ 2 = C (4 : K)⁻¹ := by
      rw [← map_pow]; congr 1; norm_num
    have hpoly :
        oneHotToSignHom (Fin 3) K
          (X (i, false) * X (j, true) + X (i, true) * X (j, false)) =
        C (2 : K)⁻¹ * 1 + (-C (2 : K)⁻¹) * (X i * X j) := by
      simp only [map_add, map_mul, oneHotToSignHom_X_false, oneHotToSignHom_X_true]
      have h24 : (2 : MvPolynomial (Fin 3) K) * C (4 : K)⁻¹ = C (2 : K)⁻¹ := by
        rw [← map_ofNat C 2, ← map_mul]; congr 1; norm_num
      calc
        C (2 : K)⁻¹ * (1 + X i) * (C (2 : K)⁻¹ * (1 - X j)) +
            C (2 : K)⁻¹ * (1 - X i) * (C (2 : K)⁻¹ * (1 + X j))
          = (2 * (C (2 : K)⁻¹) ^ 2) * (1 - X i * X j) := by ring
        _ = (2 * C (4 : K)⁻¹) * (1 - X i * X j) := by rw [h4]
        _ = C (2 : K)⁻¹ * (1 - X i * X j) := by rw [h24]
        _ = C (2 : K)⁻¹ * 1 + (-C (2 : K)⁻¹) * (X i * X j) := by ring
    rw [hpoly, map_add, C_mul', LinearMap.map_smul, smul_eq_mul, neg_mul, map_neg, C_mul',
      LinearMap.map_smul, smul_eq_mul, (k3SignPE K).map_one]
    have hXij : (k3SignPE K).toLinearMap (X i * X j) = -(2 : K)⁻¹ := by
      unfold k3SignPE
      dsimp only
      rw [X, X, monomial_mul_monomial, one_mul,
        show monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : K) =
          (1 : K) • basisMonomials (Fin 3) K (Finsupp.single i 1 + Finsupp.single j 1) by simp,
        map_smul, Module.Basis.constr_basis, smul_eq_mul, one_mul]
      have hodd : Finsupp.oddSupport (Finsupp.single i 1 + Finsupp.single j 1) = {i, j} := by
        ext k
        simp only [Finsupp.mem_oddSupport, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hki : i = k
        · subst hki; simp [hij.symm]
        · by_cases hkj : j = k
          · subst hkj; simp [hki]
          · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
      rw [hodd]
      have hne : ({i, j} : Finset (Fin 3)) ≠ ∅ := Finset.insert_ne_empty _ _
      have hcard : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hij
      simp [hne, hcard]
    rw [hXij]
    norm_num
  have hval :
      k3SoS1Witness K (cspPoly neqSem k3CSP) =
        k3SoS1Witness K (constraintPoly neqSem ⟨(), [0, 1]⟩) +
        k3SoS1Witness K (constraintPoly neqSem ⟨(), [1, 2]⟩) +
        k3SoS1Witness K (constraintPoly neqSem ⟨(), [2, 0]⟩) := by
    simp [cspPoly, k3CSP, add_assoc]
  rw [hval, hedge (by decide), hedge (by decide), hedge (by decide)]
  norm_num

/-- **Exact degree-`2` Sum-of-Squares optimum on `K₃`**: `sosOpt 1 = 9 / 4`. -/
theorem k3_sosOpt_one_eq : sosOpt neqSem k3CSP 1 = 9 / 4 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨k3SoS1Witness ℝ, rfl⟩⟩ ?_
    rintro v ⟨E, rfl⟩
    exact k3_sos1_cspValue_le E
  · rw [← k3SoS1Witness_cspValue (K := ℝ)]
    refine le_csSup ?_ ⟨k3SoS1Witness ℝ, rfl⟩
    exact ⟨9 / 4, fun _ ⟨E, hE⟩ => hE ▸ k3_sos1_cspValue_le E⟩

/-- **Strict separation and integrality gaps on `K₃`**:
`cspOpt = 2 < 9 / 4 = sosOpt 1 < 3 = saOpt 2`, while at level `3` both relaxations collapse to the
exact integer optimum `2`. -/
theorem k3_sosOpt_one_lt_saOpt_two :
    cspOpt neqSem k3CSP < sosOpt neqSem k3CSP 1 ∧
    sosOpt neqSem k3CSP 1 < saOpt neqSem k3CSP 2 k3CSP_arity_le_two ∧
    sosOpt neqSem k3CSP 3 = cspOpt neqSem k3CSP := by
  rw [k3_cspOpt_eq_two, k3_sosOpt_one_eq, k3_saOpt_two_eq_three,
    sosOpt_eq_cspOpt_of_card_le neqSem k3CSP (by simp : Fintype.card (Fin 3) ≤ 3),
    k3_cspOpt_eq_two]
  norm_num

end TriangleSeparation

end Cslib.Complexity.Hierarchies
