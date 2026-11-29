/-
Copyright (c) 2026 The Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Logics.Propositional.Resolution.WidePigeonholeSpace

/-!
# Monomial space in Polynomial Calculus with Resolution

This module formalizes **semantic and syntactic Polynomial Calculus with Resolution (PCR)**
over a commutative ring or field `R` in the twin-variable polynomial ring
`MvPolynomial (Literal V) R`, together with the **monomial-space** complexity measure,
**block-admissible partial assignments**, the **`2^t` monomial-count locality theorem**,
**flippable product families**, **pyramid shrinking**, **`k`-winning adversary strategies**,
and unconditional monomial-space lower and upper bounds for unsatisfiable CNF families.

## Overview

In twin-variable PCR, every propositional variable `v : V` has two polynomial indeterminates
`X (v, true)` and `X (v, false)`, evaluated at Boolean assignments `σ : V → Bool` via
`Cslib.Logic.PL.Literal.toPolyAssignment`. A memory configuration is a finite set
`M : Finset (MvPolynomial (Literal V) R)` of polynomials, and its **monomial space**
`monomialSpace M` is the number of distinct monomials appearing with nonzero coefficient in
at least one polynomial of `M`.

A **semantic PCR derivation** from a CNF `φ` (optionally restricted to an admissible domain
`𝒰 ⊆ (V → Bool)`) starts from the empty configuration and evolves by three configuration moves:
downloading the squarefree clause polynomial `c.toPCRPoly R` of a clause `c ∈ φ`, inserting any
polynomial semantically entailed on `𝒰` by the current configuration, or erasing a polynomial.
Every syntactic PCR derivation (clause downloads, Boolean axioms `X l ^ 2 - X l`, complementarity
axioms `X (v, true) + X (v, false) - 1`, scalar linear combinations, variable multiplications,
and erasures) is a semantic PCR derivation of the same monomial space, and every resolution
refutation in clause space `s` translates directly into a semantic PCR refutation in monomial
space at most `s`.

For lower bounds, a **block-admissible** partial assignment on `𝒰` preserves `𝒰` under
overwriting and is reachable from every `σ ∈ 𝒰` by a monotone sequence of single-variable flips
inside its domain that stays inside `𝒰`. Any polynomial `p` that does not vanish identically on
`𝒰`, yet vanishes on `𝒰` under each of `t` pairwise disjoint block-admissible partial assignments
killing no monomial of `p`, must have at least `2 ^ t` monomials in its support
(`PartialAssign.two_pow_le_card_support_of_blockAdmissible`). Combining this locality bound with
pigeonhole shrinking along a size pyramid (`pyramidSize`) shows that any admissible pyramid
product family of `s + 1` flippable blocks satisfying a configuration `M` of monomial space at
most `s` shrinks to an exact-pyramid family of `s` blocks still satisfying `M`
(`ProductFamily.exists_shrink_step`). Consequently, any CNF admitting a `k`-winning adversary
strategy on `𝒰` requires semantic (and syntactic) PCR monomial space strictly greater than `k`
over every nontrivial commutative ring `R` (in particular over every field).

## Main definitions

* `Cslib.Logic.PL.PCR.Config`, `Cslib.Logic.PL.PCR.distinctMonomials`,
  `Cslib.Logic.PL.PCR.monomialSpace`, `Cslib.Logic.PL.PCR.sumMonomialSpace`:
  PCR memory configurations and distinct/total monomial space.
* `Cslib.Logic.PL.PCR.BoolModels`, `Cslib.Logic.PL.PCR.EntailsOn`,
  `Cslib.Logic.PL.PCR.SemanticStepOn`, `Cslib.Logic.PL.PCR.semanticLTSOn`,
  `Cslib.Logic.PL.PCR.RefutableInMonomialSpaceOn`, `Cslib.Logic.PL.PCR.RefutableInMonomialSpace`:
  semantic PCR configurations and monomial-space refutability.
* `Cslib.Logic.PL.PCR.SyntacticStep`, `Cslib.Logic.PL.PCR.syntacticLTS`,
  `Cslib.Logic.PL.PCR.SyntacticRefutableInMonomialSpace`:
  syntactic PCR configurations with twin-variable Boolean and complementarity axioms.
* `Cslib.Logic.PL.PCR.PartialAssign`, `Cslib.Logic.PL.PCR.PartialAssign.BlockAdmissible`,
  `Cslib.Logic.PL.PCR.PartialAssign.restrictPoly`:
  partial Boolean assignments, domain-preserving monotone bit-flip paths, and polynomial
  restriction.
* `Cslib.Logic.PL.PCR.logBound`, `Cslib.Logic.PL.PCR.pyramidSize`,
  `Cslib.Logic.PL.PCR.totalPyramid`, `Cslib.Logic.PL.PCR.FlippableBlock`,
  `Cslib.Logic.PL.PCR.ProductFamily`, `Cslib.Logic.PL.PCR.WinningStrategy`:
  flippable product families, pyramid parameters, and `k`-winning adversary strategies.
* `Cslib.Logic.PL.PCR.unitContradiction`, `Cslib.Logic.PL.PCR.completeCubeCNF`,
  `Cslib.Logic.PL.PCR.phpHoleDomain`, `Cslib.Logic.PL.PCR.colAssign`,
  `Cslib.Logic.PL.PCR.phpWinningStrategy`:
  concrete unsatisfiable CNF families and explicit winning strategies.

## Main results

* `Cslib.Logic.PL.PCR.SyntacticRefutableInMonomialSpace.toSemantic`:
  syntactic PCR refutations are semantic PCR refutations of the same monomial space.
* `Cslib.Logic.PL.PCR.RefutableInMonomialSpace.not_satisfiable`:
  soundness of semantic PCR refutations over any nontrivial commutative semiring.
* `Cslib.Logic.PL.PCR.refutableInMonomialSpace_of_resolution_space`:
  resolution refutations in clause space `s` yield semantic PCR refutations in monomial space `s`.
* `Cslib.Logic.PL.PCR.exists_refutableInMonomialSpace_iff_not_satisfiable`:
  soundness and completeness of semantic PCR monomial space.
* `Cslib.Logic.PL.PCR.RefutableInMonomialSpace.three_le`:
  every semantic PCR refutation of a CNF without the empty clause needs monomial space at least `3`.
* `Cslib.Logic.PL.PCR.PartialAssign.two_pow_le_card_support_of_blockAdmissible`:
  exponential `2 ^ t` monomial-count lower bound from `t` disjoint block-admissible partial
  assignments.
* `Cslib.Logic.PL.PCR.ProductFamily.exists_shrink_step`,
  `Cslib.Logic.PL.PCR.ProductFamily.exists_shrink_to`:
  one-step and iterated pyramid shrinking for flippable product families.
* `Cslib.Logic.PL.PCR.WinningStrategy.not_refutableInMonomialSpaceOn`,
  `Cslib.Logic.PL.PCR.WinningStrategy.lt_of_refutableInMonomialSpace`,
  `Cslib.Logic.PL.PCR.WinningStrategy.lt_of_syntacticRefutableInMonomialSpace`:
  unconditional monomial-space lower bounds from `k`-winning adversary strategies.
* `Cslib.Logic.PL.PCR.refutableInMonomialSpace_unitContradiction_iff`,
  `Cslib.Logic.PL.PCR.syntacticRefutableInMonomialSpace_unitContradiction_iff`:
  exact semantic and syntactic PCR monomial space `3` for unit contradictions.
* `Cslib.Logic.PL.PCR.completeCubeCNF_monomialSpace_lb`,
  `Cslib.Logic.PL.PCR.refutableInMonomialSpace_completeCubeCNF`:
  unconditional lower bound `k + 1` and upper bound `D + 2` for `completeCubeCNF D`.
* `Cslib.Logic.PL.PCR.pigeonhole_monomialSpace_lb`,
  `Cslib.Logic.PL.PCR.pigeonhole_syntacticMonomialSpace_lb`,
  `Cslib.Logic.PL.PCR.pigeonhole_refutableInMonomialSpace`,
  `Cslib.Logic.PL.PCR.exists_pigeonhole_monomialSpace_gt`:
  unconditional lower bounds, matching `n + 2` upper bound, and unbounded-growth / concrete
  non-vacuity theorems for `CNF.pigeonhole m n`.
-/

public section

namespace Cslib.Logic.PL.PCR

open MvPolynomial Cslib

/-! ### Configurations and monomial space -/

section MonomialSpace

variable {V R : Type*} [CommSemiring R]

/-- A PCR memory configuration: a finite set of polynomials in the twin literal variables. -/
abbrev Config (V R : Type*) [CommSemiring R] : Type _ :=
  Finset (MvPolynomial (Literal V) R)

/-- The set of distinct monomials appearing with nonzero coefficient in at least one polynomial
of a configuration `M`. -/
@[expose] noncomputable def distinctMonomials (M : Config V R) :
    Finset (Literal V →₀ ℕ) :=
  open scoped Classical in
  M.biUnion MvPolynomial.support

/-- The **monomial space** of a PCR configuration `M`: the number of distinct monomials
simultaneously stored across all polynomials in `M`. -/
@[expose] noncomputable def monomialSpace (M : Config V R) : ℕ :=
  (distinctMonomials M).card

/-- The total number of monomial occurrences (counting multiplicities across distinct
polynomials) in a PCR configuration `M`. -/
@[expose] noncomputable def sumMonomialSpace (M : Config V R) : ℕ :=
  ∑ p ∈ M, p.support.card

/-- A monomial lies in `distinctMonomials M` iff it lies in the support of some `p ∈ M`. -/
theorem mem_distinctMonomials {M : Config V R} {m : Literal V →₀ ℕ} :
    m ∈ distinctMonomials M ↔ ∃ p ∈ M, m ∈ p.support := by
  classical
  simp [distinctMonomials]

/-- The empty configuration has no distinct monomials. -/
@[simp] theorem distinctMonomials_empty :
    distinctMonomials (∅ : Config V R) = ∅ := by
  classical
  simp [distinctMonomials]

/-- The empty configuration has monomial space `0`. -/
@[simp] theorem monomialSpace_empty :
    monomialSpace (∅ : Config V R) = 0 := by
  simp [monomialSpace]

/-- Adding polynomials can only enlarge the set of distinct monomials. -/
theorem distinctMonomials_subset_of_subset {M N : Config V R} (h : M ⊆ N) :
    distinctMonomials M ⊆ distinctMonomials N := fun _ hm =>
  let ⟨p, hp, hmp⟩ := mem_distinctMonomials.1 hm
  mem_distinctMonomials.2 ⟨p, h hp, hmp⟩

/-- Monomial space is monotone under configuration inclusion. -/
theorem monomialSpace_mono {M N : Config V R} (h : M ⊆ N) :
    monomialSpace M ≤ monomialSpace N :=
  Finset.card_le_card (distinctMonomials_subset_of_subset h)

/-- Distinct monomial space is bounded above by the sum of support sizes. -/
theorem monomialSpace_le_sumMonomialSpace (M : Config V R) :
    monomialSpace M ≤ sumMonomialSpace M := by
  classical
  exact Finset.card_biUnion_le

/-- Inserting a polynomial into a configuration increases monomial space by at most its support
size. -/
theorem monomialSpace_insert_le [DecidableEq (MvPolynomial (Literal V) R)]
    (p : MvPolynomial (Literal V) R) (M : Config V R) :
    monomialSpace (insert p M) ≤ p.support.card + monomialSpace M := by
  classical
  have hsub : distinctMonomials (insert p M) ⊆ p.support ∪ distinctMonomials M := by
    intro m hm
    obtain ⟨q, hq, hmq⟩ := mem_distinctMonomials.1 hm
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Finset.mem_union_left _ hmq
    · exact Finset.mem_union_right _ (mem_distinctMonomials.2 ⟨q, hq, hmq⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A configuration consisting of clause polynomials has monomial space at most the number of
clauses. -/
theorem monomialSpace_image_toPCRPoly_le [DecidableEq V]
    [DecidableEq (MvPolynomial (Literal V) R)] (S : Finset (Clause V)) :
    monomialSpace (S.image fun c => c.toPCRPoly R) ≤ S.card := by
  calc
    monomialSpace (S.image fun c => c.toPCRPoly R)
      ≤ sumMonomialSpace (S.image fun c => c.toPCRPoly R) :=
        monomialSpace_le_sumMonomialSpace _
    _ ≤ ∑ _ ∈ S.image (fun c => c.toPCRPoly R), 1 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hp
        exact c.card_support_toPCRPoly_le
    _ = (S.image fun c => c.toPCRPoly R).card := by simp
    _ ≤ S.card := Finset.card_image_le

end MonomialSpace

/-! ### Boolean models and semantic entailment -/

section Semantics

variable {V : Type*} (R : Type*) [CommSemiring R]

/-- A Boolean assignment `σ` satisfies a PCR configuration `M` when every polynomial in `M`
vanishes at the twin-variable lifting `Literal.toPolyAssignment R σ`. -/
@[expose] def BoolModels (σ : V → Bool) (M : Config V R) : Prop :=
  ∀ p ∈ M, MvPolynomial.eval (Literal.toPolyAssignment R σ) p = 0

/-- Semantic entailment of a polynomial `p` from a configuration `M` over a domain
`𝒰 ⊆ (V → Bool)` of Boolean assignments. -/
@[expose] def EntailsOn (𝒰 : Set (V → Bool)) (M : Config V R)
    (p : MvPolynomial (Literal V) R) : Prop :=
  ∀ σ ∈ 𝒰, BoolModels R σ M → MvPolynomial.eval (Literal.toPolyAssignment R σ) p = 0

/-- Semantic entailment on the full Boolean cube `V → Bool`. -/
abbrev BoolEntails (M : Config V R) (p : MvPolynomial (Literal V) R) : Prop :=
  EntailsOn R Set.univ M p

variable {R}

/-- Every Boolean assignment satisfies the empty configuration. -/
@[simp] theorem boolModels_empty (σ : V → Bool) : BoolModels R σ (∅ : Config V R) := by
  simp [BoolModels]

/-- Satisfaction of a configuration is antitone under inclusion. -/
theorem BoolModels.mono {σ : V → Bool} {M N : Config V R} (h : BoolModels R σ N) (hMN : M ⊆ N) :
    BoolModels R σ M := fun p hp => h p (hMN hp)

/-- Inserting a polynomial satisfied by `σ` preserves `BoolModels`. -/
theorem boolModels_insert [DecidableEq (MvPolynomial (Literal V) R)] {σ : V → Bool}
    {p : MvPolynomial (Literal V) R} {M : Config V R} :
    BoolModels R σ (insert p M) ↔
      MvPolynomial.eval (Literal.toPolyAssignment R σ) p = 0 ∧ BoolModels R σ M := by
  simp [BoolModels]

/-- No Boolean assignment satisfies a configuration containing `1` over a nontrivial semiring. -/
theorem not_boolModels_of_one_mem [Nontrivial R] {σ : V → Bool} {M : Config V R}
    (h1 : (1 : MvPolynomial (Literal V) R) ∈ M) : ¬ BoolModels R σ M := fun h => by
  have := h 1 h1
  simp at this

/-- Semantic entailment transfers to any smaller domain `𝒰' ⊆ 𝒰`. -/
theorem EntailsOn.mono_domain {𝒰 𝒰' : Set (V → Bool)} {M : Config V R}
    {p : MvPolynomial (Literal V) R} (h : EntailsOn R 𝒰 M p) (hsub : 𝒰' ⊆ 𝒰) :
    EntailsOn R 𝒰' M p := fun σ hσ hM => h σ (hsub hσ) hM

end Semantics

/-! ### Semantic and syntactic PCR transition systems -/

section TransitionSystems

variable {V : Type*} {R : Type*} [DecidableEq V] [CommSemiring R]

/-- A move of a semantic PCR configuration derivation: download a clause polynomial,
infer a semantically entailed polynomial, or erase a polynomial from memory. -/
inductive SemanticMove (V R : Type*) [CommSemiring R] where
  /-- Download the squarefree polynomial `c.toPCRPoly R` of an input clause `c`. -/
  | download (c : Clause V)
  /-- Infer a polynomial `p` semantically entailed by the current configuration. -/
  | infer (p : MvPolynomial (Literal V) R)
  /-- Erase a polynomial `p` from the current configuration. -/
  | erase (p : MvPolynomial (Literal V) R)

/-- One step of a semantic PCR derivation from `φ` on a domain `𝒰 ⊆ (V → Bool)`. -/
inductive SemanticStepOn (φ : CNF V) (𝒰 : Set (V → Bool)) :
    Config V R → SemanticMove V R → Config V R → Prop
  /-- Download a clause `c ∈ φ`. -/
  | download {M : Config V R} {c : Clause V} (hc : c ∈ φ) :
      open scoped Classical in
      SemanticStepOn φ 𝒰 M (.download c) (insert (c.toPCRPoly R) M)
  /-- Infer a polynomial semantically entailed by `M` on `𝒰`. -/
  | infer {M : Config V R} {p : MvPolynomial (Literal V) R} (hp : EntailsOn R 𝒰 M p) :
      open scoped Classical in
      SemanticStepOn φ 𝒰 M (.infer p) (insert p M)
  /-- Erase a polynomial from memory. -/
  | erase {M : Config V R} (p : MvPolynomial (Literal V) R) :
      open scoped Classical in
      SemanticStepOn φ 𝒰 M (.erase p) (M.erase p)

/-- Semantic PCR derivations from `φ` on `𝒰` restricted to configurations of monomial space
at most `s`, viewed as a labelled transition system. -/
@[expose] noncomputable def semanticLTSOn (φ : CNF V) (𝒰 : Set (V → Bool)) (s : ℕ) :
    LTS (Config V R) (SemanticMove V R) where
  Tr M m M' := SemanticStepOn φ 𝒰 M m M' ∧ monomialSpace M' ≤ s

/-- Semantic PCR derivations on the full Boolean cube `V → Bool`. -/
noncomputable abbrev semanticLTS (φ : CNF V) (s : ℕ) :
    LTS (Config V R) (SemanticMove V R) :=
  semanticLTSOn φ Set.univ s

variable (R) in
/-- `φ` is **refutable in semantic PCR monomial space `s` on `𝒰`** when there is a sequence of
semantic PCR moves from `∅` to a configuration containing `1`, passing only through
configurations of monomial space at most `s`. -/
@[expose] def RefutableInMonomialSpaceOn (φ : CNF V) (𝒰 : Set (V → Bool)) (s : ℕ) : Prop :=
  ∃ (ms : List (SemanticMove V R)) (M : Config V R),
    (semanticLTSOn φ 𝒰 s).MTr ∅ ms M ∧ (1 : MvPolynomial (Literal V) R) ∈ M

variable (R) in
/-- `φ` is **refutable in semantic PCR monomial space `s`** on the full Boolean cube. -/
abbrev RefutableInMonomialSpace (φ : CNF V) (s : ℕ) : Prop :=
  RefutableInMonomialSpaceOn R φ Set.univ s

/-- Monotonicity of semantic PCR transitions in the monomial-space budget. -/
theorem semanticLTSOn_mTr_mono {φ : CNF V} {𝒰 : Set (V → Bool)} {s t : ℕ} (hst : s ≤ t)
    {M M' : Config V R} {ms : List (SemanticMove V R)}
    (h : (semanticLTSOn φ 𝒰 s).MTr M ms M') : (semanticLTSOn φ 𝒰 t).MTr M ms M' := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL ⟨hstep.1, hstep.2.trans hst⟩ ih

/-- Monotonicity of `RefutableInMonomialSpaceOn` in the space budget. -/
theorem RefutableInMonomialSpaceOn.mono_space {φ : CNF V} {𝒰 : Set (V → Bool)} {s t : ℕ}
    (h : RefutableInMonomialSpaceOn R φ 𝒰 s) (hst : s ≤ t) :
    RefutableInMonomialSpaceOn R φ 𝒰 t :=
  let ⟨ms, M, hM, h1⟩ := h
  ⟨ms, M, semanticLTSOn_mTr_mono hst hM, h1⟩

/-- Every configuration reachable in semantic PCR preserves satisfaction by any model of `φ`
in `𝒰`. -/
theorem boolModels_of_semanticLTSOn_mTr {φ : CNF V} {𝒰 : Set (V → Bool)} {s : ℕ}
    {M M' : Config V R} {ms : List (SemanticMove V R)}
    (h : (semanticLTSOn φ 𝒰 s).MTr M ms M') {σ : V → Bool} (hσ𝒰 : σ ∈ 𝒰)
    (hφ : φ.eval σ = true) (hM : BoolModels R σ M) : BoolModels R σ M' := by
  classical
  induction h with
  | refl => exact hM
  | stepL hstep _ ih =>
    refine ih ?_
    cases hstep.1 with
    | @download c hc =>
      refine boolModels_insert.2 ⟨?_, hM⟩
      have hc' : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hφ c hc
      rw [Clause.eval_toPCRPoly, hc']
      simp
    | @infer p hp =>
      exact boolModels_insert.2 ⟨hp σ hσ𝒰 hM, hM⟩
    | erase p =>
      exact hM.mono (Finset.erase_subset p _)

/-- **Soundness on a domain `𝒰`**: a semantic PCR refutation on `𝒰` over a nontrivial commutative
semiring rules out every satisfying assignment in `𝒰`. -/
theorem RefutableInMonomialSpaceOn.not_exists_model [Nontrivial R] {φ : CNF V}
    {𝒰 : Set (V → Bool)} {s : ℕ} (h : RefutableInMonomialSpaceOn R φ 𝒰 s) :
    ¬ ∃ σ ∈ 𝒰, φ.eval σ = true := by
  rintro ⟨σ, hσ𝒰, hφ⟩
  obtain ⟨ms, M, hM, h1⟩ := h
  exact not_boolModels_of_one_mem h1
    (boolModels_of_semanticLTSOn_mTr hM hσ𝒰 hφ (boolModels_empty σ))

/-- **Soundness of semantic PCR**: over any nontrivial commutative semiring, a formula refutable
in some semantic PCR monomial space is unsatisfiable. -/
theorem RefutableInMonomialSpace.not_satisfiable [Nontrivial R] {φ : CNF V} {s : ℕ}
    (h : RefutableInMonomialSpace R φ s) : ¬ φ.Satisfiable := fun ⟨σ, hσ⟩ =>
  h.not_exists_model ⟨σ, Set.mem_univ _, hσ⟩

/-- **Domain restriction / axiom absorption**: if `𝒰' ⊆ 𝒰` and every clause of `φ` not in `φ'`
holds throughout `𝒰'`, then any semantic PCR refutation of `φ` on `𝒰` becomes a semantic PCR
refutation of `φ'` on `𝒰'` with the same monomial space. -/
theorem RefutableInMonomialSpaceOn.of_subset_domain {φ φ' : CNF V} {𝒰 𝒰' : Set (V → Bool)}
    {s : ℕ} (h : RefutableInMonomialSpaceOn R φ 𝒰 s) (h𝒰 : 𝒰' ⊆ 𝒰)
    (hclauses : ∀ c ∈ φ, c ∈ φ' ∨ ∀ σ ∈ 𝒰', c.eval σ = true) :
    RefutableInMonomialSpaceOn R φ' 𝒰' s := by
  classical
  obtain ⟨ms, M, hM, h1⟩ := h
  suffices ∀ {A B : Config V R} {ls : List (SemanticMove V R)},
      (semanticLTSOn φ 𝒰 s).MTr A ls B →
        ∃ ls', (semanticLTSOn φ' 𝒰' s).MTr A ls' B by
    obtain ⟨ls', hls'⟩ := this hM
    exact ⟨ls', M, hls', h1⟩
  intro A B ls hls
  induction hls with
  | refl => exact ⟨[], .refl⟩
  | stepL hstep _ ih =>
    obtain ⟨ls', hls'⟩ := ih
    rcases hstep with ⟨hstep, hcard⟩
    cases hstep with
    | @download c hc =>
      rcases hclauses c hc with hc' | hval
      · exact ⟨.download c :: ls', .stepL ⟨.download hc', hcard⟩ hls'⟩
      · refine ⟨.infer (c.toPCRPoly R) :: ls', .stepL ⟨.infer ?_, hcard⟩ hls'⟩
        intro σ hσ _
        rw [Clause.eval_toPCRPoly, hval σ hσ]
        simp
    | @infer p hp =>
      exact ⟨.infer p :: ls', .stepL ⟨.infer (hp.mono_domain h𝒰), hcard⟩ hls'⟩
    | erase p =>
      exact ⟨.erase p :: ls', .stepL ⟨.erase p, hcard⟩ hls'⟩

/-! ### Syntactic PCR configurations -/

section Syntactic

variable {R : Type*} [CommRing R]

/-- A move of a syntactic twin-variable PCR configuration derivation. -/
inductive SyntacticMove (V R : Type*) [CommRing R] where
  /-- Download a squarefree clause polynomial `c.toPCRPoly R`. -/
  | downloadClause (c : Clause V)
  /-- Download a Boolean axiom `X l ^ 2 - X l`. -/
  | downloadBool (l : Literal V)
  /-- Download a complementarity axiom `X (v, true) + X (v, false) - 1`. -/
  | downloadComp (v : V)
  /-- Infer a scalar linear combination `C a * p + C b * q` of two polynomials in memory. -/
  | linear (a b : R) (p q : MvPolynomial (Literal V) R)
  /-- Infer `X l * p` from a polynomial `p` in memory. -/
  | mulVar (l : Literal V) (p : MvPolynomial (Literal V) R)
  /-- Erase a polynomial `p` from memory. -/
  | erase (p : MvPolynomial (Literal V) R)

/-- One step of a syntactic twin-variable PCR derivation from `φ`. -/
inductive SyntacticStep (φ : CNF V) :
    Config V R → SyntacticMove V R → Config V R → Prop
  /-- Download a clause `c ∈ φ`. -/
  | downloadClause {M : Config V R} {c : Clause V} (hc : c ∈ φ) :
      open scoped Classical in
      SyntacticStep φ M (.downloadClause c) (insert (c.toPCRPoly R) M)
  /-- Download the Boolean axiom `X l ^ 2 - X l`. -/
  | downloadBool {M : Config V R} (l : Literal V) :
      open scoped Classical in
      SyntacticStep φ M (.downloadBool l) (insert (Algebraic.boolAxiom l) M)
  /-- Download the complementarity axiom `X (v, true) + X (v, false) - 1`. -/
  | downloadComp {M : Config V R} (v : V) :
      open scoped Classical in
      SyntacticStep φ M (.downloadComp v) (insert (PCR.complementAxiom v) M)
  /-- Add a scalar linear combination of two polynomials currently in memory. -/
  | linear {M : Config V R} (a b : R) {p q : MvPolynomial (Literal V) R}
      (hp : p ∈ M) (hq : q ∈ M) :
      open scoped Classical in
      SyntacticStep φ M (.linear a b p q) (insert (C a * p + C b * q) M)
  /-- Multiply a polynomial in memory by a literal variable `X l`. -/
  | mulVar {M : Config V R} (l : Literal V) {p : MvPolynomial (Literal V) R} (hp : p ∈ M) :
      open scoped Classical in
      SyntacticStep φ M (.mulVar l p) (insert (X l * p) M)
  /-- Erase a polynomial from memory. -/
  | erase {M : Config V R} (p : MvPolynomial (Literal V) R) :
      open scoped Classical in
      SyntacticStep φ M (.erase p) (M.erase p)

/-- Syntactic twin-variable PCR derivations from `φ` within monomial space `s`. -/
@[expose] noncomputable def syntacticLTS (φ : CNF V) (s : ℕ) :
    LTS (Config V R) (SyntacticMove V R) where
  Tr M m M' := SyntacticStep φ M m M' ∧ monomialSpace M' ≤ s

variable (R) in
/-- `φ` is **refutable in syntactic PCR monomial space `s`**. -/
@[expose] def SyntacticRefutableInMonomialSpace (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (SyntacticMove V R)) (M : Config V R),
    (syntacticLTS φ s).MTr ∅ ms M ∧ (1 : MvPolynomial (Literal V) R) ∈ M

/-- Every syntactic PCR step is a valid semantic PCR step on the full Boolean cube. -/
theorem SyntacticStep.toSemantic {φ : CNF V} {M M' : Config V R} {m : SyntacticMove V R}
    (h : SyntacticStep φ M m M') : ∃ m', SemanticStepOn φ Set.univ M m' M' := by
  classical
  cases h with
  | downloadClause hc => exact ⟨.download _, .download hc⟩
  | downloadBool l =>
    refine ⟨.infer (Algebraic.boolAxiom l), .infer fun σ _ _ => ?_⟩
    rcases l with ⟨v, b⟩
    cases b <;> cases hσ : σ v <;> simp [Algebraic.boolAxiom, hσ]
  | downloadComp v =>
    exact ⟨.infer (PCR.complementAxiom v), .infer fun σ _ _ => PCR.eval_complementAxiom σ v⟩
  | linear a b hp hq =>
    exact ⟨.infer (C a * _ + C b * _), .infer fun σ _ hM => by simp [hM _ hp, hM _ hq]⟩
  | mulVar l hp =>
    exact ⟨.infer (X l * _), .infer fun σ _ hM => by simp [hM _ hp]⟩
  | erase p => exact ⟨.erase p, .erase p⟩

/-- Every syntactic PCR refutation in monomial space `s` yields a semantic PCR refutation
in monomial space `s`. -/
theorem SyntacticRefutableInMonomialSpace.toSemantic {φ : CNF V} {s : ℕ}
    (h : SyntacticRefutableInMonomialSpace R φ s) : RefutableInMonomialSpace R φ s := by
  obtain ⟨ms, M, hM, h1⟩ := h
  suffices ∀ {A B : Config V R} {ls : List (SyntacticMove V R)},
      (syntacticLTS φ s).MTr A ls B → ∃ ls', (semanticLTS φ s).MTr A ls' B by
    obtain ⟨ls', hls'⟩ := this hM
    exact ⟨ls', M, hls', h1⟩
  intro A B ls hls
  induction hls with
  | refl => exact ⟨[], .refl⟩
  | stepL hstep _ ih =>
    obtain ⟨ls', hls'⟩ := ih
    obtain ⟨m', hm'⟩ := hstep.1.toSemantic
    exact ⟨m' :: ls', .stepL ⟨hm', hstep.2⟩ hls'⟩

end Syntactic

/-! ### Resolution clause space simulation and exact small-space bounds -/

/-- **Resolution clause space bounds semantic PCR monomial space**: every configuration-style
resolution refutation of `φ` in clause space `s` translates into a semantic PCR refutation of
`φ` in monomial space at most `s`. -/
theorem refutableInMonomialSpace_of_resolution_space {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSpace s) : RefutableInMonomialSpace R φ s := by
  classical
  obtain ⟨ms, M, hM, hnil⟩ := h
  suffices ∀ {A B : Finset (Clause V)} {ls : List (ConfigMove V)},
      (φ.configLTS s).MTr A ls B →
        ∃ ls', (semanticLTS φ s).MTr (A.image fun c => c.toPCRPoly R) ls'
          (B.image fun c => c.toPCRPoly R) by
    obtain ⟨ls', hls'⟩ := this hM
    refine ⟨ls', M.image fun c => c.toPCRPoly R, ?_, ?_⟩
    · simpa using hls'
    · exact Finset.mem_image.2 ⟨[], hnil, Clause.toPCRPoly_nil⟩
  intro A B ls hls
  induction hls with
  | refl => exact ⟨[], .refl⟩
  | @stepL A mv A₁ ls B hstep _ ih =>
    obtain ⟨ls', hls'⟩ := ih
    obtain ⟨hstep, hcard⟩ := hstep
    have hsp : ∀ S : Finset (Clause V), S.card ≤ s →
        monomialSpace (S.image fun c => c.toPCRPoly R) ≤ s := fun S hS =>
      (monomialSpace_image_toPCRPoly_le S).trans hS
    cases hstep with
    | @download c hc =>
      refine ⟨.download c :: ls', .stepL ⟨?_, hsp _ hcard⟩ hls'⟩
      simpa only [Finset.image_insert] using SemanticStepOn.download (R := R) (𝒰 := Set.univ) hc
    | @infer c₁ c₂ v h₁ h₂ _ _ =>
      refine ⟨.infer ((c₁.resolvent c₂ v).toPCRPoly R) :: ls', .stepL ⟨?_, hsp _ hcard⟩ hls'⟩
      rw [Finset.image_insert]
      refine SemanticStepOn.infer fun σ _ hmod => ?_
      have he₁ : (c₁.toPCRPoly R).eval (Literal.toPolyAssignment R σ) = 0 :=
        hmod _ (Finset.mem_image_of_mem _ h₁)
      have he₂ : (c₂.toPCRPoly R).eval (Literal.toPolyAssignment R σ) = 0 :=
        hmod _ (Finset.mem_image_of_mem _ h₂)
      by_cases hnt : Nontrivial R
      · have hc₁ : c₁.eval σ = true :=
          (Clause.eval_eq_true_iff_eval_toPCRPoly_eq_zero c₁ σ).2 he₁
        have hc₂ : c₂.eval σ = true :=
          (Clause.eval_eq_true_iff_eval_toPCRPoly_eq_zero c₂ σ).2 he₂
        exact (Clause.eval_eq_true_iff_eval_toPCRPoly_eq_zero (c₁.resolvent c₂ v) σ).1
          (Clause.eval_resolvent v hc₁ hc₂)
      · have : Subsingleton R := not_nontrivial_iff_subsingleton.1 hnt
        exact Subsingleton.elim _ _
    | erase c =>
      by_cases hmem : c.toPCRPoly R ∈ (A.erase c).image (fun d => d.toPCRPoly R)
      · have heq : (A.erase c).image (fun d => d.toPCRPoly R) =
            A.image (fun d => d.toPCRPoly R) := by
          ext p
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨d, ⟨_, hdA⟩, rfl⟩
            exact ⟨d, hdA, rfl⟩
          · rintro ⟨d, hdA, rfl⟩
            rcases eq_or_ne d c with rfl | hne
            · simpa only [Finset.mem_image, Finset.mem_erase] using hmem
            · exact ⟨d, ⟨hne, hdA⟩, rfl⟩
        exact ⟨ls', heq ▸ hls'⟩
      · have heq : (A.erase c).image (fun d => d.toPCRPoly R) =
            (A.image fun d => d.toPCRPoly R).erase (c.toPCRPoly R) := by
          ext p
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨d, ⟨hdc, hdA⟩, rfl⟩
            refine ⟨?_, d, hdA, rfl⟩
            intro heqp
            exact hmem (Finset.mem_image.2 ⟨d, Finset.mem_erase.2 ⟨hdc, hdA⟩, heqp⟩)
          · rintro ⟨hpne, d, hdA, rfl⟩
            refine ⟨d, ⟨?_, hdA⟩, rfl⟩
            rintro rfl
            exact hpne rfl
        refine ⟨.erase (c.toPCRPoly R) :: ls', .stepL ⟨?_, hsp _ hcard⟩ hls'⟩
        rw [heq]
        exact SemanticStepOn.erase (c.toPCRPoly R)

/-- **Soundness and completeness of semantic PCR monomial space**: over any nontrivial
commutative semiring, a CNF formula is refutable in some semantic PCR monomial space iff it is
unsatisfiable. -/
theorem exists_refutableInMonomialSpace_iff_not_satisfiable [Nontrivial R] {φ : CNF V} :
    (∃ s, RefutableInMonomialSpace R φ s) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨s, hs⟩ := CNF.exists_refutableInSpace_iff_not_satisfiable.2 h
    ⟨s, refutableInMonomialSpace_of_resolution_space hs⟩⟩

/-- A formula containing the empty clause is refutable in semantic PCR monomial space `1`. -/
theorem refutableInMonomialSpace_one_of_nil_mem {φ : CNF V} (hφ : [] ∈ φ) :
    RefutableInMonomialSpace R φ 1 := by
  classical
  refine ⟨[.download []], {1}, .stepL ⟨?_, ?_⟩ .refl, Finset.mem_singleton_self _⟩
  · simpa [Clause.toPCRPoly_nil] using SemanticStepOn.download (R := R) (𝒰 := Set.univ) (M := ∅) hφ
  · have hle := monomialSpace_insert_le (R := R) (1 : MvPolynomial (Literal V) R) ∅
    have h1 : (1 : MvPolynomial (Literal V) R).support.card ≤ 1 := by
      simpa [Clause.toPCRPoly_nil] using Clause.card_support_toPCRPoly_le (V := V) (R := R) []
    rw [monomialSpace_empty, add_zero] at hle
    simpa using hle.trans h1

/-- Every reachable configuration of `semanticLTSOn φ 𝒰 s` starting from a configuration of space
at most `s` has monomial space at most `s`. -/
private theorem monomialSpace_le_of_mTr {φ : CNF V} {𝒰 : Set (V → Bool)} {s : ℕ}
    {A B : Config V R} {ms : List (SemanticMove V R)}
    (h : (semanticLTSOn φ 𝒰 s).MTr A ms B) (hA : monomialSpace A ≤ s) :
    monomialSpace B ≤ s := by
  induction h with
  | refl => exact hA
  | stepL hstep _ ih => exact ih hstep.2

/-- Every semantic PCR refutation over a nontrivial commutative semiring requires monomial space
at least `1`. -/
theorem RefutableInMonomialSpaceOn.one_le [Nontrivial R] {φ : CNF V} {𝒰 : Set (V → Bool)}
    {s : ℕ} (h : RefutableInMonomialSpaceOn R φ 𝒰 s) : 1 ≤ s := by
  classical
  obtain ⟨ms, M, hM, h1⟩ := h
  have h0 : (0 : Literal V →₀ ℕ) ∈ distinctMonomials M := by
    refine mem_distinctMonomials.2 ⟨1, h1, ?_⟩
    rw [mem_support_iff, coeff_one]
    simp
  exact (Finset.one_le_card.2 ⟨0, h0⟩).trans (monomialSpace_le_of_mTr hM (by simp))

omit [DecidableEq V] in
/-- Evaluating a monomial at `Literal.toPolyAssignment R σ` equals `0` iff some literal in its
support is falsified by `σ`. -/
private theorem eval_monomial_one_eq_zero_iff [Nontrivial R] (σ : V → Bool)
    (m : Literal V →₀ ℕ) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (monomial m (1 : R)) = 0 ↔
      ∃ l ∈ m.support, σ l.1 ≠ l.2 := by
  rw [eval_monomial, one_mul]
  constructor
  · intro h
    by_contra! hall
    have hprod : m.prod (fun l k => Literal.toPolyAssignment R σ l ^ k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun l hl => ?_
      have hlit : Literal.eval σ l = true := (Literal.eval_eq_true_iff σ l).2 (hall l hl)
      simp [Literal.toPolyAssignment, hlit]
    exact one_ne_zero (hprod ▸ h)
  · rintro ⟨l, hl, hne⟩
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero hl ?_
    have hlit : Literal.eval σ l = false :=
      Bool.eq_false_iff.2 fun ht => hne ((Literal.eval_eq_true_iff σ l).1 ht)
    have hpos : m l ≠ 0 := Finsupp.mem_support_iff.1 hl
    simp [Literal.toPolyAssignment, hlit, zero_pow hpos]

omit [DecidableEq V] in
/-- Every non-constant monomial vanishes at some Boolean assignment. -/
private theorem exists_eval_monomial_eq_zero [Nontrivial R] {m : Literal V →₀ ℕ} (hm : m ≠ 0) :
    ∃ σ : V → Bool,
      MvPolynomial.eval (Literal.toPolyAssignment R σ) (monomial m (1 : R)) = 0 := by
  classical
  obtain ⟨⟨v, b⟩, hl⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
  refine ⟨fun x => if x = v then !b else false, (eval_monomial_one_eq_zero_iff _ m).2
    ⟨(v, b), hl, ?_⟩⟩
  simp

omit [DecidableEq V] in
/-- If `M` has distinct monomials contained in `{m}`, then any Boolean assignment killing `m`
satisfies `M`. -/
private theorem boolModels_of_distinctMonomials_subset_singleton {M : Config V R}
    {m : Literal V →₀ ℕ} (hsub : distinctMonomials M ⊆ {m}) {σ : V → Bool}
    (hkill : MvPolynomial.eval (Literal.toPolyAssignment R σ) (monomial m (1 : R)) = 0) :
    BoolModels R σ M := by
  intro p hp
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m' hm' => ?_
  have hm'eq : m' = m := Finset.mem_singleton.1 (hsub (mem_distinctMonomials.2 ⟨p, hp, hm'⟩))
  subst hm'eq
  have : monomial m' (p.coeff m') = C (p.coeff m') * monomial m' 1 := by
    rw [C_mul_monomial, mul_one]
  rw [this, map_mul, hkill, mul_zero]

/-- **Every semantic PCR refutation of a formula without the empty clause needs monomial space
at least `3`**, over any nontrivial commutative semiring. -/
theorem RefutableInMonomialSpace.three_le [Nontrivial R] {φ : CNF V} (hφ : [] ∉ φ) {s : ℕ}
    (h : RefutableInMonomialSpace R φ s) : 3 ≤ s := by
  classical
  by_contra! hs
  have inv : ∀ {A B : Config V R} {ls : List (SemanticMove V R)},
      (semanticLTS φ s).MTr A ls B →
      monomialSpace A ≤ 2 →
      (∀ m : Literal V →₀ ℕ, m ≠ 0 → distinctMonomials A ⊆ {0, m} →
        ∃ σ : V → Bool, BoolModels R σ A ∧
          MvPolynomial.eval (Literal.toPolyAssignment R σ) (monomial m (1 : R)) = 0) →
      monomialSpace B ≤ 2 ∧
      (∀ m : Literal V →₀ ℕ, m ≠ 0 → distinctMonomials B ⊆ {0, m} →
        ∃ σ : V → Bool, BoolModels R σ B ∧
          MvPolynomial.eval (Literal.toPolyAssignment R σ) (monomial m (1 : R)) = 0) := by
    intro A B ls hls
    induction hls with
    | refl => intro hcard hA; exact ⟨hcard, hA⟩
    | @stepL A mv A₁ ls B hstep _ ih =>
      intro hcardA hA
      have hcard₁ : monomialSpace A₁ ≤ 2 := hstep.2.trans (by omega)
      refine ih hcard₁ fun m hm hsub => ?_
      rcases hstep with ⟨hstep, _⟩
      cases hstep with
      | @download c hc =>
        have hne_nil : c ≠ [] := fun hnil => hφ (hnil ▸ hc)
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hne_nil
        let mc : Literal V →₀ ℕ := ∑ l' ∈ c.toFinset, Finsupp.single l'.negate 1
        have hpoly : c.toPCRPoly R = monomial mc (1 : R) := by
          simp only [Clause.toPCRPoly, mc, ← monomial_sum_one, MvPolynomial.X]
        have hmc_ne : mc ≠ 0 := by
          intro h0
          have := Finset.sum_eq_zero_iff.1 h0 l (List.mem_toFinset.2 hl)
          simp at this
        have hmc_mem : mc ∈ distinctMonomials (insert (c.toPCRPoly R) A) := by
          refine mem_distinctMonomials.2 ⟨c.toPCRPoly R, Finset.mem_insert_self _ _, ?_⟩
          rw [hpoly, mem_support_iff, coeff_monomial]
          simp
        have hmc_eq : mc = m := by
          rcases Finset.mem_insert.1 (hsub hmc_mem) with h0 | h1
          · exact absurd h0 hmc_ne
          · exact Finset.mem_singleton.1 h1
        have hsubA : distinctMonomials A ⊆ {0, m} :=
          (distinctMonomials_subset_of_subset (Finset.subset_insert _ _)).trans hsub
        obtain ⟨σ, hσA, hkill⟩ := hA m hm hsubA
        refine ⟨σ, boolModels_insert.2 ⟨?_, hσA⟩, hkill⟩
        rw [hpoly, hmc_eq]
        exact hkill
      | @infer p hp =>
        have hsubA : distinctMonomials A ⊆ {0, m} :=
          (distinctMonomials_subset_of_subset (Finset.subset_insert _ _)).trans hsub
        obtain ⟨σ, hσA, hkill⟩ := hA m hm hsubA
        exact ⟨σ, boolModels_insert.2 ⟨hp σ (Set.mem_univ _) hσA, hσA⟩, hkill⟩
      | erase p =>
        by_cases h0 : (0 : Literal V →₀ ℕ) ∈ distinctMonomials (A.erase p)
        · by_cases hm_mem : m ∈ distinctMonomials (A.erase p)
          · have hpair : ({0, m} : Finset (Literal V →₀ ℕ)) ⊆ distinctMonomials (A.erase p) := by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact h0
              · rw [Finset.mem_singleton.1 hx]; exact hm_mem
            have hsubA' : ({0, m} : Finset (Literal V →₀ ℕ)) ⊆ distinctMonomials A :=
              hpair.trans (distinctMonomials_subset_of_subset (Finset.erase_subset p A))
            have hcard_pair : ({0, m} : Finset (Literal V →₀ ℕ)).card = 2 :=
              Finset.card_pair hm.symm
            have heq : distinctMonomials A = {0, m} :=
              (Finset.eq_of_subset_of_card_le hsubA' (by rw [hcard_pair]; exact hcardA)).symm
            obtain ⟨σ, hσA, hkill⟩ := hA m hm heq.subset
            exact ⟨σ, hσA.mono (Finset.erase_subset p A), hkill⟩
          · have h0A : (0 : Literal V →₀ ℕ) ∈ distinctMonomials A :=
              distinctMonomials_subset_of_subset (Finset.erase_subset p A) h0
            have hexA : ∃ m' : Literal V →₀ ℕ, m' ≠ 0 ∧ distinctMonomials A ⊆ {0, m'} := by
              by_cases hne : ((distinctMonomials A).erase 0).Nonempty
              · obtain ⟨m', hm'⟩ := hne
                refine ⟨m', (Finset.mem_erase.1 hm').1, fun x hx => ?_⟩
                by_cases hx0 : x = 0
                · simp [hx0]
                · have hcard_er : ((distinctMonomials A).erase 0).card ≤ 1 := by
                    have := Finset.card_erase_add_one h0A
                    unfold monomialSpace at hcardA
                    omega
                  have hxm' : x = m' := Finset.card_le_one.1 hcard_er
                    x (Finset.mem_erase.2 ⟨hx0, hx⟩) m' hm'
                  simp [hxm']
              · rw [Finset.not_nonempty_iff_eq_empty] at hne
                refine ⟨m, hm, fun x hx => ?_⟩
                by_contra hnot
                have hx0 : x ≠ 0 := fun h0' => hnot (by simp [h0'])
                have : x ∈ (distinctMonomials A).erase 0 := Finset.mem_erase.2 ⟨hx0, hx⟩
                rw [hne] at this
                simp at this
            obtain ⟨m', hm', hsubA⟩ := hexA
            obtain ⟨σ, hσA, _⟩ := hA m' hm' hsubA
            obtain ⟨q, hq_mem, h0q⟩ := mem_distinctMonomials.1 h0
            have hq_sub : q.support ⊆ {0} := fun x hx => by
              rcases Finset.mem_insert.1 (hsub (mem_distinctMonomials.2 ⟨q, hq_mem, hx⟩)) with
                rfl | hxm
              · exact Finset.mem_singleton_self 0
              · rw [Finset.mem_singleton.1 hxm] at hx
                exact absurd (mem_distinctMonomials.2 ⟨q, hq_mem, hx⟩) hm_mem
            have hq_eval := hσA q (Finset.mem_of_mem_erase hq_mem)
            rw [q.as_sum] at hq_eval
            rw [Finset.sum_subset hq_sub (fun x _ hx => by simp [notMem_support_iff.1 hx]),
              Finset.sum_singleton, eval_monomial, Finsupp.prod_zero_index, mul_one] at hq_eval
            exact absurd hq_eval (mem_support_iff.1 h0q)
        · have hsub1 : distinctMonomials (A.erase p) ⊆ {m} := fun x hx => by
            rcases Finset.mem_insert.1 (hsub hx) with rfl | hxm
            · exact absurd hx h0
            · exact hxm
          obtain ⟨σ, hkill⟩ := exists_eval_monomial_eq_zero (R := R) hm
          exact ⟨σ, boolModels_of_distinctMonomials_subset_singleton hsub1 hkill, hkill⟩
  obtain ⟨ms, M, hM, h1⟩ := h
  obtain ⟨hMcard, hMinv⟩ := inv hM (by simp) (fun m hm _ =>
    let ⟨σ, hkill⟩ := exists_eval_monomial_eq_zero (R := R) hm
    ⟨σ, boolModels_empty σ, hkill⟩)
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    have h0 : (0 : Literal V →₀ ℕ) ∈ distinctMonomials M := by
      refine mem_distinctMonomials.2 ⟨1, h1, ?_⟩
      rw [mem_support_iff, coeff_one]
      simp
    have hex : ∃ m : Literal V →₀ ℕ, m ≠ 0 ∧ distinctMonomials M ⊆ {0, m} := by
      by_cases hne : ((distinctMonomials M).erase 0).Nonempty
      · obtain ⟨m, hm⟩ := hne
        refine ⟨m, (Finset.mem_erase.1 hm).1, fun x hx => ?_⟩
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hcard_er : ((distinctMonomials M).erase 0).card ≤ 1 := by
            have := Finset.card_erase_add_one h0
            unfold monomialSpace at hMcard
            omega
          have hxm : x = m := Finset.card_le_one.1 hcard_er
            x (Finset.mem_erase.2 ⟨hx0, hx⟩) m hm
          simp [hxm]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨Finsupp.single (v, true) 1, by simp, fun x hx => ?_⟩
        by_contra hnot
        have hx0 : x ≠ 0 := fun h0' => hnot (by simp [h0'])
        have : x ∈ (distinctMonomials M).erase 0 := Finset.mem_erase.2 ⟨hx0, hx⟩
        rw [hne] at this
        simp at this
    obtain ⟨m, hm, hsub⟩ := hex
    obtain ⟨σ, hσM, _⟩ := hMinv m hm hsub
    exact not_boolModels_of_one_mem h1 hσM
  · refine (RefutableInMonomialSpace.not_satisfiable ⟨ms, M, hM, h1⟩) ⟨fun v => (hV ⟨v⟩).elim, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    cases c with
    | nil => exact absurd hc hφ
    | cons l _ => exact (hV ⟨l.1⟩).elim

end TransitionSystems

/-! ### Partial assignments, block-admissibility, and monomial-count locality -/

section PartialAssignments

variable {V : Type*}

/-- A partial Boolean assignment with a finite domain `dom : Finset V`, canonicalized to `false`
outside `dom` so structural equality is determined by `dom` and values on `dom`. -/
@[ext]
structure PartialAssign (V : Type*) where
  /-- The finite set of variables assigned by this partial assignment. -/
  dom : Finset V
  /-- The Boolean value assigned to each variable (`false` outside `dom`). -/
  val : V → Bool
  /-- Canonicalization outside `dom`. -/
  val_eq_false_of_notMem : ∀ v, v ∉ dom → val v = false

namespace PartialAssign

/-- Two partial assignments with the same domain and equal values on that domain are equal. -/
theorem ext_dom {α β : PartialAssign V} (hdom : α.dom = β.dom)
    (hval : ∀ v ∈ α.dom, α.val v = β.val v) : α = β := by
  ext v
  · exact hdom ▸ Iff.rfl
  · by_cases hv : v ∈ α.dom
    · exact hval v hv
    · rw [α.val_eq_false_of_notMem v hv, β.val_eq_false_of_notMem v (hdom ▸ hv)]

/-- The empty partial assignment with empty domain. -/
@[expose] def empty : PartialAssign V where
  dom := ∅
  val _ := false
  val_eq_false_of_notMem _ _ := rfl

@[simp] theorem dom_empty : (empty : PartialAssign V).dom = ∅ := rfl
@[simp] theorem val_empty (v : V) : (empty : PartialAssign V).val v = false := rfl

/-- A total assignment `σ` extends a partial assignment `α` when they agree on `α.dom`. -/
@[expose] def Extends (σ : V → Bool) (α : PartialAssign V) : Prop :=
  ∀ v ∈ α.dom, σ v = α.val v

@[simp] theorem extends_empty (σ : V → Bool) : Extends σ empty := by
  simp [Extends]

/-- A partial assignment `α` **kills** a monomial `m` when some literal in `m.support` has its
variable in `α.dom` assigned the opposite polarity. -/
@[expose] def KillsMon (α : PartialAssign V) (m : Literal V →₀ ℕ) : Prop :=
  ∃ l ∈ m.support, l.1 ∈ α.dom ∧ α.val l.1 ≠ l.2

/-- A partial assignment `α` **satisfies a clause** `c` when some literal `l ∈ c` has its
variable in `α.dom` assigned `l.2`. -/
@[expose] def SatisfiesClause (α : PartialAssign V) (c : Clause V) : Prop :=
  ∃ l ∈ c, l.1 ∈ α.dom ∧ α.val l.1 = l.2

/-- If `α` satisfies a clause `c`, then every total extension of `α` evaluates `c` to `true`. -/
theorem SatisfiesClause.eval_eq_true {α : PartialAssign V} {c : Clause V}
    (h : α.SatisfiesClause c) {σ : V → Bool} (hσ : Extends σ α) : c.eval σ = true := by
  obtain ⟨l, hl, hdom, hval⟩ := h
  rw [Clause.eval_eq_true_iff]
  exact ⟨l, hl, by rw [hσ l.1 hdom, hval]⟩

/-- A partial assignment `α` satisfies a polynomial `p` on a domain `𝒰` if `p` vanishes at every
total assignment `σ ∈ 𝒰` extending `α`. -/
@[expose] def SatisfiesPolyOn (R : Type*) [CommSemiring R] (𝒰 : Set (V → Bool))
    (α : PartialAssign V) (p : MvPolynomial (Literal V) R) : Prop :=
  ∀ σ ∈ 𝒰, Extends σ α → MvPolynomial.eval (Literal.toPolyAssignment R σ) p = 0

/-- A partial assignment `α` satisfies a PCR configuration `M` on `𝒰` if it satisfies every
polynomial in `M` on `𝒰`. -/
@[expose] def SatisfiesConfigOn (R : Type*) [CommSemiring R] (𝒰 : Set (V → Bool))
    (α : PartialAssign V) (M : Config V R) : Prop :=
  ∀ p ∈ M, α.SatisfiesPolyOn R 𝒰 p

/-- Satisfying a clause `c` implies satisfying its PCR polynomial `c.toPCRPoly R` on `𝒰`. -/
theorem SatisfiesClause.satisfiesPolyOn {R : Type*} [CommSemiring R] [DecidableEq V]
    {𝒰 : Set (V → Bool)} {α : PartialAssign V} {c : Clause V} (h : α.SatisfiesClause c) :
    α.SatisfiesPolyOn R 𝒰 (c.toPCRPoly R) := by
  intro σ _ hσ
  rw [Clause.eval_toPCRPoly, h.eval_eq_true hσ]
  simp

section DecidableOps

variable [DecidableEq V]

/-- Single-variable partial assignment setting `v ↦ b`. -/
@[expose] def single (v : V) (b : Bool) : PartialAssign V where
  dom := {v}
  val x := if x = v then b else false
  val_eq_false_of_notMem x hx := by
    rw [Finset.mem_singleton] at hx
    simp [hx]

@[simp] theorem dom_single (v : V) (b : Bool) : (single v b).dom = {v} := rfl
@[simp] theorem val_single_self (v : V) (b : Bool) : (single v b).val v = b := by simp [single]

/-- Restrict a total Boolean assignment `σ` to a finite domain `D`. -/
@[expose] def ofTotal (D : Finset V) (σ : V → Bool) : PartialAssign V where
  dom := D
  val x := if x ∈ D then σ x else false
  val_eq_false_of_notMem _ hx := by simp [hx]

@[simp] theorem dom_ofTotal (D : Finset V) (σ : V → Bool) : (ofTotal D σ).dom = D := rfl

theorem val_ofTotal_of_mem {D : Finset V} {σ : V → Bool} {v : V} (hv : v ∈ D) :
    (ofTotal D σ).val v = σ v := by simp [ofTotal, hv]

/-- Overwrite a total assignment `σ` with `α` on `α.dom`. -/
@[expose] def overwrite (α : PartialAssign V) (σ : V → Bool) : V → Bool :=
  fun v => if v ∈ α.dom then α.val v else σ v

theorem overwrite_of_mem (α : PartialAssign V) (σ : V → Bool) {v : V} (hv : v ∈ α.dom) :
    α.overwrite σ v = α.val v := by simp [overwrite, hv]

theorem overwrite_of_notMem (α : PartialAssign V) (σ : V → Bool) {v : V} (hv : v ∉ α.dom) :
    α.overwrite σ v = σ v := by simp [overwrite, hv]

@[simp] theorem overwrite_empty (σ : V → Bool) : empty.overwrite σ = σ := by
  funext v
  simp [overwrite]

theorem overwrite_extends (α : PartialAssign V) (σ : V → Bool) :
    Extends (α.overwrite σ) α := fun _ hv => overwrite_of_mem α σ hv

theorem overwrite_eq_of_extends {α : PartialAssign V} {σ : V → Bool} (h : Extends σ α) :
    α.overwrite σ = σ := by
  funext v
  by_cases hv : v ∈ α.dom
  · rw [overwrite_of_mem _ _ hv, h v hv]
  · exact overwrite_of_notMem _ _ hv

theorem overwrite_ofTotal_self (D : Finset V) (σ : V → Bool) :
    (ofTotal D σ).overwrite σ = σ :=
  overwrite_eq_of_extends fun _ hv => (val_ofTotal_of_mem hv).symm

theorem extends_overwrite_of_disjoint {α β : PartialAssign V} {σ : V → Bool}
    (hdisj : Disjoint α.dom β.dom) (hσ : Extends σ β) :
    Extends (α.overwrite σ) β := fun v hv => by
  rw [overwrite_of_notMem _ _ (Finset.disjoint_right.1 hdisj hv)]
  exact hσ v hv

/-- Update a single coordinate `v` of `α` to `b` without changing `α.dom`. -/
@[expose] def update (α : PartialAssign V) (v : V) (b : Bool) : PartialAssign V where
  dom := α.dom
  val x := if x ∈ α.dom then (if x = v then b else α.val x) else false
  val_eq_false_of_notMem _ hx := by simp [hx]

@[simp] theorem dom_update (α : PartialAssign V) (v : V) (b : Bool) :
    (α.update v b).dom = α.dom := rfl

theorem val_update_self {α : PartialAssign V} {v : V} (hv : v ∈ α.dom) (b : Bool) :
    (α.update v b).val v = b := by
  simp [update, hv]

theorem val_update_of_ne (α : PartialAssign V) {v x : V} (hne : x ≠ v) (b : Bool) :
    (α.update v b).val x = α.val x := by
  by_cases hx : x ∈ α.dom
  · simp [update, hx, hne]
  · simp [update, hx, α.val_eq_false_of_notMem x hx]

/-- Merge two partial assignments, giving precedence to `α` on `α.dom`. -/
@[expose] def merge (α β : PartialAssign V) : PartialAssign V where
  dom := α.dom ∪ β.dom
  val x := if x ∈ α.dom then α.val x else β.val x
  val_eq_false_of_notMem x hx := by
    rw [Finset.mem_union, not_or] at hx
    simp [hx.1, β.val_eq_false_of_notMem x hx.2]

@[simp] theorem dom_merge (α β : PartialAssign V) : (α.merge β).dom = α.dom ∪ β.dom := rfl

@[simp] theorem merge_empty_left (α : PartialAssign V) : empty.merge α = α := by
  apply ext_dom (by simp)
  intro v _
  simp [merge]

@[simp] theorem merge_empty_right (α : PartialAssign V) : α.merge empty = α := by
  apply ext_dom (by simp)
  intro v hv
  have hv' : v ∈ α.dom := by simpa using hv
  simp [merge, hv']

theorem overwrite_merge (α β : PartialAssign V) (σ : V → Bool) :
    (α.merge β).overwrite σ = α.overwrite (β.overwrite σ) := by
  funext v
  by_cases hα : v ∈ α.dom
  · simp [overwrite, merge, hα]
  · by_cases hβ : v ∈ β.dom <;> simp [overwrite, merge, hα, hβ]

theorem extends_merge_iff {α β : PartialAssign V} {σ : V → Bool}
    (hdisj : Disjoint α.dom β.dom) :
    Extends σ (α.merge β) ↔ Extends σ α ∧ Extends σ β := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simpa [merge, hv] using h v (Finset.mem_union_left _ hv)
    · have hnot : v ∉ α.dom := Finset.disjoint_right.1 hdisj hv
      simpa [merge, hnot] using h v (Finset.mem_union_right _ hv)
  · rintro ⟨hα, hβ⟩ v hv
    rcases Finset.mem_union.1 hv with h | h
    · simpa [merge, h] using hα v h
    · have hnot : v ∉ α.dom := Finset.disjoint_right.1 hdisj h
      simpa [merge, hnot] using hβ v h

theorem killsMon_merge_left {α β : PartialAssign V} {m : Literal V →₀ ℕ}
    (h : α.KillsMon m) : (α.merge β).KillsMon m := by
  obtain ⟨l, hl, hdom, hval⟩ := h
  exact ⟨l, hl, Finset.mem_union_left _ hdom, by simpa [merge, hdom] using hval⟩

theorem killsMon_merge_right {α β : PartialAssign V} {m : Literal V →₀ ℕ}
    (hdisj : Disjoint α.dom β.dom) (h : β.KillsMon m) : (α.merge β).KillsMon m := by
  obtain ⟨l, hl, hdom, hval⟩ := h
  have hnot : l.1 ∉ α.dom := Finset.disjoint_right.1 hdisj hdom
  exact ⟨l, hl, Finset.mem_union_right _ hdom, by simpa [merge, hnot] using hval⟩

/-- Fold-merge a list of partial assignments. -/
@[expose] def mergeList : List (PartialAssign V) → PartialAssign V
  | [] => empty
  | α :: l => α.merge (mergeList l)

@[simp] theorem mergeList_nil : (mergeList ([] : List (PartialAssign V))) = empty := rfl

@[simp] theorem mergeList_cons (α : PartialAssign V) (l : List (PartialAssign V)) :
    mergeList (α :: l) = α.merge (mergeList l) := rfl

theorem mem_dom_mergeList {l : List (PartialAssign V)} {v : V} :
    v ∈ (mergeList l).dom ↔ ∃ α ∈ l, v ∈ α.dom := by
  induction l with
  | nil => simp
  | cons α l ih =>
    simp [ih]

theorem overwrite_mergeList (l : List (PartialAssign V)) (σ : V → Bool) :
    (mergeList l).overwrite σ = l.foldr PartialAssign.overwrite σ := by
  induction l with
  | nil => simp
  | cons α l ih =>
    simp [overwrite_merge, ih]

theorem extends_mergeList_iff {l : List (PartialAssign V)} {σ : V → Bool}
    (hdisj : l.Pairwise fun α β => Disjoint α.dom β.dom) :
    Extends σ (mergeList l) ↔ ∀ α ∈ l, Extends σ α := by
  induction l with
  | nil => simp
  | cons α l ih =>
    rw [List.pairwise_cons] at hdisj
    have hd : Disjoint α.dom (mergeList l).dom := by
      refine Finset.disjoint_left.2 fun v hvα hvl => ?_
      obtain ⟨β, hβ, hvβ⟩ := mem_dom_mergeList.1 hvl
      exact Finset.disjoint_left.1 (hdisj.1 β hβ) hvα hvβ
    rw [mergeList_cons, extends_merge_iff hd, ih hdisj.2]
    simp

theorem killsMon_mergeList {l : List (PartialAssign V)} {α : PartialAssign V}
    {m : Literal V →₀ ℕ} (hdisj : l.Pairwise fun γ δ => Disjoint γ.dom δ.dom)
    (hα : α ∈ l) (hkill : α.KillsMon m) : (mergeList l).KillsMon m := by
  induction l with
  | nil => simp at hα
  | cons β l ih =>
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.1 hα with rfl | hαl
    · exact killsMon_merge_left hkill
    · have hd : Disjoint β.dom (mergeList l).dom := by
        refine Finset.disjoint_left.2 fun v hvβ hvl => ?_
        obtain ⟨γ, hγ, hvγ⟩ := mem_dom_mergeList.1 hvl
        exact Finset.disjoint_left.1 (hdisj.1 γ hγ) hvβ hvγ
      exact killsMon_merge_right hd (ih hdisj.2 hαl)

/-- A partial assignment `α` is **block-admissible** for a domain `𝒰 ⊆ (V → Bool)` if:
1. overwriting any `σ ∈ 𝒰` with `α` remains in `𝒰`, and
2. from every `σ ∈ 𝒰`, one can transform `ofTotal α.dom σ` into `α` via a finite sequence of
   single-variable flips inside `α.dom`, each flipping one variable from `!α.val v` to `α.val v`,
   such that every intermediate partial assignment preserves `𝒰` under `overwrite`. -/
@[expose] def BlockAdmissible (𝒰 : Set (V → Bool)) (α : PartialAssign V) : Prop :=
  (∀ σ ∈ 𝒰, α.overwrite σ ∈ 𝒰) ∧
  ∀ σ ∈ 𝒰, ∃ (L : ℕ) (y : Fin (L + 1) → PartialAssign V),
    (∀ i, (y i).dom = α.dom) ∧
    y 0 = ofTotal α.dom σ ∧
    y (Fin.last L) = α ∧
    (∀ i, ∀ τ ∈ 𝒰, (y i).overwrite τ ∈ 𝒰) ∧
    ∀ i : Fin L, ∃ v ∈ α.dom,
      (y i.castSucc).val v = !α.val v ∧
      y i.succ = (y i.castSucc).update v (α.val v)

private theorem exists_monotone_path_univ (α : PartialAssign V) :
    ∀ (n : ℕ) (β : PartialAssign V),
      β.dom = α.dom →
      (α.dom.filter fun v => β.val v ≠ α.val v).card = n →
      ∃ y : Fin (n + 1) → PartialAssign V,
        (∀ i, (y i).dom = α.dom) ∧
        y 0 = β ∧
        y (Fin.last n) = α ∧
        ∀ i : Fin n, ∃ v ∈ α.dom,
          (y i.castSucc).val v = !α.val v ∧
          y i.succ = (y i.castSucc).update v (α.val v) := by
  intro n
  induction n with
  | zero =>
    intro β hdom hcard
    have hβ : β = α := by
      refine ext_dom hdom fun v hv => ?_
      rw [Finset.card_eq_zero] at hcard
      by_contra hne
      have : v ∈ α.dom.filter (fun v => β.val v ≠ α.val v) :=
        Finset.mem_filter.2 ⟨hdom ▸ hv, hne⟩
      rw [hcard] at this
      simp at this
    subst hβ
    exact ⟨fun _ => β, fun _ => rfl, rfl, rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro β hdom hcard
    have hne : (α.dom.filter fun v => β.val v ≠ α.val v).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvdom, hvne⟩ := Finset.mem_filter.1 hv
    let β' := β.update v (α.val v)
    have hβ'dom : β'.dom = α.dom := hdom
    have hfilt : (α.dom.filter fun x => β'.val x ≠ α.val x) =
        (α.dom.filter fun x => β.val x ≠ α.val x).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hne'⟩
        have hxv : x ≠ v := by
          rintro rfl
          exact hne' (val_update_self (hdom.symm ▸ hvdom) _)
        rw [val_update_of_ne β hxv] at hne'
        exact ⟨hxv, hx, hne'⟩
      · rintro ⟨hxv, hx, hne'⟩
        refine ⟨hx, ?_⟩
        rw [val_update_of_ne β hxv]
        exact hne'
    have hcard' : (α.dom.filter fun x => β'.val x ≠ α.val x).card = n := by
      rw [hfilt, Finset.card_erase_of_mem hv, hcard]
      omega
    obtain ⟨y', hy'dom, hy'0, hy'last, hy'step⟩ := ih β' hβ'dom hcard'
    refine ⟨Fin.cons β y', ?_, rfl, ?_, ?_⟩
    · intro i
      exact Fin.cases hdom hy'dom i
    · have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
      rw [hlast, Fin.cons_succ]
      exact hy'last
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨v, hvdom, ?_, ?_⟩
        · cases h1 : β.val v <;> cases h2 : α.val v <;> simp_all
        · simp [β', hy'0]
      · simpa using hy'step j

/-- Every partial assignment is block-admissible on the full Boolean cube `Set.univ`. -/
theorem blockAdmissible_univ (α : PartialAssign V) : BlockAdmissible Set.univ α := by
  refine ⟨fun _ _ => trivial, fun σ _ => ?_⟩
  let β := ofTotal α.dom σ
  obtain ⟨y, hydom, hy0, hyL, hystep⟩ :=
    exists_monotone_path_univ α (α.dom.filter fun v => β.val v ≠ α.val v).card β rfl rfl
  exact ⟨_, y, hydom, hy0, hyL, fun _ _ _ => trivial, hystep⟩

/-! ### Polynomial restriction and the `2^t` monomial-count locality theorem -/

/-- Partial evaluation factor of a monomial `m` on the variables assigned by `y`. -/
private noncomputable def evalMonOn (R : Type*) [CommSemiring R]
    (y : PartialAssign V) (m : Literal V →₀ ℕ) : R :=
  ∏ l ∈ m.support.filter fun l => l.1 ∈ y.dom, if y.val l.1 = l.2 then 1 else 0

/-- Drop all literal indeterminates whose underlying variable lies in `D`. -/
private noncomputable def dropDom (D : Finset V) (m : Literal V →₀ ℕ) : Literal V →₀ ℕ :=
  m.filter fun l => l.1 ∉ D

/-- Restrict a polynomial `p` by `y`, keeping only monomials in `p.support` where `P m = true`. -/
private noncomputable def restrictFilter (R : Type*) [CommSemiring R]
    (y : PartialAssign V) (P : (Literal V →₀ ℕ) → Bool)
    (p : MvPolynomial (Literal V) R) : MvPolynomial (Literal V) R :=
  ∑ m ∈ p.support.filter fun m => P m = true,
    monomial (dropDom y.dom m) (p.coeff m * evalMonOn R y m)

/-- Restrict a polynomial `p` by substituting the partial assignment `y` on `y.dom`. -/
noncomputable def restrictPoly (R : Type*) [CommSemiring R]
    (y : PartialAssign V) (p : MvPolynomial (Literal V) R) : MvPolynomial (Literal V) R :=
  restrictFilter R y (fun _ => true) p

private theorem evalMonOn_eq_zero_of_killsMon {R : Type*} [CommSemiring R]
    {y : PartialAssign V} {m : Literal V →₀ ℕ} (h : y.KillsMon m) :
    evalMonOn R y m = 0 := by
  obtain ⟨l, hl, hdom, hval⟩ := h
  unfold evalMonOn
  refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hl, hdom⟩) ?_
  simp [hval]

private theorem eval_monomial_overwrite {R : Type*} [CommSemiring R]
    (y : PartialAssign V) (σ : V → Bool) (m : Literal V →₀ ℕ) (c : R) :
    MvPolynomial.eval (Literal.toPolyAssignment R (y.overwrite σ)) (monomial m c) =
      MvPolynomial.eval (Literal.toPolyAssignment R σ)
        (monomial (dropDom y.dom m) (c * evalMonOn R y m)) := by
  simp only [eval_monomial, Finsupp.prod]
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun l => l.1 ∈ y.dom), ← mul_assoc]
  congr 1
  · congr 1
    unfold evalMonOn
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨hlm, hldom⟩ := Finset.mem_filter.1 hl
    have hpos : m l ≠ 0 := Finsupp.mem_support_iff.1 hlm
    have hev : Literal.toPolyAssignment R (y.overwrite σ) l =
        if y.val l.1 = l.2 then 1 else 0 := by
      unfold Literal.toPolyAssignment
      have hlit : Literal.eval (y.overwrite σ) l = decide (y.val l.1 = l.2) := by
        cases h : Literal.eval (y.overwrite σ) l
        · symm
          rw [decide_eq_false_iff_not]
          intro heq
          have : Literal.eval (y.overwrite σ) l = true :=
            (Literal.eval_eq_true_iff _ _).2 (by rw [overwrite_of_mem _ _ hldom, heq])
          rw [h] at this
          exact Bool.false_ne_true this
        · symm
          rw [decide_eq_true_eq]
          have := (Literal.eval_eq_true_iff _ _).1 h
          rwa [overwrite_of_mem _ _ hldom] at this
      rw [hlit]
      by_cases hval : y.val l.1 = l.2 <;> simp [hval]
    rw [hev]
    by_cases hval : y.val l.1 = l.2
    · simp [hval]
    · simp [hval, zero_pow hpos]
  · have hsup : (dropDom y.dom m).support = m.support.filter (fun l => l.1 ∉ y.dom) := by
      ext l
      simp [dropDom, Finsupp.mem_support_iff]
    rw [hsup]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hnot : l.1 ∉ y.dom := (Finset.mem_filter.1 hl).2
    have hml : dropDom y.dom m l = m l := by
      simp [dropDom, hnot]
    have hlit : Literal.eval (y.overwrite σ) l = Literal.eval σ l := by
      cases l with
      | mk v b =>
        simp [Literal.eval, overwrite_of_notMem _ _ hnot]
    simp [Literal.toPolyAssignment, hlit, hml]

private theorem eval_restrictFilter_add_not {R : Type*} [CommSemiring R]
    (y : PartialAssign V) (P : (Literal V →₀ ℕ) → Bool) (p : MvPolynomial (Literal V) R)
    (σ : V → Bool) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (restrictFilter R y P p) +
      MvPolynomial.eval (Literal.toPolyAssignment R σ)
        (restrictFilter R y (fun m => !P m) p) =
      MvPolynomial.eval (Literal.toPolyAssignment R (y.overwrite σ)) p := by
  simp only [restrictFilter, map_sum]
  have h1 : ∀ m, MvPolynomial.eval (Literal.toPolyAssignment R σ)
        (monomial (dropDom y.dom m) (p.coeff m * evalMonOn R y m)) =
      MvPolynomial.eval (Literal.toPolyAssignment R (y.overwrite σ))
        (monomial m (p.coeff m)) := fun m => (eval_monomial_overwrite y σ m (p.coeff m)).symm
  simp only [h1]
  have hfilt : (p.support.filter fun m => (!P m) = true) =
      (p.support.filter fun m => ¬ (P m = true)) := by
    ext m
    simp
  rw [hfilt, Finset.sum_filter_add_sum_filter_not, ← map_sum, ← p.as_sum]

/-- Evaluating `restrictPoly R y p` at `σ` equals evaluating `p` at `y.overwrite σ`. -/
theorem eval_restrictPoly {R : Type*} [CommSemiring R]
    (y : PartialAssign V) (p : MvPolynomial (Literal V) R) (σ : V → Bool) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (restrictPoly R y p) =
      MvPolynomial.eval (Literal.toPolyAssignment R (y.overwrite σ)) p := by
  have h := eval_restrictFilter_add_not y (fun _ => true) p σ
  have hempty : restrictFilter R y (fun _ => !true) p = 0 := by
    simp [restrictFilter]
  rw [hempty, map_zero, add_zero] at h
  exact h

private theorem support_restrictFilter_subset {R : Type*} [CommSemiring R]
    (y : PartialAssign V) (P : (Literal V →₀ ℕ) → Bool) (p : MvPolynomial (Literal V) R) :
    open scoped Classical in
    (restrictFilter R y P p).support ⊆
      (p.support.filter fun m => P m = true ∧ ¬ y.KillsMon m).image (dropDom y.dom) := by
  classical
  intro m' hm'
  rw [mem_support_iff] at hm'
  by_contra hnot
  apply hm'
  simp only [restrictFilter, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  by_cases hkill : y.KillsMon m
  · simp [evalMonOn_eq_zero_of_killsMon hkill]
  · have hne : dropDom y.dom m ≠ m' := by
      intro heq
      apply hnot
      refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨?_, ?_, hkill⟩, heq⟩
      · exact (Finset.mem_filter.1 hm).1
      · exact (Finset.mem_filter.1 hm).2
    simp [coeff_monomial, hne]

private theorem card_support_restrictFilter_le {R : Type*} [CommSemiring R]
    (y : PartialAssign V) (P : (Literal V →₀ ℕ) → Bool) (p : MvPolynomial (Literal V) R) :
    open scoped Classical in
    (restrictFilter R y P p).support.card ≤
      (p.support.filter fun m => P m = true ∧ ¬ y.KillsMon m).card := by
  classical
  exact (Finset.card_le_card (support_restrictFilter_subset y P p)).trans Finset.card_image_le

/-- The support of `restrictPoly R y p` has cardinality at most the number of monomials of `p`
not killed by `y`. -/
theorem card_support_restrictPoly_le {R : Type*} [CommSemiring R]
    (y : PartialAssign V) (p : MvPolynomial (Literal V) R) :
    open scoped Classical in
    (restrictPoly R y p).support.card ≤ (p.support.filter fun m => ¬ y.KillsMon m).card := by
  classical
  simpa [restrictPoly] using card_support_restrictFilter_le y (fun _ => true) p

/-- Every monomial surviving in `restrictPoly R y p` comes from a monomial of `p` not killed by
`y`; hence if `α` kills no such monomial, then `α` kills no monomial of `restrictPoly R y p`. -/
theorem not_killsMon_of_mem_support_restrictPoly {R : Type*} [CommSemiring R]
    {α y : PartialAssign V} {p : MvPolynomial (Literal V) R}
    (h : ∀ m ∈ p.support, ¬ y.KillsMon m → ¬ α.KillsMon m) :
    ∀ m' ∈ (restrictPoly R y p).support, ¬ α.KillsMon m' := by
  classical
  intro m' hm'
  have hsub := support_restrictFilter_subset y (fun _ => true) p hm'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hsub
  obtain ⟨hmp, _, hny⟩ := Finset.mem_filter.1 hm
  rintro ⟨l, hl, hdom, hval⟩
  have hlm : l ∈ m.support := by
    rw [Finsupp.mem_support_iff] at hl ⊢
    by_cases hnot : l.1 ∉ y.dom
    · simpa [dropDom, hnot] using hl
    · simp [dropDom, hnot] at hl
  exact h m hmp hny ⟨l, hlm, hdom, hval⟩

private theorem not_killsMon_restrictFilter {R : Type*} [CommSemiring R]
    {α y : PartialAssign V} {P : (Literal V →₀ ℕ) → Bool} {p : MvPolynomial (Literal V) R}
    (h : ∀ m ∈ p.support, ¬ α.KillsMon m) :
    ∀ m' ∈ (restrictFilter R y P p).support, ¬ α.KillsMon m' := by
  classical
  intro m' hm'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (support_restrictFilter_subset y P p hm')
  have hmp : m ∈ p.support := (Finset.mem_filter.1 hm).1
  rintro ⟨l, hl, hdom, hval⟩
  have hlm : l ∈ m.support := by
    rw [Finsupp.mem_support_iff] at hl ⊢
    by_cases hnot : l.1 ∉ y.dom
    · simpa [dropDom, hnot] using hl
    · simp [dropDom, hnot] at hl
  exact h m hmp ⟨l, hlm, hdom, hval⟩

private theorem exists_transition_fin :
    ∀ {L : ℕ} (P : Fin (L + 1) → Prop), P 0 → ¬ P (Fin.last L) →
      ∃ i : Fin L, P i.castSucc ∧ ¬ P i.succ
  | 0, P, h0, hlast => absurd h0 hlast
  | L + 1, P, h0, hlast => by
    by_cases h1 : P (Fin.succ 0)
    · obtain ⟨i, hi1, hi2⟩ :=
        exists_transition_fin (L := L) (fun j => P j.succ) h1 (by simpa using hlast)
      exact ⟨i.succ, hi1, hi2⟩
    · exact ⟨0, h0, h1⟩

/-- **`2^t` Monomial-Count Locality Theorem**: if a polynomial `p` over any commutative ring `R`
does not vanish identically on `𝒰`, yet vanishes on `𝒰` under each of `t = S.card` pairwise
disjoint block-admissible partial assignments in `S` — none of which kills any monomial of `p` —
then `p` must have at least `2 ^ S.card` distinct monomials in its support. -/
theorem two_pow_le_card_support_of_blockAdmissible {R : Type*} [CommRing R]
    {𝒰 : Set (V → Bool)} {S : Finset (PartialAssign V)} {p : MvPolynomial (Literal V) R}
    (hdisj : (S : Set (PartialAssign V)).Pairwise fun α β => Disjoint α.dom β.dom)
    (hadm : ∀ α ∈ S, BlockAdmissible 𝒰 α)
    (hnokill : ∀ α ∈ S, ∀ m ∈ p.support, ¬ α.KillsMon m)
    (hsat : ∀ α ∈ S, α.SatisfiesPolyOn R 𝒰 p)
    (hnz : ∃ σ ∈ 𝒰, MvPolynomial.eval (Literal.toPolyAssignment R σ) p ≠ 0) :
    2 ^ S.card ≤ p.support.card := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨σ, _, hσ⟩ := hnz
    have hp0 : p ≠ 0 := fun h0 => hσ (by simp [h0])
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.2 hp0
    simpa using Finset.one_le_card.2 hne
  | @insert α S' hα ih =>
    have hα_adm : BlockAdmissible 𝒰 α := hadm α (Finset.mem_insert_self α S')
    have hα_nokill : ∀ m ∈ p.support, ¬ α.KillsMon m := hnokill α (Finset.mem_insert_self α S')
    have hα_sat : α.SatisfiesPolyOn R 𝒰 p := hsat α (Finset.mem_insert_self α S')
    have hdisj' : (S' : Set (PartialAssign V)).Pairwise fun β γ => Disjoint β.dom γ.dom :=
      hdisj.mono (Finset.coe_subset.2 (Finset.subset_insert α S'))
    have hdisj_α : ∀ β ∈ S', Disjoint α.dom β.dom := fun β hβ =>
      hdisj (Finset.mem_insert_self α S') (Finset.mem_insert_of_mem hβ)
        (fun heq => hα (heq ▸ hβ))
    obtain ⟨σ₀, hσ₀𝒰, hσ₀nz⟩ := hnz
    obtain ⟨L, y, hydom, hy0, hyL, hy𝒰, hystep⟩ := hα_adm.2 σ₀ hσ₀𝒰
    let P : Fin (L + 1) → Prop :=
      fun i => ∃ τ ∈ 𝒰, MvPolynomial.eval (Literal.toPolyAssignment R ((y i).overwrite τ)) p ≠ 0
    have hP0 : P 0 := by
      refine ⟨σ₀, hσ₀𝒰, ?_⟩
      rw [hy0, overwrite_ofTotal_self]
      exact hσ₀nz
    have hPL : ¬ P (Fin.last L) := by
      rintro ⟨τ, hτ𝒰, hτnz⟩
      rw [hyL] at hτnz
      exact hτnz (hα_sat (α.overwrite τ) (hα_adm.1 τ hτ𝒰) (overwrite_extends α τ))
    obtain ⟨k, ⟨τ₀, hτ₀𝒰, hknz⟩, hk1⟩ := exists_transition_fin P hP0 hPL
    have hk1z : ∀ τ ∈ 𝒰,
        MvPolynomial.eval (Literal.toPolyAssignment R ((y k.succ).overwrite τ)) p = 0 := by
      intro τ hτ
      by_contra hne
      exact hk1 ⟨τ, hτ, hne⟩
    obtain ⟨v, hvdom, hykv, hyk1⟩ := hystep k
    let mentions : (Literal V →₀ ℕ) → Bool :=
      fun m => decide ((v, true) ∈ m.support ∨ (v, false) ∈ m.support)
    let Q_no := restrictFilter R (y k.succ) (fun m => !mentions m) p
    let Q_has := restrictFilter R (y k.succ) mentions p
    have hQ_no_eq : restrictFilter R (y k.castSucc) (fun m => !mentions m) p = Q_no := by
      unfold Q_no restrictFilter
      refine Finset.sum_congr rfl fun m hm => ?_
      have hnotm : mentions m = false := by
        simpa using (Finset.mem_filter.1 hm).2
      have hdom_eq : (y k.castSucc).dom = (y k.succ).dom := by
        rw [hydom k.castSucc, hydom k.succ]
      rw [hdom_eq]
      congr 2
      unfold evalMonOn
      rw [hdom_eq]
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlv : l.1 ≠ v := by
        intro heq
        have hlm : l ∈ m.support := (Finset.mem_filter.1 hl).1
        rcases l with ⟨u, b⟩
        dsimp at heq
        subst heq
        have htrue : mentions m = true := by
          simp only [mentions, decide_eq_true_eq]
          cases b
          · exact Or.inr hlm
          · exact Or.inl hlm
        rw [htrue] at hnotm
        exact Bool.false_ne_true hnotm.symm
      rw [hyk1, val_update_of_ne _ hlv]
    have hQ_has_zero : restrictFilter R (y k.castSucc) mentions p = 0 := by
      unfold restrictFilter
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨hmp, hment⟩ := Finset.mem_filter.1 hm
      have hex : ∃ b : Bool, (v, b) ∈ m.support := by
        simp only [mentions, decide_eq_true_eq] at hment
        rcases hment with ht | hf
        · exact ⟨true, ht⟩
        · exact ⟨false, hf⟩
      obtain ⟨b, hvb⟩ := hex
      have hαb : α.val v = b := by
        by_contra hne
        exact hα_nokill m hmp ⟨(v, b), hvb, hvdom, hne⟩
      have hkill : (y k.castSucc).KillsMon m := by
        refine ⟨(v, b), hvb, (hydom k.castSucc).symm ▸ hvdom, ?_⟩
        rw [hykv, hαb]
        cases b <;> simp
      rw [evalMonOn_eq_zero_of_killsMon hkill, mul_zero, monomial_zero]
    have heval_no : ∀ σ : V → Bool,
        MvPolynomial.eval (Literal.toPolyAssignment R σ) Q_no =
          MvPolynomial.eval (Literal.toPolyAssignment R ((y k.castSucc).overwrite σ)) p := by
      intro σ
      have h := eval_restrictFilter_add_not (y k.castSucc) mentions p σ
      rw [hQ_has_zero, map_zero, zero_add, hQ_no_eq] at h
      exact h
    have heval_has : ∀ τ ∈ 𝒰,
        MvPolynomial.eval (Literal.toPolyAssignment R τ) Q_has =
          - MvPolynomial.eval (Literal.toPolyAssignment R τ) Q_no := by
      intro τ hτ
      have hsum := eval_restrictFilter_add_not (y k.succ) mentions p τ
      have hzero := hk1z τ hτ
      change MvPolynomial.eval (Literal.toPolyAssignment R τ) Q_has +
        MvPolynomial.eval (Literal.toPolyAssignment R τ) Q_no = _ at hsum
      rw [hzero] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hsat_no : ∀ β ∈ S', β.SatisfiesPolyOn R 𝒰 Q_no := by
      intro β hβ τ hτ𝒰 hτβ
      rw [heval_no τ]
      have hdisj_y : Disjoint (y k.castSucc).dom β.dom := by
        rw [hydom k.castSucc]
        exact hdisj_α β hβ
      exact hsat β (Finset.mem_insert_of_mem hβ) ((y k.castSucc).overwrite τ)
        (hy𝒰 k.castSucc τ hτ𝒰) (extends_overwrite_of_disjoint hdisj_y hτβ)
    have hsat_has : ∀ β ∈ S', β.SatisfiesPolyOn R 𝒰 Q_has := by
      intro β hβ τ hτ𝒰 hτβ
      rw [heval_has τ hτ𝒰, hsat_no β hβ τ hτ𝒰 hτβ, neg_zero]
    have hno_lb : 2 ^ S'.card ≤ Q_no.support.card :=
      ih hdisj' (fun β hβ => hadm β (Finset.mem_insert_of_mem hβ))
        (fun β hβ => not_killsMon_restrictFilter (hnokill β (Finset.mem_insert_of_mem hβ)))
        hsat_no ⟨τ₀, hτ₀𝒰, by rw [heval_no τ₀]; exact hknz⟩
    have hhas_lb : 2 ^ S'.card ≤ Q_has.support.card :=
      ih hdisj' (fun β hβ => hadm β (Finset.mem_insert_of_mem hβ))
        (fun β hβ => not_killsMon_restrictFilter (hnokill β (Finset.mem_insert_of_mem hβ)))
        hsat_has ⟨τ₀, hτ₀𝒰, by rw [heval_has τ₀ hτ₀𝒰, heval_no τ₀]; exact neg_ne_zero.2 hknz⟩
    have hcard_no : Q_no.support.card ≤ (p.support.filter fun m => ¬ (mentions m = true)).card := by
      refine (card_support_restrictFilter_le (y k.succ) (fun m => !mentions m) p).trans ?_
      refine Finset.card_le_card fun m hm => ?_
      have h1 := (Finset.mem_filter.1 hm).1
      have h2 := (Finset.mem_filter.1 hm).2.1
      exact Finset.mem_filter.2 ⟨h1, by simpa using h2⟩
    have hcard_has : Q_has.support.card ≤ (p.support.filter fun m => mentions m = true).card := by
      refine (card_support_restrictFilter_le (y k.succ) mentions p).trans ?_
      refine Finset.card_le_card fun m hm =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2.1⟩
    have hsum_card : (p.support.filter fun m => mentions m = true).card +
        (p.support.filter fun m => ¬ (mentions m = true)).card = p.support.card := by
      have h := Finset.sum_filter_add_sum_filter_not p.support (fun m => mentions m = true)
        (fun _ => (1 : ℕ))
      simpa using h
    rw [Finset.card_insert_of_notMem hα, pow_succ]
    omega

end DecidableOps

end PartialAssign

end PartialAssignments

/-! ### Flippable product families, pyramid shrinking, and `k`-winning strategies -/

section FlippableFamilies

variable {V : Type*}

/-- Minimum binary exponent `e` with `s < 2 ^ e`, equal to `⌈log₂(s + 1)⌉`. -/
@[expose] def logBound (s : ℕ) : ℕ :=
  Nat.clog 2 (s + 1)

@[simp] theorem logBound_zero : logBound 0 = 0 := by
  simp [logBound]

theorem lt_two_pow_logBound (s : ℕ) : s < 2 ^ logBound s := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (s + 1)
  exact Nat.lt_of_succ_le h

theorem one_le_logBound {s : ℕ} (hs : 1 ≤ s) : 1 ≤ logBound s := by
  by_contra! h
  have h0 : logBound s = 0 := by omega
  have hlt := lt_two_pow_logBound s
  rw [h0] at hlt
  omega

/-- Block-size pyramid governing flippable product-family shrinking:
`pyramidSize 0 = 1`, and
`pyramidSize (i + 1) = (i + 1) * (pyramidSize i - 1) + logBound (i + 1)`. -/
@[expose] def pyramidSize : ℕ → ℕ
  | 0 => 1
  | i + 1 => (i + 1) * (pyramidSize i - 1) + logBound (i + 1)

@[simp] theorem pyramidSize_zero : pyramidSize 0 = 1 := rfl

theorem pyramidSize_succ (i : ℕ) :
    pyramidSize (i + 1) = (i + 1) * (pyramidSize i - 1) + logBound (i + 1) := rfl

theorem one_le_pyramidSize : ∀ i : ℕ, 1 ≤ pyramidSize i
  | 0 => le_rfl
  | i + 1 => by
    rw [pyramidSize_succ]
    have hlog := one_le_logBound (s := i + 1) (by omega)
    omega

theorem pyramidSize_le_succ (i : ℕ) : pyramidSize i ≤ pyramidSize (i + 1) := by
  rw [pyramidSize_succ]
  have h1 := one_le_pyramidSize i
  have hlog := one_le_logBound (s := i + 1) (by omega)
  have hmul : pyramidSize i - 1 ≤ (i + 1) * (pyramidSize i - 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
  omega

theorem pyramidSize_mono : Monotone pyramidSize :=
  monotone_nat_of_le_succ pyramidSize_le_succ

/-- Total number of partial assignments across a pyramid of `r` flippable blocks. -/
@[expose] def totalPyramid (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, pyramidSize i

@[simp] theorem totalPyramid_zero : totalPyramid 0 = 0 := by
  simp [totalPyramid]

theorem totalPyramid_succ (r : ℕ) : totalPyramid (r + 1) = totalPyramid r + pyramidSize r := by
  simp [totalPyramid, Finset.sum_range_succ]

theorem totalPyramid_mono : Monotone totalPyramid :=
  monotone_nat_of_le_succ fun r => by rw [totalPyramid_succ]; omega

/-- A **flippable block** is a finite nonempty set of partial Boolean assignments with pairwise
disjoint variable domains. -/
structure FlippableBlock (V : Type*) where
  /-- The finite set of partial assignments in the block. -/
  assigns : Finset (PartialAssign V)
  /-- Every block contains at least one partial assignment. -/
  nonempty : assigns.Nonempty
  /-- Distinct partial assignments in the block have pairwise disjoint domains. -/
  pairwise_disjoint :
    (assigns : Set (PartialAssign V)).Pairwise fun α β => Disjoint α.dom β.dom

namespace FlippableBlock

/-- The set of all variables assigned by at least one partial assignment in a flippable block. -/
@[expose] def vars [DecidableEq V] (B : FlippableBlock V) : Finset V :=
  B.assigns.biUnion PartialAssign.dom

theorem dom_subset_vars [DecidableEq V] {B : FlippableBlock V} {α : PartialAssign V}
    (hα : α ∈ B.assigns) : α.dom ⊆ B.vars :=
  Finset.subset_biUnion_of_mem PartialAssign.dom hα

/-- Restrict a flippable block to a nonempty subset of its partial assignments. -/
@[expose] def shrink (B : FlippableBlock V) (S : Finset (PartialAssign V))
    (hsub : S ⊆ B.assigns) (hne : S.Nonempty) : FlippableBlock V where
  assigns := S
  nonempty := hne
  pairwise_disjoint := B.pairwise_disjoint.mono (Finset.coe_subset.2 hsub)

theorem vars_shrink_subset [DecidableEq V] (B : FlippableBlock V) (S : Finset (PartialAssign V))
    (hsub : S ⊆ B.assigns) (hne : S.Nonempty) : (B.shrink S hsub hne).vars ⊆ B.vars :=
  Finset.biUnion_subset_biUnion_of_subset_left PartialAssign.dom hsub

end FlippableBlock

/-- A **product family** of `r` flippable blocks over pairwise disjoint sets of variables. -/
structure ProductFamily (V : Type*) [DecidableEq V] (r : ℕ) where
  /-- The `r` component flippable blocks. -/
  blocks : Fin r → FlippableBlock V
  /-- Distinct blocks act on pairwise disjoint variable sets. -/
  blocks_disjoint : ∀ i j : Fin r, i ≠ j → Disjoint (blocks i).vars (blocks j).vars

namespace ProductFamily

variable [DecidableEq V]

/-- The union of variable sets across all blocks of a product family. -/
@[expose] def vars {r : ℕ} (ℋ : ProductFamily V r) : Finset V :=
  Finset.univ.biUnion fun i => (ℋ.blocks i).vars

/-- The empty `0`-block product family. -/
@[expose] def empty : ProductFamily V 0 where
  blocks i := i.elim0
  blocks_disjoint i := i.elim0

/-- A product family satisfies the **pyramid lower bound** when block `i` has at least
`pyramidSize i` partial assignments. -/
@[expose] def IsPyramid {r : ℕ} (ℋ : ProductFamily V r) : Prop :=
  ∀ i : Fin r, pyramidSize i.1 ≤ (ℋ.blocks i).assigns.card

/-- A product family is an **exact pyramid** when block `i` has exactly `pyramidSize i`
partial assignments. -/
@[expose] def IsExactPyramid {r : ℕ} (ℋ : ProductFamily V r) : Prop :=
  ∀ i : Fin r, (ℋ.blocks i).assigns.card = pyramidSize i.1

theorem IsExactPyramid.isPyramid {r : ℕ} {ℋ : ProductFamily V r} (h : ℋ.IsExactPyramid) :
    ℋ.IsPyramid := fun i => (h i).ge

/-- Every partial assignment in every block of `ℋ` is block-admissible on `𝒰`. -/
@[expose] def IsAdmissible {r : ℕ} (𝒰 : Set (V → Bool)) (ℋ : ProductFamily V r) : Prop :=
  ∀ (i : Fin r) (α : PartialAssign V), α ∈ (ℋ.blocks i).assigns →
    PartialAssign.BlockAdmissible 𝒰 α

/-- A choice of one partial assignment from each block of `ℋ`. -/
@[expose] def IsTransversal {r : ℕ} (ℋ : ProductFamily V r)
    (f : Fin r → PartialAssign V) : Prop :=
  ∀ i : Fin r, f i ∈ (ℋ.blocks i).assigns

/-- Merge the partial assignments chosen by `f : Fin r → PartialAssign V`. -/
@[expose] def mergeChoice {r : ℕ} (f : Fin r → PartialAssign V) : PartialAssign V :=
  PartialAssign.mergeList (List.ofFn f)

theorem pairwise_disjoint_of_isTransversal {r : ℕ} {ℋ : ProductFamily V r}
    {f : Fin r → PartialAssign V} (hf : ℋ.IsTransversal f) :
    (List.ofFn f).Pairwise fun α β => Disjoint α.dom β.dom := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  have hne : (⟨i, hi⟩ : Fin r) ≠ ⟨j, hj⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  exact (ℋ.blocks_disjoint ⟨i, hi⟩ ⟨j, hj⟩ hne).mono
    (FlippableBlock.dom_subset_vars (hf ⟨i, hi⟩))
    (FlippableBlock.dom_subset_vars (hf ⟨j, hj⟩))

theorem extends_mergeChoice_iff {r : ℕ} {ℋ : ProductFamily V r}
    {f : Fin r → PartialAssign V} (hf : ℋ.IsTransversal f) {σ : V → Bool} :
    PartialAssign.Extends σ (mergeChoice f) ↔ ∀ i : Fin r, PartialAssign.Extends σ (f i) := by
  unfold mergeChoice
  rw [PartialAssign.extends_mergeList_iff (pairwise_disjoint_of_isTransversal hf)]
  constructor
  · intro h i
    exact h (f i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  · intro h α hα
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hα
    exact h i

theorem killsMon_mergeChoice_of_mem {r : ℕ} {ℋ : ProductFamily V r}
    {f : Fin r → PartialAssign V} (hf : ℋ.IsTransversal f) {i : Fin r}
    {m : Literal V →₀ ℕ} (hkill : (f i).KillsMon m) :
    (mergeChoice f).KillsMon m :=
  PartialAssign.killsMon_mergeList (pairwise_disjoint_of_isTransversal hf)
    (List.mem_ofFn.2 ⟨i, rfl⟩) hkill

private theorem overwrite_mergeList_mem {𝒰 : Set (V → Bool)} :
    ∀ {l : List (PartialAssign V)},
      (∀ α ∈ l, ∀ σ ∈ 𝒰, α.overwrite σ ∈ 𝒰) →
      ∀ {σ : V → Bool}, σ ∈ 𝒰 → (PartialAssign.mergeList l).overwrite σ ∈ 𝒰
  | [], _, _, hσ => by simpa using hσ
  | α :: l, hadm, σ, hσ => by
    rw [PartialAssign.mergeList_cons, PartialAssign.overwrite_merge]
    exact hadm α (List.mem_cons_self ..) _
      (overwrite_mergeList_mem (fun β hβ => hadm β (List.mem_cons_of_mem _ hβ)) hσ)

theorem overwrite_mergeChoice_mem {r : ℕ} {𝒰 : Set (V → Bool)} {ℋ : ProductFamily V r}
    (hadm : ℋ.IsAdmissible 𝒰) {f : Fin r → PartialAssign V} (hf : ℋ.IsTransversal f)
    {σ : V → Bool} (hσ : σ ∈ 𝒰) : (mergeChoice f).overwrite σ ∈ 𝒰 := by
  refine overwrite_mergeList_mem (fun α hα => ?_) hσ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hα
  exact (hadm i (f i) (hf i)).1

theorem exists_transversal {r : ℕ} (ℋ : ProductFamily V r) :
    ∃ f : Fin r → PartialAssign V, ℋ.IsTransversal f :=
  ⟨fun i => (ℋ.blocks i).nonempty.choose, fun i => (ℋ.blocks i).nonempty.choose_spec⟩

/-- `ℋ` satisfies a polynomial `p` on `𝒰` if every transversal of `ℋ` satisfies `p` on `𝒰`. -/
@[expose] def SatisfiesPolyOn (R : Type*) [CommSemiring R] {r : ℕ} (𝒰 : Set (V → Bool))
    (ℋ : ProductFamily V r) (p : MvPolynomial (Literal V) R) : Prop :=
  ∀ f, ℋ.IsTransversal f → (mergeChoice f).SatisfiesPolyOn R 𝒰 p

/-- `ℋ` satisfies a PCR configuration `M` on `𝒰` if every transversal of `ℋ` satisfies `M`. -/
@[expose] def SatisfiesConfigOn (R : Type*) [CommSemiring R] {r : ℕ} (𝒰 : Set (V → Bool))
    (ℋ : ProductFamily V r) (M : Config V R) : Prop :=
  ∀ p ∈ M, ℋ.SatisfiesPolyOn R 𝒰 p

/-- `ℋ` satisfies a clause `c` if every transversal contains a partial assignment satisfying `c`. -/
@[expose] def SatisfiesClause {r : ℕ} (ℋ : ProductFamily V r) (c : Clause V) : Prop :=
  ∀ f, ℋ.IsTransversal f → ∃ i : Fin r, (f i).SatisfiesClause c

theorem SatisfiesClause.satisfiesPolyOn {R : Type*} [CommSemiring R] {r : ℕ}
    {𝒰 : Set (V → Bool)} {ℋ : ProductFamily V r} {c : Clause V} (h : ℋ.SatisfiesClause c) :
    ℋ.SatisfiesPolyOn R 𝒰 (c.toPCRPoly R) := by
  intro f hf σ _ hσ
  obtain ⟨i, hi⟩ := h f hf
  have hσi : PartialAssign.Extends σ (f i) := (extends_mergeChoice_iff hf).1 hσ i
  rw [Clause.eval_toPCRPoly, hi.eval_eq_true hσi]
  simp

/-- `ℋ'` **refines** `ℋ` if every transversal of `ℋ'` extends some transversal of `ℋ`. -/
@[expose] def Refines {r' r : ℕ} (ℋ' : ProductFamily V r') (ℋ : ProductFamily V r) : Prop :=
  ∀ f', ℋ'.IsTransversal f' → ∃ f, ℋ.IsTransversal f ∧
    ∀ σ : V → Bool, PartialAssign.Extends σ (mergeChoice f') →
      PartialAssign.Extends σ (mergeChoice f)

theorem Refines.satisfiesConfigOn {R : Type*} [CommSemiring R] {r' r : ℕ} {𝒰 : Set (V → Bool)}
    {ℋ' : ProductFamily V r'} {ℋ : ProductFamily V r} {M : Config V R}
    (href : ℋ'.Refines ℋ) (hsat : ℋ.SatisfiesConfigOn R 𝒰 M) :
    ℋ'.SatisfiesConfigOn R 𝒰 M := by
  intro p hp f' hf' σ hσ𝒰 hσf'
  obtain ⟨f, hf, hext⟩ := href f' hf'
  exact hsat p hp f hf σ hσ𝒰 (hext σ hσf')

/-- `ℋ'` is a **shrink** of `ℋ` if every block of `ℋ'` is a sub-block of a distinct block of
`ℋ`. -/
@[expose] def IsShrink {r' r : ℕ} (ℋ' : ProductFamily V r') (ℋ : ProductFamily V r) : Prop :=
  ∃ e : Fin r' → Fin r, Function.Injective e ∧
    ∀ j : Fin r', (ℋ'.blocks j).assigns ⊆ (ℋ.blocks (e j)).assigns

theorem IsShrink.refl {r : ℕ} (ℋ : ProductFamily V r) : ℋ.IsShrink ℋ :=
  ⟨id, Function.injective_id, fun _ => Finset.Subset.refl _⟩

theorem IsShrink.trans {r₁ r₂ r₃ : ℕ} {ℋ₁ : ProductFamily V r₁} {ℋ₂ : ProductFamily V r₂}
    {ℋ₃ : ProductFamily V r₃} (h₁₂ : ℋ₁.IsShrink ℋ₂) (h₂₃ : ℋ₂.IsShrink ℋ₃) :
    ℋ₁.IsShrink ℋ₃ := by
  obtain ⟨e₁, he₁, hsub₁⟩ := h₁₂
  obtain ⟨e₂, he₂, hsub₂⟩ := h₂₃
  exact ⟨e₂ ∘ e₁, he₂.comp he₁, fun j => (hsub₁ j).trans (hsub₂ (e₁ j))⟩

theorem IsShrink.admissible {r' r : ℕ} {𝒰 : Set (V → Bool)} {ℋ' : ProductFamily V r'}
    {ℋ : ProductFamily V r} (hsh : ℋ'.IsShrink ℋ) (hadm : ℋ.IsAdmissible 𝒰) :
    ℋ'.IsAdmissible 𝒰 := by
  obtain ⟨e, _, hsub⟩ := hsh
  exact fun j α hα => hadm (e j) α (hsub j hα)

/-- Append a new flippable block disjoint from all existing blocks of `ℋ`. -/
@[expose] def snoc {r : ℕ} (ℋ : ProductFamily V r) (B : FlippableBlock V)
    (hdisj : Disjoint B.vars ℋ.vars) : ProductFamily V (r + 1) where
  blocks := Fin.snoc ℋ.blocks B
  blocks_disjoint i j := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hdisj.mono_right
        (Finset.subset_biUnion_of_mem (fun k => (ℋ.blocks k).vars) (Finset.mem_univ j'))
    · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact hdisj.symm.mono_left
          (Finset.subset_biUnion_of_mem (fun k => (ℋ.blocks k).vars) (Finset.mem_univ i'))
      · simp only [Fin.snoc_castSucc]
        exact ℋ.blocks_disjoint i' j' fun heq => h (heq ▸ rfl)

theorem snoc_refines {r : ℕ} (ℋ : ProductFamily V r) (B : FlippableBlock V)
    (hdisj : Disjoint B.vars ℋ.vars) : (ℋ.snoc B hdisj).Refines ℋ := by
  intro f' hf'
  refine ⟨fun i => f' i.castSucc, fun i => ?_, fun σ hσ => ?_⟩
  · simpa [snoc] using hf' i.castSucc
  · refine (extends_mergeChoice_iff (ℋ := ℋ) (fun i => by simpa [snoc] using hf' i.castSucc)).2
      fun i => ?_
    exact (extends_mergeChoice_iff hf').1 hσ i.castSucc

theorem snoc_satisfiesClause {r : ℕ} (ℋ : ProductFamily V r) (B : FlippableBlock V)
    (hdisj : Disjoint B.vars ℋ.vars) {c : Clause V}
    (hB : ∀ α ∈ B.assigns, α.SatisfiesClause c) : (ℋ.snoc B hdisj).SatisfiesClause c := by
  intro f' hf'
  exact ⟨Fin.last r, hB _ (by simpa [snoc] using hf' (Fin.last r))⟩

theorem snoc_isExactPyramid {r : ℕ} {ℋ : ProductFamily V r} {B : FlippableBlock V}
    {hdisj : Disjoint B.vars ℋ.vars} (hℋ : ℋ.IsExactPyramid)
    (hB : B.assigns.card = pyramidSize r) : (ℋ.snoc B hdisj).IsExactPyramid := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snoc] using hB
  · simpa [snoc] using hℋ j

/-- Replace a single block `k` of `ℋ` by a nonempty sub-block `S ⊆ (ℋ.blocks k).assigns`. -/
private def replaceBlock {r : ℕ} (ℋ : ProductFamily V r) (k : Fin r)
    (S : Finset (PartialAssign V)) (hsub : S ⊆ (ℋ.blocks k).assigns) (hne : S.Nonempty) :
    ProductFamily V r where
  blocks i := if h : i = k then (ℋ.blocks k).shrink S hsub hne else ℋ.blocks i
  blocks_disjoint i j hij := by
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact absurd (hi.trans hj.symm) hij
    · simp only [hi, hj, ↓reduceDIte]
      exact (ℋ.blocks_disjoint k j (by rwa [← hi])).mono_left
        (FlippableBlock.vars_shrink_subset _ _ hsub hne)
    · simp only [hi, hj, ↓reduceDIte]
      exact (ℋ.blocks_disjoint i k (by rwa [← hj])).mono_right
        (FlippableBlock.vars_shrink_subset _ _ hsub hne)
    · simp only [hi, hj, ↓reduceDIte]
      exact ℋ.blocks_disjoint i j hij

private theorem replaceBlock_isShrink {r : ℕ} (ℋ : ProductFamily V r) (k : Fin r)
    (S : Finset (PartialAssign V)) (hsub : S ⊆ (ℋ.blocks k).assigns) (hne : S.Nonempty) :
    (ℋ.replaceBlock k S hsub hne).IsShrink ℋ := by
  refine ⟨id, Function.injective_id, fun i => ?_⟩
  by_cases hi : i = k
  · subst hi
    simpa [replaceBlock, FlippableBlock.shrink] using hsub
  · simp [replaceBlock, hi]

private theorem replaceBlock_refines {r : ℕ} (ℋ : ProductFamily V r) (k : Fin r)
    (S : Finset (PartialAssign V)) (hsub : S ⊆ (ℋ.blocks k).assigns) (hne : S.Nonempty) :
    (ℋ.replaceBlock k S hsub hne).Refines ℋ := by
  intro f' hf'
  refine ⟨f', fun i => ?_, fun _ hσ => hσ⟩
  by_cases hi : i = k
  · subst hi
    exact hsub (by simpa [replaceBlock, FlippableBlock.shrink] using hf' i)
  · simpa [replaceBlock, hi] using hf' i

/-- Drop block `k₀` from a product family of `s + 1` blocks. -/
private def dropBlock {s : ℕ} (ℋ : ProductFamily V (s + 1)) (k₀ : Fin (s + 1)) :
    ProductFamily V s where
  blocks j := ℋ.blocks (k₀.succAbove j)
  blocks_disjoint i j hij :=
    ℋ.blocks_disjoint (k₀.succAbove i) (k₀.succAbove j)
      (fun h => hij (Fin.succAbove_right_injective h))

private theorem dropBlock_isShrink {s : ℕ} (ℋ : ProductFamily V (s + 1)) (k₀ : Fin (s + 1)) :
    (ℋ.dropBlock k₀).IsShrink ℋ :=
  ⟨k₀.succAbove, Fin.succAbove_right_injective, fun _ => Finset.Subset.refl _⟩

/-- Trim every block of a pyramid product family down to its exact pyramid cardinality. -/
theorem trimToExactPyramid {r : ℕ} {R : Type*} [CommSemiring R] {𝒰 : Set (V → Bool)}
    {M : Config V R} (ℋ : ProductFamily V r) (hpyr : ℋ.IsPyramid)
    (hsat : ℋ.SatisfiesConfigOn R 𝒰 M) :
    ∃ ℋ' : ProductFamily V r,
      ℋ'.IsShrink ℋ ∧ ℋ'.IsExactPyramid ∧ ℋ'.SatisfiesConfigOn R 𝒰 M := by
  have hex : ∀ i : Fin r, ∃ S ⊆ (ℋ.blocks i).assigns, S.card = pyramidSize i.1 :=
    fun i => Finset.exists_subset_card_eq (hpyr i)
  let pick : Fin r → Finset (PartialAssign V) := fun i => (hex i).choose
  have hsub : ∀ i, pick i ⊆ (ℋ.blocks i).assigns := fun i => (hex i).choose_spec.1
  have hcard : ∀ i, (pick i).card = pyramidSize i.1 := fun i => (hex i).choose_spec.2
  have hne : ∀ i, (pick i).Nonempty := fun i =>
    Finset.card_pos.1 (by rw [hcard i]; exact one_le_pyramidSize i.1)
  let ℋ' : ProductFamily V r :=
    { blocks i := (ℋ.blocks i).shrink (pick i) (hsub i) (hne i)
      blocks_disjoint i j hij := (ℋ.blocks_disjoint i j hij).mono
        (FlippableBlock.vars_shrink_subset _ _ _ _)
        (FlippableBlock.vars_shrink_subset _ _ _ _) }
  refine ⟨ℋ', ⟨id, Function.injective_id, fun i => hsub i⟩, fun i => hcard i, ?_⟩
  refine Refines.satisfiesConfigOn (ℋ := ℋ) ?_ hsat
  intro f' hf'
  exact ⟨f', fun i => hsub i (hf' i), fun _ hσ => hσ⟩

/-- Inner shrinking induction: given a `(s + 1)`-block family whose tail above index `t` has
already been shrunk once to kill a set `K ⊆ distinctMonomials M` of at least `s - t` monomials,
we can drop some block `k₀ ≤ t` while preserving satisfaction of `M` on `𝒰` and the pyramid size
lower bound on all remaining `s` blocks. -/
private theorem exists_drop_of_shrunk_tail {R : Type*} [CommRing R] {𝒰 : Set (V → Bool)}
    {M : Config V R} {s : ℕ} (hM : monomialSpace M ≤ s) :
    ∀ (t : ℕ), t ≤ s →
      ∀ (ℋ : ProductFamily V (s + 1)) (K : Finset (Literal V →₀ ℕ)),
        ℋ.IsAdmissible 𝒰 →
        ℋ.SatisfiesConfigOn R 𝒰 M →
        K ⊆ distinctMonomials M →
        s - t ≤ K.card →
        (∀ i : Fin (s + 1), i.1 ≤ t → pyramidSize i.1 ≤ (ℋ.blocks i).assigns.card) →
        (∀ i : Fin (s + 1), t < i.1 → pyramidSize (i.1 - 1) ≤ (ℋ.blocks i).assigns.card) →
        (∀ m ∈ K, ∃ i : Fin (s + 1), t < i.1 ∧
          ∀ α ∈ (ℋ.blocks i).assigns, α.KillsMon m) →
        ∃ ℋ' : ProductFamily V s,
          ℋ'.IsShrink ℋ ∧ ℋ'.IsPyramid ∧ ℋ'.SatisfiesConfigOn R 𝒰 M := by
  classical
  intro t
  induction t with
  | zero =>
    intro _ ℋ K hadm hsat hKsub hKcard hle hgt hKkill
    let k₀ : Fin (s + 1) := ⟨0, Nat.succ_pos s⟩
    refine ⟨ℋ.dropBlock k₀, ℋ.dropBlock_isShrink k₀, fun j => ?_, fun p hp g hg σ hσ𝒰 hσg => ?_⟩
    · have hgt' : 0 < (k₀.succAbove j).1 := by
        simp [k₀, Fin.succAbove]
      have hval : (k₀.succAbove j).1 = j.1 + 1 := by
        simp [k₀, Fin.succAbove]
      have hcard := hgt (k₀.succAbove j) hgt'
      simpa [dropBlock, hval] using hcard
    · have hKeq : K = distinctMonomials M :=
        Finset.eq_of_subset_of_card_le hKsub (hM.trans (by simpa using hKcard))
      by_contra hnz
      have hsupp : (PartialAssign.restrictPoly R (mergeChoice g) p).support.card ≤ 0 := by
        refine (PartialAssign.card_support_restrictPoly_le (mergeChoice g) p).trans ?_
        have hempty : (p.support.filter fun m => ¬ (mergeChoice g).KillsMon m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          obtain ⟨hmp, hnk⟩ := Finset.mem_filter.1 hm
          have hmK : m ∈ K := hKeq ▸ mem_distinctMonomials.2 ⟨p, hp, hmp⟩
          obtain ⟨i, hi0, hikill⟩ := hKkill m hmK
          have hine : i ≠ k₀ := fun heq => by
            rw [heq] at hi0
            exact Nat.lt_irrefl 0 hi0
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hine
          exact hnk (killsMon_mergeChoice_of_mem hg (hikill (g j') (hg j')))
        simp [hempty]
      have hnz' : MvPolynomial.eval (Literal.toPolyAssignment R σ)
          (PartialAssign.restrictPoly R (mergeChoice g) p) ≠ 0 := by
        rw [PartialAssign.eval_restrictPoly, PartialAssign.overwrite_eq_of_extends hσg]
        exact hnz
      have h1 : 1 ≤ (PartialAssign.restrictPoly R (mergeChoice g) p).support.card := by
        have hp0 : PartialAssign.restrictPoly R (mergeChoice g) p ≠ 0 := fun h0 =>
          hnz' (by simp [h0])
        exact Finset.one_le_card.2 (MvPolynomial.support_nonempty.2 hp0)
      omega
  | succ t ih =>
    intro ht ℋ K hadm hsat hKsub hKcard hle hgt hKkill
    let k₀ : Fin (s + 1) := ⟨t + 1, by omega⟩
    let Rem : Finset (Literal V →₀ ℕ) := distinctMonomials M \ K
    have hRem_card : Rem.card ≤ t + 1 := by
      rw [Finset.card_sdiff_of_subset hKsub]
      unfold monomialSpace at hM
      omega
    let B := ℋ.blocks k₀
    have hB_card : pyramidSize (t + 1) ≤ B.assigns.card := hle k₀ le_rfl
    let Live : Finset (PartialAssign V) :=
      B.assigns.filter fun α => ∀ m ∈ Rem, ¬ α.KillsMon m
    by_cases hlive : logBound (t + 1) ≤ Live.card
    · refine ⟨ℋ.dropBlock k₀, ℋ.dropBlock_isShrink k₀, fun j => ?_, fun p hp g hg => ?_⟩
      · by_cases hjk : j.1 < t + 1
        · have hlt : j.castSucc < k₀ := by
            change j.1 < t + 1
            exact hjk
          have hval : k₀.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt k₀ j hlt
          have hcard := hle (k₀.succAbove j) (by rw [hval]; exact Nat.le_of_lt hjk)
          simpa [dropBlock, hval] using hcard
        · have hge : k₀ ≤ j.castSucc := by
            change t + 1 ≤ j.1
            omega
          have hval : k₀.succAbove j = j.succ := Fin.succAbove_of_le_castSucc k₀ j hge
          have hgt' : t + 1 < (k₀.succAbove j).1 := by
            rw [hval]
            simp
            omega
          have hcard := hgt (k₀.succAbove j) hgt'
          simpa [dropBlock, hval] using hcard
      · intro σ hσ𝒰 hσg
        by_contra hnz
        let β := mergeChoice g
        let q := PartialAssign.restrictPoly R β p
        have hdisj_live : (Live : Set (PartialAssign V)).Pairwise fun α γ =>
            Disjoint α.dom γ.dom :=
          B.pairwise_disjoint.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
        have hadm_live : ∀ α ∈ Live, PartialAssign.BlockAdmissible 𝒰 α := fun α hα =>
          hadm k₀ α (Finset.filter_subset _ _ hα)
        have hK_killed : ∀ m ∈ K, β.KillsMon m := fun m hm => by
          obtain ⟨i, hi, hikill⟩ := hKkill m hm
          have hine : i ≠ k₀ := fun heq => by
            have := congrArg Fin.val heq
            dsimp [k₀] at this
            omega
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hine
          exact killsMon_mergeChoice_of_mem hg (hikill (g j') (hg j'))
        have hnokill_live : ∀ α ∈ Live, ∀ m' ∈ q.support, ¬ α.KillsMon m' := by
          intro α hα
          refine PartialAssign.not_killsMon_of_mem_support_restrictPoly fun m hmp hnk => ?_
          have hmRem : m ∈ Rem := by
            refine Finset.mem_sdiff.2 ⟨mem_distinctMonomials.2 ⟨p, hp, hmp⟩, fun hmK => ?_⟩
            exact hnk (hK_killed m hmK)
          exact (Finset.mem_filter.1 hα).2 m hmRem
        have hsat_live : ∀ α ∈ Live, α.SatisfiesPolyOn R 𝒰 q := by
          intro α hα τ hτ𝒰 hτα
          rw [PartialAssign.eval_restrictPoly]
          let f : Fin (s + 1) → PartialAssign V := Fin.insertNth k₀ α g
          have hf : ℋ.IsTransversal f := by
            intro i
            by_cases hik : i = k₀
            · subst hik
              simpa [f] using Finset.filter_subset _ _ hα
            · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hik
              simpa [f, dropBlock] using hg j'
          have hdisj_βα : Disjoint β.dom α.dom := by
            refine Finset.disjoint_left.2 fun v hvβ hvα => ?_
            obtain ⟨γ, hγ, hvγ⟩ := PartialAssign.mem_dom_mergeList.1 hvβ
            obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hγ
            have h1 : v ∈ (ℋ.blocks (k₀.succAbove j')).vars :=
              FlippableBlock.dom_subset_vars (hg j') hvγ
            have h2 : v ∈ (ℋ.blocks k₀).vars :=
              FlippableBlock.dom_subset_vars (Finset.filter_subset _ _ hα) hvα
            exact Finset.disjoint_left.1
              (ℋ.blocks_disjoint _ _ (Fin.succAbove_ne k₀ j')) h1 h2
          have hτ'𝒰 : β.overwrite τ ∈ 𝒰 :=
            overwrite_mergeChoice_mem ((ℋ.dropBlock_isShrink k₀).admissible hadm) hg hτ𝒰
          have hτ'f : PartialAssign.Extends (β.overwrite τ) (mergeChoice f) := by
            refine (extends_mergeChoice_iff hf).2 fun i => ?_
            by_cases hik : i = k₀
            · subst hik
              simpa [f] using PartialAssign.extends_overwrite_of_disjoint hdisj_βα hτα
            · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hik
              have hextβ : PartialAssign.Extends (β.overwrite τ) β :=
                PartialAssign.overwrite_extends β τ
              simpa [f] using (extends_mergeChoice_iff hg).1 hextβ j'
          exact hsat p hp f hf (β.overwrite τ) hτ'𝒰 hτ'f
        have hnz_q : ∃ τ ∈ 𝒰, MvPolynomial.eval (Literal.toPolyAssignment R τ) q ≠ 0 :=
          ⟨σ, hσ𝒰, by
            rw [PartialAssign.eval_restrictPoly, PartialAssign.overwrite_eq_of_extends hσg]
            exact hnz⟩
        have hpow := PartialAssign.two_pow_le_card_support_of_blockAdmissible
          hdisj_live hadm_live hnokill_live hsat_live hnz_q
        have hq_card : q.support.card ≤ Rem.card := by
          refine (PartialAssign.card_support_restrictPoly_le β p).trans (Finset.card_le_card ?_)
          intro m hm
          obtain ⟨hmp, hnk⟩ := Finset.mem_filter.1 hm
          exact Finset.mem_sdiff.2
            ⟨mem_distinctMonomials.2 ⟨p, hp, hmp⟩, fun hmK => hnk (hK_killed m hmK)⟩
        have hlt := lt_two_pow_logBound (t + 1)
        have hmono : 2 ^ logBound (t + 1) ≤ 2 ^ Live.card :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hlive
        omega
    · push Not at hlive
      let Kill : Finset (PartialAssign V) :=
        B.assigns.filter fun α => ∃ m ∈ Rem, α.KillsMon m
      have hpart : Live.card + Kill.card = B.assigns.card := by
        have hsum := Finset.sum_filter_add_sum_filter_not B.assigns
          (fun α => ∀ m ∈ Rem, ¬ α.KillsMon m) (fun _ => (1 : ℕ))
        have hkill_eq : Kill = B.assigns.filter (fun α => ¬ ∀ m ∈ Rem, ¬ α.KillsMon m) := by
          ext α
          simp [Kill]
        rw [hkill_eq]
        simpa [Live] using hsum
      have hKill_lb : (t + 1) * (pyramidSize t - 1) + 1 ≤ Kill.card := by
        rw [pyramidSize_succ] at hB_card
        omega
      have hKill_sub : Kill ⊆ Rem.biUnion fun m => B.assigns.filter fun α => α.KillsMon m := by
        intro α hα
        obtain ⟨hαB, m, hmRem, hkill⟩ := Finset.mem_filter.1 hα
        exact Finset.mem_biUnion.2 ⟨m, hmRem, Finset.mem_filter.2 ⟨hαB, hkill⟩⟩
      have hsum_ge : (t + 1) * (pyramidSize t - 1) + 1 ≤
          ∑ m ∈ Rem, (B.assigns.filter fun α => α.KillsMon m).card :=
        hKill_lb.trans ((Finset.card_le_card hKill_sub).trans Finset.card_biUnion_le)
      have hex_m : ∃ m ∈ Rem, pyramidSize t ≤ (B.assigns.filter fun α => α.KillsMon m).card := by
        by_contra! hall
        have hsum_le : ∑ m ∈ Rem, (B.assigns.filter fun α => α.KillsMon m).card ≤
            Rem.card * (pyramidSize t - 1) := by
          calc
            ∑ m ∈ Rem, (B.assigns.filter fun α => α.KillsMon m).card
              ≤ ∑ _ ∈ Rem, (pyramidSize t - 1) :=
                Finset.sum_le_sum fun m hm => Nat.le_sub_one_of_lt (hall m hm)
            _ = Rem.card * (pyramidSize t - 1) := by simp
        have hmul_le : Rem.card * (pyramidSize t - 1) ≤ (t + 1) * (pyramidSize t - 1) :=
          Nat.mul_le_mul_right _ hRem_card
        omega
      obtain ⟨m₀, hm₀Rem, hm₀card⟩ := hex_m
      obtain ⟨hm₀M, hm₀notK⟩ := Finset.mem_sdiff.1 hm₀Rem
      let S₀ := B.assigns.filter fun α => α.KillsMon m₀
      have hS₀sub : S₀ ⊆ (ℋ.blocks k₀).assigns := Finset.filter_subset _ _
      have hS₀ne : S₀.Nonempty :=
        Finset.card_pos.1 ((one_le_pyramidSize t).trans hm₀card)
      let ℋ₁ := ℋ.replaceBlock k₀ S₀ hS₀sub hS₀ne
      have hsh₁ : ℋ₁.IsShrink ℋ := ℋ.replaceBlock_isShrink k₀ S₀ hS₀sub hS₀ne
      have hsat₁ : ℋ₁.SatisfiesConfigOn R 𝒰 M :=
        (ℋ.replaceBlock_refines k₀ S₀ hS₀sub hS₀ne).satisfiesConfigOn hsat
      have hK'sub : insert m₀ K ⊆ distinctMonomials M := Finset.insert_subset hm₀M hKsub
      have hK'card : s - t ≤ (insert m₀ K).card := by
        rw [Finset.card_insert_of_notMem hm₀notK]
        omega
      have hle₁ : ∀ i : Fin (s + 1), i.1 ≤ t → pyramidSize i.1 ≤ (ℋ₁.blocks i).assigns.card := by
        intro i hi
        have hine : i ≠ k₀ := fun heq => by
          have := congrArg Fin.val heq
          dsimp [k₀] at this
          omega
        simpa [ℋ₁, replaceBlock, hine] using hle i (by omega)
      have hgt₁ : ∀ i : Fin (s + 1), t < i.1 →
          pyramidSize (i.1 - 1) ≤ (ℋ₁.blocks i).assigns.card := by
        intro i hi
        by_cases hik : i = k₀
        · subst hik
          simpa [ℋ₁, replaceBlock, FlippableBlock.shrink, k₀] using hm₀card
        · have hi' : t + 1 < i.1 := by
            have hne : i.1 ≠ t + 1 := fun h => hik (Fin.ext h)
            omega
          simpa [ℋ₁, replaceBlock, hik] using hgt i hi'
      have hK'kill : ∀ m ∈ insert m₀ K, ∃ i : Fin (s + 1), t < i.1 ∧
          ∀ α ∈ (ℋ₁.blocks i).assigns, α.KillsMon m := by
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hmK
        · refine ⟨k₀, by simp [k₀], fun α hα => ?_⟩
          have hαS₀ : α ∈ S₀ := by simpa [ℋ₁, replaceBlock, FlippableBlock.shrink] using hα
          exact (Finset.mem_filter.1 hαS₀).2
        · obtain ⟨i, hi, hikill⟩ := hKkill m hmK
          have hine : i ≠ k₀ := fun heq => by
            have := congrArg Fin.val heq
            dsimp [k₀] at this
            omega
          refine ⟨i, by omega, fun α hα => hikill α ?_⟩
          simpa [ℋ₁, replaceBlock, hine] using hα
      obtain ⟨ℋ', hsh', hpyr', hsat'⟩ :=
        ih (by omega) ℋ₁ (insert m₀ K) (hsh₁.admissible hadm) hsat₁ hK'sub hK'card hle₁ hgt₁ hK'kill
      exact ⟨ℋ', hsh'.trans hsh₁, hpyr', hsat'⟩

/-- **One-step Pyramid Shrinking Lemma**: if an admissible pyramid product family of `s + 1`
flippable blocks satisfies a PCR configuration `M` of monomial space at most `s` on `𝒰`, then it
shrinks to an exact-pyramid product family of `s` blocks still satisfying `M` on `𝒰`. -/
theorem exists_shrink_step {R : Type*} [CommRing R] {𝒰 : Set (V → Bool)}
    {M : Config V R} {s : ℕ} (ℋ : ProductFamily V (s + 1)) (hpyr : ℋ.IsPyramid)
    (hadm : ℋ.IsAdmissible 𝒰) (hsat : ℋ.SatisfiesConfigOn R 𝒰 M) (hM : monomialSpace M ≤ s) :
    ∃ ℋ' : ProductFamily V s,
      ℋ'.IsShrink ℋ ∧ ℋ'.IsExactPyramid ∧ ℋ'.IsAdmissible 𝒰 ∧ ℋ'.SatisfiesConfigOn R 𝒰 M := by
  obtain ⟨ℋ₁, hsh₁, hpyr₁, hsat₁⟩ :=
    exists_drop_of_shrunk_tail hM s le_rfl ℋ ∅ hadm hsat (Finset.empty_subset _) (by simp)
      (fun i _ => hpyr i) (fun i hi => absurd hi (by omega)) (by simp)
  obtain ⟨ℋ₂, hsh₂, hex₂, hsat₂⟩ := ℋ₁.trimToExactPyramid hpyr₁ hsat₁
  have hsh : ℋ₂.IsShrink ℋ := hsh₂.trans hsh₁
  exact ⟨ℋ₂, hsh, hex₂, hsh.admissible hadm, hsat₂⟩

/-- **Iterated Pyramid Shrinking Lemma**: any admissible pyramid product family of `r ≥ s`
flippable blocks satisfying a configuration `M` with `monomialSpace M ≤ s` shrinks to an
exact-pyramid product family of `s` blocks satisfying `M` on `𝒰`. -/
theorem exists_shrink_to {R : Type*} [CommRing R] {𝒰 : Set (V → Bool)}
    {M : Config V R} {r s : ℕ} (ℋ : ProductFamily V r) (hsr : s ≤ r) (hpyr : ℋ.IsPyramid)
    (hadm : ℋ.IsAdmissible 𝒰) (hsat : ℋ.SatisfiesConfigOn R 𝒰 M) (hM : monomialSpace M ≤ s) :
    ∃ ℋ' : ProductFamily V s,
      ℋ'.IsShrink ℋ ∧ ℋ'.IsExactPyramid ∧ ℋ'.IsAdmissible 𝒰 ∧ ℋ'.SatisfiesConfigOn R 𝒰 M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsr
  induction d with
  | zero =>
    obtain ⟨ℋ', hsh, hex, hsat'⟩ := ℋ.trimToExactPyramid hpyr hsat
    exact ⟨ℋ', hsh, hex, hsh.admissible hadm, hsat'⟩
  | succ d ih =>
    obtain ⟨ℋ₁, hsh₁, hex₁, hadm₁, hsat₁⟩ :=
      ℋ.exists_shrink_step hpyr hadm hsat (hM.trans (Nat.le_add_right s d))
    obtain ⟨ℋ₂, hsh₂, hex₂, hadm₂, hsat₂⟩ :=
      ih ℋ₁ (Nat.le_add_right s d) hex₁.isPyramid hadm₁ hsat₁
    exact ⟨ℋ₂, hsh₂.trans hsh₁, hex₂, hadm₂, hsat₂⟩

end ProductFamily

/-- A **`k`-winning adversary strategy** for a CNF formula `φ` on an admissible domain
`𝒰 ⊆ (V → Bool)`. It maintains a collection of exact-pyramid, block-admissible product families
containing the empty family, closed under exact-pyramid shrinking, and capable of refining any
family of at most `k` blocks to satisfy any clause `c ∈ φ` using at most one additional block. -/
structure WinningStrategy [DecidableEq V] (φ : CNF V) (𝒰 : Set (V → Bool)) (k : ℕ) where
  /-- Membership of an `r`-block product family in the winning strategy. -/
  Mem : ∀ {r : ℕ}, ProductFamily V r → Prop
  /-- The admissible domain `𝒰` is nonempty. -/
  domain_nonempty : 𝒰.Nonempty
  /-- Every family in `Mem` is an exact pyramid. -/
  exactPyramid : ∀ {r} {ℋ : ProductFamily V r}, Mem ℋ → ℋ.IsExactPyramid
  /-- Every partial assignment in every block of a family in `Mem` is block-admissible on `𝒰`. -/
  admissible : ∀ {r} {ℋ : ProductFamily V r}, Mem ℋ → ℋ.IsAdmissible 𝒰
  /-- The empty `0`-block family belongs to `Mem`. -/
  empty_mem : Mem ProductFamily.empty
  /-- `Mem` is closed under exact-pyramid shrinking. -/
  shrink : ∀ {r' r} {ℋ' : ProductFamily V r'} {ℋ : ProductFamily V r},
    Mem ℋ → ℋ'.IsShrink ℋ → ℋ'.IsExactPyramid → Mem ℋ'
  /-- Any family in `Mem` of size `r ≤ k` can be refined to a family in `Mem` of size
  `r' ≤ r + 1` satisfying any clause `c ∈ φ`. -/
  extend : ∀ {r} {ℋ : ProductFamily V r}, Mem ℋ → r ≤ k → ∀ c ∈ φ,
    ∃ (r' : ℕ) (ℋ' : ProductFamily V r'),
      r' ≤ r + 1 ∧ Mem ℋ' ∧ ℋ'.Refines ℋ ∧ ℋ'.SatisfiesClause c

namespace WinningStrategy

variable [DecidableEq V]

/-- **Main Game Lower Bound (on an admissible domain `𝒰`)**: if `φ` admits a `k`-winning
adversary strategy on `𝒰`, then over any nontrivial commutative ring `R` (in particular, over
any field `K`), `φ` has no semantic PCR refutation on `𝒰` in monomial space `k`. -/
theorem not_refutableInMonomialSpaceOn {R : Type*} [CommRing R] [Nontrivial R]
    {φ : CNF V} {𝒰 : Set (V → Bool)} {k : ℕ} (S : WinningStrategy φ 𝒰 k) :
    ¬ RefutableInMonomialSpaceOn R φ 𝒰 k := by
  classical
  rintro ⟨ms, M, hM, h1⟩
  have inv : ∀ {A B : Config V R} {ls : List (SemanticMove V R)},
      (semanticLTSOn φ 𝒰 k).MTr A ls B →
      monomialSpace A ≤ k →
      (∃ (r : ℕ) (ℋ : ProductFamily V r),
        r ≤ monomialSpace A ∧ S.Mem ℋ ∧ ℋ.SatisfiesConfigOn R 𝒰 A) →
      ∃ (r : ℕ) (ℋ : ProductFamily V r),
        r ≤ monomialSpace B ∧ S.Mem ℋ ∧ ℋ.SatisfiesConfigOn R 𝒰 B := by
    intro A B ls hls
    induction hls with
    | refl => intro _ hA; exact hA
    | @stepL A mv A₁ ls B hstep _ ih =>
      intro hcardA ⟨r, ℋ, hr, hℋ, hsatA⟩
      refine ih hstep.2 ?_
      rcases hstep with ⟨hstep, hcard₁⟩
      cases hstep with
      | @download c hc =>
        obtain ⟨r', ℋ', hr', hℋ', href, hsatc⟩ := S.extend hℋ (hr.trans hcardA) c hc
        have hsat₁ : ℋ'.SatisfiesConfigOn R 𝒰 (insert (c.toPCRPoly R) A) := by
          intro p hp
          rcases Finset.mem_insert.1 hp with rfl | hpA
          · exact hsatc.satisfiesPolyOn
          · exact href.satisfiesConfigOn hsatA p hpA
        by_cases hle : r' ≤ monomialSpace (insert (c.toPCRPoly R) A)
        · exact ⟨r', ℋ', hle, hℋ', hsat₁⟩
        · obtain ⟨ℋ'', hsh, hex, _, hsat''⟩ :=
            ℋ'.exists_shrink_to (Nat.le_of_not_ge hle) (S.exactPyramid hℋ').isPyramid
              (S.admissible hℋ') hsat₁ le_rfl
          exact ⟨monomialSpace (insert (c.toPCRPoly R) A), ℋ'', le_rfl,
            S.shrink hℋ' hsh hex, hsat''⟩
      | @infer p hp =>
        have hsat₁ : ℋ.SatisfiesConfigOn R 𝒰 (insert p A) := by
          intro q hq
          rcases Finset.mem_insert.1 hq with rfl | hqA
          · intro f hf σ hσ𝒰 hσf
            exact hp σ hσ𝒰 fun g hg => hsatA g hg f hf σ hσ𝒰 hσf
          · exact hsatA q hqA
        exact ⟨r, ℋ, hr.trans (monomialSpace_mono (Finset.subset_insert p A)), hℋ, hsat₁⟩
      | erase p =>
        have hsat₁ : ℋ.SatisfiesConfigOn R 𝒰 (A.erase p) :=
          fun q hq => hsatA q (Finset.mem_of_mem_erase hq)
        by_cases hle : r ≤ monomialSpace (A.erase p)
        · exact ⟨r, ℋ, hle, hℋ, hsat₁⟩
        · obtain ⟨ℋ'', hsh, hex, _, hsat''⟩ :=
            ℋ.exists_shrink_to (Nat.le_of_not_ge hle) (S.exactPyramid hℋ).isPyramid
              (S.admissible hℋ) hsat₁ le_rfl
          exact ⟨monomialSpace (A.erase p), ℋ'', le_rfl, S.shrink hℋ hsh hex, hsat''⟩
  obtain ⟨r, ℋ, _, hℋ, hsatM⟩ := inv hM (by simp) ⟨0, ProductFamily.empty, le_rfl,
    S.empty_mem, fun _ hp => by simp at hp⟩
  obtain ⟨f, hf⟩ := ℋ.exists_transversal
  obtain ⟨σ₀, hσ₀⟩ := S.domain_nonempty
  have hσ𝒰 : (ProductFamily.mergeChoice f).overwrite σ₀ ∈ 𝒰 :=
    ProductFamily.overwrite_mergeChoice_mem (S.admissible hℋ) hf hσ₀
  have hzero := hsatM 1 h1 f hf _ hσ𝒰 (PartialAssign.overwrite_extends _ _)
  simp at hzero

/-- Every semantic PCR refutation on `𝒰` of a formula with a `k`-winning strategy requires
monomial space strictly greater than `k`. -/
theorem lt_of_refutableInMonomialSpaceOn {R : Type*} [CommRing R] [Nontrivial R]
    {φ : CNF V} {𝒰 : Set (V → Bool)} {k s : ℕ} (S : WinningStrategy φ 𝒰 k)
    (h : RefutableInMonomialSpaceOn R φ 𝒰 s) : k < s := by
  by_contra! hsk
  exact S.not_refutableInMonomialSpaceOn (h.mono_space hsk)

/-- Every semantic PCR refutation on `Set.univ` of a formula with a `k`-winning strategy on
`Set.univ` requires monomial space strictly greater than `k`. -/
theorem lt_of_refutableInMonomialSpace {R : Type*} [CommRing R] [Nontrivial R]
    {φ : CNF V} {k s : ℕ} (S : WinningStrategy φ Set.univ k)
    (h : RefutableInMonomialSpace R φ s) : k < s :=
  S.lt_of_refutableInMonomialSpaceOn h

/-- Every syntactic PCR refutation of a formula with a `k`-winning strategy on `Set.univ`
requires monomial space strictly greater than `k`. -/
theorem lt_of_syntacticRefutableInMonomialSpace {R : Type*} [CommRing R] [Nontrivial R]
    {φ : CNF V} {k s : ℕ} (S : WinningStrategy φ Set.univ k)
    (h : SyntacticRefutableInMonomialSpace R φ s) : k < s :=
  S.lt_of_refutableInMonomialSpace h.toSemantic

end WinningStrategy

end FlippableFamilies

/-! ### Concrete unsatisfiable CNF families and unconditional monomial-space bounds -/

section ConcreteFamilies

/-! #### Unit contradiction: exact monomial space `3` -/

section UnitContradiction

variable {V R : Type*} [DecidableEq V]

/-- The two-clause unit contradiction `{(v, true), (v, false)}` on a variable `v`. -/
@[expose] def unitContradiction (v : V) : CNF V :=
  [[(v, true)], [(v, false)]]

omit [DecidableEq V] in
/-- The unit contradiction on any variable is unsatisfiable. -/
theorem not_satisfiable_unitContradiction (v : V) : ¬ (unitContradiction v).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have h1 := hσ [(v, true)] (by simp [unitContradiction])
  have h2 := hσ [(v, false)] (by simp [unitContradiction])
  cases h : σ v <;> simp [h] at h1 h2

private theorem syntacticLTS_mTr_mono [CommRing R] {φ : CNF V} {s t : ℕ} (hst : s ≤ t)
    {M M' : Config V R} {ms : List (SyntacticMove V R)}
    (h : (syntacticLTS φ s).MTr M ms M') : (syntacticLTS φ t).MTr M ms M' := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL ⟨hstep.1, hstep.2.trans hst⟩ ih

/-- The unit contradiction is refutable in syntactic PCR monomial space `3` over any commutative
ring `R`. -/
theorem syntacticRefutableInMonomialSpace_unitContradiction [CommRing R] (v : V) :
    SyntacticRefutableInMonomialSpace R (unitContradiction v) 3 := by
  classical
  let xt : MvPolynomial (Literal V) R := X (v, true)
  let xf : MvPolynomial (Literal V) R := X (v, false)
  let comp : MvPolynomial (Literal V) R := PCR.complementAxiom v
  let mid : MvPolynomial (Literal V) R := C (1 : R) * xt + C (-1 : R) * comp
  let fin : MvPolynomial (Literal V) R := C (1 : R) * mid + C (1 : R) * xf
  have hct : Clause.toPCRPoly [(v, true)] R = xf := by
    simp [Clause.toPCRPoly, Std.Sat.Literal.negate, xf]
  have hcf : Clause.toPCRPoly [(v, false)] R = xt := by
    simp [Clause.toPCRPoly, Std.Sat.Literal.negate, xt]
  have hmid : mid = 1 - xf := by
    simp only [mid, comp, PCR.complementAxiom, xt, xf, map_one, map_neg, one_mul, neg_mul]
    ring
  have hfin : fin = 1 := by
    rw [show fin = C (1 : R) * mid + C (1 : R) * xf from rfl, hmid]
    simp only [map_one, one_mul]
    ring
  let M₁ : Config V R := {xf}
  let M₂ : Config V R := insert xt M₁
  let M₃ : Config V R := insert comp M₂
  let M₄ : Config V R := insert mid M₃
  let M₅ : Config V R := insert fin M₄
  let U : Finset (Literal V →₀ ℕ) :=
    {0, Finsupp.single (v, true) 1, Finsupp.single (v, false) 1}
  have hU_card : U.card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h2 : ({Finsupp.single (v, true) 1, Finsupp.single (v, false) 1} :
        Finset (Literal V →₀ ℕ)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hsup_xf : xf.support ⊆ U := by
    intro m hm
    have heq : m = Finsupp.single (v, false) 1 := by
      have hsub := support_monomial_subset (s := Finsupp.single (v, false) 1) (a := (1 : R))
      exact Finset.mem_singleton.1 (hsub (by simpa [xf, MvPolynomial.X] using hm))
    simp [U, heq]
  have hsup_xt : xt.support ⊆ U := by
    intro m hm
    have heq : m = Finsupp.single (v, true) 1 := by
      have hsub := support_monomial_subset (s := Finsupp.single (v, true) 1) (a := (1 : R))
      exact Finset.mem_singleton.1 (hsub (by simpa [xt, MvPolynomial.X] using hm))
    simp [U, heq]
  have hsup_one : (1 : MvPolynomial (Literal V) R).support ⊆ U := by
    intro m hm
    rw [mem_support_iff, coeff_one] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have hne' : (0 : Literal V →₀ ℕ) ≠ m := fun h => hne h.symm
      simp [hne'] at hm
    simp [U, hm0]
  have hsup_sub : ∀ {p q : MvPolynomial (Literal V) R},
      p.support ⊆ U → q.support ⊆ U → (p - q).support ⊆ U := by
    intro p q hp hq m hm
    rw [mem_support_iff, coeff_sub] at hm
    by_cases hmp : p.coeff m = 0
    · have hmq : q.coeff m ≠ 0 := by
        intro h
        exact hm (by simp [hmp, h])
      exact hq (mem_support_iff.2 hmq)
    · exact hp (mem_support_iff.2 hmp)
  have hsup_add : ∀ {p q : MvPolynomial (Literal V) R},
      p.support ⊆ U → q.support ⊆ U → (p + q).support ⊆ U := by
    intro p q hp hq m hm
    rw [mem_support_iff] at hm
    have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [hadd] at hm
    by_cases hmp : p.coeff m = 0
    · have hmq : q.coeff m ≠ 0 := by
        intro h
        exact hm (by simp [hmp, h])
      exact hq (mem_support_iff.2 hmq)
    · exact hp (mem_support_iff.2 hmp)
  have hsup_comp : comp.support ⊆ U :=
    hsup_sub (hsup_add hsup_xt hsup_xf) hsup_one
  have hsup_mid : mid.support ⊆ U := by
    rw [hmid]
    exact hsup_sub hsup_one hsup_xf
  have hsup_fin : fin.support ⊆ U := by
    rw [hfin]
    exact hsup_one
  have hspace_of_sub : ∀ M : Config V R, (∀ p ∈ M, p.support ⊆ U) → monomialSpace M ≤ 3 := by
    intro M hM
    have hsub : distinctMonomials M ⊆ U := by
      intro m hm
      obtain ⟨p, hp, hmp⟩ := mem_distinctMonomials.1 hm
      exact hM p hp hmp
    exact (Finset.card_le_card hsub).trans hU_card
  have h1sub : ∀ p ∈ M₁, p.support ⊆ U := by
    intro p hp; rw [Finset.mem_singleton.1 hp]; exact hsup_xf
  have h2sub : ∀ p ∈ M₂, p.support ⊆ U := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact hsup_xt
    · exact h1sub p hp'
  have h3sub : ∀ p ∈ M₃, p.support ⊆ U := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact hsup_comp
    · exact h2sub p hp'
  have h4sub : ∀ p ∈ M₄, p.support ⊆ U := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact hsup_mid
    · exact h3sub p hp'
  have h5sub : ∀ p ∈ M₅, p.support ⊆ U := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact hsup_fin
    · exact h4sub p hp'
  refine ⟨[.downloadClause [(v, true)], .downloadClause [(v, false)], .downloadComp v,
      .linear 1 (-1) xt comp, .linear 1 1 mid xf], M₅, ?_, ?_⟩
  · refine .stepL ⟨?_, hspace_of_sub M₁ h1sub⟩ (.stepL ⟨?_, hspace_of_sub M₂ h2sub⟩
      (.stepL ⟨?_, hspace_of_sub M₃ h3sub⟩ (.stepL ⟨?_, hspace_of_sub M₄ h4sub⟩
        (.stepL ⟨?_, hspace_of_sub M₅ h5sub⟩ .refl))))
    · simpa [M₁, hct] using SyntacticStep.downloadClause (R := R) (M := ∅)
        (show [(v, true)] ∈ unitContradiction v by simp [unitContradiction])
    · simpa [M₂, hcf] using SyntacticStep.downloadClause (R := R) (M := M₁)
        (show [(v, false)] ∈ unitContradiction v by simp [unitContradiction])
    · exact SyntacticStep.downloadComp v
    · exact SyntacticStep.linear 1 (-1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_self _ _)
    · exact SyntacticStep.linear 1 1 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  · rw [← hfin]
    exact Finset.mem_insert_self _ _

/-- The unit contradiction is refutable in semantic PCR monomial space `3` over any commutative
semiring `R`. -/
theorem refutableInMonomialSpace_unitContradiction [CommSemiring R] (v : V) :
    RefutableInMonomialSpace R (unitContradiction v) 3 := by
  classical
  let xt : MvPolynomial (Literal V) R := X (v, true)
  let xf : MvPolynomial (Literal V) R := X (v, false)
  have hct : Clause.toPCRPoly [(v, true)] R = xf := by
    simp [Clause.toPCRPoly, Std.Sat.Literal.negate, xf]
  have hcf : Clause.toPCRPoly [(v, false)] R = xt := by
    simp [Clause.toPCRPoly, Std.Sat.Literal.negate, xt]
  let M₁ : Config V R := {xf}
  let M₂ : Config V R := insert xt M₁
  let M₃ : Config V R := insert (1 : MvPolynomial (Literal V) R) M₂
  have hxf_card : xf.support.card ≤ 1 := by
    simpa [hct] using Clause.card_support_toPCRPoly_le (R := R) [(v, true)]
  have hxt_card : xt.support.card ≤ 1 := by
    simpa [hcf] using Clause.card_support_toPCRPoly_le (R := R) [(v, false)]
  have h1_card : (1 : MvPolynomial (Literal V) R).support.card ≤ 1 := by
    simpa [Clause.toPCRPoly_nil] using Clause.card_support_toPCRPoly_le (V := V) (R := R) []
  have hm1 : monomialSpace M₁ ≤ 1 := by
    have h := monomialSpace_insert_le xf (∅ : Config V R)
    rw [monomialSpace_empty, add_zero] at h
    exact h.trans hxf_card
  have hm2 : monomialSpace M₂ ≤ 2 :=
    (monomialSpace_insert_le xt M₁).trans (Nat.add_le_add hxt_card hm1)
  have hm3 : monomialSpace M₃ ≤ 3 :=
    (monomialSpace_insert_le 1 M₂).trans (Nat.add_le_add h1_card hm2)
  refine ⟨[.download [(v, true)], .download [(v, false)], .infer 1], M₃, ?_,
    Finset.mem_insert_self _ _⟩
  refine .stepL ⟨?_, hm1.trans (by omega)⟩
    (.stepL ⟨?_, hm2.trans (by omega)⟩ (.stepL ⟨?_, hm3⟩ .refl))
  · simpa [M₁, hct] using SemanticStepOn.download (R := R) (𝒰 := Set.univ) (M := ∅)
      (show [(v, true)] ∈ unitContradiction v by simp [unitContradiction])
  · simpa [M₂, hcf] using SemanticStepOn.download (R := R) (𝒰 := Set.univ) (M := M₁)
      (show [(v, false)] ∈ unitContradiction v by simp [unitContradiction])
  · refine SemanticStepOn.infer fun σ _ hM => ?_
    have hxt0 : MvPolynomial.eval (Literal.toPolyAssignment R σ) xt = 0 :=
      hM xt (Finset.mem_insert_self _ _)
    have hxf0 : MvPolynomial.eval (Literal.toPolyAssignment R σ) xf = 0 :=
      hM xf (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    cases hσ : σ v
    · simp only [xf, eval_X, Literal.toPolyAssignment, Literal.eval, hσ] at hxf0
      simpa using hxf0
    · simp only [xt, eval_X, Literal.toPolyAssignment, Literal.eval, hσ] at hxt0
      simpa using hxt0

/-- **Exact semantic PCR monomial space of the unit contradiction**: over any nontrivial
commutative semiring `R`, `unitContradiction v` is refutable in monomial space `s` iff `3 ≤ s`. -/
theorem refutableInMonomialSpace_unitContradiction_iff [CommSemiring R] [Nontrivial R]
    (v : V) (s : ℕ) :
    RefutableInMonomialSpace R (unitContradiction v) s ↔ 3 ≤ s :=
  ⟨fun h => h.three_le (by simp [unitContradiction]),
    fun hs => (refutableInMonomialSpace_unitContradiction v).mono_space hs⟩

/-- **Exact syntactic PCR monomial space of the unit contradiction**: over any nontrivial
commutative ring `R`, `unitContradiction v` is syntactically refutable in monomial space `s`
iff `3 ≤ s`. -/
theorem syntacticRefutableInMonomialSpace_unitContradiction_iff [CommRing R] [Nontrivial R]
    (v : V) (s : ℕ) :
    SyntacticRefutableInMonomialSpace R (unitContradiction v) s ↔ 3 ≤ s := by
  refine ⟨fun h => h.toSemantic.three_le (by simp [unitContradiction]), fun hs => ?_⟩
  obtain ⟨ms, M, hM, h1⟩ := syntacticRefutableInMonomialSpace_unitContradiction (R := R) v
  exact ⟨ms, M, syntacticLTS_mTr_mono hs hM, h1⟩

end UnitContradiction

/-! #### Complete width-`D` CNF on `Fin D`: lower and upper monomial-space bounds -/

section CompleteCubeCNF

/-- The clause on `Fin D` containing literal `(i, a i)` for every coordinate `i : Fin D`. -/
@[expose] def cubeClause {D : ℕ} (a : Fin D → Bool) : Clause (Fin D) :=
  (List.finRange D).map fun i => (i, a i)

/-- The complete width-`D` unsatisfiable CNF formula on `Fin D`, containing all `2 ^ D` full-width
clauses `cubeClause a`. -/
@[expose] def completeCubeCNF : (D : ℕ) → CNF (Fin D)
  | 0 => [[]]
  | D + 1 =>
    (completeCubeCNF D).map (fun c => (0, true) :: c.map fun l => (l.1.succ, l.2)) ++
    (completeCubeCNF D).map (fun c => (0, false) :: c.map fun l => (l.1.succ, l.2))

theorem mem_completeCubeCNF : ∀ {D : ℕ} {c : Clause (Fin D)},
    c ∈ completeCubeCNF D ↔ ∃ a : Fin D → Bool, c = cubeClause a
  | 0, c => by
    constructor
    · intro hc
      have hnil : c = [] := by simpa [completeCubeCNF] using hc
      exact ⟨Fin.elim0, by simp [hnil, cubeClause]⟩
    · rintro ⟨a, rfl⟩
      simp [completeCubeCNF, cubeClause]
  | D + 1, c => by
    simp only [completeCubeCNF, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩)
      · obtain ⟨a', rfl⟩ := (mem_completeCubeCNF (D := D)).1 hc'
        refine ⟨Fin.cons true a', ?_⟩
        simp [cubeClause, List.finRange_succ, Function.comp_def]
      · obtain ⟨a', rfl⟩ := (mem_completeCubeCNF (D := D)).1 hc'
        refine ⟨Fin.cons false a', ?_⟩
        simp [cubeClause, List.finRange_succ, Function.comp_def]
    · rintro ⟨a, rfl⟩
      have hdecomp : cubeClause a =
          (0, a 0) :: (cubeClause fun i : Fin D => a i.succ).map fun l => (l.1.succ, l.2) := by
        simp [cubeClause, List.finRange_succ, Function.comp_def]
      rw [hdecomp]
      cases h0 : a 0
      · exact Or.inr ⟨cubeClause fun i => a i.succ,
          (mem_completeCubeCNF (D := D)).2 ⟨fun i => a i.succ, rfl⟩, rfl⟩
      · exact Or.inl ⟨cubeClause fun i => a i.succ,
          (mem_completeCubeCNF (D := D)).2 ⟨fun i => a i.succ, rfl⟩, rfl⟩

/-- `completeCubeCNF D` is unsatisfiable for every `D`. -/
theorem not_satisfiable_completeCubeCNF (D : ℕ) : ¬ (completeCubeCNF D).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hcl := hσ (cubeClause fun i => !σ i) (mem_completeCubeCNF.2 ⟨fun i => !σ i, rfl⟩)
  rw [Clause.eval_eq_true_iff] at hcl
  obtain ⟨l, hl, hval⟩ := hcl
  simp only [cubeClause, List.mem_map, List.mem_finRange, true_and] at hl
  obtain ⟨i, rfl⟩ := hl
  cases h : σ i <;> simp [h] at hval

/-- Explicit `k`-winning adversary strategy on `Set.univ` for `completeCubeCNF D` whenever
`totalPyramid (k + 1) ≤ D`. -/
def completeCubeWinningStrategy (D k : ℕ) (hD : totalPyramid (k + 1) ≤ D) :
    WinningStrategy (completeCubeCNF D) Set.univ k where
  Mem {r} ℋ := ℋ.IsExactPyramid ∧
    ∀ (i : Fin r) (α : PartialAssign (Fin D)), α ∈ (ℋ.blocks i).assigns → α.dom.card = 1
  domain_nonempty := ⟨fun _ => false, Set.mem_univ _⟩
  exactPyramid h := h.1
  admissible _ _ α _ := PartialAssign.blockAdmissible_univ α
  empty_mem := ⟨fun i => i.elim0, fun i => i.elim0⟩
  shrink hℋ hsh hex := by
    refine ⟨hex, fun j α hα => ?_⟩
    obtain ⟨e, _, hsub⟩ := hsh
    exact hℋ.2 (e j) α (hsub j hα)
  extend {r} ℋ hℋ hr c hc := by
    classical
    obtain ⟨a, rfl⟩ := mem_completeCubeCNF.1 hc
    have hvars_le : ℋ.vars.card ≤ totalPyramid r := by
      calc
        ℋ.vars.card
          ≤ ∑ i : Fin r, (ℋ.blocks i).vars.card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin r, ∑ α ∈ (ℋ.blocks i).assigns, α.dom.card :=
            Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
        _ = ∑ i : Fin r, ∑ _ ∈ (ℋ.blocks i).assigns, 1 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α hα => hℋ.2 i α hα
        _ = ∑ i : Fin r, pyramidSize i.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [hℋ.1 i]
        _ = totalPyramid r := by
            rw [totalPyramid, ← Fin.sum_univ_eq_sum_range]
    let Free : Finset (Fin D) := Finset.univ \ ℋ.vars
    have hFree_card : pyramidSize r ≤ Free.card := by
      have hcard : Free.card = D - ℋ.vars.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hpyr_le : totalPyramid (r + 1) ≤ totalPyramid (k + 1) :=
        totalPyramid_mono (Nat.add_le_add_right hr 1)
      rw [totalPyramid_succ] at hpyr_le
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hFree_card
    let mkA : Fin D → PartialAssign (Fin D) := fun v => PartialAssign.single v (a v)
    have hmkA_inj : Function.Injective mkA := by
      intro u v huv
      have hdom := congrArg PartialAssign.dom huv
      simpa [mkA] using hdom
    have hBne : (S.image mkA).Nonempty :=
      (Finset.card_pos.1 ((one_le_pyramidSize r).trans_eq hScard.symm)).image mkA
    let B : FlippableBlock (Fin D) :=
      { assigns := S.image mkA
        nonempty := hBne
        pairwise_disjoint := by
          intro α hα β hβ hne
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hα)
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hβ)
          have huv : u ≠ v := fun h => hne (h ▸ rfl)
          simp [mkA, huv] }
    have hBcard : B.assigns.card = pyramidSize r := by
      rw [Finset.card_image_of_injective S hmkA_inj, hScard]
    have hBdisj : Disjoint B.vars ℋ.vars := by
      refine Finset.disjoint_left.2 fun v hvB hvℋ => ?_
      obtain ⟨α, hα, hvα⟩ := Finset.mem_biUnion.1 hvB
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.1 hα
      have hvu : v = u := by simpa [mkA] using hvα
      subst hvu
      exact (Finset.mem_sdiff.1 (hSsub huS)).2 hvℋ
    refine ⟨r + 1, ℋ.snoc B hBdisj, le_rfl, ⟨ℋ.snoc_isExactPyramid hℋ.1 hBcard, fun i α hα => ?_⟩,
      ℋ.snoc_refines B hBdisj, ℋ.snoc_satisfiesClause B hBdisj fun α hα => ?_⟩
    · refine Fin.lastCases (fun hα' => ?_) (fun j hα' => ?_) i hα
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 (by simpa [ProductFamily.snoc, B] using hα')
        simp [mkA]
      · exact hℋ.2 j α (by simpa [ProductFamily.snoc] using hα')
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hα
      refine ⟨(u, a u), ?_, by simp [mkA], by simp [mkA]⟩
      exact List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩

/-- **Monomial-space lower bound for `completeCubeCNF D`**: over any nontrivial commutative ring
`R` (in particular any field `K`), whenever `totalPyramid (k + 1) ≤ D`, every semantic PCR
refutation of `completeCubeCNF D` needs monomial space at least `k + 1`. -/
theorem completeCubeCNF_monomialSpace_lb {R : Type*} [CommRing R] [Nontrivial R]
    {D k s : ℕ} (hD : totalPyramid (k + 1) ≤ D)
    (h : RefutableInMonomialSpace R (completeCubeCNF D) s) : k + 1 ≤ s :=
  (completeCubeWinningStrategy D k hD).lt_of_refutableInMonomialSpace h

/-- **Syntactic PCR monomial-space lower bound for `completeCubeCNF D`**. -/
theorem completeCubeCNF_syntacticMonomialSpace_lb {R : Type*} [CommRing R] [Nontrivial R]
    {D k s : ℕ} (hD : totalPyramid (k + 1) ≤ D)
    (h : SyntacticRefutableInMonomialSpace R (completeCubeCNF D) s) : k + 1 ≤ s :=
  (completeCubeWinningStrategy D k hD).lt_of_syntacticRefutableInMonomialSpace h

/-- Prefix clause on the first `m ≤ D` variables of `Fin D`. -/
private def prefixClause {D m : ℕ} (hm : m ≤ D) (a : Fin m → Bool) : Clause (Fin D) :=
  (List.finRange m).map fun i => (⟨i.1, i.2.trans_le hm⟩, a i)

private theorem mTr_erase_to_subset {V R : Type*} [DecidableEq V] [CommSemiring R]
    {φ : CNF V} {s : ℕ} {M : Config V R} (p : MvPolynomial (Literal V) R)
    (hM : monomialSpace M ≤ s) :
    open scoped Classical in
    ∃ ls, (semanticLTS φ s).MTr M ls (M.erase p) := by
  classical
  exact ⟨[.erase p], .stepL ⟨.erase p,
    (monomialSpace_mono (Finset.erase_subset p M)).trans hM⟩ .refl⟩

private theorem mTr_append {State Label : Type*} {lts : LTS State Label}
    {a b c : State} {l₁ l₂ : List Label}
    (h₁ : lts.MTr a l₁ b) (h₂ : lts.MTr b l₂ c) : lts.MTr a (l₁ ++ l₂) c := by
  induction h₁ with
  | refl => exact h₂
  | stepL hstep _ ih => exact .stepL hstep (ih h₂)

private theorem mTr_prefixClause_completeCubeCNF {R : Type*} [CommSemiring R] (D : ℕ) :
    ∀ (d m : ℕ) (hm : m ≤ D), d = D - m →
      ∀ (a : Fin m → Bool) (M : Config (Fin D) R),
        monomialSpace M ≤ m →
        open scoped Classical in
        ∃ ls, (semanticLTS (completeCubeCNF D) (D + 2)).MTr M ls
          (insert ((prefixClause hm a).toPCRPoly R) M) := by
  classical
  intro d
  induction d with
  | zero =>
    intro m hm hd a M hM
    have hmD : m = D := by omega
    subst hmD
    have hcl : prefixClause hm a ∈ completeCubeCNF m := by
      refine mem_completeCubeCNF.2 ⟨a, ?_⟩
      simp [prefixClause, cubeClause]
    have hcard : monomialSpace (insert ((prefixClause hm a).toPCRPoly R) M) ≤ m + 2 := by
      have h1 := monomialSpace_insert_le ((prefixClause hm a).toPCRPoly R) M
      have h2 := Clause.card_support_toPCRPoly_le (R := R) (prefixClause hm a)
      omega
    exact ⟨[.download (prefixClause hm a)], .stepL ⟨.download hcl, hcard⟩ .refl⟩
  | succ d ih =>
    intro m hm hd a M hM
    have hm1 : m + 1 ≤ D := by omega
    let a0 : Fin (m + 1) → Bool := Fin.snoc a false
    let a1 : Fin (m + 1) → Bool := Fin.snoc a true
    let p0 : MvPolynomial (Literal (Fin D)) R := (prefixClause hm1 a0).toPCRPoly R
    let p1 : MvPolynomial (Literal (Fin D)) R := (prefixClause hm1 a1).toPCRPoly R
    let p : MvPolynomial (Literal (Fin D)) R := (prefixClause hm a).toPCRPoly R
    have hp0_card : p0.support.card ≤ 1 := Clause.card_support_toPCRPoly_le (R := R) _
    have hp1_card : p1.support.card ≤ 1 := Clause.card_support_toPCRPoly_le (R := R) _
    have hp_card : p.support.card ≤ 1 := Clause.card_support_toPCRPoly_le (R := R) _
    obtain ⟨ls1, hls1⟩ := ih (m + 1) hm1 (by omega) a0 M (hM.trans (by omega))
    let M₁ : Config (Fin D) R := insert p0 M
    have hM₁ : monomialSpace M₁ ≤ m + 1 := by
      have h := monomialSpace_insert_le p0 M
      change monomialSpace M₁ ≤ _ at h
      omega
    obtain ⟨ls2, hls2⟩ := ih (m + 1) hm1 (by omega) a1 M₁ hM₁
    let M₂ : Config (Fin D) R := insert p1 M₁
    have hM₂ : monomialSpace M₂ ≤ m + 2 := by
      have h := monomialSpace_insert_le p1 M₁
      change monomialSpace M₂ ≤ _ at h
      omega
    let M₃ : Config (Fin D) R := insert p M₂
    have hM₃ : monomialSpace M₃ ≤ D + 2 := by
      have h := monomialSpace_insert_le p M₂
      change monomialSpace M₃ ≤ _ at h
      omega
    have hent : EntailsOn R Set.univ M₂ p := by
      intro σ _ hmod
      by_cases hnt : Nontrivial R
      · have h0 : (prefixClause hm1 a0).eval σ = true :=
          (Clause.eval_eq_true_iff_eval_toPCRPoly_eq_zero _ σ).2
            (hmod p0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        have h1 : (prefixClause hm1 a1).eval σ = true :=
          (Clause.eval_eq_true_iff_eval_toPCRPoly_eq_zero _ σ).2
            (hmod p1 (Finset.mem_insert_self _ _))
        refine (Clause.eval_eq_true_iff_eval_toPCRPoly_eq_zero _ σ).1 ?_
        rw [Clause.eval_eq_true_iff] at h0 h1 ⊢
        obtain ⟨l0, hl0, hv0⟩ := h0
        obtain ⟨l1, hl1, hv1⟩ := h1
        simp only [prefixClause, List.mem_map, List.mem_finRange, true_and] at hl0 hl1
        obtain ⟨i0, rfl⟩ := hl0
        obtain ⟨i1, rfl⟩ := hl1
        refine Fin.lastCases (fun hv0' => ?_) (fun j0 hv0' => ?_) i0 hv0
        · refine Fin.lastCases (fun hv1' => ?_) (fun j1 hv1' => ?_) i1 hv1
          · simp only [a0, a1, Fin.snoc_last] at hv0' hv1'
            exact absurd (hv0'.symm.trans hv1') Bool.false_ne_true
          · refine ⟨(⟨j1.1, j1.2.trans_le hm⟩, a j1),
              List.mem_map.2 ⟨j1, List.mem_finRange j1, rfl⟩, ?_⟩
            simpa [a1] using hv1'
        · refine ⟨(⟨j0.1, j0.2.trans_le hm⟩, a j0),
            List.mem_map.2 ⟨j0, List.mem_finRange j0, rfl⟩, ?_⟩
          simpa [a0] using hv0'
      · have : Subsingleton R := not_nontrivial_iff_subsingleton.1 hnt
        exact Subsingleton.elim _ _
    have hstep3 : (semanticLTS (completeCubeCNF D) (D + 2)).MTr M₂ [.infer p] M₃ :=
      .stepL ⟨.infer hent, hM₃⟩ .refl
    have hstep4 : ∃ ls4, (semanticLTS (completeCubeCNF D) (D + 2)).MTr M₃ ls4
        (insert p (insert p0 M)) := by
      by_cases hp1_mem : p1 ∈ insert p (insert p0 M)
      · have heq : M₃ = insert p (insert p0 M) := by
          ext q
          simp only [M₃, M₂, M₁, Finset.mem_insert]
          simp only [Finset.mem_insert] at hp1_mem
          constructor
          · rintro (rfl | rfl | rfl | hq)
            · exact Or.inl rfl
            · exact hp1_mem
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hq)
          · rintro (rfl | rfl | hq)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr hq))
        exact ⟨[], heq ▸ .refl⟩
      · have heq : M₃.erase p1 = insert p (insert p0 M) := by
          ext q
          simp only [M₃, M₂, M₁, Finset.mem_erase, Finset.mem_insert]
          simp only [Finset.mem_insert] at hp1_mem
          constructor
          · rintro ⟨hqne, rfl | rfl | rfl | hq⟩
            · exact Or.inl rfl
            · exact absurd rfl hqne
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hq)
          · intro hq
            have hqne : q ≠ p1 := fun heq => hp1_mem (heq ▸ hq)
            rcases hq with rfl | rfl | hq
            · exact ⟨hqne, Or.inl rfl⟩
            · exact ⟨hqne, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨hqne, Or.inr (Or.inr (Or.inr hq))⟩
        obtain ⟨ls4, hls4⟩ := mTr_erase_to_subset (φ := completeCubeCNF D) p1 hM₃
        exact ⟨ls4, heq ▸ hls4⟩
    obtain ⟨ls4, hls4⟩ := hstep4
    have hM₄ : monomialSpace (insert p (insert p0 M)) ≤ D + 2 :=
      (monomialSpace_mono fun q hq => by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)).trans hM₃
    have hstep5 : ∃ ls5, (semanticLTS (completeCubeCNF D) (D + 2)).MTr
        (insert p (insert p0 M)) ls5 (insert p M) := by
      by_cases hp0_mem : p0 ∈ insert p M
      · have heq : insert p (insert p0 M) = insert p M := by
          ext q
          simp only [Finset.mem_insert]
          simp only [Finset.mem_insert] at hp0_mem
          constructor
          · rintro (rfl | rfl | hq)
            · exact Or.inl rfl
            · exact hp0_mem
            · exact Or.inr hq
          · rintro (rfl | hq)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hq)
        exact ⟨[], heq ▸ .refl⟩
      · have heq : (insert p (insert p0 M)).erase p0 = insert p M := by
          ext q
          simp only [Finset.mem_erase, Finset.mem_insert]
          simp only [Finset.mem_insert] at hp0_mem
          constructor
          · rintro ⟨hqne, rfl | rfl | hq⟩
            · exact Or.inl rfl
            · exact absurd rfl hqne
            · exact Or.inr hq
          · intro hq
            have hqne : q ≠ p0 := fun heq => hp0_mem (heq ▸ hq)
            rcases hq with rfl | hq
            · exact ⟨hqne, Or.inl rfl⟩
            · exact ⟨hqne, Or.inr (Or.inr hq)⟩
        obtain ⟨ls5, hls5⟩ := mTr_erase_to_subset (φ := completeCubeCNF D) p0 hM₄
        exact ⟨ls5, heq ▸ hls5⟩
    obtain ⟨ls5, hls5⟩ := hstep5
    exact ⟨ls1 ++ ls2 ++ [.infer p] ++ ls4 ++ ls5,
      mTr_append (mTr_append (mTr_append (mTr_append hls1 hls2) hstep3) hls4) hls5⟩

/-- **Upper bound for `completeCubeCNF D`**: over any commutative semiring `R`,
`completeCubeCNF D` is refutable in semantic PCR monomial space `D + 2`. -/
theorem refutableInMonomialSpace_completeCubeCNF {R : Type*} [CommSemiring R] (D : ℕ) :
    RefutableInMonomialSpace R (completeCubeCNF D) (D + 2) := by
  classical
  obtain ⟨ls, hls⟩ := mTr_prefixClause_completeCubeCNF (R := R) D D 0 (Nat.zero_le D)
    (by omega) Fin.elim0 ∅ (by simp)
  have h1 : (prefixClause (Nat.zero_le D) Fin.elim0).toPCRPoly R = 1 := by
    simp [prefixClause, Clause.toPCRPoly_nil]
  rw [h1] at hls
  exact ⟨ls, insert 1 ∅, hls, Finset.mem_insert_self _ _⟩

end CompleteCubeCNF

/-! #### Pigeonhole principle `PHP^m_n`: unconditional monomial-space bounds -/

section Pigeonhole

/-- The hole-constraint domain for `PHP^m_n`: Boolean assignments placing at most one pigeon in
each hole `j : Fin n`. -/
@[expose] def phpHoleDomain (m n : ℕ) : Set (Fin m × Fin n → Bool) :=
  {σ | ∀ (i i' : Fin m) (j : Fin n), σ (i, j) = true → σ (i', j) = true → i = i'}

theorem allFalse_mem_phpHoleDomain (m n : ℕ) : (fun _ => false) ∈ phpHoleDomain m n := by
  intro _ _ _ h
  exact absurd h Bool.false_ne_true

theorem phpHoleDomain_nonempty (m n : ℕ) : (phpHoleDomain m n).Nonempty :=
  ⟨fun _ => false, allFalse_mem_phpHoleDomain m n⟩

/-- The pigeon clauses of `PHP^m_n` without the hole clauses. -/
@[expose] def phpPigeonClauses (m n : ℕ) : CNF (Fin m × Fin n) :=
  (List.finRange m).map (CNF.pigeonClause n)

/-- Absorbing the hole clauses of `PHP^m_n` into `phpHoleDomain m n` preserves semantic PCR
monomial space. -/
theorem refutableInMonomialSpaceOn_phpPigeonClauses {R : Type*} [CommSemiring R]
    {m n s : ℕ} (h : RefutableInMonomialSpace R (CNF.pigeonhole m n) s) :
    RefutableInMonomialSpaceOn R (phpPigeonClauses m n) (phpHoleDomain m n) s := by
  refine h.of_subset_domain (Set.subset_univ _) fun c hc => ?_
  rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · exact Or.inl (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · refine Or.inr fun σ hσ => ?_
    rw [CNF.eval_holeClause]
    by_contra! hboth
    have h1 : σ (i, j) = true := Bool.eq_true_of_not_eq_false hboth.1
    have h2 : σ (i', j) = true := Bool.eq_true_of_not_eq_false hboth.2
    exact hii'.ne (hσ i i' j h1 h2)

/-- The column partial assignment placing pigeon `i` in hole `j` and setting all other pigeons
in hole `j` to `false`. -/
@[expose] def colAssign {m n : ℕ} (i : Fin m) (j : Fin n) : PartialAssign (Fin m × Fin n) where
  dom := Finset.univ.image fun r : Fin m => (r, j)
  val x := decide (x.2 = j ∧ x.1 = i)
  val_eq_false_of_notMem x hx := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
    simp only [decide_eq_false_iff_not, not_and]
    intro hxj _
    exact hx x.1 (Prod.ext rfl hxj.symm)

theorem mem_dom_colAssign {m n : ℕ} (i : Fin m) (j : Fin n) (x : Fin m × Fin n) :
    x ∈ (colAssign i j).dom ↔ x.2 = j := by
  simp only [colAssign, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩
    exact congrArg Prod.snd hr.symm
  · intro h
    exact ⟨x.1, Prod.ext rfl h.symm⟩

theorem val_colAssign_self {m n : ℕ} (i : Fin m) (j : Fin n) :
    (colAssign i j).val (i, j) = true := by
  simp [colAssign]

theorem val_colAssign_of_ne {m n : ℕ} {i r : Fin m} (j : Fin n) (hne : r ≠ i) :
    (colAssign i j).val (r, j) = false := by
  simp [colAssign, hne]

theorem disjoint_colAssign_of_ne {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (colAssign i₁ j₁).dom (colAssign i₂ j₂).dom := by
  refine Finset.disjoint_left.2 fun x hx₁ hx₂ => ?_
  rw [mem_dom_colAssign] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

theorem colAssign_injective_hole {m n : ℕ} (i : Fin m) :
    Function.Injective (fun j : Fin n => colAssign i j) := by
  intro j₁ j₂ heq
  dsimp at heq
  have hmem : (i, j₁) ∈ (colAssign i j₂).dom := by
    rw [← heq, mem_dom_colAssign]
  exact (mem_dom_colAssign i j₂ (i, j₁)).1 hmem

theorem colAssign_satisfies_pigeonClause {m n : ℕ} (i : Fin m) (j : Fin n) :
    (colAssign i j).SatisfiesClause (CNF.pigeonClause n i) := by
  refine ⟨((i, j), true), ?_, (mem_dom_colAssign i j (i, j)).2 rfl, val_colAssign_self i j⟩
  exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

private theorem overwrite_mem_phpHoleDomain_of_col {m n : ℕ} {j : Fin n}
    {y : PartialAssign (Fin m × Fin n)}
    (hdom : ∀ x, x ∈ y.dom ↔ x.2 = j)
    (hcol : ∀ r₁ r₂ : Fin m, y.val (r₁, j) = true → y.val (r₂, j) = true → r₁ = r₂)
    {τ : Fin m × Fin n → Bool} (hτ : τ ∈ phpHoleDomain m n) :
    y.overwrite τ ∈ phpHoleDomain m n := by
  intro r₁ r₂ j' h₁ h₂
  by_cases hj' : j' = j
  · subst hj'
    rw [PartialAssign.overwrite_of_mem _ _ ((hdom _).2 rfl)] at h₁ h₂
    exact hcol r₁ r₂ h₁ h₂
  · have hn₁ : (r₁, j') ∉ y.dom := by rw [hdom]; exact hj'
    have hn₂ : (r₂, j') ∉ y.dom := by rw [hdom]; exact hj'
    rw [PartialAssign.overwrite_of_notMem _ _ hn₁] at h₁
    rw [PartialAssign.overwrite_of_notMem _ _ hn₂] at h₂
    exact hτ r₁ r₂ j' h₁ h₂

/-- Every column partial assignment `colAssign i j` is block-admissible on `phpHoleDomain m n`
via a monotone bit-flip path of length at most `2`. -/
theorem blockAdmissible_phpHoleDomain_colAssign {m n : ℕ} (i : Fin m) (j : Fin n) :
    PartialAssign.BlockAdmissible (phpHoleDomain m n) (colAssign i j) := by
  have hcol_target : ∀ r₁ r₂ : Fin m,
      (colAssign i j).val (r₁, j) = true → (colAssign i j).val (r₂, j) = true → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂
    simp only [colAssign, decide_eq_true_eq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  refine ⟨fun σ hσ => overwrite_mem_phpHoleDomain_of_col (mem_dom_colAssign i j) hcol_target hσ,
    fun σ hσ => ?_⟩
  let y₀ := PartialAssign.ofTotal (colAssign i j).dom σ
  have hy₀_dom : ∀ x, x ∈ y₀.dom ↔ x.2 = j := mem_dom_colAssign i j
  have hy₀_col : ∀ r₁ r₂ : Fin m, y₀.val (r₁, j) = true → y₀.val (r₂, j) = true → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂
    rw [PartialAssign.val_ofTotal_of_mem ((mem_dom_colAssign i j _).2 rfl)] at h₁ h₂
    exact hσ r₁ r₂ j h₁ h₂
  by_cases hex : ∃ q : Fin m, σ (q, j) = true
  · obtain ⟨q, hq⟩ := hex
    by_cases hqi : q = i
    · subst hqi
      have hy₀_eq : y₀ = colAssign q j := by
        refine PartialAssign.ext_dom rfl fun x hx => ?_
        have hxj : x.2 = j := (mem_dom_colAssign q j x).1 hx
        rcases x with ⟨r, j'⟩
        dsimp at hxj
        subst j'
        dsimp only [y₀]
        rw [PartialAssign.val_ofTotal_of_mem ((mem_dom_colAssign q j (r, j)).2 rfl)]
        by_cases hrq : r = q
        · subst r; rw [hq, val_colAssign_self]
        · rw [val_colAssign_of_ne j hrq]
          cases hr : σ (r, j)
          · rfl
          · exact absurd (hσ r q j hr hq) hrq
      exact ⟨0, fun _ => colAssign q j, fun _ => rfl, hy₀_eq.symm, rfl,
        fun _ τ hτ => overwrite_mem_phpHoleDomain_of_col (mem_dom_colAssign q j) hcol_target hτ,
        fun a => a.elim0⟩
    · let y₁ := y₀.update (q, j) false
      let y₂ := y₁.update (i, j) true
      have hy₁_zero : ∀ r : Fin m, y₁.val (r, j) = false := by
        intro r
        by_cases hrq : r = q
        · subst r
          dsimp only [y₁]
          exact PartialAssign.val_update_self (α := y₀) ((mem_dom_colAssign i j (q, j)).2 rfl) false
        · have hne : (r, j) ≠ (q, j) := fun h => hrq (congrArg Prod.fst h)
          dsimp only [y₁]
          rw [PartialAssign.val_update_of_ne _ hne]
          dsimp only [y₀]
          rw [PartialAssign.val_ofTotal_of_mem ((mem_dom_colAssign i j (r, j)).2 rfl)]
          cases hr : σ (r, j)
          · rfl
          · exact absurd (hσ r q j hr hq) hrq
      have hy₂_eq : y₂ = colAssign i j := by
        refine PartialAssign.ext_dom rfl fun x hx => ?_
        have hxj : x.2 = j := (mem_dom_colAssign i j x).1 hx
        rcases x with ⟨r, j'⟩
        dsimp at hxj
        subst j'
        by_cases hri : r = i
        · subst r
          dsimp only [y₂]
          rw [PartialAssign.val_update_self (α := y₁) ((mem_dom_colAssign i j (i, j)).2 rfl) true,
            val_colAssign_self]
        · have hne : (r, j) ≠ (i, j) := fun h => hri (congrArg Prod.fst h)
          dsimp only [y₂]
          rw [PartialAssign.val_update_of_ne _ hne, hy₁_zero r, val_colAssign_of_ne j hri]
      let path : Fin 3 → PartialAssign (Fin m × Fin n) := fun a =>
        match a with
        | ⟨0, _⟩ => y₀
        | ⟨1, _⟩ => y₁
        | ⟨2, _⟩ => y₂
      refine ⟨2, path, ?_, rfl, hy₂_eq, ?_, ?_⟩
      · intro a
        fin_cases a <;> rfl
      · intro a τ hτ
        fin_cases a
        · exact overwrite_mem_phpHoleDomain_of_col hy₀_dom hy₀_col hτ
        · dsimp [path]
          refine overwrite_mem_phpHoleDomain_of_col (y := y₁) hy₀_dom (fun r₁ _ h₁ _ => ?_) hτ
          rw [hy₁_zero r₁] at h₁
          exact absurd h₁ Bool.false_ne_true
        · dsimp [path]
          rw [hy₂_eq]
          exact overwrite_mem_phpHoleDomain_of_col (mem_dom_colAssign i j) hcol_target hτ
      · intro a
        fin_cases a
        · refine ⟨(q, j), (mem_dom_colAssign i j (q, j)).2 rfl, ?_, ?_⟩
          · dsimp [path, y₀]
            rw [PartialAssign.val_ofTotal_of_mem ((mem_dom_colAssign i j (q, j)).2 rfl), hq,
              val_colAssign_of_ne j hqi]
            rfl
          · dsimp [path, y₁]
            rw [val_colAssign_of_ne j hqi]
        · refine ⟨(i, j), (mem_dom_colAssign i j (i, j)).2 rfl, ?_, ?_⟩
          · dsimp [path]
            rw [hy₁_zero i, val_colAssign_self]
            rfl
          · dsimp [path, y₂]
            rw [val_colAssign_self]
  · let y₁ := y₀.update (i, j) true
    have hy₀_zero : ∀ r : Fin m, σ (r, j) = false := by
      intro r
      cases hr : σ (r, j)
      · rfl
      · exact absurd ⟨r, hr⟩ hex
    have hy₁_eq : y₁ = colAssign i j := by
      refine PartialAssign.ext_dom rfl fun x hx => ?_
      have hxj : x.2 = j := (mem_dom_colAssign i j x).1 hx
      rcases x with ⟨r, j'⟩
      dsimp at hxj
      subst j'
      by_cases hri : r = i
      · subst r
        dsimp only [y₁]
        rw [PartialAssign.val_update_self (α := y₀) ((mem_dom_colAssign i j (i, j)).2 rfl) true,
          val_colAssign_self]
      · have hne : (r, j) ≠ (i, j) := fun h => hri (congrArg Prod.fst h)
        dsimp only [y₁]
        rw [PartialAssign.val_update_of_ne _ hne]
        dsimp only [y₀]
        rw [PartialAssign.val_ofTotal_of_mem ((mem_dom_colAssign i j (r, j)).2 rfl),
          hy₀_zero r, val_colAssign_of_ne j hri]
    let path : Fin 2 → PartialAssign (Fin m × Fin n) := fun a =>
      match a with
      | ⟨0, _⟩ => y₀
      | ⟨1, _⟩ => y₁
    refine ⟨1, path, ?_, rfl, hy₁_eq, ?_, ?_⟩
    · intro a
      fin_cases a <;> rfl
    · intro a τ hτ
      fin_cases a
      · exact overwrite_mem_phpHoleDomain_of_col hy₀_dom hy₀_col hτ
      · dsimp [path]
        rw [hy₁_eq]
        exact overwrite_mem_phpHoleDomain_of_col (mem_dom_colAssign i j) hcol_target hτ
    · intro a
      fin_cases a
      refine ⟨(i, j), (mem_dom_colAssign i j (i, j)).2 rfl, ?_, ?_⟩
      · dsimp [path, y₀]
        rw [PartialAssign.val_ofTotal_of_mem ((mem_dom_colAssign i j (i, j)).2 rfl),
          hy₀_zero i, val_colAssign_self]
        rfl
      · dsimp [path, y₁]
        rw [val_colAssign_self]

/-- Explicit `k`-winning adversary strategy for `phpPigeonClauses m n` on `phpHoleDomain m n`
whenever `totalPyramid (k + 1) ≤ n`. -/
def phpWinningStrategy (m n k : ℕ) (hn : totalPyramid (k + 1) ≤ n) :
    WinningStrategy (phpPigeonClauses m n) (phpHoleDomain m n) k where
  Mem {r} ℋ := ℋ.IsExactPyramid ∧
    ∀ (i : Fin r) (α : PartialAssign (Fin m × Fin n)),
      α ∈ (ℋ.blocks i).assigns → ∃ (p : Fin m) (j : Fin n), α = colAssign p j
  domain_nonempty := phpHoleDomain_nonempty m n
  exactPyramid h := h.1
  admissible h i α hα := by
    obtain ⟨p, j, rfl⟩ := h.2 i α hα
    exact blockAdmissible_phpHoleDomain_colAssign p j
  empty_mem := ⟨fun i => i.elim0, fun i => i.elim0⟩
  shrink hℋ hsh hex := by
    refine ⟨hex, fun j α hα => ?_⟩
    obtain ⟨e, _, hsub⟩ := hsh
    exact hℋ.2 (e j) α (hsub j hα)
  extend {r} ℋ hℋ hr c hc := by
    classical
    simp only [phpPigeonClauses, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨p, rfl⟩ := hc
    let usedCols : Finset (Fin n) := ℋ.vars.image Prod.snd
    have hused_le : usedCols.card ≤ totalPyramid r := by
      have hsub : usedCols ⊆ Finset.univ.biUnion fun i : Fin r =>
          (ℋ.blocks i).assigns.biUnion fun α => α.dom.image Prod.snd := by
        intro j hj
        obtain ⟨x, hxℋ, rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨i, _, hxB⟩ := Finset.mem_biUnion.1 hxℋ
        obtain ⟨α, hαB, hxα⟩ := Finset.mem_biUnion.1 hxB
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.2 ⟨α, hαB, Finset.mem_image.2 ⟨x, hxα, rfl⟩⟩⟩
      have hcard_le : ∀ (i : Fin r) (α : PartialAssign (Fin m × Fin n)),
          α ∈ (ℋ.blocks i).assigns → (α.dom.image Prod.snd).card ≤ 1 := by
        intro i α hα
        obtain ⟨q, j, rfl⟩ := hℋ.2 i α hα
        have hsub1 : (colAssign q j).dom.image Prod.snd ⊆ {j} := by
          intro j' hj'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj'
          exact Finset.mem_singleton.2 ((mem_dom_colAssign q j x).1 hx)
        exact (Finset.card_le_card hsub1).trans (by simp)
      calc
        usedCols.card
          ≤ (Finset.univ.biUnion fun i : Fin r =>
              (ℋ.blocks i).assigns.biUnion fun α => α.dom.image Prod.snd).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i : Fin r, ((ℋ.blocks i).assigns.biUnion fun α => α.dom.image Prod.snd).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i : Fin r, ∑ α ∈ (ℋ.blocks i).assigns, (α.dom.image Prod.snd).card :=
            Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
        _ ≤ ∑ i : Fin r, ∑ _ ∈ (ℋ.blocks i).assigns, 1 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α hα => hcard_le i α hα
        _ = ∑ i : Fin r, pyramidSize i.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [hℋ.1 i]
        _ = totalPyramid r := by
            rw [totalPyramid, ← Fin.sum_univ_eq_sum_range]
    let freeCols : Finset (Fin n) := Finset.univ \ usedCols
    have hfree_card : pyramidSize r ≤ freeCols.card := by
      have hcard : freeCols.card = n - usedCols.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hpyr_le : totalPyramid (r + 1) ≤ totalPyramid (k + 1) :=
        totalPyramid_mono (Nat.add_le_add_right hr 1)
      rw [totalPyramid_succ] at hpyr_le
      omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hfree_card
    have hBne : (J.image fun j => colAssign p j).Nonempty :=
      (Finset.card_pos.1 ((one_le_pyramidSize r).trans_eq hJcard.symm)).image _
    let B : FlippableBlock (Fin m × Fin n) :=
      { assigns := J.image fun j => colAssign p j
        nonempty := hBne
        pairwise_disjoint := by
          intro α hα β hβ hne
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hα)
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hβ)
          have hjne : j₁ ≠ j₂ := fun h => hne (h ▸ rfl)
          exact disjoint_colAssign_of_ne hjne }
    have hBcard : B.assigns.card = pyramidSize r := by
      rw [Finset.card_image_of_injective J (colAssign_injective_hole p), hJcard]
    have hBdisj : Disjoint B.vars ℋ.vars := by
      refine Finset.disjoint_left.2 fun x hxB hxℋ => ?_
      obtain ⟨α, hα, hxα⟩ := Finset.mem_biUnion.1 hxB
      obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.1 hα
      have hxj : x.2 = j := (mem_dom_colAssign p j x).1 hxα
      have hjused : j ∈ usedCols := Finset.mem_image.2 ⟨x, hxℋ, hxj⟩
      exact (Finset.mem_sdiff.1 (hJsub hjJ)).2 hjused
    refine ⟨r + 1, ℋ.snoc B hBdisj, le_rfl, ⟨ℋ.snoc_isExactPyramid hℋ.1 hBcard, fun i α hα => ?_⟩,
      ℋ.snoc_refines B hBdisj, ℋ.snoc_satisfiesClause B hBdisj fun α hα => ?_⟩
    · refine Fin.lastCases (fun hα' => ?_) (fun i' hα' => ?_) i hα
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (by simpa [ProductFamily.snoc, B] using hα')
        exact ⟨p, j, rfl⟩
      · exact hℋ.2 i' α (by simpa [ProductFamily.snoc] using hα')
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hα
      exact colAssign_satisfies_pigeonClause p j

/-- **Unconditional semantic PCR monomial-space lower bound for `PHP^m_n`**: over any nontrivial
commutative ring `R` (in particular any field `K`), whenever `totalPyramid (k + 1) ≤ n`,
`CNF.pigeonhole m n` has no semantic PCR refutation in monomial space `k`. -/
theorem pigeonhole_not_refutableInMonomialSpace {R : Type*} [CommRing R] [Nontrivial R]
    {m n k : ℕ} (hn : totalPyramid (k + 1) ≤ n) :
    ¬ RefutableInMonomialSpace R (CNF.pigeonhole m n) k := fun h =>
  (phpWinningStrategy m n k hn).not_refutableInMonomialSpaceOn
    (refutableInMonomialSpaceOn_phpPigeonClauses h)

/-- Every semantic PCR refutation of `PHP^m_n` over a nontrivial commutative ring `R` requires
monomial space at least `k + 1` whenever `totalPyramid (k + 1) ≤ n`. -/
theorem pigeonhole_monomialSpace_lb {R : Type*} [CommRing R] [Nontrivial R]
    {m n k s : ℕ} (hn : totalPyramid (k + 1) ≤ n)
    (h : RefutableInMonomialSpace R (CNF.pigeonhole m n) s) : k + 1 ≤ s :=
  (phpWinningStrategy m n k hn).lt_of_refutableInMonomialSpaceOn
    (refutableInMonomialSpaceOn_phpPigeonClauses h)

/-- Every syntactic PCR refutation of `PHP^m_n` over a nontrivial commutative ring `R` requires
monomial space at least `k + 1` whenever `totalPyramid (k + 1) ≤ n`. -/
theorem pigeonhole_syntacticMonomialSpace_lb {R : Type*} [CommRing R] [Nontrivial R]
    {m n k s : ℕ} (hn : totalPyramid (k + 1) ≤ n)
    (h : SyntacticRefutableInMonomialSpace R (CNF.pigeonhole m n) s) : k + 1 ≤ s :=
  pigeonhole_monomialSpace_lb hn h.toSemantic

/-- **Semantic PCR monomial-space upper bound for `PHP^m_n`**: for `n < m`, `PHP^m_n` is
refutable in semantic PCR monomial space `n + 2` over every commutative semiring `R`. -/
theorem pigeonhole_refutableInMonomialSpace {R : Type*} [CommSemiring R]
    {m n : ℕ} (h : n < m) :
    RefutableInMonomialSpace R (CNF.pigeonhole m n) (n + 2) :=
  refutableInMonomialSpace_of_resolution_space (CNF.refutableInSpace_pigeonhole h)

/-- **Unbounded PCR monomial-space lower bounds (non-vacuity)**: over any nontrivial commutative
ring `R` (in particular any field `K`), for every `k : ℕ`, there exist `m n : ℕ` (`n < m`) such
that `CNF.pigeonhole m n` is unsatisfiable, refutable in semantic PCR monomial space `n + 2`,
and requires semantic PCR monomial space strictly greater than `k`. -/
theorem exists_pigeonhole_monomialSpace_gt (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    ∃ m n : ℕ, n < m ∧ ¬ (CNF.pigeonhole m n).Satisfiable ∧
      RefutableInMonomialSpace R (CNF.pigeonhole m n) (n + 2) ∧
      ∀ s, RefutableInMonomialSpace R (CNF.pigeonhole m n) s → k < s := by
  let n := totalPyramid (k + 1)
  refine ⟨n + 1, n, Nat.lt_succ_self n, CNF.not_satisfiable_pigeonhole (Nat.lt_succ_self n),
    pigeonhole_refutableInMonomialSpace (Nat.lt_succ_self n), fun s hs => ?_⟩
  exact pigeonhole_monomialSpace_lb le_rfl hs

/-- Concrete non-vacuity instance: `PHP^10_9` is unsatisfiable, refutable in semantic PCR
monomial space `11`, and requires monomial space at least `4` over every nontrivial commutative
ring `R` (in particular over every field `K`). -/
theorem pigeonhole_10_9_monomialSpace_bounds (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (CNF.pigeonhole 10 9).Satisfiable ∧
    RefutableInMonomialSpace R (CNF.pigeonhole 10 9) 11 ∧
    ∀ s, RefutableInMonomialSpace R (CNF.pigeonhole 10 9) s → 4 ≤ s := by
  have h9 : totalPyramid 4 ≤ 9 := by decide
  exact ⟨CNF.not_satisfiable_pigeonhole (by decide),
    pigeonhole_refutableInMonomialSpace (by decide),
    fun s hs => pigeonhole_monomialSpace_lb h9 hs⟩

/-- Concrete non-vacuity instance: `completeCubeCNF 9` is unsatisfiable, refutable in semantic
PCR monomial space `11`, and requires monomial space at least `4` over every nontrivial
commutative ring `R`. -/
theorem completeCubeCNF_9_monomialSpace_bounds (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (completeCubeCNF 9).Satisfiable ∧
    RefutableInMonomialSpace R (completeCubeCNF 9) 11 ∧
    ∀ s, RefutableInMonomialSpace R (completeCubeCNF 9) s → 4 ≤ s := by
  have h9 : totalPyramid 4 ≤ 9 := by decide
  exact ⟨not_satisfiable_completeCubeCNF 9,
    refutableInMonomialSpace_completeCubeCNF 9,
    fun s hs => completeCubeCNF_monomialSpace_lb h9 hs⟩

end Pigeonhole

end ConcreteFamilies

end Cslib.Logic.PL.PCR
