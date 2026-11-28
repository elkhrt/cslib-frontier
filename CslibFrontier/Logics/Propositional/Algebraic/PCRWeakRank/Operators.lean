/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Algebraic lower-bound operators and the matching cochain complex

This module formalizes general linear-algebraic lower-bound operators for Nullstellensatz and
Polynomial Calculus—reduction (`R`-operator) maps, pseudo-expectation functionals and families,
and binomial / monomial-projection operators—together with the matching cochain complex that
yields degree lower bounds for weak pigeonhole and weak rank systems over arbitrary rings and
fields.

## Main definitions

* `Cslib.Logic.PL.PC.monomialOp`: the `R`-linear operator on `MvPolynomial V R` determined by
  its values on monomials.
* `Cslib.Logic.PL.Algebraic.IsMatching`, `Cslib.Logic.PL.Algebraic.matchDom`,
  `Cslib.Logic.PL.Algebraic.matchRan`: partial matchings on pairs `ι × κ` with their pigeon
  domains and hole ranges.
* `Cslib.Logic.PL.Algebraic.MatchVec`, `Cslib.Logic.PL.Algebraic.pigeonVec`,
  `Cslib.Logic.PL.Algebraic.matchingIdeal`: the free module on partial matchings and the degree-`d`
  pigeon-axiom submodule.
* `Cslib.Logic.PL.Algebraic.matchingProj`, `Cslib.Logic.PL.Algebraic.mulMatch`: the monomial
  projection onto partial matchings and its variable-multiplication action.

## Main results

* `Cslib.Logic.PL.NS.not_refutableInDegree_of_pseudoExpectation`: degree lower bounds for
  Nullstellensatz from a single pseudo-expectation functional.
* `Cslib.Logic.PL.PC.not_refutableInDegree_of_reductionOperator`,
  `Cslib.Logic.PL.PC.not_refutableInDegree_of_projection`,
  `Cslib.Logic.PL.PC.not_refutableInDegree_of_pseudoExpectationFamily`,
  `Cslib.Logic.PL.PC.not_refutableInDegree_of_monomialOp`: general PC lower-bound operators.
* `Cslib.Logic.PL.Algebraic.cocycle_mem_coboundarySubmodule`: exactness of the matching cochain
  complex over any commutative ring whenever `2 * #P ≤ #H + 1`.
* `Cslib.Logic.PL.Algebraic.mem_matchingIdeal_of_card_le`,
  `Cslib.Logic.PL.Algebraic.single_empty_notMem_matchingIdeal`,
  `Cslib.Logic.PL.Algebraic.mulMatch_mem_matchingIdeal_of_lt`,
  `Cslib.Logic.PL.Algebraic.mulMatch_mem_matchingIdeal_of_support_le`: degree-drop, non-emptiness,
  and variable-multiplication closure of the matching ideal.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset

/-! ### General pseudo-expectation, reduction, and binomial lower-bound operators -/

namespace NS

variable {V R : Type*} [CommRing R]

/-- **Nullstellensatz pseudo-expectation lower bound**: an `R`-linear functional `E` with
`E 1 ≠ 0` that vanishes on every degree-`≤ d` monomial multiple `monomial m 1 * f` of an input
`f ∈ F` certifies that `F` has no Nullstellensatz refutation of degree at most `d`. -/
theorem not_refutableInDegree_of_pseudoExpectation {F : List (MvPolynomial V R)} {d : ℕ}
    (E : MvPolynomial V R →ₗ[R] R) (h1 : E 1 ≠ 0)
    (hF : ∀ f ∈ F, ∀ m : V →₀ ℕ, f.totalDegree + m.degree ≤ d → E (monomial m 1 * f) = 0) :
    ¬ NS.RefutableInDegree F d := by
  rintro ⟨P, hP, hdeg⟩
  apply h1
  rw [← hP, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hterm : F.get i * P i = ∑ m ∈ (P i).support, (P i).coeff m • (monomial m 1 * F.get i) := by
    conv_lhs => rw [(P i).as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one, mul_comm]
  rw [hterm, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [map_smul]
  have hmdeg : (F.get i).totalDegree + m.degree ≤ d :=
    (Finset.le_sup_of_le (Finset.mem_univ i)
      (Finset.le_sup (f := fun s => (F.get i).totalDegree + s.degree) hm)).trans hdeg
  rw [hF _ (List.get_mem F i) m hmdeg, smul_zero]

end NS

namespace PC

variable {V R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- **Projection lower-bound operator for Polynomial Calculus**: if a linear map `π` into a module
`W` sends all degree-`≤ d` inputs into a submodule `I`, respects multiplication by a variable up
to degree `d`, and satisfies `π 1 ∉ I`, then `F` has no PC refutation of degree at most `d`. -/
theorem not_refutableInDegree_of_projection {F : List (MvPolynomial V R)} {d : ℕ}
    (π : MvPolynomial V R →ₗ[R] W) (I : Submodule R W) (h1 : π 1 ∉ I)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d → π f ∈ I)
    (hX : ∀ v p, π p ∈ I → (X v * p).totalDegree ≤ d → π (X v * p) ∈ I) :
    ¬ PC.RefutableInDegree F d := by
  rintro ⟨ls, hls, h1mem, hdeg⟩
  exact h1 (hls.mem_of_degree_le hdeg (I.comap π) hF hX 1 h1mem)

/-- **Reduction (`R`-operator) lower bound for Polynomial Calculus**: a linear endomorphism `L`
satisfying `L 1 ≠ 0`, `L f = 0` on inputs of degree at most `d`, and `L (X v * p) = L (X v * L p)`
whenever `(X v * p).totalDegree ≤ d` rules out PC refutations of degree at most `d`. -/
theorem not_refutableInDegree_of_reductionOperator {F : List (MvPolynomial V R)} {d : ℕ}
    (L : MvPolynomial V R →ₗ[R] MvPolynomial V R) (h1 : L 1 ≠ 0)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d → L f = 0)
    (hX : ∀ v p, (X v * p).totalDegree ≤ d → L (X v * p) = L (X v * L p)) :
    ¬ PC.RefutableInDegree F d :=
  not_refutableInDegree_of_projection L ⊥ h1 hF fun v p hp hdeg => by
    change L (X v * p) = 0
    rw [hX v p hdeg, (show L p = 0 from hp), mul_zero, map_zero]

/-- **Pseudo-expectation family lower bound for Polynomial Calculus**: a family of linear
functionals whose joint kernel contains all degree-`≤ d` inputs, is closed under variable
multiplication up to degree `d`, and does not contain `1`, rules out degree-`≤ d` PC
refutations. -/
theorem not_refutableInDegree_of_pseudoExpectationFamily {α : Type*}
    {F : List (MvPolynomial V R)} {d : ℕ}
    (E : α → (MvPolynomial V R →ₗ[R] R)) (h1 : ∃ a, E a 1 ≠ 0)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d → ∀ a, E a f = 0)
    (hX : ∀ v p, (∀ a, E a p = 0) → (X v * p).totalDegree ≤ d → ∀ a, E a (X v * p) = 0) :
    ¬ PC.RefutableInDegree F d := by
  let π : MvPolynomial V R →ₗ[R] (α → R) := LinearMap.pi E
  refine not_refutableInDegree_of_projection π ⊥ ?_ ?_ ?_
  · intro h0
    obtain ⟨a, ha⟩ := h1
    exact ha (congrFun h0 a)
  · intro f hf hdeg
    exact funext fun a => hF f hf hdeg a
  · intro v p hp hdeg
    exact funext fun a => hX v p (fun b => congrFun hp b) hdeg a

variable (R) in
/-- The `R`-linear operator on `MvPolynomial V R` determined by its action `φ` on monomials. -/
@[expose] noncomputable def monomialOp (φ : (V →₀ ℕ) → W) : MvPolynomial V R →ₗ[R] W :=
  (basisMonomials V R).constr R φ

theorem monomialOp_monomial (φ : (V →₀ ℕ) → W) (m : V →₀ ℕ) (a : R) :
    monomialOp R φ (monomial m a) = a • φ m := by
  have h : monomial m a = a • basisMonomials V R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, monomialOp, Module.Basis.constr_basis]

@[simp] theorem monomialOp_one (φ : (V →₀ ℕ) → W) : monomialOp R φ 1 = φ 0 := by
  rw [← C_1, C_apply, monomialOp_monomial, one_smul]

/-- Action of a monomial operator on a binomial `C a * monomial m₁ 1 - C b * monomial m₂ 1`. -/
theorem monomialOp_binomial (φ : (V →₀ ℕ) → W) (a b : R) (m₁ m₂ : V →₀ ℕ) :
    monomialOp R φ (C a * monomial m₁ 1 - C b * monomial m₂ 1) = a • φ m₁ - b • φ m₂ := by
  rw [map_sub, C_mul_monomial, C_mul_monomial, mul_one, mul_one,
    monomialOp_monomial, monomialOp_monomial]

/-- **Binomial / monomial-operator lower bound for Polynomial Calculus**: specialization of the
projection lower bound to an operator specified directly on monomials. -/
theorem not_refutableInDegree_of_monomialOp {F : List (MvPolynomial V R)} {d : ℕ}
    (φ : (V →₀ ℕ) → W) (I : Submodule R W) (h1 : φ 0 ∉ I)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d → monomialOp R φ f ∈ I)
    (hX : ∀ v p, monomialOp R φ p ∈ I → (X v * p).totalDegree ≤ d →
      monomialOp R φ (X v * p) ∈ I) :
    ¬ PC.RefutableInDegree F d :=
  not_refutableInDegree_of_projection (monomialOp R φ) I (by simpa using h1) hF hX

end PC

/-! ### Partial matchings and the matching cochain complex -/

namespace Algebraic

section Matchings

variable {ι κ : Type*}

/-- A finite set `S` of pigeon–hole pairs is a **partial matching** if each pigeon appears at
most once and each hole appears at most once. -/
@[expose] def IsMatching (S : Finset (ι × κ)) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1)

instance [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) : Decidable (IsMatching S) :=
  inferInstanceAs (Decidable ((∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1)))

/-- The set of matched pigeons of `S`. -/
@[expose] def matchDom [DecidableEq ι] (S : Finset (ι × κ)) : Finset ι :=
  S.image Prod.fst

/-- The set of matched holes of `S`. -/
@[expose] def matchRan [DecidableEq κ] (S : Finset (ι × κ)) : Finset κ :=
  S.image Prod.snd

theorem isMatching_empty : IsMatching (∅ : Finset (ι × κ)) := by
  simp [IsMatching]

theorem IsMatching.subset {S T : Finset (ι × κ)} (hT : IsMatching T) (hST : S ⊆ T) :
    IsMatching S :=
  ⟨fun p hp q hq => hT.1 p (hST hp) q (hST hq),
   fun p hp q hq => hT.2 p (hST hp) q (hST hq)⟩

theorem mem_matchDom [DecidableEq ι] {S : Finset (ι × κ)} {a : ι} :
    a ∈ matchDom S ↔ ∃ j, (a, j) ∈ S := by
  simp only [matchDom, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a', j, h, hEq⟩ => ⟨j, hEq ▸ h⟩, fun ⟨j, h⟩ => ⟨a, j, h, rfl⟩⟩

theorem mem_matchRan [DecidableEq κ] {S : Finset (ι × κ)} {j : κ} :
    j ∈ matchRan S ↔ ∃ a, (a, j) ∈ S := by
  simp only [matchRan, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, j', h, hEq⟩ => ⟨a, hEq ▸ h⟩, fun ⟨a, h⟩ => ⟨a, j, h, rfl⟩⟩

@[simp] theorem matchDom_empty [DecidableEq ι] : matchDom (∅ : Finset (ι × κ)) = ∅ := rfl

@[simp] theorem matchRan_empty [DecidableEq κ] : matchRan (∅ : Finset (ι × κ)) = ∅ := rfl

@[simp] theorem matchDom_insert [DecidableEq ι] [DecidableEq κ] (p : ι × κ) (S : Finset (ι × κ)) :
    matchDom (insert p S) = insert p.1 (matchDom S) :=
  Finset.image_insert _ _ _

@[simp] theorem matchRan_insert [DecidableEq ι] [DecidableEq κ] (p : ι × κ) (S : Finset (ι × κ)) :
    matchRan (insert p S) = insert p.2 (matchRan S) :=
  Finset.image_insert _ _ _

theorem IsMatching.card_matchDom [DecidableEq ι] {S : Finset (ι × κ)} (hS : IsMatching S) :
    (matchDom S).card = S.card :=
  Finset.card_image_of_injOn fun p hp q hq hEq => Prod.ext hEq (hS.1 p hp q hq hEq)

theorem IsMatching.card_matchRan [DecidableEq κ] {S : Finset (ι × κ)} (hS : IsMatching S) :
    (matchRan S).card = S.card :=
  Finset.card_image_of_injOn fun p hp q hq hEq => Prod.ext (hS.2 p hp q hq hEq) hEq

theorem IsMatching.insert_of_notMem [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    (hS : IsMatching S) {a : ι} {j : κ} (ha : a ∉ matchDom S) (hj : j ∉ matchRan S) :
    IsMatching (insert (a, j) S) := by
  constructor
  · intro p hp q hq h1
    rcases Finset.mem_insert.1 hp with rfl | hp' <;> rcases Finset.mem_insert.1 hq with rfl | hq'
    · rfl
    · have h1' : a = q.1 := h1
      exact absurd (mem_matchDom.2 ⟨q.2, h1' ▸ hq'⟩) ha
    · have h1' : a = p.1 := h1.symm
      exact absurd (mem_matchDom.2 ⟨p.2, h1' ▸ hp'⟩) ha
    · exact hS.1 p hp' q hq' h1
  · intro p hp q hq h2
    rcases Finset.mem_insert.1 hp with rfl | hp' <;> rcases Finset.mem_insert.1 hq with rfl | hq'
    · rfl
    · have h2' : j = q.2 := h2
      exact absurd (mem_matchRan.2 ⟨q.1, h2' ▸ hq'⟩) hj
    · have h2' : j = p.2 := h2.symm
      exact absurd (mem_matchRan.2 ⟨p.1, h2' ▸ hp'⟩) hj
    · exact hS.2 p hp' q hq' h2

theorem IsMatching.not_mem_of_notMem_matchDom [DecidableEq ι] {S : Finset (ι × κ)} {a : ι}
    {j : κ} (ha : a ∉ matchDom S) : (a, j) ∉ S :=
  fun h => ha (mem_matchDom.2 ⟨j, h⟩)

theorem IsMatching.filter_fst_ne_eq_erase [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    (hS : IsMatching S) {a : ι} {j : κ} (hmem : (a, j) ∈ S) :
    S.filter (·.1 ≠ a) = S.erase (a, j) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hxy, hxa⟩
    exact ⟨fun ⟨hx, _⟩ => hxa hx, hxy⟩
  · rintro ⟨hne, hxy⟩
    refine ⟨hxy, fun hx => hne ⟨hx, ?_⟩⟩
    exact hS.1 (x, y) hxy (a, j) hmem hx

theorem IsMatching.matchDom_erase [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    (hS : IsMatching S) {a : ι} {j : κ} (hmem : (a, j) ∈ S) :
    matchDom (S.erase (a, j)) = (matchDom S).erase a := by
  ext x
  simp only [mem_matchDom, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨y, hne, hxy⟩
    exact ⟨fun hx => hne (Prod.ext hx (hS.1 (x, y) hxy (a, j) hmem hx)), y, hxy⟩
  · rintro ⟨hxa, y, hxy⟩
    exact ⟨y, fun hEq => hxa (Prod.mk.inj hEq).1, hxy⟩

theorem IsMatching.matchRan_erase [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    (hS : IsMatching S) {a : ι} {j : κ} (hmem : (a, j) ∈ S) :
    matchRan (S.erase (a, j)) = (matchRan S).erase j := by
  ext y
  simp only [mem_matchRan, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨x, hne, hxy⟩
    exact ⟨fun hy => hne (Prod.ext (hS.2 (x, y) hxy (a, j) hmem hy) hy), x, hxy⟩
  · rintro ⟨hyj, x, hxy⟩
    exact ⟨x, fun hEq => hyj (Prod.mk.inj hEq).2, hxy⟩

theorem IsMatching.matchDom_filter_fst_ne [DecidableEq ι] {S : Finset (ι × κ)} (a : ι) :
    matchDom (S.filter (·.1 ≠ a)) = (matchDom S).erase a := by
  ext x
  simp only [mem_matchDom, Finset.mem_filter, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨j, hj, hxa⟩ => ⟨hxa, j, hj⟩, fun ⟨hxa, j, hj⟩ => ⟨j, hj, hxa⟩⟩

theorem IsMatching.filter_fst_ne_insert_same [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    {a : ι} {j : κ} (ha : a ∉ matchDom S) :
    (insert (a, j) S).filter (·.1 ≠ a) = S := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq, ne_eq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩ | hxy, hxa⟩
    · exact absurd rfl hxa
    · exact hxy
  · intro hxy
    exact ⟨Or.inr hxy, fun hx => ha (mem_matchDom.2 ⟨y, hx ▸ hxy⟩)⟩

theorem IsMatching.filter_fst_ne_insert_of_ne [DecidableEq ι] [DecidableEq κ] {S : Finset (ι × κ)}
    {a b : ι} (hab : a ≠ b) (j : κ) :
    (insert (a, j) S).filter (·.1 ≠ b) = insert (a, j) (S.filter (·.1 ≠ b)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq, ne_eq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩ | hxy, hxb⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hxy, hxb⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hxy, hxb⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact ⟨Or.inr hxy, hxb⟩

/-- `S` is a matching with pigeon domain exactly `P` and hole range contained in `H`. -/
@[expose] def IsMatchOn [DecidableEq ι] [DecidableEq κ] (P : Finset ι) (H : Finset κ)
    (S : Finset (ι × κ)) : Prop :=
  IsMatching S ∧ matchDom S = P ∧ matchRan S ⊆ H

instance [DecidableEq ι] [DecidableEq κ] (P : Finset ι) (H : Finset κ) (S : Finset (ι × κ)) :
    Decidable (IsMatchOn P H S) :=
  inferInstanceAs (Decidable (IsMatching S ∧ matchDom S = P ∧ matchRan S ⊆ H))

theorem IsMatchOn.subset_product [DecidableEq ι] [DecidableEq κ] {P : Finset ι} {H : Finset κ}
    {S : Finset (ι × κ)} (h : IsMatchOn P H S) : S ⊆ P ×ˢ H := by
  intro ⟨x, y⟩ hxy
  exact Finset.mem_product.2
    ⟨h.2.1 ▸ mem_matchDom.2 ⟨y, hxy⟩, h.2.2 (mem_matchRan.2 ⟨x, hxy⟩)⟩

theorem IsMatchOn.card_eq [DecidableEq ι] [DecidableEq κ] {P : Finset ι} {H : Finset κ}
    {S : Finset (ι × κ)} (h : IsMatchOn P H S) : S.card = P.card := by
  rw [← h.1.card_matchDom, h.2.1]

theorem IsMatchOn.filter_fst_ne [DecidableEq ι] [DecidableEq κ] {P : Finset ι} {H : Finset κ}
    {S : Finset (ι × κ)} (h : IsMatchOn P H S) (a : ι) :
    IsMatchOn (P.erase a) H (S.filter (·.1 ≠ a)) :=
  ⟨h.1.subset (Finset.filter_subset _ _), by rw [IsMatching.matchDom_filter_fst_ne, h.2.1],
   fun j hj => h.2.2 (Finset.image_subset_image (Finset.filter_subset _ _) hj)⟩

theorem IsMatchOn.erase [DecidableEq ι] [DecidableEq κ] {P : Finset ι} {H : Finset κ}
    {S : Finset (ι × κ)} (h : IsMatchOn P H S) {a : ι} {j : κ} (hmem : (a, j) ∈ S) :
    IsMatchOn (P.erase a) (H.erase j) (S.erase (a, j)) := by
  refine ⟨h.1.subset (Finset.erase_subset _ _), ?_, ?_⟩
  · rw [h.1.matchDom_erase hmem, h.2.1]
  · rw [h.1.matchRan_erase hmem]
    exact Finset.erase_subset_erase j h.2.2

theorem IsMatchOn.insert [DecidableEq ι] [DecidableEq κ] {P : Finset ι} {H : Finset κ}
    {S : Finset (ι × κ)} {a : ι} {j : κ} (ha : a ∉ P) (hj : j ∈ H) (hjn : j ∉ matchRan S)
    (h : IsMatchOn P H S) :
    IsMatchOn (insert a P) H (insert (a, j) S) := by
  refine ⟨h.1.insert_of_notMem (h.2.1 ▸ ha) hjn, ?_, ?_⟩
  · rw [matchDom_insert, h.2.1]
  · rw [matchRan_insert]
    exact Finset.insert_subset_iff.2 ⟨hj, h.2.2⟩

end Matchings

/-! ### Exactness of the matching cochain complex -/

section CochainComplex

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- A cochain assigns a ring scalar to each pair `(S, a)` of a matching `S` and an omitted pigeon
`a`. -/
abbrev Cochain (R ι κ : Type*) := Finset (ι × κ) → ι → R

/-- `c` is supported on pairs `(S, a)` with `a ∈ P` and `IsMatchOn (P.erase a) H S`. -/
def IsSupportedOn (P : Finset ι) (H : Finset κ) (c : Cochain R ι κ) : Prop :=
  ∀ S a, c S a ≠ 0 → a ∈ P ∧ IsMatchOn (P.erase a) H S

/-- `c` is a matching cocycle on `(P, H)` if its sum over the `#P` deletions of every matching `T`
on `(P, H)` vanishes. -/
def IsCocycle (P : Finset ι) (H : Finset κ) (c : Cochain R ι κ) : Prop :=
  ∀ T, IsMatchOn P H T → ∑ a ∈ P, c (T.filter (·.1 ≠ a)) a = 0

/-- Elementary matching coboundary supported on extensions of `U` by `a` or `b` using holes in
`H \ matchRan U`. -/
noncomputable def elemCoboundary (H : Finset κ) (U : Finset (ι × κ)) (a b : ι) : Cochain R ι κ :=
  open scoped Classical in
  fun S x =>
    if x = a ∧ ∃ j ∈ H \ matchRan U, S = insert (b, j) U then (1 : R)
    else if x = b ∧ ∃ j ∈ H \ matchRan U, S = insert (a, j) U then (-1 : R)
    else 0

/-- The `R`-submodule of matching coboundaries on `(P, H)`. -/
noncomputable def coboundarySubmodule (R : Type*) [CommRing R] (P : Finset ι) (H : Finset κ) :
    Submodule R (Cochain R ι κ) :=
  Submodule.span R
    { f | ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∃ U, IsMatchOn ((P.erase a).erase b) H U ∧
        f = elemCoboundary H U a b }

private theorem elemCoboundary_supported {P : Finset ι} {H : Finset κ} {a b : ι}
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) {U : Finset (ι × κ)}
    (hU : IsMatchOn ((P.erase a).erase b) H U) :
    IsSupportedOn P H (elemCoboundary (R := R) H U a b) := by
  classical
  intro S x hx
  unfold elemCoboundary at hx
  split_ifs at hx with h1 h2
  · obtain ⟨rfl, j, hj, rfl⟩ := h1
    obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
    have hbnot : b ∉ (P.erase x).erase b := Finset.notMem_erase _ _
    have hins := hU.insert hbnot hjH hjn
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)] at hins
    exact ⟨ha, hins⟩
  · obtain ⟨rfl, j, hj, rfl⟩ := h2
    obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
    have hcomm : (P.erase a).erase x = (P.erase x).erase a := Finset.erase_right_comm
    have hanot : a ∉ (P.erase x).erase a := Finset.notMem_erase _ _
    have hins := (hcomm ▸ hU).insert hanot hjH hjn
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab, ha⟩)] at hins
    exact ⟨hb, hins⟩
  · exact absurd rfl hx

private theorem elemCoboundary_cocycle {P : Finset ι} {H : Finset κ} {a b : ι}
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) {U : Finset (ι × κ)}
    (hU : IsMatchOn ((P.erase a).erase b) H U) :
    IsCocycle P H (elemCoboundary (R := R) H U a b) := by
  classical
  intro T hT
  have hzero : ∀ x ∈ P, x ≠ a → x ≠ b →
      elemCoboundary (R := R) H U a b (T.filter (·.1 ≠ x)) x = 0 := fun x _ hxa hxb => by
    simp [elemCoboundary, hxa, hxb]
  have hsub : ({a, b} : Finset ι) ⊆ P :=
    Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
  rw [← Finset.sum_subset hsub (fun x hx hxnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact hzero x hx hxnot.1 hxnot.2)]
  rw [Finset.sum_pair hab]
  have hiffA : (∃ j ∈ H \ matchRan U, T.filter (·.1 ≠ a) = insert (b, j) U) ↔
      (T.filter (·.1 ≠ a)).filter (·.1 ≠ b) = U := by
    constructor
    · rintro ⟨j, _, hEq⟩
      rw [hEq, IsMatching.filter_fst_ne_insert_same]
      rw [hU.2.1]
      exact Finset.notMem_erase _ _
    · intro hEq
      have hTa := hT.filter_fst_ne a
      have hbdom : b ∈ matchDom (T.filter (·.1 ≠ a)) := by
        rw [hTa.2.1]; exact Finset.mem_erase.2 ⟨hab.symm, hb⟩
      obtain ⟨j, hjmem⟩ := mem_matchDom.1 hbdom
      have hUeq : (T.filter (·.1 ≠ a)).erase (b, j) = U := by
        rw [← hTa.1.filter_fst_ne_eq_erase hjmem, hEq]
      have hTaeq : T.filter (·.1 ≠ a) = insert (b, j) U := by
        rw [← hUeq, Finset.insert_erase hjmem]
      have hjH : j ∈ H := hTa.2.2 (mem_matchRan.2 ⟨b, hjmem⟩)
      have hjn : j ∉ matchRan U := by
        rw [← hUeq, hTa.1.matchRan_erase hjmem]
        exact Finset.notMem_erase _ _
      exact ⟨j, Finset.mem_sdiff.2 ⟨hjH, hjn⟩, hTaeq⟩
  have hiffB : (∃ j ∈ H \ matchRan U, T.filter (·.1 ≠ b) = insert (a, j) U) ↔
      (T.filter (·.1 ≠ b)).filter (·.1 ≠ a) = U := by
    constructor
    · rintro ⟨j, _, hEq⟩
      rw [hEq, IsMatching.filter_fst_ne_insert_same]
      rw [hU.2.1, Finset.erase_right_comm]
      exact Finset.notMem_erase _ _
    · intro hEq
      have hTb := hT.filter_fst_ne b
      have hadom : a ∈ matchDom (T.filter (·.1 ≠ b)) := by
        rw [hTb.2.1]; exact Finset.mem_erase.2 ⟨hab, ha⟩
      obtain ⟨j, hjmem⟩ := mem_matchDom.1 hadom
      have hUeq : (T.filter (·.1 ≠ b)).erase (a, j) = U := by
        rw [← hTb.1.filter_fst_ne_eq_erase hjmem, hEq]
      have hTbeq : T.filter (·.1 ≠ b) = insert (a, j) U := by
        rw [← hUeq, Finset.insert_erase hjmem]
      have hjH : j ∈ H := hTb.2.2 (mem_matchRan.2 ⟨a, hjmem⟩)
      have hjn : j ∉ matchRan U := by
        rw [← hUeq, hTb.1.matchRan_erase hjmem]
        exact Finset.notMem_erase _ _
      exact ⟨j, Finset.mem_sdiff.2 ⟨hjH, hjn⟩, hTbeq⟩
  have hcomm : (T.filter (·.1 ≠ a)).filter (·.1 ≠ b) = (T.filter (·.1 ≠ b)).filter (·.1 ≠ a) := by
    ext p; simp only [Finset.mem_filter]; tauto
  unfold elemCoboundary
  simp only [true_and, hab, hab.symm, false_and, ↓reduceIte, hiffA, hiffB, hcomm]
  split_ifs <;> ring

private theorem isSupportedOn_of_mem_coboundarySubmodule {P : Finset ι} {H : Finset κ}
    {f : Cochain R ι κ} (hf : f ∈ coboundarySubmodule R P H) : IsSupportedOn P H f := by
  refine Submodule.span_induction (p := fun g _ => IsSupportedOn P H g) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, ha, b, hb, hab, U, hU, rfl⟩
    exact elemCoboundary_supported ha hb hab hU
  · intro _ _ h; exact absurd rfl h
  · intro f g _ _ hf hg S x hx
    by_cases hfx : f S x = 0
    · exact hg S x (by simpa [hfx] using hx)
    · exact hf S x hfx
  · intro r f _ hf S x hx
    exact hf S x fun h0 => hx (by simp [h0])

private theorem isCocycle_of_mem_coboundarySubmodule {P : Finset ι} {H : Finset κ}
    {f : Cochain R ι κ} (hf : f ∈ coboundarySubmodule R P H) : IsCocycle P H f := by
  refine Submodule.span_induction (p := fun g _ => IsCocycle P H g) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, ha, b, hb, hab, U, hU, rfl⟩
    exact elemCoboundary_cocycle ha hb hab hU
  · intro _ _; simp
  · intro f g _ _ hf hg T hT
    simp only [Pi.add_apply, Finset.sum_add_distrib, hf T hT, hg T hT, add_zero]
  · intro r f _ hf T hT
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf T hT, mul_zero]

private theorem isSupportedOn_sub {P : Finset ι} {H : Finset κ} {f g : Cochain R ι κ}
    (hf : IsSupportedOn P H f) (hg : IsSupportedOn P H g) : IsSupportedOn P H (f - g) := by
  intro S x hx
  by_cases hfx : f S x = 0
  · exact hg S x (by intro hgx; apply hx; simp [hfx, hgx])
  · exact hf S x hfx

private theorem isCocycle_sub {P : Finset ι} {H : Finset κ} {f g : Cochain R ι κ}
    (hf : IsCocycle P H f) (hg : IsCocycle P H g) : IsCocycle P H (f - g) := by
  intro T hT
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf T hT, hg T hT, sub_self]

/-- **Exactness of the matching cochain complex**: over any commutative ring `R`, whenever
`2 * P.card ≤ H.card + 1`, every matching cocycle supported on `(P, H)` lies in the coboundary
submodule. -/
theorem cocycle_mem_coboundarySubmodule :
    ∀ (d : ℕ) (P : Finset ι) (H : Finset κ) (c : Cochain R ι κ),
      P.card = d → 2 * d ≤ H.card + 1 →
      IsSupportedOn P H c → IsCocycle P H c → c ∈ coboundarySubmodule R P H := by
  classical
  intro d
  induction d with
  | zero =>
    intro P H c hP _ hsupp _
    have hP0 : P = ∅ := Finset.card_eq_zero.1 hP
    have hc0 : c = 0 := by
      ext S a
      by_contra hne
      have := (hsupp S a hne).1
      simp [hP0] at this
    rw [hc0]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro P H c hP hdH hsupp hcoc
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · -- Base case `P.card = 1`, `H.card ≥ 1`
      obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.1 hP
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
      have hc0 : c = 0 := by
        ext S a
        by_contra hne
        obtain ⟨ha, hS⟩ := hsupp S a hne
        have haeq : a = a₀ := Finset.mem_singleton.1 ha
        subst haeq
        have hS0 : S = ∅ := by
          have := hS.card_eq
          simp only [Finset.erase_singleton, Finset.card_empty] at this
          exact Finset.card_eq_zero.1 this
        subst hS0
        have hT : IsMatchOn {a} H {(a, j₀)} := by
          have := (isMatching_empty : IsMatching (∅ : Finset (ι × κ)))
          have h0 : IsMatchOn ∅ H (∅ : Finset (ι × κ)) := ⟨this, rfl, Finset.empty_subset _⟩
          simpa using h0.insert (Finset.notMem_empty a) hj₀ (by simp)
        have hsum := hcoc {(a, j₀)} hT
        simp only [Finset.sum_singleton, Finset.filter_singleton, ne_eq, not_true_eq_false,
          ↓reduceIte] at hsum
        exact hne hsum
      rw [hc0]
      exact Submodule.zero_mem _
    -- Inductive step: `d + 1 ≥ 2`, `H.card ≥ 3`
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
    obtain ⟨jstar, hjstar⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
    let P' : Finset ι := P.erase a₀
    let H' : Finset κ := H.erase jstar
    have hP'card : P'.card = d := by rw [Finset.card_erase_of_mem ha₀, hP]; omega
    have hH'card : H'.card = H.card - 1 := Finset.card_erase_of_mem hjstar
    -- Step 1: coboundary `δ₁` killing `(a ∈ P', (a₀, jstar) ∈ S)` and `(a = a₀, jstar ∉ ran S)`
    let Uset (a : ι) : Finset (Finset (ι × κ)) :=
      ((P ×ˢ H).powerset).filter fun U => IsMatchOn (P'.erase a) H' U
    let δ₁ : Cochain R ι κ :=
      ∑ a ∈ P', ∑ U ∈ Uset a, c (insert (a₀, jstar) U) a • elemCoboundary H U a a₀
    have hδ₁_mem : δ₁ ∈ coboundarySubmodule R P H := by
      refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun U hU => ?_
      have hU' := (Finset.mem_filter.1 hU).2
      have haP : a ∈ P := Finset.mem_of_mem_erase ha
      have ha_ne : a ≠ a₀ := Finset.ne_of_mem_erase ha
      have hUm : IsMatchOn ((P.erase a).erase a₀) H U := by
        refine ⟨hU'.1, ?_, hU'.2.2.trans (Finset.erase_subset _ _)⟩
        rw [hU'.2.1, Finset.erase_right_comm]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨a, haP, a₀, ha₀, ha_ne, U, hUm, rfl⟩)
    let c₁ : Cochain R ι κ := c - δ₁
    have hc₁_supp : IsSupportedOn P H c₁ :=
      isSupportedOn_sub hsupp (isSupportedOn_of_mem_coboundarySubmodule hδ₁_mem)
    have hc₁_coc : IsCocycle P H c₁ :=
      isCocycle_sub hcoc (isCocycle_of_mem_coboundarySubmodule hδ₁_mem)
    -- Property 1a: `c₁ S a = 0` when `a ∈ P'` and `(a₀, jstar) ∈ S`
    have hc₁_type2 : ∀ a ∈ P', ∀ S, IsMatchOn (P.erase a) H S → (a₀, jstar) ∈ S →
        c₁ S a = 0 := by
      intro a ha S hS hmem
      have ha_ne : a ≠ a₀ := Finset.ne_of_mem_erase ha
      let U₀ := S.erase (a₀, jstar)
      have hU₀m : IsMatchOn (P'.erase a) H' U₀ := by
        have := hS.erase hmem
        rwa [Finset.erase_right_comm] at this
      have hU₀mem : U₀ ∈ Uset a := Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (hU₀m.subset_product.trans
          (Finset.product_subset_product ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
            (Finset.erase_subset _ _))), hU₀m⟩
      have hδ₁_eval : δ₁ S a = c S a := by
        simp only [δ₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single U₀]
          · have h1 : elemCoboundary (R := R) H U₀ a a₀ S a = 1 := by
              have hjmem : jstar ∈ H \ matchRan U₀ :=
                Finset.mem_sdiff.2 ⟨hjstar, fun h => (Finset.notMem_erase jstar H) (hU₀m.2.2 h)⟩
              have hSeq : S = insert (a₀, jstar) U₀ := (Finset.insert_erase hmem).symm
              simp only [elemCoboundary, true_and]
              exact ite_eq_left ⟨jstar, hjmem, hSeq⟩
            rw [Finset.insert_erase hmem, h1, mul_one]
          · intro U hU hUne
            have h0 : elemCoboundary (R := R) H U a a₀ S a = 0 := by
              unfold elemCoboundary
              rw [ite_eq_right, ite_eq_right]
              · exact fun h => ha_ne h.1
              · rintro ⟨_, j, _, hEq⟩
                have hUm := (Finset.mem_filter.1 hU).2
                have ha0_not : a₀ ∉ matchDom U := by
                  rw [hUm.2.1]
                  exact fun h => Finset.notMem_erase a₀ P (Finset.mem_of_mem_erase h)
                have hj_eq : j = jstar := by
                  have h1 : (a₀, j) ∈ S := hEq ▸ Finset.mem_insert_self _ _
                  exact hS.1.1 (a₀, j) h1 (a₀, jstar) hmem rfl
                subst j
                have hUeq : U = U₀ := by
                  rw [← IsMatching.filter_fst_ne_insert_same (j := jstar) ha0_not, ← hEq,
                    hS.1.filter_fst_ne_eq_erase hmem]
                exact hUne hUeq
            rw [h0, mul_zero]
          · intro hnot; exact absurd hU₀mem hnot
        · intro b _ hba
          refine Finset.sum_eq_zero fun U _ => ?_
          have h0 : elemCoboundary (R := R) H U b a₀ S a = 0 := by
            simp [elemCoboundary, hba.symm, ha_ne]
          rw [h0, mul_zero]
        · intro hnot; exact absurd ha hnot
      simp only [c₁, Pi.sub_apply, hδ₁_eval, sub_self]
    -- Property 1b: `c₁ S a₀ = 0` when `IsMatchOn P' H' S` (i.e. `jstar ∉ ran S`)
    have hc₁_type1 : ∀ S, IsMatchOn P' H' S → c₁ S a₀ = 0 := by
      intro S hS
      have hδ₁_eval : δ₁ S a₀ = - ∑ a ∈ P', c (insert (a₀, jstar) (S.filter (·.1 ≠ a))) a := by
        simp only [δ₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_ne : a ≠ a₀ := Finset.ne_of_mem_erase ha
        have hadom : a ∈ matchDom S := hS.2.1.symm ▸ ha
        obtain ⟨j_a, hja_mem⟩ := mem_matchDom.1 hadom
        let U_a := S.filter (·.1 ≠ a)
        have hU_aeq : U_a = S.erase (a, j_a) := hS.1.filter_fst_ne_eq_erase hja_mem
        have hU_am : IsMatchOn (P'.erase a) H' U_a := hS.filter_fst_ne a
        have hU_amem : U_a ∈ Uset a := Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (hU_am.subset_product.trans
            (Finset.product_subset_product
              ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
              (Finset.erase_subset _ _))), hU_am⟩
        rw [Finset.sum_eq_single U_a]
        · have hneg1 : elemCoboundary (R := R) H U_a a a₀ S a₀ = -1 := by
            have hjH : j_a ∈ H := Finset.erase_subset _ _ (hS.2.2 (mem_matchRan.2 ⟨a, hja_mem⟩))
            have hjn : j_a ∉ matchRan U_a := by
              rw [hU_aeq, hS.1.matchRan_erase hja_mem]
              exact Finset.notMem_erase _ _
            have hSeq : S = insert (a, j_a) U_a := by rw [hU_aeq, Finset.insert_erase hja_mem]
            unfold elemCoboundary
            rw [ite_eq_right (fun h => ha_ne h.1.symm),
              ite_eq_left ⟨rfl, j_a, Finset.mem_sdiff.2 ⟨hjH, hjn⟩, hSeq⟩]
          rw [hneg1, mul_neg_one]
        · intro U hU hUne
          have h0 : elemCoboundary (R := R) H U a a₀ S a₀ = 0 := by
            unfold elemCoboundary
            rw [ite_eq_right (fun h => ha_ne h.1.symm), ite_eq_right]
            rintro ⟨_, j, _, hEq⟩
            have hUm := (Finset.mem_filter.1 hU).2
            have ha_not : a ∉ matchDom U := by rw [hUm.2.1]; exact Finset.notMem_erase _ _
            have hUeq : U = U_a := by
              rw [← IsMatching.filter_fst_ne_insert_same (j := j) ha_not, ← hEq]
            exact hUne hUeq
          rw [h0, mul_zero]
        · intro hnot; exact absurd hU_amem hnot
      have hj_not : jstar ∉ matchRan S := fun h => Finset.notMem_erase jstar H (hS.2.2 h)
      have hT : IsMatchOn P H (insert (a₀, jstar) S) := by
        have hS' : IsMatchOn P' H S := ⟨hS.1, hS.2.1, hS.2.2.trans (Finset.erase_subset _ _)⟩
        have hins := hS'.insert (Finset.notMem_erase a₀ P) hjstar hj_not
        rwa [Finset.insert_erase ha₀] at hins
      have hcocT := hcoc (insert (a₀, jstar) S) hT
      rw [← Finset.add_sum_erase _ _ ha₀] at hcocT
      have hT_a0 : (insert (a₀, jstar) S).filter (·.1 ≠ a₀) = S :=
        IsMatching.filter_fst_ne_insert_same (hS.2.1 ▸ Finset.notMem_erase a₀ P)
      have hT_other : ∀ a ∈ P',
          (insert (a₀, jstar) S).filter (·.1 ≠ a) = insert (a₀, jstar) (S.filter (·.1 ≠ a)) :=
        fun a ha => IsMatching.filter_fst_ne_insert_of_ne (Finset.ne_of_mem_erase ha).symm jstar
      rw [hT_a0, Finset.sum_congr rfl fun a ha => by rw [hT_other a ha]] at hcocT
      simp only [c₁, Pi.sub_apply, hδ₁_eval, sub_neg_eq_add]
      exact hcocT
    -- Step 2: for each `j₀ ∈ H'`, kill Type 3 (`a ∈ P'`, `(a₀, j₀) ∈ S`, `jstar ∉ ran S`) via IH
    have hstep2 : ∀ j₀ ∈ H', ∃ g ∈ coboundarySubmodule R P H,
        (∀ S x, g S x ≠ 0 → x ∈ P' ∧ (a₀, j₀) ∈ S) ∧
        (∀ S x, IsMatchOn (P.erase x) H' S → (a₀, j₀) ∈ S → x ∈ P' → g S x = c₁ S x) := by
      intro j₀ hj₀
      let H'' := H'.erase j₀
      have hH''card : 2 * d ≤ H''.card + 1 := by
        rw [Finset.card_erase_of_mem hj₀, hH'card]; omega
      let sl : Cochain R ι κ := fun V a =>
        if a ∈ P' ∧ IsMatchOn (P'.erase a) H'' V then c₁ (insert (a₀, j₀) V) a else 0
      have hsl_supp : IsSupportedOn P' H'' sl := by
        intro V a hne
        simp only [sl] at hne
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne
      have hsl_coc : IsCocycle P' H'' sl := by
        intro T' hT'
        have hj0_not : j₀ ∉ matchRan T' := fun h => Finset.notMem_erase j₀ H' (hT'.2.2 h)
        have hT'H' : IsMatchOn P' H' T' := ⟨hT'.1, hT'.2.1, hT'.2.2.trans (Finset.erase_subset _ _)⟩
        have hT : IsMatchOn P H (insert (a₀, j₀) T') := by
          have hT'H : IsMatchOn P' H T' :=
            ⟨hT'.1, hT'.2.1, hT'H'.2.2.trans (Finset.erase_subset _ _)⟩
          have hins := hT'H.insert (Finset.notMem_erase a₀ P) (Finset.mem_of_mem_erase hj₀) hj0_not
          rwa [Finset.insert_erase ha₀] at hins
        have hcocT := hc₁_coc (insert (a₀, j₀) T') hT
        rw [← Finset.add_sum_erase _ _ ha₀] at hcocT
        have hT_a0 : (insert (a₀, j₀) T').filter (·.1 ≠ a₀) = T' :=
          IsMatching.filter_fst_ne_insert_same (hT'.2.1 ▸ Finset.notMem_erase a₀ P)
        rw [hT_a0, hc₁_type1 T' hT'H', zero_add] at hcocT
        rw [← hcocT]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hcond : a ∈ P' ∧ IsMatchOn (P'.erase a) H'' (T'.filter (·.1 ≠ a)) :=
          ⟨ha, hT'.filter_fst_ne a⟩
        simp only [sl, ite_eq_left hcond]
        rw [IsMatching.filter_fst_ne_insert_of_ne (Finset.ne_of_mem_erase ha).symm j₀]
      have hsl_mem : sl ∈ coboundarySubmodule R P' H'' :=
        ih P' H'' sl hP'card hH''card hsl_supp hsl_coc
      -- Lift every coboundary generator from `(P', H'')` to `(P, H)` by inserting `(a₀, j₀)`
      have hlift : ∀ f ∈ coboundarySubmodule R P' H'',
          ∃ g ∈ coboundarySubmodule R P H,
            (∀ S x, g S x ≠ 0 → x ∈ P' ∧ (a₀, j₀) ∈ S) ∧
            (∀ S x, IsMatchOn (P.erase x) H' S → (a₀, j₀) ∈ S → x ∈ P' →
              g S x = f (S.erase (a₀, j₀)) x) := by
        intro f hf
        refine Submodule.span_induction
          (p := fun f _ => ∃ g ∈ coboundarySubmodule R P H,
            (∀ S x, g S x ≠ 0 → x ∈ P' ∧ (a₀, j₀) ∈ S) ∧
            (∀ S x, IsMatchOn (P.erase x) H' S → (a₀, j₀) ∈ S → x ∈ P' →
              g S x = f (S.erase (a₀, j₀)) x)) ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨a, ha, b, hb, hab, W, hW, rfl⟩
          have hj0_notW : j₀ ∉ matchRan W := fun h => Finset.notMem_erase j₀ H' (hW.2.2 h)
          have ha0_notW : a₀ ∉ (P'.erase a).erase b := fun h =>
            Finset.notMem_erase a₀ P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hWH : IsMatchOn ((P'.erase a).erase b) H W :=
            ⟨hW.1, hW.2.1, (hW.2.2.trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _)⟩
          have hW_ins : IsMatchOn ((P.erase a).erase b) H (insert (a₀, j₀) W) := by
            have h1 := hWH.insert ha0_notW (Finset.mem_of_mem_erase hj₀) hj0_notW
            have hdom : insert a₀ ((P'.erase a).erase b) = (P.erase a).erase b := by
              rw [Finset.erase_right_comm (a := a₀) (b := a),
                Finset.erase_right_comm (a := a₀) (b := b),
                Finset.insert_erase (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
                  Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, ha₀⟩⟩)]
            rwa [hdom] at h1
          refine ⟨elemCoboundary H (insert (a₀, j₀) W) a b,
            Submodule.subset_span ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb,
              hab, insert (a₀, j₀) W, hW_ins, rfl⟩, ?_, ?_⟩
          · intro S x hx
            unfold elemCoboundary at hx
            split_ifs at hx with h1 h2
            · obtain ⟨rfl, j, _, rfl⟩ := h1
              exact ⟨ha, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            · obtain ⟨rfl, j, _, rfl⟩ := h2
              exact ⟨hb, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            · exact absurd rfl hx
          · intro S x hS hmem hxP'
            have hEqA :
                (∃ j ∈ H \ matchRan (insert (a₀, j₀) W), S = insert (b, j) (insert (a₀, j₀) W)) ↔
                (∃ j ∈ H'' \ matchRan W, S.erase (a₀, j₀) = insert (b, j) W) := by
              constructor
              · rintro ⟨j, hj, hSeq⟩
                obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
                rw [matchRan_insert, Finset.mem_insert, not_or] at hjn
                have hjH' : j ∈ H' := hS.2.2 (mem_matchRan.2 ⟨b, hSeq ▸ Finset.mem_insert_self _ _⟩)
                have hne_pair : (b, j) ≠ (a₀, j₀) := fun e =>
                  Finset.ne_of_mem_erase hb (Prod.mk.inj e).1
                have ha0_notW' : (a₀, j₀) ∉ W :=
                  IsMatching.not_mem_of_notMem_matchDom (hW.2.1 ▸ ha0_notW)
                refine ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hjn.1, hjH'⟩, hjn.2⟩, ?_⟩
                rw [hSeq, Finset.erase_insert_of_ne hne_pair, Finset.erase_insert ha0_notW']
              · rintro ⟨j, hj, hSeq⟩
                obtain ⟨hjH'', hjn⟩ := Finset.mem_sdiff.1 hj
                have hjj0 : j ≠ j₀ := Finset.ne_of_mem_erase hjH''
                have hjH : j ∈ H :=
                  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hjH'')
                refine ⟨j, Finset.mem_sdiff.2 ⟨hjH, by rw [matchRan_insert]; simp [hjj0, hjn]⟩, ?_⟩
                rw [← Finset.insert_erase hmem, hSeq, Finset.insert_comm]
            have hEqB :
                (∃ j ∈ H \ matchRan (insert (a₀, j₀) W), S = insert (a, j) (insert (a₀, j₀) W)) ↔
                (∃ j ∈ H'' \ matchRan W, S.erase (a₀, j₀) = insert (a, j) W) := by
              constructor
              · rintro ⟨j, hj, hSeq⟩
                obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
                rw [matchRan_insert, Finset.mem_insert, not_or] at hjn
                have hjH' : j ∈ H' := hS.2.2 (mem_matchRan.2 ⟨a, hSeq ▸ Finset.mem_insert_self _ _⟩)
                have hne_pair : (a, j) ≠ (a₀, j₀) := fun e =>
                  Finset.ne_of_mem_erase ha (Prod.mk.inj e).1
                have ha0_notW' : (a₀, j₀) ∉ W :=
                  IsMatching.not_mem_of_notMem_matchDom (hW.2.1 ▸ ha0_notW)
                refine ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hjn.1, hjH'⟩, hjn.2⟩, ?_⟩
                rw [hSeq, Finset.erase_insert_of_ne hne_pair, Finset.erase_insert ha0_notW']
              · rintro ⟨j, hj, hSeq⟩
                obtain ⟨hjH'', hjn⟩ := Finset.mem_sdiff.1 hj
                have hjj0 : j ≠ j₀ := Finset.ne_of_mem_erase hjH''
                have hjH : j ∈ H :=
                  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hjH'')
                refine ⟨j, Finset.mem_sdiff.2 ⟨hjH, by rw [matchRan_insert]; simp [hjj0, hjn]⟩, ?_⟩
                rw [← Finset.insert_erase hmem, hSeq, Finset.insert_comm]
            unfold elemCoboundary
            simp only [hEqA, hEqB]
        · exact ⟨0, Submodule.zero_mem _, fun _ _ h => absurd rfl h, fun _ _ _ _ _ => rfl⟩
        · rintro f₁ f₂ _ _ ⟨g₁, hg₁, hsupp₁, heq₁⟩ ⟨g₂, hg₂, hsupp₂, heq₂⟩
          refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun S x hx => ?_,
            fun S x hS hmem hxP' => by simp [heq₁ S x hS hmem hxP', heq₂ S x hS hmem hxP']⟩
          by_cases h1 : g₁ S x = 0
          · exact hsupp₂ S x (by simpa [h1] using hx)
          · exact hsupp₁ S x h1
        · rintro r f _ ⟨g, hg, hsupp_g, heq_g⟩
          refine ⟨r • g, Submodule.smul_mem _ r hg,
            fun S x hx => hsupp_g S x fun h0 => hx (by simp [h0]),
            fun S x hS hmem hxP' => by simp [heq_g S x hS hmem hxP']⟩
      obtain ⟨g, hg, hgsupp, hgeq⟩ := hlift sl hsl_mem
      refine ⟨g, hg, hgsupp, fun S x hS hmem hxP' => ?_⟩
      rw [hgeq S x hS hmem hxP']
      have hSer : IsMatchOn (P'.erase x) H'' (S.erase (a₀, j₀)) := by
        have := hS.erase hmem
        rwa [Finset.erase_right_comm] at this
      have hcond : x ∈ P' ∧ IsMatchOn (P'.erase x) H'' (S.erase (a₀, j₀)) := ⟨hxP', hSer⟩
      simp only [sl, ite_eq_left hcond, Finset.insert_erase hmem]
    choose g2 hg2_mem hg2_supp hg2_eq using hstep2
    let δ₂ : Cochain R ι κ := ∑ j₀ ∈ H'.attach, g2 j₀.1 j₀.2
    have hδ₂_mem : δ₂ ∈ coboundarySubmodule R P H :=
      Submodule.sum_mem _ fun j₀ _ => hg2_mem j₀.1 j₀.2
    let c₂ : Cochain R ι κ := c₁ - δ₂
    have hc₂_supp : IsSupportedOn P H c₂ :=
      isSupportedOn_sub hc₁_supp (isSupportedOn_of_mem_coboundarySubmodule hδ₂_mem)
    have hc₂_coc : IsCocycle P H c₂ :=
      isCocycle_sub hc₁_coc (isCocycle_of_mem_coboundarySubmodule hδ₂_mem)
    -- Every nonzero `(S, x)` of `c₂` has a unique `b ∈ P'` with `(b, jstar) ∈ S`
    have hc₂_type1 : ∀ S, IsMatchOn P' H' S → c₂ S a₀ = 0 := by
      intro S hS
      have hδ₂0 : δ₂ S a₀ = 0 := by
        simp only [δ₂, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j₀ _ => ?_
        by_contra hne
        exact Finset.notMem_erase a₀ P (hg2_supp j₀.1 j₀.2 S a₀ hne).1
      simp only [c₂, Pi.sub_apply, hc₁_type1 S hS, hδ₂0, sub_zero]
    have hc₂_type2 : ∀ a ∈ P', ∀ S, IsMatchOn (P.erase a) H S → (a₀, jstar) ∈ S →
        c₂ S a = 0 := by
      intro a ha S hS hmem
      have hδ₂0 : δ₂ S a = 0 := by
        simp only [δ₂, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j₀ _ => ?_
        by_contra hne
        have hmem0 := (hg2_supp j₀.1 j₀.2 S a hne).2
        have heq := hS.1.1 (a₀, j₀.1) hmem0 (a₀, jstar) hmem rfl
        exact Finset.ne_of_mem_erase j₀.2 heq
      simp only [c₂, Pi.sub_apply, hc₁_type2 a ha S hS hmem, hδ₂0, sub_zero]
    have hc₂_type3 : ∀ a ∈ P', ∀ S, IsMatchOn (P.erase a) H' S → c₂ S a = 0 := by
      intro a ha S hS
      have ha0_dom : a₀ ∈ matchDom S := by
        rw [hS.2.1]; exact Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, ha₀⟩
      obtain ⟨j₀, hj₀mem⟩ := mem_matchDom.1 ha0_dom
      have hj₀H' : j₀ ∈ H' := hS.2.2 (mem_matchRan.2 ⟨a₀, hj₀mem⟩)
      have hδ₂_eval : δ₂ S a = c₁ S a := by
        simp only [δ₂, Finset.sum_apply]
        rw [Finset.sum_eq_single ⟨j₀, hj₀H'⟩]
        · exact hg2_eq j₀ hj₀H' S a hS hj₀mem ha
        · intro j₁ _ hjne
          by_contra hne
          have hmem1 := (hg2_supp j₁.1 j₁.2 S a hne).2
          exact hjne (Subtype.ext (hS.1.1 (a₀, j₁.1) hmem1 (a₀, j₀) hj₀mem rfl))
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      simp only [c₂, Pi.sub_apply, hδ₂_eval, sub_self]
    -- Step 3: for each `b ∈ P'`, kill entries `(b, jstar) ∈ S` via IH on `(P.erase b, H')`
    have hstep3 : ∀ b ∈ P', ∃ g ∈ coboundarySubmodule R P H,
        (∀ S x, g S x ≠ 0 → (b, jstar) ∈ S) ∧
        (∀ S x, x ∈ P.erase b → IsMatchOn ((P.erase b).erase x) H' (S.erase (b, jstar)) →
          (b, jstar) ∈ S → g S x = c₂ S x) := by
      intro b hb
      have hbP : b ∈ P := Finset.mem_of_mem_erase hb
      have hPbcard : (P.erase b).card = d := by rw [Finset.card_erase_of_mem hbP, hP]; omega
      have hH'le : 2 * d ≤ H'.card + 1 := by rw [hH'card]; omega
      let sl : Cochain R ι κ := fun V a =>
        if a ∈ P.erase b ∧ IsMatchOn ((P.erase b).erase a) H' V then c₂ (insert (b, jstar) V) a
        else 0
      have hsl_supp : IsSupportedOn (P.erase b) H' sl := by
        intro V a hne
        simp only [sl] at hne
        split_ifs at hne with h
        · exact h
        · exact absurd rfl hne
      have hsl_coc : IsCocycle (P.erase b) H' sl := by
        intro T' hT'
        have hj_not : jstar ∉ matchRan T' := fun h => Finset.notMem_erase jstar H (hT'.2.2 h)
        have hT : IsMatchOn P H (insert (b, jstar) T') := by
          have hT'H : IsMatchOn (P.erase b) H T' :=
            ⟨hT'.1, hT'.2.1, hT'.2.2.trans (Finset.erase_subset _ _)⟩
          have hins := hT'H.insert (Finset.notMem_erase b P) hjstar hj_not
          rwa [Finset.insert_erase hbP] at hins
        have hcocT := hc₂_coc (insert (b, jstar) T') hT
        rw [← Finset.add_sum_erase _ _ hbP] at hcocT
        have hTb : (insert (b, jstar) T').filter (·.1 ≠ b) = T' :=
          IsMatching.filter_fst_ne_insert_same (hT'.2.1 ▸ Finset.notMem_erase b P)
        rw [hTb, hc₂_type3 b hb T' hT', zero_add] at hcocT
        rw [← hcocT]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hcond : a ∈ P.erase b ∧ IsMatchOn ((P.erase b).erase a) H' (T'.filter (·.1 ≠ a)) :=
          ⟨ha, hT'.filter_fst_ne a⟩
        simp only [sl, ite_eq_left hcond]
        rw [IsMatching.filter_fst_ne_insert_of_ne (Finset.ne_of_mem_erase ha).symm jstar]
      have hsl_mem : sl ∈ coboundarySubmodule R (P.erase b) H' :=
        ih (P.erase b) H' sl hPbcard hH'le hsl_supp hsl_coc
      have hlift : ∀ f ∈ coboundarySubmodule R (P.erase b) H',
          ∃ g ∈ coboundarySubmodule R P H,
            (∀ S x, g S x ≠ 0 → (b, jstar) ∈ S) ∧
            (∀ S x, (b, jstar) ∈ S → g S x = f (S.erase (b, jstar)) x) := by
        intro f hf
        refine Submodule.span_induction
          (p := fun f _ => ∃ g ∈ coboundarySubmodule R P H,
            (∀ S x, g S x ≠ 0 → (b, jstar) ∈ S) ∧
            (∀ S x, (b, jstar) ∈ S → g S x = f (S.erase (b, jstar)) x)) ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨a₁, ha₁, a₂, ha₂, hne12, W, hW, rfl⟩
          have hj_notW : jstar ∉ matchRan W := fun h => Finset.notMem_erase jstar H (hW.2.2 h)
          have hb_notW : b ∉ ((P.erase b).erase a₁).erase a₂ := fun h =>
            Finset.notMem_erase b P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hWH : IsMatchOn (((P.erase b).erase a₁).erase a₂) H W :=
            ⟨hW.1, hW.2.1, hW.2.2.trans (Finset.erase_subset _ _)⟩
          have hW_ins : IsMatchOn ((P.erase a₁).erase a₂) H (insert (b, jstar) W) := by
            have h1 := hWH.insert hb_notW hjstar hj_notW
            have hdom : insert b (((P.erase b).erase a₁).erase a₂) = (P.erase a₁).erase a₂ := by
              rw [Finset.erase_right_comm (a := b) (b := a₁),
                Finset.erase_right_comm (a := b) (b := a₂),
                Finset.insert_erase (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha₂).symm,
                  Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha₁).symm, hbP⟩⟩)]
            rwa [hdom] at h1
          have hran_sdiff : H \ matchRan (insert (b, jstar) W) = H' \ matchRan W := by
            ext j
            simp only [Finset.mem_sdiff, matchRan_insert, Finset.mem_insert, not_or, H',
              Finset.mem_erase]
            tauto
          refine ⟨elemCoboundary H (insert (b, jstar) W) a₁ a₂,
            Submodule.subset_span ⟨a₁, Finset.mem_of_mem_erase ha₁, a₂, Finset.mem_of_mem_erase ha₂,
              hne12, insert (b, jstar) W, hW_ins, rfl⟩, ?_, ?_⟩
          · intro S x hx
            unfold elemCoboundary at hx
            split_ifs at hx with h1 h2
            · obtain ⟨rfl, j, _, rfl⟩ := h1
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · obtain ⟨rfl, j, _, rfl⟩ := h2
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact absurd rfl hx
          · intro S x hmem
            have hb_notW' : (b, jstar) ∉ W :=
              IsMatching.not_mem_of_notMem_matchDom (hW.2.1 ▸ hb_notW)
            have hEq1 : (∃ j ∈ H \ matchRan (insert (b, jstar) W),
                S = insert (a₂, j) (insert (b, jstar) W)) ↔
                (∃ j ∈ H' \ matchRan W, S.erase (b, jstar) = insert (a₂, j) W) := by
              rw [hran_sdiff]
              refine exists_congr fun j => and_congr_right fun _ => ⟨fun hSeq => ?_, fun hSeq => ?_⟩
              · have hne_p : (a₂, j) ≠ (b, jstar) := fun e =>
                  Finset.ne_of_mem_erase ha₂ (Prod.mk.inj e).1
                rw [hSeq, Finset.erase_insert_of_ne hne_p, Finset.erase_insert hb_notW']
              · rw [← Finset.insert_erase hmem, hSeq, Finset.insert_comm]
            have hEq2 : (∃ j ∈ H \ matchRan (insert (b, jstar) W),
                S = insert (a₁, j) (insert (b, jstar) W)) ↔
                (∃ j ∈ H' \ matchRan W, S.erase (b, jstar) = insert (a₁, j) W) := by
              rw [hran_sdiff]
              refine exists_congr fun j => and_congr_right fun _ => ⟨fun hSeq => ?_, fun hSeq => ?_⟩
              · have hne_p : (a₁, j) ≠ (b, jstar) := fun e =>
                  Finset.ne_of_mem_erase ha₁ (Prod.mk.inj e).1
                rw [hSeq, Finset.erase_insert_of_ne hne_p, Finset.erase_insert hb_notW']
              · rw [← Finset.insert_erase hmem, hSeq, Finset.insert_comm]
            unfold elemCoboundary
            simp only [hEq1, hEq2]
        · exact ⟨0, Submodule.zero_mem _, fun _ _ h => absurd rfl h, fun _ _ _ => rfl⟩
        · rintro f₁ f₂ _ _ ⟨g₁, hg₁, hsupp₁, heq₁⟩ ⟨g₂, hg₂, hsupp₂, heq₂⟩
          refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun S x hx => ?_,
            fun S x hmem => by simp [heq₁ S x hmem, heq₂ S x hmem]⟩
          by_cases h1 : g₁ S x = 0
          · exact hsupp₂ S x (by simpa [h1] using hx)
          · exact hsupp₁ S x h1
        · rintro r f _ ⟨g, hg, hsupp_g, heq_g⟩
          refine ⟨r • g, Submodule.smul_mem _ r hg,
            fun S x hx => hsupp_g S x fun h0 => hx (by simp [h0]),
            fun S x hmem => by simp [heq_g S x hmem]⟩
      obtain ⟨g, hg, hgsupp, hgeq⟩ := hlift sl hsl_mem
      refine ⟨g, hg, hgsupp, fun S x hx hSer hmem => ?_⟩
      rw [hgeq S x hmem]
      have hcond : x ∈ P.erase b ∧ IsMatchOn ((P.erase b).erase x) H' (S.erase (b, jstar)) :=
        ⟨hx, hSer⟩
      simp only [sl, ite_eq_left hcond, Finset.insert_erase hmem]
    choose g3 hg3_mem hg3_supp hg3_eq using hstep3
    let δ₃ : Cochain R ι κ := ∑ b ∈ P'.attach, g3 b.1 b.2
    have hδ₃_mem : δ₃ ∈ coboundarySubmodule R P H :=
      Submodule.sum_mem _ fun b _ => hg3_mem b.1 b.2
    have hc₂_eq_δ₃ : c₂ = δ₃ := by
      ext S x
      by_cases hcz : c₂ S x = 0
      · rw [hcz]
        symm
        simp only [δ₃, Finset.sum_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_contra hne
        have hbmem := hg3_supp b.1 b.2 S x hne
        have hSsupp := isSupportedOn_of_mem_coboundarySubmodule (hg3_mem b.1 b.2) S x hne
        have hxb : x ≠ b.1 := fun e => by
          have := hSsupp.2.2.1
          have hbm : b.1 ∈ matchDom S := mem_matchDom.2 ⟨jstar, hbmem⟩
          rw [this, e] at hbm
          exact Finset.notMem_erase _ _ hbm
        have hSer : IsMatchOn ((P.erase b.1).erase x) H' (S.erase (b.1, jstar)) := by
          have := hSsupp.2.erase hbmem
          rwa [Finset.erase_right_comm] at this
        have hEq := hg3_eq b.1 b.2 S x (Finset.mem_erase.2 ⟨hxb, hSsupp.1⟩) hSer hbmem
        exact hne (hEq.trans hcz)
      · obtain ⟨hxP, hS⟩ := hc₂_supp S x hcz
        have hjstar_in : jstar ∈ matchRan S := by
          by_contra hnot
          have hSH' : IsMatchOn (P.erase x) H' S :=
            ⟨hS.1, hS.2.1, fun j hj => Finset.mem_erase.2 ⟨fun e => hnot (e ▸ hj), hS.2.2 hj⟩⟩
          by_cases hxa0 : x = a₀
          · subst hxa0; exact hcz (hc₂_type1 S hSH')
          · exact hcz (hc₂_type3 x (Finset.mem_erase.2 ⟨hxa0, hxP⟩) S hSH')
        obtain ⟨b, hbmem⟩ := mem_matchRan.1 hjstar_in
        have hbdom : b ∈ P.erase x := hS.2.1 ▸ mem_matchDom.2 ⟨jstar, hbmem⟩
        have hbne_x : b ≠ x := Finset.ne_of_mem_erase hbdom
        have hbP : b ∈ P := Finset.mem_of_mem_erase hbdom
        have hbP' : b ∈ P' := by
          refine Finset.mem_erase.2 ⟨?_, hbP⟩
          rintro rfl
          exact hcz (hc₂_type2 x (Finset.mem_erase.2 ⟨hbne_x.symm, hxP⟩) S hS hbmem)
        have hSer : IsMatchOn ((P.erase b).erase x) H' (S.erase (b, jstar)) := by
          have := hS.erase hbmem
          rwa [Finset.erase_right_comm] at this
        simp only [δ₃, Finset.sum_apply]
        rw [Finset.sum_eq_single ⟨b, hbP'⟩]
        · exact (hg3_eq b hbP' S x (Finset.mem_erase.2 ⟨hbne_x.symm, hxP⟩) hSer hbmem).symm
        · intro b₁ _ hbne
          by_contra hne
          have hb1mem := hg3_supp b₁.1 b₁.2 S x hne
          exact hbne (Subtype.ext (hS.1.2 (b₁.1, jstar) hb1mem (b, jstar) hbmem rfl))
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    have hc_eq : c = δ₁ + δ₂ + δ₃ := by
      have : c - δ₁ - δ₂ = δ₃ := hc₂_eq_δ₃
      rw [← this]
      abel
    rw [hc_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hδ₁_mem hδ₂_mem) hδ₃_mem

end CochainComplex

/-! ### The matching-space projection and degree-`d` pigeon ideal -/

section MatchingIdeal

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

variable {ι κ R : Type*} [CommRing R]

/-- The free `R`-module on finite sets of pigeon–hole pairs. -/
abbrev MatchVec (R ι κ : Type*) [Zero R] := Finset (ι × κ) →₀ R

/-- The `R`-linear multiplication action of variable `(i, j)` on `MatchVec R ι κ`: extends a
matching by `(i, j)` if the result is still a matching, and sends it to `0` otherwise. -/
@[expose] noncomputable def mulMatch [DecidableEq ι] [DecidableEq κ] (v : ι × κ) :
    MatchVec R ι κ →ₗ[R] MatchVec R ι κ :=
  Finsupp.lsum R fun S =>
    if IsMatching (insert v S) then Finsupp.lsingle (insert v S) else 0

theorem mulMatch_single [DecidableEq ι] [DecidableEq κ] (v : ι × κ) (S : Finset (ι × κ))
    (r : R) :
    mulMatch v (Finsupp.single S r) =
      if IsMatching (insert v S) then Finsupp.single (insert v S) r else 0 := by
  simp only [mulMatch, Finsupp.lsum_single]
  split_ifs <;> simp

/-- The monomial-operator projection from `MvPolynomial (ι × κ) R` onto `MatchVec R ι κ`, sending
a monomial `m` to `e_{m.support}` when `m.support` is a partial matching and to `0` otherwise. -/
@[expose] noncomputable def matchingProj (R : Type*) [CommRing R] :
    MvPolynomial (ι × κ) R →ₗ[R] MatchVec R ι κ :=
  open scoped Classical in
  PC.monomialOp R fun m => if IsMatching m.support then Finsupp.single m.support 1 else 0

theorem matchingProj_monomial (m : (ι × κ) →₀ ℕ) (a : R) :
    matchingProj R (monomial m a) =
      open scoped Classical in
      if IsMatching m.support then Finsupp.single m.support a else 0 := by
  classical
  rw [matchingProj, PC.monomialOp_monomial]
  split_ifs <;> simp

@[simp] theorem matchingProj_one : matchingProj R (1 : MvPolynomial (ι × κ) R) =
    Finsupp.single ∅ 1 := by
  classical
  rw [matchingProj, PC.monomialOp_one]
  simp [isMatching_empty]

theorem matchingProj_X (v : ι × κ) :
    matchingProj R (X v : MvPolynomial (ι × κ) R) = Finsupp.single {v} 1 := by
  classical
  rw [X, matchingProj_monomial]
  have hsupp : (Finsupp.single v 1 : (ι × κ) →₀ ℕ).support = {v} :=
    Finsupp.support_single v one_ne_zero
  have hm : IsMatching ({v} : Finset (ι × κ)) := by simp [IsMatching]
  rw [hsupp, ite_eq_left hm]

theorem matchingProj_X_mul [DecidableEq ι] [DecidableEq κ] (v : ι × κ)
    (p : MvPolynomial (ι × κ) R) :
    matchingProj R (X v * p) = mulMatch v (matchingProj R p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [X, monomial_mul_monomial, one_mul, matchingProj_monomial, matchingProj_monomial]
    have hsupp : (Finsupp.single v 1 + m).support = insert v m.support := by
      ext u
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases huv : v = u
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    rw [hsupp]
    by_cases hm : IsMatching m.support
    · rw [ite_eq_left hm, mulMatch_single]
      by_cases hm' : IsMatching (insert v m.support) <;> simp [hm']
    · rw [ite_eq_right hm, map_zero]
      have hnot : ¬ IsMatching (insert v m.support) :=
        fun h => hm (h.subset (Finset.subset_insert _ _))
      rw [ite_eq_right hnot]
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, map_add, hp, hq]

theorem matchingProj_boolAxiom (v : ι × κ) :
    matchingProj R (boolAxiom v : MvPolynomial (ι × κ) R) = 0 := by
  classical
  rw [boolAxiom, pow_two, map_sub, matchingProj_X_mul, matchingProj_X, mulMatch_single]
  have hm : IsMatching (insert v ({v} : Finset (ι × κ))) := by simp [IsMatching]
  rw [ite_eq_left hm, Finset.insert_eq_of_mem (Finset.mem_singleton_self v), sub_self]

theorem matchingProj_funcAxiom (i : ι) {j j' : κ} (hne : j ≠ j') :
    matchingProj R (X (i, j) * X (i, j') : MvPolynomial (ι × κ) R) = 0 := by
  classical
  rw [matchingProj_X_mul, matchingProj_X, mulMatch_single]
  have hnot : ¬ IsMatching (insert (i, j) ({(i, j')} : Finset (ι × κ))) := fun h =>
    hne (h.1 (i, j) (Finset.mem_insert_self _ _) (i, j')
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl)
  rw [ite_eq_right hnot]

theorem matchingProj_holeAxiom {i i' : ι} (hne : i ≠ i') (j : κ) :
    matchingProj R (X (i, j) * X (i', j) : MvPolynomial (ι × κ) R) = 0 := by
  classical
  rw [matchingProj_X_mul, matchingProj_X, mulMatch_single]
  have hnot : ¬ IsMatching (insert (i, j) ({(i', j)} : Finset (ι × κ))) := fun h =>
    hne (h.2 (i, j) (Finset.mem_insert_self _ _) (i', j)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl)
  rw [ite_eq_right hnot]

variable [DecidableEq ι] [DecidableEq κ]

/-- The pigeon-axiom vector `e_S - ∑_{j ∈ H \ ran S} e_{insert (a, j) S}` in `MatchVec R ι κ`. -/
@[expose] noncomputable def pigeonVec (H : Finset κ) (S : Finset (ι × κ)) (a : ι) :
    MatchVec R ι κ :=
  Finsupp.single S 1 - ∑ j ∈ H \ matchRan S, Finsupp.single (insert (a, j) S) 1

/-- The degree-`d` matching ideal `I_d(P, H)`: spanned by `pigeonVec H S a` over matchings `S` on
`(P, H)` of cardinality `< d` and pigeons `a ∈ P \ matchDom S`. -/
@[expose] noncomputable def matchingIdeal (R : Type*) [CommRing R] (P : Finset ι) (H : Finset κ)
    (d : ℕ) : Submodule R (MatchVec R ι κ) :=
  Submodule.span R
    { v | ∃ S a, IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧ S.card < d ∧
        a ∈ P \ matchDom S ∧ v = pigeonVec H S a }

theorem pigeonVec_mem_matchingIdeal {P : Finset ι} {H : Finset κ} {d : ℕ}
    {S : Finset (ι × κ)} {a : ι} (hS : IsMatching S) (hdom : matchDom S ⊆ P)
    (hran : matchRan S ⊆ H) (hcard : S.card < d) (ha : a ∈ P \ matchDom S) :
    pigeonVec (R := R) H S a ∈ matchingIdeal R P H d :=
  Submodule.subset_span ⟨S, a, hS, hdom, hran, hcard, ha, rfl⟩

theorem matchingIdeal_mono {P : Finset ι} {H : Finset κ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    matchingIdeal R P H d₁ ≤ matchingIdeal R P H d₂ := by
  refine Submodule.span_mono ?_
  rintro v ⟨S, a, hS, hdom, hran, hcard, ha, rfl⟩
  exact ⟨S, a, hS, hdom, hran, lt_of_lt_of_le hcard h, ha, rfl⟩

theorem matchingIdeal_zero (P : Finset ι) (H : Finset κ) :
    matchingIdeal R P H 0 = ⊥ := by
  rw [matchingIdeal, Submodule.span_eq_bot]
  rintro v ⟨S, a, _, _, _, hcard, _, _⟩
  omega

theorem matchingProj_pigeonPoly (H : Finset κ) (i : ι) :
    matchingProj R (1 - ∑ j ∈ H, X (i, j) : MvPolynomial (ι × κ) R) =
      pigeonVec H ∅ i := by
  rw [map_sub, matchingProj_one, map_sum, pigeonVec, matchRan_empty, Finset.sdiff_empty]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matchingProj_X]
  rfl

private theorem elemCoboundary_eval_pigeonVec {P : Finset ι} {H : Finset κ} {a b : ι}
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) {U : Finset (ι × κ)}
    (hU : IsMatchOn ((P.erase a).erase b) H U) :
    ∑ x ∈ P, ∑ S ∈ ((P ×ˢ H).powerset).filter (IsMatchOn (P.erase x) H),
      elemCoboundary (R := R) H U a b S x • pigeonVec (R := R) H S x =
      pigeonVec (R := R) H U a - pigeonVec (R := R) H U b := by
  have hzero : ∀ x ∈ P, x ≠ a → x ≠ b →
      ∑ S ∈ ((P ×ˢ H).powerset).filter (IsMatchOn (P.erase x) H),
        elemCoboundary (R := R) H U a b S x • pigeonVec (R := R) H S x = 0 := fun x _ hxa hxb =>
    Finset.sum_eq_zero fun S _ => by simp [elemCoboundary, hxa, hxb]
  have hsub : ({a, b} : Finset ι) ⊆ P :=
    Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
  rw [← Finset.sum_subset hsub (fun x hx hxnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact hzero x hx hxnot.1 hxnot.2), Finset.sum_pair hab]
  have htermA : ∑ S ∈ ((P ×ˢ H).powerset).filter (IsMatchOn (P.erase a) H),
      elemCoboundary (R := R) H U a b S a • pigeonVec (R := R) H S a =
      ∑ j ∈ H \ matchRan U, pigeonVec (R := R) H (insert (b, j) U) a := by
    refine Finset.sum_bij_ne_zero (fun S _ _ => ?_) ?_ ?_ ?_ ?_
    · exact Classical.choose (show ∃ j, j ∈ H \ matchRan U ∧ S = insert (b, j) U by
        by_contra h
        simp only [elemCoboundary, true_and] at *
        rename_i hne
        apply hne
        rw [ite_eq_right h, ite_eq_right (fun h2 => hab h2.1), zero_smul])
    · intro S _ hne
      have hex : ∃ j ∈ H \ matchRan U, S = insert (b, j) U := by
        by_contra h
        apply hne
        simp only [elemCoboundary, true_and, hab, false_and, ↓reduceIte, ite_eq_right h, zero_smul]
      exact (Classical.choose_spec hex).1
    · intro S₁ _ hne₁ S₂ _ hne₂ hEq
      have hex₁ : ∃ j ∈ H \ matchRan U, S₁ = insert (b, j) U := by
        by_contra h
        apply hne₁
        simp only [elemCoboundary, true_and, hab, false_and, ↓reduceIte, ite_eq_right h, zero_smul]
      have hex₂ : ∃ j ∈ H \ matchRan U, S₂ = insert (b, j) U := by
        by_contra h
        apply hne₂
        simp only [elemCoboundary, true_and, hab, false_and, ↓reduceIte, ite_eq_right h, zero_smul]
      rw [(Classical.choose_spec hex₁).2, (Classical.choose_spec hex₂).2, hEq]
    · intro j hj _
      obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
      have hbnot : b ∉ (P.erase a).erase b := Finset.notMem_erase _ _
      have hins := hU.insert hbnot hjH hjn
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)] at hins
      refine ⟨insert (b, j) U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (hins.subset_product.trans
          (Finset.product_subset_product (Finset.erase_subset _ _) le_rfl)),
        hins⟩, ?_, ?_⟩
      · have h1 : elemCoboundary (R := R) H U a b (insert (b, j) U) a = 1 := by
          simp only [elemCoboundary, true_and]
          exact ite_eq_left ⟨j, hj, rfl⟩
        rw [h1, one_smul]
        exact fun h0 => by
          rename_i hne0
          exact hne0 h0
      · have hex : ∃ j' ∈ H \ matchRan U, insert (b, j) U = insert (b, j') U := ⟨j, hj, rfl⟩
        have hspec := (Classical.choose_spec hex).2
        have hbj : (b, Classical.choose hex) ∈ insert (b, j) U :=
          (Finset.ext_iff.1 hspec _).2 (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.1 hbj with hEq | hmemU
        · exact (Prod.mk.inj hEq).2
        · exact absurd (mem_matchDom.2 ⟨_, hmemU⟩) (hU.2.1 ▸ hbnot)
    · intro S _ hne
      have hex : ∃ j ∈ H \ matchRan U, S = insert (b, j) U := by
        by_contra h
        apply hne
        simp only [elemCoboundary, true_and, hab, false_and, ↓reduceIte, ite_eq_right h, zero_smul]
      have h1 : elemCoboundary (R := R) H U a b S a = 1 := by
        simp only [elemCoboundary, true_and]
        exact ite_eq_left hex
      calc elemCoboundary (R := R) H U a b S a • pigeonVec (R := R) H S a
          = (1 : R) • pigeonVec (R := R) H S a := by rw [h1]
        _ = pigeonVec (R := R) H S a := one_smul _ _
        _ = _ := by congr 1; exact (Classical.choose_spec hex).2
  have htermB : ∑ S ∈ ((P ×ˢ H).powerset).filter (IsMatchOn (P.erase b) H),
      elemCoboundary (R := R) H U a b S b • pigeonVec (R := R) H S b =
      - ∑ j ∈ H \ matchRan U, pigeonVec (R := R) H (insert (a, j) U) b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun S _ _ => ?_) ?_ ?_ ?_ ?_
    · exact Classical.choose (show ∃ j, j ∈ H \ matchRan U ∧ S = insert (a, j) U by
        by_contra h
        rename_i hne
        apply hne
        simp only [elemCoboundary, hab.symm, false_and, ↓reduceIte, true_and, ite_eq_right h,
          zero_smul])
    · intro S _ hne
      have hex : ∃ j ∈ H \ matchRan U, S = insert (a, j) U := by
        by_contra h
        apply hne
        simp only [elemCoboundary, hab.symm, false_and, ↓reduceIte, true_and, ite_eq_right h,
          zero_smul]
      exact (Classical.choose_spec hex).1
    · intro S₁ _ hne₁ S₂ _ hne₂ hEq
      have hex₁ : ∃ j ∈ H \ matchRan U, S₁ = insert (a, j) U := by
        by_contra h
        apply hne₁
        simp only [elemCoboundary, hab.symm, false_and, ↓reduceIte, true_and, ite_eq_right h,
          zero_smul]
      have hex₂ : ∃ j ∈ H \ matchRan U, S₂ = insert (a, j) U := by
        by_contra h
        apply hne₂
        simp only [elemCoboundary, hab.symm, false_and, ↓reduceIte, true_and, ite_eq_right h,
          zero_smul]
      rw [(Classical.choose_spec hex₁).2, (Classical.choose_spec hex₂).2, hEq]
    · intro j hj hne0
      obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
      have hcomm : (P.erase a).erase b = (P.erase b).erase a := Finset.erase_right_comm
      have hanot : a ∉ (P.erase b).erase a := Finset.notMem_erase _ _
      have hins := (hcomm ▸ hU).insert hanot hjH hjn
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab, ha⟩)] at hins
      refine ⟨insert (a, j) U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (hins.subset_product.trans
          (Finset.product_subset_product (Finset.erase_subset _ _) le_rfl)),
        hins⟩, ?_, ?_⟩
      · have hneg1 : elemCoboundary (R := R) H U a b (insert (a, j) U) b = -1 := by
          unfold elemCoboundary
          rw [ite_eq_right (fun h => hab h.1.symm), ite_eq_left ⟨rfl, j, hj, rfl⟩]
        rw [hneg1, neg_one_smul]
        exact hne0
      · have hex : ∃ j' ∈ H \ matchRan U, insert (a, j) U = insert (a, j') U := ⟨j, hj, rfl⟩
        have hspec := (Classical.choose_spec hex).2
        have haj : (a, Classical.choose hex) ∈ insert (a, j) U :=
          (Finset.ext_iff.1 hspec _).2 (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.1 haj with hEq | hmemU
        · exact (Prod.mk.inj hEq).2
        · exact absurd (mem_matchDom.2 ⟨_, hmemU⟩) ((hcomm ▸ hU).2.1 ▸ hanot)
    · intro S _ hne
      have hex : ∃ j ∈ H \ matchRan U, S = insert (a, j) U := by
        by_contra h
        apply hne
        simp only [elemCoboundary, hab.symm, false_and, ↓reduceIte, true_and, ite_eq_right h,
          zero_smul]
      have hneg1 : elemCoboundary (R := R) H U a b S b = -1 := by
        unfold elemCoboundary
        rw [ite_eq_right (fun h => hab h.1.symm), ite_eq_left ⟨rfl, hex⟩]
      calc elemCoboundary (R := R) H U a b S b • pigeonVec (R := R) H S b
          = (-1 : R) • pigeonVec (R := R) H S b := by rw [hneg1]
        _ = - pigeonVec (R := R) H S b := neg_one_smul _ _
        _ = _ := by congr 2; exact (Classical.choose_spec hex).2
  rw [htermA, htermB]
  -- Expand both sums of `pigeonVec` and cancel the double sum over distinct pairs `j₁ ≠ j₂`
  simp only [pigeonVec, Finset.sum_sub_distrib]
  have hdouble :
      ∑ j₁ ∈ H \ matchRan U, ∑ j₂ ∈ H \ matchRan (insert (b, j₁) U),
        (Finsupp.single (insert (a, j₂) (insert (b, j₁) U)) (1 : R)) =
      ∑ j₁ ∈ H \ matchRan U, ∑ j₂ ∈ H \ matchRan (insert (a, j₁) U),
        (Finsupp.single (insert (b, j₂) (insert (a, j₁) U)) (1 : R)) := by
    have hsdiff (x : ι) (j₁ : κ) :
        H \ matchRan (insert (x, j₁) U) = (H \ matchRan U).erase j₁ := by
      ext j
      simp only [Finset.mem_sdiff, matchRan_insert, Finset.mem_insert, not_or, Finset.mem_erase]
      tauto
    have her (j₁ : κ) (f : κ → MatchVec R ι κ) :
        ∑ j₂ ∈ (H \ matchRan U).erase j₁, f j₂ =
          ∑ j₂ ∈ H \ matchRan U, if j₂ ≠ j₁ then f j₂ else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    simp only [hsdiff, her]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    by_cases h12 : j₁ = j₂
    · simp [h12]
    · simp only [h12, Ne.symm h12, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Finset.insert_comm]
  rw [hdouble]
  abel

private theorem eval_pigeonVec_mem_matchingIdeal_of_coboundary {P Q : Finset ι} {H : Finset κ}
    {d : ℕ} (hQP : Q ⊆ P) (hQcard : Q.card = d) {c : Cochain R ι κ}
    (hc : c ∈ coboundarySubmodule R Q H) :
    ∑ x ∈ Q, ∑ S ∈ ((Q ×ˢ H).powerset).filter (IsMatchOn (Q.erase x) H),
      c S x • pigeonVec (R := R) H S x ∈ matchingIdeal R P H (d - 1) := by
  unfold coboundarySubmodule at hc
  refine Submodule.span_induction
    (p := fun (f : Cochain R ι κ) _ =>
      ∑ x ∈ Q, ∑ S ∈ ((Q ×ˢ H).powerset).filter (IsMatchOn (Q.erase x) H),
        f S x • pigeonVec (R := R) H S x ∈ matchingIdeal R P H (d - 1)) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨a, ha, b, hb, hab, U, hU, rfl⟩
    rw [elemCoboundary_eval_pigeonVec ha hb hab hU]
    have hUcard : U.card = d - 2 := by
      rw [hU.card_eq, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hQcard]
      omega
    have hQge2 : 2 ≤ d := by
      have : ({a, b} : Finset ι) ⊆ Q :=
        Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
      have h2 := Finset.card_le_card this
      rw [Finset.card_pair hab, hQcard] at h2
      exact h2
    have hUdom : matchDom U ⊆ P :=
      hU.2.1.symm ▸ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hQP
    have hb_mem : b ∈ P \ matchDom U :=
      Finset.mem_sdiff.2 ⟨hQP hb, hU.2.1 ▸ Finset.notMem_erase _ _⟩
    have ha_mem : a ∈ P \ matchDom U :=
      Finset.mem_sdiff.2 ⟨hQP ha, by
        rw [hU.2.1, Finset.erase_right_comm]; exact Finset.notMem_erase _ _⟩
    exact Submodule.sub_mem _
      (pigeonVec_mem_matchingIdeal hU.1 hUdom hU.2.2 (by omega) ha_mem)
      (pigeonVec_mem_matchingIdeal hU.1 hUdom hU.2.2 (by omega) hb_mem)
  · simp
  · intro f g _ _ hf hg
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact Submodule.add_mem _ hf hg
  · intro r f _ hf
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
    exact Submodule.smul_mem _ r hf

/-- **Degree drop for the matching ideal**: if `2 * d ≤ H.card + 1` with `1 ≤ d`, any element of
`matchingIdeal R P H d` supported entirely on matchings of size at most `d - 1` already lies in
`matchingIdeal R P H (d - 1)`. -/
theorem mem_matchingIdeal_of_card_le {P : Finset ι} {H : Finset κ} {d : ℕ}
    (hd1 : 1 ≤ d) (hdH : 2 * d ≤ H.card + 1) {x : MatchVec R ι κ}
    (hx : x ∈ matchingIdeal R P H d) (hcard : ∀ T ∈ x.support, T.card ≤ d - 1) :
    x ∈ matchingIdeal R P H (d - 1) := by
  -- Decompose `x = y + ∑ c(S, a) • pigeonVec H S a` with `y ∈ matchingIdeal R P H (d - 1)`
  have hdecomp : ∃ y ∈ matchingIdeal R P H (d - 1), ∃ c : Cochain R ι κ,
      (∀ S a, c S a ≠ 0 → IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧
        S.card = d - 1 ∧ a ∈ P \ matchDom S) ∧
      x = y + ∑ a ∈ P, ∑ S ∈ ((P ×ˢ H).powerset).filter
          (fun S => IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧ S.card = d - 1 ∧
            a ∈ P \ matchDom S), c S a • pigeonVec H S a := by
    refine Submodule.span_induction
      (p := fun z _ => ∃ y ∈ matchingIdeal R P H (d - 1), ∃ c : Cochain R ι κ,
        (∀ S a, c S a ≠ 0 → IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧
          S.card = d - 1 ∧ a ∈ P \ matchDom S) ∧
        z = y + ∑ a ∈ P, ∑ S ∈ ((P ×ˢ H).powerset).filter
            (fun S => IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧ S.card = d - 1 ∧
              a ∈ P \ matchDom S), c S a • pigeonVec H S a) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨S, a, hS, hdom, hran, hScard, ha, rfl⟩
      by_cases hlt : S.card < d - 1
      · refine ⟨pigeonVec H S a, pigeonVec_mem_matchingIdeal hS hdom hran hlt ha, 0,
          fun _ _ h => absurd rfl h, by simp⟩
      · have heq : S.card = d - 1 := by omega
        let c : Cochain R ι κ := fun S' a' => if S' = S ∧ a' = a then 1 else 0
        refine ⟨0, Submodule.zero_mem _, c, fun S' a' hne => ?_, ?_⟩
        · simp only [c] at hne
          split_ifs at hne with h
          · exact h.1 ▸ h.2 ▸ ⟨hS, hdom, hran, heq, ha⟩
          · exact absurd rfl hne
        · rw [zero_add]
          have haP : a ∈ P := (Finset.mem_sdiff.1 ha).1
          have hSsub : S ⊆ P ×ˢ H := fun ⟨i, j⟩ hij =>
            Finset.mem_product.2 ⟨hdom (mem_matchDom.2 ⟨j, hij⟩), hran (mem_matchRan.2 ⟨i, hij⟩)⟩
          have hSmem : S ∈ ((P ×ˢ H).powerset).filter
              (fun S => IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧ S.card = d - 1 ∧
                a ∈ P \ matchDom S) :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSsub, hS, hdom, hran, heq, ha⟩
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single S]
            · simp [c]
            · intro S' _ hne; simp [c, hne]
            · intro hnot; exact absurd hSmem hnot
          · intro a' _ hne
            exact Finset.sum_eq_zero fun S' _ => by simp [c, hne]
          · intro hnot; exact absurd haP hnot
    · exact ⟨0, Submodule.zero_mem _, 0, fun _ _ h => absurd rfl h, by simp⟩
    · rintro z₁ z₂ _ _ ⟨y₁, hy₁, c₁, hc₁, rfl⟩ ⟨y₂, hy₂, c₂, hc₂, rfl⟩
      refine ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, c₁ + c₂, fun S a hne => ?_, ?_⟩
      · by_cases h1 : c₁ S a = 0
        · exact hc₂ S a (by simpa [h1] using hne)
        · exact hc₁ S a h1
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
    · rintro r z _ ⟨y, hy, c, hc, rfl⟩
      refine ⟨r • y, Submodule.smul_mem _ r hy, r • c,
        fun S a hne => hc S a fun h0 => hne (by simp [h0]), ?_⟩
      simp only [smul_add, Pi.smul_apply, smul_assoc, Finset.smul_sum]
  obtain ⟨y, hy, c, hc_supp, hx_eq⟩ := hdecomp
  -- Every generator of `matchingIdeal R P H (d - 1)` is supported on matchings of size `≤ d - 1`
  have hy_card : ∀ T, y T ≠ 0 → T.card ≤ d - 1 := by
    refine Submodule.span_induction (p := fun z _ => ∀ T, z T ≠ 0 → T.card ≤ d - 1) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨S, a, hS, _, _, hScard, ha, rfl⟩ T hT
      simp only [pigeonVec, Finsupp.sub_apply, finsupp_finset_sum_apply, Finsupp.single_apply] at hT
      by_cases hTS : S = T
      · subst hTS; omega
      · rw [ite_eq_right hTS, zero_sub, neg_ne_zero] at hT
        obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
        have hEq : insert (a, j) S = T := by
          by_contra hneq; exact hjne (ite_eq_right hneq)
        rw [← hEq]
        have := Finset.card_insert_le (a, j) S
        omega
    · intro _ h; exact absurd rfl h
    · intro z₁ z₂ _ _ h₁ h₂ T hT
      by_cases h0 : z₁ T = 0
      · exact h₂ T (by simpa [h0] using hT)
      · exact h₁ T h0
    · intro r z _ hz T hT
      exact hz T fun h0 => hT (by simp [h0])
  -- Regroup the top-layer sum by `d`-element pigeon sets `Q ⊆ P`
  let Qsets : Finset (Finset ι) := P.powersetCard d
  let cQ (Q : Finset ι) : Cochain R ι κ := fun S a =>
    if a ∈ Q ∧ IsMatchOn (Q.erase a) H S then c S a else 0
  have hsum_regroup :
      ∑ a ∈ P, ∑ S ∈ ((P ×ˢ H).powerset).filter
          (fun S => IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧ S.card = d - 1 ∧
            a ∈ P \ matchDom S), c S a • pigeonVec (R := R) H S a =
      ∑ Q ∈ Qsets, ∑ a ∈ Q, ∑ S ∈ ((Q ×ˢ H).powerset).filter (IsMatchOn (Q.erase a) H),
        cQ Q S a • pigeonVec (R := R) H S a := by
    -- Both sides equal the sum over valid pairs `(a, S)` with `Q = insert a (matchDom S)`
    have hL : ∑ a ∈ P, ∑ S ∈ ((P ×ˢ H).powerset).filter
          (fun S => IsMatching S ∧ matchDom S ⊆ P ∧ matchRan S ⊆ H ∧ S.card = d - 1 ∧
            a ∈ P \ matchDom S), c S a • pigeonVec (R := R) H S a =
        ∑ p ∈ (P ×ˢ (P ×ˢ H).powerset).filter (fun p => IsMatching p.2 ∧ matchDom p.2 ⊆ P ∧
          matchRan p.2 ⊆ H ∧ p.2.card = d - 1 ∧ p.1 ∈ P \ matchDom p.2),
          c p.2 p.1 • pigeonVec (R := R) H p.2 p.1 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
    have hR : ∑ Q ∈ Qsets, ∑ a ∈ Q, ∑ S ∈ ((Q ×ˢ H).powerset).filter (IsMatchOn (Q.erase a) H),
          cQ Q S a • pigeonVec (R := R) H S a =
        ∑ Q ∈ Qsets, ∑ p ∈ (P ×ˢ (P ×ˢ H).powerset).filter (fun p =>
          p.1 ∈ Q ∧ IsMatchOn (Q.erase p.1) H p.2),
          c p.2 p.1 • pigeonVec (R := R) H p.2 p.1 := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQP : Q ⊆ P := (Finset.mem_powersetCard.1 hQ).1
      rw [Finset.sum_filter, Finset.sum_product]
      rw [← Finset.sum_subset hQP (fun a _ haQ => by
        refine Finset.sum_eq_zero fun S _ => ?_
        simp [haQ])]
      refine Finset.sum_congr rfl fun a haQ => ?_
      rw [Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.powerset_mono.2 (Finset.product_subset_product hQP le_rfl))
        (fun S _ hSnot => by
          rw [ite_eq_right]
          rintro ⟨_, hSm⟩
          exact hSnot (Finset.mem_powerset.2
            (hSm.subset_product.trans
              (Finset.product_subset_product (Finset.erase_subset _ _) le_rfl))))]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hSm : IsMatchOn (Q.erase a) H S
      · simp [cQ, haQ, hSm]
      · simp [hSm]
    rw [hL, hR]
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · rintro ⟨Q, a, S⟩ hx
      simp only [Finset.mem_sigma, Qsets, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_product, Finset.mem_powerset] at hx ⊢
      obtain ⟨⟨hQP, hQcard⟩, ⟨⟨haP, hSsub⟩, haQ, hSm⟩⟩ := hx
      refine ⟨⟨haP, hSsub⟩, hSm.1, hSm.2.1 ▸ (Finset.erase_subset a Q).trans hQP, hSm.2.2, ?_,
        Finset.mem_sdiff.2 ⟨haP, hSm.2.1 ▸ Finset.notMem_erase a Q⟩⟩
      rw [hSm.card_eq, Finset.card_erase_of_mem haQ, hQcard]
    · rintro ⟨Q₁, a₁, S₁⟩ hx₁ ⟨Q₂, a₂, S₂⟩ hx₂ hEq
      dsimp at hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
      have h1 : Q₁ = insert a₁ (matchDom S₁) := by
        rw [hx₁.2.2.2.2.1, Finset.insert_erase hx₁.2.2.1]
      have h2 : Q₂ = insert a₁ (matchDom S₁) := by
        rw [hx₂.2.2.2.2.1, Finset.insert_erase hx₂.2.2.1]
      exact Sigma.ext (h1.trans h2.symm) (heq_of_eq rfl)
    · rintro ⟨a, S⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      obtain ⟨⟨haP, hSsub⟩, hS, hdom, hran, hScard, ha⟩ := hp
      have ha_not : a ∉ matchDom S := (Finset.mem_sdiff.1 ha).2
      let Q := insert a (matchDom S)
      have hQmem : Q ∈ Qsets := Finset.mem_powersetCard.2
        ⟨Finset.insert_subset_iff.2 ⟨haP, hdom⟩, by
          rw [Finset.card_insert_of_notMem ha_not, hS.card_matchDom, hScard]; omega⟩
      have hQer : Q.erase a = matchDom S := Finset.erase_insert ha_not
      refine ⟨⟨Q, a, S⟩, Finset.mem_sigma.2 ⟨hQmem, Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨haP, Finset.mem_powerset.2 hSsub⟩, Finset.mem_insert_self _ _,
          ⟨hS, hQer.symm, hran⟩⟩⟩, rfl⟩
    · intro _ _; rfl
  -- Show each `cQ Q` is a cocycle on `(Q, H)` using matchings `T` of size `d`
  have hcQ_coc : ∀ Q ∈ Qsets, IsCocycle Q H (cQ Q) := by
    intro Q hQ T hT
    have hQP : Q ⊆ P := (Finset.mem_powersetCard.1 hQ).1
    have hQcard : Q.card = d := (Finset.mem_powersetCard.1 hQ).2
    have hTcard : T.card = d := hT.card_eq.trans hQcard
    have hxT : x T = 0 := by
      by_contra hne
      have := hcard T (Finsupp.mem_support_iff.2 hne)
      omega
    have hyT : y T = 0 := by
      by_contra hne
      have := hy_card T hne
      omega
    have htopT : (∑ Q' ∈ Qsets, ∑ a ∈ Q',
        ∑ S ∈ ((Q' ×ˢ H).powerset).filter (IsMatchOn (Q'.erase a) H),
          cQ Q' S a • pigeonVec (R := R) H S a) T = 0 := by
      have := congrArg (fun v : MatchVec R ι κ => v T) (hx_eq.trans (by rw [hsum_regroup]))
      simpa [hxT, hyT] using this.symm
    simp only [finsupp_finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at htopT
    -- `pigeonVec H S a T` is `-1` iff `Q' = Q` and `S = T.filter (·.1 ≠ a)`, else `0`
    have hpv_eval : ∀ Q' ∈ Qsets, ∀ a ∈ Q',
        ∀ S ∈ ((Q' ×ˢ H).powerset).filter (IsMatchOn (Q'.erase a) H),
        pigeonVec (R := R) H S a T =
          if Q' = Q ∧ S = T.filter (·.1 ≠ a) then -1 else 0 := by
      intro Q' hQ' a haQ' S hSmem
      have hSm := (Finset.mem_filter.1 hSmem).2
      have hScard : S.card = d - 1 := by
        rw [hSm.card_eq, Finset.card_erase_of_mem haQ', (Finset.mem_powersetCard.1 hQ').2]
      have hST_ne : S ≠ T := fun e => by have := congrArg Finset.card e; omega
      simp only [pigeonVec, Finsupp.sub_apply, finsupp_finset_sum_apply, Finsupp.single_apply,
        ite_eq_right hST_ne, zero_sub]
      by_cases hcond : Q' = Q ∧ S = T.filter (·.1 ≠ a)
      · obtain ⟨rfl, rfl⟩ := hcond
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have haT : a ∈ matchDom T := hT.2.1.symm ▸ haQ'
        obtain ⟨j, hjmem⟩ := mem_matchDom.1 haT
        have hjH : j ∈ H := hT.2.2 (mem_matchRan.2 ⟨a, hjmem⟩)
        have hSer : T.filter (·.1 ≠ a) = T.erase (a, j) := hT.1.filter_fst_ne_eq_erase hjmem
        have hjn : j ∉ matchRan (T.filter (·.1 ≠ a)) := by
          rw [hSer, hT.1.matchRan_erase hjmem]
          exact Finset.notMem_erase _ _
        rw [Finset.sum_eq_single j]
        · rw [hSer, Finset.insert_erase hjmem, ite_eq_left rfl]
        · intro j' _ hjne
          refine ite_eq_right fun hEq => hjne ?_
          have h1 : (a, j') ∈ T := hEq ▸ Finset.mem_insert_self _ _
          exact hT.1.1 (a, j') h1 (a, j) hjmem rfl
        · intro hnot; exact absurd (Finset.mem_sdiff.2 ⟨hjH, hjn⟩) hnot
      · rw [ite_eq_right hcond, neg_eq_zero]
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hEq => hcond ?_
        have ha_not : a ∉ matchDom S := hSm.2.1 ▸ Finset.notMem_erase a Q'
        have hSeq : S = T.filter (·.1 ≠ a) := by
          rw [← hEq, IsMatching.filter_fst_ne_insert_same ha_not]
        have hQeq : Q' = Q := by
          have := congrArg matchDom hEq
          rw [matchDom_insert, hSm.2.1, Finset.insert_erase haQ', hT.2.1] at this
          exact this
        exact ⟨hQeq, hSeq⟩
    have hreduce : (∑ Q' ∈ Qsets, ∑ a ∈ Q',
        ∑ S ∈ ((Q' ×ˢ H).powerset).filter (IsMatchOn (Q'.erase a) H),
          cQ Q' S a * pigeonVec H S a T) = - ∑ a ∈ Q, cQ Q (T.filter (·.1 ≠ a)) a := by
      rw [← Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single Q]
      · refine Finset.sum_congr rfl fun a haQ => ?_
        have hTa := hT.filter_fst_ne a
        have hTamem : T.filter (·.1 ≠ a) ∈ ((Q ×ˢ H).powerset).filter (IsMatchOn (Q.erase a) H) :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2
            (hTa.subset_product.trans
              (Finset.product_subset_product (Finset.erase_subset _ _) le_rfl)),
            hTa⟩
        rw [Finset.sum_eq_single (T.filter (·.1 ≠ a))]
        · rw [hpv_eval Q hQ a haQ _ hTamem, ite_eq_left ⟨rfl, rfl⟩, mul_neg_one]
        · intro S hS hSne
          rw [hpv_eval Q hQ a haQ S hS, ite_eq_right (fun h => hSne h.2), mul_zero]
        · intro hnot; exact absurd hTamem hnot
      · intro Q' hQ' hQne
        exact Finset.sum_eq_zero fun a haQ' => Finset.sum_eq_zero fun S hS => by
          rw [hpv_eval Q' hQ' a haQ' S hS, ite_eq_right (fun h => hQne h.1), mul_zero]
      · intro hnot; exact absurd hQ hnot
    rw [hreduce, neg_eq_zero] at htopT
    exact htopT
  -- Apply `cocycle_mem_coboundarySubmodule` to each `cQ Q`
  rw [hx_eq, hsum_regroup]
  refine Submodule.add_mem _ hy (Submodule.sum_mem _ fun Q hQ => ?_)
  have hQP : Q ⊆ P := (Finset.mem_powersetCard.1 hQ).1
  have hQcard : Q.card = d := (Finset.mem_powersetCard.1 hQ).2
  have hcQ_supp : IsSupportedOn Q H (cQ Q) := by
    intro S a hne
    simp only [cQ] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  exact eval_pigeonVec_mem_matchingIdeal_of_coboundary hQP hQcard
    (cocycle_mem_coboundarySubmodule d Q H (cQ Q) hQcard hdH hcQ_supp (hcQ_coc Q hQ))

/-- **Non-triviality of the matching ideal**: over any nontrivial commutative ring `R`, whenever
`2 * d ≤ H.card + 1`, the empty matching `e_∅` does not lie in `matchingIdeal R P H d`. -/
theorem single_empty_notMem_matchingIdeal [Nontrivial R] {P : Finset ι} {H : Finset κ} :
    ∀ {d : ℕ}, 2 * d ≤ H.card + 1 →
      Finsupp.single (∅ : Finset (ι × κ)) (1 : R) ∉ matchingIdeal R P H d
  | 0, _, hmem => by
    rw [matchingIdeal_zero, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : MatchVec R ι κ => v ∅) hmem
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at h0
    exact one_ne_zero h0
  | d + 1, hdH, hmem => by
    have hdrop : Finsupp.single (∅ : Finset (ι × κ)) (1 : R) ∈ matchingIdeal R P H d :=
      mem_matchingIdeal_of_card_le (by omega) hdH hmem fun T hT => by
        have hT0 : T = ∅ :=
          Finset.mem_singleton.1
            (Finsupp.support_single_subset (a := (∅ : Finset (ι × κ))) (b := (1 : R)) hT)
        simp [hT0]
    exact single_empty_notMem_matchingIdeal (d := d) (by omega) hdrop

/-- Action of `mulMatch v` on a single `pigeonVec H S a` generator. -/
private theorem mulMatch_pigeonVec_cases {P : Finset ι} {H : Finset κ} {v : ι × κ}
    {S : Finset (ι × κ)} {a : ι} (hS : IsMatching S)
    (ha : a ∈ P \ matchDom S) (hvH : v.2 ∈ H) :
    (v ∈ S ∧ mulMatch v (pigeonVec (R := R) H S a) = pigeonVec H S a) ∨
    (mulMatch v (pigeonVec (R := R) H S a) = 0) ∨
    (v.1 ∉ matchDom S ∧ v.2 ∉ matchRan S ∧ v.1 ≠ a ∧
      mulMatch v (pigeonVec (R := R) H S a) = pigeonVec H (insert v S) a) := by
  classical
  have ha_not : a ∉ matchDom S := (Finset.mem_sdiff.1 ha).2
  by_cases hvS : v ∈ S
  · left
    refine ⟨hvS, ?_⟩
    rw [pigeonVec, map_sub, map_sum, mulMatch_single, Finset.insert_eq_of_mem hvS, ite_eq_left hS]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hjH, hjn⟩ := Finset.mem_sdiff.1 hj
    have hvins : v ∈ insert (a, j) S := Finset.mem_insert_of_mem hvS
    have hm : IsMatching (insert (a, j) S) := hS.insert_of_notMem ha_not hjn
    rw [mulMatch_single, Finset.insert_eq_of_mem hvins, ite_eq_left hm]
  · by_cases hvdom : v.1 ∈ matchDom S ∨ v.2 ∈ matchRan S
    · right; left
      have hnotS : ¬ IsMatching (insert v S) := by
        intro hm
        rcases hvdom with h1 | h2
        · obtain ⟨j, hj⟩ := mem_matchDom.1 h1
          have hEq : v.2 = j := hm.1 v (Finset.mem_insert_self _ _) (v.1, j)
            (Finset.mem_insert_of_mem hj) rfl
          have hvEq : v = (v.1, j) := Prod.ext rfl hEq
          exact hvS (hvEq ▸ hj)
        · obtain ⟨i, hi⟩ := mem_matchRan.1 h2
          have hEq : v.1 = i := hm.2 v (Finset.mem_insert_self _ _) (i, v.2)
            (Finset.mem_insert_of_mem hi) rfl
          have hvEq : v = (i, v.2) := Prod.ext hEq rfl
          exact hvS (hvEq ▸ hi)
      rw [pigeonVec, map_sub, map_sum, mulMatch_single, ite_eq_right hnotS, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mulMatch_single, ite_eq_right]
      exact fun hm => hnotS (hm.subset (Finset.insert_subset_insert v (Finset.subset_insert _ _)))
    · push Not at hvdom
      obtain ⟨hv1, hv2⟩ := hvdom
      by_cases hva : v.1 = a
      · right; left
        have hm0 : IsMatching (insert v S) := hS.insert_of_notMem hv1 hv2
        rw [pigeonVec, map_sub, map_sum, mulMatch_single, ite_eq_left hm0]
        have hv2mem : v.2 ∈ H \ matchRan S := Finset.mem_sdiff.2 ⟨hvH, hv2⟩
        rw [Finset.sum_eq_single v.2]
        · have hv_eq : (a, v.2) = v := Prod.ext hva.symm rfl
          rw [hv_eq, mulMatch_single, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _),
            ite_eq_left hm0, sub_self]
        · intro j _ hne
          rw [mulMatch_single, ite_eq_right]
          intro hm
          exact hne (hm.1 (a, j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) v
            (Finset.mem_insert_self _ _) hva.symm)
        · intro hnot; exact absurd hv2mem hnot
      · right; right
        refine ⟨hv1, hv2, hva, ?_⟩
        have hm0 : IsMatching (insert v S) := hS.insert_of_notMem hv1 hv2
        rw [pigeonVec, pigeonVec, map_sub, map_sum, mulMatch_single, ite_eq_left hm0]
        congr 1
        have hsdiff : H \ matchRan (insert v S) = (H \ matchRan S).erase v.2 := by
          ext j
          simp only [Finset.mem_sdiff, matchRan_insert, Finset.mem_insert, not_or, Finset.mem_erase]
          tauto
        rw [hsdiff, ← Finset.sum_erase_add _ _ (Finset.mem_sdiff.2 ⟨hvH, hv2⟩)]
        have hkill : mulMatch v (Finsupp.single (insert (a, v.2) S) (1 : R)) = 0 := by
          rw [mulMatch_single, ite_eq_right]
          intro hm
          exact hva (hm.2 v (Finset.mem_insert_self _ _) (a, v.2)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) rfl)
        rw [hkill, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ v.2 := Finset.ne_of_mem_erase hj
        have hjn : j ∉ matchRan S := (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hj)).2
        have hjn' : j ∉ matchRan (insert v S) := by
          rw [matchRan_insert, Finset.mem_insert, not_or]
          exact ⟨hjne, hjn⟩
        have ha_not' : a ∉ matchDom (insert v S) := by
          rw [matchDom_insert, Finset.mem_insert, not_or]
          exact ⟨Ne.symm hva, ha_not⟩
        have hm1 : IsMatching (insert v (insert (a, j) S)) := by
          rw [Finset.insert_comm]
          exact hm0.insert_of_notMem ha_not' hjn'
        rw [mulMatch_single, ite_eq_left hm1, Finset.insert_comm]

/-- **Variable-multiplication closure (degree `< d` version)**: multiplying any element of
`matchingIdeal R P H (d - 1)` by a variable `v ∈ P ×ˢ H` stays in `matchingIdeal R P H d`. -/
theorem mulMatch_mem_matchingIdeal_of_lt {P : Finset ι} {H : Finset κ} {d : ℕ} {v : ι × κ}
    (hvP : v.1 ∈ P) (hvH : v.2 ∈ H) {x : MatchVec R ι κ}
    (hx : x ∈ matchingIdeal R P H (d - 1)) :
    mulMatch v x ∈ matchingIdeal R P H d := by
  refine Submodule.span_induction
    (p := fun z _ => mulMatch v z ∈ matchingIdeal R P H d) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨S, a, hS, hdom, hran, hcard, ha, rfl⟩
    rcases mulMatch_pigeonVec_cases (R := R) hS ha hvH with
      ⟨_, heq⟩ | heq | ⟨hv1, hv2, hva, heq⟩
    · rw [heq]
      exact pigeonVec_mem_matchingIdeal hS hdom hran (by omega) ha
    · rw [heq]
      exact Submodule.zero_mem _
    · rw [heq]
      have hdom' : matchDom (insert v S) ⊆ P := by
        rw [matchDom_insert]; exact Finset.insert_subset_iff.2 ⟨hvP, hdom⟩
      have hran' : matchRan (insert v S) ⊆ H := by
        rw [matchRan_insert]; exact Finset.insert_subset_iff.2 ⟨hvH, hran⟩
      have ha' : a ∈ P \ matchDom (insert v S) := by
        rw [Finset.mem_sdiff, matchDom_insert, Finset.mem_insert, not_or]
        exact ⟨(Finset.mem_sdiff.1 ha).1, Ne.symm hva, (Finset.mem_sdiff.1 ha).2⟩
      have hcard' : (insert v S).card < d := by
        have := Finset.card_insert_le v S; omega
      exact pigeonVec_mem_matchingIdeal (hS.insert_of_notMem hv1 hv2) hdom' hran' hcard' ha'
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

private theorem eval_pigeonVec_insert_mem_matchingIdeal_of_coboundary {P Q : Finset ι}
    {H : Finset κ} {d : ℕ} {v : ι × κ} (hvP : v.1 ∈ P) (hvH : v.2 ∈ H)
    (hQP' : Q ⊆ P.erase v.1) (hQcard : Q.card = d) {c : Cochain R ι κ}
    (hc : c ∈ coboundarySubmodule R Q (H.erase v.2)) :
    ∑ a ∈ Q, ∑ S ∈ ((Q ×ˢ H.erase v.2).powerset).filter (IsMatchOn (Q.erase a) (H.erase v.2)),
      c S a • pigeonVec (R := R) H (insert v S) a ∈ matchingIdeal R P H d := by
  let P' := P.erase v.1
  let H' := H.erase v.2
  unfold coboundarySubmodule at hc
  refine Submodule.span_induction
    (p := fun (f : Cochain R ι κ) _ =>
      ∑ a ∈ Q, ∑ S ∈ ((Q ×ˢ H').powerset).filter (IsMatchOn (Q.erase a) H'),
        f S a • pigeonVec (R := R) H (insert v S) a ∈ matchingIdeal R P H d) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨a, ha, b, hb, hab, U, hU, rfl⟩
    have hUdom' : matchDom U ⊆ P' :=
      hU.2.1.symm ▸ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hQP'
    have hUdomP : matchDom U ⊆ P := hUdom'.trans (Finset.erase_subset _ _)
    have hv1U : v.1 ∉ matchDom U := fun h => Finset.notMem_erase v.1 P (hUdom' h)
    have hv2U : v.2 ∉ matchRan U := fun h => Finset.notMem_erase v.2 H (hU.2.2 h)
    have hU_mul : mulMatch v (pigeonVec (R := R) H' U a - pigeonVec (R := R) H' U b) =
        pigeonVec (R := R) H (insert v U) a - pigeonVec (R := R) H (insert v U) b := by
      have h1 (x : ι) (hxQ : x ∈ Q) (hx_not : x ∉ matchDom U) :
          mulMatch v (pigeonVec (R := R) H' U x) = pigeonVec (R := R) H (insert v U) x := by
        have hm0 : IsMatching (insert v U) := hU.1.insert_of_notMem hv1U hv2U
        have hvx : v.1 ≠ x := (Finset.ne_of_mem_erase (hQP' hxQ)).symm
        have hsdiff : H \ matchRan (insert v U) = H' \ matchRan U := by
          ext j
          simp only [Finset.mem_sdiff, matchRan_insert, Finset.mem_insert, not_or, H',
            Finset.mem_erase]
          tauto
        rw [pigeonVec, pigeonVec, map_sub, map_sum, mulMatch_single, ite_eq_left hm0, hsdiff]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hjH', hjn⟩ := Finset.mem_sdiff.1 hj
        have hjn' : j ∉ matchRan (insert v U) := by
          rw [matchRan_insert, Finset.mem_insert, not_or]
          exact ⟨Finset.ne_of_mem_erase hjH', hjn⟩
        have hx_not' : x ∉ matchDom (insert v U) := by
          rw [matchDom_insert, Finset.mem_insert, not_or]
          exact ⟨Ne.symm hvx, hx_not⟩
        have hm1 : IsMatching (insert v (insert (x, j) U)) := by
          rw [Finset.insert_comm]
          exact hm0.insert_of_notMem hx_not' hjn'
        rw [mulMatch_single, ite_eq_left hm1, Finset.insert_comm]
      rw [map_sub,
        h1 a ha (by rw [hU.2.1, Finset.erase_right_comm]; exact Finset.notMem_erase _ _),
        h1 b hb (hU.2.1 ▸ Finset.notMem_erase _ _)]
    have hsum_eq : ∑ x ∈ Q, ∑ S ∈ ((Q ×ˢ H').powerset).filter (IsMatchOn (Q.erase x) H'),
        elemCoboundary (R := R) H' U a b S x • pigeonVec (R := R) H (insert v S) x =
        mulMatch v (∑ x ∈ Q, ∑ S ∈ ((Q ×ˢ H').powerset).filter (IsMatchOn (Q.erase x) H'),
          elemCoboundary (R := R) H' U a b S x • pigeonVec (R := R) H' S x) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun S hSmem => ?_
      congr 1
      have hSm := (Finset.mem_filter.1 hSmem).2
      have hv1 : v.1 ∉ matchDom S := fun h =>
        Finset.notMem_erase v.1 P (hQP' (Finset.mem_of_mem_erase (hSm.2.1 ▸ h)))
      have hv2 : v.2 ∉ matchRan S := fun h => Finset.notMem_erase v.2 H (hSm.2.2 h)
      have hvx : v.1 ≠ x := (Finset.ne_of_mem_erase (hQP' hx)).symm
      have hm0 : IsMatching (insert v S) := hSm.1.insert_of_notMem hv1 hv2
      have hsdiff : H \ matchRan (insert v S) = H' \ matchRan S := by
        ext j
        simp only [Finset.mem_sdiff, matchRan_insert, Finset.mem_insert, not_or, H',
          Finset.mem_erase]
        tauto
      rw [pigeonVec, pigeonVec, map_sub, map_sum, mulMatch_single, ite_eq_left hm0, hsdiff]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hjH', hjn⟩ := Finset.mem_sdiff.1 hj
      have hjn' : j ∉ matchRan (insert v S) := by
        rw [matchRan_insert, Finset.mem_insert, not_or]
        exact ⟨Finset.ne_of_mem_erase hjH', hjn⟩
      have hx_not' : x ∉ matchDom (insert v S) := by
        rw [matchDom_insert, Finset.mem_insert, not_or]
        exact ⟨Ne.symm hvx, hSm.2.1 ▸ Finset.notMem_erase _ _⟩
      have hm1 : IsMatching (insert v (insert (x, j) S)) := by
        rw [Finset.insert_comm]
        exact hm0.insert_of_notMem hx_not' hjn'
      rw [mulMatch_single, ite_eq_left hm1, Finset.insert_comm]
    rw [hsum_eq, elemCoboundary_eval_pigeonVec ha hb hab hU, hU_mul]
    have hUcard : U.card = d - 2 := by
      rw [hU.card_eq, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hQcard]
      omega
    have hQge2 : 2 ≤ d := by
      have : ({a, b} : Finset ι) ⊆ Q :=
        Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
      have h2 := Finset.card_le_card this
      rw [Finset.card_pair hab, hQcard] at h2
      exact h2
    have hdom' : matchDom (insert v U) ⊆ P := by
      rw [matchDom_insert]; exact Finset.insert_subset_iff.2 ⟨hvP, hUdomP⟩
    have hran' : matchRan (insert v U) ⊆ H := by
      rw [matchRan_insert]
      exact Finset.insert_subset_iff.2 ⟨hvH, hU.2.2.trans (Finset.erase_subset _ _)⟩
    have hcard' : (insert v U).card < d := by
      have := Finset.card_insert_le v U; omega
    have hb_mem : b ∈ P \ matchDom (insert v U) := by
      rw [Finset.mem_sdiff, matchDom_insert, Finset.mem_insert, not_or]
      exact ⟨Finset.mem_of_mem_erase (hQP' hb), Finset.ne_of_mem_erase (hQP' hb),
        hU.2.1 ▸ Finset.notMem_erase _ _⟩
    have ha_mem : a ∈ P \ matchDom (insert v U) := by
      rw [Finset.mem_sdiff, matchDom_insert, Finset.mem_insert, not_or]
      exact ⟨Finset.mem_of_mem_erase (hQP' ha), Finset.ne_of_mem_erase (hQP' ha),
        by rw [hU.2.1, Finset.erase_right_comm]; exact Finset.notMem_erase _ _⟩
    exact Submodule.sub_mem _
      (pigeonVec_mem_matchingIdeal (hU.1.insert_of_notMem hv1U hv2U) hdom' hran' hcard' ha_mem)
      (pigeonVec_mem_matchingIdeal (hU.1.insert_of_notMem hv1U hv2U) hdom' hran' hcard' hb_mem)
  · simp
  · intro f g _ _ hf hg
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact Submodule.add_mem _ hf hg
  · intro r f _ hf
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
    exact Submodule.smul_mem _ r hf

/-- **Variable-multiplication closure (matching-degree version)**: whenever `2 * d ≤ H.card`
and `v ∈ P ×ˢ H`, if `x ∈ matchingIdeal R P H d` and `mulMatch v x` is supported on matchings of
size at most `d`, then `mulMatch v x ∈ matchingIdeal R P H d` (even if `x` itself has terms of
size `d`). -/
theorem mulMatch_mem_matchingIdeal_of_support_le {P : Finset ι} {H : Finset κ} {d : ℕ}
    {v : ι × κ} (hdH : 2 * d ≤ H.card) (hvP : v.1 ∈ P) (hvH : v.2 ∈ H)
    {x : MatchVec R ι κ} (hx : x ∈ matchingIdeal R P H d)
    (hsupp : ∀ T ∈ (mulMatch v x).support, T.card ≤ d) :
    mulMatch v x ∈ matchingIdeal R P H d := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [matchingIdeal_zero] at hx ⊢
    rw [(Submodule.mem_bot R).1 hx, map_zero]
    exact Submodule.zero_mem _
  let P' := P.erase v.1
  let H' := H.erase v.2
  have hH'card : 2 * d ≤ H'.card + 1 := by
    rw [Finset.card_erase_of_mem hvH]; omega
  -- Decompose `mulMatch v x = y + ∑ c(S, a) • pigeonVec H (insert v S) a`
  -- and `(S, a)` ranging over matchings on `(P', H')` of size `d - 1`
  have hdecomp : ∃ y ∈ matchingIdeal R P H d, ∃ c : Cochain R ι κ,
      (∀ S a, c S a ≠ 0 → IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧
        S.card = d - 1 ∧ a ∈ P' \ matchDom S) ∧
      mulMatch v x = y + ∑ a ∈ P', ∑ S ∈ ((P' ×ˢ H').powerset).filter
          (fun S => IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧ S.card = d - 1 ∧
            a ∈ P' \ matchDom S), c S a • pigeonVec H (insert v S) a := by
    refine Submodule.span_induction
      (p := fun z _ => ∃ y ∈ matchingIdeal R P H d, ∃ c : Cochain R ι κ,
        (∀ S a, c S a ≠ 0 → IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧
          S.card = d - 1 ∧ a ∈ P' \ matchDom S) ∧
        mulMatch v z = y + ∑ a ∈ P', ∑ S ∈ ((P' ×ˢ H').powerset).filter
            (fun S => IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧ S.card = d - 1 ∧
              a ∈ P' \ matchDom S), c S a • pigeonVec H (insert v S) a) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨S, a, hS, hdom, hran, hScard, ha, rfl⟩
      by_cases hlt : S.card < d - 1
      · refine ⟨mulMatch v (pigeonVec H S a),
          mulMatch_mem_matchingIdeal_of_lt hvP hvH
            (pigeonVec_mem_matchingIdeal hS hdom hran hlt ha),
          0, fun _ _ h => absurd rfl h, by simp⟩
      · have heq : S.card = d - 1 := by omega
        rcases mulMatch_pigeonVec_cases (R := R) hS ha hvH with
          ⟨_, hmv⟩ | hmv | ⟨hv1, hv2, hva, hmv⟩
        · refine ⟨pigeonVec H S a, pigeonVec_mem_matchingIdeal hS hdom hran hScard ha, 0,
            fun _ _ h => absurd rfl h, by simp [hmv]⟩
        · refine ⟨0, Submodule.zero_mem _, 0, fun _ _ h => absurd rfl h, by simp [hmv]⟩
        · have hdom' : matchDom S ⊆ P' := fun u hu =>
            Finset.mem_erase.2 ⟨fun e => hv1 (e ▸ hu), hdom hu⟩
          have hran' : matchRan S ⊆ H' := fun j hj =>
            Finset.mem_erase.2 ⟨fun e => hv2 (e ▸ hj), hran hj⟩
          have haP' : a ∈ P' := Finset.mem_erase.2 ⟨Ne.symm hva, (Finset.mem_sdiff.1 ha).1⟩
          have ha' : a ∈ P' \ matchDom S := Finset.mem_sdiff.2 ⟨haP', (Finset.mem_sdiff.1 ha).2⟩
          let c : Cochain R ι κ := fun S' a' => if S' = S ∧ a' = a then 1 else 0
          refine ⟨0, Submodule.zero_mem _, c, fun S' a' hne => ?_, ?_⟩
          · simp only [c] at hne
            split_ifs at hne with h
            · exact h.1 ▸ h.2 ▸ ⟨hS, hdom', hran', heq, ha'⟩
            · exact absurd rfl hne
          · rw [hmv, zero_add]
            have hSsub : S ⊆ P' ×ˢ H' := fun ⟨i, j⟩ hij =>
              Finset.mem_product.2
                ⟨hdom' (mem_matchDom.2 ⟨j, hij⟩), hran' (mem_matchRan.2 ⟨i, hij⟩)⟩
            have hSmem : S ∈ ((P' ×ˢ H').powerset).filter
                (fun S => IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧ S.card = d - 1 ∧
                  a ∈ P' \ matchDom S) :=
              Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSsub, hS, hdom', hran', heq, ha'⟩
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single S]
              · simp [c]
              · intro S' _ hne; simp [c, hne]
              · intro hnot; exact absurd hSmem hnot
            · intro a' _ hne; exact Finset.sum_eq_zero fun S' _ => by simp [c, hne]
            · intro hnot; exact absurd haP' hnot
    · exact ⟨0, Submodule.zero_mem _, 0, fun _ _ h => absurd rfl h, by simp⟩
    · rintro z₁ z₂ _ _ ⟨y₁, hy₁, c₁, hc₁, heq₁⟩ ⟨y₂, hy₂, c₂, hc₂, heq₂⟩
      refine ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, c₁ + c₂, fun S a hne => ?_, ?_⟩
      · by_cases h1 : c₁ S a = 0
        · exact hc₂ S a (by simpa [h1] using hne)
        · exact hc₁ S a h1
      · rw [map_add, heq₁, heq₂]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
    · rintro r z _ ⟨y, hy, c, hc, heq⟩
      refine ⟨r • y, Submodule.smul_mem _ r hy, r • c,
        fun S a hne => hc S a fun h0 => hne (by simp [h0]), ?_⟩
      rw [map_smul, heq]
      simp only [smul_add, Pi.smul_apply, smul_assoc, Finset.smul_sum]
  obtain ⟨y, hy, c, hc_supp, hmv_eq⟩ := hdecomp
  -- `y ∈ matchingIdeal R P H d` is supported on matchings of size `≤ d`
  have hy_card : ∀ T, y T ≠ 0 → T.card ≤ d := by
    refine Submodule.span_induction (p := fun z _ => ∀ T, z T ≠ 0 → T.card ≤ d) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨S, a, hS, _, _, hScard, _, rfl⟩ T hT
      simp only [pigeonVec, Finsupp.sub_apply, finsupp_finset_sum_apply, Finsupp.single_apply] at hT
      by_cases hTS : S = T
      · subst hTS; omega
      · rw [ite_eq_right hTS, zero_sub, neg_ne_zero] at hT
        obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
        have hEq : insert (a, j) S = T := by
          by_contra hneq; exact hjne (ite_eq_right hneq)
        rw [← hEq]
        have := Finset.card_insert_le (a, j) S
        omega
    · intro _ h; exact absurd rfl h
    · intro z₁ z₂ _ _ h₁ h₂ T hT
      by_cases h0 : z₁ T = 0
      · exact h₂ T (by simpa [h0] using hT)
      · exact h₁ T h0
    · intro r z _ hz T hT
      exact hz T fun h0 => hT (by simp [h0])
  -- Regroup the top sum over `Q ∈ P'.powersetCard d`
  let Qsets : Finset (Finset ι) := P'.powersetCard d
  let cQ (Q : Finset ι) : Cochain R ι κ := fun S a =>
    if a ∈ Q ∧ IsMatchOn (Q.erase a) H' S then c S a else 0
  have hsum_regroup :
      ∑ a ∈ P', ∑ S ∈ ((P' ×ˢ H').powerset).filter
          (fun S => IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧ S.card = d - 1 ∧
            a ∈ P' \ matchDom S), c S a • pigeonVec (R := R) H (insert v S) a =
      ∑ Q ∈ Qsets, ∑ a ∈ Q, ∑ S ∈ ((Q ×ˢ H').powerset).filter (IsMatchOn (Q.erase a) H'),
        cQ Q S a • pigeonVec (R := R) H (insert v S) a := by
    have hL : ∑ a ∈ P', ∑ S ∈ ((P' ×ˢ H').powerset).filter
          (fun S => IsMatching S ∧ matchDom S ⊆ P' ∧ matchRan S ⊆ H' ∧ S.card = d - 1 ∧
            a ∈ P' \ matchDom S), c S a • pigeonVec (R := R) H (insert v S) a =
        ∑ p ∈ (P' ×ˢ (P' ×ˢ H').powerset).filter (fun p => IsMatching p.2 ∧ matchDom p.2 ⊆ P' ∧
          matchRan p.2 ⊆ H' ∧ p.2.card = d - 1 ∧ p.1 ∈ P' \ matchDom p.2),
          c p.2 p.1 • pigeonVec (R := R) H (insert v p.2) p.1 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    have hR : ∑ Q ∈ Qsets, ∑ a ∈ Q, ∑ S ∈ ((Q ×ˢ H').powerset).filter (IsMatchOn (Q.erase a) H'),
          cQ Q S a • pigeonVec (R := R) H (insert v S) a =
        ∑ Q ∈ Qsets, ∑ p ∈ (P' ×ˢ (P' ×ˢ H').powerset).filter (fun p =>
          p.1 ∈ Q ∧ IsMatchOn (Q.erase p.1) H' p.2),
          c p.2 p.1 • pigeonVec (R := R) H (insert v p.2) p.1 := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQP' : Q ⊆ P' := (Finset.mem_powersetCard.1 hQ).1
      rw [Finset.sum_filter, Finset.sum_product]
      rw [← Finset.sum_subset hQP' (fun a _ haQ => Finset.sum_eq_zero fun S _ => by simp [haQ])]
      refine Finset.sum_congr rfl fun a haQ => ?_
      rw [Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.powerset_mono.2 (Finset.product_subset_product hQP' le_rfl))
        (fun S _ hSnot => by
          rw [ite_eq_right]
          rintro ⟨_, hSm⟩
          exact hSnot (Finset.mem_powerset.2
            (hSm.subset_product.trans
              (Finset.product_subset_product (Finset.erase_subset _ _) le_rfl))))]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hSm : IsMatchOn (Q.erase a) H' S <;> simp [cQ, haQ, hSm]
    rw [hL, hR]
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · rintro ⟨Q, a, S⟩ hx
      simp only [Finset.mem_sigma, Qsets, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_product, Finset.mem_powerset] at hx ⊢
      obtain ⟨⟨hQP', hQcard⟩, ⟨⟨haP', hSsub⟩, haQ, hSm⟩⟩ := hx
      refine ⟨⟨haP', hSsub⟩, hSm.1, hSm.2.1 ▸ (Finset.erase_subset a Q).trans hQP', hSm.2.2, ?_,
        Finset.mem_sdiff.2 ⟨haP', hSm.2.1 ▸ Finset.notMem_erase a Q⟩⟩
      rw [hSm.card_eq, Finset.card_erase_of_mem haQ, hQcard]
    · rintro ⟨Q₁, a₁, S₁⟩ hx₁ ⟨Q₂, a₂, S₂⟩ hx₂ hEq
      dsimp at hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
      have h1 : Q₁ = insert a₁ (matchDom S₁) := by
        rw [hx₁.2.2.2.2.1, Finset.insert_erase hx₁.2.2.1]
      have h2 : Q₂ = insert a₁ (matchDom S₁) := by
        rw [hx₂.2.2.2.2.1, Finset.insert_erase hx₂.2.2.1]
      exact Sigma.ext (h1.trans h2.symm) (heq_of_eq rfl)
    · rintro ⟨a, S⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      obtain ⟨⟨haP', hSsub⟩, hS, hdom, hran, hScard, ha⟩ := hp
      have ha_not : a ∉ matchDom S := (Finset.mem_sdiff.1 ha).2
      let Q := insert a (matchDom S)
      have hQmem : Q ∈ Qsets := Finset.mem_powersetCard.2
        ⟨Finset.insert_subset_iff.2 ⟨haP', hdom⟩, by
          rw [Finset.card_insert_of_notMem ha_not, hS.card_matchDom, hScard]; omega⟩
      have hQer : Q.erase a = matchDom S := Finset.erase_insert ha_not
      refine ⟨⟨Q, a, S⟩, Finset.mem_sigma.2 ⟨hQmem, Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨haP', Finset.mem_powerset.2 hSsub⟩, Finset.mem_insert_self _ _,
          ⟨hS, hQer.symm, hran⟩⟩⟩, rfl⟩
    · intro _ _; rfl
  -- Each `cQ Q` is a cocycle on `(Q, H')`, read off from matchings `insert v T'` of size `d + 1`
  have hcQ_coc : ∀ Q ∈ Qsets, IsCocycle Q H' (cQ Q) := by
    intro Q hQ T' hT'
    have hQP' : Q ⊆ P' := (Finset.mem_powersetCard.1 hQ).1
    have hQcard : Q.card = d := (Finset.mem_powersetCard.1 hQ).2
    have hv_notT' : v ∉ T' :=
      IsMatching.not_mem_of_notMem_matchDom fun h =>
        Finset.notMem_erase v.1 P (hQP' (hT'.2.1 ▸ h))
    let T := insert v T'
    have hTcard : T.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hv_notT', hT'.card_eq, hQcard]
    have hmvT : mulMatch v x T = 0 := by
      by_contra hne
      have := hsupp T (Finsupp.mem_support_iff.2 hne)
      omega
    have hyT : y T = 0 := by
      by_contra hne
      have := hy_card T hne
      omega
    have htopT : (∑ Q' ∈ Qsets, ∑ a ∈ Q',
        ∑ S ∈ ((Q' ×ˢ H').powerset).filter (IsMatchOn (Q'.erase a) H'),
          cQ Q' S a • pigeonVec (R := R) H (insert v S) a) T = 0 := by
      have := congrArg (fun w : MatchVec R ι κ => w T) (hmv_eq.trans (by rw [hsum_regroup]))
      simpa [hmvT, hyT] using this.symm
    simp only [finsupp_finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at htopT
    have hpv_eval : ∀ Q' ∈ Qsets, ∀ a ∈ Q',
        ∀ S ∈ ((Q' ×ˢ H').powerset).filter (IsMatchOn (Q'.erase a) H'),
        pigeonVec (R := R) H (insert v S) a T =
          if Q' = Q ∧ S = T'.filter (·.1 ≠ a) then -1 else 0 := by
      intro Q' hQ' a haQ' S hSmem
      have hSm := (Finset.mem_filter.1 hSmem).2
      have hQ'P' : Q' ⊆ P' := (Finset.mem_powersetCard.1 hQ').1
      have hv_notS : v ∉ S := IsMatching.not_mem_of_notMem_matchDom fun h =>
        Finset.notMem_erase v.1 P (hQ'P' (Finset.mem_of_mem_erase (hSm.2.1 ▸ h)))
      have hScard : S.card = d - 1 := by
        rw [hSm.card_eq, Finset.card_erase_of_mem haQ', (Finset.mem_powersetCard.1 hQ').2]
      have hvScard : (insert v S).card = d := by
        rw [Finset.card_insert_of_notMem hv_notS, hScard]; omega
      have hvST_ne : insert v S ≠ T := fun e => by have := congrArg Finset.card e; omega
      have hsdiff : H \ matchRan (insert v S) = H' \ matchRan S := by
        ext j
        simp only [Finset.mem_sdiff, matchRan_insert, Finset.mem_insert, not_or, H',
          Finset.mem_erase]
        tauto
      simp only [pigeonVec, Finsupp.sub_apply, finsupp_finset_sum_apply, Finsupp.single_apply,
        ite_eq_right hvST_ne, zero_sub, hsdiff]
      by_cases hcond : Q' = Q ∧ S = T'.filter (·.1 ≠ a)
      · obtain ⟨rfl, rfl⟩ := hcond
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have haT' : a ∈ matchDom T' := hT'.2.1.symm ▸ haQ'
        obtain ⟨j, hjmem⟩ := mem_matchDom.1 haT'
        have hjH' : j ∈ H' := hT'.2.2 (mem_matchRan.2 ⟨a, hjmem⟩)
        have hSer : T'.filter (·.1 ≠ a) = T'.erase (a, j) := hT'.1.filter_fst_ne_eq_erase hjmem
        have hjn : j ∉ matchRan (T'.filter (·.1 ≠ a)) := by
          rw [hSer, hT'.1.matchRan_erase hjmem]
          exact Finset.notMem_erase _ _
        rw [Finset.sum_eq_single j]
        · rw [hSer, Finset.insert_comm, Finset.insert_erase hjmem, ite_eq_left rfl]
        · intro j' _ hjne
          refine ite_eq_right fun hEq => hjne ?_
          have h1 : (a, j') ∈ T := hEq ▸ Finset.mem_insert_self (a, j') _
          rcases Finset.mem_insert.1 h1 with hveq | h1'
          · exact absurd (Prod.mk.inj hveq).1 (Finset.ne_of_mem_erase (hQP' haQ'))
          · exact hT'.1.1 (a, j') h1' (a, j) hjmem rfl
        · intro hnot; exact absurd (Finset.mem_sdiff.2 ⟨hjH', hjn⟩) hnot
      · rw [ite_eq_right hcond, neg_eq_zero]
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hEq => hcond ?_
        have hne_pair : (a, j) ≠ v := fun e =>
          Finset.ne_of_mem_erase (hQ'P' haQ') (Prod.mk.inj e).1
        have hEq' : insert (a, j) S = T' := by
          have := congrArg (fun A : Finset (ι × κ) => A.erase v) hEq
          rw [Finset.erase_insert_of_ne hne_pair, Finset.erase_insert hv_notS,
            Finset.erase_insert hv_notT'] at this
          exact this
        have ha_not : a ∉ matchDom S := hSm.2.1 ▸ Finset.notMem_erase a Q'
        have hSeq : S = T'.filter (·.1 ≠ a) := by
          rw [← hEq', IsMatching.filter_fst_ne_insert_same ha_not]
        have hQeq : Q' = Q := by
          have := congrArg matchDom hEq'
          rw [matchDom_insert, hSm.2.1, Finset.insert_erase haQ', hT'.2.1] at this
          exact this
        exact ⟨hQeq, hSeq⟩
    have hreduce : (∑ Q' ∈ Qsets, ∑ a ∈ Q',
        ∑ S ∈ ((Q' ×ˢ H').powerset).filter (IsMatchOn (Q'.erase a) H'),
          cQ Q' S a * pigeonVec H (insert v S) a T) = - ∑ a ∈ Q, cQ Q (T'.filter (·.1 ≠ a)) a := by
      rw [← Finset.sum_neg_distrib, Finset.sum_eq_single Q]
      · refine Finset.sum_congr rfl fun a haQ => ?_
        have hTa := hT'.filter_fst_ne a
        have hTamem :
            T'.filter (·.1 ≠ a) ∈ ((Q ×ˢ H').powerset).filter (IsMatchOn (Q.erase a) H') :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2
            (hTa.subset_product.trans
              (Finset.product_subset_product (Finset.erase_subset _ _) le_rfl)),
            hTa⟩
        rw [Finset.sum_eq_single (T'.filter (·.1 ≠ a))]
        · rw [hpv_eval Q hQ a haQ _ hTamem, ite_eq_left ⟨rfl, rfl⟩, mul_neg_one]
        · intro S hS hSne
          rw [hpv_eval Q hQ a haQ S hS, ite_eq_right (fun h => hSne h.2), mul_zero]
        · intro hnot; exact absurd hTamem hnot
      · intro Q' hQ' hQne
        exact Finset.sum_eq_zero fun a haQ' => Finset.sum_eq_zero fun S hS => by
          rw [hpv_eval Q' hQ' a haQ' S hS, ite_eq_right (fun h => hQne h.1), mul_zero]
      · intro hnot; exact absurd hQ hnot
    rw [hreduce, neg_eq_zero] at htopT
    exact htopT
  -- Each `cQ Q` is a coboundary on `(Q, H')`, so its lifted sum lies in `matchingIdeal R P H d`
  rw [hmv_eq, hsum_regroup]
  refine Submodule.add_mem _ hy (Submodule.sum_mem _ fun Q hQ => ?_)
  have hQP' : Q ⊆ P' := (Finset.mem_powersetCard.1 hQ).1
  have hQcard : Q.card = d := (Finset.mem_powersetCard.1 hQ).2
  have hcQ_supp : IsSupportedOn Q H' (cQ Q) := by
    intro S a hne
    simp only [cQ] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  have hcQ_cob : cQ Q ∈ coboundarySubmodule R Q H' :=
    cocycle_mem_coboundarySubmodule d Q H' (cQ Q) hQcard hH'card hcQ_supp (hcQ_coc Q hQ)
  exact eval_pigeonVec_insert_mem_matchingIdeal_of_coboundary hvP hvH hQP' hQcard hcQ_cob

end MatchingIdeal

end Algebraic

end Cslib.Logic.PL
