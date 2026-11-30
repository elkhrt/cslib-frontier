module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Rat.Defs
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Tactic.NormNum

/-!
# Min-Plus Tropical Proof Systems and Unbounded-Width DNF Resolution

This module provides a self-contained formalization of min-plus (tropical) polynomial proof
systems over the rational min-plus semiring `MinTropical (WithTop ℚ)`, propositional CNF
encodings over `{0, 1}` and `{0, ∞}`, and the unbounded-width DNF resolution proof system
`Res(∞)`.

## Main definitions

* `TropVal`, `TropPoly`, `TropIneq`, `TropTerm`: values, multivariate polynomials, inequalities,
  and monomial terms over `MinTropical (WithTop ℚ)`.
* `evalTrop`, `IsTropRoot`, `strictSucc`: evaluation of tropical polynomials, root satisfaction
  of tropical inequalities, and coefficient-wise strict domination.
* `AlgCombination`, `mpnsSystem`, `IsMPNSRefutation`: static Min-Plus Nullstellensatz (`MP-NS`)
  refutations.
* `IsMPPCProof`, `IsMPPCRefutation`: dynamic Min-Plus Polynomial Calculus (`MP-PC`) derivations,
  optionally extended with the tropical product-resolution rule (`MP-PCR`).
* `bool01Axioms`, `cnfToI`, `bool0InftyAxioms`, `cnfToD`: encodings of propositional CNF formulas
  into tropical inequality systems over `{0, 1}` and `{0, ∞}`.
* `DNFTerm`, `InftyClause`, `ResInftyStep`, `IsResInftySeq`, `IsResInftyRefutation`:
  unbounded-width DNF resolution (`Res(∞)`).

## Main results

* `not_isTropRoot_of_isMPNSRefutation`: soundness of static `MP-NS` refutations.
* `isMPPCProof_sound`, `not_isTropRoot_of_isMPPCRefutation`: soundness of dynamic `MP-PC` /
  `MP-PCR` derivations and refutations.
* `isTropRoot_bool01Axioms_iff`, `isTropRoot_cnfToI_iff`, `isTropRoot_bool0InftyAxioms_iff`,
  `isTropRoot_cnfToD_iff`: semantic faithfulness of the `{0, 1}` and `{0, ∞}` CNF encodings.
* `isResInftySeq_sound`, `not_eval_of_isResInftyRefutation`: soundness of `Res(∞)`.
-/

public section

namespace CslibFrontier.Logics.Propositional.TropicalProofSystems

open MvPolynomial Cslib.Logic.PL

section TropicalSemiring

/-- Values in the min-plus tropical semiring `ℚ_∞ = MinTropical (WithTop ℚ)`, where `+` is
`min`, `*` is `+`, `0` is `+∞`, and `1` is `0`. -/
abbrev TropVal : Type := MinTropical (WithTop ℚ)

/-- Embed a rational number into `TropVal`. -/
@[expose] def ofRat (q : ℚ) : TropVal := MinTropical.trop (q : WithTop ℚ)

/-- Multivariate tropical polynomials over variable type `V`. -/
abbrev TropPoly (V : Type*) : Type _ := MvPolynomial V TropVal

/-- A tropical inequality `p ≤ q` in `MinTropical (WithTop ℚ)` (corresponding to `p(x) ≤ q(x)`
in the usual order on `ℚ ∪ {+∞}`). -/
abbrev TropIneq (V : Type*) : Type _ := TropPoly V × TropPoly V

/-- A single tropical monomial term `c ⊙ x^m`. -/
structure TropTerm (V : Type*) where
  /-- Rational (or `+∞`) additive constant of the tropical term. -/
  coeff : WithTop ℚ
  /-- Exponent vector of the tropical term. -/
  monom : V →₀ ℕ
deriving DecidableEq

/-- Tropical product of two monomial terms: `(c₁ ⊙ x^m₁) ⊙ (c₂ ⊙ x^m₂) = (c₁ + c₂) ⊙ x^(m₁ + m₂)`.
-/
@[expose] noncomputable def TropTerm.mul {V : Type*} (t₁ t₂ : TropTerm V) : TropTerm V :=
  ⟨t₁.coeff + t₂.coeff, t₁.monom + t₂.monom⟩

/-- Embed a `TropTerm` as a monomial in `TropPoly V`. -/
@[expose] noncomputable def TropTerm.toPoly {V : Type*} (t : TropTerm V) : TropPoly V :=
  MvPolynomial.monomial t.monom (MinTropical.trop t.coeff)

/-- Evaluate a tropical polynomial at a valuation `x : V → TropVal`. -/
@[expose] noncomputable def evalTrop {V : Type*} (x : V → TropVal) (p : TropPoly V) : TropVal :=
  MvPolynomial.eval x p

/-- A valuation `x` is a root of a tropical inequality `(p, q)` when `evalTrop x p ≤ evalTrop x q`
in `MinTropical (WithTop ℚ)`. -/
@[expose] def IsTropRoot {V : Type*} (x : V → TropVal) (I : TropIneq V) : Prop :=
  evalTrop x I.1 ≤ evalTrop x I.2

/-- A valuation `x` is a root of a tropical equation `p = q`. -/
@[expose] def IsTropEqRoot {V : Type*} (x : V → TropVal) (I : TropIneq V) : Prop :=
  evalTrop x I.1 = evalTrop x I.2

/-- Coefficient-wise strict domination `p ≻ q`: every monomial in the support of `p` has a
strictly smaller coefficient in `q` than in `p` in `MinTropical (WithTop ℚ)`. -/
@[expose] def strictSucc {V : Type*} (p q : TropPoly V) : Prop :=
  ∀ m : V →₀ ℕ, p.coeff m ≠ 0 → q.coeff m < p.coeff m

@[simp] theorem untrop_ofRat (q : ℚ) : (ofRat q).untrop = (q : WithTop ℚ) := rfl

@[simp] theorem ofRat_zero : ofRat 0 = 1 := rfl

@[simp] theorem ofRat_le_ofRat {p q : ℚ} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  rw [ofRat, ofRat, ← MinTropical.untrop_le_iff]
  exact WithTop.coe_le_coe

@[simp] theorem ofRat_lt_ofRat {p q : ℚ} : ofRat p < ofRat q ↔ p < q := by
  rw [ofRat, ofRat, ← MinTropical.untrop_lt_iff]
  exact WithTop.coe_lt_coe

@[simp] theorem ofRat_inj {p q : ℚ} : ofRat p = ofRat q ↔ p = q := by
  simp [ofRat]

theorem eq_ofRat_of_ne_zero {a : TropVal} (ha : a ≠ 0) : ∃ q : ℚ, a = ofRat q := by
  have hunt : a.untrop ≠ ⊤ := fun h => ha (MinTropical.untrop_injective h)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hunt
  exact ⟨q, MinTropical.untrop_injective hq.symm⟩

theorem evalTrop_add {V : Type*} (x : V → TropVal) (p q : TropPoly V) :
    evalTrop x (p + q) = evalTrop x p + evalTrop x q :=
  map_add (MvPolynomial.eval x) p q

theorem evalTrop_mul {V : Type*} (x : V → TropVal) (p q : TropPoly V) :
    evalTrop x (p * q) = evalTrop x p * evalTrop x q :=
  map_mul (MvPolynomial.eval x) p q

theorem evalTrop_C {V : Type*} (x : V → TropVal) (c : TropVal) :
    evalTrop x (C c) = c :=
  MvPolynomial.eval_C c

theorem evalTrop_X {V : Type*} (x : V → TropVal) (v : V) :
    evalTrop x (X v) = x v :=
  MvPolynomial.eval_X v

theorem evalTrop_one {V : Type*} (x : V → TropVal) :
    evalTrop x 1 = 1 :=
  map_one (MvPolynomial.eval x)

theorem evalTrop_zero {V : Type*} (x : V → TropVal) :
    evalTrop x 0 = 0 :=
  map_zero (MvPolynomial.eval x)

theorem TropTerm.toPoly_mul {V : Type*} (t₁ t₂ : TropTerm V) :
    (t₁.mul t₂).toPoly = t₁.toPoly * t₂.toPoly := by
  simp only [TropTerm.mul, TropTerm.toPoly, MvPolynomial.monomial_mul_monomial]
  rfl

theorem trop_sum_le_mem {ι : Type*} (s : Finset ι) (f : ι → TropVal) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.notMem_empty i hi)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

theorem exists_mem_trop_sum_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → TropVal) :
    ∃ i ∈ s, ∑ j ∈ s, f j = f i := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    by_cases ht : t.Nonempty
    · obtain ⟨i₁, hi₁, heq⟩ := ih ht
      rw [heq]
      rcases le_total (f a) (f i₁) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a t, min_eq_left hle⟩
      · exact ⟨i₁, Finset.mem_insert_of_mem hi₁, min_eq_right hle⟩
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.1 ht
      subst ht0
      simp only [Finset.sum_empty, add_zero]
      exact ⟨a, Finset.mem_insert_self a ∅, rfl⟩

/-- If `strictSucc p q` and `q` has a constant term (`0 ∈ q.support`), then `evalTrop x q <
evalTrop x p` at every valuation `x : V → TropVal`. -/
theorem evalTrop_lt_of_strictSucc {V : Type*} {p q : TropPoly V}
    (hss : strictSucc p q) (h0 : (0 : V →₀ ℕ) ∈ q.support) (x : V → TropVal) :
    evalTrop x q < evalTrop x p := by
  have eval_as_sum : ∀ f : TropPoly V,
      evalTrop x f = ∑ m ∈ f.support, f.coeff m * m.prod fun v e => x v ^ e := by
    intro f
    conv_lhs => rw [f.as_sum]
    simp only [evalTrop, map_sum, MvPolynomial.eval_monomial]
  have hq_lt_zero : evalTrop x q < 0 := by
    rw [eval_as_sum q]
    have hle : (∑ m ∈ q.support, q.coeff m * m.prod fun v e => x v ^ e) ≤ q.coeff 0 := by
      have := trop_sum_le_mem q.support (fun m => q.coeff m * m.prod fun v e => x v ^ e) h0
      simpa using this
    have hcoeff_lt : q.coeff 0 < 0 := lt_of_le_of_ne (MinTropical.le_zero _)
      (MvPolynomial.mem_support_iff.1 h0)
    exact hle.trans_lt hcoeff_lt
  by_cases hp : p.support.Nonempty
  · rw [eval_as_sum p]
    obtain ⟨m, hm, hmin⟩ := exists_mem_trop_sum_eq hp
      (fun m => p.coeff m * m.prod fun v e => x v ^ e)
    rw [hmin]
    have hcoeff : q.coeff m < p.coeff m := hss m (MvPolynomial.mem_support_iff.1 hm)
    have hq_mem : m ∈ q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hqm
      rw [hqm, ← MinTropical.untrop_lt_iff] at hcoeff
      exact not_top_lt hcoeff
    have hq_le : evalTrop x q ≤ q.coeff m * m.prod fun v e => x v ^ e := by
      rw [eval_as_sum q]
      exact trop_sum_le_mem q.support (fun m => q.coeff m * m.prod fun v e => x v ^ e) hq_mem
    by_cases hprod : (m.prod fun v e => x v ^ e) = 0
    · rw [hprod, mul_zero]
      exact hq_lt_zero
    · obtain ⟨r, hr⟩ := eq_ofRat_of_ne_zero hprod
      rw [hr] at hq_le ⊢
      have hlt : q.coeff m * ofRat r < p.coeff m * ofRat r := by
        rw [← MinTropical.untrop_lt_iff] at hcoeff ⊢
        simp only [MinTropical.untrop_mul, untrop_ofRat]
        exact WithTop.add_lt_add_right WithTop.coe_ne_top hcoeff
      exact hq_le.trans_lt hlt
  · rw [Finset.not_nonempty_iff_eq_empty] at hp
    have hp0 : p = 0 := MvPolynomial.support_eq_empty.1 hp
    rw [hp0, evalTrop_zero]
    exact hq_lt_zero

end TropicalSemiring

section MPNS

/-- A single term-weighted inequality step `t ⊙ (p, q)` in a static algebraic combination. -/
structure AlgStep (V : Type*) where
  /-- Multiplier tropical term. -/
  term : TropTerm V
  /-- Base tropical inequality from the axiom set. -/
  ineq : TropIneq V

/-- A static tropical algebraic combination `⊕_i t_i ⊙ (p_i, q_i)`. -/
structure AlgCombination (V : Type*) where
  /-- List of weighted inequality steps. -/
  steps : List (AlgStep V)

/-- Left-hand polynomial of an algebraic combination. -/
@[expose] noncomputable def AlgCombination.lhs {V : Type*} (comb : AlgCombination V) : TropPoly V :=
  (comb.steps.map fun s => s.term.toPoly * s.ineq.1).sum

/-- Right-hand polynomial of an algebraic combination. -/
@[expose] noncomputable def AlgCombination.rhs {V : Type*} (comb : AlgCombination V) : TropPoly V :=
  (comb.steps.map fun s => s.term.toPoly * s.ineq.2).sum

/-- Every inequality used in `comb` belongs to `S`. -/
@[expose] def AlgCombination.UsesFrom {V : Type*} (S : Set (TropIneq V))
    (comb : AlgCombination V) : Prop :=
  ∀ s ∈ comb.steps, s.ineq ∈ S

/-- Number of summands in an algebraic combination. -/
@[expose] def AlgCombination.size {V : Type*} (comb : AlgCombination V) : ℕ :=
  comb.steps.length

/-- The axiom closure for `MP-NS`: input inequalities `S` together with `(1, 1)` (i.e., `0 ≤ 0`)
and all weakening axioms `(p, 0)` (i.e., `p ≤ +∞`). -/
@[expose] noncomputable def mpnsSystem {V : Type*} (S : Set (TropIneq V)) : Set (TropIneq V) :=
  S ∪ {(1, 1)} ∪ {I | I.2 = 0}

/-- A static `MP-NS` refutation of `S` is an algebraic combination from `mpnsSystem S` whose
left-hand side strictly dominates its right-hand side (`comb.lhs ≻ comb.rhs`) with a constant
term on the right-hand side (`0 ∈ comb.rhs.support`). -/
@[expose] def IsMPNSRefutation {V : Type*} (S : Set (TropIneq V))
    (comb : AlgCombination V) : Prop :=
  comb.UsesFrom (mpnsSystem S) ∧
  strictSucc comb.lhs comb.rhs ∧
  (0 : V →₀ ℕ) ∈ comb.rhs.support

/-- Every root of `S` is a root of `mpnsSystem S`. -/
theorem isTropRoot_mpnsSystem {V : Type*} {S : Set (TropIneq V)} {x : V → TropVal}
    (hx : ∀ I ∈ S, IsTropRoot x I) {I : TropIneq V} (hI : I ∈ mpnsSystem S) :
    IsTropRoot x I := by
  rcases hI with (hS | h1) | hweak
  · exact hx I hS
  · rcases h1 with rfl; exact le_rfl
  · simp only [Set.mem_ofPred_eq] at hweak
    simp only [IsTropRoot, hweak, evalTrop_zero, MinTropical.le_zero]

/-- Soundness of algebraic combinations: any common root of `S` satisfies `(comb.lhs, comb.rhs)`. -/
theorem isTropRoot_algCombination {V : Type*} {S : Set (TropIneq V)}
    {comb : AlgCombination V} (huse : comb.UsesFrom S) {x : V → TropVal}
    (hx : ∀ I ∈ S, IsTropRoot x I) :
    IsTropRoot x (comb.lhs, comb.rhs) := by
  cases comb with
  | mk steps =>
    induction steps with
    | nil =>
      simp only [AlgCombination.lhs, AlgCombination.rhs, List.map_nil, List.sum_nil,
        IsTropRoot, le_rfl]
    | cons s rest ih =>
      have hs : IsTropRoot x s.ineq := hx s.ineq (huse s List.mem_cons_self)
      have hrest : IsTropRoot x (AlgCombination.lhs ⟨rest⟩, AlgCombination.rhs ⟨rest⟩) :=
        ih (fun s' hs' => huse s' (List.mem_cons_of_mem _ hs'))
      simp only [AlgCombination.lhs, AlgCombination.rhs, List.map_cons, List.sum_cons,
        IsTropRoot, evalTrop_add, evalTrop_mul] at hrest ⊢
      exact min_le_min (mul_le_mul' le_rfl hs) hrest

/-- **Soundness of `MP-NS`**: if `S` admits an `MP-NS` refutation, then `S` has no root over
`MinTropical (WithTop ℚ)`. -/
theorem not_isTropRoot_of_isMPNSRefutation {V : Type*} {S : Set (TropIneq V)}
    {comb : AlgCombination V} (href : IsMPNSRefutation S comb) (x : V → TropVal) :
    ¬ ∀ I ∈ S, IsTropRoot x I := by
  intro hx
  have hroot : IsTropRoot x (comb.lhs, comb.rhs) :=
    isTropRoot_algCombination href.1 (fun I hI => isTropRoot_mpnsSystem hx hI)
  have hlt : evalTrop x comb.rhs < evalTrop x comb.lhs :=
    evalTrop_lt_of_strictSucc href.2.1 href.2.2 x
  exact not_lt_of_ge hroot hlt

end MPNS

section MPPC

/-- Line-based DAG `MP-PC` (`useRes = false`) or `MP-PCR` (`useRes = true`) proof from axiom
set `S`. Lines are listed in reverse chronological order (most recently derived line first). -/
inductive IsMPPCProof {V : Type*} (useRes : Bool) (S : Set (TropIneq V)) :
    List (TropIneq V) → Prop where
  | nil : IsMPPCProof useRes S []
  | ax {ls : List (TropIneq V)} {I : TropIneq V} :
      IsMPPCProof useRes S ls → I ∈ S → IsMPPCProof useRes S (I :: ls)
  | zero_le_zero {ls : List (TropIneq V)} :
      IsMPPCProof useRes S ls → IsMPPCProof useRes S ((1, 1) :: ls)
  | weak {ls : List (TropIneq V)} (p : TropPoly V) :
      IsMPPCProof useRes S ls → IsMPPCProof useRes S ((p, 0) :: ls)
  | add {ls : List (TropIneq V)} {I₁ I₂ : TropIneq V} :
      IsMPPCProof useRes S ls → I₁ ∈ ls → I₂ ∈ ls →
      IsMPPCProof useRes S ((I₁.1 + I₂.1, I₁.2 + I₂.2) :: ls)
  | mulTerm {ls : List (TropIneq V)} (t : TropTerm V) {I : TropIneq V} :
      IsMPPCProof useRes S ls → I ∈ ls →
      IsMPPCProof useRes S ((t.toPoly * I.1, t.toPoly * I.2) :: ls)
  | trans {ls : List (TropIneq V)} {p q r : TropPoly V} :
      IsMPPCProof useRes S ls → (p, q) ∈ ls → (q, r) ∈ ls →
      IsMPPCProof useRes S ((p, r) :: ls)
  | res {ls : List (TropIneq V)} (huse : useRes = true)
      (t₁ t₂ : TropTerm V) (p : TropPoly V) :
      IsMPPCProof useRes S ls →
      (t₁.toPoly + p, 1) ∈ ls → (t₂.toPoly + p, 1) ∈ ls →
      IsMPPCProof useRes S (((t₁.mul t₂).toPoly + p, 1) :: ls)

/-- A dynamic `MP-PC` / `MP-PCR` refutation of `S` derives an inequality `(p, q)` with
`strictSucc p q` and `0 ∈ q.support`. -/
@[expose] def IsMPPCRefutation {V : Type*} (useRes : Bool) (S : Set (TropIneq V))
    (ls : List (TropIneq V)) : Prop :=
  IsMPPCProof useRes S ls ∧
  ∃ p q : TropPoly V, (p, q) ∈ ls ∧ strictSucc p q ∧ (0 : V →₀ ℕ) ∈ q.support

/-- **Soundness of dynamic `MP-PC` / `MP-PCR`**: every line in an `IsMPPCProof` is satisfied by
every common root of `S`. -/
theorem isMPPCProof_sound {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {ls : List (TropIneq V)} (h : IsMPPCProof useRes S ls)
    {x : V → TropVal} (hx : ∀ I ∈ S, IsTropRoot x I) : ∀ I ∈ ls, IsTropRoot x I := by
  induction h with
  | nil => simp
  | ax _ hI ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hx _ hI
    · exact ih J hJ
  | zero_le_zero _ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact le_rfl
    · exact ih J hJ
  | weak _ _ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · simp [IsTropRoot, evalTrop_zero, MinTropical.le_zero]
    · exact ih J hJ
  | add _ h₁ h₂ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · simp only [IsTropRoot, evalTrop_add]
      exact min_le_min (ih _ h₁) (ih _ h₂)
    · exact ih J hJ
  | mulTerm t _ hI ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · simp only [IsTropRoot, evalTrop_mul]
      exact mul_le_mul' le_rfl (ih _ hI)
    · exact ih J hJ
  | trans _ h₁ h₂ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact (ih _ h₁).trans (ih _ h₂)
    · exact ih J hJ
  | res _ t₁ t₂ p _ h₁ h₂ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · have hr₁ := ih _ h₁
      have hr₂ := ih _ h₂
      simp only [IsTropRoot, evalTrop_add, evalTrop_one, TropTerm.toPoly_mul, evalTrop_mul]
        at hr₁ hr₂ ⊢
      rcases min_le_iff.1 hr₁ with h1t | h1p
      · rcases min_le_iff.1 hr₂ with h2t | h2p
        · refine (min_le_left _ _).trans ?_
          simpa using mul_le_mul' h1t h2t
        · exact (min_le_right _ _).trans h2p
      · exact (min_le_right _ _).trans h1p
    · exact ih J hJ

/-- **Refutation soundness of `MP-PC` / `MP-PCR`**: if `S` admits an `MP-PC` or `MP-PCR`
refutation, then `S` has no root over `MinTropical (WithTop ℚ)`. -/
theorem not_isTropRoot_of_isMPPCRefutation {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {ls : List (TropIneq V)} (href : IsMPPCRefutation useRes S ls) (x : V → TropVal) :
    ¬ ∀ I ∈ S, IsTropRoot x I := by
  intro hx
  rcases href with ⟨hprf, p, q, hmem, hss, h0⟩
  have hroot : IsTropRoot x (p, q) := isMPPCProof_sound hprf hx (p, q) hmem
  have hlt : evalTrop x q < evalTrop x p := evalTrop_lt_of_strictSucc hss h0 x
  exact not_lt_of_ge hroot hlt

end MPPC

section PropositionalEncodings

/-- Boolean `{0, 1}` axioms for paired literal variables `(v, true)` and `(v, false)`:
`min(x_v, x̄_v) = 0` and `x_v + x̄_v = 1`, enforcing `{x_v, x̄_v} = {0, 1}`. -/
@[expose] noncomputable def bool01Axioms (V : Type*) : Set (TropIneq (Literal V)) :=
  {I | ∃ v : V,
    I = (1, X (v, true) + X (v, false)) ∨
    I = (X (v, true) + X (v, false), 1) ∨
    I = (X (v, true) * X (v, false), C (ofRat 1)) ∨
    I = (C (ofRat 1), X (v, true) * X (v, false))}

/-- Boolean `{0, 1}` tropical valuation induced by a Boolean assignment `σ : V → Bool`:
true literals evaluate to `1` (`ofRat 1`) and false literals evaluate to `0` (`1 : TropVal`). -/
@[expose] def bool01Eval {V : Type*} (σ : V → Bool) : Literal V → TropVal :=
  fun l => if l.eval σ then ofRat 1 else 1

/-- Encoding of a single propositional clause `c` over `{0, 1}`: `C (ofRat 1) ≤ ∏_{l ∈ c} X l`
(in additive notation, `∑_{l ∈ c} x_l ≥ 1`). -/
@[expose] noncomputable def clauseToI {V : Type*} (c : Clause V) : TropIneq (Literal V) :=
  (C (ofRat 1), (c.map X).prod)

/-- Encoding of a CNF formula `φ` into a set of tropical inequalities over `{0, 1}`. -/
@[expose] noncomputable def cnfToI {V : Type*} (φ : CNF V) : Set (TropIneq (Literal V)) :=
  clauseToI '' {c | c ∈ φ}

/-- Semantic characterization of `bool01Axioms`: a valuation `x : Literal V → TropVal` satisfies
all `{0, 1}` axioms iff `x = bool01Eval σ` for some Boolean assignment `σ : V → Bool`. -/
theorem isTropRoot_bool01Axioms_iff {V : Type*} (x : Literal V → TropVal) :
    (∀ I ∈ bool01Axioms V, IsTropRoot x I) ↔ ∃ σ : V → Bool, x = bool01Eval σ := by
  constructor
  · intro hx
    have hpair : ∀ v : V,
        (x (v, true) = ofRat 1 ∧ x (v, false) = 1) ∨
        (x (v, true) = 1 ∧ x (v, false) = ofRat 1) := by
      intro v
      have h1 : 1 ≤ x (v, true) + x (v, false) := by
        simpa [IsTropRoot, evalTrop_one, evalTrop_add, evalTrop_X] using
          hx (1, X (v, true) + X (v, false)) ⟨v, Or.inl rfl⟩
      have h2 : x (v, true) + x (v, false) ≤ 1 := by
        simpa [IsTropRoot, evalTrop_one, evalTrop_add, evalTrop_X] using
          hx (X (v, true) + X (v, false), 1) ⟨v, Or.inr (Or.inl rfl)⟩
      have h3 : x (v, true) * x (v, false) ≤ ofRat 1 := by
        simpa [IsTropRoot, evalTrop_C, evalTrop_mul, evalTrop_X] using
          hx (X (v, true) * X (v, false), C (ofRat 1)) ⟨v, Or.inr (Or.inr (Or.inl rfl))⟩
      have h4 : ofRat 1 ≤ x (v, true) * x (v, false) := by
        simpa [IsTropRoot, evalTrop_C, evalTrop_mul, evalTrop_X] using
          hx (C (ofRat 1), X (v, true) * X (v, false)) ⟨v, Or.inr (Or.inr (Or.inr rfl))⟩
      have hmin : min (x (v, true)) (x (v, false)) = 1 := le_antisymm h2 h1
      have hprod : x (v, true) * x (v, false) = ofRat 1 := le_antisymm h3 h4
      rcases le_total (x (v, true)) (x (v, false)) with hle | hle
      · rw [min_eq_left hle] at hmin
        rw [hmin, one_mul] at hprod
        exact Or.inr ⟨hmin, hprod⟩
      · rw [min_eq_right hle] at hmin
        rw [hmin, mul_one] at hprod
        exact Or.inl ⟨hprod, hmin⟩
    refine ⟨fun v => decide (x (v, true) = ofRat 1), funext fun ⟨v, b⟩ => ?_⟩
    rcases hpair v with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · cases b <;> simp [bool01Eval, Literal.eval, ht, hf]
    · have hne : (1 : TropVal) ≠ ofRat 1 := fun heq => by
        have : (0 : ℚ) = 1 := ofRat_inj.1 heq
        norm_num at this
      cases b <;> simp [bool01Eval, Literal.eval, ht, hf, hne]
  · rintro ⟨σ, rfl⟩ I ⟨v, hI⟩
    rcases hI with rfl | rfl | rfl | rfl <;> cases hσ : σ v <;>
      simp only [IsTropRoot, evalTrop_one, evalTrop_add, evalTrop_mul, evalTrop_C, evalTrop_X,
        bool01Eval, Literal.eval, hσ, beq_iff_eq, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte, mul_one, one_mul]
    · rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]
      exact le_min le_rfl (WithTop.coe_le_coe.2 (by norm_num))
    · rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]
      exact le_min (WithTop.coe_le_coe.2 (by norm_num)) le_rfl
    · rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]; exact min_le_left _ _
    · rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]; exact min_le_right _ _
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl

/-- Semantic faithfulness of `cnfToI` on Boolean valuations: `bool01Eval σ` satisfies every
inequality in `cnfToI φ` iff `φ.eval σ = true`. -/
theorem isTropRoot_cnfToI_iff {V : Type*} (σ : V → Bool) (φ : CNF V) :
    (∀ I ∈ cnfToI φ, IsTropRoot (bool01Eval σ) I) ↔ φ.eval σ = true := by
  have hclause : ∀ c : Clause V,
      IsTropRoot (bool01Eval σ) (clauseToI c) ↔ c.eval σ = true := by
    intro c
    have hprod_ge : ∀ c' : Clause V, 1 ≤ evalTrop (bool01Eval σ) (c'.map X).prod := by
      intro c'
      induction c' with
      | nil => simp [evalTrop_one]
      | cons l rest ih =>
        simp only [List.map_cons, List.prod_cons, evalTrop_mul, evalTrop_X]
        have hl : 1 ≤ bool01Eval σ l := by
          unfold bool01Eval
          split_ifs
          · exact ofRat_le_ofRat.2 (by norm_num)
          · exact le_rfl
        simpa using mul_le_mul' hl ih
    have hclause_aux : ∀ c' : Clause V,
        ofRat 1 ≤ evalTrop (bool01Eval σ) (c'.map X).prod ↔ c'.eval σ = true := by
      intro c'
      induction c' with
      | nil =>
        simp only [List.map_nil, List.prod_nil, evalTrop_one, Clause.eval, List.any_nil,
          Bool.false_eq_true, iff_false]
        intro h
        have : (1 : ℚ) ≤ 0 := ofRat_le_ofRat.1 h
        norm_num at this
      | cons l rest ih =>
        simp only [List.map_cons, List.prod_cons, evalTrop_mul, evalTrop_X, Clause.eval,
          List.any_cons, Bool.or_eq_true]
        by_cases hl : l.eval σ = true
        · simp only [hl, true_or, iff_true, bool01Eval, ↓reduceIte]
          simpa using mul_le_mul' le_rfl (hprod_ge rest)
        · have hlf : l.eval σ = false := Bool.eq_false_iff.2 hl
          simp only [hlf, Bool.false_eq_true, false_or, bool01Eval, ↓reduceIte, one_mul]
          exact ih
    simpa [IsTropRoot, clauseToI, evalTrop_C] using hclause_aux c
  constructor
  · intro h
    rw [CNF.eval_eq_true_iff]
    intro c hc
    exact (hclause c).1 (h (clauseToI c) ⟨c, hc, rfl⟩)
  · intro h I ⟨c, hc, hI⟩
    subst hI
    exact (hclause c).2 ((CNF.eval_eq_true_iff σ φ).1 h c hc)

/-- Boolean `{0, ∞}` axioms for paired literal variables `(v, true)` and `(v, false)`:
`min(x_v, x̄_v) = 0` and `x_v + x̄_v = ∞`. -/
@[expose] noncomputable def bool0InftyAxioms (V : Type*) : Set (TropIneq (Literal V)) :=
  {I | ∃ v : V,
    I = (1, X (v, true) + X (v, false)) ∨
    I = (X (v, true) + X (v, false), 1) ∨
    I = (0, X (v, true) * X (v, false))}

/-- Boolean `{0, ∞}` tropical valuation induced by a Boolean assignment `σ : V → Bool`:
true literals evaluate to `0` (`+∞` in `MinTropical`) and false literals evaluate to `1` (`0`). -/
@[expose] def bool0InftyEval {V : Type*} (σ : V → Bool) : Literal V → TropVal :=
  fun l => if l.eval σ then 0 else 1

/-- Encoding of a propositional clause `c` over `{0, ∞}`: `0 ≤ ∏_{l ∈ c} X l` (requiring at
least one literal in `c` to take the value `+∞`, i.e., `true`). -/
@[expose] noncomputable def clauseToD {V : Type*} (c : Clause V) : TropIneq (Literal V) :=
  (0, (c.map X).prod)

/-- Encoding of a CNF formula `φ` into tropical inequalities over `{0, ∞}`. -/
@[expose] noncomputable def cnfToD {V : Type*} (φ : CNF V) : Set (TropIneq (Literal V)) :=
  clauseToD '' {c | c ∈ φ}

/-- Semantic characterization of `bool0InftyAxioms`: a valuation satisfies all `{0, ∞}` axioms
iff it is `bool0InftyEval σ` for some Boolean assignment `σ : V → Bool`. -/
theorem isTropRoot_bool0InftyAxioms_iff {V : Type*} (x : Literal V → TropVal) :
    (∀ I ∈ bool0InftyAxioms V, IsTropRoot x I) ↔ ∃ σ : V → Bool, x = bool0InftyEval σ := by
  constructor
  · intro hx
    have hpair : ∀ v : V,
        (x (v, true) = 0 ∧ x (v, false) = 1) ∨
        (x (v, true) = 1 ∧ x (v, false) = 0) := by
      intro v
      have h1 : 1 ≤ x (v, true) + x (v, false) := by
        simpa [IsTropRoot, evalTrop_one, evalTrop_add, evalTrop_X] using
          hx (1, X (v, true) + X (v, false)) ⟨v, Or.inl rfl⟩
      have h2 : x (v, true) + x (v, false) ≤ 1 := by
        simpa [IsTropRoot, evalTrop_one, evalTrop_add, evalTrop_X] using
          hx (X (v, true) + X (v, false), 1) ⟨v, Or.inr (Or.inl rfl)⟩
      have h3 : 0 ≤ x (v, true) * x (v, false) := by
        simpa [IsTropRoot, evalTrop_zero, evalTrop_mul, evalTrop_X] using
          hx (0, X (v, true) * X (v, false)) ⟨v, Or.inr (Or.inr rfl)⟩
      have hmin : min (x (v, true)) (x (v, false)) = 1 := le_antisymm h2 h1
      have hprod : x (v, true) * x (v, false) = 0 :=
        le_antisymm (MinTropical.le_zero _) h3
      rcases le_total (x (v, true)) (x (v, false)) with hle | hle
      · rw [min_eq_left hle] at hmin
        rw [hmin, one_mul] at hprod
        exact Or.inr ⟨hmin, hprod⟩
      · rw [min_eq_right hle] at hmin
        rw [hmin, mul_one] at hprod
        exact Or.inl ⟨hprod, hmin⟩
    refine ⟨fun v => decide (x (v, true) = 0), funext fun ⟨v, b⟩ => ?_⟩
    rcases hpair v with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · cases b <;> simp [bool0InftyEval, Literal.eval, ht, hf]
    · cases b <;> simp [bool0InftyEval, Literal.eval, ht, hf]
  · rintro ⟨σ, rfl⟩ I ⟨v, hI⟩
    rcases hI with rfl | rfl | rfl <;>
      cases hσ : σ v <;>
      simp [IsTropRoot, evalTrop_one, evalTrop_zero, evalTrop_add, evalTrop_mul, evalTrop_X,
        bool0InftyEval, Literal.eval, hσ]

/-- Semantic faithfulness of `cnfToD` on Boolean valuations: `bool0InftyEval σ` satisfies every
inequality in `cnfToD φ` iff `φ.eval σ = true`. -/
theorem isTropRoot_cnfToD_iff {V : Type*} (σ : V → Bool) (φ : CNF V) :
    (∀ I ∈ cnfToD φ, IsTropRoot (bool0InftyEval σ) I) ↔ φ.eval σ = true := by
  have hclause : ∀ c : Clause V,
      IsTropRoot (bool0InftyEval σ) (clauseToD c) ↔ c.eval σ = true := by
    intro c
    have haux : ∀ c' : Clause V,
        0 ≤ evalTrop (bool0InftyEval σ) (c'.map X).prod ↔ c'.eval σ = true := by
      intro c'
      induction c' with
      | nil =>
        simp only [List.map_nil, List.prod_nil, evalTrop_one, Clause.eval, List.any_nil,
          Bool.false_eq_true, iff_false]
        intro h
        have h1 : (1 : TropVal) = 0 := le_antisymm (MinTropical.le_zero _) h
        exact WithTop.coe_ne_top (congrArg MinTropical.untrop h1)
      | cons l rest ih =>
        simp only [List.map_cons, List.prod_cons, evalTrop_mul, evalTrop_X, Clause.eval,
          List.any_cons, Bool.or_eq_true]
        by_cases hl : l.eval σ = true
        · simp [hl, bool0InftyEval]
        · have hlf : l.eval σ = false := Bool.eq_false_iff.2 hl
          simp only [hlf, Bool.false_eq_true, false_or, bool0InftyEval, ↓reduceIte, one_mul]
          exact ih
    simpa [IsTropRoot, clauseToD, evalTrop_zero] using haux c
  constructor
  · intro h
    rw [CNF.eval_eq_true_iff]
    intro c hc
    exact (hclause c).1 (h (clauseToD c) ⟨c, hc, rfl⟩)
  · intro h I ⟨c, hc, hI⟩
    subst hI
    exact (hclause c).2 ((CNF.eval_eq_true_iff σ φ).1 h c hc)

end PropositionalEncodings

section ResInfty

/-- A DNF term is a conjunction (list) of literals. The empty list represents `true`. -/
abbrev DNFTerm (V : Type*) : Type _ := List (Literal V)

/-- A `Res(∞)` clause is a disjunction (list) of DNF terms. The empty list represents `false`. -/
abbrev InftyClause (V : Type*) : Type _ := List (DNFTerm V)

/-- Boolean evaluation of a DNF term under assignment `σ : V → Bool`. -/
@[expose] def DNFTerm.eval {V : Type*} (σ : V → Bool) (t : DNFTerm V) : Bool :=
  t.all fun l => l.eval σ

/-- Boolean evaluation of a `Res(∞)` clause under assignment `σ : V → Bool`. -/
@[expose] def InftyClause.eval {V : Type*} (σ : V → Bool) (C : InftyClause V) : Bool :=
  C.any fun t => DNFTerm.eval σ t

/-- Proof rules of unbounded-width DNF resolution `Res(∞)`:
- `init`: input clause from a CNF formula `φ` (each literal becomes a singleton term);
- `taut`: tautological axiom `x ∨ ¬x`;
- `emptyTerm`: empty-term axiom `⊤`;
- `weaken`: weakening a clause to a superset of terms;
- `conj`: ∧-introduction deriving `(t₁ ∧ t₂) ∨ Γ` from `t₁ ∨ Γ` and `t₂ ∨ Γ`;
- `cut`: cut rule deriving `Γ` from `t ∨ Γ` and `(⋁_{l ∈ t} ¬l) ∨ Γ`. -/
inductive ResInftyStep (V : Type*) where
  | init (c : Clause V)
  | taut (l : Literal V)
  | emptyTerm
  | weaken (prem concl : InftyClause V) (hsub : ∀ t ∈ prem, t ∈ concl)
  | conj (t₁ t₂ : DNFTerm V) (Γ : InftyClause V)
  | cut (t : DNFTerm V) (Γ : InftyClause V)

/-- Premises required by a `Res(∞)` derivation step. -/
@[expose] def ResInftyStep.prems {V : Type*} : ResInftyStep V → List (InftyClause V)
  | .init _ => []
  | .taut _ => []
  | .emptyTerm => []
  | .weaken prem _ _ => [prem]
  | .conj t₁ t₂ Γ => [t₁ :: Γ, t₂ :: Γ]
  | .cut t Γ => [t :: Γ, (t.map fun l => [l.negate]) ++ Γ]

/-- Conclusion clause of a `Res(∞)` derivation step. -/
@[expose] def ResInftyStep.concl {V : Type*} : ResInftyStep V → InftyClause V
  | .init c => c.map fun l => [l]
  | .taut l => [[l], [l.negate]]
  | .emptyTerm => [[]]
  | .weaken _ concl _ => concl
  | .conj t₁ t₂ Γ => (t₁ ++ t₂) :: Γ
  | .cut _ Γ => Γ

/-- Side condition of a `Res(∞)` derivation step relative to an input CNF `φ`. -/
@[expose] def ResInftyStep.sideCond {V : Type*} (φ : CNF V) : ResInftyStep V → Prop
  | .init c => c ∈ φ
  | _ => True

/-- A valid `Res(∞)` derivation sequence from a CNF formula `φ`. -/
@[expose] def IsResInftySeq {V : Type*} (φ : CNF V) (steps : List (ResInftyStep V)) : Prop :=
  ∀ i (hi : i < steps.length),
    steps[i].sideCond φ ∧
    ∀ p ∈ steps[i].prems, ∃ j, ∃ (_ : j < i), steps[j].concl = p

/-- A `Res(∞)` refutation of `φ` is a valid derivation sequence deriving the empty clause `[]`. -/
@[expose] def IsResInftyRefutation {V : Type*} (φ : CNF V) (steps : List (ResInftyStep V)) : Prop :=
  IsResInftySeq φ steps ∧ ∃ i, ∃ (hi : i < steps.length), steps[i].concl = []

private theorem literal_eval_negate {V : Type*} (σ : V → Bool) (l : Literal V) :
    Literal.eval σ (Std.Sat.Literal.negate l) = !(Literal.eval σ l) := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [Std.Sat.Literal.negate, Literal.eval, h]

/-- **Soundness of `Res(∞)` derivations**: every clause derived in a valid `Res(∞)` sequence
evaluates to `true` under every satisfying assignment of `φ`. -/
theorem isResInftySeq_sound {V : Type*} {φ : CNF V} {steps : List (ResInftyStep V)}
    (hseq : IsResInftySeq φ steps) {σ : V → Bool} (hφ : φ.eval σ = true) :
    ∀ i (hi : i < steps.length), InftyClause.eval σ steps[i].concl = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨hside, hprems⟩ := hseq i hi
    cases hstep : steps[i] with
    | init c =>
      rw [hstep] at hside
      have hc : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hφ c hside
      rw [Clause.eval_eq_true_iff] at hc
      obtain ⟨l, hl, hle⟩ := hc
      simp only [ResInftyStep.concl, InftyClause.eval, List.any_eq_true, List.mem_map]
      exact ⟨[l], ⟨l, hl, rfl⟩, by simp [DNFTerm.eval, hle]⟩
    | taut l =>
      simp only [ResInftyStep.concl, InftyClause.eval, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_true, DNFTerm.eval, List.all_cons, List.all_nil, Bool.and_true,
        literal_eval_negate]
      cases l.eval σ <;> simp
    | emptyTerm =>
      simp [ResInftyStep.concl, InftyClause.eval, DNFTerm.eval]
    | weaken prem concl hsub =>
      have hp : prem ∈ steps[i].prems := by simp [hstep, ResInftyStep.prems]
      obtain ⟨j, hj, hjeq⟩ := hprems prem hp
      have hprem := ih j hj (hj.trans hi)
      rw [hjeq] at hprem
      simp only [InftyClause.eval, List.any_eq_true] at hprem ⊢
      obtain ⟨t, ht, hte⟩ := hprem
      exact ⟨t, hsub t ht, hte⟩
    | conj t₁ t₂ Γ =>
      have hp1 : t₁ :: Γ ∈ steps[i].prems := by simp [hstep, ResInftyStep.prems]
      have hp2 : t₂ :: Γ ∈ steps[i].prems := by simp [hstep, ResInftyStep.prems]
      obtain ⟨j₁, hj₁, hjeq₁⟩ := hprems _ hp1
      obtain ⟨j₂, hj₂, hjeq₂⟩ := hprems _ hp2
      have h1 := ih j₁ hj₁ (hj₁.trans hi)
      have h2 := ih j₂ hj₂ (hj₂.trans hi)
      rw [hjeq₁] at h1
      rw [hjeq₂] at h2
      simp only [ResInftyStep.concl, InftyClause.eval, List.any_cons, Bool.or_eq_true,
        DNFTerm.eval, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
      rcases h1 with ht1 | hΓ
      · rcases h2 with ht2 | hΓ
        · exact Or.inl ⟨ht1, ht2⟩
        · exact Or.inr hΓ
      · exact Or.inr hΓ
    | cut t Γ =>
      have hp1 : t :: Γ ∈ steps[i].prems := by simp [hstep, ResInftyStep.prems]
      have hp2 : (t.map fun l => [l.negate]) ++ Γ ∈ steps[i].prems := by
        simp [hstep, ResInftyStep.prems]
      obtain ⟨j₁, hj₁, hjeq₁⟩ := hprems _ hp1
      obtain ⟨j₂, hj₂, hjeq₂⟩ := hprems _ hp2
      have h1 := ih j₁ hj₁ (hj₁.trans hi)
      have h2 := ih j₂ hj₂ (hj₂.trans hi)
      rw [hjeq₁] at h1
      rw [hjeq₂] at h2
      simp only [ResInftyStep.concl, InftyClause.eval, List.any_cons, List.any_append,
        Bool.or_eq_true] at h1 h2 ⊢
      rcases h1 with ht | hΓ
      · rcases h2 with hneg | hΓ
        · simp only [List.any_eq_true, List.mem_map] at hneg
          obtain ⟨u, ⟨l, hl, rfl⟩, hu⟩ := hneg
          simp only [DNFTerm.eval, List.all_eq_true] at ht
          have hlt := ht l hl
          simp only [DNFTerm.eval, List.all_cons, List.all_nil, Bool.and_true,
            literal_eval_negate, hlt, Bool.not_true, Bool.false_eq_true] at hu
        · exact hΓ
      · exact hΓ

/-- **Refutation soundness of `Res(∞)`**: if a CNF formula `φ` has a `Res(∞)` refutation,
then `φ` is unsatisfiable. -/
theorem not_eval_of_isResInftyRefutation {V : Type*} {φ : CNF V} {steps : List (ResInftyStep V)}
    (href : IsResInftyRefutation φ steps) (σ : V → Bool) :
    φ.eval σ ≠ true := by
  intro hφ
  obtain ⟨hseq, i, hi, hnil⟩ := href
  have h := isResInftySeq_sound hseq hφ i hi
  simp [hnil, InftyClause.eval] at h

end ResInfty

end CslibFrontier.Logics.Propositional.TropicalProofSystems
