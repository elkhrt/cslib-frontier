module
-- upstream: candidate

public import Mathlib.ModelTheory.Satisfiability
public import CslibFrontier.Logics.Propositional.CSP
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Computability.PolyTime.CSP.Boolean
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Complexity.Reduction.Guard
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Relational Constraint Satisfaction Problems and Disjoint Theory Combinations

This module defines constraint satisfaction problems `StructureCSP` and `TheoryCSP` over arbitrary
relational first-order signatures (extended by `⊥` and `=`) using `Cslib.Logic.PL.CSP`, and proves
two polynomial-time complexity theorems in native `Cslib.Complexity.P` under standard Lean axioms:

1. **Constant endomorphisms** (`structureCSP_mem_P_of_hasConstantEndomorphism`): every
   finite-signature relational structure admitting a constant endomorphism has `StructureCSP` in
   `Cslib.Complexity.P`.
2. **Disjoint theory combinations** (`theoryCSP_union_mem_P`): if two cardinality-compatible
   first-order theories over finite, disjoint relational signatures have CSPs in
   `Cslib.Complexity.P`, disequality independence, and existential positive definitions of `≠`,
   then the CSP of their disjoint union belongs to `Cslib.Complexity.P` via variable-identification
   fixed-point iteration.

## Main definitions

* `CslibFrontier.Computability.Complexity.CSP.PPAtom`,
  `CslibFrontier.Computability.Complexity.CSP.PPFormula`: finite primitive positive formulas over a
  first-order signature.
* `CslibFrontier.Computability.Complexity.CSP.AtomSym`,
  `CslibFrontier.Computability.Complexity.CSP.atomArity`: atomic constraint symbols (`⊥`, `=`, or a
  relation symbol) and their arities.
* `CslibFrontier.Computability.Complexity.CSP.StructureCSP`,
  `CslibFrontier.Computability.Complexity.CSP.TheoryCSP`: CSPs of first-order structures and
  theories.
* `CslibFrontier.Computability.Complexity.CSP.unionOfTheories`,
  `CslibFrontier.Computability.Complexity.CSP.projectLeft`,
  `CslibFrontier.Computability.Complexity.CSP.projectRight`: disjoint-signature theory union and
  instance projections.
* `CslibFrontier.Computability.Complexity.CSP.IsDiseqIndependent`,
  `CslibFrontier.Computability.Complexity.CSP.HasEPDefOfNe`,
  `CslibFrontier.Computability.Complexity.CSP.AreCardinalityCompatible`: Nelson–Oppen combination
  hypotheses for relational theories.

## Main results

* `CslibFrontier.Computability.Complexity.CSP.structureCSP_eq_theoryCSP_completeTheory`:
  `StructureCSP L M = TheoryCSP L (L.completeTheory M)`.
* `CslibFrontier.Computability.Complexity.CSP.structureCSP_mem_P_of_hasConstantEndomorphism`:
  structures with a constant endomorphism have polynomial-time solvable CSP.
* `CslibFrontier.Computability.Complexity.CSP.theoryCSP_union_mem_P`: polynomial-time tractability
  of `TheoryCSP` for disjoint cardinality-compatible theory combinations.
-/

public section

namespace CslibFrontier.Computability.Complexity.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM

universe u v u₁ v₁ u₂ v₂ w

section CoreDefs

/-- Atomic conjunct in a primitive positive formula over `L` with variable set `V`. -/
inductive PPAtom (L : Language.{u, v}) (V : Type*) where
  | falsum : PPAtom L V
  | varEq : V → V → PPAtom L V
  | rel {k : ℕ} : L.Relations k → (Fin k → V) → PPAtom L V

/-- Satisfaction of a `PPAtom` in an `L`-structure `M` under variable assignment `v : V → M`. -/
@[expose] def PPAtom.Realize {L : Language.{u, v}} (M : Type w) [L.Structure M] {V : Type*} :
    PPAtom L V → (V → M) → Prop
  | .falsum, _ => False
  | .varEq x y, v => v x = v y
  | .rel R xs, v => Structure.RelMap R (v ∘ xs)

/-- A finite primitive positive formula over `L` with free variables in `V`. -/
structure PPFormula (L : Language.{u, v}) (V : Type*) where
  /-- Number of existentially quantified variables. -/
  numQuant : ℕ
  /-- Atomic conjuncts over free and existentially quantified variables. -/
  atoms : List (PPAtom L (V ⊕ Fin numQuant))

/-- Satisfaction of a `PPFormula` in `M` under assignment `v : V → M`. -/
@[expose] def PPFormula.Realize {L : Language.{u, v}} (M : Type w) [L.Structure M] {V : Type*}
    (φ : PPFormula L V) (v : V → M) : Prop :=
  ∃ u : Fin φ.numQuant → M, ∀ a ∈ φ.atoms, a.Realize M (Sum.elim v u)

/-- A relational structure `M` admits a constant endomorphism if some element `c : M` preserves
every non-empty relation tuple coordinatewise. -/
@[expose] def HasConstantEndomorphism (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ c : M, ∀ {k : ℕ} (r : L.Relations k),
    IsPolymorphism (fun _ : Fin 1 → M => c) {x : Fin k → M | Structure.RelMap r x}

/-- Atomic constraint symbols of a language `L`: falsity `⊥` (arity 0), equality `=` (arity 2),
or a `k`-ary relation symbol `r : L.Relations k`. -/
inductive AtomSym (L : Language.{u, v}) : Type v where
  | falsum : AtomSym L
  | eq : AtomSym L
  | rel (k : ℕ) (r : L.Relations k) : AtomSym L

/-- Declared arity of an atomic constraint symbol (`0` for `⊥`, `2` for `=`, `k` for a `k`-ary
relation). -/
@[expose] def atomArity {L : Language.{u, v}} : AtomSym L → ℕ
  | .falsum => 0
  | .eq => 2
  | .rel k _ => k

/-- A single atomic constraint holds in an `L`-structure `M` under variable assignment `σ : ℕ → M`.
-/
@[expose] def ConstraintHolds {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) (c : Constraint (AtomSym L) ℕ) : Prop :=
  match c.rel with
  | .falsum => False
  | .eq => ∃ (h : c.scope.length = 2),
      σ (c.scope[0]'(by omega)) = σ (c.scope[1]'(by omega))
  | .rel k r => ∃ (h : c.scope.length = k),
      Structure.RelMap r (fun i : Fin k => σ (c.scope[i.1]'(h ▸ i.2)))

/-- A CSP instance `F` is satisfied in `M` by `σ : ℕ → M` if every constraint in `F` holds. -/
@[expose] def InstanceSatisfied {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) (F : CSP (AtomSym L) ℕ) : Prop :=
  ∀ c ∈ F, ConstraintHolds σ c

/-- Maximum variable index occurring in a CSP instance (`0` if no variables occur). -/
@[expose] def maxVar {Rel : Type*} (F : CSP Rel ℕ) : ℕ :=
  F.vars.foldl max 0

/-- Translate a single atomic constraint to a bounded formula in `N` bound variables. -/
noncomputable def constraintFormula {L : Language.{u, v}} (N : ℕ)
    (c : Constraint (AtomSym L) ℕ) : L.BoundedFormula Empty N :=
  match c.rel with
  | .falsum => ⊥
  | .eq =>
    if h : c.scope.length = 2 then
      if h0 : c.scope[0] < N then
        if h1 : c.scope[1] < N then
          (Term.var (Sum.inr (⟨c.scope[0], h0⟩ : Fin N))).bdEqual
            (Term.var (Sum.inr (⟨c.scope[1], h1⟩ : Fin N)))
        else ⊥
      else ⊥
    else ⊥
  | .rel k r =>
    if h : c.scope.length = k then
      if hall : ∀ i : Fin k, c.scope[i.1]'(h ▸ i.2) < N then
        Relations.boundedFormula r fun i =>
          Term.var (Sum.inr (⟨c.scope[i.1]'(h ▸ i.2), hall i⟩ : Fin N))
      else ⊥
    else ⊥

/-- Translate a CSP instance `F` into a conjunction of atomic formulas in `N` bound variables. -/
noncomputable def instanceFormula {L : Language.{u, v}} (N : ℕ)
    (F : CSP (AtomSym L) ℕ) : L.BoundedFormula Empty N :=
  F.foldr (fun c acc => constraintFormula N c ⊓ acc) ⊤

/-- Existential first-order sentence expressing satisfiability of a CSP instance `F`. -/
noncomputable def instanceSentence {L : Language.{u, v}} (F : CSP (AtomSym L) ℕ) : L.Sentence :=
  (instanceFormula (maxVar F + 1) F).exs

/-- The constraint satisfaction problem `CSP(M)` of an `L`-structure `M`. -/
@[expose] def StructureCSP (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set (CSP (AtomSym L) ℕ) :=
  {F | F.WellFormed (atomArity (L := L)) ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F}

/-- The constraint satisfaction problem `CSP(T)` of a first-order theory `T`. -/
@[expose] def TheoryCSP (L : Language.{u, v}) (T : L.Theory) :
    Set (CSP (AtomSym L) ℕ) :=
  {F | F.WellFormed (atomArity (L := L)) ∧ (T ∪ {instanceSentence F}).IsSatisfiable}

/-- Disjoint-signature union `T₁ ∪ T₂` in the sum language `L₁.sum L₂`. -/
@[expose] def unionOfTheories {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : (L₁.sum L₂).Theory :=
  (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory T₁ ∪ (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory T₂

/-- Project a sum-language CSP instance to its `L₁`, `⊥`, and `=` constraints. -/
@[expose] def projectLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₁) ℕ :=
  F.filterMap fun c =>
    match c.rel with
    | .falsum => some ⟨.falsum, c.scope⟩
    | .eq => some ⟨.eq, c.scope⟩
    | .rel k (Sum.inl r) => some ⟨.rel k r, c.scope⟩
    | .rel _ (Sum.inr _) => none

/-- Project a sum-language CSP instance to its `L₂`, `⊥`, and `=` constraints. -/
@[expose] def projectRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₂) ℕ :=
  F.filterMap fun c =>
    match c.rel with
    | .falsum => some ⟨.falsum, c.scope⟩
    | .eq => some ⟨.eq, c.scope⟩
    | .rel _ (Sum.inl _) => none
    | .rel k (Sum.inr r) => some ⟨.rel k r, c.scope⟩

/-- Disequality `≠` is independent from a theory `T` if pairwise satisfiable disequalities over any
satisfiable CSP instance are jointly satisfiable in a single model of `T`. -/
@[expose] def IsDiseqIndependent (L : Language.{u, v}) (T : L.Theory) : Prop :=
  ∀ (F : CSP (AtomSym L) ℕ), F ∈ TheoryCSP L T → ∀ (P : Finset (ℕ × ℕ)),
    (∀ p ∈ P, ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M),
      M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F ∧ σ p.1 ≠ σ p.2) →
    ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M),
      M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F ∧ ∀ p ∈ P, σ p.1 ≠ σ p.2

/-- Disequality `≠` has an existential positive definition in `T` if a finite list of binary
primitive positive formulas defines `≠` in every model of `T`. -/
@[expose] def HasEPDefOfNe (L : Language.{u, v}) (T : L.Theory) : Prop :=
  ∃ ds : List (PPFormula L (Fin 2)),
    ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M],
      M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b]

/-- Two theories `T₁` and `T₂` are cardinality compatible if any pair of satisfiable CSP instances
admits satisfying models of `T₁` and `T₂` of equal cardinality. -/
@[expose] def AreCardinalityCompatible
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∀ (F₁ : CSP (AtomSym L₁) ℕ) (F₂ : CSP (AtomSym L₂) ℕ),
    F₁ ∈ TheoryCSP L₁ T₁ → F₂ ∈ TheoryCSP L₂ T₂ →
    ∃ (M₁ : Type (max u₁ v₁)) (M₂ : Type (max u₂ v₂))
      (_ : Nonempty M₁) (_ : Nonempty M₂)
      (_ : L₁.Structure M₁) (_ : L₂.Structure M₂),
      Nonempty (M₁ ≃ M₂) ∧ M₁ ⊨ T₁ ∧ M₂ ⊨ T₂ ∧
      (∃ σ₁ : ℕ → M₁, InstanceSatisfied σ₁ F₁) ∧
      (∃ σ₂ : ℕ → M₂, InstanceSatisfied σ₂ F₂)

/-- Variable index assigned to a free or existentially quantified variable in `Fin n ⊕ Fin m`. -/
@[expose] def ppVarIndex {n m : ℕ} (args : List ℕ) (base : ℕ) : Fin n ⊕ Fin m → ℕ
  | Sum.inl i => args.getD i.1 0
  | Sum.inr j => base + j.1

/-- Instantiate a single `PPAtom L (Fin n ⊕ Fin m)` under argument list `args` and existential
variable offset `base`. -/
@[expose] def instPPAtom {L : Language.{u, v}} {n m : ℕ}
    (args : List ℕ) (base : ℕ) : PPAtom L (Fin n ⊕ Fin m) → Constraint (AtomSym L) ℕ
  | .falsum => ⟨.falsum, []⟩
  | .varEq x y => ⟨.eq, [ppVarIndex args base x, ppVarIndex args base y]⟩
  | .rel (k := k) r tup => ⟨.rel k r, List.ofFn fun idx => ppVarIndex args base (tup idx)⟩

/-- Instantiate a `PPFormula L (Fin n)` on argument variables `args` using fresh existential
variables starting at `base`. -/
@[expose] def instPPFormula {L : Language.{u, v}} {n : ℕ}
    (φ : PPFormula L (Fin n)) (args : List ℕ) (base : ℕ) : CSP (AtomSym L) ℕ :=
  φ.atoms.map (instPPAtom args base)

end CoreDefs

section SemanticsHelpers

@[instance_reducible]
private def sumStruct {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (M : Type w)
    [s₁ : L₁.Structure M] [s₂ : L₂.Structure M] : (L₁.sum L₂).Structure M where
  funMap | .inl f, xs => @Structure.funMap L₁ M s₁ _ f xs
         | .inr f, xs => @Structure.funMap L₂ M s₂ _ f xs
  RelMap | .inl R, xs => @Structure.RelMap L₁ M s₁ _ R xs
         | .inr R, xs => @Structure.RelMap L₂ M s₂ _ R xs

@[instance_reducible]
private def leftRed (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) (M : Type w)
    [(L₁.sum L₂).Structure M] : L₁.Structure M :=
  (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).reduct M

@[instance_reducible]
private def rightRed (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) (M : Type w)
    [(L₁.sum L₂).Structure M] : L₂.Structure M :=
  (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).reduct M

private theorem instanceSatisfied_append_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : ℕ → M} {F G : CSP (AtomSym L) ℕ} :
    InstanceSatisfied σ (F ++ G) ↔ InstanceSatisfied σ F ∧ InstanceSatisfied σ G := by
  simp [InstanceSatisfied, or_imp, forall_and]

private theorem constraintHolds_congr {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ τ : ℕ → M} {c : Constraint (AtomSym L) ℕ} (h : ∀ v ∈ c.scope, σ v = τ v) :
    ConstraintHolds σ c ↔ ConstraintHolds τ c := by
  cases hr : c.rel with
  | falsum => simp [ConstraintHolds, hr]
  | eq =>
    simp only [ConstraintHolds, hr]
    constructor <;> rintro ⟨hlen, heq⟩ <;> refine ⟨hlen, ?_⟩
    · rw [← h _ (List.getElem_mem _), ← h _ (List.getElem_mem _)]; exact heq
    · rw [h _ (List.getElem_mem _), h _ (List.getElem_mem _)]; exact heq
  | rel k r =>
    simp only [ConstraintHolds, hr]
    constructor <;> rintro ⟨hlen, hrel⟩ <;> refine ⟨hlen, ?_⟩
    · convert hrel using 1; ext i; exact (h _ (List.getElem_mem _)).symm
    · convert hrel using 1; ext i; exact h _ (List.getElem_mem _)

private theorem instanceSatisfied_congr {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ τ : ℕ → M} {F : CSP (AtomSym L) ℕ} (h : ∀ v ∈ F.vars, σ v = τ v) :
    InstanceSatisfied σ F ↔ InstanceSatisfied τ F := by
  constructor <;> intro hsat c hc
  · exact (constraintHolds_congr fun v hv =>
      h v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)).mp (hsat c hc)
  · exact (constraintHolds_congr fun v hv =>
      h v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)).mpr (hsat c hc)

private theorem instanceSatisfied_relabel_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (f : ℕ → ℕ) (σ : ℕ → M) (F : CSP (AtomSym L) ℕ) :
    InstanceSatisfied σ (F.relabel f) ↔ InstanceSatisfied (σ ∘ f) F := by
  have hc : ∀ c : Constraint (AtomSym L) ℕ,
      ConstraintHolds σ (c.relabel f) ↔ ConstraintHolds (σ ∘ f) c := fun c => by
    cases hr : c.rel <;>
      simp [ConstraintHolds, Constraint.relabel, hr, Function.comp_apply]
  simp only [InstanceSatisfied, CSP.relabel, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hc]

private theorem le_maxVar_of_mem_vars {Rel : Type*} {F : CSP Rel ℕ} {v : ℕ} (hv : v ∈ F.vars) :
    v ≤ maxVar F := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧
      ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc a)
      refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right acc x).trans h1
      · exact h2 x hx'
  exact (hfold F.vars 0).2 v hv

private theorem lt_maxVar_add_one {Rel : Type*} {F : CSP Rel ℕ} {c : Constraint Rel ℕ}
    (hc : c ∈ F) {v : ℕ} (hv : v ∈ c.scope) : v < maxVar F + 1 :=
  Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_flatMap.mpr ⟨c, hc, hv⟩))

private theorem realize_constraintFormula_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {N : ℕ} {c : Constraint (AtomSym L) ℕ} (hvars : ∀ v ∈ c.scope, v < N) (xs : Fin N → M)
    (σ : ℕ → M) (hσ : ∀ (v : ℕ) (hv : v < N), σ v = xs ⟨v, hv⟩) :
    (constraintFormula N c).Realize Empty.elim xs ↔ ConstraintHolds σ c := by
  cases hr : c.rel with
  | falsum => simp [constraintFormula, ConstraintHolds, hr]
  | eq =>
    unfold constraintFormula ConstraintHolds; rw [hr]; dsimp only
    by_cases hlen : c.scope.length = 2
    · have h0 : c.scope[0]'(by omega) < N := hvars _ (List.getElem_mem _)
      have h1 : c.scope[1]'(by omega) < N := hvars _ (List.getElem_mem _)
      simp only [hlen, h0, h1, ↓reduceDIte, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inr, exists_true_left]
      rw [hσ _ h0, hσ _ h1]
    · simp [hlen]
  | rel k r =>
    unfold constraintFormula ConstraintHolds; rw [hr]; dsimp only
    by_cases hlen : c.scope.length = k
    · have hall : ∀ i : Fin k, c.scope[i.1]'(hlen ▸ i.2) < N := fun i =>
        hvars _ (List.getElem_mem _)
      rw [dite_eq_left_of_eq_true (eq_true hlen), dite_eq_left_of_eq_true (eq_true hall)]
      simp only [Relations.boundedFormula, BoundedFormula.Realize, Term.realize_var,
        Sum.elim_inr, hlen, exists_true_left]
      have hfun : (fun i : Fin k => xs ⟨c.scope[i.1]'(hlen ▸ i.2), hall i⟩) =
          fun i : Fin k => σ (c.scope[i.1]'(hlen ▸ i.2)) := by
        ext i; exact (hσ _ (hall i)).symm
      rw [hfun]
    · simp [hlen]

private theorem realize_instanceFormula_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {N : ℕ} (G : CSP (AtomSym L) ℕ) (hG : ∀ c ∈ G, ∀ v ∈ c.scope, v < N) (xs : Fin N → M)
    (σ : ℕ → M) (hσ : ∀ (v : ℕ) (hv : v < N), σ v = xs ⟨v, hv⟩) :
    (instanceFormula N G).Realize Empty.elim xs ↔ InstanceSatisfied σ G := by
  induction G with
  | nil => simp [instanceFormula, InstanceSatisfied]
  | cons c G ih =>
    change (constraintFormula N c ⊓ instanceFormula N G).Realize Empty.elim xs ↔ _
    rw [BoundedFormula.realize_inf,
      realize_constraintFormula_iff (hG c List.mem_cons_self) xs σ hσ,
      ih fun c' hc' => hG c' (List.mem_cons_of_mem c hc')]
    simp [InstanceSatisfied]

private theorem realize_instanceSentence_iff {L : Language.{u, v}} {M : Type w} [Nonempty M]
    [L.Structure M] (F : CSP (AtomSym L) ℕ) :
    M ⊨ instanceSentence F ↔ ∃ σ : ℕ → M, InstanceSatisfied σ F := by
  rw [Sentence.Realize, instanceSentence, BoundedFormula.realize_exs]
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hemp]
  constructor
  · rintro ⟨xs, hxs⟩
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let σ : ℕ → M := fun v => if h : v < maxVar F + 1 then xs ⟨v, h⟩ else m₀
    exact ⟨σ, (realize_instanceFormula_iff F (fun c hc v hv => lt_maxVar_add_one hc hv)
      xs σ (fun v hv => by simp only [σ, hv, ↓reduceDIte])).mp hxs⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨fun i => σ i.1, (realize_instanceFormula_iff F (fun c hc v hv => lt_maxVar_add_one hc hv)
      (fun i => σ i.1) σ (fun _ _ => rfl)).mpr hσ⟩

private theorem mem_theoryCSP_of_model {L : Language.{u, v}} {T : L.Theory} {M : Type w}
    [Nonempty M] [L.Structure M] [M ⊨ T] {F : CSP (AtomSym L) ℕ}
    (hF : F.WellFormed (atomArity (L := L))) (σ : ℕ → M) (hσ : InstanceSatisfied σ F) :
    F ∈ TheoryCSP L T := by
  refine ⟨hF, ?_⟩
  have hmod : M ⊨ (T ∪ {instanceSentence F}) := by
    rw [Theory.model_union_iff, Theory.model_singleton_iff]
    exact ⟨inferInstance, (realize_instanceSentence_iff F).mpr ⟨σ, hσ⟩⟩
  exact Theory.Model.isSatisfiable M

private theorem exists_model_of_mem_theoryCSP {L : Language.{u, v}} {T : L.Theory}
    {F : CSP (AtomSym L) ℕ} (h : F ∈ TheoryCSP L T) :
    ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M),
      M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F := by
  obtain ⟨_, ⟨M⟩⟩ := h
  have hmod : M ⊨ (T ∪ {instanceSentence F}) := inferInstance
  rw [Theory.model_union_iff, Theory.model_singleton_iff] at hmod
  exact ⟨M, inferInstance, inferInstance, hmod.1, (realize_instanceSentence_iff F).mp hmod.2⟩

/-- For every nonempty `L`-structure `M`, `StructureCSP L M` equals
`TheoryCSP L (L.completeTheory M)`. -/
theorem structureCSP_eq_theoryCSP_completeTheory {L : Language.{u, v}} {M : Type w}
    [Nonempty M] [L.Structure M] :
    StructureCSP L M = TheoryCSP L (L.completeTheory M) := by
  ext F
  constructor
  · rintro ⟨hF, σ, hσ⟩; exact mem_theoryCSP_of_model hF σ hσ
  · intro hF
    obtain ⟨N, _, _, hN, σ, hσ⟩ := exists_model_of_mem_theoryCSP hF
    have hNsat : N ⊨ instanceSentence F := (realize_instanceSentence_iff F).mpr ⟨σ, hσ⟩
    have hMsat : M ⊨ instanceSentence F := by
      by_contra hnot
      have hmem : (instanceSentence F).not ∈ L.completeTheory M := by
        simpa [Language.completeTheory, Sentence.realize_not] using hnot
      exact (Sentence.realize_not (φ := instanceSentence F) (M := N)).mp
        (hN.realize_of_mem _ hmem) hNsat
    exact ⟨hF.1, (realize_instanceSentence_iff F).mp hMsat⟩

private theorem wellFormed_projectLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} (hF : F.WellFormed (atomArity (L := L₁.sum L₂))) :
    (projectLeft F).WellFormed (atomArity (L := L₁)) := by
  intro c hc
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hlen := hF c' hc'
  cases hr : c'.rel with
  | falsum => simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | eq => simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | rel k r =>
    rcases r with r | r
    · simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
    · simp [hr] at heq

private theorem wellFormed_projectRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} (hF : F.WellFormed (atomArity (L := L₁.sum L₂))) :
    (projectRight F).WellFormed (atomArity (L := L₂)) := by
  intro c hc
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hlen := hF c' hc'
  cases hr : c'.rel with
  | falsum => simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | eq => simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | rel k r =>
    rcases r with r | r
    · simp [hr] at heq
    · simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen

private theorem mem_vars_of_mem_projectLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} {v : ℕ} (hv : v ∈ (projectLeft F).vars) : v ∈ F.vars := by
  obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hsc : c'.scope = c.scope := by
    cases hr : c'.rel with
    | falsum => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | eq => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | rel k r =>
      rcases r with r | r
      · simp only [hr, Option.some.injEq] at heq; rw [← heq]
      · simp [hr] at heq
  exact List.mem_flatMap.mpr ⟨c', hc', hsc ▸ hvc⟩

private theorem mem_vars_of_mem_projectRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} {v : ℕ} (hv : v ∈ (projectRight F).vars) : v ∈ F.vars := by
  obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hsc : c'.scope = c.scope := by
    cases hr : c'.rel with
    | falsum => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | eq => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | rel k r =>
      rcases r with r | r
      · simp [hr] at heq
      · simp only [hr, Option.some.injEq] at heq; rw [← heq]
  exact List.mem_flatMap.mpr ⟨c', hc', hsc ▸ hvc⟩

private theorem instanceSatisfied_sum_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [st : (L₁.sum L₂).Structure M]
    (σ : ℕ → M) (F : CSP (AtomSym (L₁.sum L₂)) ℕ) :
    @InstanceSatisfied (L₁.sum L₂) M st σ F ↔
      @InstanceSatisfied L₁ M (leftRed L₁ L₂ M) σ (projectLeft F) ∧
        @InstanceSatisfied L₂ M (rightRed L₁ L₂ M) σ (projectRight F) := by
  constructor
  · intro hsat
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have h' := hsat c' hc'
      cases hr : c'.rel with
      | falsum => simp [ConstraintHolds, hr] at h'
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq; simpa [ConstraintHolds, hr] using h'
      | rel k r =>
        rcases r with r | r
        · simp only [hr, Option.some.injEq] at heq; subst heq
          simp only [ConstraintHolds, hr] at h'; exact h'
        · simp [hr] at heq
    · obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have h' := hsat c' hc'
      cases hr : c'.rel with
      | falsum => simp [ConstraintHolds, hr] at h'
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq; simpa [ConstraintHolds, hr] using h'
      | rel k r =>
        rcases r with r | r
        · simp [hr] at heq
        · simp only [hr, Option.some.injEq] at heq; subst heq
          simp only [ConstraintHolds, hr] at h'; exact h'
  · rintro ⟨h1, h2⟩ c hc
    cases hr : c.rel with
    | falsum =>
      simpa [ConstraintHolds, hr] using h1 ⟨.falsum, c.scope⟩
        (List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩)
    | eq =>
      simpa [ConstraintHolds, hr] using h1 ⟨.eq, c.scope⟩
        (List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩)
    | rel k r =>
      rcases r with r | r
      · have h' := h1 ⟨.rel k r, c.scope⟩ (List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩)
        simp only [ConstraintHolds, hr] at h' ⊢; exact h'
      · have h' := h2 ⟨.rel k r, c.scope⟩ (List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩)
        simp only [ConstraintHolds, hr] at h' ⊢; exact h'

private theorem instanceSatisfied_map_equiv {L : Language.{u, v}} {M N : Type*} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {σ : ℕ → M} {F : CSP (AtomSym L) ℕ} :
    InstanceSatisfied (e ∘ σ) F ↔ InstanceSatisfied σ F := by
  have hc : ∀ c : Constraint (AtomSym L) ℕ,
      ConstraintHolds (e ∘ σ) c ↔ ConstraintHolds σ c := fun c => by
    cases hr : c.rel with
    | falsum => simp [ConstraintHolds, hr]
    | eq => simp [ConstraintHolds, hr, e.injective.eq_iff]
    | rel k r =>
      simp only [ConstraintHolds, hr, Function.comp_apply]
      constructor <;> rintro ⟨hlen, hrel⟩ <;> refine ⟨hlen, ?_⟩
      · exact (e.map_rel r _).mp hrel
      · exact (e.map_rel r _).mpr hrel
  simp only [InstanceSatisfied, hc]

private theorem wellFormed_instPPFormula {L : Language.{u, v}} {n : ℕ}
    (φ : PPFormula L (Fin n)) (args : List ℕ) (base : ℕ) :
    (instPPFormula φ args base).WellFormed (atomArity (L := L)) := by
  intro c hc
  obtain ⟨at_, _, rfl⟩ := List.mem_map.mp hc
  cases at_ with
  | falsum => rfl
  | varEq _ _ => rfl
  | rel _ _ => simp [instPPAtom, atomArity]

private theorem instanceSatisfied_instPPFormula_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} (φ : PPFormula L (Fin n)) (args : List ℕ) (hlen : args.length = n)
    (base : ℕ) (σ : ℕ → M) :
    InstanceSatisfied σ (instPPFormula φ args base) ↔
      ∀ at_ ∈ φ.atoms,
        at_.Realize M (Sum.elim (fun i : Fin n => σ (args[i.1]'(hlen ▸ i.2)))
          (fun j : Fin φ.numQuant => σ (base + j.1))) := by
  have hvar : ∀ (v : Fin n ⊕ Fin φ.numQuant),
      σ (ppVarIndex args base v) =
        Sum.elim (fun a : Fin n => σ (args[a.1]'(hlen ▸ a.2)))
          (fun j : Fin φ.numQuant => σ (base + j.1)) v := by
    rintro (i | j)
    · dsimp only [ppVarIndex, Sum.elim_inl]
      have hi : i.1 < args.length := hlen.symm ▸ i.2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · rfl
  simp only [InstanceSatisfied, instPPFormula, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun at_ _ => ?_
  cases at_ with
  | falsum => simp [instPPAtom, ConstraintHolds, PPAtom.Realize]
  | varEq x y =>
    simp only [instPPAtom, ConstraintHolds, PPAtom.Realize, List.length_cons, List.length_nil,
      Nat.reduceAdd, exists_true_left, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hvar x, hvar y]
  | rel r tup =>
    simp only [instPPAtom, ConstraintHolds, PPAtom.Realize, List.length_ofFn, exists_true_left,
      List.getElem_ofFn]
    have hfun : (fun idx => σ (ppVarIndex args base (tup idx))) =
        (Sum.elim (fun a : Fin n => σ (args[a.1]'(hlen ▸ a.2)))
          (fun j : Fin φ.numQuant => σ (base + j.1))) ∘ tup :=
      funext fun idx => hvar (tup idx)
    rw [hfun]

private theorem computableInPolyTime_cspVars {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (CSP.vars (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encList encNat) := by
  unfold CSP.vars
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
    (encConstraint_scope_polyTime (ComputableInPolyTime.snd (encCSP encRel encNat)
      (encConstraint encRel encNat)))

private theorem computableInPolyTime_maxVar {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (maxVar (Rel := Rel)) (encCSP encRel encNat) encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encNat encNat) encBool := by fun_prop
    refine (hle.ite (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat)).of_enc_eq fun p => ?_
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]
  have hvars := computableInPolyTime_cspVars encRel
  have hfold_mem : ∀ (l : List ℕ) (acc : ℕ), l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
    intro l; induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons a l ih =>
      intro acc
      rcases ih (max acc a) with h | h
      · rw [List.foldl_cons, h]
        rcases le_total acc a with hle | hle
        · right; rw [max_eq_right hle]; exact List.mem_cons_self
        · left; exact max_eq_left hle
      · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem a h
  unfold maxVar
  exact ComputableInPolyTime.foldl' hvars (ComputableInPolyTime.const 0) hstep
    hvars.polyBounded_length fun F i _ => by
      rcases hfold_mem (F.vars.take i) 0 with h0 | hmem
      · rw [h0]; exact Nat.zero_le _
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          F.vars _ (List.mem_of_mem_take hmem))

private theorem computableInPolyTime_instPPFormula {L : Language.{0, 0}} {γ : Type} {n : ℕ}
    {encIn : γ ↪ List Bool} (encL : AtomSym L ↪ List Bool) (φ : PPFormula L (Fin n))
    {args : γ → List ℕ} {base : γ → ℕ}
    (hargs : ComputableInPolyTime args encIn (encList encNat))
    (hbase : ComputableInPolyTime base encIn encNat) :
    ComputableInPolyTime (fun x => instPPFormula φ (args x) (base x))
      encIn (encCSP encL encNat) := by
  have hvar : ∀ v : Fin n ⊕ Fin φ.numQuant,
      ComputableInPolyTime (fun x => ppVarIndex (args x) (base x) v) encIn encNat := by
    rintro (i | j)
    · exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hargs.prod (ComputableInPolyTime.const i.1))
    · exact ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const j.1)
  unfold instPPFormula
  refine ComputableInPolyTime.mapConst φ.atoms fun at_ _ => ?_
  cases at_ with
  | falsum =>
    exact ComputableInPolyTime.const (⟨AtomSym.falsum, []⟩ : Constraint (AtomSym L) ℕ)
  | varEq x y =>
    unfold instPPAtom
    exact encConstraint_mk_polyTime (ComputableInPolyTime.const (AtomSym.eq : AtomSym L))
      ((ComputableInPolyTime.cons encNat).comp
        ((hvar x).prod ((ComputableInPolyTime.cons encNat).comp
          ((hvar y).prod (ComputableInPolyTime.const [])))))
  | @rel k r tup =>
    unfold instPPAtom
    have hscope : ComputableInPolyTime
        (fun x => (List.finRange k).map fun idx => ppVarIndex (args x) (base x) (tup idx))
        encIn (encList encNat) :=
      ComputableInPolyTime.mapConst (List.finRange k) fun idx _ => hvar (tup idx)
    refine encConstraint_mk_polyTime (ComputableInPolyTime.const (AtomSym.rel k r)) ?_
    refine hscope.of_enc_eq fun x => ?_
    congr 1
    exact List.ofFn_eq_map (f := fun idx : Fin k => ppVarIndex (args x) (base x) (tup idx))

end SemanticsHelpers

section TractabilityAndCombination

private theorem computableInPolyTime_singletonConstraint {α Rel : Type}
    {encIn : α ↪ List Bool} (encRel : Rel ↪ List Bool) (r : Rel)
    {scope : α → List ℕ} (hscope : ComputableInPolyTime scope encIn (encList encNat)) :
    ComputableInPolyTime (fun x => ([⟨r, scope x⟩] : CSP Rel ℕ)) encIn (encCSP encRel encNat) := by
  unfold encCSP
  exact ComputableInPolyTime.cons'
    (encConstraint_mk_polyTime (ComputableInPolyTime.const (encOut := encRel) r) hscope)
    (ComputableInPolyTime.const (encOut := encList (encConstraint encRel encNat)) [])

/-- Every finite-signature relational structure admitting a constant endomorphism has
`StructureCSP` in `Cslib.Complexity.P`. -/
theorem structureCSP_mem_P_of_hasConstantEndomorphism {L : Language.{0, 0}}
    [Finite (AtomSym L)] (enc : AtomSym L ↪ List Bool)
    {M : Type w} [L.Structure M] (hconst : HasConstantEndomorphism L M) :
    StructureCSP L M ∈ P (encCSP enc encNat) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hconst
  let okSym : AtomSym L → Bool
    | .falsum => false
    | .eq => true
    | .rel k r => decide (Structure.RelMap r (fun _ : Fin k => c₀))
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    CSP.validArity atomArity F && F.all fun c => okSym c.rel
  refine ⟨dec, ?_, fun F => ?_⟩
  · have hok : ComputableInPolyTime okSym enc encBool := ComputableInPolyTime.of_finite _
    have hall : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.all fun c => okSym c.rel)
        (encCSP enc encNat) encBool :=
      ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
        (hok.comp (encConstraint_rel_polyTime
          (ComputableInPolyTime.snd (encCSP enc encNat) (encConstraint enc encNat))))
    exact (CSP.computableInPolyTime_validArity enc atomArity).bool_and' hall
  · simp only [dec, StructureCSP, Set.mem_ofPred_eq, Bool.and_eq_true,
      CSP.validArity_eq_true_iff, List.all_eq_true]
    refine and_congr_right fun hWF => ⟨?_, ?_⟩
    · rintro ⟨σ, hσ⟩ c hc
      cases hr : c.rel with
      | falsum => have hsat := hσ c hc; simp [ConstraintHolds, hr] at hsat
      | eq => rfl
      | rel k r =>
        obtain ⟨hlen, hrel⟩ := by simpa [ConstraintHolds, hr] using hσ c hc
        have hconst_rel : Structure.RelMap r (fun _ : Fin k => c₀) :=
          hc₀ r (fun _ => fun i => σ (c.scope[i.1]'(hlen ▸ i.2))) (fun _ => hrel)
        simpa [okSym] using hconst_rel
    · intro hall
      refine ⟨fun _ => c₀, fun c hc => ?_⟩
      have hlen := hWF c hc; have hcok := hall c hc
      cases hr : c.rel with
      | falsum => simp [okSym, hr] at hcok
      | eq => simp only [ConstraintHolds, hr]; exact ⟨by simpa [atomArity, hr] using hlen, trivial⟩
      | rel k r =>
        simp only [okSym, hr, decide_eq_true_eq] at hcok
        simp only [ConstraintHolds, hr]; exact ⟨by simpa [atomArity, hr] using hlen, hcok⟩

private theorem exists_perm_agree_on_finset {M : Type*} (V : Finset ℕ) (g h : ℕ → M)
    (hg : Set.InjOn g V) (hh : Set.InjOn h V) :
    ∃ π : Equiv.Perm M, ∀ v ∈ V, π (g v) = h v := by
  classical
  induction V using Finset.induction with
  | empty => exact ⟨Equiv.refl M, fun _ h => nomatch h⟩
  | insert a V ha ih =>
    have hsub : (V : Set ℕ) ⊆ (insert a V : Finset ℕ) := by simp
    obtain ⟨π, hπ⟩ := ih (hg.mono hsub) (hh.mono hsub)
    refine ⟨π.trans (Equiv.swap (π (g a)) (h a)), fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp
    · have hne_x : π (g v) ≠ π (g a) := fun heq =>
        ha (hg (Finset.mem_insert_of_mem hv') (Finset.mem_insert_self a V) (π.injective heq) ▸ hv')
      have hne_y : π (g v) ≠ h a := fun heq =>
        ha (hh (Finset.mem_insert_of_mem hv') (Finset.mem_insert_self a V)
          ((hπ v hv').symm.trans heq) ▸ hv')
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y, hπ v hv']

private theorem length_encCSP_relabel_le {Rel : Type} (encRel : Rel ↪ List Bool)
    (F : CSP Rel ℕ) (f : ℕ → ℕ) (hf : ∀ v, f v ≤ v) :
    (encCSP encRel encNat (F.relabel f)).length ≤ (encCSP encRel encNat F).length := by
  unfold CSP.relabel encCSP
  refine length_encList_map_le (encConstraint encRel encNat) (encConstraint encRel encNat)
    fun c _ => ?_
  simp only [encConstraint_apply, Constraint.relabel, length_encPair]
  refine Nat.add_le_add_left ?_ _
  refine length_encList_map_le encNat encNat fun v _ => ?_
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hf v)

private theorem ep_diseq_extension {L : Language.{0, 0}} {T : L.Theory}
    {ds : List (PPFormula L (Fin 2))}
    (hds : ∀ (M : Type) [Nonempty M] [L.Structure M],
      M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b])
    {projG : CSP (AtomSym L) ℕ} (hWF : projG.WellFormed (atomArity (L := L)))
    (V : Finset ℕ) (BG : ℕ)
    (hBG_proj : ∀ v ∈ projG.vars, v < BG) (hBG_V : ∀ v ∈ V, v < BG)
    (A : Type) [Nonempty A] [L.Structure A] (hTA : A ⊨ T)
    (σA : ℕ → A) (hσA_sat : InstanceSatisfied σA projG) (hσA_inj : Set.InjOn σA V) :
    ∃ G' : CSP (AtomSym L) ℕ,
      G' ∈ TheoryCSP L T ∧
      ∀ (M : Type) [Nonempty M] [L.Structure M], M ⊨ T →
        ∀ s : ℕ → M, InstanceSatisfied s G' → InstanceSatisfied s projG ∧ Set.InjOn s V := by
  classical
  let P : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p => p.1 < p.2
  let plist : List (ℕ × ℕ) := P.val.toList
  have hex_disj : ∀ p ∈ plist, ∃ φ ∈ ds, φ.Realize A ![σA p.1, σA p.2] := by
    intro p hp
    obtain ⟨hVV, hlt⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hp)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hVV
    exact (hds A hTA (σA p.1) (σA p.2)).mp fun heq => hlt.ne (hσA_inj h1 h2 heq)
  let pick (p : ℕ × ℕ) : PPFormula L (Fin 2) :=
    if h : p ∈ plist then (hex_disj p h).choose else ⟨0, []⟩
  have hstep_le : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (pick x).numQuant) acc ∧
      ∀ x ∈ l, (pick x).numQuant ≤ l.foldl (fun a x => max a (pick x).numQuant) acc := by
    intro l; induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (pick a).numQuant)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  let step : ℕ := 1 + plist.foldl (fun acc p => max acc (pick p).numQuant) 0
  let G' : CSP (AtomSym L) ℕ :=
    projG ++ plist.zipIdx.flatMap fun pi =>
      instPPFormula (pick pi.1) [pi.1.1, pi.1.2] (BG + pi.2 * step)
  refine ⟨G', ?_, ?_⟩
  · have hWF' : G'.WellFormed atomArity := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hWF c h1
      · obtain ⟨⟨p, idx⟩, _, hc_in⟩ := List.mem_flatMap.mp h2
        exact wellFormed_instPPFormula (pick p) [p.1, p.2] _ c hc_in
    have hex_y : ∀ idx : Fin plist.length, ∃ ys : Fin (pick plist[idx.1]).numQuant → A,
        ∀ at_ : PPAtom L (Fin 2 ⊕ Fin (pick plist[idx.1]).numQuant),
          at_ ∈ (pick plist[idx.1]).atoms →
          at_.Realize A (Sum.elim ![σA plist[idx.1].1, σA plist[idx.1].2] ys) := by
      intro idx
      have hmem : plist[idx.1] ∈ plist := List.getElem_mem idx.2
      have hpick : pick plist[idx.1] = (hex_disj plist[idx.1] hmem).choose :=
        dite_eq_left_of_eq_true (eq_true hmem)
      rw [hpick]; exact (hex_disj plist[idx.1] hmem).choose_spec.2
    choose y hy using hex_y
    let τ : ℕ → A := fun w =>
      if w < BG then σA w
      else
        let idx := (w - BG) / step
        if hidx : idx < plist.length then
          let r := (w - BG) % step
          if hr : r < (pick plist[idx]).numQuant then y ⟨idx, hidx⟩ ⟨r, hr⟩ else σA w
        else σA w
    refine mem_theoryCSP_of_model hWF' τ ?_
    rw [instanceSatisfied_append_iff]
    refine ⟨(instanceSatisfied_congr fun w hw => by simp [τ, hBG_proj w hw]).mpr hσA_sat, ?_⟩
    intro c hc
    obtain ⟨⟨p, idx⟩, hpi, hc_in⟩ := List.mem_flatMap.mp hc
    have hget := (List.mem_zipIdx_iff_getElem? (l := plist)).mp hpi
    have hidx_lt : idx < plist.length := by
      rcases hq : plist[idx]? with _ | val
      · simp [hq] at hget
      · exact (List.getElem?_eq_some_iff.mp hq).1
    have hp_eq : plist[idx] = p :=
      Option.some.inj (by simpa [List.getElem?_eq_getElem hidx_lt] using hget)
    subst hp_eq
    have hp_inP : plist[idx] ∈ P := Multiset.mem_toList.mp (List.getElem_mem hidx_lt)
    obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp_inP
    obtain ⟨h1V, h2V⟩ := Finset.mem_product.mp hVV
    have hlt1 : plist[idx].1 < BG := hBG_V _ h1V
    have hlt2 : plist[idx].2 < BG := hBG_V _ h2V
    have hstep_pos : 0 < step := by omega
    have hbound_ev : (pick plist[idx]).numQuant < step := by
      have := (hstep_le plist 0).2 plist[idx] (List.getElem_mem hidx_lt); omega
    have hall : InstanceSatisfied τ (instPPFormula (pick plist[idx]) [plist[idx].1, plist[idx].2]
        (BG + idx * step)) := by
      rw [instanceSatisfied_instPPFormula_iff (pick plist[idx]) [plist[idx].1, plist[idx].2] rfl]
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize A at_) ?_)).mpr
        (hy ⟨idx, hidx_lt⟩)
      ext x
      cases x with
      | inl i => fin_cases i <;> simp [τ, hlt1, hlt2]
      | inr j =>
        dsimp only [Sum.elim_inr]
        have hge : ¬(BG + idx * step + j.1 < BG) := by omega
        have hmul : idx * step = step * idx := Nat.mul_comm _ _
        have hsub : BG + idx * step + j.1 - BG = j.1 + step * idx := by omega
        have hj_lt : j.1 < step := lt_trans j.2 hbound_ev
        have hdiv : (BG + idx * step + j.1 - BG) / step = idx :=
          calc (BG + idx * step + j.1 - BG) / step
              = (j.1 + step * idx) / step := by rw [hsub]
            _ = j.1 / step + idx := Nat.add_mul_div_left _ _ hstep_pos
            _ = idx := by rw [Nat.div_eq_of_lt hj_lt, zero_add]
        have hmod : (BG + idx * step + j.1 - BG) % step = j.1 :=
          calc (BG + idx * step + j.1 - BG) % step
              = (j.1 + step * idx) % step := by rw [hsub]
            _ = j.1 % step := Nat.add_mul_mod_self_left _ _ _
            _ = j.1 := Nat.mod_eq_of_lt hj_lt
        simp only [τ, hge, ↓reduceIte]
        have hdiv_lt : (BG + idx * step + j.1 - BG) / step < plist.length := hdiv.symm ▸ hidx_lt
        rw [dite_eq_left_of_eq_true (eq_true hdiv_lt)]
        have hget_eq : plist[(BG + idx * step + j.1 - BG) / step]'hdiv_lt = plist[idx]'hidx_lt := by
          congr 1
        have hr_lt : (BG + idx * step + j.1 - BG) % step <
            (pick (plist[(BG + idx * step + j.1 - BG) / step]'hdiv_lt)).numQuant := by
          rw [hget_eq, hmod]; exact j.2
        rw [dite_eq_left_of_eq_true (eq_true hr_lt)]
        have hcast : ∀ (k : ℕ) (hk : k < plist.length) (r : ℕ)
            (hr : r < (pick plist[k]).numQuant),
            k = idx → r = j.1 → y ⟨k, hk⟩ ⟨r, hr⟩ = y ⟨idx, hidx_lt⟩ j := by
          intro k hk r hr rfl rfl; rfl
        exact hcast _ _ _ _ hdiv hmod
    exact hall c hc_in
  · intro M _ _ hMT s hs
    rw [instanceSatisfied_append_iff] at hs
    refine ⟨hs.1, fun x hx y hy hxy => ?_⟩
    have hpair_ne : ∀ a b, a ∈ V → b ∈ V → a < b → s a ≠ s b := by
      intro a b ha hb hlt
      have hp_inL : (a, b) ∈ plist :=
        Multiset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_inL
      have hzip_mem : ((a, b), idx) ∈ plist.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
      have hpart : InstanceSatisfied s (instPPFormula (pick (a, b)) [a, b] (BG + idx * step)) :=
        fun c hc => hs.2 c (List.mem_flatMap.mpr ⟨((a, b), idx), hzip_mem, hc⟩)
      have hall := (instanceSatisfied_instPPFormula_iff _ _ rfl _ s).mp hpart
      apply (hds M hMT (s a) (s b)).mpr
      refine ⟨pick (a, b), by simpa [pick, hp_inL] using (hex_disj (a, b) hp_inL).choose_spec.1,
        fun j => s (BG + idx * step + j.1), ?_⟩
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hall
      ext w
      cases w with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy (hpair_ne x y hx hy hlt)
    · exact heq
    · exact absurd hxy.symm (hpair_ne y x hy hx hgt)

private theorem finite_atomSym_sum {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)] : Finite (AtomSym (L₁.sum L₂)) := by
  let f : AtomSym (L₁.sum L₂) → AtomSym L₁ ⊕ AtomSym L₂
    | .falsum => .inl .falsum
    | .eq => .inl .eq
    | .rel k (.inl r) => .inl (.rel k r)
    | .rel k (.inr r) => .inr (.rel k r)
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum => cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => rcases r with r | r <;> simp [f] at hab
  | eq => cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => rcases r with r | r <;> simp [f] at hab
  | rel _ r₁ => cases b with
    | falsum => rcases r₁ with r₁ | r₁ <;> simp [f] at hab
    | eq => rcases r₁ with r₁ | r₁ <;> simp [f] at hab
    | rel _ r₂ => rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂ <;> first
      | (simp [f] at hab; done)
      | (simp only [f, Sum.inl.injEq, Sum.inr.injEq, AtomSym.rel.injEq] at hab
         rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl)

private theorem computableInPolyTime_projectLeft {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    ComputableInPolyTime (projectLeft (L₁ := L₁) (L₂ := L₂))
      (encCSP enc₁₂ encNat) (encCSP enc₁ encNat) := by
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let projOne (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₁) ℕ :=
    match c.rel with
    | .falsum => [⟨.falsum, c.scope⟩]
    | .eq => [⟨.eq, c.scope⟩]
    | .rel k (.inl r) => [⟨.rel k r, c.scope⟩]
    | .rel _ (.inr _) => []
  have hbody : ComputableInPolyTime
      (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ => projOne p.2)
      (encPair (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat)) (encCSP enc₁ encNat) := by
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    exact (ComputableInPolyTime.finite_cases (output := encCSP enc₁ encNat) htag
      (branch := fun (s : AtomSym (L₁.sum L₂))
        (p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
        (match s with
        | .falsum => [⟨.falsum, p.2.scope⟩]
        | .eq => [⟨.eq, p.2.scope⟩]
        | .rel k (.inl r) => [⟨.rel k r, p.2.scope⟩]
        | .rel _ (.inr _) => [] : CSP (AtomSym L₁) ℕ))
      (fun s => by
        cases s with
        | falsum => exact computableInPolyTime_singletonConstraint enc₁ .falsum hsc
        | eq => exact computableInPolyTime_singletonConstraint enc₁ .eq hsc
        | rel k r =>
          rcases r with r | r
          · exact computableInPolyTime_singletonConstraint enc₁ (.rel k r) hsc
          · exact ComputableInPolyTime.const (encOut := encCSP enc₁ encNat) [])).of_enc_eq
      fun _ => rfl
  have hflat : ComputableInPolyTime (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.flatMap projOne)
      (encCSP enc₁₂ encNat) (encCSP enc₁ encNat) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hbody
  refine hflat.of_enc_eq fun F => congrArg (encCSP enc₁ encNat) ?_
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (c :: F).filterMap _ = (c :: F).flatMap projOne
    rw [List.filterMap_cons, List.flatMap_cons]
    cases hr : c.rel with
    | falsum | eq => simpa [projectLeft, projOne, hr] using ih
    | rel k r => rcases r with r | r <;> simpa [projectLeft, projOne, hr] using ih

private theorem computableInPolyTime_projectRight {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₂ : AtomSym L₂ ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    ComputableInPolyTime (projectRight (L₁ := L₁) (L₂ := L₂))
      (encCSP enc₁₂ encNat) (encCSP enc₂ encNat) := by
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let projOne (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₂) ℕ :=
    match c.rel with
    | .falsum => [⟨.falsum, c.scope⟩]
    | .eq => [⟨.eq, c.scope⟩]
    | .rel _ (.inl _) => []
    | .rel k (.inr r) => [⟨.rel k r, c.scope⟩]
  have hbody : ComputableInPolyTime
      (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ => projOne p.2)
      (encPair (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat)) (encCSP enc₂ encNat) := by
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd
      (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
    exact (ComputableInPolyTime.finite_cases (output := encCSP enc₂ encNat) htag
      (branch := fun (s : AtomSym (L₁.sum L₂))
        (p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
        (match s with
        | .falsum => [⟨.falsum, p.2.scope⟩]
        | .eq => [⟨.eq, p.2.scope⟩]
        | .rel _ (.inl _) => []
        | .rel k (.inr r) => [⟨.rel k r, p.2.scope⟩] : CSP (AtomSym L₂) ℕ))
      (fun s => by
        cases s with
        | falsum => exact computableInPolyTime_singletonConstraint enc₂ .falsum hsc
        | eq => exact computableInPolyTime_singletonConstraint enc₂ .eq hsc
        | rel k r =>
          rcases r with r | r
          · exact ComputableInPolyTime.const (encOut := encCSP enc₂ encNat) []
          · exact computableInPolyTime_singletonConstraint enc₂ (.rel k r) hsc)).of_enc_eq
      fun _ => rfl
  have hflat : ComputableInPolyTime (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.flatMap projOne)
      (encCSP enc₁₂ encNat) (encCSP enc₂ encNat) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hbody
  refine hflat.of_enc_eq fun F => congrArg (encCSP enc₂ encNat) ?_
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (c :: F).filterMap _ = (c :: F).flatMap projOne
    rw [List.filterMap_cons, List.flatMap_cons]
    cases hr : c.rel with
    | falsum | eq => simpa [projectRight, projOne, hr] using ih
    | rel k r => rcases r with r | r <;> simpa [projectRight, projOne, hr] using ih

/-- **Polynomial-time tractability of disjoint theory combinations.**
Let `T₁` and `T₂` be cardinality-compatible theories over finite, disjoint relational signatures
`L₁` and `L₂` whose CSPs lie in `Cslib.Complexity.P`. If `≠` is independent from both `T₁` and `T₂`
and has an existential positive definition in both `T₁` and `T₂`, then `TheoryCSP (L₁.sum L₂)
(unionOfTheories T₁ T₂)` lies in `Cslib.Complexity.P`. -/
theorem theoryCSP_union_mem_P {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hcompat : AreCardinalityCompatible T₁ T₂)
    (hP₁ : TheoryCSP L₁ T₁ ∈ P (encCSP enc₁ encNat))
    (hP₂ : TheoryCSP L₂ T₂ ∈ P (encCSP enc₂ encNat))
    (hind₁ : IsDiseqIndependent L₁ T₁) (hind₂ : IsDiseqIndependent L₂ T₂)
    (hep₁ : HasEPDefOfNe L₁ T₁) (hep₂ : HasEPDefOfNe L₂ T₂) :
    TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ∈ P (encCSP enc₁₂ encNat) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  obtain ⟨dec₁, hdec₁_poly, hdec₁_spec⟩ := hP₁
  obtain ⟨dec₂, hdec₂_poly, hdec₂_spec⟩ := hP₂
  obtain ⟨ds₁, hds₁⟩ := hep₁
  obtain ⟨ds₂, hds₂⟩ := hep₂
  let canBeNeq₁ (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (u v : ℕ) : Bool :=
    ds₁.any fun φ => dec₁ (projectLeft F ++ instPPFormula φ [u, v] (maxVar F + 1))
  let canBeNeq₂ (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (u v : ℕ) : Bool :=
    ds₂.any fun φ => dec₂ (projectRight F ++ instPPFormula φ [u, v] (maxVar F + 1))
  let mustMerge (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (p : ℕ × ℕ) : Bool :=
    decide (p.1 < p.2) && (!canBeNeq₁ F p.1 p.2 || !canBeNeq₂ F p.1 p.2)
  let varPairs (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : List (ℕ × ℕ) :=
    F.vars.flatMap fun u => F.vars.map fun v => (u, v)
  let findMerge (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : Option (ℕ × ℕ) :=
    (varPairs F).find? (mustMerge F)
  let mergeStep (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym (L₁.sum L₂)) ℕ :=
    match findMerge F with
    | none => F
    | some (u, v) => F.relabel fun w => if w == v then u else w
  let dec (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : Bool :=
    CSP.validArity atomArity F &&
      let G := mergeStep^[F.vars.length] F
      dec₁ (projectLeft G) && dec₂ (projectRight G)
  have hprojL := computableInPolyTime_projectLeft (L₁ := L₁) (L₂ := L₂) enc₁ enc₁₂
  have hprojR := computableInPolyTime_projectRight (L₁ := L₁) (L₂ := L₂) enc₂ enc₁₂
  have hmerge_poly :
      ComputableInPolyTime mergeStep (encCSP enc₁₂ encNat) (encCSP enc₁₂ encNat) := by
    let encF := encCSP enc₁₂ encNat
    let encFP := encPair encF (encPair encNat encNat)
    have hvarsF := computableInPolyTime_cspVars enc₁₂
    have hmaxF := computableInPolyTime_maxVar enc₁₂
    have hpairList : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => [p.2.1, p.2.2])
        encFP (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)).prod
          ((ComputableInPolyTime.cons encNat).comp
            (((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)).prod
              (ComputableInPolyTime.const []))))
    have hbaseP : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => maxVar p.1 + 1) encFP encNat :=
      ComputableInPolyTime.binary_add' (hmaxF.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const 1)
    have hcan1 : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => canBeNeq₁ p.1 p.2.1 p.2.2)
        encFP encBool := by
      refine ComputableInPolyTime.anyConst ds₁ fun φ _ => hdec₁_poly.comp ?_
      exact (ComputableInPolyTime.listAppend (encConstraint enc₁ encNat)).comp
        ((hprojL.comp (ComputableInPolyTime.fst _ _)).prod
          (computableInPolyTime_instPPFormula enc₁ φ hpairList hbaseP))
    have hcan2 : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => canBeNeq₂ p.1 p.2.1 p.2.2)
        encFP encBool := by
      refine ComputableInPolyTime.anyConst ds₂ fun φ _ => hdec₂_poly.comp ?_
      exact (ComputableInPolyTime.listAppend (encConstraint enc₂ encNat)).comp
        ((hprojR.comp (ComputableInPolyTime.fst _ _)).prod
          (computableInPolyTime_instPPFormula enc₂ φ hpairList hbaseP))
    have hmust : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => mustMerge p.1 p.2) encFP encBool :=
      (ComputableInPolyTime.binary_lt'
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))).bool_and'
        ((ComputableInPolyTime.bool_not.comp hcan1).bool_or'
          (ComputableInPolyTime.bool_not.comp hcan2))
    have hpairs : ComputableInPolyTime varPairs encF (encList (encPair encNat encNat)) := by
      unfold varPairs
      refine ComputableInPolyTime.flatMapWithInput hvarsF ?_
      exact ComputableInPolyTime.mapWith
        (par := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ => p.2)
        (list := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ => p.1.vars)
        (f := fun q : ℕ × ℕ => (q.1, q.2)) ComputableInPolyTime.id'
        (ComputableInPolyTime.snd encF encNat)
        (hvarsF.comp (ComputableInPolyTime.fst encF encNat))
    have hfind : ComputableInPolyTime findMerge encF (encOption (encPair encNat encNat)) :=
      ComputableInPolyTime.findWithInput hpairs hmust
    have hrelabel : ComputableInPolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
          p.1.relabel fun w => if w == p.2.2 then p.2.1 else w)
        (encPair encF (encPair encNat encNat)) encF := by
      have hmap : ComputableInPolyTime
          (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
            p.1.map fun c => (⟨c.rel, c.scope.map fun w => if w == p.2.2 then p.2.1 else w⟩ :
              Constraint (AtomSym (L₁.sum L₂)) ℕ))
          (encPair encF (encPair encNat encNat)) encF := by
        refine ComputableInPolyTime.mapWith
          (par := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => p.2)
          (list := fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => p.1)
          (f := fun q : (ℕ × ℕ) × Constraint (AtomSym (L₁.sum L₂)) ℕ =>
            (⟨q.2.rel, q.2.scope.map fun w => if w == q.1.2 then q.1.1 else w⟩ :
              Constraint (AtomSym (L₁.sum L₂)) ℕ))
          ?_ (ComputableInPolyTime.snd encF (encPair encNat encNat))
          (ComputableInPolyTime.fst encF (encPair encNat encNat))
        refine encConstraint_mk_polyTime
          (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)) ?_
        refine ComputableInPolyTime.mapWith
          (par := fun q : (ℕ × ℕ) × Constraint (AtomSym (L₁.sum L₂)) ℕ => q.1)
          (list := fun q : (ℕ × ℕ) × Constraint (AtomSym (L₁.sum L₂)) ℕ => q.2.scope)
          (f := fun r : (ℕ × ℕ) × ℕ => if r.2 == r.1.2 then r.1.1 else r.2)
          ?_ (ComputableInPolyTime.fst _ _)
          (encConstraint_scope_polyTime (ComputableInPolyTime.snd _ _))
        exact (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _))).ite
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact hmap.of_enc_eq fun _ => rfl
    refine (hfind.optionElimWithInput
      (body := fun F uv => F.relabel fun w => if w == uv.2 then uv.1 else w)
      ComputableInPolyTime.id' hrelabel).of_enc_eq fun F => ?_
    dsimp only [mergeStep]; cases findMerge F <;> rfl
  have hmerge_len : ∀ F, (encCSP enc₁₂ encNat (mergeStep F)).length ≤
      (encCSP enc₁₂ encNat F).length := by
    intro F; dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => exact le_rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      have huv_lt : u < v := by
        simp only [mustMerge, Bool.and_eq_true, decide_eq_true_eq] at hmust_uv; exact hmust_uv.1
      refine length_encCSP_relabel_le enc₁₂ F _ fun w => ?_
      by_cases hw : w = v
      · subst hw; simp [huv_lt.le]
      · simp [hw]
  have hiter_len : ∀ F i, (encCSP enc₁₂ encNat (mergeStep^[i] F)).length ≤
      (encCSP enc₁₂ encNat F).length := fun F i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hmerge_len _).trans ih
  have hloop_poly : ComputableInPolyTime
      (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => mergeStep^[F.vars.length] F)
      (encCSP enc₁₂ encNat) (encCSP enc₁₂ encNat) :=
    ComputableInPolyTime.iterate
      ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_cspVars enc₁₂))
      ComputableInPolyTime.id' hmerge_poly
      (bound := fun F => (encCSP enc₁₂ encNat F).length) .self (fun F i _ => hiter_len F i)
  refine ⟨dec, ?_, ?_⟩
  · exact (CSP.computableInPolyTime_validArity enc₁₂ atomArity).bool_and'
      ((hdec₁_poly.comp (hprojL.comp hloop_poly)).bool_and'
        (hdec₂_poly.comp (hprojR.comp hloop_poly)))
  have hcan_iff : ∀ {L : Language.{0, 0}} {T : L.Theory} {decL : CSP (AtomSym L) ℕ → Bool}
      {ds : List (PPFormula L (Fin 2))},
      (∀ G, G ∈ TheoryCSP L T ↔ decL G = true) →
      (∀ (M : Type) [Nonempty M] [L.Structure M],
        M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b]) →
      ∀ (projG : CSP (AtomSym L) ℕ) (B u v : ℕ),
        projG.WellFormed atomArity → (∀ w ∈ projG.vars, w < B) → u < B → v < B →
        ((ds.any fun φ => decL (projG ++ instPPFormula φ [u, v] B)) = true ↔
          ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M),
            M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ projG ∧ σ u ≠ σ v) := by
    intro L T decL ds hdec_spec hds_spec projG B u v hWF hB_proj huB hvB
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨φ, hφ, ht⟩
      obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP ((hdec_spec _).mpr ht)
      rw [instanceSatisfied_append_iff] at hσ
      refine ⟨M, hne, hst, hMT, σ, hσ.1, ?_⟩
      apply (hds_spec M hMT (σ u) (σ v)).mpr
      refine ⟨φ, hφ, fun j => σ (B + j.1), ?_⟩
      have hall := (instanceSatisfied_instPPFormula_iff φ [u, v] rfl B σ).mp hσ.2
      have heq_vec : (fun i : Fin 2 => σ ([u, v][i.1]'i.2)) = ![σ u, σ v] := by
        ext i; fin_cases i <;> rfl
      rwa [← heq_vec]
    · rintro ⟨M, hne, hst, hMT, σ, hσ_proj, huv_ne⟩
      obtain ⟨φ, hφ, ys, hys⟩ := (hds_spec M hMT (σ u) (σ v)).mp huv_ne
      refine ⟨φ, hφ, (hdec_spec _).mp ?_⟩
      let σ' : ℕ → M := fun w =>
        if w < B then σ w else if h : w - B < φ.numQuant then ys ⟨w - B, h⟩ else σ w
      have hWF' : (projG ++ instPPFormula φ [u, v] B).WellFormed atomArity := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hWF c h1
        · exact wellFormed_instPPFormula φ [u, v] B c h2
      refine mem_theoryCSP_of_model hWF' σ' ?_
      rw [instanceSatisfied_append_iff]
      refine ⟨(instanceSatisfied_congr fun w hw => by simp [σ', hB_proj w hw]).mpr hσ_proj, ?_⟩
      rw [instanceSatisfied_instPPFormula_iff φ [u, v] rfl B σ']
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hys
      ext x
      cases x with
      | inl i => fin_cases i <;> simp [σ', huB, hvB]
      | inr j => simp [σ']
  have hstep_wf : ∀ F, F.WellFormed atomArity → (mergeStep F).WellFormed atomArity := by
    intro F hWF; dsimp only [mergeStep]
    cases findMerge F with
    | none => exact hWF
    | some uv =>
      intro c hc; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simpa [Constraint.relabel] using hWF c₀ hc₀
  have hstep_sat : ∀ F, F.WellFormed atomArity →
      (F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ↔
        mergeStep F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := by
    intro F hWF; dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      have hmem_uv : (u, v) ∈ varPairs F := List.mem_of_find?_eq_some hf
      obtain ⟨u', hu', hmap⟩ := List.mem_flatMap.mp hmem_uv
      obtain ⟨v', hv', heq_uv⟩ := List.mem_map.mp hmap
      have hu : u ∈ F.vars := (Prod.mk.inj heq_uv).1 ▸ hu'
      have hv : v ∈ F.vars := (Prod.mk.inj heq_uv).2 ▸ hv'
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      simp only [mustMerge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hmust_uv
      constructor
      · intro hFmem
        obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hFmem
        have hM1 : @Theory.Model L₁ M (leftRed L₁ L₂ M) T₁ := by
          have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftRed L₁ L₂ M) _ :=
            LHom.isExpansionOn_reduct LHom.sumInl M
          exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftRed L₁ L₂ M) _ LHom.sumInl _
            T₁).mp (Theory.model_union_iff.mp hMT).1
        have hM2 : @Theory.Model L₂ M (rightRed L₁ L₂ M) T₂ := by
          have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightRed L₁ L₂ M) _ :=
            LHom.isExpansionOn_reduct LHom.sumInr M
          exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightRed L₁ L₂ M) _ LHom.sumInr _
            T₂).mp (Theory.model_union_iff.mp hMT).2
        rcases (instanceSatisfied_sum_iff σ F).mp hσ with ⟨hsat1, hsat2⟩
        have hσ_eq : σ u = σ v := by
          by_contra hne_uv
          rcases hmust_uv.2 with h1 | h2
          · have ht := (hcan_iff hdec₁_spec hds₁ (projectLeft F) (maxVar F + 1) u v
              (wellFormed_projectLeft hWF)
              (fun w hw =>
                Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hu))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hv))).mpr
                ⟨M, hne, leftRed L₁ L₂ M, hM1, σ, hsat1, hne_uv⟩
            have hc1 : (ds₁.any fun φ =>
                dec₁ (projectLeft F ++ instPPFormula φ [u, v] (maxVar F + 1))) =
                canBeNeq₁ F u v := rfl
            rw [hc1, h1] at ht; exact Bool.false_ne_true ht
          · have ht := (hcan_iff hdec₂_spec hds₂ (projectRight F) (maxVar F + 1) u v
              (wellFormed_projectRight hWF)
              (fun w hw =>
                Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hu))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hv))).mpr
                ⟨M, hne, rightRed L₁ L₂ M, hM2, σ, hsat2, hne_uv⟩
            have hc2 : (ds₂.any fun φ =>
                dec₂ (projectRight F ++ instPPFormula φ [u, v] (maxVar F + 1))) =
                canBeNeq₂ F u v := rfl
            rw [hc2, h2] at ht; exact Bool.false_ne_true ht
        have hWF' : (F.relabel fun w => if w == v then u else w).WellFormed atomArity := by
          intro c hc; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          simpa [Constraint.relabel] using hWF c₀ hc₀
        refine mem_theoryCSP_of_model hWF' σ ?_
        rw [instanceSatisfied_relabel_iff]
        refine (instanceSatisfied_congr fun w _ => ?_).mpr hσ
        by_cases hw : w = v
        · subst hw; simp [hσ_eq]
        · simp [hw]
      · intro hGmem
        obtain ⟨M, _, _, _, σ, hσ⟩ := exists_model_of_mem_theoryCSP hGmem
        rw [instanceSatisfied_relabel_iff] at hσ
        exact mem_theoryCSP_of_model hWF _ hσ
  have hstep_card : ∀ F, (findMerge F).isSome →
      (mergeStep F).vars.toFinset.card < F.vars.toFinset.card := by
    intro F hsome; dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => simp [hf] at hsome
    | some uv =>
      rcases uv with ⟨u, v⟩
      have hmem_uv : (u, v) ∈ varPairs F := List.mem_of_find?_eq_some hf
      obtain ⟨u', hu', hmap⟩ := List.mem_flatMap.mp hmem_uv
      obtain ⟨v', hv', heq_uv⟩ := List.mem_map.mp hmap
      have hu : u ∈ F.vars := (Prod.mk.inj heq_uv).1 ▸ hu'
      have hv : v ∈ F.vars := (Prod.mk.inj heq_uv).2 ▸ hv'
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      have huv_ne : u ≠ v := by
        simp only [mustMerge, Bool.and_eq_true, decide_eq_true_eq] at hmust_uv; exact hmust_uv.1.ne
      have hsub :
          (F.relabel fun w => if w == v then u else w).vars.toFinset ⊂ F.vars.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun heq => ?_⟩
        · have hw' : w ∈ (F.relabel fun x => if x == v then u else x).vars :=
            List.mem_toFinset.mp hw
          obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.mp hw'
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hwc
          by_cases h0 : w₀ = v
          · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact List.mem_toFinset.mpr hu
          · simp only [beq_iff_eq, h0, ↓reduceIte]
            exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c₀, hc₀, hw₀⟩)
        · have hv_in : v ∈ (F.relabel fun x => if x == v then u else x).vars :=
            List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hv)
          obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv_in
          obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
          obtain ⟨w₀, _, hw₀⟩ := List.mem_map.mp hvc
          by_cases h0 : w₀ = v
          · simp only [h0, beq_self_eq_true, ↓reduceIte] at hw₀; exact huv_ne hw₀
          · simp only [beq_iff_eq, h0, ↓reduceIte] at hw₀
      exact Finset.card_lt_card hsub
  have hfix : ∀ (k : ℕ) (G : CSP (AtomSym (L₁.sum L₂)) ℕ), G.vars.toFinset.card ≤ k →
      findMerge (mergeStep^[k] G) = none := by
    intro k; induction k with
    | zero =>
      intro G hk
      have hemp : G.vars.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have hvars_nil : G.vars = [] := by
        cases hv : G.vars with
        | nil => rfl
        | cons x _ =>
          exact absurd (List.mem_toFinset.mpr (hv ▸ List.mem_cons_self))
            (hemp ▸ Finset.notMem_empty x)
      simp [findMerge, varPairs, hvars_nil]
    | succ k ih =>
      intro G hk; rw [Function.iterate_succ_apply]
      cases hf : findMerge G with
      | none =>
        have hm : mergeStep G = G := by simp [mergeStep, hf]
        have hfix_all : ∀ n, mergeStep^[n] G = G := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, hm]
        rw [hm, hfix_all k, hf]
      | some _ => exact ih (mergeStep G) (by have := hstep_card G (by simp [hf]); omega)
  intro F
  simp only [dec, Bool.and_eq_true, CSP.validArity_eq_true_iff]
  have hiter_wf_sat : ∀ n, F.WellFormed atomArity →
      (mergeStep^[n] F).WellFormed atomArity ∧
        (F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ↔
          mergeStep^[n] F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := fun n hWF => by
    induction n with
    | zero => exact ⟨hWF, Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact ⟨hstep_wf _ ih.1, ih.2.trans (hstep_sat _ ih.1)⟩
  constructor
  · intro hFmem
    have hWF := hFmem.1
    have hGmem := (hiter_wf_sat F.vars.length hWF).2.mp hFmem
    obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hGmem
    have hM1 : @Theory.Model L₁ M (leftRed L₁ L₂ M) T₁ := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftRed L₁ L₂ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl M
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftRed L₁ L₂ M) _ LHom.sumInl _ T₁).mp
        (Theory.model_union_iff.mp hMT).1
    have hM2 : @Theory.Model L₂ M (rightRed L₁ L₂ M) T₂ := by
      have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightRed L₁ L₂ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInr M
      exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightRed L₁ L₂ M) _ LHom.sumInr _ T₂).mp
        (Theory.model_union_iff.mp hMT).2
    rcases (instanceSatisfied_sum_iff σ _).mp hσ with ⟨hsat1, hsat2⟩
    exact ⟨hWF,
      (hdec₁_spec _).mp (@mem_theoryCSP_of_model L₁ T₁ M hne (leftRed L₁ L₂ M) hM1 _
        (wellFormed_projectLeft hGmem.1) σ hsat1),
      (hdec₂_spec _).mp (@mem_theoryCSP_of_model L₂ T₂ M hne (rightRed L₁ L₂ M) hM2 _
        (wellFormed_projectRight hGmem.1) σ hsat2)⟩
  · rintro ⟨hWF, h1_t, h2_t⟩
    obtain ⟨hG_WF, hFG_iff⟩ := hiter_wf_sat F.vars.length hWF
    rw [hFG_iff]
    let G := mergeStep^[F.vars.length] F
    have hG_fix : findMerge G = none := hfix F.vars.length F (List.toFinset_card_le F.vars)
    have hG1_mem : projectLeft G ∈ TheoryCSP L₁ T₁ := (hdec₁_spec _).mpr h1_t
    have hG2_mem : projectRight G ∈ TheoryCSP L₂ T₂ := (hdec₂_spec _).mpr h2_t
    let V : Finset ℕ := G.vars.toFinset
    let P : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p => p.1 < p.2
    have hpair_ok : ∀ p ∈ P, canBeNeq₁ G p.1 p.2 = true ∧ canBeNeq₂ G p.1 p.2 = true := by
      intro p hp
      obtain ⟨hVV, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
      have hp_mem : p ∈ varPairs G :=
        List.mem_flatMap.mpr ⟨p.1, List.mem_toFinset.mp hp1,
          List.mem_map.mpr ⟨p.2, List.mem_toFinset.mp hp2, rfl⟩⟩
      have hfalse : mustMerge G p = false :=
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp hG_fix p hp_mem)
      simp only [mustMerge, hlt, decide_true, Bool.true_and, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at hfalse
      exact hfalse
    obtain ⟨A₁, hneA₁, hstA₁, hTA₁, σA₁, hσA₁_sat, hσA₁_ne⟩ := hind₁ (projectLeft G) hG1_mem P
      fun p hp => by
        obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
        exact (hcan_iff hdec₁_spec hds₁ (projectLeft G) (maxVar G + 1) p.1 p.2
          (wellFormed_projectLeft hG_WF)
          (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp1)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp2)))).mp
            (hpair_ok p hp).1
    obtain ⟨A₂, hneA₂, hstA₂, hTA₂, σA₂, hσA₂_sat, hσA₂_ne⟩ := hind₂ (projectRight G) hG2_mem P
      fun p hp => by
        obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
        exact (hcan_iff hdec₂_spec hds₂ (projectRight G) (maxVar G + 1) p.1 p.2
          (wellFormed_projectRight hG_WF)
          (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp1)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp2)))).mp
            (hpair_ok p hp).2
    have hσA₁_inj : Set.InjOn σA₁ V := fun x hx y hy hxy => by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd hxy
          (hσA₁_ne (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩))
      · exact heq
      · exact absurd hxy.symm
          (hσA₁_ne (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩))
    have hσA₂_inj : Set.InjOn σA₂ V := fun x hx y hy hxy => by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd hxy
          (hσA₂_ne (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩))
      · exact heq
      · exact absurd hxy.symm
          (hσA₂_ne (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩))
    obtain ⟨G₁', hG₁'_mem, hG₁'_spec⟩ := ep_diseq_extension hds₁ (wellFormed_projectLeft hG_WF)
      V (maxVar G + 1)
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hw)))
      A₁ hTA₁ σA₁ hσA₁_sat hσA₁_inj
    obtain ⟨G₂', hG₂'_mem, hG₂'_spec⟩ := ep_diseq_extension hds₂ (wellFormed_projectRight hG_WF)
      V (maxVar G + 1)
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
      (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hw)))
      A₂ hTA₂ σA₂ hσA₂_sat hσA₂_inj
    obtain ⟨M₁, M₂, hne1, hne2, hst1, hst2, ⟨e⟩, hM1, hM2, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ :=
      hcompat G₁' G₂' hG₁'_mem hG₂'_mem
    obtain ⟨hs₁_sat, hs₁_inj⟩ := hG₁'_spec M₁ hM1 s₁ hs₁
    obtain ⟨hs₂_sat, hs₂_inj⟩ := hG₂'_spec M₂ hM2 s₂ hs₂
    obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset V (e ∘ s₁) s₂
      (fun x hx y hy hxy => hs₁_inj hx hy (e.injective hxy)) hs₂_inj
    let f : M₁ ≃ M₂ := e.trans π
    let st2On1 : L₂.Structure M₁ :=
      { funMap := fun {n} fn xs => f.symm (Structure.funMap fn (f ∘ xs))
        RelMap := fun {n} r xs => Structure.RelMap r (f ∘ xs) }
    let e2 : @FirstOrder.Language.Equiv L₂ M₁ M₂ st2On1 hst2 :=
      { toEquiv := f
        map_fun' := fun fn xs => by simp [st2On1]
        map_rel' := fun r xs => Iff.rfl }
    let stSum : (L₁.sum L₂).Structure M₁ := @sumStruct L₁ L₂ M₁ hst1 st2On1
    have hM1_T1 : @Theory.Model (L₁.sum L₂) M₁ stSum
        ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory T₁) := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M₁ hst1 stSum :=
        { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M₁ hst1 stSum LHom.sumInl this T₁).mpr hM1
    have hM1_T2 : @Theory.Model (L₁.sum L₂) M₁ stSum
        ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory T₂) := by
      have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M₁ st2On1 stSum :=
        { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
      exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M₁ st2On1 stSum LHom.sumInr this T₂).mpr
        ((e2.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mpr hM2)
    have hM1_union : @Theory.Model (L₁.sum L₂) M₁ stSum (unionOfTheories T₁ T₂) := by
      rw [unionOfTheories, Theory.model_union_iff]; exact ⟨hM1_T1, hM1_T2⟩
    refine @mem_theoryCSP_of_model (L₁.sum L₂) (unionOfTheories T₁ T₂) M₁ hne1 stSum hM1_union
      G hG_WF s₁ ?_
    rw [instanceSatisfied_sum_iff]
    refine ⟨hs₁_sat, ?_⟩
    change @InstanceSatisfied L₂ M₁ st2On1 s₁ (projectRight G)
    rw [← @instanceSatisfied_map_equiv L₂ M₁ M₂ st2On1 hst2 e2 s₁ (projectRight G)]
    refine (instanceSatisfied_congr ?_).mpr hs₂_sat
    intro v hv; exact hπ v (List.mem_toFinset.mpr (mem_vars_of_mem_projectRight hv))

end TractabilityAndCombination

end CslibFrontier.Computability.Complexity.CSP
