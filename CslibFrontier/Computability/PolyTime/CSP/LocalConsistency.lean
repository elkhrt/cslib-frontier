module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Local Consistency for Bounded-Width `ω`-Categorical CSPs

This module formalizes the fixed-point `(k, ℓ)`-minimality local-consistency algorithm for
constraint satisfaction problems over finite-signature `ω`-categorical relational templates and
proves that bounded relational width implies membership in `Cslib.Complexity.P`.

Given a fixed finite-signature relational template `𝒜` whose automorphism group is oligomorphic
(meaning it has finitely many orbits of `p`-tuples for every arity `p ≥ 1`), any `G`-invariant
`p`-ary relation on the domain is uniquely represented by a subset of the finite set of
`p`-orbits. Starting from the equality-pattern and template-constraint restrictions on every
`p`-tuple of densely relabeled input variables, the algorithm iterates `(k, ℓ)`-minimality
projection refinement for at most `|Orbits_p| · n ^ p` rounds until a fixed point is reached,
accepting iff every cell remains nonempty.

## Main definitions

* `CslibFrontier.Computability.PolyTime.CSP.RelSignature`: relational signature with symbol type
  and arity function.
* `CslibFrontier.Computability.PolyTime.CSP.RelStructure`: relational structure over a signature.
* `CslibFrontier.Computability.PolyTime.CSP.autGroup`,
  `CslibFrontier.Computability.PolyTime.CSP.IsOligomorphic`,
  `CslibFrontier.Computability.PolyTime.CSP.IsOmegaCategorical`: automorphism group and
  oligomorphicity (`ω`-categoricity).
* `CslibFrontier.Computability.PolyTime.CSP.PPFormula`,
  `CslibFrontier.Computability.PolyTime.CSP.PPDefinable`: primitive positive formulas and
  definability.
* `CslibFrontier.Computability.PolyTime.CSP.LocalConstraint`,
  `CslibFrontier.Computability.PolyTime.CSP.LocalInstance`,
  `CslibFrontier.Computability.PolyTime.CSP.IsKLMinimal`,
  `CslibFrontier.Computability.PolyTime.CSP.HasRelationalWidth`: local-consistency instances and
  relational width `(k, ℓ)`.
* `CslibFrontier.Computability.PolyTime.CSP.TemplateCSPSAT`: decision problem for well-formed
  satisfiable CSP instances over a relational template `𝒜`.

## Main results

* `CslibFrontier.Computability.PolyTime.CSP.klMinimality_mem_P`: if a finite-signature
  `ω`-categorical relational structure `𝒜` on a nonempty domain has relational width `(k, ℓ)`, then
  `TemplateCSPSAT 𝒜 ∈ Cslib.Complexity.P (Cslib.Complexity.encCSP encRel encNat)`.
-/

public section

namespace CslibFrontier.Computability.PolyTime.CSP

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

universe u v w

/-! ### Relational Structures, Automorphisms, and Primitive Positive Definability -/

/-- A relational signature consists of a type of relation symbols and an arity map. -/
structure RelSignature where
  /-- The type of relation symbols. -/
  Rel : Type u
  /-- The arity of each relation symbol. -/
  arity : Rel → ℕ

/-- A relational structure interpreting each symbol `r` of `σ` as a set of `(σ.arity r)`-tuples
over `A`. -/
structure RelStructure (σ : RelSignature.{u}) (A : Type v) where
  /-- Interpretation of each relation symbol. -/
  rel : (r : σ.Rel) → Set (Fin (σ.arity r) → A)

/-- The automorphism group of a relational structure `𝒜`. -/
@[expose] def autGroup {σ : RelSignature.{u}} {A : Type v} (𝒜 : RelStructure σ A) :
    Subgroup (Equiv.Perm A) where
  carrier := { g | ∀ (r : σ.Rel) (t : Fin (σ.arity r) → A), (g ∘ t) ∈ 𝒜.rel r ↔ t ∈ 𝒜.rel r }
  one_mem' _ _ := Iff.rfl
  mul_mem' {g h} hg hh r t := (hg r (h ∘ t)).trans (hh r t)
  inv_mem' {g} hg r t := by
    have h := hg r (g.symm ∘ t)
    have hcomp : (g : A → A) ∘ (g.symm : A → A) ∘ t = t := by
      funext i; exact g.apply_symm_apply (t i)
    rw [hcomp] at h; exact h.symm

/-- Two `ι`-tuples lie in the same `G`-orbit. -/
@[expose] def SameOrbit {A : Type v} {ι : Type w} (G : Subgroup (Equiv.Perm A))
    (a b : ι → A) : Prop :=
  ∃ g : G, (g.1 : A → A) ∘ a = b

/-- `SameOrbit G` as a `Setoid` on `ι → A`. -/
@[expose] def orbitSetoid {A : Type v} (G : Subgroup (Equiv.Perm A)) (ι : Type w) :
    Setoid (ι → A) where
  r := SameOrbit G
  iseqv :=
    ⟨fun a => ⟨1, rfl⟩,
     fun {a _} ⟨g, hg⟩ => ⟨g⁻¹, by
       funext i; rw [← hg]; exact g.1.symm_apply_apply (a i)⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
       funext i; change g₂.1 (g₁.1 _) = _; rw [← h₂, ← h₁]; rfl⟩⟩

/-- Orbits of `k`-tuples under a permutation group `G`. -/
abbrev TupleOrbit {A : Type v} (G : Subgroup (Equiv.Perm A)) (k : ℕ) :=
  Quotient (orbitSetoid G (Fin k))

/-- A permutation group `G` is oligomorphic if it has finitely many `k`-orbits for every `k ≥ 1`. -/
@[expose] def IsOligomorphic {A : Type v} (G : Subgroup (Equiv.Perm A)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → Finite (TupleOrbit G k)

/-- A relational structure `𝒜` is `ω`-categorical when its automorphism group is oligomorphic. -/
@[expose] def IsOmegaCategorical {σ : RelSignature.{u}} {A : Type v}
    (𝒜 : RelStructure σ A) : Prop :=
  IsOligomorphic (autGroup 𝒜)

/-- Atomic formula in a primitive positive formula over `σ` and variable type `V`. -/
inductive PPAtom (σ : RelSignature.{u}) (V : Type*) where
  | rel (r : σ.Rel) (vars : Fin (σ.arity r) → V)
  | eq (x y : V)

/-- Primitive positive formula over `σ` with free variables `V` and `numAux` existentially
quantified auxiliary variables. -/
structure PPFormula (σ : RelSignature.{u}) (V : Type*) where
  /-- Number of existentially quantified auxiliary variables. -/
  numAux : ℕ
  /-- Conjunction of atomic formulas over `V ⊕ Fin numAux`. -/
  atoms : List (PPAtom σ (V ⊕ Fin numAux))

/-- Satisfaction of an atomic formula under an assignment `f : V → A`. -/
@[expose] def PPAtom.eval {σ : RelSignature.{u}} {A : Type v} {V : Type*}
    (𝒜 : RelStructure σ A) (f : V → A) : PPAtom σ V → Prop
  | .rel r vars => (f ∘ vars) ∈ 𝒜.rel r
  | .eq x y => f x = f y

/-- Relation defined by a primitive positive formula `φ` in `𝒜`. -/
@[expose] def PPFormula.eval {σ : RelSignature.{u}} {A : Type v} {V : Type*}
    (𝒜 : RelStructure σ A) (φ : PPFormula σ V) : Set (V → A) :=
  { f | ∃ g : Fin φ.numAux → A, ∀ a ∈ φ.atoms, a.eval 𝒜 (Sum.elim f g) }

/-- A relation `R ⊆ A^V` is primitive positive definable in `𝒜`. -/
@[expose] def PPDefinable {σ : RelSignature.{u}} {A : Type v} {V : Type*}
    (𝒜 : RelStructure σ A) (R : Set (V → A)) : Prop :=
  ∃ φ : PPFormula σ V, φ.eval 𝒜 = R

private def PPAtom.map {σ : RelSignature.{u}} {V W : Type*} (ρ : V → W) :
    PPAtom σ V → PPAtom σ W
  | .rel r vars => .rel r (ρ ∘ vars)
  | .eq x y => .eq (ρ x) (ρ y)

private theorem PPAtom.eval_map {σ : RelSignature.{u}} {A : Type v} {V W : Type*}
    (𝒜 : RelStructure σ A) (ρ : V → W) (f : W → A) (a : PPAtom σ V) :
    (a.map ρ).eval 𝒜 f ↔ a.eval 𝒜 (f ∘ ρ) := by
  cases a <;> rfl

private theorem ppDefinable_rel {σ : RelSignature.{u}} {A : Type v}
    (𝒜 : RelStructure σ A) (r : σ.Rel) : PPDefinable 𝒜 (𝒜.rel r) :=
  ⟨⟨0, [PPAtom.rel r Sum.inl]⟩, by
    ext f; simp only [PPFormula.eval, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hg⟩ => by
        simpa [PPAtom.eval, Function.comp_def] using hg _ (List.mem_singleton_self _),
      fun h => ⟨Fin.elim0, fun a ha => by
        rw [List.mem_singleton.mp ha]; simpa [PPAtom.eval, Function.comp_def] using h⟩⟩⟩

private theorem ppDefinable_univ {σ : RelSignature.{u}} {A : Type v} {V : Type*}
    (𝒜 : RelStructure σ A) : PPDefinable 𝒜 (Set.univ : Set (V → A)) :=
  ⟨⟨0, []⟩, by ext f; simp [PPFormula.eval]⟩

private theorem ppDefinable_eq {σ : RelSignature.{u}} {A : Type v} {V : Type*}
    (𝒜 : RelStructure σ A) (x y : V) : PPDefinable 𝒜 { f : V → A | f x = f y } :=
  ⟨⟨0, [PPAtom.eq (Sum.inl x) (Sum.inl y)]⟩, by
    ext f; simp only [PPFormula.eval, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hg⟩ => hg _ (List.mem_singleton_self _),
      fun h => ⟨Fin.elim0, fun a ha => by rw [List.mem_singleton.mp ha]; exact h⟩⟩⟩

private theorem PPDefinable.inter {σ : RelSignature.{u}} {A : Type v} {V : Type*}
    {𝒜 : RelStructure σ A} {R S : Set (V → A)}
    (hR : PPDefinable 𝒜 R) (hS : PPDefinable 𝒜 S) : PPDefinable 𝒜 (R ∩ S) := by
  obtain ⟨φ, rfl⟩ := hR; obtain ⟨ψ, rfl⟩ := hS
  refine ⟨⟨φ.numAux + ψ.numAux,
    φ.atoms.map (PPAtom.map (Sum.map id (Fin.castAdd ψ.numAux))) ++
    ψ.atoms.map (PPAtom.map (Sum.map id (Fin.natAdd φ.numAux)))⟩, ?_⟩
  ext f; simp only [PPFormula.eval, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨fun i => g (Fin.castAdd ψ.numAux i), fun a ha => ?_⟩,
      ⟨fun j => g (Fin.natAdd φ.numAux j), fun a ha => ?_⟩⟩
    · have h := hg _ (List.mem_append_left _ (List.mem_map_of_mem ha))
      rw [PPAtom.eval_map] at h
      convert h using 2; funext x; cases x <;> rfl
    · have h := hg _ (List.mem_append_right _ (List.mem_map_of_mem ha))
      rw [PPAtom.eval_map] at h
      convert h using 2; funext x; cases x <;> rfl
  · rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    refine ⟨Fin.addCases g₁ g₂, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [PPAtom.eval_map]
      have hcomp : Sum.elim f (Fin.addCases g₁ g₂) ∘ Sum.map id (Fin.castAdd ψ.numAux) =
          Sum.elim f g₁ := funext fun x => by cases x with | inl _ => rfl | inr _ => simp
      rw [hcomp]; exact hg₁ b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [PPAtom.eval_map]
      have hcomp : Sum.elim f (Fin.addCases g₁ g₂) ∘ Sum.map id (Fin.natAdd φ.numAux) =
          Sum.elim f g₂ := funext fun x => by cases x with | inl _ => rfl | inr _ => simp
      rw [hcomp]; exact hg₂ b hb

private theorem PPDefinable.subst {σ : RelSignature.{u}} {A : Type v} {V W : Type*}
    {𝒜 : RelStructure σ A} {R : Set (V → A)} (hR : PPDefinable 𝒜 R) (ρ : V → W) :
    PPDefinable 𝒜 { f : W → A | f ∘ ρ ∈ R } := by
  obtain ⟨φ, rfl⟩ := hR
  refine ⟨⟨φ.numAux, φ.atoms.map (PPAtom.map (Sum.map ρ id))⟩, ?_⟩
  ext f; simp only [PPFormula.eval, Set.mem_ofPred_eq]
  refine ⟨fun ⟨g, hg⟩ => ⟨g, fun a ha => ?_⟩, fun ⟨g, hg⟩ => ⟨g, fun a ha => ?_⟩⟩
  · have h := hg _ (List.mem_map_of_mem ha); rw [PPAtom.eval_map] at h
    convert h using 2; funext x; cases x <;> rfl
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; rw [PPAtom.eval_map]
    convert hg b hb using 2; funext x; cases x <;> rfl

private theorem PPDefinable.project {σ : RelSignature.{u}} {A : Type v} {V W : Type*}
    [Finite V] [Finite W] {𝒜 : RelStructure σ A} {R : Set (V → A)}
    (hR : PPDefinable 𝒜 R) (ι : W → V) :
    PPDefinable 𝒜 { f : W → A | ∃ h ∈ R, h ∘ ι = f } := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  obtain ⟨φ, rfl⟩ := hR
  let e := Fintype.equivFin V
  let n := Fintype.card V
  refine ⟨⟨n + φ.numAux,
    φ.atoms.map (PPAtom.map (Sum.elim (fun v => Sum.inr (Fin.castAdd φ.numAux (e v)))
      (fun j => Sum.inr (Fin.natAdd n j)))) ++
    (Finset.univ : Finset W).toList.map fun w =>
      PPAtom.eq (Sum.inl w) (Sum.inr (Fin.castAdd φ.numAux (e (ι w))))⟩, ?_⟩
  ext f; simp only [PPFormula.eval, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun v => g (Fin.castAdd φ.numAux (e v)), ⟨fun j => g (Fin.natAdd n j), ?_⟩, ?_⟩
    · intro a ha
      have h := hg _ (List.mem_append_left _ (List.mem_map_of_mem ha))
      rw [PPAtom.eval_map] at h
      convert h using 2; funext x; cases x <;> rfl
    · funext w
      have h := hg _ (List.mem_append_right _
        (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ w))))
      simpa [PPAtom.eval] using h.symm
  · rintro ⟨h, ⟨g, hg⟩, rfl⟩
    refine ⟨Fin.addCases (fun i => h (e.symm i)) g, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [PPAtom.eval_map]
      have hcomp : Sum.elim (h ∘ ι) (Fin.addCases (fun i => h (e.symm i)) g) ∘
          Sum.elim (fun v => Sum.inr (Fin.castAdd φ.numAux (e v)))
            (fun j => Sum.inr (Fin.natAdd n j)) = Sum.elim h g :=
        funext fun x => by
          cases x with
          | inl v => simp [Fin.addCases_left]
          | inr j => simp only [Function.comp_apply, Sum.elim_inr, n, Fin.addCases_right]
      rw [hcomp]; exact hg b hb
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      simp [PPAtom.eval, Fin.addCases_left, e]

/-! ### Local-Consistency Instances, Relational Width, and `TemplateCSPSAT` -/

/-- A local constraint on a finite nonempty scope `scope ⊆ V` over domain `A`. -/
@[ext]
structure LocalConstraint (A : Type v) (V : Type w) where
  /-- Nonempty finite scope of the constraint. -/
  scope : Finset V
  /-- The scope is nonempty. -/
  nonempty : scope.Nonempty
  /-- Allowed partial assignments on `scope`. -/
  rel : Set (scope → A)

/-- A finite collection of local constraints on variable set `V` over domain `A`. -/
@[ext]
structure LocalInstance (A : Type v) (V : Type w) where
  /-- The finite set of constraints. -/
  constraints : Finset (LocalConstraint A V)

/-- A constraint `c` is realized by an `m`-ary relation `R` via a bijection `Fin m → c.scope`. -/
@[expose] def LocalConstraint.Realizes {A : Type v} {V : Type w}
    (c : LocalConstraint A V) {m : ℕ} (R : Set (Fin m → A)) : Prop :=
  ∃ enum : Fin m → c.scope, Function.Bijective enum ∧
    ∀ f : c.scope → A, f ∈ c.rel ↔ (f ∘ enum) ∈ R

/-- Every constraint of `I` is realized by an at-most-`p`-ary pp-definable relation of `𝒜`. -/
@[expose] def IsPPInstanceOf {σ : RelSignature.{u}} {A : Type v} {V : Type w}
    (𝒜 : RelStructure σ A) (p : ℕ) (I : LocalInstance A V) : Prop :=
  ∀ c ∈ I.constraints, ∃ (m : ℕ) (R : Set (Fin m → A)),
    m ≤ p ∧ PPDefinable 𝒜 R ∧ c.Realizes R

/-- A solution of `I` is a total assignment `f : V → A` satisfying every constraint. -/
@[expose] def LocalInstance.HasSolution {A : Type v} {V : Type w}
    (I : LocalInstance A V) : Prop :=
  ∃ f : V → A, ∀ c ∈ I.constraints, (fun v : c.scope => f v.1) ∈ c.rel

/-- Every constraint in `I` is nonempty. -/
@[expose] def LocalInstance.IsNonTrivial {A : Type v} {V : Type w}
    (I : LocalInstance A V) : Prop :=
  ∀ c ∈ I.constraints, c.rel.Nonempty

/-- Projection of a constraint `c` onto a tuple `u : Fin m → V` contained in `c.scope`. -/
@[expose] def LocalConstraint.proj {A : Type v} {V : Type w}
    (c : LocalConstraint A V) {m : ℕ} (u : Fin m → V) (hu : ∀ i, u i ∈ c.scope) :
    Set (Fin m → A) :=
  { t | ∃ f ∈ c.rel, ∀ i, f ⟨u i, hu i⟩ = t i }

/-- An instance `I` is `(k, ℓ)`-minimal when every `m`-tuple (`1 ≤ m ≤ ℓ`) is covered by a
constraint scope and all constraints containing a `≤ k`-tuple agree on their projections. -/
@[expose] def LocalInstance.IsKLMinimal {A : Type v} {V : Type w}
    (k ℓ : ℕ) (I : LocalInstance A V) : Prop :=
  (∀ (m : ℕ), 1 ≤ m → m ≤ ℓ → ∀ u : Fin m → V,
    ∃ c ∈ I.constraints, ∀ i, u i ∈ c.scope) ∧
  (∀ (m : ℕ), 1 ≤ m → m ≤ k → ∀ (u : Fin m → V),
    ∀ c₁ ∈ I.constraints, ∀ c₂ ∈ I.constraints,
    ∀ (h₁ : ∀ i, u i ∈ c₁.scope) (h₂ : ∀ i, u i ∈ c₂.scope),
    c₁.proj u h₁ = c₂.proj u h₂)

/-- Maximum of `ℓ` and all arities occurring in the finite signature `σ`. -/
@[expose] noncomputable def maxArityWith (σ : RelSignature.{u}) [Finite σ.Rel] (ℓ : ℕ) : ℕ := by
  classical
  let _ := Fintype.ofFinite σ.Rel
  exact max ℓ (Finset.univ.sup σ.arity)

/-- `𝒜` has relational width `(k, ℓ)` if `1 ≤ k ≤ ℓ` and every non-trivial `(k, ℓ)`-minimal
pp-instance of arity bound `maxArityWith σ ℓ` on `Fin n` has a solution. -/
@[expose] def HasRelationalWidth {σ : RelSignature.{u}} {A : Type v}
    (𝒜 : RelStructure σ A) [Finite σ.Rel] (k ℓ : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ ℓ ∧
  ∀ (n : ℕ) (I : LocalInstance A (Fin n)),
    IsPPInstanceOf 𝒜 (maxArityWith σ ℓ) I →
    I.IsNonTrivial →
    I.IsKLMinimal k ℓ →
    I.HasSolution

/-- Boolean list semantics of a relational structure `𝒜` for `Cslib.Logic.PL.CSP`. -/
@[expose] noncomputable def RelStructure.sem {σ : RelSignature.{0}} {A : Type v}
    (𝒜 : RelStructure σ A) (r : σ.Rel) (xs : List A) : Bool := by
  classical
  exact if h : xs.length = σ.arity r then
    decide ((fun i : Fin (σ.arity r) => xs[i.1]'(h.symm ▸ i.2)) ∈ 𝒜.rel r)
  else false

/-- Well-formed satisfiable CSP instances over relational template `𝒜`. -/
@[expose] def TemplateCSPSAT {σ : RelSignature.{0}} {A : Type v}
    (𝒜 : RelStructure σ A) : Set (Cslib.Logic.PL.CSP σ.Rel ℕ) :=
  { F | Cslib.Logic.PL.CSP.WellFormed σ.arity F ∧ Cslib.Logic.PL.CSP.Satisfiable 𝒜.sem F }

/-! ### Polynomial-Time Tuple Enumeration and Fixed-Point Helpers -/

private def tuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, n => (List.range n).flatMap fun x => (tuples m n).map (x :: ·)

private theorem length_tuples (m n : ℕ) : (tuples m n).length = n ^ m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    simp only [tuples, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul, pow_succ']

private theorem mem_tuples_iff (m n : ℕ) (l : List ℕ) :
    l ∈ tuples m n ↔ l.length = m ∧ ∀ x ∈ l, x < n := by
  induction m generalizing l with
  | zero =>
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m ih =>
    simp only [tuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      obtain ⟨htlen, htlt⟩ := (ih t).mp ht
      refine ⟨by simp [htlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact htlt y hy
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons x t =>
        refine ⟨x, hlt x (List.mem_cons_self ..), t, (ih t).mpr ⟨by simpa using hlen,
          fun y hy => hlt y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

private theorem nodup_tuples (m n : ℕ) : (tuples m n).Nodup := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    simp only [tuples]
    refine List.nodup_flatMap.mpr ⟨fun x _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun x _ y _ hxy => by
      intro l hl₁ hl₂
      obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hl₁
      obtain ⟨t₂, _, h⟩ := List.mem_map.mp hl₂
      exact hxy (List.cons.inj h).1.symm

private theorem computableInPolyTime_tuples (m : ℕ) :
    ComputableInPolyTime (tuples m) encUnary (encList (encList encUnary)) := by
  induction m with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ m ih =>
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ => (tuples m p.1).map (p.2 :: ·))
        (encPair encUnary encUnary) (encList (encList encUnary)) :=
      ComputableInPolyTime.mapWith
        (f := fun q : ℕ × List ℕ => q.1 :: q.2)
        (par := Prod.snd) (list := fun p : ℕ × ℕ => tuples m p.1)
        (ComputableInPolyTime.cons encUnary)
        (ComputableInPolyTime.snd encUnary encUnary)
        (ih.comp (ComputableInPolyTime.fst encUnary encUnary))
    exact ComputableInPolyTime.flatMapWith
      (f := fun p : ℕ × ℕ => (tuples m p.1).map (p.2 :: ·))
      (par := id) (list := List.range)
      hinner ComputableInPolyTime.id' ComputableInPolyTime.range

private def encMat (p : ℕ) : (Fin p → Fin p → Bool) ↪ List Bool where
  toFun M := encList (encList encBool)
    ((List.finRange p).map fun i => (List.finRange p).map fun j => M i j)
  inj' M₁ M₂ h := by
    have h' := (encList (encList encBool)).injective h
    funext i j
    have hi := congrArg (fun l => l[i.1]?) h'
    have h1 : ((List.finRange p).map fun a => (List.finRange p).map fun b => M₁ a b)[i.1]? =
        some ((List.finRange p).map fun b => M₁ i b) := by
      rw [List.getElem?_eq_getElem (by simp [i.2])]; simp
    have h2 : ((List.finRange p).map fun a => (List.finRange p).map fun b => M₂ a b)[i.1]? =
        some ((List.finRange p).map fun b => M₂ i b) := by
      rw [List.getElem?_eq_getElem (by simp [i.2])]; simp
    rw [h1, h2, Option.some.injEq] at hi
    have hj := congrArg (fun l => l[j.1]?) hi
    rw [List.getElem?_eq_getElem (by simp [j.2]), List.getElem?_eq_getElem (by simp [j.2]),
      Option.some.injEq] at hj
    simpa using hj

private theorem computableInPolyTime_encMat {γ : Type} {encIn : γ ↪ List Bool} {p : ℕ}
    {g : γ → Fin p → Fin p → Bool}
    (hg : ∀ i j : Fin p, ComputableInPolyTime (fun x => g x i j) encIn encBool) :
    ComputableInPolyTime g encIn (encMat p) :=
  (ComputableInPolyTime.mapConst (List.finRange p) fun i _ =>
    ComputableInPolyTime.mapConst (List.finRange p) fun j _ => hg i j).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_distinctVars {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (Cslib.Logic.PL.CSP.distinctVars (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encList encNat) := by
  have h := SAT.computableInPolyTime_distinctVars.comp
    (Cslib.Complexity.CSP.computableInPolyTime_varCNF encRel encNat)
  simpa only [Function.comp_def, Cslib.Logic.PL.CSP.distinctVars_varCNF] using h

private theorem computableInPolyTime_numVars {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (Cslib.Logic.PL.CSP.numVars (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) encUnary := by
  have h := SAT.computableInPolyTime_numVars.comp
    (Cslib.Complexity.CSP.computableInPolyTime_varCNF encRel encNat)
  simpa only [Function.comp_def, Cslib.Logic.PL.CSP.numVars_varCNF] using h

private theorem computableInPolyTime_denseRelabel {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (Cslib.Logic.PL.CSP.denseRelabel (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encCSP encRel encUnary) := by
  have hscope : ComputableInPolyTime
      (fun p : List ℕ × Constraint Rel ℕ => p.2.scope.map p.1.idxOf)
      (encPair (encList encNat) (encConstraint encRel encNat)) (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (f := fun q : List ℕ × ℕ => q.1.idxOf q.2)
      (par := Prod.fst) (list := fun p => p.2.scope)
      (ComputableInPolyTime.idxOf encNat)
      (ComputableInPolyTime.fst (encList encNat) (encConstraint encRel encNat))
      (encConstraint_scope_polyTime (ComputableInPolyTime.snd (encList encNat) _))
  have hc : ComputableInPolyTime
      (fun p : List ℕ × Constraint Rel ℕ => Constraint.relabel p.1.idxOf p.2)
      (encPair (encList encNat) (encConstraint encRel encNat))
      (encConstraint encRel encUnary) :=
    encConstraint_mk_polyTime
      (encConstraint_rel_polyTime (ComputableInPolyTime.snd (encList encNat) _))
      hscope
  exact ComputableInPolyTime.mapWith hc (computableInPolyTime_distinctVars encRel)
    ComputableInPolyTime.id'

private theorem computableInPolyTime_validArity {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) :
    ComputableInPolyTime (Cslib.Logic.PL.CSP.validArity arity (V := ℕ))
      (encCSP encRel encNat) encBool := by
  have htest : ComputableInPolyTime
      (fun p : Bool × Constraint Rel ℕ => p.2.scope.length == arity p.2.rel)
      (encPair encBool (encConstraint encRel encNat)) encBool :=
    ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encNat).comp
        (encConstraint_scope_polyTime (ComputableInPolyTime.snd encBool _)))
      ((ComputableInPolyTime.of_finite arity).comp
        (encConstraint_rel_polyTime (ComputableInPolyTime.snd encBool _)))
  exact ComputableInPolyTime.allWith htest (ComputableInPolyTime.const false)
    ComputableInPolyTime.id'

private theorem iterate_fixedPoint_of_measure {α : Type*} (f : α → α) (μ : α → ℕ)
    (hstep : ∀ x, f x = x ∨ μ (f x) < μ x) :
    ∀ (T : ℕ) (x : α), μ x ≤ T → f (f^[T] x) = f^[T] x := by
  intro T
  induction T with
  | zero =>
    intro x hx
    rcases hstep x with h | h
    · simpa using h
    · omega
  | succ T ih =>
    intro x hx
    rcases hstep x with h | h
    · have hiter : ∀ m : ℕ, f^[m] x = x := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, h]
      rw [hiter (T + 1), h]
    · rw [Function.iterate_succ_apply]
      exact ih (f x) (by omega)

private theorem sum_map_card_lt_of_sub_ne {α : Type*}
    {L₁ L₂ : List (Finset α)} (hlen : L₁.length = L₂.length)
    (hsub : ∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ ⊆ L₂[i]'h₂)
    (hne : L₁ ≠ L₂) :
    (L₁.map Finset.card).sum < (L₂.map Finset.card).sum := by
  classical
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      have hab : a ⊆ b := hsub 0 (by simp) (by simp)
      have htlen : t₁.length = t₂.length := by simpa using hlen
      have htsub : ∀ (i : ℕ) (h₁ : i < t₁.length) (h₂ : i < t₂.length), t₁[i]'h₁ ⊆ t₂[i]'h₂ :=
        fun i h₁ h₂ => hsub (i + 1) (by simpa using Nat.succ_lt_succ h₁)
          (by simpa using Nat.succ_lt_succ h₂)
      have htsum_le : (t₁.map Finset.card).sum ≤ (t₂.map Finset.card).sum := by
        clear ih hne hab hlen hsub
        induction t₁ generalizing t₂ with
        | nil => cases t₂ <;> simp at htlen ⊢
        | cons x xs ihs =>
          cases t₂ with
          | nil => simp at htlen
          | cons y ys =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (Finset.card_le_card (htsub 0 (by simp) (by simp)))
              (ihs ys (by simpa using htlen) fun i h₁ h₂ =>
                htsub (i + 1) (by simpa using Nat.succ_lt_succ h₁)
                  (by simpa using Nat.succ_lt_succ h₂))
      simp only [List.map_cons, List.sum_cons]
      by_cases heq : a = b
      · subst heq
        have htne : t₁ ≠ t₂ := fun h => hne (congrArg (a :: ·) h)
        exact Nat.add_lt_add_left (ih htlen htsub htne) _
      · have hlt : a.card < b.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab, heq⟩)
        exact Nat.add_lt_add_of_lt_of_le hlt htsum_le

private theorem foldl_inv {α β : Type*} (P : α → Prop) {f : α → β → α} :
    ∀ {L : List β} {a : α}, (∀ x ∈ L, ∀ b, P b → P (f b x)) → P a → P (L.foldl f a)
  | [], _, _, ha => ha
  | x :: L, a, hf, ha =>
    foldl_inv P (L := L) (a := f a x) (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (hf x (List.mem_cons_self ..) a ha)

private theorem foldl_subset_init {α β : Type*} (f : Finset α → β → Finset α)
    (hf : ∀ a x, f a x ⊆ a) (L : List β) (a : Finset α) : L.foldl f a ⊆ a :=
  foldl_inv (· ⊆ a) (f := f) (L := L) (a := a)
    (fun x _ b hb => (hf b x).trans hb) Finset.Subset.rfl

private theorem foldl_subset_of_mem {α β : Type*} (f : Finset α → β → Finset α)
    (hf : ∀ a x, f a x ⊆ a) (hmono : ∀ {a b} x, a ⊆ b → f a x ⊆ f b x) :
    ∀ (L : List β) (a : Finset α) {x : β}, x ∈ L → L.foldl f a ⊆ f a x
  | [], _, _, h => nomatch h
  | y :: L, a, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact foldl_subset_init f hf L _
    · exact (foldl_subset_of_mem f hf hmono L (f a y) h').trans (hmono x (hf a y))

/-! ### Main Theorem: Polynomial-Time Decidability via `(k, ℓ)`-Minimality -/

/-- If `𝒜` is a finite-signature `ω`-categorical relational structure on a nonempty domain with
relational width `(k, ℓ)`, then `TemplateCSPSAT 𝒜` belongs to `Cslib.Complexity.P` under the
framed encoding `encCSP encRel encNat`. -/
theorem klMinimality_mem_P {σ : RelSignature.{0}}
    (encRel : σ.Rel ↪ List Bool) [Finite σ.Rel] {A : Type v} [Nonempty A]
    (𝒜 : RelStructure σ A) (holig : IsOmegaCategorical 𝒜)
    {k ℓ : ℕ} (hwidth : HasRelationalWidth 𝒜 k ℓ) :
    TemplateCSPSAT 𝒜 ∈ Cslib.Complexity.P (encCSP encRel encNat) := by
  classical
  have hk1 : 1 ≤ k := hwidth.1
  have hkℓ : k ≤ ℓ := hwidth.2.1
  let p : ℕ := maxArityWith σ ℓ
  have hℓp : ℓ ≤ p := le_max_left _ _
  have hp1 : 1 ≤ p := le_trans (le_trans hk1 hkℓ) hℓp
  let _ : Fintype σ.Rel := Fintype.ofFinite σ.Rel
  have harity_le : ∀ r : σ.Rel, σ.arity r ≤ p := fun r =>
    le_trans (Finset.le_sup (f := σ.arity) (Finset.mem_univ r)) (le_max_right _ _)
  let G := autGroup 𝒜
  have _ : Finite (TupleOrbit G p) := holig p hp1
  let _ : Fintype (TupleOrbit G p) := Fintype.ofFinite _
  let Np : ℕ := Fintype.card (TupleOrbit G p)
  let eOrb : TupleOrbit G p ≃ Fin Np := Fintype.equivFin (TupleOrbit G p)
  let Cell : Type := Finset (Fin Np)
  let eCell : Cell ≃ Fin (Fintype.card Cell) := Fintype.equivFin Cell
  let encCell : Cell ↪ List Bool :=
    (eCell.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩).trans encUnary
  let Bcell : ℕ := Fintype.card Cell
  have hencCell_le : ∀ c : Cell, (encCell c).length ≤ Bcell := fun c => by
    simp only [encCell, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate]
    exact (eCell c).2.le
  let orbOf (t : Fin p → A) : Fin Np := eOrb (⟦t⟧ : TupleOrbit G p)
  let repOf (q : Fin Np) : Fin p → A := Quotient.out (eOrb.symm q)
  have horb_rep : ∀ q : Fin Np, orbOf (repOf q) = q := fun q => by
    dsimp [orbOf, repOf]; rw [Quotient.out_eq, eOrb.apply_symm_apply]
  have horb_aut : ∀ (g : G) (t : Fin p → A), orbOf (g.1 ∘ t) = orbOf t := fun g t => by
    dsimp [orbOf]; congr 1; exact Quotient.sound ⟨g⁻¹, by
      funext i; change g.1.symm (g.1 (t i)) = t i; exact g.1.symm_apply_apply _⟩
  have hrep_same : ∀ t : Fin p → A, SameOrbit G (repOf (orbOf t)) t := fun t => by
    dsimp [orbOf, repOf]
    rw [eOrb.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq (⟦t⟧ : TupleOrbit G p))
  let cellRel (c : Finset (Fin Np)) : Set (Fin p → A) := { t | orbOf t ∈ c }
  let patMask (M : Fin p → Fin p → Bool) : Finset (Fin Np) :=
    Finset.univ.filter fun q : Fin Np => ∀ i j : Fin p, M i j = true → repOf q i = repOf q j
  have hmem_patMask : ∀ (M : Fin p → Fin p → Bool) (t : Fin p → A),
      t ∈ cellRel (patMask M) ↔ ∀ i j : Fin p, M i j = true → t i = t j := by
    intro M t
    dsimp only [cellRel, patMask]
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨g, hg⟩ := hrep_same t
    constructor
    · intro h i j hij
      have := h i j hij
      rw [← congrFun hg i, ← congrFun hg j]
      exact congrArg g.1 this
    · intro h i j hij
      have := h i j hij
      rw [← congrFun hg i, ← congrFun hg j] at this
      exact g.1.injective this
  have hpatMask_pp : ∀ (M : Fin p → Fin p → Bool), PPDefinable 𝒜 (cellRel (patMask M)) := by
    intro M
    let pairs : List (Fin p × Fin p) :=
      (List.finRange p).flatMap fun i => (List.finRange p).map fun j => (i, j)
    let S (L : List (Fin p × Fin p)) : Set (Fin p → A) :=
      { t | ∀ pr ∈ L, M pr.1 pr.2 = true → t pr.1 = t pr.2 }
    have hS_pp : ∀ L : List (Fin p × Fin p), PPDefinable 𝒜 (S L) := by
      intro L
      induction L with
      | nil =>
        have h : S [] = Set.univ := by ext t; simp [S]
        exact h ▸ ppDefinable_univ 𝒜
      | cons pr L ih =>
        by_cases hM : M pr.1 pr.2 = true
        · have h : S (pr :: L) = { t : Fin p → A | t pr.1 = t pr.2 } ∩ S L := by
            ext t
            simp only [S, List.mem_cons, forall_eq_or_imp, hM, true_implies, Set.mem_inter_iff,
              Set.mem_ofPred_eq]
          exact h ▸ (ppDefinable_eq 𝒜 pr.1 pr.2).inter ih
        · have h : S (pr :: L) = S L := by
            ext t
            simp only [S, List.mem_cons, forall_eq_or_imp, hM, Set.mem_ofPred_eq]
            tauto
          exact h ▸ ih
    have heq : cellRel (patMask M) = S pairs := by
      ext t; rw [hmem_patMask]; simp [S, pairs]
    exact heq ▸ hS_pp pairs
  let applyConstraintMask (rm : σ.Rel × (Fin p → Fin p → Bool)) (acc : Finset (Fin Np)) :
      Finset (Fin Np) :=
    let r := rm.1
    let M := rm.2
    if hcov : ∀ i : Fin (σ.arity r), ∃ j : Fin p, M ⟨i.1, lt_of_lt_of_le i.2 (harity_le r)⟩ j = true
    then
      let ι : Fin (σ.arity r) → Fin p := fun i => (hcov i).choose
      acc.filter fun q => (repOf q ∘ ι) ∈ 𝒜.rel r
    else acc
  have happly_sub : ∀ rm acc, applyConstraintMask rm acc ⊆ acc := by
    intro rm acc; dsimp only [applyConstraintMask]; split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.rfl
  have happly_mono : ∀ rm {a b : Finset (Fin Np)}, a ⊆ b →
      applyConstraintMask rm a ⊆ applyConstraintMask rm b := by
    intro rm a b hab; dsimp only [applyConstraintMask]; split_ifs
    · exact Finset.filter_subset_filter _ hab
    · exact hab
  have hmem_apply_pos : ∀ (r : σ.Rel) (M : Fin p → Fin p → Bool) (acc : Finset (Fin Np))
      (hcov : ∀ i : Fin (σ.arity r), ∃ j : Fin p,
        M ⟨i.1, lt_of_lt_of_le i.2 (harity_le r)⟩ j = true)
      (t : Fin p → A),
      t ∈ cellRel (applyConstraintMask (r, M) acc) ↔
        t ∈ cellRel acc ∧ (t ∘ fun i => (hcov i).choose) ∈ 𝒜.rel r := by
    intro r M acc hcov t
    have hact : applyConstraintMask (r, M) acc =
        acc.filter fun q => (repOf q ∘ fun i => (hcov i).choose) ∈ 𝒜.rel r := by
      dsimp only [applyConstraintMask]; split_ifs with h
      · rfl
      · exact absurd hcov h
    rw [hact]
    dsimp only [cellRel]
    simp only [Set.mem_ofPred_eq, Finset.mem_filter]
    obtain ⟨g, hg⟩ := hrep_same t
    have hcomp : g.1 ∘ (repOf (orbOf t) ∘ fun i => (hcov i).choose) =
        t ∘ fun i => (hcov i).choose := funext fun i => congrFun hg _
    have hiff : (repOf (orbOf t) ∘ fun i => (hcov i).choose) ∈ 𝒜.rel r ↔
        (t ∘ fun i => (hcov i).choose) ∈ 𝒜.rel r := by
      rw [← hcomp]; exact (g.2 r _).symm
    exact and_congr_right fun _ => hiff
  have happly_neg : ∀ (r : σ.Rel) (M : Fin p → Fin p → Bool) (acc : Finset (Fin Np)),
      (¬ ∀ i : Fin (σ.arity r), ∃ j : Fin p,
        M ⟨i.1, lt_of_lt_of_le i.2 (harity_le r)⟩ j = true) →
      applyConstraintMask (r, M) acc = acc := by
    intro r M acc hcov; dsimp only [applyConstraintMask]; split_ifs with h
    · exact absurd h hcov
    · rfl
  have happly_pp : ∀ rm acc, PPDefinable 𝒜 (cellRel acc) →
      PPDefinable 𝒜 (cellRel (applyConstraintMask rm acc)) := by
    intro ⟨r, M⟩ acc hacc
    by_cases hcov : ∀ i : Fin (σ.arity r),
        ∃ j : Fin p, M ⟨i.1, lt_of_lt_of_le i.2 (harity_le r)⟩ j = true
    · have heq : cellRel (applyConstraintMask (r, M) acc) =
          cellRel acc ∩ { t : Fin p → A | t ∘ (fun i => (hcov i).choose) ∈ 𝒜.rel r } := by
        ext t; exact hmem_apply_pos r M acc hcov t
      rw [heq]; exact hacc.inter ((ppDefinable_rel 𝒜 r).subst _)
    · rw [happly_neg r M acc hcov]; exact hacc
  let refineMask (M : Fin p → Fin p → Bool) (acc mv : Finset (Fin Np)) : Finset (Fin Np) :=
    acc.filter fun q =>
      ∀ (m : Fin k) (w₁ w₂ : Fin (m.1 + 1) → Fin p),
        (∀ i, M (w₁ i) (w₂ i) = true) →
        ∃ q' ∈ mv, SameOrbit G (repOf q ∘ w₁) (repOf q' ∘ w₂)
  have hrefine_sub : ∀ M acc mv, refineMask M acc mv ⊆ acc := fun _ _ _ =>
    Finset.filter_subset _ _
  have hmem_refine : ∀ (M : Fin p → Fin p → Bool) (acc mv : Finset (Fin Np)) (t : Fin p → A),
      t ∈ cellRel (refineMask M acc mv) ↔
        t ∈ cellRel acc ∧
        ∀ (m : Fin k) (w₁ w₂ : Fin (m.1 + 1) → Fin p),
          (∀ i, M (w₁ i) (w₂ i) = true) →
          ∃ s ∈ cellRel mv, s ∘ w₂ = t ∘ w₁ := by
    intro M acc mv t
    dsimp only [cellRel, refineMask]
    simp only [Set.mem_ofPred_eq, Finset.mem_filter]
    refine and_congr_right fun _ => forall_congr' fun m => forall_congr' fun w₁ =>
      forall_congr' fun w₂ => imp_congr_right fun _ => ?_
    obtain ⟨gt, hgt⟩ := hrep_same t
    constructor
    · rintro ⟨q', hq', g, hg⟩
      refine ⟨(gt * g⁻¹).1 ∘ repOf q', ?_, ?_⟩
      · rw [show orbOf ((gt * g⁻¹).1 ∘ repOf q') = q' by rw [horb_aut, horb_rep]]
        exact hq'
      · funext i
        change gt.1 (g.1.symm (repOf q' (w₂ i))) = t (w₁ i)
        have h1 : g.1 (repOf (orbOf t) (w₁ i)) = repOf q' (w₂ i) := congrFun hg i
        rw [← h1, g.1.symm_apply_apply]
        exact congrFun hgt (w₁ i)
    · rintro ⟨s, hs, hsw⟩
      obtain ⟨gs, hgs⟩ := hrep_same s
      refine ⟨orbOf s, hs, gs⁻¹ * gt, funext fun i => ?_⟩
      change gs.1.symm (gt.1 (repOf (orbOf t) (w₁ i))) = repOf (orbOf s) (w₂ i)
      have h1 : gt.1 (repOf (orbOf t) (w₁ i)) = t (w₁ i) := congrFun hgt (w₁ i)
      have h2 : s (w₂ i) = t (w₁ i) := congrFun hsw i
      have h3 : gs.1 (repOf (orbOf s) (w₂ i)) = s (w₂ i) := congrFun hgs (w₂ i)
      rw [h1, ← h2, ← h3]
      exact gs.1.symm_apply_apply _
  have hrefine_pp : ∀ (M : Fin p → Fin p → Bool) (acc mv : Finset (Fin Np)),
      PPDefinable 𝒜 (cellRel acc) → PPDefinable 𝒜 (cellRel mv) →
      PPDefinable 𝒜 (cellRel (refineMask M acc mv)) := by
    intro M acc mv hacc hmv
    let conds : List (Σ m : Fin k, (Fin (m.1 + 1) → Fin p) × (Fin (m.1 + 1) → Fin p)) :=
      (Finset.univ : Finset (Σ m : Fin k, (Fin (m.1 + 1) → Fin p) × (Fin (m.1 + 1) → Fin p))).toList
    let S (L : List (Σ m : Fin k, (Fin (m.1 + 1) → Fin p) × (Fin (m.1 + 1) → Fin p))) :
        Set (Fin p → A) :=
      { t | t ∈ cellRel acc ∧ ∀ c ∈ L, (∀ i, M (c.2.1 i) (c.2.2 i) = true) →
          ∃ s ∈ cellRel mv, s ∘ c.2.2 = t ∘ c.2.1 }
    have hS_pp : ∀ L, PPDefinable 𝒜 (S L) := by
      intro L
      induction L with
      | nil =>
        have h : S [] = cellRel acc := by ext t; simp [S]
        exact h ▸ hacc
      | cons c L ih =>
        by_cases hM : ∀ i, M (c.2.1 i) (c.2.2 i) = true
        · have h : S (c :: L) = S L ∩ { t : Fin p → A | ∃ s ∈ cellRel mv,
              s ∘ c.2.2 = t ∘ c.2.1 } := by
            ext t
            simp only [S, List.mem_cons, forall_eq_or_imp, hM, Set.mem_inter_iff,
              Set.mem_ofPred_eq]
            tauto
          have hproj : PPDefinable 𝒜 { t : Fin p → A | ∃ s ∈ cellRel mv,
              s ∘ c.2.2 = t ∘ c.2.1 } := (hmv.project c.2.2).subst c.2.1
          exact h ▸ ih.inter hproj
        · have h : S (c :: L) = S L := by ext t; simp [S, hM]
          exact h ▸ ih
    have heq : cellRel (refineMask M acc mv) = S conds := by
      ext t; rw [hmem_refine]
      simp only [S, conds, Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_univ, true_implies,
        Sigma.forall, Prod.forall]
    exact heq ▸ hS_pp conds
  let eqMat (u : List ℕ) : Fin p → Fin p → Bool :=
    fun i j => u.getD i.1 0 == u.getD j.1 0
  let crossMat (u v : List ℕ) : Fin p → Fin p → Bool :=
    fun i j => u.getD i.1 0 == v.getD j.1 0
  let scopeMat (sc u : List ℕ) : Fin p → Fin p → Bool :=
    fun i j => decide (i.1 < sc.length) && (sc.getD i.1 0 == u.getD j.1 0)
  let initCell (F' : Cslib.Logic.PL.CSP σ.Rel ℕ) (u : List ℕ) : Cell :=
    F'.foldl (fun acc c => applyConstraintMask (c.rel, scopeMat c.scope u) acc)
      (patMask (eqMat u))
  let initTable (F : Cslib.Logic.PL.CSP σ.Rel ℕ) : List Cell :=
    (tuples p F.numVars).map (initCell F.denseRelabel)
  let refineStep (n : ℕ) (S : List Cell) : List Cell :=
    let paired := (tuples p n).zip S
    paired.map fun um =>
      paired.foldl (fun acc vm => refineMask (crossMat um.1 vm.1) acc vm.2) um.2
  let iterCount (F : Cslib.Logic.PL.CSP σ.Rel ℕ) : ℕ := Np * F.numVars ^ p
  let finalTable (F : Cslib.Logic.PL.CSP σ.Rel ℕ) : List Cell :=
    (refineStep F.numVars)^[iterCount F] (initTable F)
  let zeroRelOk (r : σ.Rel) : Bool :=
    if h : σ.arity r = 0 then decide ((Fin.elim0 ∘ Fin.cast h) ∈ 𝒜.rel r) else false
  let zeroVarOk (F : Cslib.Logic.PL.CSP σ.Rel ℕ) : Bool :=
    F.all fun c => zeroRelOk c.rel
  let decideCSP (F : Cslib.Logic.PL.CSP σ.Rel ℕ) : Bool :=
    if Cslib.Logic.PL.CSP.validArity σ.arity F then
      if F.numVars == 0 then zeroVarOk F
      else (finalTable F).all fun c => decide c.Nonempty
    else false
  have hdec_poly : ComputableInPolyTime decideCSP (encCSP encRel encNat) encBool := by
    have hnum := computableInPolyTime_numVars encRel
    have hdense := computableInPolyTime_denseRelabel encRel
    have hvalid := computableInPolyTime_validArity encRel σ.arity
    have heqMat : ComputableInPolyTime eqMat (encList encUnary) (encMat p) :=
      computableInPolyTime_encMat fun i j =>
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
            (ComputableInPolyTime.const i.1) 0)
          (ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
            (ComputableInPolyTime.const j.1) 0)
    have hcrossMat : ComputableInPolyTime (fun q : List ℕ × List ℕ => crossMat q.1 q.2)
        (encPair (encList encUnary) (encList encUnary)) (encMat p) :=
      computableInPolyTime_encMat fun i j =>
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.listGetDWithInput
            (ComputableInPolyTime.fst (encList encUnary) (encList encUnary))
            (ComputableInPolyTime.const i.1) 0)
          (ComputableInPolyTime.listGetDWithInput
            (ComputableInPolyTime.snd (encList encUnary) (encList encUnary))
            (ComputableInPolyTime.const j.1) 0)
    have hscopeMat : ComputableInPolyTime (fun q : List ℕ × List ℕ => scopeMat q.1 q.2)
        (encPair (encList encUnary) (encList encUnary)) (encMat p) :=
      computableInPolyTime_encMat fun i j => by
        have hlt : ComputableInPolyTime (fun q : List ℕ × List ℕ => decide (i.1 < q.1.length))
            (encPair (encList encUnary) (encList encUnary)) encBool :=
          ComputableInPolyTime.unary_lt.comp
            ((ComputableInPolyTime.const i.1).prod
              ((ComputableInPolyTime.length_list encUnary).comp
                (ComputableInPolyTime.fst (encList encUnary) (encList encUnary))))
        have hbe : ComputableInPolyTime
            (fun q : List ℕ × List ℕ => q.1.getD i.1 0 == q.2.getD j.1 0)
            (encPair (encList encUnary) (encList encUnary)) encBool :=
          ComputableInPolyTime.unary_beq
            (ComputableInPolyTime.listGetDWithInput
              (ComputableInPolyTime.fst (encList encUnary) (encList encUnary))
              (ComputableInPolyTime.const i.1) 0)
            (ComputableInPolyTime.listGetDWithInput
              (ComputableInPolyTime.snd (encList encUnary) (encList encUnary))
              (ComputableInPolyTime.const j.1) 0)
        exact (ComputableInPolyTime.of_finite (fun b : Bool × Bool => b.1 && b.2)).comp
          (hlt.prod hbe)
    have hinitCell : ComputableInPolyTime
        (fun q : Cslib.Logic.PL.CSP σ.Rel ℕ × List ℕ => initCell q.1 q.2)
        (encPair (encCSP encRel encUnary) (encList encUnary)) encCell := by
      have hstep : ComputableInPolyTime
          (fun q : (List ℕ × Cell) × Constraint σ.Rel ℕ =>
            applyConstraintMask (q.2.rel, scopeMat q.2.scope q.1.1) q.1.2)
          (encPair (encPair (encList encUnary) encCell) (encConstraint encRel encUnary))
          encCell := by
        have hrel := encConstraint_rel_polyTime
          (ComputableInPolyTime.snd (encPair (encList encUnary) encCell)
            (encConstraint encRel encUnary))
        have hsc := encConstraint_scope_polyTime
          (ComputableInPolyTime.snd (encPair (encList encUnary) encCell)
            (encConstraint encRel encUnary))
        have hu := (ComputableInPolyTime.fst (encList encUnary) encCell).comp
          (ComputableInPolyTime.fst (encPair (encList encUnary) encCell)
            (encConstraint encRel encUnary))
        have hacc := (ComputableInPolyTime.snd (encList encUnary) encCell).comp
          (ComputableInPolyTime.fst (encPair (encList encUnary) encCell)
            (encConstraint encRel encUnary))
        have harg : ComputableInPolyTime
            (fun q : (List ℕ × Cell) × Constraint σ.Rel ℕ =>
              ((q.2.rel, scopeMat q.2.scope q.1.1), q.1.2))
            (encPair (encPair (encList encUnary) encCell) (encConstraint encRel encUnary))
            (encPair (encPair encRel (encMat p)) encCell) :=
          (hrel.prod (hscopeMat.comp (hsc.prod hu))).prod hacc
        exact (ComputableInPolyTime.of_finite
          (fun x : (σ.Rel × (Fin p → Fin p → Bool)) × Cell =>
            applyConstraintMask x.1 x.2)).comp harg
      exact ComputableInPolyTime.foldlWith
        (par := Prod.snd) (list := Prod.fst)
        (init := fun q : Cslib.Logic.PL.CSP σ.Rel ℕ × List ℕ => patMask (eqMat q.2))
        (step := fun u acc c => applyConstraintMask (c.rel, scopeMat c.scope u) acc)
        (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)
        (((ComputableInPolyTime.of_finite patMask).comp heqMat).comp
          (ComputableInPolyTime.snd _ _))
        hstep (B := fun _ => Bcell) (.const Bcell) (fun _ _ _ => hencCell_le _)
    have hinitTable : ComputableInPolyTime initTable (encCSP encRel encNat) (encList encCell) :=
      ComputableInPolyTime.mapWith hinitCell hdense
        ((computableInPolyTime_tuples p).comp hnum)
    have hrefineStep : ComputableInPolyTime (fun q : ℕ × List Cell => refineStep q.1 q.2)
        (encPair encUnary (encList encCell)) (encList encCell) := by
      let encEntry : List ℕ × Cell ↪ List Bool := encPair (encList encUnary) encCell
      have hpaired : ComputableInPolyTime (fun q : ℕ × List Cell => (tuples p q.1).zip q.2)
          (encPair encUnary (encList encCell)) (encList encEntry) :=
        (ComputableInPolyTime.zip (encList encUnary) encCell).comp
          (((computableInPolyTime_tuples p).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))
      have hinnerStep : ComputableInPolyTime
          (fun q : (List ℕ × Cell) × (List ℕ × Cell) =>
            refineMask (crossMat q.1.1 q.2.1) q.1.2 q.2.2)
          (encPair encEntry encEntry) encCell := by
        have hu := (ComputableInPolyTime.fst (encList encUnary) encCell).comp
          (ComputableInPolyTime.fst encEntry encEntry)
        have hacc := (ComputableInPolyTime.snd (encList encUnary) encCell).comp
          (ComputableInPolyTime.fst encEntry encEntry)
        have hv := (ComputableInPolyTime.fst (encList encUnary) encCell).comp
          (ComputableInPolyTime.snd encEntry encEntry)
        have hmv := (ComputableInPolyTime.snd (encList encUnary) encCell).comp
          (ComputableInPolyTime.snd encEntry encEntry)
        have harg : ComputableInPolyTime
            (fun q : (List ℕ × Cell) × (List ℕ × Cell) =>
              (crossMat q.1.1 q.2.1, (q.1.2, q.2.2)))
            (encPair encEntry encEntry)
            (encPair (encMat p) (encPair encCell encCell)) :=
          (hcrossMat.comp (hu.prod hv)).prod (hacc.prod hmv)
        exact (ComputableInPolyTime.of_finite
          (fun x : (Fin p → Fin p → Bool) × (Cell × Cell) =>
            refineMask x.1 x.2.1 x.2.2)).comp harg
      have hinner : ComputableInPolyTime
          (fun q : List (List ℕ × Cell) × (List ℕ × Cell) =>
            q.1.foldl (fun acc vm => refineMask (crossMat q.2.1 vm.1) acc vm.2) q.2.2)
          (encPair (encList encEntry) encEntry) encCell :=
        ComputableInPolyTime.foldlWith
          (par := fun q : List (List ℕ × Cell) × (List ℕ × Cell) => q.2.1)
          (list := Prod.fst)
          (init := fun q : List (List ℕ × Cell) × (List ℕ × Cell) => q.2.2)
          (step := fun u acc vm => refineMask (crossMat u vm.1) acc vm.2)
          ((ComputableInPolyTime.fst (encList encUnary) encCell).comp
            (ComputableInPolyTime.snd _ _))
          (ComputableInPolyTime.fst _ _)
          ((ComputableInPolyTime.snd (encList encUnary) encCell).comp
            (ComputableInPolyTime.snd _ _))
          hinnerStep (B := fun _ => Bcell) (.const Bcell) (fun _ _ _ => hencCell_le _)
      exact ComputableInPolyTime.mapWith hinner hpaired hpaired
    have hcount : ComputableInPolyTime iterCount (encCSP encRel encNat) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Np)
        ((ComputableInPolyTime.unary_pow p).comp hnum)
    have hpow : ComputableInPolyTime
        (fun F : Cslib.Logic.PL.CSP σ.Rel ℕ => F.numVars ^ p * (2 * Bcell + 1))
        (encCSP encRel encNat) encUnary :=
      ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.unary_pow p).comp hnum)
        (ComputableInPolyTime.const (2 * Bcell + 1))
    have hfinalTable : ComputableInPolyTime finalTable (encCSP encRel encNat) (encList encCell) :=
      (ComputableInPolyTime.iterateWith_spec
        hnum hcount hinitTable hrefineStep
        (fun F _ S => S.length = F.numVars ^ p)
        (fun F => by simp [initTable, length_tuples])
        (fun F _ S _ hlen => by simp [refineStep, length_tuples, hlen])
        hpow.polyBounded
        (fun F _ S _ hlen => by
          have hle := length_encList_le encCell S (fun c _ => hencCell_le c)
          simpa [hlen] using hle)).1
    have hnonempty : ComputableInPolyTime
        (fun F : Cslib.Logic.PL.CSP σ.Rel ℕ => (finalTable F).all fun c => decide c.Nonempty)
        (encCSP encRel encNat) encBool :=
      ComputableInPolyTime.allWith (encP := encBool)
        (ComputableInPolyTime.of_finite fun q : Bool × Cell => decide q.2.Nonempty)
        (ComputableInPolyTime.const false) hfinalTable
    have hzero : ComputableInPolyTime zeroVarOk (encCSP encRel encNat) encBool :=
      ComputableInPolyTime.allWith
        ((ComputableInPolyTime.of_finite zeroRelOk).comp
          (encConstraint_rel_polyTime (ComputableInPolyTime.snd encBool _)))
        (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    have hnum0 : ComputableInPolyTime (fun F : Cslib.Logic.PL.CSP σ.Rel ℕ => F.numVars == 0)
        (encCSP encRel encNat) encBool :=
      ComputableInPolyTime.unary_beq hnum (ComputableInPolyTime.const 0)
    exact hvalid.ite' (hnum0.ite' hzero hnonempty) (ComputableInPolyTime.const false)
  refine mem_P.mpr ⟨decideCSP, hdec_poly, fun F => ?_⟩
  by_cases hwf : Cslib.Logic.PL.CSP.WellFormed σ.arity F
  · have hvalT : Cslib.Logic.PL.CSP.validArity σ.arity F = true :=
      (Cslib.Logic.PL.CSP.validArity_eq_true_iff σ.arity F).mpr hwf
    have hdec_eq : decideCSP F =
        if F.numVars == 0 then zeroVarOk F else (finalTable F).all fun c => decide c.Nonempty := by
      dsimp only [decideCSP]; rw [hvalT]; rfl
    rw [hdec_eq]
    have hmem_iff : F ∈ TemplateCSPSAT 𝒜 ↔ Cslib.Logic.PL.CSP.Satisfiable 𝒜.sem F := by
      simp [TemplateCSPSAT, hwf]
    rw [hmem_iff]
    let n := F.numVars
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hbeq : (F.numVars == 0) = true := by simp [n] at hn0; simp [hn0]
      simp only [hbeq, ↓reduceIte]
      have hscopes : ∀ c ∈ F, c.scope = [] := by
        intro c hc
        by_contra hne
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c.scope hne
        have hv_vars : v ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, hv⟩
        have hpos : 0 < F.numVars := Finset.card_pos.mpr ⟨v, List.mem_toFinset.mpr hv_vars⟩
        omega
      constructor
      · rintro ⟨σ0, hσ0⟩
        simp only [zeroVarOk, List.all_eq_true]
        intro c hc
        have hsat := List.all_eq_true.mp hσ0 c hc
        have hsc := hscopes c hc
        have har : σ.arity c.rel = 0 := by
          have := hwf c hc; rw [hsc] at this; exact this.symm
        dsimp only [Constraint.eval, RelStructure.sem] at hsat
        rw [hsc] at hsat
        simp only [List.map_nil, List.length_nil, har, ↓reduceDIte, decide_eq_true_eq] at hsat
        dsimp only [zeroRelOk]; simp only [har, ↓reduceDIte, decide_eq_true_eq]
        convert hsat using 1; funext i; exact Fin.elim0 (har ▸ i)
      · intro hok
        obtain ⟨a₀⟩ := ‹Nonempty A›
        refine ⟨fun _ => a₀, ?_⟩
        simp only [Cslib.Logic.PL.CSP.eval, List.all_eq_true]
        intro c hc
        have hsc := hscopes c hc
        have har : σ.arity c.rel = 0 := by
          have := hwf c hc; rw [hsc] at this; exact this.symm
        have hcok := List.all_eq_true.mp hok c hc
        dsimp only [zeroRelOk] at hcok
        simp only [har, ↓reduceDIte, decide_eq_true_eq] at hcok
        dsimp only [Constraint.eval, RelStructure.sem]
        rw [hsc]
        simp only [List.map_nil, List.length_nil, har, ↓reduceDIte, decide_eq_true_eq]
        convert hcok using 1; funext i; exact Fin.elim0 (har ▸ i)
    · have hbeq : (F.numVars == 0) = false := by simp [n] at hn_pos; simp [Nat.ne_of_gt hn_pos]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      let F' := F.denseRelabel
      have hF'_wf : Cslib.Logic.PL.CSP.WellFormed σ.arity F' := by
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        simpa [Constraint.relabel] using hwf c₀ hc₀
      have hF'_vars : ∀ c ∈ F', ∀ v ∈ c.scope, v < n := by
        intro c hc v hv
        have hv' : v ∈ F'.vars.toFinset :=
          List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
        rw [Cslib.Logic.PL.CSP.vars_denseRelabel_toFinset] at hv'
        exact Finset.mem_range.mp hv'
      have hF'_sat_iff : Cslib.Logic.PL.CSP.Satisfiable 𝒜.sem F ↔
          ∃ sol : Fin n → A, ∀ (c : Constraint σ.Rel ℕ) (hc : c ∈ F'),
            (fun i : Fin (σ.arity c.rel) =>
              sol ⟨c.scope[i.1]'((hF'_wf c hc).symm ▸ i.2),
                hF'_vars c hc _ (List.getElem_mem _)⟩) ∈ 𝒜.rel c.rel := by
        obtain ⟨a₀⟩ := ‹Nonempty A›
        constructor
        · rintro ⟨σ0, hσ0⟩
          have hlen_dv : F.distinctVars.length = n := F.length_distinctVars
          refine ⟨fun x => σ0 (F.distinctVars[x.1]'(hlen_dv.symm ▸ x.2)), fun c hc => ?_⟩
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          have hsat := List.all_eq_true.mp hσ0 c₀ hc₀
          have hlen0 : c₀.scope.length = σ.arity c₀.rel := hwf c₀ hc₀
          dsimp only [Constraint.eval, RelStructure.sem] at hsat
          simp only [List.length_map, hlen0, ↓reduceDIte, decide_eq_true_eq] at hsat
          dsimp only [Constraint.relabel]
          refine Set.mem_of_eq_of_mem (funext fun i => ?_) hsat
          simp only [List.getElem_map]
          congr 1
          have hmem : c₀.scope[i.1]'(by omega) ∈ F.distinctVars :=
            Cslib.Logic.PL.CSP.mem_distinctVars.mpr
              (List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem _⟩)
          have hcongr : ∀ {a b : ℕ} (ha : a < F.distinctVars.length)
              (hb : b < F.distinctVars.length), a = b →
                F.distinctVars[a]'ha = F.distinctVars[b]'hb :=
            by rintro a _ _ _ rfl; rfl
          exact (hcongr _ (List.idxOf_lt_length_iff.mpr hmem) (List.getElem_map ..)).trans
            (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem))
        · rintro ⟨sol, hsol⟩
          let σ' : ℕ → A := fun x => if h : x < n then sol ⟨x, h⟩ else a₀
          refine ⟨σ' ∘ F.distinctVars.idxOf, ?_⟩
          rw [← Cslib.Logic.PL.CSP.eval_relabel]
          simp only [Cslib.Logic.PL.CSP.eval, List.all_eq_true]
          intro c hc
          have hlen : c.scope.length = σ.arity c.rel := hF'_wf c hc
          dsimp only [Constraint.eval, RelStructure.sem]
          simp only [List.length_map, hlen, ↓reduceDIte, decide_eq_true_eq]
          have hrel := hsol c hc
          convert hrel using 1
          funext i
          have hlt : c.scope[i.1]'(hlen.symm ▸ i.2) < n :=
            hF'_vars c hc _ (List.getElem_mem _)
          simp only [List.getElem_map, σ', hlt, ↓reduceDIte]
      rw [hF'_sat_iff]
      let listOf (u : Fin p → Fin n) : List ℕ := (List.finRange p).map fun i => (u i).1
      have hlistOf_mem : ∀ u : Fin p → Fin n, listOf u ∈ tuples p n := fun u =>
        (mem_tuples_iff p n _).mpr ⟨by simp [listOf], fun x hx => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (u i).2⟩
      have hlistOf_getD : ∀ (u : Fin p → Fin n) (i : Fin p), (listOf u).getD i.1 0 = (u i).1 :=
        fun u i => by
          rw [List.getD_eq_getElem _ _ (by simp [listOf, i.2])]
          simp [listOf]
      have heqMat_listOf : ∀ (u : Fin p → Fin n) (i j : Fin p),
          eqMat (listOf u) i j = true ↔ u i = u j := fun u i j => by
        simp only [eqMat, hlistOf_getD, beq_iff_eq, Fin.ext_iff]
      have hcrossMat_listOf : ∀ (u v : Fin p → Fin n) (i j : Fin p),
          crossMat (listOf u) (listOf v) i j = true ↔ u i = v j := fun u v i j => by
        simp only [crossMat, hlistOf_getD, beq_iff_eq, Fin.ext_iff]
      have hidx_lt : ∀ u : Fin p → Fin n, (tuples p n).idxOf (listOf u) < n ^ p := fun u =>
        (length_tuples p n) ▸ List.idxOf_lt_length_iff.mpr (hlistOf_mem u)
      have hget_idx : ∀ u : Fin p → Fin n,
          (tuples p n)[(tuples p n).idxOf (listOf u)]'((length_tuples p n).symm ▸ hidx_lt u) =
            listOf u := fun u => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hlistOf_mem u))
      have hfnOf : ∀ l ∈ tuples p n, ∃ u : Fin p → Fin n, listOf u = l := by
        intro l hl
        obtain ⟨hlen, hlt⟩ := (mem_tuples_iff p n l).mp hl
        refine ⟨fun i => ⟨l[i.1]'(hlen.symm ▸ i.2), hlt _ (List.getElem_mem _)⟩, ?_⟩
        apply List.ext_getElem (by simp [listOf, hlen])
        intro i hi _; simp [listOf]
      let S_at (t : ℕ) : List Cell := (refineStep n)^[t] (initTable F)
      have hS_len : ∀ t, (S_at t).length = n ^ p := fun t => by
        induction t with
        | zero => simp [S_at, initTable, length_tuples, n]
        | succ t ih => simp [S_at, Function.iterate_succ_apply', refineStep, length_tuples, ih]
      have hS_step_sub : ∀ (S : List Cell) (hlen : S.length = n ^ p)
          (idx : ℕ) (hidx : idx < n ^ p),
          (refineStep n S)[idx]'(by simp [refineStep, length_tuples, hlen, hidx]) ⊆
            S[idx]'(hlen.symm ▸ hidx) := by
        intro S hlen idx hidx
        have hget : (refineStep n S)[idx]'(by simp [refineStep, length_tuples, hlen, hidx]) =
            ((tuples p n).zip S).foldl
              (fun acc vm => refineMask (crossMat ((tuples p n)[idx]'(by
                rw [length_tuples]; exact hidx)) vm.1) acc vm.2)
              (S[idx]'(hlen.symm ▸ hidx)) := by
          simp only [refineStep, List.getElem_map, List.getElem_zip]; rfl
        rw [hget]
        exact foldl_subset_init (fun a (vm : List ℕ × Cell) =>
          refineMask (crossMat ((tuples p n)[idx]'(by rw [length_tuples]; exact hidx)) vm.1)
            a vm.2) (fun _ _ => hrefine_sub _ _ _) _ _
      have hS_sub_init : ∀ t (idx : ℕ) (hidx : idx < n ^ p),
          (S_at t)[idx]'((hS_len t).symm ▸ hidx) ⊆
            (initTable F)[idx]'(by simp [initTable, length_tuples, n, hidx]) := by
        intro t; induction t with
        | zero => intro idx hidx; exact Finset.Subset.rfl
        | succ t ih =>
          intro idx hidx
          simpa only [S_at, Function.iterate_succ_apply'] using
            (hS_step_sub (S_at t) (hS_len t) idx hidx).trans (ih idx hidx)
      have hinit_sub_pat : ∀ (u : Fin p → Fin n),
          initCell F' (listOf u) ⊆ patMask (eqMat (listOf u)) := fun u =>
        foldl_subset_init (fun a (c : Constraint σ.Rel ℕ) =>
          applyConstraintMask (c.rel, scopeMat c.scope (listOf u)) a)
          (fun _ _ => happly_sub _ _) F' _
      have hinit_pp : ∀ (l : List ℕ), PPDefinable 𝒜 (cellRel (initCell F' l)) := fun l =>
        foldl_inv (fun acc : Finset (Fin Np) => PPDefinable 𝒜 (cellRel acc))
          (fun _ _ _ hacc => happly_pp _ _ hacc) (hpatMask_pp _)
      have hS_pp : ∀ t (idx : ℕ) (hidx : idx < n ^ p),
          PPDefinable 𝒜 (cellRel ((S_at t)[idx]'((hS_len t).symm ▸ hidx))) := by
        intro t; induction t with
        | zero =>
          intro idx hidx
          have hget : (S_at 0)[idx]'((hS_len 0).symm ▸ hidx) =
              initCell F' ((tuples p n)[idx]'((length_tuples p n).symm ▸ hidx)) := by
            simp [S_at, initTable, F', n]
          rw [hget]; exact hinit_pp _
        | succ t ih =>
          intro idx hidx
          have hget : (S_at (t + 1))[idx]'((hS_len (t + 1)).symm ▸ hidx) =
              ((tuples p n).zip (S_at t)).foldl
                (fun acc vm => refineMask
                  (crossMat ((tuples p n)[idx]'((length_tuples p n).symm ▸ hidx)) vm.1) acc vm.2)
                ((S_at t)[idx]'((hS_len t).symm ▸ hidx)) := by
            simp only [S_at, Function.iterate_succ_apply', refineStep, List.getElem_map,
              List.getElem_zip]; rfl
          rw [hget]
          refine foldl_inv (fun acc : Finset (Fin Np) => PPDefinable 𝒜 (cellRel acc))
            (fun vm hvm _ hacc => hrefine_pp _ _ _ hacc ?_) (ih idx hidx)
          obtain ⟨j, hj, hvm_eq⟩ := List.getElem_of_mem hvm
          have hj_len : j < n ^ p := by simpa [length_tuples, hS_len t] using hj
          have hmv_eq : vm.2 = (S_at t)[j]'((hS_len t).symm ▸ hj_len) := by
            rw [← hvm_eq]; simp
          rw [hmv_eq]; exact ih j hj_len
      constructor
      · rintro ⟨sol, hsol⟩
        have hsol_in : ∀ t (u : Fin p → Fin n),
            (sol ∘ u) ∈ cellRel ((S_at t)[(tuples p n).idxOf (listOf u)]'
              ((hS_len t).symm ▸ hidx_lt u)) := by
          intro t; induction t with
          | zero =>
            intro u
            have hget : (S_at 0)[(tuples p n).idxOf (listOf u)]'((hS_len 0).symm ▸ hidx_lt u) =
                initCell F' (listOf u) := by
              simp [S_at, initTable, F', n, hget_idx u]
            rw [hget]
            refine foldl_inv (fun acc : Finset (Fin Np) => (sol ∘ u) ∈ cellRel acc)
              (fun c hcF' acc hacc => ?_) ?_
            · by_cases hcov : ∀ i : Fin (σ.arity c.rel), ∃ j : Fin p,
                  scopeMat c.scope (listOf u) ⟨i.1, lt_of_lt_of_le i.2 (harity_le c.rel)⟩ j = true
              · rw [hmem_apply_pos c.rel _ acc hcov]
                refine ⟨hacc, ?_⟩
                have hrel := hsol c hcF'
                convert hrel using 1; funext i
                have hspec := (hcov i).choose_spec
                dsimp only [scopeMat] at hspec
                rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec
                have hval : c.scope[i.1]'hspec.1 = (u (hcov i).choose).1 :=
                  (List.getD_eq_getElem _ _ hspec.1).symm.trans
                    (hspec.2.trans (hlistOf_getD u _))
                exact congrArg sol (Fin.ext hval.symm)
              · rw [happly_neg c.rel _ acc hcov]; exact hacc
            · rw [hmem_patMask]
              intro i j hij; exact congrArg sol ((heqMat_listOf u i j).mp hij)
          | succ t ih =>
            intro u
            let idx := (tuples p n).idxOf (listOf u)
            have hget : (S_at (t + 1))[idx]'((hS_len (t + 1)).symm ▸ hidx_lt u) =
                ((tuples p n).zip (S_at t)).foldl
                  (fun acc vm => refineMask (crossMat (listOf u) vm.1) acc vm.2)
                  ((S_at t)[idx]'((hS_len t).symm ▸ hidx_lt u)) := by
              simp only [S_at, Function.iterate_succ_apply', refineStep, List.getElem_map,
                List.getElem_zip, idx, hget_idx u]; rfl
            rw [hget]
            refine foldl_inv (fun acc : Finset (Fin Np) => (sol ∘ u) ∈ cellRel acc)
              (fun vm hvm acc hacc => ?_) (ih u)
            obtain ⟨j, hj, hvm_eq⟩ := List.getElem_of_mem hvm
            have hj_len : j < n ^ p := by simpa [length_tuples, hS_len t] using hj
            obtain ⟨v, hv⟩ := hfnOf _ (List.getElem_mem ((length_tuples p n).symm ▸ hj_len))
            have hv_idx : (tuples p n).idxOf (listOf v) = j := by
              rw [hv]; exact List.Nodup.idxOf_getElem (nodup_tuples p n) _ _
            have hv1 : vm.1 = listOf v := by rw [← hvm_eq]; simp [hv]
            have hv2 : (sol ∘ v) ∈ cellRel vm.2 := by
              have h2 : vm.2 = (S_at t)[(tuples p n).idxOf (listOf v)]'
                  ((hS_len t).symm ▸ hidx_lt v) := by
                rw [← hvm_eq]; simp [hv_idx]
              rw [h2]; exact ih v
            rw [hv1, hmem_refine]
            refine ⟨hacc, fun m w₁ w₂ hM => ⟨sol ∘ v, hv2, funext fun i => ?_⟩⟩
            exact congrArg sol ((hcrossMat_listOf u v (w₁ i) (w₂ i)).mp (hM i)).symm
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hj_len : j < n ^ p := (hS_len (iterCount F)) ▸ hj
        obtain ⟨u, hu⟩ := hfnOf _ (List.getElem_mem ((length_tuples p n).symm ▸ hj_len))
        have hu_idx : (tuples p n).idxOf (listOf u) = j := by
          rw [hu]; exact List.Nodup.idxOf_getElem (nodup_tuples p n) _ _
        have hmem := hsol_in (iterCount F) u
        simp only [S_at, hu_idx] at hmem
        exact ⟨orbOf (sol ∘ u), hmem⟩
      · intro hall_ne
        simp only [List.all_eq_true, decide_eq_true_eq] at hall_ne
        let S_fin := finalTable F
        have hS_fin_len : S_fin.length = n ^ p := hS_len (iterCount F)
        have hS_fin_fix : refineStep n S_fin = S_fin := by
          let μ : List Cell → ℕ := fun S => (S.map Finset.card).sum
          have hstep_dec : ∀ S : List Cell, S.length = n ^ p →
              refineStep n S = S ∨ μ (refineStep n S) < μ S := by
            intro S hlen
            by_cases heq : refineStep n S = S
            · exact Or.inl heq
            · right
              exact sum_map_card_lt_of_sub_ne
                (by simp [refineStep, length_tuples, hlen])
                (fun i h₁ h₂ => hS_step_sub S hlen i (hlen ▸ h₂)) heq
          let stepSub : { S : List Cell // S.length = n ^ p } →
              { S : List Cell // S.length = n ^ p } :=
            fun S => ⟨refineStep n S.1, by simp [refineStep, length_tuples, S.2]⟩
          have hiter_sub : ∀ t,
              (stepSub^[t] ⟨initTable F, by simp [initTable, length_tuples, n]⟩).1 = S_at t := by
            intro t; induction t with
            | zero => rfl
            | succ t ih => simp [Function.iterate_succ_apply', stepSub, ih, S_at]
          have hμ_init : μ (initTable F) ≤ iterCount F := by
            have hle : ∀ L : List Cell, (L.map Finset.card).sum ≤ L.length * Np := by
              intro L; induction L with
              | nil => simp
              | cons c L ihL =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                have hc : c.card ≤ Np :=
                  (Finset.card_le_univ c).trans (by simp [Fintype.card_fin])
                omega
            refine (hle (initTable F)).trans_eq ?_
            simp [initTable, length_tuples, iterCount, Nat.mul_comm]
          have hfix := iterate_fixedPoint_of_measure stepSub (fun S => μ S.1)
            (fun S => by
              rcases hstep_dec S.1 S.2 with h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr h)
            (iterCount F) ⟨initTable F, by simp [initTable, length_tuples, n]⟩ hμ_init
          have hval := congrArg Subtype.val hfix
          simpa [stepSub, hiter_sub, S_fin, finalTable, S_at] using hval
        let cellOf (u : Fin p → Fin n) : Cell :=
          S_fin[(tuples p n).idxOf (listOf u)]'(hS_fin_len.symm ▸ hidx_lt u)
        have hcell_ne : ∀ u : Fin p → Fin n, (cellOf u).Nonempty := fun u =>
          hall_ne _ (List.getElem_mem _)
        have hcell_pp : ∀ u : Fin p → Fin n, PPDefinable 𝒜 (cellRel (cellOf u)) := fun u =>
          hS_pp (iterCount F) ((tuples p n).idxOf (listOf u)) (hidx_lt u)
        have hcell_sub_init : ∀ u : Fin p → Fin n, cellOf u ⊆ initCell F' (listOf u) := fun u => by
          have hsub := hS_sub_init (iterCount F) ((tuples p n).idxOf (listOf u)) (hidx_lt u)
          simpa [cellOf, S_fin, finalTable, S_at, initTable, F', n, hget_idx u] using hsub
        have hcell_eqpat : ∀ (u : Fin p → Fin n) (t : Fin p → A),
            t ∈ cellRel (cellOf u) → ∀ i j : Fin p, u i = u j → t i = t j := fun u t ht i j hij =>
          (hmem_patMask (eqMat (listOf u)) t).mp
            (hinit_sub_pat u (hcell_sub_init u ht)) i j ((heqMat_listOf u i j).mpr hij)
        have hcell_refine : ∀ (u v : Fin p → Fin n) (t : Fin p → A),
            t ∈ cellRel (cellOf u) →
            ∀ (m : Fin k) (w₁ w₂ : Fin (m.1 + 1) → Fin p),
              (∀ i, u (w₁ i) = v (w₂ i)) →
              ∃ s ∈ cellRel (cellOf v), s ∘ w₂ = t ∘ w₁ := by
          intro u v t ht m w₁ w₂ huv
          have hmem_pair : (listOf v, cellOf v) ∈ (tuples p n).zip S_fin := by
            let j := (tuples p n).idxOf (listOf v)
            have hj : j < ((tuples p n).zip S_fin).length := by
              simp [length_tuples, hS_fin_len, j, hidx_lt v]
            have hget : ((tuples p n).zip S_fin)[j]'hj = (listOf v, cellOf v) := by
              simp [j, hget_idx v, cellOf]
            exact hget ▸ List.getElem_mem hj
          have hstep_eq : cellOf u = ((tuples p n).zip S_fin).foldl
              (fun acc vm => refineMask (crossMat (listOf u) vm.1) acc vm.2) (cellOf u) := by
            have h := congrArg (fun L : List Cell => L.getD ((tuples p n).idxOf (listOf u)) ∅)
              hS_fin_fix
            rw [List.getD_eq_getElem _ _ (by simp [refineStep, length_tuples, hS_fin_len,
                hidx_lt u]),
              List.getD_eq_getElem _ _ (hS_fin_len.symm ▸ hidx_lt u)] at h
            simpa [refineStep, hget_idx u, cellOf] using h.symm
          have ht_ref : t ∈ cellRel (refineMask (crossMat (listOf u) (listOf v))
              (cellOf u) (cellOf v)) :=
            foldl_subset_of_mem
              (fun a (x : List ℕ × Cell) => refineMask (crossMat (listOf u) x.1) a x.2)
              (fun _ _ => hrefine_sub _ _ _)
              (fun _ hab => Finset.filter_subset_filter _ hab)
              _ (cellOf u) hmem_pair (hstep_eq ▸ ht)
          exact ((hmem_refine _ _ _ t).mp ht_ref).2 m w₁ w₂ fun i =>
            (hcrossMat_listOf u v (w₁ i) (w₂ i)).mpr (huv i)
        let mkC (u : Fin p → Fin n) : LocalConstraint A (Fin n) :=
          ⟨Finset.univ.image u,
            ⟨u ⟨0, hp1⟩, Finset.mem_image_of_mem u (Finset.mem_univ _)⟩,
            { f | (fun i : Fin p => f ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩) ∈
                cellRel (cellOf u) }⟩
        let I_final : LocalInstance A (Fin n) := ⟨Finset.univ.image mkC⟩
        have hI_pp : IsPPInstanceOf 𝒜 p I_final := by
          intro c hc
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
          let sc := (mkC u).scope
          let m := sc.card
          have hm : m ≤ p := by
            calc m = (Finset.univ.image u).card := rfl
              _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
              _ = p := Fintype.card_fin p
          let eSc : Fin m ≃ sc := sc.equivFin.symm
          let ι : Fin p → Fin m := fun i =>
            eSc.symm ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩
          refine ⟨m, { g : Fin m → A | g ∘ ι ∈ cellRel (cellOf u) }, hm,
            (hcell_pp u).subst ι, eSc, eSc.bijective, fun f => ?_⟩
          simp only [Set.mem_ofPred_eq]
          have hcomp : (f ∘ eSc) ∘ ι =
              fun i : Fin p => f ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩ := by
            funext i; change f (eSc (eSc.symm _)) = _; rw [eSc.apply_symm_apply]
          rw [hcomp]; rfl
        have hI_nt : I_final.IsNonTrivial := by
          intro c hc
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨q, hq⟩ := hcell_ne u
          have ht : repOf q ∈ cellRel (cellOf u) := by
            dsimp [cellRel]; rw [horb_rep]; exact hq
          have hex : ∀ x : (mkC u).scope, ∃ i : Fin p, u i = x.1 := fun x => by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; exact ⟨i, hi⟩
          refine ⟨fun x => repOf q (hex x).choose, ?_⟩
          change (fun i : Fin p => repOf q
            (hex ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩).choose) ∈ cellRel (cellOf u)
          refine Set.mem_of_eq_of_mem (funext fun i => ?_) ht
          exact hcell_eqpat u (repOf q) ht _ i
            (hex ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩).choose_spec
        have hI_min : I_final.IsKLMinimal k ℓ := by
          constructor
          · intro m hm1 hmℓ w
            let u : Fin p → Fin n := fun i =>
              if h : i.1 < m then w ⟨i.1, h⟩ else w ⟨0, by omega⟩
            refine ⟨mkC u, Finset.mem_image_of_mem mkC (Finset.mem_univ u), fun i => ?_⟩
            have hi : u ⟨i.1, lt_of_lt_of_le i.2 (le_trans hmℓ hℓp)⟩ = w i := by
              dsimp [u]; simp [i.2]
            rw [← hi]; exact Finset.mem_image_of_mem u (Finset.mem_univ _)
          · intro m hm1 hmk w c₁ hc₁ c₂ hc₂ h₁ h₂
            obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hc₁
            obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hc₂
            have hproj_sub : ∀ (u v : Fin p → Fin n)
                (hu : ∀ i, w i ∈ (mkC u).scope) (hv : ∀ i, w i ∈ (mkC v).scope),
                (mkC u).proj w hu ⊆ (mkC v).proj w hv := by
              intro u v hu hv
              have hw1_ex : ∀ i : Fin m, ∃ j : Fin p, u j = w i := fun i => by
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hu i); exact ⟨j, hj⟩
              have hw2_ex : ∀ i : Fin m, ∃ j : Fin p, v j = w i := fun i => by
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hv i); exact ⟨j, hj⟩
              let m' : Fin k := ⟨m - 1, by omega⟩
              have hm' : m'.1 + 1 = m := by dsimp [m']; omega
              let w₁ : Fin (m'.1 + 1) → Fin p := fun i => (hw1_ex (Fin.cast hm' i)).choose
              let w₂ : Fin (m'.1 + 1) → Fin p := fun i => (hw2_ex (Fin.cast hm' i)).choose
              have huv : ∀ i, u (w₁ i) = v (w₂ i) := fun i =>
                ((hw1_ex (Fin.cast hm' i)).choose_spec).trans
                  ((hw2_ex (Fin.cast hm' i)).choose_spec).symm
              rintro a ⟨f, hf, hfa⟩
              let t : Fin p → A := fun j => f ⟨u j, Finset.mem_image_of_mem u (Finset.mem_univ j)⟩
              obtain ⟨s, hs, hst⟩ := hcell_refine u v t hf m' w₁ w₂ huv
              have hexv : ∀ x : (mkC v).scope, ∃ j : Fin p, v j = x.1 := fun x => by
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.2; exact ⟨j, hj⟩
              refine ⟨fun x => s (hexv x).choose, ?_, fun i => ?_⟩
              · change (fun j : Fin p => s
                  (hexv ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j)⟩).choose) ∈
                  cellRel (cellOf v)
                refine Set.mem_of_eq_of_mem (funext fun j => ?_) hs
                exact hcell_eqpat v s hs _ j
                  (hexv ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j)⟩).choose_spec
              · let i' : Fin (m'.1 + 1) := Fin.cast hm'.symm i
                have hi1 : u (w₁ i') = w i := (hw1_ex (Fin.cast hm' i')).choose_spec
                have hi2 : v (w₂ i') = w i := (hw2_ex (Fin.cast hm' i')).choose_spec
                have hs1 : s (hexv ⟨w i, hv i⟩).choose = s (w₂ i') :=
                  hcell_eqpat v s hs _ _ ((hexv ⟨w i, hv i⟩).choose_spec.trans hi2.symm)
                have hs2 : s (w₂ i') = t (w₁ i') := congrFun hst i'
                have hs3 : t (w₁ i') = f ⟨w i, hu i⟩ := by
                  dsimp [t]; congr 1; exact Subtype.ext hi1
                exact hs1.trans (hs2.trans (hs3.trans (hfa i)))
            exact Set.Subset.antisymm (hproj_sub u₁ u₂ h₁ h₂) (hproj_sub u₂ u₁ h₂ h₁)
        obtain ⟨sol, hsol⟩ := hwidth.2.2 n I_final hI_pp hI_nt hI_min
        refine ⟨sol, fun c hc => ?_⟩
        have hlen_c : c.scope.length = σ.arity c.rel := hF'_wf c hc
        rcases Nat.eq_zero_or_pos (σ.arity c.rel) with har0 | har_pos
        · let u : Fin p → Fin n := fun _ => ⟨0, hn_pos⟩
          have hsat_u := hsol (mkC u) (Finset.mem_image_of_mem mkC (Finset.mem_univ u))
          have hmem_init : (sol ∘ u) ∈ cellRel (initCell F' (listOf u)) :=
            hcell_sub_init u hsat_u
          have hcov : ∀ i : Fin (σ.arity c.rel), ∃ j : Fin p,
              scopeMat c.scope (listOf u) ⟨i.1, lt_of_lt_of_le i.2 (harity_le c.rel)⟩ j = true :=
            fun i => absurd i.2 (by omega)
          have hmem_c := ((hmem_apply_pos c.rel _ _ hcov (sol ∘ u)).mp
            (foldl_subset_of_mem
              (fun a (d : Constraint σ.Rel ℕ) =>
                applyConstraintMask (d.rel, scopeMat d.scope (listOf u)) a)
              (fun _ _ => happly_sub _ _) (fun _ hab => happly_mono _ hab)
              F' (patMask (eqMat (listOf u))) hc hmem_init)).2
          convert hmem_c using 1; funext i; exact absurd i.2 (by omega)
        · let u : Fin p → Fin n := fun i =>
            if h : i.1 < σ.arity c.rel then
              ⟨c.scope[i.1]'(hlen_c.symm ▸ h), hF'_vars c hc _ (List.getElem_mem _)⟩
            else
              ⟨c.scope[0]'(hlen_c.symm ▸ har_pos), hF'_vars c hc _ (List.getElem_mem _)⟩
          have hsat_u := hsol (mkC u) (Finset.mem_image_of_mem mkC (Finset.mem_univ u))
          have hmem_init : (sol ∘ u) ∈ cellRel (initCell F' (listOf u)) :=
            hcell_sub_init u hsat_u
          have hcov : ∀ i : Fin (σ.arity c.rel), ∃ j : Fin p,
              scopeMat c.scope (listOf u) ⟨i.1, lt_of_lt_of_le i.2 (harity_le c.rel)⟩ j = true := by
            intro i
            refine ⟨⟨i.1, lt_of_lt_of_le i.2 (harity_le c.rel)⟩, ?_⟩
            dsimp only [scopeMat]
            rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine ⟨hlen_c.symm ▸ i.2, ?_⟩
            rw [List.getD_eq_getElem _ _ (hlen_c.symm ▸ i.2),
              hlistOf_getD u ⟨i.1, lt_of_lt_of_le i.2 (harity_le c.rel)⟩]
            dsimp only [u]; simp only [i.2, ↓reduceDIte]
          have hmem_c := ((hmem_apply_pos c.rel _ _ hcov (sol ∘ u)).mp
            (foldl_subset_of_mem
              (fun a (d : Constraint σ.Rel ℕ) =>
                applyConstraintMask (d.rel, scopeMat d.scope (listOf u)) a)
              (fun _ _ => happly_sub _ _) (fun _ hab => happly_mono _ hab)
              F' (patMask (eqMat (listOf u))) hc hmem_init)).2
          convert hmem_c using 1
          funext i
          have hspec := (hcov i).choose_spec
          dsimp only [scopeMat] at hspec
          rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec
          have hval : c.scope[i.1]'hspec.1 = (u (hcov i).choose).1 :=
            (List.getD_eq_getElem _ _ hspec.1).symm.trans (hspec.2.trans (hlistOf_getD u _))
          exact congrArg sol (Fin.ext hval)
  · have hvalF : Cslib.Logic.PL.CSP.validArity σ.arity F = false := by
      cases h : Cslib.Logic.PL.CSP.validArity σ.arity F
      · rfl
      · exact absurd ((Cslib.Logic.PL.CSP.validArity_eq_true_iff σ.arity F).mp h) hwf
    have hdecF : decideCSP F = false := by dsimp only [decideCSP]; rw [hvalF]; rfl
    simp [TemplateCSPSAT, hwf, hdecF]

end CslibFrontier.Computability.PolyTime.CSP
