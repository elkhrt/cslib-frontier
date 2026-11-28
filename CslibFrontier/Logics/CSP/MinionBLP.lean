/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# Relational Structures, Minions, BLP Characterisation, and Tensor Powers

This module develops foundational algebraic theory for Constraint Satisfaction Problems (CSPs)
and Promise CSPs (PCSPs), together with Basic Linear Programming (BLP) relaxations, tensor powers
of relational structures, and line-digraph chromatic bounds.

## Main definitions

* `CslibFrontier.Logics.CSP.RelSignature`, `RelStructure`, `RelHom`, `RelIso`: positive-arity
  relational signatures, structures, homomorphisms, and isomorphisms.
* `CslibFrontier.Logics.CSP.RelStructure.power`, `RelStructure.tensorPower`, `IsKEnhanced`:
  Cartesian powers, $k$-th tensor powers, and $k$-enhanced relational structures.
* `CslibFrontier.Logics.CSP.Minion`, `MinionHom`, `MinionIso`, `MinionHomEquiv`: abstract minions
  (functors from finite nonempty sets to sets) and their morphisms.
* `CslibFrontier.Logics.CSP.qconvMinion`, `polMinion`, `Polymorphism.IsSymmetric`,
  `FreeStructure`: the rational stochastic simplex minion, polymorphism minions of PCSP templates,
  symmetric polymorphisms, and free structures of minions.
* `CslibFrontier.Logics.CSP.BLPSolution`, `BLPAccepts`, `BLPSolves`: the Basic Linear Programming
  relaxation for finite-domain PCSPs.
* `CslibFrontier.Logics.CSP.lineDigraph`, `cliqueStructure`: directed cliques and the
  line-digraph operator.

## Main results

* `CslibFrontier.Logics.CSP.blpAccepts_iff_hom_freeStructure`: BLP acceptance is equivalent to
  existence of a relational homomorphism into the free structure of the rational stochastic minion.
* `CslibFrontier.Logics.CSP.minionHomPolEquivFreeStructureHom`: bijection between minion
  homomorphisms into a polymorphism minion and relational homomorphisms out of the free structure.
* `CslibFrontier.Logics.CSP.hom_of_finite_substructures`: Tychonoff compactness theorem for
  relational homomorphisms into finite structures over arbitrary signatures.
* `CslibFrontier.Logics.CSP.blpSolves_iff_qconv_hom_pol_and_symmetric`: algebraic characterisation
  of BLP solvability by minion homomorphisms from the rational stochastic minion and by existence
  of symmetric polymorphisms of all positive arities.
* `CslibFrontier.Logics.CSP.polMinion_homEquiv_tensorPower` and
  `polMinion_iso_tensorPower`: homomorphic equivalence of polymorphism minions under tensor powers,
  strengthened to minion isomorphism for $k$-enhanced structures.
* `CslibFrontier.Logics.CSP.harnerEntringer_lineDigraph`: chromatic number bounds relating a
  digraph and its line digraph.
-/

public section

namespace CslibFrontier.Logics.CSP

universe u v v₁ v₂ v₃ w w₁ w₂

/-! ### Relational Signatures, Structures, and Morphisms -/

/-- A relational signature consists of a type of relation symbols with positive finite arities. -/
structure RelSignature where
  /-- Type of relation symbols. -/
  Sym : Type u
  /-- Arity of each relation symbol. -/
  ar : Sym → ℕ
  /-- Every relation symbol has positive arity. -/
  ar_pos : ∀ R : Sym, 0 < ar R

/-- A relational structure over signature `σ` on domain `α`. -/
@[ext]
structure RelStructure (σ : RelSignature.{u}) (α : Type v) where
  /-- Interpretation of each relation symbol `R` as a set of `ar R`-tuples. -/
  rel : ∀ R : σ.Sym, Set (Fin (σ.ar R) → α)

/-- A homomorphism between relational structures over the same signature. -/
@[ext]
structure RelHom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Underlying map on domains. -/
  toFun : α → β
  /-- Preservation of every relation under coordinatewise application. -/
  map_rel' : ∀ (R : σ.Sym) (x : Fin (σ.ar R) → α), x ∈ A.rel R → (toFun ∘ x) ∈ B.rel R

instance {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} :
    FunLike (RelHom A B) α β where
  coe := RelHom.toFun
  coe_injective _ _ h := RelHom.ext h

namespace RelHom

/-- Apply a relational homomorphism to a tuple in a relation. -/
theorem map_rel {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β}
    (f : RelHom A B) (R : σ.Sym) (x : Fin (σ.ar R) → α) (hx : x ∈ A.rel R) :
    (f ∘ x) ∈ B.rel R :=
  f.map_rel' R x hx

/-- Identity homomorphism on a relational structure. -/
def id {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) : RelHom A A where
  toFun x := x
  map_rel' _ _ hx := hx

@[simp]
theorem id_apply {σ : RelSignature.{u}} {α : Type v} (A : RelStructure σ α) (x : α) :
    RelHom.id A x = x := by rfl

/-- Composition of relational homomorphisms. -/
def comp {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {γ : Type v₃}
    {A : RelStructure σ α} {B : RelStructure σ β} {C : RelStructure σ γ}
    (g : RelHom B C) (f : RelHom A B) : RelHom A C where
  toFun := g ∘ f
  map_rel' R x hx := g.map_rel R (f ∘ x) (f.map_rel R x hx)

@[simp]
theorem comp_apply {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {γ : Type v₃}
    {A : RelStructure σ α} {B : RelStructure σ β} {C : RelStructure σ γ}
    (g : RelHom B C) (f : RelHom A B) (x : α) :
    (g.comp f) x = g (f x) := by rfl

end RelHom

/-- An isomorphism between relational structures over the same signature. -/
structure RelIso {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Underlying bijection between domains. -/
  toEquiv : α ≃ β
  /-- Preservation and reflection of every relation. -/
  map_rel_iff' : ∀ (R : σ.Sym) (x : Fin (σ.ar R) → α), (toEquiv ∘ x) ∈ B.rel R ↔ x ∈ A.rel R

instance {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} :
    EquivLike (RelIso A B) α β where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact Equiv.coe_fn_injective h

namespace RelIso

/-- Relation preservation equivalence for an isomorphism. -/
theorem map_rel_iff {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β}
    (e : RelIso A B) (R : σ.Sym) (x : Fin (σ.ar R) → α) :
    (e ∘ x) ∈ B.rel R ↔ x ∈ A.rel R :=
  e.map_rel_iff' R x

/-- Underlying forward homomorphism of an isomorphism. -/
def toHom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) : RelHom A B where
  toFun := e
  map_rel' R x hx := (e.map_rel_iff R x).2 hx

@[simp]
theorem toHom_apply {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) (x : α) :
    e.toHom x = e x := by rfl

/-- Inverse relational isomorphism. -/
def symm {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) : RelIso B A where
  toEquiv := e.toEquiv.symm
  map_rel_iff' R y := by
    have h := (e.map_rel_iff R (e.toEquiv.symm ∘ y)).symm
    have hcomp : (e : α → β) ∘ (e.toEquiv.symm ∘ y) = y := by
      funext i; exact e.toEquiv.apply_symm_apply (y i)
    rwa [hcomp] at h

@[simp]
theorem apply_symm_apply {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) (y : β) :
    e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} (e : RelIso A B) (x : α) :
    e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

end RelIso

/-! ### Cartesian Powers, Tensor Powers, and $k$-Enhancement -/

/-- The `I`-th Cartesian power of a relational structure. -/
@[expose]
def RelStructure.power {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (I : Type w) : RelStructure σ (I → α) where
  rel R := { M : Fin (σ.ar R) → I → α | ∀ i : I, (fun j => M j i) ∈ A.rel R }

/-- The $k$-th tensor power of a relational signature: each arity `r` is raised to `r ^ k`. -/
@[expose]
def RelSignature.tensorPower (σ : RelSignature.{u}) (k : ℕ) : RelSignature.{u} where
  Sym := σ.Sym
  ar R := (σ.ar R) ^ k
  ar_pos R := pow_pos (σ.ar_pos R) k

/-- The $k$-th tensorised tuple associated with `a : Fin r → α`. -/
@[expose]
def tensorTuple {α : Type v} {r : ℕ} (k : ℕ) (a : Fin r → α) :
    Fin (r ^ k) → (Fin k → α) :=
  fun idx j => a (finFunctionFinEquiv.symm idx j)

@[simp]
theorem tensorTuple_finFunctionFinEquiv {α : Type v} {r : ℕ} (k : ℕ)
    (a : Fin r → α) (i : Fin k → Fin r) :
    tensorTuple k a (finFunctionFinEquiv i) = a ∘ i := by
  funext j
  simp [tensorTuple]

/-- The $k$-th tensor power of a relational structure. -/
@[expose]
def RelStructure.tensorPower {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) : RelStructure (σ.tensorPower k) (Fin k → α) where
  rel R := { t | ∃ a ∈ A.rel R, tensorTuple k a = t }

/-- A structure `A` is $k$-enhanced at `R_k` if `R_k` has arity `k` and interprets as `Set.univ`. -/
def IsKEnhancedAt {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) (R_k : σ.Sym) : Prop :=
  σ.ar R_k = k ∧ A.rel R_k = Set.univ

theorem isKEnhancedAt_iff {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) (R_k : σ.Sym) :
    IsKEnhancedAt A k R_k ↔ σ.ar R_k = k ∧ A.rel R_k = Set.univ :=
  Iff.rfl

/-- A structure `A` is $k$-enhanced if it is $k$-enhanced at some relation symbol. -/
def IsKEnhanced {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) : Prop :=
  ∃ R_k : σ.Sym, IsKEnhancedAt A k R_k

theorem isKEnhanced_iff {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (k : ℕ) :
    IsKEnhanced A k ↔ ∃ R_k : σ.Sym, IsKEnhancedAt A k R_k :=
  Iff.rfl

/-- Coordinatewise lift of a homomorphism `A → B` to a homomorphism between $k$-th tensor powers. -/
def tensorLiftHom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {k : ℕ}
    {A : RelStructure σ α} {B : RelStructure σ β} (f : RelHom A B) :
    RelHom (A.tensorPower k) (B.tensorPower k) where
  toFun a := f ∘ a
  map_rel' R t ht := by
    rcases ht with ⟨a, ha, rfl⟩
    refine ⟨f ∘ a, f.map_rel R a ha, ?_⟩
    funext idx j
    rfl

@[simp]
theorem tensorLiftHom_apply {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {k : ℕ}
    {A : RelStructure σ α} {B : RelStructure σ β} (f : RelHom A B) (a : Fin k → α) :
    tensorLiftHom (k := k) f a = f ∘ a := by rfl

/-- Extract a homomorphism `A → B` from a homomorphism between $k$-th tensor powers ($k \ge 1$). -/
def tensorDropHom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {k : ℕ} (hk : 0 < k)
    {A : RelStructure σ α} {B : RelStructure σ β}
    (g : RelHom (A.tensorPower k) (B.tensorPower k)) : RelHom A B where
  toFun a := g (fun _ : Fin k => a) ⟨0, hk⟩
  map_rel' R a ha := by
    have hta : tensorTuple k a ∈ (A.tensorPower k).rel R := ⟨a, ha, rfl⟩
    rcases g.map_rel R (tensorTuple k a) hta with ⟨b, hb, hgb⟩
    have heq : (fun i : Fin (σ.ar R) => g (fun _ : Fin k => a i) ⟨0, hk⟩) = b := by
      funext i
      have hconst : tensorTuple k b (finFunctionFinEquiv (fun _ : Fin k => i)) =
          g (tensorTuple k a (finFunctionFinEquiv (fun _ : Fin k => i))) :=
        congrFun hgb (finFunctionFinEquiv (fun _ : Fin k => i))
      rw [tensorTuple_finFunctionFinEquiv, tensorTuple_finFunctionFinEquiv] at hconst
      exact (congrFun hconst ⟨0, hk⟩).symm
    change (fun i : Fin (σ.ar R) => g (fun _ : Fin k => a i) ⟨0, hk⟩) ∈ B.rel R
    rwa [heq]

@[simp]
theorem tensorDropHom_apply {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {k : ℕ}
    (hk : 0 < k) {A : RelStructure σ α} {B : RelStructure σ β}
    (g : RelHom (A.tensorPower k) (B.tensorPower k)) (a : α) :
    tensorDropHom hk g a = g (fun _ : Fin k => a) ⟨0, hk⟩ := by rfl

theorem tensorDropHom_tensorLiftHom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {k : ℕ}
    (hk : 0 < k) {A : RelStructure σ α} {B : RelStructure σ β} (f : RelHom A B) :
    tensorDropHom hk (tensorLiftHom (k := k) f) = f := by
  apply RelHom.ext; funext a; rfl

theorem tensorLiftHom_tensorDropHom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {k : ℕ}
    (hk : 0 < k) {A : RelStructure σ α} {B : RelStructure σ β} (hA : IsKEnhanced A k)
    (g : RelHom (A.tensorPower k) (B.tensorPower k)) :
    tensorLiftHom (k := k) (tensorDropHom hk g) = g := by
  rcases (isKEnhanced_iff A k).1 hA with ⟨R_k, hRk⟩
  rcases (isKEnhancedAt_iff A k R_k).1 hRk with ⟨har, huniv⟩
  let e : Fin (σ.ar R_k) ≃ Fin k := finCongr har
  apply RelHom.ext; funext a j
  have hmem : a ∘ e ∈ A.rel R_k := by rw [huniv]; trivial
  rcases g.map_rel R_k (tensorTuple k (a ∘ e)) ⟨a ∘ e, hmem, rfl⟩ with ⟨b, _, hgb⟩
  have hdiag : g (fun _ : Fin k => a j) = fun _ : Fin k => b (e.symm j) := by
    have hidx : tensorTuple k b (finFunctionFinEquiv (fun _ : Fin k => e.symm j)) =
        g (tensorTuple k (a ∘ e) (finFunctionFinEquiv (fun _ : Fin k => e.symm j))) :=
      congrFun hgb (finFunctionFinEquiv (fun _ : Fin k => e.symm j))
    rw [tensorTuple_finFunctionFinEquiv, tensorTuple_finFunctionFinEquiv] at hidx
    have hcomp : (a ∘ e) ∘ (fun _ : Fin k => e.symm j) = fun _ : Fin k => a j := by
      funext _; simp [Function.comp_apply]
    rw [hcomp] at hidx
    exact hidx.symm
  have hid : g a = b ∘ e.symm := by
    have hidx : tensorTuple k b (finFunctionFinEquiv e.symm) =
        g (tensorTuple k (a ∘ e) (finFunctionFinEquiv e.symm)) :=
      congrFun hgb (finFunctionFinEquiv e.symm)
    rw [tensorTuple_finFunctionFinEquiv, tensorTuple_finFunctionFinEquiv] at hidx
    have hcomp : (a ∘ e) ∘ e.symm = a := by funext _; simp [Function.comp_apply]
    rw [hcomp] at hidx
    exact hidx.symm
  calc
    (tensorLiftHom (k := k) (tensorDropHom hk g) a) j
        = g (fun _ : Fin k => a j) ⟨0, hk⟩ := rfl
    _ = b (e.symm j) := congrFun hdiag ⟨0, hk⟩
    _ = (g a) j := (congrFun hid j).symm

/-! ### Abstract Minions, Polymorphisms, and Free Structures -/

/-- An abstract minion: a functor from finite nonempty sets to sets. -/
structure Minion where
  /-- Type of `I`-ary elements. -/
  Obj : Type u → Type v
  /-- Empty arity types carry no elements. -/
  isEmpty_of_isEmpty : ∀ {I : Type u}, IsEmpty I → IsEmpty (Obj I)
  /-- Minor operation along a map `π : I → J` between finite types. -/
  minor : ∀ {I J : Type u} [Finite I] [Finite J], (I → J) → Obj I → Obj J
  /-- Identity law for minors. -/
  minor_id : ∀ {I : Type u} [Finite I] (m : Obj I), minor _root_.id m = m
  /-- Functoriality of minors under composition. -/
  minor_comp : ∀ {I J K : Type u} [Finite I] [Finite J] [Finite K]
    (π : I → J) (π' : J → K) (m : Obj I),
    minor π' (minor π m) = minor (π' ∘ π) m

/-- A minion homomorphism preserving arities and minors. -/
@[ext]
structure MinionHom (M : Minion.{u, v₁}) (N : Minion.{u, v₂}) where
  /-- Action on `I`-ary elements. -/
  toFun : ∀ {I : Type u} [Finite I], M.Obj I → N.Obj I
  /-- Commutation with minors. -/
  map_minor : ∀ {I J : Type u} [Finite I] [Finite J] (π : I → J) (m : M.Obj I),
    toFun (M.minor π m) = N.minor π (toFun m)

/-- Composition of minion homomorphisms. -/
def MinionHom.comp {M : Minion.{u, v₁}} {N : Minion.{u, v₂}} {P : Minion.{u, w}}
    (g : MinionHom N P) (f : MinionHom M N) : MinionHom M P where
  toFun m := g.toFun (f.toFun m)
  map_minor π m := by rw [f.map_minor, g.map_minor]

/-- An isomorphism between two minions. -/
@[ext]
structure MinionIso (M : Minion.{u, v₁}) (N : Minion.{u, v₂}) where
  /-- Forward minion homomorphism. -/
  toHom : MinionHom M N
  /-- Inverse minion homomorphism. -/
  invHom : MinionHom N M
  /-- Left inverse identity. -/
  left_inv : ∀ {I : Type u} [Finite I] (m : M.Obj I), invHom.toFun (toHom.toFun m) = m
  /-- Right inverse identity. -/
  right_inv : ∀ {I : Type u} [Finite I] (n : N.Obj I), toHom.toFun (invHom.toFun n) = n

/-- Homomorphic equivalence of two minions. -/
def MinionHomEquiv (M : Minion.{u, v₁}) (N : Minion.{u, v₂}) : Prop :=
  Nonempty (MinionHom M N) ∧ Nonempty (MinionHom N M)

theorem minionHomEquiv_iff (M : Minion.{u, v₁}) (N : Minion.{u, v₂}) :
    MinionHomEquiv M N ↔ Nonempty (MinionHom M N) ∧ Nonempty (MinionHom N M) :=
  Iff.rfl

/-- Existence of a minion homomorphism on all finite types is equivalent to a skeleton homomorphism
on finite ordinals `ULift (Fin L)` for `L > 0`. -/
theorem nonempty_minionHom_iff_fin (M : Minion.{u, v₁}) (N : Minion.{u, v₂}) :
    Nonempty (MinionHom M N) ↔
      ∃ φ : ∀ L : ℕ, 0 < L → M.Obj (ULift.{u} (Fin L)) → N.Obj (ULift.{u} (Fin L)),
        ∀ {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L')
          (π : ULift.{u} (Fin L) → ULift.{u} (Fin L')) (m : M.Obj (ULift.{u} (Fin L))),
          φ L' hL' (M.minor π m) = N.minor π (φ L hL m) := by
  classical
  constructor
  · rintro ⟨ξ⟩
    exact ⟨fun _ _ m => ξ.toFun m, fun _ _ π m => ξ.map_minor π m⟩
  · rintro ⟨φ, hφ⟩
    have hcard : ∀ (I : Type u) [Finite I], Nonempty I → 0 < Nat.card I :=
      fun I _ hI => Nat.card_pos_iff.2 ⟨hI, inferInstance⟩
    let equivFin (I : Type u) [Finite I] : I ≃ ULift.{u} (Fin (Nat.card I)) :=
      (Finite.equivFin I).trans Equiv.ulift.symm
    refine ⟨⟨fun {I} _ m => ?_, fun {I J} _ _ π m => ?_⟩⟩
    · by_cases hI : Nonempty I
      · exact N.minor (equivFin I).symm (φ (Nat.card I) (hcard I hI) (M.minor (equivFin I) m))
      · exact (M.isEmpty_of_isEmpty (not_nonempty_iff.1 hI)).elim m
    · by_cases hI : Nonempty I
      · have hJ : Nonempty J := ⟨π hI.some⟩
        simp only [dite_eq_left, hI, hJ]
        let eI := equivFin I
        let eJ := equivFin J
        let π' : ULift.{u} (Fin (Nat.card I)) → ULift.{u} (Fin (Nat.card J)) :=
          eJ ∘ π ∘ eI.symm
        have hcomp1 : eJ ∘ π = π' ∘ eI := funext fun x => by simp [π', eI, eJ]
        have hcomp2 : eJ.symm ∘ π' = π ∘ eI.symm := funext fun x => by simp [π', eI, eJ]
        rw [M.minor_comp, hcomp1, ← M.minor_comp, hφ (hcard I hI) (hcard J hJ) π',
          N.minor_comp, hcomp2, ← N.minor_comp]
      · exact (M.isEmpty_of_isEmpty (not_nonempty_iff.1 hI)).elim m

/-- The minion of rational probability distributions (standard simplices over `ℚ`). -/
@[expose]
noncomputable def qconvMinion : Minion.{u, u} where
  Obj I := Convexity.StdSimplex ℚ I
  isEmpty_of_isEmpty hI := ⟨fun q => hI.false q.nonempty.some⟩
  minor π q := q.map π
  minor_id q := q.map_id
  minor_comp π π' q := (q.map_comp π π').symm

/-- An `I`-ary polymorphism of a pair of relational structures `(A, B)` with nonempty arity `I`. -/
@[ext]
structure Polymorphism {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) (I : Type w) where
  /-- Underlying homomorphism `A^I → B`. -/
  toHom : RelHom (A.power I) B
  /-- Positive-arity witness. -/
  nonempty_arity : Nonempty I

/-- The polymorphism minion of a pair of relational structures `(A, B)`. -/
@[expose]
def polMinion {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) : Minion.{w, max w v₁ v₂} where
  Obj I := Polymorphism A B I
  isEmpty_of_isEmpty hI := ⟨fun f => hI.false f.nonempty_arity.some⟩
  minor {I J} _ _ π f :=
    { toHom :=
        { toFun := fun a => f.toHom (a ∘ π)
          map_rel' := fun R M hM =>
            f.toHom.map_rel R (fun j i => M j (π i)) (fun i => hM (π i)) }
      nonempty_arity := ⟨π f.nonempty_arity.some⟩ }
  minor_id _ := by ext a; rfl
  minor_comp _ _ _ := by ext a; rfl

/-- A polymorphism is symmetric if it is invariant under all coordinate permutations. -/
def Polymorphism.IsSymmetric {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} {I : Type w}
    (f : Polymorphism A B I) : Prop :=
  ∀ (π : Equiv.Perm I) (a : I → α), f.toHom (a ∘ π) = f.toHom a

theorem Polymorphism.isSymmetric_iff {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} {I : Type w}
    (f : Polymorphism A B I) :
    f.IsSymmetric ↔ ∀ (π : Equiv.Perm I) (a : I → α), f.toHom (a ∘ π) = f.toHom a :=
  Iff.rfl

/-- The free structure of a minion `M` generated by a finite relational structure `A`. -/
@[expose]
def FreeStructure (M : Minion.{v, w}) {σ : RelSignature.{u}} {α : Type v} [Finite α]
    (A : RelStructure σ α) : RelStructure σ (M.Obj α) where
  rel R := { t | ∃ q : M.Obj ↥(A.rel R), ∀ i : Fin (σ.ar R), t i = M.minor (fun a => a.1 i) q }

theorem mem_freeStructure_rel {M : Minion.{v, w}} {σ : RelSignature.{u}} {α : Type v} [Finite α]
    {A : RelStructure σ α} {R : σ.Sym} {t : Fin (σ.ar R) → M.Obj α} :
    t ∈ (FreeStructure M A).rel R ↔
      ∃ q : M.Obj ↥(A.rel R), ∀ i : Fin (σ.ar R), t i = M.minor (fun a => a.1 i) q :=
  Iff.rfl

/-! ### Basic Linear Programming Relaxation (BLP) -/

/-- A solution over an ordered semiring `K` to the Basic Linear Programming relaxation
of `(X, A)`. -/
@[ext]
structure BLPSolution (K : Type w) [Semiring K] [PartialOrder K]
    {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (X : RelStructure σ α) (A : RelStructure σ β) where
  /-- Vertex distribution variable `λ_x(a)` for `x ∈ X`, `a ∈ A`. -/
  lamV : α → β → K
  /-- Constraint distribution variable `λ_{R, x}(a)` for `x ∈ R^X`, `a ∈ R^A`. -/
  lamR : ∀ (R : σ.Sym) (x : Fin (σ.ar R) → α), x ∈ X.rel R →
    ∀ (a : Fin (σ.ar R) → β), a ∈ A.rel R → K
  /-- Nonnegativity of vertex variables. -/
  lamV_nonneg : ∀ x a, 0 ≤ lamV x a
  /-- Upper bound `≤ 1` on vertex variables. -/
  lamV_le_one : ∀ x a, lamV x a ≤ 1
  /-- Nonnegativity of constraint variables. -/
  lamR_nonneg : ∀ R x hx a ha, 0 ≤ lamR R x hx a ha
  /-- Upper bound `≤ 1` on constraint variables. -/
  lamR_le_one : ∀ R x hx a ha, lamR R x hx a ha ≤ 1
  /-- Normalization of each vertex distribution. -/
  sum_eq_one : ∀ x : α, ∑ᶠ a : β, lamV x a = 1
  /-- Marginal consistency between constraint and vertex distributions. -/
  marginal : ∀ (R : σ.Sym) (x : Fin (σ.ar R) → α) (hx : x ∈ X.rel R)
    (a : β) (i : Fin (σ.ar R)),
    ∑ᶠ b : { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i = a },
      lamR R x hx b.1 b.2.1 = lamV (x i) a

/-- The Basic LP relaxation accepts `(X, A)` when it admits a rational solution in `[0, 1]`. -/
def BLPAccepts {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (X : RelStructure σ α) (A : RelStructure σ β) : Prop :=
  Nonempty (BLPSolution ℚ X A)

theorem blpAccepts_iff {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (X : RelStructure σ α) (A : RelStructure σ β) :
    BLPAccepts X A ↔ Nonempty (BLPSolution ℚ X A) :=
  Iff.rfl

/-- BLP solves the promise CSP template `(A, B)` if acceptance on any finite instance implies
existence of a homomorphism to `B`. -/
def BLPSolves {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) : Prop :=
  ∀ (n : ℕ) (X : RelStructure σ (Fin n)), BLPAccepts X A → Nonempty (RelHom X B)

theorem blpSolves_iff {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) :
    BLPSolves A B ↔
      ∀ (n : ℕ) (X : RelStructure σ (Fin n)), BLPAccepts X A → Nonempty (RelHom X B) :=
  Iff.rfl

/-- Pull back a `BLPSolution` along a relational isomorphism. -/
def BLPSolution.comapEquiv {K : Type w} [Semiring K] [PartialOrder K]
    {σ : RelSignature.{u}} {α : Type v₁} {γ : Type v₂} {β : Type v₃}
    {X : RelStructure σ α} {Y : RelStructure σ γ} {A : RelStructure σ β}
    (sol : BLPSolution K Y A) (e : RelIso X Y) : BLPSolution K X A where
  lamV x a := sol.lamV (e x) a
  lamR R x hx a ha := sol.lamR R (e ∘ x) ((e.map_rel_iff R x).2 hx) a ha
  lamV_nonneg x a := sol.lamV_nonneg (e x) a
  lamV_le_one x a := sol.lamV_le_one (e x) a
  lamR_nonneg R x hx a ha := sol.lamR_nonneg R (e ∘ x) ((e.map_rel_iff R x).2 hx) a ha
  lamR_le_one R x hx a ha := sol.lamR_le_one R (e ∘ x) ((e.map_rel_iff R x).2 hx) a ha
  sum_eq_one x := sol.sum_eq_one (e x)
  marginal R x hx a i := sol.marginal R (e ∘ x) ((e.map_rel_iff R x).2 hx) a i

/-- `BLPSolves A B` applies to instances over any finite carrier type. -/
theorem BLPSolves.of_finite {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂} {γ : Type v₃}
    [Finite γ] {A : RelStructure σ α} {B : RelStructure σ β}
    (hsol : BLPSolves A B) (X : RelStructure σ γ) (hacc : BLPAccepts X A) :
    Nonempty (RelHom X B) := by
  let _ : Fintype γ := Fintype.ofFinite γ
  let n := Fintype.card γ
  let e : Fin n ≃ γ := (Fintype.equivFin γ).symm
  let X' : RelStructure σ (Fin n) := ⟨fun R => { x | (e ∘ x) ∈ X.rel R }⟩
  let iso : RelIso X' X := ⟨e, fun _ _ => Iff.rfl⟩
  rcases (blpAccepts_iff X A).1 hacc with ⟨sol⟩
  have hacc' : BLPAccepts X' A := (blpAccepts_iff X' A).2 ⟨sol.comapEquiv iso⟩
  rcases (blpSolves_iff A B).1 hsol n X' hacc' with ⟨h⟩
  exact ⟨h.comp iso.symm.toHom⟩

/-- Every relational homomorphism induces a `0`--`1` feasible BLP solution. -/
theorem blpAccepts_of_hom {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {X : RelStructure σ α} {A : RelStructure σ β}
    (h : RelHom X A) : BLPAccepts X A := by
  classical
  rw [blpAccepts_iff]
  refine ⟨{
    lamV := fun x a => if h x = a then 1 else 0
    lamR := fun R x _ a _ => if h ∘ x = a then 1 else 0
    lamV_nonneg := fun x a => by split_ifs <;> norm_num
    lamV_le_one := fun x a => by split_ifs <;> norm_num
    lamR_nonneg := fun R x _ a _ => by split_ifs <;> norm_num
    lamR_le_one := fun R x _ a _ => by split_ifs <;> norm_num
    sum_eq_one := fun x => by
      rw [finsum_eq_single _ (h x)]
      · simp
      · intro a ha; exact ite_eq_right (Ne.symm ha)
    marginal := fun R x hx a i => by
      by_cases hxa : h (x i) = a
      · rw [ite_eq_left hxa]
        let b0 : { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i = a } :=
          ⟨h ∘ x, h.map_rel R x hx, hxa⟩
        rw [finsum_eq_single _ b0]
        · simp [b0]
        · intro b hb
          have hne : h ∘ x ≠ b.1 := fun heq => hb (Subtype.ext heq.symm)
          exact ite_eq_right hne
      · rw [ite_eq_right hxa]
        have h0 : (fun b : { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i = a } =>
            if h ∘ x = b.1 then (1 : ℚ) else 0) = fun _ => 0 := by
          funext b
          have hne : h ∘ x ≠ b.1 := fun heq => hxa (by rw [← b.2.2, ← heq]; rfl)
          exact ite_eq_right hne
        rw [h0, finsum_zero] }⟩

private lemma stdSimplex_weights_le_one {ι : Type*} [Finite ι]
    (q : Convexity.StdSimplex ℚ ι) (a : ι) : q.weights a ≤ 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← q.total_of_fintype]
  exact Finset.single_le_sum (fun b _ => q.weights_nonneg b) (Finset.mem_univ a)

private lemma stdSimplex_map_weights_apply {ι κ : Type*} [Finite ι]
    (π : ι → κ) (q : Convexity.StdSimplex ℚ ι) (b : κ) :
    (q.map π).weights b = ∑ᶠ a : { a : ι // π a = b }, q.weights a.1 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by intro; simp)]
  have h1 : ∑ a : ι, (Finsupp.single (π a) (q.weights a)) b =
      ∑ a ∈ Finset.univ.filter (fun a : ι => π a = b), q.weights a := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ => Finsupp.single_apply
  rw [h1, finsum_eq_sum_of_fintype,
    Finset.sum_subtype (Finset.univ.filter (fun a : ι => π a = b))
      (p := fun a : ι => π a = b) (fun _ => by simp) (fun a => q.weights a)]

/-- For finite target structures, BLP acceptance is equivalent to existence of a relational
homomorphism into the free structure of the rational stochastic minion. -/
theorem blpAccepts_iff_hom_freeStructure {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    [Finite β] (X : RelStructure σ α) (A : RelStructure σ β) :
    BLPAccepts X A ↔ Nonempty (RelHom X (FreeStructure qconvMinion A)) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  have heqv : ∀ {ι : Type v₂} [Finite ι] (f : ι → ℚ) (a : ι),
      (Finsupp.equivFunOnFinite.symm f) a = f a := fun f a =>
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) a
  rw [blpAccepts_iff]
  constructor
  · rintro ⟨sol⟩
    let fFun : α → qconvMinion.Obj β := fun x =>
      { weights := Finsupp.equivFunOnFinite.symm (sol.lamV x)
        nonneg := fun a => by change (0 : ℚ) ≤ _; rw [heqv]; exact sol.lamV_nonneg x a
        total := by
          rw [Finsupp.sum_fintype _ _ (by intro; simp)]
          simp_rw [heqv]
          rw [← finsum_eq_sum_of_fintype]
          exact sol.sum_eq_one x }
    refine ⟨⟨fFun, fun R x hx => ?_⟩⟩
    rw [mem_freeStructure_rel]
    let _ : Fintype ↥(A.rel R) := Fintype.ofFinite ↥(A.rel R)
    let i0 : Fin (σ.ar R) := ⟨0, σ.ar_pos R⟩
    let q : Convexity.StdSimplex ℚ ↥(A.rel R) :=
      { weights := Finsupp.equivFunOnFinite.symm fun b => sol.lamR R x hx b.1 b.2
        nonneg := fun b => by change (0 : ℚ) ≤ _; rw [heqv]; exact sol.lamR_nonneg R x hx b.1 b.2
        total := by
          rw [Finsupp.sum_fintype _ _ (by intro; simp)]
          simp_rw [heqv]
          have hpart : ∑ b : ↥(A.rel R), sol.lamR R x hx b.1 b.2 =
              ∑ a : β, ∑ b ∈ Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i0 = a),
                sol.lamR R x hx b.1 b.2 :=
            (Finset.sum_fiberwise_of_maps_to (g := fun b : ↥(A.rel R) => b.1 i0)
              (fun _ _ => Finset.mem_univ _) (fun b => sol.lamR R x hx b.1 b.2)).symm
          rw [hpart]
          have hfib : ∀ a : β,
              ∑ b ∈ Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i0 = a),
                sol.lamR R x hx b.1 b.2 = sol.lamV (x i0) a := fun a => by
            let eF : { b : ↥(A.rel R) // b.1 i0 = a } ≃
                { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i0 = a } :=
              { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
                invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [Finset.sum_subtype (Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i0 = a))
              (p := fun b : ↥(A.rel R) => b.1 i0 = a) (fun _ => by simp)
              (fun b : ↥(A.rel R) => sol.lamR R x hx b.1 b.2)]
            rw [Fintype.sum_equiv eF
                (fun b : { b : ↥(A.rel R) // b.1 i0 = a } => sol.lamR R x hx b.1.1 b.1.2)
                (fun b => sol.lamR R x hx b.1 b.2.1) (fun _ => rfl),
              ← finsum_eq_sum_of_fintype]
            exact sol.marginal R x hx a i0
          simp_rw [hfib]
          rw [← finsum_eq_sum_of_fintype]
          exact sol.sum_eq_one (x i0) }
    refine ⟨q, fun i => ?_⟩
    apply Convexity.StdSimplex.ext; apply Finsupp.ext; intro a
    change (fFun (x i) : Convexity.StdSimplex ℚ β).weights a =
      (q.map (fun b : ↥(A.rel R) => b.1 i)).weights a
    rw [stdSimplex_map_weights_apply]
    change (Finsupp.equivFunOnFinite.symm (sol.lamV (x i))) a =
      ∑ᶠ b : { b : ↥(A.rel R) // b.1 i = a },
        (Finsupp.equivFunOnFinite.symm fun c : ↥(A.rel R) => sol.lamR R x hx c.1 c.2) b.1
    rw [heqv]
    have hfun : (fun b : { b : ↥(A.rel R) // b.1 i = a } =>
        (Finsupp.equivFunOnFinite.symm fun c : ↥(A.rel R) => sol.lamR R x hx c.1 c.2) b.1) =
        fun b => sol.lamR R x hx b.1.1 b.1.2 := funext fun b => heqv _ b.1
    rw [hfun]
    let eF : { b : ↥(A.rel R) // b.1 i = a } ≃
        { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i = a } :=
      { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
        invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hstep := finsum_comp_equiv eF
      (f := fun b : { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i = a } =>
        sol.lamR R x hx b.1 b.2.1)
    exact (sol.marginal R x hx a i).symm.trans hstep.symm
  · rintro ⟨f⟩
    have hq_ex : ∀ (R : σ.Sym) (x : Fin (σ.ar R) → α), x ∈ X.rel R →
        ∃ q : Convexity.StdSimplex ℚ ↥(A.rel R),
          ∀ i : Fin (σ.ar R), f (x i) = q.map (fun b : ↥(A.rel R) => b.1 i) :=
      fun R x hx => (mem_freeStructure_rel.1 (f.map_rel R x hx))
    refine ⟨{
      lamV := fun x a => (f x : Convexity.StdSimplex ℚ β).weights a
      lamR := fun R x hx a ha => (hq_ex R x hx).choose.weights ⟨a, ha⟩
      lamV_nonneg := fun x a => (f x : Convexity.StdSimplex ℚ β).weights_nonneg a
      lamV_le_one := fun x a => stdSimplex_weights_le_one (f x) a
      lamR_nonneg := fun R x hx a ha => (hq_ex R x hx).choose.weights_nonneg ⟨a, ha⟩
      lamR_le_one := fun R x hx a ha => stdSimplex_weights_le_one (hq_ex R x hx).choose ⟨a, ha⟩
      sum_eq_one := fun x => by
        rw [finsum_eq_sum_of_fintype]
        exact (f x : Convexity.StdSimplex ℚ β).total_of_fintype
      marginal := fun R x hx a i => by
        have hi := (hq_ex R x hx).choose_spec i
        have hw : (f (x i) : Convexity.StdSimplex ℚ β).weights a =
            ((hq_ex R x hx).choose.map (fun b : ↥(A.rel R) => b.1 i)).weights a :=
          congrArg (fun u : Convexity.StdSimplex ℚ β => u.weights a) hi
        rw [hw, stdSimplex_map_weights_apply]
        let eF : { b : Fin (σ.ar R) → β // b ∈ A.rel R ∧ b i = a } ≃
            { b : ↥(A.rel R) // b.1 i = a } :=
          { toFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
            invFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact finsum_comp_equiv eF
          (f := fun b : { b : ↥(A.rel R) // b.1 i = a } => (hq_ex R x hx).choose.weights b.1) }⟩

/-! ### Free Structure Adjunction and Algebraic BLP Characterisation -/

/-- Adjunction bijection between minion homomorphisms `M → Pol(A, B)` and relational
homomorphisms `FreeStructure M A → B`. -/
def minionHomPolEquivFreeStructureHom (M : Minion.{v₁, w}) {σ : RelSignature.{u}}
    {α : Type v₁} {β : Type v₂} [Finite α]
    (A : RelStructure σ α) (B : RelStructure σ β) :
    MinionHom M (polMinion.{u, v₁, v₂, v₁} A B) ≃ RelHom (FreeStructure M A) B where
  toFun ξ :=
    { toFun := fun m => (ξ.toFun m).toHom id
      map_rel' := fun R t ht => by
        rcases mem_freeStructure_rel.1 ht with ⟨q, hq⟩
        have hM : (fun i (a : ↥(A.rel R)) => a.1 i) ∈ (A.power ↥(A.rel R)).rel R :=
          fun a => a.2
        have hpres := (ξ.toFun q).toHom.map_rel R (fun i a => a.1 i) hM
        have heq : (fun i => (ξ.toFun (t i)).toHom id) =
            fun i => (ξ.toFun q).toHom (fun a : ↥(A.rel R) => a.1 i) := by
          funext i
          rw [hq i, ξ.map_minor]
          rfl
        change (fun i => (ξ.toFun (t i)).toHom id) ∈ B.rel R
        rw [heq]
        exact hpres }
  invFun h :=
    { toFun := fun {I} _ m =>
        { toHom :=
            { toFun := fun a => h (M.minor a m)
              map_rel' := fun R M_mat hM => by
                have hfree : (fun i => M.minor (M_mat i) m) ∈ (FreeStructure M A).rel R := by
                  rw [mem_freeStructure_rel]
                  let g : I → ↥(A.rel R) := fun idx => ⟨fun i => M_mat i idx, hM idx⟩
                  refine ⟨M.minor g m, fun i => ?_⟩
                  rw [M.minor_comp]
                  rfl
                exact h.map_rel R (fun i => M.minor (M_mat i) m) hfree }
          nonempty_arity := by
            by_contra hempty
            exact (M.isEmpty_of_isEmpty (not_nonempty_iff.1 hempty)).elim m }
      map_minor := fun {I J} _ _ π m => by
        apply Polymorphism.ext; apply RelHom.ext; funext a
        change h (M.minor a (M.minor π m)) = h (M.minor (a ∘ π) m)
        rw [M.minor_comp] }
  left_inv ξ := by
    apply MinionHom.ext
    funext I _ m
    apply Polymorphism.ext; apply RelHom.ext; funext a
    change (ξ.toFun (M.minor a m)).toHom id = (ξ.toFun m).toHom a
    rw [ξ.map_minor]
    rfl
  right_inv h := by
    apply RelHom.ext; funext m
    change h (M.minor id m) = h m
    rw [M.minor_id]

theorem minionHom_pol_iff_freeStructure_hom (M : Minion.{v₁, w}) {σ : RelSignature.{u}}
    {α : Type v₁} {β : Type v₂} [Finite α]
    (A : RelStructure σ α) (B : RelStructure σ β) :
    Nonempty (MinionHom M (polMinion.{u, v₁, v₂, v₁} A B)) ↔
      Nonempty (RelHom (FreeStructure M A) B) :=
  (minionHomPolEquivFreeStructureHom M A B).nonempty_congr

private theorem nonempty_minionHom_qconv_pol_ulift {σ : RelSignature.{u}}
    {α : Type v₁} {β : Type v₂} (A : RelStructure σ α) (B : RelStructure σ β)
    (h : Nonempty (MinionHom qconvMinion.{w₁} (polMinion.{u, v₁, v₂, w₁} A B))) :
    Nonempty (MinionHom qconvMinion.{w₂} (polMinion.{u, v₁, v₂, w₂} A B)) := by
  rcases (nonempty_minionHom_iff_fin qconvMinion.{w₁}
      (polMinion.{u, v₁, v₂, w₁} A B)).1 h with ⟨φ, hφ⟩
  apply (nonempty_minionHom_iff_fin qconvMinion.{w₂} (polMinion.{u, v₁, v₂, w₂} A B)).2
  let liftE (L : ℕ) : ULift.{w₂} (Fin L) ≃ ULift.{w₁} (Fin L) :=
    Equiv.ulift.trans Equiv.ulift.symm
  refine ⟨fun L hL q =>
    let f := φ L hL (q.map (liftE L))
    { toHom :=
        { toFun := fun a => f.toHom (a ∘ (liftE L).symm)
          map_rel' := fun R M hM => f.toHom.map_rel R (fun i j => M i ((liftE L).symm j))
            (fun j => hM ((liftE L).symm j)) }
      nonempty_arity := ⟨ULift.up ⟨0, hL⟩⟩ },
    fun {L L'} hL hL' π q => ?_⟩
  apply Polymorphism.ext; apply RelHom.ext; funext a
  let q0 : Convexity.StdSimplex ℚ (ULift.{w₂} (Fin L)) := q
  let q1 : Convexity.StdSimplex ℚ (ULift.{w₁} (Fin L)) := q0.map (liftE L)
  let π' : ULift.{w₁} (Fin L) → ULift.{w₁} (Fin L') := (liftE L') ∘ π ∘ (liftE L).symm
  have hq_eq : (q0.map π).map (liftE L') = q1.map π' := by
    dsimp only [q1]
    rw [← Convexity.StdSimplex.map_comp, ← Convexity.StdSimplex.map_comp]
    have hfun : (liftE L') ∘ π = π' ∘ liftE L := funext fun x => by simp [π', liftE]
    rw [hfun]
  have hstep : φ L' hL' (q1.map π') = (polMinion A B).minor π' (φ L hL q1) := hφ hL hL' π' q1
  have hval := congrArg
    (fun p : Polymorphism A B (ULift.{w₁} (Fin L')) => p.toHom (a ∘ (liftE L').symm)) hstep
  change (φ L' hL' ((q0.map π).map (liftE L'))).toHom (a ∘ (liftE L').symm) =
    (φ L hL q1).toHom ((a ∘ π) ∘ (liftE L).symm)
  rw [hq_eq, hval]
  change (φ L hL q1).toHom ((a ∘ (liftE L').symm) ∘ π') =
    (φ L hL q1).toHom ((a ∘ π) ∘ (liftE L).symm)
  congr 1

/-- Existence of a minion homomorphism from the rational stochastic minion into `polMinion A B`
is independent of the arity universe. -/
theorem nonempty_minionHom_qconv_pol_iff_ulift {σ : RelSignature.{u}}
    {α : Type v₁} {β : Type v₂} (A : RelStructure σ α) (B : RelStructure σ β) :
    Nonempty (MinionHom qconvMinion.{w₁} (polMinion.{u, v₁, v₂, w₁} A B)) ↔
      Nonempty (MinionHom qconvMinion.{w₂} (polMinion.{u, v₁, v₂, w₂} A B)) :=
  ⟨nonempty_minionHom_qconv_pol_ulift.{u, v₁, v₂, w₁, w₂} A B,
   nonempty_minionHom_qconv_pol_ulift.{u, v₁, v₂, w₂, w₁} A B⟩

/-- Compactness theorem for relational homomorphisms into finite structures. -/
theorem hom_of_finite_substructures {σ : RelSignature.{u}} {γ : Type v₁} {β : Type v₂}
    [Finite β] (X : RelStructure σ γ) (B : RelStructure σ β)
    (hfin : ∀ (S : Finset γ) (F : Finset σ.Sym),
      ∃ f : γ → β, ∀ R ∈ F, ∀ x : Fin (σ.ar R) → γ,
        x ∈ X.rel R → (∀ i, x i ∈ S) → (f ∘ x) ∈ B.rel R) :
    Nonempty (RelHom X B) := by
  classical
  let _ : TopologicalSpace β := ⊥
  have hdisc : DiscreteTopology β := ⟨rfl⟩
  have hcomp_β : CompactSpace β :=
    isCompact_univ_iff.1 (Set.Finite.isCompact (Set.toFinite (Set.univ : Set β)))
  have hcomp_univ : IsCompact (Set.univ : Set (γ → β)) := by
    have h := isCompact_univ_pi (X := fun _ : γ => β) (s := fun _ => Set.univ)
      (fun _ => isCompact_univ)
    have hEq : Set.pi Set.univ (fun _ : γ => (Set.univ : Set β)) = Set.univ := by
      ext _; simp
    rwa [hEq] at h
  let C : Finset γ × Finset σ.Sym → Set (γ → β) := fun p =>
    { f | ∀ R ∈ p.2, ∀ x : Fin (σ.ar R) → γ,
      x ∈ X.rel R → (∀ i, x i ∈ p.1) → (f ∘ x) ∈ B.rel R }
  have hclosed_atom : ∀ (R : σ.Sym) (x : Fin (σ.ar R) → γ),
      IsClosed { f : γ → β | (f ∘ x) ∈ B.rel R } := fun R x => by
    let Bfin : Finset (Fin (σ.ar R) → β) := (Set.toFinite (B.rel R)).toFinset
    have hset : { f : γ → β | (f ∘ x) ∈ B.rel R } =
        ⋃ a ∈ Bfin, ⋂ i : Fin (σ.ar R), (fun f : γ → β => f (x i)) ⁻¹' {a i} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, Bfin, Set.Finite.mem_toFinset]
      constructor
      · intro hf; exact ⟨f ∘ x, hf, fun _ => rfl⟩
      · rintro ⟨a, ha, hfa⟩; have heq : f ∘ x = a := funext hfa; rwa [heq]
    rw [hset]
    have hclosed_biUnion : ∀ (s : Finset (Fin (σ.ar R) → β))
        (g : (Fin (σ.ar R) → β) → Set (γ → β)),
        (∀ a ∈ s, IsClosed (g a)) → IsClosed (⋃ a ∈ s, g a) := by
      intro s g hg
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert]
        exact (hg a (Finset.mem_insert_self a s)).union
          (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
    refine hclosed_biUnion Bfin _ fun a _ => isClosed_iInter fun i => ?_
    exact (isClosed_discrete ({a i} : Set β)).preimage (continuous_apply (x i))
  have hclosed : ∀ p : Finset γ × Finset σ.Sym, IsClosed (C p) := fun p => by
    have hEq : C p = ⋂ (R : σ.Sym) (_ : R ∈ p.2) (x : Fin (σ.ar R) → γ)
        (_ : x ∈ X.rel R) (_ : ∀ i, x i ∈ p.1), { f : γ → β | (f ∘ x) ∈ B.rel R } := by
      ext f; simp [C]
    rw [hEq]
    exact isClosed_iInter fun R => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => hclosed_atom R x
  have hcomp : ∀ p : Finset γ × Finset σ.Sym, IsCompact (C p) := fun p =>
    hcomp_univ.of_isClosed_subset (hclosed p) (Set.subset_univ _)
  have hdir : Directed (· ⊇ ·) C := fun p q => by
    refine ⟨(p.1 ∪ q.1, p.2 ∪ q.2), ?_, ?_⟩
    · intro f hf R hR x hx hxS
      exact hf R (Finset.mem_union_left _ hR) x hx fun i => Finset.mem_union_left _ (hxS i)
    · intro f hf R hR x hx hxS
      exact hf R (Finset.mem_union_right _ hR) x hx fun i => Finset.mem_union_right _ (hxS i)
  have hne : ∀ p : Finset γ × Finset σ.Sym, (C p).Nonempty := fun p => hfin p.1 p.2
  rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (hι := ⟨(∅, ∅)⟩) C hdir hne hcomp hclosed with ⟨f, hf⟩
  refine ⟨⟨f, fun R x hx => ?_⟩⟩
  have hfp := Set.mem_iInter.1 hf (Finset.image x Finset.univ, {R})
  exact hfp R (Finset.mem_singleton_self R) x hx fun i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

private lemma exists_tuple_with_counts {γ : Type v} [Fintype γ] [DecidableEq γ]
    {D : ℕ} (c : γ → ℕ) (hsum : ∑ y : γ, c y = D) :
    ∃ v : Fin D → γ, ∀ y : γ, (Finset.univ.filter fun d : Fin D => v d = y).card = c y := by
  have hcard : Fintype.card (Σ y : γ, Fin (c y)) = D := by
    rw [Fintype.card_sigma]; simpa using hsum
  let e : Fin D ≃ Σ y : γ, Fin (c y) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun d => (e d).1, fun y => ?_⟩
  let e1 : { d : Fin D // (e d).1 = y } ≃ { p : Σ y' : γ, Fin (c y') // p.1 = y } :=
    { toFun := fun d => ⟨e d.1, d.2⟩
      invFun := fun p => ⟨e.symm p.1, by simp [p.2]⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.1)
      right_inv := fun p => Subtype.ext (e.apply_symm_apply p.1) }
  let e2 : { p : Σ y' : γ, Fin (c y') // p.1 = y } ≃ Fin (c y) :=
    { toFun := fun ⟨⟨_, r⟩, h⟩ => h ▸ r
      invFun := fun r => ⟨⟨y, r⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr (e1.trans e2), Fintype.card_fin]

private lemma exists_perm_of_fiber_card_eq {γ : Type v} [DecidableEq γ] {D : ℕ}
    (u v : Fin D → γ)
    (h : ∀ y : γ, (Finset.univ.filter fun d : Fin D => u d = y).card =
      (Finset.univ.filter fun d : Fin D => v d = y).card) :
    ∃ π : Equiv.Perm (Fin D), u ∘ π = v := by
  classical
  have hcard : ∀ y : γ, Fintype.card { d : Fin D // v d = y } =
      Fintype.card { d : Fin D // u d = y } := fun y => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h y).symm
  let e (y : γ) : { d : Fin D // v d = y } ≃ { d : Fin D // u d = y } :=
    Fintype.equivOfCardEq (hcard y)
  let π : Equiv.Perm (Fin D) :=
    { toFun := fun d => (e (v d) ⟨d, rfl⟩).1
      invFun := fun d => ((e (u d)).symm ⟨d, rfl⟩).1
      left_inv := fun d => by
        let d' := e (v d) ⟨d, rfl⟩
        have hu : u d'.1 = v d := d'.2
        change ((e (u d'.1)).symm ⟨d'.1, rfl⟩).1 = d
        have hstep : ∀ (y : γ) (hy : y = v d),
            ((e y).symm ⟨d'.1, hy.symm ▸ d'.2⟩).1 = d := by
          rintro _ rfl
          exact congrArg Subtype.val ((e (v d)).symm_apply_apply ⟨d, rfl⟩)
        exact hstep (u d'.1) hu
      right_inv := fun d => by
        let d' := (e (u d)).symm ⟨d, rfl⟩
        have hv : v d'.1 = u d := d'.2
        change (e (v d'.1) ⟨d'.1, rfl⟩).1 = d
        have hstep : ∀ (y : γ) (hy : y = u d),
            (e y ⟨d'.1, hy.symm ▸ d'.2⟩).1 = d := by
          rintro _ rfl
          exact congrArg Subtype.val ((e (u d)).apply_symm_apply ⟨d, rfl⟩)
        exact hstep (v d'.1) hv }
  refine ⟨π, funext fun d => (e (v d) ⟨d, rfl⟩).2⟩

private lemma rat_mul_nat_eq_cast {D : ℕ} {q : ℚ} (hq : 0 ≤ q) (hdvd : q.den ∣ D) :
    (((D / q.den) * q.num.toNat : ℕ) : ℚ) = (D : ℚ) * q := by
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  apply mul_right_cancel₀ hden_ne
  have hdiv : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  have hqden : q * (q.den : ℚ) = (q.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den q]
    exact div_mul_cancel₀ _ hden_ne
  calc
    (((D / q.den) * q.num.toNat : ℕ) : ℚ) * (q.den : ℚ)
        = ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) * ((q.num.toNat : ℕ) : ℚ) := by
            rw [Nat.cast_mul]; ring
    _ = (D : ℚ) * (q.num : ℚ) := by rw [hdiv, hnum]
    _ = (D : ℚ) * (q * (q.den : ℚ)) := by rw [hqden]
    _ = (D : ℚ) * q * (q.den : ℚ) := by ring

private lemma finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ s, 0 < f x) :
    0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Algebraic characterisation of Basic LP solvability for finite relational structures:
BLP solves `(A, B)` iff `qconvMinion → polMinion A B` iff `polMinion A B` contains symmetric
polymorphisms of every positive arity. -/
theorem blpSolves_iff_qconv_hom_pol_and_symmetric {σ : RelSignature.{u}}
    {α : Type v₁} {β : Type v₂} [Finite α] [Finite β]
    (A : RelStructure σ α) (B : RelStructure σ β) :
    (BLPSolves A B ↔
        Nonempty (MinionHom qconvMinion.{w} (polMinion.{u, v₁, v₂, w} A B))) ∧
      (Nonempty (MinionHom qconvMinion.{w} (polMinion.{u, v₁, v₂, w} A B)) ↔
        ∀ L : ℕ, 0 < L → ∃ f : Polymorphism A B (Fin L), f.IsSymmetric) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [nonempty_minionHom_qconv_pol_iff_ulift.{u, v₁, v₂, w, v₁} A B]
  have h21 : Nonempty (MinionHom qconvMinion.{v₁} (polMinion.{u, v₁, v₂, v₁} A B)) →
      BLPSolves A B := by
    intro hξ
    rcases (minionHom_pol_iff_freeStructure_hom qconvMinion.{v₁} A B).1 hξ with ⟨hFB⟩
    rw [blpSolves_iff]
    intro n X hacc
    rcases (blpAccepts_iff_hom_freeStructure X A).1 hacc with ⟨hXF⟩
    exact ⟨hFB.comp hXF⟩
  have h12 : BLPSolves A B →
      Nonempty (MinionHom qconvMinion.{v₁} (polMinion.{u, v₁, v₂, v₁} A B)) := by
    intro hsol
    rw [minionHom_pol_iff_freeStructure_hom]
    by_cases hα : Nonempty α
    · let X1 : RelStructure σ (Fin 1) := ⟨fun _ => ∅⟩
      have hblp1 : BLPAccepts X1 A := by
        rw [blpAccepts_iff_hom_freeStructure]
        exact ⟨⟨fun _ => Convexity.StdSimplex.single hα.some, fun _ _ hx => False.elim hx⟩⟩
      rcases ((blpSolves_iff A B).1 hsol 1 X1 hblp1) with ⟨h1⟩
      let b0 : β := h1 0
      refine hom_of_finite_substructures (FreeStructure qconvMinion.{v₁} A) B fun S F => ?_
      let XSF : RelStructure σ ↥S :=
        ⟨fun R => if R ∈ F then
          { x : Fin (σ.ar R) → ↥S | (Subtype.val ∘ x) ∈ (FreeStructure qconvMinion.{v₁} A).rel R }
        else ∅⟩
      have hhomF : RelHom XSF (FreeStructure qconvMinion.{v₁} A) :=
        ⟨Subtype.val, fun R x hx => by
          by_cases hR : R ∈ F
          · simpa [XSF, hR] using hx
          · simp [XSF, hR] at hx⟩
      have haccSF : BLPAccepts XSF A := (blpAccepts_iff_hom_freeStructure XSF A).2 ⟨hhomF⟩
      rcases hsol.of_finite XSF haccSF with ⟨g⟩
      refine ⟨fun m => if hm : m ∈ S then g ⟨m, hm⟩ else b0, fun R hR x hx hxS => ?_⟩
      let xS : Fin (σ.ar R) → ↥S := fun i => ⟨x i, hxS i⟩
      have hxSF : xS ∈ XSF.rel R := by dsimp only [XSF]; rw [ite_eq_left hR]; exact hx
      have hgx := g.map_rel R xS hxSF
      have heq : (fun m => if hm : m ∈ S then g ⟨m, hm⟩ else b0) ∘ x = g ∘ xS := by
        funext i
        change (if hm : x i ∈ S then g ⟨x i, hm⟩ else b0) = g ⟨x i, hxS i⟩
        rw [dite_eq_left (hxS i)]
      rwa [heq]
    · have hempty : IsEmpty (qconvMinion.{v₁}.Obj α) :=
        qconvMinion.{v₁}.isEmpty_of_isEmpty (not_nonempty_iff.1 hα)
      exact ⟨⟨fun m => hempty.elim m, fun R x _ => hempty.elim (x ⟨0, σ.ar_pos R⟩)⟩⟩
  have h23 : Nonempty (MinionHom qconvMinion.{v₁} (polMinion.{u, v₁, v₂, v₁} A B)) →
      ∀ L : ℕ, 0 < L → ∃ f : Polymorphism A B (Fin L), f.IsSymmetric := by
    intro hξ L hL
    rcases (nonempty_minionHom_qconv_pol_iff_ulift.{u, v₁, v₂, v₁, 0} A B).1 hξ with ⟨ξ⟩
    have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
    have heqv0 : ∀ (g : Fin L → ℚ) (i : Fin L),
        (Finsupp.equivFunOnFinite.symm g) i = g i := fun g i =>
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply g) i
    let uL : Convexity.StdSimplex ℚ (Fin L) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin L => 1 / (L : ℚ)
        nonneg := fun i => by
          change (0 : ℚ) ≤ _; rw [heqv0]; exact div_nonneg zero_le_one (le_of_lt hL_pos)
        total := by
          rw [Finsupp.sum_fintype _ _ (by intro; simp)]
          simp_rw [heqv0]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_one_div_cancel (ne_of_gt hL_pos) }
    refine ⟨ξ.toFun uL, (Polymorphism.isSymmetric_iff _).2 fun π a => ?_⟩
    have hfix : qconvMinion.{0}.minor (π : Fin L → Fin L) uL = uL := by
      apply Convexity.StdSimplex.ext; apply Finsupp.ext; intro j
      change (uL.map (π : Fin L → Fin L)).weights j = uL.weights j
      rw [stdSimplex_map_weights_apply, finsum_eq_sum_of_fintype]
      let e1 : { i : Fin L // π i = j } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨π.symm j, π.apply_symm_apply j⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (by dsimp only; rw [← hi, π.symm_apply_apply])
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e1 (fun i : { i : Fin L // π i = j } => uL.weights i.1)
          (fun _ : Unit => uL.weights (π.symm j))
          (fun ⟨i, hi⟩ => by dsimp only; congr 1; rw [← hi, π.symm_apply_apply]),
        Fintype.sum_unique]
      change (Finsupp.equivFunOnFinite.symm fun _ : Fin L => 1 / (L : ℚ)) (π.symm j) =
        (Finsupp.equivFunOnFinite.symm fun _ : Fin L => 1 / (L : ℚ)) j
      rw [heqv0, heqv0]
    have hmin := ξ.map_minor (π : Fin L → Fin L) uL
    rw [hfix] at hmin
    exact congrArg (fun p : Polymorphism A B (Fin L) => p.toHom a) hmin.symm
  have h32 : (∀ L : ℕ, 0 < L → ∃ f : Polymorphism A B (Fin L), f.IsSymmetric) →
      Nonempty (MinionHom qconvMinion.{v₁} (polMinion.{u, v₁, v₂, v₁} A B)) := by
    intro hsym
    rw [minionHom_pol_iff_freeStructure_hom]
    by_cases hα : Nonempty α
    · rcases hsym 1 Nat.one_pos with ⟨f1, _⟩
      let b0 : β := f1.toHom (fun _ => hα.some)
      refine hom_of_finite_substructures (FreeStructure qconvMinion.{v₁} A) B fun S F => ?_
      let D1 : ℕ := ∏ m ∈ S, ∏ a : α, (m.weights a).den
      let termRel : (R : σ.Sym) → (Fin (σ.ar R) → ↥S) → ℕ := fun R t =>
        if h : (Subtype.val ∘ t) ∈ (FreeStructure qconvMinion.{v₁} A).rel R then
          ∏ b : ↥(A.rel R), ((mem_freeStructure_rel.1 h).choose.weights b).den
        else 1
      let D2 : ℕ := ∏ R ∈ F, ∏ t : Fin (σ.ar R) → ↥S, termRel R t
      let D : ℕ := D1 * D2
      have hD1_pos : 0 < D1 :=
        finset_prod_pos S _ fun _ _ => finset_prod_pos Finset.univ _ fun _ _ => Rat.den_pos _
      have hD2_pos : 0 < D2 := by
        refine finset_prod_pos F _ fun R _ => finset_prod_pos Finset.univ _ fun t _ => ?_
        dsimp only [termRel]
        split_ifs
        · exact finset_prod_pos Finset.univ _ fun _ _ => Rat.den_pos _
        · exact Nat.one_pos
      have hD_pos : 0 < D := Nat.mul_pos hD1_pos hD2_pos
      have hdvd_S : ∀ m ∈ S, ∀ a : α, (m.weights a).den ∣ D := fun m hm a => by
        have h1 : (m.weights a).den ∣ ∏ a' : α, (m.weights a').den :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
        have h2 : (∏ a' : α, (m.weights a').den) ∣ D1 := Finset.dvd_prod_of_mem _ hm
        exact dvd_trans (dvd_trans h1 h2) (dvd_mul_right D1 D2)
      have hv_ex : ∀ m : ↥S, ∃ v : Fin D → α,
          ∀ a : α, (Finset.univ.filter fun d : Fin D => v d = a).card =
            (D / (m.1.weights a).den) * (m.1.weights a).num.toNat := fun m => by
        refine exists_tuple_with_counts
          (fun a : α => (D / (m.1.weights a).den) * (m.1.weights a).num.toNat) ?_
        have hq : ((∑ a : α, (D / (m.1.weights a).den) * (m.1.weights a).num.toNat : ℕ) : ℚ) =
            (D : ℚ) := by
          rw [Nat.cast_sum]
          have hterm : ∀ a : α,
              (((D / (m.1.weights a).den) * (m.1.weights a).num.toNat : ℕ) : ℚ) =
                (D : ℚ) * m.1.weights a := fun a =>
            rat_mul_nat_eq_cast (m.1.weights_nonneg a) (hdvd_S m.1 m.2 a)
          simp_rw [hterm, ← Finset.mul_sum, m.1.total_of_fintype, mul_one]
        exact_mod_cast hq
      rcases hsym D hD_pos with ⟨fD, hfD_sym⟩
      let hFun : qconvMinion.{v₁}.Obj α → β := fun m =>
        if hm : m ∈ S then fD.toHom (hv_ex ⟨m, hm⟩).choose else b0
      refine ⟨hFun, fun R hR x hx hxS => ?_⟩
      let t : Fin (σ.ar R) → ↥S := fun i => ⟨x i, hxS i⟩
      have ht_rel : (Subtype.val ∘ t) ∈ (FreeStructure qconvMinion.{v₁} A).rel R := hx
      let q : Convexity.StdSimplex ℚ ↥(A.rel R) := (mem_freeStructure_rel.1 ht_rel).choose
      have hq_spec : ∀ i : Fin (σ.ar R), x i = q.map (fun b : ↥(A.rel R) => b.1 i) :=
        (mem_freeStructure_rel.1 ht_rel).choose_spec
      have hdvd_q : ∀ b : ↥(A.rel R), (q.weights b).den ∣ D := fun b => by
        have h1 : (q.weights b).den ∣ ∏ b' : ↥(A.rel R), (q.weights b').den :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
        have h2 : (∏ b' : ↥(A.rel R), (q.weights b').den) = termRel R t := by
          dsimp only [termRel]; rw [dite_eq_left ht_rel]
        have h3 : termRel R t ∣ ∏ t' : Fin (σ.ar R) → ↥S, termRel R t' :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
        have h4 : (∏ t' : Fin (σ.ar R) → ↥S, termRel R t') ∣ D2 :=
          Finset.dvd_prod_of_mem _ hR
        rw [h2] at h1
        exact dvd_trans (dvd_trans (dvd_trans h1 h3) h4) (dvd_mul_left D2 D1)
      have hw_ex : ∃ w : Fin D → ↥(A.rel R),
          ∀ b : ↥(A.rel R), (Finset.univ.filter fun d : Fin D => w d = b).card =
            (D / (q.weights b).den) * (q.weights b).num.toNat := by
        refine exists_tuple_with_counts
          (fun b : ↥(A.rel R) => (D / (q.weights b).den) * (q.weights b).num.toNat) ?_
        have hq_sum : ((∑ b : ↥(A.rel R),
            (D / (q.weights b).den) * (q.weights b).num.toNat : ℕ) : ℚ) = (D : ℚ) := by
          rw [Nat.cast_sum]
          have hterm : ∀ b : ↥(A.rel R),
              (((D / (q.weights b).den) * (q.weights b).num.toNat : ℕ) : ℚ) =
                (D : ℚ) * q.weights b := fun b =>
            rat_mul_nat_eq_cast (q.weights_nonneg b) (hdvd_q b)
          simp_rw [hterm, ← Finset.mul_sum, q.total_of_fintype, mul_one]
        exact_mod_cast hq_sum
      rcases hw_ex with ⟨w, hw⟩
      have hcoord : ∀ i : Fin (σ.ar R),
          hFun (x i) = fD.toHom (fun d : Fin D => (w d).1 i) := fun i => by
        dsimp only [hFun]
        rw [dite_eq_left (hxS i)]
        have hfib_eq : ∀ a : α,
            (Finset.univ.filter fun d : Fin D => (w d).1 i = a).card =
              (Finset.univ.filter fun d : Fin D => (hv_ex ⟨x i, hxS i⟩).choose d = a).card := by
          intro a
          rw [(hv_ex ⟨x i, hxS i⟩).choose_spec a]
          have hcard_part : (Finset.univ.filter fun d : Fin D => (w d).1 i = a).card =
              ∑ b ∈ Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i = a),
                (Finset.univ.filter fun d : Fin D => w d = b).card := by
            have hbi : (Finset.univ.filter fun d : Fin D => (w d).1 i = a) =
                (Finset.univ.filter fun b : ↥(A.rel R) => b.1 i = a).biUnion
                  (fun b => Finset.univ.filter fun d : Fin D => w d = b) := by
              ext d; simp
            rw [hbi, Finset.card_biUnion]
            intro b1 _ b2 _ hne
            exact Finset.disjoint_filter.2 fun _ _ h1 h2 => hne (h1.symm.trans h2)
          rw [hcard_part]
          have hcast : ((∑ b ∈ Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i = a),
              (Finset.univ.filter fun d : Fin D => w d = b).card : ℕ) : ℚ) =
              (((D / ((x i).weights a).den) * ((x i).weights a).num.toNat : ℕ) : ℚ) := by
            rw [Nat.cast_sum]
            have hstep1 : ∀ b ∈ Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i = a),
                ((Finset.univ.filter fun d : Fin D => w d = b).card : ℚ) =
                  (D : ℚ) * q.weights b := fun b _ => by
              rw [hw b]; exact rat_mul_nat_eq_cast (q.weights_nonneg b) (hdvd_q b)
            rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum]
            rw [rat_mul_nat_eq_cast ((x i).weights_nonneg a) (hdvd_S (x i) (hxS i) a)]
            congr 1
            have hxi : (x i : Convexity.StdSimplex ℚ α).weights a =
                (q.map (fun b : ↥(A.rel R) => b.1 i)).weights a :=
              congrArg (fun u : Convexity.StdSimplex ℚ α => u.weights a) (hq_spec i)
            rw [hxi, stdSimplex_map_weights_apply, finsum_eq_sum_of_fintype,
              ← Finset.sum_subtype (Finset.univ.filter (fun b : ↥(A.rel R) => b.1 i = a))
                (fun _ => by simp) (fun b : ↥(A.rel R) => q.weights b)]
          exact_mod_cast hcast
        rcases exists_perm_of_fiber_card_eq (fun d : Fin D => (w d).1 i)
            (hv_ex ⟨x i, hxS i⟩).choose hfib_eq with ⟨π, hπ⟩
        rw [← hπ]
        exact (Polymorphism.isSymmetric_iff fD).1 hfD_sym π (fun d : Fin D => (w d).1 i)
      have hM : (fun i (d : Fin D) => (w d).1 i) ∈ (A.power (Fin D)).rel R :=
        fun d => (w d).2
      have hB := fD.toHom.map_rel R (fun i d => (w d).1 i) hM
      have hEq : hFun ∘ x = fun i => fD.toHom (fun d : Fin D => (w d).1 i) := funext hcoord
      rwa [hEq]
    · have hempty : IsEmpty (qconvMinion.{v₁}.Obj α) :=
        qconvMinion.{v₁}.isEmpty_of_isEmpty (not_nonempty_iff.1 hα)
      exact ⟨⟨fun m => hempty.elim m, fun R x _ => hempty.elim (x ⟨0, σ.ar_pos R⟩)⟩⟩
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

/-! ### Invariance of Polymorphism Minions under Tensor Powers -/

/-- Canonical isomorphism between `(A.power L).tensorPower k` and `(A.tensorPower k).power L`. -/
def iso_tensorPower_power {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (L : Type w) (k : ℕ) :
    RelIso ((A.power L).tensorPower k) ((A.tensorPower k).power L) where
  toEquiv := Equiv.piComm (fun _ _ => α)
  map_rel_iff' := by
    intro R t
    constructor
    · intro h
      have hex : ∀ ℓ : L, ∃ a : Fin (σ.ar R) → α,
          a ∈ A.rel R ∧ tensorTuple k a = fun idx j => t idx j ℓ := fun ℓ => h ℓ
      choose a ha ht using hex
      refine ⟨fun i ℓ => a ℓ i, fun ℓ => ha ℓ, ?_⟩
      funext idx j ℓ
      exact congrFun (congrFun (ht ℓ) idx) j
    · rintro ⟨τ, hτ, rfl⟩ ℓ
      refine ⟨fun i => τ i ℓ, hτ ℓ, ?_⟩
      funext idx j
      rfl

@[simp]
theorem iso_tensorPower_power_apply {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (L : Type w) (k : ℕ) (x : Fin k → L → α) :
    iso_tensorPower_power A L k x = fun ℓ j => x j ℓ := by rfl

@[simp]
theorem iso_tensorPower_power_symm_apply {σ : RelSignature.{u}} {α : Type v}
    (A : RelStructure σ α) (L : Type w) (k : ℕ) (y : L → Fin k → α) :
    (iso_tensorPower_power A L k).symm y = fun j ℓ => y ℓ j := by
  have h := RelIso.apply_symm_apply (iso_tensorPower_power A L k) y
  rw [iso_tensorPower_power_apply] at h
  funext j ℓ
  exact congrFun (congrFun h ℓ) j

/-- Polymorphism minions of `(A, B)` and `(A.tensorPower k, B.tensorPower k)` are homomorphically
equivalent for every positive `k`. -/
theorem polMinion_homEquiv_tensorPower {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    (A : RelStructure σ α) (B : RelStructure σ β) {k : ℕ} (hk : 0 < k) :
    MinionHomEquiv (polMinion.{u, v₁, v₂, w} A B)
      (polMinion.{u, v₁, v₂, w} (A.tensorPower k) (B.tensorPower k)) := by
  rw [minionHomEquiv_iff]
  refine ⟨⟨{
      toFun := fun {I} _ f =>
        { toHom := (tensorLiftHom (k := k) f.toHom).comp (iso_tensorPower_power A I k).symm.toHom
          nonempty_arity := f.nonempty_arity }
      map_minor := fun {I J} _ _ π f => by
        apply Polymorphism.ext; apply RelHom.ext; funext x j
        change ((tensorLiftHom (k := k) ((polMinion A B).minor π f).toHom).comp
            (iso_tensorPower_power A J k).symm.toHom) x j =
          ((tensorLiftHom (k := k) f.toHom).comp
            (iso_tensorPower_power A I k).symm.toHom) (x ∘ π) j
        simp only [RelHom.comp_apply, RelIso.toHom_apply, tensorLiftHom_apply,
          iso_tensorPower_power_symm_apply]
        rfl }⟩,
    ⟨{
      toFun := fun {I} _ g =>
        { toHom := tensorDropHom hk (g.toHom.comp (iso_tensorPower_power A I k).toHom)
          nonempty_arity := g.nonempty_arity }
      map_minor := fun {I J} _ _ π g => by
        apply Polymorphism.ext; apply RelHom.ext; funext a
        change tensorDropHom hk
            (((polMinion (A.tensorPower k) (B.tensorPower k)).minor π g).toHom.comp
              (iso_tensorPower_power A J k).toHom) a =
          tensorDropHom hk (g.toHom.comp (iso_tensorPower_power A I k).toHom) (a ∘ π)
        simp only [tensorDropHom_apply, RelHom.comp_apply, RelIso.toHom_apply,
          iso_tensorPower_power_apply]
        rfl }⟩⟩

/-- When `A` is $k$-enhanced (`k > 0`), the polymorphism minions of `(A, B)` and
`(A.tensorPower k, B.tensorPower k)` are isomorphic. -/
def polMinion_iso_tensorPower {σ : RelSignature.{u}} {α : Type v₁} {β : Type v₂}
    {A : RelStructure σ α} {B : RelStructure σ β} {k : ℕ} (hk : 0 < k)
    (hA : IsKEnhanced A k) :
    MinionIso (polMinion.{u, v₁, v₂, w} A B)
      (polMinion.{u, v₁, v₂, w} (A.tensorPower k) (B.tensorPower k)) where
  toHom :=
    { toFun := fun {I} _ f =>
        { toHom := (tensorLiftHom (k := k) f.toHom).comp (iso_tensorPower_power A I k).symm.toHom
          nonempty_arity := f.nonempty_arity }
      map_minor := fun {I J} _ _ π f => by
        apply Polymorphism.ext; apply RelHom.ext; funext x j
        change ((tensorLiftHom (k := k) ((polMinion A B).minor π f).toHom).comp
            (iso_tensorPower_power A J k).symm.toHom) x j =
          ((tensorLiftHom (k := k) f.toHom).comp
            (iso_tensorPower_power A I k).symm.toHom) (x ∘ π) j
        simp only [RelHom.comp_apply, RelIso.toHom_apply, tensorLiftHom_apply,
          iso_tensorPower_power_symm_apply]
        rfl }
  invHom :=
    { toFun := fun {I} _ g =>
        { toHom := tensorDropHom hk (g.toHom.comp (iso_tensorPower_power A I k).toHom)
          nonempty_arity := g.nonempty_arity }
      map_minor := fun {I J} _ _ π g => by
        apply Polymorphism.ext; apply RelHom.ext; funext a
        change tensorDropHom hk
            (((polMinion (A.tensorPower k) (B.tensorPower k)).minor π g).toHom.comp
              (iso_tensorPower_power A J k).toHom) a =
          tensorDropHom hk (g.toHom.comp (iso_tensorPower_power A I k).toHom) (a ∘ π)
        simp only [tensorDropHom_apply, RelHom.comp_apply, RelIso.toHom_apply,
          iso_tensorPower_power_apply]
        rfl }
  left_inv {I} _ f := by
    apply Polymorphism.ext
    let ξ := iso_tensorPower_power A I k
    have hcomp :
        ((tensorLiftHom (k := k) f.toHom).comp ξ.symm.toHom).comp ξ.toHom =
          tensorLiftHom (k := k) f.toHom := by
      apply RelHom.ext; funext x
      change (((tensorLiftHom (k := k) f.toHom).comp ξ.symm.toHom).comp ξ.toHom) x =
        tensorLiftHom (k := k) f.toHom x
      simp only [RelHom.comp_apply, RelIso.toHom_apply, RelIso.symm_apply_apply]
    change tensorDropHom hk (((tensorLiftHom (k := k) f.toHom).comp ξ.symm.toHom).comp ξ.toHom) =
      f.toHom
    rw [hcomp]
    exact tensorDropHom_tensorLiftHom hk f.toHom
  right_inv {I} _ g := by
    apply Polymorphism.ext
    let ξ := iso_tensorPower_power A I k
    rcases (isKEnhanced_iff A k).1 hA with ⟨R_k, hRk⟩
    have hAI : IsKEnhanced (A.power I) k :=
      (isKEnhanced_iff (A.power I) k).2
        ⟨R_k, (isKEnhancedAt_iff (A.power I) k R_k).2
          ⟨((isKEnhancedAt_iff A k R_k).1 hRk).1,
           Set.eq_univ_iff_forall.2 fun _ _ =>
             ((isKEnhancedAt_iff A k R_k).1 hRk).2 ▸ Set.mem_univ _⟩⟩
    have hright := tensorLiftHom_tensorDropHom hk hAI (g.toHom.comp ξ.toHom)
    change (tensorLiftHom (k := k) (tensorDropHom hk (g.toHom.comp ξ.toHom))).comp ξ.symm.toHom =
      g.toHom
    rw [hright]
    apply RelHom.ext; funext x
    change ((g.toHom.comp ξ.toHom).comp ξ.symm.toHom) x = g.toHom x
    simp only [RelHom.comp_apply, RelIso.toHom_apply, RelIso.apply_symm_apply]

/-! ### Line Digraphs and Chromatic Number Bounds -/

/-- A directed arc `(src, dst)` of a digraph `G`. -/
@[ext]
structure DigraphArc {V : Type v} (G : Digraph V) where
  /-- Source vertex. -/
  src : V
  /-- Target vertex. -/
  dst : V
  /-- Directed adjacency witness. -/
  adj : G.Adj src dst

/-- The line digraph `δ G`: vertices are arcs of `G`, with an arc from `e₁` to `e₂` iff
`e₁.dst = e₂.src`. -/
@[expose]
def lineDigraph {V : Type v} (G : Digraph V) : Digraph (DigraphArc G) where
  Adj e₁ e₂ := e₁.dst = e₂.src

/-- Relational signature of digraphs (a single binary relation). -/
@[expose]
def digraphSignature : RelSignature.{0} where
  Sym := Unit
  ar _ := 2
  ar_pos _ := Nat.two_pos

/-- View a digraph as a relational structure over `digraphSignature`. -/
@[expose]
def digraphToRelStructure {V : Type v} (G : Digraph V) : RelStructure digraphSignature V where
  rel
    | () => { x : Fin 2 → V | G.Adj (x 0) (x 1) }

/-- The loopless `p`-clique as a relational structure over `digraphSignature`. -/
@[expose]
def cliqueStructure (p : ℕ) : RelStructure digraphSignature (Fin p) :=
  digraphToRelStructure ⟨fun a b => a ≠ b⟩

/-- Harner–Entringer chromatic number bounds for line digraphs:
1. if the line digraph `δ G` admits a proper `p`-colouring, then `G` admits a `2 ^ p`-colouring;
2. if `G` admits a `Nat.choose p (p / 2)`-colouring, then `δ G` admits a `p`-colouring. -/
theorem harnerEntringer_lineDigraph {V : Type v} (G : Digraph V) (p : ℕ) :
    (Nonempty (RelHom (digraphToRelStructure (lineDigraph G)) (cliqueStructure p)) →
      Nonempty (RelHom (digraphToRelStructure G) (cliqueStructure (2 ^ p)))) ∧
    (Nonempty (RelHom (digraphToRelStructure G) (cliqueStructure (Nat.choose p (p / 2)))) →
      Nonempty (RelHom (digraphToRelStructure (lineDigraph G)) (cliqueStructure p))) := by
  classical
  have hcol_iff : ∀ {W : Type v} (D : Digraph W) (q : ℕ),
      Nonempty (RelHom (digraphToRelStructure D) (cliqueStructure q)) ↔
        ∃ c : W → Fin q, ∀ u v, D.Adj u v → c u ≠ c v := fun {W} D q => by
    constructor
    · rintro ⟨f⟩; exact ⟨f, fun u v huv => f.map_rel () ![u, v] huv⟩
    · rintro ⟨c, hc⟩
      refine ⟨⟨c, fun R x hx => ?_⟩⟩
      cases R; let x' : Fin 2 → W := x; exact hc (x' 0) (x' 1) hx
  constructor
  · intro h
    rw [hcol_iff] at h ⊢
    rcases h with ⟨c, hc⟩
    let e : Finset (Fin p) ≃ Fin (2 ^ p) := Fintype.equivFinOfCardEq (by simp)
    let outSet : V → Finset (Fin p) := fun x =>
      Finset.univ.filter fun i : Fin p => ∃ (y : V) (hxy : G.Adj x y), c ⟨x, y, hxy⟩ = i
    refine ⟨fun x => e (outSet x), fun x y hxy heq => ?_⟩
    have hset : outSet x = outSet y := e.injective heq
    have hiy : c ⟨x, y, hxy⟩ ∈ outSet y :=
      hset ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hxy, rfl⟩
    rcases (Finset.mem_filter.1 hiy).2 with ⟨z, hyz, hcz⟩
    exact hc ⟨x, y, hxy⟩ ⟨y, z, hyz⟩ rfl hcz.symm
  · intro h
    rw [hcol_iff] at h ⊢
    rcases h with ⟨f, hf⟩
    let S := Finset.powersetCard (p / 2) (Finset.univ : Finset (Fin p))
    have hcard : Fintype.card ↥S = Nat.choose p (p / 2) := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let e : Fin (Nat.choose p (p / 2)) ≃ ↥S := (Fintype.equivFinOfCardEq hcard).symm
    have hdiff : ∀ e1 : DigraphArc G,
        ∃ i : Fin p, i ∈ (e (f e1.src)).1 ∧ i ∉ (e (f e1.dst)).1 := fun e1 => by
      have hne : (e (f e1.src)).1 ≠ (e (f e1.dst)).1 := fun hEq =>
        hf e1.src e1.dst e1.adj (e.injective (Subtype.ext hEq))
      have hcard_eq : (e (f e1.src)).1.card = (e (f e1.dst)).1.card :=
        (Finset.mem_powersetCard.1 (e (f e1.src)).2).2.trans
          (Finset.mem_powersetCard.1 (e (f e1.dst)).2).2.symm
      exact Finset.not_subset.1 fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
    refine ⟨fun e1 => (hdiff e1).choose, fun e1 e2 hadj heq => ?_⟩
    have h1 : (hdiff e1).choose ∉ (e (f e1.dst)).1 := (hdiff e1).choose_spec.2
    have h2 : (hdiff e2).choose ∈ (e (f e2.src)).1 := (hdiff e2).choose_spec.1
    have hsrc : e1.dst = e2.src := hadj
    have hceq : (hdiff e1).choose = (hdiff e2).choose := heq
    rw [← hceq, ← hsrc] at h2
    exact h1 h2

end CslibFrontier.Logics.CSP
