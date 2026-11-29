/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Clones
public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Identities
public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Reductions
public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Cores
public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Tractable
public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.MajoritySolver
public import CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer
public import CslibFrontier.Computability.Complexity.Problems.CSP.SelfDualThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.CSP.OneHot3
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Relational Clones, Polymorphisms, pp-Interpretations, and Algebraic CSP Dichotomy

This module unifies the algebraic theory of finite-domain constraint satisfaction problems (CSPs)
and its complexity-theoretic consequences over the library's native polynomial-time Turing machine
model (`Cslib.Complexity.P`, `NP`, `NPHard`, `NPComplete`, `PolyTimeReducible`).

## Overview of the imported library stack

* `Clones`: polymorphism clones `Pol(Γ)`, invariant relation families `Inv(C)`, the Galois
  connection `polInv_galoisConnection`, the finite-domain Geiger–BKKR characterizations
  `pol_inv_eq_of_clone` and `PPDefinable.inv_pol_eq_ppClosure`, primitive-positive (`pp`)
  definitions `PPClosure`, and multi-dimensional `pp`-interpretations `PPInterpretation` inducing
  clone homomorphisms `PPInterpretation.cloneHom`.
* `Identities`: algebraic polymorphism identities (`IsSemilattice`, `IsMajority`,
  `IsNearUnanimity`, `IsWNU`, `IsMaltsev`, `IsSiggers4`, `IsSiggers6`, `IsTaylor`), implications
  and clone constructions (`Clone.hasSiggers4_of_hasMaltsev`, `Clone.hasSiggers4_of_hasSemilattice`,
  `Clone.hasSiggers6_of_hasSiggers4`, `Clone.hasSiggers6_of_hasWNU_two`), preservation under clone
  homomorphisms and `pp`-interpretations, separation from projection clones, Maltsev
  rectangularity, finite abelian group WNU generation, the Baker–Pixley theorem, the majority
  3-consistency extension theorem, and the complete Boolean algebraic equivalence
  `Clone.boolean_idem_identities_iff`.
* `Reductions`: finite-domain `FiniteCSPSAT` and its native `NP` membership, certified
  polynomial-time equality elimination, syntactic `pp`-gadgets with equality, and native
  polynomial-time reductions from `pp`-interpretations (`polyTimeReducible_of_ppInterpretation`),
  `pp`-definitions (`polyTimeReducible_of_ppDefinable`), and polymorphism containment
  (`polyTimeReducible_of_pol_le`).
* `Cores`: endomorphisms, cores (`IsCore`), core retractions (`exists_core_retraction`), constant
  expansions (`expandConstants`, `pol_expandConstants`), and native polynomial-time reduction of
  constant expansion for finite cores (`polyTimeReducible_expandConstants_of_core`).
* `Tractable` and `MajoritySolver`: unconditional native `P` solvers for unary constant
  polymorphisms, semilattice (2-ary WNU) polymorphisms via certified arc consistency, and majority
  (3-ary NU) polymorphisms via certified 3-consistency and Baker–Pixley.

## Main results in this module

* **Projection-clone universality and NP-completeness:**
  * `Cslib.Complexity.CSP.ppInterpretation_bool_of_projectionClone`: any finite-domain language
    with a projection polymorphism clone on a nontrivial domain pp-interprets every Boolean
    relation family.
  * `Cslib.Complexity.CSP.npComplete_of_projectionClone`: any finite language with a projection
    polymorphism clone on a nontrivial finite domain is native `NPComplete`.
  * `Cslib.Complexity.CSP.npComplete_of_core_idemProjectionClone`: any finite core whose
    idempotent polymorphism clone is a projection clone on a nontrivial finite domain is native
    `NPComplete`.
  * `Cslib.Complexity.CSP.npComplete_and_not_hasTaylor_of_ppInterprets_projectionClone` and
    `Cslib.Complexity.CSP.npComplete_and_not_hasTaylor_of_core_ppInterprets_projectionClone`:
    pp-interpretation of a nontrivial projection-clone language simultaneously precludes Taylor
    (and hence WNU, Siggers, Maltsev, majority, and semilattice) polymorphisms and implies native
    NP-completeness.
* **Complete Boolean algebraic dichotomy:**
  * `Cslib.Complexity.CSP.boolean_wnu_dichotomy`: full WNU / Siggers / Taylor dichotomy for every
    fixed finite Boolean constraint language.
  * `Cslib.Complexity.CSP.boolean_core_wnu_dichotomy`: pure WNU / Taylor / Siggers vs.
    projection-clone NP-completeness dichotomy for every finite Boolean core.
* **General finite-domain algebraic separation:**
  * `Cslib.Complexity.CSP.finiteDomain_polymorphism_separation`: unifies native `P` tractability
    (constant, semilattice, majority) and native `NPComplete` hardness (projection-clone cores)
    across arbitrary finite domains.
* **Concrete non-vacuity witness families:**
  * 3-coloring on `Fin 3` (`k3_isCore`, `k3_idemPol_isProjectionClone`, `k3_not_hasTaylor`,
    `k3_npComplete`);
  * Boolean 1-in-3-SAT (`oneHot3_pol_isProjectionClone`, `oneHot3_npComplete`);
  * a 3-element majority-polymorphism CSP on `Fin 3` (`orderRev3_mem_P`, non-constant,
    non-semilattice);
  * a 3-element semilattice-polymorphism CSP on `Fin 3` (`horn3_mem_P`, non-constant,
    non-majority);
  * a 3-element affine Maltsev CSP on `ZMod 3` (`affineMaltsev_mem_pol_affine3`,
    `affine3_algebraic_identities`).
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Projection-clone universality and NP-completeness -/

/-- When `Pol(Γ)` on a finite domain `D` is a projection clone, every finitary relation on `D`
belongs to `PPClosure Γ`. -/
theorem all_relations_mem_ppClosure_of_projectionClone {D : Type*} [Finite D]
    {Γ : RelFamily D} (hproj : IsProjectionClone (PolClone Γ))
    {k : ℕ} (R : Set (Fin k → D)) : R ∈ PPClosure Γ k := by
  rw [← PPDefinable.inv_pol_eq_ppClosure]
  intro m f hf a ha
  obtain ⟨j, hj⟩ := hproj m f hf
  have heq : (fun i : Fin k => f (fun t : Fin m => a t i)) = a j :=
    funext fun i => hj (fun t => a t i)
  rw [heq]
  exact ha j

/-- **Projection-clone universality:** if `Γ` is a constraint language on a finite nontrivial domain
`D` whose polymorphism clone consists solely of projections, then `Γ` 1-dimensionally
pp-interprets every Boolean relation family `Γ₀`. -/
noncomputable def ppInterpretation_bool_of_projectionClone {D : Type*} [Finite D] [Nontrivial D]
    {Γ : RelFamily D} (hproj : IsProjectionClone (PolClone Γ))
    (Γ₀ : RelFamily Bool) : PPInterpretation Γ₀ Γ := by
  classical
  let d₀ : D := (exists_pair_ne D).choose
  let d₁ : D := (exists_pair_ne D).choose_spec.choose
  have hne : d₀ ≠ d₁ := (exists_pair_ne D).choose_spec.choose_spec
  refine
    { dim := 1
      dim_pos := Nat.one_pos
      dom := {v : Fin 1 → D | v 0 = d₀ ∨ v 0 = d₁}
      coord := fun v => decide (v 0 = d₁)
      surj := fun b => by
        cases b with
        | false =>
          refine ⟨fun _ => d₀, Or.inl rfl, ?_⟩
          simp [hne]
        | true =>
          exact ⟨fun _ => d₁, Or.inr rfl, by simp⟩
      dom_pp := all_relations_mem_ppClosure_of_projectionClone hproj _
      ker_pp := all_relations_mem_ppClosure_of_projectionClone hproj _
      preimage_pp := fun _ => all_relations_mem_ppClosure_of_projectionClone hproj _ }

/-- **NP-completeness from a projection polymorphism clone:** any fixed finite constraint language
on a nontrivial finite domain whose polymorphism clone consists solely of projections has a native
NP-complete CSP. -/
theorem npComplete_of_projectionClone {D : Type*} [Finite D] [Nontrivial D]
    {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hproj : IsProjectionClone (PolClone (langRelFamily arity sem))) :
    NPComplete (encCSP encRel encNat) (FiniteCSPSAT arity sem) := by
  refine ⟨FiniteCSPSAT.mem_NP encRel arity sem, ?_⟩
  let I : PPInterpretation
      (langRelFamily SelfDualThreeSAT.arity SelfDualThreeSAT.sem)
      (langRelFamily arity sem) :=
    ppInterpretation_bool_of_projectionClone hproj _
  have hred : PolyTimeReducible SelfDualThreeSAT.enc (encCSP encRel encNat)
      SelfDualThreeSAT (FiniteCSPSAT arity sem) :=
    polyTimeReducible_of_ppInterpretation SelfDualThreeSAT.encSign encRel
      SelfDualThreeSAT.arity SelfDualThreeSAT.sem arity sem I
  exact SelfDualThreeSAT.npComplete.2.trans hred

/-- **NP-completeness for cores with projection idempotent polymorphism clone:** if `(arity, sem)`
is a core on a nontrivial finite domain `D` and the idempotent subclone `(PolClone Γ).idemClone`
consists solely of projections, then `FiniteCSPSAT arity sem` is native NP-complete. -/
theorem npComplete_of_core_idemProjectionClone {D : Type} [Finite D]
    [Nontrivial D] {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore (langRelFamily arity sem))
    (hproj : IsProjectionClone (PolClone (langRelFamily arity sem)).idemClone) :
    NPComplete (encCSP encRel encNat) (FiniteCSPSAT arity sem) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let encD : D ↪ List Bool :=
    (Fintype.equivFin D).toEmbedding.trans
      ((⟨Fin.val, Fin.val_injective⟩ : Fin (Fintype.card D) ↪ ℕ).trans encNat)
  have hprojConst : IsProjectionClone
      (PolClone (langRelFamily (arityConst arity) (semConst sem))) := by
    intro m f hf
    have hf' : f ∈ Pol (expandConstants (langRelFamily arity sem)) m := by
      rwa [langRelFamily_expandConstants] at hf
    rw [pol_expandConstants] at hf'
    exact hproj m f hf'
  have hnpcConst : NPComplete (encCSP (encSum encRel encD) encNat)
      (FiniteCSPSAT (arityConst arity) (semConst sem)) :=
    npComplete_of_projectionClone (encSum encRel encD) (arityConst arity) (semConst sem) hprojConst
  have hredCore := polyTimeReducible_expandConstants_of_core encRel encD arity sem hcore
  exact ⟨FiniteCSPSAT.mem_NP encRel arity sem, hnpcConst.2.trans hredCore⟩

/-- **Transfer of NP-completeness along pp-interpretations:** if `(arity₁, sem₁)` is NP-hard and
pp-interpretable in `(arity₂, sem₂)` (on finite domains), then `(arity₂, sem₂)` is native
NP-complete. -/
theorem npComplete_of_ppInterpretation_of_npHard {D₁ D₂ : Type*} [Finite D₁] [Nonempty D₁]
    [Finite D₂] [Nonempty D₂] {Rel₁ Rel₂ : Type} [Finite Rel₁] [Finite Rel₂] [Nonempty Rel₂]
    (encRel₁ : Rel₁ ↪ List Bool) (encRel₂ : Rel₂ ↪ List Bool)
    (arity₁ : Rel₁ → ℕ) (sem₁ : Rel₁ → List D₁ → Bool)
    (arity₂ : Rel₂ → ℕ) (sem₂ : Rel₂ → List D₂ → Bool)
    (I : PPInterpretation (langRelFamily arity₁ sem₁) (langRelFamily arity₂ sem₂))
    (hhard : NPHard (encCSP encRel₁ encNat) (FiniteCSPSAT arity₁ sem₁)) :
    NPComplete (encCSP encRel₂ encNat) (FiniteCSPSAT arity₂ sem₂) :=
  ⟨FiniteCSPSAT.mem_NP encRel₂ arity₂ sem₂,
    hhard.trans (polyTimeReducible_of_ppInterpretation encRel₁ encRel₂ arity₁ sem₁ arity₂ sem₂ I)⟩

/-- **Algebraic and complexity obstruction from pp-interpreting a projection-clone language:** if
`Γ₁` on a finite nontrivial domain has a projection polymorphism clone and admits a
pp-interpretation into `Γ₂`, then `Pol(Γ₂)` has no Taylor (hence no WNU, Siggers, Maltsev,
majority, or semilattice) operation and `FiniteCSPSAT` of `Γ₂` is native NP-complete. -/
theorem npComplete_and_not_hasTaylor_of_ppInterprets_projectionClone
    {D₁ D₂ : Type*} [Finite D₁] [Nontrivial D₁] [Finite D₂] [Nonempty D₂]
    {Rel₁ Rel₂ : Type} [Finite Rel₁] [Nonempty Rel₁] [Finite Rel₂] [Nonempty Rel₂]
    (encRel₁ : Rel₁ ↪ List Bool) (encRel₂ : Rel₂ ↪ List Bool)
    (arity₁ : Rel₁ → ℕ) (sem₁ : Rel₁ → List D₁ → Bool)
    (arity₂ : Rel₂ → ℕ) (sem₂ : Rel₂ → List D₂ → Bool)
    (I : PPInterpretation (langRelFamily arity₁ sem₁) (langRelFamily arity₂ sem₂))
    (hproj : IsProjectionClone (PolClone (langRelFamily arity₁ sem₁))) :
    ¬ (PolClone (langRelFamily arity₂ sem₂)).HasTaylor ∧
    NPComplete (encCSP encRel₂ encNat) (FiniteCSPSAT arity₂ sem₂) :=
  ⟨I.not_hasTaylor_of_projectionClone hproj,
    npComplete_of_ppInterpretation_of_npHard encRel₁ encRel₂ arity₁ sem₁ arity₂ sem₂ I
      (npComplete_of_projectionClone encRel₁ arity₁ sem₁ hproj).2⟩

/-- **Core pp-interpretation obstruction:** if `Γ₂` is a finite core whose constant expansion
`expandConstants Γ₂` pp-interprets a finite nontrivial projection-clone language `Γ₁`, then
`(PolClone Γ₂).idemClone` has no Taylor operation and `FiniteCSPSAT` of `Γ₂` is native
NP-complete. -/
theorem npComplete_and_not_hasTaylor_of_core_ppInterprets_projectionClone
    {D₁ : Type*} {D₂ : Type} [Finite D₁] [Nontrivial D₁] [Finite D₂] [Nonempty D₂]
    {Rel₁ Rel₂ : Type} [Finite Rel₁] [Nonempty Rel₁] [Finite Rel₂] [Nonempty Rel₂]
    (encRel₁ : Rel₁ ↪ List Bool) (encRel₂ : Rel₂ ↪ List Bool)
    (arity₁ : Rel₁ → ℕ) (sem₁ : Rel₁ → List D₁ → Bool)
    (arity₂ : Rel₂ → ℕ) (sem₂ : Rel₂ → List D₂ → Bool)
    (hcore : IsCore (langRelFamily arity₂ sem₂))
    (I : PPInterpretation (langRelFamily arity₁ sem₁)
      (expandConstants (langRelFamily arity₂ sem₂)))
    (hproj : IsProjectionClone (PolClone (langRelFamily arity₁ sem₁))) :
    ¬ (PolClone (langRelFamily arity₂ sem₂)).idemClone.HasTaylor ∧
    NPComplete (encCSP encRel₂ encNat) (FiniteCSPSAT arity₂ sem₂) := by
  classical
  let _ : Fintype D₂ := Fintype.ofFinite D₂
  let encD₂ : D₂ ↪ List Bool :=
    (Fintype.equivFin D₂).toEmbedding.trans
      ((⟨Fin.val, Fin.val_injective⟩ : Fin (Fintype.card D₂) ↪ ℕ).trans encNat)
  have hnoT : ¬ (PolClone (langRelFamily arity₂ sem₂)).idemClone.HasTaylor := by
    intro ht
    have htConst : (PolClone (expandConstants (langRelFamily arity₂ sem₂))).HasTaylor := by
      obtain ⟨m, f, hf, hft⟩ := ht
      have hf' : f ∈ Pol (expandConstants (langRelFamily arity₂ sem₂)) m := by
        rw [pol_expandConstants]
        exact hf
      exact ⟨m, f, hf', hft⟩
    exact I.not_hasTaylor_of_projectionClone hproj htConst
  let I' : PPInterpretation (langRelFamily arity₁ sem₁)
      (langRelFamily (arityConst arity₂) (semConst sem₂)) :=
    (langRelFamily_expandConstants arity₂ sem₂).symm ▸ I
  have hnpcConst := npComplete_of_ppInterpretation_of_npHard encRel₁ (encSum encRel₂ encD₂)
    arity₁ sem₁ (arityConst arity₂) (semConst sem₂) I'
    (npComplete_of_projectionClone encRel₁ arity₁ sem₁ hproj).2
  have hredCore := polyTimeReducible_expandConstants_of_core encRel₂ encD₂ arity₂ sem₂ hcore
  exact ⟨hnoT, FiniteCSPSAT.mem_NP encRel₂ arity₂ sem₂, hnpcConst.2.trans hredCore⟩

/-! ### Complete Boolean algebraic polymorphism dichotomy -/

/-- Bridge between `Cslib.Logic.PL.CSP.HasPolymorphism` and membership in
`Pol (langRelFamily arity sem)`. -/
theorem mem_Pol_langRelFamily_bool_iff {Rel : Type*} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) {n : ℕ} (f : (Fin n → Bool) → Bool) :
    f ∈ Pol (langRelFamily arity sem) n ↔ PL.CSP.HasPolymorphism arity sem f := by
  rw [mem_Pol_langRelFamily_iff]
  rfl

/-- Equivalence between `HasSchaeferPolymorphism` and the algebraic polymorphism criterion
(unary constant or WNU in the idempotent clone). -/
theorem boolean_hasSchaeferPolymorphism_iff {Rel : Type*}
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    PL.CSP.HasSchaeferPolymorphism arity sem ↔
      (∃ b : Bool, (fun _ : Fin 1 → Bool => b) ∈ Pol (langRelFamily arity sem) 1) ∨
      (PolClone (langRelFamily arity sem)).idemClone.HasWNU := by
  let C := PolClone (langRelFamily arity sem)
  have hiff := C.boolean_idem_identities_iff
  have hwnu_iff : C.idemClone.HasWNU ↔
      BooleanClone.andOp ∈ C.ops 2 ∨ BooleanClone.orOp ∈ C.ops 2 ∨
      Cslib.majority 3 ∈ C.ops 3 ∨ Cslib.parity 3 ∈ C.ops 3 :=
    hiff.2.2.2.1.trans hiff.2.2.2.2
  rw [hwnu_iff]
  simp only [PL.CSP.HasSchaeferPolymorphism, ← mem_Pol_langRelFamily_bool_iff]
  change _ ↔ (∃ b : Bool, (fun _ : Fin 1 → Bool => b) ∈ Pol (langRelFamily arity sem) 1) ∨
    BooleanClone.andOp ∈ Pol (langRelFamily arity sem) 2 ∨
    BooleanClone.orOp ∈ Pol (langRelFamily arity sem) 2 ∨
    Cslib.majority 3 ∈ Pol (langRelFamily arity sem) 3 ∨
    Cslib.parity 3 ∈ Pol (langRelFamily arity sem) 3
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inl ⟨false, h⟩
    · exact Or.inl ⟨true, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (⟨b, hb⟩ | h | h | h | h)
    · cases b
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **Complete Boolean algebraic polymorphism dichotomy (WNU / Siggers / Taylor):** for every fixed
finite Boolean constraint language `(arity, sem)`:
1. On `C := PolClone (langRelFamily arity sem)`, the five algebraic conditions `HasTaylor`,
   `HasSiggers4`, `HasSiggers6`, `HasWNU`, and `¬ IsProjectionClone` on `C.idemClone` are
   pairwise equivalent.
2. If `C` contains a unary constant polymorphism OR `C.idemClone` contains a WNU (equivalently
   Taylor / Siggers) polymorphism, then `FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)`.
3. Otherwise, `C.idemClone` is a projection clone (admitting no Taylor, Siggers, or WNU
   polymorphism) and `FiniteCSPSAT arity sem` is native `NPComplete (encCSP encRel encNat)`. -/
theorem boolean_wnu_dichotomy {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    let C := PolClone (langRelFamily arity sem)
    ((C.idemClone.HasTaylor ↔ C.idemClone.HasWNU) ∧
     (C.idemClone.HasSiggers4 ↔ C.idemClone.HasWNU) ∧
     (C.idemClone.HasSiggers6 ↔ C.idemClone.HasWNU) ∧
     (¬ IsProjectionClone C.idemClone ↔ C.idemClone.HasWNU)) ∧
    (((∃ b : Bool, (fun _ : Fin 1 → Bool => b) ∈ C.ops 1) ∨ C.idemClone.HasWNU) →
      FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)) ∧
    (¬ ((∃ b : Bool, (fun _ : Fin 1 → Bool => b) ∈ C.ops 1) ∨ C.idemClone.HasWNU) →
      IsProjectionClone C.idemClone ∧ ¬ C.idemClone.HasTaylor ∧
      NPComplete (encCSP encRel encNat) (FiniteCSPSAT arity sem)) := by
  let C := PolClone (langRelFamily arity sem)
  have hiff := C.boolean_idem_identities_iff
  have hTW : C.idemClone.HasTaylor ↔ C.idemClone.HasWNU :=
    hiff.1.trans (hiff.2.1.trans hiff.2.2.1)
  have hS4W : C.idemClone.HasSiggers4 ↔ C.idemClone.HasWNU :=
    hiff.2.1.trans hiff.2.2.1
  have hS6W : C.idemClone.HasSiggers6 ↔ C.idemClone.HasWNU := hiff.2.2.1
  have hNPW : ¬ IsProjectionClone C.idemClone ↔ C.idemClone.HasWNU :=
    hiff.2.2.2.1.symm
  have hdich := CSPSAT.schaefer_dichotomy encRel arity sem
  refine ⟨⟨hTW, hS4W, hS6W, hNPW⟩, ?_, ?_⟩
  · intro h
    rw [finiteCSPSAT_bool_eq]
    exact hdich.1 ((boolean_hasSchaeferPolymorphism_iff arity sem).mpr h)
  · intro hnot
    have hnotW : ¬ C.idemClone.HasWNU := fun hw => hnot (Or.inr hw)
    have hproj : IsProjectionClone C.idemClone := by
      by_contra hnp
      exact hnotW (hNPW.mp hnp)
    have hnotT : ¬ C.idemClone.HasTaylor := fun ht => hnotW (hTW.mp ht)
    have hnpc : NPComplete (encCSP encRel encNat) (FiniteCSPSAT arity sem) := by
      rw [finiteCSPSAT_bool_eq]
      exact hdich.2 (mt (boolean_hasSchaeferPolymorphism_iff arity sem).mp hnot)
    exact ⟨hproj, hnotT, hnpc⟩

/-- A core on a nontrivial domain admits no unary constant polymorphism (a constant map is not
surjective on a nontrivial type). -/
theorem IsCore.not_mem_const_pol {D : Type*} [Nontrivial D] {Γ : RelFamily D}
    (hcore : IsCore Γ) (d : D) : (fun _ : Fin 1 → D => d) ∉ Pol Γ 1 := by
  intro hpol
  have hend : IsEndomorphism Γ (fun _ : D => d) := by
    intro k R hR a ha
    exact hpol k R hR (fun _ => a 0) (fun _ => ha 0)
  have hbij := hcore (fun _ : D => d) hend
  obtain ⟨d', hd'⟩ := exists_ne d
  obtain ⟨x, hx⟩ := hbij.2 d'
  exact hd' hx.symm

/-- **Pure Boolean core WNU / Taylor / Siggers dichotomy:** for every finite Boolean core
`(arity, sem)`, the existence of a WNU (equivalently Taylor, 4-ary Siggers, or 6-ary Siggers)
polymorphism in `(PolClone Γ).idemClone` is a sharp dichotomy separating native `P` from
projection-clone native `NPComplete`. -/
theorem boolean_core_wnu_dichotomy {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hcore : IsCore (langRelFamily arity sem)) :
    let C := (PolClone (langRelFamily arity sem)).idemClone
    (C.HasWNU → FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)) ∧
    (¬ C.HasWNU → IsProjectionClone C ∧ ¬ C.HasTaylor ∧
      NPComplete (encCSP encRel encNat) (FiniteCSPSAT arity sem)) := by
  have hd := boolean_wnu_dichotomy encRel arity sem
  refine ⟨fun hw => hd.2.1 (Or.inr hw), fun hnotW => hd.2.2 ?_⟩
  rintro (⟨b, hb⟩ | hw)
  · exact hcore.not_mem_const_pol b hb
  · exact hnotW hw

/-! ### General finite-domain algebraic separation theorem -/

/-- **General finite-domain polymorphism separation theorem:** over any nontrivial finite domain
`D` and finite nonempty relation alphabet `Rel`:
1. A unary constant polymorphism implies native `P` membership.
2. A semilattice (2-ary WNU) polymorphism implies `HasWNU`, `HasSiggers4`, `HasSiggers6`,
   `HasTaylor` in the idempotent polymorphism clone AND native `P` membership (via certified arc
   consistency).
3. A majority (3-ary NU) polymorphism implies `HasWNU`, `HasTaylor` in the idempotent polymorphism
   clone AND native `P` membership (via certified 3-consistency and Baker–Pixley).
4. Conversely, for any core whose idempotent polymorphism clone is a projection clone, the
   idempotent clone admits no Taylor, Siggers, or WNU polymorphism AND `FiniteCSPSAT arity sem` is
   native `NPComplete`. -/
theorem finiteDomain_polymorphism_separation {D : Type} [Finite D] [Nontrivial D]
    {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    let Γ := langRelFamily arity sem
    let C := PolClone Γ
    ((∃ d : D, (fun _ : Fin 1 → D => d) ∈ C.ops 1) →
      FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)) ∧
    (C.HasSemilattice →
      C.idemClone.HasWNU ∧ C.idemClone.HasSiggers4 ∧ C.idemClone.HasSiggers6 ∧
      C.idemClone.HasTaylor ∧ FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)) ∧
    (C.HasMajority →
      C.idemClone.HasWNU ∧ C.idemClone.HasTaylor ∧
      FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)) ∧
    (IsCore Γ → IsProjectionClone C.idemClone →
      ¬ C.idemClone.HasTaylor ∧ ¬ C.idemClone.HasWNU ∧
      ¬ C.idemClone.HasSiggers4 ∧ ¬ C.idemClone.HasSiggers6 ∧
      NPComplete (encCSP encRel encNat) (FiniteCSPSAT arity sem)) := by
  let Γ := langRelFamily arity sem
  let C := PolClone Γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    exact FiniteCSPSAT.mem_P_of_const_polymorphism encRel arity sem d hd
  · rintro ⟨f, hfC, hfSemi⟩
    have hfIdem : f ∈ C.idemClone.ops 2 := ⟨hfC, hfSemi.1⟩
    have hWNU : C.idemClone.HasWNU := ⟨2, f, hfIdem, hfSemi.isWNU⟩
    have hSig4 : C.idemClone.HasSiggers4 :=
      Clone.hasSiggers4_of_hasSemilattice ⟨f, hfIdem, hfSemi⟩
    have hSig6 : C.idemClone.HasSiggers6 := Clone.hasSiggers6_of_hasSiggers4 hSig4
    have hTay : C.idemClone.HasTaylor := hSig4.hasTaylor
    exact ⟨hWNU, hSig4, hSig6, hTay,
      FiniteCSPSAT.mem_P_of_semilattice encRel arity sem hfC hfSemi⟩
  · rintro ⟨f, hfC, hfMaj⟩
    have hfIdem : f ∈ C.idemClone.ops 3 := ⟨hfC, hfMaj.isIdempotent⟩
    have hWNU : C.idemClone.HasWNU := ⟨3, f, hfIdem, hfMaj.isWNU⟩
    have hTay : C.idemClone.HasTaylor := ⟨3, f, hfIdem, hfMaj.isWNU.isTaylor⟩
    exact ⟨hWNU, hTay, FiniteCSPSAT.mem_P_of_majority encRel arity sem hfC hfMaj⟩
  · intro hcore hproj
    exact ⟨hproj.not_hasTaylor, hproj.not_hasWNU, hproj.not_hasSiggers4, hproj.not_hasSiggers6,
      npComplete_of_core_idemProjectionClone encRel arity sem hcore hproj⟩

/-! ### Concrete finite-domain witness families (non-vacuity) -/

/-! #### 1. 3-Coloring (`K_3` on `Fin 3`, `{≠}`): core with projection idempotent clone -/

/-- Arity of the single disequality relation of `K_3` (3-coloring). -/
@[expose] def k3Arity (_ : Unit) : ℕ := 2

/-- Semantics of `K_3` (3-coloring) on `Fin 3`: `x ≠ y`. -/
@[expose] def k3Sem (_ : Unit) : List (Fin 3) → Bool
  | [x, y] => decide (x ≠ y)
  | _ => false

private theorem mem_k3Rel_iff (a : Fin 2 → Fin 3) :
    a ∈ langRelation k3Arity k3Sem () ↔ a 0 ≠ a 1 := by
  change (match [a 0, a 1] with | [x, y] => decide (x ≠ y) | _ => false) = true ↔ a 0 ≠ a 1
  simp

/-- Every endomorphism of `(Fin 3, ≠)` is bijective, so `K_3` is a core. -/
theorem k3_isCore : IsCore (langRelFamily k3Arity k3Sem) := by
  intro e he
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hmem : (![x, y] : Fin 2 → Fin 3) ∈ langRelation k3Arity k3Sem () :=
      (mem_k3Rel_iff _).mpr hne
    have hres := he 2 (langRelation k3Arity k3Sem ())
      (langRelation_mem_langRelFamily k3Arity k3Sem ())
      (fun _ => ![x, y]) (fun _ => hmem)
    have hne' : e x ≠ e y := (mem_k3Rel_iff _).mp hres
    exact hne' hxy
  exact Finite.injective_iff_bijective.mp hinj

private theorem k3_binary_projection {f : (Fin 2 → Fin 3) → Fin 3}
    (hf : IsPolymorphism f (langRelation k3Arity k3Sem ())) (hid : IsIdempotent f) :
    IsProjection f := by
  have hneq (a b : Fin 2 → Fin 3) (h0 : a 0 ≠ b 0) (h1 : a 1 ≠ b 1) : f a ≠ f b := by
    let rows : Fin 2 → Fin 2 → Fin 3 := ![fun i => if i = 0 then a 0 else b 0,
      fun i => if i = 0 then a 1 else b 1]
    have hrows : ∀ j : Fin 2, rows j ∈ langRelation k3Arity k3Sem () := by
      intro j; fin_cases j <;> exact (mem_k3Rel_iff _).mpr (by assumption)
    have hres := (mem_k3Rel_iff _).mp (hf rows hrows)
    have hl : (fun j : Fin 2 => rows j 0) = a := by funext j; fin_cases j <;> rfl
    have hr : (fun j : Fin 2 => rows j 1) = b := by funext j; fin_cases j <;> rfl
    simpa only [hl, hr] using hres
  have hcons (x y z : Fin 3) (hxz : x ≠ z) (hyz : y ≠ z) : f ![x, y] ≠ z := by
    have hconst : (![z, z] : Fin 2 → Fin 3) = fun _ => z := by funext j; fin_cases j <;> rfl
    have h := hneq ![x, y] ![z, z] hxz hyz
    rwa [hconst, hid z] at h
  have hdiag (x : Fin 3) : f ![x, x] = x := by
    have h : (![x, x] : Fin 2 → Fin 3) = fun _ => x := by funext j; fin_cases j <;> rfl
    rw [h]; exact hid x
  have hmem2 (x y : Fin 3) : f ![x, y] = x ∨ f ![x, y] = y := by
    by_cases hxy : x = y
    · subst hxy; exact Or.inl (hdiag x)
    · have hex : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
      obtain ⟨z, hxz, hyz⟩ := hex x y hxy
      have hfin3 : ∀ a b c v : Fin 3, a ≠ b → a ≠ c → b ≠ c → v ≠ c → v = a ∨ v = b := by decide
      exact hfin3 x y z (f ![x, y]) hxy hxz hyz (hcons x y z hxz hyz)
  have h01 := hmem2 0 1
  rcases h01 with h0 | h1
  · refine ⟨0, fun a => ?_⟩
    have h20 : f ![2, 0] = 2 := by
      have h := hneq ![0, 1] ![2, 0] (by decide) (by decide)
      rw [h0] at h
      exact (hmem2 2 0).resolve_right (Ne.symm h)
    have h12 : f ![1, 2] = 1 := by
      have h := hneq ![2, 0] ![1, 2] (by decide) (by decide)
      rw [h20] at h
      exact (hmem2 1 2).resolve_right (Ne.symm h)
    have h10 : f ![1, 0] = 1 := by
      have h := hneq ![0, 1] ![1, 0] (by decide) (by decide)
      rw [h0] at h
      exact (hmem2 1 0).resolve_right (Ne.symm h)
    have h02 : f ![0, 2] = 0 := by
      have h := hneq ![2, 0] ![0, 2] (by decide) (by decide)
      rw [h20] at h
      exact (hmem2 0 2).resolve_right (Ne.symm h)
    have h21 : f ![2, 1] = 2 := by
      have h := hneq ![1, 2] ![2, 1] (by decide) (by decide)
      rw [h12] at h
      exact (hmem2 2 1).resolve_right (Ne.symm h)
    have ha : a = ![a 0, a 1] := by funext j; fin_cases j <;> rfl
    rw [ha]
    have hd (x : Fin 3) : f ![x, x] = x := by
      have h : (![x, x] : Fin 2 → Fin 3) = fun _ => x := by funext j; fin_cases j <;> rfl
      rw [h]; exact hid x
    generalize a 0 = x; generalize a 1 = y
    fin_cases x <;> fin_cases y <;> simp [hd, h0, h02, h10, h12, h20, h21]
  · refine ⟨1, fun a => ?_⟩
    have h20 : f ![2, 0] = 0 := by
      have h12 : f ![1, 2] = 2 := by
        have h'' := hneq ![0, 1] ![1, 2] (by decide) (by decide)
        rw [h1] at h''
        exact (hmem2 1 2).resolve_left (Ne.symm h'')
      have h' := hneq ![1, 2] ![2, 0] (by decide) (by decide)
      rw [h12] at h'
      exact (hmem2 2 0).resolve_left (Ne.symm h')
    have h12 : f ![1, 2] = 2 := by
      have h := hneq ![0, 1] ![1, 2] (by decide) (by decide)
      rw [h1] at h
      exact (hmem2 1 2).resolve_left (Ne.symm h)
    have h10 : f ![1, 0] = 0 := by
      have h := hneq ![0, 1] ![1, 0] (by decide) (by decide)
      rw [h1] at h
      exact (hmem2 1 0).resolve_left (Ne.symm h)
    have h02 : f ![0, 2] = 2 := by
      have h := hneq ![2, 0] ![0, 2] (by decide) (by decide)
      rw [h20] at h
      exact (hmem2 0 2).resolve_left (Ne.symm h)
    have h21 : f ![2, 1] = 1 := by
      have h := hneq ![1, 2] ![2, 1] (by decide) (by decide)
      rw [h12] at h
      exact (hmem2 2 1).resolve_left (Ne.symm h)
    have ha : a = ![a 0, a 1] := by funext j; fin_cases j <;> rfl
    rw [ha]
    have hd (x : Fin 3) : f ![x, x] = x := by
      have h : (![x, x] : Fin 2 → Fin 3) = fun _ => x := by funext j; fin_cases j <;> rfl
      rw [h]; exact hid x
    generalize a 0 = x; generalize a 1 = y
    fin_cases x <;> fin_cases y <;> simp [hd, h1, h02, h10, h12, h20, h21]

private theorem k3_ternary_proj_zero {f : (Fin 3 → Fin 3) → Fin 3}
    (hf : IsPolymorphism f (langRelation k3Arity k3Sem ())) (hid : IsIdempotent f)
    (h012 : f ![0, 1, 2] = 0) : ∀ a : Fin 3 → Fin 3, f a = a 0 := by
  have hneq (a b : Fin 3 → Fin 3) (h : ∀ i : Fin 3, a i ≠ b i) : f a ≠ f b := by
    let rows : Fin 3 → Fin 2 → Fin 3 := fun i j => if j = 0 then a i else b i
    have hrows : ∀ i : Fin 3, rows i ∈ langRelation k3Arity k3Sem () := fun i =>
      (mem_k3Rel_iff _).mpr (h i)
    have hres := (mem_k3Rel_iff _).mp (hf rows hrows)
    have hl : (fun i : Fin 3 => rows i 0) = a := funext fun _ => rfl
    have hr : (fun i : Fin 3 => rows i 1) = b := funext fun _ => rfl
    simpa only [hl, hr] using hres
  have hminor (p : Fin 3 → Fin 2) : IsProjection (fun b : Fin 2 → Fin 3 => f (b ∘ p)) := by
    refine k3_binary_projection (fun rows hrows => ?_) (fun x => hid x)
    exact hf (fun i => rows (p i)) (fun i => hrows (p i))
  -- Minor `f ![x, x, y]` must be `x` (else `f ![2, 2, 0] = 0 = f ![0, 1, 2]`).
  have h12 : ∀ x y : Fin 3, f ![x, x, y] = x := by
    obtain ⟨j, hj⟩ := hminor ![0, 0, 1]
    fin_cases j
    · intro x y
      have h : (![x, y] : Fin 2 → Fin 3) ∘ ![0, 0, 1] = ![x, x, y] := by
        funext i; fin_cases i <;> rfl
      have hv := hj ![x, y]
      dsimp only at hv
      rw [h] at hv
      exact hv
    · exfalso
      have h : (![2, 0] : Fin 2 → Fin 3) ∘ ![0, 0, 1] = ![2, 2, 0] := by
        funext i; fin_cases i <;> rfl
      have hv : f ![2, 2, 0] = 0 := by
        have h' := hj ![2, 0]
        dsimp only at h'
        rw [h] at h'
        exact h'
      exact hneq ![0, 1, 2] ![2, 2, 0] (by intro i; fin_cases i <;> decide) (h012.trans hv.symm)
  -- Minor `f ![x, y, x]` must be `x` (else `f ![1, 0, 1] = 0 = f ![0, 1, 2]`).
  have h13 : ∀ x y : Fin 3, f ![x, y, x] = x := by
    obtain ⟨j, hj⟩ := hminor ![0, 1, 0]
    fin_cases j
    · intro x y
      have h : (![x, y] : Fin 2 → Fin 3) ∘ ![0, 1, 0] = ![x, y, x] := by
        funext i; fin_cases i <;> rfl
      have hv := hj ![x, y]
      dsimp only at hv
      rw [h] at hv
      exact hv
    · exfalso
      have h : (![1, 0] : Fin 2 → Fin 3) ∘ ![0, 1, 0] = ![1, 0, 1] := by
        funext i; fin_cases i <;> rfl
      have hv : f ![1, 0, 1] = 0 := by
        have h' := hj ![1, 0]
        dsimp only at h'
        rw [h] at h'
        exact h'
      exact hneq ![0, 1, 2] ![1, 0, 1] (by intro i; fin_cases i <;> decide) (h012.trans hv.symm)
  -- Minor `f ![y, x, x]` must be `y` (else `f ![1, 0, 0] = 0 = f ![0, 1, 2]`).
  have h23 : ∀ x y : Fin 3, f ![y, x, x] = y := by
    obtain ⟨j, hj⟩ := hminor ![1, 0, 0]
    fin_cases j
    · exfalso
      have h : (![0, 1] : Fin 2 → Fin 3) ∘ ![1, 0, 0] = ![1, 0, 0] := by
        funext i; fin_cases i <;> rfl
      have hv : f ![1, 0, 0] = 0 := by
        have h' := hj ![0, 1]
        dsimp only at h'
        rw [h] at h'
        exact h'
      exact hneq ![0, 1, 2] ![1, 0, 0] (by intro i; fin_cases i <;> decide) (h012.trans hv.symm)
    · intro x y
      have h : (![x, y] : Fin 2 → Fin 3) ∘ ![1, 0, 0] = ![y, x, x] := by
        funext i; fin_cases i <;> rfl
      have hv := hj ![x, y]
      dsimp only at hv
      rw [h] at hv
      exact hv
  intro a
  have ha : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
  rw [ha]
  by_cases h01 : a 0 = a 1
  · rw [← h01]; exact h12 (a 0) (a 2)
  · by_cases h02 : a 0 = a 2
    · rw [← h02]; exact h13 (a 0) (a 1)
    · by_cases h12' : a 1 = a 2
      · rw [← h12']; exact h23 (a 1) (a 0)
      · -- All three entries are pairwise distinct: compare with `![a 1, a 0, a 0]` and
        -- `![a 2, a 0, a 0]` to rule out `a 1` and `a 2`.
        have hny : f ![a 0, a 1, a 2] ≠ a 1 := by
          have h := hneq ![a 0, a 1, a 2] ![a 1, a 0, a 0] fun i => by
            fin_cases i
            · exact h01
            · exact Ne.symm h01
            · exact Ne.symm h02
          rwa [h23 (a 0) (a 1)] at h
        have hnz : f ![a 0, a 1, a 2] ≠ a 2 := by
          have h := hneq ![a 0, a 1, a 2] ![a 2, a 0, a 0] fun i => by
            fin_cases i
            · exact h02
            · exact Ne.symm h01
            · exact Ne.symm h02
          rwa [h23 (a 0) (a 2)] at h
        generalize a 0 = x at h01 h02 hny hnz ⊢
        generalize a 1 = y at h01 h12' hny hnz ⊢
        generalize a 2 = z at h02 h12' hny hnz ⊢
        generalize f ![x, y, z] = v at hny hnz ⊢
        fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases v <;> simp_all

private theorem k3_ternary_projection {f : (Fin 3 → Fin 3) → Fin 3}
    (hf : IsPolymorphism f (langRelation k3Arity k3Sem ())) (hid : IsIdempotent f) :
    IsProjection f := by
  cases hv : f ![0, 1, 2] using Fin.cases with
  | zero =>
    exact ⟨0, k3_ternary_proj_zero hf hid hv⟩
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      -- `f ![0, 1, 2] = 1`; swap values `0` and `1` via an automorphism of `K_3` or swap inputs!
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let g : (Fin 3 → Fin 3) → Fin 3 := fun a => τ (f (τ ∘ a ∘ τ))
      have hτ_pol (x y : Fin 3) (h : x ≠ y) : τ x ≠ τ y := τ.injective.ne h
      have hg : IsPolymorphism g (langRelation k3Arity k3Sem ()) := by
        intro rows hrows
        have hrows' : ∀ j : Fin 3, (fun k => τ (rows (τ j) k)) ∈
            langRelation k3Arity k3Sem () := fun j =>
          (mem_k3Rel_iff _).mpr (hτ_pol _ _ ((mem_k3Rel_iff _).mp (hrows (τ j))))
        have hres := (mem_k3Rel_iff _).mp (hf _ hrows')
        exact (mem_k3Rel_iff _).mpr (hτ_pol _ _ hres)
      have hgid : IsIdempotent g := fun x => by
        change τ (f (fun _ => τ x)) = x
        rw [hid (τ x), Equiv.swap_apply_self]
      have hg0 : g ![0, 1, 2] = 0 := by
        have h : τ ∘ (![0, 1, 2] : Fin 3 → Fin 3) ∘ τ = ![0, 1, 2] := by
          funext k; fin_cases k <;> rfl
        change τ (f (τ ∘ ![0, 1, 2] ∘ τ)) = 0
        rw [h, hv]; rfl
      have hgproj := k3_ternary_proj_zero hg hgid hg0
      refine ⟨1, fun a => ?_⟩
      have h := congrArg τ (hgproj (τ ∘ a ∘ τ))
      have h1 : τ ∘ (τ ∘ a ∘ τ) ∘ τ = a := by funext k; simp [Function.comp_def, τ]
      simpa only [g, h1, Equiv.swap_apply_self, Function.comp_apply, τ,
        Equiv.swap_apply_left] using h
    | succ j =>
      fin_cases j
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      let g : (Fin 3 → Fin 3) → Fin 3 := fun a => τ (f (τ ∘ a ∘ τ))
      have hτ_pol (x y : Fin 3) (h : x ≠ y) : τ x ≠ τ y := τ.injective.ne h
      have hg : IsPolymorphism g (langRelation k3Arity k3Sem ()) := by
        intro rows hrows
        have hrows' : ∀ k : Fin 3, (fun r => τ (rows (τ k) r)) ∈
            langRelation k3Arity k3Sem () := fun k =>
          (mem_k3Rel_iff _).mpr (hτ_pol _ _ ((mem_k3Rel_iff _).mp (hrows (τ k))))
        have hres := (mem_k3Rel_iff _).mp (hf _ hrows')
        exact (mem_k3Rel_iff _).mpr (hτ_pol _ _ hres)
      have hgid : IsIdempotent g := fun x => by
        change τ (f (fun _ => τ x)) = x
        rw [hid (τ x), Equiv.swap_apply_self]
      have hg0 : g ![0, 1, 2] = 0 := by
        have h : τ ∘ (![0, 1, 2] : Fin 3 → Fin 3) ∘ τ = ![0, 1, 2] := by
          funext k; fin_cases k <;> rfl
        change τ (f (τ ∘ ![0, 1, 2] ∘ τ)) = 0
        rw [h, hv]; rfl
      have hgproj := k3_ternary_proj_zero hg hgid hg0
      refine ⟨2, fun a => ?_⟩
      have h := congrArg τ (hgproj (τ ∘ a ∘ τ))
      have h1 : τ ∘ (τ ∘ a ∘ τ) ∘ τ = a := by funext k; simp [Function.comp_def, τ]
      simpa only [g, h1, Equiv.swap_apply_self, Function.comp_apply, τ,
        Equiv.swap_apply_left] using h

/-- **Idempotent polymorphism clone of `K_3` (3-coloring) is a projection clone:** every
idempotent polymorphism of `(Fin 3, ≠)` of arbitrary finite arity `m` is a projection. -/
theorem k3_idemPol_isProjectionClone :
    IsProjectionClone (PolClone (langRelFamily k3Arity k3Sem)).idemClone := by
  intro m f ⟨hfPol, hfid⟩
  have hfK3 : IsPolymorphism f (langRelation k3Arity k3Sem ()) :=
    (mem_Pol_langRelFamily_iff k3Arity k3Sem f).mp hfPol ()
  -- Every ternary minor `b ↦ f (b ∘ p)` is a projection, hence `f (b ∘ p) = b (f p)`.
  have hminor (p : Fin m → Fin 3) (b : Fin 3 → Fin 3) : f (b ∘ p) = b (f p) := by
    have hpol3 : IsPolymorphism (fun c : Fin 3 → Fin 3 => f (c ∘ p))
        (langRelation k3Arity k3Sem ()) := fun rows hrows =>
      hfK3 (fun i => rows (p i)) (fun i => hrows (p i))
    obtain ⟨k, hk⟩ := k3_ternary_projection hpol3 (fun x => hfid x)
    have hfk : f p = k := by simpa only [Function.id_comp, id_eq] using hk id
    rw [hfk]
    exact hk b
  -- Indicator family `χ S` forms a principal ultrafilter on `Fin m`.
  let χ (S : Finset (Fin m)) : Fin m → Fin 3 := fun j => if j ∈ S then 1 else 0
  have hdisj (S T : Finset (Fin m)) (hST : Disjoint S T) :
      f (χ (S ∪ T)) = 1 ↔ f (χ S) = 1 ∨ f (χ T) = 1 := by
    let p : Fin m → Fin 3 := fun j => if j ∈ S then 0 else if j ∈ T then 1 else 2
    have hS : (![1, 0, 0] : Fin 3 → Fin 3) ∘ p = χ S := by
      funext j; by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [p, χ, hjS, hjT]
    have hT : (![0, 1, 0] : Fin 3 → Fin 3) ∘ p = χ T := by
      funext j
      by_cases hjS : j ∈ S
      · have hjT : j ∉ T := Finset.disjoint_left.mp hST hjS
        simp [p, χ, hjS, hjT]
      · by_cases hjT : j ∈ T <;> simp [p, χ, hjS, hjT]
    have hU : (![1, 1, 0] : Fin 3 → Fin 3) ∘ p = χ (S ∪ T) := by
      funext j; by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [p, χ, hjS, hjT]
    rw [← hU, ← hS, ← hT, hminor p ![1, 1, 0], hminor p ![1, 0, 0], hminor p ![0, 1, 0]]
    generalize f p = c
    fin_cases c <;> decide
  have hex_single : ∃ i : Fin m, f (χ {i}) = 1 := by
    by_contra hno
    have hzero (i : Fin m) : f (χ {i}) ≠ 1 := fun h => hno ⟨i, h⟩
    have hall (S : Finset (Fin m)) : f (χ S) ≠ 1 := by
      induction S using Finset.induction_on with
      | empty =>
        have h : χ ∅ = fun _ => 0 := funext fun _ => by simp [χ]
        rw [h, hfid 0]; decide
      | @insert i S hi ih =>
        have hdis : Disjoint ({i} : Finset (Fin m)) S := Finset.disjoint_singleton_left.mpr hi
        have hu : insert i S = {i} ∪ S := by ext x; simp
        rw [ne_eq, hu, hdisj {i} S hdis]
        rintro (h1 | h2)
        · exact hzero i h1
        · exact ih h2
    have huniv : χ Finset.univ = fun _ => 1 := funext fun _ => by simp [χ]
    exact hall Finset.univ (by rw [huniv, hfid 1])
  obtain ⟨i, hi⟩ := hex_single
  refine ⟨i, fun a => ?_⟩
  let S : Finset (Fin m) := Finset.univ.filter fun j => a j = a i
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hSu : S = {i} ∪ S.erase i := by
    ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp [hiS]
    · simp [hji]
  have hS1 : f (χ S) = 1 := by
    rw [hSu, hdisj {i} (S.erase i) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i S))]
    exact Or.inl hi
  let b : Fin 3 → Fin 3 := fun c => if c = a i then 1 else 0
  have hba : b ∘ a = χ S := by
    funext j; simp [b, χ, S]
  have hval : b (f a) = 1 := by
    rw [← hminor a b, hba]
    exact hS1
  dsimp only [b] at hval
  split_ifs at hval with h
  · exact h
  · exact absurd hval (by decide)

/-- The idempotent polymorphism clone of `K_3` (3-coloring) admits no Taylor (hence no WNU,
Siggers, Maltsev, majority, or semilattice) operation. -/
theorem k3_not_hasTaylor :
    ¬ (PolClone (langRelFamily k3Arity k3Sem)).idemClone.HasTaylor :=
  k3_idemPol_isProjectionClone.not_hasTaylor

/-- **Algebraic proof of NP-completeness of 3-Coloring (`K_3`):** deduced directly from
`k3_isCore`, `k3_idemPol_isProjectionClone`, and `npComplete_of_core_idemProjectionClone`. -/
theorem k3_npComplete :
    NPComplete (encCSP encUnit encNat) (FiniteCSPSAT k3Arity k3Sem) :=
  npComplete_of_core_idemProjectionClone encUnit k3Arity k3Sem k3_isCore
    k3_idemPol_isProjectionClone

/-! #### 2. Boolean 1-in-3-SAT (`OneHot3`): direct projection-clone NP-completeness -/

/-- The polymorphism clone of Boolean 1-in-3-SAT (`OneHot3`) consists solely of projections. -/
theorem oneHot3_pol_isProjectionClone :
    IsProjectionClone (PolClone (langRelFamily OneHot3.arity OneHot3.sem)) := by
  let C := PolClone (langRelFamily OneHot3.arity OneHot3.sem)
  have hmem (a : Fin 3 → Bool) :
      a ∈ langRelation OneHot3.arity OneHot3.sem () ↔
        ([a 0, a 1, a 2].count true == 1) = true := by
    change ([a 0, a 1, a 2].count true == 1) = true ↔ _
    rfl
  have hno_false : (fun _ : Fin 1 → Bool => false) ∉ C.ops 1 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      (fun _ => ![true, false, false]) (fun _ => (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  have hno_true : (fun _ : Fin 1 → Bool => true) ∉ C.ops 1 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      (fun _ => ![true, false, false]) (fun _ => (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  have hno_not : (fun a : Fin 1 → Bool => !(a 0)) ∉ C.ops 1 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      (fun _ => ![true, false, false]) (fun _ => (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  have hno_and : BooleanClone.andOp ∉ C.ops 2 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      ![![true, false, false], ![false, true, false]]
      (fun j => by fin_cases j <;> exact (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  have hno_or : BooleanClone.orOp ∉ C.ops 2 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      ![![true, false, false], ![false, true, false]]
      (fun j => by fin_cases j <;> exact (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  have hno_maj : Cslib.majority 3 ∉ C.ops 3 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      ![![true, false, false], ![false, true, false], ![false, false, true]]
      (fun j => by fin_cases j <;> exact (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  have hno_par : Cslib.parity 3 ∉ C.ops 3 := by
    intro h
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem _).mp h ()
      ![![true, false, false], ![false, true, false], ![false, false, true]]
      (fun j => by fin_cases j <;> exact (hmem _).mpr (by decide))
    exact absurd ((hmem _).mp hr) (by decide)
  intro m f hf
  cases m with
  | zero =>
    exfalso
    have hr := (mem_Pol_langRelFamily_iff OneHot3.arity OneHot3.sem f).mp hf ()
      (Fin.elim0 : Fin 0 → Fin 3 → Bool) (fun j => Fin.elim0 j)
    have h0 := (hmem _).mp hr
    have hfeq (k : Fin 3) :
        (fun j : Fin 0 => (Fin.elim0 : Fin 0 → Fin 3 → Bool) j k) = Fin.elim0 :=
      funext fun j => Fin.elim0 j
    simp only [hfeq] at h0
    cases hb : f Fin.elim0 <;> simp [hb] at h0
  | succ m =>
    have heu := C.toBooleanClone.essentiallyUnary_of_missing_generators
      (fun h => hno_and h.2) (fun h => hno_or h.2) (fun h => hno_maj h.2) (fun h => hno_par h.2)
      (Nat.succ_pos m) ⟨Nat.succ_pos m, hf⟩
    obtain ⟨i, u, hu⟩ := heu
    have hu_mem : (fun a : Fin 1 → Bool => u (a 0)) ∈ C.ops 1 := by
      have hdiag : (fun a : Fin 1 → Bool => f (fun _ => a 0)) ∈ C.ops 1 := C.diagonal hf
      have heq : (fun a : Fin 1 → Bool => f (fun _ => a 0)) = fun a => u (a 0) :=
        funext fun a => hu (fun _ => a 0)
      rwa [heq] at hdiag
    cases h0 : u false <;> cases h1 : u true
    · exact absurd (by convert hu_mem using 1; funext a; cases a 0 <;> simp [h0, h1]) hno_false
    · exact ⟨i, fun a => by rw [hu a]; cases a i <;> simp [h0, h1]⟩
    · exact absurd (by convert hu_mem using 1; funext a; cases a 0 <;> simp [h0, h1]) hno_not
    · exact absurd (by convert hu_mem using 1; funext a; cases a 0 <;> simp [h0, h1]) hno_true

/-- **Algebraic proof of NP-completeness of Boolean 1-in-3-SAT (`OneHot3`):** deduced directly
from `oneHot3_pol_isProjectionClone` and `npComplete_of_projectionClone`. -/
theorem oneHot3_npComplete :
    NPComplete (encCSP encUnit encNat) (FiniteCSPSAT OneHot3.arity OneHot3.sem) :=
  npComplete_of_projectionClone encUnit OneHot3.arity OneHot3.sem oneHot3_pol_isProjectionClone

/-! #### 3. A 3-element majority-polymorphism CSP on `Fin 3` (tractable via 3-consistency) -/

/-- Median operation on the 3-element chain `Fin 3`. -/
@[expose] def median3 (a : Fin 3 → Fin 3) : Fin 3 :=
  max (min (a 0) (a 1)) (min (max (a 0) (a 1)) (a 2))

/-- `median3` is a ternary majority polymorphism on `Fin 3`. -/
theorem median3_isMajority : IsMajority median3 := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

/-- Relation symbols for the 3-element order-and-reversal majority language on `Fin 3`:
`0` is `x ≤ y`, `1` is the order-reversing involution `x.val + y.val = 2`, and `2, 3, 4` are the
unary singletons `{0}`, `{1}`, `{2}`. -/
@[expose] def orderRev3Arity : Fin 5 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | _ => 1

/-- Semantics of the 3-element order-and-reversal majority language on `Fin 3`. -/
@[expose] def orderRev3Sem : Fin 5 → List (Fin 3) → Bool
  | ⟨0, _⟩, [x, y] => decide (x ≤ y)
  | ⟨1, _⟩, [x, y] => decide (x.val + y.val = 2)
  | ⟨2, _⟩, [x] => decide (x = 0)
  | ⟨3, _⟩, [x] => decide (x = 1)
  | ⟨4, _⟩, [x] => decide (x = 2)
  | _, _ => false

/-- `median3` is a polymorphism of the 3-element order-and-reversal CSP language. -/
theorem median3_mem_pol_orderRev3 :
    median3 ∈ Pol (langRelFamily orderRev3Arity orderRev3Sem) 3 := by
  rw [mem_Pol_langRelFamily_iff]
  intro r
  fin_cases r
  · intro a ha
    dsimp only [orderRev3Arity] at a ha ⊢
    have h0 : a 0 0 ≤ a 0 1 := of_decide_eq_true (ha 0)
    have h1 : a 1 0 ≤ a 1 1 := of_decide_eq_true (ha 1)
    have h2 : a 2 0 ≤ a 2 1 := of_decide_eq_true (ha 2)
    change decide (median3 (fun j => a j 0) ≤ median3 (fun j => a j 1)) = true
    rw [decide_eq_true_eq]
    unfold median3
    exact max_le_max (min_le_min h0 h1) (min_le_min (max_le_max h0 h1) h2)
  · intro a ha
    dsimp only [orderRev3Arity] at a ha ⊢
    have h0 : (a 0 0).val + (a 0 1).val = 2 := of_decide_eq_true (ha 0)
    have h1 : (a 1 0).val + (a 1 1).val = 2 := of_decide_eq_true (ha 1)
    have h2 : (a 2 0).val + (a 2 1).val = 2 := of_decide_eq_true (ha 2)
    change decide ((median3 (fun j => a j 0)).val + (median3 (fun j => a j 1)).val = 2) = true
    rw [decide_eq_true_eq]
    have hc0 : (fun j : Fin 3 => a j 0) = ![a 0 0, a 1 0, a 2 0] := by
      funext j; fin_cases j <;> rfl
    have hc1 : (fun j : Fin 3 => a j 1) = ![a 0 1, a 1 1, a 2 1] := by
      funext j; fin_cases j <;> rfl
    rw [hc0, hc1]
    have hmed_rev : ∀ x0 y0 x1 y1 x2 y2 : Fin 3,
        x0.val + y0.val = 2 → x1.val + y1.val = 2 → x2.val + y2.val = 2 →
        (median3 ![x0, x1, x2]).val + (median3 ![y0, y1, y2]).val = 2 := by decide
    exact hmed_rev (a 0 0) (a 0 1) (a 1 0) (a 1 1) (a 2 0) (a 2 1) h0 h1 h2
  · intro a ha
    dsimp only [orderRev3Arity] at a ha ⊢
    have h : (fun j : Fin 3 => a j 0) = fun _ => 0 := funext fun j => of_decide_eq_true (ha j)
    change decide (median3 (fun j => a j 0) = 0) = true
    rw [h, median3_isMajority.isIdempotent]; rfl
  · intro a ha
    dsimp only [orderRev3Arity] at a ha ⊢
    have h : (fun j : Fin 3 => a j 0) = fun _ => 1 := funext fun j => of_decide_eq_true (ha j)
    change decide (median3 (fun j => a j 0) = 1) = true
    rw [h, median3_isMajority.isIdempotent]; rfl
  · intro a ha
    dsimp only [orderRev3Arity] at a ha ⊢
    have h : (fun j : Fin 3 => a j 0) = fun _ => 2 := funext fun j => of_decide_eq_true (ha j)
    change decide (median3 (fun j => a j 0) = 2) = true
    rw [h, median3_isMajority.isIdempotent]; rfl

/-- The 3-element order-and-reversal majority CSP is in native `P`. -/
theorem orderRev3_mem_P :
    FiniteCSPSAT orderRev3Arity orderRev3Sem ∈
      P (encCSP ((⟨Fin.val, Fin.val_injective⟩ : Fin 5 ↪ ℕ).trans encNat) encNat) :=
  FiniteCSPSAT.mem_P_of_majority _ orderRev3Arity orderRev3Sem
    median3_mem_pol_orderRev3 median3_isMajority

/-! #### 4. A 3-element semilattice-polymorphism CSP on `Fin 3` (tractable via arc consistency) -/

/-- Binary minimum semilattice operation on `Fin 3`. -/
@[expose] def min3 (a : Fin 2 → Fin 3) : Fin 3 := min (a 0) (a 1)

/-- `min3` is a semilattice (2-ary WNU) operation on `Fin 3`. -/
theorem min3_isSemilattice : IsSemilattice min3 :=
  ⟨fun x => min_self x, fun x y => min_comm x y, fun x y z => min_assoc x y z⟩

/-- Relation symbols for a 3-element Horn-like semilattice language on `Fin 3`:
`0` is `min(x, y) ≤ z`, and `1, 2, 3` are the unary singletons `{0}`, `{1}`, `{2}`. -/
@[expose] def horn3Arity : Fin 4 → ℕ
  | ⟨0, _⟩ => 3
  | _ => 1

/-- Semantics of the 3-element semilattice CSP language on `Fin 3`. -/
@[expose] def horn3Sem : Fin 4 → List (Fin 3) → Bool
  | ⟨0, _⟩, [x, y, z] => decide (min x y ≤ z)
  | ⟨1, _⟩, [x] => decide (x = 0)
  | ⟨2, _⟩, [x] => decide (x = 1)
  | ⟨3, _⟩, [x] => decide (x = 2)
  | _, _ => false

/-- `min3` is a polymorphism of the 3-element Horn-like semilattice CSP language. -/
theorem min3_mem_pol_horn3 :
    min3 ∈ Pol (langRelFamily horn3Arity horn3Sem) 2 := by
  rw [mem_Pol_langRelFamily_iff]
  intro r
  fin_cases r
  · intro a ha
    dsimp only [horn3Arity] at a ha ⊢
    have h0 : min (a 0 0) (a 0 1) ≤ a 0 2 := of_decide_eq_true (ha 0)
    have h1 : min (a 1 0) (a 1 1) ≤ a 1 2 := of_decide_eq_true (ha 1)
    change decide (min (min (a 0 0) (a 1 0)) (min (a 0 1) (a 1 1)) ≤ min (a 0 2) (a 1 2)) = true
    rw [decide_eq_true_eq]
    have hcomm : min (min (a 0 0) (a 1 0)) (min (a 0 1) (a 1 1)) =
        min (min (a 0 0) (a 0 1)) (min (a 1 0) (a 1 1)) := by
      simp only [min_assoc, min_left_comm]
    rw [hcomm]
    exact min_le_min h0 h1
  · intro a ha
    dsimp only [horn3Arity] at a ha ⊢
    have h : (fun j : Fin 2 => a j 0) = fun _ => 0 := funext fun j => of_decide_eq_true (ha j)
    change decide (min3 (fun j => a j 0) = 0) = true
    rw [h, min3_isSemilattice.1]; rfl
  · intro a ha
    dsimp only [horn3Arity] at a ha ⊢
    have h : (fun j : Fin 2 => a j 0) = fun _ => 1 := funext fun j => of_decide_eq_true (ha j)
    change decide (min3 (fun j => a j 0) = 1) = true
    rw [h, min3_isSemilattice.1]; rfl
  · intro a ha
    dsimp only [horn3Arity] at a ha ⊢
    have h : (fun j : Fin 2 => a j 0) = fun _ => 2 := funext fun j => of_decide_eq_true (ha j)
    change decide (min3 (fun j => a j 0) = 2) = true
    rw [h, min3_isSemilattice.1]; rfl

/-- The 3-element semilattice CSP is in native `P`. -/
theorem horn3_mem_P :
    FiniteCSPSAT horn3Arity horn3Sem ∈
      P (encCSP ((⟨Fin.val, Fin.val_injective⟩ : Fin 4 ↪ ℕ).trans encNat) encNat) :=
  FiniteCSPSAT.mem_P_of_semilattice _ horn3Arity horn3Sem min3_mem_pol_horn3 min3_isSemilattice

/-! #### 5. A 3-element affine / Maltsev CSP on `ZMod 3` -/

/-- Arity of the ternary affine equation `x + y + z = c` over `ZMod 3`. -/
@[expose] def affine3Arity (_ : ZMod 3) : ℕ := 3

/-- Semantics of the ternary linear equation `x + y + z = c` over `ZMod 3`. -/
@[expose] def affine3Sem (c : ZMod 3) : List (ZMod 3) → Bool
  | [x, y, z] => decide (x + y + z = c)
  | _ => false

/-- The affine Maltsev operation `x - y + z` preserves every ternary linear equation over
`ZMod 3`. -/
theorem affineMaltsev_mem_pol_affine3 :
    affineMaltsev (ZMod 3) ∈ Pol (langRelFamily affine3Arity affine3Sem) 3 := by
  rw [mem_Pol_langRelFamily_iff]
  intro c a ha
  dsimp only [affine3Arity] at a ha ⊢
  have h0 : a 0 0 + a 0 1 + a 0 2 = c := of_decide_eq_true (ha 0)
  have h1 : a 1 0 + a 1 1 + a 1 2 = c := of_decide_eq_true (ha 1)
  have h2 : a 2 0 + a 2 1 + a 2 2 = c := of_decide_eq_true (ha 2)
  change decide (affineMaltsev (ZMod 3) (fun j => a j 0) +
    affineMaltsev (ZMod 3) (fun j => a j 1) +
    affineMaltsev (ZMod 3) (fun j => a j 2) = c) = true
  rw [decide_eq_true_eq]
  unfold affineMaltsev
  have hring : (a 0 0 - a 1 0 + a 2 0) + (a 0 1 - a 1 1 + a 2 1) + (a 0 2 - a 1 2 + a 2 2) =
      (a 0 0 + a 0 1 + a 0 2) - (a 1 0 + a 1 1 + a 1 2) + (a 2 0 + a 2 1 + a 2 2) := by ring
  rw [hring, h0, h1, h2, sub_self, zero_add]

/-- The affine linear-equation CSP over `ZMod 3` admits Maltsev, 4-ary Siggers, 6-ary Siggers,
4-ary WNU, and Taylor polymorphisms in its idempotent polymorphism clone. -/
theorem affine3_algebraic_identities :
    let C := (PolClone (langRelFamily affine3Arity affine3Sem)).idemClone
    C.HasMaltsev ∧ C.HasSiggers4 ∧ C.HasSiggers6 ∧ C.HasWNU ∧ C.HasTaylor := by
  let C := (PolClone (langRelFamily affine3Arity affine3Sem)).idemClone
  have hm : affineMaltsev (ZMod 3) ∈ C.ops 3 :=
    ⟨affineMaltsev_mem_pol_affine3, (affineMaltsev_isMaltsev (ZMod 3)).isIdempotent⟩
  have hMalt : C.HasMaltsev := ⟨affineMaltsev (ZMod 3), hm, affineMaltsev_isMaltsev (ZMod 3)⟩
  have hSig4 : C.HasSiggers4 := Clone.hasSiggers4_of_hasMaltsev hMalt
  have hSig6 : C.HasSiggers6 := Clone.hasSiggers6_of_hasSiggers4 hSig4
  have hWNU : C.HasWNU := by
    obtain ⟨hwC, hwnu⟩ := affineMaltsev_generates_wnu hm
    exact ⟨Fintype.card (ZMod 3) + 1, _, hwC, hwnu⟩
  exact ⟨hMalt, hSig4, hSig6, hWNU, hSig4.hasTaylor⟩

end Cslib.Complexity.CSP
