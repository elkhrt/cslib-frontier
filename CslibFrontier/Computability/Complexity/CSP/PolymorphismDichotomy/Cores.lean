/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Reductions
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.PolyTime.CSP.Gadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.OrderOfElement

/-!
# Endomorphisms, Cores, Retractions, and Constant-Expansion Reductions

This module develops the theory of finite-domain CSP cores and singleton constant expansions:

* Endomorphisms (`IsEndomorphism`) and cores (`IsCore`), together with closure of endomorphisms
  under composition, iteration, and finite-domain inversion (`IsEndomorphism.inv_isEndomorphism`).
* Existence of an idempotent core retraction (`exists_core_retraction`): every finite-domain
  constraint language `(arity, sem)` retracts onto a core language on `Set.range r` having the
  exact same satisfiable CSP instances.
* Singleton constant expansion (`expandConstants`, `arityConst`, `semConst`): expanding a
  constraint language `Γ` by all unary singleton relations `{d}` restricts its polymorphism clone
  precisely to the idempotent subclone `Idem(Pol(Γ))` (`pol_expandConstants`).
* Native polynomial-time constant-expansion reduction for cores
  (`polyTimeReducible_expandConstants_of_core`): for any finite-domain core `Γ`, `CSP(Γ_c)`
  reduces in native polynomial time to `CSP(Γ)` by pp-defining the automorphism tuple relation
  via Geiger–BKKR and eliminating equality constraints.

## Main definitions

* `Cslib.Complexity.CSP.IsEndomorphism`, `Cslib.Complexity.CSP.IsCore`,
  `Cslib.Complexity.CSP.restrictRelFamily`.
* `Cslib.Complexity.CSP.singletonRel`, `Cslib.Complexity.CSP.expandConstants`,
  `Cslib.Complexity.CSP.arityConst`, `Cslib.Complexity.CSP.semConst`.

## Main results

* `Cslib.Complexity.CSP.exists_core_retraction`: every finite-domain constraint language retracts
  onto a core with identical `FiniteCSPSAT`.
* `Cslib.Complexity.CSP.pol_expandConstants`:
  `Pol (expandConstants Γ) = (PolClone Γ).idemClone.ops`.
* `Cslib.Complexity.CSP.polyTimeReducible_expandConstants_of_core`: native polynomial-time
  reduction from the constant-expanded CSP of a finite-domain core back to the core.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Endomorphisms, cores, and retractions -/

/-- A unary polymorphism (endomorphism) of a constraint language `Γ`. -/
@[expose] def IsEndomorphism {D : Type*} (Γ : RelFamily D) (e : D → D) : Prop :=
  (fun a : Fin 1 → D => e (a 0)) ∈ Pol Γ 1

/-- A constraint language `Γ` is a **core** if every endomorphism of `Γ` is bijective. -/
@[expose] def IsCore {D : Type*} (Γ : RelFamily D) : Prop :=
  ∀ e : D → D, IsEndomorphism Γ e → Function.Bijective e

/-- The identity function is an endomorphism of every constraint language. -/
theorem isEndomorphism_id {D : Type*} (Γ : RelFamily D) : IsEndomorphism Γ id :=
  (PolClone Γ).projection 0

/-- Composition of endomorphisms is an endomorphism. -/
theorem IsEndomorphism.comp {D : Type*} {Γ : RelFamily D} {e₁ e₂ : D → D}
    (h₁ : IsEndomorphism Γ e₁) (h₂ : IsEndomorphism Γ e₂) :
    IsEndomorphism Γ (e₁ ∘ e₂) :=
  (PolClone Γ).comp h₁ (fun _ => h₂)

/-- Iterates of an endomorphism are endomorphisms. -/
theorem IsEndomorphism.iterate {D : Type*} {Γ : RelFamily D} {e : D → D}
    (he : IsEndomorphism Γ e) : ∀ n : ℕ, IsEndomorphism Γ e^[n]
  | 0 => isEndomorphism_id Γ
  | n + 1 => by
    rw [Function.iterate_succ']
    exact he.comp (he.iterate n)

/-- On a finite domain, the inverse of a bijective endomorphism is again an endomorphism
(as a finite iterate `e^[m - 1]`). -/
theorem IsEndomorphism.inv_isEndomorphism {D : Type*} [Finite D] {Γ : RelFamily D}
    {e : D → D} (he : IsEndomorphism Γ e) (hbij : Function.Bijective e) :
    IsEndomorphism Γ (Equiv.ofBijective e hbij).symm := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let σ : Equiv.Perm D := Equiv.ofBijective e hbij
  have hord : 0 < orderOf σ := orderOf_pos σ
  have hpow : σ ^ (orderOf σ - 1) = σ⁻¹ := by
    apply mul_right_cancel (b := σ)
    rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one, inv_mul_cancel]
  have hiter : ∀ k : ℕ, ((σ ^ k : Equiv.Perm D) : D → D) = e^[k] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext x
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, Function.iterate_succ_apply']
      change e (((σ ^ k : Equiv.Perm D) : D → D) x) = e (e^[k] x)
      rw [ih]
  have hcoe : ((σ⁻¹ : Equiv.Perm D) : D → D) = e^[orderOf σ - 1] := by
    rw [← hpow, hiter]
  change IsEndomorphism Γ ((σ⁻¹ : Equiv.Perm D) : D → D)
  rw [hcoe]
  exact he.iterate (orderOf σ - 1)

/-- Restrict a relation family `Γ` on `D` to a subtype `S : Set D`. -/
@[expose] def restrictRelFamily {D : Type*} (Γ : RelFamily D) (S : Set D) : RelFamily S :=
  fun k => {R | ∃ R₀ ∈ Γ k, R = {a : Fin k → S | (Subtype.val ∘ a) ∈ R₀}}

/-- **Existence of a core retraction:** every finite-domain constraint language `(arity, sem)`
admits an idempotent endomorphism `r` whose image `D_core = Set.range r` induces a core language
with the exact same satisfiable CSP instances. -/
theorem exists_core_retraction {D : Type*} [Finite D] {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ r : D → D,
      IsEndomorphism (langRelFamily arity sem) r ∧
      (∀ x, r (r x) = r x) ∧
      IsCore (restrictRelFamily (langRelFamily arity sem) (Set.range r)) ∧
      FiniteCSPSAT arity sem =
        FiniteCSPSAT arity (fun rel (l : List (Set.range r)) => sem rel (l.map Subtype.val)) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let Γ := langRelFamily arity sem
  let ends : Finset (D → D) := Finset.univ.filter fun e => IsEndomorphism Γ e
  have hne : ends.Nonempty := ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isEndomorphism_id Γ⟩⟩
  obtain ⟨e₀, he₀mem, hmin⟩ :=
    Finset.exists_min_image ends (fun e => (Finset.univ.image e).card) hne
  have he₀ : IsEndomorphism Γ e₀ := (Finset.mem_filter.mp he₀mem).2
  let T := Set.range e₀
  let f : T → T := fun x => ⟨e₀ x.1, ⟨x.1, rfl⟩⟩
  have hf_surj : Function.Surjective f := by
    have hcompMem : (e₀ ∘ e₀) ∈ ends :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀.comp he₀⟩
    have hsub : Finset.univ.image (e₀ ∘ e₀) ⊆ Finset.univ.image e₀ := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨e₀ x, Finset.mem_univ _, rfl⟩
    have heqImg : Finset.univ.image (e₀ ∘ e₀) = Finset.univ.image e₀ :=
      Finset.eq_of_subset_of_card_le hsub (hmin _ hcompMem)
    intro ⟨y, x, hxy⟩
    have hy : y ∈ Finset.univ.image (e₀ ∘ e₀) := by
      rw [heqImg]
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hxy⟩
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hy
    exact ⟨⟨e₀ z, ⟨z, rfl⟩⟩, Subtype.ext hz⟩
  have hf_bij : Function.Bijective f :=
    ⟨(Finite.injective_iff_surjective).mpr hf_surj, hf_surj⟩
  let σ : Equiv.Perm T := Equiv.ofBijective f hf_bij
  have hord : 0 < orderOf σ := orderOf_pos σ
  let r : D → D := e₀^[orderOf σ]
  have hr_end : IsEndomorphism Γ r := he₀.iterate (orderOf σ)
  have hf_iter : ∀ k : ℕ, ∀ x : T, ((σ ^ k : Equiv.Perm T) x).1 = e₀^[k] x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, Function.iterate_succ_apply']
      change e₀ (((σ ^ k : Equiv.Perm T) x).1) = e₀ (e₀^[k] x.1)
      rw [ih x]
  have hr_fix : ∀ y : T, r y.1 = y.1 := by
    intro y
    have h := hf_iter (orderOf σ) y
    rw [pow_orderOf_eq_one] at h
    exact h.symm
  have hr_range : Set.range r = T := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hpos : orderOf σ = (orderOf σ - 1) + 1 := (Nat.sub_add_cancel hord).symm
      have hstep : r x = e₀ (e₀^[orderOf σ - 1] x) := by
        change e₀^[orderOf σ] x = e₀ (e₀^[orderOf σ - 1] x)
        conv_lhs => rw [hpos]
        rw [Function.iterate_succ_apply']
      rw [hstep]
      exact ⟨_, rfl⟩
    · intro hy
      exact ⟨y, hr_fix ⟨y, hy⟩⟩
  have hr_idem : ∀ x, r (r x) = r x := fun x => hr_fix ⟨r x, hr_range ▸ ⟨x, rfl⟩⟩
  refine ⟨r, hr_end, hr_idem, ?_, ?_⟩
  · intro g hg
    have hsurj : Function.Surjective g := by
      let gFull : D → D := fun x => (g ⟨r x, ⟨x, rfl⟩⟩).1
      have hgFull_end : IsEndomorphism Γ gFull := by
        intro k R hR a ha
        let R' : Set (Fin k → Set.range r) := {b | (Subtype.val ∘ b) ∈ R}
        have hR' : R' ∈ restrictRelFamily Γ (Set.range r) k := ⟨R, hR, rfl⟩
        have ha' : ∀ j : Fin 1, (fun i => (⟨r (a j i), ⟨a j i, rfl⟩⟩ : Set.range r)) ∈ R' :=
          fun j => hr_end k R hR (fun _ => a j) (fun _ => ha j)
        exact hg k R' hR' (fun j i => ⟨r (a j i), ⟨a j i, rfl⟩⟩) ha'
      have hmem : gFull ∈ ends := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgFull_end⟩
      have hsub : Finset.univ.image gFull ⊆ Finset.univ.image e₀ := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        have hrg : (g ⟨r x, ⟨x, rfl⟩⟩).1 ∈ T := hr_range ▸ (g ⟨r x, ⟨x, rfl⟩⟩).2
        obtain ⟨z, hz⟩ := hrg
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩
      have heqImg : Finset.univ.image gFull = Finset.univ.image e₀ :=
        Finset.eq_of_subset_of_card_le hsub (hmin _ hmem)
      intro ⟨y, hy⟩
      have hyT : y ∈ Finset.univ.image gFull := by
        rw [heqImg]
        obtain ⟨z, hz⟩ := hr_range ▸ hy
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hyT
      exact ⟨⟨r x, ⟨x, rfl⟩⟩, Subtype.ext hx⟩
    exact ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
  · ext F
    simp only [FiniteCSPSAT, Set.mem_ofPred_eq]
    refine and_congr_right fun hw => ?_
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v => ⟨r (σ v), ⟨σ v, rfl⟩⟩, ?_⟩
      rw [PL.CSP.eval, List.all_eq_true]
      intro c hc
      have hcσ := (List.all_eq_true.mp hσ) c hc
      let scopeFn : Fin (arity c.rel) → ℕ :=
        fun i => c.scope[i.val]'(by have := hw c hc; omega)
      have hsc : List.ofFn scopeFn = c.scope :=
        List.ext_getElem (by simp [hw c hc]) fun _ _ _ => by simp [scopeFn]
      have ha : (σ ∘ scopeFn) ∈ langRelation arity sem c.rel := by
        change sem c.rel (List.ofFn (σ ∘ scopeFn)) = true
        rw [← List.map_ofFn, hsc]
        exact hcσ
      have hr := hr_end (arity c.rel) (langRelation arity sem c.rel)
        (langRelation_mem_langRelFamily arity sem c.rel) (fun _ => σ ∘ scopeFn) (fun _ => ha)
      change sem c.rel ((c.scope.map fun v => (⟨r (σ v), ⟨σ v, rfl⟩⟩ : Set.range r)).map
        Subtype.val) = true
      rw [List.map_map, ← hsc, List.map_ofFn]
      exact hr
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v => (σ v).1, ?_⟩
      simpa only [PL.CSP.eval, List.all_eq_true, Constraint.eval, List.map_map,
        Function.comp_def] using hσ

/-! ### Singleton constant expansion and core constant-expansion reduction -/

/-- The unary singleton relation `{d}` on `D`. -/
@[expose] def singletonRel {D : Type*} (d : D) : Set (Fin 1 → D) :=
  {a | a 0 = d}

/-- Expand a constraint language `Γ` by all unary singleton constant relations `{d}` (`d : D`). -/
@[expose] def expandConstants {D : Type*} (Γ : RelFamily D) : RelFamily D :=
  fun k => Γ k ∪ {R | ∃ h : k = 1, ∃ d : D, R = {a : Fin k → D | a ⟨0, by omega⟩ = d}}

/-- Expanding `Γ` by all unary constant relations selects precisely the idempotent
polymorphisms of `Γ`: `Pol (expandConstants Γ) = (PolClone Γ).idemClone.ops`. -/
theorem pol_expandConstants {D : Type*} (Γ : RelFamily D) :
    Pol (expandConstants Γ) = (PolClone Γ).idemClone.ops := by
  ext m f
  simp only [mem_Pol, expandConstants, Clone.idemClone, PolClone, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hf
    refine ⟨fun k R hR => hf k R (Or.inl hR), fun d => ?_⟩
    exact hf 1 (singletonRel d) (Or.inr ⟨rfl, d, rfl⟩) (fun _ _ => d) (fun _ => rfl)
  · rintro ⟨hf, hfid⟩ k R (hR | ⟨rfl, d, rfl⟩)
    · exact hf k R hR
    · intro a ha
      have hconst : (fun j : Fin m => a j ⟨0, by omega⟩) = fun _ => d := funext ha
      change f (fun j => a j ⟨0, by omega⟩) = d
      rw [hconst]
      exact hfid d

/-- Arity function for the constant-expanded alphabet `Rel ⊕ D`. -/
@[expose] def arityConst {D Rel : Type*} (arity : Rel → ℕ) : Rel ⊕ D → ℕ :=
  Sum.elim arity (fun _ => 1)

/-- Semantics for the constant-expanded alphabet `Rel ⊕ D`. -/
@[expose] def semConst {D Rel : Type*} [DecidableEq D] (sem : Rel → List D → Bool) :
    Rel ⊕ D → List D → Bool :=
  Sum.elim sem (fun d l => match l with | [x] => decide (x = d) | _ => false)

/-- The relation family of `(arityConst arity, semConst sem)` equals `expandConstants` of
`langRelFamily arity sem`. -/
theorem langRelFamily_expandConstants {D Rel : Type*} [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    langRelFamily (arityConst arity) (semConst sem) =
      expandConstants (langRelFamily arity sem) := by
  ext k R
  simp only [langRelFamily, expandConstants, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | inl r => exact Or.inl ⟨r, hs, rfl⟩
    | inr d =>
      have hk : k = 1 := hs.symm
      subst hk
      refine Or.inr ⟨rfl, d, ?_⟩
      ext a
      simp [semConst, List.ofFn_succ]
  · rintro (⟨r, hr, rfl⟩ | ⟨rfl, d, rfl⟩)
    · exact ⟨.inl r, hr, rfl⟩
    · refine ⟨.inr d, rfl, ?_⟩
      ext a
      simp [semConst, List.ofFn_succ]

/-- **Core constant-expansion theorem:** if `(arity, sem)` is a core on a finite nonempty domain
`D` (with finite nonempty `Rel`), then expanding the language by all singleton constants `{d}`
reduces in native polynomial time to the original CSP. -/
theorem polyTimeReducible_expandConstants_of_core {D : Type} [Finite D] [DecidableEq D]
    [Nonempty D] {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore (langRelFamily arity sem)) :
    PolyTimeReducible (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat)
      (FiniteCSPSAT (arityConst arity) (semConst sem)) (FiniteCSPSAT arity sem) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let q := Fintype.card D
  let eD : D ≃ Fin q := Fintype.equivFin D
  let Γ := langRelFamily arity sem
  let autRel : Set (Fin q → D) :=
    {t | ∃ e : D → D, IsEndomorphism Γ e ∧ ∀ i : Fin q, t i = e (eD.symm i)}
  have hautInv : autRel ∈ Inv (Pol Γ) q := by
    intro m f hf a ha
    choose e heEnd heEq using ha
    let e' : D → D := fun x => f (fun j => e j x)
    have he' : IsEndomorphism Γ e' := (PolClone Γ).comp hf heEnd
    refine ⟨e', he', fun i => ?_⟩
    exact congrArg f (funext fun j => heEq j i)
  have hautPP : PPDefinable Γ autRel := by
    change autRel ∈ PPClosure Γ q
    rw [← PPDefinable.inv_pol_eq_ppClosure]
    exact hautInv
  let gAut : PPEqGadget arity sem autRel :=
    Classical.choice ((ppDefinable_iff_nonempty_ppEqGadget arity sem autRel).mp hautPP)
  let base := q + gAut.numAux
  let r₀ : Rel := Classical.arbitrary Rel
  let reject : PL.CSP Rel ℕ := PL.CSP.malformedReject arity r₀
  let autG : PL.CSP Rel ℕ :=
    gAut.body.relabel (Sum.elim (fun i : Fin q => i.val) (fun j : Fin gAut.numAux => q + j.val))
  let autE : List (ℕ × ℕ) :=
    gAut.equalities.map fun p =>
      (Sum.elim (fun i : Fin q => i.val) (fun j : Fin gAut.numAux => q + j.val) p.1,
       Sum.elim (fun i : Fin q => i.val) (fun j : Fin gAut.numAux => q + j.val) p.2)
  let compileRaw (F : PL.CSP (Rel ⊕ D) ℕ) : PL.CSP Rel ℕ × List (ℕ × ℕ) :=
    let mainG : PL.CSP Rel ℕ := F.flatMap fun c =>
      c.rel.elim (fun r => [⟨r, c.scope.map (fun v => base + v)⟩]) (fun _ => [])
    let mainE : List (ℕ × ℕ) := F.flatMap fun c =>
      c.rel.elim (fun _ => []) (fun d => [(base + c.scope.getD 0 0, (eD d).val)])
    (autG ++ mainG, autE ++ mainE)
  let compile (F : PL.CSP (Rel ⊕ D) ℕ) : PL.CSP Rel ℕ :=
    if PL.CSP.validArity (arityConst arity) F then
      let raw := compileRaw F
      elimEqualities raw.1 raw.2
    else reject
  -- Step 1: Polynomial-time computability of `compile`.
  have hpoly : ComputableInPolyTime compile
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat) := by
    let encIn := encCSP (encSum encRel encD) encNat
    let encC := encConstraint (encSum encRel encD) encNat
    have hshift : ComputableInPolyTime (fun v : ℕ => base + v) encNat encNat :=
      ComputableInPolyTime.binary_add.comp ((const base).prod id')
    have hshiftList : ComputableInPolyTime (fun l : List ℕ => l.map (fun v => base + v))
        (encList encNat) (encList encNat) :=
      ComputableInPolyTime.map hshift
    have hrelOfPair : ComputableInPolyTime
        (fun x : PL.CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ => x.2.rel)
        (encPair encIn encC) (encSum encRel encD) := by fun_prop
    have hmainG : ComputableInPolyTime
        (fun F : PL.CSP (Rel ⊕ D) ℕ => F.flatMap fun c =>
          c.rel.elim (fun r => [⟨r, c.scope.map (fun v => base + v)⟩]) (fun _ => []))
        encIn (encCSP encRel encNat) := by
      refine flatMapWithInput (encA := encC) id' ?_
      refine sumElimWithInput (ea := encRel) (eb := encD) (eg := encPair encIn encC)
        (ed := encCSP encRel encNat)
        (left := fun x r => [⟨r, x.2.scope.map (fun v => base + v)⟩])
        (right := fun _ _ => [])
        hrelOfPair ?_ (const [])
      have hc : ComputableInPolyTime
          (fun p : (PL.CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ) × Rel =>
            (⟨p.2, p.1.2.scope.map (fun v => base + v)⟩ : Constraint Rel ℕ))
          (encPair (encPair encIn encC) encRel) (encConstraint encRel encNat) :=
        encConstraint_mk_polyTime (ComputableInPolyTime.snd _ _)
          (hshiftList.comp (by fun_prop))
      fun_prop
    have hmainE : ComputableInPolyTime
        (fun F : PL.CSP (Rel ⊕ D) ℕ => F.flatMap fun c =>
          c.rel.elim (fun _ => []) (fun d => [(base + c.scope.getD 0 0, (eD d).val)]))
        encIn (encList (encPair encNat encNat)) := by
      refine flatMapWithInput (encA := encC) id' ?_
      refine sumElimWithInput (ea := encRel) (eb := encD) (eg := encPair encIn encC)
        (ed := encList (encPair encNat encNat))
        (left := fun _ _ => [])
        (right := fun x d => [(base + x.2.scope.getD 0 0, (eD d).val)])
        hrelOfPair (const []) ?_
      have hv0 : ComputableInPolyTime
          (fun p : (PL.CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ) × D =>
            base + p.1.2.scope.getD 0 0)
          (encPair (encPair encIn encC) encD) encNat :=
        hshift.comp (listGetDWithInput (encA := encNat) (fallback := 0) (by fun_prop) (const 0))
      have hdIdx : ComputableInPolyTime
          (fun p : (PL.CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ) × D => (eD p.2).val)
          (encPair (encPair encIn encC) encD) encNat :=
        (of_finite fun d : D => (eD d).val).comp (ComputableInPolyTime.snd _ _)
      fun_prop
    have hraw : ComputableInPolyTime compileRaw encIn
        (encPair (encCSP encRel encNat) (encList (encPair encNat encNat))) :=
      (listAppend' (const autG) hmainG).prod (listAppend' (const autE) hmainE)
    exact (computableInPolyTime_validArity (encSum encRel encD) (arityConst arity)).ite
      ((computableInPolyTime_elimEqualities encRel).comp hraw) (const reject)
  -- Step 2: Semantic correctness of `compile`.
  refine ⟨compile, hpoly, fun F => ?_⟩
  dsimp only [compile]
  split_ifs with hv
  · have hw : F.WellFormed (arityConst arity) :=
      (PL.CSP.validArity_eq_true_iff (arityConst arity) F).mp hv
    have hwf_raw : (compileRaw F).1.WellFormed arity := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
        simpa [Constraint.relabel] using gAut.wellFormed d hd
      · obtain ⟨c₀, hc₀, hmem⟩ := List.mem_flatMap.mp h2
        cases hrel : c₀.rel with
        | inl r =>
          simp only [hrel, Sum.elim_inl, List.mem_singleton] at hmem
          subst hmem
          have hc₀w := hw c₀ hc₀
          simp only [hrel, arityConst, Sum.elim_inl] at hc₀w
          simpa [List.length_map] using hc₀w
        | inr d => simp [hrel] at hmem
    have hwf_out : (elimEqualities (compileRaw F).1 (compileRaw F).2).WellFormed arity :=
      wellFormed_elimEqualities arity _ _ hwf_raw
    rw [FiniteCSPSAT, FiniteCSPSAT, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      and_iff_right hw, and_iff_right hwf_out, satisfiable_elimEqualities_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      have hidMem : (fun i : Fin q => eD.symm i) ∈ autRel :=
        ⟨id, isEndomorphism_id Γ, fun _ => rfl⟩
      obtain ⟨bAut, hbAutBody, hbAutEq⟩ := (gAut.correct _).mp hidMem
      let τ : ℕ → D := fun x =>
        if h1 : x < q then eD.symm ⟨x, h1⟩
        else if h2 : x < base then bAut ⟨x - q, by omega⟩
        else σ (x - base)
      have hτ_const (i : Fin q) : τ i.val = eD.symm i := by simp [τ, i.isLt]
      have hτ_aux (j : Fin gAut.numAux) : τ (q + j.val) = bAut j := by
        have hnot1 : ¬ (q + j.val < q) := by omega
        have hlt2 : q + j.val < base := by omega
        simp [τ, hnot1, hlt2]
      have hτ_var (v : ℕ) : τ (base + v) = σ v := by
        have hnot1 : ¬ (base + v < q) := by omega
        have hnot2 : ¬ (base + v < base) := by omega
        simp [τ, hnot1, hnot2]
      have hcompAut : τ ∘ Sum.elim (fun i : Fin q => i.val)
          (fun j : Fin gAut.numAux => q + j.val) =
          Sum.elim (fun i : Fin q => eD.symm i) bAut := by
        funext x; cases x with
        | inl i => exact hτ_const i
        | inr j => exact hτ_aux j
      refine ⟨τ, ?_, ?_⟩
      · rw [PL.CSP.eval, List.all_append, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · change autG.eval sem τ = true
          rw [PL.CSP.eval_relabel, hcompAut]
          exact hbAutBody
        · rw [List.all_flatMap, List.all_eq_true]
          intro c hc
          have hcσ := (List.all_eq_true.mp hσ) c hc
          cases hrel : c.rel with
          | inl r =>
            simp only [Sum.elim_inl, List.all_cons, List.all_nil, Bool.and_true,
              Constraint.eval, List.map_map]
            have hmap : (fun x => τ (base + x)) = σ := funext hτ_var
            change sem r (c.scope.map (fun x => τ (base + x))) = true
            rw [hmap]
            simpa [Constraint.eval, hrel, semConst] using hcσ
          | inr _ => simp
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp h1
          have h1 := congrFun hcompAut p₀.1
          have h2 := congrFun hcompAut p₀.2
          exact h1.trans ((hbAutEq p₀ hp₀).trans h2.symm)
        · obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.mp h2
          cases hrel : c.rel with
          | inl _ => simp [hrel] at hpc
          | inr d =>
            simp only [hrel, Sum.elim_inr, List.mem_singleton] at hpc
            subst hpc
            have hcσ := (List.all_eq_true.mp hσ) c hc
            have hlen := hw c hc
            simp only [hrel, arityConst, Sum.elim_inr] at hlen
            obtain ⟨v, hv⟩ : ∃ v, c.scope = [v] := by
              cases hsc : c.scope with
              | nil => simp [hsc] at hlen
              | cons v tl =>
                cases tl with
                | nil => exact ⟨v, rfl⟩
                | cons _ _ => simp [hsc] at hlen
            have hσv : σ v = d := by
              simpa [Constraint.eval, hrel, hv, semConst] using hcσ
            simp only [hv, List.getD_cons_zero]
            rw [hτ_var, hτ_const, Equiv.symm_apply_apply, hσv]
    · rintro ⟨τ, hτG, hτE⟩
      rw [PL.CSP.eval, List.all_append, Bool.and_eq_true] at hτG
      have hcompAut : τ ∘ Sum.elim (fun i : Fin q => i.val)
          (fun j : Fin gAut.numAux => q + j.val) =
          Sum.elim (fun i : Fin q => τ i.val) (fun j : Fin gAut.numAux => τ (q + j.val)) := by
        funext x; cases x <;> rfl
      have hautBody : gAut.body.eval sem
          (Sum.elim (fun i : Fin q => τ i.val) (fun j : Fin gAut.numAux => τ (q + j.val))) =
          true := by
        have h : autG.eval sem τ = true := hτG.1
        rwa [PL.CSP.eval_relabel, hcompAut] at h
      have hautEq : ∀ p ∈ gAut.equalities,
          Sum.elim (fun i : Fin q => τ i.val) (fun j : Fin gAut.numAux => τ (q + j.val)) p.1 =
          Sum.elim (fun i : Fin q => τ i.val) (fun j : Fin gAut.numAux => τ (q + j.val)) p.2 := by
        intro p hp
        have h := hτE _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        have h1 := congrFun hcompAut p.1
        have h2 := congrFun hcompAut p.2
        exact h1.symm.trans (h.trans h2)
      obtain ⟨e, heEnd, heEq⟩ := (gAut.correct _).mpr ⟨_, hautBody, hautEq⟩
      have heBij : Function.Bijective e := hcore e heEnd
      let eInv := (Equiv.ofBijective e heBij).symm
      have heInvEnd : IsEndomorphism Γ eInv := heEnd.inv_isEndomorphism heBij
      let σ : ℕ → D := fun v => eInv (τ (base + v))
      refine ⟨σ, ?_⟩
      rw [PL.CSP.eval, List.all_eq_true]
      intro c hc
      cases hrel : c.rel with
      | inl r =>
        have hmainG := hτG.2
        rw [List.all_flatMap, List.all_eq_true] at hmainG
        have hcτ : sem r (c.scope.map fun v => τ (base + v)) = true := by
          simpa [hrel, Constraint.eval, List.map_map, Function.comp_def] using hmainG c hc
        have hlen : c.scope.length = arity r := by
          have := hw c hc
          simpa [hrel, arityConst] using this
        let scopeFn : Fin (arity r) → ℕ := fun i => c.scope[i.val]'(by omega)
        have hsc : List.ofFn scopeFn = c.scope :=
          List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [scopeFn]
        have ha : ((fun v => τ (base + v)) ∘ scopeFn) ∈ langRelation arity sem r := by
          change sem r (List.ofFn ((fun v => τ (base + v)) ∘ scopeFn)) = true
          rw [← List.map_ofFn, hsc]
          exact hcτ
        have hres := heInvEnd (arity r) (langRelation arity sem r)
          (langRelation_mem_langRelFamily arity sem r)
          (fun _ => (fun v => τ (base + v)) ∘ scopeFn) (fun _ => ha)
        change semConst sem c.rel (c.scope.map σ) = true
        rw [hrel, semConst, Sum.elim_inl, ← hsc, List.map_ofFn]
        exact hres
      | inr d =>
        have hlen : c.scope.length = 1 := by
          have := hw c hc
          simpa [hrel, arityConst] using this
        obtain ⟨v, hv⟩ : ∃ v, c.scope = [v] := by
          cases hsc : c.scope with
          | nil => simp [hsc] at hlen
          | cons v tl =>
            cases tl with
            | nil => exact ⟨v, rfl⟩
            | cons _ _ => simp [hsc] at hlen
        have hEq := hτE (base + c.scope.getD 0 0, (eD d).val)
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp [hrel]⟩))
        simp only [hv, List.getD_cons_zero] at hEq
        have heq_d : τ (base + v) = e d := by
          have h1 : τ (eD d).val = e (eD.symm (eD d)) := heEq (eD d)
          rw [Equiv.symm_apply_apply] at h1
          exact hEq.trans h1
        have hσv : σ v = d := by
          dsimp only [σ]
          rw [heq_d]
          exact (Equiv.ofBijective e heBij).symm_apply_apply d
        simp [Constraint.eval, hrel, hv, semConst, hσv]
  · have hnotw : ¬ F.WellFormed (arityConst arity) :=
      mt (PL.CSP.validArity_eq_true_iff (arityConst arity) F).mpr hv
    have hbad : ¬ reject.WellFormed arity := PL.CSP.not_wellFormed_malformedReject arity r₀
    simp [FiniteCSPSAT, hnotw, hbad]

end Cslib.Complexity.CSP
