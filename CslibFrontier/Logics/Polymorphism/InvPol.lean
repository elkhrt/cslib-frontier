module

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Primitive Positive Definability and the Inv–Pol Correspondence

Formalizes primitive positive (pp) formulas over arbitrary finite relational signatures and proves
the Galois correspondence between primitive positive definability and polymorphism preservation on
finite domains: a finitary relation is primitively positively definable from a finite family of
relations if and only if it is preserved by every polymorphism of that family.

## Main definitions

* `CslibFrontier.Logics.Polymorphism.PPAtom`: atomic formulas (relations, equalities, falsum).
* `CslibFrontier.Logics.Polymorphism.PPFormula`: existentially quantified conjunctions of atoms.
* `CslibFrontier.Logics.Polymorphism.IsPPDefinable`: primitive positive definability predicate.

## Main results

* `CslibFrontier.Logics.Polymorphism.isPPDefinable_iff_preserved_by_pol`: a relation on a finite
  domain is primitively positively definable from a finite signature of relations if and only if
  every polymorphism of those relations preserves it.
-/

public section

universe u v

namespace CslibFrontier.Logics.Polymorphism

open Cslib.Logic

/-- An atomic formula in a primitive positive formula over signature `σ` with `m` variables. -/
inductive PPAtom (σ : Type u) (arity : σ → ℕ) (m : ℕ) where
  /-- Relation symbol applied to a tuple of variable indices. -/
  | rel (r : σ) (vars : Fin (arity r) → Fin m)
  /-- Equality between two variables. -/
  | eq (i j : Fin m)
  /-- Falsum `⊥`. -/
  | bot

/-- Satisfaction of an atomic formula under a variable assignment `v : Fin m → D`. -/
def PPAtom.Holds {σ : Type u} {arity : σ → ℕ} {D : Type v} {m : ℕ}
    (Γ : ∀ r : σ, Set (Fin (arity r) → D)) (v : Fin m → D) : PPAtom σ arity m → Prop
  | .rel r vars => (v ∘ vars) ∈ Γ r
  | .eq i j => v i = v j
  | .bot => False

/-- A primitive positive `σ`-formula with `k` free variables and `extraVars` existentially
quantified variables. -/
structure PPFormula (σ : Type u) (arity : σ → ℕ) (k : ℕ) where
  /-- Number of existentially quantified variables. -/
  extraVars : ℕ
  /-- Finite conjunction of atomic formulas. -/
  atoms : List (PPAtom σ arity (k + extraVars))

/-- The `k`-ary relation defined by a primitive positive formula `φ` over `Γ`. -/
def PPFormula.eval {σ : Type u} {arity : σ → ℕ} {D : Type v} {k : ℕ}
    (Γ : ∀ r : σ, Set (Fin (arity r) → D)) (φ : PPFormula σ arity k) : Set (Fin k → D) :=
  {a | ∃ e : Fin φ.extraVars → D, ∀ atom ∈ φ.atoms, atom.Holds Γ (Fin.append a e)}

/-- A `k`-ary relation `R` is primitively positively definable over `Γ`. -/
def IsPPDefinable {σ : Type u} {arity : σ → ℕ} {D : Type v} {k : ℕ}
    (Γ : ∀ r : σ, Set (Fin (arity r) → D)) (R : Set (Fin k → D)) : Prop :=
  ∃ φ : PPFormula σ arity k, φ.eval Γ = R

/-- Satisfaction of a relation atom. -/
theorem PPAtom.holds_rel {σ : Type u} {arity : σ → ℕ} {D : Type v} {m : ℕ}
    {Γ : ∀ r : σ, Set (Fin (arity r) → D)} {v : Fin m → D} {r : σ} {vars : Fin (arity r) → Fin m} :
    (PPAtom.rel r vars).Holds Γ v ↔ (v ∘ vars) ∈ Γ r :=
  Iff.rfl

/-- Satisfaction of an equality atom. -/
theorem PPAtom.holds_eq {σ : Type u} {arity : σ → ℕ} {D : Type v} {m : ℕ}
    {Γ : ∀ r : σ, Set (Fin (arity r) → D)} {v : Fin m → D} {i j : Fin m} :
    (PPAtom.eq i j).Holds Γ v ↔ v i = v j :=
  Iff.rfl

/-- Satisfaction of falsum. -/
theorem PPAtom.holds_bot {σ : Type u} {arity : σ → ℕ} {D : Type v} {m : ℕ}
    {Γ : ∀ r : σ, Set (Fin (arity r) → D)} {v : Fin m → D} :
    (PPAtom.bot : PPAtom σ arity m).Holds Γ v ↔ False :=
  Iff.rfl

/-- Membership in the relation defined by a primitive positive formula. -/
theorem PPFormula.mem_eval_iff {σ : Type u} {arity : σ → ℕ} {D : Type v} {k : ℕ}
    {Γ : ∀ r : σ, Set (Fin (arity r) → D)} {φ : PPFormula σ arity k} {a : Fin k → D} :
    a ∈ φ.eval Γ ↔ ∃ e : Fin φ.extraVars → D, ∀ atom ∈ φ.atoms, atom.Holds Γ (Fin.append a e) :=
  Iff.rfl

/-- Characterization of primitive positive definability. -/
theorem isPPDefinable_iff {σ : Type u} {arity : σ → ℕ} {D : Type v} {k : ℕ}
    {Γ : ∀ r : σ, Set (Fin (arity r) → D)} {R : Set (Fin k → D)} :
    IsPPDefinable Γ R ↔ ∃ φ : PPFormula σ arity k, φ.eval Γ = R :=
  Iff.rfl

/-- Over a finite relational signature on a finite domain, a relation `R` is primitively positively
definable from `Γ` if and only if every positive-arity polymorphism of `Γ` preserves `R`. -/
theorem isPPDefinable_iff_preserved_by_pol {σ : Type u} [Finite σ] {arity : σ → ℕ}
    {D : Type v} [Finite D] (Γ : ∀ r : σ, Set (Fin (arity r) → D)) {k : ℕ} (R : Set (Fin k → D)) :
    IsPPDefinable Γ R ↔
      ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → D) → D), (∀ r : σ, Cslib.Logic.IsPolymorphism f (Γ r)) →
        Cslib.Logic.IsPolymorphism f R := by
  classical
  constructor
  · rintro ⟨φ, rfl⟩ n hn f hf a ha
    choose e he using ha
    refine ⟨fun idx => f (fun j => e j idx), fun atom hatom => ?_⟩
    have hcomb : Fin.append (fun i => f (fun j => a j i)) (fun idx => f (fun j => e j idx)) =
        fun x => f (fun j => Fin.append (a j) (e j) x) := by
      funext x
      refine Fin.addCases (fun i => ?_) (fun idx => ?_) x <;> simp
    rw [hcomb]
    cases atom with
    | rel r vars =>
      exact hf r (fun j => Fin.append (a j) (e j) ∘ vars) (fun j => he j _ hatom)
    | eq i j =>
      exact congrArg f (funext fun t => he t _ hatom)
    | bot =>
      exact he ⟨0, hn⟩ _ hatom
  · intro hpres
    by_cases hR : R.Nonempty
    · let _ : Fintype D := Fintype.ofFinite D
      let _ : Fintype σ := Fintype.ofFinite σ
      let m : ℕ := Fintype.card R
      have hm_pos : 0 < m := by
        obtain ⟨t, ht⟩ := hR
        exact Fintype.card_pos_iff.mpr ⟨⟨t, ht⟩⟩
      let eR : Fin m ≃ R := (Fintype.equivFin R).symm
      let N : ℕ := Fintype.card (Fin m → D)
      let eV : Fin N ≃ (Fin m → D) := (Fintype.equivFin (Fin m → D)).symm
      let proj : Fin k → Fin m → D := fun i j => (eR j).1 i
      let eqAtoms : List (PPAtom σ arity (k + N)) :=
        (List.finRange k).map fun i => PPAtom.eq (Fin.castAdd N i) (Fin.natAdd k (eV.symm (proj i)))
      let relAtomsFor (r : σ) : List (PPAtom σ arity (k + N)) :=
        let valid := (Finset.univ : Finset (Fin (arity r) → Fin m → D)).filter
          fun w => ∀ j : Fin m, (fun l => w l j) ∈ Γ r
        valid.toList.map fun w => PPAtom.rel r (fun l => Fin.natAdd k (eV.symm (w l)))
      let relAtoms : List (PPAtom σ arity (k + N)) :=
        (Finset.univ : Finset σ).toList.flatMap relAtomsFor
      let φ : PPFormula σ arity k := ⟨N, eqAtoms ++ relAtoms⟩
      refine ⟨φ, ?_⟩
      ext a
      constructor
      · rintro ⟨e, he⟩
        let f : (Fin m → D) → D := fun g => e (eV.symm g)
        have hf : ∀ r : σ, Cslib.Logic.IsPolymorphism f (Γ r) := by
          intro r u hu
          let w : Fin (arity r) → Fin m → D := fun l j => u j l
          have hw_mem : PPAtom.rel r (fun l => Fin.natAdd k (eV.symm (w l))) ∈ φ.atoms := by
            refine List.mem_append_right eqAtoms ?_
            refine List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), ?_⟩
            refine List.mem_map.mpr ⟨w, ?_, rfl⟩
            exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hu⟩)
          have hholds := he _ hw_mem
          have hfun : (Fin.append a e ∘ fun l => Fin.natAdd k (eV.symm (w l))) =
              fun l => f (fun j => u j l) := by
            funext l
            simp [Function.comp, Fin.append, Fin.addCases, f, w]
          change (Fin.append a e ∘ fun l => Fin.natAdd k (eV.symm (w l))) ∈ Γ r at hholds
          rwa [hfun] at hholds
        have hfa : (fun i => f (fun j => (eR j).1 i)) ∈ R :=
          hpres m hm_pos f hf (fun j => (eR j).1) (fun j => (eR j).2)
        have heq_a : (fun i => f (fun j => (eR j).1 i)) = a := by
          funext i
          have hi_mem : PPAtom.eq (Fin.castAdd N i) (Fin.natAdd k (eV.symm (proj i))) ∈ φ.atoms :=
            List.mem_append_left relAtoms
              (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          have hholds := he _ hi_mem
          change Fin.append a e (Fin.castAdd N i) =
            Fin.append a e (Fin.natAdd k (eV.symm (proj i))) at hholds
          rw [Fin.append_left, Fin.append_right] at hholds
          simpa [f, proj] using hholds.symm
        rwa [heq_a] at hfa
      · intro ha
        let j : Fin m := eR.symm ⟨a, ha⟩
        refine ⟨fun idx => eV idx j, fun atom hatom => ?_⟩
        rcases List.mem_append.mp hatom with heq | hrel
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp heq
          change Fin.append a (fun idx => eV idx j) (Fin.castAdd N i) =
            Fin.append a (fun idx => eV idx j) (Fin.natAdd k (eV.symm (proj i)))
          rw [Fin.append_left, Fin.append_right]
          simp [proj, j]
        · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
          have hw' := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2 j
          have hfun : (Fin.append a (fun idx => eV idx j) ∘
              fun l => Fin.natAdd k (eV.symm (w l))) = fun l => w l j := by
            funext l
            change Fin.append a (fun idx => eV idx j) (Fin.natAdd k (eV.symm (w l))) = w l j
            rw [Fin.append_right]
            simp
          change (Fin.append a (fun idx => eV idx j) ∘
            fun l => Fin.natAdd k (eV.symm (w l))) ∈ Γ r
          rwa [hfun]
    · refine ⟨⟨0, [PPAtom.bot]⟩, ?_⟩
      ext a
      simp only [PPFormula.eval, Set.mem_ofPred_eq, List.mem_singleton, forall_eq, PPAtom.Holds,
        exists_const, false_iff]
      exact fun ha => hR ⟨a, ha⟩

end CslibFrontier.Logics.Polymorphism
