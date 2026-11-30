module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.ModelTheory.Semantics

/-!
# Future Linear Temporal Logic and First-Order LTL Modulo Theories

Syntax and infinite-trace semantics of future Linear Temporal Logic (`LTLFormula`) over
`Cslib.ωSequence`, together with the first-order instantiation `LTLTFormula` modulo a
`FirstOrder.Language` structure (`Mathlib.ModelTheory.Semantics`).

## Main definitions

* `CslibFrontier.Logics.Temporal.LTLFormula`: future LTL formulas over an arbitrary atom type.
* `CslibFrontier.Logics.Temporal.LTLFormula.Satisfies`: satisfaction of an LTL formula on an
  infinite `Cslib.ωSequence` trace with respect to an atom evaluator.
* `CslibFrontier.Logics.Temporal.LTLTFormula`: LTL modulo a first-order language `L` over
  environment variables `X` and system variables `Y`, using `L.Formula (X ⊕ Y)` as atoms.
* `CslibFrontier.Logics.Temporal.LTLTFormula.Satisfies`: trace semantics of `LTLTFormula` in an
  `L.Structure M`.

## Main results

* `CslibFrontier.Logics.Temporal.LTLFormula.satisfies_map_iff`: substitution and abstraction
  transfer theorem linking satisfaction of `φ.map f` on an abstract trace to satisfaction of `φ`
  on a concrete trace whenever occurring atoms agree at every timestep.
* `CslibFrontier.Logics.Temporal.LTLFormula.satisfies_always_iff_and_next`,
  `CslibFrontier.Logics.Temporal.LTLFormula.satisfies_eventually_iff_or_next`,
  `CslibFrontier.Logics.Temporal.LTLFormula.satisfies_untilOp_iff_or_next`: one-step temporal
  expansion identities.
-/

public section

namespace CslibFrontier.Logics.Temporal

open Cslib FirstOrder

universe u v w₁ w₂ w₃ w₄

/-- Future Linear Temporal Logic (LTL) formulas over an arbitrary atomic proposition type `Atom`. -/
inductive LTLFormula (Atom : Type u) : Type u where
  /-- An atomic proposition. -/
  | atom (a : Atom) : LTLFormula Atom
  /-- Logical falsehood `⊥`. -/
  | falsum : LTLFormula Atom
  /-- Logical negation `¬φ`. -/
  | not (φ : LTLFormula Atom) : LTLFormula Atom
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : LTLFormula Atom) : LTLFormula Atom
  /-- Next-step modality `○ φ`. -/
  | next (φ : LTLFormula Atom) : LTLFormula Atom
  /-- Strong until modality `φ U ψ`. -/
  | untilOp (φ ψ : LTLFormula Atom) : LTLFormula Atom
  deriving DecidableEq

namespace LTLFormula

section Derived

variable {Atom Atom₁ Atom₂ : Type*}

/-- Logical truth `⊤ := ¬⊥`. -/
def verum : LTLFormula Atom := .not .falsum

/-- Logical disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : LTLFormula Atom) : LTLFormula Atom := .not (.and (.not φ) (.not ψ))

/-- Logical implication `φ → ψ := ¬φ ∨ ψ`. -/
def imp (φ ψ : LTLFormula Atom) : LTLFormula Atom := or (.not φ) ψ

/-- Logical bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : LTLFormula Atom) : LTLFormula Atom := .and (imp φ ψ) (imp ψ φ)

/-- Eventually modality `◇ φ := ⊤ U φ`. -/
def eventually (φ : LTLFormula Atom) : LTLFormula Atom := .untilOp verum φ

/-- Globally / always modality `□ φ := ¬ ◇ ¬ φ`. -/
def always (φ : LTLFormula Atom) : LTLFormula Atom := .not (eventually (.not φ))

/-- Release modality `φ R ψ := ¬(¬φ U ¬ψ)`. -/
def release (φ ψ : LTLFormula Atom) : LTLFormula Atom := .not (.untilOp (.not φ) (.not ψ))

/-- Finite conjunction over a list of LTL formulas. -/
def conjList : List (LTLFormula Atom) → LTLFormula Atom
  | [] => verum
  | φ :: φs => .and φ (conjList φs)

/-- Finite disjunction over a list of LTL formulas. -/
def disjList : List (LTLFormula Atom) → LTLFormula Atom
  | [] => .falsum
  | φ :: φs => or φ (disjList φs)

/-- Functorial renaming / substitution of atomic propositions in an LTL formula. -/
def map (f : Atom₁ → Atom₂) : LTLFormula Atom₁ → LTLFormula Atom₂
  | .atom a => .atom (f a)
  | .falsum => .falsum
  | .not φ => .not (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .next φ => .next (φ.map f)
  | .untilOp φ ψ => .untilOp (φ.map f) (ψ.map f)

/-- Predicate expressing that an atomic proposition `a` occurs syntactically in `φ`. -/
def Occurs (a : Atom) : LTLFormula Atom → Prop
  | .atom b => a = b
  | .falsum => False
  | .not φ => φ.Occurs a
  | .and φ ψ => φ.Occurs a ∨ ψ.Occurs a
  | .next φ => φ.Occurs a
  | .untilOp φ ψ => φ.Occurs a ∨ ψ.Occurs a

@[simp]
theorem map_atom (f : Atom₁ → Atom₂) (a : Atom₁) :
    (LTLFormula.atom a).map f = .atom (f a) := by rfl

@[simp]
theorem map_falsum (f : Atom₁ → Atom₂) :
    (LTLFormula.falsum : LTLFormula Atom₁).map f = .falsum := by rfl

@[simp]
theorem map_not (f : Atom₁ → Atom₂) (φ : LTLFormula Atom₁) :
    (LTLFormula.not φ).map f = .not (φ.map f) := by rfl

@[simp]
theorem map_and (f : Atom₁ → Atom₂) (φ ψ : LTLFormula Atom₁) :
    (LTLFormula.and φ ψ).map f = .and (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem map_next (f : Atom₁ → Atom₂) (φ : LTLFormula Atom₁) :
    (LTLFormula.next φ).map f = .next (φ.map f) := by rfl

@[simp]
theorem map_untilOp (f : Atom₁ → Atom₂) (φ ψ : LTLFormula Atom₁) :
    (LTLFormula.untilOp φ ψ).map f = .untilOp (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem map_verum (f : Atom₁ → Atom₂) : (verum : LTLFormula Atom₁).map f = verum := by rfl

@[simp]
theorem map_or (f : Atom₁ → Atom₂) (φ ψ : LTLFormula Atom₁) :
    (or φ ψ).map f = or (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem map_imp (f : Atom₁ → Atom₂) (φ ψ : LTLFormula Atom₁) :
    (imp φ ψ).map f = imp (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem map_iff (f : Atom₁ → Atom₂) (φ ψ : LTLFormula Atom₁) :
    (iff φ ψ).map f = iff (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem map_eventually (f : Atom₁ → Atom₂) (φ : LTLFormula Atom₁) :
    (eventually φ).map f = eventually (φ.map f) := by rfl

@[simp]
theorem map_always (f : Atom₁ → Atom₂) (φ : LTLFormula Atom₁) :
    (always φ).map f = always (φ.map f) := by rfl

@[simp]
theorem map_release (f : Atom₁ → Atom₂) (φ ψ : LTLFormula Atom₁) :
    (release φ ψ).map f = release (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem map_id (φ : LTLFormula Atom) : φ.map id = φ := by
  induction φ with
  | atom a => rfl
  | falsum => rfl
  | not φ ih => simp [map, ih]
  | and φ ψ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | next φ ih => simp [map, ih]
  | untilOp φ ψ ih₁ ih₂ => simp [map, ih₁, ih₂]

/-- Functorial composition law for `LTLFormula.map`. -/
theorem map_comp {Atom₃ : Type*} (g : Atom₂ → Atom₃) (f : Atom₁ → Atom₂)
    (φ : LTLFormula Atom₁) : (φ.map f).map g = φ.map (g ∘ f) := by
  induction φ with
  | atom a => rfl
  | falsum => rfl
  | not φ ih => simp [map, ih]
  | and φ ψ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | next φ ih => simp [map, ih]
  | untilOp φ ψ ih₁ ih₂ => simp [map, ih₁, ih₂]

end Derived

section Semantics

variable {Atom Atom₁ Atom₂ α β : Type*}

/-- Infinite-trace satisfaction of an LTL formula `φ` on `σ : ωSequence α` with respect to an
atomic proposition evaluator `eval : α → Atom → Prop`. -/
def Satisfies (eval : α → Atom → Prop) : ωSequence α → LTLFormula Atom → Prop
  | σ, .atom a => eval (σ 0) a
  | _, .falsum => False
  | σ, .not φ => ¬Satisfies eval σ φ
  | σ, .and φ ψ => Satisfies eval σ φ ∧ Satisfies eval σ ψ
  | σ, .next φ => Satisfies eval (σ.drop 1) φ
  | σ, .untilOp φ ψ => ∃ k : ℕ, Satisfies eval (σ.drop k) ψ ∧
      ∀ j : ℕ, j < k → Satisfies eval (σ.drop j) φ

@[simp]
theorem satisfies_atom (eval : α → Atom → Prop) (σ : ωSequence α) (a : Atom) :
    Satisfies eval σ (.atom a) ↔ eval (σ 0) a := by rfl

@[simp]
theorem satisfies_falsum (eval : α → Atom → Prop) (σ : ωSequence α) :
    Satisfies eval σ .falsum ↔ False := by rfl

@[simp]
theorem satisfies_verum (eval : α → Atom → Prop) (σ : ωSequence α) :
    Satisfies eval σ verum ↔ True := by
  simp [verum, Satisfies]

/-- Semantic characterization of negation. -/
theorem satisfies_not (eval : α → Atom → Prop) (σ : ωSequence α) (φ : LTLFormula Atom) :
    Satisfies eval σ (.not φ) ↔ ¬Satisfies eval σ φ := by rfl

/-- Semantic characterization of conjunction. -/
theorem satisfies_and (eval : α → Atom → Prop) (σ : ωSequence α) (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (.and φ ψ) ↔ Satisfies eval σ φ ∧ Satisfies eval σ ψ := by rfl

/-- Semantic characterization of disjunction. -/
theorem satisfies_or (eval : α → Atom → Prop) (σ : ωSequence α) (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (or φ ψ) ↔ Satisfies eval σ φ ∨ Satisfies eval σ ψ := by
  rw [or, satisfies_not, satisfies_and, satisfies_not, satisfies_not]
  tauto

/-- Semantic characterization of implication. -/
theorem satisfies_imp (eval : α → Atom → Prop) (σ : ωSequence α) (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (imp φ ψ) ↔ (Satisfies eval σ φ → Satisfies eval σ ψ) := by
  rw [imp, satisfies_or, satisfies_not]
  tauto

/-- Semantic characterization of bi-implication. -/
theorem satisfies_iff (eval : α → Atom → Prop) (σ : ωSequence α) (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (iff φ ψ) ↔ (Satisfies eval σ φ ↔ Satisfies eval σ ψ) := by
  rw [iff, satisfies_and, satisfies_imp, satisfies_imp]
  tauto

/-- Semantic characterization of the next-step modality. -/
theorem satisfies_next (eval : α → Atom → Prop) (σ : ωSequence α) (φ : LTLFormula Atom) :
    Satisfies eval σ (.next φ) ↔ Satisfies eval (σ.drop 1) φ := by rfl

/-- Semantic characterization of the strong until modality. -/
theorem satisfies_untilOp (eval : α → Atom → Prop) (σ : ωSequence α) (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (.untilOp φ ψ) ↔
      ∃ k : ℕ, Satisfies eval (σ.drop k) ψ ∧ ∀ j : ℕ, j < k → Satisfies eval (σ.drop j) φ := by
  rfl

/-- Semantic characterization of the eventually modality. -/
theorem satisfies_eventually (eval : α → Atom → Prop) (σ : ωSequence α) (φ : LTLFormula Atom) :
    Satisfies eval σ (eventually φ) ↔ ∃ k : ℕ, Satisfies eval (σ.drop k) φ := by
  simp [eventually, Satisfies]

/-- Semantic characterization of the globally / always modality. -/
theorem satisfies_always (eval : α → Atom → Prop) (σ : ωSequence α) (φ : LTLFormula Atom) :
    Satisfies eval σ (always φ) ↔ ∀ k : ℕ, Satisfies eval (σ.drop k) φ := by
  rw [always, satisfies_not, satisfies_eventually]
  simp only [satisfies_not, not_exists, not_not]

/-- Semantic characterization of the release modality. -/
theorem satisfies_release (eval : α → Atom → Prop) (σ : ωSequence α) (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (release φ ψ) ↔
      (∀ k : ℕ, Satisfies eval (σ.drop k) ψ) ∨
        ∃ k : ℕ, Satisfies eval (σ.drop k) φ ∧ ∀ j : ℕ, j ≤ k → Satisfies eval (σ.drop j) ψ := by
  classical
  rw [release, satisfies_not, satisfies_untilOp]
  constructor
  · intro h
    by_cases hall : ∀ k, Satisfies eval (σ.drop k) ψ
    · exact Or.inl hall
    · right
      push Not at hall
      let k := Nat.find hall
      have hk_not : ¬Satisfies eval (σ.drop k) ψ := Nat.find_spec hall
      have h_before : ∀ j < k, Satisfies eval (σ.drop j) ψ := by
        intro j hj
        by_contra hnj
        exact Nat.find_min hall hj hnj
      have h_ex_phi : ∃ j < k, Satisfies eval (σ.drop j) φ := by
        by_contra hno
        push Not at hno
        exact h ⟨k, hk_not, fun j hj ↦ hno j hj⟩
      obtain ⟨j, hjk, hjφ⟩ := h_ex_phi
      exact ⟨j, hjφ, fun i hi ↦ h_before i (lt_of_le_of_lt hi hjk)⟩
  · rintro (hall | ⟨k, hkφ, hle⟩) ⟨m, hmnotψ, hmnotφ⟩
    · exact hmnotψ (hall m)
    · by_cases hmk : m ≤ k
      · exact hmnotψ (hle m hmk)
      · exact hmnotφ k (Nat.lt_of_not_le hmk) hkφ

/-- Satisfaction of a finite list conjunction of LTL formulas. -/
theorem satisfies_conjList (eval : α → Atom → Prop) (σ : ωSequence α)
    (φs : List (LTLFormula Atom)) :
    Satisfies eval σ (conjList φs) ↔ ∀ φ ∈ φs, Satisfies eval σ φ := by
  induction φs with
  | nil => simp [conjList]
  | cons φ φs ih =>
    simp only [conjList, satisfies_and, ih, List.mem_cons, forall_eq_or_imp]

/-- Satisfaction of a finite list disjunction of LTL formulas. -/
theorem satisfies_disjList (eval : α → Atom → Prop) (σ : ωSequence α)
    (φs : List (LTLFormula Atom)) :
    Satisfies eval σ (disjList φs) ↔ ∃ φ ∈ φs, Satisfies eval σ φ := by
  induction φs with
  | nil => simp [disjList]
  | cons φ φs ih =>
    simp only [disjList, satisfies_or, ih, List.mem_cons, exists_eq_or_imp]

/-- One-step expansion of the globally modality: `□ φ ↔ φ ∧ ○ □ φ`. -/
theorem satisfies_always_iff_and_next (eval : α → Atom → Prop) (σ : ωSequence α)
    (φ : LTLFormula Atom) :
    Satisfies eval σ (always φ) ↔
      Satisfies eval σ φ ∧ Satisfies eval σ (.next (always φ)) := by
  rw [satisfies_always, satisfies_next, satisfies_always]
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun k ↦ ?_⟩
    simpa [ωSequence.drop_drop, Nat.add_comm] using h (k + 1)
  · rintro ⟨h0, hnext⟩ k
    cases k with
    | zero => simpa using h0
    | succ k =>
      have hk := hnext k
      simpa [ωSequence.drop_drop, Nat.add_comm] using hk

/-- One-step expansion of the eventually modality: `◇ φ ↔ φ ∨ ○ ◇ φ`. -/
theorem satisfies_eventually_iff_or_next (eval : α → Atom → Prop) (σ : ωSequence α)
    (φ : LTLFormula Atom) :
    Satisfies eval σ (eventually φ) ↔
      Satisfies eval σ φ ∨ Satisfies eval σ (.next (eventually φ)) := by
  rw [satisfies_eventually, satisfies_next, satisfies_eventually]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl (by simpa using hk)
    | succ k =>
      exact Or.inr ⟨k, by simpa [ωSequence.drop_drop, Nat.add_comm] using hk⟩
  · rintro (h0 | ⟨k, hk⟩)
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨k + 1, by simpa [ωSequence.drop_drop, Nat.add_comm] using hk⟩

/-- One-step expansion of the until modality: `φ U ψ ↔ ψ ∨ (φ ∧ ○ (φ U ψ))`. -/
theorem satisfies_untilOp_iff_or_next (eval : α → Atom → Prop) (σ : ωSequence α)
    (φ ψ : LTLFormula Atom) :
    Satisfies eval σ (.untilOp φ ψ) ↔
      Satisfies eval σ ψ ∨ (Satisfies eval σ φ ∧ Satisfies eval σ (.next (.untilOp φ ψ))) := by
  rw [satisfies_untilOp, satisfies_next, satisfies_untilOp]
  constructor
  · rintro ⟨k, hkψ, hlt⟩
    cases k with
    | zero => exact Or.inl (by simpa using hkψ)
    | succ k =>
      refine Or.inr ⟨by simpa using hlt 0 (Nat.zero_lt_succ k), k, ?_, ?_⟩
      · simpa [ωSequence.drop_drop, Nat.add_comm] using hkψ
      · intro j hj
        have hsucc := hlt (j + 1) (Nat.succ_lt_succ hj)
        simpa [ωSequence.drop_drop, Nat.add_comm] using hsucc
  · rintro (h0 | ⟨hφ0, k, hkψ, hlt⟩)
    · exact ⟨0, by simpa using h0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    · refine ⟨k + 1, by simpa [ωSequence.drop_drop, Nat.add_comm] using hkψ, fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa using hφ0
      | succ j =>
        have hstep := hlt j (Nat.lt_of_succ_lt_succ hj)
        simpa [ωSequence.drop_drop, Nat.add_comm] using hstep

/-- Substitution and abstraction transfer theorem for LTL traces: if two traces `σ₁` and `σ₂`
agree on every atomic proposition occurring in `φ` via `f` at every timestep `t`, then `φ.map f`
holds on `σ₂` if and only if `φ` holds on `σ₁`. -/
theorem satisfies_map_iff (f : Atom₁ → Atom₂) (eval₁ : α → Atom₁ → Prop)
    (eval₂ : β → Atom₂ → Prop) {σ₁ : ωSequence α} {σ₂ : ωSequence β} (φ : LTLFormula Atom₁)
    (hagree : ∀ (t : ℕ) (a : Atom₁), φ.Occurs a → (eval₁ (σ₁ t) a ↔ eval₂ (σ₂ t) (f a))) :
    Satisfies eval₂ σ₂ (φ.map f) ↔ Satisfies eval₁ σ₁ φ := by
  induction φ generalizing σ₁ σ₂ with
  | atom a =>
    simpa [map, Satisfies] using (hagree 0 a rfl).symm
  | falsum =>
    rfl
  | not φ ih =>
    simp only [map, Satisfies]
    exact not_congr (ih (fun t a ha ↦ hagree t a ha))
  | and φ ψ ih₁ ih₂ =>
    simp only [map, Satisfies]
    exact and_congr (ih₁ (fun t a ha ↦ hagree t a (Or.inl ha)))
      (ih₂ (fun t a ha ↦ hagree t a (Or.inr ha)))
  | next φ ih =>
    simp only [map, Satisfies]
    refine ih (fun t a ha ↦ ?_)
    simpa [ωSequence.get_drop, Nat.add_comm] using hagree (t + 1) a ha
  | untilOp φ ψ ih₁ ih₂ =>
    simp only [map, Satisfies]
    refine exists_congr fun k ↦ and_congr ?_ ?_
    · refine ih₂ (fun t a ha ↦ ?_)
      simpa [ωSequence.get_drop] using hagree (k + t) a (Or.inr ha)
    · refine forall₂_congr fun j _ ↦ ih₁ (fun t a ha ↦ ?_)
      simpa [ωSequence.get_drop] using hagree (j + t) a (Or.inl ha)

/-- Trace congruence: if two traces agree on all atomic propositions occurring in `φ` at every
timestep, they satisfy `φ` identically. -/
theorem satisfies_congr {eval₁ : α → Atom → Prop} {eval₂ : β → Atom → Prop}
    {σ₁ : ωSequence α} {σ₂ : ωSequence β} (φ : LTLFormula Atom)
    (hagree : ∀ (t : ℕ) (a : Atom), φ.Occurs a → (eval₁ (σ₁ t) a ↔ eval₂ (σ₂ t) a)) :
    Satisfies eval₁ σ₁ φ ↔ Satisfies eval₂ σ₂ φ := by
  have h := satisfies_map_iff id eval₁ eval₂ φ hagree
  simpa [map_id] using h.symm

end Semantics

end LTLFormula

section LTLModuloTheories

/-- Linear Temporal Logic modulo a first-order language `L`, where atomic propositions are
first-order `L`-formulas over environment variables `X` and system variables `Y`. -/
abbrev LTLTFormula (L : FirstOrder.Language.{u, v}) (X : Type w₁) (Y : Type w₂) :=
  LTLFormula (L.Formula (X ⊕ Y))

/-- Standard evaluation of an `L.Formula (X ⊕ Y)` atom at an environment-system valuation pair
`(v, w)` in a first-order `L.Structure M`. -/
def foAtomEval {L : FirstOrder.Language.{u, v}} {X : Type w₁} {Y : Type w₂} (M : Type w₃)
    [L.Structure M] (p : (X → M) × (Y → M)) (ψ : L.Formula (X ⊕ Y)) : Prop :=
  ψ.Realize (Sum.elim p.1 p.2)

/-- Trace satisfaction of an `LTLTFormula` in a first-order `L.Structure M` over infinite traces
of environment and system valuations. -/
def LTLTFormula.Satisfies {L : FirstOrder.Language.{u, v}} {X : Type w₁} {Y : Type w₂}
    (M : Type w₃) [L.Structure M] (σ : ωSequence ((X → M) × (Y → M)))
    (φ : LTLTFormula L X Y) : Prop :=
  LTLFormula.Satisfies (foAtomEval M) σ φ

/-- Evaluation characterization for `foAtomEval`. -/
theorem foAtomEval_iff {L : FirstOrder.Language.{u, v}} {X : Type w₁} {Y : Type w₂} {M : Type w₃}
    [L.Structure M] (v : X → M) (w : Y → M) (ψ : L.Formula (X ⊕ Y)) :
    foAtomEval M (v, w) ψ ↔ ψ.Realize (Sum.elim v w) := by rfl

/-- Unfolding characterization of `LTLTFormula.Satisfies` in terms of `LTLFormula.Satisfies`. -/
theorem LTLTFormula.satisfies_iff {L : FirstOrder.Language.{u, v}} {X : Type w₁} {Y : Type w₂}
    {M : Type w₃} [L.Structure M] (σ : ωSequence ((X → M) × (Y → M)))
    (φ : LTLTFormula L X Y) :
    LTLTFormula.Satisfies M σ φ ↔ LTLFormula.Satisfies (foAtomEval M) σ φ := by rfl

/-- Mapping an indexed LTL template `φ : LTLFormula I` via a literal family
`lits : I → L.Formula (X ⊕ Y)` gives an `LTLTFormula` whose satisfaction in `M` agrees with
evaluating index `i : I` directly via `(lits i).Realize`. -/
theorem LTLTFormula.satisfies_map_lits_iff {L : FirstOrder.Language.{u, v}} {X : Type w₁}
    {Y : Type w₂} {I : Type w₄} {M : Type w₃} [L.Structure M] (lits : I → L.Formula (X ⊕ Y))
    (σ : ωSequence ((X → M) × (Y → M))) (φ : LTLFormula I) :
    LTLTFormula.Satisfies M σ (φ.map lits) ↔
      LTLFormula.Satisfies (fun p i ↦ (lits i).Realize (Sum.elim p.1 p.2)) σ φ :=
  LTLFormula.satisfies_map_iff lits _ (foAtomEval M) φ (fun _ _ _ ↦ Iff.rfl)

end LTLModuloTheories

end CslibFrontier.Logics.Temporal
