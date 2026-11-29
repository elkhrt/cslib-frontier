module

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
import Mathlib.Data.Finset.Card

/-!
# Clauses, Partial Assignments, Restrictions, and Projections for Clause Sets

Foundational propositional clause-set operations built on `Cslib.Logic.PL.Literal` and
`Cslib.Logic.PL.ClauseSet`: nontautological clauses and CNF formulas, literal-set negation,
variable sets, clause-formula disjunction, formula projection onto a literal, partial Boolean
assignments, restrictions of clauses and formulas, satisfiability, equisatisfiability, and
redundancy.

## Main definitions

* `IsTautological`, `IsClause`, `IsFormula`: nontautological clauses and CNF formulas.
* `negateLitSet`, `litSetVars`, `formulaVars`, `clauseDisjFormula`, `proj`: structural operations
  on clauses and formulas.
* `PartialAssign`: partial Boolean assignments, satisfaction, restrictions, and conversion from
  nontautological literal sets.
* `Satisfiable`, `Equisatisfiable`, `IsRedundant`: satisfiability and clause redundancy.
-/

public section

namespace CslibFrontier.Logics.Propositional.ClauseSet

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Literals, clauses, and formulas -/

/-- A finite set of literals is tautological if it contains a literal and its negation. -/
@[expose] def IsTautological (L : Finset (Literal V)) : Prop :=
  ∃ l ∈ L, l.negate ∈ L

/-- Decidability of `IsTautological`. -/
instance instDecidableIsTautological [DecidableEq V] (L : Finset (Literal V)) :
    Decidable (IsTautological L) :=
  inferInstanceAs (Decidable (∃ l ∈ L, l.negate ∈ L))

/-- A clause is a nontautological finite set of literals. -/
@[expose] def IsClause (C : Finset (Literal V)) : Prop :=
  ¬ IsTautological C

/-- Decidability of `IsClause`. -/
instance instDecidableIsClause [DecidableEq V] (C : Finset (Literal V)) :
    Decidable (IsClause C) :=
  inferInstanceAs (Decidable (¬ IsTautological C))

/-- A CNF formula is a finite set of clauses (each nontautological). -/
@[expose] def IsFormula (Γ : ClauseSet V) : Prop :=
  ∀ C ∈ Γ, IsClause C

/-- Pointwise negation of a finite set of literals: `L̄ = {l̄ | l ∈ L}`. -/
@[expose] def negateLitSet [DecidableEq V] (L : Finset (Literal V)) : Finset (Literal V) :=
  L.image Std.Sat.Literal.negate

/-- Variables occurring in a finite set of literals. -/
@[expose] def litSetVars [DecidableEq V] (L : Finset (Literal V)) : Finset V :=
  L.image Prod.fst

/-- Variables occurring in a formula: `var(Γ)`. -/
@[expose] def formulaVars [DecidableEq V] (Γ : ClauseSet V) : Finset V :=
  Γ.biUnion litSetVars

/-- Disjunction of a clause `C` with a formula `Δ`:
`C ∨ Δ = {C ∪ D | D ∈ Δ and C ∪ D is nontautological}`. -/
@[expose] def clauseDisjFormula [DecidableEq V] (C : Finset (Literal V)) (Δ : ClauseSet V) :
    ClauseSet V :=
  (Δ.filter fun D => IsClause (C ∪ D)).image (C ∪ ·)

/-- Projection of a formula `Γ` onto a literal `p`:
`proj_p(Γ) = {C \ {p} | C ∈ Γ and p ∈ C}`. -/
@[expose] def proj [DecidableEq V] (p : Literal V) (Γ : ClauseSet V) : ClauseSet V :=
  (Γ.filter fun C => p ∈ C).image (fun C => C.erase p)

theorem isClause_empty : IsClause (∅ : Finset (Literal V)) := by
  intro ⟨l, hl, _⟩
  exact Finset.notMem_empty l hl

theorem isClause_singleton (l : Literal V) : IsClause ({l} : Finset (Literal V)) := by
  rintro ⟨a, ha, hna⟩
  rw [Finset.mem_singleton] at ha hna
  subst ha
  rcases a with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate] at hna

theorem isClause_subset {C D : Finset (Literal V)} (hD : IsClause D) (hCD : C ⊆ D) :
    IsClause C := by
  rintro ⟨l, hl, hnl⟩
  exact hD ⟨l, hCD hl, hCD hnl⟩

theorem isTautological_mono {L₁ L₂ : Finset (Literal V)} (h : L₁ ⊆ L₂)
    (ht : IsTautological L₁) : IsTautological L₂ := by
  rcases ht with ⟨l, hl, hnl⟩
  exact ⟨l, h hl, h hnl⟩

theorem isTautological_union_of_isClause [DecidableEq V] {A B : Finset (Literal V)}
    (hA : IsClause A) (hB : IsClause B) :
    IsTautological (A ∪ B) ↔ ∃ l ∈ A, l.negate ∈ B := by
  constructor
  · rintro ⟨l, hl, hnl⟩
    rcases Finset.mem_union.1 hl with hlA | hlB <;>
    rcases Finset.mem_union.1 hnl with hnlA | hnlB
    · exact absurd ⟨l, hlA, hnlA⟩ hA
    · exact ⟨l, hlA, hnlB⟩
    · exact ⟨l.negate, hnlA, by simpa using hlB⟩
    · exact absurd ⟨l, hlB, hnlB⟩ hB
  · rintro ⟨l, hlA, hnlB⟩
    exact ⟨l, Finset.mem_union_left B hlA, Finset.mem_union_right A hnlB⟩

theorem mem_negateLitSet [DecidableEq V] {L : Finset (Literal V)} {l : Literal V} :
    l ∈ negateLitSet L ↔ l.negate ∈ L := by
  simp only [negateLitSet, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨l.negate, h, negate_negate l⟩

theorem negateLitSet_negateLitSet [DecidableEq V] (L : Finset (Literal V)) :
    negateLitSet (negateLitSet L) = L := by
  ext l
  simp [mem_negateLitSet]

theorem isClause_negateLitSet [DecidableEq V] {C : Finset (Literal V)} (hC : IsClause C) :
    IsClause (negateLitSet C) := by
  rintro ⟨l, hl, hnl⟩
  rw [mem_negateLitSet] at hl hnl
  exact hC ⟨l.negate, hl, by simpa using hnl⟩

theorem mem_litSetVars [DecidableEq V] {L : Finset (Literal V)} {v : V} :
    v ∈ litSetVars L ↔ ∃ b : Bool, (v, b) ∈ L := by
  simp only [litSetVars, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨b, hab⟩
  · rintro ⟨b, hb⟩
    exact ⟨v, b, hb, rfl⟩

theorem mem_formulaVars [DecidableEq V] {Γ : ClauseSet V} {v : V} :
    v ∈ formulaVars Γ ↔ ∃ C ∈ Γ, ∃ b : Bool, (v, b) ∈ C := by
  simp only [formulaVars, Finset.mem_biUnion, mem_litSetVars]

theorem litSetVars_mono [DecidableEq V] {L₁ L₂ : Finset (Literal V)} (h : L₁ ⊆ L₂) :
    litSetVars L₁ ⊆ litSetVars L₂ :=
  Finset.image_subset_image h

theorem litSetVars_union [DecidableEq V] (L₁ L₂ : Finset (Literal V)) :
    litSetVars (L₁ ∪ L₂) = litSetVars L₁ ∪ litSetVars L₂ :=
  Finset.image_union L₁ L₂

theorem litSetVars_negateLitSet [DecidableEq V] (L : Finset (Literal V)) :
    litSetVars (negateLitSet L) = litSetVars L := by
  ext v
  simp only [mem_litSetVars, mem_negateLitSet]
  constructor <;> rintro ⟨b, hb⟩
  · exact ⟨!b, hb⟩
  · exact ⟨!b, by simpa [Std.Sat.Literal.negate] using hb⟩

theorem formulaVars_mono [DecidableEq V] {Γ Δ : ClauseSet V} (h : Γ ⊆ Δ) :
    formulaVars Γ ⊆ formulaVars Δ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem formulaVars_union [DecidableEq V] (Γ Δ : ClauseSet V) :
    formulaVars (Γ ∪ Δ) = formulaVars Γ ∪ formulaVars Δ := by
  ext v
  simp only [formulaVars, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨C, hC | hC, hv⟩
    · exact Or.inl ⟨C, hC, hv⟩
    · exact Or.inr ⟨C, hC, hv⟩
  · rintro (⟨C, hC, hv⟩ | ⟨C, hC, hv⟩)
    · exact ⟨C, Or.inl hC, hv⟩
    · exact ⟨C, Or.inr hC, hv⟩

theorem formulaVars_insert [DecidableEq V] (C : Finset (Literal V)) (Γ : ClauseSet V) :
    formulaVars (insert C Γ) = litSetVars C ∪ formulaVars Γ :=
  Finset.biUnion_insert

theorem formulaVars_empty [DecidableEq V] :
    formulaVars (∅ : ClauseSet V) = ∅ := by
  simp [formulaVars]

theorem negateLitSet_singleton [DecidableEq V] (l : Literal V) :
    negateLitSet ({l} : Finset (Literal V)) = {l.negate} := by
  simp [negateLitSet]

theorem mem_clauseDisjFormula [DecidableEq V] {C : Finset (Literal V)} {Δ : ClauseSet V}
    {E : Finset (Literal V)} :
    E ∈ clauseDisjFormula C Δ ↔ ∃ D ∈ Δ, IsClause (C ∪ D) ∧ E = C ∪ D := by
  simp only [clauseDisjFormula, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨D, ⟨hD, hnt⟩, rfl⟩
    exact ⟨D, hD, hnt, rfl⟩
  · rintro ⟨D, hD, hnt, rfl⟩
    exact ⟨D, ⟨hD, hnt⟩, rfl⟩

theorem isFormula_clauseDisjFormula [DecidableEq V] (C : Finset (Literal V)) (Δ : ClauseSet V) :
    IsFormula (clauseDisjFormula C Δ) := by
  intro E hE
  rcases mem_clauseDisjFormula.1 hE with ⟨_, _, hnt, rfl⟩
  exact hnt

theorem mem_proj [DecidableEq V] {p : Literal V} {Γ : ClauseSet V} {D : Finset (Literal V)} :
    D ∈ proj p Γ ↔ ∃ C ∈ Γ, p ∈ C ∧ D = C.erase p := by
  simp only [proj, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨C, ⟨hC, hp⟩, rfl⟩
    exact ⟨C, hC, hp, rfl⟩
  · rintro ⟨C, hC, hp, rfl⟩
    exact ⟨C, ⟨hC, hp⟩, rfl⟩

theorem proj_mono [DecidableEq V] {p : Literal V} {Γ Δ : ClauseSet V} (h : Γ ⊆ Δ) :
    proj p Γ ⊆ proj p Δ := by
  intro D hD
  rcases mem_proj.1 hD with ⟨C, hC, hp, rfl⟩
  exact mem_proj.2 ⟨C, h hC, hp, rfl⟩

theorem proj_union [DecidableEq V] (p : Literal V) (Γ Δ : ClauseSet V) :
    proj p (Γ ∪ Δ) = proj p Γ ∪ proj p Δ := by
  ext D
  simp only [Finset.mem_union, mem_proj]
  constructor
  · rintro ⟨C, hC | hC, hp, rfl⟩
    · exact Or.inl ⟨C, hC, hp, rfl⟩
    · exact Or.inr ⟨C, hC, hp, rfl⟩
  · rintro (⟨C, hC, hp, rfl⟩ | ⟨C, hC, hp, rfl⟩)
    · exact ⟨C, Or.inl hC, hp, rfl⟩
    · exact ⟨C, Or.inr hC, hp, rfl⟩

/-! ### Partial assignments, satisfaction, and restrictions -/

/-- A partial Boolean assignment on variables `V`. -/
abbrev PartialAssign (V : Type*) := V → Option Bool

namespace PartialAssign

/-- Lift a total Boolean assignment to a partial assignment. -/
@[expose] def ofTotal (σ : V → Bool) : PartialAssign V :=
  fun v => some (σ v)

/-- `α` satisfies literal `l` if `α` assigns `l.1` to `l.2`. -/
@[expose] def satLit (α : PartialAssign V) (l : Literal V) : Prop :=
  α l.1 = some l.2

/-- `α` falsifies literal `l` if `α` assigns `l.1` to `!l.2`. -/
@[expose] def falsifiesLit (α : PartialAssign V) (l : Literal V) : Prop :=
  α l.1 = some !l.2

/-- `α` satisfies clause `C` if it satisfies at least one literal in `C`. -/
@[expose] def satClause (α : PartialAssign V) (C : Finset (Literal V)) : Prop :=
  ∃ l ∈ C, α.satLit l

/-- Decidability of `PartialAssign.satClause`. -/
instance instDecidableSatClause (α : PartialAssign V) (C : Finset (Literal V)) :
    Decidable (α.satClause C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, α l.1 = some l.2))

/-- `α` satisfies formula `Γ` if it satisfies every clause in `Γ`. -/
@[expose] def satFormula (α : PartialAssign V) (Γ : ClauseSet V) : Prop :=
  ∀ C ∈ Γ, α.satClause C

/-- Restriction of a clause `C` under partial assignment `α`: removes literals falsified by `α`. -/
@[expose] def restrictClause (α : PartialAssign V) (C : Finset (Literal V)) :
    Finset (Literal V) :=
  C.filter fun l => α l.1 ≠ some !l.2

/-- Restriction of a formula `Γ` under partial assignment `α`:
drops clauses satisfied by `α` and restricts the remaining ones. -/
@[expose] def restrictFormula [DecidableEq V] (α : PartialAssign V) (Γ : ClauseSet V) :
    ClauseSet V :=
  (Γ.filter fun C => ¬ α.satClause C).image (α.restrictClause)

/-- Partial assignment corresponding to a finite set of literals (exact when nontautological). -/
@[expose] def ofLitSet [DecidableEq V] (L : Finset (Literal V)) : PartialAssign V :=
  fun v => if (v, true) ∈ L then some true else if (v, false) ∈ L then some false else none

/-- Extend a partial assignment `α` to a total assignment using fallback `σ`. -/
@[expose] def extend (α : PartialAssign V) (σ : V → Bool) : V → Bool :=
  fun v => (α v).getD (σ v)

theorem satLit_negate_iff (α : PartialAssign V) (l : Literal V) :
    α.satLit l.negate ↔ α.falsifiesLit l := by
  rcases l with ⟨v, b⟩
  rfl

theorem falsifiesLit_negate_iff (α : PartialAssign V) (l : Literal V) :
    α.falsifiesLit l.negate ↔ α.satLit l := by
  rcases l with ⟨v, b⟩
  simp [falsifiesLit, satLit, Std.Sat.Literal.negate]

theorem not_satClause_empty (α : PartialAssign V) : ¬ α.satClause ∅ := by
  rintro ⟨l, hl, _⟩
  exact Finset.notMem_empty l hl

theorem satClause_mono {α : PartialAssign V} {C D : Finset (Literal V)}
    (hCD : C ⊆ D) (h : α.satClause C) : α.satClause D := by
  rcases h with ⟨l, hl, hsat⟩
  exact ⟨l, hCD hl, hsat⟩

theorem satClause_extend {α : PartialAssign V} {σ : V → Bool} {C : Finset (Literal V)}
    (h : α.satClause C) : ∃ l ∈ C, α.extend σ l.1 = l.2 := by
  rcases h with ⟨l, hl, hsat⟩
  refine ⟨l, hl, ?_⟩
  rw [extend, satLit] at *
  rw [hsat]
  rfl

theorem satFormula_extend {α : PartialAssign V} {σ : V → Bool} {Γ : ClauseSet V}
    (h : α.satFormula Γ) : Γ.Sat (α.extend σ) :=
  fun C hC => satClause_extend (h C hC)

theorem mem_restrictClause {α : PartialAssign V} {C : Finset (Literal V)} {l : Literal V} :
    l ∈ α.restrictClause C ↔ l ∈ C ∧ ¬ α.falsifiesLit l := by
  simp [restrictClause, falsifiesLit]

theorem restrictClause_subset (α : PartialAssign V) (C : Finset (Literal V)) :
    α.restrictClause C ⊆ C :=
  Finset.filter_subset _ _

theorem restrictClause_empty (α : PartialAssign V) :
    α.restrictClause ∅ = ∅ := by
  simp [restrictClause]

theorem restrictClause_union [DecidableEq V] (α : PartialAssign V)
    (C D : Finset (Literal V)) :
    α.restrictClause (C ∪ D) = α.restrictClause C ∪ α.restrictClause D := by
  ext l
  simp only [mem_restrictClause, Finset.mem_union]
  tauto

theorem restrictClause_mono {α : PartialAssign V} {C D : Finset (Literal V)} (h : C ⊆ D) :
    α.restrictClause C ⊆ α.restrictClause D := by
  intro l hl
  rw [mem_restrictClause] at hl ⊢
  exact ⟨h hl.1, hl.2⟩

theorem isClause_restrictClause {α : PartialAssign V} {C : Finset (Literal V)} (hC : IsClause C) :
    IsClause (α.restrictClause C) :=
  isClause_subset hC (restrictClause_subset α C)

theorem mem_restrictFormula [DecidableEq V] {α : PartialAssign V} {Γ : ClauseSet V}
    {D : Finset (Literal V)} :
    D ∈ α.restrictFormula Γ ↔ ∃ C ∈ Γ, ¬ α.satClause C ∧ D = α.restrictClause C := by
  simp only [restrictFormula, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨C, ⟨hC, hns⟩, rfl⟩
    exact ⟨C, hC, hns, rfl⟩
  · rintro ⟨C, hC, hns, rfl⟩
    exact ⟨C, ⟨hC, hns⟩, rfl⟩

theorem isFormula_restrictFormula [DecidableEq V] {α : PartialAssign V} {Γ : ClauseSet V}
    (hΓ : IsFormula Γ) : IsFormula (α.restrictFormula Γ) := by
  intro D hD
  rcases mem_restrictFormula.1 hD with ⟨C, hC, _, rfl⟩
  exact isClause_restrictClause (hΓ C hC)

theorem restrictFormula_union [DecidableEq V] (α : PartialAssign V) (Γ Δ : ClauseSet V) :
    α.restrictFormula (Γ ∪ Δ) = α.restrictFormula Γ ∪ α.restrictFormula Δ := by
  ext D
  simp only [Finset.mem_union, mem_restrictFormula]
  constructor
  · rintro ⟨C, hC | hC, hns, rfl⟩
    · exact Or.inl ⟨C, hC, hns, rfl⟩
    · exact Or.inr ⟨C, hC, hns, rfl⟩
  · rintro (⟨C, hC, hns, rfl⟩ | ⟨C, hC, hns, rfl⟩)
    · exact ⟨C, Or.inl hC, hns, rfl⟩
    · exact ⟨C, Or.inr hC, hns, rfl⟩

theorem restrictFormula_insert_of_sat [DecidableEq V] {α : PartialAssign V}
    {C : Finset (Literal V)} {Γ : ClauseSet V} (h : α.satClause C) :
    α.restrictFormula (insert C Γ) = α.restrictFormula Γ := by
  ext D
  simp only [mem_restrictFormula, Finset.mem_insert]
  constructor
  · rintro ⟨E, rfl | hE, hns, rfl⟩
    · exact absurd h hns
    · exact ⟨E, hE, hns, rfl⟩
  · rintro ⟨E, hE, hns, rfl⟩
    exact ⟨E, Or.inr hE, hns, rfl⟩

theorem restrictFormula_insert_of_not_sat [DecidableEq V] {α : PartialAssign V}
    {C : Finset (Literal V)} {Γ : ClauseSet V} (h : ¬ α.satClause C) :
    α.restrictFormula (insert C Γ) = insert (α.restrictClause C) (α.restrictFormula Γ) := by
  ext D
  simp only [mem_restrictFormula, Finset.mem_insert]
  constructor
  · rintro ⟨E, rfl | hE, hns, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E, hE, hns, rfl⟩
  · rintro (rfl | ⟨E, hE, hns, rfl⟩)
    · exact ⟨C, Or.inl rfl, h, rfl⟩
    · exact ⟨E, Or.inr hE, hns, rfl⟩

theorem restrictClause_eq_self_of_disjoint {α : PartialAssign V} {C : Finset (Literal V)}
    (h : ∀ l ∈ C, α l.1 = none) : α.restrictClause C = C := by
  ext l
  simp only [mem_restrictClause, falsifiesLit]
  constructor
  · exact fun hl => hl.1
  · intro hl
    exact ⟨hl, by rw [h l hl]; simp⟩

theorem not_satClause_of_disjoint {α : PartialAssign V} {C : Finset (Literal V)}
    (h : ∀ l ∈ C, α l.1 = none) : ¬ α.satClause C := by
  rintro ⟨l, hl, hsat⟩
  rw [satLit, h l hl] at hsat
  simp at hsat

theorem restrictFormula_eq_self_of_disjoint [DecidableEq V] {α : PartialAssign V}
    {Γ : ClauseSet V} (h : ∀ v ∈ formulaVars Γ, α v = none) :
    α.restrictFormula Γ = Γ := by
  have hC : ∀ C ∈ Γ, ∀ l ∈ C, α l.1 = none := fun C hC l hl =>
    h l.1 (mem_formulaVars.2 ⟨C, hC, l.2, hl⟩)
  ext D
  simp only [mem_restrictFormula]
  constructor
  · rintro ⟨C, hCm, _, rfl⟩
    rwa [restrictClause_eq_self_of_disjoint (hC C hCm)]
  · intro hD
    exact ⟨D, hD, not_satClause_of_disjoint (hC D hD),
      (restrictClause_eq_self_of_disjoint (hC D hD)).symm⟩

theorem satLit_ofLitSet [DecidableEq V] {L : Finset (Literal V)} (hL : IsClause L)
    {l : Literal V} : (ofLitSet L).satLit l ↔ l ∈ L := by
  rcases l with ⟨v, b⟩
  simp only [satLit, ofLitSet]
  cases b
  · constructor
    · intro h
      by_cases ht : (v, true) ∈ L
      · simp [ht] at h
      · by_cases hf : (v, false) ∈ L
        · exact hf
        · simp [ht, hf] at h
    · intro hf
      have hnt : (v, true) ∉ L := fun ht => hL ⟨(v, true), ht, hf⟩
      simp [hnt, hf]
  · constructor
    · intro h
      by_cases ht : (v, true) ∈ L
      · exact ht
      · by_cases hf : (v, false) ∈ L
        · simp [ht, hf] at h
        · simp [ht, hf] at h
    · intro ht
      simp [ht]

theorem satClause_ofLitSet [DecidableEq V] {L C : Finset (Literal V)} (hL : IsClause L) :
    (ofLitSet L).satClause C ↔ ∃ l ∈ C, l ∈ L := by
  simp only [satClause, satLit_ofLitSet hL]

theorem satFormula_ofTotal_iff (σ : V → Bool) (Γ : ClauseSet V) :
    (ofTotal σ).satFormula Γ ↔ Γ.Sat σ := by
  simp [satFormula, satClause, satLit, ofTotal, ClauseSet.Sat]

theorem satLit_iff {α : PartialAssign V} {l : Literal V} :
    α.satLit l ↔ α l.1 = some l.2 :=
  Iff.rfl

theorem falsifiesLit_iff {α : PartialAssign V} {l : Literal V} :
    α.falsifiesLit l ↔ α l.1 = some !l.2 :=
  Iff.rfl

theorem extend_apply (α : PartialAssign V) (σ : V → Bool) (v : V) :
    α.extend σ v = (α v).getD (σ v) :=
  rfl

theorem ofLitSet_apply [DecidableEq V] (L : Finset (Literal V)) (v : V) :
    ofLitSet L v =
      if (v, true) ∈ L then some true else if (v, false) ∈ L then some false else none :=
  rfl

end PartialAssign

/-! ### Satisfiability, equisatisfiability, and redundancy -/

/-- A formula is satisfiable if some total assignment satisfies every clause in it. -/
@[expose] def Satisfiable (Γ : ClauseSet V) : Prop :=
  ∃ σ : V → Bool, Γ.Sat σ

/-- Two formulas are equisatisfiable if they are either both satisfiable or both unsatisfiable. -/
@[expose] def Equisatisfiable (Γ Δ : ClauseSet V) : Prop :=
  Satisfiable Γ ↔ Satisfiable Δ

/-- A clause `C` is redundant with respect to `Γ` if removing or adding `C` preserves
satisfiability. -/
@[expose] def IsRedundant [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  Equisatisfiable (Γ.erase C) Γ ∧ Equisatisfiable Γ (insert C Γ)

theorem not_satisfiable_of_empty_mem {Γ : ClauseSet V} (h : ∅ ∈ Γ) : ¬ Satisfiable Γ := by
  rintro ⟨σ, hσ⟩
  rcases hσ ∅ h with ⟨l, hl, _⟩
  exact Finset.notMem_empty l hl

theorem satisfiable_of_satFormula {α : PartialAssign V} {Γ : ClauseSet V}
    (h : α.satFormula Γ) : Satisfiable Γ :=
  ⟨α.extend (fun _ => false), PartialAssign.satFormula_extend h⟩

theorem satisfiable_mono {Γ Δ : ClauseSet V} (h : Γ ⊆ Δ) (hΔ : Satisfiable Δ) :
    Satisfiable Γ := by
  rcases hΔ with ⟨σ, hσ⟩
  exact ⟨σ, fun C hC => hσ C (h hC)⟩

theorem satisfiable_restrictFormula_of_satisfiable [DecidableEq V] {α : PartialAssign V}
    {Γ : ClauseSet V} (h : Satisfiable (α.restrictFormula Γ)) : Satisfiable Γ := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨α.extend σ, fun C hC => ?_⟩
  by_cases hsat : α.satClause C
  · exact PartialAssign.satClause_extend hsat
  · have hmem : α.restrictClause C ∈ α.restrictFormula Γ :=
      PartialAssign.mem_restrictFormula.2 ⟨C, hC, hsat, rfl⟩
    rcases hσ _ hmem with ⟨l, hl, hval⟩
    rw [PartialAssign.mem_restrictClause] at hl
    refine ⟨l, hl.1, ?_⟩
    cases hα : α l.1 with
    | none => simpa [PartialAssign.extend, hα] using hval
    | some b =>
      have hne : b ≠ !l.2 := fun hb => hl.2 (by simp [PartialAssign.falsifiesLit, hα, hb])
      have heq : b = l.2 := by cases b <;> cases l2 : l.2 <;> simp_all
      simp [PartialAssign.extend, hα, heq]

end CslibFrontier.Logics.Propositional.ClauseSet

end
