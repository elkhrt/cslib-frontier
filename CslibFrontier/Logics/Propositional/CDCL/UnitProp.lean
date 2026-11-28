module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.List.TakeDrop

/-!
# Classical Unit Propagation and CDCL Trails

Syntactic and semantic unit propagation over propositional CNF formulas (`Cslib.Logic.PL.CNF`),
iterated unit-propagation transitions, soundness, and classical CDCL trails (valid trails,
decision levels, and conflict trails).

## Main definitions

* `CslibFrontier.Logics.Propositional.CDCL.ConsistentLitSet`
* `CslibFrontier.Logics.Propositional.CDCL.ClassUnitPropBot`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassUnitPropLit`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassUnitPropagates`
* `CslibFrontier.Logics.Propositional.CDCL.ClassUPState`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassUPStep`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassUPReach`
* `CslibFrontier.Logics.Propositional.CDCL.ClassTrailEntry`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassValidTrail`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassConflictTrail`

## Main results

* `CslibFrontier.Logics.Propositional.CDCL.prop_sem_up_bot`,
  `CslibFrontier.Logics.Propositional.CDCL.prop_sem_up_lit`: semantic characterization of
  classical unit propagation on CNF clauses.
* `CslibFrontier.Logics.Propositional.CDCL.ClassUPReach.sound`: soundness of iterated classical
  unit propagation.
-/

public section

namespace CslibFrontier.Logics.Propositional.CDCL

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Classical Unit Propagation and Semantic Characterization -/

/-- A set of propositional literals `U` is **consistent** if it never contains both `ℓ` and
`¬ℓ`. -/
def ConsistentLitSet (U : Set (Literal V)) : Prop :=
  ∀ ℓ ∈ U, ℓ.negate ∉ U

/-- Characterization of `ConsistentLitSet`. -/
theorem consistentLitSet_iff (U : Set (Literal V)) :
    ConsistentLitSet U ↔ ∀ ℓ ∈ U, ℓ.negate ∉ U := Iff.rfl

/-- Syntactic classical unit propagation deducing contradiction `⊥` from clause `C` and unit set
`U`: every literal of `C` is falsified by `U`. -/
def ClassUnitPropBot (U : Set (Literal V)) (C : Clause V) : Prop :=
  ∀ l ∈ C, l.negate ∈ U

/-- Characterization of `ClassUnitPropBot`. -/
theorem classUnitPropBot_iff (U : Set (Literal V)) (C : Clause V) :
    ClassUnitPropBot U C ↔ ∀ l ∈ C, l.negate ∈ U := Iff.rfl

/-- Syntactic classical unit propagation deducing literal `ℓ` from clause `C` and unit set `U`:
`ℓ ∈ C`, neither `ℓ` nor `¬ℓ` is in `U`, and every other literal of `C` is falsified by `U`. -/
structure ClassUnitPropLit (U : Set (Literal V)) (C : Clause V) (ℓ : Literal V) : Prop where
  /-- The propagated literal `ℓ` belongs to `C`. -/
  mem : ℓ ∈ C
  /-- `ℓ` is not already in `U`. -/
  notMem : ℓ ∉ U
  /-- `¬ℓ` is not in `U`. -/
  negate_notMem : ℓ.negate ∉ U
  /-- Every other literal of `C` is falsified by `U`. -/
  others : ∀ l' ∈ C, l' ≠ ℓ → l'.negate ∈ U

/-- Clause `C` performs some classical unit propagation from unit set `U`. -/
def ClassUnitPropagates (U : Set (Literal V)) (C : Clause V) : Prop :=
  ClassUnitPropBot U C ∨ ∃ ℓ, ClassUnitPropLit U C ℓ

/-- Characterization of `ClassUnitPropagates`. -/
theorem classUnitPropagates_iff (U : Set (Literal V)) (C : Clause V) :
    ClassUnitPropagates U C ↔ ClassUnitPropBot U C ∨ ∃ ℓ, ClassUnitPropLit U C ℓ := Iff.rfl

/-- Helper: extending a consistent set of literals `U` with one compatible literal to a total
Boolean assignment `σ : V → Bool`. -/
private theorem exists_eval_of_consistent {U : Set (Literal V)} (hU : ConsistentLitSet U)
    (l₁ : Literal V) (hl₁ : l₁.negate ∉ U) :
    ∃ σ : V → Bool, (∀ u ∈ U, Literal.eval σ u = true) ∧ Literal.eval σ l₁ = true := by
  classical
  let σ : V → Bool := fun v ↦
    if v = l₁.1 then l₁.2 else if (v, true) ∈ U then true else false
  refine ⟨σ, fun u hu ↦ ?_, ?_⟩
  · rw [Literal.eval_eq_true_iff]
    by_cases hv : u.1 = l₁.1
    · simp only [σ, hv, ↓reduceIte]
      cases hb : u.2 <;> cases hb₁ : l₁.2
      · rfl
      · exfalso
        have hneg : l₁.negate = u := Prod.ext hv.symm (by simp [Std.Sat.Literal.negate, hb, hb₁])
        exact hl₁ (hneg ▸ hu)
      · exfalso
        have hneg : l₁.negate = u := Prod.ext hv.symm (by simp [Std.Sat.Literal.negate, hb, hb₁])
        exact hl₁ (hneg ▸ hu)
      · rfl
    · simp only [σ, hv, ↓reduceIte]
      cases hb : u.2
      · have hnot : ((u.1, true) : Literal V) ∉ U := by
          intro htrue
          have hneg : Std.Sat.Literal.negate (u.1, true) = u :=
            Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
          exact hU _ htrue (hneg ▸ hu)
        simp [hnot]
      · have hmem : (u.1, true) ∈ U := by rwa [← hb]
        simp [hmem]
  · rw [Literal.eval_eq_true_iff]
    simp [σ]

/-- Inserting a literal `ℓ` with `¬ℓ ∉ U` preserves consistency of `U`. -/
theorem consistentLitSet_insert {U : Set (Literal V)} (hU : ConsistentLitSet U)
    {ℓ : Literal V} (hneg : ℓ.negate ∉ U) : ConsistentLitSet (insert ℓ U) := by
  intro x hx hxn
  rcases Set.mem_insert_iff.mp hx with rfl | hxU
  · rcases Set.mem_insert_iff.mp hxn with heq | hxnU
    · have := congrArg Prod.snd heq; simp [Std.Sat.Literal.negate] at this
    · exact hneg hxnU
  · rcases Set.mem_insert_iff.mp hxn with heq | hxnU
    · have : x = ℓ.negate := by rw [← negate_negate x, heq]
      exact hneg (this ▸ hxU)
    · exact hU x hxU hxnU

/-- Helper: extending a consistent set of literals `U` by two compatible literals to a total
Boolean assignment. -/
private theorem exists_eval_two_of_consistent {U : Set (Literal V)} (hU : ConsistentLitSet U)
    (l₁ l₂ : Literal V) (hl₁ : l₁.negate ∉ U) (hl₂ : l₂.negate ∉ U) (hcompat : l₁ ≠ l₂.negate) :
    ∃ σ : V → Bool, (∀ u ∈ U, Literal.eval σ u = true) ∧
      Literal.eval σ l₁ = true ∧ Literal.eval σ l₂ = true := by
  let U₁ : Set (Literal V) := insert l₁ U
  have hU₁ : ConsistentLitSet U₁ := consistentLitSet_insert hU hl₁
  have hl₂' : l₂.negate ∉ U₁ := by
    intro hm
    rcases Set.mem_insert_iff.mp hm with heq | hU₂
    · exact hcompat heq.symm
    · exact hl₂ hU₂
  rcases exists_eval_of_consistent hU₁ l₂ hl₂' with ⟨σ, hσ1, hσ2⟩
  exact ⟨σ, fun u hu ↦ hσ1 u (Set.mem_insert_of_mem _ hu),
    hσ1 l₁ (Set.mem_insert _ _), hσ2⟩

/-- **Semantic characterization of contradiction propagation**: For a consistent set of units
`U`, classical unit propagation on `C` deduces contradiction `⊥` iff `C ∧ U ⇒ ⊥`. -/
theorem prop_sem_up_bot {U : Set (Literal V)} (hU : ConsistentLitSet U) (C : Clause V) :
    ClassUnitPropBot U C ↔
      ∀ σ : V → Bool, (∀ u ∈ U, Literal.eval σ u = true) → C.eval σ = false := by
  constructor
  · intro hbot σ hσ
    cases hC : C.eval σ with
    | false => rfl
    | true =>
      exfalso
      rcases (Clause.eval_eq_true_iff σ C).mp hC with ⟨l, hlC, hσl⟩
      have hneg := hσ l.negate (hbot l hlC)
      rw [Literal.eval_negate, (Literal.eval_eq_true_iff σ l).mpr hσl] at hneg
      simp at hneg
  · intro hsem l hlC
    by_contra hnot
    rcases exists_eval_of_consistent hU l hnot with ⟨σ, hσU, hσl⟩
    have hCtrue : C.eval σ = true :=
      (Clause.eval_eq_true_iff σ C).mpr ⟨l, hlC, (Literal.eval_eq_true_iff σ l).mp hσl⟩
    have hCfalse := hsem σ hσU
    rw [hCtrue] at hCfalse
    simp at hCfalse

/-- **Semantic characterization of literal propagation**: For a consistent set of units
`U`, classical unit propagation on `C` deduces literal `ℓ` iff `C ∧ U ⇒ ℓ`, `C ∧ U ⇏ ⊥`, and
`ℓ, ¬ℓ ∉ U`. -/
theorem prop_sem_up_lit {U : Set (Literal V)} (hU : ConsistentLitSet U) (C : Clause V)
    (ℓ : Literal V) :
    ClassUnitPropLit U C ℓ ↔
      (∀ σ : V → Bool, (∀ u ∈ U, Literal.eval σ u = true) → C.eval σ = true →
        Literal.eval σ ℓ = true) ∧
      (∃ σ : V → Bool, (∀ u ∈ U, Literal.eval σ u = true) ∧ C.eval σ = true) ∧
      ℓ ∉ U ∧ ℓ.negate ∉ U := by
  constructor
  · rintro ⟨hℓC, hℓnot, hℓneg, hrest⟩
    refine ⟨?_, ?_, hℓnot, hℓneg⟩
    · intro σ hσU hCtrue
      rcases (Clause.eval_eq_true_iff σ C).mp hCtrue with ⟨l, hlC, hσl⟩
      by_cases hle : l = ℓ
      · subst hle
        exact (Literal.eval_eq_true_iff σ l).mpr hσl
      · exfalso
        have hneg := hσU l.negate (hrest l hlC hle)
        rw [Literal.eval_negate, (Literal.eval_eq_true_iff σ l).mpr hσl] at hneg
        simp at hneg
    · rcases exists_eval_of_consistent hU ℓ hℓneg with ⟨σ, hσU, hσℓ⟩
      exact ⟨σ, hσU,
        (Clause.eval_eq_true_iff σ C).mpr ⟨ℓ, hℓC, (Literal.eval_eq_true_iff σ ℓ).mp hσℓ⟩⟩
  · rintro ⟨hent, ⟨σ₀, hσ₀U, hσ₀C⟩, hℓnot, hℓneg⟩
    have hall : ∀ l' ∈ C, l' ≠ ℓ → l'.negate ∈ U := by
      intro l' hl'C hne
      by_contra hnot
      have hcompat : ℓ.negate ≠ l'.negate := fun heq ↦ by
        apply hne
        rw [← negate_negate l', ← heq, negate_negate]
      rcases exists_eval_two_of_consistent hU ℓ.negate l'
          (by simpa [negate_negate] using hℓnot) hnot hcompat with ⟨σ, hσU, hσℓn, hσl'⟩
      have hCtrue : C.eval σ = true :=
        (Clause.eval_eq_true_iff σ C).mpr ⟨l', hl'C, (Literal.eval_eq_true_iff σ l').mp hσl'⟩
      have hσℓ := hent σ hσU hCtrue
      rw [Literal.eval_negate, hσℓ] at hσℓn
      simp at hσℓn
    have hℓC : ℓ ∈ C := by
      rcases (Clause.eval_eq_true_iff σ₀ C).mp hσ₀C with ⟨l, hlC, hσl⟩
      by_cases hle : l = ℓ
      · exact hle ▸ hlC
      · exfalso
        have hneg := hσ₀U l.negate (hall l hlC hle)
        rw [Literal.eval_negate, (Literal.eval_eq_true_iff σ₀ l).mpr hσl] at hneg
        simp at hneg
    exact ⟨hℓC, hℓnot, hℓneg, hall⟩

/-! ### Operational Classical Unit Propagation (`ClassUPState`, `ClassUPStep`, `ClassUPReach`) -/

/-- State of classical unit propagation: either a consistent set of unit literals or `⊥`. -/
inductive ClassUPState (V : Type*)
  | consistent (U : Set (Literal V)) (hU : ConsistentLitSet U)
  | bot

/-- One step of classical unit propagation from clause set `φ`. -/
inductive ClassUPStep (φ : Set (Clause V)) : ClassUPState V → ClassUPState V → Prop
  | lit {U : Set (Literal V)} {hU : ConsistentLitSet U} {C : Clause V} {ℓ : Literal V}
      (hC : C ∈ φ) (hup : ClassUnitPropLit U C ℓ) :
      ClassUPStep φ (.consistent U hU)
        (.consistent (insert ℓ U) (consistentLitSet_insert hU hup.negate_notMem))
  | bot {U : Set (Literal V)} {hU : ConsistentLitSet U} {C : Clause V}
      (hC : C ∈ φ) (hbot : ClassUnitPropBot U C) :
      ClassUPStep φ (.consistent U hU) .bot

/-- Multi-step classical unit propagation from clause set `φ`. -/
@[expose] def ClassUPReach (φ : Set (Clause V)) (s₁ s₂ : ClassUPState V) : Prop :=
  Relation.ReflTransGen (ClassUPStep φ) s₁ s₂

/-- Soundness of classical unit propagation: any assignment satisfying `φ` and the starting unit
set satisfies every derived unit set and can never reach `.bot`. -/
theorem ClassUPReach.sound {φ : Set (Clause V)} {s₁ s₂ : ClassUPState V}
    (h : ClassUPReach φ s₁ s₂) {σ : V → Bool}
    (hφ : ∀ C ∈ φ, C.eval σ = true) :
    match s₁, s₂ with
    | .consistent U _, .consistent W _ =>
        (∀ u ∈ U, Literal.eval σ u = true) → ∀ w ∈ W, Literal.eval σ w = true
    | .consistent U _, .bot =>
        (∀ u ∈ U, Literal.eval σ u = true) → False
    | .bot, _ => True := by
  induction h with
  | refl =>
    cases s₁ with
    | consistent U hU => exact fun hUσ ↦ hUσ
    | bot => trivial
  | tail _ hstep ih =>
    cases hstep with
    | lit hC hup =>
      cases s₁ with
      | bot => trivial
      | consistent U hU =>
        intro hUσ w hw
        have hU'σ := ih hUσ
        rcases Set.mem_insert_iff.mp hw with rfl | hw'
        · exact ((prop_sem_up_lit (by assumption) _ _).mp hup).1 σ hU'σ (hφ _ hC)
        · exact hU'σ w hw'
    | bot hC hbot =>
      cases s₁ with
      | bot => trivial
      | consistent U hU =>
        intro hUσ
        have hU'σ := ih hUσ
        have hfalse := (prop_sem_up_bot (by assumption) _).mp hbot σ hU'σ
        have htrue := hφ _ hC
        rw [htrue] at hfalse
        simp at hfalse

/-- Monotonicity of `ClassUPReach` under enlarging `φ`. -/
theorem ClassUPReach.mono_clauses {φ₁ φ₂ : Set (Clause V)} {s₁ s₂ : ClassUPState V}
    (h : ClassUPReach φ₁ s₁ s₂) (hsub : φ₁ ⊆ φ₂) : ClassUPReach φ₂ s₁ s₂ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    cases hstep with
    | lit hC hup => exact .lit (hsub hC) hup
    | bot hC hbot => exact .bot (hsub hC) hbot

/-- Every `ClassUPReach` between consistent states monotonically enlarges the literal set. -/
theorem ClassUPReach.consistent_subset {φ : Set (Clause V)}
    {U₁ U₂ : Set (Literal V)} {hU₁ : ConsistentLitSet U₁} {hU₂ : ConsistentLitSet U₂}
    (h : ClassUPReach φ (.consistent U₁ hU₁) (.consistent U₂ hU₂)) : U₁ ⊆ U₂ := by
  generalize hs₁ : ClassUPState.consistent U₁ hU₁ = s₁ at h
  generalize hs₂ : ClassUPState.consistent U₂ hU₂ = s₂ at h
  induction h generalizing U₂ hU₂ with
  | refl =>
    have heq := hs₁.trans hs₂.symm
    injection heq with hUeq
    exact hUeq ▸ subset_rfl
  | tail _ hstep ih =>
    rcases hstep with @⟨U', hU', _, ℓ, _, _⟩ | _
    · have hprev := ih (hU₂ := hU') rfl
      injection hs₂ with hUeq
      exact subset_trans hprev (hUeq ▸ Set.subset_insert ℓ U')
    · cases hs₂

/-! ### Classical Trails, Decision Levels, and Conflict Trails -/

/-- An entry on a classical CDCL trail: a unit literal `lit` together with either `none`
(decision) or `some R` (unit propagation using reason clause `R`). -/
structure ClassTrailEntry (V : Type*) where
  /-- The assigned unit literal. -/
  lit : Literal V
  /-- `none` for a decision, `some R` for a unit propagation with reason clause `R`. -/
  reason : Option (Clause V)

/-- Set of unit literals appearing on classical trail `T`. -/
def classTrailLits (T : List (ClassTrailEntry V)) : Set (Literal V) :=
  {ℓ | ∃ e ∈ T, e.lit = ℓ}

/-- Membership characterization for `classTrailLits`. -/
theorem mem_classTrailLits_iff (T : List (ClassTrailEntry V)) (ℓ : Literal V) :
    ℓ ∈ classTrailLits T ↔ ∃ e ∈ T, e.lit = ℓ := Iff.rfl

/-- `classTrailLits` of the empty trail is empty. -/
theorem classTrailLits_nil : classTrailLits ([] : List (ClassTrailEntry V)) = ∅ := by
  ext ℓ; simp [classTrailLits]

/-- `classTrailLits` after appending one entry. -/
theorem classTrailLits_append_singleton (T : List (ClassTrailEntry V)) (e : ClassTrailEntry V) :
    classTrailLits (T ++ [e]) = insert e.lit (classTrailLits T) := by
  ext ℓ
  simp only [classTrailLits, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨a, ha | rfl, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨e, Or.inr rfl, rfl⟩
    · exact ⟨a, Or.inl ha, rfl⟩

/-- Helper reconstructing a trail entry from its `reason` field. -/
theorem classTrailEntry_eq_mk {T : List (ClassTrailEntry V)} {i : ℕ} (hi : i < T.length)
    {r : Option (Clause V)} (hr : (T[i]'hi).reason = r) :
    T[i]'hi = ⟨(T[i]'hi).lit, r⟩ := by
  cases h : T[i]'hi
  simp only [h] at hr
  subst hr
  rfl

/-- A valid classical CDCL trail w.r.t. clause set `φ`: every entry is either an unassigned
decision literal or a classical unit propagation from a clause in `φ`. -/
inductive ClassValidTrail (φ : Set (Clause V)) : List (ClassTrailEntry V) → Prop
  | nil : ClassValidTrail φ []
  | decision {T : List (ClassTrailEntry V)} {ℓ : Literal V} :
      ClassValidTrail φ T →
      ℓ ∉ classTrailLits T → ℓ.negate ∉ classTrailLits T →
      ClassValidTrail φ (T ++ [⟨ℓ, none⟩])
  | propagate {T : List (ClassTrailEntry V)} {ℓ : Literal V} {R : Clause V} :
      ClassValidTrail φ T → R ∈ φ → ClassUnitPropLit (classTrailLits T) R ℓ →
      ClassValidTrail φ (T ++ [⟨ℓ, some R⟩])

/-- Every valid classical trail yields a consistent set of literals. -/
theorem ClassValidTrail.consistent {φ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ T) : ConsistentLitSet (classTrailLits T) := by
  induction h with
  | nil =>
    rw [classTrailLits_nil]
    intro _ hm; exact hm.elim
  | decision _ _ hneg ih =>
    rw [classTrailLits_append_singleton]
    exact consistentLitSet_insert ih hneg
  | propagate _ _ hup ih =>
    rw [classTrailLits_append_singleton]
    exact consistentLitSet_insert ih hup.negate_notMem

/-- Distinct positions on a valid classical trail always assign distinct variables. -/
theorem ClassValidTrail.nodup_vars {φ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ T) :
    ∀ {i j : ℕ} (hi : i < T.length) (hj : j < T.length),
      (T[i]).lit.1 = (T[j]).lit.1 → i = j := by
  induction h with
  | nil => intro _ _ hi; simp at hi
  | @decision T₀ ℓ _ hnot hneg ih =>
    intro i j hi hj heq
    have hfresh : ∀ k (hk : k < T₀.length), (T₀[k]).lit.1 ≠ ℓ.1 := by
      intro k hk hv
      cases hb₁ : (T₀[k]).lit.2 <;> cases hb₂ : ℓ.2
      · have : (T₀[k]).lit = ℓ := Prod.ext hv (by rw [hb₁, hb₂])
        exact hnot ⟨T₀[k], List.getElem_mem hk, this⟩
      · have : (T₀[k]).lit = ℓ.negate := Prod.ext hv (by simp [Std.Sat.Literal.negate, hb₁, hb₂])
        exact hneg ⟨T₀[k], List.getElem_mem hk, this⟩
      · have : (T₀[k]).lit = ℓ.negate := Prod.ext hv (by simp [Std.Sat.Literal.negate, hb₁, hb₂])
        exact hneg ⟨T₀[k], List.getElem_mem hk, this⟩
      · have : (T₀[k]).lit = ℓ := Prod.ext hv (by rw [hb₁, hb₂])
        exact hnot ⟨T₀[k], List.getElem_mem hk, this⟩
    by_cases hi₀ : i < T₀.length <;> by_cases hj₀ : j < T₀.length
    · rw [List.getElem_append_left hi₀, List.getElem_append_left hj₀] at heq
      exact ih hi₀ hj₀ heq
    · have hjeq : j = T₀.length := by simp at hj; omega
      subst hjeq
      rw [List.getElem_append_left hi₀, List.getElem_append_right (le_refl _)] at heq
      simp only [Nat.sub_self, List.getElem_singleton] at heq
      exact (hfresh i hi₀ heq).elim
    · have hieq : i = T₀.length := by simp at hi; omega
      subst hieq
      rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj₀] at heq
      simp only [Nat.sub_self, List.getElem_singleton] at heq
      exact (hfresh j hj₀ heq.symm).elim
    · simp at hi hj; omega
  | @propagate T₀ ℓ R _ _ hup ih =>
    intro i j hi hj heq
    have hfresh : ∀ k (hk : k < T₀.length), (T₀[k]).lit.1 ≠ ℓ.1 := by
      intro k hk hv
      cases hb₁ : (T₀[k]).lit.2 <;> cases hb₂ : ℓ.2
      · have : (T₀[k]).lit = ℓ := Prod.ext hv (by rw [hb₁, hb₂])
        exact hup.notMem ⟨T₀[k], List.getElem_mem hk, this⟩
      · have : (T₀[k]).lit = ℓ.negate := Prod.ext hv (by simp [Std.Sat.Literal.negate, hb₁, hb₂])
        exact hup.negate_notMem ⟨T₀[k], List.getElem_mem hk, this⟩
      · have : (T₀[k]).lit = ℓ.negate := Prod.ext hv (by simp [Std.Sat.Literal.negate, hb₁, hb₂])
        exact hup.negate_notMem ⟨T₀[k], List.getElem_mem hk, this⟩
      · have : (T₀[k]).lit = ℓ := Prod.ext hv (by rw [hb₁, hb₂])
        exact hup.notMem ⟨T₀[k], List.getElem_mem hk, this⟩
    by_cases hi₀ : i < T₀.length <;> by_cases hj₀ : j < T₀.length
    · rw [List.getElem_append_left hi₀, List.getElem_append_left hj₀] at heq
      exact ih hi₀ hj₀ heq
    · have hjeq : j = T₀.length := by simp at hj; omega
      subst hjeq
      rw [List.getElem_append_left hi₀, List.getElem_append_right (le_refl _)] at heq
      simp only [Nat.sub_self, List.getElem_singleton] at heq
      exact (hfresh i hi₀ heq).elim
    · have hieq : i = T₀.length := by simp at hi; omega
      subst hieq
      rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj₀] at heq
      simp only [Nat.sub_self, List.getElem_singleton] at heq
      exact (hfresh j hj₀ heq.symm).elim
    · simp at hi hj; omega

/-- Every entry `T[i]` of a valid classical trail satisfies its decision or propagation spec
w.r.t. `classTrailLits (T.take i)`. -/
theorem ClassValidTrail.getElem_spec {φ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ T) {i : ℕ} (hi : i < T.length) :
    match (T[i]).reason with
    | none => (T[i]).lit ∉ classTrailLits (T.take i) ∧
        (T[i]).lit.negate ∉ classTrailLits (T.take i)
    | some R => R ∈ φ ∧ ClassUnitPropLit (classTrailLits (T.take i)) R (T[i]).lit := by
  induction h generalizing i with
  | nil => simp at hi
  | @decision T₀ ℓ _ hnot hneg ih =>
    by_cases hi₀ : i < T₀.length
    · have hget : (T₀ ++ [(⟨ℓ, none⟩ : ClassTrailEntry V)])[i] = T₀[i] :=
        List.getElem_append_left hi₀
      have htake : (T₀ ++ [(⟨ℓ, none⟩ : ClassTrailEntry V)]).take i = T₀.take i :=
        List.take_append_of_le_length (le_of_lt hi₀)
      simpa only [hget, htake] using ih hi₀
    · have hieq : i = T₀.length := by simp at hi; omega
      subst hieq
      have hget : (T₀ ++ [(⟨ℓ, none⟩ : ClassTrailEntry V)])[T₀.length] = ⟨ℓ, none⟩ := by simp
      have htake : (T₀ ++ [(⟨ℓ, none⟩ : ClassTrailEntry V)]).take T₀.length = T₀ := by simp
      simpa only [hget, htake] using And.intro hnot hneg
  | @propagate T₀ ℓ R _ hR hup ih =>
    by_cases hi₀ : i < T₀.length
    · have hget : (T₀ ++ [(⟨ℓ, some R⟩ : ClassTrailEntry V)])[i] = T₀[i] :=
        List.getElem_append_left hi₀
      have htake : (T₀ ++ [(⟨ℓ, some R⟩ : ClassTrailEntry V)]).take i = T₀.take i :=
        List.take_append_of_le_length (le_of_lt hi₀)
      simpa only [hget, htake] using ih hi₀
    · have hieq : i = T₀.length := by simp at hi; omega
      subst hieq
      have hget : (T₀ ++ [(⟨ℓ, some R⟩ : ClassTrailEntry V)])[T₀.length] = ⟨ℓ, some R⟩ := by simp
      have htake : (T₀ ++ [(⟨ℓ, some R⟩ : ClassTrailEntry V)]).take T₀.length = T₀ := by simp
      simpa only [hget, htake] using And.intro hR hup

/-- Every valid classical trail on a finite variable type `V` has length at most `|V|`. -/
theorem ClassValidTrail.length_le_card [Fintype V] {φ : Set (Clause V)}
    {T : List (ClassTrailEntry V)} (h : ClassValidTrail φ T) :
    T.length ≤ Fintype.card V := by
  let f : Fin T.length → V := fun i ↦ (T[i.1]).lit.1
  have hf : Function.Injective f := fun i j hij ↦ Fin.ext (h.nodup_vars i.2 j.2 hij)
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Every prefix `T.take k` of a valid classical trail is valid. -/
theorem ClassValidTrail.take {φ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ T) (k : ℕ) : ClassValidTrail φ (T.take k) := by
  induction h generalizing k with
  | nil => simpa using ClassValidTrail.nil
  | @decision T₀ ℓ hT hnot hneg ih =>
    by_cases hk : k ≤ T₀.length
    · rw [List.take_append_of_le_length hk]; exact ih k
    · have hk' : (T₀ ++ [(⟨ℓ, none⟩ : ClassTrailEntry V)]).length ≤ k := by simp; omega
      rw [List.take_of_length_le hk']
      exact .decision hT hnot hneg
  | @propagate T₀ ℓ R hT hR hup ih =>
    by_cases hk : k ≤ T₀.length
    · rw [List.take_append_of_le_length hk]; exact ih k
    · have hk' : (T₀ ++ [(⟨ℓ, some R⟩ : ClassTrailEntry V)]).length ≤ k := by simp; omega
      rw [List.take_of_length_le hk']
      exact .propagate hT hR hup

/-- Monotonicity of `ClassValidTrail` under enlarging `φ`. -/
theorem ClassValidTrail.mono_clauses {φ₁ φ₂ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ₁ T) (hsub : φ₁ ⊆ φ₂) : ClassValidTrail φ₂ T := by
  induction h with
  | nil => exact .nil
  | decision _ h1 h2 ih => exact .decision ih h1 h2
  | propagate _ hR hup ih => exact .propagate ih (hsub hR) hup

/-- Number of decisions on classical trail `T`. -/
def classMaxLevel (T : List (ClassTrailEntry V)) : ℕ :=
  (T.filter (fun e ↦ e.reason.isNone)).length

/-- Auxiliary recursive definition for `classLevelPrefix`. -/
def classLevelPrefixAux (ℓ : ℕ) : ℕ → List (ClassTrailEntry V) → List (ClassTrailEntry V)
  | _, [] => []
  | cur, e :: rest =>
    let nxt := if e.reason.isNone then cur + 1 else cur
    if nxt ≤ ℓ then e :: classLevelPrefixAux ℓ nxt rest else []

/-- Prefix of `T` consisting of all entries at decision level at most `ℓ`. -/
def classLevelPrefix (T : List (ClassTrailEntry V)) (ℓ : ℕ) : List (ClassTrailEntry V) :=
  classLevelPrefixAux ℓ 0 T

/-- Set of unit literals at decision level at most `ℓ`. -/
def classLevelLits (T : List (ClassTrailEntry V)) (ℓ : ℕ) : Set (Literal V) :=
  classTrailLits (classLevelPrefix T ℓ)

/-- Characterization of `classLevelLits`. -/
theorem classLevelLits_eq (T : List (ClassTrailEntry V)) (ℓ : ℕ) :
    classLevelLits T ℓ = classTrailLits (classLevelPrefix T ℓ) := by rfl

/-- `classMaxLevel` of empty trail is `0`. -/
theorem classMaxLevel_nil : classMaxLevel ([] : List (ClassTrailEntry V)) = 0 := by rfl

/-- `classMaxLevel` after appending one entry. -/
theorem classMaxLevel_append_singleton (T : List (ClassTrailEntry V)) (e : ClassTrailEntry V) :
    classMaxLevel (T ++ [e]) = classMaxLevel T + if e.reason.isNone then 1 else 0 := by
  simp only [classMaxLevel, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp

private theorem classLevelPrefixAux_eq_take (ℓ cur : ℕ) (T : List (ClassTrailEntry V)) :
    classLevelPrefixAux ℓ cur T = T.take (classLevelPrefixAux ℓ cur T).length := by
  induction T generalizing cur with
  | nil => simp [classLevelPrefixAux]
  | cons e rest ih =>
    unfold classLevelPrefixAux
    dsimp only
    let nxt := if e.reason.isNone then cur + 1 else cur
    change (if nxt ≤ ℓ then e :: classLevelPrefixAux ℓ nxt rest else []) =
      (e :: rest).take (if nxt ≤ ℓ then e :: classLevelPrefixAux ℓ nxt rest else []).length
    by_cases h : nxt ≤ ℓ
    · simp only [h, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg (e :: ·) (ih nxt)
    · simp [h]

/-- `classLevelPrefix T ℓ` is a prefix `T.take k` of `T`. -/
theorem classLevelPrefix_eq_take (T : List (ClassTrailEntry V)) (ℓ : ℕ) :
    classLevelPrefix T ℓ = T.take (classLevelPrefix T ℓ).length :=
  classLevelPrefixAux_eq_take ℓ 0 T

/-- `classLevelPrefix` preserves `ClassValidTrail`. -/
theorem ClassValidTrail.levelPrefix {φ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ T) (ℓ : ℕ) : ClassValidTrail φ (classLevelPrefix T ℓ) := by
  rw [classLevelPrefix_eq_take]
  exact h.take _

private theorem classLevelPrefixAux_append_singleton (ℓ cur : ℕ) (T : List (ClassTrailEntry V))
    (e : ClassTrailEntry V) :
    classLevelPrefixAux ℓ cur (T ++ [e]) =
      if cur + classMaxLevel T + (if e.reason.isNone then 1 else 0) ≤ ℓ
      then T ++ [e]
      else classLevelPrefixAux ℓ cur T := by
  induction T generalizing cur with
  | nil =>
    simp only [List.nil_append, classLevelPrefixAux, classMaxLevel_nil, Nat.add_zero]
    by_cases he : e.reason.isNone = true
    · simp only [he, ↓reduceIte]
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  | cons a rest ih =>
    simp only [List.cons_append]
    have hmax_cons : classMaxLevel (a :: rest) =
        (if a.reason.isNone then 1 else 0) + classMaxLevel rest := by
      simp only [classMaxLevel, List.filter_cons]
      split_ifs
      · simp; omega
      · simp
    unfold classLevelPrefixAux
    dsimp only
    by_cases ha : a.reason.isNone = true
    · simp only [ha, ↓reduceIte] at hmax_cons ⊢
      by_cases h1 : cur + 1 ≤ ℓ
      · simp only [h1, ↓reduceIte, ih (cur + 1), hmax_cons]
        by_cases hc : cur + (1 + classMaxLevel rest) + (if e.reason.isNone then 1 else 0) ≤ ℓ
        · have hc' : cur + 1 + classMaxLevel rest + (if e.reason.isNone then 1 else 0) ≤ ℓ := by
            omega
          simp only [hc, hc', ↓reduceIte]
        · have hc' : ¬ (cur + 1 + classMaxLevel rest + (if e.reason.isNone then 1 else 0) ≤ ℓ) :=
            by omega
          simp only [hc, hc', ↓reduceIte]
      · have hnot : ¬ (cur + classMaxLevel (a :: rest) + (if e.reason.isNone then 1 else 0) ≤ ℓ) :=
          by omega
        simp only [h1, hnot, ↓reduceIte]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hmax_cons ⊢
      by_cases h1 : cur ≤ ℓ
      · simp only [h1, ↓reduceIte, ih cur, hmax_cons]
        split_ifs <;> rfl
      · have hnot : ¬ (cur + classMaxLevel (a :: rest) + (if e.reason.isNone then 1 else 0) ≤ ℓ) :=
          by omega
        simp only [h1, hnot, ↓reduceIte]

/-- Appending one entry to `classLevelPrefix`. -/
theorem classLevelPrefix_append_singleton (T : List (ClassTrailEntry V)) (e : ClassTrailEntry V)
    (ℓ : ℕ) :
    classLevelPrefix (T ++ [e]) ℓ =
      if classMaxLevel (T ++ [e]) ≤ ℓ then T ++ [e] else classLevelPrefix T ℓ := by
  unfold classLevelPrefix
  rw [classLevelPrefixAux_append_singleton, Nat.zero_add, ← classMaxLevel_append_singleton]

/-- `classLevelPrefix T ℓ = T` whenever `classMaxLevel T ≤ ℓ`. -/
theorem classLevelPrefix_of_ge_maxLevel {T : List (ClassTrailEntry V)} {ℓ : ℕ}
    (h : classMaxLevel T ≤ ℓ) : classLevelPrefix T ℓ = T := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T₀ e _ =>
    rw [classLevelPrefix_append_singleton]
    simp only [h, ↓reduceIte]

/-- `classMaxLevel` of `classLevelPrefix T ℓ` is `min (classMaxLevel T) ℓ`. -/
theorem classMaxLevel_levelPrefix (T : List (ClassTrailEntry V)) (ℓ : ℕ) :
    classMaxLevel (classLevelPrefix T ℓ) = min (classMaxLevel T) ℓ := by
  induction T using List.reverseRecOn with
  | nil => simp [classLevelPrefix, classLevelPrefixAux, classMaxLevel_nil]
  | append_singleton T₀ e ih =>
    rw [classLevelPrefix_append_singleton]
    have hmax := classMaxLevel_append_singleton T₀ e
    by_cases hle : classMaxLevel (T₀ ++ [e]) ≤ ℓ
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte, ih]
      split_ifs at hmax <;> omega

/-- Structure of the last decision level on a classical trail with `classMaxLevel T = d + 1`. -/
theorem classLastDecision_spec {T : List (ClassTrailEntry V)} {d : ℕ}
    (hmax : classMaxLevel T = d + 1) :
    let k := (classLevelPrefix T d).length
    k < T.length ∧ (∃ hk : k < T.length, (T[k]).reason = none) ∧
    ∀ j (hj : j < T.length), k < j → (T[j]).reason.isSome := by
  induction T using List.reverseRecOn generalizing d with
  | nil => simp [classMaxLevel_nil] at hmax
  | append_singleton T₀ e ih =>
    have hmax_eq := classMaxLevel_append_singleton T₀ e
    have hlp : classLevelPrefix (T₀ ++ [e]) d = classLevelPrefix T₀ d := by
      rw [classLevelPrefix_append_singleton]
      have hnot : ¬ classMaxLevel (T₀ ++ [e]) ≤ d := by omega
      simp only [hnot, ↓reduceIte]
    by_cases he : e.reason.isNone = true
    · simp only [he, ↓reduceIte] at hmax_eq
      have hd : classMaxLevel T₀ = d := by omega
      have hlp0 : classLevelPrefix T₀ d = T₀ := classLevelPrefix_of_ge_maxLevel (le_of_eq hd)
      have hk : (classLevelPrefix (T₀ ++ [e]) d).length = T₀.length := by rw [hlp, hlp0]
      refine ⟨by rw [hk]; simp, ⟨by rw [hk]; simp, ?_⟩, ?_⟩
      · simp only [hk, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact Option.isNone_iff_eq_none.mp he
      · intro j hj hgt
        simp only [hk, List.length_append, List.length_singleton] at hj hgt
        omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hmax_eq
      have hd : classMaxLevel T₀ = d + 1 := by omega
      rcases ih hd with ⟨hlt0, ⟨hk0, hnone0⟩, hsome0⟩
      have hk : (classLevelPrefix (T₀ ++ [e]) d).length = (classLevelPrefix T₀ d).length := by
        rw [hlp]
      refine ⟨by rw [hk]; simp; omega, ⟨by rw [hk]; simp; omega, ?_⟩, ?_⟩
      · simp only [hk]
        rw [List.getElem_append_left hk0]
        exact hnone0
      · intro j hj hgt
        simp only [hk] at hgt
        by_cases hj0 : j < T₀.length
        · rw [List.getElem_append_left hj0]
          exact hsome0 j hj0 hgt
        · have hjeq : j = T₀.length := by simp at hj; omega
          subst hjeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          cases hr : e.reason with
          | none => simp [hr] at he
          | some _ => rfl

/-- A classical conflict trail ending in contradiction `⊥` via `botReason ∈ φ`. -/
structure ClassConflictTrail (φ : Set (Clause V)) where
  /-- Chronological trail of decision and propagated unit literals. -/
  trail : List (ClassTrailEntry V)
  /-- Trail validity invariant. -/
  valid : ClassValidTrail φ trail
  /-- Reason clause `R_⊥ ∈ φ` falsified by the trail. -/
  botReason : Clause V
  /-- `R_⊥ ∈ φ`. -/
  botReason_mem : botReason ∈ φ
  /-- `R_⊥` deduces `⊥` from `classTrailLits trail`. -/
  bot_prop : ClassUnitPropBot (classTrailLits trail) botReason

/-- Reason clauses appearing on a classical conflict trail (including `botReason`). -/
def ClassConflictTrail.reasonClauses {φ : Set (Clause V)} (ct : ClassConflictTrail φ) :
    Set (Clause V) :=
  {C | C = ct.botReason ∨ ∃ e ∈ ct.trail, e.reason = some C}

/-- Membership characterization for `ClassConflictTrail.reasonClauses`. -/
theorem ClassConflictTrail.mem_reasonClauses_iff {φ : Set (Clause V)}
    (ct : ClassConflictTrail φ) (C : Clause V) :
    C ∈ ct.reasonClauses ↔ C = ct.botReason ∨ ∃ e ∈ ct.trail, e.reason = some C := Iff.rfl

/-- Every reason clause of `ct` belongs to `φ`. -/
theorem ClassConflictTrail.reasonClauses_subset {φ : Set (Clause V)}
    (ct : ClassConflictTrail φ) : ct.reasonClauses ⊆ φ := by
  intro C hC
  rcases hC with rfl | ⟨e, he, hr⟩
  · exact ct.botReason_mem
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hspec := ct.valid.getElem_spec hi
    rw [hr] at hspec
    exact hspec.1

/-- Set of negations of literals appearing in a classical clause `C`. -/
def negLitSet (C : Clause V) : Set (Literal V) :=
  {ℓ | ℓ.negate ∈ C}

/-- Membership characterization for `negLitSet`. -/
theorem mem_negLitSet_iff (C : Clause V) (ℓ : Literal V) :
    ℓ ∈ negLitSet C ↔ ℓ.negate ∈ C := Iff.rfl

end CslibFrontier.Logics.Propositional.CDCL
