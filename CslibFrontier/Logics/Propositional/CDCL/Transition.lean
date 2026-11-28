module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.CDCL.ImplicationGraph

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap

/-!
# Classical CDCL Transition System and Resolution Bridge

Confluence and termination of classical unit propagation, conflict and asserting clauses, the
classical CDCL transition system with arbitrary learning schemes, soundness, absorption and
asserting-like decompositions, and an exact bridge to `Cslib.Logic.PL.CNF.IsProof`.

## Main definitions

* `CslibFrontier.Logics.Propositional.CDCL.ClassUPFixpoint`
* `CslibFrontier.Logics.Propositional.CDCL.ClassIsConflictClause`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassIsAssertingLevel`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassIsAssertingClause`
* `CslibFrontier.Logics.Propositional.CDCL.ClassCDCLState`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassCDCLOutcome`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassLearningScheme`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassOracleScheme`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassCDCLStep`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassCDCLRun`
* `CslibFrontier.Logics.Propositional.CDCL.ClassConflictLike`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassIsAbsorbed`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassIsAssertingLike`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassResProof`

## Main results

* `CslibFrontier.Logics.Propositional.CDCL.classUP_confluent`,
  `CslibFrontier.Logics.Propositional.CDCL.classUP_terminates`: confluence and termination of
  classical unit propagation.
* `CslibFrontier.Logics.Propositional.CDCL.classCDCL_sound`: soundness of classical CDCL.
* `CslibFrontier.Logics.Propositional.CDCL.isProof_toClassResProof`,
  `CslibFrontier.Logics.Propositional.CDCL.ClassResProof.toIsProof`: equivalence with
  `Cslib.Logic.PL.CNF.IsProof`.
-/

public section

namespace CslibFrontier.Logics.Propositional.CDCL

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Classical UP Fixed Points, Confluence, Monotonicity, and Termination -/

/-- Subsets of consistent literal sets are consistent. -/
theorem ConsistentLitSet.subset {U₁ U₂ : Set (Literal V)} (h : ConsistentLitSet U₂)
    (hle : U₁ ⊆ U₂) : ConsistentLitSet U₁ :=
  (consistentLitSet_iff _).mpr fun x hx hxn ↦ (consistentLitSet_iff _).mp h x (hle hx) (hle hxn)

/-- A `ClassUPState` is a **fixed point** under `φ` if no classical UP step applies. -/
def ClassUPFixpoint (φ : Set (Clause V)) (s : ClassUPState V) : Prop :=
  ∀ s', ¬ ClassUPStep φ s s'

/-- Characterization of `ClassUPFixpoint`. -/
theorem classUPFixpoint_iff (φ : Set (Clause V)) (s : ClassUPState V) :
    ClassUPFixpoint φ s ↔ ∀ s', ¬ ClassUPStep φ s s' := Iff.rfl

/-- Any `ClassUPReach` starting from a fixed point stays at that fixed point. -/
theorem classUPReach_eq_of_fixpoint {φ : Set (Clause V)} {s₁ s₂ : ClassUPState V}
    (h : ClassUPReach φ s₁ s₂) (hfix : ClassUPFixpoint φ s₁) : s₁ = s₂ := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact ((classUPFixpoint_iff ..).mp hfix _ hstep).elim

/-- One-step diamond property for `ClassUPStep` (closes in `≤ 1` step on each side). -/
private theorem classUPStep_diamond {φ : Set (Clause V)} {s s₁ s₂ : ClassUPState V}
    (h₁ : ClassUPStep φ s s₁) (h₂ : ClassUPStep φ s s₂) :
    ∃ t, Relation.ReflGen (ClassUPStep φ) s₁ t ∧ Relation.ReflGen (ClassUPStep φ) s₂ t := by
  match h₁, h₂ with
  | @ClassUPStep.bot _ _ _ _ _ _ _, @ClassUPStep.bot _ _ _ _ _ _ _ =>
    exact ⟨.bot, .refl, .refl⟩
  | @ClassUPStep.bot _ _ U hU C₁ hC₁ hbot₁, @ClassUPStep.lit _ _ _ _ C₂ ℓ₂ hC₂ hup₂ =>
    have hbot' : ClassUnitPropBot (insert ℓ₂ U) C₁ :=
      (classUnitPropBot_iff ..).mpr fun l hl ↦
        Set.mem_insert_of_mem _ ((classUnitPropBot_iff ..).mp hbot₁ l hl)
    exact ⟨.bot, .refl, .single (.bot hC₁ hbot')⟩
  | @ClassUPStep.lit _ _ U hU C₁ ℓ₁ hC₁ hup₁, @ClassUPStep.bot _ _ _ _ C₂ hC₂ hbot₂ =>
    have hbot' : ClassUnitPropBot (insert ℓ₁ U) C₂ :=
      (classUnitPropBot_iff ..).mpr fun l hl ↦
        Set.mem_insert_of_mem _ ((classUnitPropBot_iff ..).mp hbot₂ l hl)
    exact ⟨.bot, .single (.bot hC₂ hbot'), .refl⟩
  | @ClassUPStep.lit _ _ U hU C₁ ℓ₁ hC₁ hup₁, @ClassUPStep.lit _ _ _ _ C₂ ℓ₂ hC₂ hup₂ =>
    by_cases h12 : ℓ₁ = ℓ₂
    · subst h12; exact ⟨_, .refl, .refl⟩
    · by_cases hneg : ℓ₁ = ℓ₂.negate
      · have hbot₁ : ClassUnitPropBot (insert ℓ₁ U) C₂ :=
          (classUnitPropBot_iff ..).mpr fun l hl ↦ by
            by_cases hl₂ : l = ℓ₂
            · exact hl₂ ▸ hneg ▸ Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (hup₂.others l hl hl₂)
        have hbot₂ : ClassUnitPropBot (insert ℓ₂ U) C₁ :=
          (classUnitPropBot_iff ..).mpr fun l hl ↦ by
            by_cases hl₁ : l = ℓ₁
            · have h21 : ℓ₂ = ℓ₁.negate := by rw [hneg, negate_negate]
              exact hl₁ ▸ h21 ▸ Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (hup₁.others l hl hl₁)
        exact ⟨.bot, .single (.bot hC₂ hbot₁), .single (.bot hC₁ hbot₂)⟩
      · have hup₁' : ClassUnitPropLit (insert ℓ₂ U) C₁ ℓ₁ :=
          ⟨hup₁.mem,
           fun h ↦ by
             rcases Set.mem_insert_iff.mp h with heq | hm
             · exact h12 heq
             · exact hup₁.notMem hm,
           fun h ↦ by
             rcases Set.mem_insert_iff.mp h with heq | hm
             · exact hneg (by rw [← heq, negate_negate])
             · exact hup₁.negate_notMem hm,
           fun l' hl' hne ↦ Set.mem_insert_of_mem _ (hup₁.others l' hl' hne)⟩
        have hup₂' : ClassUnitPropLit (insert ℓ₁ U) C₂ ℓ₂ :=
          ⟨hup₂.mem,
           fun h ↦ by
             rcases Set.mem_insert_iff.mp h with heq | hm
             · exact h12 heq.symm
             · exact hup₂.notMem hm,
           fun h ↦ by
             rcases Set.mem_insert_iff.mp h with heq | hm
             · exact hneg heq.symm
             · exact hup₂.negate_notMem hm,
           fun l' hl' hne ↦ Set.mem_insert_of_mem _ (hup₂.others l' hl' hne)⟩
        have hcomm : insert ℓ₂ (insert ℓ₁ U) = insert ℓ₁ (insert ℓ₂ U) := Set.insert_comm ..
        refine ⟨.consistent (insert ℓ₂ (insert ℓ₁ U))
            (consistentLitSet_insert (consistentLitSet_insert hU hup₁.negate_notMem)
              hup₂'.negate_notMem),
          .single (.lit hC₂ hup₂'), ?_⟩
        have hstep := ClassUPStep.lit (hU := consistentLitSet_insert hU hup₂.negate_notMem)
          hC₁ hup₁'
        have hst : ClassUPState.consistent (insert ℓ₁ (insert ℓ₂ U))
            (consistentLitSet_insert (consistentLitSet_insert hU hup₂.negate_notMem)
              hup₁'.negate_notMem) =
            ClassUPState.consistent (insert ℓ₂ (insert ℓ₁ U))
              (consistentLitSet_insert (consistentLitSet_insert hU hup₁.negate_notMem)
                hup₂'.negate_notMem) := by
          congr 1; exact hcomm.symm
        rw [hst] at hstep
        exact .single hstep

/-- Strip lemma for classical unit propagation. -/
private theorem classUP_strip {φ : Set (Clause V)} {s s₁ s₂ : ClassUPState V}
    (h₁ : ClassUPStep φ s s₁) (h₂ : ClassUPReach φ s s₂) :
    ∃ t, ClassUPReach φ s₁ t ∧ Relation.ReflGen (ClassUPStep φ) s₂ t := by
  induction h₂ generalizing s₁ with
  | refl => exact ⟨s₁, .refl, .single h₁⟩
  | tail _ hstep ih =>
    rcases ih h₁ with ⟨m, hm₁, hm₂⟩
    cases hm₂ with
    | refl => exact ⟨_, hm₁.tail hstep, .refl⟩
    | single hsm =>
      rcases classUPStep_diamond hsm hstep with ⟨t, hmt, hst⟩
      exact ⟨t, hm₁.trans hmt.to_reflTransGen, hst⟩

/-- **Confluence of classical unit propagation**. -/
theorem classUP_confluent {φ : Set (Clause V)} {s s₁ s₂ : ClassUPState V}
    (h₁ : ClassUPReach φ s s₁) (h₂ : ClassUPReach φ s s₂) :
    ∃ t, ClassUPReach φ s₁ t ∧ ClassUPReach φ s₂ t := by
  induction h₁ generalizing s₂ with
  | refl => exact ⟨s₂, h₂, .refl⟩
  | tail _ hstep ih =>
    rcases ih h₂ with ⟨m, hm₁, hm₂⟩
    rcases classUP_strip hstep hm₁ with ⟨t, ht₁, ht₂⟩
    exact ⟨t, ht₁, hm₂.trans ht₂.to_reflTransGen⟩

private theorem ClassUPReach.mono_litset_aux {φ : Set (Clause V)} {s₁ s : ClassUPState V}
    (h : ClassUPReach φ s₁ s) :
    ∀ {U₁ U₂ : Set (Literal V)} {hU₁ : ConsistentLitSet U₁} {hU₂ : ConsistentLitSet U₂},
      s₁ = .consistent U₁ hU₁ → U₁ ⊆ U₂ →
      match s with
      | .bot => ClassUPReach φ (.consistent U₂ hU₂) .bot
      | .consistent W _ =>
        ClassUPReach φ (.consistent U₂ hU₂) .bot ∨
        ∃ (W' : Set (Literal V)) (hW' : ConsistentLitSet W'),
          W ⊆ W' ∧ ClassUPReach φ (.consistent U₂ hU₂) (.consistent W' hW') := by
  induction h with
  | refl =>
    intro U₁ U₂ hU₁ hU₂ hs₁ hle
    subst hs₁
    exact Or.inr ⟨U₂, hU₂, hle, .refl⟩
  | tail _ hstep ih =>
    intro U₁ U₂ hU₁ hU₂ hs₁ hle
    cases hstep with
    | bot hC hbot =>
      rcases ih hs₁ hle with hbot2 | ⟨W', hW', hWle, hreach2⟩
      · exact hbot2
      · have hbot' : ClassUnitPropBot W' _ :=
          (classUnitPropBot_iff ..).mpr fun l hl ↦
            hWle ((classUnitPropBot_iff ..).mp hbot l hl)
        exact hreach2.tail (.bot hC hbot')
    | lit hC hup =>
      rename_i U_b hU_b C_b ℓ_b _
      rcases ih hs₁ hle with hbot2 | ⟨W', hW', hWle, hreach2⟩
      · exact Or.inl hbot2
      · by_cases hℓW' : ℓ_b ∈ W'
        · refine Or.inr ⟨W', hW', ?_, hreach2⟩
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hxU
          · exact hℓW'
          · exact hWle hxU
        · by_cases hℓnW' : ℓ_b.negate ∈ W'
          · left
            have hbot' : ClassUnitPropBot W' C_b :=
              (classUnitPropBot_iff ..).mpr fun l hl ↦ by
                by_cases hle' : l = ℓ_b
                · exact hle' ▸ hℓnW'
                · exact hWle (hup.others l hl hle')
            exact hreach2.tail (.bot hC hbot')
          · right
            have hup' : ClassUnitPropLit W' C_b ℓ_b :=
              ⟨hup.mem, hℓW', hℓnW', fun l' hl' hne ↦ hWle (hup.others l' hl' hne)⟩
            exact ⟨insert ℓ_b W', consistentLitSet_insert hW' hℓnW',
              fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ Set.mem_insert _ _)
                (fun h ↦ Set.mem_insert_of_mem _ (hWle h)),
              hreach2.tail (.lit hC hup')⟩

/-- Monotonicity of `ClassUPReach` under enlarging the starting literal set `U₁ ⊆ U₂`. -/
theorem ClassUPReach.mono_litset {φ : Set (Clause V)}
    {U₁ U₂ : Set (Literal V)} {hU₁ : ConsistentLitSet U₁} {hU₂ : ConsistentLitSet U₂}
    {s : ClassUPState V}
    (h : ClassUPReach φ (.consistent U₁ hU₁) s) (hle : U₁ ⊆ U₂) :
    match s with
    | .bot => ClassUPReach φ (.consistent U₂ hU₂) .bot
    | .consistent W _ =>
      ClassUPReach φ (.consistent U₂ hU₂) .bot ∨
      ∃ (W' : Set (Literal V)) (hW' : ConsistentLitSet W'),
        W ⊆ W' ∧ ClassUPReach φ (.consistent U₂ hU₂) (.consistent W' hW') := by
  cases s with
  | bot => exact h.mono_litset_aux (hU₂ := hU₂) rfl hle
  | consistent W hW => exact h.mono_litset_aux (hU₂ := hU₂) rfl hle

/-- Number of unassigned variables remaining for a `ClassUPState` on a finite variable type `V`. -/
private noncomputable def classUPMeasure [Fintype V] (s : ClassUPState V) : ℕ := by
  classical
  exact match s with
    | .bot => 0
    | .consistent U _ =>
      Fintype.card V - (Finset.univ.filter (fun v : V ↦ (v, true) ∈ U ∨ (v, false) ∈ U)).card + 1

/-- Every `ClassUPStep` strictly decreases `classUPMeasure`. -/
private theorem classUPMeasure_lt_of_step [Fintype V] {φ : Set (Clause V)}
    {s₁ s₂ : ClassUPState V} (h : ClassUPStep φ s₁ s₂) :
    classUPMeasure s₂ < classUPMeasure s₁ := by
  classical
  match h with
  | @ClassUPStep.bot _ _ _ _ _ _ _ =>
    simp only [classUPMeasure]
    omega
  | @ClassUPStep.lit _ _ U hU C ℓ hC hup =>
    simp only [classUPMeasure]
    let S₁ := Finset.univ.filter (fun v : V ↦ (v, true) ∈ U ∨ (v, false) ∈ U)
    let S₂ := Finset.univ.filter
      (fun v : V ↦ (v, true) ∈ insert ℓ U ∨ (v, false) ∈ insert ℓ U)
    have hsub : S₁ ⊆ S₂ := by
      intro v hv
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with h | h
      · exact Or.inl (Set.mem_insert_of_mem _ h)
      · exact Or.inr (Set.mem_insert_of_mem _ h)
    have hin : ℓ.1 ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hb : ℓ.2
      · right; rw [← hb]; exact Set.mem_insert _ _
      · left; rw [← hb]; exact Set.mem_insert _ _
    have hnot : ℓ.1 ∉ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor
      · intro hm
        cases hb : ℓ.2
        · have : ℓ.negate = (ℓ.1, true) := Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
          exact hup.negate_notMem (this ▸ hm)
        · have : ℓ = (ℓ.1, true) := Prod.ext rfl hb
          exact hup.notMem (this ▸ hm)
      · intro hm
        cases hb : ℓ.2
        · have : ℓ = (ℓ.1, false) := Prod.ext rfl hb
          exact hup.notMem (this ▸ hm)
        · have : ℓ.negate = (ℓ.1, false) := Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
          exact hup.negate_notMem (this ▸ hm)
    have hlt : S₁.card < S₂.card := Finset.card_lt_card ⟨hsub, fun h ↦ hnot (h hin)⟩
    have hle : S₂.card ≤ Fintype.card V := by
      calc S₂.card ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
        _ = Fintype.card V := Finset.card_univ
    have hcard_eq : Fintype.card V - S₂.card + 1 < Fintype.card V - S₁.card + 1 := by omega
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hcard_eq ?_)
    · congr 1; congr 1; congr 1; ext v; simp [S₂]
    · congr 1

/-- **Termination of classical unit propagation** on a finite variable type `V`. -/
theorem classUP_terminates [Finite V] (φ : Set (Clause V)) (s : ClassUPState V) :
    ∃ s', ClassUPReach φ s s' ∧ ClassUPFixpoint φ s' := by
  let _ := Fintype.ofFinite V
  suffices h : ∀ m (s : ClassUPState V), classUPMeasure s ≤ m →
      ∃ s', ClassUPReach φ s s' ∧ ClassUPFixpoint φ s' from
    h (classUPMeasure s) s le_rfl
  intro m
  induction m with
  | zero =>
    intro s hm
    refine ⟨s, .refl, (classUPFixpoint_iff ..).mpr fun s' hstep ↦ ?_⟩
    have := classUPMeasure_lt_of_step hstep
    omega
  | succ m ih =>
    intro s hm
    by_cases hfix : ClassUPFixpoint φ s
    · exact ⟨s, .refl, hfix⟩
    · rw [classUPFixpoint_iff] at hfix
      push Not at hfix
      rcases hfix with ⟨s₁, hstep⟩
      have hlt := classUPMeasure_lt_of_step hstep
      rcases ih s₁ (by omega) with ⟨s', hreach, hfix'⟩
      exact ⟨s', .head hstep hreach, hfix'⟩

/-! ### Classical CDCL Operational Semantics and Soundness -/

/-- A clause `C` is a **classical conflict clause** w.r.t. `ct` if `¬C ⊆ classTrailLits ct.trail`
and classical UP from `¬C` using `ct.reasonClauses` derives `⊥` (equivalent by `prop_sem_cc` to
being a weakening of a conflict-cut clause). -/
def ClassIsConflictClause {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (C : Clause V) : Prop :=
  negLitSet C ⊆ classTrailLits ct.trail ∧
  ∃ hC : ConsistentLitSet (negLitSet C),
    ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hC) .bot

/-- Characterization of `ClassIsConflictClause`. -/
theorem classIsConflictClause_iff {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (C : Clause V) :
    ClassIsConflictClause ct C ↔
      negLitSet C ⊆ classTrailLits ct.trail ∧
      ∃ hC : ConsistentLitSet (negLitSet C),
        ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hC) .bot := Iff.rfl

/-- `k` is the **asserting level** of classical clause `C` w.r.t. `ct`. -/
def ClassIsAssertingLevel {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (C : Clause V) (k : ℕ) : Prop :=
  ClassUnitPropagates (classLevelLits ct.trail k) C ∧
  ∀ j < k, ¬ ClassUnitPropagates (classLevelLits ct.trail j) C

/-- Characterization of `ClassIsAssertingLevel`. -/
theorem classIsAssertingLevel_iff {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (C : Clause V) (k : ℕ) :
    ClassIsAssertingLevel ct C k ↔
      ClassUnitPropagates (classLevelLits ct.trail k) C ∧
      ∀ j < k, ¬ ClassUnitPropagates (classLevelLits ct.trail j) C := Iff.rfl

/-- `C` is a **classical asserting clause** w.r.t. `ct`. -/
def ClassIsAssertingClause {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (C : Clause V) : Prop :=
  ClassIsConflictClause ct C ∧ ∃ k < classMaxLevel ct.trail, ClassIsAssertingLevel ct C k

/-- Characterization of `ClassIsAssertingClause`. -/
theorem classIsAssertingClause_iff {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (C : Clause V) :
    ClassIsAssertingClause ct C ↔
      ClassIsConflictClause ct C ∧
      ∃ k < classMaxLevel ct.trail, ClassIsAssertingLevel ct C k := Iff.rfl

/-- Runtime state of classical CDCL. -/
structure ClassCDCLState (V : Type*) where
  /-- Current clause database. -/
  clauses : Set (Clause V)
  /-- Current trail of literal decisions and classical unit propagations. -/
  trail : List (ClassTrailEntry V)
  /-- Number of learned clauses added so far. -/
  numLearned : ℕ

/-- Initial classical CDCL state on a CNF formula `φ`. -/
@[expose] def ClassCDCLState.init (φ : CNF V) : ClassCDCLState V where
  clauses := {C | C ∈ φ}
  trail := []
  numLearned := 0

/-- Initial clause set of `ClassCDCLState.init φ`. -/
@[simp] theorem ClassCDCLState.init_clauses (φ : CNF V) :
    (ClassCDCLState.init φ).clauses = {C | C ∈ φ} := rfl

/-- Initial trail of `ClassCDCLState.init φ`. -/
@[simp] theorem ClassCDCLState.init_trail (φ : CNF V) :
    (ClassCDCLState.init φ).trail = [] := rfl

/-- Initial learned-clause counter of `ClassCDCLState.init φ`. -/
@[simp] theorem ClassCDCLState.init_numLearned (φ : CNF V) :
    (ClassCDCLState.init φ).numLearned = 0 := rfl

/-- Outcome / configuration of classical CDCL. -/
inductive ClassCDCLOutcome (V : Type*)
  | running (st : ClassCDCLState V)
  | unsat (numLearned : ℕ)
  | sat (σ : V → Bool)

/-- Classical asserting clause learning scheme. -/
abbrev ClassLearningScheme (V : Type*) : Type _ :=
  ∀ {φ : Set (Clause V)} (ct : ClassConflictTrail φ), 0 < classMaxLevel ct.trail → Clause V → Prop

/-- Deterministic classical asserting clause learning oracle bundled as a scheme. -/
@[expose] def ClassOracleScheme
    (learn : ∀ {φ : Set (Clause V)} (ct : ClassConflictTrail φ),
      0 < classMaxLevel ct.trail → Clause V) : ClassLearningScheme V :=
  fun ct hdec C ↦ C = learn ct hdec

/-- Single transition of classical CDCL on a finite variable type `V`. -/
inductive ClassCDCLStep [Fintype V] (scheme : ClassLearningScheme V) :
    ClassCDCLOutcome V → ClassCDCLOutcome V → Prop
  | propagate {st : ClassCDCLState V} {R : Clause V} {ℓ : Literal V}
      (hR : R ∈ st.clauses) (hup : ClassUnitPropLit (classTrailLits st.trail) R ℓ) :
      ClassCDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := st.trail ++ [⟨ℓ, some R⟩]
          numLearned := st.numLearned })
  | learnBackjump {st : ClassCDCLState V} (ct : ClassConflictTrail st.clauses)
      (htrail : ct.trail = st.trail) (hdec : 0 < classMaxLevel ct.trail)
      {C : Clause V} {k : ℕ}
      (hsch : scheme ct hdec C) (hlevel : ClassIsAssertingLevel ct C k)
      (hk_lt : k < classMaxLevel ct.trail) :
      ClassCDCLStep scheme (.running st) (.running
        { clauses := insert C st.clauses
          trail := classLevelPrefix st.trail k
          numLearned := st.numLearned + 1 })
  | decide {st : ClassCDCLState V} {ℓ : Literal V}
      (hfix : ∀ R ∈ st.clauses, ¬ ClassUnitPropagates (classTrailLits st.trail) R)
      (hlen : st.trail.length < Fintype.card V)
      (hℓ : ℓ ∉ classTrailLits st.trail) (hℓn : ℓ.negate ∉ classTrailLits st.trail) :
      ClassCDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := st.trail ++ [⟨ℓ, none⟩]
          numLearned := st.numLearned })
  | restart {st : ClassCDCLState V}
      (hfix : ∀ R ∈ st.clauses, ¬ ClassUnitPropagates (classTrailLits st.trail) R)
      (hlen : st.trail.length < Fintype.card V) :
      ClassCDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := []
          numLearned := st.numLearned })
  | returnUnsat {st : ClassCDCLState V} (ct : ClassConflictTrail st.clauses)
      (htrail : ct.trail = st.trail) (hnodec : classMaxLevel ct.trail = 0) :
      ClassCDCLStep scheme (.running st) (.unsat st.numLearned)
  | returnSat {st : ClassCDCLState V} {σ : V → Bool}
      (hfix : ∀ R ∈ st.clauses, ¬ ClassUnitPropagates (classTrailLits st.trail) R)
      (hlen : st.trail.length = Fintype.card V)
      (hsol : ∀ ℓ ∈ classTrailLits st.trail, Literal.eval σ ℓ = true) :
      ClassCDCLStep scheme (.running st) (.sat σ)

/-- Multi-step execution of classical CDCL. -/
@[expose] def ClassCDCLRun [Fintype V] (scheme : ClassLearningScheme V)
    (o₁ o₂ : ClassCDCLOutcome V) : Prop :=
  Relation.ReflTransGen (ClassCDCLStep scheme) o₁ o₂

/-- Soundness of a valid classical trail: any assignment satisfying `φ` and all trail decisions
satisfies every literal on the trail. -/
theorem ClassValidTrail.sound {φ : Set (Clause V)} {T : List (ClassTrailEntry V)}
    (h : ClassValidTrail φ T) {σ : V → Bool}
    (hφ : ∀ C ∈ φ, C.eval σ = true)
    (hdec : ∀ e ∈ T, e.reason = none → Literal.eval σ e.lit = true) :
    ∀ ℓ ∈ classTrailLits T, Literal.eval σ ℓ = true := by
  induction h with
  | nil => intro _ hm; rw [classTrailLits_nil] at hm; exact hm.elim
  | decision _ _ _ ih =>
    intro ℓ hℓ
    rw [classTrailLits_append_singleton] at hℓ
    rcases Set.mem_insert_iff.mp hℓ with rfl | hprev
    · exact hdec _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl
    · exact ih (fun e he hr ↦ hdec e (List.mem_append_left _ he) hr) ℓ hprev
  | propagate hT hR hup ih =>
    intro ℓ hℓ
    have hprev := ih (fun e he hr ↦ hdec e (List.mem_append_left _ he) hr)
    rw [classTrailLits_append_singleton] at hℓ
    rcases Set.mem_insert_iff.mp hℓ with rfl | hrest
    · exact ((prop_sem_up_lit hT.consistent _ _).mp hup).1 σ hprev (hφ _ hR)
    · exact hprev ℓ hrest

/-- **Soundness of classical CDCL**: under any conflict-clause learning scheme, `.unsat` certifies
`¬ φ.Satisfiable` and `.sat σ` certifies `φ.eval σ = true`. -/
theorem classCDCL_sound [Fintype V] {scheme : ClassLearningScheme V}
    (hscheme : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ')
      (hdec : 0 < classMaxLevel ct.trail) (C : Clause V),
      scheme ct hdec C → ClassIsConflictClause ct C)
    {φ : CNF V} {o : ClassCDCLOutcome V}
    (hrun : ClassCDCLRun scheme (.running (ClassCDCLState.init φ)) o) :
    match o with
    | .running _ => True
    | .unsat _ => ¬ φ.Satisfiable
    | .sat σ => φ.eval σ = true := by
  let Inv : ClassCDCLOutcome V → Prop
    | .running st =>
      ({C | C ∈ φ} ⊆ st.clauses) ∧
      ClassValidTrail st.clauses st.trail ∧
      (∀ σ : V → Bool, φ.eval σ = true → ∀ C ∈ st.clauses, C.eval σ = true)
    | .unsat _ => ¬ φ.Satisfiable
    | .sat σ => φ.eval σ = true
  have hinv : Inv o := by
    induction hrun with
    | refl =>
      exact ⟨subset_rfl, .nil, fun σ hσ C hC ↦ (CNF.eval_eq_true_iff σ φ).mp hσ C hC⟩
    | tail _ hstep ih =>
      cases hstep with
      | propagate hR hup =>
        rcases ih with ⟨hsub, hval, hsat⟩
        exact ⟨hsub, .propagate hval hR hup, hsat⟩
      | @learnBackjump st ct htrail hdec C k hsch _ _ =>
        rcases ih with ⟨hsub, hval, hsat⟩
        have hcc := hscheme ct hdec C hsch
        refine ⟨subset_trans hsub (Set.subset_insert _ _),
          (hval.levelPrefix k).mono_clauses (Set.subset_insert _ _), fun σ hσ D hD ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hD with rfl | hD'
        · cases hCe : D.eval σ with
          | true => rfl
          | false =>
            exfalso
            have hneg : ∀ u ∈ negLitSet D, Literal.eval σ u = true := by
              intro u hu
              have huf : Literal.eval σ u.negate = false := by
                cases hv : Literal.eval σ u.negate with
                | false => rfl
                | true =>
                  have hDt : D.eval σ = true :=
                    (Clause.eval_eq_true_iff σ D).mpr
                      ⟨u.negate, (mem_negLitSet_iff D u).mp hu,
                        (Literal.eval_eq_true_iff σ u.negate).mp hv⟩
                  rw [hDt] at hCe; simp at hCe
              rw [Literal.eval_negate] at huf
              cases hv : Literal.eval σ u <;> simp [hv] at huf ⊢
            rcases hcc.2 with ⟨hCcons, hup⟩
            exact hup.sound (fun R hR ↦ hsat σ hσ R (ct.reasonClauses_subset hR)) hneg
        · exact hsat σ hσ D hD'
      | decide _ _ h1 h2 =>
        rcases ih with ⟨hsub, hval, hsat⟩
        exact ⟨hsub, .decision hval h1 h2, hsat⟩
      | restart _ _ =>
        rcases ih with ⟨hsub, _, hsat⟩
        exact ⟨hsub, .nil, hsat⟩
      | returnUnsat ct htrail hnodec =>
        rcases ih with ⟨_, _, hsat⟩
        rintro ⟨σ, hσ⟩
        have hst := hsat σ hσ
        have htr : ∀ ℓ ∈ classTrailLits ct.trail, Literal.eval σ ℓ = true := by
          apply ct.valid.sound hst
          intro e he hnone
          exfalso
          have hpos : ∀ T : List (ClassTrailEntry V),
              e ∈ T → 0 < classMaxLevel T := by
            intro T
            induction T using List.reverseRecOn with
            | nil => intro hm; exact (List.not_mem_nil hm).elim
            | append_singleton T₀ a ihT =>
              intro hm
              rw [classMaxLevel_append_singleton]
              rcases List.mem_append.mp hm with h1 | h2
              · have := ihT h1; omega
              · rcases List.mem_singleton.mp h2 with rfl
                simp [hnone]
          have := hpos ct.trail he
          omega
        have hfalse := (prop_sem_up_bot ct.valid.consistent ct.botReason).mp ct.bot_prop σ htr
        have htrue := hst ct.botReason ct.botReason_mem
        rw [htrue] at hfalse; simp at hfalse
      | @returnSat st σ hfix hlen hsol =>
        rcases ih with ⟨hsub, hval, _⟩
        dsimp only [Inv]
        rw [CNF.eval_eq_true_iff]
        intro C hC
        cases hCe : C.eval σ with
        | true => rfl
        | false =>
          exfalso
          have hbot : ClassUnitPropBot (classTrailLits st.trail) C :=
            (classUnitPropBot_iff ..).mpr fun l hl ↦ by
            have hcov : ∃ (i : ℕ) (hi : i < st.trail.length), (st.trail[i]'hi).lit.1 = l.1 := by
              let f : Fin st.trail.length → V := fun i ↦ (st.trail[i.1]'i.2).lit.1
              have hf : Function.Injective f := fun i j hij ↦ Fin.ext (hval.nodup_vars i.2 j.2 hij)
              have hbij : Function.Bijective f :=
                (Fintype.bijective_iff_injective_and_card f).mpr
                  ⟨hf, by simp [Fintype.card_fin, hlen]⟩
              rcases hbij.2 l.1 with ⟨i, hi⟩
              exact ⟨i.1, i.2, hi⟩
            rcases hcov with ⟨i, hi, hvar⟩
            have hmem_lit : (st.trail[i]'hi).lit ∈ classTrailLits st.trail :=
              (mem_classTrailLits_iff ..).mpr ⟨st.trail[i]'hi, List.getElem_mem hi, rfl⟩
            have hσi := (Literal.eval_eq_true_iff σ _).mp (hsol _ hmem_lit)
            have hσl : σ l.1 ≠ l.2 := fun heq ↦ by
              have hCt : C.eval σ = true := (Clause.eval_eq_true_iff σ C).mpr ⟨l, hl, heq⟩
              rw [hCt] at hCe; simp at hCe
            have heq_neg : (st.trail[i]'hi).lit = l.negate := by
              change (st.trail[i]'hi).lit = (l.1, !l.2)
              ext
              · exact hvar
              · dsimp only
                rw [hvar] at hσi
                cases hb₁ : (st.trail[i]'hi).lit.2 <;> cases hb₂ : l.2 <;> simp_all
            exact heq_neg ▸ hmem_lit
          exact hfix C (hsub hC) ((classUnitPropagates_iff ..).mpr (Or.inl hbot))
  cases o with
  | running _ => trivial
  | unsat _ => exact hinv
  | sat _ => exact hinv

/-! ### Classical Decompositions, Absorption, and Step-Counted Resolution Proofs -/

/-- A consistent literal set `U` is **classically conflict-like** w.r.t. `φ` if classical UP
derives `⊥` from `U`. -/
def ClassConflictLike (φ : Set (Clause V)) (U : Set (Literal V)) : Prop :=
  ∃ hU : ConsistentLitSet U, ClassUPReach φ (.consistent U hU) .bot

/-- Characterization of `ClassConflictLike`. -/
theorem classConflictLike_iff (φ : Set (Clause V)) (U : Set (Literal V)) :
    ClassConflictLike φ U ↔
      ∃ hU : ConsistentLitSet U, ClassUPReach φ (.consistent U hU) .bot := Iff.rfl

/-- A classical decomposition `(A, ℓ)` is **absorbed** by `φ` if whenever `A` is consistent,
classical UP from `A` either reaches `⊥` or derives `¬ℓ`. -/
def ClassIsAbsorbed (φ : Set (Clause V)) (A : Set (Literal V)) (ℓ : Literal V) : Prop :=
  ∀ hA : ConsistentLitSet A,
    ClassUPReach φ (.consistent A hA) .bot ∨
    ∃ (W : Set (Literal V)) (hW : ConsistentLitSet W),
      ClassUPReach φ (.consistent A hA) (.consistent W hW) ∧ ℓ.negate ∈ W

/-- Characterization of `ClassIsAbsorbed`. -/
theorem classIsAbsorbed_iff (φ : Set (Clause V)) (A : Set (Literal V)) (ℓ : Literal V) :
    ClassIsAbsorbed φ A ℓ ↔
      ∀ hA : ConsistentLitSet A,
        ClassUPReach φ (.consistent A hA) .bot ∨
        ∃ (W : Set (Literal V)) (hW : ConsistentLitSet W),
          ClassUPReach φ (.consistent A hA) (.consistent W hW) ∧ ℓ.negate ∈ W := Iff.rfl

/-- Classical absorption is monotone under enlarging `φ`. -/
theorem ClassIsAbsorbed.mono_clauses {φ₁ φ₂ : Set (Clause V)}
    {A : Set (Literal V)} {ℓ : Literal V}
    (h : ClassIsAbsorbed φ₁ A ℓ) (hsub : φ₁ ⊆ φ₂) : ClassIsAbsorbed φ₂ A ℓ := by
  rw [classIsAbsorbed_iff] at h ⊢
  intro hA
  rcases h hA with hbot | ⟨W, hW, hreach, hneg⟩
  · exact Or.inl (hbot.mono_clauses hsub)
  · exact Or.inr ⟨W, hW, hreach.mono_clauses hsub, hneg⟩

/-- A classical decomposition `(A, ℓ)` of `V₀ = insert ℓ A` is **asserting-like** for `φ`. -/
def ClassIsAssertingLike (φ : Set (Clause V)) (V₀ A : Set (Literal V)) (ℓ : Literal V) : Prop :=
  ClassConflictLike φ V₀ ∧ V₀ = insert ℓ A ∧ ¬ ClassIsAbsorbed φ A ℓ

/-- Characterization of `ClassIsAssertingLike`. -/
theorem classIsAssertingLike_iff (φ : Set (Clause V)) (V₀ A : Set (Literal V)) (ℓ : Literal V) :
    ClassIsAssertingLike φ V₀ A ℓ ↔
      ClassConflictLike φ V₀ ∧ V₀ = insert ℓ A ∧ ¬ ClassIsAbsorbed φ A ℓ := Iff.rfl

/-- Propositional resolution proof tracking exact resolution step count `M` (in 1-to-1
correspondence with `Cslib.Logic.PL.CNF.IsProof`). -/
inductive ClassResProof [DecidableEq V] (φ : CNF V) : ℕ → List (Clause V) → Prop
  | nil : ClassResProof φ 0 []
  | mem {M : ℕ} {ls : List (Clause V)} {c : Clause V}
      (h : ClassResProof φ M ls) (hc : c ∈ φ) : ClassResProof φ M (c :: ls)
  | resolvent {M : ℕ} {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V)
      (h : ClassResProof φ M ls) (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      ClassResProof φ (M + 1) (c₁.resolvent c₂ v :: ls)

/-- Every `Cslib.Logic.PL.CNF.IsProof φ ls` is a `ClassResProof φ M ls` with `M ≤ ls.length`. -/
theorem isProof_toClassResProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) : ∃ M ≤ ls.length, ClassResProof φ M ls := by
  induction h with
  | nil => exact ⟨0, le_rfl, .nil⟩
  | mem _ hc ih =>
    rcases ih with ⟨M, hM, hpf⟩
    exact ⟨M, Nat.le_succ_of_le hM, .mem hpf hc⟩
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    rcases ih with ⟨M, hM, hpf⟩
    exact ⟨M + 1, Nat.add_le_add_right hM 1, .resolvent v hpf h₁ h₂ hv₁ hv₂⟩

/-- Every `ClassResProof φ M ls` projects to a `Cslib.Logic.PL.CNF.IsProof φ ls`. -/
theorem ClassResProof.toIsProof [DecidableEq V] {φ : CNF V} {M : ℕ} {ls : List (Clause V)}
    (h : ClassResProof φ M ls) : φ.IsProof ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact .mem ih hc
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact .resolvent v ih h₁ h₂ hv₁ hv₂

end CslibFrontier.Logics.Propositional.CDCL
