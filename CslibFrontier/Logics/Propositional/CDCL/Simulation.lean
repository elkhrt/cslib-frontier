module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CDCL.Transition

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Polynomial Simulation of Propositional Resolution by Classical CDCL

Polynomial simulation of propositional Resolution refutations (`Cslib.Logic.PL.CNF.IsProof`) by
classical CDCL under arbitrary asserting clause learning schemes: any `M`-step Resolution
refutation on `|V|` variables is simulated by classical CDCL while learning at most
`2 * |V|² * M` clauses.

## Main results

* `CslibFrontier.Logics.Propositional.CDCL.cor_full_sim_resolution_steps`: simulation bound in
  terms of the number of resolution inference steps.
* `CslibFrontier.Logics.Propositional.CDCL.cor_full_sim_resolution`: simulation bound directly for
  `Cslib.Logic.PL.CNF.IsProof` refutations.
-/

public section

namespace CslibFrontier.Logics.Propositional.CDCL

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Resolution Traces and Finding Asserting-Like Clauses -/

/-- Trace of a `ClassResProof` recording the `2 * M` classical decompositions `(A, (v, false))`
and `(B, (v, true))`. -/
private inductive ClassResTrace [DecidableEq V] (φ : CNF V) :
    List (Set (Literal V) × Literal V) → List (Clause V) → Prop
  | nil : ClassResTrace φ [] []
  | mem {ds : List (Set (Literal V) × Literal V)} {ls : List (Clause V)} {c : Clause V}
      (h : ClassResTrace φ ds ls) (hc : c ∈ φ) : ClassResTrace φ ds (c :: ls)
  | resolvent {ds : List (Set (Literal V) × Literal V)} {ls : List (Clause V)}
      {c₁ c₂ : Clause V} (v : V) (h : ClassResTrace φ ds ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      ClassResTrace φ
        ((negLitSet c₁ \ {(v, false)}, (v, false)) ::
         (negLitSet c₂ \ {(v, true)}, (v, true)) :: ds)
        (c₁.resolvent c₂ v :: ls)

private theorem ClassResProof.exists_trace [DecidableEq V] {φ : CNF V} {M : ℕ}
    {ls : List (Clause V)} (h : ClassResProof φ M ls) :
    ∃ ds : List (Set (Literal V) × Literal V), ds.length = 2 * M ∧ ClassResTrace φ ds ls := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | mem _ hc ih =>
    rcases ih with ⟨ds, hlen, htr⟩
    exact ⟨ds, hlen, .mem htr hc⟩
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    rcases ih with ⟨ds, hlen, htr⟩
    exact ⟨_, by simp [hlen]; omega, .resolvent v htr h₁ h₂ hv₁ hv₂⟩

/-- Classical absorption combination: if `(A, (v, false))` and `(B, (v, true))` are absorbed by
`Δ` and `A ∪ B` is consistent, then `A ∪ B` is conflict-like w.r.t. `Δ`. -/
private theorem classConflictLike_of_absorbed_pair {Δ : Set (Clause V)}
    {A B : Set (Literal V)} {v : V} (hcons : ConsistentLitSet (A ∪ B))
    (habsA : ClassIsAbsorbed Δ A (v, false)) (habsB : ClassIsAbsorbed Δ B (v, true)) :
    ClassConflictLike Δ (A ∪ B) := by
  have hAcons : ConsistentLitSet A := hcons.subset Set.subset_union_left
  have hBcons : ConsistentLitSet B := hcons.subset Set.subset_union_right
  rw [classConflictLike_iff]
  refine ⟨hcons, ?_⟩
  rcases (classIsAbsorbed_iff ..).mp habsA hAcons with hbotA | ⟨W_A, hW_A, hreachA, hvA⟩
  · exact hbotA.mono_litset (hU₂ := hcons) Set.subset_union_left
  · rcases hreachA.mono_litset (hU₂ := hcons) Set.subset_union_left with
      hbotAB | ⟨W₁, hW₁, hWA_le, hreach1⟩
    · exact hbotAB
    · have hAB_le_W₁ : A ∪ B ⊆ W₁ := hreach1.consistent_subset
      have hvtrue_W₁ : (v, true) ∈ W₁ := hWA_le hvA
      rcases (classIsAbsorbed_iff ..).mp habsB hBcons with hbotB | ⟨W_B, hW_B, hreachB, hvB⟩
      · exact hreach1.trans
          (hbotB.mono_litset (hU₂ := hW₁) (subset_trans Set.subset_union_right hAB_le_W₁))
      · rcases hreachB.mono_litset (hU₂ := hW₁) (subset_trans Set.subset_union_right hAB_le_W₁) with
          hbot1 | ⟨W₂, hW₂, hWB_le, hreach2⟩
        · exact hreach1.trans hbot1
        · exfalso
          have h1 : (v, true) ∈ W₂ := hreach2.consistent_subset hvtrue_W₁
          have h2 : (v, false) ∈ W₂ := hWB_le hvB
          exact (consistentLitSet_iff _).mp hW₂ (v, true) h1 h2

/-- Existence of an asserting-like decomposition along a `ClassResTrace`. -/
private theorem class_findassertlike_trace [DecidableEq V] {φ : CNF V} {Δ : Set (Clause V)}
    {ds : List (Set (Literal V) × Literal V)} {ls : List (Clause V)}
    (htr : ClassResTrace φ ds ls) (hsub : {C | C ∈ φ} ⊆ Δ)
    (hbot : ([] : Clause V) ∈ ls) (hno_up : ¬ ClassConflictLike Δ ∅) :
    ∃ (V₀ : Set (Literal V)) (p : Set (Literal V) × Literal V),
      p ∈ ds ∧ ClassIsAssertingLike Δ V₀ p.1 p.2 := by
  by_contra hnone
  push Not at hnone
  have hall : (∀ V₀ p, p ∈ ds → ¬ ClassIsAssertingLike Δ V₀ p.1 p.2) →
      ∀ c ∈ ls, ConsistentLitSet (negLitSet c) → ClassConflictLike Δ (negLitSet c) := by
    clear hbot hno_up hnone
    induction htr with
    | nil => intro _ _ hm; exact (List.not_mem_nil hm).elim
    | mem _ hc ih =>
      intro hno c hm hcons
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [classConflictLike_iff]
        refine ⟨hcons, .single (.bot (hsub hc) ?_)⟩
        exact (classUnitPropBot_iff ..).mpr fun l hl ↦ by
          rw [mem_negLitSet_iff, negate_negate]; exact hl
      · exact ih hno c hm' hcons
    | @resolvent ds' ls' c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
      intro hno c hm hcons
      have ih' := ih (fun V₀ p hp ↦
        hno V₀ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
      rcases List.mem_cons.mp hm with rfl | hm'
      · let A := negLitSet c₁ \ {(v, false)}
        let B := negLitSet c₂ \ {(v, true)}
        have hres_eq : negLitSet (c₁.resolvent c₂ v) = A ∪ B := by
          ext l
          simp only [A, B, mem_negLitSet_iff, Clause.mem_resolvent, Set.mem_union, Set.mem_sdiff,
            Set.mem_singleton_iff]
          constructor
          · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
            · exact Or.inl ⟨hl, fun h ↦ hne (by rw [h]; rfl)⟩
            · exact Or.inr ⟨hl, fun h ↦ hne (by rw [h]; rfl)⟩
          · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
            · exact Or.inl ⟨hl, fun h ↦ hne (by rw [← negate_negate l, h]; rfl)⟩
            · exact Or.inr ⟨hl, fun h ↦ hne (by rw [← negate_negate l, h]; rfl)⟩
        have hconsAB : ConsistentLitSet (A ∪ B) := hres_eq ▸ hcons
        have hc₁_eq : negLitSet c₁ = insert (v, false) A := by
          ext l
          simp only [A, mem_negLitSet_iff, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          by_cases hlv : l = (v, false)
          · subst hlv; simp [Std.Sat.Literal.negate, hv₁]
          · simp [hlv]
        have hc₂_eq : negLitSet c₂ = insert (v, true) B := by
          ext l
          simp only [B, mem_negLitSet_iff, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          by_cases hlv : l = (v, true)
          · subst hlv; simp [Std.Sat.Literal.negate, hv₂]
          · simp [hlv]
        by_cases hcons1 : ConsistentLitSet (negLitSet c₁)
        · by_cases hcons2 : ConsistentLitSet (negLitSet c₂)
          · have hcl₁ := ih' c₁ h₁ hcons1
            have hcl₂ := ih' c₂ h₂ hcons2
            have habsA : ClassIsAbsorbed Δ A (v, false) := by
              by_contra hnot
              exact hno (negLitSet c₁) (A, (v, false)) (List.mem_cons_self ..)
                ((classIsAssertingLike_iff ..).mpr ⟨hcl₁, hc₁_eq, hnot⟩)
            have habsB : ClassIsAbsorbed Δ B (v, true) := by
              by_contra hnot
              exact hno (negLitSet c₂) (B, (v, true))
                (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                ((classIsAssertingLike_iff ..).mpr ⟨hcl₂, hc₂_eq, hnot⟩)
            rw [hres_eq]
            exact classConflictLike_of_absorbed_pair hconsAB habsA habsB
          · have hvfalse_B : (v, false) ∈ B := by
              by_contra hnot
              apply hcons2
              rw [hc₂_eq]
              exact consistentLitSet_insert (hconsAB.subset Set.subset_union_right) hnot
            have hsub1 : negLitSet c₁ ⊆ A ∪ B := by
              rw [hc₁_eq]
              exact Set.insert_subset (Set.subset_union_right hvfalse_B) Set.subset_union_left
            have hcons1' : ConsistentLitSet (negLitSet c₁) := hconsAB.subset hsub1
            rcases (classConflictLike_iff ..).mp (ih' c₁ h₁ hcons1') with ⟨h1, hr1⟩
            rw [hres_eq, classConflictLike_iff]
            exact ⟨hconsAB, hr1.mono_litset (hU₂ := hconsAB) hsub1⟩
        · have hvtrue_A : (v, true) ∈ A := by
            by_contra hnot
            apply hcons1
            rw [hc₁_eq]
            exact consistentLitSet_insert (hconsAB.subset Set.subset_union_left) hnot
          have hsub2 : negLitSet c₂ ⊆ A ∪ B := by
            rw [hc₂_eq]
            exact Set.insert_subset (Set.subset_union_left hvtrue_A) Set.subset_union_right
          have hcons2' : ConsistentLitSet (negLitSet c₂) := hconsAB.subset hsub2
          rcases (classConflictLike_iff ..).mp (ih' c₂ h₂ hcons2') with ⟨h2, hr2⟩
          rw [hres_eq, classConflictLike_iff]
          exact ⟨hconsAB, hr2.mono_litset (hU₂ := hconsAB) hsub2⟩
      · exact ih' c hm' hcons
  have hnil_neg : negLitSet ([] : Clause V) = ∅ := by
    ext l; simp [mem_negLitSet_iff]
  have hnil_cons : ConsistentLitSet (negLitSet ([] : Clause V)) := by
    rw [hnil_neg, consistentLitSet_iff]; intro _ hm; exact hm.elim
  have hcl := hall hnone [] hbot hnil_cons
  rw [hnil_neg] at hcl
  exact hno_up hcl

/-! ### Classical CDCL Helpers and Resolution Simulation -/

private theorem classMaxLevel_le_length (T : List (ClassTrailEntry V)) :
    classMaxLevel T ≤ T.length := by
  induction T using List.reverseRecOn with
  | nil => simp [classMaxLevel_nil]
  | append_singleton T₀ e ih =>
    rw [classMaxLevel_append_singleton, List.length_append, List.length_singleton]
    split_ifs <;> omega

private theorem classLevelPrefix_append_of_lt_maxLevel (T tail : List (ClassTrailEntry V))
    {k : ℕ} (hk : k < classMaxLevel T) :
    classLevelPrefix (T ++ tail) k = classLevelPrefix T k := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton ts e ih =>
    rw [← List.append_assoc, classLevelPrefix_append_singleton, classMaxLevel_append_singleton]
    have hge : classMaxLevel T ≤ classMaxLevel (T ++ ts) := by
      clear ih hk
      induction ts using List.reverseRecOn with
      | nil => simp
      | append_singleton ts' e' ih' =>
        rw [← List.append_assoc, classMaxLevel_append_singleton]
        split_ifs <;> omega
    have hnot : ¬ (classMaxLevel (T ++ ts) + (if e.reason.isNone then 1 else 0) ≤ k) := by omega
    simp only [hnot, ↓reduceIte]
    exact ih

private theorem mem_classFixpoint_of_unitPropLit {φ : Set (Clause V)}
    {W U_star : Set (Literal V)} {hU : ConsistentLitSet U_star} {R : Clause V} {ℓ : Literal V}
    (hfix : ClassUPFixpoint φ (.consistent U_star hU)) (hR : R ∈ φ)
    (hle : W ⊆ U_star) (hup : ClassUnitPropLit W R ℓ) : ℓ ∈ U_star := by
  by_contra hℓnot
  by_cases hℓneg : ℓ.negate ∈ U_star
  · have hbot : ClassUnitPropBot U_star R :=
      (classUnitPropBot_iff ..).mpr fun l hl ↦ by
        by_cases hlℓ : l = ℓ
        · exact hlℓ ▸ hℓneg
        · exact hle (hup.others l hl hlℓ)
    exact (classUPFixpoint_iff ..).mp hfix .bot (.bot hR hbot)
  · have hup' : ClassUnitPropLit U_star R ℓ :=
      ⟨hup.mem, hℓnot, hℓneg, fun l' hl' hne ↦ hle (hup.others l' hl' hne)⟩
    exact (classUPFixpoint_iff ..).mp hfix _ (.lit hR hup')

private theorem classValidTrail_subset_fixpoint {φ : Set (Clause V)}
    {T : List (ClassTrailEntry V)} {U U_star : Set (Literal V)} {hU_star : ConsistentLitSet U_star}
    (hval : ClassValidTrail φ T) (hfix : ClassUPFixpoint φ (.consistent U_star hU_star))
    (hUle : U ⊆ U_star) (hdec : ∀ e ∈ T, e.reason = none → e.lit ∈ U) :
    classTrailLits T ⊆ U_star := by
  induction hval with
  | nil => rw [classTrailLits_nil]; exact Set.empty_subset _
  | decision _ _ _ ih =>
    rw [classTrailLits_append_singleton]
    refine Set.insert_subset ?_ (ih fun e he hr ↦ hdec e (List.mem_append_left _ he) hr)
    exact hUle (hdec _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl)
  | propagate _ hR hup ih =>
    have hprev := ih (fun e he hr ↦ hdec e (List.mem_append_left _ he) hr)
    rw [classTrailLits_append_singleton]
    exact Set.insert_subset (mem_classFixpoint_of_unitPropLit hfix hR hprev hup) hprev

private theorem classCDCL_saturate_up [Fintype V] (scheme : ClassLearningScheme V)
    {st : ClassCDCLState V} (hval : ClassValidTrail st.clauses st.trail) :
    ∃ st' : ClassCDCLState V,
      ClassCDCLRun scheme (.running st) (.running st') ∧
      st'.clauses = st.clauses ∧
      st'.numLearned = st.numLearned ∧
      ClassValidTrail st'.clauses st'.trail ∧
      classMaxLevel st'.trail = classMaxLevel st.trail ∧
      classTrailLits st.trail ⊆ classTrailLits st'.trail ∧
      (∃ tail : List (ClassTrailEntry V), st'.trail = st.trail ++ tail) ∧
      (∀ e ∈ st'.trail, e.reason = none → ∃ e' ∈ st.trail, e'.reason = none ∧ e'.lit = e.lit) ∧
      ((∃ R ∈ st'.clauses, ClassUnitPropBot (classTrailLits st'.trail) R) ∨
        (∀ R ∈ st'.clauses, ¬ ClassUnitPropagates (classTrailLits st'.trail) R)) := by
  suffices h : ∀ m (st : ClassCDCLState V), ClassValidTrail st.clauses st.trail →
      Fintype.card V - st.trail.length ≤ m →
      ∃ st' : ClassCDCLState V,
        ClassCDCLRun scheme (.running st) (.running st') ∧
        st'.clauses = st.clauses ∧
        st'.numLearned = st.numLearned ∧
        ClassValidTrail st'.clauses st'.trail ∧
        classMaxLevel st'.trail = classMaxLevel st.trail ∧
        classTrailLits st.trail ⊆ classTrailLits st'.trail ∧
        (∃ tail : List (ClassTrailEntry V), st'.trail = st.trail ++ tail) ∧
        (∀ e ∈ st'.trail, e.reason = none → ∃ e' ∈ st.trail, e'.reason = none ∧ e'.lit = e.lit) ∧
        ((∃ R ∈ st'.clauses, ClassUnitPropBot (classTrailLits st'.trail) R) ∨
          (∀ R ∈ st'.clauses, ¬ ClassUnitPropagates (classTrailLits st'.trail) R)) from
    h (Fintype.card V - st.trail.length) st hval le_rfl
  intro m
  induction m with
  | zero =>
    intro st hval hm
    have hlen : st.trail.length = Fintype.card V := by
      have := hval.length_le_card; omega
    refine ⟨st, .refl, rfl, rfl, hval, rfl, subset_rfl, ⟨[], by simp⟩,
      fun e he hr ↦ ⟨e, he, hr, rfl⟩, ?_⟩
    by_cases hbot : ∃ R ∈ st.clauses, ClassUnitPropBot (classTrailLits st.trail) R
    · exact Or.inl hbot
    · right
      intro R hR hprop
      rcases (classUnitPropagates_iff ..).mp hprop with hb | ⟨ℓ, hℓ⟩
      · exact hbot ⟨R, hR, hb⟩
      · have hval' : ClassValidTrail st.clauses (st.trail ++ [⟨ℓ, some R⟩]) :=
          .propagate hval hR hℓ
        have hlen' := hval'.length_le_card
        simp only [List.length_append, List.length_singleton] at hlen'
        omega
  | succ m ih =>
    intro st hval hm
    by_cases hbot : ∃ R ∈ st.clauses, ClassUnitPropBot (classTrailLits st.trail) R
    · exact ⟨st, .refl, rfl, rfl, hval, rfl, subset_rfl, ⟨[], by simp⟩,
        fun e he hr ↦ ⟨e, he, hr, rfl⟩, Or.inl hbot⟩
    · by_cases hlit : ∃ R ∈ st.clauses, ∃ ℓ, ClassUnitPropLit (classTrailLits st.trail) R ℓ
      · rcases hlit with ⟨R, hR, ℓ, hℓ⟩
        let st₁ : ClassCDCLState V :=
          { clauses := st.clauses
            trail := st.trail ++ [⟨ℓ, some R⟩]
            numLearned := st.numLearned }
        have hstep : ClassCDCLStep scheme (.running st) (.running st₁) := .propagate hR hℓ
        have hval₁ : ClassValidTrail st₁.clauses st₁.trail := .propagate hval hR hℓ
        have hlen₁ : st₁.trail.length = st.trail.length + 1 := by simp [st₁]
        have hle_card := hval₁.length_le_card
        rcases ih st₁ hval₁ (by omega) with
          ⟨st', hrun', hcl', hnl', hval', hmax', hsub', ⟨tail', htail'⟩, hdec', hdone⟩
        refine ⟨st', .head hstep hrun', hcl', hnl', hval', ?_, ?_, ?_, ?_, hdone⟩
        · rw [hmax']; simp [st₁, classMaxLevel_append_singleton]
        · exact subset_trans (by
            change classTrailLits st.trail ⊆ classTrailLits (st.trail ++ [⟨ℓ, some R⟩])
            rw [classTrailLits_append_singleton]; exact Set.subset_insert _ _) hsub'
        · exact ⟨⟨ℓ, some R⟩ :: tail', by simpa [st₁, List.append_assoc] using htail'⟩
        · intro e he hr
          rcases hdec' e he hr with ⟨e₁, he₁, hr₁, heq₁⟩
          rcases List.mem_append.mp he₁ with hleft | hright
          · exact ⟨e₁, hleft, hr₁, heq₁⟩
          · rcases List.mem_singleton.mp hright with rfl; simp at hr₁
      · refine ⟨st, .refl, rfl, rfl, hval, rfl, subset_rfl, ⟨[], by simp⟩,
          fun e he hr ↦ ⟨e, he, hr, rfl⟩, Or.inr ?_⟩
        intro R hR hprop
        rcases (classUnitPropagates_iff ..).mp hprop with hb | ⟨ℓ, hℓ⟩
        · exact hbot ⟨R, hR, hb⟩
        · exact hlit ⟨R, hR, ℓ, hℓ⟩

/-- Number of variables assigned by a consistent literal set `U` on a finite type `V`. -/
private noncomputable def litSetVarCard [Fintype V] (U : Set (Literal V)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : V ↦ (v, true) ∈ U ∨ (v, false) ∈ U)).card

private theorem litSetVarCard_mono [Fintype V] {U₁ U₂ : Set (Literal V)} (h : U₁ ⊆ U₂) :
    litSetVarCard U₁ ≤ litSetVarCard U₂ := by
  classical
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.imp (fun hm ↦ h hm) (fun hm ↦ h hm)

private theorem litSetVarCard_trail [Fintype V] {φ : Set (Clause V)}
    {T : List (ClassTrailEntry V)} (hval : ClassValidTrail φ T) :
    litSetVarCard (classTrailLits T) = T.length := by
  classical
  have heq : (Finset.univ.filter (fun v : V ↦
      (v, true) ∈ classTrailLits T ∨ (v, false) ∈ classTrailLits T)) =
      (Finset.univ : Finset (Fin T.length)).image (fun i ↦ (T[i.1]'i.2).lit.1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_classTrailLits_iff]
    constructor
    · rintro (⟨e, he, helit⟩ | ⟨e, he, helit⟩)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact ⟨⟨i, hi⟩, by rw [helit]⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact ⟨⟨i, hi⟩, by rw [helit]⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      cases hb : (T[i]'hi).lit.2
      · right; exact ⟨T[i]'hi, List.getElem_mem hi, Prod.ext rfl hb⟩
      · left; exact ⟨T[i]'hi, List.getElem_mem hi, Prod.ext rfl hb⟩
  simp only [litSetVarCard, heq]
  rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext (hval.nodup_vars i.2 j.2 hij))]
  simp

private theorem classCDCL_decide_to_fixpoint [Fintype V] (scheme : ClassLearningScheme V)
    {st : ClassCDCLState V} {A U_star : Set (Literal V)} {hU_star : ConsistentLitSet U_star}
    (hAle : A ⊆ U_star)
    (hreach_star : ClassUPReach st.clauses
      (.consistent A (hU_star.subset hAle)) (.consistent U_star hU_star))
    (hfix_star : ClassUPFixpoint st.clauses (.consistent U_star hU_star))
    (hcard_lt : litSetVarCard U_star < Fintype.card V) (htrail : st.trail = []) :
    ∃ st₁ : ClassCDCLState V,
      ClassCDCLRun scheme (.running st) (.running st₁) ∧
      st₁.clauses = st.clauses ∧
      st₁.numLearned = st.numLearned ∧
      ClassValidTrail st₁.clauses st₁.trail ∧
      classTrailLits st₁.trail = U_star ∧
      (∀ e ∈ st₁.trail, e.reason = none → e.lit ∈ A) ∧
      (∀ R ∈ st₁.clauses, ¬ ClassUnitPropagates (classTrailLits st₁.trail) R) := by
  suffices h : ∀ m (st : ClassCDCLState V),
      ClassValidTrail st.clauses st.trail →
      classTrailLits st.trail ⊆ U_star →
      (∀ e ∈ st.trail, e.reason = none → e.lit ∈ A) →
      Fintype.card V - st.trail.length ≤ m →
      ClassUPFixpoint st.clauses (.consistent U_star hU_star) →
      ClassUPReach st.clauses (.consistent A (hU_star.subset hAle)) (.consistent U_star hU_star) →
      ∃ st₁ : ClassCDCLState V,
        ClassCDCLRun scheme (.running st) (.running st₁) ∧
        st₁.clauses = st.clauses ∧
        st₁.numLearned = st.numLearned ∧
        ClassValidTrail st₁.clauses st₁.trail ∧
        classTrailLits st₁.trail = U_star ∧
        (∀ e ∈ st₁.trail, e.reason = none → e.lit ∈ A) ∧
        (∀ R ∈ st₁.clauses, ¬ ClassUnitPropagates (classTrailLits st₁.trail) R) by
    have hval0 : ClassValidTrail st.clauses st.trail := htrail ▸ .nil
    have hle0 : classTrailLits st.trail ⊆ U_star := by
      rw [htrail, classTrailLits_nil]; exact Set.empty_subset _
    exact h (Fintype.card V - st.trail.length) st hval0 hle0
      (fun e he _ ↦ by rw [htrail] at he; exact (List.not_mem_nil he).elim) le_rfl
      hfix_star hreach_star
  intro m
  induction m with
  | zero =>
    intro st hval hle _ hm _ _
    have h1 := litSetVarCard_trail hval
    have h2 := litSetVarCard_mono hle
    omega
  | succ m ih =>
    intro st hval hle hdec hm hfixS hreachS
    rcases classCDCL_saturate_up scheme hval with
      ⟨st', hrun', hcl', hnl', hval', _, hsub', _, hdec', hdone⟩
    have hdec_st' : ∀ e ∈ st'.trail, e.reason = none → e.lit ∈ A := by
      intro e he hr
      rcases hdec' e he hr with ⟨e₀, he₀, hr₀, heq₀⟩
      exact heq₀ ▸ hdec e₀ he₀ hr₀
    have hfixS' : ClassUPFixpoint st'.clauses (.consistent U_star hU_star) := hcl' ▸ hfixS
    have hle' : classTrailLits st'.trail ⊆ U_star :=
      classValidTrail_subset_fixpoint hval' hfixS' hAle hdec_st'
    rcases hdone with ⟨R, hR, hbot⟩ | hno_prop
    · exfalso
      have hbotU : ClassUnitPropBot U_star R :=
        (classUnitPropBot_iff ..).mpr fun l hl ↦ hle' ((classUnitPropBot_iff ..).mp hbot l hl)
      exact (classUPFixpoint_iff ..).mp hfixS' .bot (.bot hR hbotU)
    · by_cases hAsub : A ⊆ classTrailLits st'.trail
      · have hfix_st' : ClassUPFixpoint st'.clauses
            (.consistent (classTrailLits st'.trail) hval'.consistent) := by
          rw [classUPFixpoint_iff]
          intro s' hstep
          cases hstep with
          | bot hR hb => exact hno_prop _ hR ((classUnitPropagates_iff ..).mpr (Or.inl hb))
          | lit hR hl => exact hno_prop _ hR ((classUnitPropagates_iff ..).mpr (Or.inr ⟨_, hl⟩))
        have hreach_from_A : ClassUPReach st'.clauses
            (.consistent A (hU_star.subset hAle)) (.consistent U_star hU_star) := hcl' ▸ hreachS
        have heq_star : classTrailLits st'.trail = U_star := by
          rcases hreach_from_A.mono_litset (hU₂ := hval'.consistent) hAsub with
            hbot_st' | ⟨W', hW', hUleW', hreachW'⟩
          · exact nomatch classUPReach_eq_of_fixpoint hbot_st' hfix_st'
          · have hW'eq := classUPReach_eq_of_fixpoint hreachW' hfix_st'
            have hW'sub : W' = classTrailLits st'.trail := by
              injection hW'eq with h1; exact h1.symm
            exact Set.Subset.antisymm hle' (hW'sub ▸ hUleW')
        exact ⟨st', hrun', hcl', hnl', hval', heq_star, hdec_st', hno_prop⟩
      · obtain ⟨ℓ, hℓA, hℓnot⟩ : ∃ ℓ ∈ A, ℓ ∉ classTrailLits st'.trail := by
          by_contra hall; push Not at hall; exact hAsub hall
        have hℓneg : ℓ.negate ∉ classTrailLits st'.trail := fun hm ↦
          (consistentLitSet_iff _).mp hU_star ℓ (hAle hℓA) (hle' hm)
        have hlen_lt : st'.trail.length < Fintype.card V := by
          have h1 := litSetVarCard_trail hval'
          have h2 := litSetVarCard_mono hle'
          omega
        let st₂ : ClassCDCLState V :=
          { clauses := st'.clauses
            trail := st'.trail ++ [⟨ℓ, none⟩]
            numLearned := st'.numLearned }
        have hstep_dec : ClassCDCLStep scheme (.running st') (.running st₂) :=
          .decide hno_prop hlen_lt hℓnot hℓneg
        have hval₂ : ClassValidTrail st₂.clauses st₂.trail := .decision hval' hℓnot hℓneg
        have hle₂ : classTrailLits st₂.trail ⊆ U_star := by
          change classTrailLits (st'.trail ++ [⟨ℓ, none⟩]) ⊆ U_star
          rw [classTrailLits_append_singleton]
          exact Set.insert_subset (hAle hℓA) hle'
        have hdec₂ : ∀ e ∈ st₂.trail, e.reason = none → e.lit ∈ A := by
          intro e he hr
          rcases List.mem_append.mp he with hleft | hright
          · exact hdec_st' e hleft hr
          · rcases List.mem_singleton.mp hright with rfl; exact hℓA
        have hlen_gt : st.trail.length < st₂.trail.length := by
          have hsub_len : st.trail.length ≤ st'.trail.length := by
            rw [← litSetVarCard_trail hval, ← litSetVarCard_trail hval']
            exact litSetVarCard_mono hsub'
          simp only [st₂, List.length_append, List.length_singleton]
          omega
        rcases ih st₂ hval₂ hle₂ hdec₂ (by omega) hfixS' (hcl' ▸ hreachS) with
          ⟨st₁, hrun₁, hcl₁, hnl₁, hval₁, heq₁, hdec₁, hno₁⟩
        exact ⟨st₁, hrun'.trans (.head hstep_dec hrun₁), hcl₁.trans hcl', hnl₁.trans hnl',
          hval₁, heq₁, hdec₁, hno₁⟩

private theorem classCDCL_drain_cascade [Fintype V]
    (learn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ'),
      0 < classMaxLevel ct.trail → Clause V)
    (hlearn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ')
      (hdec : 0 < classMaxLevel ct.trail), ClassIsAssertingClause ct (learn ct hdec))
    {A : Set (Literal V)} :
    ∀ (d : ℕ) (st : ClassCDCLState V),
      ClassValidTrail st.clauses st.trail →
      classMaxLevel st.trail ≤ d →
      (∀ e ∈ st.trail, e.reason = none → e.lit ∈ A) →
      ∃ o : ClassCDCLOutcome V,
        ClassCDCLRun (ClassOracleScheme learn) (.running st) o ∧
        match o with
        | .unsat nL => nL ≤ st.numLearned + d
        | .running st' =>
          st.clauses ⊆ st'.clauses ∧
          ClassValidTrail st'.clauses st'.trail ∧
          (∀ e ∈ st'.trail, e.reason = none → e.lit ∈ A) ∧
          (∀ R ∈ st'.clauses, ¬ ClassUnitPropagates (classTrailLits st'.trail) R) ∧
          st'.numLearned ≤ st.numLearned + d
        | .sat _ => False := by
  intro d
  induction d with
  | zero =>
    intro st hval hd hdec
    rcases classCDCL_saturate_up (ClassOracleScheme learn) hval with
      ⟨st', hrun', hcl', hnl', hval', hmax', _, _, hdec', hdone⟩
    have hdec_st' : ∀ e ∈ st'.trail, e.reason = none → e.lit ∈ A := by
      intro e he hr
      rcases hdec' e he hr with ⟨e₀, he₀, hr₀, heq₀⟩
      exact heq₀ ▸ hdec e₀ he₀ hr₀
    rcases hdone with ⟨R, hR, hbot⟩ | hno_prop
    · let ct : ClassConflictTrail st'.clauses := ⟨st'.trail, hval', R, hR, hbot⟩
      have hnodec : classMaxLevel ct.trail = 0 := by change classMaxLevel st'.trail = 0; omega
      exact ⟨.unsat st'.numLearned,
        hrun'.trans (.single (.returnUnsat ct rfl hnodec)), by omega⟩
    · exact ⟨.running st', hrun', hcl' ▸ subset_rfl, hval', hdec_st', hno_prop, by omega⟩
  | succ d ih =>
    intro st hval hd hdec
    rcases classCDCL_saturate_up (ClassOracleScheme learn) hval with
      ⟨st', hrun', hcl', hnl', hval', hmax', _, _, hdec', hdone⟩
    have hdec_st' : ∀ e ∈ st'.trail, e.reason = none → e.lit ∈ A := by
      intro e he hr
      rcases hdec' e he hr with ⟨e₀, he₀, hr₀, heq₀⟩
      exact heq₀ ▸ hdec e₀ he₀ hr₀
    rcases hdone with ⟨R, hR, hbot⟩ | hno_prop
    · let ct : ClassConflictTrail st'.clauses := ⟨st'.trail, hval', R, hR, hbot⟩
      by_cases hpos : 0 < classMaxLevel ct.trail
      · let C := learn ct hpos
        have hAss := hlearn ct hpos
        rcases ((classIsAssertingClause_iff ..).mp hAss).2 with ⟨k, hk_lt, hk_ass⟩
        let st₂ : ClassCDCLState V :=
          { clauses := insert C st'.clauses
            trail := classLevelPrefix st'.trail k
            numLearned := st'.numLearned + 1 }
        have hstep : ClassCDCLStep (ClassOracleScheme learn) (.running st') (.running st₂) :=
          .learnBackjump ct rfl hpos rfl hk_ass hk_lt
        have hval₂ : ClassValidTrail st₂.clauses st₂.trail :=
          (hval'.levelPrefix k).mono_clauses (Set.subset_insert _ _)
        have hmax₂ : classMaxLevel st₂.trail ≤ d := by
          change classMaxLevel (classLevelPrefix st'.trail k) ≤ d
          rw [classMaxLevel_levelPrefix]
          have : k < classMaxLevel st'.trail := hk_lt
          omega
        have hdec₂ : ∀ e ∈ st₂.trail, e.reason = none → e.lit ∈ A := by
          intro e he hr
          have hmem : e ∈ st'.trail := by
            change e ∈ classLevelPrefix st'.trail k at he
            rw [classLevelPrefix_eq_take] at he
            exact List.mem_of_mem_take he
          exact hdec_st' e hmem hr
        rcases ih st₂ hval₂ hmax₂ hdec₂ with ⟨o, hrun₂, ho⟩
        refine ⟨o, hrun'.trans (.head hstep hrun₂), ?_⟩
        cases o with
        | unsat nL => dsimp only [st₂] at ho; omega
        | running st_end =>
          rcases ho with ⟨hsub₂, hval_e, hdec_e, hno_e, hnl_e⟩
          refine ⟨subset_trans (hcl' ▸ Set.subset_insert C st'.clauses) hsub₂,
            hval_e, hdec_e, hno_e, ?_⟩
          dsimp only [st₂] at hnl_e; omega
        | sat _ => exact ho
      · have hnodec : classMaxLevel ct.trail = 0 := by omega
        exact ⟨.unsat st'.numLearned,
          hrun'.trans (.single (.returnUnsat ct rfl hnodec)), by omega⟩
    · exact ⟨.running st', hrun', hcl' ▸ subset_rfl, hval', hdec_st', hno_prop, by omega⟩

private theorem class_satisfiable_of_full_validTrail [Fintype V] {φ : Set (Clause V)}
    {T : List (ClassTrailEntry V)} (hval : ClassValidTrail φ T)
    (hlen : T.length = Fintype.card V)
    (hno : ∀ R ∈ φ, ¬ ClassUnitPropagates (classTrailLits T) R) :
    ∃ σ : V → Bool, ∀ C ∈ φ, C.eval σ = true := by
  classical
  let σ : V → Bool := fun v ↦ if (v, true) ∈ classTrailLits T then true else false
  have hsol : ∀ ℓ ∈ classTrailLits T, Literal.eval σ ℓ = true := by
    intro ℓ hℓ
    rw [Literal.eval_eq_true_iff]
    cases hb : ℓ.2
    · have hnot : (ℓ.1, true) ∉ classTrailLits T := fun hm ↦ by
        have : Std.Sat.Literal.negate (ℓ.1, true) = ℓ :=
          Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
        exact (consistentLitSet_iff _).mp hval.consistent _ hm (this ▸ hℓ)
      simp [σ, hnot]
    · have hm : (ℓ.1, true) ∈ classTrailLits T := by rwa [← hb]
      simp [σ, hm]
  refine ⟨σ, fun C hC ↦ ?_⟩
  cases hCe : C.eval σ with
  | true => rfl
  | false =>
    exfalso
    have hbot : ClassUnitPropBot (classTrailLits T) C :=
      (classUnitPropBot_iff ..).mpr fun l hl ↦ by
        let f : Fin T.length → V := fun i ↦ (T[i.1]'i.2).lit.1
        have hf : Function.Injective f := fun i j hij ↦ Fin.ext (hval.nodup_vars i.2 j.2 hij)
        have hbij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [Fintype.card_fin, hlen]⟩
        rcases hbij.2 l.1 with ⟨i, hi⟩
        have hmem_lit : (T[i.1]'i.2).lit ∈ classTrailLits T :=
          (mem_classTrailLits_iff ..).mpr ⟨T[i.1]'i.2, List.getElem_mem i.2, rfl⟩
        have hσi := (Literal.eval_eq_true_iff σ _).mp (hsol _ hmem_lit)
        have hσl : σ l.1 ≠ l.2 := fun heq ↦ by
          have hCt : C.eval σ = true := (Clause.eval_eq_true_iff σ C).mpr ⟨l, hl, heq⟩
          rw [hCt] at hCe; simp at hCe
        have hvar : (T[i.1]'i.2).lit.1 = l.1 := hi
        have heq_neg : (T[i.1]'i.2).lit = l.negate := by
          change (T[i.1]'i.2).lit = (l.1, !l.2)
          ext
          · exact hvar
          · dsimp only
            rw [hvar] at hσi
            cases hb₁ : (T[i.1]'i.2).lit.2 <;> cases hb₂ : l.2 <;> simp_all
        exact heq_neg ▸ hmem_lit
    exact hno C hC ((classUnitPropagates_iff ..).mpr (Or.inl hbot))

private theorem class_absorb_one_iteration [Fintype V]
    (learn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ'),
      0 < classMaxLevel ct.trail → Clause V)
    (hlearn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ')
      (hdec : 0 < classMaxLevel ct.trail), ClassIsAssertingClause ct (learn ct hdec))
    {st : ClassCDCLState V} {V₀ A U_star : Set (Literal V)} {ℓ : Literal V}
    {hU_star : ConsistentLitSet U_star}
    (htrail : st.trail = []) (hass : ClassIsAssertingLike st.clauses V₀ A ℓ)
    (hAle : A ⊆ U_star)
    (hreach_star : ClassUPReach st.clauses
      (.consistent A (hU_star.subset hAle)) (.consistent U_star hU_star))
    (hfix_star : ClassUPFixpoint st.clauses (.consistent U_star hU_star))
    (hunsat : ∀ σ : V → Bool, ∃ C ∈ st.clauses, C.eval σ = false) :
    ∃ o : ClassCDCLOutcome V,
      ClassCDCLRun (ClassOracleScheme learn) (.running st) o ∧
      match o with
      | .unsat nL => nL ≤ st.numLearned + Fintype.card V
      | .running st' =>
        st.clauses ⊆ st'.clauses ∧
        st'.trail = [] ∧
        st'.numLearned ≤ st.numLearned + Fintype.card V ∧
        (ClassIsAbsorbed st'.clauses A ℓ ∨
          ∃ (U' : Set (Literal V)) (hU' : ConsistentLitSet U') (hAle' : A ⊆ U'),
            ClassUPReach st'.clauses
              (.consistent A (hU'.subset hAle')) (.consistent U' hU') ∧
            ClassUPFixpoint st'.clauses (.consistent U' hU') ∧
            litSetVarCard U_star + 1 ≤ litSetVarCard U')
      | .sat _ => False := by
  rcases (classIsAssertingLike_iff ..).mp hass with ⟨hclV₀, hV₀eq, hnot_abs⟩
  have hAcons : ConsistentLitSet A := hU_star.subset hAle
  have hℓneg_notU : ℓ.negate ∉ U_star := fun hm ↦
    hnot_abs ((classIsAbsorbed_iff ..).mpr fun _ ↦ Or.inr ⟨U_star, hU_star, hreach_star, hm⟩)
  have hℓnotU : ℓ ∉ U_star := by
    intro hℓU
    have hV₀le : V₀ ⊆ U_star := hV₀eq ▸ Set.insert_subset hℓU hAle
    rcases (classConflictLike_iff ..).mp hclV₀ with ⟨_, hreachV₀⟩
    exact nomatch classUPReach_eq_of_fixpoint
      (hreachV₀.mono_litset (hU₂ := hU_star) hV₀le) hfix_star
  have hcard_lt : litSetVarCard U_star < Fintype.card V := by
    classical
    have hnot : ℓ.1 ∉ Finset.univ.filter
        (fun v : V ↦ (v, true) ∈ U_star ∨ (v, false) ∈ U_star) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor
      · intro hm
        cases hb : ℓ.2
        · have : ℓ.negate = (ℓ.1, true) := Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
          exact hℓneg_notU (this ▸ hm)
        · exact hℓnotU ((Prod.ext rfl hb : ℓ = (ℓ.1, true)) ▸ hm)
      · intro hm
        cases hb : ℓ.2
        · exact hℓnotU ((Prod.ext rfl hb : ℓ = (ℓ.1, false)) ▸ hm)
        · have : ℓ.negate = (ℓ.1, false) := Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
          exact hℓneg_notU (this ▸ hm)
    have hssub : (Finset.univ.filter (fun v : V ↦ (v, true) ∈ U_star ∨ (v, false) ∈ U_star)) ⊂
        Finset.univ :=
      Finset.ssubset_univ_iff.mpr (fun heq ↦ hnot (heq.symm ▸ Finset.mem_univ _))
    simpa [litSetVarCard, Finset.card_univ] using Finset.card_lt_card hssub
  rcases classCDCL_decide_to_fixpoint (ClassOracleScheme learn) hAle hreach_star hfix_star
      hcard_lt htrail with
    ⟨st₁, hrun₁, hcl₁, hnl₁, hval₁, hsp₁, hdec₁, hno₁⟩
  have hlen₁_lt : st₁.trail.length < Fintype.card V := by
    rw [← litSetVarCard_trail hval₁, hsp₁]; exact hcard_lt
  let st₂ : ClassCDCLState V :=
    { clauses := st₁.clauses
      trail := st₁.trail ++ [⟨ℓ, none⟩]
      numLearned := st₁.numLearned }
  have hstep_ℓ : ClassCDCLStep (ClassOracleScheme learn) (.running st₁) (.running st₂) :=
    .decide hno₁ hlen₁_lt (hsp₁ ▸ hℓnotU) (hsp₁ ▸ hℓneg_notU)
  have hval₂ : ClassValidTrail st₂.clauses st₂.trail :=
    .decision hval₁ (hsp₁ ▸ hℓnotU) (hsp₁ ▸ hℓneg_notU)
  rcases classCDCL_saturate_up (ClassOracleScheme learn) hval₂ with
    ⟨st₃, hrun₃, hcl₃, hnl₃, hval₃, hmax₃, hsub₃, ⟨tail₃, htail₃⟩, _, hdone₃⟩
  have hUstar_le_st₃ : U_star ⊆ classTrailLits st₃.trail := by
    have h1 : U_star ⊆ classTrailLits st₂.trail := by
      change U_star ⊆ classTrailLits (st₁.trail ++ [⟨ℓ, none⟩])
      rw [classTrailLits_append_singleton, hsp₁]; exact Set.subset_insert _ _
    exact subset_trans h1 hsub₃
  have hV₀_le_st₃ : V₀ ⊆ classTrailLits st₃.trail := by
    have h1 : V₀ ⊆ classTrailLits st₂.trail := by
      rw [hV₀eq]
      change insert ℓ A ⊆ classTrailLits (st₁.trail ++ [⟨ℓ, none⟩])
      rw [classTrailLits_append_singleton, hsp₁]
      exact fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ Set.mem_insert _ _)
        (fun h ↦ Set.mem_insert_of_mem _ (hAle h))
    exact subset_trans h1 hsub₃
  have hbot₃ : ∃ R ∈ st₃.clauses, ClassUnitPropBot (classTrailLits st₃.trail) R := by
    rcases hdone₃ with hb | hno₃
    · exact hb
    · exfalso
      have hfix₃ : ClassUPFixpoint st₃.clauses
          (.consistent (classTrailLits st₃.trail) hval₃.consistent) := by
        rw [classUPFixpoint_iff]
        intro s' hstep
        cases hstep with
        | bot hR hb => exact hno₃ _ hR ((classUnitPropagates_iff ..).mpr (Or.inl hb))
        | lit hR hl => exact hno₃ _ hR ((classUnitPropagates_iff ..).mpr (Or.inr ⟨_, hl⟩))
      have hcl₃' : ClassConflictLike st₃.clauses V₀ := (hcl₃.trans hcl₁) ▸ hclV₀
      rcases (classConflictLike_iff ..).mp hcl₃' with ⟨_, hreachV₀⟩
      exact nomatch classUPReach_eq_of_fixpoint
        (hreachV₀.mono_litset (hU₂ := hval₃.consistent) hV₀_le_st₃) hfix₃
  rcases hbot₃ with ⟨R_bot, hR_bot, hbot_prop⟩
  let ct : ClassConflictTrail st₃.clauses := ⟨st₃.trail, hval₃, R_bot, hR_bot, hbot_prop⟩
  have hmax₂_eq : classMaxLevel st₂.trail = classMaxLevel st₁.trail + 1 := by
    change classMaxLevel (st₁.trail ++ [⟨ℓ, none⟩]) = classMaxLevel st₁.trail + 1
    rw [classMaxLevel_append_singleton]; simp
  have hmax_ct : classMaxLevel ct.trail = classMaxLevel st₁.trail + 1 := hmax₃.trans hmax₂_eq
  have hpos_ct : 0 < classMaxLevel ct.trail := by omega
  have hmax₁_le : classMaxLevel st₁.trail ≤ st₁.trail.length := classMaxLevel_le_length st₁.trail
  let C₁ := learn ct hpos_ct
  have hAss₁ := hlearn ct hpos_ct
  rcases ((classIsAssertingClause_iff ..).mp hAss₁).2 with ⟨k₁, hk₁_lt, hk₁_ass⟩
  have hk₁_le : k₁ ≤ classMaxLevel st₁.trail := by omega
  have hpref_k₁ : classLevelPrefix st₃.trail k₁ = classLevelPrefix st₁.trail k₁ := by
    rw [htail₃, classLevelPrefix_append_of_lt_maxLevel st₂.trail tail₃ (by omega)]
    change classLevelPrefix (st₁.trail ++ [⟨ℓ, none⟩]) k₁ = classLevelPrefix st₁.trail k₁
    rw [classLevelPrefix_append_singleton, classMaxLevel_append_singleton]
    have hnot : ¬ (classMaxLevel st₁.trail +
        (if (⟨ℓ, none⟩ : ClassTrailEntry V).reason.isNone then 1 else 0) ≤ k₁) := by simp; omega
    simp only [hnot, ↓reduceIte]
  have hL_le_Ustar : classLevelLits st₃.trail k₁ ⊆ U_star := by
    rw [classLevelLits_eq, hpref_k₁, classLevelPrefix_eq_take, ← hsp₁]
    intro x hx
    rcases (mem_classTrailLits_iff ..).mp hx with ⟨e, he, rfl⟩
    exact (mem_classTrailLits_iff ..).mpr ⟨e, List.mem_of_mem_take he, rfl⟩
  let st₄ : ClassCDCLState V :=
    { clauses := insert C₁ st₃.clauses
      trail := classLevelPrefix st₃.trail k₁
      numLearned := st₃.numLearned + 1 }
  have hstep_learn : ClassCDCLStep (ClassOracleScheme learn) (.running st₃) (.running st₄) :=
    .learnBackjump ct rfl hpos_ct rfl hk₁_ass hk₁_lt
  have hval₄ : ClassValidTrail st₄.clauses st₄.trail :=
    (hval₃.levelPrefix k₁).mono_clauses (Set.subset_insert _ _)
  have hmax₄ : classMaxLevel st₄.trail ≤ classMaxLevel st₁.trail := by
    change classMaxLevel (classLevelPrefix st₃.trail k₁) ≤ classMaxLevel st₁.trail
    rw [classMaxLevel_levelPrefix]; omega
  have hdec₄ : ∀ e ∈ st₄.trail, e.reason = none → e.lit ∈ A := by
    intro e he hr
    have hm : e ∈ st₁.trail := by
      change e ∈ classLevelPrefix st₃.trail k₁ at he
      rw [hpref_k₁, classLevelPrefix_eq_take] at he
      exact List.mem_of_mem_take he
    exact hdec₁ e hm hr
  have hrun_to_4 : ClassCDCLRun (ClassOracleScheme learn) (.running st) (.running st₄) :=
    (hrun₁.trans (.head hstep_ℓ hrun₃)).trans (.single hstep_learn)
  rcases classCDCL_drain_cascade learn hlearn (classMaxLevel st₁.trail) st₄ hval₄ hmax₄ hdec₄ with
    ⟨o, hrun₅, ho⟩
  have hnl_bound : st₄.numLearned + classMaxLevel st₁.trail ≤ st.numLearned + Fintype.card V := by
    have : st₄.numLearned = st.numLearned + 1 := by
      change st₃.numLearned + 1 = st.numLearned + 1; rw [hnl₃, hnl₁]
    omega
  cases o with
  | unsat nL => exact ⟨.unsat nL, hrun_to_4.trans hrun₅, by omega⟩
  | sat _ => exact ho.elim
  | running st_end =>
    rcases ho with ⟨hsub₄, hval_e, hdec_e, hno_e, hnl_e⟩
    have hcl_sub : st.clauses ⊆ st_end.clauses := fun D hD ↦
      hsub₄ (Set.mem_insert_of_mem _ ((hcl₃.trans hcl₁) ▸ hD))
    have hC₁_end : C₁ ∈ st_end.clauses := hsub₄ (Set.mem_insert _ _)
    have hlen_lt : st_end.trail.length < Fintype.card V := by
      by_contra hge
      have hlen_eq : st_end.trail.length = Fintype.card V := by
        have := hval_e.length_le_card; omega
      rcases class_satisfiable_of_full_validTrail hval_e hlen_eq hno_e with ⟨σ, hσ⟩
      rcases hunsat σ with ⟨D, hD, hDf⟩
      have hDt := hσ D (hcl_sub hD)
      rw [hDt] at hDf; simp at hDf
    let st_r : ClassCDCLState V :=
      { clauses := st_end.clauses
        trail := []
        numLearned := st_end.numLearned }
    have hstep_r : ClassCDCLStep (ClassOracleScheme learn) (.running st_end) (.running st_r) :=
      .restart hno_e hlen_lt
    have hrun_r : ClassCDCLRun (ClassOracleScheme learn) (.running st) (.running st_r) :=
      (hrun_to_4.trans hrun₅).trans (.single hstep_r)
    rcases classUP_terminates st_end.clauses (.consistent A hAcons) with
      ⟨s_new, hreach_new, hfix_new⟩
    cases s_new with
    | bot =>
      exact ⟨.running st_r, hrun_r, hcl_sub, rfl, by dsimp only [st_r]; omega,
        Or.inl ((classIsAbsorbed_iff ..).mpr fun _ ↦ Or.inl hreach_new)⟩
    | consistent U' hU' =>
      have hreach_Ustar_end : ClassUPReach st_end.clauses (.consistent A hAcons)
          (.consistent U_star hU_star) := hreach_star.mono_clauses hcl_sub
      rcases classUP_confluent hreach_Ustar_end hreach_new with ⟨t, ht₁, ht₂⟩
      have ht_eq : t = .consistent U' hU' := (classUPReach_eq_of_fixpoint ht₂ hfix_new).symm
      subst ht_eq
      have hUstar_le_U' : U_star ⊆ U' := ht₁.consistent_subset
      have hAle_U' : A ⊆ U' := subset_trans hAle hUstar_le_U'
      have hcard_inc : litSetVarCard U_star + 1 ≤ litSetVarCard U' := by
        rcases (classUnitPropagates_iff ..).mp ((classIsAssertingLevel_iff ..).mp hk₁_ass).1 with
          hbotC₁ | ⟨e, hupe⟩
        · exfalso
          have hbotU' : ClassUnitPropBot U' C₁ :=
            (classUnitPropBot_iff ..).mpr fun l hl ↦
              hUstar_le_U' (hL_le_Ustar ((classUnitPropBot_iff ..).mp hbotC₁ l hl))
          exact (classUPFixpoint_iff ..).mp hfix_new .bot (.bot hC₁_end hbotU')
        · have he_in_U' : e ∈ U' :=
            mem_classFixpoint_of_unitPropLit hfix_new hC₁_end
              (subset_trans hL_le_Ustar hUstar_le_U') hupe
          have he_not_Ustar : e ∉ U_star := by
            intro heU
            have he_st₃ : e ∈ classTrailLits st₃.trail := hUstar_le_st₃ heU
            have hC₁_sub :=
              ((classIsConflictClause_iff ..).mp ((classIsAssertingClause_iff ..).mp hAss₁).1).1
            have hen_st₃ : e.negate ∈ classTrailLits st₃.trail :=
              hC₁_sub ((mem_negLitSet_iff C₁ e.negate).mpr (by rw [negate_negate]; exact hupe.mem))
            exact (consistentLitSet_iff _).mp hval₃.consistent e he_st₃ hen_st₃
          have hen_not_Ustar : e.negate ∉ U_star := fun hm ↦
            (consistentLitSet_iff _).mp hU' e he_in_U' (hUstar_le_U' hm)
          classical
          let S₁ := Finset.univ.filter (fun v : V ↦ (v, true) ∈ U_star ∨ (v, false) ∈ U_star)
          let S₂ := Finset.univ.filter (fun v : V ↦ (v, true) ∈ U' ∨ (v, false) ∈ U')
          have hSsub : S₁ ⊆ S₂ := by
            intro v hv
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact hv.imp (fun h ↦ hUstar_le_U' h) (fun h ↦ hUstar_le_U' h)
          have hin : e.1 ∈ S₂ := by
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hb : e.2
            · right; exact (Prod.ext rfl hb : e = (e.1, false)) ▸ he_in_U'
            · left; exact (Prod.ext rfl hb : e = (e.1, true)) ▸ he_in_U'
          have hnot : e.1 ∉ S₁ := by
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
            constructor
            · intro hm
              cases hb : e.2
              · have : e.negate = (e.1, true) := Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
                exact hen_not_Ustar (this ▸ hm)
              · exact he_not_Ustar ((Prod.ext rfl hb : e = (e.1, true)) ▸ hm)
            · intro hm
              cases hb : e.2
              · exact he_not_Ustar ((Prod.ext rfl hb : e = (e.1, false)) ▸ hm)
              · have : e.negate = (e.1, false) :=
                  Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb])
                exact hen_not_Ustar (this ▸ hm)
          have hlt := Finset.card_lt_card ⟨hSsub, fun h ↦ hnot (h hin)⟩
          change S₁.card + 1 ≤ S₂.card
          omega
      exact ⟨.running st_r, hrun_r, hcl_sub, rfl, by dsimp only [st_r]; omega,
        Or.inr ⟨U', hU', hAle_U', hreach_new, hfix_new, hcard_inc⟩⟩

/-- Given a propositional Resolution refutation `ClassResProof φ M ls` with `M` resolution steps
deriving the empty clause `[]`, for *any* classical asserting clause learning oracle `learn`,
classical CDCL concludes unsatisfiability while learning at most `2 * |V|² * M` clauses. -/
theorem cor_full_sim_resolution_steps [Fintype V] [DecidableEq V]
    (learn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ'),
      0 < classMaxLevel ct.trail → Clause V)
    (hlearn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ')
      (hdec : 0 < classMaxLevel ct.trail), ClassIsAssertingClause ct (learn ct hdec))
    {φ : CNF V} {M : ℕ} {ls : List (Clause V)}
    (hpf : ClassResProof φ M ls) (hbot : ([] : Clause V) ∈ ls) :
    ∃ nL : ℕ,
      ClassCDCLRun (ClassOracleScheme learn) (.running (ClassCDCLState.init φ)) (.unsat nL) ∧
      nL ≤ 2 * (Fintype.card V) ^ 2 * M := by
  classical
  have hunsat_φ : ¬ φ.Satisfiable :=
    (hpf.toIsProof.derives hbot).not_satisfiable
  have hunsat_of_sub : ∀ {Δ : Set (Clause V)}, {C | C ∈ φ} ⊆ Δ →
      ∀ σ : V → Bool, ∃ C ∈ Δ, C.eval σ = false := by
    intro Δ hsub σ
    by_contra hall
    push Not at hall
    apply hunsat_φ
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun C hC ↦ ?_⟩
    cases hCe : C.eval σ with
    | true => rfl
    | false => exact (hall C (hsub hC) hCe).elim
  have habsorb : ∀ (st : ClassCDCLState V) (V₀ A : Set (Literal V)) (ℓ : Literal V),
      {C | C ∈ φ} ⊆ st.clauses →
      st.trail = [] →
      ClassIsAssertingLike st.clauses V₀ A ℓ →
      ∃ o : ClassCDCLOutcome V,
        ClassCDCLRun (ClassOracleScheme learn) (.running st) o ∧
        match o with
        | .unsat nL => nL ≤ st.numLearned + (Fintype.card V) ^ 2
        | .running st' =>
          st.clauses ⊆ st'.clauses ∧
          st'.trail = [] ∧
          ClassIsAbsorbed st'.clauses A ℓ ∧
          st'.numLearned ≤ st.numLearned + (Fintype.card V) ^ 2
        | .sat _ => False := by
    intro st V₀ A ℓ hsub_φ htrail hass
    suffices h : ∀ (m : ℕ) (st : ClassCDCLState V)
        (U_star : Set (Literal V)) (hU_star : ConsistentLitSet U_star) (hAle : A ⊆ U_star),
        {C | C ∈ φ} ⊆ st.clauses →
        st.trail = [] →
        ClassIsAssertingLike st.clauses V₀ A ℓ →
        ClassUPReach st.clauses
          (.consistent A (hU_star.subset hAle)) (.consistent U_star hU_star) →
        ClassUPFixpoint st.clauses (.consistent U_star hU_star) →
        Fintype.card V - litSetVarCard U_star ≤ m →
        ∃ o : ClassCDCLOutcome V,
          ClassCDCLRun (ClassOracleScheme learn) (.running st) o ∧
          match o with
          | .unsat nL => nL ≤ st.numLearned + m * Fintype.card V
          | .running st' =>
            st.clauses ⊆ st'.clauses ∧
            st'.trail = [] ∧
            ClassIsAbsorbed st'.clauses A ℓ ∧
            st'.numLearned ≤ st.numLearned + m * Fintype.card V
          | .sat _ => False by
      have hAcons : ConsistentLitSet A := by
        by_contra hnot
        exact ((classIsAssertingLike_iff ..).mp hass).2.2
          ((classIsAbsorbed_iff ..).mpr fun hA ↦ (hnot hA).elim)
      rcases classUP_terminates st.clauses (.consistent A hAcons) with ⟨s_star, hreach_s, hfix_s⟩
      cases s_star with
      | bot =>
        exfalso
        exact ((classIsAssertingLike_iff ..).mp hass).2.2
          ((classIsAbsorbed_iff ..).mpr fun _ ↦ Or.inl hreach_s)
      | consistent U_star hU_star =>
        rcases h (Fintype.card V) st U_star hU_star hreach_s.consistent_subset hsub_φ htrail hass
            hreach_s hfix_s (by omega) with ⟨o, hrun, ho⟩
        refine ⟨o, hrun, ?_⟩
        cases o with
        | unsat nL => simpa [sq] using ho
        | running st' => simpa [sq] using ho
        | sat _ => exact ho
    intro m
    induction m with
    | zero =>
      intro st U_star hU_star hAle hsub_φ htrail hass hreach_s hfix_s hm
      exfalso
      rcases (classIsAssertingLike_iff ..).mp hass with ⟨hclV₀, hV₀eq, hnot_abs⟩
      have hℓneg_notU : ℓ.negate ∉ U_star := fun hm1 ↦
        hnot_abs ((classIsAbsorbed_iff ..).mpr fun _ ↦ Or.inr ⟨U_star, hU_star, hreach_s, hm1⟩)
      have hℓnotU : ℓ ∉ U_star := fun hℓU ↦ by
        rcases (classConflictLike_iff ..).mp hclV₀ with ⟨_, hreachV₀⟩
        exact nomatch classUPReach_eq_of_fixpoint
          (hreachV₀.mono_litset (hU₂ := hU_star) (hV₀eq ▸ Set.insert_subset hℓU hAle)) hfix_s
      have hnot : ℓ.1 ∉ Finset.univ.filter
          (fun v : V ↦ (v, true) ∈ U_star ∨ (v, false) ∈ U_star) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        constructor
        · intro hm1
          cases hb : ℓ.2
          · exact hℓneg_notU ((Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb]) :
              ℓ.negate = (ℓ.1, true)) ▸ hm1)
          · exact hℓnotU ((Prod.ext rfl hb : ℓ = (ℓ.1, true)) ▸ hm1)
        · intro hm1
          cases hb : ℓ.2
          · exact hℓnotU ((Prod.ext rfl hb : ℓ = (ℓ.1, false)) ▸ hm1)
          · exact hℓneg_notU ((Prod.ext rfl (by simp [Std.Sat.Literal.negate, hb]) :
              ℓ.negate = (ℓ.1, false)) ▸ hm1)
      have hlt : litSetVarCard U_star < Fintype.card V := by
        have hssub : (Finset.univ.filter (fun v : V ↦ (v, true) ∈ U_star ∨ (v, false) ∈ U_star)) ⊂
            Finset.univ :=
          Finset.ssubset_univ_iff.mpr (fun heq ↦ hnot (heq.symm ▸ Finset.mem_univ _))
        simpa [litSetVarCard, Finset.card_univ] using Finset.card_lt_card hssub
      omega
    | succ m ih =>
      intro st U_star hU_star hAle hsub_φ htrail hass hreach_s hfix_s hm
      rcases class_absorb_one_iteration learn hlearn htrail hass hAle hreach_s hfix_s
          (hunsat_of_sub hsub_φ) with ⟨o₁, hrun₁, ho₁⟩
      have hle_m : Fintype.card V ≤ (m + 1) * Fintype.card V :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      cases o₁ with
      | unsat nL => exact ⟨.unsat nL, hrun₁, by omega⟩
      | sat _ => exact ho₁.elim
      | running st₁ =>
        rcases ho₁ with ⟨hsub₁, htr₁, hnl₁, hcase⟩
        rcases hcase with habs₁ | ⟨U', hU', hAle', hreach', hfix', hinc⟩
        · exact ⟨.running st₁, hrun₁, hsub₁, htr₁, habs₁, by omega⟩
        · by_cases habs₁ : ClassIsAbsorbed st₁.clauses A ℓ
          · exact ⟨.running st₁, hrun₁, hsub₁, htr₁, habs₁, by omega⟩
          · have hass₁ : ClassIsAssertingLike st₁.clauses V₀ A ℓ := by
              rcases (classIsAssertingLike_iff ..).mp hass with ⟨hclV₀, hV₀eq, _⟩
              rcases (classConflictLike_iff ..).mp hclV₀ with ⟨hV₀c, hrV₀⟩
              exact (classIsAssertingLike_iff ..).mpr
                ⟨(classConflictLike_iff ..).mpr ⟨hV₀c, hrV₀.mono_clauses hsub₁⟩, hV₀eq, habs₁⟩
            rcases ih st₁ U' hU' hAle' (subset_trans hsub_φ hsub₁) htr₁ hass₁
                hreach' hfix' (by omega) with ⟨o₂, hrun₂, ho₂⟩
            refine ⟨o₂, hrun₁.trans hrun₂, ?_⟩
            cases o₂ with
            | unsat nL => rw [Nat.add_mul, one_mul]; omega
            | running st₂ =>
              rcases ho₂ with ⟨hsub₂, htr₂, habs₂, hnl₂⟩
              exact ⟨subset_trans hsub₁ hsub₂, htr₂, habs₂, by rw [Nat.add_mul, one_mul]; omega⟩
            | sat _ => exact ho₂
  rcases hpf.exists_trace with ⟨ds, hds_len, htr⟩
  let unabsCount (Γ : Set (Clause V)) : ℕ :=
    (Finset.univ.filter fun i : Fin ds.length ↦ ¬ ClassIsAbsorbed Γ (ds[i]).1 (ds[i]).2).card
  have hfinish : ∀ (st : ClassCDCLState V), st.trail = [] → ClassConflictLike st.clauses ∅ →
      ∃ nL : ℕ, ClassCDCLRun (ClassOracleScheme learn) (.running st) (.unsat nL) ∧
        nL = st.numLearned := by
    intro st htrail hcl_bot
    rcases classCDCL_saturate_up (ClassOracleScheme learn) (st := st) (htrail ▸ .nil) with
      ⟨st', hrun', hcl', hnl', hval', hmax', _, _, _, hdone'⟩
    have hmax0 : classMaxLevel st'.trail = 0 := by rw [hmax', htrail, classMaxLevel_nil]
    rcases hdone' with ⟨R, hR, hbotR⟩ | hno'
    · exact ⟨st'.numLearned,
        hrun'.trans (.single (.returnUnsat ⟨st'.trail, hval', R, hR, hbotR⟩ rfl hmax0)), hnl'⟩
    · exfalso
      have hfix' : ClassUPFixpoint st'.clauses
          (.consistent (classTrailLits st'.trail) hval'.consistent) := by
        rw [classUPFixpoint_iff]
        intro s' hstep
        cases hstep with
        | bot hR hb => exact hno' _ hR ((classUnitPropagates_iff ..).mpr (Or.inl hb))
        | lit hR hl => exact hno' _ hR ((classUnitPropagates_iff ..).mpr (Or.inr ⟨_, hl⟩))
      have hcl' : ClassConflictLike st'.clauses ∅ := hcl' ▸ hcl_bot
      rcases (classConflictLike_iff ..).mp hcl' with ⟨_, hreach⟩
      exact nomatch classUPReach_eq_of_fixpoint
        (hreach.mono_litset (hU₂ := hval'.consistent) (Set.empty_subset _)) hfix'
  have hloop : ∀ (k : ℕ) (st : ClassCDCLState V),
      {C | C ∈ φ} ⊆ st.clauses →
      st.trail = [] →
      unabsCount st.clauses ≤ k →
      ∃ nL : ℕ,
        ClassCDCLRun (ClassOracleScheme learn) (.running st) (.unsat nL) ∧
        nL ≤ st.numLearned + k * (Fintype.card V) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro st hsub htrail hcnt
      have hcl_bot : ClassConflictLike st.clauses ∅ := by
        by_contra hno_up
        rcases class_findassertlike_trace htr hsub hbot hno_up with ⟨V₀, p, hp_ds, hass⟩
        rcases List.mem_iff_getElem.mp hp_ds with ⟨idx, hidx, hpeq⟩
        have hmem : (⟨idx, hidx⟩ : Fin ds.length) ∈
            Finset.univ.filter (fun i : Fin ds.length ↦
              ¬ ClassIsAbsorbed st.clauses (ds[i]).1 (ds[i]).2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, hpeq]
          exact ((classIsAssertingLike_iff ..).mp hass).2.2
        have hpos : 0 < unabsCount st.clauses := Finset.card_pos.mpr ⟨⟨idx, hidx⟩, hmem⟩
        omega
      rcases hfinish st htrail hcl_bot with ⟨nL, hrun, hnl⟩
      exact ⟨nL, hrun, by omega⟩
    | succ k ih =>
      intro st hsub htrail hcnt
      by_cases hcl_bot : ClassConflictLike st.clauses ∅
      · rcases hfinish st htrail hcl_bot with ⟨nL, hrun, hnl⟩
        exact ⟨nL, hrun, by omega⟩
      · rcases class_findassertlike_trace htr hsub hbot hcl_bot with ⟨V₀, p, hp_ds, hass⟩
        rcases habsorb st V₀ p.1 p.2 hsub htrail hass with ⟨o, hrun₁, ho₁⟩
        have hle_k : (Fintype.card V) ^ 2 ≤ (k + 1) * (Fintype.card V) ^ 2 :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        cases o with
        | unsat nL => exact ⟨nL, hrun₁, by omega⟩
        | sat _ => exact ho₁.elim
        | running st₁ =>
          rcases ho₁ with ⟨hsub₁, htr₁, habs₁, hnl₁⟩
          have hcnt_lt : unabsCount st₁.clauses < unabsCount st.clauses := by
            rcases List.mem_iff_getElem.mp hp_ds with ⟨idx, hidx, hpeq⟩
            let S₁ := Finset.univ.filter
              (fun i : Fin ds.length ↦ ¬ ClassIsAbsorbed st.clauses (ds[i]).1 (ds[i]).2)
            let S₂ := Finset.univ.filter
              (fun i : Fin ds.length ↦ ¬ ClassIsAbsorbed st₁.clauses (ds[i]).1 (ds[i]).2)
            have hSsub : S₂ ⊆ S₁ := by
              intro i hi
              simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact fun h ↦ hi (h.mono_clauses hsub₁)
            have hi_in : (⟨idx, hidx⟩ : Fin ds.length) ∈ S₁ := by
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, hpeq]
              exact ((classIsAssertingLike_iff ..).mp hass).2.2
            have hi_not : (⟨idx, hidx⟩ : Fin ds.length) ∉ S₂ := by
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
                Fin.getElem_fin, hpeq]
              exact habs₁
            exact Finset.card_lt_card ⟨hSsub, fun h ↦ hi_not (h hi_in)⟩
          rcases ih st₁ (subset_trans hsub hsub₁) htr₁ (by omega) with ⟨nL, hrun₂, hnl₂⟩
          refine ⟨nL, hrun₁.trans hrun₂, ?_⟩
          rw [Nat.add_mul, one_mul]; omega
  have hinit_cnt : unabsCount (ClassCDCLState.init φ).clauses ≤ 2 * M := by
    calc unabsCount (ClassCDCLState.init φ).clauses
        ≤ (Finset.univ : Finset (Fin ds.length)).card := Finset.card_filter_le _ _
      _ = ds.length := by simp
      _ = 2 * M := hds_len
  rcases hloop (2 * M) (ClassCDCLState.init φ) subset_rfl rfl hinit_cnt with ⟨nL, hrun, hnl⟩
  refine ⟨nL, hrun, ?_⟩
  simp only [ClassCDCLState.init_numLearned, zero_add] at hnl
  calc nL ≤ 2 * M * (Fintype.card V) ^ 2 := hnl
    _ = 2 * (Fintype.card V) ^ 2 * M := by
        rw [Nat.mul_assoc, Nat.mul_comm M ((Fintype.card V) ^ 2), ← Nat.mul_assoc]

/-- **Polynomial simulation of `Cslib.Logic.PL.CNF.IsProof` by classical CDCL**: Given a
propositional Resolution refutation `hpf : φ.IsProof ls`
with `[] ∈ ls`, for *any* classical asserting clause learning oracle `learn`, classical CDCL
concludes unsatisfiability while learning at most `2 * |V|² * ls.length` clauses. -/
theorem cor_full_sim_resolution [Fintype V] [DecidableEq V]
    (learn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ'),
      0 < classMaxLevel ct.trail → Clause V)
    (hlearn : ∀ {φ' : Set (Clause V)} (ct : ClassConflictTrail φ')
      (hdec : 0 < classMaxLevel ct.trail), ClassIsAssertingClause ct (learn ct hdec))
    {φ : CNF V} {ls : List (Clause V)}
    (hpf : φ.IsProof ls) (hbot : ([] : Clause V) ∈ ls) :
    ∃ nL : ℕ,
      ClassCDCLRun (ClassOracleScheme learn) (.running (ClassCDCLState.init φ)) (.unsat nL) ∧
      nL ≤ 2 * (Fintype.card V) ^ 2 * ls.length := by
  rcases isProof_toClassResProof hpf with ⟨M, hM, hcpf⟩
  rcases cor_full_sim_resolution_steps learn hlearn hcpf hbot with ⟨nL, hrun, hnl⟩
  exact ⟨nL, hrun, le_trans hnl (Nat.mul_le_mul_left _ hM)⟩

end CslibFrontier.Logics.Propositional.CDCL
