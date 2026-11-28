module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.Proof

import Mathlib.Tactic.Abel

/-!
# Parity Unit Propagation and Confluence

Syntactic and semantic unit propagation over linear clauses and XNF formulas: single-clause
contradiction and equation deduction, linear-algebraic well-definedness, semantic equivalence,
iterated unit-propagation transitions, soundness, termination, and unique fixpoint confluence.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.UnitPropBot`,
  `CslibFrontier.Logics.Propositional.ResParity.UnitPropEq`,
  `CslibFrontier.Logics.Propositional.ResParity.UnitPropagates`
* `CslibFrontier.Logics.Propositional.ResParity.UPState`,
  `CslibFrontier.Logics.Propositional.ResParity.UPStep`,
  `CslibFrontier.Logics.Propositional.ResParity.UPReachEq`,
  `CslibFrontier.Logics.Propositional.ResParity.UPReach`,
  `CslibFrontier.Logics.Propositional.ResParity.UPFixpoint`

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.prop_eff_up_mem`,
  `CslibFrontier.Logics.Propositional.ResParity.prop_eff_up_unique_span`: uniqueness of the
  propagated span modulo the current unit subspace.
* `CslibFrontier.Logics.Propositional.ResParity.prop_semantic_bot`,
  `CslibFrontier.Logics.Propositional.ResParity.prop_semantic_eq`: semantic characterization of
  parity unit propagation.
* `CslibFrontier.Logics.Propositional.ResParity.prop_up_unique_fixpoint`,
  `CslibFrontier.Logics.Propositional.ResParity.up_terminates`: confluence and termination.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

section SingleClauseUP

variable {V : Type*} [Fintype V]

/-- Unit propagation on `C` from subspace `U` deduces the contradiction `1` iff `neg(C) ≤ U`. -/
def UnitPropBot (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) : Prop :=
  C.linneg ≤ U

/-- Characterization of `UnitPropBot`. -/
theorem unitPropBot_iff (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) :
    UnitPropBot U C ↔ C.linneg ≤ U := Iff.rfl

/-- Extract `C.linneg ≤ U` from `UnitPropBot U C`. -/
theorem UnitPropBot.le {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (h : UnitPropBot U C) : C.linneg ≤ U := h

/-- Construct `UnitPropBot U C` from `C.linneg ≤ U`. -/
theorem UnitPropBot.of_le {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (h : C.linneg ≤ U) : UnitPropBot U C := h

/-- Unit propagation on `C` from subspace `U` deduces an equation `f` iff `neg(C) ≰ U`,
`neg(C) ≤ span(U, f + 1)`, and `f, f + 1 ∉ U`. -/
structure UnitPropEq (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V)
    (f : AffineEq V) : Prop where
  /-- `C` is not already falsified by `U`. -/
  not_le : ¬ C.linneg ≤ U
  /-- Every equation in `neg(C)` is spanned by `U` and `f + 1`. -/
  le_sup : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse}
  /-- `f` is not already in `U`. -/
  notMem : f ∉ U
  /-- `f + 1` is not already in `U`. -/
  add_eqFalse_notMem : f + AffineEq.eqFalse ∉ U

/-- Characterization of `UnitPropEq`. -/
theorem unitPropEq_iff (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) (f : AffineEq V) :
    UnitPropEq U C f ↔
      ¬ C.linneg ≤ U ∧
      C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ∧
      f ∉ U ∧ f + AffineEq.eqFalse ∉ U :=
  ⟨fun h ↦ ⟨h.not_le, h.le_sup, h.notMem, h.add_eqFalse_notMem⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Unit propagation on `C` from `U` produces some propagation (either `1` or an equation `f`). -/
def UnitPropagates (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) : Prop :=
  UnitPropBot U C ∨ ∃ f, UnitPropEq U C f

/-- Characterization of `UnitPropagates`. -/
theorem unitPropagates_iff (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) :
    UnitPropagates U C ↔ UnitPropBot U C ∨ ∃ f, UnitPropEq U C f := Iff.rfl

/-- **Subspace membership of propagated equations**: If unit propagation on a clause `C`
permits deducing an equation `f`, then it permits deducing some equation `e ∈ C.eqs` already
appearing in `C`. -/
theorem prop_eff_up_mem {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V} {f : AffineEq V}
    (h : UnitPropEq U C f) : ∃ e ∈ C.eqs, UnitPropEq U C e := by
  rcases h with ⟨hnle, hle, hfU, hf1U⟩
  have hex : ∃ e ∈ C.eqs, e + AffineEq.eqFalse ∉ U := by
    by_contra hall
    push Not at hall
    apply hnle
    rw [LinearClause.linneg_le_iff]
    exact hall
  obtain ⟨e, heC, he1U⟩ := hex
  have he_diff : (e + AffineEq.eqFalse) + (f + AffineEq.eqFalse) ∈ U := by
    rcases mem_sup_span_singleton_iff.mp (hle (LinearClause.add_eqFalse_mem_linneg heC)) with
      h | h
    · exact (he1U h).elim
    · exact h
  have hef : e + f ∈ U := by
    have heq : (e + AffineEq.eqFalse) + (f + AffineEq.eqFalse) = e + f := by
      calc (e + AffineEq.eqFalse) + (f + AffineEq.eqFalse)
          = e + f + (AffineEq.eqFalse + AffineEq.eqFalse) := by abel
        _ = e + f := by simp
    rwa [heq] at he_diff
  refine ⟨e, heC, hnle, ?_, ?_, he1U⟩
  · intro x hx
    rcases mem_sup_span_singleton_iff.mp (hle hx) with hxU | hxfU
    · exact Submodule.mem_sup_left hxU
    · rw [mem_sup_span_singleton_iff]
      right
      have hsum := U.add_mem hxfU hef
      have heq : (x + (f + AffineEq.eqFalse)) + (e + f) = x + (e + AffineEq.eqFalse) := by
        calc (x + (f + AffineEq.eqFalse)) + (e + f)
            = x + (e + AffineEq.eqFalse) + (f + f) := by abel
          _ = x + (e + AffineEq.eqFalse) := by simp
      rwa [heq] at hsum
  · intro heU
    have hfU' := U.add_mem heU hef
    have heq : e + (e + f) = f := AffineEq.add_add_cancel_left e f
    exact hfU (heq ▸ hfU')

/-- **Uniqueness of the propagated span**: If both `f` and `g` can be deduced by
unit propagation on `C` from `U`, then `span(U, f) = span(U, g)`. -/
theorem prop_eff_up_unique_span {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    {f g : AffineEq V} (hf : UnitPropEq U C f) (hg : UnitPropEq U C g) :
    U ⊔ Submodule.span (ZMod 2) {f} = U ⊔ Submodule.span (ZMod 2) {g} := by
  rcases hf with ⟨hnle, hfle, _, _⟩
  rcases hg with ⟨_, hgle, _, _⟩
  have hex : ∃ h ∈ C.linneg, h ∉ U := by
    by_contra hall
    push Not at hall
    exact hnle hall
  obtain ⟨h, hhC, hhU⟩ := hex
  have hhf : h + (f + AffineEq.eqFalse) ∈ U := by
    rcases mem_sup_span_singleton_iff.mp (hfle hhC) with h1 | h1
    · exact (hhU h1).elim
    · exact h1
  have hhg : h + (g + AffineEq.eqFalse) ∈ U := by
    rcases mem_sup_span_singleton_iff.mp (hgle hhC) with h1 | h1
    · exact (hhU h1).elim
    · exact h1
  have hfgU : f + g ∈ U := by
    have hsum := U.add_mem hhf hhg
    have heq : (h + (f + AffineEq.eqFalse)) + (h + (g + AffineEq.eqFalse)) = f + g := by
      calc (h + (f + AffineEq.eqFalse)) + (h + (g + AffineEq.eqFalse))
          = (h + h) + (AffineEq.eqFalse + AffineEq.eqFalse) + (f + g) := by abel
        _ = f + g := by simp
    rwa [heq] at hsum
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
    exact Or.inr hfgU
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
    exact Or.inr (add_comm f g ▸ hfgU)

/-- **Semantic characterization of contradiction propagation**: For a consistent subspace `U`,
unit propagation on `C` deduces `1` iff `C ∧ U ⇒ 1`. -/
theorem prop_semantic_bot {U : Submodule (ZMod 2) (AffineEq V)} (hU : AffineEq.eqFalse ∉ U)
    (C : LinearClause V) :
    UnitPropBot U C ↔ ∀ x : V → ZMod 2, (∀ u ∈ U, u.eval x) → C.eval x → False := by
  constructor
  · intro hbot x hxU hC
    have hnotC : ¬ C.eval x := by
      rw [LinearClause.not_eval_iff_forall_linneg]
      exact fun g hg ↦ hxU g (hbot hg)
    exact hnotC hC
  · intro hent g hg
    rw [← entails_iff_mem_of_consistent hU]
    intro x hxU
    have hnotC : ¬ C.eval x := fun hC ↦ hent x hxU hC
    exact (LinearClause.not_eval_iff_forall_linneg x C).mp hnotC g hg

/-- **Semantic characterization of equation propagation**: For a consistent subspace `U`,
unit propagation on `C` deduces `f` iff `C ∧ U ⇒ f`, `C ∧ U ⇏ 1`, and `f, f + 1 ∉ U`. -/
theorem prop_semantic_eq {U : Submodule (ZMod 2) (AffineEq V)} (hU : AffineEq.eqFalse ∉ U)
    (C : LinearClause V) (f : AffineEq V) :
    UnitPropEq U C f ↔
      (∀ x : V → ZMod 2, (∀ u ∈ U, u.eval x) → C.eval x → f.eval x) ∧
      (∃ x : V → ZMod 2, (∀ u ∈ U, u.eval x) ∧ C.eval x) ∧
      f ∉ U ∧ f + AffineEq.eqFalse ∉ U := by
  have hnotbot : ¬ C.linneg ≤ U ↔ ∃ x : V → ZMod 2, (∀ u ∈ U, u.eval x) ∧ C.eval x := by
    rw [← UnitPropBot, prop_semantic_bot hU]
    push Not
    simp
  constructor
  · rintro ⟨hnle, hle, hfU, hf1U⟩
    refine ⟨?_, hnotbot.mp hnle, hfU, hf1U⟩
    intro x hxU hCx
    by_contra hnf
    have hxU' : ∀ g ∈ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse}, g.eval x := by
      intro g hg
      rcases mem_sup_span_singleton_iff.mp hg with hgU | hgfU
      · exact hxU g hgU
      · have h1 := hxU _ hgfU
        have h2 := (AffineEq.eval_add_eqFalse x f).mpr hnf
        have h3 := AffineEq.eval_add_of_eval h1 h2
        simpa using h3
    have hnotC : ¬ C.eval x :=
      (LinearClause.not_eval_iff_forall_linneg x C).mpr (fun g hg ↦ hxU' g (hle hg))
    exact hnotC hCx
  · rintro ⟨hent, hsat, hfU, hf1U⟩
    refine ⟨hnotbot.mpr hsat, ?_, hfU, hf1U⟩
    have hcons' : AffineEq.eqFalse ∉ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} := by
      rw [consistent_sup_singleton_iff hU]
      simpa using hfU
    intro g hg
    rw [← entails_iff_mem_of_consistent hcons']
    intro x hx'
    have hxU : ∀ u ∈ U, u.eval x := fun u hu ↦ hx' u (Submodule.mem_sup_left hu)
    have hnf : ¬ f.eval x :=
      (AffineEq.eval_add_eqFalse x f).mp
        (hx' _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
    have hnotC : ¬ C.eval x := fun hC ↦ hnf (hent x hxU hC)
    exact (LinearClause.not_eval_iff_forall_linneg x C).mp hnotC g hg

/-- Soundness of single-clause unit propagation: if `UnitPropEq U C f`, then every solution of
`U` and `C` satisfies `f`. -/
theorem UnitPropEq.sound {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    {f : AffineEq V} (h : UnitPropEq U C f) {x : V → ZMod 2}
    (hxU : ∀ u ∈ U, u.eval x) (hC : C.eval x) : f.eval x := by
  by_contra hnf
  have hnotC : ¬ C.eval x := by
    rw [LinearClause.not_eval_iff_forall_linneg]
    intro g hg
    rcases mem_sup_span_singleton_iff.mp (h.le_sup hg) with hgU | hgfU
    · exact hxU g hgU
    · have h1 := hxU _ hgfU
      have h2 := (AffineEq.eval_add_eqFalse x f).mpr hnf
      simpa using AffineEq.eval_add_of_eval h1 h2
  exact hnotC hC

/-- Once a clause `C` propagates an equation `f` from `U`, it can never propagate again from any
consistent extension `W ≥ span(U, f)`. -/
theorem not_unitPropagates_after_eq {U W : Submodule (ZMod 2) (AffineEq V)}
    {C : LinearClause V} {f : AffineEq V} (hup : UnitPropEq U C f)
    (hW : AffineEq.eqFalse ∉ W) (hle : U ⊔ Submodule.span (ZMod 2) {f} ≤ W) :
    ¬ UnitPropagates W C := by
  obtain ⟨h, hhC, hhU⟩ : ∃ h ∈ C.linneg, h ∉ U := by
    by_contra hall
    push Not at hall
    exact hup.not_le hall
  have hhf : h + (f + AffineEq.eqFalse) ∈ U := by
    rcases mem_sup_span_singleton_iff.mp (hup.le_sup hhC) with h1 | h1
    · exact (hhU h1).elim
    · exact h1
  have hh1W : h + AffineEq.eqFalse ∈ W := by
    have h1 : h + (f + AffineEq.eqFalse) ∈ W := hle (Submodule.mem_sup_left hhf)
    have h2 : f ∈ W := hle (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    have h3 := W.add_mem h1 h2
    have heq : (h + (f + AffineEq.eqFalse)) + f = h + AffineEq.eqFalse := by
      calc (h + (f + AffineEq.eqFalse)) + f
          = h + AffineEq.eqFalse + (f + f) := by abel
        _ = h + AffineEq.eqFalse := by simp
    rwa [heq] at h3
  have hhnotW : h ∉ W := by
    intro hhW
    have hbot := W.add_mem hhW hh1W
    have heq : h + (h + AffineEq.eqFalse) = AffineEq.eqFalse := AffineEq.add_add_cancel_left ..
    exact hW (heq ▸ hbot)
  rintro (hbot | ⟨g, hg⟩)
  · exact hhnotW (hbot hhC)
  · rcases mem_sup_span_singleton_iff.mp (hg.le_sup hhC) with hhW | hhgW
    · exact hhnotW hhW
    · have hgW := W.add_mem hhgW hh1W
      have heq : (h + (g + AffineEq.eqFalse)) + (h + AffineEq.eqFalse) = g := by
        calc (h + (g + AffineEq.eqFalse)) + (h + AffineEq.eqFalse)
            = (h + h) + (AffineEq.eqFalse + AffineEq.eqFalse) + g := by abel
          _ = g := by simp
      exact hg.notMem (heq ▸ hgW)

end SingleClauseUP

/-! ### Iterated Unit Propagation on a Set of Clauses -/

section IteratedUP

/-- State of iterated unit propagation on subspaces of affine equations, identifying all
inconsistent states as `.bot`. -/
inductive UPState (V : Type*) [Fintype V]
  | bot
  | consistent (U : Submodule (ZMod 2) (AffineEq V)) (hcons : AffineEq.eqFalse ∉ U)

variable {V : Type*} [Fintype V]

/-- Construct a `UPState` from an arbitrary subspace. -/
noncomputable def UPState.ofSubspace (U : Submodule (ZMod 2) (AffineEq V)) : UPState V := by
  classical
  exact if h : AffineEq.eqFalse ∈ U then .bot else .consistent U h

/-- A single unit-propagation step on a set of clauses `Δ`. -/
inductive UPStep (Δ : XNF V) : UPState V → UPState V → Prop
  | bot {U : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U} {C : LinearClause V}
      (hC : C ∈ Δ) (hbot : UnitPropBot U C) :
      UPStep Δ (.consistent U hU) .bot
  | eq {U : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U}
      {C : LinearClause V} {f : AffineEq V}
      (hC : C ∈ Δ) (heq : UnitPropEq U C f) :
      UPStep Δ (.consistent U hU)
        (.consistent (U ⊔ Submodule.span (ZMod 2) {f})
          ((consistent_sup_singleton_iff hU f).mpr heq.add_eqFalse_notMem))

/-- Multi-step unit propagation counting the number of *equation* propagations (excluding the
optional final contradiction step). -/
inductive UPReachEq (Δ : XNF V) : ℕ → UPState V → UPState V → Prop
  | refl (s : UPState V) : UPReachEq Δ 0 s s
  | eqStep {k : ℕ} {U : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U}
      {C : LinearClause V} {f : AffineEq V} {s : UPState V}
      (hC : C ∈ Δ) (heq : UnitPropEq U C f)
      (hrest : UPReachEq Δ k
        (.consistent (U ⊔ Submodule.span (ZMod 2) {f})
          ((consistent_sup_singleton_iff hU f).mpr heq.add_eqFalse_notMem)) s) :
      UPReachEq Δ (k + 1) (.consistent U hU) s
  | botStep {U : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U} {C : LinearClause V}
      (hC : C ∈ Δ) (hbot : UnitPropBot U C) :
      UPReachEq Δ 0 (.consistent U hU) .bot

/-- Reachability by zero or more unit-propagation steps. -/
def UPReach (Δ : XNF V) (s₁ s₂ : UPState V) : Prop :=
  Relation.ReflTransGen (UPStep Δ) s₁ s₂

/-- A `UPState` is a fixed point of unit propagation on `Δ` iff no clause in `Δ` causes
propagation. -/
def UPFixpoint (Δ : XNF V) (s : UPState V) : Prop :=
  ∀ s', ¬ UPStep Δ s s'

/-- Characterization of `UPFixpoint`. -/
theorem upFixpoint_iff (Δ : XNF V) (s : UPState V) :
    UPFixpoint Δ s ↔ ∀ s', ¬ UPStep Δ s s' := Iff.rfl

/-- Characterization of `UPReach`. -/
theorem upReach_iff (Δ : XNF V) (s₁ s₂ : UPState V) :
    UPReach Δ s₁ s₂ ↔ Relation.ReflTransGen (UPStep Δ) s₁ s₂ := Iff.rfl

/-- Reflexivity of `UPReach`. -/
theorem UPReach.refl {Δ : XNF V} {s : UPState V} : UPReach Δ s s :=
  Relation.ReflTransGen.refl

/-- Transitivity of `UPReach`. -/
theorem UPReach.trans {Δ : XNF V} {s₁ s₂ s₃ : UPState V}
    (h₁ : UPReach Δ s₁ s₂) (h₂ : UPReach Δ s₂ s₃) : UPReach Δ s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single `UPStep` yields a `UPReach`. -/
theorem UPStep.toUPReach {Δ : XNF V} {s₁ s₂ : UPState V} (h : UPStep Δ s₁ s₂) :
    UPReach Δ s₁ s₂ :=
  Relation.ReflTransGen.single h

/-- `.bot` is always a fixed point. -/
theorem upFixpoint_bot (Δ : XNF V) : UPFixpoint Δ .bot := by
  intro s' hstep; cases hstep

/-- Every `UPReachEq` derivation is a `UPReach` derivation. -/
theorem UPReachEq.toUPReach {Δ : XNF V} {k : ℕ} {s₁ s₂ : UPState V} (h : UPReachEq Δ k s₁ s₂) :
    UPReach Δ s₁ s₂ := by
  induction h with
  | refl s => exact .refl
  | eqStep hC heq _ ih => exact .head (.eq hC heq) ih
  | botStep hC hbot => exact .single (.bot hC hbot)

/-- Every `UPReach` derivation has an equation-propagation count `k`. -/
theorem UPReach.exists_upReachEq {Δ : XNF V} {s₁ s₂ : UPState V} (h : UPReach Δ s₁ s₂) :
    ∃ k, UPReachEq Δ k s₁ s₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hstep hrest ih =>
    rcases ih with ⟨k, hk⟩
    cases hstep with
    | bot hC hbot =>
      cases hrest using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, .botStep hC hbot⟩
      | head h2 _ => cases h2
    | eq hC heq =>
      exact ⟨k + 1, .eqStep hC heq hk⟩

/-- Concatenation of `UPReachEq` derivations adds equation-propagation counts. -/
theorem UPReachEq.trans {Δ : XNF V} {k₁ k₂ : ℕ} {s₁ s₂ s₃ : UPState V}
    (h₁ : UPReachEq Δ k₁ s₁ s₂) (h₂ : UPReachEq Δ k₂ s₂ s₃) :
    UPReachEq Δ (k₁ + k₂) s₁ s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | eqStep hC heq _ ih =>
    have := ih h₂
    simpa [Nat.add_right_comm, Nat.add_assoc] using UPReachEq.eqStep hC heq this
  | botStep hC hbot =>
    cases h₂ with
    | refl => simpa using UPReachEq.botStep hC hbot

/-- **Confluence / Semi-Diamond Property**: any two single unit-propagation
steps from `s` close in at most one step on each side. -/
theorem upStep_semi_diamond {Δ : XNF V} {s s₁ s₂ : UPState V}
    (h₁ : UPStep Δ s s₁) (h₂ : UPStep Δ s s₂) :
    Relation.ReflGen (UPStep Δ) s₁ s₂ ∨ Relation.ReflGen (UPStep Δ) s₂ s₁ ∨
      ∃ t, UPStep Δ s₁ t ∧ UPStep Δ s₂ t := by
  cases h₁ with
  | bot hC hbotC =>
    cases h₂ with
    | bot => exact Or.inl .refl
    | eq _ _ =>
      exact Or.inr (Or.inl (.single (.bot hC (le_trans hbotC le_sup_left))))
  | @eq U hU C f hC hCprop =>
    cases h₂ with
    | bot hD hbotD =>
      exact Or.inl (.single (.bot hD (le_trans hbotD le_sup_left)))
    | @eq _ _ D g hD hDprop =>
      let Uf := U ⊔ Submodule.span (ZMod 2) {f}
      let Ug := U ⊔ Submodule.span (ZMod 2) {g}
      have hUf : AffineEq.eqFalse ∉ Uf :=
        (consistent_sup_singleton_iff hU f).mpr hCprop.add_eqFalse_notMem
      have hUg : AffineEq.eqFalse ∉ Ug :=
        (consistent_sup_singleton_iff hU g).mpr hDprop.add_eqFalse_notMem
      by_cases hgUf : g ∈ Uf
      · -- Case 1: g ∈ span(U, f), so span(U, f) = span(U, g).
        have heq : Uf = Ug := by
          apply le_antisymm
          · refine sup_le le_sup_left ?_
            rcases mem_sup_span_singleton_iff.mp hgUf with hgU | hgfU
            · exact (hDprop.notMem hgU).elim
            · rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
              exact Or.inr (add_comm g f ▸ hgfU)
          · exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hgUf)
        left
        have hst : (UPState.consistent Uf hUf) = UPState.consistent Ug hUg := by
          congr 1
        rw [hst]
      · by_cases hg1Uf : g + AffineEq.eqFalse ∈ Uf
        · -- Case 2: g + 1 ∈ span(U, f), so both reach `.bot` in 1 step!
          have hgf1 : g + AffineEq.eqFalse + f ∈ U := by
            rcases mem_sup_span_singleton_iff.mp hg1Uf with h | h
            · exact (hDprop.add_eqFalse_notMem h).elim
            · exact h
          have hf1Ug : f + AffineEq.eqFalse ∈ Ug := by
            rw [mem_sup_span_singleton_iff]
            right
            have heq : (f + AffineEq.eqFalse) + g = g + AffineEq.eqFalse + f := by abel
            rwa [heq]
          right; right
          refine ⟨.bot, .bot hD ?_, .bot hC ?_⟩
          · exact le_trans hDprop.le_sup
              (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hg1Uf))
          · exact le_trans hCprop.le_sup
              (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hf1Ug))
        · -- Case 3: g, g + 1 ∉ span(U, f), so both reach span(U, f, g)!
          have hfUg : f ∉ Ug := by
            intro hfmem
            rcases mem_sup_span_singleton_iff.mp hfmem with hfU | hfgU
            · exact hCprop.notMem hfU
            · exact hgUf (mem_sup_span_singleton_iff.mpr (Or.inr (add_comm f g ▸ hfgU)))
          have hf1Ug : f + AffineEq.eqFalse ∉ Ug := by
            intro hf1mem
            rcases mem_sup_span_singleton_iff.mp hf1mem with hf1U | hf1gU
            · exact hCprop.add_eqFalse_notMem hf1U
            · apply hg1Uf
              rw [mem_sup_span_singleton_iff]
              right
              have heq : (g + AffineEq.eqFalse) + f = (f + AffineEq.eqFalse) + g := by abel
              rwa [heq]
          have hCnleUg : ¬ C.linneg ≤ Ug := by
            intro hle
            obtain ⟨h, hhC, hhU⟩ : ∃ h ∈ C.linneg, h ∉ U := by
              by_contra hall; push Not at hall; exact hCprop.not_le hall
            have hhf : h + (f + AffineEq.eqFalse) ∈ U := by
              rcases mem_sup_span_singleton_iff.mp (hCprop.le_sup hhC) with h1 | h1
              · exact (hhU h1).elim
              · exact h1
            have hhg : h + g ∈ U := by
              rcases mem_sup_span_singleton_iff.mp (hle hhC) with h1 | h1
              · exact (hhU h1).elim
              · exact h1
            have hsum := U.add_mem hhf hhg
            have heq : (h + (f + AffineEq.eqFalse)) + (h + g) = (g + AffineEq.eqFalse) + f := by
              calc (h + (f + AffineEq.eqFalse)) + (h + g)
                  = (h + h) + ((g + AffineEq.eqFalse) + f) := by abel
                _ = (g + AffineEq.eqFalse) + f := by simp
            exact hg1Uf (mem_sup_span_singleton_iff.mpr (Or.inr (heq ▸ hsum)))
          have hDnleUf : ¬ D.linneg ≤ Uf := by
            intro hle
            obtain ⟨h, hhD, hhU⟩ : ∃ h ∈ D.linneg, h ∉ U := by
              by_contra hall; push Not at hall; exact hDprop.not_le hall
            have hhg : h + (g + AffineEq.eqFalse) ∈ U := by
              rcases mem_sup_span_singleton_iff.mp (hDprop.le_sup hhD) with h1 | h1
              · exact (hhU h1).elim
              · exact h1
            have hhf : h + f ∈ U := by
              rcases mem_sup_span_singleton_iff.mp (hle hhD) with h1 | h1
              · exact (hhU h1).elim
              · exact h1
            have hsum := U.add_mem hhg hhf
            have heq : (h + (g + AffineEq.eqFalse)) + (h + f) = (g + AffineEq.eqFalse) + f := by
              calc (h + (g + AffineEq.eqFalse)) + (h + f)
                  = (h + h) + ((g + AffineEq.eqFalse) + f) := by abel
                _ = (g + AffineEq.eqFalse) + f := by simp
            exact hg1Uf (mem_sup_span_singleton_iff.mpr (Or.inr (heq ▸ hsum)))
          have hD_at_Uf : UnitPropEq Uf D g :=
            ⟨hDnleUf, le_trans hDprop.le_sup (sup_le_sup_right le_sup_left _), hgUf, hg1Uf⟩
          have hC_at_Ug : UnitPropEq Ug C f :=
            ⟨hCnleUg, le_trans hCprop.le_sup (sup_le_sup_right le_sup_left _), hfUg, hf1Ug⟩
          have hfg_eq : Uf ⊔ Submodule.span (ZMod 2) {g} = Ug ⊔ Submodule.span (ZMod 2) {f} := by
            dsimp only [Uf, Ug]
            rw [sup_assoc, sup_comm (Submodule.span (ZMod 2) {f}), ← sup_assoc]
          right; right
          refine ⟨.consistent (Uf ⊔ Submodule.span (ZMod 2) {g})
            ((consistent_sup_singleton_iff hUf g).mpr hg1Uf), .eq hD hD_at_Uf, ?_⟩
          have hstep2 := UPStep.eq (hU := hUg) hC hC_at_Ug
          have hst : (UPState.consistent (Ug ⊔ Submodule.span (ZMod 2) {f})
              ((consistent_sup_singleton_iff hUg f).mpr hf1Ug)) =
              UPState.consistent (Uf ⊔ Submodule.span (ZMod 2) {g})
                ((consistent_sup_singleton_iff hUf g).mpr hg1Uf) := by
            congr 1; exact hfg_eq.symm
          rwa [hst] at hstep2

/-- Strip lemma: one step vs. a multi-step derivation closes in `UPReach`. -/
private theorem upReach_strip {Δ : XNF V} {s s₁ s₂ : UPState V}
    (h₁ : UPStep Δ s s₁) (h₂ : UPReach Δ s s₂) :
    ∃ t, UPReach Δ s₁ t ∧ Relation.ReflGen (UPStep Δ) s₂ t := by
  induction h₂ generalizing s₁ with
  | refl => exact ⟨s₁, .refl, .single h₁⟩
  | tail hreach hstep ih =>
    rcases ih h₁ with ⟨t₁, ht₁, hmid⟩
    cases hmid with
    | refl => exact ⟨_, .tail ht₁ hstep, .refl⟩
    | single hmid_step =>
      rcases upStep_semi_diamond hmid_step hstep with h | h | ⟨t₂, h1, h2⟩
      · cases h with
        | refl => exact ⟨_, ht₁, .refl⟩
        | single hst => exact ⟨_, .tail ht₁ hst, .refl⟩
      · exact ⟨t₁, ht₁, h⟩
      · exact ⟨t₂, .tail ht₁ h1, .single h2⟩

/-- Full Church–Rosser confluence of unit propagation on `Δ`. -/
theorem upReach_confluent {Δ : XNF V} {s s₁ s₂ : UPState V}
    (h₁ : UPReach Δ s s₁) (h₂ : UPReach Δ s s₂) :
    ∃ t, UPReach Δ s₁ t ∧ UPReach Δ s₂ t := by
  induction h₁ generalizing s₂ with
  | refl => exact ⟨s₂, h₂, .refl⟩
  | tail _ hstep ih =>
    rcases ih h₂ with ⟨t₁, h1, h2⟩
    rcases upReach_strip hstep h1 with ⟨t₂, ht2, hstep2⟩
    exact ⟨t₂, ht2, .trans h2 hstep2.to_reflTransGen⟩

/-- **Unique fixpoint of unit propagation**: Any two unit-propagation fixed
points reachable from the same starting state `s` are equal (either both are inconsistent `.bot`,
or they have the exact same subspace). -/
theorem prop_up_unique_fixpoint {Δ : XNF V} {s s₁ s₂ : UPState V}
    (h₁ : UPReach Δ s s₁) (h₂ : UPReach Δ s s₂)
    (hf₁ : UPFixpoint Δ s₁) (hf₂ : UPFixpoint Δ s₂) : s₁ = s₂ := by
  rcases upReach_confluent h₁ h₂ with ⟨t, ht₁, ht₂⟩
  have eq1 : s₁ = t := by
    cases ht₁ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact (hf₁ _ hstep).elim
  have eq2 : s₂ = t := by
    cases ht₂ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact (hf₂ _ hstep).elim
  exact eq1.trans eq2.symm

/-- Measure strictly decreasing along every `UPStep`: `0` for `.bot`, `(|V| + 1) - finrank U` for
`.consistent U`. -/
private noncomputable def upMeasure : UPState V → ℕ
  | .bot => 0
  | .consistent U _ => Fintype.card V + 1 - Module.finrank (ZMod 2) U

private theorem upMeasure_lt_of_step {Δ : XNF V} {s₁ s₂ : UPState V} (h : UPStep Δ s₁ s₂) :
    upMeasure s₂ < upMeasure s₁ := by
  cases h with
  | @bot U hU C _ _ =>
    have hle := finrank_le_card_of_consistent hU
    dsimp only [upMeasure]
    omega
  | @eq U hU C f _ heq =>
    have hle := finrank_le_card_of_consistent hU
    have hinc := finrank_sup_singleton_eq_add_one heq.notMem
    dsimp only [upMeasure]
    rw [hinc]
    omega

/-- **Termination of unit propagation**: every starting state reaches a
fixed point of unit propagation on `Δ`. -/
theorem up_terminates (Δ : XNF V) (s : UPState V) :
    ∃ s', UPReach Δ s s' ∧ UPFixpoint Δ s' := by
  suffices h : ∀ m (s : UPState V), upMeasure s ≤ m → ∃ s', UPReach Δ s s' ∧ UPFixpoint Δ s' from
    h (upMeasure s) s le_rfl
  intro m
  induction m with
  | zero =>
    intro s hs
    refine ⟨s, UPReach.refl, fun s' hstep ↦ ?_⟩
    have hlt := upMeasure_lt_of_step hstep
    omega
  | succ m ih =>
    intro s hs
    by_cases hfix : UPFixpoint Δ s
    · exact ⟨s, UPReach.refl, hfix⟩
    · unfold UPFixpoint at hfix
      push Not at hfix
      rcases hfix with ⟨s₁, hstep⟩
      have hlt := upMeasure_lt_of_step hstep
      rcases ih s₁ (by omega) with ⟨s', hreach, hs'⟩
      exact ⟨s', .head hstep hreach, hs'⟩

/-- Soundness of iterated unit propagation: every assignment satisfying `Δ` and `U` also satisfies
every consistent reachable state, and `.bot` is unreachable from a satisfiable `(Δ, U)`. -/
theorem UPReach.sound {Δ : XNF V} {s₁ s₂ : UPState V} (h : UPReach Δ s₁ s₂)
    {x : V → ZMod 2} (hxΔ : XNF.Satisfies x Δ) :
    (∀ U hU, s₁ = .consistent U hU → (∀ u ∈ U, u.eval x) →
      match s₂ with
      | .bot => False
      | .consistent U' _ => ∀ u ∈ U', u.eval x) := by
  induction h with
  | refl =>
    intro U hU heq hxU
    subst heq
    exact hxU
  | tail _ hstep ih =>
    intro U hU heq hxU
    have hmid := ih U hU heq hxU
    cases hstep with
    | @bot U₀ hU₀ C hC hbot =>
      exact (prop_semantic_bot hU₀ C).mp hbot x hmid ((XNF.satisfies_iff x Δ).mp hxΔ C hC)
    | @eq U₀ hU₀ C f hC hprop =>
      intro u hu
      rcases mem_sup_span_singleton_iff.mp hu with huU | hufU
      · exact hmid u huU
      · have h1 := hmid _ hufU
        have h2 := hprop.sound hmid ((XNF.satisfies_iff x Δ).mp hxΔ C hC)
        simpa using AffineEq.eval_add_of_eval h1 h2

/-- Monotonicity of `UPReachEq` with respect to adding clauses (`Δ₁ ⊆ Δ₂`). -/
theorem UPReachEq.mono_clauses {Δ₁ Δ₂ : XNF V} {k : ℕ} {s₁ s₂ : UPState V}
    (h : UPReachEq Δ₁ k s₁ s₂) (hsub : Δ₁ ⊆ Δ₂) : UPReachEq Δ₂ k s₁ s₂ := by
  induction h with
  | refl s => exact .refl s
  | eqStep hC heq _ ih => exact .eqStep (hsub hC) heq ih
  | botStep hC hbot => exact .botStep (hsub hC) hbot

/-- Monotonicity of `UPReach` with respect to adding clauses (`Δ₁ ⊆ Δ₂`). -/
theorem UPReach.mono_clauses {Δ₁ Δ₂ : XNF V} {s₁ s₂ : UPState V}
    (h : UPReach Δ₁ s₁ s₂) (hsub : Δ₁ ⊆ Δ₂) : UPReach Δ₂ s₁ s₂ := by
  rcases h.exists_upReachEq with ⟨k, hk⟩
  exact (hk.mono_clauses hsub).toUPReach

private theorem UPReachEq.mono_subspace_aux {Δ : XNF V} {k : ℕ} {s₁ s : UPState V}
    (h : UPReachEq Δ k s₁ s) :
    ∀ {U₁ U₂ : Submodule (ZMod 2) (AffineEq V)} {hU₁ : AffineEq.eqFalse ∉ U₁}
      {hU₂ : AffineEq.eqFalse ∉ U₂},
      s₁ = .consistent U₁ hU₁ → U₁ ≤ U₂ →
      (match s with
      | .bot => ∃ k' ≤ k, UPReachEq Δ k' (.consistent U₂ hU₂) .bot
      | .consistent W _ =>
        (∃ k' ≤ k, UPReachEq Δ k' (.consistent U₂ hU₂) .bot) ∨
        ∃ (W' : Submodule (ZMod 2) (AffineEq V)) (hW' : AffineEq.eqFalse ∉ W') (k' : ℕ),
          k' ≤ k ∧ W ≤ W' ∧ UPReachEq Δ k' (.consistent U₂ hU₂) (.consistent W' hW')) := by
  induction h with
  | refl s₀ =>
    intro U₁ U₂ hU₁ hU₂ hs₁ hle
    subst hs₁
    right
    exact ⟨U₂, hU₂, 0, le_rfl, hle, .refl _⟩
  | botStep hC hbot =>
    intro U₁ U₂ hU₁ hU₂ hs₁ hle
    cases hs₁
    exact ⟨0, le_rfl, .botStep hC (le_trans hbot hle)⟩
  | @eqStep k₀ U₁' hU₁' C f s_end hC hprop hrest ih =>
    intro U₁ U₂ hU₁ hU₂ hs₁ hle
    cases hs₁
    by_cases hfU₂ : f ∈ U₂
    · have hle' : U₁' ⊔ Submodule.span (ZMod 2) {f} ≤ U₂ :=
        sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hfU₂)
      have hih := ih (hU₂ := hU₂) rfl hle'
      cases s_end with
      | bot =>
        rcases hih with ⟨k', hk', hbot'⟩
        exact ⟨k', Nat.le_succ_of_le hk', hbot'⟩
      | consistent W _ =>
        rcases hih with ⟨k', hk', hbot'⟩ | ⟨W', hW', k', hk', hWW', hreach'⟩
        · exact Or.inl ⟨k', Nat.le_succ_of_le hk', hbot'⟩
        · exact Or.inr ⟨W', hW', k', Nat.le_succ_of_le hk', hWW', hreach'⟩
    · by_cases hf1U₂ : f + AffineEq.eqFalse ∈ U₂
      · have hbot₂ : UnitPropBot U₂ C :=
          le_trans hprop.le_sup
            (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hf1U₂))
        cases s_end with
        | bot => exact ⟨0, Nat.zero_le _, .botStep hC hbot₂⟩
        | consistent W _ => exact Or.inl ⟨0, Nat.zero_le _, .botStep hC hbot₂⟩
      · by_cases hCbot₂ : C.linneg ≤ U₂
        · cases s_end with
          | bot => exact ⟨0, Nat.zero_le _, .botStep hC hCbot₂⟩
          | consistent W _ => exact Or.inl ⟨0, Nat.zero_le _, .botStep hC hCbot₂⟩
        · have hprop₂ : UnitPropEq U₂ C f :=
            ⟨hCbot₂, le_trans hprop.le_sup (sup_le_sup_right hle _), hfU₂, hf1U₂⟩
          have hih := ih (hU₂ := (consistent_sup_singleton_iff hU₂ f).mpr hf1U₂)
            rfl (sup_le_sup_right hle _)
          cases s_end with
          | bot =>
            rcases hih with ⟨k', hk', hbot'⟩
            exact ⟨k' + 1, Nat.add_le_add_right hk' 1, .eqStep hC hprop₂ hbot'⟩
          | consistent W _ =>
            rcases hih with ⟨k', hk', hbot'⟩ | ⟨W', hW', k', hk', hWW', hreach'⟩
            · exact Or.inl ⟨k' + 1, Nat.add_le_add_right hk' 1, .eqStep hC hprop₂ hbot'⟩
            · exact Or.inr ⟨W', hW', k' + 1, Nat.add_le_add_right hk' 1, hWW',
                .eqStep hC hprop₂ hreach'⟩

/-- Monotonicity of `UPReachEq` under enlarging the starting subspace: if `U₁ ≤ U₂` and `U₁`
reaches `s` in `k` equation steps, then `U₂` reaches either `.bot` or a consistent extension of `s`
in `≤ k` equation steps. -/
theorem UPReachEq.mono_subspace {Δ : XNF V} {k : ℕ} {U₁ U₂ : Submodule (ZMod 2) (AffineEq V)}
    {hU₁ : AffineEq.eqFalse ∉ U₁} {hU₂ : AffineEq.eqFalse ∉ U₂} {s : UPState V}
    (h : UPReachEq Δ k (.consistent U₁ hU₁) s) (hle : U₁ ≤ U₂) :
    match s with
    | .bot => ∃ k' ≤ k, UPReachEq Δ k' (.consistent U₂ hU₂) .bot
    | .consistent W _ =>
      (∃ k' ≤ k, UPReachEq Δ k' (.consistent U₂ hU₂) .bot) ∨
      ∃ (W' : Submodule (ZMod 2) (AffineEq V)) (hW' : AffineEq.eqFalse ∉ W') (k' : ℕ),
        k' ≤ k ∧ W ≤ W' ∧ UPReachEq Δ k' (.consistent U₂ hU₂) (.consistent W' hW') := by
  have hres := h.mono_subspace_aux (hU₂ := hU₂) rfl hle
  cases s with
  | bot => exact hres
  | consistent W _ => exact hres

/-- Monotonicity of reaching `.bot` under clause strengthening: if every clause `C ∈ Δ₁` is
strengthened by some `C' ∈ Δ₂` (`C'.linneg ≤ C.linneg`), then any `k`-step contradiction from
`Δ₁` transfers to a `≤ k`-step contradiction from `Δ₂`. -/
theorem UPReachEq.mono_strengthen {Δ₁ Δ₂ : XNF V} {k : ℕ}
    {U : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U}
    (h : UPReachEq Δ₁ k (.consistent U hU) .bot)
    (hstr : ∀ C ∈ Δ₁, ∃ C' ∈ Δ₂, C'.linneg ≤ C.linneg) :
    ∃ k' ≤ k, UPReachEq Δ₂ k' (.consistent U hU) .bot := by
  generalize hs₁ : UPState.consistent U hU = s₁ at h
  generalize hs₂ : (UPState.bot : UPState V) = s₂ at h
  induction h generalizing U hU with
  | refl => cases hs₁.trans hs₂.symm
  | botStep hC hbot =>
    cases hs₁
    rcases hstr _ hC with ⟨C', hC'm, hC'le⟩
    exact ⟨0, le_rfl, .botStep hC'm (le_trans hC'le hbot)⟩
  | @eqStep k₀ U₀ hU₀ C f s_end hC hprop hrest ih =>
    cases hs₁
    subst hs₂
    rcases hstr C hC with ⟨C', hC'm, hC'le⟩
    by_cases hC'bot : C'.linneg ≤ U₀
    · exact ⟨0, Nat.zero_le _, .botStep hC'm hC'bot⟩
    · have hprop' : UnitPropEq U₀ C' f :=
        ⟨hC'bot, le_trans hC'le hprop.le_sup, hprop.notMem, hprop.add_eqFalse_notMem⟩
      rcases ih rfl rfl with ⟨k', hk', hbot'⟩
      exact ⟨k' + 1, Nat.add_le_add_right hk' 1, .eqStep hC'm hprop' hbot'⟩

end IteratedUP

end CslibFrontier.Logics.Propositional.ResParity
