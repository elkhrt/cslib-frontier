/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting

import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Alternative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes

/-!
# Exact Logarithmic-Space Counting (`GapL` and `C=L`)

This module defines the logarithmic-space gap class `GapL` (differences of two `#L` functions
taking values in `ℤ`) and the exact-counting decision class `C=L` (`CeqL`, languages defined by
vanishing of a `GapL` function) on top of `Cslib.Complexity.SharpL` and native multi-tape
counting Turing machines `Turing.MultiTapeCTM`.

It also proves basic closure properties:
- `sharpL_zero` and `sharpL_add`: `#L` contains `0` and is closed under addition;
- `gapL_of_sharpL`, `gapL_sub_of_sharpL`, `gapL_neg`, `gapL_add`, `gapL_sub`: `GapL` forms an
  additive subgroup of `α → ℤ` containing `#L`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Turing Turing.MultiTapeCTM

/-- `GapL` consists of integer-valued functions `h : α → ℤ` expressible as `f - g` for two
functions `f, g ∈ SharpL enc`. -/
@[expose] def GapL {α : Type} (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {h | ∃ f ∈ SharpL enc, ∃ g ∈ SharpL enc, ∀ a, h a = (f a : ℤ) - (g a : ℤ)}

/-- `C=L` (`CeqL`) consists of languages `{a | h a = 0}` for some `h ∈ GapL enc`. -/
@[expose] def CeqL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ h ∈ GapL enc, ∀ a, a ∈ A ↔ h a = 0}

private def zeroCTM : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ :=
    [MultiTapeMachine.Action.emptyOracleEquiv.symm
      { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }]

private theorem zeroCTM_countsInLogSpace {α : Type} (enc : α ↪ List Bool) :
    zeroCTM.CountsInLogSpace enc (fun _ => 0) := by
  refine ⟨0, fun a => ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, 1, ?_, ?_⟩⟩
  · refine HaltsWithin.step (by simp [zeroCTM, MultiTapeCTM.actions, Cfg.init]) fun idx => ?_
    refine HaltsWithin.halt ?_
    have hi : idx.val = 0 := by
      have hlt : idx.val < (zeroCTM.actions (Cfg.init zeroCTM.initial (enc a))).length := idx.isLt
      simp [zeroCTM, MultiTapeCTM.actions, Cfg.init] at hlt
      omega
    have hidx : idx = ⟨0, by omega⟩ := Fin.ext hi
    rw [hidx]
    simp [zeroCTM, MultiTapeCTM.actions, Cfg.init, Turing.Action.apply, Cfg.Halted]
  · rw [acceptCount, ← countP_runList]
    have hact : zeroCTM.actions (Cfg.init zeroCTM.initial (enc a)) =
        [{ inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }] := by
      simp [zeroCTM, MultiTapeCTM.actions, Cfg.init]
    rw [runList_succ _ _ 0 () rfl, hact]
    simp [Turing.Action.apply, Cfg.init]

/-- The constant zero function belongs to `#L`. -/
theorem sharpL_zero {α : Type} (enc : α ↪ List Bool) :
    (fun _ : α => (0 : ℕ)) ∈ SharpL enc :=
  ⟨0, Unit, inferInstance, zeroCTM, zeroCTM_countsInLogSpace enc⟩

private def makeNonblocking {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) :
    MultiTapeCTM k Bool State where
  initial := M.initial
  tr q sym work ans :=
    match M.tr q sym work ans with
    | [] =>
      [MultiTapeMachine.Action.emptyOracleEquiv.symm
        { inputTape := 0, workTapes := fun _ => (none, 0), output := some false, state := none }]
    | l => l

private theorem makeNonblocking_nonblocking {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) : (makeNonblocking M).Nonblocking := by
  intro q sym work
  simp only [makeNonblocking]
  cases h : M.tr q sym work Empty.elim <;> simp

private theorem actions_makeNonblocking_of_ne_nil {k : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) {cfg : Cfg k Bool State input}
    (h : M.actions cfg ≠ []) :
    (makeNonblocking M).actions cfg = M.actions cfg := by
  cases hs : cfg.state with
  | none => simp [MultiTapeCTM.actions, hs] at h
  | some q =>
    simp only [MultiTapeCTM.actions, hs] at h ⊢
    simp only [makeNonblocking]
    cases htr : M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim with
    | nil => simp [htr] at h
    | cons a l => simp

private theorem haltsWithin_makeNonblocking {k : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) {t : ℕ} {cfg : Cfg k Bool State input}
    (h : M.HaltsWithin t cfg) :
    (makeNonblocking M).HaltsWithin t cfg ∧
      (makeNonblocking M).runList t cfg = M.runList t cfg := by
  induction h with
  | @halt fuel cfg hh =>
    exact ⟨HaltsWithin.halt hh, by rw [runList_halted _ hh, runList_halted _ hh]⟩
  | @step fuel cfg hne next ih =>
    have hact : (makeNonblocking M).actions cfg = M.actions cfg :=
      actions_makeNonblocking_of_ne_nil M hne
    have hrun : ∃ q, cfg.state = some q := by
      cases hs : cfg.state with
      | none => simp [MultiTapeCTM.actions, hs] at hne
      | some q => exact ⟨q, rfl⟩
    obtain ⟨q, hq⟩ := hrun
    refine ⟨HaltsWithin.step (hact ▸ hne) fun idx => ?_, ?_⟩
    · have hidx : idx.val < (M.actions cfg).length := hact ▸ idx.isLt
      have heq : ((makeNonblocking M).actions cfg)[idx] = (M.actions cfg)[idx.val]'hidx := by
        simp [hact]
      rw [heq]
      exact (ih ⟨idx.val, hidx⟩).1
    · rw [runList_succ _ cfg fuel q hq, runList_succ _ cfg fuel q hq, hact]
      refine List.flatMap_congr fun act hact_mem => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hact_mem
      exact (ih ⟨i, hi⟩).2

private theorem runsInSpace_makeNonblocking {k : ℕ} {State : Type} {input : List Bool} {s t : ℕ}
    (M : MultiTapeCTM k Bool State) (hs : M.toNTM.RunsInSpace input s)
    (ht : M.HaltsWithin t (Cfg.init M.initial input)) :
    (makeNonblocking M).toNTM.RunsInSpace input s := by
  intro ⟨p, hp⟩
  have hvalid : ∀ (i : Fin (p.length + 1)),
      (∃ t', M.HaltsWithin t' (p i)) ∧
      (∀ (j : Fin p.length), j.val < i.val → M.toNTM.Step (p j.castSucc) (p j.succ)) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      refine ⟨⟨t, ?_⟩, fun j hj => by simp only [Fin.val_zero] at hj; omega⟩
      have h0 : p 0 = Cfg.init M.initial input := hp
      rw [h0]
      exact ht
    | succ i ih =>
      obtain ⟨⟨t', ht'⟩, hprev⟩ := ih
      have hstep_nb : (makeNonblocking M).toNTM.Step (p i.castSucc) (p i.succ) := p.step i
      have hstep_orig : M.toNTM.Step (p i.castSucc) (p i.succ) := by
        by_cases hh : (p i.castSucc).Halted
        · simp only [MultiTapeNTM.Step, Cfg.Halted] at hstep_nb hh ⊢
          rw [hh] at hstep_nb ⊢
          exact hstep_nb
        · have hne : M.actions (p i.castSucc) ≠ [] := by
            cases ht' with
            | halt h => exact absurd h hh
            | step hne _ => exact hne
          have hact := actions_makeNonblocking_of_ne_nil M hne
          obtain ⟨idx, hidx⟩ := ((makeNonblocking M).step_toNTM_iff hh).mp hstep_nb
          have hidx' : M.step? (p i.castSucc) idx = some (p i.succ) := by
            simpa [MultiTapeCTM.step?, hact] using hidx
          exact (M.step_toNTM_iff hh).mpr ⟨idx, hidx'⟩
      have ht_next : ∃ t'', M.HaltsWithin t'' (p i.succ) := by
        by_cases hh : (p i.castSucc).Halted
        · simp only [MultiTapeNTM.Step, Cfg.Halted] at hstep_orig hh
          rw [hh] at hstep_orig
          exact ⟨0, HaltsWithin.halt (by simp [Cfg.Halted, hstep_orig, hh])⟩
        · cases ht' with
          | halt h => exact absurd h hh
          | @step fuel _ _ hnext =>
            obtain ⟨idx, hidx⟩ := (M.step_toNTM_iff hh).mp hstep_orig
            obtain ⟨hlt, hnext_eq⟩ := (M.step?_eq_some_iff _ _ _).mp hidx
            exact ⟨fuel, hnext_eq ▸ hnext ⟨idx, hlt⟩⟩
      refine ⟨ht_next, fun j hj => ?_⟩
      by_cases hjeq : j = i
      · subst hjeq; exact hstep_orig
      · refine hprev j ?_
        simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢
        have hne : j.val ≠ i.val := fun h => hjeq (Fin.ext h)
        omega
  let q : M.toNTM.ComputationPath input :=
    ⟨{ length := p.length
       toFun := p.toFun
       step := fun j => (hvalid (Fin.last p.length)).2 j j.isLt }, hp⟩
  exact hs q

private theorem runsInSpace_extendTapes {k k' : ℕ} {State : Type} {input : List Bool} {s : ℕ}
    (M : MultiTapeCTM k Bool State) (e : Fin k ↪ Fin k')
    (hs : M.toNTM.RunsInSpace input s) :
    (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Bool State)).RunsInSpace input
      (s + k') := by
  intro ⟨p, hp⟩
  let proj (c : Cfg k' Bool State input) : Cfg k Bool State input :=
    { state := c.state
      inputPos := c.inputPos
      workTapes := fun i => c.workTapes (e i)
      workTapePos := fun i => c.workTapePos (e i)
      output := c.output }
  have hproj_step : ∀ {c d : Cfg k' Bool State input},
      (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Bool State)).Step c d →
        M.toNTM.Step (proj c) (proj d) := by
    intro c d hstep
    cases hst : c.state with
    | none =>
      simp only [MultiTapeNTM.Step, hst] at hstep
      simp only [MultiTapeNTM.Step, proj, hst]
      rw [hstep, hst]
    | some q =>
      simp only [MultiTapeNTM.Step, hst] at hstep
      simp only [MultiTapeNTM.Step, proj, hst]
      rcases hstep with ⟨act, hact, rfl⟩
      simp only [MultiTapeCTM.toNTM, MultiTapeMachine.extendTapes] at hact
      change _ ∈ List.map _ _ at hact
      rw [List.mem_map] at hact
      obtain ⟨act₀, hact₀, hact_eq⟩ := hact
      refine ⟨MultiTapeMachine.Action.emptyOracleEquiv act₀, by
        simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]
        exact hact₀, ?_⟩
      have hact' : act =
          MultiTapeMachine.Action.emptyOracleEquiv (act₀.extendTapes e) := by
        have := congrArg MultiTapeMachine.Action.emptyOracleEquiv hact_eq
        simpa using this.symm
      subst hact'
      cases act₀ with
      | step a₀ _ _ =>
        simp [Turing.Action.apply, MultiTapeMachine.Action.emptyOracleEquiv,
          MultiTapeMachine.Action.extendTapes, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
      | query o _ => exact Empty.elim o
  have hproj_unmoved : ∀ (i : Fin (p.length + 1)) (l : Fin k'),
      l ∉ Set.range e → (p i).workTapePos l = 0 := by
    intro i l hl
    induction i using Fin.induction with
    | zero =>
      have h0 : p 0 =
          (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Bool State)).initCfg input := hp
      rw [h0]; rfl
    | succ i ih =>
      have hstep := p.step i
      change (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Bool State)).Step _ _ at hstep
      cases hst : (p i.castSucc).state with
      | none =>
        simp only [MultiTapeNTM.Step, hst] at hstep
        rw [hstep]; exact ih
      | some q =>
        simp only [MultiTapeNTM.Step, hst] at hstep
        rcases hstep with ⟨act, hact, hnext⟩
        simp only [MultiTapeCTM.toNTM, MultiTapeMachine.extendTapes] at hact
        change _ ∈ List.map _ _ at hact
        rw [List.mem_map] at hact
        obtain ⟨act₀, _, hact_eq⟩ := hact
        have hact' : act =
            MultiTapeMachine.Action.emptyOracleEquiv (act₀.extendTapes e) := by
          have := congrArg MultiTapeMachine.Action.emptyOracleEquiv hact_eq
          simpa using this.symm
        subst hact'
        rw [hnext]
        cases act₀ with
        | step a₀ _ _ =>
          simp only [Turing.Action.apply, MultiTapeMachine.Action.emptyOracleEquiv,
            MultiTapeMachine.Action.extendTapes, MultiTapeMachine.extendAction,
            Equiv.coe_fn_mk, MultiTapeTM.partialInv_eq_none e hl]
          simpa using ih
        | query o _ => exact Empty.elim o
  let q : M.toNTM.ComputationPath input :=
    ⟨{ length := p.length
       toFun := fun i => proj (p i)
       step := fun j => hproj_step (p.step j) }, by
      change proj (p 0) = M.toNTM.initCfg input
      have h0 : p 0 =
          (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Bool State)).initCfg input := hp
      rw [h0]; rfl⟩
  have hq : q.space ≤ s := hs q
  have hle : MultiTapeNTM.RunPath.space p ≤ q.space + k' := by
    change (∑ l : Fin k', (MultiTapeNTM.RunPath.visitedByTapeHead p l).card) ≤
      (∑ j : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath j).card) + k'
    rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun j _ => le_of_eq (congrArg Finset.card ?_)
      ext pos
      simp [MultiTapeNTM.RunPath.visitedByTapeHead, q, proj]
    · calc ∑ l ∈ (Finset.univ.map e)ᶜ, (MultiTapeNTM.RunPath.visitedByTapeHead p l).card
          ≤ ∑ l ∈ (Finset.univ.map e)ᶜ, 1 := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hl' : l ∉ Set.range e := by simpa using hl
            have hsub : MultiTapeNTM.RunPath.visitedByTapeHead p l ⊆ {0} := by
              intro pos hpos
              simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image,
                Finset.mem_univ, true_and] at hpos
              obtain ⟨i, rfl⟩ := hpos
              simp [hproj_unmoved i l hl']
            exact (Finset.card_le_card hsub).trans (by simp)
        _ ≤ k' := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
            exact (Finset.card_le_univ _).trans (by simp)
  exact hle.trans (Nat.add_le_add_right hq k')

private theorem runsInSpace_alternative {k : ℕ} {State₀ State₁ : Type} {input : List Bool}
    {s₀ s₁ : ℕ} (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁)
    (h₀ : M₀.toNTM.RunsInSpace input s₀) (h₁ : M₁.toNTM.RunsInSpace input s₁) :
    (alternative M₀ M₁).toNTM.RunsInSpace input (max s₀ s₁) := by
  intro ⟨p, hp⟩
  have hp0 : p 0 = (alternative M₀ M₁).toNTM.initCfg input := hp
  by_cases hlen : p.length = 0
  · have hsp : MultiTapeNTM.RunPath.space p = k := by
      change (∑ l : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p l).card) = k
      have hcard : ∀ l : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p l).card = 1 := by
        intro l
        have hsub : MultiTapeNTM.RunPath.visitedByTapeHead p l = {0} := by
          ext pos
          simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            have hi : i = 0 := Fin.ext (by omega)
            rw [hi, hp0]; rfl
          · rintro rfl
            exact ⟨0, by rw [hp0]; rfl⟩
        rw [hsub]; simp
      simp [hcard]
    have hk : k ≤ s₀ := h₀.numTapes_le
    change MultiTapeNTM.RunPath.space p ≤ max s₀ s₁
    rw [hsp]
    exact hk.trans (le_max_left _ _)
  · have hstep0 : (alternative M₀ M₁).toNTM.Step (p 0) (p ⟨1, by omega⟩) :=
      p.step ⟨0, by omega⟩
    rw [hp0] at hstep0
    simp only [MultiTapeNTM.Step, MultiTapeCTM.initCfg_toNTM, MultiTapeMachine.initialConfig,
      Cfg.init, alternative] at hstep0
    rcases hstep0 with ⟨act, hact, h1⟩
    simp only [MultiTapeCTM.toNTM, List.mem_map] at hact
    obtain ⟨act', hact', hact_eq⟩ := hact
    have hact'' : act = act' := by
      have := congrArg MultiTapeMachine.Action.emptyOracleEquiv hact_eq
      simpa using this.symm
    subst hact''
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hact'
    rcases hact' with rfl | rfl
    · let unwrapL : Option (State₀ ⊕ State₁) → Option State₀
        | some (.inl s) => some s
        | _ => none
      let projL (c : Cfg k Bool (Option (State₀ ⊕ State₁)) input) : Cfg k Bool State₀ input :=
        { c with state := c.state.bind unwrapL }
      have htail : ∀ (n : ℕ) (hn : n < p.length),
          (∃ s : State₀, (p ⟨n + 1, by omega⟩).state = some (some (.inl s))) ∨
            (p ⟨n + 1, by omega⟩).state = none := by
        intro n
        induction n with
        | zero =>
          intro _
          left; refine ⟨M₀.initial, ?_⟩; rw [h1]; rfl
        | succ n ih =>
          intro hn
          let idx : Fin p.length := ⟨n + 1, by omega⟩
          have hst := p.step idx
          change (alternative M₀ M₁).toNTM.Step _ _ at hst
          cases hs' : (p idx.castSucc).state with
          | none =>
            simp only [MultiTapeNTM.Step, hs'] at hst
            right; exact (congrArg Cfg.state hst).trans hs'
          | some q' =>
            simp only [MultiTapeNTM.Step, hs'] at hst
            rcases hst with ⟨a', ha', hnext⟩
            rcases ih (by omega) with ⟨s, hs⟩ | hnone
            · have hq'' : q' = some (.inl s) := Option.some.inj (hs'.symm.trans hs)
              subst hq''
              simp only [MultiTapeCTM.toNTM, alternative, List.mem_map] at ha'
              obtain ⟨a₀, _, ha_eq⟩ := ha'
              have ha'' : a' = Alternative.mapAction (some ∘ Sum.inl)
                  (MultiTapeMachine.Action.emptyOracleEquiv a₀) := by
                have := congrArg MultiTapeMachine.Action.emptyOracleEquiv ha_eq
                simpa using this.symm
              subst ha''
              change (∃ s : State₀, (p idx.succ).state = some (some (.inl s))) ∨
                (p idx.succ).state = none
              rw [hnext]
              cases hst0 : (MultiTapeMachine.Action.emptyOracleEquiv a₀).state with
              | none => right; simp [Turing.Action.apply, Alternative.mapAction, hst0]
              | some s' =>
                left; exact ⟨s', by simp [Turing.Action.apply, Alternative.mapAction, hst0]⟩
            · have hs0 : (p ⟨n + 1, by omega⟩).state = some q' := hs'
              rw [hs0] at hnone; cases hnone
      have hstepL : ∀ (j : Fin (p.length - 1)),
          M₀.toNTM.Step (projL (p ⟨j.val + 1, by omega⟩))
            (projL (p ⟨j.val + 2, by omega⟩)) := by
        intro j
        let idx : Fin p.length := ⟨j.val + 1, by omega⟩
        have hst := p.step idx
        change (alternative M₀ M₁).toNTM.Step _ _ at hst
        cases hs' : (p idx.castSucc).state with
        | none =>
          simp only [MultiTapeNTM.Step, hs'] at hst
          have hs0 : (p ⟨j.val + 1, by omega⟩).state = none := hs'
          have hst' : p ⟨j.val + 2, by omega⟩ = p ⟨j.val + 1, by omega⟩ := hst
          simp only [MultiTapeNTM.Step, projL, hs0, Option.bind_none, hst']
        | some q' =>
          simp only [MultiTapeNTM.Step, hs'] at hst
          rcases hst with ⟨a', ha', hnext⟩
          rcases htail j.val (by omega) with ⟨s, hs⟩ | hnone
          · have hq'' : q' = some (.inl s) := Option.some.inj (hs'.symm.trans hs)
            subst hq''
            simp only [MultiTapeCTM.toNTM, alternative, List.mem_map] at ha'
            obtain ⟨a₀, ha₀, ha_eq⟩ := ha'
            have ha'' : a' = Alternative.mapAction (some ∘ Sum.inl)
                (MultiTapeMachine.Action.emptyOracleEquiv a₀) := by
              have := congrArg MultiTapeMachine.Action.emptyOracleEquiv ha_eq
              simpa using this.symm
            subst ha''
            simp only [MultiTapeNTM.Step, projL, hs, Option.bind_some, unwrapL]
            refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a₀, by
              simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]
              exact ha₀, ?_⟩
            change { (p idx.succ) with state := (p idx.succ).state.bind unwrapL } = _
            rw [hnext]
            cases hst0 : (MultiTapeMachine.Action.emptyOracleEquiv a₀).state <;>
              simp [idx, Turing.Action.apply, Alternative.mapAction, unwrapL, hst0]
          · have hs0 : (p ⟨j.val + 1, by omega⟩).state = some q' := hs'
            rw [hs0] at hnone; cases hnone
      let q₀ : M₀.toNTM.ComputationPath input :=
        ⟨{ length := p.length - 1
           toFun := fun i => projL (p ⟨i.val + 1, by omega⟩)
           step := hstepL }, by
          change projL (p ⟨1, by omega⟩) = M₀.toNTM.initCfg input
          rw [h1]; rfl⟩
      have hq₀_len : q₀.toRunPath.length = p.length - 1 := rfl
      have hsp_eq : MultiTapeNTM.RunPath.space p = q₀.space := by
        change (∑ l : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p l).card) =
          ∑ l : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead q₀.toRunPath l).card
        refine Finset.sum_congr rfl fun l _ => congrArg Finset.card ?_
        ext pos
        simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨i, rfl⟩
          cases i using Fin.cases with
          | zero =>
            refine ⟨0, ?_⟩
            change (projL (p ⟨1, by omega⟩)).workTapePos l = (p 0).workTapePos l
            rw [hp0, h1]; rfl
          | succ i =>
            exact ⟨⟨i.val, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
      change MultiTapeNTM.RunPath.space p ≤ max s₀ s₁
      exact (hsp_eq ▸ h₀ q₀).trans (le_max_left _ _)
    · let unwrapR : Option (State₀ ⊕ State₁) → Option State₁
        | some (.inr s) => some s
        | _ => none
      let projR (c : Cfg k Bool (Option (State₀ ⊕ State₁)) input) : Cfg k Bool State₁ input :=
        { c with state := c.state.bind unwrapR }
      have htail : ∀ (n : ℕ) (hn : n < p.length),
          (∃ s : State₁, (p ⟨n + 1, by omega⟩).state = some (some (.inr s))) ∨
            (p ⟨n + 1, by omega⟩).state = none := by
        intro n
        induction n with
        | zero =>
          intro _
          left; refine ⟨M₁.initial, ?_⟩; rw [h1]; rfl
        | succ n ih =>
          intro hn
          let idx : Fin p.length := ⟨n + 1, by omega⟩
          have hst := p.step idx
          change (alternative M₀ M₁).toNTM.Step _ _ at hst
          cases hs' : (p idx.castSucc).state with
          | none =>
            simp only [MultiTapeNTM.Step, hs'] at hst
            right; exact (congrArg Cfg.state hst).trans hs'
          | some q' =>
            simp only [MultiTapeNTM.Step, hs'] at hst
            rcases hst with ⟨a', ha', hnext⟩
            rcases ih (by omega) with ⟨s, hs⟩ | hnone
            · have hq'' : q' = some (.inr s) := Option.some.inj (hs'.symm.trans hs)
              subst hq''
              simp only [MultiTapeCTM.toNTM, alternative, List.mem_map] at ha'
              obtain ⟨a₁, _, ha_eq⟩ := ha'
              have ha'' : a' = Alternative.mapAction (some ∘ Sum.inr)
                  (MultiTapeMachine.Action.emptyOracleEquiv a₁) := by
                have := congrArg MultiTapeMachine.Action.emptyOracleEquiv ha_eq
                simpa using this.symm
              subst ha''
              change (∃ s : State₁, (p idx.succ).state = some (some (.inr s))) ∨
                (p idx.succ).state = none
              rw [hnext]
              cases hst1 : (MultiTapeMachine.Action.emptyOracleEquiv a₁).state with
              | none => right; simp [Turing.Action.apply, Alternative.mapAction, hst1]
              | some s' =>
                left; exact ⟨s', by simp [Turing.Action.apply, Alternative.mapAction, hst1]⟩
            · have hs0 : (p ⟨n + 1, by omega⟩).state = some q' := hs'
              rw [hs0] at hnone; cases hnone
      have hstepR : ∀ (j : Fin (p.length - 1)),
          M₁.toNTM.Step (projR (p ⟨j.val + 1, by omega⟩))
            (projR (p ⟨j.val + 2, by omega⟩)) := by
        intro j
        let idx : Fin p.length := ⟨j.val + 1, by omega⟩
        have hst := p.step idx
        change (alternative M₀ M₁).toNTM.Step _ _ at hst
        cases hs' : (p idx.castSucc).state with
        | none =>
          simp only [MultiTapeNTM.Step, hs'] at hst
          have hs0 : (p ⟨j.val + 1, by omega⟩).state = none := hs'
          have hst' : p ⟨j.val + 2, by omega⟩ = p ⟨j.val + 1, by omega⟩ := hst
          simp only [MultiTapeNTM.Step, projR, hs0, Option.bind_none, hst']
        | some q' =>
          simp only [MultiTapeNTM.Step, hs'] at hst
          rcases hst with ⟨a', ha', hnext⟩
          rcases htail j.val (by omega) with ⟨s, hs⟩ | hnone
          · have hq'' : q' = some (.inr s) := Option.some.inj (hs'.symm.trans hs)
            subst hq''
            simp only [MultiTapeCTM.toNTM, alternative, List.mem_map] at ha'
            obtain ⟨a₁, ha₁, ha_eq⟩ := ha'
            have ha'' : a' = Alternative.mapAction (some ∘ Sum.inr)
                (MultiTapeMachine.Action.emptyOracleEquiv a₁) := by
              have := congrArg MultiTapeMachine.Action.emptyOracleEquiv ha_eq
              simpa using this.symm
            subst ha''
            simp only [MultiTapeNTM.Step, projR, hs, Option.bind_some, unwrapR]
            refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a₁, by
              simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]
              exact ha₁, ?_⟩
            change { (p idx.succ) with state := (p idx.succ).state.bind unwrapR } = _
            rw [hnext]
            cases hst1 : (MultiTapeMachine.Action.emptyOracleEquiv a₁).state <;>
              simp [idx, Turing.Action.apply, Alternative.mapAction, unwrapR, hst1]
          · have hs0 : (p ⟨j.val + 1, by omega⟩).state = some q' := hs'
            rw [hs0] at hnone; cases hnone
      let q₁ : M₁.toNTM.ComputationPath input :=
        ⟨{ length := p.length - 1
           toFun := fun i => projR (p ⟨i.val + 1, by omega⟩)
           step := hstepR }, by
          change projR (p ⟨1, by omega⟩) = M₁.toNTM.initCfg input
          rw [h1]; rfl⟩
      have hq₁_len : q₁.toRunPath.length = p.length - 1 := rfl
      have hsp_eq : MultiTapeNTM.RunPath.space p = q₁.space := by
        change (∑ l : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p l).card) =
          ∑ l : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead q₁.toRunPath l).card
        refine Finset.sum_congr rfl fun l _ => congrArg Finset.card ?_
        ext pos
        simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨i, rfl⟩
          cases i using Fin.cases with
          | zero =>
            refine ⟨0, ?_⟩
            change (projR (p ⟨1, by omega⟩)).workTapePos l = (p 0).workTapePos l
            rw [hp0, h1]; rfl
          | succ i =>
            exact ⟨⟨i.val, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
      change MultiTapeNTM.RunPath.space p ≤ max s₀ s₁
      exact (hsp_eq ▸ h₁ q₁).trans (le_max_right _ _)

/-- `#L` is closed under addition: if `f, g ∈ SharpL enc` then `f + g ∈ SharpL enc`. -/
theorem sharpL_add {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : f ∈ SharpL enc) (hg : g ∈ SharpL enc) :
    (fun a => f a + g a) ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hg
  let e₁ : Fin k₁ ↪ Fin (k₁ + k₂) := Fin.castAddEmb k₂
  let e₂ : Fin k₂ ↪ Fin (k₁ + k₂) := Fin.natAddEmb k₁
  let N₁ : MultiTapeCTM (k₁ + k₂) Bool S₁ := (makeNonblocking M₁).extendTapes e₁
  let N₂ : MultiTapeCTM (k₁ + k₂) Bool S₂ := (makeNonblocking M₂).extendTapes e₂
  let M : MultiTapeCTM (k₁ + k₂) Bool (Option (S₁ ⊕ S₂)) := alternative N₁ N₂
  refine ⟨k₁ + k₂, Option (S₁ ⊕ S₂), inferInstance, M, max c₁ c₂ + (k₁ + k₂), fun a => ?_⟩
  obtain ⟨hsp₁, t₁, ht₁, hf_eq⟩ := hM₁ a
  obtain ⟨hsp₂, t₂, ht₂, hg_eq⟩ := hM₂ a
  have hnb₁ : (makeNonblocking M₁).HaltsWithin t₁ (Cfg.init (makeNonblocking M₁).initial (enc a)) ∧
      (makeNonblocking M₁).runList t₁ (Cfg.init (makeNonblocking M₁).initial (enc a)) =
        M₁.runList t₁ (Cfg.init M₁.initial (enc a)) :=
    haltsWithin_makeNonblocking M₁ ht₁
  have hnb₂ : (makeNonblocking M₂).HaltsWithin t₂ (Cfg.init (makeNonblocking M₂).initial (enc a)) ∧
      (makeNonblocking M₂).runList t₂ (Cfg.init (makeNonblocking M₂).initial (enc a)) =
        M₂.runList t₂ (Cfg.init M₂.initial (enc a)) :=
    haltsWithin_makeNonblocking M₂ ht₂
  have hsp_alt : M.toNTM.RunsInSpace (enc a)
      (max (c₁ * (Nat.log2 (enc a).length + 1) + (k₁ + k₂))
           (c₂ * (Nat.log2 (enc a).length + 1) + (k₁ + k₂))) :=
    runsInSpace_alternative N₁ N₂
      (runsInSpace_extendTapes (makeNonblocking M₁) e₁ (runsInSpace_makeNonblocking M₁ hsp₁ ht₁))
      (runsInSpace_extendTapes (makeNonblocking M₂) e₂ (runsInSpace_makeNonblocking M₂ hsp₂ ht₂))
  have hsp_le :
      max (c₁ * (Nat.log2 (enc a).length + 1) + (k₁ + k₂))
          (c₂ * (Nat.log2 (enc a).length + 1) + (k₁ + k₂)) ≤
        (max c₁ c₂ + (k₁ + k₂)) * (Nat.log2 (enc a).length + 1) := by
    have hpos : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.succ_pos _
    have h1 : c₁ * (Nat.log2 (enc a).length + 1) ≤ max c₁ c₂ * (Nat.log2 (enc a).length + 1) :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have h2 : c₂ * (Nat.log2 (enc a).length + 1) ≤ max c₁ c₂ * (Nat.log2 (enc a).length + 1) :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    have h3 : k₁ + k₂ ≤ (k₁ + k₂) * (Nat.log2 (enc a).length + 1) :=
      Nat.le_mul_of_pos_right _ hpos
    rw [Nat.add_mul]
    exact max_le (Nat.add_le_add h1 h3) (Nat.add_le_add h2 h3)
  refine ⟨hsp_alt.mono hsp_le, max t₁ t₂ + 1, ?_, ?_⟩
  · have hN₁_halts : MultiTapeCTM.HaltsWithin N₁ (max t₁ t₂) (Cfg.init N₁.initial (enc a)) :=
      (HaltsWithin.extendTapes (makeNonblocking_nonblocking M₁) e₁ (enc a) t₁ hnb₁.1).mono
        (le_max_left t₁ t₂)
    have hN₂_halts : MultiTapeCTM.HaltsWithin N₂ (max t₁ t₂) (Cfg.init N₂.initial (enc a)) :=
      (HaltsWithin.extendTapes (makeNonblocking_nonblocking M₂) e₂ (enc a) t₂ hnb₂.1).mono
        (le_max_right t₁ t₂)
    exact HaltsWithin.alternative
      ((makeNonblocking_nonblocking M₁).extendTapes e₁)
      ((makeNonblocking_nonblocking M₂).extendTapes e₂)
      (max t₁ t₂) (enc a) hN₁_halts hN₂_halts
  · rw [acceptCount, branchCount_alternative]
    have hc₁ : MultiTapeCTM.branchCount N₁ (· == [true]) (max t₁ t₂)
        (Cfg.init N₁.initial (enc a)) = f a := by
      rw [hf_eq]
      have h1 := branchCount_extendTapes (makeNonblocking M₁) e₁ (enc a) (max t₁ t₂) (· == [true])
      have hmono : (makeNonblocking M₁).branchCount (· == [true]) (max t₁ t₂)
            (Cfg.init (makeNonblocking M₁).initial (enc a)) =
          (makeNonblocking M₁).branchCount (· == [true]) t₁
            (Cfg.init (makeNonblocking M₁).initial (enc a)) :=
        hnb₁.1.branchCount_eq (le_max_left t₁ t₂) (· == [true])
      have hrl : (makeNonblocking M₁).branchCount (· == [true]) t₁
            (Cfg.init (makeNonblocking M₁).initial (enc a)) =
          M₁.acceptCount t₁ (Cfg.init M₁.initial (enc a)) := by
        rw [acceptCount, ← countP_runList, ← countP_runList, hnb₁.2]
      exact h1.trans (hmono.trans hrl)
    have hc₂ : MultiTapeCTM.branchCount N₂ (· == [true]) (max t₁ t₂)
        (Cfg.init N₂.initial (enc a)) = g a := by
      rw [hg_eq]
      have h2 := branchCount_extendTapes (makeNonblocking M₂) e₂ (enc a) (max t₁ t₂) (· == [true])
      have hmono : (makeNonblocking M₂).branchCount (· == [true]) (max t₁ t₂)
            (Cfg.init (makeNonblocking M₂).initial (enc a)) =
          (makeNonblocking M₂).branchCount (· == [true]) t₂
            (Cfg.init (makeNonblocking M₂).initial (enc a)) :=
        hnb₂.1.branchCount_eq (le_max_right t₁ t₂) (· == [true])
      have hrl : (makeNonblocking M₂).branchCount (· == [true]) t₂
            (Cfg.init (makeNonblocking M₂).initial (enc a)) =
          M₂.acceptCount t₂ (Cfg.init M₂.initial (enc a)) := by
        rw [acceptCount, ← countP_runList, ← countP_runList, hnb₂.2]
      exact h2.trans (hmono.trans hrl)
    rw [hc₁, hc₂]

/-- Every `#L` function (coerced to `ℤ`) belongs to `GapL`. -/
theorem gapL_of_sharpL {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : f ∈ SharpL enc) :
    (fun a => (f a : ℤ)) ∈ GapL enc :=
  ⟨f, hf, fun _ => 0, sharpL_zero enc, fun a => by simp⟩

/-- The difference of two `#L` functions belongs to `GapL`. -/
theorem gapL_sub_of_sharpL {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : f ∈ SharpL enc) (hg : g ∈ SharpL enc) :
    (fun a => (f a : ℤ) - (g a : ℤ)) ∈ GapL enc :=
  ⟨f, hf, g, hg, fun _ => rfl⟩

/-- `GapL` is closed under negation. -/
theorem gapL_neg {α : Type} {enc : α ↪ List Bool} {h : α → ℤ}
    (hh : h ∈ GapL enc) :
    (fun a => -h a) ∈ GapL enc := by
  obtain ⟨f, hf, g, hg, hfg⟩ := hh
  refine ⟨g, hg, f, hf, fun a => ?_⟩
  dsimp only
  rw [hfg a]
  ring

/-- `GapL` is closed under addition. -/
theorem gapL_add {α : Type} {enc : α ↪ List Bool} {h₁ h₂ : α → ℤ}
    (hh₁ : h₁ ∈ GapL enc) (hh₂ : h₂ ∈ GapL enc) :
    (fun a => h₁ a + h₂ a) ∈ GapL enc := by
  obtain ⟨f₁, hf₁, g₁, hg₁, h₁_eq⟩ := hh₁
  obtain ⟨f₂, hf₂, g₂, hg₂, h₂_eq⟩ := hh₂
  refine ⟨fun a => f₁ a + f₂ a, sharpL_add hf₁ hf₂, fun a => g₁ a + g₂ a, sharpL_add hg₁ hg₂,
    fun a => ?_⟩
  dsimp only
  rw [h₁_eq a, h₂_eq a]
  push_cast
  ring

/-- `GapL` is closed under subtraction. -/
theorem gapL_sub {α : Type} {enc : α ↪ List Bool} {h₁ h₂ : α → ℤ}
    (hh₁ : h₁ ∈ GapL enc) (hh₂ : h₂ ∈ GapL enc) :
    (fun a => h₁ a - h₂ a) ∈ GapL enc := by
  simpa [sub_eq_add_neg] using gapL_add hh₁ (gapL_neg hh₂)

end CslibFrontier.Complexity
