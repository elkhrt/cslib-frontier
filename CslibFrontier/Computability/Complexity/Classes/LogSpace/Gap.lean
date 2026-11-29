module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Modular

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Hoza
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Alternative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Space
import Mathlib.Tactic

/-!
# `GapL` and `SPL` Complexity Classes

Defines `GapL` as differences of two `#L` counting-machine functions (`Cslib.Complexity.SharpL`)
and `SPL` as languages whose `{0, 1}` characteristic functions lie in `GapL`. Proves that
`SharpL` is closed under `0`, `1`, and pointwise addition, that `GapL` is closed under `0`, `1`,
negation, addition, and subtraction, that `UL ⊆ SPL`, `NL ⊆ SPL`, `L ⊆ SPL`, that `SPL` is closed
under complementation, and that `SPL ⊆ ModL 2` (`⊕L`).
-/

public section

namespace Cslib.Complexity

open Finset Cslib.Complexity _root_.Turing

/-! ### 1. `GapL` and `SPL` complexity classes over `SharpL` -/

section GapLSPL

variable {α : Type}

/-- Functions computable as the difference of two `#L` counting-machine functions on an encoding
`enc`. -/
@[expose] def GapL (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, g a = (f₁ a : ℤ) - (f₂ a : ℤ)}

/-- Small-gap logarithmic space (`SPL`): languages whose characteristic function (taking values in
`{0, 1}`) belongs to `GapL`. -/
@[expose] def SPL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ g ∈ GapL enc, (∀ a, g a = 0 ∨ g a = 1) ∧ ∀ a, a ∈ A ↔ g a = 1}

theorem mem_GapL {enc : α ↪ List Bool} {g : α → ℤ} :
    g ∈ GapL enc ↔ ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, g a = (f₁ a : ℤ) - (f₂ a : ℤ) :=
  Iff.rfl

theorem mem_SPL {enc : α ↪ List Bool} {A : Set α} :
    A ∈ SPL enc ↔ ∃ g ∈ GapL enc, (∀ a, g a = 0 ∨ g a = 1) ∧ ∀ a, a ∈ A ↔ g a = 1 :=
  Iff.rfl

private def constBoolAction (b : Bool) : Turing.Action 0 Bool Unit :=
  { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }

private def constBoolCTM (b : Bool) : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ := [MultiTapeMachine.Action.emptyOracleEquiv.symm (constBoolAction b)]

private theorem constBool_acceptCount (b : Bool) (input : List Bool) :
    (constBoolCTM b).HaltsWithin 1 (Cfg.init (constBoolCTM b).initial input) ∧
      (constBoolCTM b).acceptCount 1 (Cfg.init (constBoolCTM b).initial input) =
        if b then 1 else 0 := by
  let M := constBoolCTM b
  have hact : M.actions (Cfg.init M.initial input) = [constBoolAction b] := by
    simp [MultiTapeCTM.actions, M, constBoolCTM, Cfg.init]
  have hact_len : (M.actions (Cfg.init M.initial input)).length = 1 := by
    rw [hact]; rfl
  have hget0 : ∀ (i : Fin (M.actions (Cfg.init M.initial input)).length),
      (M.actions (Cfg.init M.initial input))[i] = constBoolAction b := by
    intro i
    have hi : i.val = 0 := by have := i.isLt; omega
    simp only [Fin.getElem_fin, hi, hact, List.getElem_cons_zero]
  have hhalt : ((constBoolAction b).apply (Cfg.init M.initial input)).Halted := rfl
  have hh1 : M.HaltsWithin 1 (Cfg.init M.initial input) := by
    refine .step (by rw [hact]; simp) fun i => ?_
    rw [hget0 i]
    exact .halt hhalt
  have hrun : M.branches 1 (Cfg.init M.initial input) = {[0]} := by
    change Finset.univ.biUnion _ = {[0]}
    ext xs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, s, hs, rfl⟩
      have hi : i.val = 0 := by have := i.isLt; omega
      rw [hget0 i, M.branches_of_halted hhalt 0, Finset.mem_singleton] at hs
      simp [hi, hs]
    · rintro rfl
      have h0 : (0 : ℕ) < (M.actions (Cfg.init M.initial input)).length := by omega
      refine ⟨⟨0, h0⟩, [], ?_, rfl⟩
      rw [hget0 ⟨0, h0⟩, M.branches_of_halted hhalt 0]
      exact Finset.mem_singleton_self []
  have hreplay : M.runBranch (Cfg.init M.initial input) [0] =
      some ((constBoolAction b).apply (Cfg.init M.initial input)) := by
    rw [MultiTapeCTM.runBranch_cons]
    have hstep0 : M.step? (Cfg.init M.initial input) 0 =
        some ((constBoolAction b).apply (Cfg.init M.initial input)) := by
      rw [MultiTapeCTM.step?_eq_some_iff]
      refine ⟨by omega, ?_⟩
      exact hget0 ⟨0, by omega⟩ ▸ rfl
    rw [hstep0]
    rfl
  refine ⟨hh1, ?_⟩
  have hrun' : (constBoolCTM b).branches 1 (Cfg.init (constBoolCTM b).initial input) = {[0]} :=
    hrun
  have hreplay' : (constBoolCTM b).runBranch (Cfg.init (constBoolCTM b).initial input) [0] =
      some ((constBoolAction b).apply (Cfg.init (constBoolCTM b).initial input)) := hreplay
  rw [MultiTapeCTM.acceptCount, MultiTapeCTM.branchCount, hrun']
  simp only [Finset.filter_singleton, hreplay', Option.any_some]
  cases b <;> rfl

/-- The zero function belongs to `SharpL`. -/
theorem SharpL_zero_mem (enc : α ↪ List Bool) : (0 : α → ℕ) ∈ SharpL enc := by
  refine ⟨0, Unit, inferInstance, constBoolCTM false, 0, fun a => ?_⟩
  have ⟨hh, ha⟩ := constBool_acceptCount false (enc a)
  exact ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, 1, hh, by simpa using ha.symm⟩

/-- The constant-one function belongs to `SharpL`. -/
theorem SharpL_one_mem (enc : α ↪ List Bool) : (1 : α → ℕ) ∈ SharpL enc := by
  refine ⟨0, Unit, inferInstance, constBoolCTM true, 0, fun a => ?_⟩
  have ⟨hh, ha⟩ := constBool_acceptCount true (enc a)
  exact ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, 1, hh, by simpa using ha.symm⟩

private theorem ctm_haltsWithin_mono {k : ℕ} {Symbol State : Type} {input : List Symbol}
    {M : MultiTapeCTM k Symbol State} {t₁ t₂ : ℕ} {cfg : Cfg k Symbol State input}
    (hle : t₁ ≤ t₂) (h : M.HaltsWithin t₁ cfg) : M.HaltsWithin t₂ cfg := by
  induction h generalizing t₂ with
  | halt hh => exact .halt hh
  | step hne _ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂' => exact .step hne fun i => ih i (by omega)

private theorem ctm_haltsWithin_map {k : ℕ} {Symbol S S' : Type} {input : List Symbol}
    (src : MultiTapeCTM k Symbol S) (tgt : MultiTapeCTM k Symbol S') (f : S → S')
    (hact : ∀ cfg : Cfg k Symbol S input,
      tgt.actions (MultiTapeCTM.Alternative.config f cfg) =
        (src.actions cfg).map (MultiTapeCTM.Alternative.mapAction f))
    {t : ℕ} {cfg : Cfg k Symbol S input} (h : src.HaltsWithin t cfg) :
    tgt.HaltsWithin t (MultiTapeCTM.Alternative.config f cfg) := by
  induction h with
  | halt hh => exact .halt (by simp [MultiTapeCTM.Alternative.config, Cfg.Halted, hh])
  | @step fuel cfg hne _ ih =>
    have hne' : tgt.actions (MultiTapeCTM.Alternative.config f cfg) ≠ [] := by
      rw [hact]
      simpa using hne
    refine .step hne' fun i => ?_
    have hi : i.val < (src.actions cfg).length := by
      have hlen : (tgt.actions (MultiTapeCTM.Alternative.config f cfg)).length =
          (src.actions cfg).length := by
        rw [hact, List.length_map]
      exact hlen ▸ i.isLt
    have heq : (tgt.actions (MultiTapeCTM.Alternative.config f cfg))[i] =
        MultiTapeCTM.Alternative.mapAction f ((src.actions cfg)[i.val]'hi) := by
      simp [hact]
    rw [heq, MultiTapeCTM.Alternative.apply_mapAction]
    exact ih ⟨i.val, hi⟩

private theorem actions_extendTapes {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) (e : Fin k ↪ Fin k')
    (cfg : Cfg k Symbol State input)
    (extraTapes : Fin k' → ℤ → Option Symbol) (extraPos : Fin k' → ℤ) :
    MultiTapeCTM.actions (M.extendTapes e : MultiTapeCTM k' Symbol State)
        (MultiTapeTM.embed e cfg extraTapes extraPos) =
      (M.actions cfg).map (fun a => MultiTapeMachine.extendAction a e) := by
  cases hs : cfg.state with
  | none => simp [MultiTapeCTM.actions, MultiTapeTM.embed, hs]
  | some st =>
    have hsym : (MultiTapeTM.embed e cfg extraTapes extraPos).inputSymbol =
        cfg.inputSymbol := rfl
    have hwork : (fun i : Fin k =>
        (MultiTapeTM.embed e cfg extraTapes extraPos).workTapeSymbols (e i)) =
        cfg.workTapeSymbols := by
      funext i
      exact MultiTapeTM.embed_workTapeSymbols_embed e cfg extraTapes extraPos i
    have hst : (MultiTapeTM.embed e cfg extraTapes extraPos).state = some st := hs
    rw [MultiTapeCTM.actions, MultiTapeCTM.actions, hst, hs]
    simp only [MultiTapeMachine.extendTapes_tr, Functor.map, hsym, hwork, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    cases a with
    | step => rfl
    | query o => exact Empty.elim o

private theorem haltsWithin_extendTapes {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) (e : Fin k ↪ Fin k')
    {t : ℕ} {cfg : Cfg k Symbol State input}
    (extraTapes : Fin k' → ℤ → Option Symbol) (extraPos : Fin k' → ℤ)
    (h : M.HaltsWithin t cfg) :
    MultiTapeCTM.HaltsWithin (M.extendTapes e : MultiTapeCTM k' Symbol State)
      t (MultiTapeTM.embed e cfg extraTapes extraPos) := by
  induction h generalizing extraTapes extraPos with
  | halt hh => exact .halt (by simpa [Cfg.Halted, MultiTapeTM.embed] using hh)
  | @step fuel cfg hne _ ih =>
    let Me : MultiTapeCTM k' Symbol State := M.extendTapes e
    have hact := actions_extendTapes M e cfg extraTapes extraPos
    have hne' : Me.actions (MultiTapeTM.embed e cfg extraTapes extraPos) ≠ [] := by
      change (MultiTapeCTM.actions (M.extendTapes e : MultiTapeCTM k' Symbol State) _) ≠ []
      rw [hact]
      simpa using hne
    refine .step hne' fun i => ?_
    have hi : i.val < (M.actions cfg).length := by
      have hlen := congrArg List.length hact
      rw [List.length_map] at hlen
      exact hlen ▸ i.isLt
    have heq : (Me.actions (MultiTapeTM.embed e cfg extraTapes extraPos))[i] =
        MultiTapeMachine.extendAction ((M.actions cfg)[i.val]'hi) e := by
      change (MultiTapeCTM.actions (M.extendTapes e : MultiTapeCTM k' Symbol State)
        (MultiTapeTM.embed e cfg extraTapes extraPos))[i] = _
      simp [hact]
    rw [heq]
    have hstep_embed :
        (MultiTapeMachine.extendAction ((M.actions cfg)[i.val]'hi) e).apply
          (MultiTapeTM.embed e cfg extraTapes extraPos) =
        MultiTapeTM.embed e (((M.actions cfg)[i.val]'hi).apply cfg) extraTapes extraPos := by
      have hsub := MultiTapeMachine.Config.step_embed
        (MultiTapeMachine.Config.emptyOracleEquiv.symm cfg) e extraTapes extraPos
        ((M.actions cfg)[i.val]'hi) Empty.elim (fun x => Empty.elim x)
      exact congrArg MultiTapeMachine.Config.tapes hsub
    rw [hstep_embed]
    exact ih ⟨i.val, hi⟩ extraTapes extraPos

private theorem haltsWithin_alternative_any {k : ℕ} {Symbol S₀ S₁ : Type} {input : List Symbol}
    (M₀ : MultiTapeCTM k Symbol S₀) (M₁ : MultiTapeCTM k Symbol S₁) {t : ℕ}
    (h₀ : M₀.HaltsWithin t (Cfg.init M₀.initial input))
    (h₁ : M₁.HaltsWithin t (Cfg.init M₁.initial input)) :
    (MultiTapeCTM.alternative M₀ M₁).HaltsWithin (t + 1)
      (Cfg.init (MultiTapeCTM.alternative M₀ M₁).initial input) := by
  have ha : (MultiTapeCTM.alternative M₀ M₁).actions
      (Cfg.init (MultiTapeCTM.alternative M₀ M₁).initial input) =
      [MultiTapeCTM.Alternative.jump (some (.inl M₀.initial)),
       MultiTapeCTM.Alternative.jump (some (.inr M₁.initial))] := by
    simp [MultiTapeCTM.actions, Cfg.init, MultiTapeCTM.alternative]
  have hne : (MultiTapeCTM.alternative M₀ M₁).actions
      (Cfg.init (MultiTapeCTM.alternative M₀ M₁).initial input) ≠ [] := by
    rw [ha]; simp
  refine .step hne fun i => ?_
  have hj0 : (MultiTapeCTM.Alternative.jump (k := k) (some (.inl M₀.initial))).apply
      (Cfg.init (MultiTapeCTM.alternative M₀ M₁).initial input) =
      MultiTapeCTM.Alternative.config (some ∘ Sum.inl)
        (Cfg.init M₀.initial input) := by
    simp [MultiTapeCTM.Alternative.jump, MultiTapeCTM.Alternative.config,
      Cfg.mapState, Cfg.init, MultiTapeCTM.alternative, Turing.Action.apply, moveInputPos]
  have hj1 : (MultiTapeCTM.Alternative.jump (k := k) (some (.inr M₁.initial))).apply
      (Cfg.init (MultiTapeCTM.alternative M₀ M₁).initial input) =
      MultiTapeCTM.Alternative.config (some ∘ Sum.inr)
        (Cfg.init M₁.initial input) := by
    simp [MultiTapeCTM.Alternative.jump, MultiTapeCTM.Alternative.config,
      Cfg.mapState, Cfg.init, MultiTapeCTM.alternative, Turing.Action.apply, moveInputPos]
  have hact_l : ∀ cfg : Cfg k Symbol S₀ input,
      (MultiTapeCTM.alternative M₀ M₁).actions
        (MultiTapeCTM.Alternative.config (some ∘ Sum.inl) cfg) =
      (M₀.actions cfg).map (MultiTapeCTM.Alternative.mapAction (some ∘ Sum.inl)) := by
    intro cfg
    cases hs : cfg.state <;>
      simp [MultiTapeCTM.actions, MultiTapeCTM.Alternative.config, Cfg.mapState,
        hs, MultiTapeCTM.alternative, List.map_map]; rfl
  have hact_r : ∀ cfg : Cfg k Symbol S₁ input,
      (MultiTapeCTM.alternative M₀ M₁).actions
        (MultiTapeCTM.Alternative.config (some ∘ Sum.inr) cfg) =
      (M₁.actions cfg).map (MultiTapeCTM.Alternative.mapAction (some ∘ Sum.inr)) := by
    intro cfg
    cases hs : cfg.state <;>
      simp [MultiTapeCTM.actions, MultiTapeCTM.Alternative.config, Cfg.mapState,
        hs, MultiTapeCTM.alternative, List.map_map]; rfl
  have hmem : ∀ (l : List (Turing.Action k Symbol (Option (S₀ ⊕ S₁))))
      (a b : Turing.Action k Symbol (Option (S₀ ⊕ S₁))) (hle : l = [a, b])
      (idx : ℕ) (hk : idx < l.length),
      l[idx]'hk = if idx = 0 then a else b := by
    rintro l a b rfl (_ | _ | idx) hk <;> simp at hk ⊢
  have hchoice :
      ((MultiTapeCTM.alternative M₀ M₁).actions
        (Cfg.init (MultiTapeCTM.alternative M₀ M₁).initial input))[i] =
      if i.val = 0 then MultiTapeCTM.Alternative.jump (some (.inl M₀.initial))
      else MultiTapeCTM.Alternative.jump (some (.inr M₁.initial)) :=
    hmem _ _ _ ha i.val i.isLt
  rw [hchoice]
  split_ifs
  · rw [hj0]
    exact ctm_haltsWithin_map M₀ (MultiTapeCTM.alternative M₀ M₁) (some ∘ Sum.inl) hact_l h₀
  · rw [hj1]
    exact ctm_haltsWithin_map M₁ (MultiTapeCTM.alternative M₀ M₁) (some ∘ Sum.inr) hact_r h₁

private theorem embed_initCfg {k k' : ℕ} {Symbol State : Type} (e : Fin k ↪ Fin k')
    (q₀ : State) (input : List Symbol) :
    MultiTapeTM.embed e (Cfg.init q₀ input) (fun _ _ => none) (fun _ => 0) =
      Cfg.init q₀ input := by
  ext
  · rfl
  · rfl
  · simp only [MultiTapeTM.embed, Cfg.init]
    cases MultiTapeTM.partialInv e _ <;> rfl
  · simp only [MultiTapeTM.embed, Cfg.init]
    cases MultiTapeTM.partialInv e _ <;> rfl
  · rfl

private def projectCfg {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (e : Fin k ↪ Fin k') (c : Cfg k' Symbol State input) : Cfg k Symbol State input where
  state := c.state
  inputPos := c.inputPos
  workTapes := fun i => c.workTapes (e i)
  workTapePos := fun i => c.workTapePos (e i)
  output := c.output

private theorem projectCfg_apply_extendAction {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (e : Fin k ↪ Fin k') (act : Turing.Action k Symbol State) (c : Cfg k' Symbol State input) :
    projectCfg e ((MultiTapeMachine.extendAction act e).apply c) = act.apply (projectCfg e c) := by
  ext
  · rfl
  · rfl
  · simp [projectCfg, Turing.Action.apply, MultiTapeMachine.extendAction,
      MultiTapeTM.partialInv_embed]
  · simp [projectCfg, Turing.Action.apply, MultiTapeMachine.extendAction,
      MultiTapeTM.partialInv_embed]
  · rfl

private theorem extendTapes_step_proj {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) (e : Fin k ↪ Fin k')
    {c c' : Cfg k' Symbol State input}
    (hstep : (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Symbol State)).Step c c') :
    M.toNTM.Step (projectCfg e c) (projectCfg e c') ∧
      ∀ l : Fin k', l ∉ Set.range e → c'.workTapePos l = c.workTapePos l := by
  cases hs : c.state with
  | none =>
    simp only [MultiTapeNTM.Step, hs] at hstep
    rw [hstep]
    exact ⟨by simp [MultiTapeNTM.Step, projectCfg, hs], fun _ _ => rfl⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hs] at hstep
    rcases hstep with ⟨act', hact', rfl⟩
    simp only [MultiTapeCTM.toNTM, MultiTapeMachine.extendTapes] at hact'
    obtain ⟨raw, hraw, hact_eq⟩ := List.mem_map.mp hact'
    rcases raw with ⟨tact, qsym, amove⟩ | ⟨o, _⟩
    · have heq : act' = MultiTapeMachine.extendAction tact e := by
        have h1 := congrArg MultiTapeMachine.Action.emptyOracleEquiv hact_eq
        simpa [MultiTapeMachine.Action.extendTapes,
          MultiTapeMachine.Action.emptyOracleEquiv] using h1.symm
      rw [heq]
      refine ⟨?_, ?_⟩
      · have hst : (projectCfg e c).state = some st := hs
        simp only [MultiTapeNTM.Step, hst]
        refine ⟨tact, ?_, ?_⟩
        · have hq : qsym = Empty.elim := Subsingleton.elim _ _
          have ha : amove = Empty.elim := Subsingleton.elim _ _
          subst hq ha
          have hsym : (projectCfg e c).inputSymbol = c.inputSymbol := rfl
          have hwork : (projectCfg e c).workTapeSymbols = fun i => c.workTapeSymbols (e i) := by
            funext i
            simp [projectCfg, Cfg.workTapeSymbols]
          rw [hsym, hwork]
          simpa [MultiTapeCTM.toNTM, MultiTapeMachine.Action.emptyOracleEquiv] using hraw
        · exact projectCfg_apply_extendAction e tact c
      · intro l hl
        have hp : MultiTapeTM.partialInv e l = none := MultiTapeTM.partialInv_eq_none e hl
        simp [Turing.Action.apply, MultiTapeMachine.extendAction, hp]
    · exact Empty.elim o

private def projectCfg_hom {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) (e : Fin k ↪ Fin k') :
    ((MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Symbol State)).stepRel input).Hom
      (M.toNTM.stepRel input) where
  toFun := projectCfg e
  map_rel' := fun h => (extendTapes_step_proj M e h).1

private theorem runsInSpace_extendTapes {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) (e : Fin k ↪ Fin k') {s : ℕ}
    (h : M.toNTM.RunsInSpace input s) :
    (MultiTapeCTM.toNTM (M.extendTapes e : MultiTapeCTM k' Symbol State)).RunsInSpace input
      (s + Fintype.card (Fin k')) := by
  intro p
  let Me : MultiTapeCTM k' Symbol State := M.extendTapes e
  have hq_head : (p.toRunPath.map (projectCfg_hom M e)).head = M.toNTM.initCfg input := by
    change projectCfg e p.toRunPath.head = M.toNTM.initCfg input
    rw [p.head_eq]
    rfl
  let q : M.toNTM.ComputationPath input :=
    ⟨p.toRunPath.map (projectCfg_hom M e), hq_head⟩
  have hpos_zero : ∀ j : Fin (p.toRunPath.length + 1), ∀ l : Fin k',
      l ∉ Set.range e → (p.toRunPath j).workTapePos l = 0 := by
    intro j l hl
    rcases j with ⟨m, hm⟩
    induction m with
    | zero =>
      have h0 : p.toRunPath ⟨0, hm⟩ = Me.toNTM.initCfg input := p.head_eq
      rw [h0]; rfl
    | succ m ih =>
      have hm0 : m < p.toRunPath.length := by omega
      have hstep := p.toRunPath.step ⟨m, hm0⟩
      have heq := (extendTapes_step_proj M e hstep).2 l hl
      exact heq.trans (ih (Nat.lt_succ_of_lt hm0))
  have hspace_le : MultiTapeNTM.RunPath.space p.toRunPath ≤
      MultiTapeNTM.RunPath.space q.toRunPath + Fintype.card (Fin k') := by
    rw [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.space,
      ← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · have heq : MultiTapeNTM.RunPath.visitedByTapeHead (p.toRunPath.map (projectCfg_hom M e)) j =
          MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (e j) := by
        simpa [projectCfg_hom, projectCfg] using
          MultiTapeNTM.RunPath.visitedByTapeHead_map p.toRunPath (projectCfg_hom M e)
            (i := e j) (i' := j) fun _ _ => rfl
      change (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (e j)).card ≤
        (MultiTapeNTM.RunPath.visitedByTapeHead (p.toRunPath.map (projectCfg_hom M e)) j).card
      rw [heq]
    · calc ∑ l ∈ (Finset.univ.map e)ᶜ, MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath l
          ≤ ∑ _l ∈ (Finset.univ.map e)ᶜ, (1 : ℕ) := Finset.sum_le_sum fun l hl => ?_
        _ = ((Finset.univ.map e)ᶜ : Finset (Fin k')).card := by simp
        _ ≤ Fintype.card (Fin k') := Finset.card_le_univ _
      refine MultiTapeNTM.RunPath.spaceUsedByTape_le_card p.toRunPath (S := {0})
        fun c hc => ?_
      obtain ⟨pos, rfl⟩ := hc
      rw [Finset.mem_singleton]
      exact hpos_zero pos l (by simpa using hl)
  exact hspace_le.trans (Nat.add_le_add_right (h q) _)

private theorem alternative_branch_space_aux {k : ℕ} {Symbol S₀ S₁ S : Type} {input : List Symbol}
    (M₀ : MultiTapeCTM k Symbol S₀) (M₁ : MultiTapeCTM k Symbol S₁)
    (M : MultiTapeCTM k Symbol S) (inj : S → S₀ ⊕ S₁)
    (hinj : Function.Injective inj)
    (hstep_tr : ∀ st sym work,
      (MultiTapeCTM.alternative M₀ M₁).tr (some (inj st)) sym work Empty.elim =
        (M.tr st sym work Empty.elim).map fun act =>
          MultiTapeMachine.Action.emptyOracleEquiv.symm
            (MultiTapeCTM.Alternative.mapAction (some ∘ inj)
              (MultiTapeMachine.Action.emptyOracleEquiv act)))
    {s : ℕ} (hM : M.toNTM.RunsInSpace input s)
    (r : (MultiTapeCTM.alternative M₀ M₁).toNTM.RunPath input)
    (hr0 : r 0 = (MultiTapeCTM.alternative M₀ M₁).toNTM.initCfg input)
    (hlen : 0 < r.length)
    (hst1 : r ⟨1, Nat.succ_lt_succ hlen⟩ =
      MultiTapeCTM.Alternative.config (some ∘ inj) (M.toNTM.initCfg input)) :
    MultiTapeNTM.RunPath.space r ≤ s := by
  have hall_in : ∀ idx : Fin (r.length + 1), 1 ≤ idx.val →
      ∃ cm : Cfg k Symbol S input,
        r idx = MultiTapeCTM.Alternative.config (some ∘ inj) cm := by
    intro idx hidx
    rcases idx with ⟨m, hm⟩
    induction m with
    | zero =>
      dsimp at hidx
      omega
    | succ m ih =>
      cases m with
      | zero => exact ⟨M.toNTM.initCfg input, hst1⟩
      | succ m' =>
        obtain ⟨cm, hcm⟩ := ih (Nat.lt_of_succ_lt hm) (by dsimp; omega)
        have hstepm : (MultiTapeCTM.alternative M₀ M₁).toNTM.Step (r ⟨m' + 1, by omega⟩)
            (r ⟨m' + 2, hm⟩) := r.step ⟨m' + 1, by omega⟩
        rw [hcm] at hstepm
        cases hsm : cm.state with
        | none =>
          simp only [MultiTapeNTM.Step, MultiTapeCTM.Alternative.config,
            Cfg.mapState, hsm, Option.map_none] at hstepm
          refine ⟨cm, hstepm.trans ?_⟩
          ext <;> simp [MultiTapeCTM.Alternative.config, Cfg.mapState, hsm]
        | some stm =>
          have hst_cm : (MultiTapeCTM.Alternative.config (some ∘ inj) cm).state =
              some (some (inj stm)) := by
            simp [MultiTapeCTM.Alternative.config, Cfg.mapState, hsm]
          simp only [MultiTapeNTM.Step, hst_cm] at hstepm
          rcases hstepm with ⟨act, hact, hnext⟩
          simp only [MultiTapeCTM.toNTM] at hact
          rw [hstep_tr] at hact
          obtain ⟨raw, hraw, hact_eq⟩ := List.mem_map.mp hact
          have hact' := congrArg MultiTapeMachine.Action.emptyOracleEquiv hact_eq
          simp only [Equiv.apply_symm_apply] at hact'
          exact ⟨(MultiTapeMachine.Action.emptyOracleEquiv raw).apply cm,
            by rw [hnext, ← hact', MultiTapeCTM.Alternative.apply_mapAction]⟩
  let unmapOpt : Option (Option (S₀ ⊕ S₁)) → Option S := fun
    | some (some x) =>
      @dite _ (∃ y, inj y = x) (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)
    | _ => none
  have hunmap_some : ∀ st : S, unmapOpt (some (some (inj st))) = some st := fun st => by
    have hex : ∃ y, inj y = inj st := ⟨st, rfl⟩
    simp [unmapOpt, hex, hinj hex.choose_spec]
  let proj : Cfg k Symbol (Option (S₀ ⊕ S₁)) input → Cfg k Symbol S input := fun c =>
    { state := unmapOpt c.state
      inputPos := c.inputPos
      workTapes := c.workTapes
      workTapePos := c.workTapePos
      output := c.output }
  have hproj_cfg : ∀ c : Cfg k Symbol S input,
      proj (MultiTapeCTM.Alternative.config (some ∘ inj) c) = c := fun c => by
    cases hs : c.state with
    | none => ext <;> simp [proj, unmapOpt, MultiTapeCTM.Alternative.config, Cfg.mapState, hs]
    | some st => ext <;> simp [proj, hunmap_some, MultiTapeCTM.Alternative.config, Cfg.mapState, hs]
  have hq_build : ∃ q : M.toNTM.ComputationPath input,
      q.toRunPath.length + 1 = r.length ∧
      ∀ (j : Fin (q.toRunPath.length + 1)) (hjr : j.val + 1 < r.length + 1),
        (q.toRunPath j).workTapePos = (r ⟨j.val + 1, hjr⟩).workTapePos := by
    have hdrop : ∀ m (hm : m < r.length),
        ∃ q : M.toNTM.RunPath input,
          q.head = M.toNTM.initCfg input ∧ q.length = m ∧
          ∀ (j : ℕ) (hjq : j < q.length + 1) (hjr : j + 1 < r.length + 1),
            q ⟨j, hjq⟩ = proj (r ⟨j + 1, hjr⟩) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨RelSeries.singleton _ (M.toNTM.initCfg input), rfl, rfl, fun j hjq hjr => ?_⟩
        have hj0 : j = 0 := Nat.lt_one_iff.mp hjq
        subst hj0
        change M.toNTM.initCfg input = proj (r ⟨1, hjr⟩)
        rw [hst1, hproj_cfg]
      | succ m ih =>
        obtain ⟨q, hq_head, hq_len, hq_rel⟩ := ih (Nat.lt_of_succ_lt hm)
        have hmq : m < q.length + 1 := by omega
        have hmr : m + 1 < r.length + 1 := Nat.lt_succ_of_lt hm
        have hmr2 : m + 2 < r.length + 1 := Nat.succ_lt_succ hm
        have hlast := hq_rel m hmq hmr
        obtain ⟨cm, hcm⟩ := hall_in ⟨m + 1, hmr⟩ (Nat.le_add_left 1 m)
        have hstep : (MultiTapeCTM.alternative M₀ M₁).toNTM.Step (r ⟨m + 1, hmr⟩)
            (r ⟨m + 2, hmr2⟩) := r.step ⟨m + 1, hm⟩
        rw [hcm] at hstep
        have hq_last : q.last = cm := by
          have hl : q.last = q ⟨m, hmq⟩ := congrArg q (Fin.ext hq_len)
          rw [hl, hlast, hcm, hproj_cfg]
        have hm_step : M.toNTM.Step q.last (proj (r ⟨m + 2, hmr2⟩)) := by
          rw [hq_last]
          cases hsm : cm.state with
          | none =>
            simp only [MultiTapeNTM.Step, MultiTapeCTM.Alternative.config,
              Cfg.mapState, hsm, Option.map_none] at hstep
            have hstep' : r ⟨m + 2, hmr2⟩ = MultiTapeCTM.Alternative.config (some ∘ inj) cm :=
              hstep.trans (by ext <;> simp [MultiTapeCTM.Alternative.config, Cfg.mapState, hsm])
            rw [hstep', hproj_cfg]
            simp [MultiTapeNTM.Step, hsm]
          | some stm =>
            have hst_cm : (MultiTapeCTM.Alternative.config (some ∘ inj) cm).state =
                some (some (inj stm)) := by
              simp [MultiTapeCTM.Alternative.config, Cfg.mapState, hsm]
            simp only [MultiTapeNTM.Step, hst_cm] at hstep
            rcases hstep with ⟨act, hact, hnext⟩
            simp only [MultiTapeCTM.toNTM] at hact
            rw [hstep_tr] at hact
            obtain ⟨raw, hraw, hact_eq⟩ := List.mem_map.mp hact
            have hact' := congrArg MultiTapeMachine.Action.emptyOracleEquiv hact_eq
            simp only [Equiv.apply_symm_apply] at hact'
            rw [hnext, ← hact', MultiTapeCTM.Alternative.apply_mapAction, hproj_cfg]
            simp only [MultiTapeNTM.Step, hsm]
            rcases raw with ⟨tact, qsym, amove⟩ | ⟨o, _⟩
            · have hq : qsym = Empty.elim := Subsingleton.elim _ _
              have ha : amove = Empty.elim := Subsingleton.elim _ _
              subst hq ha
              refine ⟨tact, ?_, rfl⟩
              have hsym : (MultiTapeCTM.Alternative.config (some ∘ inj) cm).inputSymbol =
                  cm.inputSymbol := rfl
              have hwork : (MultiTapeCTM.Alternative.config (some ∘ inj) cm).workTapeSymbols =
                  cm.workTapeSymbols := rfl
              rw [hsym, hwork] at hraw
              simpa [MultiTapeCTM.toNTM, MultiTapeMachine.Action.emptyOracleEquiv] using hraw
            · exact Empty.elim o
        refine ⟨q.snoc _ hm_step, by simp [hq_head], by simp [hq_len], fun j hjq hjr => ?_⟩
        have hj_le : j < m + 1 + 1 := by
          simpa [RelSeries.snoc_length, hq_len] using hjq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj_le with hj_lt | rfl
        · have hjq' : j < q.length + 1 := by omega
          have hcast : (⟨j, hjq⟩ : Fin ((q.snoc _ hm_step).length + 1)) =
              Fin.cast (by simp) (⟨j, hjq'⟩ : Fin (q.length + 1)).castSucc := Fin.ext rfl
          rw [hcast, RelSeries.snoc_cast_castSucc]
          exact hq_rel j hjq' hjr
        · have hlast' : (⟨m + 1, hjq⟩ : Fin ((q.snoc _ hm_step).length + 1)) =
              Fin.last ((q.snoc _ hm_step).length) := by
            ext; simp [hq_len]
          change (q.snoc _ hm_step) ⟨m + 1, hjq⟩ = proj (r ⟨m + 2, hjr⟩)
          rw [hlast']
          exact RelSeries.last_snoc q (proj (r ⟨m + 2, hmr2⟩)) hm_step
    obtain ⟨q, hq_head, hq_len, hq_rel⟩ := hdrop (r.length - 1) (Nat.sub_lt hlen zero_lt_one)
    refine ⟨⟨q, hq_head⟩, ?_, fun j hjr => ?_⟩
    · change q.length + 1 = r.length
      omega
    · exact congrArg Cfg.workTapePos (hq_rel j.val j.isLt hjr)
  obtain ⟨q, hq_len, hq_pos⟩ := hq_build
  have hsub : MultiTapeNTM.RunPath.space r ≤ MultiTapeNTM.RunPath.space q.toRunPath := by
    rw [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.space]
    refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_
    simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
      true_and] at hz ⊢
    obtain ⟨j, rfl⟩ := hz
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hz0 : (r j).workTapePos i = 0 := by
        have hj_eq : j = 0 := Fin.ext hj0
        rw [hj_eq, hr0]
        rfl
      refine ⟨0, ?_⟩
      rw [hz0]
      change q.toRunPath.head.workTapePos i = 0
      rw [q.head_eq]; rfl
    · have hjq : j.val - 1 < q.toRunPath.length + 1 := by omega
      have hjr : (j.val - 1) + 1 < r.length + 1 := by omega
      refine ⟨⟨j.val - 1, hjq⟩, ?_⟩
      rw [congrFun (hq_pos ⟨j.val - 1, hjq⟩ hjr) i]
      have hidx : (⟨(j.val - 1) + 1, hjr⟩ : Fin (r.length + 1)) = j :=
        Fin.ext (by simp; omega)
      rw [hidx]
  exact hsub.trans (hM q)

private theorem alternative_space_branch {k : ℕ} {Symbol S₀ S₁ : Type} {input : List Symbol}
    (M₀ : MultiTapeCTM k Symbol S₀) (M₁ : MultiTapeCTM k Symbol S₁) {s₀ s₁ : ℕ}
    (h₀ : M₀.toNTM.RunsInSpace input s₀) (h₁ : M₁.toNTM.RunsInSpace input s₁)
    (hk : k ≤ max s₀ s₁) :
    (MultiTapeCTM.alternative M₀ M₁).toNTM.RunsInSpace input (max s₀ s₁) := by
  intro p
  let r : (MultiTapeCTM.alternative M₀ M₁).toNTM.RunPath input := p.toRunPath
  by_cases hlen : r.length = 0
  · change MultiTapeNTM.RunPath.space r ≤ max s₀ s₁
    have hsp : MultiTapeNTM.RunPath.space r = k := by
      rw [MultiTapeNTM.RunPath.space]
      calc ∑ i : Fin k, MultiTapeNTM.RunPath.spaceUsedByTape r i
          = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ => ?_
        _ = k := by simp
      have hv : MultiTapeNTM.RunPath.visitedByTapeHead r i = {0} := by
        ext z
        simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl⟩
          have hj0 : j = 0 := Fin.ext (by omega)
          rw [hj0]
          change r.head.workTapePos i = 0
          rw [p.head_eq]
          rfl
        · rintro rfl
          refine ⟨0, ?_⟩
          change r.head.workTapePos i = 0
          rw [p.head_eq]
          rfl
      rw [MultiTapeNTM.RunPath.spaceUsedByTape, hv, Finset.card_singleton]
    rw [hsp]; exact hk
  · have hlen_pos : 0 < r.length := Nat.pos_of_ne_zero hlen
    have hr0 : r 0 = (MultiTapeCTM.alternative M₀ M₁).toNTM.initCfg input := p.head_eq
    have hstep0 : (MultiTapeCTM.alternative M₀ M₁).toNTM.Step (r 0)
        (r ⟨1, Nat.succ_lt_succ hlen_pos⟩) := r.step ⟨0, hlen_pos⟩
    rw [hr0] at hstep0
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM,
      MultiTapeCTM.alternative] at hstep0
    rcases hstep0 with ⟨act0, hact0, hr1_eq⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hact0
    rcases hact0 with h | h
    · have hact0_eq := (Equiv.symm_apply_eq MultiTapeMachine.Action.emptyOracleEquiv).mp h
      simp only [Equiv.apply_symm_apply] at hact0_eq
      have hst1 : r ⟨1, Nat.succ_lt_succ hlen_pos⟩ =
          MultiTapeCTM.Alternative.config (some ∘ Sum.inl) (M₀.toNTM.initCfg input) := by
        rw [hr1_eq, hact0_eq]
        simp [MultiTapeCTM.Alternative.jump, MultiTapeCTM.Alternative.config,
          Cfg.mapState, Cfg.init, MultiTapeNTM.initCfg,
          MultiTapeCTM.toNTM, Turing.Action.apply, moveInputPos]
      exact (alternative_branch_space_aux M₀ M₁ M₀ Sum.inl Sum.inl_injective
        (fun _ _ _ => rfl) h₀ r hr0 hlen_pos hst1).trans (le_max_left _ _)
    · have hact0_eq := (Equiv.symm_apply_eq MultiTapeMachine.Action.emptyOracleEquiv).mp h
      simp only [Equiv.apply_symm_apply] at hact0_eq
      have hst1 : r ⟨1, Nat.succ_lt_succ hlen_pos⟩ =
          MultiTapeCTM.Alternative.config (some ∘ Sum.inr) (M₁.toNTM.initCfg input) := by
        rw [hr1_eq, hact0_eq]
        simp [MultiTapeCTM.Alternative.jump, MultiTapeCTM.Alternative.config,
          Cfg.mapState, Cfg.init, MultiTapeNTM.initCfg,
          MultiTapeCTM.toNTM, Turing.Action.apply, moveInputPos]
      exact (alternative_branch_space_aux M₀ M₁ M₁ Sum.inr Sum.inr_injective
        (fun _ _ _ => rfl) h₁ r hr0 hlen_pos hst1).trans (le_max_right _ _)

/-- `SharpL` is closed under pointwise addition: combine two counting machines with
`MultiTapeCTM.alternative` after aligning their work tapes. -/
theorem SharpL_add_mem {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) : f₁ + f₂ ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  let k := max k₁ k₂
  let e₁ : Fin k₁ ↪ Fin k := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin k := Fin.castLEEmb (le_max_right k₁ k₂)
  let M₁' : MultiTapeCTM k Bool S₁ := M₁.extendTapes e₁
  let M₂' : MultiTapeCTM k Bool S₂ := M₂.extendTapes e₂
  let M := MultiTapeCTM.alternative M₁' M₂'
  refine ⟨k, Option (S₁ ⊕ S₂), inferInstance, M, c₁ + c₂ + k, fun a => ?_⟩
  obtain ⟨hs₁, t₁, ht₁, ha₁⟩ := hM₁ a
  obtain ⟨hs₂, t₂, ht₂, ha₂⟩ := hM₂ a
  have hs₁' := runsInSpace_extendTapes M₁ e₁ hs₁
  have hs₂' := runsInSpace_extendTapes M₂ e₂ hs₂
  have hk_le : k ≤ max (c₁ * (Nat.log2 (enc a).length + 1) + Fintype.card (Fin k))
      (c₂ * (Nat.log2 (enc a).length + 1) + Fintype.card (Fin k)) := by
    simp only [Fintype.card_fin]
    exact le_trans (Nat.le_add_left k _) (le_max_left _ _)
  have hlog_pos : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.le_add_left _ _
  have hbound : max (c₁ * (Nat.log2 (enc a).length + 1) + Fintype.card (Fin k))
      (c₂ * (Nat.log2 (enc a).length + 1) + Fintype.card (Fin k)) ≤
      (c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1) := by
    simp only [Fintype.card_fin]
    have hk_mul : k ≤ k * (Nat.log2 (enc a).length + 1) :=
      Nat.le_mul_of_pos_right k hlog_pos
    apply max_le
    · have : c₁ * (Nat.log2 (enc a).length + 1) ≤ (c₁ + c₂) * (Nat.log2 (enc a).length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      nlinarith
    · have : c₂ * (Nat.log2 (enc a).length + 1) ≤ (c₁ + c₂) * (Nat.log2 (enc a).length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      nlinarith
  have hs_alt := (alternative_space_branch M₁' M₂' hs₁' hs₂'
    (by simp only [k]; exact hk_le)).mono hbound
  let t := max t₁ t₂
  have ht₁' : M₁'.HaltsWithin t (Cfg.init M₁'.initial (enc a)) := by
    have hini : Cfg.init M₁'.initial (enc a) =
        MultiTapeTM.embed e₁ (Cfg.init M₁.initial (enc a)) (fun _ _ => none) (fun _ => 0) :=
      (embed_initCfg e₁ M₁.initial (enc a)).symm
    rw [hini]
    exact haltsWithin_extendTapes M₁ e₁ _ _ (ctm_haltsWithin_mono (le_max_left t₁ t₂) ht₁)
  have ht₂' : M₂'.HaltsWithin t (Cfg.init M₂'.initial (enc a)) := by
    have hini : Cfg.init M₂'.initial (enc a) =
        MultiTapeTM.embed e₂ (Cfg.init M₂.initial (enc a)) (fun _ _ => none) (fun _ => 0) :=
      (embed_initCfg e₂ M₂.initial (enc a)).symm
    rw [hini]
    exact haltsWithin_extendTapes M₂ e₂ _ _ (ctm_haltsWithin_mono (le_max_right t₁ t₂) ht₂)
  refine ⟨hs_alt, t + 1, haltsWithin_alternative_any M₁' M₂' ht₁' ht₂', ?_⟩
  change (f₁ a + f₂ a : ℕ) = M.acceptCount (t + 1) (Cfg.init M.initial (enc a))
  have hbc := MultiTapeCTM.branchCount_alternative M₁' M₂' (· == [true]) t (enc a)
  change M.acceptCount (t + 1) (Cfg.init M.initial (enc a)) =
      M₁'.acceptCount t (Cfg.init M₁'.initial (enc a)) +
      M₂'.acceptCount t (Cfg.init M₂'.initial (enc a)) at hbc
  have he₁ := MultiTapeCTM.branchCount_extendTapes M₁ e₁ (enc a) t (· == [true])
  have he₂ := MultiTapeCTM.branchCount_extendTapes M₂ e₂ (enc a) t (· == [true])
  change M₁'.acceptCount t (Cfg.init M₁'.initial (enc a)) =
      M₁.acceptCount t (Cfg.init M₁.initial (enc a)) at he₁
  change M₂'.acceptCount t (Cfg.init M₂'.initial (enc a)) =
      M₂.acceptCount t (Cfg.init M₂.initial (enc a)) at he₂
  have hb₁ := ht₁.branchCount_eq (le_max_left t₁ t₂) (· == [true])
  have hb₂ := ht₂.branchCount_eq (le_max_right t₁ t₂) (· == [true])
  change M₁.acceptCount t (Cfg.init M₁.initial (enc a)) =
      M₁.acceptCount t₁ (Cfg.init M₁.initial (enc a)) at hb₁
  change M₂.acceptCount t (Cfg.init M₂.initial (enc a)) =
      M₂.acceptCount t₂ (Cfg.init M₂.initial (enc a)) at hb₂
  rw [hbc, he₁, he₂, hb₁, hb₂, ← ha₁, ← ha₂]

/-- Nonnegative cast of a `SharpL` function lies in `GapL`. -/
theorem GapL_natCast_mem {enc : α ↪ List Bool} {f : α → ℕ} (hf : f ∈ SharpL enc) :
    (fun a => (f a : ℤ)) ∈ GapL enc :=
  ⟨f, hf, 0, SharpL_zero_mem enc, fun _ => by simp⟩

/-- The zero function lies in `GapL`. -/
theorem GapL_zero_mem (enc : α ↪ List Bool) : (0 : α → ℤ) ∈ GapL enc :=
  ⟨0, SharpL_zero_mem enc, 0, SharpL_zero_mem enc, fun _ => rfl⟩

/-- The constant-one function lies in `GapL`. -/
theorem GapL_one_mem (enc : α ↪ List Bool) : (1 : α → ℤ) ∈ GapL enc :=
  ⟨1, SharpL_one_mem enc, 0, SharpL_zero_mem enc, fun _ => rfl⟩

/-- `GapL` is closed under negation. -/
theorem GapL_neg_mem {enc : α ↪ List Bool} {g : α → ℤ} (hg : g ∈ GapL enc) :
    (-g) ∈ GapL enc := by
  obtain ⟨f₁, hf₁, f₂, hf₂, h⟩ := hg
  exact ⟨f₂, hf₂, f₁, hf₁, fun a => by simp [h a]⟩

/-- `GapL` is closed under pointwise addition. -/
theorem GapL_add_mem {enc : α ↪ List Bool} {g₁ g₂ : α → ℤ}
    (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) : g₁ + g₂ ∈ GapL enc := by
  obtain ⟨p₁, hp₁, n₁, hn₁, h₁⟩ := hg₁
  obtain ⟨p₂, hp₂, n₂, hn₂, h₂⟩ := hg₂
  refine ⟨p₁ + p₂, SharpL_add_mem hp₁ hp₂, n₁ + n₂, SharpL_add_mem hn₁ hn₂, fun a => ?_⟩
  simp only [Pi.add_apply, Nat.cast_add, h₁ a, h₂ a]
  ring

/-- `GapL` is closed under pointwise subtraction. -/
theorem GapL_sub_mem {enc : α ↪ List Bool} {g₁ g₂ : α → ℤ}
    (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) : g₁ - g₂ ∈ GapL enc := by
  rw [sub_eq_add_neg]
  exact GapL_add_mem hg₁ (GapL_neg_mem hg₂)

/-- `UL ⊆ SPL`: every unambiguous logspace language has its `{0, 1}` indicator
in `SharpL ⊆ GapL`. -/
theorem UL_subset_SPL (enc : α ↪ List Bool) : UL enc ⊆ SPL enc := by
  rintro A ⟨f, hf, hle, hA⟩
  refine ⟨fun a => (f a : ℤ), GapL_natCast_mem hf, fun a => ?_, fun a => ?_⟩
  · have := hle a
    rcases (show f a = 0 ∨ f a = 1 by omega) with h | h <;> simp [h]
  · have := hle a
    dsimp only
    rw [hA a]
    omega

/-- `NL ⊆ SPL`, via Hoza's `NL = UL` theorem (`NL_subset_UL`). -/
theorem NL_subset_SPL (enc : α ↪ List Bool) : NL enc ⊆ SPL enc :=
  fun _ hA => UL_subset_SPL enc (NL_subset_UL hA)

/-- `L ⊆ SPL`. -/
theorem L_subset_SPL (enc : α ↪ List Bool) : L enc ⊆ SPL enc :=
  fun _ hA => NL_subset_SPL enc (L_subset_NL hA)

/-- The empty language belongs to `SPL`. -/
theorem empty_mem_SPL (enc : α ↪ List Bool) : (∅ : Set α) ∈ SPL enc :=
  ⟨0, GapL_zero_mem enc, fun _ => Or.inl rfl, fun _ => by simp⟩

/-- The universal language belongs to `SPL`. -/
theorem univ_mem_SPL (enc : α ↪ List Bool) : (Set.univ : Set α) ∈ SPL enc :=
  ⟨1, GapL_one_mem enc, fun _ => Or.inr rfl, fun _ => by simp⟩

/-- `SPL` is closed under complementation (`g ↦ 1 - g`). -/
theorem compl_mem_SPL {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ SPL enc) :
    Aᶜ ∈ SPL enc := by
  obtain ⟨g, hg, h01, hmem⟩ := hA
  refine ⟨1 - g, GapL_sub_mem (GapL_one_mem enc) hg, fun a => ?_, fun a => ?_⟩
  · rcases h01 a with h | h <;> simp [h]
  · rcases h01 a with h | h <;> simp [hmem a, h]

/-- `SPL ⊆ ModL 2` (`⊕L`): a `{0, 1}` gap `f₁ - f₂` equals `1` iff `f₁ + f₂` is odd. -/
theorem SPL_subset_ModL_two (enc : α ↪ List Bool) : SPL enc ⊆ ModL 2 enc := by
  rintro A ⟨g, ⟨f₁, hf₁, f₂, hf₂, hg⟩, h01, hmem⟩
  rw [mem_ModL_two]
  refine ⟨f₁ + f₂, SharpL_add_mem hf₁ hf₂, fun a => ?_⟩
  rw [hmem a, hg a]
  rcases h01 a with h | h <;> rw [hg a] at h <;> simp only [Pi.add_apply]
  · have heq : f₁ a = f₂ a := by omega
    rw [heq]
    constructor
    · intro h1; omega
    · intro hodd
      exfalso
      exact (Nat.not_odd_iff_even.mpr ⟨f₂ a, by omega⟩) hodd
  · have hsucc : f₁ a = f₂ a + 1 := by omega
    rw [hsucc]
    constructor
    · intro _; exact ⟨f₂ a, by ring⟩
    · intro _; omega

end GapLSPL

end Cslib.Complexity
