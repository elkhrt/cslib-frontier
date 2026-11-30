/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Bisimulation

import Mathlib.Logic.Relation

/-!
# Asynchronous Channel Process Calculus and Weak Bisimilarity

This module formalizes an asynchronous value-passing channel-based process calculus over
`Cslib.LTS`, together with strong and weak bisimilarity (`Cslib.LTS.HomBisimilarity` and
`Cslib.LTS.HomWeakBisimilarity`), an up-to-strong-bisimilarity proof principle for weak
bisimulations, congruence of weak bisimilarity under parallel composition and channel restriction,
and structural equivalences.

## Main definitions

* `CslibFrontier.Languages.AsyncChannel.Act`: visible send/receive channel actions and `τ`.
* `CslibFrontier.Languages.AsyncChannel.Proc`: asynchronous processes (`nil`, `send`, `recv`,
  `par`, `res`, `rep`).
* `CslibFrontier.Languages.AsyncChannel.Proc.Tr`,
  `CslibFrontier.Languages.AsyncChannel.Proc.lts`: labelled transition relation and `Cslib.LTS`
  instance.
* `CslibFrontier.Languages.AsyncChannel.Proc.StrongBisim`,
  `CslibFrontier.Languages.AsyncChannel.Proc.WeakBisim`: strong and weak bisimilarity on
  `Proc.lts`.
* `CslibFrontier.Languages.AsyncChannel.Proc.FreeIn`: free channel occurrence in a process.
* `CslibFrontier.Languages.AsyncChannel.IsSWBisimulationUpToStrong`: single-transition weak
  bisimulation up to strong bisimilarity.

## Main results

* `CslibFrontier.Languages.AsyncChannel.IsSWBisimulationUpToStrong.le_weakBisimilarity`:
  soundness of weak bisimulations up to strong bisimilarity.
* `CslibFrontier.Languages.AsyncChannel.Proc.weakBisim_congr_par`,
  `CslibFrontier.Languages.AsyncChannel.Proc.weakBisim_congr_res`: congruence of weak
  bisimilarity with respect to parallel composition and channel restriction.
* `CslibFrontier.Languages.AsyncChannel.Proc.bisim_par_nil`, `bisim_par_comm`,
  `bisim_par_assoc`, `bisim_rep_unfold`, `bisim_rep_par_rep`, `bisim_res_swap`,
  `bisim_res_par_fresh`: structural strong bisimilarities.
-/

public section

namespace CslibFrontier.Languages.AsyncChannel


open Cslib.LTS

universe u v

section UpToStrong

/-- Lifting a strong bisimilarity across saturated `τ`-transitions. -/
theorem bisimilarity_follow_τSTr {State : Type u} {Label : Type v}
    [Cslib.HasTau Label] {lts : Cslib.LTS State Label} {s₁ s₂ s₁' : State}
    (hbis : s₁ ~[lts] s₂) (hτ : lts.τSTr s₁ s₁') :
    ∃ s₂', lts.τSTr s₂ s₂' ∧ s₁' ~[lts] s₂' := by
  induction hτ with
  | refl => exact ⟨s₂, .refl, hbis⟩
  | tail _ hstep ih =>
    obtain ⟨s₂', hτ₂, hbis'⟩ := ih
    obtain ⟨s₂'', hstep₂, hbis''⟩ := hbis'.follow_fst hstep
    exact ⟨s₂'', .tail hτ₂ hstep₂, hbis''⟩

/-- Lifting a strong bisimilarity across saturated transitions. -/
theorem bisimilarity_follow_sTr {State : Type u} {Label : Type v}
    [Cslib.HasTau Label] {lts : Cslib.LTS State Label} {s₁ s₂ s₁' : State} {μ : Label}
    (hbis : s₁ ~[lts] s₂) (hstr : lts.STr s₁ μ s₁') :
    ∃ s₂', lts.STr s₂ μ s₂' ∧ s₁' ~[lts] s₂' := by
  cases hstr with
  | refl => exact ⟨s₂, .refl, hbis⟩
  | tr hτ₁ htr hτ₂ =>
    obtain ⟨t₁, ht₁, hbis₁⟩ := bisimilarity_follow_τSTr hbis hτ₁
    obtain ⟨t₂, ht₂, hbis₂⟩ := hbis₁.follow_fst htr
    obtain ⟨s₂', ht₃, hbis₃⟩ := bisimilarity_follow_τSTr hbis₂ hτ₂
    exact ⟨s₂', .tr ht₁ ht₂ ht₃, hbis₃⟩

/-- A single-step weak bisimulation up to strong bisimilarity (`UpToHomBisimilarity lts lts r`).
-/
@[expose] def IsSWBisimulationUpToStrong {State : Type u} {Label : Type v}
    [Cslib.HasTau Label] (lts : Cslib.LTS State Label) (r : State → State → Prop) : Prop :=
  ∀ ⦃s₁ s₂⦄, r s₁ s₂ → ∀ μ,
    (∀ s₁', lts.Tr s₁ μ s₁' →
      ∃ s₂', lts.STr s₂ μ s₂' ∧ UpToHomBisimilarity lts lts r s₁' s₂') ∧
    (∀ s₂', lts.Tr s₂ μ s₂' →
      ∃ s₁', lts.STr s₁ μ s₁' ∧ UpToHomBisimilarity lts lts r s₁' s₂')

/-- Soundness of single-step weak bisimulation up to strong bisimilarity. -/
theorem IsSWBisimulationUpToStrong.isSWBisimulation {State : Type u} {Label : Type v}
    [Cslib.HasTau Label] {lts : Cslib.LTS State Label} {r : State → State → Prop}
    (hr : IsSWBisimulationUpToStrong lts r) :
    IsSWBisimulation lts lts (UpToHomBisimilarity lts lts r) := by
  intro s₁ s₂ ⟨t₁, h₁, t₂, hrel, h₂⟩ μ
  constructor
  · intro s₁' htr
    obtain ⟨t₁', htrt₁, h₁'⟩ := h₁.follow_fst htr
    obtain ⟨t₂', hstrt₂, a₁, ha₁, a₂, harela, ha₂⟩ := (hr hrel μ).1 t₁' htrt₁
    obtain ⟨s₂', hstrs₂, h₂'⟩ := bisimilarity_follow_sTr h₂ hstrt₂
    exact ⟨s₂', hstrs₂, ⟨a₁, h₁'.trans ha₁, a₂, harela, ha₂.trans h₂'⟩⟩
  · intro s₂' htr
    obtain ⟨t₂', htrt₂, h₂'⟩ := h₂.follow_snd htr
    obtain ⟨t₁', hstrt₁, a₁, ha₁, a₂, harela, ha₂⟩ := (hr hrel μ).2 t₂' htrt₂
    obtain ⟨s₁', hstrs₁, h₁'⟩ := bisimilarity_follow_sTr h₁.symm hstrt₁
    exact ⟨s₁', hstrs₁, ⟨a₁, h₁'.symm.trans ha₁, a₂, harela, ha₂.trans h₂'⟩⟩

/-- Any relation that is a single-step weak bisimulation up to strong bisimilarity is contained
in homogeneous weak bisimilarity. -/
theorem IsSWBisimulationUpToStrong.le_weakBisimilarity {State : Type u} {Label : Type v}
    [Cslib.HasTau Label] {lts : Cslib.LTS State Label} {r : State → State → Prop}
    (hr : IsSWBisimulationUpToStrong lts r) {s₁ s₂ : State} (hrel : r s₁ s₂) :
    s₁ ≈[lts] s₂ :=
  ⟨UpToHomBisimilarity lts lts r,
    ⟨s₁, HomBisimilarity.refl s₁, s₂, hrel, HomBisimilarity.refl s₂⟩,
    hr.isSWBisimulation.isWeakBisimulation⟩

/-- Strong bisimilarity implies weak bisimilarity in any `LTS` with `τ`. -/
theorem bisimilarity_le_weakBisimilarity {State : Type u} {Label : Type v}
    [Cslib.HasTau Label] {lts : Cslib.LTS State Label} {s₁ s₂ : State}
    (h : s₁ ~[lts] s₂) : s₁ ≈[lts] s₂ := by
  obtain ⟨r, hrel, hbis⟩ := h
  refine ⟨r, hrel, IsSWBisimulation.isWeakBisimulation ?_⟩
  intro x y hxy μ
  exact ⟨fun x' hx => let ⟨y', hy, hr'⟩ := hbis.follow_fst hxy hx; ⟨y', .single hy, hr'⟩,
    fun y' hy => let ⟨x', hx, hr'⟩ := hbis.follow_snd hxy hy; ⟨x', .single hx, hr'⟩⟩

end UpToStrong

/-- Transition labels for the asynchronous channel process calculus. -/
inductive Act (Chan : Type u) (Val : Type v) : Type (max u v) where
  /-- Sending value `v` on channel `a`. -/
  | send (a : Chan) (v : Val)
  /-- Receiving value `v` on channel `a`. -/
  | recv (a : Chan) (v : Val)
  /-- Internal silent synchronization action `τ`. -/
  | τ
  deriving DecidableEq

namespace Act

/-- Dual actions capable of synchronizing on the same channel and value. -/
inductive Co {Chan : Type u} {Val : Type v} : Act Chan Val → Act Chan Val → Prop where
  /-- A send action synchronizes with the matching receive action. -/
  | sr (a : Chan) (v : Val) : Co (send a v) (recv a v)
  /-- A receive action synchronizes with the matching send action. -/
  | rs (a : Chan) (v : Val) : Co (recv a v) (send a v)

/-- Predicate stating that an action does not occur on channel `a`. -/
@[expose] def NotOn {Chan : Type u} {Val : Type v} (a : Chan) : Act Chan Val → Prop
  | send b _ => b ≠ a
  | recv b _ => b ≠ a
  | τ => True

@[simp]
theorem notOn_τ {Chan : Type u} {Val : Type v} (a : Chan) :
    (τ : Act Chan Val).NotOn a := trivial

@[simp]
theorem notOn_send {Chan : Type u} {Val : Type v} (a b : Chan) (v : Val) :
    (send b v : Act Chan Val).NotOn a ↔ b ≠ a := Iff.rfl

@[simp]
theorem notOn_recv {Chan : Type u} {Val : Type v} (a b : Chan) (v : Val) :
    (recv b v : Act Chan Val).NotOn a ↔ b ≠ a := Iff.rfl

theorem Co.symm {Chan : Type u} {Val : Type v} {μ μ' : Act Chan Val}
    (h : Co μ μ') : Co μ' μ := by
  cases h with
  | sr a v => exact rs a v
  | rs a v => exact sr a v

theorem Co.ne_τ_left {Chan : Type u} {Val : Type v} {μ μ' : Act Chan Val}
    (h : Co μ μ') : μ ≠ τ := by
  cases h <;> simp

theorem Co.ne_τ_right {Chan : Type u} {Val : Type v} {μ μ' : Act Chan Val}
    (h : Co μ μ') : μ' ≠ τ :=
  h.symm.ne_τ_left

end Act

/-- `HasTau` instance on `Act` exposing `Act.τ`. -/
instance instHasTauAct {Chan : Type u} {Val : Type v} : Cslib.HasTau (Act Chan Val) where
  τ := Act.τ

@[simp]
theorem act_hasTau_eq {Chan : Type u} {Val : Type v} :
    (Cslib.HasTau.τ : Act Chan Val) = Act.τ := rfl

/-- Asynchronous channel processes (the `Þ`-calculus fragment). -/
inductive Proc (Chan : Type u) (Val : Type v) : Type (max u v) where
  /-- The stop process `0`, performing no actions. -/
  | nil : Proc Chan Val
  /-- Asynchronous send of `v` on channel `a`. -/
  | send (a : Chan) (v : Val) : Proc Chan Val
  /-- Receive on channel `a` with value-indexed continuation `f`. -/
  | recv (a : Chan) (f : Val → Proc Chan Val) : Proc Chan Val
  /-- Parallel composition `P ∥ Q`. -/
  | par (p q : Proc Chan Val) : Proc Chan Val
  /-- Channel restriction `νa. P`. -/
  | res (a : Chan) (p : Proc Chan Val) : Proc Chan Val
  /-- Replication `!P`. -/
  | rep (p : Proc Chan Val) : Proc Chan Val

namespace Proc

/-- Single-step labelled transition relation for asynchronous channel processes. -/
inductive Tr {Chan : Type u} {Val : Type v} :
    Proc Chan Val → Act Chan Val → Proc Chan Val → Prop where
  | send {a : Chan} {v : Val} :
      Tr (.send a v) (.send a v) .nil
  | recv {a : Chan} {f : Val → Proc Chan Val} {v : Val} :
      Tr (.recv a f) (.recv a v) (f v)
  | parL {p p' q : Proc Chan Val} {μ : Act Chan Val} :
      Tr p μ p' → Tr (.par p q) μ (.par p' q)
  | parR {p q q' : Proc Chan Val} {μ : Act Chan Val} :
      Tr q μ q' → Tr (.par p q) μ (.par p q')
  | com {p p' q q' : Proc Chan Val} {μ μ' : Act Chan Val} :
      μ.Co μ' → Tr p μ p' → Tr q μ' q' → Tr (.par p q) .τ (.par p' q')
  | res {a : Chan} {p p' : Proc Chan Val} {μ : Act Chan Val} :
      μ.NotOn a → Tr p μ p' → Tr (.res a p) μ (.res a p')
  | rep {p p' : Proc Chan Val} {μ : Act Chan Val} :
      Tr p μ p' → Tr (.rep p) μ (.par p' (.rep p))
  | repCom {p p₁ p₂ : Proc Chan Val} {μ μ' : Act Chan Val} :
      μ.Co μ' → Tr p μ p₁ → Tr p μ' p₂ → Tr (.rep p) .τ (.par (.par p₁ p₂) (.rep p))

/-- Labelled transition system of asynchronous channel processes. -/
@[expose] def lts {Chan : Type u} {Val : Type v} : Cslib.LTS (Proc Chan Val) (Act Chan Val) where
  Tr := Tr

@[simp]
theorem lts_tr {Chan : Type u} {Val : Type v} {p q : Proc Chan Val} {μ : Act Chan Val} :
    (lts : Cslib.LTS (Proc Chan Val) (Act Chan Val)).Tr p μ q ↔ Tr p μ q := Iff.rfl

/-- Strong bisimilarity on `Proc.lts`. -/
abbrev StrongBisim {Chan : Type u} {Val : Type v} (p q : Proc Chan Val) : Prop :=
  HomBisimilarity (lts (Chan := Chan) (Val := Val)) p q

/-- Weak bisimilarity on `Proc.lts`. -/
abbrev WeakBisim {Chan : Type u} {Val : Type v} (p q : Proc Chan Val) : Prop :=
  HomWeakBisimilarity (lts (Chan := Chan) (Val := Val)) p q

/-- Infix notation for strong bisimilarity on `Proc`. -/
scoped infix:50 " ~ₚ " => StrongBisim

/-- Infix notation for weak bisimilarity on `Proc`. -/
scoped infix:50 " ≈ₚ " => WeakBisim

/-- Reflexivity of strong bisimilarity on `Proc`. -/
@[refl]
theorem strongBisim_refl {Chan : Type u} {Val : Type v} (p : Proc Chan Val) : p ~ₚ p :=
  HomBisimilarity.refl p

/-- Symmetry of strong bisimilarity on `Proc`. -/
@[symm]
theorem strongBisim_symm {Chan : Type u} {Val : Type v} {p q : Proc Chan Val}
    (h : p ~ₚ q) : q ~ₚ p :=
  Bisimilarity.symm h

/-- Transitivity of strong bisimilarity on `Proc`. -/
theorem strongBisim_trans {Chan : Type u} {Val : Type v} {p q r : Proc Chan Val}
    (h₁ : p ~ₚ q) (h₂ : q ~ₚ r) : p ~ₚ r :=
  Bisimilarity.trans h₁ h₂

/-- Reflexivity of weak bisimilarity on `Proc`. -/
@[refl]
theorem weakBisim_refl {Chan : Type u} {Val : Type v} (p : Proc Chan Val) : p ≈ₚ p :=
  HomWeakBisimilarity.refl p

/-- Symmetry of weak bisimilarity on `Proc`. -/
@[symm]
theorem weakBisim_symm {Chan : Type u} {Val : Type v} {p q : Proc Chan Val}
    (h : p ≈ₚ q) : q ≈ₚ p :=
  WeakBisimilarity.symm h

/-- Transitivity of weak bisimilarity on `Proc`. -/
theorem weakBisim_trans {Chan : Type u} {Val : Type v} {p q r : Proc Chan Val}
    (h₁ : p ≈ₚ q) (h₂ : q ≈ₚ r) : p ≈ₚ r :=
  WeakBisimilarity.trans h₁ h₂

/-- Strong bisimilarity implies weak bisimilarity on `Proc`. -/
theorem weakBisim_of_strong {Chan : Type u} {Val : Type v} {p q : Proc Chan Val}
    (h : p ~ₚ q) : p ≈ₚ q :=
  bisimilarity_le_weakBisimilarity h

/-- `Trans` support for strong bisimilarity on `Proc`. -/
scoped instance instTransStrongBisim {Chan : Type u} {Val : Type v} :
    Trans (StrongBisim (Chan := Chan) (Val := Val)) StrongBisim StrongBisim where
  trans := strongBisim_trans

/-- `Trans` support for weak bisimilarity on `Proc`. -/
scoped instance instTransWeakBisim {Chan : Type u} {Val : Type v} :
    Trans (WeakBisim (Chan := Chan) (Val := Val)) WeakBisim WeakBisim where
  trans := weakBisim_trans

/-- `Trans` support mixing strong then weak bisimilarity on `Proc`. -/
scoped instance instTransStrongWeakBisim {Chan : Type u} {Val : Type v} :
    Trans (StrongBisim (Chan := Chan) (Val := Val)) WeakBisim WeakBisim where
  trans h₁ h₂ := (weakBisim_of_strong h₁).trans h₂

/-- `Trans` support mixing weak then strong bisimilarity on `Proc`. -/
scoped instance instTransWeakStrongBisim {Chan : Type u} {Val : Type v} :
    Trans (WeakBisim (Chan := Chan) (Val := Val)) StrongBisim WeakBisim where
  trans h₁ h₂ := h₁.trans (weakBisim_of_strong h₂)

section FreeChannels

/-- Channel `a` may occur unguarded/free in process `p`. -/
inductive FreeIn {Chan : Type u} {Val : Type v} (a : Chan) : Proc Chan Val → Prop where
  | send (v : Val) : FreeIn a (.send a v)
  | recvHead (f : Val → Proc Chan Val) : FreeIn a (.recv a f)
  | recvCont {b : Chan} {f : Val → Proc Chan Val} (v : Val) :
      FreeIn a (f v) → FreeIn a (.recv b f)
  | parL {p q : Proc Chan Val} : FreeIn a p → FreeIn a (.par p q)
  | parR {p q : Proc Chan Val} : FreeIn a q → FreeIn a (.par p q)
  | res {b : Chan} {p : Proc Chan Val} : b ≠ a → FreeIn a p → FreeIn a (.res b p)
  | rep {p : Proc Chan Val} : FreeIn a p → FreeIn a (.rep p)

theorem not_freeIn_nil {Chan : Type u} {Val : Type v} (a : Chan) :
    ¬ FreeIn a (.nil : Proc Chan Val) := by
  intro h
  cases h

theorem not_freeIn_par_iff {Chan : Type u} {Val : Type v} (a : Chan) (p q : Proc Chan Val) :
    ¬ FreeIn a (.par p q) ↔ ¬ FreeIn a p ∧ ¬ FreeIn a q := by
  constructor
  · intro h
    exact ⟨fun hp => h (.parL hp), fun hq => h (.parR hq)⟩
  · rintro ⟨hp, hq⟩ (_ | _ | _) <;> [exact hp ‹_›; exact hq ‹_›]

theorem not_freeIn_res_self {Chan : Type u} {Val : Type v} (a : Chan) (p : Proc Chan Val) :
    ¬ FreeIn a (.res a p) := by
  intro h
  cases h with
  | res hne _ => exact hne rfl

theorem not_freeIn_res_of_not_freeIn {Chan : Type u} {Val : Type v} {a b : Chan}
    {p : Proc Chan Val} (h : ¬ FreeIn a p) : ¬ FreeIn a (.res b p) := by
  intro hr
  cases hr with
  | res _ hp => exact h hp

theorem not_freeIn_rep_iff {Chan : Type u} {Val : Type v} (a : Chan) (p : Proc Chan Val) :
    ¬ FreeIn a (.rep p) ↔ ¬ FreeIn a p := by
  constructor
  · intro h hp
    exact h (.rep hp)
  · intro h hr
    cases hr with
    | rep hp => exact h hp

theorem notOn_and_not_freeIn_of_tr {Chan : Type u} {Val : Type v} {a : Chan}
    {p q : Proc Chan Val} {μ : Act Chan Val} (hf : ¬ FreeIn a p) (htr : Tr p μ q) :
    μ.NotOn a ∧ ¬ FreeIn a q := by
  induction htr with
  | @send b v =>
    refine ⟨?_, not_freeIn_nil a⟩
    intro heq
    subst heq
    exact hf (.send v)
  | @recv b f v =>
    refine ⟨?_, fun h => hf (.recvCont v h)⟩
    intro heq
    subst heq
    exact hf (.recvHead f)
  | parL htr ih =>
    have hfp : ¬ FreeIn a _ := fun h => hf (.parL h)
    have hfq : ¬ FreeIn a _ := fun h => hf (.parR h)
    obtain ⟨hnot, hfp'⟩ := ih hfp
    exact ⟨hnot, (not_freeIn_par_iff a _ _).mpr ⟨hfp', hfq⟩⟩
  | parR htr ih =>
    have hfp : ¬ FreeIn a _ := fun h => hf (.parL h)
    have hfq : ¬ FreeIn a _ := fun h => hf (.parR h)
    obtain ⟨hnot, hfq'⟩ := ih hfq
    exact ⟨hnot, (not_freeIn_par_iff a _ _).mpr ⟨hfp, hfq'⟩⟩
  | com _ htr₁ htr₂ ih₁ ih₂ =>
    have hfp : ¬ FreeIn a _ := fun h => hf (.parL h)
    have hfq : ¬ FreeIn a _ := fun h => hf (.parR h)
    exact ⟨trivial, (not_freeIn_par_iff a _ _).mpr ⟨(ih₁ hfp).2, (ih₂ hfq).2⟩⟩
  | @res b _ _ _ hnot _ ih =>
    by_cases hba : b = a
    · subst hba
      exact ⟨hnot, not_freeIn_res_self b _⟩
    · have hfb : ¬ FreeIn a _ := fun h => hf (.res hba h)
      obtain ⟨hnota, hfb'⟩ := ih hfb
      exact ⟨hnota, not_freeIn_res_of_not_freeIn hfb'⟩
  | rep htr ih =>
    have hfp : ¬ FreeIn a _ := fun h => hf (.rep h)
    obtain ⟨hnot, hfp'⟩ := ih hfp
    exact ⟨hnot, (not_freeIn_par_iff a _ _).mpr ⟨hfp', hf⟩⟩
  | repCom _ htr₁ htr₂ ih₁ ih₂ =>
    have hfp : ¬ FreeIn a _ := fun h => hf (.rep h)
    exact ⟨trivial, (not_freeIn_par_iff a _ _).mpr
      ⟨(not_freeIn_par_iff a _ _).mpr ⟨(ih₁ hfp).2, (ih₂ hfp).2⟩, hf⟩⟩

end FreeChannels

section BisimulationLaws

variable {Chan : Type u} {Val : Type v}

private inductive ParNilRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (p : Proc Chan Val) : ParNilRel (.par p .nil) p

/-- `P ∥ 0 ~ P`. -/
theorem bisim_par_nil (p : Proc Chan Val) : p.par .nil ~ₚ p := by
  refine ⟨ParNilRel, .mk p, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk p =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL h => exact ⟨_, h, .mk _⟩
      | parR h => cases h
      | com _ _ h => cases h
    · intro p' htr
      exact ⟨.par p' .nil, .parL htr, .mk p'⟩

private inductive ParCommRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (p q : Proc Chan Val) : ParCommRel (.par p q) (.par q p)

/-- `P ∥ Q ~ Q ∥ P`. -/
theorem bisim_par_comm (p q : Proc Chan Val) : p.par q ~ₚ q.par p := by
  refine ⟨ParCommRel, .mk p q, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk p q =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL h => exact ⟨.par q _, .parR h, .mk _ _⟩
      | parR h => exact ⟨.par _ p, .parL h, .mk _ _⟩
      | com hco h₁ h₂ => exact ⟨.par _ _, .com hco.symm h₂ h₁, .mk _ _⟩
    · intro s₂' htr
      cases htr with
      | parL h => exact ⟨.par p _, .parR h, .mk _ _⟩
      | parR h => exact ⟨.par _ q, .parL h, .mk _ _⟩
      | com hco h₁ h₂ => exact ⟨.par _ _, .com hco.symm h₂ h₁, .mk _ _⟩

/-- `0 ∥ P ~ P`. -/
theorem bisim_nil_par (p : Proc Chan Val) : Proc.nil.par p ~ₚ p :=
  (bisim_par_comm .nil p).trans (bisim_par_nil p)

private inductive ParAssocRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (p q r : Proc Chan Val) : ParAssocRel (.par (.par p q) r) (.par p (.par q r))

/-- `(P ∥ Q) ∥ R ~ P ∥ (Q ∥ R)`. -/
theorem bisim_par_assoc (p q r : Proc Chan Val) :
    (p.par q).par r ~ₚ p.par (q.par r) := by
  refine ⟨ParAssocRel, .mk p q r, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk p q r =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL h =>
        cases h with
        | parL h₁ => exact ⟨_, .parL h₁, .mk _ _ _⟩
        | parR h₁ => exact ⟨_, .parR (.parL h₁), .mk _ _ _⟩
        | com hco h₁ h₂ => exact ⟨_, .com hco h₁ (.parL h₂), .mk _ _ _⟩
      | parR h => exact ⟨_, .parR (.parR h), .mk _ _ _⟩
      | com hco h₁ h₂ =>
        cases h₁ with
        | parL h₁' => exact ⟨_, .com hco h₁' (.parR h₂), .mk _ _ _⟩
        | parR h₁' => exact ⟨_, .parR (.com hco h₁' h₂), .mk _ _ _⟩
        | com _ _ _ => exact absurd rfl hco.ne_τ_left
    · intro s₂' htr
      cases htr with
      | parL h => exact ⟨_, .parL (.parL h), .mk _ _ _⟩
      | parR h =>
        cases h with
        | parL h₂ => exact ⟨_, .parL (.parR h₂), .mk _ _ _⟩
        | parR h₂ => exact ⟨_, .parR h₂, .mk _ _ _⟩
        | com hco h₁ h₂ => exact ⟨_, .com hco (.parR h₁) h₂, .mk _ _ _⟩
      | com hco h₁ h₂ =>
        cases h₂ with
        | parL h₂' => exact ⟨_, .parL (.com hco h₁ h₂'), .mk _ _ _⟩
        | parR h₂' => exact ⟨_, .com hco (.parL h₁) h₂', .mk _ _ _⟩
        | com _ _ _ => exact absurd rfl hco.ne_τ_right

private inductive ParCongrRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk {p q r : Proc Chan Val} : p ~ₚ q → ParCongrRel (.par p r) (.par q r)

/-- Congruence of strong bisimilarity in the left parallel operand. -/
theorem bisim_congr_par_left {p q : Proc Chan Val} (r : Proc Chan Val)
    (h : p ~ₚ q) : p.par r ~ₚ q.par r := by
  refine ⟨ParCongrRel, .mk h, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk hpq =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL h₁ =>
        obtain ⟨q', hq', h'⟩ := hpq.follow_fst h₁
        exact ⟨.par q' _, .parL hq', .mk h'⟩
      | parR h₂ => exact ⟨.par _ _, .parR h₂, .mk hpq⟩
      | com hco h₁ h₂ =>
        obtain ⟨q', hq', h'⟩ := hpq.follow_fst h₁
        exact ⟨.par q' _, .com hco hq' h₂, .mk h'⟩
    · intro s₂' htr
      cases htr with
      | parL h₁ =>
        obtain ⟨p', hp', h'⟩ := hpq.follow_snd h₁
        exact ⟨.par p' _, .parL hp', .mk h'⟩
      | parR h₂ => exact ⟨.par _ _, .parR h₂, .mk hpq⟩
      | com hco h₁ h₂ =>
        obtain ⟨p', hp', h'⟩ := hpq.follow_snd h₁
        exact ⟨.par p' _, .com hco hp' h₂, .mk h'⟩

/-- Congruence of strong bisimilarity in the right parallel operand. -/
theorem bisim_congr_par_right (p : Proc Chan Val) {q r : Proc Chan Val}
    (h : q ~ₚ r) : p.par q ~ₚ p.par r :=
  (bisim_par_comm p q).trans ((bisim_congr_par_left p h).trans (bisim_par_comm r p))

/-- Congruence of strong bisimilarity in both parallel operands. -/
theorem bisim_congr_par {p₁ p₂ q₁ q₂ : Proc Chan Val}
    (hp : p₁ ~ₚ p₂) (hq : q₁ ~ₚ q₂) : p₁.par q₁ ~ₚ p₂.par q₂ :=
  (bisim_congr_par_left q₁ hp).trans (bisim_congr_par_right p₂ hq)

private inductive ResCongrRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (a : Chan) {p q : Proc Chan Val} : p ~ₚ q → ResCongrRel (.res a p) (.res a q)

/-- Congruence of strong bisimilarity under channel restriction. -/
theorem bisim_congr_res (a : Chan) {p q : Proc Chan Val}
    (h : p ~ₚ q) : p.res a ~ₚ q.res a := by
  refine ⟨ResCongrRel, .mk a h, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk a hpq =>
    constructor
    · intro s₁' htr
      cases htr with
      | res hnot h₁ =>
        obtain ⟨q', hq', h'⟩ := hpq.follow_fst h₁
        exact ⟨.res a q', .res hnot hq', .mk a h'⟩
    · intro s₂' htr
      cases htr with
      | res hnot h₁ =>
        obtain ⟨p', hp', h'⟩ := hpq.follow_snd h₁
        exact ⟨.res a p', .res hnot hp', .mk a h'⟩

private inductive RepUnfoldRel : Proc Chan Val → Proc Chan Val → Prop where
  | refl (p : Proc Chan Val) : RepUnfoldRel p p
  | base (p : Proc Chan Val) : RepUnfoldRel (.rep p) (.par p (.rep p))
  | par {p₁ p₂ q₁ q₂ : Proc Chan Val} :
      RepUnfoldRel p₁ q₁ → RepUnfoldRel p₂ q₂ → RepUnfoldRel (.par p₁ p₂) (.par q₁ q₂)

private theorem repUnfoldRel_isBisimUpTo :
    IsBisimulationUpTo lts lts (RepUnfoldRel (Chan := Chan) (Val := Val)) := by
  intro s₁ s₂ hr μ
  induction hr generalizing μ with
  | refl p =>
    constructor
    · intro s₁' htr
      exact ⟨s₁', htr, ⟨_, .refl _, _, .refl _, .refl _⟩⟩
    · intro s₂' htr
      exact ⟨s₂', htr, ⟨_, .refl _, _, .refl _, .refl _⟩⟩
  | base p =>
    constructor
    · intro s₁' htr
      cases htr with
      | rep h => exact ⟨.par _ (.rep p), .parL h, ⟨_, .refl _, _, .refl _, .refl _⟩⟩
      | repCom hco h₁ h₂ =>
        refine ⟨.par _ (.par _ (.rep p)), .com hco h₁ (.rep h₂),
          ⟨_, bisim_par_assoc _ _ _, _, .refl _, .refl _⟩⟩
    · intro s₂' htr
      cases htr with
      | parL h => exact ⟨.par _ (.rep p), .rep h, ⟨_, .refl _, _, .refl _, .refl _⟩⟩
      | parR h =>
        cases h with
        | rep h' =>
          refine ⟨.par _ (.rep p), .rep h',
            ⟨_, .refl _, _, .par (.refl _) (.base p), ?_⟩⟩
          exact ((bisim_par_assoc _ _ _).symm.trans
            (bisim_congr_par_left _ (bisim_par_comm _ _))).trans
            (bisim_par_assoc _ _ _)
        | repCom hco h₁ h₂ =>
          refine ⟨.par (.par _ _) (.rep p), .repCom hco h₁ h₂,
            ⟨_, .refl _, _, .par (.refl _) (.base p), ?_⟩⟩
          exact ((bisim_par_assoc _ _ _).symm.trans
            (bisim_congr_par_left _ (bisim_par_comm _ _))).trans
            (bisim_par_assoc _ _ _)
      | com hco h₁ h₂ =>
        cases h₂ with
        | rep h₂' =>
          exact ⟨.par (.par _ _) (.rep p), .repCom hco h₁ h₂',
            ⟨_, bisim_par_assoc _ _ _, _, .refl _, .refl _⟩⟩
        | repCom _ _ _ => exact absurd rfl hco.ne_τ_right
  | par h₁ h₂ ih₁ ih₂ =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL hl =>
        obtain ⟨q₁', hq₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ μ).1 _ hl
        exact ⟨.par q₁' _, .parL hq₁',
          ⟨_, bisim_congr_par_left _ ha₁, _, .par hrel h₂, bisim_congr_par_left _ ha₂⟩⟩
      | parR hr' =>
        obtain ⟨q₂', hq₂', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₂ μ).1 _ hr'
        exact ⟨.par _ q₂', .parR hq₂',
          ⟨_, bisim_congr_par_right _ ha₁, _, .par h₁ hrel, bisim_congr_par_right _ ha₂⟩⟩
      | com hco hl hr' =>
        obtain ⟨q₁', hq₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ _).1 _ hl
        obtain ⟨q₂', hq₂', b₁, hb₁, b₂, hrel', hb₂⟩ := (ih₂ _).1 _ hr'
        exact ⟨.par q₁' q₂', .com hco hq₁' hq₂',
          ⟨_, bisim_congr_par ha₁ hb₁, _, .par hrel hrel', bisim_congr_par ha₂ hb₂⟩⟩
    · intro s₂' htr
      cases htr with
      | parL hl =>
        obtain ⟨p₁', hp₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ μ).2 _ hl
        exact ⟨.par p₁' _, .parL hp₁',
          ⟨_, bisim_congr_par_left _ ha₁, _, .par hrel h₂, bisim_congr_par_left _ ha₂⟩⟩
      | parR hr' =>
        obtain ⟨p₂', hp₂', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₂ μ).2 _ hr'
        exact ⟨.par _ p₂', .parR hp₂',
          ⟨_, bisim_congr_par_right _ ha₁, _, .par h₁ hrel, bisim_congr_par_right _ ha₂⟩⟩
      | com hco hl hr' =>
        obtain ⟨p₁', hp₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ _).2 _ hl
        obtain ⟨p₂', hp₂', b₁, hb₁, b₂, hrel', hb₂⟩ := (ih₂ _).2 _ hr'
        exact ⟨.par p₁' p₂', .com hco hp₁' hp₂',
          ⟨_, bisim_congr_par ha₁ hb₁, _, .par hrel hrel', bisim_congr_par ha₂ hb₂⟩⟩

/-- `!P ~ P ∥ !P`. -/
theorem bisim_rep_unfold (p : Proc Chan Val) : p.rep ~ₚ p.par p.rep :=
  repUnfoldRel_isBisimUpTo.le_bisimilarity _ _ (.base p)

private inductive RepParRepRel : Proc Chan Val → Proc Chan Val → Prop where
  | refl (p : Proc Chan Val) : RepParRepRel p p
  | base (p : Proc Chan Val) : RepParRepRel (.par (.rep p) (.rep p)) (.rep p)
  | par {p₁ p₂ q₁ q₂ : Proc Chan Val} :
      RepParRepRel p₁ q₁ → RepParRepRel p₂ q₂ → RepParRepRel (.par p₁ p₂) (.par q₁ q₂)

private theorem repParRepRel_isBisimUpTo :
    IsBisimulationUpTo lts lts (RepParRepRel (Chan := Chan) (Val := Val)) := by
  intro s₁ s₂ hr μ
  induction hr generalizing μ with
  | refl p =>
    constructor
    · intro s₁' htr
      exact ⟨s₁', htr, ⟨_, .refl _, _, .refl _, .refl _⟩⟩
    · intro s₂' htr
      exact ⟨s₂', htr, ⟨_, .refl _, _, .refl _, .refl _⟩⟩
  | base p =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL hl =>
        cases hl with
        | rep h =>
          refine ⟨.par _ (.rep p), .rep h,
            ⟨_, bisim_par_assoc _ _ _, _, .par (.refl _) (.base p), .refl _⟩⟩
        | repCom hco h₁ h₂ =>
          refine ⟨.par (.par _ _) (.rep p), .repCom hco h₁ h₂,
            ⟨_, bisim_par_assoc _ _ _, _, .par (.refl _) (.base p), .refl _⟩⟩
      | parR hr' =>
        cases hr' with
        | rep h =>
          refine ⟨.par _ (.rep p), .rep h,
            ⟨_, (bisim_par_comm _ _).trans (bisim_par_assoc _ _ _), _,
              .par (.refl _) (.base p), .refl _⟩⟩
        | repCom hco h₁ h₂ =>
          refine ⟨.par (.par _ _) (.rep p), .repCom hco h₁ h₂,
            ⟨_, (bisim_par_comm _ _).trans (bisim_par_assoc _ _ _), _,
              .par (.refl _) (.base p), .refl _⟩⟩
      | com hco hl hr' =>
        cases hl with
        | rep h₁ =>
          cases hr' with
          | rep h₂ =>
            refine ⟨.par (.par _ _) (.rep p), .repCom hco h₁ h₂,
              ⟨_, ?_, _, .par (.refl _) (.base p), .refl _⟩⟩
            calc
              _ ~ₚ Proc.par _ (.par (.rep p) (.par _ (.rep p))) := bisim_par_assoc _ _ _
              _ ~ₚ Proc.par _ (.par (.par _ (.rep p)) (.rep p)) :=
                bisim_congr_par_right _ (bisim_par_comm _ _)
              _ ~ₚ Proc.par _ (.par _ (.par (.rep p) (.rep p))) :=
                bisim_congr_par_right _ (bisim_par_assoc _ _ _)
              _ ~ₚ _ := (bisim_par_assoc _ _ _).symm
          | repCom _ _ _ => exact absurd rfl hco.ne_τ_right
        | repCom _ _ _ => exact absurd rfl hco.ne_τ_left
    · intro s₂' htr
      cases htr with
      | rep h =>
        exact ⟨.par (.par _ (.rep p)) (.rep p), .parL (.rep h),
          ⟨_, bisim_par_assoc _ _ _, _, .par (.refl _) (.base p), .refl _⟩⟩
      | repCom hco h₁ h₂ =>
        exact ⟨.par (.par (.par _ _) (.rep p)) (.rep p), .parL (.repCom hco h₁ h₂),
          ⟨_, bisim_par_assoc _ _ _, _, .par (.refl _) (.base p), .refl _⟩⟩
  | par h₁ h₂ ih₁ ih₂ =>
    constructor
    · intro s₁' htr
      cases htr with
      | parL hl =>
        obtain ⟨q₁', hq₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ μ).1 _ hl
        exact ⟨.par q₁' _, .parL hq₁',
          ⟨_, bisim_congr_par_left _ ha₁, _, .par hrel h₂, bisim_congr_par_left _ ha₂⟩⟩
      | parR hr' =>
        obtain ⟨q₂', hq₂', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₂ μ).1 _ hr'
        exact ⟨.par _ q₂', .parR hq₂',
          ⟨_, bisim_congr_par_right _ ha₁, _, .par h₁ hrel, bisim_congr_par_right _ ha₂⟩⟩
      | com hco hl hr' =>
        obtain ⟨q₁', hq₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ _).1 _ hl
        obtain ⟨q₂', hq₂', b₁, hb₁, b₂, hrel', hb₂⟩ := (ih₂ _).1 _ hr'
        exact ⟨.par q₁' q₂', .com hco hq₁' hq₂',
          ⟨_, bisim_congr_par ha₁ hb₁, _, .par hrel hrel', bisim_congr_par ha₂ hb₂⟩⟩
    · intro s₂' htr
      cases htr with
      | parL hl =>
        obtain ⟨p₁', hp₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ μ).2 _ hl
        exact ⟨.par p₁' _, .parL hp₁',
          ⟨_, bisim_congr_par_left _ ha₁, _, .par hrel h₂, bisim_congr_par_left _ ha₂⟩⟩
      | parR hr' =>
        obtain ⟨p₂', hp₂', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₂ μ).2 _ hr'
        exact ⟨.par _ p₂', .parR hp₂',
          ⟨_, bisim_congr_par_right _ ha₁, _, .par h₁ hrel, bisim_congr_par_right _ ha₂⟩⟩
      | com hco hl hr' =>
        obtain ⟨p₁', hp₁', a₁, ha₁, a₂, hrel, ha₂⟩ := (ih₁ _).2 _ hl
        obtain ⟨p₂', hp₂', b₁, hb₁, b₂, hrel', hb₂⟩ := (ih₂ _).2 _ hr'
        exact ⟨.par p₁' p₂', .com hco hp₁' hp₂',
          ⟨_, bisim_congr_par ha₁ hb₁, _, .par hrel hrel', bisim_congr_par ha₂ hb₂⟩⟩

/-- `!P ∥ !P ~ !P`. -/
theorem bisim_rep_par_rep (p : Proc Chan Val) : p.rep.par p.rep ~ₚ p.rep :=
  repParRepRel_isBisimUpTo.le_bisimilarity _ _ (.base p)

private inductive ResNilRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (a : Chan) : ResNilRel (.res a .nil) .nil

/-- `νa. 0 ~ 0`. -/
theorem bisim_res_nil (a : Chan) : (Proc.nil : Proc Chan Val).res a ~ₚ .nil := by
  refine ⟨ResNilRel, .mk a, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk a =>
    constructor
    · intro _ htr
      cases htr with
      | res _ h => cases h
    · intro _ htr
      cases htr

private inductive ResSwapRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (a b : Chan) (p : Proc Chan Val) : ResSwapRel (.res a (.res b p)) (.res b (.res a p))

/-- `νa. νb. P ~ νb. νa. P`. -/
theorem bisim_res_swap (a b : Chan) (p : Proc Chan Val) :
    (p.res b).res a ~ₚ (p.res a).res b := by
  refine ⟨ResSwapRel, .mk a b p, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk a b p =>
    constructor
    · intro _ htr
      cases htr with
      | res ha h =>
        cases h with
        | res hb hp => exact ⟨_, .res hb (.res ha hp), .mk a b _⟩
    · intro _ htr
      cases htr with
      | res hb h =>
        cases h with
        | res ha hp => exact ⟨_, .res ha (.res hb hp), .mk a b _⟩

private inductive ResParFreshRel (a : Chan) : Proc Chan Val → Proc Chan Val → Prop where
  | mk (p q : Proc Chan Val) :
      ¬ FreeIn a q → ResParFreshRel a (.res a (.par p q)) (.par (.res a p) q)

/-- Scope extrusion: if `a` does not occur free in `Q`, then `νa. (P ∥ Q) ~ (νa. P) ∥ Q`. -/
theorem bisim_res_par_fresh (a : Chan) {p q : Proc Chan Val} (hq : ¬ FreeIn a q) :
    (p.par q).res a ~ₚ (p.res a).par q := by
  refine ⟨ResParFreshRel a, .mk p q hq, ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk p q hq =>
    constructor
    · intro _ htr
      cases htr with
      | res hnot h =>
        cases h with
        | parL hp => exact ⟨_, .parL (.res hnot hp), .mk _ q hq⟩
        | parR hqtr =>
          have hq' := (notOn_and_not_freeIn_of_tr hq hqtr).2
          exact ⟨_, .parR hqtr, .mk p _ hq'⟩
        | @com _ _ _ _ μ₁ _ hco hp hqtr =>
          have ⟨hnotq, hq'⟩ := notOn_and_not_freeIn_of_tr hq hqtr
          have hnotp : μ₁.NotOn a := by
            cases hco <;> simpa using hnotq
          exact ⟨_, .com hco (.res hnotp hp) hqtr, .mk _ _ hq'⟩
    · intro _ htr
      cases htr with
      | parL h =>
        cases h with
        | res hnot hp => exact ⟨_, .res hnot (.parL hp), .mk _ q hq⟩
      | parR hqtr =>
        have ⟨hnotq, hq'⟩ := notOn_and_not_freeIn_of_tr hq hqtr
        exact ⟨_, .res hnotq (.parR hqtr), .mk p _ hq'⟩
      | com hco h hp =>
        cases h with
        | res _ hp' =>
          have hq' := (notOn_and_not_freeIn_of_tr hq hp).2
          exact ⟨_, .res trivial (.com hco hp' hp), .mk _ _ hq'⟩

/-- Symmetric scope extrusion: if `a` does not occur free in `P`, then
`νa. (P ∥ Q) ~ P ∥ (νa. Q)`. -/
theorem bisim_res_par_fresh_left (a : Chan) {p q : Proc Chan Val} (hp : ¬ FreeIn a p) :
    (p.par q).res a ~ₚ p.par (q.res a) :=
  (bisim_congr_res a (bisim_par_comm p q)).trans
    ((bisim_res_par_fresh a hp).trans (bisim_par_comm (.res a q) p))

end BisimulationLaws

section WeakBisimulationLaws

variable {Chan : Type u} {Val : Type v}

/-- Lift a saturated `τ`-transition through the left operand of `par`. -/
theorem parL_τSTr {p p' q : Proc Chan Val}
    (h : (lts : Cslib.LTS (Proc Chan Val) _).τSTr p p') :
    (lts : Cslib.LTS (Proc Chan Val) _).τSTr (.par p q) (.par p' q) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.parL hstep)

/-- Lift a saturated `τ`-transition through the right operand of `par`. -/
theorem parR_τSTr {p q q' : Proc Chan Val}
    (h : (lts : Cslib.LTS (Proc Chan Val) _).τSTr q q') :
    (lts : Cslib.LTS (Proc Chan Val) _).τSTr (.par p q) (.par p q') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.parR hstep)

/-- Lift a saturated transition through the left operand of `par`. -/
theorem parL_sTr {p p' q : Proc Chan Val} {μ : Act Chan Val}
    (h : (lts : Cslib.LTS (Proc Chan Val) _).STr p μ p') :
    (lts : Cslib.LTS (Proc Chan Val) _).STr (.par p q) μ (.par p' q) := by
  cases h with
  | refl => exact .refl
  | tr h₁ htr h₂ => exact .tr (parL_τSTr h₁) (.parL htr) (parL_τSTr h₂)

/-- Lift a saturated transition through the right operand of `par`. -/
theorem parR_sTr {p q q' : Proc Chan Val} {μ : Act Chan Val}
    (h : (lts : Cslib.LTS (Proc Chan Val) _).STr q μ q') :
    (lts : Cslib.LTS (Proc Chan Val) _).STr (.par p q) μ (.par p q') := by
  cases h with
  | refl => exact .refl
  | tr h₁ htr h₂ => exact .tr (parR_τSTr h₁) (.parR htr) (parR_τSTr h₂)

/-- Lift a saturated `τ`-transition through channel restriction `res`. -/
theorem res_τSTr {a : Chan} {p p' : Proc Chan Val}
    (h : (lts : Cslib.LTS (Proc Chan Val) _).τSTr p p') :
    (lts : Cslib.LTS (Proc Chan Val) _).τSTr (.res a p) (.res a p') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.res (Act.notOn_τ a) hstep)

/-- Lift a saturated transition through channel restriction `res`. -/
theorem res_sTr {a : Chan} {p p' : Proc Chan Val} {μ : Act Chan Val}
    (hnot : μ.NotOn a) (h : (lts : Cslib.LTS (Proc Chan Val) _).STr p μ p') :
    (lts : Cslib.LTS (Proc Chan Val) _).STr (.res a p) μ (.res a p') := by
  cases h with
  | refl => exact .refl
  | tr h₁ htr h₂ => exact .tr (res_τSTr h₁) (.res hnot htr) (res_τSTr h₂)

private inductive WeakParCongrRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk {p q r : Proc Chan Val} : p ≈ₚ q → WeakParCongrRel (.par p r) (.par q r)

/-- Congruence of weak bisimilarity in the left parallel operand. -/
theorem weakBisim_congr_par_left {p q : Proc Chan Val} (r : Proc Chan Val)
    (h : p ≈ₚ q) : p.par r ≈ₚ q.par r := by
  refine ⟨WeakParCongrRel, .mk h, IsSWBisimulation.isWeakBisimulation ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk hpq =>
    have hsw : WeakBisimilarity lts lts _ _ := hpq
    rw [WeakBisimilarity.weakBisim_eq_swBisim] at hsw
    obtain ⟨rel, hrel, hisw⟩ := hsw
    constructor
    · intro s₁' htr
      cases htr with
      | parL hl =>
        obtain ⟨q', hq', hrel'⟩ := (hisw hrel μ).1 _ hl
        exact ⟨.par q' _, parL_sTr hq', .mk ⟨rel, hrel', hisw.isWeakBisimulation⟩⟩
      | parR hr' => exact ⟨.par _ _, .single (.parR hr'), .mk hpq⟩
      | com hco hl hr' =>
        obtain ⟨q', hq', hrel'⟩ := (hisw hrel _).1 _ hl
        cases hq' with
        | refl => exact absurd rfl hco.ne_τ_left
        | tr hτ₁ hqtr hτ₂ =>
          exact ⟨.par q' _,
            .tr (parL_τSTr hτ₁) (.com hco hqtr hr') (parL_τSTr hτ₂),
            .mk ⟨rel, hrel', hisw.isWeakBisimulation⟩⟩
    · intro s₂' htr
      cases htr with
      | parL hl =>
        obtain ⟨p', hp', hrel'⟩ := (hisw hrel μ).2 _ hl
        exact ⟨.par p' _, parL_sTr hp', .mk ⟨rel, hrel', hisw.isWeakBisimulation⟩⟩
      | parR hr' => exact ⟨.par _ _, .single (.parR hr'), .mk hpq⟩
      | com hco hl hr' =>
        obtain ⟨p', hp', hrel'⟩ := (hisw hrel _).2 _ hl
        cases hp' with
        | refl => exact absurd rfl hco.ne_τ_left
        | tr hτ₁ hptr hτ₂ =>
          exact ⟨.par p' _,
            .tr (parL_τSTr hτ₁) (.com hco hptr hr') (parL_τSTr hτ₂),
            .mk ⟨rel, hrel', hisw.isWeakBisimulation⟩⟩

/-- Congruence of weak bisimilarity in the right parallel operand. -/
theorem weakBisim_congr_par_right (p : Proc Chan Val) {q r : Proc Chan Val}
    (h : q ≈ₚ r) : p.par q ≈ₚ p.par r :=
  calc
    p.par q ≈ₚ q.par p := bisimilarity_le_weakBisimilarity (bisim_par_comm p q)
    _ ≈ₚ r.par p := weakBisim_congr_par_left p h
    _ ≈ₚ p.par r := bisimilarity_le_weakBisimilarity (bisim_par_comm r p)

/-- Congruence of weak bisimilarity in both parallel operands. -/
theorem weakBisim_congr_par {p₁ p₂ q₁ q₂ : Proc Chan Val}
    (hp : p₁ ≈ₚ p₂) (hq : q₁ ≈ₚ q₂) : p₁.par q₁ ≈ₚ p₂.par q₂ :=
  (weakBisim_congr_par_left q₁ hp).trans (weakBisim_congr_par_right p₂ hq)

private inductive WeakResCongrRel : Proc Chan Val → Proc Chan Val → Prop where
  | mk (a : Chan) {p q : Proc Chan Val} : p ≈ₚ q → WeakResCongrRel (.res a p) (.res a q)

/-- Congruence of weak bisimilarity under channel restriction. -/
theorem weakBisim_congr_res (a : Chan) {p q : Proc Chan Val}
    (h : p ≈ₚ q) : p.res a ≈ₚ q.res a := by
  refine ⟨WeakResCongrRel, .mk a h, IsSWBisimulation.isWeakBisimulation ?_⟩
  intro s₁ s₂ hr μ
  cases hr with
  | mk a hpq =>
    have hsw : WeakBisimilarity lts lts _ _ := hpq
    rw [WeakBisimilarity.weakBisim_eq_swBisim] at hsw
    obtain ⟨rel, hrel, hisw⟩ := hsw
    constructor
    · intro s₁' htr
      cases htr with
      | res hnot hl =>
        obtain ⟨q', hq', hrel'⟩ := (hisw hrel μ).1 _ hl
        exact ⟨.res a q', res_sTr hnot hq', .mk a ⟨rel, hrel', hisw.isWeakBisimulation⟩⟩
    · intro s₂' htr
      cases htr with
      | res hnot hl =>
        obtain ⟨p', hp', hrel'⟩ := (hisw hrel μ).2 _ hl
        exact ⟨.res a p', res_sTr hnot hp', .mk a ⟨rel, hrel', hisw.isWeakBisimulation⟩⟩

end WeakBisimulationLaws

end Proc

end CslibFrontier.Languages.AsyncChannel
