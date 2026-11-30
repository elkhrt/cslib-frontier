/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.AsyncChannel.DistributorSplitting

import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Multicast-to-Broadcast Equivalence in Unreliable Channel Networks

This module formalizes general unreliable multicast networks (`multicastNet`) and direct
broadcast networks over a shared unreliable medium (`directNet`), proves silent reachability and
restriction-transport lemmas across packet bags, and establishes that any multicast network whose
local link graph reaches every receive channel is weakly bisimilar up to loss on the receive
channels to direct broadcast (`general_multicast_equiv_direct_broadcast`).

## Main definitions

* `CslibFrontier.Languages.AsyncChannel.Proc.distributors`: parallel composition of distributors
  specified by a rule list.
* `CslibFrontier.Languages.AsyncChannel.Proc.multicastNet`: general unreliable multicast network
  process parameterized by send rules, local link channels, and relay rules.
* `CslibFrontier.Languages.AsyncChannel.Proc.directNet`: general direct-broadcast network process
  over a single unreliable broadcast medium channel.
* `CslibFrontier.Languages.AsyncChannel.Proc.LocalStep`: single-hop packet reachability step
  between local channels in a multicast network.

## Main results

* `CslibFrontier.Languages.AsyncChannel.Proc.tr_resList_iff`, `resList_τSTr`, `resList_sTr`:
  transition inversion and lifting through finite channel restrictions.
* `CslibFrontier.Languages.AsyncChannel.general_multicast_equiv_direct_broadcast`: equivalence
  between any strongly reaching unreliable multicast network and direct broadcast up to packet
  loss on receive channels.
-/

public section

namespace CslibFrontier.Languages.AsyncChannel


open Cslib.LTS

universe u v

namespace Proc

section RestrictionTransport

variable {Chan : Type u} {Val : Type v}

/-- Transition inversion for `resList cs p`. -/
theorem tr_resList_iff {cs : List Chan} {p q : Proc Chan Val} {μ : Act Chan Val} :
    Tr (resList cs p) μ q ↔
      (∀ c ∈ cs, μ.NotOn c) ∧ ∃ p', Tr p μ p' ∧ q = resList cs p' := by
  induction cs generalizing q with
  | nil =>
    simp [resList_nil]
  | cons c cs ih =>
    rw [resList_cons]
    constructor
    · intro h
      cases h with
      | res hnot hinner =>
        obtain ⟨hcs, p', hp', rfl⟩ := ih.mp hinner
        refine ⟨?_, p', hp', rfl⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hnot
        · exact hcs d hd'
    · rintro ⟨hall, p', hp', rfl⟩
      have hc : μ.NotOn c := hall c List.mem_cons_self
      have hcs : ∀ d ∈ cs, μ.NotOn d := fun d hd => hall d (List.mem_cons_of_mem c hd)
      exact .res hc (ih.mpr ⟨hcs, p', hp', rfl⟩)

/-- Lift a saturated `τ`-transition through `resList cs`. -/
theorem resList_τSTr (cs : List Chan) {p p' : Proc Chan Val}
    (h : (lts : Cslib.LTS (Proc Chan Val) _).τSTr p p') :
    (lts : Cslib.LTS (Proc Chan Val) _).τSTr (resList cs p) (resList cs p') := by
  induction cs with
  | nil => exact h
  | cons c cs ih => exact res_τSTr ih

/-- Lift a saturated transition through `resList cs`. -/
theorem resList_sTr (cs : List Chan) {p p' : Proc Chan Val} {μ : Act Chan Val}
    (hnot : ∀ c ∈ cs, μ.NotOn c)
    (h : (lts : Cslib.LTS (Proc Chan Val) _).STr p μ p') :
    (lts : Cslib.LTS (Proc Chan Val) _).STr (resList cs p) μ (resList cs p') := by
  cases h with
  | refl => exact .refl
  | tr h₁ htr h₂ =>
    exact .tr (resList_τSTr cs h₁) (tr_resList_iff.mpr ⟨hnot, _, htr, rfl⟩) (resList_τSTr cs h₂)

end RestrictionTransport

section GeneralNetworkDefs

variable {Chan : Type u} {Val : Type v}

/-- Parallel composition of distributors for a list of `(source, targets)` rules. -/
@[expose] def distributors (rules : List (Chan × List Chan)) : Proc Chan Val :=
  parList (rules.map fun rl => distributor rl.1 rl.2)

/-- General unreliable broadcast-via-multicast network over local channels `localChans`,
inbound `sendRules`, and internal/outbound `relayRules`. -/
@[expose] def multicastNet (sendRules : List (Chan × List Chan))
    (localChans : List Chan) (relayRules : List (Chan × List Chan)) : Proc Chan Val :=
  resList localChans <|
    (duplosers localChans).par ((distributors sendRules).par (distributors relayRules))

/-- General direct-broadcast network over broadcast medium `m`, accepting from `sendRules`
keys and delivering to `recvChans`. -/
@[expose] def directNet (sendRules : List (Chan × List Chan))
    (recvChans : List Chan) (m : Chan) : Proc Chan Val :=
  res m <|
    (duploser m).par <|
      (parList (sendRules.map fun sr => bridge sr.1 m)).par
        (parList (recvChans.map fun r => bridge m r))

/-- Single-hop local link step in `relayRules` within `localChans`. -/
@[expose] def LocalStep (relayRules : List (Chan × List Chan)) (localChans : List Chan)
    (a b : Chan) : Prop :=
  b ∈ localChans ∧ ∃ rl ∈ relayRules, rl.1 = a ∧ b ∈ rl.2

end GeneralNetworkDefs

section GeneralNetworkProof

variable {Chan : Type u} {Val : Type v}

private theorem tr_duplosers {ds : List Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (duplosers ds : Proc Chan Val) μ s') :
    ∃ l ∈ ds, ∃ v, μ = .recv l v ∧
      (s' ~ₚ duplosers ds ∨ s' ~ₚ withPackets (duplosers ds) [(l, v), (l, v)]) := by
  induction ds generalizing μ s' with
  | nil => cases h
  | cons d ds ih =>
    rw [duplosers, List.map_cons, parList_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, hbis | hbis⟩ := tr_duploser hl
      · exact ⟨d, List.mem_cons_self, v, rfl, Or.inl (bisim_congr_par_left _ hbis)⟩
      · refine ⟨d, List.mem_cons_self, v, rfl, Or.inr ?_⟩
        exact (bisim_congr_par_left _ hbis).trans
          (bisim_withPackets_par_left (duploser d) (duplosers ds) [(d, v), (d, v)]).symm
    | parR hr =>
      obtain ⟨l, hl, v, rfl, hbis | hbis⟩ := ih hr
      · exact ⟨l, List.mem_cons_of_mem d hl, v, rfl, Or.inl (bisim_congr_par_right _ hbis)⟩
      · refine ⟨l, List.mem_cons_of_mem d hl, v, rfl, Or.inr ?_⟩
        exact (bisim_congr_par_right _ hbis).trans
          (bisim_withPackets_par_right (duploser d) (duplosers ds) [(l, v), (l, v)]).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, hμ₁, _⟩ := tr_duploser h₁
      obtain ⟨_, _, _, hμ₂, _⟩ := ih h₂
      rw [hμ₁, hμ₂] at hco
      cases hco

private theorem tr_duplosers_lose {ds : List Chan} {l : Chan} (hl : l ∈ ds) (v : Val) :
    ∃ s', Tr (duplosers ds : Proc Chan Val) (.recv l v) s' ∧ s' ~ₚ duplosers ds := by
  induction ds with
  | nil => cases hl
  | cons d ds ih =>
    rw [duplosers, List.map_cons, parList_cons]
    rcases List.mem_cons.mp hl with rfl | hl'
    · obtain ⟨s', htr, hbis⟩ := tr_duploser_lose l v
      exact ⟨_, .parL htr, bisim_congr_par_left _ hbis⟩
    · obtain ⟨s', htr, hbis⟩ := ih hl'
      exact ⟨_, .parR htr, bisim_congr_par_right _ hbis⟩

private theorem tr_duplosers_dup {ds : List Chan} {l : Chan} (hl : l ∈ ds) (v : Val) :
    ∃ s', Tr (duplosers ds : Proc Chan Val) (.recv l v) s' ∧
      s' ~ₚ withPackets (duplosers ds) [(l, v), (l, v)] := by
  induction ds with
  | nil => cases hl
  | cons d ds ih =>
    rw [duplosers, List.map_cons, parList_cons]
    rcases List.mem_cons.mp hl with rfl | hl'
    · obtain ⟨s', htr, hbis⟩ := tr_duploser_dup l v
      refine ⟨_, .parL htr, ?_⟩
      exact (bisim_congr_par_left _ hbis).trans
        (bisim_withPackets_par_left (duploser l) (duplosers ds) [(l, v), (l, v)]).symm
    · obtain ⟨s', htr, hbis⟩ := ih hl'
      refine ⟨_, .parR htr, ?_⟩
      exact (bisim_congr_par_right _ hbis).trans
        (bisim_withPackets_par_right (duploser d) (duplosers ds) [(l, v), (l, v)]).symm

private theorem tr_distributors {rules : List (Chan × List Chan)} {μ : Act Chan Val}
    {s' : Proc Chan Val} (h : Tr (distributors rules : Proc Chan Val) μ s') :
    ∃ rl ∈ rules, ∃ v, μ = .recv rl.1 v ∧
      s' ~ₚ withPackets (distributors rules) (rl.2.map (·, v)) := by
  induction rules generalizing μ s' with
  | nil => cases h
  | cons rl rules ih =>
    rw [distributors, List.map_cons, parList_cons] at h
    cases h with
    | parL hl =>
      obtain ⟨v, rfl, hbis⟩ := tr_distributor hl
      refine ⟨rl, List.mem_cons_self, v, rfl, ?_⟩
      exact (bisim_congr_par_left _ hbis).trans
        (bisim_withPackets_par_left (distributor rl.1 rl.2) (distributors rules) _).symm
    | parR hr =>
      obtain ⟨rl', hmem, v, rfl, hbis⟩ := ih hr
      refine ⟨rl', List.mem_cons_of_mem rl hmem, v, rfl, ?_⟩
      exact (bisim_congr_par_right _ hbis).trans
        (bisim_withPackets_par_right (distributor rl.1 rl.2) (distributors rules) _).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, hμ₁, _⟩ := tr_distributor h₁
      obtain ⟨_, _, _, hμ₂, _⟩ := ih h₂
      rw [hμ₁, hμ₂] at hco
      cases hco

private theorem tr_distributors_recv {rules : List (Chan × List Chan)} {rl : Chan × List Chan}
    (hrl : rl ∈ rules) (v : Val) :
    ∃ s', Tr (distributors rules : Proc Chan Val) (.recv rl.1 v) s' ∧
      s' ~ₚ withPackets (distributors rules) (rl.2.map (·, v)) := by
  induction rules with
  | nil => cases hrl
  | cons hd rules ih =>
    rw [distributors, List.map_cons, parList_cons]
    rcases List.mem_cons.mp hrl with rfl | hrl'
    · obtain ⟨s', htr, hbis⟩ := tr_distributor_recv rl.1 rl.2 v
      refine ⟨_, .parL htr, ?_⟩
      exact (bisim_congr_par_left _ hbis).trans
        (bisim_withPackets_par_left (distributor rl.1 rl.2) (distributors rules) _).symm
    · obtain ⟨s', htr, hbis⟩ := ih hrl'
      refine ⟨_, .parR htr, ?_⟩
      exact (bisim_congr_par_right _ hbis).trans
        (bisim_withPackets_par_right (distributor hd.1 hd.2) (distributors rules) _).symm

private structure NetCfg (Chan : Type u) where
  sendRules : List (Chan × List Chan)
  recvChans : List Chan
  localChans : List Chan
  relayRules : List (Chan × List Chan)

private structure ValidNetCfg (cfg : NetCfg Chan) : Prop where
  local_not_recv : ∀ l ∈ cfg.localChans, l ∉ cfg.recvChans
  send_not_local : ∀ sr ∈ cfg.sendRules, sr.1 ∉ cfg.localChans
  send_targets : ∀ sr ∈ cfg.sendRules, ∀ l ∈ sr.2, l ∈ cfg.localChans
  relay_src : ∀ rl ∈ cfg.relayRules, rl.1 ∈ cfg.localChans
  relay_targets : ∀ rl ∈ cfg.relayRules, ∀ c ∈ rl.2, c ∈ cfg.localChans ∨ c ∈ cfg.recvChans

private def NetCfg.perm (cfg : NetCfg Chan) : Proc Chan Val :=
  (duplosers cfg.localChans).par
    ((distributors cfg.sendRules).par (distributors cfg.relayRules))

private def NetCfg.state (cfg : NetCfg Chan) (ext intl : List (Chan × Val)) : Proc Chan Val :=
  (withPackets (losers cfg.recvChans) ext).par
    (resList cfg.localChans (withPackets cfg.perm intl))

private def NetCfg.τReach (cfg : NetCfg Chan) (ext₁ intl₁ ext₂ intl₂ : List (Chan × Val)) :
    Prop :=
  ∃ s', lts.τSTr (cfg.state ext₁ intl₁) s' ∧ s' ~ₚ cfg.state ext₂ intl₂

private def NetCfg.sTrReach (cfg : NetCfg Chan) (ext₁ intl₁ : List (Chan × Val))
    (μ : Act Chan Val) (ext₂ intl₂ : List (Chan × Val)) : Prop :=
  ∃ s', lts.STr (cfg.state ext₁ intl₁) μ s' ∧ s' ~ₚ cfg.state ext₂ intl₂

private theorem NetCfg.τReach.refl (cfg : NetCfg Chan) (ext intl : List (Chan × Val)) :
    cfg.τReach ext intl ext intl :=
  ⟨cfg.state ext intl, .refl, strongBisim_refl _⟩

private theorem NetCfg.τReach.of_perm (cfg : NetCfg Chan)
    {ext₁ ext₂ intl₁ intl₂ : List (Chan × Val)}
    (hext : ext₁.Perm ext₂) (hintl : intl₁.Perm intl₂) :
    cfg.τReach ext₁ intl₁ ext₂ intl₂ :=
  ⟨cfg.state ext₁ intl₁, .refl,
    bisim_congr_par (bisim_withPackets_perm _ hext)
      (bisim_congr_resList _ (bisim_withPackets_perm _ hintl))⟩

private theorem NetCfg.τReach.trans {cfg : NetCfg Chan}
    {e₁ i₁ e₂ i₂ e₃ i₃ : List (Chan × Val)}
    (h₁ : cfg.τReach e₁ i₁ e₂ i₂) (h₂ : cfg.τReach e₂ i₂ e₃ i₃) :
    cfg.τReach e₁ i₁ e₃ i₃ := by
  obtain ⟨s₁, hτ₁, hb₁⟩ := h₁
  obtain ⟨s₂, hτ₂, hb₂⟩ := h₂
  obtain ⟨s₃, hτ₃, hb₃⟩ := bisimilarity_follow_τSTr hb₁.symm hτ₂
  exact ⟨s₃, hτ₁.trans hτ₃, hb₃.symm.trans hb₂⟩

private theorem NetCfg.τReach.step {cfg : NetCfg Chan} {e₁ i₁ e₂ i₂ : List (Chan × Val)}
    (h : ∃ s', Tr (cfg.state e₁ i₁) .τ s' ∧ s' ~ₚ cfg.state e₂ i₂) :
    cfg.τReach e₁ i₁ e₂ i₂ := by
  obtain ⟨s', htr, hbis⟩ := h
  exact ⟨s', Relation.ReflTransGen.single htr, hbis⟩

private theorem NetCfg.sTrReach.comp {cfg : NetCfg Chan}
    {e₁ i₁ e₂ i₂ e₃ i₃ e₄ i₄ : List (Chan × Val)} {μ : Act Chan Val}
    (h₁ : cfg.τReach e₁ i₁ e₂ i₂) (h₂ : cfg.sTrReach e₂ i₂ μ e₃ i₃)
    (h₃ : cfg.τReach e₃ i₃ e₄ i₄) : cfg.sTrReach e₁ i₁ μ e₄ i₄ := by
  obtain ⟨s₁, hτ₁, hb₁⟩ := h₁
  obtain ⟨s₂, hstr₂, hb₂⟩ := h₂
  obtain ⟨s₃, hτ₃, hb₃⟩ := h₃
  obtain ⟨t₂, hstr₂', hbt₂⟩ := bisimilarity_follow_sTr hb₁.symm hstr₂
  obtain ⟨t₃, hτ₃', hbt₃⟩ := bisimilarity_follow_τSTr (hbt₂.symm.trans hb₂).symm hτ₃
  exact ⟨t₃, STr.comp ((lts.sTr_τSTr_iff).mpr hτ₁) hstr₂' ((lts.sTr_τSTr_iff).mpr hτ₃'),
    hbt₃.symm.trans hb₃⟩

private theorem NetCfg.sTrReach.single {cfg : NetCfg Chan} {e₁ i₁ e₂ i₂ : List (Chan × Val)}
    {μ : Act Chan Val}
    (h : ∃ s', Tr (cfg.state e₁ i₁) μ s' ∧ s' ~ₚ cfg.state e₂ i₂) :
    cfg.sTrReach e₁ i₁ μ e₂ i₂ := by
  obtain ⟨s', htr, hbis⟩ := h
  exact ⟨s', .single htr, hbis⟩

private theorem NetCfg.sTrReach.of_τ {cfg : NetCfg Chan} {e₁ i₁ e₂ i₂ : List (Chan × Val)}
    (h : cfg.τReach e₁ i₁ e₂ i₂) : cfg.sTrReach e₁ i₁ .τ e₂ i₂ := by
  obtain ⟨s', hτ, hbis⟩ := h
  exact ⟨s', (lts.sTr_τSTr_iff).mpr hτ, hbis⟩

private theorem bisim_netState_pullOut (cfg : NetCfg Chan)
    (ext intl newExt newInt : List (Chan × Val))
    (hfresh : ∀ c ∈ cfg.localChans, ∀ kv ∈ newExt, kv.1 ≠ c) :
    (withPackets (losers cfg.recvChans) ext).par
        (resList cfg.localChans (withPackets cfg.perm (newExt ++ newInt ++ intl)))
      ~ₚ
    cfg.state (newExt ++ ext) (newInt ++ intl) := by
  have hres : resList cfg.localChans (withPackets cfg.perm (newExt ++ newInt ++ intl)) ~ₚ
      withPackets (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl))) newExt := by
    calc
      resList cfg.localChans (withPackets cfg.perm (newExt ++ newInt ++ intl))
        = resList cfg.localChans (withPackets cfg.perm (newExt ++ (newInt ++ intl))) := by
          rw [List.append_assoc]
      _ ~ₚ resList cfg.localChans (withPackets (withPackets cfg.perm (newInt ++ intl)) newExt) :=
          bisim_congr_resList _ (bisim_withPackets_append _ newExt (newInt ++ intl))
      _ ~ₚ withPackets (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl))) newExt :=
          bisim_resList_withPackets_fresh cfg.localChans _ newExt hfresh
  calc
    (withPackets (losers cfg.recvChans) ext).par
        (resList cfg.localChans (withPackets cfg.perm (newExt ++ newInt ++ intl)))
      ~ₚ (withPackets (losers cfg.recvChans) ext).par
          (withPackets (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl))) newExt) :=
        bisim_congr_par_right _ hres
    _ ~ₚ withPackets ((withPackets (losers cfg.recvChans) ext).par
          (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl)))) newExt :=
        (bisim_withPackets_par_right _ _ newExt).symm
    _ ~ₚ withPackets (withPackets ((losers cfg.recvChans).par
          (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl)))) ext) newExt :=
        bisim_congr_withPackets newExt (bisim_withPackets_par_left _ _ ext).symm
    _ ~ₚ withPackets ((losers cfg.recvChans).par
          (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl)))) (newExt ++ ext) :=
        (bisim_withPackets_append _ newExt ext).symm
    _ ~ₚ (withPackets (losers cfg.recvChans) (newExt ++ ext)).par
          (resList cfg.localChans (withPackets cfg.perm (newInt ++ intl))) :=
        bisim_withPackets_par_left _ _ (newExt ++ ext)

private theorem perm_filter_not_append_filter {α : Type*} (p : α → Bool) (xs : List α) :
    xs.Perm (xs.filter (fun x => !p x) ++ xs.filter p) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x <;>
      simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
    · exact (ih.cons x).trans List.perm_middle.symm
    · exact ih.cons x

private noncomputable def splitNewPkts (cfg : NetCfg Chan) (pkts : List (Chan × Val)) :
    List (Chan × Val) × List (Chan × Val) :=
  (pkts.filter (fun kv => @decide (kv.1 ∈ cfg.localChans) (Classical.propDecidable _)),
    pkts.filter (fun kv => !@decide (kv.1 ∈ cfg.localChans) (Classical.propDecidable _)))

private theorem splitNewPkts_spec (cfg : NetCfg Chan) (pkts : List (Chan × Val)) :
    pkts.Perm ((splitNewPkts cfg pkts).2 ++ (splitNewPkts cfg pkts).1) ∧
      (∀ kv ∈ (splitNewPkts cfg pkts).1, kv.1 ∈ cfg.localChans) ∧
      (∀ kv ∈ (splitNewPkts cfg pkts).2, kv.1 ∉ cfg.localChans) := by
  refine ⟨perm_filter_not_append_filter _ pkts, ?_, ?_⟩
  · intro kv hkv
    simp only [splitNewPkts, List.mem_filter, decide_eq_true_eq] at hkv
    exact hkv.2
  · intro kv hkv
    simp only [splitNewPkts, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hkv
    exact hkv.2

private theorem tr_netPerm {cfg : NetCfg Chan} {μ : Act Chan Val} {s' : Proc Chan Val}
    (h : Tr (cfg.perm : Proc Chan Val) μ s') :
    (∃ l ∈ cfg.localChans, ∃ v, μ = .recv l v ∧
      (s' ~ₚ cfg.perm ∨ s' ~ₚ withPackets cfg.perm [(l, v), (l, v)])) ∨
    (∃ sr ∈ cfg.sendRules, ∃ v, μ = .recv sr.1 v ∧
      s' ~ₚ withPackets cfg.perm (sr.2.map (·, v))) ∨
    (∃ rl ∈ cfg.relayRules, ∃ v, μ = .recv rl.1 v ∧
      s' ~ₚ withPackets cfg.perm (rl.2.map (·, v))) := by
  cases h with
  | parL hl =>
    obtain ⟨l, hl', v, rfl, hbis | hbis⟩ := tr_duplosers hl
    · exact Or.inl ⟨l, hl', v, rfl, Or.inl (bisim_congr_par_left _ hbis)⟩
    · refine Or.inl ⟨l, hl', v, rfl, Or.inr ?_⟩
      exact (bisim_congr_par_left _ hbis).trans
        (bisim_withPackets_par_left (duplosers cfg.localChans) _ _).symm
  | parR hr =>
    cases hr with
    | parL hsend =>
      obtain ⟨sr, hsr, v, rfl, hbis⟩ := tr_distributors hsend
      refine Or.inr (Or.inl ⟨sr, hsr, v, rfl, ?_⟩)
      exact (bisim_congr_par_right _ (bisim_congr_par_left _ hbis)).trans <|
        (bisim_congr_par_right _
          (bisim_withPackets_par_left (distributors cfg.sendRules) _ _).symm).trans
          (bisim_withPackets_par_right (duplosers cfg.localChans) _ _).symm
    | parR hrel =>
      obtain ⟨rl, hrl, v, rfl, hbis⟩ := tr_distributors hrel
      refine Or.inr (Or.inr ⟨rl, hrl, v, rfl, ?_⟩)
      exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
        (bisim_congr_par_right _
          (bisim_withPackets_par_right (distributors cfg.sendRules) _ _).symm).trans
          (bisim_withPackets_par_right (duplosers cfg.localChans) _ _).symm
    | com hco h₁ h₂ =>
      obtain ⟨_, _, _, hμ₁, _⟩ := tr_distributors h₁
      obtain ⟨_, _, _, hμ₂, _⟩ := tr_distributors h₂
      rw [hμ₁, hμ₂] at hco
      cases hco
  | com hco h₁ h₂ =>
    obtain ⟨_, _, _, hμ₁, _⟩ := tr_duplosers h₁
    cases h₂ with
    | parL hsend =>
      obtain ⟨_, _, _, hμ₂, _⟩ := tr_distributors hsend
      rw [hμ₁, hμ₂] at hco
      cases hco
    | parR hrel =>
      obtain ⟨_, _, _, hμ₂, _⟩ := tr_distributors hrel
      rw [hμ₁, hμ₂] at hco
      cases hco
    | com _ _ _ => cases hco

private theorem netPerm_lose_local {cfg : NetCfg Chan} {l : Chan} (hl : l ∈ cfg.localChans)
    (v : Val) : ∃ s', Tr (cfg.perm : Proc Chan Val) (.recv l v) s' ∧ s' ~ₚ cfg.perm := by
  obtain ⟨s', htr, hbis⟩ := tr_duplosers_lose hl v
  exact ⟨_, .parL htr, bisim_congr_par_left _ hbis⟩

private theorem netPerm_dup_local {cfg : NetCfg Chan} {l : Chan} (hl : l ∈ cfg.localChans)
    (v : Val) : ∃ s', Tr (cfg.perm : Proc Chan Val) (.recv l v) s' ∧
      s' ~ₚ withPackets cfg.perm [(l, v), (l, v)] := by
  obtain ⟨s', htr, hbis⟩ := tr_duplosers_dup hl v
  refine ⟨_, .parL htr, ?_⟩
  exact (bisim_congr_par_left _ hbis).trans
    (bisim_withPackets_par_left (duplosers cfg.localChans) _ _).symm

private theorem netPerm_sendRule {cfg : NetCfg Chan} {sr : Chan × List Chan}
    (hsr : sr ∈ cfg.sendRules) (v : Val) :
    ∃ s', Tr (cfg.perm : Proc Chan Val) (.recv sr.1 v) s' ∧
      s' ~ₚ withPackets cfg.perm (sr.2.map (·, v)) := by
  obtain ⟨s', htr, hbis⟩ := tr_distributors_recv hsr v
  refine ⟨_, .parR (.parL htr), ?_⟩
  exact (bisim_congr_par_right _ (bisim_congr_par_left _ hbis)).trans <|
    (bisim_congr_par_right _
      (bisim_withPackets_par_left (distributors cfg.sendRules) _ _).symm).trans
      (bisim_withPackets_par_right (duplosers cfg.localChans) _ _).symm

private theorem netPerm_relayRule {cfg : NetCfg Chan} {rl : Chan × List Chan}
    (hrl : rl ∈ cfg.relayRules) (v : Val) :
    ∃ s', Tr (cfg.perm : Proc Chan Val) (.recv rl.1 v) s' ∧
      s' ~ₚ withPackets cfg.perm (rl.2.map (·, v)) := by
  obtain ⟨s', htr, hbis⟩ := tr_distributors_recv hrl v
  refine ⟨_, .parR (.parR htr), ?_⟩
  exact (bisim_congr_par_right _ (bisim_congr_par_right _ hbis)).trans <|
    (bisim_congr_par_right _
      (bisim_withPackets_par_right (distributors cfg.sendRules) _ _).symm).trans
      (bisim_withPackets_par_right (duplosers cfg.localChans) _ _).symm

private theorem tr_netState {cfg : NetCfg Chan} (hvalid : ValidNetCfg cfg)
    {ext intl : List (Chan × Val)} (hintl : ∀ kv ∈ intl, kv.1 ∈ cfg.localChans)
    {μ : Act Chan Val} {s' : Proc Chan Val} (h : Tr (cfg.state ext intl) μ s') :
    (∃ c v ext', ext.Perm ((c, v) :: ext') ∧ μ = .send c v ∧ s' ~ₚ cfg.state ext' intl) ∨
    (∃ r ∈ cfg.recvChans, ∃ v, μ = .recv r v ∧ s' ~ₚ cfg.state ext intl) ∨
    (∃ r ∈ cfg.recvChans, ∃ v ext', ext.Perm ((r, v) :: ext') ∧ μ = .τ ∧
      s' ~ₚ cfg.state ext' intl) ∨
    (∃ sr ∈ cfg.sendRules, ∃ v, μ = .recv sr.1 v ∧
      s' ~ₚ cfg.state ext (sr.2.map (·, v) ++ intl)) ∨
    (∃ sr ∈ cfg.sendRules, ∃ v ext', ext.Perm ((sr.1, v) :: ext') ∧ μ = .τ ∧
      s' ~ₚ cfg.state ext' (sr.2.map (·, v) ++ intl)) ∨
    (∃ l ∈ cfg.localChans, ∃ v intl', intl.Perm ((l, v) :: intl') ∧ μ = .τ ∧
      (s' ~ₚ cfg.state ext intl' ∨ s' ~ₚ cfg.state ext ([(l, v), (l, v)] ++ intl'))) ∨
    (∃ rl ∈ cfg.relayRules, ∃ v intl', intl.Perm ((rl.1, v) :: intl') ∧ μ = .τ ∧
      let (inL, outL) := splitNewPkts cfg (rl.2.map (·, v))
      s' ~ₚ cfg.state (outL ++ ext) (inL ++ intl')) := by
  cases h with
  | parL hl =>
    rcases tr_withPackets hl with ⟨c, v, ext', hperm, rfl, hs'⟩ | ⟨b', hb', hs'⟩ |
        ⟨c, v, ext', b', hperm, rfl, hb', hs'⟩
    · exact Or.inl ⟨c, v, ext', hperm, rfl, bisim_congr_par_left _ hs'⟩
    · obtain ⟨r, hr, v, rfl, hbis⟩ := tr_losers hb'
      exact Or.inr (Or.inl ⟨r, hr, v, rfl,
        bisim_congr_par_left _ (hs'.trans (bisim_congr_withPackets _ hbis))⟩)
    · obtain ⟨c, hc, v', hμ, hbis⟩ := tr_losers hb'
      cases hμ
      exact Or.inr (Or.inr (Or.inl ⟨c, hc, v, ext', hperm, rfl,
        bisim_congr_par_left _ (hs'.trans (bisim_congr_withPackets _ hbis))⟩))
  | parR hr =>
    obtain ⟨hnot, p', hp', rfl⟩ := tr_resList_iff.mp hr
    rcases tr_withPackets hp' with ⟨c, v, intl', hperm, rfl, hp''⟩ | ⟨b', hb', hp''⟩ |
        ⟨c, v, intl', b', hperm, rfl, hb', hp''⟩
    · have hcin : c ∈ cfg.localChans := hintl (c, v) (hperm.symm.subset List.mem_cons_self)
      exact absurd rfl (hnot c hcin)
    · rcases tr_netPerm hb' with ⟨l, hl, v, rfl, _⟩ | ⟨sr, hsr, v, rfl, hbis⟩ |
          ⟨rl, hrl, v, rfl, hbis⟩
      · exact absurd rfl (hnot l hl)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sr, hsr, v, rfl, ?_⟩)))
        exact bisim_congr_par_right _ <| bisim_congr_resList _ <|
          hp''.trans <| (bisim_congr_withPackets intl hbis).trans
            (bisim_withPackets_withPackets _ _ intl)
      · exact absurd rfl (hnot rl.1 (hvalid.relay_src rl hrl))
    · rcases tr_netPerm hb' with ⟨l, hl, v', hμ, hbis | hbis⟩ | ⟨sr, hsr, v', hμ, _⟩ |
          ⟨rl, hrl, v', hμ, hbis⟩
      · cases hμ
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨c, hl, v, intl', hperm, rfl, Or.inl ?_⟩)))))
        exact bisim_congr_par_right _ <|
          bisim_congr_resList _ (hp''.trans (bisim_congr_withPackets _ hbis))
      · cases hμ
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨c, hl, v, intl', hperm, rfl, Or.inr ?_⟩)))))
        exact bisim_congr_par_right _ <| bisim_congr_resList _ <|
          hp''.trans <| (bisim_congr_withPackets intl' hbis).trans
            (bisim_withPackets_withPackets _ _ intl')
      · cases hμ
        have hcin : sr.1 ∈ cfg.localChans :=
          hintl (sr.1, v) (hperm.symm.subset List.mem_cons_self)
        exact absurd hcin (hvalid.send_not_local sr hsr)
      · cases hμ
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rl, hrl, v, intl', hperm, rfl, ?_⟩)))))
        have hspec := splitNewPkts_spec cfg (rl.2.map (·, v))
        obtain ⟨hpermNew, _, hout⟩ := hspec
        have hpermP : (rl.2.map (·, v) ++ intl').Perm
            ((splitNewPkts cfg (rl.2.map (·, v))).2 ++
              (splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl') :=
          (List.Perm.append_right intl' hpermNew).trans (by simp [List.append_assoc])
        have hfresh : ∀ a ∈ cfg.localChans,
            ∀ kv ∈ (splitNewPkts cfg (rl.2.map (·, v))).2, kv.1 ≠ a := by
          intro a ha kv hkv heq
          exact hout kv hkv (heq ▸ ha)
        calc
          (withPackets (losers cfg.recvChans) ext).par (resList cfg.localChans p')
            ~ₚ (withPackets (losers cfg.recvChans) ext).par
                (resList cfg.localChans (withPackets cfg.perm (rl.2.map (·, v) ++ intl'))) :=
              bisim_congr_par_right _ <| bisim_congr_resList _ <|
                hp''.trans <| (bisim_congr_withPackets intl' hbis).trans
                  (bisim_withPackets_withPackets _ _ intl')
          _ ~ₚ (withPackets (losers cfg.recvChans) ext).par
                (resList cfg.localChans (withPackets cfg.perm
                  ((splitNewPkts cfg (rl.2.map (·, v))).2 ++
                    (splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl'))) :=
              bisim_congr_par_right _ <| bisim_congr_resList _ <| bisim_withPackets_perm _ hpermP
          _ ~ₚ cfg.state ((splitNewPkts cfg (rl.2.map (·, v))).2 ++ ext)
                ((splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl') :=
              bisim_netState_pullOut cfg ext intl' _ _ hfresh
  | @com _ _ _ _ μ₁ μ₂ hco hl hr =>
    obtain ⟨hnot, p', hp', rfl⟩ := tr_resList_iff.mp hr
    rcases tr_withPackets hl with ⟨c, v, ext', hperm, hμ₁, hs₁⟩ | ⟨b', hb', _⟩ |
        ⟨_, _, _, _, _, hbad, _, _⟩
    · subst hμ₁
      have hμ₂ : μ₂ = .recv c v := by cases hco; rfl
      subst hμ₂
      rcases tr_withPackets hp' with ⟨_, _, _, _, hbad, _⟩ | ⟨b', hb', hp''⟩ |
          ⟨_, _, _, _, _, hbad, _, _⟩
      · cases hbad
      · rcases tr_netPerm hb' with ⟨l, hl', _, hμ, _⟩ | ⟨sr, hsr, v', hμ, hbis⟩ |
            ⟨rl, hrl, _, hμ, _⟩
        · cases hμ
          exact absurd rfl (hnot c hl')
        · cases hμ
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sr, hsr, v, ext', hperm, rfl, ?_⟩))))
          exact bisim_congr_par hs₁ <| bisim_congr_resList _ <|
            hp''.trans <| (bisim_congr_withPackets intl hbis).trans
              (bisim_withPackets_withPackets _ _ intl)
        · cases hμ
          exact absurd rfl (hnot rl.1 (hvalid.relay_src rl hrl))
      · cases hbad
    · obtain ⟨c₁, _, v₁, hμ₁, _⟩ := tr_losers hb'
      subst hμ₁
      have hμ₂ : μ₂ = .send c₁ v₁ := by cases hco; rfl
      rcases tr_withPackets hp' with ⟨c', v', _, hperm, hμ, _⟩ | ⟨b'', hb'', _⟩ |
          ⟨_, _, _, _, _, hbad, _, _⟩
      · subst hμ
        cases hμ₂
        have hc₁in : c₁ ∈ cfg.localChans := hintl (c₁, v₁) (hperm.symm.subset List.mem_cons_self)
        exact absurd rfl (hnot c₁ hc₁in)
      · rcases tr_netPerm hb'' with ⟨_, _, _, hμ, _⟩ | ⟨_, _, _, hμ, _⟩ | ⟨_, _, _, hμ, _⟩ <;>
          (rw [hμ] at hμ₂; cases hμ₂)
      · rw [hbad] at hμ₂; cases hμ₂
    · subst hbad
      cases hco

private theorem net_send_ext {cfg : NetCfg Chan} {ext ext' intl : List (Chan × Val)}
    {c : Chan} {v : Val} (hperm : ext.Perm ((c, v) :: ext')) :
    ∃ s', Tr (cfg.state ext intl) (.send c v) s' ∧ s' ~ₚ cfg.state ext' intl := by
  obtain ⟨s', htr, hbis⟩ := tr_withPackets_send (base := losers cfg.recvChans) hperm
  exact ⟨_, .parL htr, bisim_congr_par_left _ hbis⟩

private theorem net_recv_loser {cfg : NetCfg Chan} {ext intl : List (Chan × Val)}
    {r : Chan} (hr : r ∈ cfg.recvChans) (v : Val) :
    ∃ s', Tr (cfg.state ext intl) (.recv r v) s' ∧ s' ~ₚ cfg.state ext intl := by
  obtain ⟨s', htr, hbis⟩ := tr_losers_recv hr v
  obtain ⟨t', htr', hbis'⟩ := tr_withPackets_base (pkts := ext) htr
  exact ⟨_, .parL htr', bisim_congr_par_left _ (hbis'.trans (bisim_congr_withPackets _ hbis))⟩

private theorem net_com_loser {cfg : NetCfg Chan} {ext ext' intl : List (Chan × Val)}
    {r : Chan} (hr : r ∈ cfg.recvChans) {v : Val} (hperm : ext.Perm ((r, v) :: ext')) :
    cfg.τReach ext intl ext' intl := by
  refine .step ?_
  obtain ⟨s', htr, hbis⟩ := tr_losers_recv hr v
  obtain ⟨t', hcom, hbis'⟩ := tr_withPackets_com hperm htr
  exact ⟨_, .parL hcom, bisim_congr_par_left _ (hbis'.trans (bisim_congr_withPackets _ hbis))⟩

private theorem net_drop_all_ext {cfg : NetCfg Chan} {drop ext intl : List (Chan × Val)}
    (hdrop : ∀ kv ∈ drop, kv.1 ∈ cfg.recvChans) :
    cfg.τReach (drop ++ ext) intl ext intl := by
  induction drop with
  | nil => exact .refl _ _ _
  | cons kv drop ih =>
    have hkv : kv.1 ∈ cfg.recvChans := hdrop kv List.mem_cons_self
    have hrest : ∀ x ∈ drop, x.1 ∈ cfg.recvChans := fun x hx => hdrop x (List.mem_cons_of_mem kv hx)
    exact (net_com_loser hkv (.refl _)).trans (ih hrest)

private theorem net_recv_sendRule {cfg : NetCfg Chan} (hvalid : ValidNetCfg cfg)
    {ext intl : List (Chan × Val)} {sr : Chan × List Chan} (hsr : sr ∈ cfg.sendRules) (v : Val) :
    ∃ s', Tr (cfg.state ext intl) (.recv sr.1 v) s' ∧
      s' ~ₚ cfg.state ext (sr.2.map (·, v) ++ intl) := by
  obtain ⟨b', htr, hbis⟩ := netPerm_sendRule hsr v
  obtain ⟨p', htr', hbis'⟩ := tr_withPackets_base (pkts := intl) htr
  have hnot : ∀ l ∈ cfg.localChans, (Act.recv sr.1 v : Act Chan Val).NotOn l :=
    fun l hl heq => hvalid.send_not_local sr hsr (heq ▸ hl)
  refine ⟨_, .parR (tr_resList_iff.mpr ⟨hnot, p', htr', rfl⟩), ?_⟩
  exact bisim_congr_par_right _ <| bisim_congr_resList _ <|
    hbis'.trans <| (bisim_congr_withPackets intl hbis).trans
      (bisim_withPackets_withPackets _ _ intl)

private theorem net_com_sendRule {cfg : NetCfg Chan} (hvalid : ValidNetCfg cfg)
    {ext ext' intl : List (Chan × Val)} {sr : Chan × List Chan} (hsr : sr ∈ cfg.sendRules)
    {v : Val} (hperm : ext.Perm ((sr.1, v) :: ext')) :
    cfg.τReach ext intl ext' (sr.2.map (·, v) ++ intl) := by
  refine .step ?_
  obtain ⟨s₁, htr₁, hbis₁⟩ := tr_withPackets_send (base := losers cfg.recvChans) hperm
  obtain ⟨b', htr₂, hbis₂⟩ := netPerm_sendRule hsr v
  obtain ⟨p', htr₂', hbis₂'⟩ := tr_withPackets_base (pkts := intl) htr₂
  have hnot : ∀ l ∈ cfg.localChans, (Act.recv sr.1 v : Act Chan Val).NotOn l :=
    fun l hl heq => hvalid.send_not_local sr hsr (heq ▸ hl)
  refine ⟨_, .com (.sr sr.1 v) htr₁ (tr_resList_iff.mpr ⟨hnot, p', htr₂', rfl⟩), ?_⟩
  exact bisim_congr_par hbis₁ <| bisim_congr_resList _ <|
    hbis₂'.trans <| (bisim_congr_withPackets intl hbis₂).trans
      (bisim_withPackets_withPackets _ _ intl)

private theorem net_com_lose_local {cfg : NetCfg Chan} {ext intl intl' : List (Chan × Val)}
    {l : Chan} (hl : l ∈ cfg.localChans) {v : Val} (hperm : intl.Perm ((l, v) :: intl')) :
    cfg.τReach ext intl ext intl' := by
  refine .step ?_
  obtain ⟨b', htr, hbis⟩ := netPerm_lose_local hl v
  obtain ⟨p', hcom, hbis'⟩ := tr_withPackets_com hperm htr
  refine ⟨_, .parR (tr_resList_iff.mpr ⟨fun _ _ => trivial, p', hcom, rfl⟩), ?_⟩
  exact bisim_congr_par_right _ <|
    bisim_congr_resList _ (hbis'.trans (bisim_congr_withPackets _ hbis))

private theorem net_com_dup_local {cfg : NetCfg Chan} {ext intl intl' : List (Chan × Val)}
    {l : Chan} (hl : l ∈ cfg.localChans) {v : Val} (hperm : intl.Perm ((l, v) :: intl')) :
    cfg.τReach ext intl ext ([(l, v), (l, v)] ++ intl') := by
  refine .step ?_
  obtain ⟨b', htr, hbis⟩ := netPerm_dup_local hl v
  obtain ⟨p', hcom, hbis'⟩ := tr_withPackets_com hperm htr
  refine ⟨_, .parR (tr_resList_iff.mpr ⟨fun _ _ => trivial, p', hcom, rfl⟩), ?_⟩
  exact bisim_congr_par_right _ <| bisim_congr_resList _ <|
    hbis'.trans <| (bisim_congr_withPackets intl' hbis).trans
      (bisim_withPackets_withPackets _ _ intl')

private theorem net_com_relayRule {cfg : NetCfg Chan} {ext intl intl' : List (Chan × Val)}
    {rl : Chan × List Chan} (hrl : rl ∈ cfg.relayRules) {v : Val}
    (hperm : intl.Perm ((rl.1, v) :: intl')) :
    let (inL, outL) := splitNewPkts cfg (rl.2.map (·, v))
    cfg.τReach ext intl (outL ++ ext) (inL ++ intl') := by
  dsimp only
  refine .step ?_
  obtain ⟨b', htr, hbis⟩ := netPerm_relayRule hrl v
  obtain ⟨p', hcom, hbis'⟩ := tr_withPackets_com hperm htr
  refine ⟨_, .parR (tr_resList_iff.mpr ⟨fun _ _ => trivial, p', hcom, rfl⟩), ?_⟩
  obtain ⟨hpermNew, _, hout⟩ := splitNewPkts_spec cfg (rl.2.map (·, v))
  have hpermP : (rl.2.map (·, v) ++ intl').Perm
      ((splitNewPkts cfg (rl.2.map (·, v))).2 ++
        (splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl') :=
    (List.Perm.append_right intl' hpermNew).trans (by simp [List.append_assoc])
  have hfresh : ∀ a ∈ cfg.localChans,
      ∀ kv ∈ (splitNewPkts cfg (rl.2.map (·, v))).2, kv.1 ≠ a := by
    intro a ha kv hkv heq
    exact hout kv hkv (heq ▸ ha)
  calc
    (withPackets (losers cfg.recvChans) ext).par (resList cfg.localChans p')
      ~ₚ (withPackets (losers cfg.recvChans) ext).par
          (resList cfg.localChans (withPackets cfg.perm (rl.2.map (·, v) ++ intl'))) :=
        bisim_congr_par_right _ <| bisim_congr_resList _ <|
          hbis'.trans <| (bisim_congr_withPackets intl' hbis).trans
            (bisim_withPackets_withPackets _ _ intl')
    _ ~ₚ (withPackets (losers cfg.recvChans) ext).par
          (resList cfg.localChans (withPackets cfg.perm
            ((splitNewPkts cfg (rl.2.map (·, v))).2 ++
              (splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl'))) :=
        bisim_congr_par_right _ <| bisim_congr_resList _ <| bisim_withPackets_perm _ hpermP
    _ ~ₚ cfg.state ((splitNewPkts cfg (rl.2.map (·, v))).2 ++ ext)
          ((splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl') :=
        bisim_netState_pullOut cfg ext intl' _ _ hfresh

private theorem net_drop_list_local {cfg : NetCfg Chan} (ext : List (Chan × Val))
    (drop rest : List (Chan × Val)) (hdrop : ∀ kv ∈ drop, kv.1 ∈ cfg.localChans) :
    cfg.τReach ext (drop ++ rest) ext rest := by
  induction drop with
  | nil => exact .refl _ _ _
  | cons kv drop ih =>
    have hkv : kv.1 ∈ cfg.localChans := hdrop kv List.mem_cons_self
    have hrest : ∀ x ∈ drop, x.1 ∈ cfg.localChans :=
      fun x hx => hdrop x (List.mem_cons_of_mem kv hx)
    exact (net_com_lose_local hkv (.refl _)).trans (ih hrest)

private theorem net_drop_all_val_local {cfg : NetCfg Chan} (ext : List (Chan × Val))
    (v : Val) (intl : List (Chan × Val)) (hintl : ∀ kv ∈ intl, kv.1 ∈ cfg.localChans) :
    ∃ intl', cfg.τReach ext intl ext intl' ∧
      (∀ kv ∈ intl', kv.1 ∈ cfg.localChans) ∧
      (∀ kv, kv ∈ intl' ↔ kv ∈ intl ∧ kv.2 ≠ v) := by
  classical
  let p₁ := intl.filter (fun kv : Chan × Val => decide (kv.2 = v))
  let p₂ := intl.filter (fun kv : Chan × Val => !decide (kv.2 = v))
  have hperm : intl.Perm (p₁ ++ p₂) := by
    have h := perm_filter_not_append_filter (fun kv : Chan × Val => !decide (kv.2 = v)) intl
    simpa [p₁, p₂] using h
  have hdropL : ∀ kv ∈ p₁, kv.1 ∈ cfg.localChans :=
    fun kv hkv => hintl kv (hperm.symm.subset (List.mem_append_left _ hkv))
  have hkeepL : ∀ kv ∈ p₂, kv.1 ∈ cfg.localChans :=
    fun kv hkv => hintl kv (hperm.symm.subset (List.mem_append_right _ hkv))
  have hmem : ∀ kv, kv ∈ p₂ ↔ kv ∈ intl ∧ kv.2 ≠ v := by
    intro kv
    simp [p₂]
  refine ⟨p₂, (NetCfg.τReach.of_perm cfg (.refl _) hperm).trans
    (net_drop_list_local ext p₁ p₂ hdropL), hkeepL, hmem⟩

private theorem net_dup_in_local {cfg : NetCfg Chan} (ext : List (Chan × Val))
    (l : Chan) (hl : l ∈ cfg.localChans) (v : Val) (intl : List (Chan × Val))
    (hmem : (l, v) ∈ intl) :
    cfg.τReach ext intl ext ((l, v) :: intl) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hmem
  have hperm₁ : (l₁ ++ (l, v) :: l₂).Perm ((l, v) :: (l₁ ++ l₂)) := List.perm_middle
  have hperm₂ : ([(l, v), (l, v)] ++ (l₁ ++ l₂)).Perm ((l, v) :: (l₁ ++ (l, v) :: l₂)) := by
    change ((l, v) :: ((l, v) :: (l₁ ++ l₂))).Perm ((l, v) :: (l₁ ++ (l, v) :: l₂))
    exact List.Perm.cons _ List.perm_middle.symm
  exact (net_com_dup_local hl hperm₁).trans (NetCfg.τReach.of_perm cfg (.refl _) hperm₂)

private theorem net_replicate_m_local {cfg : NetCfg Chan} (ext : List (Chan × Val))
    (m : Chan) (hm : m ∈ cfg.localChans) (v : Val) (intl : List (Chan × Val))
    (hmem : (m, v) ∈ intl) (k : ℕ) :
    cfg.τReach ext intl ext (List.replicate k (m, v) ++ intl) := by
  induction k with
  | zero => exact .refl _ _ _
  | succ k ih =>
    refine ih.trans ?_
    have hmem' : (m, v) ∈ List.replicate k (m, v) ++ intl := List.mem_append_right _ hmem
    have hdup := net_dup_in_local ext m hm v (List.replicate k (m, v) ++ intl) hmem'
    simpa [List.replicate_succ] using hdup

private theorem multicast_τReach_walk {cfg : NetCfg Chan} (hvalid : ValidNetCfg cfg)
    {ext intl : List (Chan × Val)} {l l' : Chan} (v : Val)
    (hstep : Relation.ReflTransGen (LocalStep cfg.relayRules cfg.localChans) l l') :
    cfg.τReach ext ((l, v) :: intl) ext ((l', v) :: intl) := by
  induction hstep with
  | refl => exact .refl _ _ _
  | @tail a b _ hab ih =>
    refine ih.trans ?_
    obtain ⟨hbL, rl, hrl, rfl, hbmem⟩ := hab
    have hfire := net_com_relayRule (cfg := cfg) (ext := ext) (intl := (rl.1, v) :: intl)
      (intl' := intl) hrl (.refl _)
    dsimp only at hfire
    have hspec := splitNewPkts_spec cfg (rl.2.map (·, v))
    obtain ⟨hpermNew, hinL, houtL⟩ := hspec
    have houtRecv : ∀ kv ∈ (splitNewPkts cfg (rl.2.map (·, v))).2, kv.1 ∈ cfg.recvChans := by
      intro kv hkv
      have hmem : kv ∈ rl.2.map (·, v) := hpermNew.symm.subset (List.mem_append_left _ hkv)
      rw [List.mem_map] at hmem
      obtain ⟨c, hc, rfl⟩ := hmem
      rcases hvalid.relay_targets rl hrl c hc with hcL | hcR
      · exact absurd hcL (houtL _ hkv)
      · exact hcR
    have hbv : (b, v) ∈ (splitNewPkts cfg (rl.2.map (·, v))).1 := by
      have hmem : (b, v) ∈ rl.2.map (·, v) := List.mem_map.mpr ⟨b, hbmem, rfl⟩
      rcases List.mem_append.mp (hpermNew.subset hmem) with hbad | hgood
      · exact absurd hbL (houtL _ hbad)
      · exact hgood
    obtain ⟨in₁, in₂, hinEq⟩ := List.mem_iff_append.mp hbv
    have hpermIn : ((splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl).Perm
        ((in₁ ++ in₂) ++ ((b, v) :: intl)) := by
      rw [hinEq, List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_middle.symm
    have hdropExt := net_drop_all_ext (cfg := cfg)
      (intl := (splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl) (ext := ext) houtRecv
    have hdropIn := net_drop_list_local (cfg := cfg) ext (in₁ ++ in₂) ((b, v) :: intl)
      (fun kv hkv => by
        have hk : kv ∈ (splitNewPkts cfg (rl.2.map (·, v))).1 := by
          rw [hinEq]
          rcases List.mem_append.mp hkv with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        exact hinL kv hk)
    exact hfire.trans (hdropExt.trans ((NetCfg.τReach.of_perm cfg (.refl _) hpermIn).trans hdropIn))

private theorem multicast_τReach_deliver_one {cfg : NetCfg Chan} (hvalid : ValidNetCfg cfg)
    (hreach : ∀ l ∈ cfg.localChans, ∀ r ∈ cfg.recvChans,
      ∃ l' ∈ cfg.localChans, Relation.ReflTransGen (LocalStep cfg.relayRules cfg.localChans) l l' ∧
        ∃ rl ∈ cfg.relayRules, rl.1 = l' ∧ r ∈ rl.2)
    {ext intl : List (Chan × Val)} {l₀ r : Chan} {v : Val}
    (hl₀ : (l₀, v) ∈ intl) (hl₀L : l₀ ∈ cfg.localChans) (hrR : r ∈ cfg.recvChans) :
    cfg.τReach ext intl ((r, v) :: ext) intl := by
  obtain ⟨l', _, hwalk, rl, hrl, rfl, hrmem⟩ := hreach l₀ hl₀L r hrR
  have hdup := net_dup_in_local (cfg := cfg) ext l₀ hl₀L v intl hl₀
  have hwalk' := multicast_τReach_walk (ext := ext) (intl := intl) hvalid v hwalk
  have hfire := net_com_relayRule (cfg := cfg) (ext := ext) (intl := (rl.1, v) :: intl)
    (intl' := intl) hrl (.refl _)
  dsimp only at hfire
  have hspec := splitNewPkts_spec cfg (rl.2.map (·, v))
  obtain ⟨hpermNew, hinL, houtL⟩ := hspec
  have hrv : (r, v) ∈ (splitNewPkts cfg (rl.2.map (·, v))).2 := by
    have hmem : (r, v) ∈ rl.2.map (·, v) := List.mem_map.mpr ⟨r, hrmem, rfl⟩
    rcases List.mem_append.mp (hpermNew.subset hmem) with hgood | hbad
    · exact hgood
    · exact absurd (hinL _ hbad) (fun hL => hvalid.local_not_recv r hL hrR)
  obtain ⟨out₁, out₂, houtEq⟩ := List.mem_iff_append.mp hrv
  have hpermOut : ((splitNewPkts cfg (rl.2.map (·, v))).2 ++ ext).Perm
      ((out₁ ++ out₂) ++ ((r, v) :: ext)) := by
    rw [houtEq, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_middle.symm
  have houtRecv : ∀ kv ∈ out₁ ++ out₂, kv.1 ∈ cfg.recvChans := by
    intro kv hkv
    have hk : kv ∈ (splitNewPkts cfg (rl.2.map (·, v))).2 := by
      rw [houtEq]
      rcases List.mem_append.mp hkv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hmem : kv ∈ rl.2.map (·, v) := hpermNew.symm.subset (List.mem_append_left _ hk)
    rw [List.mem_map] at hmem
    obtain ⟨c, hc, rfl⟩ := hmem
    rcases hvalid.relay_targets rl hrl c hc with hcL | hcR
    · exact absurd hcL (houtL _ hk)
    · exact hcR
  have hdropExt := net_drop_all_ext (cfg := cfg)
    (intl := (splitNewPkts cfg (rl.2.map (·, v))).1 ++ intl) (ext := (r, v) :: ext) houtRecv
  have hdropIn := net_drop_list_local (cfg := cfg) ((r, v) :: ext)
    (splitNewPkts cfg (rl.2.map (·, v))).1 intl hinL
  exact hdup.trans (hwalk'.trans (hfire.trans
    ((NetCfg.τReach.of_perm cfg hpermOut (.refl _)).trans (hdropExt.trans hdropIn))))

private theorem direct_τReach_deliver_list {cfg : NetCfg Chan} (hvalid : ValidNetCfg cfg)
    {m : Chan} (hm : [m] = cfg.localChans)
    (hrel : ∀ r ∈ cfg.recvChans, (m, [r]) ∈ cfg.relayRules)
    {ext mintl : List (Chan × Val)} {rs : List Chan} {v : Val}
    (hrs : ∀ r ∈ rs, r ∈ cfg.recvChans) (hmem : (m, v) ∈ mintl) :
    cfg.τReach ext mintl (rs.map (·, v) ++ ext) mintl := by
  induction rs generalizing ext with
  | nil => exact .refl _ _ _
  | cons r rs ih =>
    have hmL : m ∈ cfg.localChans := hm ▸ List.mem_cons_self
    have hrR : r ∈ cfg.recvChans := hrs r List.mem_cons_self
    have hrs' : ∀ x ∈ rs, x ∈ cfg.recvChans := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    have hdup := net_dup_in_local (cfg := cfg) ext m hmL v mintl hmem
    have hfire := net_com_relayRule (cfg := cfg) (ext := ext) (intl := (m, v) :: mintl)
      (intl' := mintl) (hrel r hrR) (.refl _)
    dsimp only at hfire
    have hnotL : r ∉ cfg.localChans := fun h => hvalid.local_not_recv r h hrR
    have hsplit1 : (splitNewPkts cfg ([r].map (·, v))).1 = [] := by
      classical
      simp [splitNewPkts, hnotL]
    have hsplit2 : (splitNewPkts cfg ([r].map (·, v))).2 = [(r, v)] := by
      classical
      simp [splitNewPkts, hnotL]
    rw [hsplit1, hsplit2] at hfire
    have hstep : cfg.τReach ext mintl ((r, v) :: ext) mintl :=
      hdup.trans hfire
    have hih := ih (ext := (r, v) :: ext) hrs'
    have hperm : (rs.map (·, v) ++ ((r, v) :: ext)).Perm (((r :: rs).map (·, v)) ++ ext) := by
      rw [List.map_cons, List.cons_append]
      exact List.perm_middle
    exact hstep.trans (hih.trans (NetCfg.τReach.of_perm cfg hperm (.refl _)))

private theorem sendRule_heqv_aux {sr : Chan × List Chan} (hne : sr.2 ≠ []) (v : Val)
    {a b : List (Chan × Val)} {m : Chan}
    (heqv : ∀ w : Val, (∃ kv ∈ a, kv.2 = w) ↔ (∃ kv ∈ b, kv.2 = w)) :
    ∀ w : Val, (∃ kv ∈ sr.2.map (·, v) ++ a, kv.2 = w) ↔
      (∃ kv ∈ [(m, v)] ++ b, kv.2 = w) := by
  intro w
  obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil sr.2 hne
  constructor
  · rintro ⟨kv, hkv, rfl⟩
    rcases List.mem_append.mp hkv with h | h
    · rw [List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨(m, v), List.mem_cons_self, rfl⟩
    · obtain ⟨kv', hkv', hval⟩ := (heqv kv.2).mp ⟨kv, h, rfl⟩
      exact ⟨kv', List.mem_cons_of_mem _ hkv', hval⟩
  · rintro ⟨kv, hkv, rfl⟩
    rcases List.mem_cons.mp hkv with rfl | h
    · exact ⟨(l₀, v), List.mem_append_left _ (List.mem_map.mpr ⟨l₀, hl₀, rfl⟩), rfl⟩
    · obtain ⟨kv', hkv', hval⟩ := (heqv kv.2).mpr ⟨kv, h, rfl⟩
      exact ⟨kv', List.mem_append_right _ hkv', hval⟩

private theorem sync_drop_val {cfg₂ : NetCfg Chan}
    {ext ext' intl₁ intl₁' intl₂ : List (Chan × Val)} (v : Val)
    (heqv : ∀ w : Val, (∃ kv ∈ intl₁, kv.2 = w) ↔ (∃ kv ∈ intl₂, kv.2 = w))
    (hintl₂ : ∀ kv ∈ intl₂, kv.1 ∈ cfg₂.localChans)
    (hv_old : ∃ kv ∈ intl₁, kv.2 = v)
    (hother : ∀ w : Val, w ≠ v → ((∃ kv ∈ intl₁', kv.2 = w) ↔ (∃ kv ∈ intl₁, kv.2 = w)))
    (hτ₂ : cfg₂.τReach ext intl₂ ext' intl₂) :
    ∃ intl₂', cfg₂.τReach ext intl₂ ext' intl₂' ∧
      (∀ kv ∈ intl₂', kv.1 ∈ cfg₂.localChans) ∧
      (∀ w : Val, (∃ kv ∈ intl₁', kv.2 = w) ↔ (∃ kv ∈ intl₂', kv.2 = w)) := by
  classical
  by_cases hstill : ∃ kv ∈ intl₁', kv.2 = v
  · refine ⟨intl₂, hτ₂, hintl₂, fun w => ?_⟩
    by_cases hw : w = v
    · subst hw
      exact ⟨fun _ => (heqv _).mp hv_old, fun _ => hstill⟩
    · exact (hother w hw).trans (heqv w)
  · obtain ⟨intl₂', hτdrop, hintl₂', hmem⟩ :=
      net_drop_all_val_local (cfg := cfg₂) ext' v intl₂ hintl₂
    refine ⟨intl₂', hτ₂.trans hτdrop, hintl₂', fun w => ?_⟩
    by_cases hw : w = v
    · subst hw
      exact ⟨fun h => absurd h hstill,
        fun ⟨kv, hkv, hval⟩ => absurd hval ((hmem kv).mp hkv).2⟩
    · rw [hother w hw, heqv w]
      constructor
      · rintro ⟨kv, hkv, rfl⟩
        exact ⟨kv, (hmem kv).mpr ⟨hkv, hw⟩, rfl⟩
      · rintro ⟨kv, hkv, rfl⟩
        exact ⟨kv, ((hmem kv).mp hkv).1, rfl⟩

private theorem perm_cons_val_other {a b : List (Chan × Val)} {l : Chan} {v : Val}
    (hperm : a.Perm ((l, v) :: b)) :
    ∀ w : Val, w ≠ v → ((∃ kv ∈ b, kv.2 = w) ↔ (∃ kv ∈ a, kv.2 = w)) := by
  intro w hw
  constructor
  · rintro ⟨kv, hkv, rfl⟩
    exact ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ hkv), rfl⟩
  · rintro ⟨kv, hkv, rfl⟩
    rcases List.mem_cons.mp (hperm.subset hkv) with rfl | h
    · exact absurd rfl hw
    · exact ⟨kv, h, rfl⟩

private theorem perm_cons_dup_val {a b : List (Chan × Val)} {l : Chan} {v : Val}
    (hperm : a.Perm ((l, v) :: b)) :
    ∀ w : Val, (∃ kv ∈ [(l, v), (l, v)] ++ b, kv.2 = w) ↔ (∃ kv ∈ a, kv.2 = w) := by
  intro w
  constructor
  · rintro ⟨kv, hkv, rfl⟩
    rcases List.mem_cons.mp hkv with rfl | h
    · exact ⟨(l, v), hperm.symm.subset List.mem_cons_self, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨(l, v), hperm.symm.subset List.mem_cons_self, rfl⟩
      · exact ⟨kv, hperm.symm.subset (List.mem_cons_of_mem _ h'), rfl⟩
  · rintro ⟨kv, hkv, rfl⟩
    rcases List.mem_cons.mp (hperm.subset hkv) with rfl | h
    · exact ⟨(l, v), List.mem_cons_self, rfl⟩
    · exact ⟨kv, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), rfl⟩

private inductive BroadcastSimRel (cfgM cfgD : NetCfg Chan) :
    Proc Chan Val → Proc Chan Val → Prop where
  | mk (ext intl mintl : List (Chan × Val))
      (hintl : ∀ kv ∈ intl, kv.1 ∈ cfgM.localChans)
      (hmintl : ∀ kv ∈ mintl, kv.1 ∈ cfgD.localChans)
      (heqv : ∀ v : Val, (∃ kv ∈ intl, kv.2 = v) ↔ (∃ kv ∈ mintl, kv.2 = v)) :
      BroadcastSimRel cfgM cfgD (cfgM.state ext intl) (cfgD.state ext mintl)

private theorem broadcastSimRel_isSWBisimUpToStrong
    {sendRules : List (Chan × List Chan)} {recvChans localChans : List Chan}
    {relayRules : List (Chan × List Chan)} {m : Chan}
    (hm_fresh : m ∉ recvChans ∧ ∀ sr ∈ sendRules, sr.1 ≠ m)
    (hL_fresh : ∀ l ∈ localChans, l ∉ recvChans ∧ ∀ sr ∈ sendRules, sr.1 ≠ l)
    (hsendRules : ∀ sr ∈ sendRules, sr.2 ≠ [] ∧ ∀ l ∈ sr.2, l ∈ localChans)
    (hrelayRules : ∀ rl ∈ relayRules,
      rl.1 ∈ localChans ∧ ∀ c ∈ rl.2, c ∈ localChans ∨ c ∈ recvChans)
    (hreach : ∀ l ∈ localChans, ∀ r ∈ recvChans,
      ∃ l' ∈ localChans, Relation.ReflTransGen (LocalStep relayRules localChans) l l' ∧
        ∃ rl ∈ relayRules, rl.1 = l' ∧ r ∈ rl.2) :
    let cfgM : NetCfg Chan := ⟨sendRules, recvChans, localChans, relayRules⟩
    let cfgD : NetCfg Chan :=
      ⟨sendRules.map fun sr => (sr.1, [m]), recvChans, [m],
        recvChans.map fun r => (m, [r])⟩
    IsSWBisimulationUpToStrong Proc.lts
      (BroadcastSimRel (Chan := Chan) (Val := Val) cfgM cfgD) := by
  intro cfgM cfgD s₁ s₂ hr μ
  have hvalidM : ValidNetCfg cfgM :=
    { local_not_recv := fun l hl => (hL_fresh l hl).1
      send_not_local := fun sr hsr hl => (hL_fresh sr.1 hl).2 sr hsr rfl
      send_targets := fun sr hsr => (hsendRules sr hsr).2
      relay_src := fun rl hrl => (hrelayRules rl hrl).1
      relay_targets := fun rl hrl => (hrelayRules rl hrl).2 }
  have hvalidD : ValidNetCfg cfgD :=
    { local_not_recv := fun l hl => by
        simp only [cfgD, List.mem_singleton] at hl; subst hl; exact hm_fresh.1
      send_not_local := fun sr hsr hl => by
        simp only [cfgD, List.mem_map, List.mem_singleton] at hsr hl
        obtain ⟨sr₀, hsr₀, rfl⟩ := hsr
        exact hm_fresh.2 sr₀ hsr₀ hl
      send_targets := fun sr hsr l hl => by
        simp only [cfgD, List.mem_map] at hsr
        obtain ⟨sr₀, _, rfl⟩ := hsr
        simpa [cfgD] using hl
      relay_src := fun rl hrl => by
        simp only [cfgD, List.mem_map] at hrl
        obtain ⟨r, _, rfl⟩ := hrl
        simp [cfgD]
      relay_targets := fun rl hrl c hc => by
        simp only [cfgD, List.mem_map] at hrl
        obtain ⟨r, hr, rfl⟩ := hrl
        simp only [List.mem_singleton] at hc
        subst hc
        exact Or.inr hr }
  have hrelD : ∀ r ∈ cfgD.recvChans, (m, [r]) ∈ cfgD.relayRules := fun r hr =>
    List.mem_map.mpr ⟨r, hr, rfl⟩
  cases hr with
  | mk ext intl mintl hintl hmintl heqv =>
    constructor
    · intro s₁' htr
      rcases tr_netState hvalidM hintl htr with
        ⟨c, v, ext', hperm, rfl, hs'⟩ |
        ⟨r, hrR, v, rfl, hs'⟩ |
        ⟨r, hrR, v, ext', hperm, rfl, hs'⟩ |
        ⟨sr, hsr, v, rfl, hs'⟩ |
        ⟨sr, hsr, v, ext', hperm, rfl, hs'⟩ |
        ⟨l, hlL, v, intl', hperm, rfl, hs' | hs'⟩ |
        ⟨rl, hrl, v, intl', hperm, rfl, hs'⟩
      · obtain ⟨s₂', htr₂, hs₂'⟩ := net_send_ext (cfg := cfgD) (intl := mintl) hperm
        exact ⟨s₂', .single htr₂, ⟨_, hs', _, .mk ext' intl mintl hintl hmintl heqv, hs₂'.symm⟩⟩
      · obtain ⟨s₂', htr₂, hs₂'⟩ :=
          net_recv_loser (cfg := cfgD) (ext := ext) (intl := mintl) hrR v
        exact ⟨s₂', .single htr₂, ⟨_, hs', _, .mk ext intl mintl hintl hmintl heqv, hs₂'.symm⟩⟩
      · obtain ⟨s₂', hτ₂, hs₂'⟩ := net_com_loser (cfg := cfgD) (intl := mintl) hrR hperm
        exact ⟨s₂', (lts.sTr_τSTr_iff).mpr hτ₂,
          ⟨_, hs', _, .mk ext' intl mintl hintl hmintl heqv, hs₂'.symm⟩⟩
      · have hsrD : (sr.1, [m]) ∈ cfgD.sendRules := List.mem_map.mpr ⟨sr, hsr, rfl⟩
        obtain ⟨s₂', htr₂, hs₂'⟩ :=
          net_recv_sendRule hvalidD (ext := ext) (intl := mintl) hsrD v
        have hintl' : ∀ kv ∈ sr.2.map (·, v) ++ intl, kv.1 ∈ cfgM.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · rw [List.mem_map] at h
            obtain ⟨l, hl, rfl⟩ := h
            exact (hsendRules sr hsr).2 l hl
          · exact hintl kv h
        have hmintl' : ∀ kv ∈ [(m, v)] ++ mintl, kv.1 ∈ cfgD.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · simp only [List.mem_singleton] at h; subst h; simp [cfgD]
          · exact hmintl kv h
        refine ⟨s₂', .single htr₂,
          ⟨_, hs', _, .mk _ _ _ hintl' hmintl' (sendRule_heqv_aux (hsendRules sr hsr).1 v heqv),
            ?_⟩⟩
        simpa using hs₂'.symm
      · have hsrD : (sr.1, [m]) ∈ cfgD.sendRules := List.mem_map.mpr ⟨sr, hsr, rfl⟩
        obtain ⟨s₂', hτ₂, hs₂'⟩ := net_com_sendRule hvalidD (intl := mintl) hsrD hperm
        have hintl' : ∀ kv ∈ sr.2.map (·, v) ++ intl, kv.1 ∈ cfgM.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · rw [List.mem_map] at h
            obtain ⟨l, hl, rfl⟩ := h
            exact (hsendRules sr hsr).2 l hl
          · exact hintl kv h
        have hmintl' : ∀ kv ∈ [(m, v)] ++ mintl, kv.1 ∈ cfgD.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · simp only [List.mem_singleton] at h; subst h; simp [cfgD]
          · exact hmintl kv h
        refine ⟨s₂', (lts.sTr_τSTr_iff).mpr hτ₂,
          ⟨_, hs', _, .mk _ _ _ hintl' hmintl' (sendRule_heqv_aux (hsendRules sr hsr).1 v heqv),
            ?_⟩⟩
        simpa using hs₂'.symm
      · have hintl' : ∀ kv ∈ intl', kv.1 ∈ cfgM.localChans :=
          fun kv hkv => hintl kv (hperm.symm.subset (List.mem_cons_of_mem _ hkv))
        have hv_old : ∃ kv ∈ intl, kv.2 = v :=
          ⟨(l, v), hperm.symm.subset List.mem_cons_self, rfl⟩
        obtain ⟨mintl', ⟨s₂', hτ₂, hs₂'⟩, hmintl', heqv'⟩ := sync_drop_val v heqv hmintl hv_old
          (perm_cons_val_other hperm) (NetCfg.τReach.refl cfgD ext mintl)
        exact ⟨s₂', (lts.sTr_τSTr_iff).mpr hτ₂,
          ⟨_, hs', _, .mk ext intl' mintl' hintl' hmintl' heqv', hs₂'.symm⟩⟩
      · have hintl' : ∀ kv ∈ [(l, v), (l, v)] ++ intl', kv.1 ∈ cfgM.localChans := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | h
          · exact hlL
          · rcases List.mem_cons.mp h with rfl | h'
            · exact hlL
            · exact hintl kv (hperm.symm.subset (List.mem_cons_of_mem _ h'))
        have heqv' : ∀ w : Val, (∃ kv ∈ [(l, v), (l, v)] ++ intl', kv.2 = w) ↔
            (∃ kv ∈ mintl, kv.2 = w) :=
          fun w => (perm_cons_dup_val hperm w).trans (heqv w)
        exact ⟨cfgD.state ext mintl, .refl,
          ⟨_, hs', _, .mk ext _ mintl hintl' hmintl heqv', strongBisim_refl _⟩⟩
      · dsimp only at hs'
        set sp := splitNewPkts cfgM (rl.2.map (·, v))
        obtain ⟨hpermNew, hinL, houtL⟩ := splitNewPkts_spec cfgM (rl.2.map (·, v))
        have hintl' : ∀ kv ∈ sp.1 ++ intl', kv.1 ∈ cfgM.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · exact hinL kv h
          · exact hintl kv (hperm.symm.subset (List.mem_cons_of_mem _ h))
        have hv_old : ∃ kv ∈ intl, kv.2 = v :=
          ⟨(rl.1, v), hperm.symm.subset List.mem_cons_self, rfl⟩
        have hm_mem : (m, v) ∈ mintl := by
          obtain ⟨kv, hkv, hval⟩ := (heqv v).mp hv_old
          have hm0 : kv.1 = m := by
            have := hmintl kv hkv
            simpa [cfgD] using this
          exact hm0 ▸ hval ▸ hkv
        have hout_recv : ∀ r ∈ sp.2.map Prod.fst, r ∈ cfgD.recvChans := by
          intro r hr
          rw [List.mem_map] at hr
          obtain ⟨kv, hkv, rfl⟩ := hr
          have hmem : kv ∈ rl.2.map (·, v) := hpermNew.symm.subset (List.mem_append_left _ hkv)
          rw [List.mem_map] at hmem
          obtain ⟨c, hc, rfl⟩ := hmem
          rcases hvalidM.relay_targets rl hrl c hc with hcL | hcR
          · exact absurd hcL (houtL _ hkv)
          · exact hcR
        have hout_map : (sp.2.map Prod.fst).map (·, v) = sp.2 := by
          rw [List.map_map]
          have hsnd : ∀ kv ∈ sp.2, ((fun x => (x, v)) ∘ Prod.fst) kv = kv := by
            intro kv hkv
            have hmem : kv ∈ rl.2.map (·, v) := hpermNew.symm.subset (List.mem_append_left _ hkv)
            rw [List.mem_map] at hmem
            obtain ⟨c, _, rfl⟩ := hmem
            rfl
          exact (List.map_congr_left hsnd).trans (List.map_id _)
        have hdeliv : cfgD.τReach ext mintl (sp.2 ++ ext) mintl := by
          simpa [hout_map] using
            direct_τReach_deliver_list hvalidD (m := m) rfl hrelD hout_recv hm_mem
        have hother : ∀ w : Val, w ≠ v →
            ((∃ kv ∈ sp.1 ++ intl', kv.2 = w) ↔ (∃ kv ∈ intl, kv.2 = w)) := by
          intro w hw
          have hnone : ∀ kv ∈ sp.1, kv.2 ≠ w := by
            intro kv hkv
            have hmem : kv ∈ rl.2.map (·, v) := hpermNew.symm.subset (List.mem_append_right _ hkv)
            rw [List.mem_map] at hmem
            obtain ⟨c, _, rfl⟩ := hmem
            exact hw.symm
          rw [← (perm_cons_val_other hperm w hw)]
          constructor
          · rintro ⟨kv, hkv, rfl⟩
            rcases List.mem_append.mp hkv with h | h
            · exact absurd rfl (hnone kv h)
            · exact ⟨kv, h, rfl⟩
          · rintro ⟨kv, hkv, rfl⟩
            exact ⟨kv, List.mem_append_right _ hkv, rfl⟩
        obtain ⟨mintl', ⟨s₂', hτ₂, hs₂'⟩, hmintl', heqv'⟩ :=
          sync_drop_val v heqv hmintl hv_old hother hdeliv
        exact ⟨s₂', (lts.sTr_τSTr_iff).mpr hτ₂,
          ⟨_, hs', _, .mk (sp.2 ++ ext) (sp.1 ++ intl') mintl' hintl' hmintl' heqv', hs₂'.symm⟩⟩
    · intro s₂' htr
      rcases tr_netState hvalidD hmintl htr with
        ⟨c, v, ext', hperm, rfl, hs'⟩ |
        ⟨r, hrR, v, rfl, hs'⟩ |
        ⟨r, hrR, v, ext', hperm, rfl, hs'⟩ |
        ⟨sr, hsr, v, rfl, hs'⟩ |
        ⟨sr, hsr, v, ext', hperm, rfl, hs'⟩ |
        ⟨l, hlL, v, mintl', hperm, rfl, hs' | hs'⟩ |
        ⟨rl, hrl, v, mintl', hperm, rfl, hs'⟩
      · obtain ⟨s₁', htr₁, hs₁'⟩ := net_send_ext (cfg := cfgM) (intl := intl) hperm
        exact ⟨s₁', .single htr₁, ⟨_, hs₁', _, .mk ext' intl mintl hintl hmintl heqv, hs'.symm⟩⟩
      · obtain ⟨s₁', htr₁, hs₁'⟩ :=
          net_recv_loser (cfg := cfgM) (ext := ext) (intl := intl) hrR v
        exact ⟨s₁', .single htr₁, ⟨_, hs₁', _, .mk ext intl mintl hintl hmintl heqv, hs'.symm⟩⟩
      · obtain ⟨s₁', hτ₁, hs₁'⟩ := net_com_loser (cfg := cfgM) (intl := intl) hrR hperm
        exact ⟨s₁', (lts.sTr_τSTr_iff).mpr hτ₁,
          ⟨_, hs₁', _, .mk ext' intl mintl hintl hmintl heqv, hs'.symm⟩⟩
      · obtain ⟨sr₀, hsr₀, rfl⟩ := List.mem_map.mp hsr
        dsimp only at hs' ⊢
        obtain ⟨s₁', htr₁, hs₁'⟩ :=
          net_recv_sendRule hvalidM (ext := ext) (intl := intl) hsr₀ v
        have hintl' : ∀ kv ∈ sr₀.2.map (·, v) ++ intl, kv.1 ∈ cfgM.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · rw [List.mem_map] at h
            obtain ⟨l, hl, rfl⟩ := h
            exact (hsendRules sr₀ hsr₀).2 l hl
          · exact hintl kv h
        have hmintl' : ∀ kv ∈ [(m, v)] ++ mintl, kv.1 ∈ cfgD.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · simp only [List.mem_singleton] at h; subst h; simp [cfgD]
          · exact hmintl kv h
        refine ⟨s₁', .single htr₁,
          ⟨_, hs₁', _, .mk _ _ _ hintl' hmintl' (sendRule_heqv_aux (hsendRules sr₀ hsr₀).1 v heqv),
            ?_⟩⟩
        simpa using hs'.symm
      · obtain ⟨sr₀, hsr₀, rfl⟩ := List.mem_map.mp hsr
        dsimp only at hperm hs' ⊢
        obtain ⟨s₁', hτ₁, hs₁'⟩ := net_com_sendRule hvalidM (intl := intl) hsr₀ hperm
        have hintl' : ∀ kv ∈ sr₀.2.map (·, v) ++ intl, kv.1 ∈ cfgM.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · rw [List.mem_map] at h
            obtain ⟨l, hl, rfl⟩ := h
            exact (hsendRules sr₀ hsr₀).2 l hl
          · exact hintl kv h
        have hmintl' : ∀ kv ∈ [(m, v)] ++ mintl, kv.1 ∈ cfgD.localChans := by
          intro kv hkv
          rcases List.mem_append.mp hkv with h | h
          · simp only [List.mem_singleton] at h; subst h; simp [cfgD]
          · exact hmintl kv h
        refine ⟨s₁', (lts.sTr_τSTr_iff).mpr hτ₁,
          ⟨_, hs₁', _, .mk _ _ _ hintl' hmintl' (sendRule_heqv_aux (hsendRules sr₀ hsr₀).1 v heqv),
            ?_⟩⟩
        simpa using hs'.symm
      · have hmintl' : ∀ kv ∈ mintl', kv.1 ∈ cfgD.localChans :=
          fun kv hkv => hmintl kv (hperm.symm.subset (List.mem_cons_of_mem _ hkv))
        have hv_old : ∃ kv ∈ mintl, kv.2 = v :=
          ⟨(l, v), hperm.symm.subset List.mem_cons_self, rfl⟩
        obtain ⟨intl', ⟨s₁', hτ₁, hs₁'⟩, hintl', heqv''⟩ :=
          sync_drop_val v (fun w => (heqv w).symm) hintl hv_old
            (perm_cons_val_other hperm) (NetCfg.τReach.refl cfgM ext intl)
        exact ⟨s₁', (lts.sTr_τSTr_iff).mpr hτ₁,
          ⟨_, hs₁', _, .mk ext intl' mintl' hintl' hmintl' (fun w => (heqv'' w).symm), hs'.symm⟩⟩
      · have hmintl' : ∀ kv ∈ [(l, v), (l, v)] ++ mintl', kv.1 ∈ cfgD.localChans := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | h
          · exact hlL
          · rcases List.mem_cons.mp h with rfl | h'
            · exact hlL
            · exact hmintl kv (hperm.symm.subset (List.mem_cons_of_mem _ h'))
        have heqv' : ∀ w : Val, (∃ kv ∈ intl, kv.2 = w) ↔
            (∃ kv ∈ [(l, v), (l, v)] ++ mintl', kv.2 = w) :=
          fun w => (heqv w).trans (perm_cons_dup_val hperm w).symm
        exact ⟨cfgM.state ext intl, .refl,
          ⟨_, strongBisim_refl _, _, .mk ext intl _ hintl hmintl' heqv', hs'.symm⟩⟩
      · obtain ⟨r, hrR, rfl⟩ := List.mem_map.mp hrl
        dsimp only at hperm hs' ⊢
        have hr_notL : r ∉ cfgD.localChans := fun hL => hvalidD.local_not_recv r hL hrR
        have hsplit : splitNewPkts cfgD (([r] : List Chan).map (·, v)) = ([], [(r, v)]) := by
          classical
          simp [splitNewPkts, hr_notL]
        rw [hsplit] at hs'
        dsimp only [List.nil_append] at hs'
        have hmintl' : ∀ kv ∈ mintl', kv.1 ∈ cfgD.localChans :=
          fun kv hkv => hmintl kv (hperm.symm.subset (List.mem_cons_of_mem _ hkv))
        have hv_old : ∃ kv ∈ mintl, kv.2 = v :=
          ⟨(m, v), hperm.symm.subset List.mem_cons_self, rfl⟩
        obtain ⟨⟨l₀, v₀⟩, hl₀_mem, hval⟩ := (heqv v).mpr hv_old
        dsimp only at hval
        subst hval
        have hl₀L : l₀ ∈ cfgM.localChans := hintl (l₀, v₀) hl₀_mem
        have hdeliv : cfgM.τReach ext intl ((r, v₀) :: ext) intl :=
          multicast_τReach_deliver_one hvalidM hreach hl₀_mem hl₀L hrR
        obtain ⟨intl', ⟨s₁', hτ₁, hs₁'⟩, hintl', heqv''⟩ :=
          sync_drop_val v₀ (fun w => (heqv w).symm) hintl hv_old
            (perm_cons_val_other hperm) hdeliv
        exact ⟨s₁', (lts.sTr_τSTr_iff).mpr hτ₁,
          ⟨_, hs₁', _, .mk ((r, v₀) :: ext) intl' mintl' hintl' hmintl'
            (fun w => (heqv'' w).symm), hs'.symm⟩⟩

end GeneralNetworkProof

end Proc

open Proc

section PublicBroadcastTheorems

variable {Chan : Type u} {Val : Type v}

/-- **General multicast-to-broadcast equivalence**:
any unreliable multicast network whose local channels all reach every receive channel is weakly
bisimilar up to loss on `recvChans` to direct broadcast over an internal medium `m`. -/
theorem general_multicast_equiv_direct_broadcast
    (sendRules : List (Chan × List Chan)) (recvChans localChans : List Chan)
    (relayRules : List (Chan × List Chan)) (m : Chan)
    (hm_fresh : m ∉ recvChans ∧ ∀ sr ∈ sendRules, sr.1 ≠ m)
    (hL_fresh : ∀ l ∈ localChans, l ∉ recvChans ∧ ∀ sr ∈ sendRules, sr.1 ≠ l)
    (hsendRules : ∀ sr ∈ sendRules, sr.2 ≠ [] ∧ ∀ l ∈ sr.2, l ∈ localChans)
    (hrelayRules : ∀ rl ∈ relayRules,
      rl.1 ∈ localChans ∧ ∀ c ∈ rl.2, c ∈ localChans ∨ c ∈ recvChans)
    (hreach : ∀ l ∈ localChans, ∀ r ∈ recvChans,
      ∃ l' ∈ localChans, Relation.ReflTransGen (LocalStep relayRules localChans) l l' ∧
        ∃ rl ∈ relayRules, rl.1 = l' ∧ r ∈ rl.2) :
    WeakBisimUpToLoss recvChans
      (multicastNet sendRules localChans relayRules : Proc Chan Val)
      (directNet sendRules recvChans m) := by
  let cfgM : NetCfg Chan := ⟨sendRules, recvChans, localChans, relayRules⟩
  let cfgD : NetCfg Chan :=
    ⟨sendRules.map fun sr => (sr.1, [m]), recvChans, [m],
      recvChans.map fun r => (m, [r])⟩
  have hbisim : IsSWBisimulationUpToStrong Proc.lts
      (BroadcastSimRel (Chan := Chan) (Val := Val) cfgM cfgD) :=
    broadcastSimRel_isSWBisimUpToStrong hm_fresh hL_fresh hsendRules hrelayRules hreach
  have heqv : cfgM.state ([] : List (Chan × Val)) [] ≈ₚ cfgD.state [] [] :=
    hbisim.le_weakBisimilarity (.mk [] [] [] (by simp) (by simp) (fun _ => Iff.rfl))
  have hM : (losers recvChans : Proc Chan Val).par (multicastNet sendRules localChans relayRules) =
      cfgM.state [] [] := by
    simp only [NetCfg.state, NetCfg.perm, cfgM, multicastNet, withPackets_nil]
  have hD : (losers recvChans : Proc Chan Val).par (directNet sendRules recvChans m) ~ₚ
      cfgD.state [] [] := by
    have hdup : (duploser m : Proc Chan Val) ~ₚ duplosers [m] :=
      (bisim_par_nil (duploser m)).symm
    have hinner := bisim_congr_par_left
      ((parList (sendRules.map fun sr => bridge sr.1 m)).par
        (parList (recvChans.map fun r => bridge m r))) hdup
    have hbridge1 : distributors (sendRules.map fun sr => (sr.1, [m])) =
        (parList (sendRules.map fun sr => bridge sr.1 m) : Proc Chan Val) := by
      simp [distributors, List.map_map, Function.comp_def, bridge]
    have hbridge2 : distributors (recvChans.map fun r => (m, [r])) =
        (parList (recvChans.map fun r => bridge m r) : Proc Chan Val) := by
      simp [distributors, List.map_map, Function.comp_def, bridge]
    simp only [directNet, NetCfg.state, NetCfg.perm, cfgD, withPackets_nil,
      resList_cons, resList_nil, hbridge1, hbridge2]
    exact bisim_congr_par_right _ (bisim_congr_res m hinner)
  change (losers recvChans : Proc Chan Val).par (multicastNet sendRules localChans relayRules) ≈ₚ
    (losers recvChans : Proc Chan Val).par (directNet sendRules recvChans m)
  rw [hM]
  exact heqv.trans (weakBisim_of_strong hD.symm)


end PublicBroadcastTheorems

end CslibFrontier.Languages.AsyncChannel
