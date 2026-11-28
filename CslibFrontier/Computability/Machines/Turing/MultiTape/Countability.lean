/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Countability of Polynomial-Time Computable Functions

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
the collection of multi-tape Turing-machine polynomial-time computable functions between any two
fixed binary encodings is countable. The proof canonically relabels any finite-state `k`-tape
Turing machine onto `Fin N` states and exhibits an injection from polynomial-time computable
functions into the countable sigma type of canonical finite transition tables.

## Main results

- `CslibFrontier.Turing.MultiTapeTM.countable_computableInPolyTime`: for any types `α, β` and
  binary encodings `encIn : α ↪ List Bool`, `encOut : β ↪ List Bool`, the set
  `{f : α → β | ComputableInPolyTime f encIn encOut}` is countable.
-/

public section

namespace CslibFrontier.Turing.MultiTapeTM

open _root_.Turing _root_.Turing.MultiTapeTM

private theorem finite_signType : Finite SignType :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i =>
        match i.1 with
        | 0 => .neg
        | 1 => .zero
        | _ => .pos
      invFun := fun s =>
        match s with
        | .neg => ⟨0, by omega⟩
        | .zero => ⟨1, by omega⟩
        | .pos => ⟨2, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

private theorem finite_action (k N : ℕ) : Finite (Action k Bool (Fin N)) := by
  have : Finite SignType := finite_signType
  refine Finite.of_injective
    (fun a : Action k Bool (Fin N) => (a.inputTape, a.workTapes, a.output, a.state)) ?_
  intro a b h
  rcases a with ⟨i1, w1, o1, s1⟩
  rcases b with ⟨i2, w2, o2, s2⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private noncomputable def relabelTM {k N : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (e : State ≃ Fin N) : MultiTapeTM k Bool (Fin N) :=
  MultiTapeTM.ofTr (e tm.q₀) fun q inp work =>
    let a := tm.tr (e.symm q) inp work
    ⟨a.inputTape, a.workTapes, a.output, a.state.map e⟩

private theorem runFrom_relabelTM {k N : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (e : State ≃ Fin N) (inp : List Bool) (u : ℕ) :
    (relabelTM tm e).runFrom ((relabelTM tm e).initCfg inp) u =
      (tm.runFrom (tm.initCfg inp) u).mapState (Option.map e) := by
  induction u with
  | zero =>
    change Cfg.init (e tm.q₀) inp = (Cfg.init tm.q₀ inp).mapState (Option.map e)
    rfl
  | succ u ih =>
    have hL : (relabelTM tm e).runFrom ((relabelTM tm e).initCfg inp) (u + 1) =
        (relabelTM tm e).step ((relabelTM tm e).runFrom ((relabelTM tm e).initCfg inp) u) := by
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    have hR : tm.runFrom (tm.initCfg inp) (u + 1) =
        tm.step (tm.runFrom (tm.initCfg inp) u) := by
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    rw [hL, hR, ih]
    set cfg := tm.runFrom (tm.initCfg inp) u
    cases hst : cfg.state with
    | none =>
      have h1 : (cfg.mapState (Option.map e)).state = none := by simp [Cfg.mapState, hst]
      rw [MultiTapeTM.step_of_halt h1, MultiTapeTM.step_of_halt hst]
    | some q =>
      have h1 : (cfg.mapState (Option.map e)).state = some (e q) := by simp [Cfg.mapState, hst]
      rw [MultiTapeTM.step_of_state h1, MultiTapeTM.step_of_state hst]
      have hinp : (cfg.mapState (Option.map e)).inputSymbol = cfg.inputSymbol := rfl
      have hwrk : (cfg.mapState (Option.map e)).workTapeSymbols = cfg.workTapeSymbols := rfl
      rw [hinp, hwrk, relabelTM, MultiTapeTM.tr_ofTr, Equiv.symm_apply_apply]
      rfl

private theorem computes_relabelTM {k N : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (e : State ≃ Fin N) {inp out : List Bool}
    (h : tm.Computes inp out) : (relabelTM tm e).Computes inp out := by
  rcases h with ⟨u, hhalt, hout⟩
  refine ⟨u, ?_, ?_⟩
  · change ((relabelTM tm e).runFrom ((relabelTM tm e).initCfg inp) u).state = none
    rw [runFrom_relabelTM, Cfg.mapState_state, hhalt]
    rfl
  · rw [runFrom_relabelTM, Cfg.mapState_output, hout]

/-- The set of polynomial-time computable functions `α → β` between fixed binary encodings is
countable. -/
theorem countable_computableInPolyTime {α β : Type}
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) :
    ({f : α → β | ComputableInPolyTime f encIn encOut}).Countable := by
  classical
  let Code := Σ (k : ℕ) (N : ℕ),
    Fin N × (Fin N → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin N))
  have : ∀ k N : ℕ, Finite (Action k Bool (Fin N)) := finite_action
  have : Countable Code := by
    have : ∀ (k N : ℕ), Countable
        (Fin N × (Fin N → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin N))) :=
      fun k N => inferInstance
    infer_instance
  have hcode : ∀ f : {f : α → β | ComputableInPolyTime f encIn encOut},
      ∃ c : Code, ∀ a : α,
        (MultiTapeTM.ofTr c.2.2.1 c.2.2.2).Computes (encIn a) (encOut (f.1 a)) := by
    rintro ⟨f, _, _, _, _, k, State, hfin, tm, htm⟩
    have : Finite State := hfin
    obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin State
    let tm' := relabelTM tm e
    refine ⟨⟨k, N, tm'.q₀, tm'.tr⟩, fun a => ?_⟩
    have hcomp : tm'.Computes (encIn a) (encOut (f a)) := computes_relabelTM tm e (htm a).1
    have hEq : MultiTapeTM.ofTr tm'.q₀ tm'.tr = tm' := by
      unfold tm' relabelTM
      congr 1
      funext q inp work
      exact MultiTapeTM.tr_ofTr _ _ q inp work
    rwa [hEq]
  choose code hcode_spec using hcode
  have hinj : Function.Injective code := by
    intro f g hfg
    apply Subtype.ext
    funext a
    have hf := hcode_spec f a
    have hg := hcode_spec g a
    rw [hfg] at hf
    exact encOut.injective (MultiTapeTM.Computes.unique hf hg)
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

end CslibFrontier.Turing.MultiTapeTM
