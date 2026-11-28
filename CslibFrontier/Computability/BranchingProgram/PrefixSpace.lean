module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Prefix Space-Bounded Computations as Branching Programs

This module generalizes the visited-space branching-program compiler
(`Turing.MultiTapeTM.spaceConfigGraph`, `Turing.MultiTapeTM.toBranchingProgram`) to deterministic
multi-tape Turing machines whose read-only input tape holds a fixed prefix `pref : List Bool`
followed by `n` variable input bits `x : Fin n → Bool` (that is, `pref ++ List.ofFn x`).

Nodes are input-independent timed configuration cores `Turing.MultiTapeTM.SpaceConfigNode k State
(pref.length + n) s T`. When the read-only input head sits on the fixed prefix (`1 ≤ inputPos ≤
pref.length`), the branching-program node advances directly using the fixed bit `pref[inputPos - 1]`
without depending on `x`; when the input head sits on the variable suffix (`pref.length + 1 ≤
inputPos ≤ pref.length + n`), it queries input coordinate `inputPos - 1 - pref.length`; on the
boundary blanks it advances on `none`.

This yields non-uniform deterministic branching programs over `Fin n → Bool` of size at most
`(Turing.MultiTapeTM.spaceBranchingProgramBase k State c₁ c₂) ^ S` whenever the machine runs within
visited work-tape space `s ≤ c₁ * S + c₂` and `Nat.log 2 (pref.length + n) ≤ S` (`1 ≤ S`), directly
supporting advice-carrying and circuit-encoded space-bounded evaluators.

## Main definitions

* `CslibFrontier.Computability.BranchingProgram.prefSpaceConfigGraph`: timed configuration graph
  simulating `T` steps of a space-`s` machine on `pref ++ List.ofFn x`.
* `CslibFrontier.Computability.BranchingProgram.prefToBranchingProgram`: deterministic branching
  program over `Fin n → Bool` compiled from `prefSpaceConfigGraph`.

## Main results

* `CslibFrontier.Computability.BranchingProgram.eval_prefToBranchingProgram`: semantic equivalence
  between `prefToBranchingProgram` and the first output bit of the `T`-step machine run on
  `pref ++ List.ofFn x`.
* `CslibFrontier.Computability.BranchingProgram.size_prefToBranchingProgram_le_pow_max`,
  `CslibFrontier.Computability.BranchingProgram.size_prefToBranchingProgram_le_pow`: explicit
  `2 ^ O(S)` node-count bounds reusing `Turing.MultiTapeTM.spaceBranchingProgramBase`.
-/

public section

namespace CslibFrontier.Computability.BranchingProgram

open Turing Turing.MultiTapeTM Cslib.BranchingPrograms

private lemma moveInputPos_cast {m₁ m₂ : ℕ} (h : m₁ + 2 = m₂ + 2) (pos : Fin (m₁ + 2))
    (dir : SignType) :
    moveInputPos (pos.cast h) dir = (moveInputPos pos dir).cast h := by
  obtain rfl : m₁ = m₂ := by omega
  rfl

private lemma head?_append_toList (l : List Bool) (o : Option Bool) :
    (l ++ o.toList).head? = l.head?.or o := by
  cases l <;> cases o <;> rfl

/-- Timed configuration core extracted from a configuration on `pref ++ List.ofFn x`. -/
private noncomputable def ofPrefCfg {k n s T : ℕ} {State : Type*} {pref : List Bool}
    {x : Fin n → Bool} (t : Fin (T + 1)) (c : Cfg k Bool State (pref ++ List.ofFn x)) :
    SpaceConfigNode k State (pref.length + n) s T where
  step := t
  inputPos := c.inputPos.cast (by simp)
  storage := c.storage.toBounded (fun _ ↦ s)
  firstOutput := c.output.head?

private theorem stepNode_ofPrefCfg {k n s T : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {pref : List Bool} {x : Fin n → Bool} {t : Fin (T + 1)}
    {c : Cfg k Bool State (pref ++ List.ofFn x)} (ht : t.val < T)
    (hc : c.storage.FitsIn (fun _ ↦ s)) :
    (ofPrefCfg (s := s) t c).stepNode tm c.inputSymbol ht =
      ofPrefCfg (s := s) ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (tm.step c) := by
  have hst : Storage.ofBounded (ofPrefCfg (T := T) (s := s) t c).storage = c.storage :=
    Storage.ofBounded_toBounded hc
  dsimp only [SpaceConfigNode.stepNode]
  rw [hst]
  cases hq : c.state with
  | none =>
    have hstate : c.storage.state = none := hq
    rw [hstate, step_of_halt hq]
    rfl
  | some q =>
    have hstate : c.storage.state = some q := hq
    rw [hstate, step_of_state hq]
    have hwork : (fun i ↦ c.storage.workTapes i (c.storage.workTapePos i)) = c.workTapeSymbols :=
      rfl
    rw [hwork]
    simp only [ofPrefCfg, Action.apply_inputPos, moveInputPos_cast, Action.storage_apply,
      Action.apply_output, head?_append_toList]

/-- Branching-program configuration graph over `Fin n → Bool` simulating `T` steps of `tm` within
work-tape window `s` on read-only inputs of the form `pref ++ List.ofFn x`. -/
noncomputable def prefSpaceConfigGraph {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) (pref : List Bool) (n s T : ℕ) :
    BranchingProgram.Graph (Fin n) Bool (SpaceConfigNode k State (pref.length + n) s T) where
  start := SpaceConfigNode.init tm (pref.length + n) s T
  node v :=
    if hn : 0 < n then
      if ht : v.step.val < T then
        if hpref : 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ pref.length then
          .branch ⟨0, hn⟩ fun _ ↦ v.stepNode tm (some (pref[v.inputPos.val - 1]'(by omega))) ht
        else if hvar : pref.length + 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ pref.length + n then
          .branch ⟨v.inputPos.val - 1 - pref.length, by omega⟩ fun b ↦ v.stepNode tm (some b) ht
        else
          .branch ⟨0, hn⟩ fun _ ↦ v.stepNode tm none ht
      else
        .sink (v.firstOutput.getD false)
    else
      .sink (((tm.runFrom (tm.initCfg pref) T).output.head?).getD false)
  rank v := T - v.step.val
  rank_lt v i next b h := by
    split_ifs at h with hn ht hpref hvar <;> cases h <;>
      · dsimp only [SpaceConfigNode.stepNode]
        split <;> exact Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)

/-- Deterministic branching program over `Fin n → Bool` simulating `T` steps of `tm` within
work-tape window `s` on `pref ++ List.ofFn x`. -/
noncomputable def prefToBranchingProgram {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (pref : List Bool) (n s T : ℕ) :
    BranchingProgram (Fin n) Bool :=
  (prefSpaceConfigGraph tm pref n s T).toBranchingProgram

private theorem evalNode_prefSpaceConfigGraph_ofCfg {k n s T : ℕ} {State : Type*} [Fintype State]
    {tm : MultiTapeTM k Bool State} {pref : List Bool} (hn : 0 < n) {x : Fin n → Bool}
    (hs : tm.RunsInSpace (pref ++ List.ofFn x) s) :
    ∀ (rem : ℕ) (t : Fin (T + 1)), T - t.val = rem →
      (prefSpaceConfigGraph tm pref n s T).evalNode x
        (ofPrefCfg (s := s) t (tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) t.val)) =
      ((tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) T).output.head?).getD false := by
  intro rem
  induction rem with
  | zero =>
    intro t hrem
    have ht : t.val = T := by have := t.isLt; omega
    have hnotlt : ¬t.val < T := by omega
    have hnode : (prefSpaceConfigGraph tm pref n s T).node
        (ofPrefCfg (s := s) t (tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) t.val)) =
        .sink (((tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) t.val).output.head?).getD
          false) := by
      simp only [prefSpaceConfigGraph, dite_eq_left hn]
      exact dite_eq_right hnotlt
    rw [BranchingProgram.Graph.evalNode_sink x hnode, ht]
  | succ rem ih =>
    intro t hrem
    have ht : t.val < T := by omega
    set c := tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) t.val
    set v : SpaceConfigNode k State (pref.length + n) s T := ofPrefCfg (s := s) t c
    have hc : c.storage.FitsIn (fun _ ↦ s) := tm.fitsIn_runFrom hs t.val
    have hstep := stepNode_ofPrefCfg (tm := tm) (T := T) (s := s) ht hc
    have hnext : tm.step c = tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) (t.val + 1) := by
      rw [runFrom, Function.iterate_succ_apply', ← runFrom]
    have hvt : v.step.val < T := ht
    have hvpos : v.inputPos.val = c.inputPos.val := rfl
    by_cases hpref : 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ pref.length
    · have hnode : (prefSpaceConfigGraph tm pref n s T).node v =
          .branch ⟨0, hn⟩
            (fun _ ↦ v.stepNode tm (some (pref[v.inputPos.val - 1]'(by omega))) hvt) := by
        simp only [prefSpaceConfigGraph, dite_eq_left hn, dite_eq_left hvt, dite_eq_left hpref]
      have hinp : c.inputSymbol = some (pref[v.inputPos.val - 1]'(by omega)) := by
        have h1 : c.inputPos.val = 1 + (v.inputPos.val - 1) := by omega
        have h2 : v.inputPos.val - 1 < (pref ++ List.ofFn x).length := by simp; omega
        rw [inputSymbolInner (v.inputPos.val - 1) h1 h2, List.getElem_append_left (by omega)]
      rw [BranchingProgram.Graph.evalNode_branch x hnode, ← hinp, hstep, hnext]
      exact ih ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)
    · by_cases hvar : pref.length + 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ pref.length + n
      · have hnode : (prefSpaceConfigGraph tm pref n s T).node v =
            .branch ⟨v.inputPos.val - 1 - pref.length, by omega⟩
              (fun b ↦ v.stepNode tm (some b) hvt) := by
          simp only [prefSpaceConfigGraph, dite_eq_left hn, dite_eq_left hvt, dite_eq_right hpref,
            dite_eq_left hvar]
        have hinp : c.inputSymbol = some (x ⟨v.inputPos.val - 1 - pref.length, by omega⟩) := by
          have h1 : c.inputPos.val = 1 + (v.inputPos.val - 1) := by omega
          have h2 : v.inputPos.val - 1 < (pref ++ List.ofFn x).length := by simp; omega
          rw [inputSymbolInner (v.inputPos.val - 1) h1 h2,
            List.getElem_append_right (by omega), List.getElem_ofFn]
        rw [BranchingProgram.Graph.evalNode_branch x hnode, ← hinp, hstep, hnext]
        exact ih ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)
      · have hnode : (prefSpaceConfigGraph tm pref n s T).node v =
            .branch ⟨0, hn⟩ (fun _ ↦ v.stepNode tm none hvt) := by
          simp only [prefSpaceConfigGraph, dite_eq_left hn, dite_eq_left hvt, dite_eq_right hpref,
            dite_eq_right hvar]
        have hinp : c.inputSymbol = none := by
          have hlt := c.inputPos.isLt
          have hlen : (pref ++ List.ofFn x).length = pref.length + n := by simp
          exact inputSymbol_eq_none_of_boundary (by omega)
        rw [BranchingProgram.Graph.evalNode_branch x hnode, ← hinp, hstep, hnext]
        exact ih ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)

/-- Correctness of `prefToBranchingProgram`: on every input `x : Fin n → Bool` on which `tm` runs
within visited space `s` on `pref ++ List.ofFn x`, `prefToBranchingProgram tm pref n s T` evaluates
to the first output bit of the `T`-step run. -/
theorem eval_prefToBranchingProgram {k n s T : ℕ} {State : Type*} [Fintype State]
    {tm : MultiTapeTM k Bool State} {pref : List Bool} {x : Fin n → Bool}
    (hs : tm.RunsInSpace (pref ++ List.ofFn x) s) :
    (prefToBranchingProgram tm pref n s T).eval x =
      ((tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) T).output.head?).getD false := by
  by_cases hn : 0 < n
  · have hstart : (prefSpaceConfigGraph tm pref n s T).start =
        ofPrefCfg (s := s) ⟨0, Nat.zero_lt_succ T⟩
          (tm.runFrom (tm.initCfg (pref ++ List.ofFn x)) 0) := by
      ext <;> rfl
    rw [prefToBranchingProgram, BranchingProgram.Graph.eval_toBranchingProgram, hstart]
    exact evalNode_prefSpaceConfigGraph_ofCfg hn hs T ⟨0, Nat.zero_lt_succ T⟩ (Nat.sub_zero T)
  · obtain rfl : n = 0 := by omega
    have hx : pref ++ List.ofFn x = pref := by simp
    have hnode : (prefSpaceConfigGraph tm pref 0 s T).node
        (prefSpaceConfigGraph tm pref 0 s T).start =
        .sink (((tm.runFrom (tm.initCfg pref) T).output.head?).getD false) := by
      simp [prefSpaceConfigGraph]
    rw [prefToBranchingProgram, BranchingProgram.Graph.eval_toBranchingProgram,
      BranchingProgram.Graph.evalNode_sink x hnode, hx]

/-- Size bound for `prefToBranchingProgram` at the configuration-counting halting horizon
`T = (pref.length + n + 2) * storageBound Bool State k s`. -/
theorem size_prefToBranchingProgram_le_pow_max {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (pref : List Bool) {n s S c₁ c₂ : ℕ}
    (hs : s ≤ c₁ * S + c₂) (hlog : Nat.log 2 (pref.length + n) ≤ S) :
    (prefToBranchingProgram tm pref n s
        ((pref.length + n + 2) * storageBound Bool State k s)).size ≤
      (spaceBranchingProgramBase k State c₁ c₂) ^ max S 1 := by
  have hcard :
      (prefToBranchingProgram tm pref n s
        ((pref.length + n + 2) * storageBound Bool State k s)).size =
      (tm.toBranchingProgram (pref.length + n) s
        ((pref.length + n + 2) * storageBound Bool State k s)).size := by
    simp [prefToBranchingProgram, BranchingProgram.Graph.size_toBranchingProgram,
      MultiTapeTM.toBranchingProgram]
  rw [hcard]
  exact tm.size_toBranchingProgram_le_pow_max hs hlog

/-- Positive-space size bound for `prefToBranchingProgram` (`1 ≤ S`). -/
theorem size_prefToBranchingProgram_le_pow {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (pref : List Bool) {n s S c₁ c₂ : ℕ}
    (hs : s ≤ c₁ * S + c₂) (hlog : Nat.log 2 (pref.length + n) ≤ S) (hS : 1 ≤ S) :
    (prefToBranchingProgram tm pref n s
        ((pref.length + n + 2) * storageBound Bool State k s)).size ≤
      (spaceBranchingProgramBase k State c₁ c₂) ^ S := by
  simpa [max_eq_left hS] using size_prefToBranchingProgram_le_pow_max tm pref hs hlog

end CslibFrontier.Computability.BranchingProgram
