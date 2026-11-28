/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhileLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fine-grained many-one and adaptive Turing reductions

This module establishes a machine-grounded framework for fine-grained complexity reductions on
multi-tape Turing machines:

1. **Sum-bounded multi-tape iteration**: a per-round time analysis of `repeatUntilBlank` and
   `iterateWhile`, charging the sum `∑ i ≤ r, t i` of actual round costs rather than
   `(r + 1) * max t`. This is essential for simulating adaptive oracle reductions where the query
   cost is summed over queries of varying sizes.
2. **Fine-grained many-one reductions** (`Cslib.Complexity.FineGrainedManyOneReducible`):
   `(a, b)`-fine-grained many-one reducibility, together with soundness (runtime transfer),
   reflexivity for superlinear baselines, transitivity, complementation closure, and embedding into
   fine-grained Turing reductions.
3. **Fine-grained adaptive Turing reductions** (`Cslib.Complexity.AdaptiveOracleReduction`,
   `Cslib.Complexity.FineGrainedTuringReducible`): multi-round adaptive oracle machines realized by
   explicit multi-tape Turing machine certificates, with full machine simulation charging the sum of
   local computation time and target query costs, reflexivity, left/right complementation, and
   composition with fine-grained many-one reductions.

## Main definitions

* `Cslib.Complexity.FineGrainedManyOneReducible`: `(a, b)`-fine-grained many-one reducibility.
* `Cslib.Complexity.AdaptiveOracleReduction`: deterministic adaptive oracle state machine.
* `Cslib.Complexity.FineGrainedTuringReducible`: `(a, b)`-fine-grained adaptive Turing
  reducibility with summed query costs.

## Main results

* `Cslib.Complexity.FineGrainedManyOneReducible.transfer`, `.refl`, `.trans`, `.compl`,
  `.toTuring`: structural theory of fine-grained many-one reductions.
* `Cslib.Complexity.AdaptiveOracleReduction.decidableInTimeO_of_oracle`: multi-tape machine
  simulation of an adaptive oracle reduction charging the sum of local and query costs.
* `Cslib.Complexity.FineGrainedTuringReducible.transfer`, `.refl`, `.compl_left`, `.compl_right`,
  `.trans_manyOne`: structural theory of fine-grained Turing reductions.
-/

public section

namespace Cslib.Complexity

open Cslib Turing Turing.MultiTapeTM

/-! ### : Sum-bounded multi-tape iteration -/

section SumBoundedIteration

private def blankTestLocal {k : ℕ} {Symbol : Type*} (i : Fin k) : MultiTapeTM k Symbol Unit :=
  ofTr () fun _ _ work =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := (work i).map fun _ => () }

private noncomputable abbrev repeatUntilBlankSum {k : ℕ} {Symbol State : Type*}
    (i : Fin k) (tm : MultiTapeTM k Symbol State) : MultiTapeTM k Symbol (State ⊕ Unit) :=
  combine tm (blankTestLocal i) (handOver ()) (Option.map fun _ => .inl tm.q₀) (.inl tm.q₀)

private lemma repeatUntilBlankSum_step_check {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    {i : Fin k} {tm : MultiTapeTM k Symbol State}
    (ws : Fin k → List Symbol) (out : List Symbol) :
    (repeatUntilBlankSum i tm).step (wordsCfg input (some (.inr ())) ws out) =
      wordsCfg input (if ws i = [] then none else some (.inl tm.q₀)) ws out := by
  rw [step_of_state rfl]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> cases h : ws i <;>
    simp [repeatUntilBlankSum, combine, adaptedTr, blankTestLocal, Cfg.workTapeSymbols,
      tapeOfList_zero, wordsCfg, Action.apply, SignType.cast, h]

private lemma repeatUntilBlankSum_exists_round {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    {i : Fin k} {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ}
    (h : TransformsTapes tm P Q t s) {w : Fin k → List Symbol} (out : List Symbol)
    (hP : P input w) :
    ∃ w' e, Q input w w' e ∧ ∃ p : (repeatUntilBlankSum i tm).RunPath input,
      p.head = wordsCfg input (some (.inl tm.q₀)) w out ∧
      p.last = wordsCfg input (if w' i = [] then none else some (.inl tm.q₀)) w' (out ++ e) ∧
      p.length ≤ t + 1 ∧ p.InWindow s := by
  obtain ⟨w', e, hQ, p, hhead, hlast, htime, hspace⟩ := h input w out hP
  obtain ⟨q, hqhead, hqlast, hqlen, hqmem⟩ := p.exists_running (by rw [hlast]; rfl)
  let f : (tm.runningStepRel input).Hom ((repeatUntilBlankSum i tm).stepRel input) :=
    combineLeftHom (handOver_some _)
  refine ⟨w', e, hQ, (q.map f).snoc
    (wordsCfg input (if w' i = [] then none else some (.inl tm.q₀)) w' (out ++ e))
    (by simp [f, hqlast, hlast, repeatUntilBlankSum_step_check]),
    by simp [f, hqhead, hhead], by simp,
    by simp only [MultiTapeNTM.RunPath.time] at htime; simp; omega, ?_⟩
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := p) (by simp [hhead]) hspace
  intro c hc
  rcases RelSeries.mem_snoc.mp hc with hc | rfl
  · obtain ⟨c₀, hc₀, rfl⟩ := RelSeries.exists_of_mem_map hc
    exact hwin c₀ (hqmem c₀ hc₀)
  · simp [mem_window]

/-- Per-round sum-time version of `transformsTapes_repeatUntilBlank`: when round `n ≤ rounds`
takes at most `t n` steps and visits at most `s` cells, the entire loop takes at most
`∑ n ∈ Finset.range (rounds + 1), (t n + 1)` steps and `2 * k * s + k` cells. -/
private theorem transformsTapes_repeatUntilBlankSum {k : ℕ} {Symbol State : Type*} (i : Fin k)
    {tm : MultiTapeTM k Symbol State}
    {P : ℕ → (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {R : (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {rounds s : ℕ} {t : ℕ → ℕ}
    (hround : ∀ n < rounds, ∀ emitted,
      TransformsTapes tm (fun input ws => P n input ws emitted)
        (fun input _ ws' e => P (n + 1) input ws' (emitted ++ e) ∧ ws' i ≠ []) (t n) s)
    (hstop : ∀ emitted,
      TransformsTapes tm (fun input ws => P rounds input ws emitted)
        (fun input _ ws' e => R input ws' (emitted ++ e) ∧ ws' i = []) (t rounds) s) :
    TransformsTapes (repeatUntilBlankSum i tm) (fun input ws => P 0 input ws [])
      (fun input _ ws' emitted => R input ws' emitted)
      (∑ n ∈ Finset.range (rounds + 1), (t n + 1)) (2 * k * s + k) := by
  intro input ws out hP0
  rw [show (repeatUntilBlankSum i tm).q₀ = .inl tm.q₀ from rfl]
  set start := wordsCfg (State := State ⊕ Unit) input (some (.inl tm.q₀)) ws out with hstart
  have hrec : ∀ n ≤ rounds, ∃ (p : (repeatUntilBlankSum i tm).RunPath input)
      (wsn : Fin k → List Symbol) (acc : List Symbol), p.head = start ∧
      p.last = wordsCfg input (some (.inl tm.q₀)) wsn (out ++ acc) ∧
      p.length ≤ ∑ j ∈ Finset.range n, (t j + 1) ∧
      p.InWindow s ∧ P n input wsn acc := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨.singleton _ start, ws, [], rfl, by simp [hstart], by simp,
        fun _ ⟨_, h⟩ _ => h ▸ by simp [RelSeries.singleton, hstart, mem_window], hP0⟩
    | succ n ih =>
      obtain ⟨p, wsn, acc, hhead, hlast, hlen, hwin, hPn⟩ := ih (by omega)
      obtain ⟨wsn', e, hQ, q, hqhead, hqlast, hqlen, hqwin⟩ :=
        repeatUntilBlankSum_exists_round (hround n (by omega) acc) (out ++ acc) hPn
      rw [ite_eq_right hQ.2, List.append_assoc] at hqlast
      refine ⟨p.smash q (hlast.trans hqhead.symm), wsn', acc ++ e, by simp [hhead],
        by simp [hqlast], ?_, hwin.smash hqwin, hQ.1⟩
      rw [Finset.sum_range_succ]
      simp only [RelSeries.smash_length]
      omega
  obtain ⟨p, wsLast, acc, hhead, hlast, hlen, hwin, hPlast⟩ := hrec rounds le_rfl
  obtain ⟨ws', e, hQ, q, hqhead, hqlast, hqlen, hqwin⟩ :=
    repeatUntilBlankSum_exists_round (hstop acc) (out ++ acc) hPlast
  rw [ite_eq_left hQ.2, List.append_assoc] at hqlast
  refine ⟨ws', acc ++ e, hQ.1, p.smash q (hlast.trans hqhead.symm), by simp [hhead],
    by simp [hqlast], ?_, (hwin.smash hqwin).space_le.trans (by nlinarith)⟩
  rw [Finset.sum_range_succ]
  simp only [MultiTapeNTM.RunPath.time, RelSeries.smash_length]
  omega

/-- A clean `iterateWhile` loop whose transition machine runs in per-round time `t n` on word
`w n` halts on `w r` in time bounded by the sum `∑ n ≤ r, (t n + 10 * (w n).length + 25)` plus
linear loading/emission overhead. -/
private noncomputable def iterateWhileSumMachine {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) (mark : Symbol) :=
  (loadWord Symbol (IterateWhile.nextTape k)).seq
    ((repeatUntilBlankSum (IterateWhile.nextTape k)
      ((IterateWhile.prepareRound (k := k) mark).seq (tm.onWords mark))).seq
      ((emitWord (IterateWhile.emitEmb k) mark).seq
        ((clearWork Symbol).extendTapes (tapeEmb (IterateWhile.curTape k)))))

private theorem computesTidily_iterateWhileSumMachine {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {w : ℕ → List Symbol} {r s l : ℕ} {t : ℕ → ℕ}
    (h : ∀ n ≤ r, tm.ComputesTidilyInTimeAndSpace (w n) (w (n + 1)) (t n) s)
    (hl : ∀ n ≤ r, (w n).length ≤ l)
    (hne : ∀ n < r, w (n + 1) ≠ []) (hnil : w (r + 1) = []) (mark : Symbol) :
    (iterateWhileSumMachine tm mark).ComputesTidilyInTimeAndSpace (w 0) (w r)
      ((∑ n ∈ Finset.range (r + 1), (t n + 10 * (w n).length + 25)) + 8 * l + 17)
      (2 * (k + 3) * (s + 10 * l + 6 * k + 44) + 5 * l + 4 * k + 26) := by
  have hl' (n : ℕ) (hn : n ≤ r) : (w (n + 1)).length ≤ l := by
    rcases hn.lt_or_eq with hn | rfl
    exacts [hl _ hn, by simp [hnil]]
  let prev : ℕ → List Symbol := fun | 0 => [] | n + 1 => w n
  have hprev_len (n : ℕ) (hn : n ≤ r) : (prev n).length ≤ l := by
    cases n with
    | zero => simp [prev]
    | succ n => exact hl n (by omega)
  have honWords (n : ℕ) (hn : n ≤ r) :
      TransformsTapes (tm.onWords mark)
        (fun _ ws => ws = IterateWhile.words (w n) [])
        (fun _ _ ws' e => ws' = IterateWhile.words (w n) (w (n + 1)) ∧ e = [])
        (t n + (w (n + 1)).length + 6)
        (s + 2 * (w n).length + 2 * (w (n + 1)).length + 3 * k + 18) :=
    ((h n hn).onWords mark).imp (fun _ _ hws => hws.trans (IterateWhile.words_nil_next (w n)))
      (fun _ _ _ _ hws ⟨h', he⟩ => ⟨by rw [h', hws, IterateWhile.update_words_next], he⟩)
      le_rfl le_rfl
  have hround (n : ℕ) (hn : n ≤ r) :
      TransformsTapes ((IterateWhile.prepareRound (k := k) mark).seq (tm.onWords mark))
        (fun _ ws => ws = IterateWhile.words (prev n) (w n))
        (fun _ _ ws' e => ws' = IterateWhile.words (w n) (w (n + 1)) ∧ e = [])
        (t n + 3 * (prev n).length + 6 * (w n).length + (w (n + 1)).length + 22)
        (s + 10 * l + 6 * k + 44) := by
    have h1 := hprev_len n hn
    have h2 := hl n hn
    have h3 := hl' n hn
    exact ((IterateWhile.transformsTapes_prepareRound (k := k) mark (prev n) (w n)).seq_eq
      (honWords n hn)).imp (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨h', he⟩ => ⟨h', by simp [he]⟩) (by omega) (by omega)
  have hloop := (transformsTapes_repeatUntilBlankSum (IterateWhile.nextTape k)
    (tm := (IterateWhile.prepareRound (k := k) mark).seq (tm.onWords mark))
    (P := fun n _ ws emitted => ws = IterateWhile.words (prev n) (w n) ∧ emitted = [])
    (R := fun _ ws emitted => ws = IterateWhile.words (w r) [] ∧ emitted = [])
    (t := fun n => t n + 3 * (prev n).length + 6 * (w n).length + (w (n + 1)).length + 22)
    (s := s + 10 * l + 6 * k + 44)
    (fun n hn _ => (hround n hn.le).imp (fun _ _ hP => hP.1)
      (fun _ _ _ _ ⟨_, hem⟩ ⟨hws', he⟩ => ⟨⟨hws', by simp [hem, he]⟩,
        by rw [hws', IterateWhile.words_next]; exact hne n hn⟩) le_rfl le_rfl)
    (fun _ => (hround r le_rfl).imp (fun _ _ hP => hP.1)
      (fun _ _ _ _ ⟨_, hem⟩ ⟨hws', he⟩ => ⟨⟨by rw [hws', hnil], by simp [hem, he]⟩,
        by rw [hws', IterateWhile.words_next, hnil]⟩) le_rfl le_rfl)).imp
    (P' := fun _ ws => ws = IterateWhile.words [] (w 0))
    (Q' := fun _ _ ws' e => ws' = IterateWhile.words (w r) [] ∧ e = [])
    (fun _ _ h => ⟨h, rfl⟩) (fun _ _ _ _ _ h => h) le_rfl le_rfl
  have hload :
      TransformsTapes (loadWord Symbol (IterateWhile.nextTape k))
        (fun inp ws => inp = w 0 ∧ ws = fun _ => [])
        (fun _ _ ws' e => ws' = IterateWhile.words [] (w 0) ∧ e = [])
        (3 * (w 0).length + 6) (2 * (w 0).length + (k + 1 + 2) + 3) :=
    (transformsTapes_loadWord (IterateWhile.nextTape k) (w 0)).imp
      (fun _ _ ⟨hin, hws⟩ => ⟨hin, by rw [hws]⟩)
      (fun _ _ _ _ ⟨_, hws⟩ ⟨h', he⟩ => ⟨by rw [h', hws, IterateWhile.words_nil_cur], he⟩)
      le_rfl le_rfl
  have hemit :
      TransformsTapes (emitWord (IterateWhile.emitEmb k) mark)
        (fun _ ws => ws = IterateWhile.words (w r) [])
        (fun _ _ ws' e => ws' = IterateWhile.words (w r) [] ∧ e = w r)
        (2 * (w r).length + 8) (2 * (w r).length + (k + 1 + 2) + 10) :=
    (transformsTapes_emitWord (IterateWhile.emitEmb k) mark (w r)).imp
      (fun _ _ h => by subst h; simp)
      (fun _ _ _ _ h ⟨h', he⟩ => ⟨h'.trans h, he⟩) le_rfl le_rfl
  have hclear :
      TransformsTapes ((clearWork Symbol).extendTapes (tapeEmb (IterateWhile.curTape k)))
        (fun _ ws => ws = IterateWhile.words (w r) [])
        (fun _ _ ws' e => ws' = IterateWhile.words [] [] ∧ e = [])
        (3 * ((w r).length + 1)) ((w r).length + 1 + (k + 1 + 2)) :=
    (transformsTapes_clearWork_tapeEmb (IterateWhile.curTape k) (w r)).imp
      (fun _ _ h => by rw [h, IterateWhile.words_cur])
      (fun _ _ _ _ h ⟨h', he⟩ => ⟨by rw [h', h, IterateWhile.update_words_cur], he⟩)
      le_rfl le_rfl
  have hsum_prev :
      ∑ n ∈ Finset.range (r + 1), (prev n).length ≤ ∑ n ∈ Finset.range (r + 1), (w n).length := by
    rw [Finset.sum_range_succ']
    simp only [prev, List.length_nil, add_zero]
    rw [Finset.sum_range_succ]
    omega
  have hsum_next :
      ∑ n ∈ Finset.range (r + 1), (w (n + 1)).length ≤
        ∑ n ∈ Finset.range (r + 1), (w n).length := by
    rw [Finset.sum_range_succ, hnil, List.length_nil, add_zero, Finset.sum_range_succ']
    omega
  have hsum_le :
      ∑ n ∈ Finset.range (r + 1),
        (t n + 3 * (prev n).length + 6 * (w n).length + (w (n + 1)).length + 22 + 1) ≤
      ∑ n ∈ Finset.range (r + 1), (t n + 10 * (w n).length + 25) := by
    have hsplit1 :
        ∑ n ∈ Finset.range (r + 1),
          (t n + 3 * (prev n).length + 6 * (w n).length + (w (n + 1)).length + 22 + 1) =
        (∑ n ∈ Finset.range (r + 1), t n) +
        3 * (∑ n ∈ Finset.range (r + 1), (prev n).length) +
        6 * (∑ n ∈ Finset.range (r + 1), (w n).length) +
        (∑ n ∈ Finset.range (r + 1), (w (n + 1)).length) +
        (r + 1) * 23 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
      ring
    have hsplit2 :
        ∑ n ∈ Finset.range (r + 1), (t n + 10 * (w n).length + 25) =
        (∑ n ∈ Finset.range (r + 1), t n) +
        10 * (∑ n ∈ Finset.range (r + 1), (w n).length) +
        (r + 1) * 25 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
    rw [hsplit1, hsplit2]
    omega
  refine (hload.seq_eq (hloop.seq_eq (hemit.seq_eq hclear))).imp
    (fun _ _ h => h)
    (fun _ _ _ _ _ ⟨hws, he⟩ => ⟨hws.trans IterateWhile.words_nil_nil, by simp [he]⟩) ?_ ?_
  · have h0 := hl 0 (Nat.zero_le _)
    have hr := hl r le_rfl
    omega
  · have h0 := hl 0 (Nat.zero_le _)
    have hr := hl r le_rfl
    ring_nf
    omega

/-- **Sum-bounded `init` + `iterateWhile` + `finish` on multi-tape Turing machines**:
starting from `init x`, iterating `step` until `enc (step^[r x + 1] (init x)) = []` (only
requiring termination on reachable inputs `init x`), and finishing with `fin` runs in time bounded
by a constant times
`tInit x + tFin (step^[r x] (init x)) + ∑ n ≤ r x, (tStep (step^[n] (init x)) + |enc ...| + 1)`. -/
private theorem ComputableInTimeAndSpace.init_iterateWhile_finish_sum {α σ γ : Type*}
    {encA : α ↪ List Bool} {enc : σ ↪ List Bool} {encOut : γ ↪ List Bool}
    {init : α → σ} {step : σ → σ} {fin : σ → γ}
    {tInit sInit : α → ℕ} {tStep sStep tFin sFin : σ → ℕ} {r : α → ℕ}
    (hInit : ComputableInTimeAndSpace init encA enc tInit sInit)
    (hStep : ComputableInTimeAndSpace step enc enc tStep sStep)
    (hFin : ComputableInTimeAndSpace fin enc encOut tFin sFin)
    (hr : ∀ x, IsLeast {n | enc (step^[n + 1] (init x)) = []} (r x)) :
    ∃ c : ℕ, ∃ sp : α → ℕ,
      ComputableInTimeAndSpace (fun x => fin (step^[r x] (init x))) encA encOut
        (fun x => c * (tInit x + tFin (step^[r x] (init x)) +
          ∑ n ∈ Finset.range (r x + 1), (tStep (step^[n] (init x)) +
            (enc (step^[n] (init x))).length + 1)))
        sp := by
  obtain ⟨cI, hcI1, kI, QI, _, tmI, htmI⟩ := Internal.NormalForm.exactBounds hInit
  obtain ⟨cS, hcS1, kS, QS, _, tmS, htmS⟩ := Internal.NormalForm.exactBounds hStep
  obtain ⟨cF, hcF1, kF, QF, _, tmF, htmF⟩ := Internal.NormalForm.exactBounds hFin
  let tmLoop := iterateWhileSumMachine tmS true
  let tmComp1 := tmLoop.comp tmI true
  let tmAll := tmF.comp tmComp1 true
  let K := cI + cS + cF + 80
  refine ⟨K, fun x =>
    let lMax := (Finset.Iic (r x)).sup fun n => (enc (step^[n] (init x))).length
    let sMax := (Finset.Iic (r x)).sup fun n => sStep (step^[n] (init x))
    cI * (sInit x + 1) +
      (2 * (kS + 3) * (cS * (sMax + 1) + 10 * lMax + 6 * kS + 44) + 5 * lMax + 4 * kS + 26) +
      5 * (enc (init x)).length + (6 * max kI (kS + 1 + 2) + 20) +
      cF * (sFin (step^[r x] (init x)) + 1) +
      5 * (enc (step^[r x] (init x))).length +
      (6 * max (max kI (kS + 1 + 2) + 2) kF + 20),
    _, _, inferInstance, tmAll, fun x => ?_⟩
  let lMax := (Finset.Iic (r x)).sup fun n => (enc (step^[n] (init x))).length
  let sMax := (Finset.Iic (r x)).sup fun n => sStep (step^[n] (init x))
  have hiter := computesTidily_iterateWhileSumMachine (tm := tmS)
    (w := fun n => enc (step^[n] (init x))) (r := r x)
    (t := fun n => cS * (tStep (step^[n] (init x)) + 1)) (s := cS * (sMax + 1)) (l := lMax)
    (fun n hn => by
      simpa only [Function.iterate_succ_apply'] using (htmS (step^[n] (init x))).mono le_rfl
        (Nat.mul_le_mul_left cS (Nat.succ_le_succ
          (Finset.le_sup (f := fun n => sStep (step^[n] (init x))) (Finset.mem_Iic.mpr hn)))))
    (fun n hn => Finset.le_sup (f := fun n => (enc (step^[n] (init x))).length)
      (Finset.mem_Iic.mpr hn))
    (fun n hn hnil => absurd ((hr x).2 hnil) (by omega)) (hr x).1 true
  have hrun1 := (htmI x).comp hiter true
  have hrun2 := hrun1.comp (htmF (step^[r x] (init x))) true
  refine (hrun2.mono ?_ le_rfl).computesInTimeAndSpace
  set S := ∑ n ∈ Finset.range (r x + 1),
      (tStep (step^[n] (init x)) + (enc (step^[n] (init x))).length + 1) with hS
  have h1_le : 1 ≤ S := by
    have : r x + 1 ≤ S := by
      calc r x + 1 = ∑ _n ∈ Finset.range (r x + 1), 1 := by simp
        _ ≤ S := Finset.sum_le_sum fun _ _ => by omega
    omega
  have hlMax_le : lMax ≤ S := by
    refine Finset.sup_le fun n hn => ?_
    have hn' : n ∈ Finset.range (r x + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hn))
    exact Nat.le_trans (by omega)
      (Finset.single_le_sum
        (f := fun n => tStep (step^[n] (init x)) + (enc (step^[n] (init x))).length + 1)
        (fun _ _ => Nat.zero_le _) hn')
  have h0_le : (enc (init x)).length ≤ lMax :=
    Finset.le_sup (f := fun n => (enc (step^[n] (init x))).length)
      (Finset.mem_Iic.mpr (Nat.zero_le _))
  have hr_le : (enc (step^[r x] (init x))).length ≤ lMax :=
    Finset.le_sup (f := fun n => (enc (step^[n] (init x))).length)
      (Finset.mem_Iic.mpr le_rfl)
  have hsum_body :
      ∑ n ∈ Finset.range (r x + 1),
        (cS * (tStep (step^[n] (init x)) + 1) + 10 * (enc (step^[n] (init x))).length + 25) ≤
      (cS + 25) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    nlinarith
  have hI_le : cI * (tInit x + 1) ≤ cI * tInit x + cI * S := by
    nlinarith [Nat.mul_le_mul_left cI h1_le]
  have hF_le :
      cF * (tFin (step^[r x] (init x)) + 1) ≤
        cF * tFin (step^[r x] (init x)) + cF * S := by
    nlinarith [Nat.mul_le_mul_left cF h1_le]
  have hconst_le :
      (8 * lMax + 17) + (4 * (enc (init x)).length + 9) +
        (4 * (enc (step^[r x] (init x))).length + 9) ≤ 51 * S := by
    omega
  dsimp only
  rw [← hS]
  dsimp only [K]
  nlinarith

end SumBoundedIteration

/-! ### : Fine-grained many-one and adaptive Turing reductions -/

section FineGrainedReductions

variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}

/-- **`(a, b)`-fine-grained many-one reducibility**: for every target saving `0 < ε < 1`, there
exist a source saving `0 < δ < 1`, a map `f : α → β`, and a constant `C` such that `f` preserves
membership, is computable on a multi-tape Turing machine within time `O(a(x) ^ (1 - δ))`, and
satisfies `b(f x) ^ (1 - ε) ≤ C * a(x) ^ (1 - δ) + C`. -/
@[expose] def FineGrainedManyOneReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (a : α → ℝ) (B : Set β) (b : β → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ (f : α → β) (C : ℕ),
        (∀ x, x ∈ A ↔ f x ∈ B) ∧
        ComputableInTimeO f encA encB (fun x => (a x) ^ (1 - δ)) ∧
        ∀ x, (b (f x)) ^ (1 - ε) ≤ C * (a x) ^ (1 - δ) + C

/-- **Soundness of fine-grained many-one reductions**: a truly sub-`b` decider for `B` transfers
to a truly sub-`a` decider for `A`. -/
theorem FineGrainedManyOneReducible.transfer {A : Set α} {B : Set β} {a : α → ℝ} {b : β → ℝ}
    (hred : FineGrainedManyOneReducible encA encB A a B b) (ha : ∀ x, 0 ≤ a x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hB : DecidableInTimeO B encB fun y => (b y) ^ (1 - ε)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ DecidableInTimeO A encA fun x => (a x) ^ (1 - δ) := by
  obtain ⟨δ, hδ0, hδ1, f, C, hmem, hf, hbf⟩ := hred ε hε0 hε1
  obtain ⟨tf, cf, hfO, htf⟩ := hf.exists_computableInO
  obtain ⟨g, tg, cg, hgO, hgB, htg⟩ := hB.exists_computableInO
  refine ⟨δ, hδ0, hδ1, (DecidableInTimeO.of_computableInO (hgO.comp hfO)
    (fun x => (hmem x).trans (hgB (f x))) (T := fun x =>
      ((cf + cg * C + cg : ℕ) : ℝ) * (a x) ^ (1 - δ) + (cf + cg * C + cg : ℕ)) fun x => ?_).mono
      (cf + cg * C + cg) (fun _ => le_rfl) (fun x => Real.rpow_nonneg (ha x) _)⟩
  have h1 := htf x
  have h2 := htg (f x)
  have h3 := hbf x
  have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg cg)
  have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ) := Real.rpow_nonneg (ha x) _
  change ((tf x + tg (f x) : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith

/-- **Reflexivity of fine-grained many-one reductions** for superlinear baselines: whenever linear
input reading is bounded by `O(a(x) ^ (1 - η))` for some `η > 0` and `1 ≤ a x`, every problem
reduces to itself. -/
theorem FineGrainedManyOneReducible.refl {A : Set α} {a : α → ℝ}
    (ha : ∀ x, 1 ≤ a x)
    (hread : ∃ η : ℝ, 0 < η ∧ ∃ C : ℕ, ∀ x, ((encA x).length : ℝ) ≤ C * (a x) ^ (1 - η) + C) :
    FineGrainedManyOneReducible encA encA A a A a := by
  obtain ⟨η, hη0, C, hC⟩ := hread
  intro ε hε0 hε1
  set δ := min ε (min η (1 / 2))
  have hδ0 : 0 < δ := lt_min hε0 (lt_min hη0 (by norm_num))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hε1
  have hδε : δ ≤ ε := min_le_left _ _
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hid : ComputableInO (id : α → α) encA encA
      (fun x => (encA x).length) (fun x => (encA x).length) :=
    ComputableInO.of_eq fun _ => rfl
  refine ⟨δ, hδ0, hδ1, id, 1, fun _ => Iff.rfl, ?_, fun x => ?_⟩
  · refine (ComputableInTimeO.of_computableInO hid (T := fun x =>
        (C : ℝ) * (a x) ^ (1 - δ) + C) fun x => ?_).mono C (fun _ => le_rfl)
        (fun x => Real.rpow_nonneg (zero_le_one.trans (ha x)) _)
    have hpow : (a x) ^ (1 - η) ≤ (a x) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (ha x) (by linarith)
    linarith [hC x, mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)]
  · have hpow : (a x) ^ (1 - ε) ≤ (a x) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (ha x) (by linarith)
    simp only [id_eq, Nat.cast_one, one_mul]
    linarith

/-- **Transitivity of fine-grained many-one reductions**: `(A, a) ≤_{m,FGR} (B, b)` and
`(B, b) ≤_{m,FGR} (C, c)` compose to `(A, a) ≤_{m,FGR} (C, c)`. -/
theorem FineGrainedManyOneReducible.trans {A : Set α} {B : Set β} {C : Set γ}
    {a : α → ℝ} {b : β → ℝ} {c : γ → ℝ}
    (hAB : FineGrainedManyOneReducible encA encB A a B b)
    (hBC : FineGrainedManyOneReducible encB encC B b C c)
    (ha : ∀ x, 0 ≤ a x) :
    FineGrainedManyOneReducible encA encC A a C c := by
  intro ε hε0 hε1
  obtain ⟨δ₁, hδ₁0, hδ₁1, g, K₂, hgmem, hg, hcg⟩ := hBC ε hε0 hε1
  obtain ⟨δ₂, hδ₂0, hδ₂1, f, K₁, hfmem, hf, hbf⟩ := hAB δ₁ hδ₁0 hδ₁1
  obtain ⟨tf, cf, hfO, htf⟩ := hf.exists_computableInO
  obtain ⟨tg, cg, hgO, htg⟩ := hg.exists_computableInO
  refine ⟨δ₂, hδ₂0, hδ₂1, g ∘ f, K₂ * K₁ + K₂,
    fun x => (hfmem x).trans (hgmem (f x)), ?_, fun x => ?_⟩
  · refine (ComputableInTimeO.of_computableInO (hgO.comp hfO)
      (T := fun x => ((cf + cg * K₁ + cg : ℕ) : ℝ) * (a x) ^ (1 - δ₂) + (cf + cg * K₁ + cg : ℕ))
      fun x => ?_).mono (cf + cg * K₁ + cg) (fun _ => le_rfl)
      (fun x => Real.rpow_nonneg (ha x) _)
    have h1 := htf x
    have h2 := htg (f x)
    have h3 := hbf x
    have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg cg)
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ₂) := Real.rpow_nonneg (ha x) _
    change ((tf x + tg (f x) : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
  · have h1 := hcg (f x)
    have h2 := hbf x
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K₂)
    have hnn : (0 : ℝ) ≤ (a x) ^ (1 - δ₂) := Real.rpow_nonneg (ha x) _
    simp only [Function.comp_apply]
    push_cast
    nlinarith

/-- Fine-grained many-one reducibility is preserved under simultaneous complementation. -/
theorem FineGrainedManyOneReducible.compl {A : Set α} {B : Set β} {a : α → ℝ} {b : β → ℝ}
    (hAB : FineGrainedManyOneReducible encA encB A a B b) :
    FineGrainedManyOneReducible encA encB Aᶜ a Bᶜ b := by
  intro ε hε0 hε1
  obtain ⟨δ, hδ0, hδ1, f, C, hmem, hf, hbf⟩ := hAB ε hε0 hε1
  exact ⟨δ, hδ0, hδ1, f, C, fun x => not_congr (hmem x), hf, hbf⟩

/-! #### Adaptive multi-round oracle reductions and fine-grained Turing reducibility -/

/-- A deterministic **adaptive oracle reduction** from `(α, encA)` to `(β, encB)`.
Starting from `init x : State`, each round inspects `query s : Option β` (querying the oracle on
`q` when `some q`, or taking a local step with answer `false` when `none`) and transitions via
`step s ans : Option State` (halting when `none`). On the last active state, `finish s` gives the
Boolean verdict. -/
structure AdaptiveOracleReduction {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) where
  /-- Internal state type. -/
  State : Type
  /-- Binary encoding of internal states. -/
  encState : State ↪ List Bool
  /-- Initial state constructed from the input instance. -/
  init : α → State
  /-- Optional query submitted to the target oracle (`none` indicates a local step). -/
  query : State → Option β
  /-- State transition given the oracle's Boolean reply (`none` halts execution). -/
  step : State → Bool → Option State
  /-- Final Boolean verdict read from the halting state. -/
  finish : State → Bool

namespace AdaptiveOracleReduction

variable {R : AdaptiveOracleReduction encA encB}

/-- One round of `R` against a Boolean oracle `oracle : β → Bool`. -/
@[expose] def roundStep (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool) :
    Option R.State → Option R.State
  | none => none
  | some s => (R.query s).elim (R.step s false) (fun q => R.step s (oracle q))

/-- State of `R` after `i` rounds on input `x` against `oracle`. -/
@[expose] def stateAt (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (x : α) (i : ℕ) : Option R.State :=
  (R.roundStep oracle)^[i] (some (R.init x))

/-- Query submitted by `R` in round `i` on input `x` against `oracle` (`none` on local or halted
steps). -/
@[expose] def queryAt (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (x : α) (i : ℕ) : Option β :=
  (R.stateAt oracle x i).bind R.query

/-- `R` halts in `r` rounds on input `x` against `oracle` when `r` is the least round after which
the state becomes `none`. -/
@[expose] def HaltsIn (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (x : α) (r : ℕ) : Prop :=
  IsLeast {n | R.stateAt oracle x (n + 1) = none} r

/-- Boolean verdict of `R` at round `r` on input `x` against `oracle`. -/
@[expose] def outputAt (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (x : α) (r : ℕ) : Bool :=
  (R.stateAt oracle x r).elim false R.finish

/-- Local step cost in round `i` on input `x` against `oracle`: query construction, transition,
encoded state length, and unit step overhead. -/
@[expose] def roundLocalCost (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (tQuery : R.State → ℕ) (tStep : R.State × Bool → ℕ) (x : α) (i : ℕ) : ℕ :=
  match R.stateAt oracle x i with
  | none => 0
  | some s =>
    tQuery s +
      tStep (s, (R.query s).elim false oracle) +
      (R.encState s).length + 1

/-- Total local computation time of `R` through round `r` on input `x` against `oracle`. -/
@[expose] def localTime (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (tInit : α → ℕ) (tQuery : R.State → ℕ) (tStep : R.State × Bool → ℕ)
    (tFinish : R.State → ℕ) (x : α) (r : ℕ) : ℕ :=
  tInit x +
    (R.stateAt oracle x r).elim 0 tFinish +
    ∑ i ∈ Finset.range (r + 1), R.roundLocalCost oracle tQuery tStep x i

/-- Sum of weights `w q` over all oracle queries submitted by `R` through round `r`. -/
@[expose] def queryCost (R : AdaptiveOracleReduction encA encB) (oracle : β → Bool)
    (w : β → ℝ) (x : α) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1),
    match R.queryAt oracle x i with
    | none => 0
    | some q => w q

/-- Every active round `i ≤ r` before halting has a non-`none` state. -/
theorem stateAt_ne_none_of_le (R : AdaptiveOracleReduction encA encB)
    {oracle : β → Bool} {x : α} {r i : ℕ} (hHalts : R.HaltsIn oracle x r) (hi : i ≤ r) :
    R.stateAt oracle x i ≠ none := by
  cases i with
  | zero => simp [stateAt]
  | succ m =>
    intro hnone
    have hle : r ≤ m := hHalts.2 hnone
    omega

/-- The number of active rounds `r + 1` is at most the local computation time. -/
theorem haltsIn_succ_le_localTime (R : AdaptiveOracleReduction encA encB)
    (oracle : β → Bool) (tInit : α → ℕ) (tQuery : R.State → ℕ)
    (tStep : R.State × Bool → ℕ) (tFinish : R.State → ℕ)
    {x : α} {r : ℕ} (hHalts : R.HaltsIn oracle x r) :
    r + 1 ≤ R.localTime oracle tInit tQuery tStep tFinish x r := by
  have h1 : r + 1 ≤ ∑ i ∈ Finset.range (r + 1), R.roundLocalCost oracle tQuery tStep x i := by
    calc r + 1 = ∑ _i ∈ Finset.range (r + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have hne := R.stateAt_ne_none_of_le hHalts (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
        simp only [roundLocalCost, hs]
        omega
  simp only [localTime]
  omega

private theorem encOption_eq_nil_iff {σ : Type} (enc : σ ↪ List Bool) (o : Option σ) :
    encOption enc o = [] ↔ o = none := by
  cases o with
  | none => simp
  | some s => simp [encOption_some]

/-- **Multi-tape simulation of an adaptive oracle reduction**: given real multi-tape certificates
for `init`, `query`, `step`, `finish`, and an oracle decider `g` running in time `tO`, the
composed multi-tape machine decides `A` within time bounded by a constant times
`localTime + ∑_{q} tO q` (the exact sum of per-round local and query costs). -/
theorem decidableInTimeO_of_oracle (R : AdaptiveOracleReduction encA encB)
    {A : Set α} {B : Set β} {T : α → ℝ}
    {tInit : α → ℕ} {tQuery : R.State → ℕ} {tStep : R.State × Bool → ℕ}
    {tFinish : R.State → ℕ} {r : α → ℕ} {w : β → ℝ}
    (hInit : ComputableInO R.init encA R.encState tInit tInit)
    (hQuery : ComputableInO R.query R.encState (encOption encB) tQuery tQuery)
    (hStep : ComputableInO (fun p : R.State × Bool => R.step p.1 p.2)
      (encPair R.encState encBool) (encOption R.encState) tStep tStep)
    (hFinish : ComputableInO R.finish R.encState encBool tFinish tFinish)
    (hT : ∀ x, 0 ≤ T x)
    (oracle : β → Bool) (hOracle : ∀ y, y ∈ B ↔ oracle y = true)
    (hHalts : ∀ x, R.HaltsIn oracle x (r x))
    (hCorrect : ∀ x, x ∈ A ↔ R.outputAt oracle x (r x) = true)
    {C₁ C₂ : ℕ}
    (hLocal : ∀ x, (R.localTime oracle tInit tQuery tStep tFinish x (r x) : ℝ) ≤
      C₁ * T x + C₁)
    (hQCost : ∀ x, R.queryCost oracle w x (r x) ≤ C₂ * T x + C₂)
    (hB : DecidableInTimeO B encB w) :
    DecidableInTimeO A encA T := by
  obtain ⟨g, tO, cO, hgO, hgB, htO⟩ := hB.exists_computableInO
  have hgeq : g = oracle := funext fun y =>
    Bool.eq_iff_iff.mpr ((hgB y).symm.trans (hOracle y))
  subst hgeq
  have hInitSome : ComputableInO (fun x => some (R.init x)) encA (encOption R.encState)
      tInit tInit :=
    (ComputableInDegree.optionSome (enc₁ := R.encState)).inO_one.comp_linear hInit
  have hFinOpt : ComputableInO (fun o : Option R.State => o.elim false R.finish)
      (encOption R.encState) encBool
      (fun o => 2 * (encOption R.encState o).length + (encOption R.encState o).length +
        o.elim (encOption R.encState o).length
          (fun s => (encPair (encOption R.encState) R.encState (o, s)).length + tFinish s))
      (fun o => 2 * (encOption R.encState o).length + (encOption R.encState o).length +
        o.elim (encOption R.encState o).length
          (fun s => (encPair (encOption R.encState) R.encState (o, s)).length + tFinish s)) :=
    ComputableInO.optionElimWithInput
      (encA := encOption R.encState) (encB := R.encState) (encC := encBool)
      (value := id) (fallback := fun _ => false) (body := fun _ s => R.finish s)
      (ComputableInO.of_eq fun _ => rfl)
      (ComputableInO.const false)
      (hFinish.comp (ComputableInO.snd (encOption R.encState) R.encState))
  have hidS : ComputableInO (fun s : R.State => s) R.encState R.encState
      (fun s => (R.encState s).length) (fun s => (R.encState s).length) :=
    ComputableInO.of_eq fun _ => rfl
  have hStepFalse : ComputableInO (fun s => R.step s false) R.encState (encOption R.encState)
      (fun s => (R.encState s).length + (R.encState s).length + tStep (s, false))
      (fun s => (R.encState s).length + (R.encState s).length + tStep (s, false)) :=
    hStep.comp (hidS.prod (ComputableInO.const false))
  have hStepQuery : ComputableInO (fun p : R.State × β => R.step p.1 (g p.2))
      (encPair R.encState encB) (encOption R.encState)
      (fun p => (encPair R.encState encB p).length +
        ((encPair R.encState encB p).length + tO p.2) + tStep (p.1, g p.2))
      (fun p => (encPair R.encState encB p).length +
        ((encPair R.encState encB p).length + tO p.2) + tStep (p.1, g p.2)) :=
    hStep.comp ((ComputableInO.fst R.encState encB).prod
      (hgO.comp (ComputableInO.snd R.encState encB)))
  have hSomeStep := ComputableInO.optionElimWithInput
    (encA := R.encState) (encB := encB) (encC := encOption R.encState)
    (value := R.query) (fallback := fun s => R.step s false) (body := fun s q => R.step s (g q))
    hQuery hStepFalse hStepQuery
  have hRoundOpt := ComputableInO.optionElimWithInput
    (encA := encOption R.encState) (encB := R.encState) (encC := encOption R.encState)
    (value := id) (fallback := fun _ => none)
    (body := fun _ s => (R.query s).elim (R.step s false) (fun q => R.step s (g q)))
    (ComputableInO.of_eq fun _ => rfl)
    (ComputableInO.const none)
    (hSomeStep.comp (ComputableInO.snd (encOption R.encState) R.encState))
  have hRoundEq : (fun o : Option R.State => o.elim none (fun s =>
      (R.query s).elim (R.step s false) (fun q => R.step s (g q)))) = R.roundStep g := by
    funext o; cases o <;> rfl
  dsimp only [id_eq] at hRoundOpt
  rw [hRoundEq] at hRoundOpt
  obtain ⟨cQlen, hcQlen⟩ := hQuery.length_le_time
  obtain ⟨cI, hI_tm, -⟩ := hInitSome
  obtain ⟨cR, hR_tm, -⟩ := hRoundOpt
  obtain ⟨cF, hF_tm, -⟩ := hFinOpt
  have hleast (x : α) :
      IsLeast {n | encOption R.encState ((R.roundStep g)^[n + 1] (some (R.init x))) = []}
        (r x) := by
    have hset : {n | encOption R.encState ((R.roundStep g)^[n + 1] (some (R.init x))) = []} =
        {n | R.stateAt g x (n + 1) = none} := by
      ext n
      exact encOption_eq_nil_iff R.encState _
    rw [hset]
    exact hHalts x
  obtain ⟨cLoop, sp, hAll⟩ :=
    ComputableInTimeAndSpace.init_iterateWhile_finish_sum hI_tm hR_tm hF_tm hleast
  let Kstep : ℕ := cR * (2 * cQlen + 16) + 2
  let Kfin : ℕ := 6 * cF + 2
  let Kinit : ℕ := cI + 1
  let Ktotal : ℕ := cLoop * (Kinit + Kfin + Kstep) * (2 * C₁ + cO * C₂ + cO * C₁ + 4) +
    cLoop * (Kinit + Kfin + Kstep) * 4
  refine ⟨Ktotal, _, sp, fun x => ?_, decidableInTimeAndSpace_iff.mpr ⟨_, hAll, hCorrect⟩⟩
  have hround_le (n : ℕ) :
      cR * (2 * (encOption R.encState (R.stateAt g x n)).length +
        (encOption R.encState (R.stateAt g x n)).length +
        (R.stateAt g x n).elim (encOption R.encState (R.stateAt g x n)).length (fun s =>
          (encPair (encOption R.encState) R.encState (R.stateAt g x n, s)).length +
          (2 * tQuery s + (R.encState s).length +
            (R.query s).elim ((R.encState s).length + (R.encState s).length + tStep (s, false))
              (fun q => (encPair R.encState encB (s, q)).length +
                ((encPair R.encState encB (s, q)).length + tO q) + tStep (s, g q)))) + 1) +
        (encOption R.encState (R.stateAt g x n)).length + 1 ≤
      Kstep * (R.roundLocalCost g tQuery tStep x n +
        match R.queryAt g x n with | none => 0 | some q => tO q) + (cR + 1) := by
    cases ho : R.stateAt g x n with
    | none =>
      simp only [Option.elim_none, encOption_none, List.length_nil, roundLocalCost, queryAt, ho,
        Option.bind_none]
      omega
    | some s =>
      simp only [Option.elim_some, encOption_some, List.length_cons, length_encPair,
        roundLocalCost, queryAt, ho, Option.bind_some]
      cases hq : R.query s with
      | none =>
        simp only [Option.elim_none]
        have hinner :
            2 * ((R.encState s).length + 1) + ((R.encState s).length + 1) +
              (2 * ((R.encState s).length + 1) + 1 + (R.encState s).length +
                (2 * tQuery s + (R.encState s).length +
                  ((R.encState s).length + (R.encState s).length + tStep (s, false)))) + 1 ≤
            (2 * cQlen + 16) * (tQuery s + tStep (s, false) + (R.encState s).length + 1 + 0) := by
          nlinarith
        have hmul := Nat.mul_le_mul_left cR hinner
        dsimp only [Kstep]
        nlinarith
      | some q =>
        simp only [Option.elim_some]
        have hqlen : (encB q).length + 1 ≤ cQlen * (tQuery s + 1) := by
          have := hcQlen s
          rw [hq, encOption_some, List.length_cons] at this
          exact this
        have hinner :
            2 * ((R.encState s).length + 1) + ((R.encState s).length + 1) +
              (2 * ((R.encState s).length + 1) + 1 + (R.encState s).length +
                (2 * tQuery s + (R.encState s).length +
                  (2 * (R.encState s).length + 1 + (encB q).length +
                    (2 * (R.encState s).length + 1 + (encB q).length + tO q) +
                    tStep (s, g q)))) + 1 ≤
            (2 * cQlen + 16) * (tQuery s + tStep (s, g q) + (R.encState s).length + 1 + tO q) := by
          nlinarith
        have hmul := Nat.mul_le_mul_left cR hinner
        dsimp only [Kstep]
        nlinarith
  have hsum_round :
      ∑ n ∈ Finset.range (r x + 1),
        (cR * (2 * (encOption R.encState (R.stateAt g x n)).length +
            (encOption R.encState (R.stateAt g x n)).length +
            (R.stateAt g x n).elim (encOption R.encState (R.stateAt g x n)).length (fun s =>
              (encPair (encOption R.encState) R.encState (R.stateAt g x n, s)).length +
              (2 * tQuery s + (R.encState s).length +
                (R.query s).elim ((R.encState s).length + (R.encState s).length + tStep (s, false))
                  (fun q => (encPair R.encState encB (s, q)).length +
                    ((encPair R.encState encB (s, q)).length + tO q) + tStep (s, g q)))) + 1) +
          (encOption R.encState (R.stateAt g x n)).length + 1) ≤
      (Kstep + cR + 1) * (∑ n ∈ Finset.range (r x + 1), R.roundLocalCost g tQuery tStep x n) +
      Kstep * (∑ n ∈ Finset.range (r x + 1),
        match R.queryAt g x n with | none => 0 | some q => tO q) := by
    have hnonempty (n : ℕ) (hn : n ∈ Finset.range (r x + 1)) :
        1 ≤ R.roundLocalCost g tQuery tStep x n := by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp
        (R.stateAt_ne_none_of_le (hHalts x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
      simp only [roundLocalCost, hs]
      omega
    calc _ ≤ ∑ n ∈ Finset.range (r x + 1),
          (Kstep * (R.roundLocalCost g tQuery tStep x n +
            match R.queryAt g x n with | none => 0 | some q => tO q) +
            (cR + 1) * R.roundLocalCost g tQuery tStep x n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := hround_le n
          have h2 := Nat.mul_le_mul_left (cR + 1) (hnonempty n hn)
          omega
      _ = _ := by
          simp only [Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hfin_le :
      cF * (2 * (encOption R.encState (R.stateAt g x (r x))).length +
          (encOption R.encState (R.stateAt g x (r x))).length +
          (R.stateAt g x (r x)).elim (encOption R.encState (R.stateAt g x (r x))).length
            (fun s => (encPair (encOption R.encState) R.encState (R.stateAt g x (r x), s)).length +
              tFinish s) + 1) ≤
      Kfin * ((R.stateAt g x (r x)).elim 0 tFinish +
        R.roundLocalCost g tQuery tStep x (r x)) + Kfin := by
    cases hs : R.stateAt g x (r x) with
    | none =>
      simp only [Option.elim_none, encOption_none, List.length_nil, roundLocalCost, hs]
      dsimp only [Kfin]; omega
    | some s =>
      simp only [Option.elim_some, encOption_some, List.length_cons, length_encPair,
        roundLocalCost, hs]
      dsimp only [Kfin]; nlinarith
  have hr_round_le :
      R.roundLocalCost g tQuery tStep x (r x) ≤
        ∑ n ∈ Finset.range (r x + 1), R.roundLocalCost g tQuery tStep x n :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hQ_real :
      ((∑ n ∈ Finset.range (r x + 1),
          match R.queryAt g x n with | none => 0 | some q => tO q : ℕ) : ℝ) ≤
      cO * R.queryCost g w x (r x) +
        cO * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) := by
    have hcard_le := R.haltsIn_succ_le_localTime g tInit tQuery tStep tFinish (hHalts x)
    have hstep_sum :
        ((∑ n ∈ Finset.range (r x + 1),
            match R.queryAt g x n with | none => 0 | some q => tO q : ℕ) : ℝ) ≤
        cO * R.queryCost g w x (r x) + cO * ((r x + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, queryCost, Finset.mul_sum]
      have hconst : (cO : ℝ) * ((r x + 1 : ℕ) : ℝ) = ∑ _n ∈ Finset.range (r x + 1), (cO : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      cases hqn : R.queryAt g x n with
      | none => simp only [Nat.cast_zero, mul_zero, zero_add]; exact Nat.cast_nonneg cO
      | some q => exact htO q
    have hcardR : ((r x + 1 : ℕ) : ℝ) ≤ (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) :=
      by exact_mod_cast hcard_le
    nlinarith [mul_le_mul_of_nonneg_left hcardR (Nat.cast_nonneg cO)]
  have hL_le :
      (cI * (tInit x + 1) +
        cF * (2 * (encOption R.encState (R.stateAt g x (r x))).length +
          (encOption R.encState (R.stateAt g x (r x))).length +
          (R.stateAt g x (r x)).elim (encOption R.encState (R.stateAt g x (r x))).length
            (fun s => (encPair (encOption R.encState) R.encState (R.stateAt g x (r x), s)).length +
              tFinish s) + 1) +
        ∑ n ∈ Finset.range (r x + 1),
          (cR * (2 * (encOption R.encState (R.stateAt g x n)).length +
              (encOption R.encState (R.stateAt g x n)).length +
              (R.stateAt g x n).elim (encOption R.encState (R.stateAt g x n)).length (fun s =>
                (encPair (encOption R.encState) R.encState (R.stateAt g x n, s)).length +
                (2 * tQuery s + (R.encState s).length +
                  (R.query s).elim
                    ((R.encState s).length + (R.encState s).length + tStep (s, false))
                    (fun q => (encPair R.encState encB (s, q)).length +
                      ((encPair R.encState encB (s, q)).length + tO q) +
                      tStep (s, g q)))) + 1) +
            (encOption R.encState (R.stateAt g x n)).length + 1)) ≤
      (Kinit + Kfin + Kstep + cR + 1) * R.localTime g tInit tQuery tStep tFinish x (r x) +
      Kstep * (∑ n ∈ Finset.range (r x + 1),
        match R.queryAt g x n with | none => 0 | some q => tO q) + (Kinit + Kfin) := by
    have hI : cI * (tInit x + 1) ≤ Kinit * tInit x + Kinit := by dsimp only [Kinit]; nlinarith
    simp only [localTime]
    nlinarith
  have hcast :
      ((cLoop * (cI * (tInit x + 1) +
        cF * (2 * (encOption R.encState (R.stateAt g x (r x))).length +
          (encOption R.encState (R.stateAt g x (r x))).length +
          (R.stateAt g x (r x)).elim (encOption R.encState (R.stateAt g x (r x))).length
            (fun s => (encPair (encOption R.encState) R.encState (R.stateAt g x (r x), s)).length +
              tFinish s) + 1) +
        ∑ n ∈ Finset.range (r x + 1),
          (cR * (2 * (encOption R.encState (R.stateAt g x n)).length +
              (encOption R.encState (R.stateAt g x n)).length +
              (R.stateAt g x n).elim (encOption R.encState (R.stateAt g x n)).length (fun s =>
                (encPair (encOption R.encState) R.encState (R.stateAt g x n, s)).length +
                (2 * tQuery s + (R.encState s).length +
                  (R.query s).elim
                    ((R.encState s).length + (R.encState s).length + tStep (s, false))
                    (fun q => (encPair R.encState encB (s, q)).length +
                      ((encPair R.encState encB (s, q)).length + tO q) +
                      tStep (s, g q)))) + 1) +
            (encOption R.encState (R.stateAt g x n)).length + 1)) : ℕ) : ℝ) ≤
      (cLoop : ℝ) *
        (((Kinit + Kfin + Kstep + cR + 1 : ℕ) : ℝ) *
          (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) +
        (Kstep : ℝ) * ((∑ n ∈ Finset.range (r x + 1),
          match R.queryAt g x n with | none => 0 | some q => tO q : ℕ) : ℝ) +
        ((Kinit + Kfin : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul_left cLoop hL_le
  have hLoc := hLocal x
  have hQC := hQCost x
  have hTx := hT x
  have hcR_le : cR + 1 ≤ Kstep := by dsimp only [Kstep]; nlinarith
  have hM_leR :
      ((Kinit + Kfin + Kstep + cR + 1 : ℕ) : ℝ) ≤ 2 * ((Kinit + Kfin + Kstep : ℕ) : ℝ) := by
    exact_mod_cast (show Kinit + Kfin + Kstep + cR + 1 ≤ 2 * (Kinit + Kfin + Kstep) by omega)
  have hKs_leR : (Kstep : ℝ) ≤ ((Kinit + Kfin + Kstep : ℕ) : ℝ) := by
    exact_mod_cast (show Kstep ≤ Kinit + Kfin + Kstep by omega)
  have hIF_leR : ((Kinit + Kfin : ℕ) : ℝ) ≤ ((Kinit + Kfin + Kstep : ℕ) : ℝ) := by
    exact_mod_cast (show Kinit + Kfin ≤ Kinit + Kfin + Kstep by omega)
  refine hcast.trans ?_
  dsimp only [Ktotal]
  push_cast
  have hnn_loc : (0 : ℝ) ≤ R.localTime g tInit tQuery tStep tFinish x (r x) := Nat.cast_nonneg _
  have hnn_q : (0 : ℝ) ≤ (∑ n ∈ Finset.range (r x + 1),
      match R.queryAt g x n with | none => 0 | some q => tO q : ℕ) := Nat.cast_nonneg _
  have h1 : ((Kinit + Kfin + Kstep + cR + 1 : ℕ) : ℝ) *
      (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) ≤
      2 * ((Kinit + Kfin + Kstep : ℕ) : ℝ) *
        (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) :=
    mul_le_mul_of_nonneg_right hM_leR hnn_loc
  have h2 : (Kstep : ℝ) * ((∑ n ∈ Finset.range (r x + 1),
      match R.queryAt g x n with | none => 0 | some q => tO q : ℕ) : ℝ) ≤
      ((Kinit + Kfin + Kstep : ℕ) : ℝ) *
        ((cO : ℝ) * R.queryCost g w x (r x) +
          (cO : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ)) :=
    (mul_le_mul_of_nonneg_right hKs_leR hnn_q).trans
      (mul_le_mul_of_nonneg_left hQ_real (by positivity))
  have hA : (2 : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) +
      ((cO : ℝ) * R.queryCost g w x (r x) +
        (cO : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ)) + 1 ≤
      (2 * (C₁ : ℝ) + cO * C₂ + cO * C₁ + 4) * T x +
        (2 * (C₁ : ℝ) + cO * C₂ + cO * C₁ + 4) + 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hLoc (by positivity : (0 : ℝ) ≤ (cO : ℝ) + 2),
      mul_le_mul_of_nonneg_left hQC (Nat.cast_nonneg cO)]
  have hB' : ((Kinit + Kfin + Kstep : ℕ) : ℝ) *
      ((2 : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) +
        ((cO : ℝ) * R.queryCost g w x (r x) +
          (cO : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ)) + 1) ≤
      ((Kinit + Kfin + Kstep : ℕ) : ℝ) *
        ((2 * (C₁ : ℝ) + cO * C₂ + cO * C₁ + 4) * T x +
          (2 * (C₁ : ℝ) + cO * C₂ + cO * C₁ + 4) + 4) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hsum12 :
      ((Kinit + Kfin + Kstep + cR + 1 : ℕ) : ℝ) *
          (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) +
        (Kstep : ℝ) * ((∑ n ∈ Finset.range (r x + 1),
          match R.queryAt g x n with | none => 0 | some q => tO q : ℕ) : ℝ) +
        ((Kinit + Kfin : ℕ) : ℝ) ≤
      ((Kinit + Kfin + Kstep : ℕ) : ℝ) *
        ((2 : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ) +
          ((cO : ℝ) * R.queryCost g w x (r x) +
            (cO : ℝ) * (R.localTime g tInit tQuery tStep tFinish x (r x) : ℝ)) + 1) := by
    linarith [h1, h2, hIF_leR]
  have hC' := mul_le_mul_of_nonneg_left (hsum12.trans hB') (Nat.cast_nonneg cLoop)
  have hD' : (0 : ℝ) ≤ (cLoop : ℝ) * ((Kinit + Kfin + Kstep : ℕ) : ℝ) * 4 * T x := by positivity
  push_cast at hC' hD' ⊢
  nlinarith

end AdaptiveOracleReduction

/-- **`(a, b)`-fine-grained adaptive Turing reducibility**: for every target saving `0 < ε < 1`,
there exist a source saving `0 < δ < 1` and a multi-tape-realized `AdaptiveOracleReduction`
deciding `A` with oracle `B` whose total local computation time and summed query cost
`∑ q, b(q) ^ (1 - ε)` are both bounded by `O(a(x) ^ (1 - δ))`. -/
@[expose] def FineGrainedTuringReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (a : α → ℝ) (B : Set β) (b : β → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ (R : AdaptiveOracleReduction encA encB)
        (tInit : α → ℕ) (tQuery : R.State → ℕ) (tStep : R.State × Bool → ℕ)
        (tFinish : R.State → ℕ) (r : α → ℕ) (oracle : β → Bool) (C : ℕ),
        ComputableInO R.init encA R.encState tInit tInit ∧
        ComputableInO R.query R.encState (encOption encB) tQuery tQuery ∧
        ComputableInO (fun p : R.State × Bool => R.step p.1 p.2)
          (encPair R.encState encBool) (encOption R.encState) tStep tStep ∧
        ComputableInO R.finish R.encState encBool tFinish tFinish ∧
        (∀ y, y ∈ B ↔ oracle y = true) ∧
        (∀ x, R.HaltsIn oracle x (r x)) ∧
        (∀ x, x ∈ A ↔ R.outputAt oracle x (r x) = true) ∧
        (∀ x, (R.localTime oracle tInit tQuery tStep tFinish x (r x) : ℝ) ≤
          C * (a x) ^ (1 - δ) + C) ∧
        (∀ x, R.queryCost oracle (fun y => (b y) ^ (1 - ε)) x (r x) ≤
          C * (a x) ^ (1 - δ) + C)

/-- **Soundness of fine-grained Turing reductions**: a truly sub-`b` decider for `B` transfers
to a truly sub-`a` decider for `A`. -/
theorem FineGrainedTuringReducible.transfer {A : Set α} {B : Set β} {a : α → ℝ} {b : β → ℝ}
    (hred : FineGrainedTuringReducible encA encB A a B b) (ha : ∀ x, 0 ≤ a x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hB : DecidableInTimeO B encB fun y => (b y) ^ (1 - ε)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ DecidableInTimeO A encA fun x => (a x) ^ (1 - δ) := by
  obtain ⟨δ, hδ0, hδ1, R, tInit, tQuery, tStep, tFinish, r, oracle, C,
    hInit, hQuery, hStep, hFinish, hOracle, hHalts, hCorrect, hLocal, hQCost⟩ := hred ε hε0 hε1
  exact ⟨δ, hδ0, hδ1, R.decidableInTimeO_of_oracle hInit hQuery hStep hFinish
    (fun x => Real.rpow_nonneg (ha x) _) oracle hOracle hHalts hCorrect hLocal hQCost hB⟩

/-- **Every fine-grained many-one reduction is a one-query fine-grained Turing reduction.** -/
theorem FineGrainedManyOneReducible.toTuring {A : Set α} {B : Set β} {a : α → ℝ} {b : β → ℝ}
    (hred : FineGrainedManyOneReducible encA encB A a B b)
    (ha : ∀ x, 0 ≤ a x) :
    FineGrainedTuringReducible encA encB A a B b := by
  classical
  intro ε hε0 hε1
  obtain ⟨δ, hδ0, hδ1, f, C, hmem, hf, hbf⟩ := hred ε hε0 hε1
  obtain ⟨tf, cf, hfO, htf⟩ := hf.exists_computableInO
  obtain ⟨cflen, hcflen⟩ := hfO.length_le_time
  let R : AdaptiveOracleReduction encA encB :=
    { State := Option β × Bool
      encState := encPair (encOption encB) encBool
      init := fun x => (some (f x), false)
      query := Prod.fst
      step := fun s ans => s.1.map (fun _ => (none, ans))
      finish := Prod.snd }
  let oracle : β → Bool := fun y => decide (y ∈ B)
  have hOracle : ∀ y, y ∈ B ↔ oracle y = true := fun y => by simp [oracle]
  have hInit2 : ComputableInO R.init encA R.encState tf tf := by
    have hwrap : ComputableInO (fun y : β => ((some y, false) : R.State)) encB R.encState
        (fun y => (encB y).length) (fun y => (encB y).length) :=
      (((ComputableInDegree.optionSome (enc₁ := encB)).inO_one).prod
        (ComputableInO.const false)).mono 2
        (fun _ => by omega) (fun _ => by omega)
    exact hwrap.comp_linear hfO
  have hQuery : ComputableInO R.query R.encState (encOption encB)
      (fun s => (R.encState s).length) (fun s => (R.encState s).length) :=
    ComputableInO.fst (encOption encB) encBool
  let tStepR : R.State × Bool → ℕ := fun p => (R.encState p.1).length + 1
  have hStep : ComputableInO (fun p : R.State × Bool => R.step p.1 p.2)
      (encPair R.encState encBool) (encOption R.encState) tStepR tStepR := by
    have hStep_raw := ComputableInO.optionElimWithInput
      (encA := encPair R.encState encBool) (encB := encB) (encC := encOption R.encState)
      (value := fun p : R.State × Bool => p.1.1)
      (fallback := fun _ => (none : Option R.State))
      (body := fun p _ => some ((none, p.2) : R.State))
      ((ComputableInO.fst (encOption encB) encBool).comp (ComputableInO.fst R.encState encBool))
      (ComputableInO.const none)
      ((ComputableInDegree.optionSome (enc₁ := R.encState)).inO_one.comp_linear
        ((ComputableInO.const (none : Option β)).prod
          ((ComputableInO.snd R.encState encBool).comp (ComputableInO.fst _ _))))
    have hStep_eq :
        (fun p : R.State × Bool => p.1.1.elim none (fun _ => some ((none, p.2) : R.State))) =
        fun p => R.step p.1 p.2 := by
      funext ⟨⟨o, _⟩, ans⟩; cases o <;> rfl
    rw [hStep_eq] at hStep_raw
    have hbd (p : R.State × Bool) :
        2 * ((encPair R.encState encBool p).length +
          (encPair (encOption encB) encBool p.1).length) +
          (encPair R.encState encBool p).length +
          p.1.1.elim (encPair R.encState encBool p).length (fun b =>
            (encPair (encPair R.encState encBool) encB (p, b)).length +
              ((encPair (encPair R.encState encBool) encB (p, b)).length +
                (encPair R.encState encBool p).length)) ≤ 24 * (tStepR p + 1) := by
      rcases p with ⟨⟨o, fl⟩, ans⟩
      cases o with
      | none =>
        simp only [Option.elim_none, tStepR, R, length_encPair, encBool_apply,
          List.length_cons, List.length_nil]
        omega
      | some b =>
        simp only [Option.elim_some, tStepR, R, length_encPair, encOption_some, encBool_apply,
          List.length_cons, List.length_nil]
        omega
    exact hStep_raw.mono 24 hbd hbd
  have hFinish : ComputableInO R.finish R.encState encBool
      (fun s => (R.encState s).length) (fun s => (R.encState s).length) :=
    ComputableInO.snd (encOption encB) encBool
  have hst0 (x : α) : R.stateAt oracle x 0 = some (some (f x), false) := rfl
  have hst1 (x : α) : R.stateAt oracle x 1 = some (none, oracle (f x)) := rfl
  have hst2 (x : α) : R.stateAt oracle x 2 = none := rfl
  have hHalts (x : α) : R.HaltsIn oracle x 1 := by
    refine ⟨hst2 x, fun n hn => ?_⟩
    cases n with
    | zero => exact absurd hn (by simp [hst1])
    | succ m => omega
  have hCorrect (x : α) : x ∈ A ↔ R.outputAt oracle x 1 = true := by
    simp only [AdaptiveOracleReduction.outputAt, hst1, Option.elim_some, R, oracle,
      decide_eq_true_eq, hmem x]
  let K : ℕ := max C ((1 + 8 * cflen) * cf + 8 * cflen + 30)
  refine ⟨δ, hδ0, hδ1, R, tf, (fun s => (R.encState s).length), tStepR,
    (fun s => (R.encState s).length), fun _ => 1, oracle, K,
    hInit2, hQuery, hStep, hFinish, hOracle, hHalts, hCorrect, fun x => ?_, fun x => ?_⟩
  · have hlen_fx : (encB (f x)).length ≤ cflen * (tf x + 1) := hcflen x
    have hloc_nat :
        R.localTime oracle tf (fun s => (R.encState s).length) tStepR
          (fun s => (R.encState s).length) x 1 ≤
        (1 + 8 * cflen) * tf x + (8 * cflen + 30) := by
      simp only [AdaptiveOracleReduction.localTime, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, hst0, hst1, Option.elim_some,
        AdaptiveOracleReduction.roundLocalCost, tStepR, R, length_encPair, encOption_some,
        encOption_none, encBool_apply, List.length_cons, List.length_nil]
      nlinarith
    have h1 : (R.localTime oracle tf (fun s => (R.encState s).length) tStepR
          (fun s => (R.encState s).length) x 1 : ℝ) ≤
        ((1 + 8 * cflen : ℕ) : ℝ) * (tf x : ℝ) + ((8 * cflen + 30 : ℕ) : ℝ) := by
      exact_mod_cast hloc_nat
    have h2 := htf x
    have hK_geR : (((1 + 8 * cflen) * cf + 8 * cflen + 30 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right C _
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ) := Real.rpow_nonneg (ha x) _
    push_cast at h1 hK_geR ⊢
    nlinarith
  · simp only [AdaptiveOracleReduction.queryCost, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, AdaptiveOracleReduction.queryAt, hst0, hst1, Option.bind_some,
      R, add_zero]
    have hC_le : (C : ℝ) ≤ K := by exact_mod_cast le_max_left C _
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ) := Real.rpow_nonneg (ha x) _
    nlinarith [hbf x]

/-- **Reflexivity of fine-grained Turing reductions** for superlinear baselines. -/
theorem FineGrainedTuringReducible.refl {A : Set α} {a : α → ℝ}
    (ha : ∀ x, 1 ≤ a x)
    (hread : ∃ η : ℝ, 0 < η ∧ ∃ C : ℕ, ∀ x, ((encA x).length : ℝ) ≤ C * (a x) ^ (1 - η) + C) :
    FineGrainedTuringReducible encA encA A a A a :=
  (FineGrainedManyOneReducible.refl ha hread).toTuring fun x => zero_le_one.trans (ha x)

/-- **Left complementation**: negating the final verdict reduces `Aᶜ` to `B`. -/
theorem FineGrainedTuringReducible.compl_left {A : Set α} {B : Set β} {a : α → ℝ} {b : β → ℝ}
    (hred : FineGrainedTuringReducible encA encB A a B b) :
    FineGrainedTuringReducible encA encB Aᶜ a B b := by
  intro ε hε0 hε1
  obtain ⟨δ, hδ0, hδ1, R, tInit, tQuery, tStep, tFinish, r, oracle, C,
    hInit, hQuery, hStep, hFinish, hOracle, hHalts, hCorrect, hLocal, hQCost⟩ := hred ε hε0 hε1
  let R' : AdaptiveOracleReduction encA encB :=
    { R with finish := fun s => !R.finish s }
  have hnot : ComputableInO (fun b : Bool => !b) encBool encBool
      (fun b => (encBool b).length) (fun b => (encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool) (!·)).inO_one
  have hFinish' : ComputableInO R'.finish R'.encState encBool tFinish tFinish :=
    hnot.comp_linear hFinish
  have hroundEq : R'.roundStep oracle = R.roundStep oracle := by
    funext o; cases o <;> rfl
  have hstateEq (x : α) (i : ℕ) : R'.stateAt oracle x i = R.stateAt oracle x i := by
    simp only [AdaptiveOracleReduction.stateAt, hroundEq, R']
  have hHalts' (x : α) : R'.HaltsIn oracle x (r x) := by
    simpa only [AdaptiveOracleReduction.HaltsIn, hstateEq] using hHalts x
  have hLocal' (x : α) :
      R'.localTime oracle tInit tQuery tStep tFinish x (r x) =
        R.localTime oracle tInit tQuery tStep tFinish x (r x) := by
    refine congrArg₂ (· + ·) (by simp only [hstateEq, R'])
      (Finset.sum_congr rfl fun i _ => ?_)
    simp only [AdaptiveOracleReduction.roundLocalCost, hstateEq]
    cases R.stateAt oracle x i <;> rfl
  have hQCost' (x : α) :
      R'.queryCost oracle (fun y => (b y) ^ (1 - ε)) x (r x) =
        R.queryCost oracle (fun y => (b y) ^ (1 - ε)) x (r x) := by
    simp only [AdaptiveOracleReduction.queryCost, AdaptiveOracleReduction.queryAt, hstateEq, R']
  refine ⟨δ, hδ0, hδ1, R', tInit, tQuery, tStep, tFinish, r, oracle, C,
    hInit, hQuery, hStep, hFinish', hOracle, hHalts', fun x => ?_,
    fun x => by rw [hLocal']; exact hLocal x,
    fun x => by rw [hQCost']; exact hQCost x⟩
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (R.stateAt_ne_none_of_le (hHalts x) le_rfl)
  have hst : R'.stateAt oracle x (r x) = some s := (hstateEq x (r x)).trans hs
  simp only [Set.mem_compl_iff, hCorrect x, AdaptiveOracleReduction.outputAt, hs, hst,
    Option.elim_some, R', Bool.not_eq_true', Bool.not_eq_true]

/-- **Right complementation**: inverting each oracle reply reduces `A` to `Bᶜ`. -/
theorem FineGrainedTuringReducible.compl_right {A : Set α} {B : Set β} {a : α → ℝ} {b : β → ℝ}
    (hred : FineGrainedTuringReducible encA encB A a B b) (ha : ∀ x, 0 ≤ a x) :
    FineGrainedTuringReducible encA encB A a Bᶜ b := by
  intro ε hε0 hε1
  obtain ⟨δ, hδ0, hδ1, R, tInit, tQuery, tStep, tFinish, r, oracle, C,
    hInit, hQuery, hStep, hFinish, hOracle, hHalts, hCorrect, hLocal, hQCost⟩ := hred ε hε0 hε1
  let R' : AdaptiveOracleReduction encA encB :=
    { R with
      step := fun s ans => (R.query s).elim (R.step s false) (fun _ => R.step s (!ans)) }
  let oracle' : β → Bool := fun y => !oracle y
  have hOracle' : ∀ y, y ∈ Bᶜ ↔ oracle' y = true := fun y => by
    simp [oracle', hOracle y]
  have hroundEq : R'.roundStep oracle' = R.roundStep oracle := by
    funext o
    cases o with
    | none => rfl
    | some s =>
      simp only [AdaptiveOracleReduction.roundStep, R', oracle']
      cases R.query s <;> simp
  have hstateEq (x : α) (i : ℕ) : R'.stateAt oracle' x i = R.stateAt oracle x i := by
    simp only [AdaptiveOracleReduction.stateAt, hroundEq, R']
  obtain ⟨cQlen, hcQlen⟩ := hQuery.length_le_time
  let tStep' : R'.State × Bool → ℕ := fun p =>
    (R.encState p.1).length + tQuery p.1 +
      (R.query p.1).elim (tStep (p.1, false)) (fun _ => tStep (p.1, !p.2)) + 1
  have hStep' : ComputableInO (fun p : R'.State × Bool => R'.step p.1 p.2)
      (encPair R'.encState encBool) (encOption R'.encState) tStep' tStep' := by
    have hStep_raw := ComputableInO.optionElimWithInput
      (encA := encPair R.encState encBool) (encB := encB) (encC := encOption R.encState)
      (value := fun p : R.State × Bool => R.query p.1)
      (fallback := fun p : R.State × Bool => R.step p.1 false)
      (body := fun p _ => R.step p.1 (!p.2))
      (hQuery.comp (ComputableInO.fst R.encState encBool))
      (hStep.comp ((ComputableInO.fst R.encState encBool).prod (ComputableInO.const false)))
      ((hStep.comp ((ComputableInO.fst R.encState encBool).prod
        ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
          (!·)).inO_one.comp_linear
          (ComputableInO.snd R.encState encBool)))).comp (ComputableInO.fst _ _))
    have hStep_eq :
        (fun p : R.State × Bool => (R.query p.1).elim (R.step p.1 false)
          (fun _ => R.step p.1 (!p.2))) = fun p => R'.step p.1 p.2 := rfl
    rw [hStep_eq] at hStep_raw
    have hbd (p : R'.State × Bool) :
        2 * ((encPair R.encState encBool p).length + tQuery p.1) +
          (encPair R.encState encBool p).length +
          (R.query p.1).elim
            ((encPair R.encState encBool p).length + (encPair R.encState encBool p).length +
              tStep (p.1, false))
            (fun b => (encPair (encPair R.encState encBool) encB (p, b)).length +
              ((encPair R.encState encBool p).length + (encPair R.encState encBool p).length +
                tStep (p.1, !p.2))) ≤ (20 * cQlen + 20) * (tStep' p + 1) := by
      cases hq : R.query p.1 with
      | none =>
        simp only [Option.elim_none, tStep', hq, length_encPair, encBool_apply,
          List.length_cons, List.length_nil]
        nlinarith
      | some q =>
        simp only [Option.elim_some, tStep', hq, length_encPair, encBool_apply,
          List.length_cons, List.length_nil]
        have hqlen : (encB q).length + 1 ≤ cQlen * (tQuery p.1 + 1) := by
          have := hcQlen p.1
          rw [hq, encOption_some, List.length_cons] at this
          exact this
        nlinarith
    exact hStep_raw.mono (20 * cQlen + 20) hbd hbd
  have hHalts' (x : α) : R'.HaltsIn oracle' x (r x) := by
    simpa only [AdaptiveOracleReduction.HaltsIn, hstateEq] using hHalts x
  have hCorrect' (x : α) : x ∈ A ↔ R'.outputAt oracle' x (r x) = true := by
    simpa only [AdaptiveOracleReduction.outputAt, hstateEq] using hCorrect x
  have hQCost' (x : α) :
      R'.queryCost oracle' (fun y => (b y) ^ (1 - ε)) x (r x) =
        R.queryCost oracle (fun y => (b y) ^ (1 - ε)) x (r x) := by
    simp only [AdaptiveOracleReduction.queryCost, AdaptiveOracleReduction.queryAt, hstateEq, R']
  let K : ℕ := 3 * C + 3
  refine ⟨δ, hδ0, hδ1, R', tInit, tQuery, tStep', tFinish, r, oracle', K,
    hInit, hQuery, hStep', hFinish, hOracle', hHalts', hCorrect', fun x => ?_, fun x => ?_⟩
  · have hround_le (i : ℕ) :
        R'.roundLocalCost oracle' tQuery tStep' x i ≤
          3 * R.roundLocalCost oracle tQuery tStep x i := by
      simp only [AdaptiveOracleReduction.roundLocalCost, hstateEq]
      cases R.stateAt oracle x i with
      | none => simp
      | some s =>
        simp only [R', oracle', tStep']
        cases hq : R.query s with
        | none =>
          simp only [Option.elim_none]
          omega
        | some q =>
          simp only [Option.elim_some, Bool.not_not]
          omega
    have hloc_le :
        R'.localTime oracle' tInit tQuery tStep' tFinish x (r x) ≤
          3 * R.localTime oracle tInit tQuery tStep tFinish x (r x) := by
      simp only [AdaptiveOracleReduction.localTime, hstateEq]
      have hsum : ∑ i ∈ Finset.range (r x + 1), R'.roundLocalCost oracle' tQuery tStep' x i ≤
          3 * ∑ i ∈ Finset.range (r x + 1), R.roundLocalCost oracle tQuery tStep x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hround_le i
      omega
    have h1 : (R'.localTime oracle' tInit tQuery tStep' tFinish x (r x) : ℝ) ≤
        3 * (R.localTime oracle tInit tQuery tStep tFinish x (r x) : ℝ) := by
      exact_mod_cast hloc_le
    have h2 := hLocal x
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ) := Real.rpow_nonneg (ha x) _
    dsimp only [K]
    push_cast
    nlinarith
  · rw [hQCost']
    have hC_le : (C : ℝ) ≤ K := by exact_mod_cast (show C ≤ K by dsimp only [K]; omega)
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ) := Real.rpow_nonneg (ha x) _
    nlinarith [hQCost x]

/-- **Composing a fine-grained Turing reduction with a fine-grained many-one reduction**:
if `(A, a) ≤_{T,FGR} (B, b)` and `(B, b) ≤_{m,FGR} (C, c)`, then `(A, a) ≤_{T,FGR} (C, c)`. -/
theorem FineGrainedTuringReducible.trans_manyOne {A : Set α} {B : Set β} {C : Set γ}
    {a : α → ℝ} {b : β → ℝ} {c : γ → ℝ}
    (hAB : FineGrainedTuringReducible encA encB A a B b)
    (hBC : FineGrainedManyOneReducible encB encC B b C c)
    (ha : ∀ x, 0 ≤ a x) :
    FineGrainedTuringReducible encA encC A a C c := by
  classical
  intro ε hε0 hε1
  obtain ⟨δ₁, hδ₁0, hδ₁1, f, K₂, hfmem, hf, hcf⟩ := hBC ε hε0 hε1
  obtain ⟨δ₂, hδ₂0, hδ₂1, R, tInit, tQuery, tStep, tFinish, r, oracleB, K₁,
    hInit, hQuery, hStep, hFinish, hOracleB, hHalts, hCorrect, hLocal, hQCost⟩ := hAB δ₁ hδ₁0 hδ₁1
  obtain ⟨tf, cf, hfO, htf⟩ := hf.exists_computableInO
  obtain ⟨cQlen, hcQlen⟩ := hQuery.length_le_time
  let R' : AdaptiveOracleReduction encA encC :=
    { State := R.State
      encState := R.encState
      init := R.init
      query := fun s => (R.query s).map f
      step := R.step
      finish := R.finish }
  let oracleC : γ → Bool := fun z => decide (z ∈ C)
  have hOracleC : ∀ z, z ∈ C ↔ oracleC z = true := fun z => by simp [oracleC]
  have horacle_comp (y : β) : oracleC (f y) = oracleB y :=
    Bool.eq_iff_iff.mpr ((hOracleC (f y)).symm.trans ((hfmem y).symm.trans (hOracleB y)))
  have hroundEq : R'.roundStep oracleC = R.roundStep oracleB := by
    funext o
    cases o with
    | none => rfl
    | some s =>
      simp only [AdaptiveOracleReduction.roundStep, R']
      cases hq : R.query s with
      | none => rfl
      | some q => simp [horacle_comp q]
  have hstateEq (x : α) (i : ℕ) : R'.stateAt oracleC x i = R.stateAt oracleB x i := by
    simp only [AdaptiveOracleReduction.stateAt, hroundEq, R']
  let tQuery' : R'.State → ℕ := fun s =>
    (R.encState s).length + tQuery s + (R.query s).elim 0 tf + 1
  have hQuery' : ComputableInO R'.query R'.encState (encOption encC) tQuery' tQuery' := by
    have hQuery'_raw := ComputableInO.optionElimWithInput
      (encA := R.encState) (encB := encB) (encC := encOption encC)
      (value := R.query)
      (fallback := fun _ => (none : Option γ))
      (body := fun _ q => some (f q))
      hQuery
      (ComputableInO.const none)
      ((ComputableInDegree.optionSome (enc₁ := encC)).inO_one.comp_linear
        (hfO.comp (ComputableInO.snd R.encState encB)))
    have hQuery'_eq :
        (fun s : R.State => (R.query s).elim none (fun q => some (f q))) = R'.query := by
      funext s; simp only [R']; cases R.query s <;> rfl
    rw [hQuery'_eq] at hQuery'_raw
    have hbd (s : R'.State) :
        2 * tQuery s + (R.encState s).length +
          (R.query s).elim (R.encState s).length (fun q =>
            (encPair R.encState encB (s, q)).length + tf q) ≤ (cQlen + 4) * (tQuery' s + 1) := by
      cases hq : R.query s with
      | none =>
        simp only [Option.elim_none, tQuery', hq]
        nlinarith
      | some q =>
        simp only [Option.elim_some, tQuery', hq, length_encPair]
        have hqlen : (encB q).length + 1 ≤ cQlen * (tQuery s + 1) := by
          have := hcQlen s
          rw [hq, encOption_some, List.length_cons] at this
          exact this
        nlinarith
    exact hQuery'_raw.mono (cQlen + 4) hbd hbd
  have hHalts' (x : α) : R'.HaltsIn oracleC x (r x) := by
    simpa only [AdaptiveOracleReduction.HaltsIn, hstateEq] using hHalts x
  have hCorrect' (x : α) : x ∈ A ↔ R'.outputAt oracleC x (r x) = true := by
    simpa only [AdaptiveOracleReduction.outputAt, hstateEq] using hCorrect x
  let K : ℕ := (2 * cf + 2 * K₂ + 6) * K₁ + (2 * cf + 2 * K₂ + 6)
  refine ⟨δ₂, hδ₂0, hδ₂1, R', tInit, tQuery', tStep, tFinish, r, oracleC, K,
    hInit, hQuery', hStep, hFinish, hOracleC, hHalts', hCorrect', fun x => ?_, fun x => ?_⟩
  · have hcard_le := R.haltsIn_succ_le_localTime oracleB tInit tQuery tStep tFinish (hHalts x)
    have hround_le (i : ℕ) :
        R'.roundLocalCost oracleC tQuery' tStep x i ≤
          2 * R.roundLocalCost oracleB tQuery tStep x i +
            match R.queryAt oracleB x i with | none => 0 | some q => tf q := by
      simp only [AdaptiveOracleReduction.roundLocalCost, AdaptiveOracleReduction.queryAt, hstateEq]
      cases R.stateAt oracleB x i with
      | none => simp
      | some s =>
        simp only [Option.bind_some, R', tQuery']
        cases hq : R.query s with
        | none =>
          simp only [Option.map_none, Option.elim_none]
          omega
        | some q =>
          simp only [Option.map_some, Option.elim_some, horacle_comp q]
          omega
    have hloc_nat :
        R'.localTime oracleC tInit tQuery' tStep tFinish x (r x) ≤
          2 * R.localTime oracleB tInit tQuery tStep tFinish x (r x) +
            ∑ i ∈ Finset.range (r x + 1),
              match R.queryAt oracleB x i with | none => 0 | some q => tf q := by
      simp only [AdaptiveOracleReduction.localTime, hstateEq]
      have hsum : ∑ i ∈ Finset.range (r x + 1), R'.roundLocalCost oracleC tQuery' tStep x i ≤
          2 * (∑ i ∈ Finset.range (r x + 1), R.roundLocalCost oracleB tQuery tStep x i) +
          ∑ i ∈ Finset.range (r x + 1),
            match R.queryAt oracleB x i with | none => 0 | some q => tf q := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hround_le i
      omega
    have htf_sum :
        ((∑ i ∈ Finset.range (r x + 1),
            match R.queryAt oracleB x i with | none => 0 | some q => tf q : ℕ) : ℝ) ≤
          cf * R.queryCost oracleB (fun y => (b y) ^ (1 - δ₁)) x (r x) +
            cf * ((r x + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, AdaptiveOracleReduction.queryCost, Finset.mul_sum]
      have hconst : (cf : ℝ) * ((r x + 1 : ℕ) : ℝ) = ∑ _i ∈ Finset.range (r x + 1), (cf : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      cases R.queryAt oracleB x i with
      | none => simp only [Nat.cast_zero, mul_zero, zero_add]; exact Nat.cast_nonneg cf
      | some q => exact htf q
    have h1 : (R'.localTime oracleC tInit tQuery' tStep tFinish x (r x) : ℝ) ≤
        2 * (R.localTime oracleB tInit tQuery tStep tFinish x (r x) : ℝ) +
        ((∑ i ∈ Finset.range (r x + 1),
          match R.queryAt oracleB x i with | none => 0 | some q => tf q : ℕ) : ℝ) := by
      exact_mod_cast hloc_nat
    have hcardR : ((r x + 1 : ℕ) : ℝ) ≤
        (R.localTime oracleB tInit tQuery tStep tFinish x (r x) : ℝ) := by exact_mod_cast hcard_le
    have hLoc := hLocal x
    have hQC := hQCost x
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ₂) := Real.rpow_nonneg (ha x) _
    dsimp only [K]
    push_cast at h1 htf_sum hcardR ⊢
    nlinarith [mul_le_mul_of_nonneg_left hcardR (Nat.cast_nonneg cf),
      mul_le_mul_of_nonneg_left hLoc (by positivity : (0 : ℝ) ≤ (cf : ℝ) + 2),
      mul_le_mul_of_nonneg_left hQC (Nat.cast_nonneg cf)]
  · have hcard_le := R.haltsIn_succ_le_localTime oracleB tInit tQuery tStep tFinish (hHalts x)
    have hq_step :
        R'.queryCost oracleC (fun z => (c z) ^ (1 - ε)) x (r x) ≤
          K₂ * R.queryCost oracleB (fun y => (b y) ^ (1 - δ₁)) x (r x) +
            K₂ * ((r x + 1 : ℕ) : ℝ) := by
      simp only [AdaptiveOracleReduction.queryCost, AdaptiveOracleReduction.queryAt, hstateEq,
        Finset.mul_sum]
      have hconst : (K₂ : ℝ) * ((r x + 1 : ℕ) : ℝ) = ∑ _i ∈ Finset.range (r x + 1), (K₂ : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      cases R.stateAt oracleB x i with
      | none => simp only [Option.bind_none, mul_zero, zero_add]; exact Nat.cast_nonneg K₂
      | some s =>
        simp only [Option.bind_some, R']
        cases hq : R.query s with
        | none => simp only [Option.map_none, mul_zero, zero_add]; exact Nat.cast_nonneg K₂
        | some q => simp only [Option.map_some]; exact hcf q
    have hcardR : ((r x + 1 : ℕ) : ℝ) ≤
        (R.localTime oracleB tInit tQuery tStep tFinish x (r x) : ℝ) := by exact_mod_cast hcard_le
    have hLoc := hLocal x
    have hQC := hQCost x
    have ha_nn : (0 : ℝ) ≤ (a x) ^ (1 - δ₂) := Real.rpow_nonneg (ha x) _
    dsimp only [K]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hcardR (Nat.cast_nonneg K₂),
      mul_le_mul_of_nonneg_left hLoc (Nat.cast_nonneg K₂),
      mul_le_mul_of_nonneg_left hQC (Nat.cast_nonneg K₂)]

end FineGrainedReductions

end Cslib.Complexity
