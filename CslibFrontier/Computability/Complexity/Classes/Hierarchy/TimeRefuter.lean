module

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic

/-!
# Linear-Time Uniform Refuters for the Clocked Time-Hierarchy Diagonal

A uniform refuter for a time-hierarchy separation constructs, given a machine description `code`
and unary input length `1^n`, an explicit length-`n` counterexample string on which the described
machine disagrees with the clocked diagonal `Cslib.Complexity.timeDiagonal J`.

This module defines the padded-description refuter `timeRefuter`, proves it is computable on a
multi-tape Turing machine in linear time and space `O(n)` for every fixed machine description, and
proves that it unconditionally refutes every finite-state binary `MultiTapeTM` halting within clock
`J n` at all lengths `n ≥ 2 * |code| + 1 + 2 ^ |code|`.

## Main definitions

* `CslibFrontier.Complexity.timeRefuter`: padded machine description of target length `n`.

## Main results

* `CslibFrontier.Complexity.timeRefuter_length`: exact length `n` above the framing threshold.
* `CslibFrontier.Complexity.timeRefuter_shortDesc`: the padded description satisfies `shortDesc`.
* `CslibFrontier.Complexity.computableInO_timeRefuter_fixed`: linear-time and linear-space
  `MultiTapeTM` computability from unary `1^n`.
* `CslibFrontier.Complexity.timeRefuter_refutes_timeDiagonal`: the clocked diagonal negates the
  output of any `J n`-step halting machine on its padded description.
* `CslibFrontier.Complexity.timeRefuter_refutes_decider`: explicit length-`n` refutation for any
  `MultiTapeTM` decider running within time `J n`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Padded machine description of target length `n`: `frame code` followed by `n - (2 * |code| + 1)`
zero bits. -/
def timeRefuter (code : List Bool) (n : ℕ) : List Bool :=
  frame code ++ List.replicate (n - (2 * code.length + 1)) false

theorem timeRefuter_length {code : List Bool} {n : ℕ} (hn : 2 * code.length + 1 ≤ n) :
    (timeRefuter code n).length = n := by
  unfold timeRefuter
  simp only [List.length_append, length_frame, List.length_replicate]
  omega

theorem timeRefuter_shortDesc {code : List Bool} {n : ℕ}
    (hn : 2 * code.length + 1 + 2 ^ code.length ≤ n) :
    Diagonal.shortDesc (timeRefuter code n) = true := by
  have hbase : 2 * code.length + 1 ≤ n := (Nat.le_add_right _ _).trans hn
  have hpow : 2 ^ code.length ≤ n := (Nat.le_add_left _ _).trans hn
  unfold Diagonal.shortDesc timeRefuter
  rw [unframe_frame_append, List.length_append, length_frame, List.length_replicate]
  exact decide_eq_true (by omega)

/-- One-state transducer converting unary `1^k` to `0^k` in linear time and zero workspace. -/
private def zeroPadT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_zeroPadT (k : ℕ) :
    zeroPadT.run () (List.replicate k true) = List.replicate k false := by
  induction k with
  | zero => simp [zeroPadT]
  | succ m ih =>
    rw [List.replicate_succ, Transducer.run_cons, List.replicate_succ]
    simpa [zeroPadT] using ih

private theorem computableInO_replicate_false :
    ComputableInO (fun k : ℕ => List.replicate k false) encUnary encBits
      (fun k => k) (fun k => k) := by
  have hT : ComputableTidilyInTimeAndSpace (fun k : ℕ => List.replicate k false) encUnary encBits
      (fun k => 4 * (encUnary k).length + 8) (fun _ => 0) :=
    zeroPadT.computableTidilyInTimeAndSpace fun k => by
      rw [encUnary_apply, run_zeroPadT]
      rfl
  exact .of_bounds hT.computableInTimeAndSpace 12
    (fun k => by simp only [encUnary_apply, List.length_replicate]; omega)
    (fun _ => Nat.zero_le _)
    (fun k => by simp only [encBits_apply, List.length_replicate]; omega)

/-- For any fixed machine description `code`, `n ↦ timeRefuter code n` is computable on a
multi-tape Turing machine from unary `1^n` in linear time and space `O(n)`. -/
theorem computableInO_timeRefuter_fixed (code : List Bool) :
    ComputableInO (timeRefuter code) encUnary encBits (fun n => n) (fun n => n) := by
  let L := 2 * code.length + 1
  have hsub : ComputableInO (fun n : ℕ => n - L) encUnary encUnary (fun n => n) (fun n => n) := by
    induction L with
    | zero => simpa using (ComputableInO.id' (encMid := encUnary))
    | succ k ih =>
      have hpred := (ComputableInO.unaryPred'.comp ih).of_enc_eq
        (g := fun n : ℕ => n - (k + 1)) (fun n => by
          dsimp only [Function.comp_apply]
          congr 1)
      exact hpred.mono 2 (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
        (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
  have hpad : ComputableInO (fun n : ℕ => List.replicate (n - L) false) encUnary encBits
      (fun n => n) (fun n => n) :=
    (computableInO_replicate_false.comp hsub).mono 2
      (fun n => by omega) (fun n => by omega)
  have hpref : ComputableInO (fun _ : ℕ => frame code) encUnary encBits
      (fun n => n) (fun n => n) :=
    (ComputableInO.const (encIn := encUnary) (encMid := encBits) (frame code)).mono
      (2 * code.length + 2)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; nlinarith)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; nlinarith)
  exact (hpref.append hpad fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)

/-- On its padded description of length `n ≥ 2 * |code| + 1 + 2 ^ |code|`, the clocked diagonal
`timeDiagonal J` negates the output of any finite-state binary machine halting within `J n`
steps. -/
theorem timeRefuter_refutes_timeDiagonal {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (J : ℕ → ℕ) {n : ℕ} {b : Bool}
    (hn : 2 * (eDesc (desc eS eBit tm)).length + 1 + 2 ^ (eDesc (desc eS eBit tm)).length ≤ n)
    (hhalt : (tm.runFrom (tm.initCfg (timeRefuter (eDesc (desc eS eBit tm)) n)) (J n)).Halted)
    (hout : (tm.runFrom (tm.initCfg (timeRefuter (eDesc (desc eS eBit tm)) n)) (J n)).output =
      [b]) :
    timeDiagonal J (timeRefuter (eDesc (desc eS eBit tm)) n) = !b := by
  set code := eDesc (desc eS eBit tm)
  have hlen : (timeRefuter code n).length = n :=
    timeRefuter_length ((Nat.le_add_right _ _).trans hn)
  have hshort : Diagonal.shortDesc (timeRefuter code n) = true :=
    timeRefuter_shortDesc hn
  rw [timeDiagonal]
  simp only [hshort, ↓reduceIte]
  have hJ : J n = J (frame code ++ List.replicate (n - (2 * code.length + 1)) false).length := by
    rw [← timeRefuter, hlen]
  unfold timeRefuter at hhalt hout ⊢
  rw [hJ] at hhalt hout
  exact clockedDiagonal_desc eS tm (List.replicate (n - (2 * code.length + 1)) false) J hhalt hout

/-- Explicit length-`n` refutation for any `MultiTapeTM` computing a Boolean function `f` within
time `t x ≤ J n`. -/
theorem timeRefuter_refutes_decider {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {f : List Bool → Bool} {t s : List Bool → ℕ}
    (htm : ∀ x, tm.ComputesInTimeAndSpace x [f x] (t x) (s x))
    (J : ℕ → ℕ) {n : ℕ}
    (hn : 2 * (eDesc (desc eS eBit tm)).length + 1 + 2 ^ (eDesc (desc eS eBit tm)).length ≤ n)
    (htime : t (timeRefuter (eDesc (desc eS eBit tm)) n) ≤ J n) :
    f (timeRefuter (eDesc (desc eS eBit tm)) n) ≠
      timeDiagonal J (timeRefuter (eDesc (desc eS eBit tm)) n) := by
  set x := timeRefuter (eDesc (desc eS eBit tm)) n
  obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le htime
  have hdiag := timeRefuter_refutes_timeDiagonal eS tm J hn hhalt hout
  rw [hdiag]
  cases f x <;> decide

end CslibFrontier.Complexity
