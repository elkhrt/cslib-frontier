/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.SharpP.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhileLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Checker
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.OptionMatch

/-!
# Native `TotP` and Its Pruned Binary Tree Characterization

This module defines `TotP` natively on polynomial-time nonblocking nondeterministic Turing machines
(`Turing.MultiTapeCTM`), defines the pruned-binary-tree predicate class `TotPTree` (and its
relativized counterpart `TotPWithOracle`), and proves the exact
bidirectional equivalence `TotP enc = TotPTree enc`.

## Main definitions

* `CslibFrontier.Complexity.TotP`: functions `f(x) = Total_M(x) - 1` for a polynomial-time
  nonblocking `MultiTapeCTM`.
* `CslibFrontier.Complexity.IsPrunedTree`: prefix-closed non-empty binary tree of depth
  `p(|enc a|)`.
* `CslibFrontier.Complexity.TotPTree`, `CslibFrontier.Complexity.TotPWithOracle`: pruned-tree
  `TotP` and its language-oracle relativization.

## Main results

* `CslibFrontier.Complexity.TotP_eq_TotPTree`: native `TotP` coincides with pruned binary trees.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeCTM

variable {α β : Type}

/-! ### Native `TotP` and pruned binary trees -/

/-- **`TotP`**: functions `f(a) = Total_M(enc a) - 1`, where `M` is a fixed finite-control
nonblocking `MultiTapeCTM` halting on all branches within a polynomial clock. -/
@[expose] def TotP (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) ∧
        (machine.branches (clock.eval (enc a).length)
          (Cfg.init machine.initial (enc a))).card - 1 = f a }

/-- `T : α × List Bool → Bool` defines a prefix-closed, non-empty pruned binary tree of depth
`p(|enc a|)`: the root `[]` is live, every live internal node has at least one live child, and
dead subtrees stay dead. -/
@[expose] def IsPrunedTree (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (T : α × List Bool → Bool) : Prop :=
  ∀ a, T (a, []) = true ∧
    ∀ u : List Bool, u.length < p.eval (enc a).length →
      (T (a, u) = true → T (a, u ++ [false]) = true ∨ T (a, u ++ [true]) = true) ∧
      (T (a, u) = false → T (a, u ++ [false]) = false ∧ T (a, u ++ [true]) = false)

/-- Predicate-based (pruned binary tree) characterization of `TotP`. -/
@[expose] def TotPTree (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ∃ (p : Polynomial ℕ) (T : α × List Bool → Bool),
      ComputableInPolyTime T (encPair enc encBits) encBool ∧
      IsPrunedTree enc p T ∧
      ∀ a, acceptCount T a (p.eval (enc a).length) - 1 = f a }

/-- `TotP^A`: pruned binary trees decided in polynomial time relative to a language oracle `A`. -/
@[expose] def TotPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ∃ (p : Polynomial ℕ) (T : α × List Bool → Bool),
      ComputableInPolyTimeWithOracle A T (encPair enc encBits) encBool ∧
      IsPrunedTree enc p T ∧
      ∀ a, acceptCount T a (p.eval (enc a).length) - 1 = f a }

/-! ### Helper: raw Boolean extension of polynomial-time predicates -/

/-- Any polynomial-time Boolean predicate on `encA` extends to a polynomial-time Boolean predicate
on all raw bit strings. -/
theorem exists_raw_bool_extension {f : α → Bool} {encA : α ↪ List Bool}
    (hf : ComputableInPolyTime f encA encBool) :
    ∃ g : List Bool → Bool, ComputableInPolyTime g encBits encBool ∧ ∀ a, g (encA a) = f a := by
  obtain ⟨g, hg, hga⟩ := (hf.computableInPolyTimeWithOracle ∅).exists_bool_extension
  exact ⟨g, hg.computableInPolyTime empty_mem_P, hga⟩

/-! ### Direction 1: `TotP enc ⊆ TotPTree enc` -/

private theorem binaryValue_append_singleton (xs : List Bool) (b : Bool) :
    BitString.binaryValue (xs ++ [b]) = 2 * BitString.binaryValue xs + b.toNat := by
  simp [BitString.binaryValue, List.foldl_append]

private theorem binaryValue_append_replicate_false (xs : List Bool) (m : ℕ) :
    BitString.binaryValue (xs ++ List.replicate m false) = BitString.binaryValue xs * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, binaryValue_append_singleton, ih]
    simp [Nat.pow_succ]
    ring

private theorem binaryValue_pos_of_any (xs : List Bool) (h : xs.any (fun b => b) = true) :
    0 < BitString.binaryValue xs := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton xs b ih =>
    rw [binaryValue_append_singleton]
    rw [List.any_append, Bool.or_eq_true] at h
    rcases h with hxs | hb
    · have := ih hxs; omega
    · simp only [List.any_cons, List.any_nil, Bool.or_false] at hb
      subst hb; simp

private theorem binaryValue_eq_zero_of_not_any (xs : List Bool)
    (h : xs.any (fun b => b) = false) : BitString.binaryValue xs = 0 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [binaryValue_append_singleton]
    rw [List.any_append, Bool.or_eq_false_iff] at h
    simp only [List.any_cons, List.any_nil, Bool.or_false] at h
    rw [ih h.1, h.2]; rfl

private theorem iterate_binaryStep_append {k : ℕ} {State : Type}
    (machine : MultiTapeCTM k Bool State) (width n : ℕ) (u v : List Bool)
    (cur : Option (Checker.Storage k State)) (hn : n * width ≤ u.length) :
    (Checker.binaryStep machine width)^[n] (u ++ v, cur) =
      (((Checker.binaryStep machine width)^[n] (u, cur)).1 ++ v,
        ((Checker.binaryStep machine width)^[n] (u, cur)).2) := by
  induction n generalizing u cur with
  | zero => rfl
  | succ n ih =>
    have hw : width ≤ u.length := by
      have : width ≤ (n + 1) * width := by rw [Nat.succ_mul]; omega
      omega
    have hdrop : n * width ≤ (u.drop width).length := by
      rw [List.length_drop, Nat.succ_mul] at *; omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : Checker.binaryStep machine width (u ++ v, cur) =
        ((Checker.binaryStep machine width (u, cur)).1 ++ v,
          (Checker.binaryStep machine width (u, cur)).2) := by
      unfold Checker.binaryStep
      simp only [List.drop_append_of_le_length hw, List.take_append_of_le_length hw]
    rw [hstep]
    exact ih (u.drop width) (Checker.binaryStep machine width (u, cur)).2 hdrop

private theorem iterate_binaryStep_fst_eq_drop {k : ℕ} {State : Type}
    (machine : MultiTapeCTM k Bool State) (width n : ℕ) (u : List Bool)
    (cur : Option (Checker.Storage k State)) :
    ((Checker.binaryStep machine width)^[n] (u, cur)).1 = u.drop (n * width) := by
  induction n generalizing u cur with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change ((Checker.binaryStep machine width)^[n] (u.drop width, _)).1 = _
    rw [ih, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- Prefix-extendability predicate for a nonblocking `MultiTapeCTM` with block width `width`. -/
private def ctmPrefixPred {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (width : ℕ) (p : List Bool × List Bool) : Bool :=
  let rt := Checker.runBinary machine width p
  match rt.2 with
  | none => false
  | some cfg =>
    match cfg.tapes.state with
    | none => !(rt.1.any fun b => b)
    | some state =>
      let deg := (Checker.localActions machine
        (state, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols)).length
      decide (BitString.binaryValue (rt.1 ++ List.replicate (width - rt.1.length) false) < deg)

private theorem computableInPolyTime_ctmPrefixPred {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapeCTM k Bool State) (width : ℕ) :
    ComputableInPolyTime (ctmPrefixPred machine width) (encPair encBits encBits) encBool := by
  classical
  have hcheck : ComputableInPolyTime
      (fun rt : Checker.Runtime k State =>
        match rt.2 with
        | none => false
        | some cfg =>
          match cfg.tapes.state with
          | none => !(rt.1.any fun b => b)
          | some state =>
            let deg := (Checker.localActions machine
              (state, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols)).length
            decide (BitString.binaryValue
              (rt.1 ++ List.replicate (width - rt.1.length) false) < deg))
      Checker.encRuntime encBool := by
    let encIn := Checker.encRuntime (k := k) (State := State)
    have hopt : ComputableInPolyTime
        (fun rt : Checker.Runtime k State => rt.2) encIn (encOption encFiniteConfig) :=
      ComputableInPolyTime.snd _ _
    let encS := encPair encIn (encFiniteConfig (k := k) (State := State) (Oracle := Empty))
    let body : Option State → Checker.Runtime k State × Checker.Storage k State → Bool
      | none, q => !(q.1.1.any fun b => b)
      | some state, q =>
        let deg := (Checker.localActions machine
          (state, q.2.tapes.inputSymbol, q.2.tapes.workTapeSymbols)).length
        decide (BitString.binaryValue
          (q.1.1 ++ List.replicate (width - q.1.1.length) false) < deg)
    have hinner : ComputableInPolyTime (fun q : Checker.Runtime k State × Checker.Storage k State =>
        body q.2.tapes.state q) encS encBool := by
      have hst : ComputableInPolyTime
          (fun q : Checker.Runtime k State × Checker.Storage k State => q.2.tapes.state)
          encS (encFinite (Option State)) :=
        ComputableInPolyTime.finiteCfg_state.comp
          (ComputableInPolyTime.finiteConfig_tapes.comp (ComputableInPolyTime.snd _ _))
      have hrem : ComputableInPolyTime
          (fun q : Checker.Runtime k State × Checker.Storage k State => q.1.1) encS encBits :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      refine ComputableInPolyTime.finite_cases (branch := body) hst fun state => ?_
      cases state with
      | none =>
        exact ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsAnyWithInput hrem (ComputableInPolyTime.snd _ _))
      | some state =>
        have hview : ComputableInPolyTime
            (fun q : Checker.Runtime k State × Checker.Storage k State =>
              (state, q.2.tapes.inputSymbol, q.2.tapes.workTapeSymbols)) encS
            (encPair (encFinite State)
              (encPair (encFinEnum (Option Bool)) (encFinEnum (Fin k → Option Bool)))) := by
          fun_prop
        have hdeg : ComputableInPolyTime
            (fun q : Checker.Runtime k State × Checker.Storage k State =>
              (Checker.localActions machine
                (state, q.2.tapes.inputSymbol, q.2.tapes.workTapeSymbols)).length)
            encS encNat :=
          ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.of_finite (encOut := encUnary) fun v =>
              (Checker.localActions machine v).length).comp hview)
        have hpad : ComputableInPolyTime
            (fun q : Checker.Runtime k State × Checker.Storage k State =>
              q.1.1 ++ List.replicate (width - q.1.1.length) false) encS encBits := by fun_prop
        exact ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.bitsBinaryValue.comp hpad) hdeg
    have hmap := ComputableInPolyTime.optionElimWithInput
      (body := fun rt cfg => body cfg.tapes.state (rt, cfg)) hopt (.const false) hinner
    convert hmap using 1
    funext rt
    cases rt.2 with
    | none => rfl
    | some cfg => cases hst : cfg.tapes.state <;> simp [body, hst]
  exact hcheck.comp (Checker.computableInPolyTime_runBinary machine width)

private theorem runBinary_snoc_cases {k : ℕ} {State : Type}
    (machine : MultiTapeCTM k Bool State) {width : ℕ} (hwidth : 0 < width)
    (x u : List Bool) (b : Bool) :
    let rt := Checker.runBinary machine width (x, u)
    (rt.1.length + 1 < width ∧
      Checker.runBinary machine width (x, u ++ [b]) = (rt.1 ++ [b], rt.2)) ∨
    (rt.1.length + 1 = width ∧
      Checker.runBinary machine width (x, u ++ [b]) =
        ([], rt.2.bind fun cfg => Checker.indexStep machine cfg
          (BitString.boundedBinaryValue (2 ^ width) (rt.1 ++ [b])))) := by
  dsimp only
  set q := u.length / width
  set rem := u.length % width
  have hrem_lt : rem < width := Nat.mod_lt u.length hwidth
  have hdiv_eq : width * q + rem = u.length := Nat.div_add_mod u.length width
  have hqmul : q * width = width * q := Nat.mul_comm q width
  have hfst : (Checker.runBinary machine width (x, u)).1 = u.drop (q * width) :=
    iterate_binaryStep_fst_eq_drop machine width q u _
  have hrem_len : (Checker.runBinary machine width (x, u)).1.length = rem := by
    rw [hfst, List.length_drop, hqmul]; omega
  by_cases hlt : rem + 1 < width
  · left
    refine ⟨by omega, ?_⟩
    have hq' : (u ++ [b]).length / width = q := by
      rw [List.length_append, List.length_singleton]
      have h1 : u.length + 1 = width * q + (rem + 1) := by omega
      rw [h1, Nat.mul_add_div hwidth, Nat.div_eq_of_lt hlt, Nat.add_zero]
    unfold Checker.runBinary Checker.initial
    rw [hq']
    simpa only [Checker.runBinary, Checker.initial] using
      iterate_binaryStep_append machine width q u [b]
        (some (MultiTapeMachine.FiniteConfig.init machine.initial x)) (by omega)
  · right
    have hrem_eq : rem + 1 = width := by omega
    refine ⟨by omega, ?_⟩
    have hq' : (u ++ [b]).length / width = q + 1 := by
      rw [List.length_append, List.length_singleton]
      have h1 : u.length + 1 = width * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, Nat.mul_div_cancel_left _ hwidth]
    have hrun_eq : (Checker.binaryStep machine width)^[q]
        (u, some (MultiTapeMachine.FiniteConfig.init machine.initial x)) =
        Checker.runBinary machine width (x, u) := rfl
    have happ := iterate_binaryStep_append machine width q u [b]
      (some (MultiTapeMachine.FiniteConfig.init machine.initial x)) (by omega)
    rw [hrun_eq] at happ
    have hlen_rb : ((Checker.runBinary machine width (x, u)).1 ++ [b]).length = width := by
      simp [hrem_len, hrem_eq]
    calc Checker.runBinary machine width (x, u ++ [b])
        = (Checker.binaryStep machine width)^[q + 1]
            (u ++ [b], some (MultiTapeMachine.FiniteConfig.init machine.initial x)) := by
          unfold Checker.runBinary Checker.initial; rw [hq']
      _ = Checker.binaryStep machine width
            ((Checker.runBinary machine width (x, u)).1 ++ [b],
              (Checker.runBinary machine width (x, u)).2) := by
          rw [Function.iterate_succ_apply', happ]
      _ = ([], (Checker.runBinary machine width (x, u)).2.bind fun cfg =>
            Checker.indexStep machine cfg
              (BitString.boundedBinaryValue (2 ^ width)
                ((Checker.runBinary machine width (x, u)).1 ++ [b]))) := by
          unfold Checker.binaryStep
          rw [List.drop_eq_nil_of_le hlen_rb.le, List.take_of_length_le hlen_rb.le]
          rfl

/-- Every native `TotP` function is realized by a polynomial-time pruned binary tree. -/
theorem TotP_subset_TotPTree (enc : α ↪ List Bool) : TotP enc ⊆ TotPTree enc := by
  rintro f ⟨k, State, hfin, machine, clock, hnon, hmach⟩
  let _ := hfin
  obtain ⟨width, hwidth, hcodes⟩ := machine.exists_branchWidth
  refine ⟨clock * Polynomial.C width, fun p => ctmPrefixPred machine width (enc p.1, p.2),
    (computableInPolyTime_ctmPrefixPred machine width).comp (by fun_prop), ?_, ?_⟩
  · -- Prove `IsPrunedTree`
    intro a
    refine ⟨?_, ?_⟩
    · -- Root `[]` is live
      have h0 : Checker.runBinary machine width (enc a, []) =
          ([], some (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))) := by
        simp [Checker.runBinary, Checker.initial]
      simp only [ctmPrefixPred, h0]
      have hdeg : 0 < (Checker.localActions machine
          (machine.initial, (MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Empty)
            machine.initial (enc a)).tapes.inputSymbol,
            (MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Empty)
              machine.initial (enc a)).tapes.workTapeSymbols)).length := by
        simp only [Checker.localActions, List.length_map, List.length_pos_iff]
        exact hnon _ _ _
      have hbv : BitString.binaryValue
          ([] ++ List.replicate (width - ([] : List Bool).length) false) = 0 :=
        binaryValue_eq_zero_of_not_any _ (by simp)
      change decide (_ < _) = true
      rw [hbv, decide_eq_true_eq]
      exact hdeg
    · -- Prefix-closure and non-empty children
      intro u _
      have hstep_b (b : Bool) := runBinary_snoc_cases machine hwidth (enc a) u b
      constructor
      · -- If live, then `u ++ [false]` is live
        intro hlive
        left
        dsimp only at hlive ⊢
        rcases hstep_b false with ⟨hlt, hrun'⟩ | ⟨heq, hrun'⟩
        · unfold ctmPrefixPred at hlive ⊢
          rw [hrun']
          dsimp only at hlive ⊢
          cases hrt2 : (Checker.runBinary machine width (enc a, u)).2 with
          | none => simp [hrt2] at hlive
          | some cfg =>
            simp only [hrt2] at hlive ⊢
            cases hst : cfg.tapes.state with
            | none =>
              simp only [hst, Bool.not_eq_true'] at hlive ⊢
              simp [hlive]
            | some state =>
              simp only [hst, decide_eq_true_eq] at hlive ⊢
              have heq_list :
                  (Checker.runBinary machine width (enc a, u)).1 ++ [false] ++
                    List.replicate (width - ((Checker.runBinary machine width (enc a, u)).1 ++
                      [false]).length) false =
                  (Checker.runBinary machine width (enc a, u)).1 ++
                    List.replicate (width -
                      (Checker.runBinary machine width (enc a, u)).1.length) false := by
                rw [List.append_assoc, List.length_append, List.length_singleton]
                congr 1
                have hexp : width - (Checker.runBinary machine width (enc a, u)).1.length =
                    (width - ((Checker.runBinary machine width (enc a, u)).1.length + 1)) + 1 := by
                  omega
                rw [hexp, List.replicate_succ]
                rfl
              rwa [heq_list]
        · unfold ctmPrefixPred at hlive ⊢
          rw [hrun']
          dsimp only at hlive ⊢
          cases hrt2 : (Checker.runBinary machine width (enc a, u)).2 with
          | none => simp [hrt2] at hlive
          | some cfg =>
            simp only [hrt2, Option.bind_some] at hlive ⊢
            have hrb_len :
                ((Checker.runBinary machine width (enc a, u)).1 ++ [false]).length = width := by
              simp [heq]
            have hcap : BitString.boundedBinaryValue (2 ^ width)
                ((Checker.runBinary machine width (enc a, u)).1 ++ [false]) =
                BitString.binaryValue
                  ((Checker.runBinary machine width (enc a, u)).1 ++ [false]) := by
              rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right]
              exact (hrb_len ▸ BitString.binaryValue_lt_two_pow _).le
            cases hst : cfg.tapes.state with
            | none =>
              simp only [hst, Bool.not_eq_true'] at hlive
              have hbv0 : BitString.binaryValue
                  ((Checker.runBinary machine width (enc a, u)).1 ++ [false]) = 0 :=
                binaryValue_eq_zero_of_not_any _ (by simp [hlive])
              have hidx : Checker.indexStep machine cfg
                  (BitString.boundedBinaryValue (2 ^ width)
                    ((Checker.runBinary machine width (enc a, u)).1 ++ [false])) = some cfg := by
                simp [Checker.indexStep, hst, hcap, hbv0]
              simp [hidx, hst]
            | some state =>
              simp only [hst, decide_eq_true_eq] at hlive
              have hrep1 : width - (Checker.runBinary machine width (enc a, u)).1.length = 1 := by
                omega
              rw [hrep1, List.replicate_one] at hlive
              have hlt_deg : BitString.binaryValue
                  ((Checker.runBinary machine width (enc a, u)).1 ++ [false]) <
                  (Checker.localActions machine
                    (state, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols)).length := hlive
              have hsome : ∃ next, Checker.indexStep machine cfg
                  (BitString.boundedBinaryValue (2 ^ width)
                    ((Checker.runBinary machine width (enc a, u)).1 ++ [false])) = some next := by
                simp only [Checker.indexStep, hst, hcap, List.getElem?_eq_getElem hlt_deg,
                  Option.map_some]
                exact ⟨_, rfl⟩
              obtain ⟨next, hnext⟩ := hsome
              rw [hnext]
              cases hnst : next.tapes.state with
              | none => simp [hnst]
              | some ns =>
                have hdeg' : 0 < (Checker.localActions machine
                    (ns, next.tapes.inputSymbol, next.tapes.workTapeSymbols)).length := by
                  simp only [Checker.localActions, List.length_map, List.length_pos_iff]
                  exact hnon _ _ _
                have hbv : BitString.binaryValue (List.replicate width false) = 0 :=
                  binaryValue_eq_zero_of_not_any _ (by simp)
                simp [hnst, hbv, hdeg']
      · -- If dead, both children are dead
        intro hdead
        dsimp only at hdead ⊢
        have hchild (b : Bool) : ctmPrefixPred machine width (enc a, u ++ [b]) = false := by
          rcases hstep_b b with ⟨hlt, hrun'⟩ | ⟨heq, hrun'⟩
          · unfold ctmPrefixPred at hdead ⊢
            rw [hrun']
            dsimp only at hdead ⊢
            cases hrt2 : (Checker.runBinary machine width (enc a, u)).2 with
            | none => rfl
            | some cfg =>
              simp only [hrt2] at hdead ⊢
              cases hst : cfg.tapes.state with
              | none =>
                simp only [hst, Bool.not_eq_false'] at hdead ⊢
                simp [hdead]
              | some state =>
                simp only [hst, decide_eq_false_iff_not, Nat.not_lt] at hdead ⊢
                have hle_bv : BitString.binaryValue
                    ((Checker.runBinary machine width (enc a, u)).1 ++
                      List.replicate (width -
                        (Checker.runBinary machine width (enc a, u)).1.length) false) ≤
                    BitString.binaryValue
                      ((Checker.runBinary machine width (enc a, u)).1 ++ [b] ++
                        List.replicate (width - ((Checker.runBinary machine width
                          (enc a, u)).1 ++ [b]).length) false) := by
                  rw [binaryValue_append_replicate_false, binaryValue_append_replicate_false,
                    binaryValue_append_singleton, List.length_append, List.length_singleton]
                  have hexp : width - (Checker.runBinary machine width (enc a, u)).1.length =
                      (width -
                        ((Checker.runBinary machine width (enc a, u)).1.length + 1)) + 1 := by
                    omega
                  rw [hexp, pow_succ]
                  have : 0 ≤ b.toNat * 2 ^
                      (width - ((Checker.runBinary machine width (enc a, u)).1.length + 1)) :=
                    Nat.zero_le _
                  nlinarith
                exact hdead.trans hle_bv
          · unfold ctmPrefixPred at hdead ⊢
            rw [hrun']
            dsimp only at hdead ⊢
            cases hrt2 : (Checker.runBinary machine width (enc a, u)).2 with
            | none => rfl
            | some cfg =>
              simp only [hrt2, Option.bind_some] at hdead ⊢
              have hrb_len :
                  ((Checker.runBinary machine width (enc a, u)).1 ++ [b]).length = width := by
                simp [heq]
              have hcap : BitString.boundedBinaryValue (2 ^ width)
                  ((Checker.runBinary machine width (enc a, u)).1 ++ [b]) =
                  BitString.binaryValue
                    ((Checker.runBinary machine width (enc a, u)).1 ++ [b]) := by
                rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right]
                exact (hrb_len ▸ BitString.binaryValue_lt_two_pow _).le
              cases hst : cfg.tapes.state with
              | none =>
                simp only [hst, Bool.not_eq_false'] at hdead
                have hpos : 0 < BitString.binaryValue
                    ((Checker.runBinary machine width (enc a, u)).1 ++ [b]) :=
                  binaryValue_pos_of_any _ (by simp [hdead])
                have hidx : Checker.indexStep machine cfg
                    (BitString.boundedBinaryValue (2 ^ width)
                      ((Checker.runBinary machine width (enc a, u)).1 ++ [b])) = none := by
                  simp [Checker.indexStep, hst, hcap, Nat.ne_of_gt hpos]
                rw [hidx]
              | some state =>
                simp only [hst, decide_eq_false_iff_not, Nat.not_lt] at hdead
                have hrep1 : width - (Checker.runBinary machine width (enc a, u)).1.length = 1 := by
                  omega
                rw [hrep1, List.replicate_one] at hdead
                have hle_bv : BitString.binaryValue
                    ((Checker.runBinary machine width (enc a, u)).1 ++ [false]) ≤
                    BitString.binaryValue
                      ((Checker.runBinary machine width (enc a, u)).1 ++ [b]) := by
                  rw [binaryValue_append_singleton, binaryValue_append_singleton]
                  cases b <;> simp
                have hge_deg : (Checker.localActions machine
                    (state, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols)).length ≤
                    BitString.binaryValue
                      ((Checker.runBinary machine width (enc a, u)).1 ++ [b]) := hdead.trans hle_bv
                have hidx : Checker.indexStep machine cfg
                    (BitString.boundedBinaryValue (2 ^ width)
                      ((Checker.runBinary machine width (enc a, u)).1 ++ [b])) = none := by
                  simp [Checker.indexStep, hst, hcap, List.getElem?_eq_none hge_deg]
                rw [hidx]
        exact ⟨hchild false, hchild true⟩
  · -- Prove exact leaf count equals `(machine.branches ...).card`
    intro a
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    set T := clock.eval (enc a).length
    have hhalt := (hmach a).1
    have hcard := (hmach a).2
    -- Compare `acceptCount` of `ctmPrefixPred` with `machine.branchCount (fun _ => true)`
    have hagree (word : BitString (T * width)) :
        ctmPrefixPred machine width (enc a, List.ofFn word) =
          machine.certificateAccepts (fun _ => true) (Cfg.init machine.initial (enc a))
            (binaryIndices T width (List.ofFn word)) := by
      have hlen : (List.ofFn word).length = T * width := List.length_ofFn
      have hfin_eq := Checker.finishRuntime_runBinary machine hwidth (enc a) hlen
      have hfst : (Checker.runBinary machine width (enc a, List.ofFn word)).1 = [] := by
        have hq : (List.ofFn word).length / width = T := by
          rw [hlen, Nat.mul_div_cancel _ hwidth]
        unfold Checker.runBinary Checker.initial
        rw [hq, iterate_binaryStep_fst_eq_drop, List.drop_eq_nil_of_le hlen.le]
      -- If `runBinary` reaches `some cfg`, then `cfg` must already be halted by `HaltsWithin`!
      have hhalted_of_some : ∀ cfg,
          (Checker.runBinary machine width (enc a, List.ofFn word)).2 = some cfg →
          cfg.tapes.state = none := by
        intro cfg hcfg
        -- Inductively trace `indexStep` against `machine.HaltsWithin`
        have hrep : ∀ (n : ℕ) (w : List Bool) (f0 : Checker.Storage k State)
            (c0 : Cfg k Bool State f0.tapes.input),
            f0.tapes.Represents c0 → machine.HaltsWithin n c0 → w.length = n * width →
            ∀ f1, ((Checker.binaryStep machine width)^[n] (w, some f0)).2 = some f1 →
              f1.tapes.state = none := by
          intro n
          induction n with
          | zero =>
            intro w f0 c0 hr hh _ f1 hf1
            simp only [Function.iterate_zero_apply, Option.some.injEq] at hf1
            subst hf1
            cases hh with
            | halt h => exact hr.state.trans h
          | succ n ih =>
            intro w f0 c0 hr hh hwl f1 hf1
            rw [Function.iterate_succ_apply] at hf1
            change ((Checker.binaryStep machine width)^[n]
              (w.drop width, Checker.indexStep machine f0
                (BitString.boundedBinaryValue (2 ^ width) (w.take width)))).2 = some f1 at hf1
            have hnone : ∀ m wl, ((Checker.binaryStep machine width)^[m] (wl, none)).2 = none := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ m ihm =>
                intro wl; rw [Function.iterate_succ_apply]; exact ihm _
            cases hst : f0.tapes.state with
            | none =>
              have hstep : Checker.indexStep machine f0
                  (BitString.boundedBinaryValue (2 ^ width) (w.take width)) =
                  if BitString.boundedBinaryValue (2 ^ width) (w.take width) = 0 then some f0
                  else none := by simp [Checker.indexStep, hst]
              rw [hstep] at hf1
              split_ifs at hf1 with hz
              · exact ih (w.drop width) f0 c0 hr (HaltsWithin.halt (hr.state.symm.trans hst))
                  (by simp [hwl, Nat.succ_mul]) f1 hf1
              · rw [hnone] at hf1; cases hf1
            | some state =>
              have hcst : c0.state = some state := hr.state.symm.trans hst
              have hloc := Checker.localActions_eq_actions machine hr hst
              cases hidx : Checker.indexStep machine f0
                  (BitString.boundedBinaryValue (2 ^ width) (w.take width)) with
              | none =>
                rw [hidx, hnone] at hf1; cases hf1
              | some next =>
                rw [hidx] at hf1
                simp only [Checker.indexStep, hst, hloc, Option.map_eq_some_iff] at hidx
                obtain ⟨act, hact, rfl⟩ := hidx
                obtain ⟨hlt_idx, rfl⟩ := List.getElem?_eq_some_iff.mp hact
                have hh' : machine.HaltsWithin n
                    ((machine.actions c0)[BitString.boundedBinaryValue (2 ^ width)
                      (w.take width)].apply c0) := by
                  cases hh with
                  | halt h => simp [Cfg.Halted, hcst] at h
                  | step _ hnext => exact hnext ⟨_, hlt_idx⟩
                exact ih (w.drop width)
                  (MultiTapeMachine.FiniteConfig.step f0
                    (machine.actions c0)[BitString.boundedBinaryValue (2 ^ width) (w.take width)]
                    Empty.elim Empty.elim)
                  _ (hr.step _) hh' (by simp [hwl, Nat.succ_mul]) f1 hf1
        have hq : (List.ofFn word).length / width = T := by
          rw [hlen, Nat.mul_div_cancel _ hwidth]
        unfold Checker.runBinary Checker.initial at hcfg
        rw [hq] at hcfg
        exact hrep T (List.ofFn word) _ _ (FiniteCfg.represents_init _ _) hhalt hlen cfg hcfg
      have hcert_eq : machine.certificateAccepts (fun _ => true) (Cfg.init machine.initial (enc a))
          (binaryIndices T width (List.ofFn word)) =
          (Checker.finishRuntime
            (Checker.runBinary machine width (enc a, List.ofFn word))).isSome := by
        unfold certificateAccepts
        rw [hfin_eq]
        cases machine.decodeCertificate (Cfg.init machine.initial (enc a))
            (binaryIndices T width (List.ofFn word)) <;> rfl
      rw [hcert_eq]
      unfold ctmPrefixPred Checker.finishRuntime
      simp only [hfst, ↓reduceIte]
      cases hrt2 : (Checker.runBinary machine width (enc a, List.ofFn word)).2 with
      | none => simp
      | some cfg =>
        have hst := hhalted_of_some cfg hrt2
        simp [Checker.finish, hst]
    have hacc : Complexity.acceptCount (fun p => ctmPrefixPred machine width (enc p.1, p.2)) a
        (T * width) =
        machine.branchCount (fun _ => true) T (Cfg.init machine.initial (enc a)) := by
      unfold Complexity.acceptCount
      simp_rw [hagree]
      exact machine.card_binaryCertificateAccepts (Cfg.init machine.initial (enc a))
        (hcodes (enc a)) T (fun _ => true)
    have hbr : machine.branchCount (fun _ => true) T (Cfg.init machine.initial (enc a)) =
        (machine.branches T (Cfg.init machine.initial (enc a))).card := by
      unfold branchCount
      have hfil : ∀ choices ∈ machine.branches T (Cfg.init machine.initial (enc a)),
          (machine.runBranch (Cfg.init machine.initial (enc a)) choices).any (fun _ => true) =
            true := by
        intro choices hc
        obtain ⟨_, final, hrun, _⟩ := (machine.mem_branches_iff _ _ _).mp hc
        rw [hrun]; rfl
      rw [Finset.filter_true_of_mem hfil]
    rw [hacc, hbr, hcard]

/-! ### Direction 2: `TotPTree enc ⊆ TotP enc` via `treeLoopCTM` -/

/-- Lift a deterministic round machine `body` on `k + 1 + 2` work tapes into a nonblocking
`MultiTapeCTM` loop: at state `.inr ()` it inspects the head of `IterateWhile.nextTape k`,
halting on `none`, running `body` once on `some false`, and branching two ways on `some true`
(overwriting cell `0` to `false` on branch `0` and leaving it `true` on branch `1`). -/
private noncomputable def treeLoopCTM {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) : MultiTapeCTM (k + 1 + 2) Bool (S ⊕ Unit) where
  initial := .inr ()
  tr state inp work _ :=
    match state with
    | .inr () =>
      match work (IterateWhile.nextTape k) with
      | none =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }]
      | some false =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
            state := some (.inl body.q₀) }]
      | some true =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 0,
            workTapes := fun j =>
              if j = IterateWhile.nextTape k then (some false, 0) else (none, 0),
            output := none, state := some (.inl body.q₀) },
         MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
            state := some (.inl body.q₀) }]
    | .inl q =>
      let a := body.tr q inp work
      [MultiTapeMachine.Action.emptyOracleEquiv.symm
        { a with state := match a.state with
          | some q' => some (.inl q')
          | none => some (.inr ()) }]

private theorem nonblocking_treeLoopCTM {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) : (treeLoopCTM body).Nonblocking := by
  intro st inp work
  cases st with
  | inl q => simp [treeLoopCTM]
  | inr u =>
    cases h : work (IterateWhile.nextTape k) with
    | none => simp [treeLoopCTM, h]
    | some b => cases b <;> simp [treeLoopCTM, h]

private theorem actions_treeLoopCTM_inl {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) {input : List Bool}
    (cfg : Cfg (k + 1 + 2) Bool S input) (q : S) (hq : cfg.state = some q) :
    (treeLoopCTM body).actions (cfg.mapState (Option.map Sum.inl)) =
      [let a := body.tr q cfg.inputSymbol cfg.workTapeSymbols
       { a with state := match a.state with
         | some q' => some (.inl q')
         | none => some (.inr ()) }] := by
  simp only [MultiTapeCTM.actions, treeLoopCTM, hq, Cfg.mapState, Option.map_some,
    MultiTapeMachine.Action.emptyOracleEquiv]
  rfl

private theorem treeLoopCTM_runList_body {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) {input : List Bool}
    (cfg : Cfg (k + 1 + 2) Bool S input) (m fuel : ℕ)
    (hm : 1 ≤ m)
    (hlive : ∀ j < m, (body.runFrom cfg j).state ≠ none)
    (hhalt : (body.runFrom cfg m).state = none) :
    (treeLoopCTM body).runList (m + fuel) (cfg.mapState (Option.map Sum.inl)) =
      (treeLoopCTM body).runList fuel ((body.runFrom cfg m).withState (some (.inr ()))) := by
  induction m generalizing cfg with
  | zero => omega
  | succ m ih =>
    have hlive0 : cfg.state ≠ none := by
      simpa [MultiTapeTM.runFrom] using hlive 0 (Nat.succ_pos m)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive0
    rw [Nat.succ_add m fuel,
      (treeLoopCTM body).runList_succ _ (m + fuel) (.inl q) (by simp [Cfg.mapState, hq]),
      actions_treeLoopCTM_inl body cfg q hq, List.flatMap_singleton]
    have hstep_cfg : body.step cfg = (body.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
      MultiTapeTM.step_of_state hq
    cases m with
    | zero =>
      simp only [Nat.zero_add]
      have htr_none : (body.tr q cfg.inputSymbol cfg.workTapeSymbols).state = none := by
        simpa [MultiTapeTM.runFrom, hstep_cfg, Action.apply] using hhalt
      have hact :
          ({ body.tr q cfg.inputSymbol cfg.workTapeSymbols with
              state := match (body.tr q cfg.inputSymbol cfg.workTapeSymbols).state with
                | some q' => some (.inl q')
                | none => some (.inr ()) } : Action (k + 1 + 2) Bool (S ⊕ Unit)).apply
              (cfg.mapState (Option.map Sum.inl)) =
            (body.runFrom cfg 1).withState (some (.inr ())) := by
        rw [MultiTapeTM.runFrom_one, hstep_cfg]
        refine Cfg.ext ?_ rfl rfl rfl rfl
        simp [htr_none, Action.apply, Cfg.withState]
      rw [hact]
    | succ m' =>
      have hlive1 : (body.step cfg).state ≠ none := by
        have := hlive 1 (by omega)
        simpa [MultiTapeTM.runFrom] using this
      obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp hlive1
      have htr_some : (body.tr q cfg.inputSymbol cfg.workTapeSymbols).state = some q' := by
        simpa [hstep_cfg, Action.apply] using hq'
      have hact :
          ({ body.tr q cfg.inputSymbol cfg.workTapeSymbols with
              state := match (body.tr q cfg.inputSymbol cfg.workTapeSymbols).state with
                | some q' => some (.inl q')
                | none => some (.inr ()) } : Action (k + 1 + 2) Bool (S ⊕ Unit)).apply
              (cfg.mapState (Option.map Sum.inl)) =
            (body.step cfg).mapState (Option.map Sum.inl) := by
        rw [hstep_cfg]
        refine Cfg.ext ?_ rfl rfl rfl rfl
        simp [htr_some, Action.apply, Cfg.mapState]
      rw [hact]
      have hrun_succ : ∀ j, body.runFrom (body.step cfg) j = body.runFrom cfg (j + 1) := by
        intro j; simp [MultiTapeTM.runFrom, Function.iterate_succ_apply]
      rw [ih (body.step cfg) (by omega)
        (fun j hj => by rw [hrun_succ]; exact hlive (j + 1) (by omega))
        (by rw [hrun_succ]; exact hhalt), hrun_succ]

private theorem treeLoopCTM_runList_of_body_halts {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) {input : List Bool}
    (cfg : Cfg (k + 1 + 2) Bool S input) (t fuel : ℕ)
    (hlive0 : cfg.state ≠ none)
    (hhalt : (body.runFrom cfg t).state = none)
    (hcont : ∀ final ∈ (treeLoopCTM body).runList fuel
        ((body.runFrom cfg t).withState (some (.inr ()))), final.Halted) :
    (treeLoopCTM body).runList (t + fuel) (cfg.mapState (Option.map Sum.inl)) =
      (treeLoopCTM body).runList fuel ((body.runFrom cfg t).withState (some (.inr ()))) := by
  classical
  have hex : ∃ m, (body.runFrom cfg m).state = none := ⟨t, hhalt⟩
  let m := Nat.find hex
  have hm_halt : (body.runFrom cfg m).state = none := Nat.find_spec hex
  have hm_le : m ≤ t := Nat.find_min' hex hhalt
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, MultiTapeTM.runFrom, Function.iterate_zero_apply] at hm_halt
    exact hlive0 hm_halt
  have hm_live : ∀ j < m, (body.runFrom cfg j).state ≠ none :=
    fun j hj => Nat.find_min hex hj
  have hrun_eq : body.runFrom cfg t = body.runFrom cfg m :=
    body.runFrom_eq_of_halt cfg hm_le hm_halt
  have hsplit : t + fuel = m + (fuel + (t - m)) := by omega
  rw [hsplit, treeLoopCTM_runList_body body cfg m (fuel + (t - m)) hm_pos hm_live hm_halt,
    ← hrun_eq, (treeLoopCTM body).runList_add_of_halted fuel (t - m) _ hcont]

private theorem tapeOfList_update_zero (b b' : Bool) (rest : List Bool) :
    Function.update (tapeOfList (b :: rest)) 0 (some b') = tapeOfList (b' :: rest) := by
  funext z
  cases z with
  | negSucc n => simp [tapeOfList]
  | ofNat n =>
    cases n with
    | zero => simp [tapeOfList]
    | succ n =>
      simp only [tapeOfList, Function.update]
      split_ifs with h
      · cases h
      · rfl

private theorem treeLoopCTM_runList_inr_nil {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) {input : List Bool}
    (vp : List Bool) (fuel : ℕ) :
    (treeLoopCTM body).runList (fuel + 1)
        (wordsCfg input (some (.inr ())) (IterateWhile.words vp []) []) =
      [wordsCfg input none (IterateWhile.words vp []) []] := by
  rw [(treeLoopCTM body).runList_succ _ fuel (.inr ()) rfl]
  let act : Action (k + 1 + 2) Bool (S ⊕ Unit) :=
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }
  have hact : (treeLoopCTM body).actions
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp []) []) = [act] := by
    simp [act, MultiTapeCTM.actions, treeLoopCTM, Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero,
      MultiTapeMachine.Action.emptyOracleEquiv]
  rw [hact, List.flatMap_singleton]
  have happ : act.apply
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp []) []) =
      wordsCfg input none (IterateWhile.words vp []) [] := by
    refine Cfg.ext rfl (by simp [act, Action.apply, wordsCfg, SignType.cast]) ?_ ?_
      (by simp [act, Action.apply])
    · funext i; simp [act, Action.apply, wordsCfg]
    · funext i; simp [act, Action.apply, wordsCfg, SignType.cast]
  rw [happ, (treeLoopCTM body).runList_halted rfl fuel]

private theorem treeLoopCTM_runList_inr_false {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) {input : List Bool}
    (vp rest : List Bool) (fuel : ℕ) :
    (treeLoopCTM body).runList (fuel + 1)
        (wordsCfg input (some (.inr ())) (IterateWhile.words vp (false :: rest)) []) =
      (treeLoopCTM body).runList fuel
        (wordsCfg input (some (.inl body.q₀)) (IterateWhile.words vp (false :: rest)) []) := by
  rw [(treeLoopCTM body).runList_succ _ fuel (.inr ()) rfl]
  let act : Action (k + 1 + 2) Bool (S ⊕ Unit) :=
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.inl body.q₀) }
  have hact : (treeLoopCTM body).actions
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp (false :: rest)) []) = [act] := by
    simp [act, MultiTapeCTM.actions, treeLoopCTM, Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero,
      MultiTapeMachine.Action.emptyOracleEquiv]
  rw [hact, List.flatMap_singleton]
  have happ : act.apply
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp (false :: rest)) []) =
      wordsCfg input (some (.inl body.q₀)) (IterateWhile.words vp (false :: rest)) [] := by
    refine Cfg.ext rfl (by simp [act, Action.apply, wordsCfg, SignType.cast]) ?_ ?_
      (by simp [act, Action.apply])
    · funext i; simp [act, Action.apply, wordsCfg]
    · funext i; simp [act, Action.apply, wordsCfg, SignType.cast]
  rw [happ]

private theorem treeLoopCTM_runList_inr_true {k : ℕ} {S : Type}
    (body : MultiTapeTM (k + 1 + 2) Bool S) {input : List Bool}
    (vp rest : List Bool) (fuel : ℕ) :
    (treeLoopCTM body).runList (fuel + 1)
        (wordsCfg input (some (.inr ())) (IterateWhile.words vp (true :: rest)) []) =
      (treeLoopCTM body).runList fuel
          (wordsCfg input (some (.inl body.q₀)) (IterateWhile.words vp (false :: rest)) []) ++
        (treeLoopCTM body).runList fuel
          (wordsCfg input (some (.inl body.q₀)) (IterateWhile.words vp (true :: rest)) []) := by
  rw [(treeLoopCTM body).runList_succ _ fuel (.inr ()) rfl]
  let act0 : Action (k + 1 + 2) Bool (S ⊕ Unit) :=
    { inputTape := 0,
      workTapes := fun j =>
        if j = IterateWhile.nextTape k then (some false, 0) else (none, 0),
      output := none, state := some (.inl body.q₀) }
  let act1 : Action (k + 1 + 2) Bool (S ⊕ Unit) :=
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.inl body.q₀) }
  have hact : (treeLoopCTM body).actions
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp (true :: rest)) []) =
      [act0, act1] := by
    simp [act0, act1, MultiTapeCTM.actions, treeLoopCTM, Cfg.workTapeSymbols, wordsCfg,
      tapeOfList_zero, MultiTapeMachine.Action.emptyOracleEquiv]
  rw [hact, List.flatMap_cons, List.flatMap_singleton]
  have happ0 : act0.apply
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp (true :: rest)) []) =
      wordsCfg input (some (.inl body.q₀)) (IterateWhile.words vp (false :: rest)) [] := by
    refine Cfg.ext rfl (by simp [act0, Action.apply, wordsCfg, SignType.cast]) ?_ ?_
      (by simp [act0, Action.apply])
    · funext i
      by_cases hi : i = IterateWhile.nextTape k
      · subst hi
        simp [act0, Action.apply, wordsCfg, tapeOfList_update_zero]
      · simp [act0, Action.apply, wordsCfg, hi, IterateWhile.words]
    · funext i
      by_cases hi : i = IterateWhile.nextTape k <;>
        simp [act0, Action.apply, wordsCfg, hi, SignType.cast]
  have happ1 : act1.apply
      (wordsCfg input (some (.inr ())) (IterateWhile.words vp (true :: rest)) []) =
      wordsCfg input (some (.inl body.q₀)) (IterateWhile.words vp (true :: rest)) [] := by
    refine Cfg.ext rfl (by simp [act1, Action.apply, wordsCfg, SignType.cast]) ?_ ?_
      (by simp [act1, Action.apply])
    · funext i; simp [act1, Action.apply, wordsCfg]
    · funext i; simp [act1, Action.apply, wordsCfg, SignType.cast]
  rw [happ0, happ1]

/-- Number of live leaves at depth `u.length + rem` in the subtree rooted at `u`. -/
private def subtreeLeaves (T : α × List Bool → Bool) (a : α) (u : List Bool) (rem : ℕ) : ℕ :=
  (Finset.univ.filter fun v : BitString rem => T (a, u ++ List.ofFn v) = true).card

private theorem subtreeLeaves_zero (T : α × List Bool → Bool) (a : α) (u : List Bool) :
    subtreeLeaves T a u 0 = if T (a, u) = true then 1 else 0 := by
  unfold subtreeLeaves
  have huniv : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim v Fin.elim0
  rw [huniv, Finset.filter_singleton]
  have hnil : List.ofFn (Fin.elim0 : BitString 0) = [] := by simp
  rw [hnil, List.append_nil]
  split_ifs <;> simp

private theorem subtreeLeaves_succ (T : α × List Bool → Bool) (a : α) (u : List Bool) (rem : ℕ) :
    subtreeLeaves T a u (rem + 1) =
      subtreeLeaves T a (u ++ [false]) rem + subtreeLeaves T a (u ++ [true]) rem := by
  unfold subtreeLeaves
  let e : BitString (rem + 1) ≃ Bool × BitString rem :=
    { toFun := fun v => (v 0, fun i => v i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => by ext i; refine Fin.cases rfl (fun j => rfl) i
      right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
  have hofFn (p : Bool × BitString rem) :
      List.ofFn (e.symm p) = p.1 :: List.ofFn p.2 := by
    simp [e, List.ofFn_succ]
  have hcard : (Finset.univ.filter fun v : BitString (rem + 1) =>
      T (a, u ++ List.ofFn v) = true).card =
    (Finset.univ.filter fun p : Bool × BitString rem =>
      T (a, u ++ (p.1 :: List.ofFn p.2)) = true).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hv' : e.symm (e v) = v := e.symm_apply_apply v
      rw [← hofFn (e v), hv']
      exact hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hofFn]; exact hp
  rw [hcard]
  have hsplit : (Finset.univ.filter fun p : Bool × BitString rem =>
      T (a, u ++ (p.1 :: List.ofFn p.2)) = true) =
    (Finset.univ.filter fun w : BitString rem =>
      T (a, u ++ [false] ++ List.ofFn w) = true).image (fun w => (false, w)) ∪
    (Finset.univ.filter fun w : BitString rem =>
      T (a, u ++ [true] ++ List.ofFn w) = true).image (fun w => (true, w)) := by
    ext ⟨b, w⟩
    cases b <;> simp [List.append_assoc]
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · intro w₁ w₂ h; simpa using h
  · intro w₁ w₂ h; simpa using h
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
    cases h

private theorem subtreeLeaves_eq_zero_of_dead {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    ∀ (rem : ℕ) (u : List Bool), u.length + rem = p.eval (enc a).length →
      T (a, u) = false → subtreeLeaves T a u rem = 0 := by
  intro rem
  induction rem with
  | zero =>
    intro u _ hdead
    simp [subtreeLeaves_zero, hdead]
  | succ rem ih =>
    intro u hlen hdead
    rw [subtreeLeaves_succ]
    have hlt : u.length < p.eval (enc a).length := by omega
    have hch := ((hpruned a).2 u hlt).2 hdead
    rw [ih (u ++ [false]) (by simp; omega) hch.1, ih (u ++ [true]) (by simp; omega) hch.2]

private theorem subtreeLeaves_nil_eq_acceptCount (T : α × List Bool → Bool) (a : α) (n : ℕ) :
    subtreeLeaves T a [] n = Complexity.acceptCount T a n := by
  simp [subtreeLeaves, Complexity.acceptCount]

/-- Every polynomial-time pruned binary tree function is realized natively in `TotP`. -/
theorem TotPTree_subset_TotP (enc : α ↪ List Bool) : TotPTree enc ⊆ TotP enc := by
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  obtain ⟨Traw, hTraw, hTraw_eq⟩ := exists_raw_bool_extension hT
  let check : List Bool → List Bool → Bool := fun x u => Traw (encPair encBits encBits (x, u))
  have hcheck_eq : ∀ (a : α) (u : List Bool), check (enc a) u = T (a, u) := by
    intro a u; exact hTraw_eq (a, u)
  let encNode : (List Bool × (List Bool × ℕ)) ↪ List Bool :=
    encPair encBits (encPair encBits encUnary)
  let DNode : Decoder encNode := Decoder.bits.pair (Decoder.bits.pair Decoder.unary)
  let nodeWord : List Bool → List Bool → ℕ → List Bool := fun x u rem =>
    if rem = 0 then []
    else (check x (u ++ [false]) && check x (u ++ [true])) :: encNode (x, (u, rem))
  let initFn : List Bool → List Bool := fun x => nodeWord x [] (p.eval x.length)
  let stepFn : List Bool → List Bool := fun w =>
    let flag := w.headD false
    let node := DNode.decode w.tail
    let x := node.1
    let u := node.2.1
    let rem := node.2.2
    let b := if flag then true else !(check x (u ++ [false]))
    nodeWord x (u ++ [b]) (rem - 1)
  have hcheck_poly : ComputableInPolyTime (fun q : List Bool × List Bool => check q.1 q.2)
      (encPair encBits encBits) encBool :=
    hTraw.comp (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl)
  have hnodeWord_poly : ComputableInPolyTime
      (fun q : List Bool × (List Bool × ℕ) => nodeWord q.1 q.2.1 q.2.2) encNode encBits := by
    have hx : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => q.1) encNode encBits :=
      ComputableInPolyTime.fst _ _
    have hu : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => q.2.1)
        encNode encBits :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hrem : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => q.2.2)
        encNode encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hzero : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => decide (q.2.2 = 0))
        encNode encBool :=
      ComputableInPolyTime.decide_eq' hrem (ComputableInPolyTime.const 0)
    have huF : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => q.2.1 ++ [false])
        encNode encBits :=
      ComputableInPolyTime.bitsAppend hu (ComputableInPolyTime.const [false])
    have huT : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => q.2.1 ++ [true])
        encNode encBits :=
      ComputableInPolyTime.bitsAppend hu (ComputableInPolyTime.const [true])
    have hL : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) =>
        check q.1 (q.2.1 ++ [false])) encNode encBool :=
      hcheck_poly.comp (hx.prod huF)
    have hR : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) =>
        check q.1 (q.2.1 ++ [true])) encNode encBool :=
      hcheck_poly.comp (hx.prod huT)
    have hboth : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) =>
        check q.1 (q.2.1 ++ [false]) && check q.1 (q.2.1 ++ [true])) encNode encBool :=
      ComputableInPolyTime.bool_and.comp (hL.prod hR)
    have henc : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) => encNode q)
        encNode encBits :=
      ComputableInPolyTime.of_eq (f := encNode) (encOut := encBits) fun _ => rfl
    have hcons : ComputableInPolyTime (fun q : List Bool × (List Bool × ℕ) =>
        (check q.1 (q.2.1 ++ [false]) && check q.1 (q.2.1 ++ [true])) :: encNode q)
        encNode encBits :=
      ComputableInPolyTime.bitsCons hboth henc
    simpa only [nodeWord, decide_eq_true_eq] using
      hzero.ite' (ComputableInPolyTime.const []) hcons
  have hinit_poly : ComputableInPolyTime initFn encBits encBits := by
    have hlen : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length encBool (encL :=
        encBits))
    exact hnodeWord_poly.comp
      (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.const []).prod hlen))
  have hstep_poly : ComputableInPolyTime stepFn encBits encBits := by
    have hflag : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
      Decoder.bool.computableInPolyTime
    have hnode : ComputableInPolyTime (fun w : List Bool => DNode.decode w.tail) encBits encNode :=
      DNode.computableInPolyTime.comp ComputableInPolyTime.bitsTail
    have hx : ComputableInPolyTime (fun w : List Bool => (DNode.decode w.tail).1)
        encBits encBits :=
      (ComputableInPolyTime.fst _ _).comp hnode
    have hu : ComputableInPolyTime (fun w : List Bool => (DNode.decode w.tail).2.1)
        encBits encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hnode)
    have hrem : ComputableInPolyTime (fun w : List Bool => (DNode.decode w.tail).2.2)
        encBits encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hnode)
    have huF : ComputableInPolyTime (fun w : List Bool => (DNode.decode w.tail).2.1 ++ [false])
        encBits encBits :=
      ComputableInPolyTime.bitsAppend hu (ComputableInPolyTime.const [false])
    have hL : ComputableInPolyTime (fun w : List Bool =>
        check (DNode.decode w.tail).1 ((DNode.decode w.tail).2.1 ++ [false])) encBits encBool :=
      hcheck_poly.comp (hx.prod huF)
    have hb : ComputableInPolyTime (fun w : List Bool =>
        if w.headD false then true
        else !(check (DNode.decode w.tail).1 ((DNode.decode w.tail).2.1 ++ [false])))
        encBits encBool :=
      hflag.ite' (ComputableInPolyTime.const true) (ComputableInPolyTime.bool_not.comp hL)
    have hu' : ComputableInPolyTime (fun w : List Bool =>
        (DNode.decode w.tail).2.1 ++
          [if w.headD false then true
           else !(check (DNode.decode w.tail).1 ((DNode.decode w.tail).2.1 ++ [false]))])
        encBits encBits :=
      ComputableInPolyTime.bitsAppend hu
        (ComputableInPolyTime.bitsCons hb (ComputableInPolyTime.const []))
    have hrem' : ComputableInPolyTime (fun w : List Bool => (DNode.decode w.tail).2.2 - 1)
        encBits encUnary :=
      ComputableInPolyTime.unary_sub.comp (hrem.prod (ComputableInPolyTime.const 1))
    exact hnodeWord_poly.comp (hx.prod (hu'.prod hrem'))
  obtain ⟨cI, dI, kI, SI, hfinI, initTM, hinitTM⟩ := Internal.NormalForm.polyTime hinit_poly
  obtain ⟨cS, dS, kS, SS, hfinS, stepTM, hstepTM⟩ := Internal.NormalForm.polyTime hstep_poly
  let _ := hfinI
  let _ := hfinS
  let roundBody := (IterateWhile.prepareRound (k := kS) true).seq (stepTM.onWords true)
  let loopStage : MultiTapeCTM (kS + 1 + 2) Bool _ :=
    (ofDeterministic (loadWord Bool (IterateWhile.nextTape kS))).seq (treeLoopCTM roundBody)
  let machine := MultiTapeCTM.comp loopStage (ofDeterministic initTM) true
  -- Polynomial bounds for each phase
  let polyL : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p + Polynomial.C 5
  let polyInit : Polynomial ℕ := Polynomial.C cI * (Polynomial.X + 1) ^ dI
  let polyLoad : Polynomial ℕ := Polynomial.C 3 * polyL + Polynomial.C 6
  let polyRound : Polynomial ℕ :=
    Polynomial.C cS * (polyL + 1) ^ dS + Polynomial.C 10 * polyL + Polynomial.C 22
  let polyLoop : Polynomial ℕ := (p + 1) * (polyRound + 1)
  let polySecond : Polynomial ℕ := polyLoad + polyLoop
  let clock : Polynomial ℕ := polyInit + (polyInit + Polynomial.C 4 + polySecond)
  refine ⟨_, _, inferInstance, machine, clock, ?_, ?_⟩
  · -- Nonblocking
    exact (nonblocking_ofDeterministic initTM).comp
      ((nonblocking_ofDeterministic _).seq (nonblocking_treeLoopCTM roundBody)) true
  · intro a
    set x := enc a
    set n := x.length
    set D := p.eval n
    set L := polyL.eval n
    set tI := polyInit.eval n
    set tLoad := polyLoad.eval n
    set tRound := polyRound.eval n
    set tLoop := polyLoop.eval n
    set tSecond := polySecond.eval n
    have hL_eq : L = 2 * n + 2 * D + 5 := by
      simp [L, polyL, D]
    have hclock_eq : clock.eval n = tI + (tI + 4 + tSecond) := by
      simp [clock, tI, tSecond]
    have htSecond_eq : tSecond = tLoad + tLoop := by
      simp [tSecond, polySecond, tLoad, tLoop]
    have htLoop_eq : tLoop = (D + 1) * (tRound + 1) := by
      simp [tLoop, polyLoop, D, tRound]
    have hlen_node : ∀ (b : Bool) (u : List Bool) (rem : ℕ), u.length + rem = D →
        (b :: encNode (x, (u, rem))).length ≤ L := by
      intro b u rem hlen
      simp only [encNode, List.length_cons, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate]
      omega
    have hlen_nodeWord : ∀ (u : List Bool) (rem : ℕ), u.length + rem = D →
        (nodeWord x u rem).length ≤ L := by
      intro u rem hlen
      unfold nodeWord
      split_ifs
      · simp
      · exact hlen_node _ u rem hlen
    have hround_run : ∀ (inp vp v : List Bool), vp.length ≤ L → v.length ≤ L →
        (stepFn v).length ≤ L →
        roundBody.runFrom (wordsCfg inp (some roundBody.q₀) (IterateWhile.words vp v) [])
          tRound = wordsCfg inp none (IterateWhile.words v (stepFn v)) [] := by
      intro inp vp v hvp hv hv'
      have hstep_tidy := hstepTM v
      have ht_step : cS * (v.length + 1) ^ dS ≤ cS * (L + 1) ^ dS :=
        Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS)
      have honWords : TransformsTapes (stepTM.onWords true) (fun _ ws => ws =
        IterateWhile.words v [])
          (fun _ _ ws' e => ws' = IterateWhile.words v (stepFn v) ∧ e = [])
          (cS * (v.length + 1) ^ dS + (stepFn v).length + 6)
          (cS * (v.length + 1) ^ dS + 2 * v.length + 2 * (stepFn v).length + 3 * kS + 18) :=
        (hstep_tidy.onWords true).imp (fun _ _ hws => hws.trans (IterateWhile.words_nil_next v))
          (fun _ _ _ _ hws ⟨h', he⟩ =>
            ⟨by rw [h', hws, IterateWhile.update_words_next]; rfl, he⟩)
          le_rfl le_rfl
      have hrb : TransformsTapes roundBody (fun _ ws => ws = IterateWhile.words vp v)
          (fun _ _ ws' e => ws' = IterateWhile.words v (stepFn v) ∧ e = [])
          tRound
          (cS * (v.length + 1) ^ dS + vp.length + 7 * v.length + 2 * (stepFn v).length +
            6 * kS + 44) := by
        refine ((IterateWhile.transformsTapes_prepareRound (k := kS) true vp v).seq_eq honWords).imp
          (fun _ _ h => h) (fun _ _ _ _ _ ⟨h', he⟩ => ⟨h', by simp [he]⟩) ?_ (by omega)
        have : tRound = cS * (L + 1) ^ dS + 10 * L + 22 := by
          simp [tRound, polyRound, L]
        omega
      obtain ⟨ws', emitted, hrun, ⟨rfl, rfl⟩, _⟩ :=
        transformsTapes_iff_runFrom.mp hrb inp (IterateWhile.words vp v) [] rfl
      simpa using hrun
    -- Main induction on remaining depth `rem`
    have hD_eq : D = p.eval (enc a).length := rfl
    have hloop_ind : ∀ (inp : List Bool) (rem : ℕ) (u vp : List Bool),
        u.length + rem = D → vp.length ≤ L → T (a, u) = true →
        (∀ final ∈ (treeLoopCTM roundBody).runList ((rem + 1) * (tRound + 1))
            (wordsCfg inp (some (.inr ())) (IterateWhile.words vp (nodeWord x u rem)) []),
          final.Halted) ∧
        ((treeLoopCTM roundBody).runList ((rem + 1) * (tRound + 1))
            (wordsCfg inp (some (.inr ())) (IterateWhile.words vp (nodeWord x u rem)) [])).length =
          subtreeLeaves T a u rem := by
      intro inp rem
      induction rem with
      | zero =>
        intro u vp _ _ hlive
        have hnw : nodeWord x u 0 = [] := by simp [nodeWord]
        rw [hnw, zero_add, one_mul, treeLoopCTM_runList_inr_nil]
        refine ⟨fun final hf => ?_, by simp [subtreeLeaves_zero, hlive]⟩
        simp only [List.mem_singleton] at hf
        subst hf; rfl
      | succ rem ih =>
        intro u vp hlen hvp hlive
        have hlt : u.length < D := by omega
        have hnw : nodeWord x u (rem + 1) =
            (T (a, u ++ [false]) && T (a, u ++ [true])) :: encNode (x, (u, rem + 1)) := by
          simp only [nodeWord, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          change (check (enc a) (u ++ [false]) && check (enc a) (u ++ [true])) :: _ = _
          rw [hcheck_eq, hcheck_eq]
        have hstep_eval (flag : Bool) :
            stepFn (flag :: encNode (x, (u, rem + 1))) =
              nodeWord x (u ++ [if flag then true else !(T (a, u ++ [false]))]) rem := by
          simp only [stepFn, List.headD_cons, List.tail_cons, DNode.decode_enc, Nat.add_sub_cancel]
          change nodeWord x (u ++ [if flag = true then true else !check (enc a) (u ++ [false])])
            rem = _
          rw [hcheck_eq]
        have hfuel : (rem + 1 + 1) * (tRound + 1) = (tRound + (rem + 1) * (tRound + 1)) + 1 := by
          ring
        rw [hnw, hfuel]
        cases hL_val : T (a, u ++ [false]) <;> cases hR_val : T (a, u ++ [true])
        · -- Both false: impossible by `IsPrunedTree`
          exfalso
          rcases ((hpruned a).2 u hlt).1 hlive with h | h <;> simp_all
        · -- Left false, right true: 1 branch to `u ++ [true]`
          simp only [Bool.false_and]
          rw [treeLoopCTM_runList_inr_false]
          have hchild := ih (u ++ [true]) (false :: encNode (x, (u, rem + 1)))
            (by simp; omega) (hlen_node false u (rem + 1) hlen) hR_val
          have hstep_val : stepFn (false :: encNode (x, (u, rem + 1))) =
              nodeWord x (u ++ [true]) rem := by
            rw [hstep_eval]; simp [hL_val]
          have hrun := hround_run inp vp (false :: encNode (x, (u, rem + 1))) hvp
            (hlen_node false u (rem + 1) hlen)
            (hstep_val ▸ hlen_nodeWord (u ++ [true]) rem (by simp; omega))
          rw [hstep_val] at hrun
          have hbody := treeLoopCTM_runList_of_body_halts roundBody
            (wordsCfg inp (some roundBody.q₀)
              (IterateWhile.words vp (false :: encNode (x, (u, rem + 1)))) [])
            tRound ((rem + 1) * (tRound + 1)) (by simp) (by rw [hrun]; rfl)
            (by rw [hrun, withState_wordsCfg]; exact hchild.1)
          rw [mapState_wordsCfg, Option.map_some] at hbody
          rw [hbody, hrun, withState_wordsCfg]
          refine ⟨hchild.1, ?_⟩
          rw [hchild.2, subtreeLeaves_succ,
            subtreeLeaves_eq_zero_of_dead hpruned a rem (u ++ [false])
              (by rw [← hD_eq]; simp; omega) hL_val,
            Nat.zero_add]
        · -- Left true, right false: 1 branch to `u ++ [false]`
          simp only [Bool.true_and]
          rw [treeLoopCTM_runList_inr_false]
          have hchild := ih (u ++ [false]) (false :: encNode (x, (u, rem + 1)))
            (by simp; omega) (hlen_node false u (rem + 1) hlen) hL_val
          have hstep_val : stepFn (false :: encNode (x, (u, rem + 1))) =
              nodeWord x (u ++ [false]) rem := by
            rw [hstep_eval]; simp [hL_val]
          have hrun := hround_run inp vp (false :: encNode (x, (u, rem + 1))) hvp
            (hlen_node false u (rem + 1) hlen)
            (hstep_val ▸ hlen_nodeWord (u ++ [false]) rem (by simp; omega))
          rw [hstep_val] at hrun
          have hbody := treeLoopCTM_runList_of_body_halts roundBody
            (wordsCfg inp (some roundBody.q₀)
              (IterateWhile.words vp (false :: encNode (x, (u, rem + 1)))) [])
            tRound ((rem + 1) * (tRound + 1)) (by simp) (by rw [hrun]; rfl)
            (by rw [hrun, withState_wordsCfg]; exact hchild.1)
          rw [mapState_wordsCfg, Option.map_some] at hbody
          rw [hbody, hrun, withState_wordsCfg]
          refine ⟨hchild.1, ?_⟩
          rw [hchild.2, subtreeLeaves_succ,
            subtreeLeaves_eq_zero_of_dead hpruned a rem (u ++ [true])
              (by rw [← hD_eq]; simp; omega) hR_val,
            Nat.add_zero]
        · -- Both true: 2 branches to `u ++ [false]` and `u ++ [true]`
          simp only [Bool.true_and]
          rw [treeLoopCTM_runList_inr_true]
          have hchild0 := ih (u ++ [false]) (false :: encNode (x, (u, rem + 1)))
            (by simp; omega) (hlen_node false u (rem + 1) hlen) hL_val
          have hchild1 := ih (u ++ [true]) (true :: encNode (x, (u, rem + 1)))
            (by simp; omega) (hlen_node true u (rem + 1) hlen) hR_val
          have hstep0 : stepFn (false :: encNode (x, (u, rem + 1))) =
              nodeWord x (u ++ [false]) rem := by
            rw [hstep_eval]; simp [hL_val]
          have hstep1 : stepFn (true :: encNode (x, (u, rem + 1))) =
              nodeWord x (u ++ [true]) rem := by
            rw [hstep_eval]; simp
          have hrun0 := hround_run inp vp (false :: encNode (x, (u, rem + 1))) hvp
            (hlen_node false u (rem + 1) hlen)
            (hstep0 ▸ hlen_nodeWord (u ++ [false]) rem (by simp; omega))
          have hrun1 := hround_run inp vp (true :: encNode (x, (u, rem + 1))) hvp
            (hlen_node true u (rem + 1) hlen)
            (hstep1 ▸ hlen_nodeWord (u ++ [true]) rem (by simp; omega))
          rw [hstep0] at hrun0
          rw [hstep1] at hrun1
          have hbody0 := treeLoopCTM_runList_of_body_halts roundBody
            (wordsCfg inp (some roundBody.q₀)
              (IterateWhile.words vp (false :: encNode (x, (u, rem + 1)))) [])
            tRound ((rem + 1) * (tRound + 1)) (by simp) (by rw [hrun0]; rfl)
            (by rw [hrun0, withState_wordsCfg]; exact hchild0.1)
          have hbody1 := treeLoopCTM_runList_of_body_halts roundBody
            (wordsCfg inp (some roundBody.q₀)
              (IterateWhile.words vp (true :: encNode (x, (u, rem + 1)))) [])
            tRound ((rem + 1) * (tRound + 1)) (by simp) (by rw [hrun1]; rfl)
            (by rw [hrun1, withState_wordsCfg]; exact hchild1.1)
          rw [mapState_wordsCfg, Option.map_some] at hbody0 hbody1
          rw [hbody0, hbody1, hrun0, hrun1, withState_wordsCfg, withState_wordsCfg]
          refine ⟨fun final hf => ?_, ?_⟩
          · rcases List.mem_append.mp hf with hf0 | hf1
            · exact hchild0.1 final hf0
            · exact hchild1.1 final hf1
          · rw [List.length_append, hchild0.2, hchild1.2, subtreeLeaves_succ]
    -- Now connect `initTM`, `loadWord`, and `treeLoopCTM roundBody`
    have hinit_tidy : initTM.ComputesTidilyInTimeAndSpace x (initFn x) tI tI := by
      simpa [tI, polyInit, n] using hinitTM x
    have hinit_run : initTM.runFrom (Cfg.init initTM.q₀ x) tI =
        wordsCfg x none (fun _ => []) (initFn x) := by
      obtain ⟨ws', emitted, hrun, ⟨rfl, rfl⟩, _⟩ :=
        transformsTapes_iff_runFrom.mp hinit_tidy x (fun _ => []) [] ⟨rfl, rfl⟩
      rw [Cfg.init_eq_wordsCfg]
      simpa using hrun
    have hinit_halt : (ofDeterministic initTM).HaltsWithin tI
        ((ofDeterministic initTM).initialConfig x).tapes := by
      rw [haltsWithin_ofDeterministic_iff]
      change (initTM.runFrom (Cfg.init initTM.q₀ x) tI).Halted
      rw [hinit_run]; rfl
    have hinit_list : (ofDeterministic initTM).runList tI
        ((ofDeterministic initTM).initialConfig x).tapes =
        [wordsCfg x none (fun _ => []) (initFn x)] := by
      rw [runList_ofDeterministic]
      change [initTM.runFrom (Cfg.init initTM.q₀ x) tI] = _
      rw [hinit_run]
    -- Phase 2: `loopStage` on `v0 := initFn x = nodeWord x [] D`
    set v0 := initFn x
    have hv0_len : v0.length ≤ L := hlen_nodeWord [] D (by simp)
    have hload_tr : TransformsTapes (loadWord Bool (IterateWhile.nextTape kS))
        (fun inp ws => inp = v0 ∧ ws = fun _ => [])
        (fun _ _ ws' e => ws' = IterateWhile.words [] v0 ∧ e = [])
        tLoad (2 * v0.length + (kS + 1 + 2) + 3) := by
      refine ((transformsTapes_loadWord (IterateWhile.nextTape kS) v0).imp
        (fun _ _ ⟨hin, hws⟩ => ⟨hin, by rw [hws]⟩)
        (fun _ _ _ _ ⟨_, hws⟩ ⟨h', he⟩ => ⟨by rw [h', hws, IterateWhile.words_nil_cur], he⟩)
        ?_ le_rfl)
      have : tLoad = 3 * L + 6 := by simp [tLoad, polyLoad, L]
      omega
    have hload_run : (loadWord Bool (IterateWhile.nextTape kS)).runFrom
        (Cfg.init (loadWord Bool (IterateWhile.nextTape kS)).q₀ v0) tLoad =
        wordsCfg v0 none (IterateWhile.words [] v0) [] := by
      obtain ⟨ws', emitted, hrun, ⟨rfl, rfl⟩, _⟩ :=
        transformsTapes_iff_runFrom.mp hload_tr v0 (fun _ => []) [] ⟨rfl, rfl⟩
      rw [Cfg.init_eq_wordsCfg]
      simpa using hrun
    have hloop_root := hloop_ind v0 D [] [] (by simp) (by simp) (hpruned a).1
    have hloop_halts : (treeLoopCTM roundBody).HaltsWithin tLoop
        (wordsCfg v0 (some (.inr ())) (IterateWhile.words [] v0) []) := by
      rw [htLoop_eq]
      exact haltsWithin_of_halted _
        (nonblocking_treeLoopCTM roundBody).actions_ne_nil _ _ hloop_root.1
    have hload_halts :
        (ofDeterministic (loadWord Bool (IterateWhile.nextTape kS))).HaltsWithin tLoad
          ((ofDeterministic
            (loadWord Bool (IterateWhile.nextTape kS))).initialConfig v0).tapes := by
      rw [haltsWithin_ofDeterministic_iff]
      change ((loadWord Bool (IterateWhile.nextTape kS)).runFrom
        (Cfg.init (loadWord Bool (IterateWhile.nextTape kS)).q₀ v0) tLoad).Halted
      rw [hload_run]; rfl
    have hload_list : (ofDeterministic (loadWord Bool (IterateWhile.nextTape kS))).runList tLoad
        ((ofDeterministic (loadWord Bool (IterateWhile.nextTape kS))).initialConfig v0).tapes =
        [wordsCfg v0 none (IterateWhile.words [] v0) []] := by
      rw [runList_ofDeterministic]
      change [(loadWord Bool (IterateWhile.nextTape kS)).runFrom
        (Cfg.init (loadWord Bool (IterateWhile.nextTape kS)).q₀ v0) tLoad] = _
      rw [hload_run]
    have hstage_halts : loopStage.HaltsWithin tSecond (loopStage.initialConfig v0).tapes := by
      rw [htSecond_eq]
      exact HaltsWithin.seq (nonblocking_ofDeterministic _) (nonblocking_treeLoopCTM roundBody)
        ((ofDeterministic (loadWord Bool (IterateWhile.nextTape kS))).initialConfig v0)
        tLoad tLoop hload_halts fun res hres => by
          rw [hload_list, List.mem_singleton] at hres
          subst hres
          simpa [treeLoopCTM] using hloop_halts
    have hstage_list_len :
        (loopStage.runList tSecond (loopStage.initialConfig v0).tapes).length =
          Complexity.acceptCount T a D := by
      rw [htSecond_eq]
      change (MultiTapeCTM.runList
        (MultiTapeMachine.seq (ofDeterministic (loadWord Bool (IterateWhile.nextTape kS)))
          (treeLoopCTM roundBody)) (tLoad + tLoop)
        (MultiTapeMachine.Sequential.left (treeLoopCTM roundBody)
          ((ofDeterministic (loadWord Bool (IterateWhile.nextTape kS))).initialConfig
            v0)).tapes).length = _
      rw [runList_seq _ _ _ tLoad tLoop hload_halts (fun res hres => by
        rw [hload_list, List.mem_singleton] at hres
        subst hres
        simpa [treeLoopCTM] using hloop_halts)]
      rw [hload_list, List.flatMap_singleton, withState_wordsCfg, List.length_map, htLoop_eq]
      exact hloop_root.2.trans (subtreeLeaves_nil_eq_acceptCount T a D)
    have hsecond_all : ∀ result ∈ (ofDeterministic initTM).runList tI
        ((ofDeterministic initTM).initialConfig x).tapes,
        loopStage.HaltsWithin tSecond (loopStage.initialConfig result.output).tapes := by
      intro result hres
      rw [hinit_list, List.mem_singleton] at hres
      subst hres
      simpa [wordsCfg] using hstage_halts
    have hfinal_halts : machine.HaltsWithin (clock.eval n)
        (Cfg.init machine.initial x) := by
      rw [hclock_eq]
      exact HaltsWithin.comp (ofDeterministic initTM) loopStage
        (nonblocking_ofDeterministic initTM)
        ((nonblocking_ofDeterministic _).seq (nonblocking_treeLoopCTM roundBody))
        true x tI tSecond hinit_halt hsecond_all
    refine ⟨hfinal_halts, ?_⟩
    have hbr_eq_card : machine.branchCount (fun _ => true) (clock.eval n)
        (Cfg.init machine.initial x) =
        (machine.branches (clock.eval n) (Cfg.init machine.initial x)).card := by
      unfold branchCount
      have hfil : ∀ choices ∈ machine.branches (clock.eval n) (Cfg.init machine.initial x),
          (machine.runBranch (Cfg.init machine.initial x) choices).any (fun _ => true) = true := by
        intro choices hc
        obtain ⟨_, final, hrun, _⟩ := (machine.mem_branches_iff _ _ _).mp hc
        rw [hrun]; rfl
      rw [Finset.filter_true_of_mem hfil]
    rw [← hbr_eq_card, hclock_eq]
    have hbc := branchCount_comp (ofDeterministic initTM) loopStage
      (nonblocking_ofDeterministic initTM)
      ((nonblocking_ofDeterministic _).seq (nonblocking_treeLoopCTM roundBody))
      true x tI tSecond hinit_halt hsecond_all (fun _ => true)
    change machine.branchCount (fun _ => true) (tI + (tI + 4 + tSecond))
        (machine.initialConfig x).tapes - 1 = f a
    rw [hbc, hinit_list, List.map_singleton, List.sum_singleton]
    change loopStage.branchCount (fun _ => true) tSecond (loopStage.initialConfig v0).tapes - 1 =
      f a
    rw [hstage_halts.branchCount_eq_countP, List.countP_true, hstage_list_len]
    exact hcount a

/-- Native `TotP` (nonblocking polynomial-time counting Turing machines) coincides exactly with the
pruned binary tree characterization `TotPTree`. -/
theorem TotP_eq_TotPTree (enc : α ↪ List Bool) : TotP enc = TotPTree enc :=
  Set.Subset.antisymm (TotP_subset_TotPTree enc) (TotPTree_subset_TotP enc)

end CslibFrontier.Complexity
