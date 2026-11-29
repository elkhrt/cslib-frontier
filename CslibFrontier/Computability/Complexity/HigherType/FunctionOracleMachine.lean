/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly
public import CslibFrontier.Computability.Complexity.NatCodec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic function-oracle machines with output-length-dependent costs

This module formalizes deterministic function-oracle machines querying total oracles
`f : ℕ → ℕ` with output-length-dependent query step costs. Each machine
`Cslib.Complexity.HigherType.FunctionOracleMachine` carries an encoded state space `State`
whose initialization, transition, and oracle-resumption maps are certified polynomial-time
multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`).

During execution, internal transitions charge state and output lengths, and every oracle query
`arg` returning `ans = f arg` incurs the output-length-dependent charge `ans.size + 1` together
with the query and state encoding lengths. This operational cost model is polynomially equivalent
to summed multi-tape Turing step counts plus oracle answer lengths
(`FunctionOracleMachine.ComputesInCost.exists_turingTime_secondOrderPoly`).

## Main definitions

* `Cslib.Complexity.HigherType.smash`: Cobham's smash operation `x # y = 2 ^ (x.size * y.size)`.
* `Cslib.Complexity.HigherType.OracleAction`, `Cslib.Complexity.HigherType.encOracleAction`:
  transition outcomes (halt, internal step, oracle query) and their binary encoding.
* `Cslib.Complexity.HigherType.FunctionOracleMachine`: deterministic function-oracle machines.
* `Cslib.Complexity.HigherType.RunState`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.stepRunState`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.runFrom`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.run`: clocked operational execution.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.ComputesInCost`: type-2 computation within
  a second-order polynomial cost bound `P(|f|, |x|)`.

## Main results

* `Cslib.Complexity.HigherType.computableInPolyTime_smash`,
  `Cslib.Complexity.HigherType.computableInPolyTime_binary_unpair`: polynomial-time certificates
  for Cobham's smash and binary Cantor unpairing.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.costInvariant_run`: every state, query,
  output, step count, and summed answer cost `(f q).size + 1` stays bounded by total cost.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.runFrom_congr`: oracle locality.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.ComputesInCost.dynamic_bound`: dynamic
  polynomial bound in terms of the maximum oracle answer received so far.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.ComputesInCost`:
  summed multi-tape Turing execution time equivalence
  (`exists_turingTime_secondOrderPoly`).
-/

public section

namespace Cslib.Complexity.HigherType

open Turing Turing.MultiTapeTM Cslib.Complexity

/-- Binary encoding length of a natural number equals `Nat.size`. -/
@[simp]
theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- Cobham's smash operation `x # y = 2 ^ (x.size * y.size)`. -/
def smash (x y : ℕ) : ℕ := 2 ^ (x.size * y.size)

theorem size_smash (x y : ℕ) : (smash x y).size = x.size * y.size + 1 := by
  rw [smash, Nat.size_eq_log_two_add_one (Nat.pow_pos two_pos).ne', Nat.log_pow Nat.one_lt_two]

/-- Cobham's smash operation is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_smash :
    ComputableInPolyTime (fun p : ℕ × ℕ => smash p.1 p.2) (encPair encNat encNat) encNat := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size) (encPair encNat encNat) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.fst encNat encNat)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2.size) (encPair encNat encNat) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encNat encNat)
  have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size * p.2.size)
      (encPair encNat encNat) encUnary :=
    ComputableInPolyTime.unary_mul.comp (h1.prod h2)
  exact ComputableInPolyTime.binary_two_pow.comp hmul

/-- Inverse Cantor pairing `Nat.unpair` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_binary_unpair :
    ComputableInPolyTime Nat.unpair encNat (encPair encNat encNat) := by
  have hs : ComputableInPolyTime Nat.sqrt encNat encNat := ComputableInPolyTime.binary_sqrt
  have hs2 : ComputableInPolyTime (fun n : ℕ => n.sqrt * n.sqrt) encNat encNat :=
    ComputableInPolyTime.binary_mul' hs hs
  have hrem : ComputableInPolyTime (fun n : ℕ => n - n.sqrt * n.sqrt) encNat encNat :=
    ComputableInPolyTime.binary_sub' ComputableInPolyTime.id' hs2
  have hcond : ComputableInPolyTime (fun n : ℕ => decide (n - n.sqrt * n.sqrt < n.sqrt))
      encNat encBool :=
    ComputableInPolyTime.binary_lt' hrem hs
  have hthen : ComputableInPolyTime (fun n : ℕ => (n - n.sqrt * n.sqrt, n.sqrt))
      encNat (encPair encNat encNat) :=
    hrem.prod hs
  have helse : ComputableInPolyTime (fun n : ℕ => (n.sqrt, n - n.sqrt * n.sqrt - n.sqrt))
      encNat (encPair encNat encNat) :=
    hs.prod (ComputableInPolyTime.binary_sub' hrem hs)
  have hite := ComputableInPolyTime.ite' hcond hthen helse
  refine hite.of_enc_eq fun n => congrArg (encPair encNat encNat) ?_
  simp only [Nat.unpair, decide_eq_true_eq]

/-- `a ≤ Nat.pair a b`. -/
theorem left_le_pair (a b : ℕ) : a ≤ Nat.pair a b := by
  rw [Nat.pair]
  split <;> omega

/-- `b ≤ Nat.pair a b`. -/
theorem right_le_pair (a b : ℕ) : b ≤ Nat.pair a b := by
  rw [Nat.pair]
  split
  · rename_i h
    have hb : 1 ≤ b := by omega
    nlinarith
  · omega

/-- Transition outcome of a deterministic function-oracle machine. -/
inductive OracleAction (State : Type) where
  /-- Halt and output a natural number. -/
  | halt (output : ℕ)
  /-- Perform an internal transition to `next`. -/
  | compute (next : State)
  /-- Query the oracle on `arg` and suspend in state `resume` until the reply arrives. -/
  | query (arg : ℕ) (resume : State)
  deriving DecidableEq

/-- Sum representation of `OracleAction State` used for polynomial-time encoding. -/
def OracleAction.toSum {State : Type} : OracleAction State → ℕ ⊕ (State ⊕ (ℕ × State))
  | .halt out => .inl out
  | .compute next => .inr (.inl next)
  | .query arg r => .inr (.inr (arg, r))

/-- Inverse of `OracleAction.toSum`. -/
def OracleAction.ofSum {State : Type} : ℕ ⊕ (State ⊕ (ℕ × State)) → OracleAction State
  | .inl out => .halt out
  | .inr (.inl next) => .compute next
  | .inr (.inr (arg, r)) => .query arg r

@[simp]
theorem OracleAction.ofSum_toSum {State : Type} (a : OracleAction State) :
    OracleAction.ofSum a.toSum = a := by
  cases a <;> rfl

@[simp]
theorem OracleAction.toSum_ofSum {State : Type} (x : ℕ ⊕ (State ⊕ (ℕ × State))) :
    (OracleAction.ofSum x).toSum = x := by
  rcases x with _ | _ | ⟨_, _⟩ <;> rfl

/-- Binary encoding of `OracleAction State`: tag `false` + binary `output` for `.halt`,
`true :: false` + `encState next` for `.compute`, and `true :: true` + framed pair `(arg, resume)`
for `.query`. -/
def encOracleAction {State : Type} (encState : State ↪ List Bool) :
    OracleAction State ↪ List Bool :=
  ⟨fun a => encSum encNat (encSum encState (encPair encNat encState)) a.toSum, fun a b h => by
    have h' := (encSum encNat (encSum encState (encPair encNat encState))).injective h
    have := congrArg OracleAction.ofSum h'
    simpa only [OracleAction.ofSum_toSum] using this⟩

theorem computableInPolyTime_oracleAction_toSum {State : Type} (encState : State ↪ List Bool) :
    ComputableInPolyTime (OracleAction.toSum (State := State))
      (encOracleAction encState) (encSum encNat (encSum encState (encPair encNat encState))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_oracleAction_ofSum {State : Type} (encState : State ↪ List Bool) :
    ComputableInPolyTime (OracleAction.ofSum (State := State))
      (encSum encNat (encSum encState (encPair encNat encState))) (encOracleAction encState) :=
  ComputableInPolyTime.of_eq fun x => by
    change encSum encNat (encSum encState (encPair encNat encState))
      (OracleAction.ofSum x).toSum = _
    rw [OracleAction.toSum_ofSum]

theorem computableInPolyTime_oracleAction_halt {α State : Type} {encIn : α ↪ List Bool}
    {encState : State ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => OracleAction.halt (State := State) (f a))
      encIn (encOracleAction encState) :=
  (computableInPolyTime_oracleAction_ofSum encState).comp
    ((ComputableInPolyTime.sumInl encNat (encSum encState (encPair encNat encState))).comp hf)

theorem computableInPolyTime_oracleAction_compute {α State : Type} {encIn : α ↪ List Bool}
    {encState : State ↪ List Bool} {f : α → State}
    (hf : ComputableInPolyTime f encIn encState) :
    ComputableInPolyTime (fun a => OracleAction.compute (f a))
      encIn (encOracleAction encState) :=
  (computableInPolyTime_oracleAction_ofSum encState).comp
    ((ComputableInPolyTime.sumInr encNat (encSum encState (encPair encNat encState))).comp
      ((ComputableInPolyTime.sumInl encState (encPair encNat encState)).comp hf))

theorem computableInPolyTime_oracleAction_query {α State : Type} {encIn : α ↪ List Bool}
    {encState : State ↪ List Bool} {arg : α → ℕ} {res : α → State}
    (harg : ComputableInPolyTime arg encIn encNat)
    (hres : ComputableInPolyTime res encIn encState) :
    ComputableInPolyTime (fun a => OracleAction.query (arg a) (res a))
      encIn (encOracleAction encState) :=
  (computableInPolyTime_oracleAction_ofSum encState).comp
    ((ComputableInPolyTime.sumInr encNat (encSum encState (encPair encNat encState))).comp
      ((ComputableInPolyTime.sumInr encState (encPair encNat encState)).comp (harg.prod hres)))

/-- Eliminate a computed `OracleAction State` while retaining a captured input `γ` in polynomial
time. -/
theorem computableInPolyTime_oracleAction_elim {γ State δ : Type}
    {encIn : γ ↪ List Bool} {encState : State ↪ List Bool} {encOut : δ ↪ List Bool}
    {act : γ → OracleAction State}
    {onHalt : γ → ℕ → δ} {onCompute : γ → State → δ} {onQuery : γ → ℕ → State → δ}
    (hact : ComputableInPolyTime act encIn (encOracleAction encState))
    (hhalt : ComputableInPolyTime (fun p : γ × ℕ => onHalt p.1 p.2)
      (encPair encIn encNat) encOut)
    (hcomp : ComputableInPolyTime (fun p : γ × State => onCompute p.1 p.2)
      (encPair encIn encState) encOut)
    (hquery : ComputableInPolyTime (fun p : γ × (ℕ × State) => onQuery p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encNat encState)) encOut) :
    ComputableInPolyTime
      (fun g => match act g with
        | .halt out => onHalt g out
        | .compute next => onCompute g next
        | .query q r => onQuery g q r)
      encIn encOut := by
  have hsum := (computableInPolyTime_oracleAction_toSum encState).comp hact
  let rightFn : γ → State ⊕ (ℕ × State) → δ :=
    fun g s => s.elim (onCompute g) (fun qr => onQuery g qr.1 qr.2)
  have hinner : ComputableInPolyTime (fun p : γ × (State ⊕ (ℕ × State)) => rightFn p.1 p.2)
      (encPair encIn (encSum encState (encPair encNat encState))) encOut :=
    ComputableInPolyTime.sumElimSnd
      (left := onCompute) (right := fun g (qr : ℕ × State) => onQuery g qr.1 qr.2) hcomp hquery
  have houter := ComputableInPolyTime.sumElimWithInput
    (left := onHalt) (right := rightFn) hsum hhalt hinner
  refine houter.of_enc_eq fun g => ?_
  cases h : act g <;> simp only [Function.comp_def, h, rightFn, OracleAction.toSum, Sum.elim_inl,
    Sum.elim_inr]

/-- A deterministic function-oracle machine querying an oracle `f : ℕ → ℕ`. Its initialization,
transition, and oracle-resume functions are certified polynomial-time multi-tape Turing machines
over `encState`. -/
structure FunctionOracleMachine (State : Type) where
  /-- Binary encoding of machine configurations. -/
  encState : State ↪ List Bool
  /-- Map an input `x : ℕ` to the initial machine state. -/
  init : ℕ → State
  /-- Deterministic transition from a state: halt, internal step, or oracle query. -/
  step : State → OracleAction State
  /-- Incorporate an oracle answer `ans : ℕ` into a suspended state `resume`. -/
  resume : State → ℕ → State
  /-- Polynomial-time multi-tape Turing certificate for `init`. -/
  init_poly : ComputableInPolyTime init encNat encState
  /-- Polynomial-time multi-tape Turing certificate for `step`. -/
  step_poly : ComputableInPolyTime step encState (encOracleAction encState)
  /-- Polynomial-time multi-tape Turing certificate for `resume`. -/
  resume_poly : ComputableInPolyTime (fun p : State × ℕ => resume p.1 p.2)
    (encPair encState encNat) encState

/-- Execution trace record of a `FunctionOracleMachine`: active state or halted output, transition
count, accumulated operational cost, and chronological list of oracle queries issued. -/
structure RunState (State : Type) where
  /-- Active machine state (`Sum.inl s`) or halted output value (`Sum.inr out`). -/
  current : State ⊕ ℕ
  /-- Number of machine transitions executed so far. -/
  steps : ℕ
  /-- Accumulated operational cost (charging state/query sizes and `(f q).size + 1` per query). -/
  cost : ℕ
  /-- Chronological list of oracle queries issued so far. -/
  queries : List ℕ
  deriving DecidableEq

namespace FunctionOracleMachine

variable {State : Type}

/-- Initial execution state of `M` on input `x`, charging `x.size + |init x| + 1`. -/
@[expose] def initialRunState (M : FunctionOracleMachine State) (x : ℕ) : RunState State :=
  { current := .inl (M.init x)
    steps := 0
    cost := x.size + (M.encState (M.init x)).length + 1
    queries := [] }

/-- Execute one transition of `M` with oracle `f`. Ordinary steps charge state and successor
lengths; oracle queries `q` additionally incur the output-length-dependent charge `(f q).size + 1`
plus the resumed state length. Halted configurations are fixed points. -/
@[expose] def stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : RunState State :=
  match rs.current with
  | .inr _ => rs
  | .inl s =>
    let slen := (M.encState s).length
    match M.step s with
    | .halt out =>
      { current := .inr out
        steps := rs.steps + 1
        cost := rs.cost + slen + out.size + 1
        queries := rs.queries }
    | .compute next =>
      { current := .inl next
        steps := rs.steps + 1
        cost := rs.cost + slen + (M.encState next).length + 1
        queries := rs.queries }
    | .query arg r =>
      let ans := f arg
      let next := M.resume r ans
      { current := .inl next
        steps := rs.steps + 1
        cost := rs.cost + slen + arg.size + (M.encState r).length + ans.size +
          (M.encState next).length + 1
        queries := rs.queries ++ [arg] }

/-- Run `M` against oracle `f` for `fuel` steps starting from `rs`. -/
@[expose] def runFrom (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    (rs : RunState State) : RunState State :=
  (M.stepRunState f)^[fuel] rs

/-- Run `M` against oracle `f` on input `x` for `fuel` steps. -/
@[expose] def run (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) : RunState State :=
  M.runFrom f fuel (M.initialRunState x)

@[simp]
theorem runFrom_zero (M : FunctionOracleMachine State) (f : ℕ → ℕ) (rs : RunState State) :
    M.runFrom f 0 rs = rs := by rfl

theorem runFrom_succ (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    (rs : RunState State) :
    M.runFrom f (fuel + 1) rs = M.stepRunState f (M.runFrom f fuel rs) := by
  simp only [runFrom, Function.iterate_succ_apply']

theorem runFrom_succ' (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    (rs : RunState State) :
    M.runFrom f (fuel + 1) rs = M.runFrom f fuel (M.stepRunState f rs) := by
  simp only [runFrom, Function.iterate_succ_apply]

theorem runFrom_add (M : FunctionOracleMachine State) (f : ℕ → ℕ) (a b : ℕ)
    (rs : RunState State) :
    M.runFrom f (a + b) rs = M.runFrom f b (M.runFrom f a rs) := by
  rw [runFrom, runFrom, runFrom, Nat.add_comm, Function.iterate_add_apply]

theorem run_succ (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) :
    M.run f (fuel + 1) x = M.stepRunState f (M.run f fuel x) :=
  M.runFrom_succ f fuel (M.initialRunState x)

@[simp]
theorem stepRunState_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {out : ℕ} (h : rs.current = .inr out) :
    M.stepRunState f rs = rs := by
  simp only [stepRunState, h]

theorem stepRunState_halt (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {s : State} {out : ℕ}
    (hcur : rs.current = .inl s) (hact : M.step s = .halt out) :
    M.stepRunState f rs =
      { current := .inr out
        steps := rs.steps + 1
        cost := rs.cost + (M.encState s).length + out.size + 1
        queries := rs.queries } := by
  simp only [stepRunState, hcur, hact]

theorem stepRunState_compute (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {s next : State}
    (hcur : rs.current = .inl s) (hact : M.step s = .compute next) :
    M.stepRunState f rs =
      { current := .inl next
        steps := rs.steps + 1
        cost := rs.cost + (M.encState s).length + (M.encState next).length + 1
        queries := rs.queries } := by
  simp only [stepRunState, hcur, hact]

theorem stepRunState_query (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {s r : State} {arg : ℕ}
    (hcur : rs.current = .inl s) (hact : M.step s = .query arg r) :
    M.stepRunState f rs =
      { current := .inl (M.resume r (f arg))
        steps := rs.steps + 1
        cost := rs.cost + (M.encState s).length + arg.size + (M.encState r).length +
          (f arg).size + (M.encState (M.resume r (f arg))).length + 1
        queries := rs.queries ++ [arg] } := by
  simp only [stepRunState, hcur, hact]

theorem runFrom_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    {rs : RunState State} {out : ℕ} (h : rs.current = .inr out) :
    M.runFrom f fuel rs = rs := by
  induction fuel with
  | zero => rfl
  | succ k ih => rw [runFrom_succ, ih, stepRunState_halted M f h]

theorem run_eq_of_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ) {x fuel₁ fuel₂ out : ℕ}
    (h₁ : (M.run f fuel₁ x).current = .inr out) (hle : fuel₁ ≤ fuel₂) :
    M.run f fuel₂ x = M.run f fuel₁ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run, runFrom_add, ← run, runFrom_halted M f k h₁]

theorem cost_le_stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : rs.cost ≤ (M.stepRunState f rs).cost := by
  cases hcur : rs.current with
  | inr out => rw [stepRunState_halted M f hcur]
  | inl s =>
    cases hact : M.step s with
    | halt out => rw [stepRunState_halt M f hcur hact]; dsimp only; omega
    | compute next => rw [stepRunState_compute M f hcur hact]; dsimp only; omega
    | query arg r => rw [stepRunState_query M f hcur hact]; dsimp only; omega

theorem cost_mono_runFrom (M : FunctionOracleMachine State) (f : ℕ → ℕ) {a b : ℕ}
    (hab : a ≤ b) (rs : RunState State) :
    (M.runFrom f a rs).cost ≤ (M.runFrom f b rs).cost := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, runFrom_succ]
    exact ih.trans (cost_le_stepRunState M f _)

theorem steps_le_stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : rs.steps ≤ (M.stepRunState f rs).steps := by
  cases hcur : rs.current with
  | inr out => rw [stepRunState_halted M f hcur]
  | inl s =>
    cases hact : M.step s with
    | halt out => rw [stepRunState_halt M f hcur hact]; dsimp only; omega
    | compute next => rw [stepRunState_compute M f hcur hact]; dsimp only; omega
    | query arg r => rw [stepRunState_query M f hcur hact]; dsimp only; omega

theorem queries_prefix_stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : rs.queries <+: (M.stepRunState f rs).queries := by
  cases hcur : rs.current with
  | inr out => rw [stepRunState_halted M f hcur]
  | inl s =>
    cases hact : M.step s with
    | halt out => rw [stepRunState_halt M f hcur hact]
    | compute next => rw [stepRunState_compute M f hcur hact]
    | query arg r => rw [stepRunState_query M f hcur hact]; exact List.prefix_append _ _

theorem queries_prefix_runFrom (M : FunctionOracleMachine State) (f : ℕ → ℕ) {a b : ℕ}
    (hab : a ≤ b) (rs : RunState State) :
    (M.runFrom f a rs).queries <+: (M.runFrom f b rs).queries := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, runFrom_succ]
    exact ih.trans (queries_prefix_stepRunState M f _)

/-- Operational cost invariants preserved across every step of `M.run f fuel x`. -/
structure CostInvariant (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : Prop where
  /-- Current active state or halted output has bit-length at most `rs.cost`. -/
  current_le : rs.current.elim (fun s => (M.encState s).length) Nat.size ≤ rs.cost
  /-- `rs.steps + 1 ≤ rs.cost`. -/
  steps_le : rs.steps + 1 ≤ rs.cost
  /-- Every query issued so far has bit-length at most `rs.cost`. -/
  query_size_le : ∀ q ∈ rs.queries, q.size ≤ rs.cost
  /-- Sum of output-length-dependent query costs `(f q).size + 1` is at most `rs.cost`. -/
  sum_answer_costs_le : (rs.queries.map fun q => (f q).size + 1).sum ≤ rs.cost
  /-- Number of queries is at most the number of transitions. -/
  queries_length_le : rs.queries.length ≤ rs.steps

theorem costInvariant_initial (M : FunctionOracleMachine State) (f : ℕ → ℕ) (x : ℕ) :
    M.CostInvariant f (M.initialRunState x) where
  current_le := by simp only [initialRunState, Sum.elim_inl]; omega
  steps_le := by simp only [initialRunState]; omega
  query_size_le := by simp [initialRunState]
  sum_answer_costs_le := by simp [initialRunState]
  queries_length_le := by simp [initialRunState]

theorem CostInvariant.step {M : FunctionOracleMachine State} {f : ℕ → ℕ} {rs : RunState State}
    (h : M.CostInvariant f rs) : M.CostInvariant f (M.stepRunState f rs) := by
  cases hcur : rs.current with
  | inr out =>
    rw [stepRunState_halted M f hcur]
    exact h
  | inl s =>
    cases hact : M.step s with
    | halt out =>
      rw [stepRunState_halt M f hcur hact]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Sum.elim_inr]; omega
      · dsimp only; have := h.steps_le; omega
      · intro q hq; exact (h.query_size_le q hq).trans (by dsimp only; omega)
      · exact h.sum_answer_costs_le.trans (by dsimp only; omega)
      · exact h.queries_length_le.trans (Nat.le_succ _)
    | compute next =>
      rw [stepRunState_compute M f hcur hact]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Sum.elim_inl]; omega
      · dsimp only; have := h.steps_le; omega
      · intro q hq; exact (h.query_size_le q hq).trans (by dsimp only; omega)
      · exact h.sum_answer_costs_le.trans (by dsimp only; omega)
      · exact h.queries_length_le.trans (Nat.le_succ _)
    | query arg r =>
      rw [stepRunState_query M f hcur hact]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Sum.elim_inl]; omega
      · dsimp only; have := h.steps_le; omega
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact (h.query_size_le q hq).trans (by dsimp only; omega)
        · dsimp only; omega
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have := h.sum_answer_costs_le
        omega
      · simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ h.queries_length_le

theorem costInvariant_run (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) :
    M.CostInvariant f (M.run f fuel x) := by
  induction fuel with
  | zero => exact costInvariant_initial M f x
  | succ k ih =>
    rw [run_succ]
    exact ih.step

theorem steps_run_eq_of_not_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {fuel x : ℕ} (h : (M.run f fuel x).current.isLeft) :
    (M.run f fuel x).steps = fuel := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    have hprev : (M.run f k x).current.isLeft := by
      cases hcur : (M.run f k x).current with
      | inl _ => rfl
      | inr out =>
        have : M.run f (k + 1) x = M.run f k x := by
          rw [run_succ, stepRunState_halted M f hcur]
        rw [this, hcur] at h
        simp at h
    have hk := ih hprev
    rw [run_succ]
    cases hcur : (M.run f k x).current with
    | inr out => rw [hcur] at hprev; simp at hprev
    | inl s =>
      cases hact : M.step s with
      | halt out => rw [stepRunState_halt M f hcur hact]; dsimp only; omega
      | compute next => rw [stepRunState_compute M f hcur hact]; dsimp only; omega
      | query arg r => rw [stepRunState_query M f hcur hact]; dsimp only; omega

theorem output_size_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) {fuel x out : ℕ}
    (h : (M.run f fuel x).current = .inr out) : out.size ≤ (M.run f fuel x).cost := by
  have hinv := (M.costInvariant_run f fuel x).current_le
  simpa only [h, Sum.elim_inr] using hinv

theorem state_length_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) {fuel x : ℕ}
    {s : State} (h : (M.run f fuel x).current = .inl s) :
    (M.encState s).length ≤ (M.run f fuel x).cost := by
  have hinv := (M.costInvariant_run f fuel x).current_le
  simpa only [h, Sum.elim_inl] using hinv

theorem answer_cost_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) {fuel x q : ℕ}
    (hq : q ∈ (M.run f fuel x).queries) : (f q).size + 1 ≤ (M.run f fuel x).cost := by
  have hsum := (M.costInvariant_run f fuel x).sum_answer_costs_le
  have hmem : (f q).size + 1 ∈ (M.run f fuel x).queries.map (fun q => (f q).size + 1) :=
    List.mem_map_of_mem hq
  exact (List.le_sum_of_mem hmem).trans hsum

/-- **Oracle locality**: if `g` agrees with `f` on every query issued during `M.runFrom f fuel rs`,
then executing `M` against `g` produces the exact same trace, cost, query list, and output. -/
theorem runFrom_congr (M : FunctionOracleMachine State) {f g : ℕ → ℕ} {fuel : ℕ}
    {rs : RunState State} (h : ∀ q ∈ (M.runFrom f fuel rs).queries, g q = f q) :
    M.runFrom g fuel rs = M.runFrom f fuel rs := by
  induction fuel generalizing rs with
  | zero => rfl
  | succ k ih =>
    rw [runFrom_succ', runFrom_succ']
    have hstep : M.stepRunState g rs = M.stepRunState f rs := by
      cases hcur : rs.current with
      | inr out => rw [stepRunState_halted M g hcur, stepRunState_halted M f hcur]
      | inl s =>
        cases hact : M.step s with
        | halt out => rw [stepRunState_halt M g hcur hact, stepRunState_halt M f hcur hact]
        | compute next =>
          rw [stepRunState_compute M g hcur hact, stepRunState_compute M f hcur hact]
        | query arg r =>
          rw [stepRunState_query M g hcur hact, stepRunState_query M f hcur hact]
          have hmem : arg ∈ (M.stepRunState f rs).queries := by
            rw [stepRunState_query M f hcur hact]
            simp only [List.mem_append, List.mem_singleton, or_true]
          have hpref := M.queries_prefix_runFrom f (Nat.zero_le k) (M.stepRunState f rs)
          have harg : arg ∈ (M.runFrom f (k + 1) rs).queries := by
            rw [runFrom_succ']
            exact hpref.subset hmem
          rw [h arg harg]
    rw [hstep]
    exact ih fun q hq => h q (by rwa [runFrom_succ'])

/-- `M` computes the type-2 functional `Φ` within second-order polynomial cost bound `P`: for
every oracle `f : ℕ → ℕ` and input `x : ℕ`, `M` halts with `Φ f x` at total operational cost at
most `P.eval (oracleLength f) x.size`. -/
@[expose] def ComputesInCost (M : FunctionOracleMachine State) (Φ : (ℕ → ℕ) → ℕ → ℕ)
    (P : SecondOrderPoly) : Prop :=
  ∀ f x, ∃ fuel,
    (M.run f fuel x).current = .inr (Φ f x) ∧
    (M.run f fuel x).cost ≤ P.eval (oracleLength f) x.size

/-- Running `M` with fuel equal to the cost bound `P.eval (oracleLength f) x.size` suffices to
halt with `Φ f x` and the same cost bound. -/
theorem computesInCost_iff_run_at_bound (M : FunctionOracleMachine State)
    (Φ : (ℕ → ℕ) → ℕ → ℕ) (P : SecondOrderPoly) :
    M.ComputesInCost Φ P ↔
      ∀ f x,
        let B := P.eval (oracleLength f) x.size
        (M.run f B x).current = .inr (Φ f x) ∧ (M.run f B x).cost ≤ B := by
  constructor
  · intro h f x
    dsimp only
    obtain ⟨fuel, hcur, hcost⟩ := h f x
    set B := P.eval (oracleLength f) x.size
    by_cases hle : fuel ≤ B
    · rw [M.run_eq_of_halted f hcur hle]
      exact ⟨hcur, hcost⟩
    · have hlt : B < fuel := Nat.lt_of_not_ge hle
      cases hBcur : (M.run f B x).current with
      | inl s =>
        exfalso
        have hB : (M.run f B x).current.isLeft := by simp [hBcur]
        have hsteps := M.steps_run_eq_of_not_halted f hB
        have hstep_cost := (M.costInvariant_run f B x).steps_le
        have hmono := M.cost_mono_runFrom f hlt.le (M.initialRunState x)
        change (M.run f B x).cost ≤ (M.run f fuel x).cost at hmono
        omega
      | inr out =>
        have heq := M.run_eq_of_halted f hBcur hlt.le
        rw [heq] at hcur hcost
        exact ⟨hBcur.symm.trans hcur, hcost⟩
  · intro h f x
    exact ⟨P.eval (oracleLength f) x.size, h f x⟩

/-- **Dynamic step-cost bound**: if `M` computes `Φ` in second-order polynomial cost `P`, then
there exist constants `c, d` (depending only on `P`) such that at every step `fuel` of any run on
`(f, x)`, the accumulated cost is bounded by `c * (max M_ans x.size + 1) ^ d`, where `M_ans` is
the maximum bit-length of oracle answers received during those `fuel` steps. -/
theorem ComputesInCost.dynamic_bound {M : FunctionOracleMachine State}
    {Φ : (ℕ → ℕ) → ℕ → ℕ} {P : SecondOrderPoly}
    (hM : M.ComputesInCost Φ P) :
    ∃ c d : ℕ, ∀ f x fuel,
      let rs := M.run f fuel x
      let maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
      rs.cost ≤ c * (max maxAns x.size + 1) ^ d := by
  obtain ⟨c, d, hP⟩ := P.exists_poly_bound_const
  refine ⟨c, d, fun f x fuel => ?_⟩
  set rs := M.run f fuel x
  set maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
  let f' : ℕ → ℕ := fun q => if q ∈ rs.queries then f q else 0
  have hcongr : M.run f' fuel x = rs :=
    M.runFrom_congr (f := f) (g := f') fun q hq => by
      have hq' : q ∈ rs.queries := hq
      simp only [f', hq', ↓reduceIte]
  have hmax_ge : ∀ q ∈ rs.queries, (f q).size ≤ maxAns := by
    have hfold : ∀ (l : List ℕ) (init : ℕ),
        init ≤ l.foldl (fun acc q => max acc (f q).size) init ∧
        ∀ q ∈ l, (f q).size ≤ l.foldl (fun acc q => max acc (f q).size) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro init
        obtain ⟨hinit, hmem⟩ := ih (max init (f a).size)
        refine ⟨(le_max_left _ _).trans hinit, fun q hq => ?_⟩
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact (le_max_right _ _).trans hinit
        · exact hmem q hq
    exact (hfold rs.queries 0).2
  have hlen : ∀ m, oracleLength f' m ≤ maxAns := by
    intro m
    refine (oracleLength_le_iff f' m maxAns).mpr fun q _ => ?_
    dsimp only [f']
    split
    · rename_i hq; exact hmax_ge q hq
    · simp
  obtain ⟨fuel', hcur', hcost'⟩ := hM f' x
  have hcost_le : rs.cost ≤ (M.run f' fuel' x).cost := by
    rw [← hcongr]
    by_cases hle : fuel ≤ fuel'
    · exact M.cost_mono_runFrom f' hle (M.initialRunState x)
    · rw [M.run_eq_of_halted f' hcur' (Nat.le_of_not_ge hle)]
  calc rs.cost
      ≤ (M.run f' fuel' x).cost := hcost_le
    _ ≤ P.eval (oracleLength f') x.size := hcost'
    _ ≤ P.eval (fun _ => maxAns) x.size :=
        P.eval_mono_oracle monotone_const hlen x.size
    _ ≤ c * (max maxAns x.size + 1) ^ d := hP maxAns x.size

/-- Summed multi-tape Turing step cost plus output-length-dependent oracle charges along a run of
`M` with respect to transition time bounds `tStep` and `tResume`. -/
def turingCostFrom (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) : ℕ → RunState State → ℕ
  | 0, _ => 0
  | fuel + 1, rs =>
    let stepCharge :=
      match rs.current with
      | .inr _ => 0
      | .inl s =>
        match M.step s with
        | .halt _ => tStep (M.encState s).length + 1
        | .compute _ => tStep (M.encState s).length + 1
        | .query arg r =>
          tStep (M.encState s).length + ((f arg).size + 1) +
            tResume (encPair M.encState encNat (r, f arg)).length + 1
    stepCharge + M.turingCostFrom tStep tResume f fuel (M.stepRunState f rs)

/-- **Multi-tape Turing time equivalence**: if `M` computes `Φ` within second-order polynomial
operational cost `P`, then for any polynomially bounded multi-tape Turing time functions
`tInit`, `tStep`, `tResume` (such as those certifying `M.init_poly`, `M.step_poly`,
`M.resume_poly`), the total summed Turing execution time plus oracle output-length charges
`(f q).size + 1` along the halting run is bounded by an explicit `SecondOrderPoly`. -/
theorem ComputesInCost.exists_turingTime_secondOrderPoly {M : FunctionOracleMachine State}
    {Φ : (ℕ → ℕ) → ℕ → ℕ} {P : SecondOrderPoly}
    (hM : M.ComputesInCost Φ P)
    {tInit tStep tResume : ℕ → ℕ}
    (hInit : Cslib.PolynomiallyBounded tInit)
    (hStep : Cslib.PolynomiallyBounded tStep)
    (hResume : Cslib.PolynomiallyBounded tResume) :
    ∃ Q : SecondOrderPoly, ∀ f x,
      let B := P.eval (oracleLength f) x.size
      tInit x.size + M.turingCostFrom tStep tResume f B (M.initialRunState x) ≤
        Q.eval (oracleLength f) x.size := by
  obtain ⟨cI, dI, hI⟩ := Cslib.polynomiallyBounded_iff_le.mp hInit
  obtain ⟨cS, dS, hS⟩ := Cslib.polynomiallyBounded_iff_le.mp hStep
  obtain ⟨cR, dR, hR⟩ := Cslib.polynomiallyBounded_iff_le.mp hResume
  set C := cS + cR + 3
  set D := max dS dR + 1
  let pInit : SecondOrderPoly := SecondOrderPoly.polyBound cI dI
  let pStep : SecondOrderPoly :=
    .mul (.const C) (SecondOrderPoly.pow (.add (.mul (.const 3) P) (.const 2)) D)
  refine ⟨.add pInit (.mul P pStep), fun f x => ?_⟩
  set B := P.eval (oracleLength f) x.size
  have hrun_at := (computesInCost_iff_run_at_bound M Φ P).mp hM f x
  have hcostB : (M.run f B x).cost ≤ B := hrun_at.2
  have hstep_bound : ∀ k ≤ B, ∀ rs,
      rs = M.run f k x →
      let stepCharge :=
        match rs.current with
        | .inr _ => 0
        | .inl s =>
          match M.step s with
          | .halt _ => tStep (M.encState s).length + 1
          | .compute _ => tStep (M.encState s).length + 1
          | .query arg r =>
            tStep (M.encState s).length + ((f arg).size + 1) +
              tResume (encPair M.encState encNat (r, f arg)).length + 1
      stepCharge ≤ C * (3 * B + 2) ^ D := by
    intro k hk rs hrs
    subst hrs
    dsimp only
    cases hcur : (M.run f k x).current with
    | inr _ => exact Nat.zero_le _
    | inl s =>
      have hs_le : (M.encState s).length ≤ B := by
        have h1 := M.state_length_le_cost f hcur
        have h2 := M.cost_mono_runFrom f hk (M.initialRunState x)
        exact h1.trans (h2.trans hcostB)
      have h1 : 1 ≤ 3 * B + 2 := by omega
      have hS_le : tStep (M.encState s).length ≤ cS * (3 * B + 2) ^ D := by
        calc tStep (M.encState s).length
            ≤ cS * ((M.encState s).length + 1) ^ dS := hS _
          _ ≤ cS * (3 * B + 2) ^ dS :=
              Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS)
          _ ≤ cS * (3 * B + 2) ^ D :=
              Nat.mul_le_mul_left cS (Nat.pow_le_pow_right h1 (by omega))
      have hpow_ge : 3 * B + 2 ≤ (3 * B + 2) ^ D := by
        calc 3 * B + 2 = (3 * B + 2) ^ 1 := (pow_one _).symm
          _ ≤ (3 * B + 2) ^ D := Nat.pow_le_pow_right h1 (by omega)
      cases hact : M.step s with
      | halt _ =>
        simp only [hact]
        have : 1 ≤ (3 * B + 2) ^ D := by omega
        calc tStep (M.encState s).length + 1
            ≤ cS * (3 * B + 2) ^ D + 1 * (3 * B + 2) ^ D := Nat.add_le_add hS_le (by omega)
          _ = (cS + 1) * (3 * B + 2) ^ D := by ring
          _ ≤ C * (3 * B + 2) ^ D := Nat.mul_le_mul_right _ (by omega)
      | compute _ =>
        simp only [hact]
        have : 1 ≤ (3 * B + 2) ^ D := by omega
        calc tStep (M.encState s).length + 1
            ≤ cS * (3 * B + 2) ^ D + 1 * (3 * B + 2) ^ D := Nat.add_le_add hS_le (by omega)
          _ = (cS + 1) * (3 * B + 2) ^ D := by ring
          _ ≤ C * (3 * B + 2) ^ D := Nat.mul_le_mul_right _ (by omega)
      | query arg r =>
        simp only [hact]
        have hklt : k < B := by
          by_contra hge
          have hkeq : k = B := by omega
          rw [hkeq, hrun_at.1] at hcur
          cases hcur
        have hk1 : k + 1 ≤ B := hklt
        have hnext_cost : (M.run f (k + 1) x).cost ≤ B :=
          (M.cost_mono_runFrom f hk1 (M.initialRunState x)).trans hcostB
        have hstep_cost :
            (M.encState r).length + (f arg).size + 1 ≤ (M.run f (k + 1) x).cost := by
          rw [run_succ, stepRunState_query M f hcur hact]
          dsimp only
          omega
        have hr_le : (M.encState r).length ≤ B := by omega
        have ha_le : (f arg).size ≤ B := by omega
        have hpair_le : (encPair M.encState encNat (r, f arg)).length + 1 ≤ 3 * B + 2 := by
          rw [length_encPair, length_encNat]
          dsimp only
          omega
        have hR_le : tResume (encPair M.encState encNat (r, f arg)).length ≤
            cR * (3 * B + 2) ^ D := by
          calc tResume (encPair M.encState encNat (r, f arg)).length
              ≤ cR * ((encPair M.encState encNat (r, f arg)).length + 1) ^ dR := hR _
            _ ≤ cR * (3 * B + 2) ^ dR :=
                Nat.mul_le_mul_left cR (Nat.pow_le_pow_left hpair_le dR)
            _ ≤ cR * (3 * B + 2) ^ D :=
                Nat.mul_le_mul_left cR (Nat.pow_le_pow_right h1 (by omega))
        have hfa_le : (f arg).size + 1 ≤ (3 * B + 2) ^ D := by omega
        have h1_le : 1 ≤ (3 * B + 2) ^ D := by omega
        calc tStep (M.encState s).length + ((f arg).size + 1) +
              tResume (encPair M.encState encNat (r, f arg)).length + 1
            ≤ cS * (3 * B + 2) ^ D + (3 * B + 2) ^ D + cR * (3 * B + 2) ^ D +
              (3 * B + 2) ^ D := by omega
          _ = (cS + cR + 2) * (3 * B + 2) ^ D := by ring
          _ ≤ C * (3 * B + 2) ^ D := Nat.mul_le_mul_right _ (by omega)
  have hloop : ∀ m k, k + m = B →
      M.turingCostFrom tStep tResume f m (M.run f k x) ≤ m * (C * (3 * B + 2) ^ D) := by
    intro m
    induction m with
    | zero => intro k _; simp [turingCostFrom]
    | succ m ih =>
      intro k hkm
      rw [turingCostFrom]
      have hhead := hstep_bound k (by omega) (M.run f k x) rfl
      have htail := ih (k + 1) (by omega)
      have hsucc : M.stepRunState f (M.run f k x) = M.run f (k + 1) x := (M.run_succ f k x).symm
      rw [hsucc]
      calc _ ≤ C * (3 * B + 2) ^ D + m * (C * (3 * B + 2) ^ D) := Nat.add_le_add hhead htail
        _ = (m + 1) * (C * (3 * B + 2) ^ D) := by ring
  have htotal := hloop B 0 (by omega)
  simp only [run, runFrom_zero] at htotal
  have hinit_le : tInit x.size ≤ pInit.eval (oracleLength f) x.size := by
    simpa only [pInit, SecondOrderPoly.eval_polyBound] using hI x.size
  have hmul_le : B * (C * (3 * B + 2) ^ D) =
      (SecondOrderPoly.mul P pStep).eval (oracleLength f) x.size := by
    simp only [pStep, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
      SecondOrderPoly.eval_pow, SecondOrderPoly.eval_add, B]
  rw [SecondOrderPoly.eval_add, ← hmul_le]
  exact Nat.add_le_add hinit_le htotal

end FunctionOracleMachine

end Cslib.Complexity.HigherType
