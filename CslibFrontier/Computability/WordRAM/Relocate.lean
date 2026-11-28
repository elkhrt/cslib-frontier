/-
Copyright (c) 2026 Formalized Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalized Papers Contributors
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Randomized.Defs

/-!
# Program Relocation and Charged Subroutine Linking on the Word RAM

Flat Word-RAM programs (`Cslib.WordRAM.Program`) use absolute instruction indices for jumps and
conditional branches. Composing a structured preprocessing reduction (`Cslib.WordRAM.Code`) with an
arbitrary flat solver program, or invoking a flat program as an inline subroutine inside a larger
program, requires shifting instruction targets by a base offset and embedding its register bank
injectively into a wider register file.

This module provides instruction-exact relocation and subroutine linking for deterministic and
randomized Word-RAM programs:

* `relocateInstr` and `relocateProgram` shift jump and branch targets by `base` and rename
  registers along an injective embedding `ρ : Fin r → Fin r'`.
* `runs_relocate` and `executes_relocate` transport deterministic runs and halting executions into
  any enclosing program containing the relocated block at `base`, preserving exact instruction
  counts.
* `seqSolver` and `executes_seqSolver` compose a structured preprocessing program `prep` with any
  flat solver `p`, yielding a single flat program executing in `m + n` instructions.
* `relocateSubProgram` and `executes_runs_relocateSub` replace every `halt i` instruction with a
  jump to a two-instruction exit stub copying `ρ i` into a caller-chosen destination register
  `outReg` and jumping to `exitPC`, turning any halting execution of `n` instructions into a
  continuing `Runs` segment of `n + 2` instructions.
-/

public section

namespace CslibFrontier.Computability.WordRAM

open Cslib.WordRAM

section Relocate

variable {B : Basis} {r r' : ℕ}

/-- Relocate a single Word-RAM instruction by shifting jump and branch targets by `base` and
renaming registers along `ρ`. -/
def relocateInstr (base : ℕ) (ρ : Fin r → Fin r') : Instr B r → Instr B r'
  | .op o => .op (o.rename ρ)
  | .jump t => .jump (base + t)
  | .branch c t => .branch (c.rename ρ) (base + t)
  | .halt i => .halt (ρ i)
  | .rand dst src => .rand (ρ dst) (ρ src)

/-- Relocate a flat Word-RAM program to start at instruction offset `base` on the register bank
selected by `ρ`. -/
def relocateProgram (base : ℕ) (ρ : Fin r → Fin r') (p : Program B r) : Program B r' :=
  p.map (relocateInstr base ρ)

@[simp]
theorem length_relocateProgram (base : ℕ) (ρ : Fin r → Fin r') (p : Program B r) :
    (relocateProgram base ρ p).length = p.length :=
  List.length_map _

theorem getElem?_relocateProgram (base : ℕ) (ρ : Fin r → Fin r') (p : Program B r) (k : ℕ) :
    (relocateProgram base ρ p)[k]? = (p[k]?).map (relocateInstr base ρ) :=
  List.getElem?_map

/-- Relocate a single transition step into an enclosing program `q` that contains
`relocateProgram base ρ p` at `base`. -/
theorem next_relocate {w base : ℕ} {ρ : Fin r → Fin r'} (hρ : Function.Injective ρ)
    {p : Program B r} {q : Program B r'} (hq : q.Contains base (relocateProgram base ρ p))
    {s t : State r} {x : Data r'} (hs : x.comap ρ = s.data) (hstep : Next w p s t) :
    Next w q ⟨base + s.pc, x⟩ ⟨base + t.pc, t.data.extend ρ x⟩ := by
  unfold Next step at hstep ⊢
  cases hp : p[s.pc]? with
  | none => simp [hp] at hstep
  | some ins =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
    have hq_lookup : q[base + s.pc]? = some (relocateInstr base ρ ins) := by
      rw [hq.getElem? (by simpa using hlt), getElem?_relocateProgram, hp]
      rfl
    rw [hp] at hstep
    rw [hq_lookup]
    cases ins with
    | op o =>
      cases ho : o.eval w s.data with
      | none => simp [ho] at hstep
      | some y =>
        simp only [ho] at hstep
        cases Outcome.next.inj hstep
        simp only [relocateInstr, Op.eval_rename hρ, hs, ho, Option.map_some, Nat.add_assoc]
    | jump tgt =>
      cases Outcome.next.inj hstep
      have hdata : s.data.extend ρ x = x := by
        rw [← hs, Data.extend_comap hρ]
      simp only [relocateInstr, hdata]
    | branch c tgt =>
      cases Outcome.next.inj hstep
      have hdata : s.data.extend ρ x = x := by
        rw [← hs, Data.extend_comap hρ]
      simp only [relocateInstr, Cond.holds_rename, hs, hdata]
      congr 1
      split_ifs <;> simp [Nat.add_assoc]
    | halt _ => cases hstep
    | rand _ _ => cases hstep

/-- Multi-step deterministic `Runs` transport across `relocateProgram`. -/
theorem runs_relocate {w base m : ℕ} {ρ : Fin r → Fin r'} (hρ : Function.Injective ρ)
    {p : Program B r} {q : Program B r'} (hq : q.Contains base (relocateProgram base ρ p))
    {s t : State r} {x : Data r'} (hs : x.comap ρ = s.data) (hrun : Runs w p s t m) :
    Runs w q ⟨base + s.pc, x⟩ ⟨base + t.pc, t.data.extend ρ x⟩ m := by
  induction hrun using Relation.RelatesInSteps.head_induction_on generalizing x with
  | hrefl =>
    have hdata : t.data.extend ρ x = x := by
      rw [← hs, Data.extend_comap hρ]
    rw [hdata]
    exact .refl _
  | hhead hab _ ih =>
    have hstep := next_relocate hρ hq hs hab
    have hrest := ih (Data.comap_extend hρ _ x)
    rw [Data.extend_extend hρ] at hrest
    exact hrest.head _ _ _ _ hstep

/-- Halting `Executes` transport across `relocateProgram`. -/
theorem executes_relocate {w base v n : ℕ} {ρ : Fin r → Fin r'} (hρ : Function.Injective ρ)
    {p : Program B r} {q : Program B r'} (hq : q.Contains base (relocateProgram base ρ p))
    {s : State r} {x : Data r'} (hs : x.comap ρ = s.data) (hex : Executes w p s v n) :
    Executes w q ⟨base + s.pc, x⟩ v n := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := hex
  have hrun' := runs_relocate hρ hq hs hrun
  refine ⟨⟨base + t.pc, t.data.extend ρ x⟩, m, hrun', ?_, rfl⟩
  unfold step at hhalt ⊢
  cases hp : p[t.pc]? with
  | none => simp [hp] at hhalt
  | some ins =>
    have hlt : t.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
    have hq_lookup : q[base + t.pc]? = some (relocateInstr base ρ ins) := by
      rw [hq.getElem? (by simpa using hlt), getElem?_relocateProgram, hp]
      rfl
    rw [hp] at hhalt
    rw [hq_lookup]
    cases ins with
    | halt i =>
      cases Outcome.halt.inj hhalt
      simp only [relocateInstr]
      congr 1
      change ((t.data.extend ρ x).comap ρ).regs i = t.data.regs i
      rw [Data.comap_extend hρ]
    | op o =>
      dsimp only at hhalt
      cases ho : o.eval w t.data <;> simp [ho] at hhalt
    | jump _ => cases hhalt
    | branch _ _ => cases hhalt
    | rand _ _ => cases hhalt

/-- Compose a structured preprocessing program `prep : Code B r'` with a relocated flat solver
`p : Program B r`. When `prep` transforms `x` in `m` steps to `y` whose `ρ`-view equals `s`, and
`p` halts from `⟨0, s⟩` with output `v` in `n` steps, the combined flat program halts from
`⟨0, x⟩` with `v` in `m + n` steps. -/
def seqSolver (prep : Code B r') (ρ : Fin r → Fin r') (p : Program B r) : Program B r' :=
  prep.assemble 0 ++ relocateProgram prep.size ρ p

@[simp]
theorem length_seqSolver (prep : Code B r') (ρ : Fin r → Fin r') (p : Program B r) :
    (seqSolver prep ρ p).length = prep.size + p.length := by
  simp [seqSolver]

theorem executes_seqSolver {w m n v : ℕ} {prep : Code B r'} {ρ : Fin r → Fin r'}
    (hρ : Function.Injective ρ) {p : Program B r} {x y : Data r'} {s : Data r}
    (hprep : Exec w prep x y m) (hy : y.comap ρ = s) (hsol : Executes w p ⟨0, s⟩ v n) :
    Executes w (seqSolver prep ρ p) ⟨0, x⟩ v (m + n) := by
  have hcontains_prep : (seqSolver prep ρ p).Contains 0 (prep.assemble 0) :=
    (Program.Contains.self _).append_left
  have hcontains_sol : (seqSolver prep ρ p).Contains prep.size (relocateProgram prep.size ρ p) := by
    have h := (Program.Contains.self (seqSolver prep ρ p)).append_right
    simpa [seqSolver] using h
  have hruns_prep : Runs w (seqSolver prep ρ p) ⟨0, x⟩ ⟨prep.size, y⟩ m := by
    simpa using hprep.runs hcontains_prep
  have hex_sol : Executes w (seqSolver prep ρ p) ⟨prep.size + 0, y⟩ v n :=
    executes_relocate hρ hcontains_sol hy hsol
  exact Executes.of_runs hruns_prep (by simpa using hex_sol)

/-- Lift a randomized configuration `RandCfg r` into `RandCfg r'` by shifting running `pc` by
`base` and extending register data into `x`. -/
noncomputable def liftRandCfg (base : ℕ) (ρ : Fin r → Fin r') (x : Data r') :
    RandCfg r → RandCfg r'
  | .running t => .running ⟨base + t.pc, t.data.extend ρ x⟩
  | .halted v d => .halted v (d.extend ρ x)
  | .faulted => .faulted

/-- Single-step randomized transport into an enclosing program whose suffix at `base` matches
`relocateProgram base ρ p`. -/
theorem stepRand_relocate_suffix {w base : ℕ} {ρ : Fin r → Fin r'} (hρ : Function.Injective ρ)
    {p : Program B r} {q : Program B r'}
    (hq : ∀ k, q[base + k]? = (relocateProgram base ρ p)[k]?)
    (x : Data r') (cfg : RandCfg r) :
    stepRand w q (liftRandCfg base ρ x cfg) =
      liftRandCfg base ρ x <$> stepRand w p cfg := by
  cases cfg with
  | halted v d =>
    simp only [liftRandCfg, stepRand_halted, map_pure]
  | faulted =>
    simp only [liftRandCfg, stepRand_faulted, map_pure]
  | running s =>
    let s' : State r' := ⟨base + s.pc, s.data.extend ρ x⟩
    change stepRand w q (.running s') = liftRandCfg base ρ x <$> stepRand w p (.running s)
    have hq_pc : q[s'.pc]? = (p[s.pc]?).map (relocateInstr base ρ) :=
      (hq s.pc).trans (getElem?_relocateProgram base ρ p s.pc)
    have hcomap : s'.data.comap ρ = s.data := Data.comap_extend hρ s.data x
    cases hp : p[s.pc]? with
    | none =>
      simp only [hp, Option.map_none] at hq_pc
      rw [stepRand_none hq_pc, stepRand_none hp, map_pure]
      rfl
    | some ins =>
      simp only [hp, Option.map_some] at hq_pc
      cases ins with
      | op o =>
        dsimp only [relocateInstr] at hq_pc
        have heval : (o.rename ρ).eval w s'.data =
            (o.eval w s.data).map (fun z ↦ z.extend ρ x) := by
          rw [Op.eval_rename hρ, hcomap]
          cases o.eval w s.data with
          | none => rfl
          | some z =>
            dsimp only [s']
            simp only [Option.map_some, Data.extend_extend hρ]
        cases ho : o.eval w s.data with
        | none =>
          simp only [ho, Option.map_none] at heval
          rw [stepRand_op_fault hq_pc heval, stepRand_op_fault hp ho, map_pure]
          rfl
        | some z =>
          simp only [ho, Option.map_some] at heval
          rw [stepRand_op hq_pc heval, stepRand_op hp ho, map_pure]
          dsimp only [s', liftRandCfg]
          rw [Nat.add_assoc]
      | jump t =>
        dsimp only [relocateInstr] at hq_pc
        rw [stepRand_jump hq_pc, stepRand_jump hp, map_pure]
        rfl
      | branch c t =>
        dsimp only [relocateInstr] at hq_pc
        rw [stepRand_branch hq_pc, stepRand_branch hp, map_pure]
        congr 1
        dsimp only [s', liftRandCfg]
        simp only [Cond.holds_rename, Data.comap_extend hρ]
        split_ifs <;> simp [Nat.add_assoc]
      | halt i =>
        dsimp only [relocateInstr] at hq_pc
        have hreg : (s.data.extend ρ x).regs (ρ i) = s.data.regs i :=
          congrFun (congrArg Data.regs hcomap) i
        rw [stepRand_halt hq_pc, stepRand_halt hp, map_pure]
        dsimp only [s', liftRandCfg]
        rw [hreg]
      | rand dst src =>
        dsimp only [relocateInstr] at hq_pc
        have hsrc : s'.data.regs (ρ src) = s.data.regs src :=
          congrFun (congrArg Data.regs hcomap) src
        by_cases hfit : Fits w (s.data.regs src)
        · have hfit' : Fits w (s'.data.regs (ρ src)) := hsrc ▸ hfit
          rw [stepRand_rand_of_fits hq_pc hfit', stepRand_rand_of_fits hp hfit, hsrc]
          rw [← bind_pure_comp, bind_assoc]
          refine congrArg (Cslib.ProbComp.unifFin (s.data.regs src) >>= ·) (funext fun k ↦ ?_)
          simp only [pure_bind, liftRandCfg]
          dsimp only [s']
          rw [← Data.extend_set hρ s.data x dst k.val, Nat.add_assoc]
        · have hfit' : ¬Fits w (s'.data.regs (ρ src)) := hsrc ▸ hfit
          rw [stepRand_rand_of_not_fits hq_pc hfit', stepRand_rand_of_not_fits hp hfit, map_pure]
          rfl

/-- Clocked `T`-step randomized transport into an enclosing program whose suffix at `base` matches
`relocateProgram base ρ p`. -/
theorem runRand_relocate_suffix {w base T : ℕ} {ρ : Fin r → Fin r'} (hρ : Function.Injective ρ)
    {p : Program B r} {q : Program B r'}
    (hq : ∀ k, q[base + k]? = (relocateProgram base ρ p)[k]?)
    (x : Data r') (cfg : RandCfg r) :
    runRand w q T (liftRandCfg base ρ x cfg) =
      liftRandCfg base ρ x <$> runRand w p T cfg := by
  induction T generalizing cfg with
  | zero =>
    simp only [runRand_zero, map_pure]
  | succ T ih =>
    rw [runRand_succ, runRand_succ, stepRand_relocate_suffix hρ hq x cfg]
    conv_lhs => rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← bind_pure_comp, bind_assoc]
    refine congrArg (stepRand w p cfg >>= ·) (funext fun cfg' ↦ ?_)
    simp only [pure_bind, ih cfg', ← bind_pure_comp]

/-- Randomized execution of `seqSolver prep ρ p`: running `m + T` steps executes `prep`
deterministically in `m` steps to `y` and then runs `p` from `⟨0, s⟩` for `T` steps. -/
theorem runRand_seqSolver {w m T : ℕ} {prep : Code B r'} {ρ : Fin r → Fin r'}
    (hρ : Function.Injective ρ) {p : Program B r} {x y : Data r'} {s : Data r}
    (hprep : Exec w prep x y m) (hy : y.comap ρ = s) :
    runRand w (seqSolver prep ρ p) (m + T) (.running ⟨0, x⟩) =
      liftRandCfg prep.size ρ y <$> runRand w p T (.running ⟨0, s⟩) := by
  have hcontains_prep : (seqSolver prep ρ p).Contains 0 (prep.assemble 0) :=
    (Program.Contains.self _).append_left
  have hruns_prep : Runs w (seqSolver prep ρ p) ⟨0, x⟩ ⟨prep.size, y⟩ m := by
    simpa using hprep.runs hcontains_prep
  have hq : ∀ k, (seqSolver prep ρ p)[prep.size + k]? =
      (relocateProgram prep.size ρ p)[k]? := by
    intro k
    simp only [seqSolver]
    rw [List.getElem?_append_right (by simp), Code.length_assemble, Nat.add_sub_cancel_left]
  have hstart : (State.mk prep.size y : State r') = ⟨prep.size + 0, s.extend ρ y⟩ := by
    rw [← hy, Data.extend_comap hρ, Nat.add_zero]
  rw [runRand_add, runRand_eq_pure_running_of_runs hruns_prep, pure_bind, hstart]
  exact runRand_relocate_suffix hρ hq y (.running ⟨0, s⟩)

end Relocate

section Subroutine

variable {B : Basis} {r r' : ℕ}

/-- Relocate a single instruction for subroutine execution: every `halt i` jumps to its dedicated
two-instruction exit stub at `base + L + 2 * i`. -/
def relocateSubInstr (base L : ℕ) (ρ : Fin r → Fin r') : Instr B r → Instr B r'
  | .op o => .op (o.rename ρ)
  | .jump t => .jump (base + t)
  | .branch c t => .branch (c.rename ρ) (base + t)
  | .halt i => .jump (base + L + 2 * i.val)
  | .rand dst src => .rand (ρ dst) (ρ src)

/-- Exit stubs copying each output register `ρ i` to `outReg` and jumping to `exitPC`. -/
def exitStubs (r : ℕ) (ρ : Fin r → Fin r') (outReg : Fin r') (exitPC : ℕ) : Program B r' :=
  (List.finRange r).flatMap fun i ↦ [.op (.copy outReg (ρ i)), .jump exitPC]

@[simp]
theorem length_exitStubs (r : ℕ) (ρ : Fin r → Fin r') (outReg : Fin r') (exitPC : ℕ) :
    (exitStubs (B := B) r ρ outReg exitPC).length = 2 * r := by
  have h (l : List (Fin r)) :
      (l.flatMap fun i ↦ [Instr.op (B := B) (.copy outReg (ρ i)), .jump exitPC]).length =
        2 * l.length := by
    induction l with
    | nil => simp
    | cons _ tl ih => simp [ih, Nat.mul_succ]
  simpa [exitStubs] using h (List.finRange r)

private theorem getElem?_exitStubs_copy (r : ℕ) (ρ : Fin r → Fin r') (outReg : Fin r')
    (exitPC : ℕ) (i : Fin r) :
    (exitStubs (B := B) r ρ outReg exitPC)[2 * i.val]? = some (.op (.copy outReg (ρ i))) := by
  have haux : ∀ (k : ℕ) (f : Fin k → Fin r') (j : Fin k),
      ((List.finRange k).flatMap fun x ↦
        [Instr.op (B := B) (.copy outReg (f x)), .jump exitPC])[2 * j.val]? =
        some (.op (.copy outReg (f j))) := by
    intro k
    induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ih =>
      intro f j
      rw [List.finRange_succ, List.flatMap_cons]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp
      · simp only [Fin.val_succ, Nat.mul_succ]
        rw [List.getElem?_append_right (by simp)]
        simpa [List.flatMap_map] using ih (fun x ↦ f x.succ) j'
  exact haux r ρ i

private theorem getElem?_exitStubs_jump (r : ℕ) (ρ : Fin r → Fin r') (outReg : Fin r')
    (exitPC : ℕ) (i : Fin r) :
    (exitStubs (B := B) r ρ outReg exitPC)[2 * i.val + 1]? = some (.jump exitPC) := by
  have haux : ∀ (k : ℕ) (f : Fin k → Fin r') (j : Fin k),
      ((List.finRange k).flatMap fun x ↦
        [Instr.op (B := B) (.copy outReg (f x)), .jump exitPC])[2 * j.val + 1]? =
        some (.jump exitPC) := by
    intro k
    induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ih =>
      intro f j
      rw [List.finRange_succ, List.flatMap_cons]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp
      · simp only [Fin.val_succ, Nat.mul_succ]
        rw [show 2 * j'.val + 2 + 1 = 2 + (2 * j'.val + 1) by omega,
          List.getElem?_append_right (by simp)]
        simpa [List.flatMap_map] using ih (fun x ↦ f x.succ) j'
  exact haux r ρ i

/-- Relocate a flat solver `p` into a subroutine block starting at `base` that writes its halting
result into `outReg` and jumps to `exitPC`. -/
def relocateSubProgram (base exitPC : ℕ) (ρ : Fin r → Fin r') (outReg : Fin r')
    (p : Program B r) : Program B r' :=
  p.map (relocateSubInstr base p.length ρ) ++ exitStubs r ρ outReg exitPC

@[simp]
theorem length_relocateSubProgram (base exitPC : ℕ) (ρ : Fin r → Fin r') (outReg : Fin r')
    (p : Program B r) :
    (relocateSubProgram base exitPC ρ outReg p).length = p.length + 2 * r := by
  simp [relocateSubProgram]

private theorem next_relocateSub {w base exitPC : ℕ} {ρ : Fin r → Fin r'}
    (hρ : Function.Injective ρ) {outReg : Fin r'} {p : Program B r} {q : Program B r'}
    (hq : q.Contains base (relocateSubProgram base exitPC ρ outReg p))
    {s t : State r} {x : Data r'} (hs : x.comap ρ = s.data) (hstep : Next w p s t) :
    Next w q ⟨base + s.pc, x⟩ ⟨base + t.pc, t.data.extend ρ x⟩ := by
  unfold Next step at hstep ⊢
  cases hp : p[s.pc]? with
  | none => simp [hp] at hstep
  | some ins =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
    have hq_lookup : q[base + s.pc]? = some (relocateSubInstr base p.length ρ ins) := by
      rw [hq.getElem? (by simp; omega)]
      simp only [relocateSubProgram]
      rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hp]
      rfl
    rw [hp] at hstep
    rw [hq_lookup]
    cases ins with
    | op o =>
      cases ho : o.eval w s.data with
      | none => simp [ho] at hstep
      | some y =>
        simp only [ho] at hstep
        cases Outcome.next.inj hstep
        simp only [relocateSubInstr, Op.eval_rename hρ, hs, ho, Option.map_some, Nat.add_assoc]
    | jump tgt =>
      cases Outcome.next.inj hstep
      have hdata : s.data.extend ρ x = x := by rw [← hs, Data.extend_comap hρ]
      simp only [relocateSubInstr, hdata]
    | branch c tgt =>
      cases Outcome.next.inj hstep
      have hdata : s.data.extend ρ x = x := by rw [← hs, Data.extend_comap hρ]
      simp only [relocateSubInstr, Cond.holds_rename, hs, hdata]
      congr 1
      split_ifs <;> simp [Nat.add_assoc]
    | halt _ => cases hstep
    | rand _ _ => cases hstep

private theorem runs_relocateSub_body {w base exitPC m : ℕ} {ρ : Fin r → Fin r'}
    (hρ : Function.Injective ρ) {outReg : Fin r'} {p : Program B r} {q : Program B r'}
    (hq : q.Contains base (relocateSubProgram base exitPC ρ outReg p))
    {s t : State r} {x : Data r'} (hs : x.comap ρ = s.data) (hrun : Runs w p s t m) :
    Runs w q ⟨base + s.pc, x⟩ ⟨base + t.pc, t.data.extend ρ x⟩ m := by
  induction hrun using Relation.RelatesInSteps.head_induction_on generalizing x with
  | hrefl =>
    have hdata : t.data.extend ρ x = x := by rw [← hs, Data.extend_comap hρ]
    rw [hdata]
    exact .refl _
  | hhead hab _ ih =>
    have hstep := next_relocateSub hρ hq hs hab
    have hrest := ih (Data.comap_extend hρ _ x)
    rw [Data.extend_extend hρ] at hrest
    exact hrest.head _ _ _ _ hstep

/-- A halting execution of `p` in `n` steps becomes a continuing `Runs` segment of `n + 2` steps
in any enclosing program containing `relocateSubProgram`, leaving the output `v` in `outReg` and
control at `exitPC`. -/
theorem executes_runs_relocateSub {w base exitPC v n : ℕ} {ρ : Fin r → Fin r'}
    (hρ : Function.Injective ρ) {outReg : Fin r'} {p : Program B r} {q : Program B r'}
    (hq : q.Contains base (relocateSubProgram base exitPC ρ outReg p))
    {s : State r} {x : Data r'} (hs : x.comap ρ = s.data) (hex : Executes w p s v n) :
    ∃ y : Data r', Runs w q ⟨base + s.pc, x⟩ ⟨exitPC, y⟩ (n + 2) ∧ y.regs outReg = v ∧
      ∀ j, j ≠ outReg → (∀ i, ρ i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := hex
  have hrun' := runs_relocateSub_body hρ hq hs hrun
  unfold step at hhalt
  cases hp : p[t.pc]? with
  | none => simp [hp] at hhalt
  | some ins =>
    rw [hp] at hhalt
    cases ins with
    | op o => dsimp only at hhalt; cases ho : o.eval w t.data <;> simp [ho] at hhalt
    | jump _ => cases hhalt
    | branch _ _ => cases hhalt
    | rand _ _ => cases hhalt
    | halt i =>
      cases Outcome.halt.inj hhalt
      have hlt : t.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
      let d₁ := t.data.extend ρ x
      have hjmp1 : Next w q ⟨base + t.pc, d₁⟩ ⟨base + p.length + 2 * i.val, d₁⟩ := by
        apply step_jump
        rw [hq.getElem? (by simp; omega)]
        simp only [relocateSubProgram]
        rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hp]
        rfl
      have hcopy : Next w q ⟨base + p.length + 2 * i.val, d₁⟩
          ⟨base + p.length + 2 * i.val + 1, d₁.set outReg (d₁.regs (ρ i))⟩ := by
        apply step_op
        · rw [show base + p.length + 2 * i.val = base + (p.length + 2 * i.val) by omega,
            hq.getElem? (by simp)]
          simp only [relocateSubProgram]
          rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
          exact getElem?_exitStubs_copy r ρ outReg exitPC i
        · rfl
      have hjmp2 : Next w q ⟨base + p.length + 2 * i.val + 1, d₁.set outReg (d₁.regs (ρ i))⟩
          ⟨exitPC, d₁.set outReg (d₁.regs (ρ i))⟩ := by
        apply step_jump
        rw [show base + p.length + 2 * i.val + 1 = base + (p.length + (2 * i.val + 1)) by omega,
          hq.getElem? (by simp; omega)]
        simp only [relocateSubProgram]
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
        exact getElem?_exitStubs_jump r ρ outReg exitPC i
      have hv : d₁.regs (ρ i) = t.data.regs i := by
        change (d₁.comap ρ).regs i = t.data.regs i
        exact congrFun (congrArg Data.regs (Data.comap_extend hρ t.data x)) i
      refine ⟨d₁.set outReg (d₁.regs (ρ i)), ?_, ?_, ?_⟩
      · have htail := ((hrun'.tail _ _ _ _ hjmp1).tail _ _ _ _ hcopy).tail _ _ _ _ hjmp2
        simpa [Nat.add_assoc] using htail
      · simp [hv]
      · intro j hjout hjρ
        rw [Data.set_regs, Function.update_of_ne hjout]
        exact Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact hjρ k rfl)

end Subroutine

end CslibFrontier.Computability.WordRAM
