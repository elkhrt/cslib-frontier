/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Loop Subroutine Invocation via Even-Odd Memory Partitioning

Provides a general `Cslib.WordRAM` (`Basis.standard`) combinator `loopEvenSubroutineProg` that
invokes an arbitrary black-box flat `sub : Program .standard r` (either scalar-returning via
`Executes` or list-returning via `ExecutesList`) dynamically many times inside a runtime loop at
effective word width `w - 1` inside outer word width `w` (`1 ≤ w`):

- **Even memory `2 * a`**: dedicated exclusively to `sub`'s virtual address space `a`. Because
  every reachable register and memory cell of `sub` at width `w - 1` from an input satisfying
  `InputFits (w - 1) subInp` is `< 2^{w - 1}` (`Runs.bounded_init`), every virtual address `a`
  satisfies `2 * a < 2^w` (`Fits w (2 * a)`), and translating `.width` to `w - 1` reproduces
  `StandardOp.eval (w - 1)` on the nose.
- **Odd memory `2 * b + 1 < oddLogBase`**: preserves arbitrary outer-algorithm data structures
  untouched across every dynamic subroutine call and cleanup.
- **Odd undo log `oddLogBase + 2 * j` (`oddLogBase % 2 = 1`)**: records every even address `2 * a`
  written by `sub`, enabling `evenCleanupCode` to zero all touched even cells and input cells in
  `O(n_sub + subInp.length)` instructions after `postCall` inspects `sub`'s output, restoring
  `∀ a, mem (2 * a) = 0` and `∀ b, oddLogBase ≤ 2 * b + 1 → mem (2 * b + 1) = 0` on the nose before
  the next iteration.
-/

public section

namespace CslibFrontier.Computability.WordRAM

open Cslib Cslib.WordRAM

/-! ### 1. Arithmetic and Parity Helpers for `2 * a` Virtual Addressing -/

private lemma even_ne_odd (a b : ℕ) : 2 * a ≠ 2 * b + 1 := by omega

private lemma fits_two_mul_of_fits_pred {w v : ℕ} (hw : 1 ≤ w) (hv : Fits (w - 1) v) :
    Fits w (v * 2) ∧ Fits w (2 * v) := by
  rw [fits_iff] at hv
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
  exact ⟨fits_iff.mpr (by omega), fits_iff.mpr (by omega)⟩

private lemma fits_pred_self (w : ℕ) : Fits w (w - 1) :=
  (fits_self w).of_le (Nat.sub_le w 1)

private lemma set_reg_eq' {R : ℕ} (x : Data R) (d : Fin R) (v : ℕ) :
    (x.set d v).regs d = v := by
  simp

private lemma set_reg_ne' {R : ℕ} (x : Data R) {d q : Fin R} (v : ℕ) (hne : q.val ≠ d.val) :
    (x.set d v).regs q = x.regs q := by
  have h : q ≠ d := fun e ↦ hne (congrArg Fin.val e)
  simp [Function.update_of_ne h]

/-! ### 2. Fixed-Stride 6-Instruction Even-Memory Translation of `Program .standard r` -/

/-- Widen a branch condition from `Fin r` to `Fin R` along `Fin.castLE hr`. -/
def evenCastCond {r R : ℕ} (hr : r ≤ R) : Cond r → Cond R
  | .eq i j => .eq (Fin.castLE hr i) (Fin.castLE hr j)
  | .lt i j => .lt (Fin.castLE hr i) (Fin.castLE hr j)

private lemma holds_evenCastCond {r R : ℕ} (hr : r ≤ R) (c : Cond r) (s : Data r) (y : Data R)
    (hregs : ∀ i : Fin r, y.regs (Fin.castLE hr i) = s.regs i) :
    (evenCastCond hr c).Holds y ↔ c.Holds s := by
  cases c with
  | eq i j => simp [evenCastCond, hregs]
  | lt i j => simp [evenCastCond, hregs]

/-- Translate a single `Instr .standard r` at index `pc` into a fixed-length 6-instruction block in
`Program .standard R` (`r + 8 ≤ R`) starting at `subBase + 6 * pc`:
- `rOne = ⟨r, _⟩` holds `1`, `rTwo = ⟨r + 1, _⟩` holds `2`, `rTmp = ⟨r + 2, _⟩` is scratch,
  `rLogPtr = ⟨r + 3, _⟩` is the odd undo-log pointer, and `rSubRes = ⟨r + 4, _⟩` receives the
  subroutine's halting output before jumping to `postSubPC`. -/
def evenTranslateInstr {r R : ℕ} (hr8 : r + 8 ≤ R) (subBase postSubPC pc : ℕ) :
    Instr .standard r → List (Instr .standard R) :=
  let hr : r ≤ R := by omega
  let rOne : Fin R := ⟨r, by omega⟩
  let rTwo : Fin R := ⟨r + 1, by omega⟩
  let rTmp : Fin R := ⟨r + 2, by omega⟩
  let rLogPtr : Fin R := ⟨r + 3, by omega⟩
  let rSubRes : Fin R := ⟨r + 4, by omega⟩
  let nextB := subBase + 6 * (pc + 1)
  let jNext : Instr .standard R := .jump nextB
  fun ins ↦ match ins with
  | .op (.const d v) =>
    [.op (.const (Fin.castLE hr d) v), jNext, jNext, jNext, jNext, jNext]
  | .op (.copy d s) =>
    [.op (.copy (Fin.castLE hr d) (Fin.castLE hr s)), jNext, jNext, jNext, jNext, jNext]
  | .op (.alu (.bin f) d args) =>
    [.op (.alu (.bin f) (Fin.castLE hr d) (Fin.castLE hr ∘ args)),
     jNext, jNext, jNext, jNext, jNext]
  | .op (.alu .width d _) =>
    let d' := Fin.castLE hr d
    [.op (.width d'), .op (.bin .sub d' d' rOne), jNext, jNext, jNext, jNext]
  | .op (.load d addr) =>
    let d' := Fin.castLE hr d
    let a' := Fin.castLE hr addr
    [.op (.bin .mul rTmp a' rTwo), .op (.load d' rTmp), jNext, jNext, jNext, jNext]
  | .op (.store addr val) =>
    let a' := Fin.castLE hr addr
    let v' := Fin.castLE hr val
    [.op (.bin .mul rTmp a' rTwo), .op (.store rTmp v'), .op (.store rLogPtr rTmp),
     .op (.bin .add rLogPtr rLogPtr rTwo), jNext, jNext]
  | .jump t =>
    [.jump (subBase + 6 * t), jNext, jNext, jNext, jNext, jNext]
  | .branch c t =>
    [.branch (evenCastCond hr c) (subBase + 6 * t), jNext, jNext, jNext, jNext, jNext]
  | .halt i =>
    [.op (.copy rSubRes (Fin.castLE hr i)), .jump postSubPC, jNext, jNext, jNext, jNext]
  | .rand dst src =>
    [.rand (Fin.castLE hr dst) (Fin.castLE hr src), jNext, jNext, jNext, jNext, jNext]

private lemma length_evenTranslateInstr {r R : ℕ} (hr8 : r + 8 ≤ R) (subBase postSubPC pc : ℕ)
    (ins : Instr .standard r) :
    (evenTranslateInstr hr8 subBase postSubPC pc ins).length = 6 := by
  cases ins with
  | op o =>
    cases o with
    | alu f d args => cases f <;> rfl
    | _ => rfl
  | _ => rfl

/-- Recursively translate `sub` starting at instruction index `pc`. -/
def evenTranslateProgAux {r R : ℕ} (hr8 : r + 8 ≤ R) (subBase postSubPC : ℕ) :
    ℕ → List (Instr .standard r) → Program .standard R
  | _, [] => []
  | pc, ins :: rest =>
    evenTranslateInstr hr8 subBase postSubPC pc ins ++
      evenTranslateProgAux hr8 subBase postSubPC (pc + 1) rest

/-- Full 6-instruction-stride even-memory translation of `sub : Program .standard r`. -/
def evenTranslateProg {r R : ℕ} (hr8 : r + 8 ≤ R) (sub : Program .standard r)
    (subBase postSubPC : ℕ) : Program .standard R :=
  evenTranslateProgAux hr8 subBase postSubPC 0 sub

private lemma length_evenTranslateProgAux {r R : ℕ} (hr8 : r + 8 ≤ R) (subBase postSubPC : ℕ) :
    ∀ (pc : ℕ) (xs : List (Instr .standard r)),
      (evenTranslateProgAux hr8 subBase postSubPC pc xs).length = 6 * xs.length
  | _, [] => rfl
  | pc, ins :: rest => by
    simp only [evenTranslateProgAux, List.length_append, length_evenTranslateInstr,
      length_evenTranslateProgAux hr8 subBase postSubPC (pc + 1) rest, List.length_cons]
    ring

/-- `evenTranslateProg` has exact instruction length `6 * sub.length`. -/
theorem length_evenTranslateProg {r R : ℕ} (hr8 : r + 8 ≤ R) (sub : Program .standard r)
    (subBase postSubPC : ℕ) :
    (evenTranslateProg hr8 sub subBase postSubPC).length = 6 * sub.length :=
  length_evenTranslateProgAux hr8 subBase postSubPC 0 sub

private lemma contains_evenTranslateProgAux {r R : ℕ} (hr8 : r + 8 ≤ R) (subBase postSubPC : ℕ)
    {p : Program .standard R} :
    ∀ (baseOff : ℕ) (xs : List (Instr .standard r)),
      p.Contains (subBase + 6 * baseOff)
        (evenTranslateProgAux hr8 subBase postSubPC baseOff xs) →
      ∀ (k : ℕ) {ins : Instr .standard r},
        xs[k]? = some ins →
        p.Contains (subBase + 6 * (baseOff + k))
          (evenTranslateInstr hr8 subBase postSubPC (baseOff + k) ins)
  | _, [], _, _, _, hk => by simp at hk
  | baseOff, hd :: tl, hcont, 0, ins, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simpa only [Nat.add_zero] using hcont.append_left
  | baseOff, hd :: tl, hcont, k + 1, ins, hk => by
    simp only [List.getElem?_cons_succ] at hk
    have hright := hcont.append_right
    rw [length_evenTranslateInstr,
      show subBase + 6 * baseOff + 6 = subBase + 6 * (baseOff + 1) from by ring] at hright
    simpa only [show baseOff + 1 + k = baseOff + (k + 1) from by omega] using
      contains_evenTranslateProgAux hr8 subBase postSubPC (baseOff + 1) tl hright k hk

private lemma contains_evenTranslateBlock {r R : ℕ} (hr8 : r + 8 ≤ R)
    {p : Program .standard R} {sub : Program .standard r} {subBase postSubPC pc : ℕ}
    {ins : Instr .standard r}
    (hcont : p.Contains subBase (evenTranslateProg hr8 sub subBase postSubPC))
    (hpc : sub[pc]? = some ins) :
    p.Contains (subBase + 6 * pc) (evenTranslateInstr hr8 subBase postSubPC pc ins) := by
  unfold evenTranslateProg at hcont
  have h0 : p.Contains (subBase + 6 * 0) (evenTranslateProgAux hr8 subBase postSubPC 0 sub) := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hcont
  simpa only [Nat.zero_add] using
    contains_evenTranslateProgAux hr8 subBase postSubPC 0 sub h0 pc hpc

/-! ### 3. Step-by-Step Simulation of `Runs (w - 1) sub` Inside `evenTranslateProg` -/

private structure EvenSimState {r R : ℕ} (hr8 : r + 8 ≤ R) (oddLogBase : ℕ)
    (subLen : ℕ) (x0 : Data R) (s : Data r) (y : Data R) (L : ℕ) : Prop where
  regs_eq : ∀ i : Fin r, y.regs (Fin.castLE (by omega : r ≤ R) i) = s.regs i
  even_mem : ∀ a : ℕ, y.mem (2 * a) = s.mem a
  reg_one : y.regs ⟨r, by omega⟩ = 1
  reg_two : y.regs ⟨r + 1, by omega⟩ = 2
  reg_log : y.regs ⟨r + 3, by omega⟩ = oddLogBase + 2 * L
  log_even : ∀ j < L, ∃ a : ℕ, y.mem (oddLogBase + 2 * j) = 2 * a
  nonzero_tracked : ∀ a : ℕ, y.mem (2 * a) ≠ 0 →
    a ≤ subLen ∨ ∃ j < L, y.mem (oddLogBase + 2 * j) = 2 * a
  odd_below : ∀ b : ℕ, 2 * b + 1 < oddLogBase → y.mem (2 * b + 1) = x0.mem (2 * b + 1)
  odd_above : ∀ b : ℕ, oddLogBase + 2 * L ≤ 2 * b + 1 → y.mem (2 * b + 1) = x0.mem (2 * b + 1)
  high_regs : ∀ q : Fin R, r + 5 ≤ q.val → y.regs q = x0.regs q

private lemma evenSim_set_low {r R : ℕ} (hr8 : r + 8 ≤ R) {oddLogBase subLen L : ℕ}
    {x0 y : Data R} {s : Data r}
    (hsim : EvenSimState hr8 oddLogBase subLen x0 s y L) (d : Fin r) (v : ℕ) :
    EvenSimState hr8 oddLogBase subLen x0 (s.set d v)
      (y.set (Fin.castLE (by omega : r ≤ R) d) v) L where
  regs_eq i := by
    by_cases hid : i = d
    · subst hid; simp
    · have hne : Fin.castLE (by omega : r ≤ R) i ≠ Fin.castLE (by omega : r ≤ R) d :=
        fun e ↦ hid ((Fin.castLE_injective _) e)
      simp [Function.update_of_ne hne, Function.update_of_ne hid, hsim.regs_eq i]
  even_mem := hsim.even_mem
  reg_one := (set_reg_ne' y v (by have := d.isLt; dsimp; omega)).trans hsim.reg_one
  reg_two := (set_reg_ne' y v (by have := d.isLt; dsimp; omega)).trans hsim.reg_two
  reg_log := (set_reg_ne' y v (by have := d.isLt; dsimp; omega)).trans hsim.reg_log
  log_even := hsim.log_even
  nonzero_tracked := hsim.nonzero_tracked
  odd_below := hsim.odd_below
  odd_above := hsim.odd_above
  high_regs q hq := (set_reg_ne' y v (by have := d.isLt; dsimp; omega)).trans (hsim.high_regs q hq)

private lemma step_evenTranslate_next {r R w : ℕ} (hr8 : r + 8 ≤ R) (hw : 1 ≤ w)
    {oddLogBase subLen subBase postSubPC : ℕ} (hodd : oddLogBase % 2 = 1)
    {p : Program .standard R} {sub : Program .standard r}
    (hcont : p.Contains subBase (evenTranslateProg hr8 sub subBase postSubPC))
    {s t : State r} {x0 y : Data R} {L : ℕ}
    (hstep : Next (w - 1) sub s t)
    (hbnd : s.data.Bounded (w - 1))
    (hsim : EvenSimState hr8 oddLogBase subLen x0 s.data y L)
    (hfit_log : Fits w (oddLogBase + 2 * (L + 1))) :
    ∃ (y' : Data R) (L' dm : ℕ),
      Runs w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * t.pc, y'⟩ dm ∧
      dm ≤ 5 ∧ L' ≤ L + 1 ∧
      EvenSimState hr8 oddLogBase subLen x0 t.data y' L' := by
  let hr : r ≤ R := by omega
  let rOne : Fin R := ⟨r, by omega⟩
  let rTwo : Fin R := ⟨r + 1, by omega⟩
  let rTmp : Fin R := ⟨r + 2, by omega⟩
  let rLogPtr : Fin R := ⟨r + 3, by omega⟩
  let nextB := subBase + 6 * (s.pc + 1)
  unfold Next step at hstep
  cases hpc : sub[s.pc]? with
  | none => simp [hpc] at hstep
  | some ins =>
    rw [hpc] at hstep
    have hblk := contains_evenTranslateBlock hr8 hcont hpc
    cases ins with
    | halt _ => simp at hstep
    | rand _ _ => simp at hstep
    | jump tgt =>
      cases hstep
      have h0 : p[subBase + 6 * s.pc]? = some (.jump (subBase + 6 * tgt)) := by
        simpa [evenTranslateInstr] using hblk.getElem? (by decide : 0 < 6)
      exact ⟨y, L, 1, (Relation.RelatesInSteps.refl _).tail _ _ _ 0 (step_jump h0), by decide,
        Nat.le_succ L, hsim⟩
    | branch c tgt =>
      cases hstep
      have h0 : p[subBase + 6 * s.pc]? =
          some (.branch (evenCastCond hr c) (subBase + 6 * tgt)) := by
        simpa [evenTranslateInstr, hr] using hblk.getElem? (by decide : 0 < 6)
      have h1 : p[subBase + 6 * s.pc + 1]? = some (.jump nextB) := by
        simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 1 < 6)
      have hiff := holds_evenCastCond hr c s.data y hsim.regs_eq
      by_cases hc : c.Holds s.data
      · have hcy : (evenCastCond hr c).Holds y := hiff.mpr hc
        have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * tgt, y⟩ := by
          simpa [Next, hcy] using step_branch (w := w) (s := ⟨subBase + 6 * s.pc, y⟩) h0
        simpa [hc] using ⟨y, L, 1, (Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1, by decide,
          Nat.le_succ L, hsim⟩
      · have hcy : ¬(evenCastCond hr c).Holds y := mt hiff.mp hc
        have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y⟩ := by
          simpa [Next, hcy] using step_branch (w := w) (s := ⟨subBase + 6 * s.pc, y⟩) h0
        have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y⟩ ⟨nextB, y⟩ := step_jump h1
        refine ⟨y, L, 2, ?_, by decide, Nat.le_succ L, ?_⟩
        · simpa [hc, nextB] using
            ((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2
        · simpa [hc] using hsim
    | op o =>
      cases o with
      | const d v =>
        simp only [Op.eval_const] at hstep
        cases hput : s.data.put (w - 1) d v with
        | none => simp [hput] at hstep
        | some x =>
          rw [hput] at hstep
          cases hstep
          obtain ⟨hfit_v, rfl⟩ := Data.put_eq_some.mp hput
          have hfit_w : Fits w v := hfit_v.mono (Nat.sub_le w 1)
          let d' := Fin.castLE hr d
          have h0 : p[subBase + 6 * s.pc]? = some (.op (.const d' v)) := by
            simpa [evenTranslateInstr, d', hr] using hblk.getElem? (by decide : 0 < 6)
          have h1 : p[subBase + 6 * s.pc + 1]? = some (.jump nextB) := by
            simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 1 < 6)
          let y1 := y.set d' v
          have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y1⟩ :=
            step_op h0 (Data.put_of_fits hfit_w)
          have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y1⟩ ⟨nextB, y1⟩ := step_jump h1
          exact ⟨y1, L, 2,
            ((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2,
            by decide, Nat.le_succ L, evenSim_set_low hr8 hsim d v⟩
      | copy d src =>
        simp only [Op.eval_copy] at hstep
        cases hstep
        let d' := Fin.castLE hr d
        let src' := Fin.castLE hr src
        have h0 : p[subBase + 6 * s.pc]? = some (.op (.copy d' src')) := by
          simpa [evenTranslateInstr, d', src', hr] using hblk.getElem? (by decide : 0 < 6)
        have h1 : p[subBase + 6 * s.pc + 1]? = some (.jump nextB) := by
          simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 1 < 6)
        let y1 := y.set d' (y.regs src')
        have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y1⟩ :=
          step_op h0 rfl
        have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y1⟩ ⟨nextB, y1⟩ := step_jump h1
        have hy1_eq : y1 = y.set d' (s.data.regs src) := by simp [y1, src', hsim.regs_eq src]
        exact ⟨y1, L, 2,
          ((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2,
          by decide, Nat.le_succ L, hy1_eq ▸ evenSim_set_low hr8 hsim d (s.data.regs src)⟩
      | alu f d args =>
        cases f with
        | bin bf =>
          dsimp only at hstep
          cases hev : (Op.alu (B := .standard) (.bin bf) d args).eval (w - 1) s.data with
          | none => simp [hev] at hstep
          | some x =>
            rw [hev] at hstep
            cases hstep
            obtain ⟨val, hinterp, hfit_v, rfl⟩ := Op.eval_alu_eq_some.mp hev
            have hfit_w : Fits w val := hfit_v.mono (Nat.sub_le w 1)
            let d' := Fin.castLE hr d
            let args' := Fin.castLE hr ∘ args
            have hcomp : y.regs ∘ args' = s.data.regs ∘ args := by
              funext j; exact hsim.regs_eq (args j)
            have hinterp_w : Basis.standard.interp w (.bin bf) (y.regs ∘ args') = some val := by
              rw [hcomp]; exact hinterp
            have hev_w :
                (Op.alu (B := .standard) (.bin bf) d' args').eval w y = some (y.set d' val) :=
              Op.eval_alu_eq_some.mpr ⟨val, hinterp_w, hfit_w, rfl⟩
            have h0 : p[subBase + 6 * s.pc]? = some (.op (.alu (.bin bf) d' args')) := by
              simpa [evenTranslateInstr, d', args', hr] using hblk.getElem? (by decide : 0 < 6)
            have h1 : p[subBase + 6 * s.pc + 1]? = some (.jump nextB) := by
              simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 1 < 6)
            let y1 := y.set d' val
            have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y1⟩ :=
              step_op h0 hev_w
            have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y1⟩ ⟨nextB, y1⟩ := step_jump h1
            exact ⟨y1, L, 2,
              ((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2,
              by decide, Nat.le_succ L, evenSim_set_low hr8 hsim d val⟩
        | width =>
          dsimp only at hstep
          cases hev : (Op.alu (B := .standard) .width d args).eval (w - 1) s.data with
          | none => simp [hev] at hstep
          | some x =>
            rw [hev] at hstep
            cases hstep
            obtain ⟨val, hinterp, _, rfl⟩ := Op.eval_alu_eq_some.mp hev
            have hval : val = w - 1 := Option.some.inj hinterp.symm
            subst hval
            let d' := Fin.castLE hr d
            have h0 : p[subBase + 6 * s.pc]? = some (.op (.width d')) := by
              simpa [evenTranslateInstr, d', hr] using hblk.getElem? (by decide : 0 < 6)
            have h1 : p[subBase + 6 * s.pc + 1]? = some (.op (.bin .sub d' d' rOne)) := by
              simpa [evenTranslateInstr, d', rOne, hr] using hblk.getElem? (by decide : 1 < 6)
            have h2 : p[subBase + 6 * s.pc + 2]? = some (.jump nextB) := by
              simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 2 < 6)
            let y1 := y.set d' w
            let y2 := y1.set d' (w - 1)
            have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y1⟩ :=
              step_op h0 (Op.eval_width w d' y)
            have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y1⟩ ⟨subBase + 6 * s.pc + 2, y2⟩ := by
              have hy1_d : y1.regs d' = w := set_reg_eq' y d' w
              have hy1_one : y1.regs rOne = 1 :=
                (set_reg_ne' y w (by have := d.isLt; dsimp [d', rOne]; omega)).trans hsim.reg_one
              have hev2 : (Op.bin .sub d' d' rOne).eval w y1 = some y2 := by
                rw [Op.eval_bin, BinOp.eval, hy1_d, hy1_one]
                exact Data.put_of_fits (fits_pred_self w)
              exact step_op h1 hev2
            have hs3 : Next w p ⟨subBase + 6 * s.pc + 2, y2⟩ ⟨nextB, y2⟩ := step_jump h2
            have hy2_eq : y2 = y.set d' (w - 1) := Data.set_set y d' w (w - 1)
            exact ⟨y2, L, 3,
              (((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2).tail
                _ _ _ 2 hs3,
              by decide, Nat.le_succ L, hy2_eq ▸ evenSim_set_low hr8 hsim d (w - 1)⟩
      | load d addr =>
        simp only [Op.eval_load] at hstep
        cases hstep
        let d' := Fin.castLE hr d
        let a' := Fin.castLE hr addr
        let aVal := s.data.regs addr
        have hf2 : Fits w (aVal * 2) := (fits_two_mul_of_fits_pred hw (hbnd.1 addr)).1
        have h0 : p[subBase + 6 * s.pc]? = some (.op (.bin .mul rTmp a' rTwo)) := by
          simpa [evenTranslateInstr, a', rTmp, rTwo, hr] using hblk.getElem? (by decide : 0 < 6)
        have h1 : p[subBase + 6 * s.pc + 1]? = some (.op (.load d' rTmp)) := by
          simpa [evenTranslateInstr, d', rTmp, hr] using hblk.getElem? (by decide : 1 < 6)
        have h2 : p[subBase + 6 * s.pc + 2]? = some (.jump nextB) := by
          simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 2 < 6)
        let y1 := y.set rTmp (2 * aVal)
        let y2 := y1.set d' (s.data.mem aVal)
        have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y1⟩ := by
          have hev1 : (Op.bin .mul rTmp a' rTwo).eval w y = some y1 := by
            rw [Op.eval_bin, BinOp.eval, hsim.regs_eq addr, hsim.reg_two,
              show aVal * 2 = 2 * aVal from Nat.mul_comm aVal 2]
            exact Data.put_of_fits (Nat.mul_comm aVal 2 ▸ hf2)
          exact step_op h0 hev1
        have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y1⟩ ⟨subBase + 6 * s.pc + 2, y2⟩ := by
          have hev2 : (Op.load (B := .standard) d' rTmp).eval w y1 = some y2 := by
            simp [Op.eval_load, y1, y2, hsim.even_mem aVal]
          exact step_op h1 hev2
        have hs3 : Next w p ⟨subBase + 6 * s.pc + 2, y2⟩ ⟨nextB, y2⟩ := step_jump h2
        refine ⟨y2, L, 3,
          (((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2).tail _ _ _ 2 hs3,
          by decide, Nat.le_succ L, ?_⟩
        refine
          { regs_eq := fun i ↦ by
              by_cases hid : i = d
              · subst hid; simp [y2, d', aVal]
              · have hne1 : Fin.castLE hr i ≠ d' := fun e ↦ hid ((Fin.castLE_injective hr) e)
                have hne2 : (Fin.castLE hr i).val ≠ rTmp.val := by
                  have := i.isLt; dsimp [rTmp]; omega
                rw [set_reg_ne' y1 _ (fun e ↦ hne1 (Fin.ext e)), set_reg_ne' y _ hne2]
                simp only [Data.set_regs, Function.update_of_ne hid]
                exact hsim.regs_eq i
            even_mem := hsim.even_mem
            reg_one := by
              rw [set_reg_ne' y1 _ (by have := d.isLt; dsimp [d', rOne]; omega),
                set_reg_ne' y _ (by dsimp [rTmp, rOne]; omega)]
              exact hsim.reg_one
            reg_two := by
              rw [set_reg_ne' y1 _ (by have := d.isLt; dsimp [d', rTwo]; omega),
                set_reg_ne' y _ (by dsimp [rTmp, rTwo]; omega)]
              exact hsim.reg_two
            reg_log := by
              rw [set_reg_ne' y1 _ (by have := d.isLt; dsimp [d', rLogPtr]; omega),
                set_reg_ne' y _ (by dsimp [rTmp, rLogPtr]; omega)]
              exact hsim.reg_log
            log_even := hsim.log_even
            nonzero_tracked := hsim.nonzero_tracked
            odd_below := hsim.odd_below
            odd_above := hsim.odd_above
            high_regs := fun q hq ↦ by
              rw [set_reg_ne' y1 _ (by have := d.isLt; dsimp [d']; omega),
                set_reg_ne' y _ (by dsimp [rTmp]; omega)]
              exact hsim.high_regs q hq }
      | store addr val =>
        simp only [Op.eval_store] at hstep
        cases hstep
        let a' := Fin.castLE hr addr
        let v' := Fin.castLE hr val
        let aVal := s.data.regs addr
        let vVal := s.data.regs val
        have hf2 : Fits w (2 * aVal) := (fits_two_mul_of_fits_pred hw (hbnd.1 addr)).2
        have h0 : p[subBase + 6 * s.pc]? = some (.op (.bin .mul rTmp a' rTwo)) := by
          simpa [evenTranslateInstr, a', rTmp, rTwo, hr] using hblk.getElem? (by decide : 0 < 6)
        have h1 : p[subBase + 6 * s.pc + 1]? = some (.op (.store rTmp v')) := by
          simpa [evenTranslateInstr, v', rTmp, hr] using hblk.getElem? (by decide : 1 < 6)
        have h2 : p[subBase + 6 * s.pc + 2]? = some (.op (.store rLogPtr rTmp)) := by
          simpa [evenTranslateInstr, rLogPtr, rTmp] using hblk.getElem? (by decide : 2 < 6)
        have h3 : p[subBase + 6 * s.pc + 3]? = some (.op (.bin .add rLogPtr rLogPtr rTwo)) := by
          simpa [evenTranslateInstr, rLogPtr, rTwo] using hblk.getElem? (by decide : 3 < 6)
        have h4 : p[subBase + 6 * s.pc + 4]? = some (.jump nextB) := by
          simpa [evenTranslateInstr, nextB] using hblk.getElem? (by decide : 4 < 6)
        let y1 := y.set rTmp (2 * aVal)
        let y2 := y1.write (2 * aVal) vVal
        let y3 := y2.write (oddLogBase + 2 * L) (2 * aVal)
        let y4 := y3.set rLogPtr (oddLogBase + 2 * (L + 1))
        have hs1 : Next w p ⟨subBase + 6 * s.pc, y⟩ ⟨subBase + 6 * s.pc + 1, y1⟩ := by
          have hev1 : (Op.bin .mul rTmp a' rTwo).eval w y = some y1 := by
            rw [Op.eval_bin, BinOp.eval, hsim.regs_eq addr, hsim.reg_two,
              show aVal * 2 = 2 * aVal from Nat.mul_comm aVal 2]
            exact Data.put_of_fits hf2
          exact step_op h0 hev1
        have hs2 : Next w p ⟨subBase + 6 * s.pc + 1, y1⟩ ⟨subBase + 6 * s.pc + 2, y2⟩ := by
          have hy1_tmp : y1.regs rTmp = 2 * aVal := set_reg_eq' y rTmp _
          have hy1_v : y1.regs v' = vVal :=
            (set_reg_ne' y _ (by have := val.isLt; dsimp [v', rTmp]; omega)).trans
              (hsim.regs_eq val)
          have hev2 : (Op.store (B := .standard) rTmp v').eval w y1 = some y2 := by
            simp [Op.eval_store, y2, hy1_tmp, hy1_v]
          exact step_op h1 hev2
        have hs3 : Next w p ⟨subBase + 6 * s.pc + 2, y2⟩ ⟨subBase + 6 * s.pc + 3, y3⟩ := by
          have hy2_log : y2.regs rLogPtr = oddLogBase + 2 * L :=
            (set_reg_ne' y _ (by dsimp [rLogPtr, rTmp]; omega)).trans hsim.reg_log
          have hy2_tmp : y2.regs rTmp = 2 * aVal := set_reg_eq' y rTmp _
          have hev3 : (Op.store (B := .standard) rLogPtr rTmp).eval w y2 = some y3 := by
            simp [Op.eval_store, y3, hy2_log, hy2_tmp]
          exact step_op h2 hev3
        have hs4 : Next w p ⟨subBase + 6 * s.pc + 3, y3⟩ ⟨subBase + 6 * s.pc + 4, y4⟩ := by
          have hy3_log : y3.regs rLogPtr = oddLogBase + 2 * L :=
            (set_reg_ne' y _ (by dsimp [rLogPtr, rTmp]; omega)).trans hsim.reg_log
          have hy3_two : y3.regs rTwo = 2 :=
            (set_reg_ne' y _ (by dsimp [rTwo, rTmp]; omega)).trans hsim.reg_two
          have hev4 : (Op.bin .add rLogPtr rLogPtr rTwo).eval w y3 = some y4 := by
            rw [Op.eval_bin, BinOp.eval, hy3_log, hy3_two,
              show oddLogBase + 2 * L + 2 = oddLogBase + 2 * (L + 1) from by ring]
            exact Data.put_of_fits hfit_log
          exact step_op h3 hev4
        have hs5 : Next w p ⟨subBase + 6 * s.pc + 4, y4⟩ ⟨nextB, y4⟩ := step_jump h4
        have hodd_slot : (oddLogBase + 2 * L) % 2 = 1 := by omega
        refine ⟨y4, L + 1, 5,
          (((((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs1).tail _ _ _ 1 hs2).tail _ _ _ 2
            hs3).tail _ _ _ 3 hs4).tail _ _ _ 4 hs5,
          le_rfl, le_rfl, ?_⟩
        refine
          { regs_eq := fun i ↦ by
              rw [set_reg_ne' y3 _ (by have := i.isLt; dsimp [rLogPtr]; omega)]
              change y1.regs (Fin.castLE hr i) = s.data.regs i
              rw [set_reg_ne' y _ (by have := i.isLt; dsimp [rTmp]; omega)]
              exact hsim.regs_eq i
            even_mem := fun a ↦ by
              have hne_odd : 2 * a ≠ oddLogBase + 2 * L := fun e ↦ by omega
              change y3.mem (2 * a) = (s.data.write aVal vVal).mem a
              simp only [y3, y2, y1, Data.write_mem, Data.set_mem, Function.update_of_ne hne_odd]
              by_cases ha : a = aVal
              · subst ha; simp
              · have hne2 : 2 * a ≠ 2 * aVal := by omega
                simp [Function.update_of_ne ha, Function.update_of_ne hne2, hsim.even_mem a]
            reg_one := by
              rw [set_reg_ne' y3 _ (by dsimp [rOne, rLogPtr]; omega)]
              change y1.regs rOne = 1
              rw [set_reg_ne' y _ (by dsimp [rOne, rTmp]; omega)]
              exact hsim.reg_one
            reg_two := by
              rw [set_reg_ne' y3 _ (by dsimp [rTwo, rLogPtr]; omega)]
              change y1.regs rTwo = 2
              rw [set_reg_ne' y _ (by dsimp [rTwo, rTmp]; omega)]
              exact hsim.reg_two
            reg_log := set_reg_eq' y3 rLogPtr _
            log_even := fun j hj ↦ by
              change ∃ a, y3.mem (oddLogBase + 2 * j) = 2 * a
              by_cases hjL : j = L
              · subst hjL
                exact ⟨aVal, by simp [y3]⟩
              · have hne1 : oddLogBase + 2 * j ≠ oddLogBase + 2 * L := by omega
                have hne2 : oddLogBase + 2 * j ≠ 2 * aVal := by omega
                simp only [y3, y2, y1, Data.write_mem, Data.set_mem,
                  Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact hsim.log_even j (by omega)
            nonzero_tracked := fun a hnz ↦ by
              have hne_odd : 2 * a ≠ oddLogBase + 2 * L := by omega
              by_cases ha : a = aVal
              · subst ha
                exact Or.inr ⟨L, Nat.lt_succ_self L, by simp [y4, y3]⟩
              · have hne2 : 2 * a ≠ 2 * aVal := by omega
                have hy_nz : y.mem (2 * a) ≠ 0 := by
                  simpa [y4, y3, y2, y1, Function.update_of_ne hne_odd,
                    Function.update_of_ne hne2] using hnz
                rcases hsim.nonzero_tracked a hy_nz with hle | ⟨j, hjL, hjEq⟩
                · exact Or.inl hle
                · refine Or.inr ⟨j, Nat.lt_succ_of_lt hjL, ?_⟩
                  have hne_j1 : oddLogBase + 2 * j ≠ oddLogBase + 2 * L := by omega
                  have hne_j2 : oddLogBase + 2 * j ≠ 2 * aVal := by omega
                  simpa [y4, y3, y2, y1, Function.update_of_ne hne_j1,
                    Function.update_of_ne hne_j2] using hjEq
            odd_below := fun b hb ↦ by
              have hne1 : 2 * b + 1 ≠ oddLogBase + 2 * L := by omega
              have hne2 : 2 * b + 1 ≠ 2 * aVal := (even_ne_odd aVal b).symm
              simpa [y4, y3, y2, y1, Function.update_of_ne hne1,
                Function.update_of_ne hne2] using hsim.odd_below b hb
            odd_above := fun b hb ↦ by
              have hne1 : 2 * b + 1 ≠ oddLogBase + 2 * L := by omega
              have hne2 : 2 * b + 1 ≠ 2 * aVal := (even_ne_odd aVal b).symm
              simpa [y4, y3, y2, y1, Function.update_of_ne hne1,
                Function.update_of_ne hne2] using hsim.odd_above b (by omega)
            high_regs := fun q hq ↦ by
              rw [set_reg_ne' y3 _ (by dsimp [rLogPtr]; omega)]
              change y1.regs q = x0.regs q
              rw [set_reg_ne' y _ (by dsimp [rTmp]; omega)]
              exact hsim.high_regs q hq }

private lemma runs_evenTranslate_chain {r R w : ℕ} (hr8 : r + 8 ≤ R) (hw : 1 ≤ w)
    {oddLogBase subBase postSubPC : ℕ} (hodd : oddLogBase % 2 = 1)
    {p : Program .standard R} {sub : Program .standard r} {subInp : List ℕ}
    (hfit_inp : InputFits (w - 1) subInp)
    (hcont : p.Contains subBase (evenTranslateProg hr8 sub subBase postSubPC))
    {t_s : State r} {m : ℕ} (hruns : Runs (w - 1) sub (.init subInp) t_s m)
    {x0 : Data R}
    (hsim0 : EvenSimState hr8 oddLogBase subInp.length x0 (Data.init subInp) x0 0)
    (hfit_log : Fits w (oddLogBase + 2 * m + 2)) :
    ∃ (y : Data R) (L steps : ℕ),
      Runs w p ⟨subBase, x0⟩ ⟨subBase + 6 * t_s.pc, y⟩ steps ∧
      steps ≤ 5 * m ∧ L ≤ m ∧
      EvenSimState hr8 oddLogBase subInp.length x0 t_s.data y L := by
  induction hruns with
  | refl =>
    exact ⟨x0, 0, 0, Relation.RelatesInSteps.refl (⟨subBase, x0⟩ : State R),
      Nat.zero_le _, Nat.zero_le _, hsim0⟩
  | tail u t k hru hstep ih =>
    obtain ⟨yu, Lu, steps_u, hruns_u, hst_le, hL_le, hsim_u⟩ :=
      ih (hfit_log.of_le (by omega))
    have hbnd_u : u.data.Bounded (w - 1) := Runs.bounded_init hru hfit_inp
    obtain ⟨yt, Lt, dm, hruns_step, hdm_le, hLt_le, hsim_t⟩ :=
      step_evenTranslate_next hr8 hw hodd hcont hstep hbnd_u hsim_u
        (hfit_log.of_le (by omega))
    exact ⟨yt, Lt, steps_u + dm, hruns_u.trans hruns_step, by omega, by omega, hsim_t⟩

/-- Full simulation of a halting subroutine run `Runs (w - 1) sub (.init subInp) t_s m` +
`step (w - 1) sub t_s = .halt subVal` inside `evenTranslateProg`, landing at `postSubPC` with
`rSubRes = subVal` and `y.mem (2 * a) = t_s.data.mem a`. -/
theorem runs_evenTranslateProg_halt {r R w : ℕ} (hr8 : r + 8 ≤ R) (hw : 1 ≤ w)
    {oddLogBase subBase postSubPC : ℕ} (hodd : oddLogBase % 2 = 1)
    {p : Program .standard R} {sub : Program .standard r} {subInp : List ℕ}
    (hfit_inp : InputFits (w - 1) subInp)
    (hcont : p.Contains subBase (evenTranslateProg hr8 sub subBase postSubPC))
    {t_s : State r} {m subVal : ℕ}
    (hruns : Runs (w - 1) sub (.init subInp) t_s m)
    (hhalt : step (w - 1) sub t_s = .halt subVal)
    {x0 : Data R}
    (hlow0 : ∀ i : Fin r, x0.regs (Fin.castLE (by omega : r ≤ R) i) = 0)
    (heven0 : ∀ a : ℕ, x0.mem (2 * a) = (Data.init subInp : Data r).mem a)
    (hone0 : x0.regs ⟨r, by omega⟩ = 1)
    (htwo0 : x0.regs ⟨r + 1, by omega⟩ = 2)
    (hlog0 : x0.regs ⟨r + 3, by omega⟩ = oddLogBase)
    (hfit_log : Fits w (oddLogBase + 2 * m + 2)) :
    ∃ (y_sub : Data R) (L steps_sub : ℕ),
      Runs w p ⟨subBase, x0⟩ ⟨postSubPC, y_sub⟩ steps_sub ∧
      steps_sub ≤ 5 * m + 2 ∧ L ≤ m ∧
      y_sub.regs ⟨r + 4, by omega⟩ = subVal ∧
      y_sub.regs ⟨r + 3, by omega⟩ = oddLogBase + 2 * L ∧
      (∀ a : ℕ, y_sub.mem (2 * a) = t_s.data.mem a) ∧
      (∀ j < L, ∃ a : ℕ, y_sub.mem (oddLogBase + 2 * j) = 2 * a) ∧
      (∀ a : ℕ, y_sub.mem (2 * a) ≠ 0 →
        a ≤ subInp.length ∨ ∃ j < L, y_sub.mem (oddLogBase + 2 * j) = 2 * a) ∧
      (∀ b : ℕ, 2 * b + 1 < oddLogBase → y_sub.mem (2 * b + 1) = x0.mem (2 * b + 1)) ∧
      (∀ b : ℕ, oddLogBase + 2 * L ≤ 2 * b + 1 → y_sub.mem (2 * b + 1) = x0.mem (2 * b + 1)) ∧
      (∀ q : Fin R, r + 5 ≤ q.val → y_sub.regs q = x0.regs q) := by
  have hsim0 : EvenSimState hr8 oddLogBase subInp.length x0 (Data.init subInp) x0 0 :=
    { regs_eq := fun i ↦ by rw [hlow0 i]; rfl
      even_mem := heven0
      reg_one := hone0
      reg_two := htwo0
      reg_log := by simpa using hlog0
      log_even := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
      nonzero_tracked := fun a hnz ↦ Or.inl <| by
        rw [heven0 a] at hnz
        by_contra hgt
        cases a with
        | zero => omega
        | succ idx =>
          have hge : subInp.length ≤ idx := by omega
          simp [Data.init_mem_succ, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hge] at hnz
      odd_below := fun _ _ ↦ rfl
      odd_above := fun _ _ ↦ rfl
      high_regs := fun _ _ ↦ rfl }
  obtain ⟨yh, L, steps, hruns_mid, hst_le, hL_le, hsim⟩ :=
    runs_evenTranslate_chain hr8 hw hodd hfit_inp hcont hruns hsim0 hfit_log
  unfold step at hhalt
  cases hpc : sub[t_s.pc]? with
  | none => simp [hpc] at hhalt
  | some ins =>
    rw [hpc] at hhalt
    cases ins with
    | op o => cases ho : o.eval (w - 1) t_s.data <;> simp [ho] at hhalt
    | jump _ => simp at hhalt
    | branch _ _ => simp at hhalt
    | rand _ _ => simp at hhalt
    | halt i =>
      have hi_val : t_s.data.regs i = subVal := Outcome.halt.inj hhalt
      have hblk := contains_evenTranslateBlock hr8 hcont hpc
      let hr : r ≤ R := by omega
      let rSubRes : Fin R := ⟨r + 4, by omega⟩
      have h0 : p[subBase + 6 * t_s.pc]? = some (.op (.copy rSubRes (Fin.castLE hr i))) := by
        simpa [evenTranslateInstr, rSubRes, hr] using hblk.getElem? (by decide : 0 < 6)
      have h1 : p[subBase + 6 * t_s.pc + 1]? = some (.jump postSubPC) := by
        simpa [evenTranslateInstr] using hblk.getElem? (by decide : 1 < 6)
      let y_sub := yh.set rSubRes (yh.regs (Fin.castLE hr i))
      have hs1 : Next w p ⟨subBase + 6 * t_s.pc, yh⟩ ⟨subBase + 6 * t_s.pc + 1, y_sub⟩ :=
        step_op h0 rfl
      have hs2 : Next w p ⟨subBase + 6 * t_s.pc + 1, y_sub⟩ ⟨postSubPC, y_sub⟩ :=
        step_jump h1
      refine ⟨y_sub, L, (steps + 1) + 1,
        (hruns_mid.tail _ _ _ steps hs1).tail _ _ _ (steps + 1) hs2,
        by omega, hL_le, ?_, ?_, hsim.even_mem, hsim.log_even, hsim.nonzero_tracked,
        hsim.odd_below, hsim.odd_above, ?_⟩
      · change y_sub.regs rSubRes = subVal
        simp [y_sub, hsim.regs_eq i, hi_val]
      · rw [set_reg_ne' yh _ (by dsimp [rSubRes]; omega)]; exact hsim.reg_log
      · intro q hq
        rw [set_reg_ne' yh _ (by dsimp [rSubRes]; omega)]
        exact hsim.high_regs q hq

/-! ### 4. Pre-Subroutine Low-Register Zeroing and Post-Subroutine Undo Cleanup -/

/-- Zero registers `0 .. m - 1` (using `rTmp = ⟨r + 2, _⟩` on base case `0`) while preserving
memory and registers `r .. R - 1` except `rTmp`. -/
def evenZeroLowRegs {R : ℕ} : (m : ℕ) → m ≤ R → (rTmp : Fin R) → Code .standard R
  | 0, _, rTmp => .op (.const rTmp 0)
  | m + 1, hm, rTmp =>
    .seq (evenZeroLowRegs m (Nat.le_of_succ_le hm) rTmp)
      (.op (.const ⟨m, by omega⟩ 0))

private lemma exec_evenZeroLowRegs {R w : ℕ} (rTmp : Fin R) :
    ∀ (m : ℕ) (hm : m ≤ R), m ≤ rTmp.val → ∀ (x : Data R),
      ∃ y : Data R,
        ExecWithin w (evenZeroLowRegs m hm rTmp) x y (m + 1) ∧
        y.mem = x.mem ∧
        (∀ (j : ℕ) (hj : j < m), y.regs ⟨j, lt_of_lt_of_le hj hm⟩ = 0) ∧
        ∀ q : Fin R, m ≤ q.val → q ≠ rTmp → y.regs q = x.regs q
  | 0, _, _, x => by
    let y := x.set rTmp 0
    refine ⟨y, ExecWithin.const (B := .standard) (fits_zero w), rfl,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun q _ hne ↦ ?_⟩
    simp [y, Function.update_of_ne hne]
  | m + 1, hm, hTmp, x => by
    obtain ⟨z, ez, hz_mem, hz_low, hz_high⟩ :=
      exec_evenZeroLowRegs rTmp m (Nat.le_of_succ_le hm) (by omega) x
    let y := z.set ⟨m, by omega⟩ 0
    have ey : ExecWithin (B := .standard) w (.op (.const ⟨m, by omega⟩ 0)) z y 1 :=
      ExecWithin.const (fits_zero w)
    refine ⟨y, (ez.seq ey).mono (by omega), hz_mem, fun j hj ↦ ?_, fun q hge hne ↦ ?_⟩
    · by_cases hjm : j = m
      · subst hjm; simp [y]
      · rw [set_reg_ne' z 0 (by dsimp; omega)]
        exact hz_low j (by omega)
    · rw [set_reg_ne' z 0 (by dsimp; omega)]
      exact hz_high q (by omega) hne

/-- Post-subroutine cleanup `Code .standard R` (`r + 8 ≤ R`):
1. iterates `rTmp` over `[rOddBase, rLogPtr)` by `2`, zeroing `mem[mem[rTmp]]` and `mem[rTmp]`;
2. iterates `rTmp` over `[0, 2 * rInpLen + 2)` by `2`, zeroing `mem[rTmp]`;
leaving all even cells `0`, all odd cells `≥ oddLogBase` `0`, all odd cells `< oddLogBase`
unchanged, and all registers `≥ r + 6` (`rOddBase`, `rCont`, and outer registers) unchanged. -/
def evenCleanupCode {r R : ℕ} (hr8 : r + 8 ≤ R) : Code .standard R :=
  let rOne : Fin R := ⟨r, by omega⟩
  let rTwo : Fin R := ⟨r + 1, by omega⟩
  let rTmp : Fin R := ⟨r + 2, by omega⟩
  let rLogPtr : Fin R := ⟨r + 3, by omega⟩
  let rSubRes : Fin R := ⟨r + 4, by omega⟩
  let rInpLen : Fin R := ⟨r + 5, by omega⟩
  let rOddBase : Fin R := ⟨r + 6, by omega⟩
  let loop1Body : Code .standard R :=
    .seq (.op (.load rOne rTmp)) <|
    .seq (.op (.store rOne rSubRes)) <|
    .seq (.op (.store rTmp rSubRes)) <|
    .op (.bin .add rTmp rTmp rTwo)
  let loop2Body : Code .standard R :=
    .seq (.op (.store rTmp rSubRes)) <|
    .op (.bin .add rTmp rTmp rTwo)
  .seq (.op (.const rTwo 2)) <|
  .seq (.op (.const rSubRes 0)) <|
  .seq (.op (.copy rTmp rOddBase)) <|
  .seq (.loop (.lt rTmp rLogPtr) loop1Body) <|
  .seq (.op (.bin .mul rLogPtr rInpLen rTwo)) <|
  .seq (.op (.bin .add rLogPtr rLogPtr rTwo)) <|
  .seq (.op (.const rTmp 0)) <|
  .loop (.lt rTmp rLogPtr) loop2Body

private lemma exec_evenCleanupCode {r R w oddLogBase L subLen : ℕ} (hr8 : r + 8 ≤ R)
    (hodd : oddLogBase % 2 = 1) (y : Data R)
    (hf2 : Fits w 2)
    (hf_log : Fits w (oddLogBase + 2 * L))
    (hf_inp : Fits w (2 * subLen + 2))
    (hy_base : y.regs ⟨r + 6, by omega⟩ = oddLogBase)
    (hy_log : y.regs ⟨r + 3, by omega⟩ = oddLogBase + 2 * L)
    (hy_len : y.regs ⟨r + 5, by omega⟩ = subLen)
    (hlog_even : ∀ j < L, ∃ a : ℕ, y.mem (oddLogBase + 2 * j) = 2 * a)
    (htracked : ∀ a : ℕ, y.mem (2 * a) ≠ 0 →
      a ≤ subLen ∨ ∃ j < L, y.mem (oddLogBase + 2 * j) = 2 * a)
    (hodd_above : ∀ b : ℕ, oddLogBase + 2 * L ≤ 2 * b + 1 → y.mem (2 * b + 1) = 0) :
    ∃ z : Data R,
      ExecWithin w (evenCleanupCode hr8) y z (6 * L + 4 * subLen + 16) ∧
      (∀ a : ℕ, z.mem (2 * a) = 0) ∧
      (∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → z.mem (2 * b + 1) = 0) ∧
      (∀ b : ℕ, 2 * b + 1 < oddLogBase → z.mem (2 * b + 1) = y.mem (2 * b + 1)) ∧
      (∀ q : Fin R, r + 6 ≤ q.val → z.regs q = y.regs q) := by
  let rOne : Fin R := ⟨r, by omega⟩
  let rTwo : Fin R := ⟨r + 1, by omega⟩
  let rTmp : Fin R := ⟨r + 2, by omega⟩
  let rLogPtr : Fin R := ⟨r + 3, by omega⟩
  let rSubRes : Fin R := ⟨r + 4, by omega⟩
  let rInpLen : Fin R := ⟨r + 5, by omega⟩
  let rOddBase : Fin R := ⟨r + 6, by omega⟩
  let u1 := y.set rTwo 2
  let u2 := u1.set rSubRes 0
  let u3 := u2.set rTmp oddLogBase
  have eu1 : ExecWithin (B := .standard) w (.op (.const rTwo 2)) y u1 1 := ExecWithin.const hf2
  have eu2 : ExecWithin (B := .standard) w (.op (.const rSubRes 0)) u1 u2 1 :=
    ExecWithin.const (fits_zero w)
  have eu3 : ExecWithin (B := .standard) w (.op (.copy rTmp rOddBase)) u2 u3 1 := by
    have hb : u2.regs rOddBase = oddLogBase := by
      rw [set_reg_ne' u1 _ (by dsimp [rOddBase, rSubRes]; omega),
        set_reg_ne' y _ (by dsimp [rOddBase, rTwo]; omega), hy_base]
    simpa [u3, hb] using (ExecWithin.copy (B := .standard) (w := w) (x := u2)
      (d := rTmp) (s := rOddBase))
  let loop1Body : Code .standard R :=
    .seq (.op (.load rOne rTmp)) <|
    .seq (.op (.store rOne rSubRes)) <|
    .seq (.op (.store rTmp rSubRes)) <|
    .op (.bin .add rTmp rTmp rTwo)
  let I1 (s : Data R) : Prop :=
    ∃ j : ℕ, j ≤ L ∧
      s.regs rTmp = oddLogBase + 2 * j ∧
      s.regs rLogPtr = oddLogBase + 2 * L ∧
      s.regs rTwo = 2 ∧
      s.regs rSubRes = 0 ∧
      s.regs rInpLen = subLen ∧
      (∀ t : ℕ, j ≤ t → t < L → s.mem (oddLogBase + 2 * t) = y.mem (oddLogBase + 2 * t)) ∧
      (∀ t < j, s.mem (oddLogBase + 2 * t) = 0 ∧ s.mem (y.mem (oddLogBase + 2 * t)) = 0) ∧
      (∀ a : ℕ, s.mem (2 * a) ≠ 0 → y.mem (2 * a) ≠ 0) ∧
      (∀ b : ℕ, oddLogBase + 2 * L ≤ 2 * b + 1 → s.mem (2 * b + 1) = 0) ∧
      (∀ b : ℕ, 2 * b + 1 < oddLogBase → s.mem (2 * b + 1) = y.mem (2 * b + 1)) ∧
      (∀ q : Fin R, r + 6 ≤ q.val → s.regs q = y.regs q)
  have hI1_init : I1 u3 :=
    ⟨0, Nat.zero_le L,
      by simp [u3],
      by rw [set_reg_ne' u2 _ (by dsimp [rLogPtr, rTmp]; omega),
             set_reg_ne' u1 _ (by dsimp [rLogPtr, rSubRes]; omega),
             set_reg_ne' y _ (by dsimp [rLogPtr, rTwo]; omega), hy_log],
      by rw [set_reg_ne' u2 _ (by dsimp [rTwo, rTmp]; omega),
             set_reg_ne' u1 _ (by dsimp [rTwo, rSubRes]; omega), set_reg_eq'],
      by rw [set_reg_ne' u2 _ (by dsimp [rSubRes, rTmp]; omega), set_reg_eq'],
      by rw [set_reg_ne' u2 _ (by dsimp [rInpLen, rTmp]; omega),
             set_reg_ne' u1 _ (by dsimp [rInpLen, rSubRes]; omega),
             set_reg_ne' y _ (by dsimp [rInpLen, rTwo]; omega), hy_len],
      fun _ _ _ ↦ rfl,
      fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ h,
      hodd_above,
      fun _ _ ↦ rfl,
      fun q hq ↦ by
        rw [set_reg_ne' u2 _ (by dsimp [rTmp]; omega),
          set_reg_ne' u1 _ (by dsimp [rSubRes]; omega),
          set_reg_ne' y _ (by dsimp [rTwo]; omega)]⟩
  obtain ⟨v1, ev1_raw, hI1_end, hstop1⟩ :=
    ExecWithin.loop_invariant (cond := .lt rTmp rLogPtr) (body := loop1Body) (T := 4)
      I1 (fun s ↦ (oddLogBase + 2 * L - s.regs rTmp) / 2)
      (fun s hs hc ↦ by
        obtain ⟨j, hj_le, hs_tmp, hs_log, hs_two, hs_zero, hs_len, hs_rem, hs_done,
          hs_nz, hs_above, hs_below, hs_high⟩ := hs
        have hj_lt : j < L := by
          simp only [Cond.holds_lt, hs_tmp, hs_log] at hc; omega
        have he_eq : s.mem (oddLogBase + 2 * j) = y.mem (oddLogBase + 2 * j) :=
          hs_rem j le_rfl hj_lt
        obtain ⟨a_j, ha_j⟩ := hlog_even j hj_lt
        let eVal := y.mem (oddLogBase + 2 * j)
        have he_even : eVal = 2 * a_j := ha_j
        let s1 := s.set rOne eVal
        let s2 := s1.write eVal 0
        let s3 := s2.write (oddLogBase + 2 * j) 0
        let s4 := s3.set rTmp (oddLogBase + 2 * (j + 1))
        have es1 : ExecWithin (B := .standard) w (.op (.load rOne rTmp)) s s1 1 := by
          have hm : s.mem (s.regs rTmp) = eVal := by rw [hs_tmp, he_eq]
          rw [show s1 = s.set rOne (s.mem (s.regs rTmp)) by rw [hm]]
          exact ExecWithin.load
        have es2 : ExecWithin (B := .standard) w (.op (.store rOne rSubRes)) s1 s2 1 := by
          have hr1 : s1.regs rOne = eVal := set_reg_eq' s rOne eVal
          have hrZ : s1.regs rSubRes = 0 :=
            (set_reg_ne' s eVal (by dsimp [rSubRes, rOne]; omega)).trans hs_zero
          rw [show s2 = s1.write (s1.regs rOne) (s1.regs rSubRes) by rw [hr1, hrZ]]
          exact ExecWithin.store
        have es3 : ExecWithin (B := .standard) w (.op (.store rTmp rSubRes)) s2 s3 1 := by
          have hrT : s2.regs rTmp = oddLogBase + 2 * j :=
            (set_reg_ne' s eVal (by dsimp [rTmp, rOne]; omega)).trans hs_tmp
          have hrZ : s2.regs rSubRes = 0 :=
            (set_reg_ne' s eVal (by dsimp [rSubRes, rOne]; omega)).trans hs_zero
          rw [show s3 = s2.write (s2.regs rTmp) (s2.regs rSubRes) by rw [hrT, hrZ]]
          exact ExecWithin.store
        have es4 : ExecWithin w (.op (.bin .add rTmp rTmp rTwo)) s3 s4 1 := by
          have hev : BinOp.add.eval (s3.regs rTmp) (s3.regs rTwo) =
              oddLogBase + 2 * (j + 1) := by
            change s1.regs rTmp + s1.regs rTwo = _
            rw [set_reg_ne' s eVal (by dsimp [rTmp, rOne]; omega),
              set_reg_ne' s eVal (by dsimp [rTwo, rOne]; omega), hs_tmp, hs_two]
            ring
          have hf : Fits w (BinOp.add.eval (s3.regs rTmp) (s3.regs rTwo)) := by
            rw [hev]; exact hf_log.of_le (by omega)
          simpa only [s4, hev] using (ExecWithin.bin hf : ExecWithin w _ s3 _ 1)
        refine ⟨s4, (es1.seq (es2.seq (es3.seq es4))).mono (by omega), ?_, ?_⟩
        · refine ⟨j + 1, Nat.succ_le_of_lt hj_lt, set_reg_eq' s3 rTmp _,
            by rw [set_reg_ne' s3 _ (by dsimp [rLogPtr, rTmp]; omega)]
               change s1.regs rLogPtr = _
               rw [set_reg_ne' s _ (by dsimp [rLogPtr, rOne]; omega), hs_log],
            by rw [set_reg_ne' s3 _ (by dsimp [rTwo, rTmp]; omega)]
               change s1.regs rTwo = _
               rw [set_reg_ne' s _ (by dsimp [rTwo, rOne]; omega), hs_two],
            by rw [set_reg_ne' s3 _ (by dsimp [rSubRes, rTmp]; omega)]
               change s1.regs rSubRes = _
               rw [set_reg_ne' s _ (by dsimp [rSubRes, rOne]; omega), hs_zero],
            by rw [set_reg_ne' s3 _ (by dsimp [rInpLen, rTmp]; omega)]
               change s1.regs rInpLen = _
               rw [set_reg_ne' s _ (by dsimp [rInpLen, rOne]; omega), hs_len],
            fun t hjt htL ↦ ?_,
            fun t ht ↦ ?_,
            fun a hnz ↦ ?_,
            fun b hb ↦ ?_,
            fun b hb ↦ ?_,
            fun q hq ↦ ?_⟩
          · have hne1 : oddLogBase + 2 * t ≠ oddLogBase + 2 * j := by omega
            have hne2 : oddLogBase + 2 * t ≠ eVal := by rw [he_even]; omega
            simpa [s4, s3, s2, s1, Function.update_of_ne hne1,
              Function.update_of_ne hne2] using hs_rem t (by omega) htL
          · by_cases htj : t = j
            · subst htj
              have hne_oe : eVal ≠ oddLogBase + 2 * t := by rw [he_even]; omega
              exact ⟨by simp [s4, s3],
                by simp [s4, s3, s2, eVal, Function.update_of_ne hne_oe]⟩
            · obtain ⟨hd1, hd2⟩ := hs_done t (by omega)
              obtain ⟨a_t, ha_t⟩ := hlog_even t (lt_trans (by omega : t < j) hj_lt)
              have hne1 : oddLogBase + 2 * t ≠ oddLogBase + 2 * j := by omega
              have hne2 : oddLogBase + 2 * t ≠ eVal := by rw [he_even]; omega
              have hne3 : y.mem (oddLogBase + 2 * t) ≠ oddLogBase + 2 * j := by
                rw [ha_t]; omega
              refine ⟨by simpa [s4, s3, s2, s1, Function.update_of_ne hne1,
                Function.update_of_ne hne2] using hd1, ?_⟩
              by_cases heq_e : y.mem (oddLogBase + 2 * t) = eVal
              · have hne_eo : eVal ≠ oddLogBase + 2 * j := by rw [he_even]; omega
                rw [heq_e]
                simp [s4, s3, s2, Function.update_of_ne hne_eo]
              · simpa [s4, s3, s2, s1, Function.update_of_ne hne3,
                  Function.update_of_ne heq_e] using hd2
          · have hne1 : 2 * a ≠ oddLogBase + 2 * j := by omega
            by_cases hae : 2 * a = eVal
            · simp only [s4, s3, s2, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne1] at hnz
              simp [hae] at hnz
            · exact hs_nz a (by simpa [s4, s3, s2, s1, Function.update_of_ne hne1,
                Function.update_of_ne hae] using hnz)
          · have hne1 : 2 * b + 1 ≠ oddLogBase + 2 * j := by omega
            have hne2 : 2 * b + 1 ≠ eVal := by rw [he_even]; omega
            simpa [s4, s3, s2, s1, Function.update_of_ne hne1,
              Function.update_of_ne hne2] using hs_above b hb
          · have hne1 : 2 * b + 1 ≠ oddLogBase + 2 * j := by omega
            have hne2 : 2 * b + 1 ≠ eVal := by rw [he_even]; omega
            simpa [s4, s3, s2, s1, Function.update_of_ne hne1,
              Function.update_of_ne hne2] using hs_below b hb
          · rw [set_reg_ne' s3 _ (by dsimp [rTmp]; omega)]
            change s1.regs q = y.regs q
            rw [set_reg_ne' s _ (by dsimp [rOne]; omega)]
            exact hs_high q hq
        · rw [set_reg_eq', hs_tmp]
          omega)
      hI1_init
  have hu3_rank : (oddLogBase + 2 * L - u3.regs rTmp) / 2 = L := by
    simp [u3]
  rw [hu3_rank] at ev1_raw
  obtain ⟨jEnd, hjEnd_le, hv1_tmp, hv1_log, hv1_two, hv1_zero, hv1_len, _, hv1_done,
    hv1_nz, hv1_above, hv1_below, hv1_high⟩ := hI1_end
  have hjEnd_eq : jEnd = L := by
    simp only [Cond.holds_lt, hv1_tmp, hv1_log] at hstop1
    omega
  rw [hjEnd_eq] at hv1_done
  let w1 := v1.set rLogPtr (2 * subLen)
  let w2 := w1.set rLogPtr (2 * subLen + 2)
  let w3 := w2.set rTmp 0
  have ew1 : ExecWithin w (.op (.bin .mul rLogPtr rInpLen rTwo)) v1 w1 1 := by
    have hev : BinOp.mul.eval (v1.regs rInpLen) (v1.regs rTwo) = 2 * subLen := by
      rw [BinOp.eval, hv1_len, hv1_two, Nat.mul_comm]
    have hf : Fits w (BinOp.mul.eval (v1.regs rInpLen) (v1.regs rTwo)) := by
      rw [hev]; exact hf_inp.of_le (by omega)
    simpa only [w1, hev] using (ExecWithin.bin hf : ExecWithin w _ v1 _ 1)
  have ew2 : ExecWithin w (.op (.bin .add rLogPtr rLogPtr rTwo)) w1 w2 1 := by
    have hev : BinOp.add.eval (w1.regs rLogPtr) (w1.regs rTwo) = 2 * subLen + 2 := by
      rw [BinOp.eval, set_reg_eq', set_reg_ne' v1 _ (by dsimp [rTwo, rLogPtr]; omega), hv1_two]
    have hf : Fits w (BinOp.add.eval (w1.regs rLogPtr) (w1.regs rTwo)) := by
      rw [hev]; exact hf_inp
    simpa only [w2, hev] using (ExecWithin.bin hf : ExecWithin w _ w1 _ 1)
  have ew3 : ExecWithin (B := .standard) w (.op (.const rTmp 0)) w2 w3 1 :=
    ExecWithin.const (fits_zero w)
  let loop2Body : Code .standard R :=
    .seq (.op (.store rTmp rSubRes)) <|
    .op (.bin .add rTmp rTmp rTwo)
  let I2 (s : Data R) : Prop :=
    ∃ k : ℕ, k ≤ subLen + 1 ∧
      s.regs rTmp = 2 * k ∧
      s.regs rLogPtr = 2 * (subLen + 1) ∧
      s.regs rTwo = 2 ∧
      s.regs rSubRes = 0 ∧
      (∀ a < k, s.mem (2 * a) = 0) ∧
      (∀ a : ℕ, k ≤ a → s.mem (2 * a) = v1.mem (2 * a)) ∧
      (∀ b : ℕ, s.mem (2 * b + 1) = v1.mem (2 * b + 1)) ∧
      (∀ q : Fin R, r + 6 ≤ q.val → s.regs q = y.regs q)
  have hI2_init : I2 w3 :=
    ⟨0, Nat.zero_le _,
      by simp [w3],
      by rw [set_reg_ne' w2 0 (by dsimp [rLogPtr, rTmp]; omega), set_reg_eq']; ring,
      by rw [set_reg_ne' w2 0 (by dsimp [rTwo, rTmp]; omega),
             set_reg_ne' w1 _ (by dsimp [rTwo, rLogPtr]; omega),
             set_reg_ne' v1 _ (by dsimp [rTwo, rLogPtr]; omega), hv1_two],
      by rw [set_reg_ne' w2 0 (by dsimp [rSubRes, rTmp]; omega),
             set_reg_ne' w1 _ (by dsimp [rSubRes, rLogPtr]; omega),
             set_reg_ne' v1 _ (by dsimp [rSubRes, rLogPtr]; omega), hv1_zero],
      fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ ↦ rfl,
      fun _ ↦ rfl,
      fun q hq ↦ by
        rw [set_reg_ne' w2 0 (by dsimp [rTmp]; omega),
          set_reg_ne' w1 _ (by dsimp [rLogPtr]; omega),
          set_reg_ne' v1 _ (by dsimp [rLogPtr]; omega)]
        exact hv1_high q hq⟩
  obtain ⟨z, ez_raw, hI2_end, hstop2⟩ :=
    ExecWithin.loop_invariant (cond := .lt rTmp rLogPtr) (body := loop2Body) (T := 2)
      I2 (fun s ↦ (2 * (subLen + 1) - s.regs rTmp) / 2)
      (fun s hs hc ↦ by
        obtain ⟨k, _, hs_tmp, hs_log, hs_two, hs_zero, hs_pre, hs_post, hs_odd, hs_high⟩ := hs
        have hk_lt : k < subLen + 1 := by
          simp only [Cond.holds_lt, hs_tmp, hs_log] at hc; omega
        let s1 := s.write (2 * k) 0
        let s2 := s1.set rTmp (2 * (k + 1))
        have es1 : ExecWithin (B := .standard) w (.op (.store rTmp rSubRes)) s s1 1 := by
          rw [show s1 = s.write (s.regs rTmp) (s.regs rSubRes) by rw [hs_tmp, hs_zero]]
          exact ExecWithin.store
        have es2 : ExecWithin w (.op (.bin .add rTmp rTmp rTwo)) s1 s2 1 := by
          have hev : BinOp.add.eval (s1.regs rTmp) (s1.regs rTwo) = 2 * (k + 1) := by
            change s.regs rTmp + s.regs rTwo = _
            rw [hs_tmp, hs_two]; ring
          have hf : Fits w (BinOp.add.eval (s1.regs rTmp) (s1.regs rTwo)) := by
            rw [hev]; exact hf_inp.of_le (by omega)
          simpa only [s2, hev] using (ExecWithin.bin hf : ExecWithin w _ s1 _ 1)
        refine ⟨s2, (es1.seq es2).mono (by omega), ?_, ?_⟩
        · refine ⟨k + 1, Nat.succ_le_of_lt hk_lt, set_reg_eq' s1 rTmp _,
            (set_reg_ne' s1 _ (by dsimp [rLogPtr, rTmp]; omega)).trans hs_log,
            (set_reg_ne' s1 _ (by dsimp [rTwo, rTmp]; omega)).trans hs_two,
            (set_reg_ne' s1 _ (by dsimp [rSubRes, rTmp]; omega)).trans hs_zero,
            fun a ha ↦ ?_,
            fun a ha ↦ ?_,
            fun b ↦ ?_,
            fun q hq ↦ (set_reg_ne' s1 _ (by dsimp [rTmp]; omega)).trans (hs_high q hq)⟩
          · by_cases hak : a = k
            · subst hak; simp [s2, s1]
            · have hne : 2 * a ≠ 2 * k := by omega
              simpa [s2, s1, Function.update_of_ne hne] using hs_pre a (by omega)
          · have hne : 2 * a ≠ 2 * k := by omega
            simpa [s2, s1, Function.update_of_ne hne] using hs_post a (by omega)
          · have hne : 2 * b + 1 ≠ 2 * k := (even_ne_odd k b).symm
            simpa [s2, s1, Function.update_of_ne hne] using hs_odd b
        · rw [set_reg_eq', hs_tmp]
          omega)
      hI2_init
  have hw3_rank : (2 * (subLen + 1) - w3.regs rTmp) / 2 = subLen + 1 := by
    simp [w3]
  rw [hw3_rank] at ez_raw
  obtain ⟨kEnd, _, hz_tmp, hz_log, _, _, hz_pre, hz_post, hz_odd, hz_high⟩ := hI2_end
  have hkEnd_eq : kEnd = subLen + 1 := by
    simp only [Cond.holds_lt, hz_tmp, hz_log] at hstop2
    omega
  rw [hkEnd_eq] at hz_pre hz_post
  refine ⟨z,
    (eu1.seq (eu2.seq (eu3.seq (ev1_raw.seq (ew1.seq (ew2.seq (ew3.seq ez_raw))))))).mono
      (by omega),
    fun a ↦ ?_,
    fun b hb ↦ ?_,
    fun b hb ↦ (hz_odd b).trans (hv1_below b hb),
    hz_high⟩
  · by_cases ha_lt : a < subLen + 1
    · exact hz_pre a ha_lt
    · rw [hz_post a (Nat.le_of_not_lt ha_lt)]
      by_contra hnz
      rcases htracked a (hv1_nz a hnz) with hle | ⟨j, hjL, hjEq⟩
      · omega
      · exact hnz (hjEq ▸ (hv1_done j hjL).2)
  · rw [hz_odd b]
    by_cases hlt_log : 2 * b + 1 < oddLogBase + 2 * L
    · have hdiff_even : (2 * b + 1 - oddLogBase) % 2 = 0 := by omega
      let j := (2 * b + 1 - oddLogBase) / 2
      have hj_eq : oddLogBase + 2 * j = 2 * b + 1 := by omega
      have hj_lt : j < L := by omega
      rw [← hj_eq]
      exact (hv1_done j hj_lt).1
    · exact hv1_above b (Nat.le_of_not_lt hlt_log)

/-! ### 5. Complete Dynamic Loop Combinator `loopEvenSubroutineProg` -/

private lemma contains_split8 {B : Basis} {R : ℕ} (l1 l2 l3 l4 l5 l6 l7 l8 : Program B R) :
    let full := l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8
    full.Contains 0 l1 ∧
    full.Contains l1.length l2 ∧
    full.Contains (l1.length + l2.length) l3 ∧
    full.Contains (l1.length + l2.length + l3.length) l4 ∧
    full.Contains (l1.length + l2.length + l3.length + l4.length) l5 ∧
    full.Contains (l1.length + l2.length + l3.length + l4.length + l5.length) l6 ∧
    full.Contains (l1.length + l2.length + l3.length + l4.length + l5.length + l6.length) l7 ∧
    full.Contains
      (l1.length + l2.length + l3.length + l4.length + l5.length + l6.length + l7.length) l8 := by
  intro full
  have h18 : full.Contains 0 (l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8) :=
    Program.Contains.self full
  have h17 := h18.append_left
  have h16 := h17.append_left
  have h15 := h16.append_left
  have h14 := h15.append_left
  have h13 := h14.append_left
  have h12 := h13.append_left
  refine ⟨h12.append_left,
    by simpa only [Nat.zero_add] using h12.append_right,
    by simpa only [Nat.zero_add, List.length_append] using h13.append_right,
    by simpa only [Nat.zero_add, List.length_append] using h14.append_right,
    by simpa only [Nat.zero_add, List.length_append] using h15.append_right,
    by simpa only [Nat.zero_add, List.length_append] using h16.append_right,
    by simpa only [Nat.zero_add, List.length_append] using h17.append_right,
    by simpa only [Nat.zero_add, List.length_append] using h18.append_right⟩

/-- Complete flat `Program .standard R` (`r + 8 ≤ R`) executing:
1. `initCode` once from `State.init outerInp` (initializing `rOddBase = ⟨r + 6, _⟩`,
   `rCont = ⟨r + 7, _⟩`, outer registers `≥ r + 8`, and odd memory `< oddLogBase`, with all even
   memory and odd memory `≥ oddLogBase` zeroed);
2. while `rCont ≠ 0`:
   - `prepCall` writes the next subroutine input `subInp` into even memory (`mem[0] = length`,
     `mem[2 * (i + 1)] = subInp[i]`);
   - saves `rInpLen := mem[0]`, sets `rOne := 1, rTwo := 2, rLogPtr := rOddBase`, and zeroes low
     registers `0 .. r - 1`;
   - invokes `sub` at effective width `w - 1` via `evenTranslateProg`, landing at `postCall` with
     `rSubRes = ⟨r + 4, _⟩` holding `sub`'s halting value and `mem (2 * a)` holding `sub`'s final
     memory;
   - runs `postCall` (which inspects `rSubRes` and even memory without writing to even memory or
     odd memory `≥ oddLogBase`, updating outer state and `rCont`);
   - runs `evenCleanupCode`, restoring `∀ a, mem (2 * a) = 0` and
     `∀ b, oddLogBase ≤ 2 * b + 1 → mem (2 * b + 1) = 0`;
3. when `rCont = 0`, runs `finalCode` and halts with `rAns`. -/
def loopEvenSubroutineProg {r R : ℕ} (hr8 : r + 8 ≤ R)
    (sub : Program .standard r)
    (initCode prepCall postCall finalCode : Code .standard R)
    (rAns : Fin R) : Program .standard R :=
  let rOne : Fin R := ⟨r, by omega⟩
  let rTwo : Fin R := ⟨r + 1, by omega⟩
  let rTmp : Fin R := ⟨r + 2, by omega⟩
  let rLogPtr : Fin R := ⟨r + 3, by omega⟩
  let rInpLen : Fin R := ⟨r + 5, by omega⟩
  let rOddBase : Fin R := ⟨r + 6, by omega⟩
  let rCont : Fin R := ⟨r + 7, by omega⟩
  let preSub : Code .standard R :=
    .seq prepCall <|
    .seq (.op (.const rOne 1)) <|
    .seq (.op (.const rTwo 2)) <|
    .seq (.op (.const rTmp 0)) <|
    .seq (.op (.load rInpLen rTmp)) <|
    .seq (.op (.copy rLogPtr rOddBase)) <|
    evenZeroLowRegs r (by omega) rTmp
  let postAndClean : Code .standard R := .seq postCall (evenCleanupCode hr8)
  let loopPC := initCode.size
  let bodyPC := loopPC + 2
  let subBase := bodyPC + preSub.size
  let postSubPC := subBase + 6 * sub.length
  let jumpBackPC := postSubPC + postAndClean.size
  let exitPC := jumpBackPC + 1
  initCode.assemble 0 ++
  [.op (.const rTmp 0), .branch (.eq rCont rTmp) exitPC] ++
  preSub.assemble bodyPC ++
  evenTranslateProg hr8 sub subBase postSubPC ++
  postAndClean.assemble postSubPC ++
  [.jump loopPC] ++
  finalCode.assemble exitPC ++
  [.halt rAns]

/-- Clean-memory invariant maintained at `loopPC` between dynamic subroutine calls. -/
structure CleanOuterState {r R : ℕ} (_hr8 : r + 8 ≤ R) (oddLogBase : ℕ) (x : Data R) : Prop where
  /-- All even memory cells are zero. -/
  even_zero : ∀ a : ℕ, x.mem (2 * a) = 0
  /-- All odd memory cells at or above `oddLogBase` are zero. -/
  odd_zero : ∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → x.mem (2 * b + 1) = 0
  /-- `rOddBase` holds `oddLogBase`. -/
  reg_oddBase : x.regs ⟨r + 6, by omega⟩ = oddLogBase

/-- General execution certificate for `loopEvenSubroutineProg` over `M` dynamic subroutine calls
(`t = 0 .. M - 1`), supporting both list-returning (`ExecutesList`) and scalar-returning
(`Executes`) subroutines at effective word width `w - 1`. -/
theorem executes_loopEvenSubroutineProg {r R w M oddLogBase : ℕ}
    {T_init T_final ans : ℕ} {T_prep N_sub L_inp T_post : ℕ → ℕ}
    (hr8 : r + 8 ≤ R) (hw : 1 ≤ w) (hodd : oddLogBase % 2 = 1)
    (sub : Program .standard r)
    (initCode prepCall postCall finalCode : Code .standard R)
    (rAns : Fin R) (outerInp : List ℕ)
    (hf2 : Fits w 2)
    (hf_log : ∀ t < M, Fits w (oddLogBase + 2 * N_sub t + 2))
    (hf_inp : ∀ t < M, Fits w (2 * L_inp t + 2))
    (OuterInv : ℕ → Data R → Prop)
    (hinv_tmp : ∀ t x, OuterInv t x → OuterInv t (x.set ⟨r + 2, by omega⟩ 0))
    (hinit : ∃ x0 : Data R,
      ExecWithin w initCode (.init outerInp) x0 T_init ∧
      CleanOuterState hr8 oddLogBase x0 ∧
      OuterInv 0 x0 ∧
      (0 < M → x0.regs ⟨r + 7, by omega⟩ ≠ 0) ∧
      (M = 0 → x0.regs ⟨r + 7, by omega⟩ = 0))
    (hcall : ∀ (t : ℕ) (ht : t < M) (x : Data R),
      CleanOuterState hr8 oddLogBase x →
      OuterInv t x →
      x.regs ⟨r + 7, by omega⟩ ≠ 0 →
      ∃ (subInp : List ℕ) (x_prep : Data R),
        subInp.length ≤ L_inp t ∧
        InputFits (w - 1) subInp ∧
        ExecWithin w prepCall x x_prep (T_prep t) ∧
        (∀ a : ℕ, x_prep.mem (2 * a) = (Data.init subInp : Data r).mem a) ∧
        (∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → x_prep.mem (2 * b + 1) = 0) ∧
        x_prep.regs ⟨r + 6, by omega⟩ = oddLogBase ∧
        ∃ (t_s : State r) (m_s subVal : ℕ),
          m_s ≤ N_sub t ∧
          Runs (w - 1) sub (.init subInp) t_s m_s ∧
          step (w - 1) sub t_s = .halt subVal ∧
          ∀ (y_sub : Data R),
            y_sub.regs ⟨r + 4, by omega⟩ = subVal →
            (∀ a : ℕ, y_sub.mem (2 * a) = t_s.data.mem a) →
            (∀ b : ℕ, 2 * b + 1 < oddLogBase → y_sub.mem (2 * b + 1) = x_prep.mem (2 * b + 1)) →
            y_sub.regs ⟨r + 5, by omega⟩ = subInp.length →
            y_sub.regs ⟨r + 6, by omega⟩ = oddLogBase →
            (∀ q : Fin R, r + 8 ≤ q.val → y_sub.regs q = x_prep.regs q) →
            ∃ y_post : Data R,
              ExecWithin w postCall y_sub y_post (T_post t) ∧
              (∀ a : ℕ, y_post.mem (2 * a) = y_sub.mem (2 * a)) ∧
              (∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → y_post.mem (2 * b + 1) = y_sub.mem (2 * b + 1)) ∧
              y_post.regs ⟨r + 3, by omega⟩ = y_sub.regs ⟨r + 3, by omega⟩ ∧
              y_post.regs ⟨r + 5, by omega⟩ = y_sub.regs ⟨r + 5, by omega⟩ ∧
              y_post.regs ⟨r + 6, by omega⟩ = oddLogBase ∧
              (∀ z_clean : Data R,
                CleanOuterState hr8 oddLogBase z_clean →
                (∀ b : ℕ, 2 * b + 1 < oddLogBase →
                  z_clean.mem (2 * b + 1) = y_post.mem (2 * b + 1)) →
                (∀ q : Fin R, r + 6 ≤ q.val → z_clean.regs q = y_post.regs q) →
                OuterInv (t + 1) z_clean ∧
                (t + 1 < M → z_clean.regs ⟨r + 7, by omega⟩ ≠ 0) ∧
                (t + 1 = M → z_clean.regs ⟨r + 7, by omega⟩ = 0)))
    (hfinal : ∀ xEnd : Data R,
      CleanOuterState hr8 oddLogBase xEnd →
      OuterInv M xEnd →
      ∃ yEnd : Data R, ExecWithin w finalCode xEnd yEnd T_final ∧ yEnd.regs rAns = ans) :
    ∃ totalSteps : ℕ,
      Executes w (loopEvenSubroutineProg hr8 sub initCode prepCall postCall finalCode rAns)
        (.init outerInp) ans totalSteps ∧
      totalSteps ≤
        T_init +
          ((Finset.range M).sum fun t ↦
            T_prep t + r + 11 * N_sub t + 4 * L_inp t + T_post t + 30) +
          T_final + 6 := by
  let rOne : Fin R := ⟨r, by omega⟩
  let rTwo : Fin R := ⟨r + 1, by omega⟩
  let rTmp : Fin R := ⟨r + 2, by omega⟩
  let rLogPtr : Fin R := ⟨r + 3, by omega⟩
  let rInpLen : Fin R := ⟨r + 5, by omega⟩
  let rOddBase : Fin R := ⟨r + 6, by omega⟩
  let rCont : Fin R := ⟨r + 7, by omega⟩
  let preSub : Code .standard R :=
    .seq prepCall <|
    .seq (.op (.const rOne 1)) <|
    .seq (.op (.const rTwo 2)) <|
    .seq (.op (.const rTmp 0)) <|
    .seq (.op (.load rInpLen rTmp)) <|
    .seq (.op (.copy rLogPtr rOddBase)) <|
    evenZeroLowRegs r (by omega) rTmp
  let postAndClean : Code .standard R := .seq postCall (evenCleanupCode hr8)
  let loopPC := initCode.size
  let bodyPC := loopPC + 2
  let subBase := bodyPC + preSub.size
  let postSubPC := subBase + 6 * sub.length
  let jumpBackPC := postSubPC + postAndClean.size
  let exitPC := jumpBackPC + 1
  let haltPC := exitPC + finalCode.size
  let full := loopEvenSubroutineProg hr8 sub initCode prepCall postCall finalCode rAns
  have hf1 : Fits w 1 := hf2.of_le (by decide)
  obtain ⟨hcont_init, hcont_hdr, hcont_pre, hcont_sub, hcont_post, hcont_jb, hcont_fin,
    hcont_halt⟩ :=
    contains_split8 (initCode.assemble 0) [.op (.const rTmp 0), .branch (.eq rCont rTmp) exitPC]
      (preSub.assemble bodyPC) (evenTranslateProg hr8 sub subBase postSubPC)
      (postAndClean.assemble postSubPC) [.jump loopPC] (finalCode.assemble exitPC) [.halt rAns]
  simp only [Code.length_assemble, length_evenTranslateProg, List.length_cons,
    List.length_nil] at hcont_hdr hcont_pre hcont_sub hcont_post hcont_jb hcont_fin hcont_halt
  change full.Contains loopPC _ at hcont_hdr
  change full.Contains bodyPC _ at hcont_pre
  change full.Contains subBase _ at hcont_sub
  change full.Contains postSubPC _ at hcont_post
  change full.Contains jumpBackPC _ at hcont_jb
  change full.Contains exitPC _ at hcont_fin
  change full.Contains haltPC _ at hcont_halt
  have hhdr0 : full[loopPC]? = some (.op (.const rTmp 0)) :=
    by simpa using hcont_hdr.getElem? (by decide : 0 < 2)
  have hhdr1 : full[loopPC + 1]? = some (.branch (.eq rCont rTmp) exitPC) :=
    by simpa using hcont_hdr.getElem? (by decide : 1 < 2)
  have hjb_at : full[jumpBackPC]? = some (.jump loopPC) := hcont_jb.head
  have hhalt_at : full[haltPC]? = some (.halt rAns) := hcont_halt.head
  let C_iter (t : ℕ) := T_prep t + r + 11 * N_sub t + 4 * L_inp t + T_post t + 30
  have hone_iter : ∀ (t : ℕ) (ht : t < M) (x : Data R),
      CleanOuterState hr8 oddLogBase x →
      OuterInv t x →
      x.regs rCont ≠ 0 →
      ∃ (z : Data R) (st_it : ℕ),
        Runs w full ⟨loopPC, x⟩ ⟨loopPC, z⟩ st_it ∧
        st_it ≤ C_iter t ∧
        CleanOuterState hr8 oddLogBase z ∧
        OuterInv (t + 1) z ∧
        (t + 1 < M → z.regs rCont ≠ 0) ∧
        (t + 1 = M → z.regs rCont = 0) := by
    intro t ht x hclean hinv hcont_ne
    let xh := x.set rTmp 0
    have hs_hdr0 : Next w full ⟨loopPC, x⟩ ⟨loopPC + 1, xh⟩ :=
      step_op hhdr0 (Data.put_of_fits (fits_zero w))
    have hc_neg : ¬(Cond.eq rCont rTmp).Holds xh := by
      rw [Cond.holds_eq, set_reg_eq', set_reg_ne' x 0 (by dsimp [rCont, rTmp]; omega)]
      exact hcont_ne
    have hs_hdr1 : Next w full ⟨loopPC + 1, xh⟩ ⟨bodyPC, xh⟩ := by
      simpa [Next, hc_neg, bodyPC] using step_branch (w := w) (s := ⟨loopPC + 1, xh⟩) hhdr1
    have hclean_xh : CleanOuterState hr8 oddLogBase xh :=
      ⟨hclean.even_zero, hclean.odd_zero,
        (set_reg_ne' x 0 (by dsimp [rOddBase, rTmp]; omega)).trans hclean.reg_oddBase⟩
    have hinv_xh : OuterInv t xh := hinv_tmp t x hinv
    have hcont_xh : xh.regs rCont ≠ 0 := by
      rw [set_reg_ne' x 0 (by dsimp [rCont, rTmp]; omega)]; exact hcont_ne
    obtain ⟨subInp, x_prep, hlen_le, hfit_sub, eprep, heven_prep, hodd_prep, hbase_prep,
      t_s, m_s, subVal, hm_le, hruns_s, hhalt_s, hpost_fn⟩ :=
      hcall t ht xh hclean_xh hinv_xh hcont_xh
    let p1 := x_prep.set rOne 1
    let p2 := p1.set rTwo 2
    let p3 := p2.set rTmp 0
    let p4 := p3.set rInpLen subInp.length
    let p5 := p4.set rLogPtr oddLogBase
    have ep1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) x_prep p1 1 :=
      ExecWithin.const hf1
    have ep2 : ExecWithin (B := .standard) w (.op (.const rTwo 2)) p1 p2 1 :=
      ExecWithin.const hf2
    have ep3 : ExecWithin (B := .standard) w (.op (.const rTmp 0)) p2 p3 1 :=
      ExecWithin.const (fits_zero w)
    have ep4 : ExecWithin (B := .standard) w (.op (.load rInpLen rTmp)) p3 p4 1 := by
      have hm0 : p3.mem (p3.regs rTmp) = subInp.length := by
        rw [set_reg_eq' p2 rTmp 0]
        exact (heven_prep 0).trans (Data.init_mem_zero subInp)
      rw [show p4 = p3.set rInpLen (p3.mem (p3.regs rTmp)) by rw [hm0]]
      exact ExecWithin.load
    have ep5 : ExecWithin (B := .standard) w (.op (.copy rLogPtr rOddBase)) p4 p5 1 := by
      have hb : p4.regs rOddBase = oddLogBase := by
        rw [set_reg_ne' p3 _ (by dsimp [rOddBase, rInpLen]; omega),
          set_reg_ne' p2 _ (by dsimp [rOddBase, rTmp]; omega),
          set_reg_ne' p1 _ (by dsimp [rOddBase, rTwo]; omega),
          set_reg_ne' x_prep _ (by dsimp [rOddBase, rOne]; omega), hbase_prep]
      simpa [p5, hb] using (ExecWithin.copy (B := .standard) (w := w) (x := p4)
        (d := rLogPtr) (s := rOddBase))
    obtain ⟨x_sub, ezero, hxsub_mem, hxsub_low, hxsub_high⟩ :=
      exec_evenZeroLowRegs (w := w) rTmp r (by omega) (by dsimp [rTmp]; omega) p5
    obtain ⟨m_pre, hm_pre, he_pre⟩ :=
      eprep.seq (ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq ezero)))))
    have hruns_pre : Runs w full ⟨bodyPC, xh⟩ ⟨subBase, x_sub⟩ m_pre :=
      he_pre.runs (pc := bodyPC) (p := full) hcont_pre
    have hp5_keep : ∀ q : Fin R, r + 6 ≤ q.val → p5.regs q = x_prep.regs q := fun q hq ↦ by
      rw [set_reg_ne' p4 _ (by dsimp [rLogPtr]; omega),
        set_reg_ne' p3 _ (by dsimp [rInpLen]; omega),
        set_reg_ne' p2 _ (by dsimp [rTmp]; omega),
        set_reg_ne' p1 _ (by dsimp [rTwo]; omega),
        set_reg_ne' x_prep _ (by dsimp [rOne]; omega)]
    obtain ⟨y_sub, L, steps_sub, hruns_sub, hst_sub_le, hL_le, hysub_val, hysub_log,
      hysub_even, hysub_log_even, hysub_tracked, hysub_odd_below, hysub_odd_above,
      hysub_high⟩ :=
      runs_evenTranslateProg_halt hr8 hw hodd hfit_sub hcont_sub hruns_s hhalt_s
        (fun i ↦ hxsub_low i.val i.isLt)
        (fun a ↦ by rw [hxsub_mem]; exact heven_prep a)
        (by rw [hxsub_high rOne (by dsimp [rOne]; omega)
              (fun e ↦ by have := congrArg Fin.val e; dsimp [rOne, rTmp] at this; omega),
              set_reg_ne' p4 _ (by dsimp [rOne, rLogPtr]; omega),
              set_reg_ne' p3 _ (by dsimp [rOne, rInpLen]; omega),
              set_reg_ne' p2 _ (by dsimp [rOne, rTmp]; omega),
              set_reg_ne' p1 _ (by dsimp [rOne, rTwo]; omega), set_reg_eq'])
        (by rw [hxsub_high rTwo (by dsimp [rTwo]; omega)
              (fun e ↦ by have := congrArg Fin.val e; dsimp [rTwo, rTmp] at this; omega),
              set_reg_ne' p4 _ (by dsimp [rTwo, rLogPtr]; omega),
              set_reg_ne' p3 _ (by dsimp [rTwo, rInpLen]; omega),
              set_reg_ne' p2 _ (by dsimp [rTwo, rTmp]; omega), set_reg_eq'])
        (by rw [hxsub_high rLogPtr (by dsimp [rLogPtr]; omega)
              (fun e ↦ by have := congrArg Fin.val e; dsimp [rLogPtr, rTmp] at this; omega),
              set_reg_eq'])
        ((hf_log t ht).of_le (by omega))
    have hysub_len : y_sub.regs rInpLen = subInp.length := by
      rw [hysub_high rInpLen (by dsimp [rInpLen]; omega),
        hxsub_high rInpLen (by dsimp [rInpLen]; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp [rInpLen, rTmp] at this; omega),
        set_reg_ne' p4 _ (by dsimp [rInpLen, rLogPtr]; omega), set_reg_eq']
    have hysub_base : y_sub.regs rOddBase = oddLogBase := by
      rw [hysub_high rOddBase (by dsimp [rOddBase]; omega),
        hxsub_high rOddBase (by dsimp [rOddBase]; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp [rOddBase, rTmp] at this; omega),
        hp5_keep rOddBase (by dsimp [rOddBase]; omega), hbase_prep]
    obtain ⟨y_post, epost, hypost_even, hypost_odd_ge, hypost_log, hypost_len, hypost_base,
      hnext_fn⟩ :=
      hpost_fn y_sub hysub_val hysub_even
        (fun b hb ↦ (hysub_odd_below b hb).trans (congrFun hxsub_mem (2 * b + 1)))
        hysub_len hysub_base
        (fun q hq ↦ (hysub_high q (by omega)).trans
          ((hxsub_high q (by omega)
            (fun e ↦ by have := congrArg Fin.val e; dsimp [rTmp] at this; omega)).trans
            (hp5_keep q (by omega))))
    obtain ⟨z, eclean, hz_even, hz_odd_ge, hz_odd_lt, hz_high⟩ :=
      exec_evenCleanupCode hr8 hodd y_post hf2
        ((hf_log t ht).of_le (by omega))
        ((hf_inp t ht).of_le (by omega))
        hypost_base
        (hypost_log.trans hysub_log)
        (hypost_len.trans hysub_len)
        (fun j hj ↦ by
          let b_j := (oddLogBase + 2 * j) / 2
          have hb_j : 2 * b_j + 1 = oddLogBase + 2 * j := by omega
          rw [← hb_j, hypost_odd_ge b_j (by omega), hb_j]
          exact hysub_log_even j hj)
        (fun a hnz ↦ by
          rw [hypost_even a] at hnz
          rcases hysub_tracked a hnz with hle | ⟨j, hjL, hjEq⟩
          · exact Or.inl hle
          · refine Or.inr ⟨j, hjL, ?_⟩
            have hge := hypost_odd_ge ((oddLogBase + 2 * j) / 2) (by omega)
            have hidx : 2 * ((oddLogBase + 2 * j) / 2) + 1 = oddLogBase + 2 * j := by omega
            rw [hidx] at hge
            exact hge.trans hjEq)
        (fun b hb ↦ (hypost_odd_ge b (by omega)).trans
          ((hysub_odd_above b hb).trans
            ((congrFun hxsub_mem (2 * b + 1)).trans (hodd_prep b (by omega)))))
    obtain ⟨m_pc, hm_pc, he_pc⟩ := epost.seq eclean
    have hruns_pc : Runs w full ⟨postSubPC, y_sub⟩ ⟨jumpBackPC, z⟩ m_pc :=
      he_pc.runs (pc := postSubPC) (p := full) hcont_post
    have hs_jb : Next w full ⟨jumpBackPC, z⟩ ⟨loopPC, z⟩ := step_jump hjb_at
    have hclean_z : CleanOuterState hr8 oddLogBase z :=
      ⟨hz_even, hz_odd_ge, (hz_high rOddBase (by dsimp [rOddBase]; omega)).trans hypost_base⟩
    obtain ⟨hinv_z, hne_z, heq_z⟩ := hnext_fn z hclean_z hz_odd_lt hz_high
    have hruns_hdr : Runs w full ⟨loopPC, x⟩ ⟨bodyPC, xh⟩ 2 :=
      ((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs_hdr0).tail _ _ _ 1 hs_hdr1
    have hruns_all :=
      ((hruns_hdr.trans hruns_pre).trans hruns_sub).trans hruns_pc
    refine ⟨z, ((2 + m_pre) + steps_sub + m_pc) + 1,
      hruns_all.tail _ _ _ _ hs_jb, ?_, hclean_z, hinv_z, hne_z, heq_z⟩
    dsimp only [C_iter]
    have h5 : 5 * m_s ≤ 5 * N_sub t := Nat.mul_le_mul_left 5 hm_le
    have h6 : 6 * L ≤ 6 * N_sub t := Nat.mul_le_mul_left 6 (hL_le.trans hm_le)
    have h4 : 4 * subInp.length ≤ 4 * L_inp t := Nat.mul_le_mul_left 4 hlen_le
    omega
  obtain ⟨x0, ⟨m_init, hm_init, he_init⟩, hclean0, hinv0, hne0, heq0⟩ := hinit
  have hruns_init : Runs w full (.init outerInp) ⟨loopPC, x0⟩ m_init := by
    simpa only [State.init, Nat.zero_add] using he_init.runs (pc := 0) (p := full) hcont_init
  have hloop_chain : ∀ k ≤ M,
      ∃ (xk : Data R) (st_k : ℕ),
        Runs w full ⟨loopPC, x0⟩ ⟨loopPC, xk⟩ st_k ∧
        st_k ≤ (Finset.range k).sum C_iter ∧
        CleanOuterState hr8 oddLogBase xk ∧
        OuterInv k xk ∧
        (k < M → xk.regs rCont ≠ 0) ∧
        (k = M → xk.regs rCont = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨x0, 0, .refl _, Nat.zero_le _, hclean0, hinv0, hne0, fun h0 ↦ heq0 h0.symm⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨xk, st_k, hruns_k, hst_k, hclean_k, hinv_k, hne_k, _⟩ :=
        ih (Nat.le_of_succ_le hk_le)
      obtain ⟨zk, st_it, hruns_it, hst_it, hclean_z, hinv_z, hne_z, heq_z⟩ :=
        hone_iter k (Nat.lt_of_succ_le hk_le) xk hclean_k hinv_k
          (hne_k (Nat.lt_of_succ_le hk_le))
      refine ⟨zk, st_k + st_it, hruns_k.trans hruns_it, ?_, hclean_z, hinv_z, hne_z, heq_z⟩
      rw [Finset.sum_range_succ]
      exact Nat.add_le_add hst_k hst_it
  obtain ⟨xEnd, st_M, hruns_M, hst_M, hclean_end, hinv_end, _, heq_end⟩ :=
    hloop_chain M le_rfl
  let xhEnd := xEnd.set rTmp 0
  have hs_end0 : Next w full ⟨loopPC, xEnd⟩ ⟨loopPC + 1, xhEnd⟩ :=
    step_op hhdr0 (Data.put_of_fits (fits_zero w))
  have hc_pos_end : (Cond.eq rCont rTmp).Holds xhEnd := by
    rw [Cond.holds_eq, set_reg_eq', set_reg_ne' xEnd 0 (by dsimp [rCont, rTmp]; omega),
      heq_end rfl]
  have hs_end1 : Next w full ⟨loopPC + 1, xhEnd⟩ ⟨exitPC, xhEnd⟩ := by
    simpa [Next, hc_pos_end] using step_branch (w := w) (s := ⟨loopPC + 1, xhEnd⟩) hhdr1
  have hclean_xhEnd : CleanOuterState hr8 oddLogBase xhEnd :=
    ⟨hclean_end.even_zero, hclean_end.odd_zero,
      (set_reg_ne' xEnd 0 (by dsimp [rOddBase, rTmp]; omega)).trans hclean_end.reg_oddBase⟩
  obtain ⟨yEnd, ⟨m_fin, hm_fin, he_fin⟩, hyEnd_ans⟩ :=
    hfinal xhEnd hclean_xhEnd (hinv_tmp M xEnd hinv_end)
  have hruns_fin : Runs w full ⟨exitPC, xhEnd⟩ ⟨haltPC, yEnd⟩ m_fin :=
    he_fin.runs (pc := exitPC) (p := full) hcont_fin
  have hstep_halt : step w full ⟨haltPC, yEnd⟩ = .halt ans := by
    rw [← hyEnd_ans]; exact step_halt hhalt_at
  have hruns_exit : Runs w full ⟨loopPC, xEnd⟩ ⟨exitPC, xhEnd⟩ 2 :=
    ((Relation.RelatesInSteps.refl _).tail _ _ _ 0 hs_end0).tail _ _ _ 1 hs_end1
  have hruns_total := ((hruns_init.trans hruns_M).trans hruns_exit).trans hruns_fin
  exact ⟨(m_init + st_M + 2 + m_fin) + 1,
    Executes.of_runs hruns_total (Executes.halt hstep_halt),
    by dsimp only [C_iter] at hst_M; omega⟩

end CslibFrontier.Computability.WordRAM

end
