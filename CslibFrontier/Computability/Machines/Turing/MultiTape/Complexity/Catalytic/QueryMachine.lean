module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.Catalytic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.MultiPass
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.SelectTapes
import CslibFrontier.Foundations.Data.Fin.Embedding
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Catalytic Query Machines

Builds an abstract catalytic query machine compiler targeting genuine catalytic multi-tape Turing
machines (`CslibFrontier.Catalytic.ComputableInCatalyticTimeAndSpace`) on top of `Cslib` and
`CslibFrontier`. A `CatalyticQueryMachine` has random access to its read-only binary input tape
(`query : σ → ℕ`), local access to the bit under its catalytic head (`catWrite`, `catMove`), and an
abstract workspace state `σ` whose local transitions run in space linear in its encoding.

## Main definitions

* `CslibFrontier.Catalytic.CatalyticQueryMachine`: abstract catalytic query machine.

## Main results

* `CslibFrontier.Catalytic.CatalyticQueryMachine.computableInCatalyticSpaceFrom`: compiles a
  `CatalyticQueryMachine` into a genuine `MultiTapeTM` with work space `O(S a)` and exact
  catalytic space `≤ catBound a`.
-/

public section

namespace CslibFrontier.Catalytic

open Turing Turing.MultiTapeTM Turing.MultiTapeNTM

/-! ### Part 1: `CatalyticQueryMachine` Semantics -/

/-- A **catalytic query machine**: from workspace state `s`, it reads the input bit at position
`query s` (`none` past the end of the input) and the catalytic bit under the current catalytic head,
then transitions to `next (s, inp, catBit)`, writes `catWrite (s, inp, catBit)` to the catalytic
cell, moves the catalytic head by `signOfOptionBool (catMove (s, inp, catBit))`, and emits
`emit (s, inp, catBit)`, until `halted s`; at the end it emits `finish s`. -/
structure CatalyticQueryMachine (σ : Type*) where
  /-- The default initial state. -/
  init : σ
  /-- Input bit position queried in state `s`. -/
  query : σ → ℕ
  /-- Next workspace state given `(s, inputBit, catBit)`. -/
  next : σ × Option Bool × Bool → σ
  /-- Bit written at the current catalytic cell given `(s, inputBit, catBit)`. -/
  catWrite : σ × Option Bool × Bool → Bool
  /-- Catalytic head movement (`none` = stay, `some false` = left, `some true` = right). -/
  catMove : σ × Option Bool × Bool → Option Bool
  /-- Output word emitted by a non-halted step. -/
  emit : σ × Option Bool × Bool → List Bool
  /-- Halting predicate on workspace states. -/
  halted : σ → Bool
  /-- Final output word emitted upon halting. -/
  finish : σ → List Bool

namespace CatalyticQueryMachine

/-- Encoding of `(s, inputBit, catBit)` passed to `next`, `catWrite`, `catMove`, and `emit`. -/
abbrev encCatStateRead {τ : Type} (encS : τ ↪ List Bool) :
    τ × Option Bool × Bool ↪ List Bool :=
  encPair encS (encPair (encOption encBool) encBool)

/-- Runtime configuration of a `CatalyticQueryMachine`: workspace state, catalytic tape, and
catalytic head position. -/
abbrev CatConfig (σ : Type*) := σ × (ℤ → Bool) × ℤ

variable {σ : Type*} (M : CatalyticQueryMachine σ) (w : List Bool)

/-- One step of a `CatalyticQueryMachine` on input `w`; halted states remain fixed. -/
@[expose] def step (cfg : CatConfig σ) : CatConfig σ :=
  if M.halted cfg.1 then cfg
  else
    let inp := w[M.query cfg.1]?
    let cb := cfg.2.1 cfg.2.2
    (M.next (cfg.1, inp, cb),
     Function.update cfg.2.1 cfg.2.2 (M.catWrite (cfg.1, inp, cb)),
     cfg.2.2 + (signOfOptionBool (M.catMove (cfg.1, inp, cb)) : ℤ))

theorem step_of_halted {cfg : CatConfig σ} (h : M.halted cfg.1 = true) :
    M.step w cfg = cfg := by
  simp [step, h]

theorem step_of_not_halted {cfg : CatConfig σ} (h : M.halted cfg.1 = false) :
    M.step w cfg =
      (M.next (cfg.1, w[M.query cfg.1]?, cfg.2.1 cfg.2.2),
       Function.update cfg.2.1 cfg.2.2
         (M.catWrite (cfg.1, w[M.query cfg.1]?, cfg.2.1 cfg.2.2)),
       cfg.2.2 +
         (signOfOptionBool (M.catMove (cfg.1, w[M.query cfg.1]?, cfg.2.1 cfg.2.2)) : ℤ)) := by
  simp [step, h]

/-- Configuration after `t` steps from `(start, cat₀, pos₀)`. -/
@[expose] def runFrom (start : σ) (cat₀ : ℤ → Bool) (pos₀ : ℤ) (t : ℕ) : CatConfig σ :=
  (M.step w)^[t] (start, cat₀, pos₀)

@[simp] theorem runFrom_zero (start : σ) (cat₀ : ℤ → Bool) (pos₀ : ℤ) :
    M.runFrom w start cat₀ pos₀ 0 = (start, cat₀, pos₀) := rfl

theorem runFrom_succ (start : σ) (cat₀ : ℤ → Bool) (pos₀ : ℤ) (t : ℕ) :
    M.runFrom w start cat₀ pos₀ (t + 1) = M.step w (M.runFrom w start cat₀ pos₀ t) :=
  Function.iterate_succ_apply' _ _ _

theorem runFrom_add (start : σ) (cat₀ : ℤ → Bool) (pos₀ : ℤ) (m n : ℕ) :
    let cfg := M.runFrom w start cat₀ pos₀ m
    M.runFrom w start cat₀ pos₀ (m + n) = M.runFrom w cfg.1 cfg.2.1 cfg.2.2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [← Nat.add_assoc, runFrom_succ, ih, runFrom_succ]

theorem runFrom_add_of_halted {start : σ} {cat₀ : ℤ → Bool} {pos₀ : ℤ} {t : ℕ}
    (h : M.halted (M.runFrom w start cat₀ pos₀ t).1 = true) (k : ℕ) :
    M.runFrom w start cat₀ pos₀ (t + k) = M.runFrom w start cat₀ pos₀ t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, runFrom_succ, ih]
    simp [step, h]

theorem runFrom_eq_of_le {start : σ} {cat₀ : ℤ → Bool} {pos₀ : ℤ} {T t : ℕ}
    (hT : M.halted (M.runFrom w start cat₀ pos₀ T).1 = true) (hle : T ≤ t) :
    M.runFrom w start cat₀ pos₀ t = M.runFrom w start cat₀ pos₀ T := by
  rw [show t = T + (t - T) by omega, M.runFrom_add_of_halted w hT]

/-- Emitted output of `M` over `t` steps from `(start, cat₀, pos₀)`, followed by `finish`. -/
@[expose] def outputFrom (start : σ) (cat₀ : ℤ → Bool) (pos₀ : ℤ) (t : ℕ) : List Bool :=
  ((List.range t).map fun i =>
    let cfg := M.runFrom w start cat₀ pos₀ i
    if M.halted cfg.1 then [] else M.emit (cfg.1, w[M.query cfg.1]?, cfg.2.1 cfg.2.2)).flatten ++
    M.finish (M.runFrom w start cat₀ pos₀ t).1

theorem outputFrom_eq_flatten_append (start : σ) (cat₀ : ℤ → Bool) (pos₀ : ℤ) (t : ℕ) :
    M.outputFrom w start cat₀ pos₀ t =
      ((List.range t).map fun i =>
        let cfg := M.runFrom w start cat₀ pos₀ i
        if M.halted cfg.1 then []
        else M.emit (cfg.1, w[M.query cfg.1]?, cfg.2.1 cfg.2.2)).flatten ++
        M.finish (M.runFrom w start cat₀ pos₀ t).1 := rfl

theorem outputFrom_eq_of_not_halted {start : σ} {cat₀ : ℤ → Bool} {pos₀ : ℤ} {t : ℕ}
    (h : ∀ i < t, M.halted (M.runFrom w start cat₀ pos₀ i).1 = false) :
    M.outputFrom w start cat₀ pos₀ t =
      ((List.range t).map fun i =>
        let cfg := M.runFrom w start cat₀ pos₀ i
        M.emit (cfg.1, w[M.query cfg.1]?, cfg.2.1 cfg.2.2)).flatten ++
        M.finish (M.runFrom w start cat₀ pos₀ t).1 := by
  unfold outputFrom
  congr 2
  exact List.map_congr_left fun i hi => by
    have hli := h i (List.mem_range.mp hi)
    simp [hli]

/-! ### Part 2: Compilation of `CatalyticQueryMachine` to `MultiTapeTM` -/

section Simulation

private abbrev CatPassState (σ : Type*) := (σ × Bool) × ℕ × Option Bool
private abbrev CatStepOut (σ : Type*) := σ × Bool × Option Bool

private abbrev encCatPass {τ : Type} (encS : τ ↪ List Bool) : CatPassState τ ↪ List Bool :=
  encPair (encPair encS encBool) (encPair encNat (encOption encBool))

private abbrev encCatStepOut {τ : Type} (encS : τ ↪ List Bool) : CatStepOut τ ↪ List Bool :=
  encPair encS (encPair encBool (encOption encBool))

private def catInitPass {σ : Type*} (p : σ × Bool) : CatPassState σ :=
  (p, 0, none)

private def catPassNext {σ : Type*} (M : CatalyticQueryMachine σ)
    (p : CatPassState σ × Bool) : CatPassState σ :=
  (p.1.1, p.1.2.1 + 1, if decide (p.1.2.1 = M.query p.1.1.1) then some p.2 else p.1.2.2)

private def catPassEmit {σ : Type*} (M : CatalyticQueryMachine σ)
    (q : CatPassState σ) : List Bool :=
  if M.halted q.1.1 then [] else M.emit (q.1.1, q.2.2, q.1.2)

private def catPassEnd {σ : Type*} (M : CatalyticQueryMachine σ)
    (q : CatPassState σ) : CatStepOut σ :=
  if M.halted q.1.1 then (q.1.1, q.1.2, none)
  else (M.next (q.1.1, q.2.2, q.1.2), M.catWrite (q.1.1, q.2.2, q.1.2),
        M.catMove (q.1.1, q.2.2, q.1.2))

private def catStepOutOpWord {σ : Type*} (o : CatStepOut σ) : List Bool :=
  catOpWord o.2.1 o.2.2

private def catStepOutState {σ : Type*} (o : CatStepOut σ) : σ := o.1

private def catContFlag {σ : Type*} (M : CatalyticQueryMachine σ) (s : σ) : List Bool :=
  flagWord (!M.halted s)

private theorem streamState_catPassNext {σ : Type*} (M : CatalyticQueryMachine σ) (w : List Bool)
    (sb : σ × Bool) {j : ℕ} (hj : j ≤ w.length) :
    streamState ((sb, 0, none) : CatPassState σ) (catPassNext M) w j =
      (sb, j, (w.take j)[M.query sb.1]?) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [streamState_succ _ _ _ (by omega), ih (by omega), catPassNext]
    simp only [Prod.mk.injEq, true_and, List.getElem?_take]
    by_cases hq : j = M.query sb.1
    · subst hq
      simp [List.getElem?_eq_getElem (l := w) (i := M.query sb.1) (by omega)]
    · have hlt_iff : M.query sb.1 < j + 1 ↔ M.query sb.1 < j := by omega
      simp [hq, hlt_iff]

private theorem streamState_catPassNext_length {σ : Type*} (M : CatalyticQueryMachine σ)
    (w : List Bool) (sb : σ × Bool) :
    streamState ((sb, 0, none) : CatPassState σ) (catPassNext M) w w.length =
      (sb, w.length, w[M.query sb.1]?) := by
  rw [streamState_catPassNext M w sb le_rfl, List.take_length]

private theorem length_encCatPass_le {τ : Type} (encS : τ ↪ List Bool) (q : CatPassState τ) :
    (encCatPass encS q).length ≤ 4 * (encS q.1.1).length + 2 * (encNat q.2.1).length + 12 := by
  obtain ⟨⟨s, cb⟩, j, fd⟩ := q
  have hfd : (encOption encBool fd).length ≤ 2 := by cases fd <;> simp
  enc_len

private theorem length_encCatStepOut_le {τ : Type} (encS : τ ↪ List Bool) (o : CatStepOut τ) :
    (encCatStepOut encS o).length ≤ 2 * (encS o.1).length + 7 := by
  obtain ⟨s, wb, md⟩ := o
  have hmd : (encOption encBool md).length ≤ 2 := by cases md <;> simp
  enc_len

section Parts

open ComputableInSpace

private theorem frame_id_inSpace {τ : Type} (enc : τ ↪ List Bool) :
    ComputableInSpace (id : τ → τ) enc (encFramed enc) fun x => (enc x).length :=
  of_inO (.of_linear (.of_frame fun _ => rfl))

private theorem unframe_id_inSpace {τ : Type} (enc : τ ↪ List Bool) :
    ComputableInSpace (id : τ → τ) (encFramed enc) enc fun x => (encFramed enc x).length :=
  of_inO (.of_linear (.of_unframe fun _ => by simp))

private theorem budget_frame {α τ : Type} {encIn : α ↪ List Bool} {enc : τ ↪ List Bool}
    {Bs : α → ℕ} {f : α → τ} (hf : ComputableInSpace f encIn enc Bs) :
    ComputableInSpace f encIn (encFramed enc) Bs :=
  budget_comp_linear (g := id) (frame_id_inSpace enc) hf

private theorem catInitPass_inSpace {τ : Type} (encS : τ ↪ List Bool) :
    ComputableInSpace (catInitPass (σ := τ)) (encPair encS encBool) (encFramed (encCatPass encS))
      fun p => (encPair encS encBool p).length :=
  budget_frame (budget_prod (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl))
    (budget_prod (budget_const 0) (budget_const none)))

private theorem catPassNext_inSpace {τ : Type} {M : CatalyticQueryMachine τ}
    {encS : τ ↪ List Bool}
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length) :
    ComputableInSpace (catPassNext M) (encPair (encCatPass encS) encBool)
      (encFramed (encCatPass encS)) fun p => (encPair (encCatPass encS) encBool p).length := by
  have hq1 := fst (encCatPass encS) encBool
  have hsb := fst' hq1
  have hs := fst' hsb
  have hrest := snd' hq1
  have hpos := fst' hrest
  have hfd := snd' hrest
  have hb := snd (encCatPass encS) encBool
  exact budget_frame (budget_prod hsb (budget_prod (budget_natSucc hpos)
    (budget_ite (budget_natEq hpos (budget_comp_linear hquery hs))
      (budget_optionSome hb) hfd)))

private theorem catPassEmit_inSpace {τ : Type} {M : CatalyticQueryMachine τ}
    {encS : τ ↪ List Bool}
    (hemit : ComputableInSpace M.emit (encCatStateRead encS) encBits
      fun p => (encCatStateRead encS p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length) :
    ComputableInSpace (catPassEmit M) (encFramed (encCatPass encS)) encBits
      fun q => (encFramed (encCatPass encS) q).length := by
  have hun := unframe_id_inSpace (encCatPass encS)
  have hsb := fst' hun
  have hs := fst' hsb
  have hcb := snd' hsb
  have hfd := snd' (snd' hun)
  exact budget_ite (budget_comp_linear hhalted hs) (budget_const [])
    (budget_comp_linear hemit (budget_prod hs (budget_prod hfd hcb)))

private theorem catPassEnd_inSpace {τ : Type} {M : CatalyticQueryMachine τ}
    {encS : τ ↪ List Bool}
    (hnext : ComputableInSpace M.next (encCatStateRead encS) encS
      fun p => (encCatStateRead encS p).length)
    (hcatWrite : ComputableInSpace M.catWrite (encCatStateRead encS) encBool
      fun p => (encCatStateRead encS p).length)
    (hcatMove : ComputableInSpace M.catMove (encCatStateRead encS) (encOption encBool)
      fun p => (encCatStateRead encS p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length) :
    ComputableInSpace (catPassEnd M) (encFramed (encCatPass encS))
      (encFramed (encCatStepOut encS)) fun q => (encFramed (encCatPass encS) q).length := by
  have hun := unframe_id_inSpace (encCatPass encS)
  have hsb := fst' hun
  have hs := fst' hsb
  have hcb := snd' hsb
  have hfd := snd' (snd' hun)
  have harg := budget_prod hs (budget_prod hfd hcb)
  exact budget_frame (budget_ite (budget_comp_linear hhalted hs)
    (budget_prod hs (budget_prod hcb (budget_const none)))
    (budget_prod (budget_comp_linear hnext harg)
      (budget_prod (budget_comp_linear hcatWrite harg) (budget_comp_linear hcatMove harg))))

private theorem catStepOutOpWord_inSpace {τ : Type} (encS : τ ↪ List Bool) :
    ComputableInSpace (catStepOutOpWord (σ := τ)) (encFramed (encCatStepOut encS)) encBits
      fun o => (encFramed (encCatStepOut encS) o).length :=
  budget_finite (encC := encBits) (fun p : Bool × Option Bool => catOpWord p.1 p.2)
    (snd' (unframe_id_inSpace (encCatStepOut encS)))

private theorem catStepOutState_inSpace {τ : Type} (encS : τ ↪ List Bool) :
    ComputableInSpace (catStepOutState (σ := τ)) (encFramed (encCatStepOut encS)) (encFramed encS)
      fun o => (encFramed (encCatStepOut encS) o).length :=
  budget_frame (fst' (unframe_id_inSpace (encCatStepOut encS)))

private theorem catContFlag_inSpace {τ : Type} {M : CatalyticQueryMachine τ}
    {encS : τ ↪ List Bool}
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length) :
    ComputableInSpace (catContFlag M) (encFramed encS) encBits
      fun s => (encFramed encS s).length :=
  budget_finite (encC := encBits) (fun b : Bool => flagWord (!b))
    (budget_comp_linear hhalted (unframe_id_inSpace encS))

private theorem finish_framed_inSpace {τ : Type} {M : CatalyticQueryMachine τ}
    {encS : τ ↪ List Bool}
    (hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length) :
    ComputableInSpace M.finish (encFramed encS) encBits fun s => (encFramed encS s).length :=
  budget_comp_linear hfinish (unframe_id_inSpace encS)

/-- Normalize a linear-space function into a concrete tidy `onWords` machine with a single time
function `t` and a single linear space constant `c` (hiding all encoding/copy overhead). -/
private theorem normalize_onWords {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : α → β} (hg : ComputableInSpace g encA encB fun x => (encA x).length) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 1 + 2) Bool State)
      (t : α → ℕ) (c : ℕ),
      ∀ x, TransformsTapes tm
        (fun _ ws => ws = Function.update (fun _ => []) (Fin.natAdd (k + 1) 0) (encA x))
        (fun _ ws ws' em => ws' = Function.update ws ((Fin.last k).castAdd 2) (encB (g x)) ∧
          em = [])
        (t x) (c * ((encA x).length + (encB (g x)).length + 1)) := by
  obtain ⟨T, c, ⟨k, State, hfin, tm, htm⟩, -⟩ := Internal.NormalForm.space hg
  refine ⟨k, _, inferInstance, tm.onWords true,
    fun x => c * (T x + 1) + (encB (g x)).length + 6, c + (3 * k + 20), fun x => ?_⟩
  refine ((htm x).onWords true).mono le_rfl ?_
  have h1 : c * ((encA x).length + 1) ≤ c * ((encA x).length + (encB (g x)).length + 1) :=
    Nat.mul_le_mul_left c (by omega)
  have h2 : 2 * (encA x).length + 2 * (encB (g x)).length + 3 * k + 18 ≤
      (3 * k + 20) * ((encA x).length + (encB (g x)).length + 1) := by
    have hsplit : (3 * k + 20) * ((encA x).length + (encB (g x)).length + 1) =
        (3 * k + 20) * ((encA x).length + (encB (g x)).length) + (3 * k + 20) := by ring
    have hmul3 : 2 * ((encA x).length + (encB (g x)).length) ≤
        (3 * k + 20) * ((encA x).length + (encB (g x)).length) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [Nat.add_mul]
  omega

/-- Normalize a linear-space emitting function into a concrete `inputFromWord` machine with a single
time function `t` and a single linear space constant `c`. -/
private theorem normalize_emit {α : Type} {encA : α ↪ List Bool} {g : α → List Bool}
    (hg : ComputableInSpace g encA encBits fun x => (encA x).length) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 2) Bool State)
      (t : α → ℕ) (c : ℕ),
      ∀ x, TransformsTapes tm
        (fun _ ws => True ∧ ws = Function.update (fun _ => []) (Fin.natAdd k 0) (encA x))
        (fun _ ws ws' em => ws' = Function.update ws (Fin.natAdd k 0) (encA x) ∧ em = g x)
        (t x) (c * ((encA x).length + 1)) := by
  obtain ⟨T, c, ⟨k, State, hfin, tm, htm⟩, -⟩ := Internal.NormalForm.space hg
  refine ⟨k, _, inferInstance, tm.inputFromWord true,
    fun x => c * (T x + 1) + 4, c + (3 * k + 18), fun x => ?_⟩
  refine ((htm x).inputFromWord true).mono le_rfl ?_
  have h2 : 2 * (encA x).length + 3 * k + 14 ≤ (3 * k + 18) * ((encA x).length + 1) := by
    have hsplit : (3 * k + 18) * ((encA x).length + 1) =
        (3 * k + 18) * (encA x).length + (3 * k + 18) := by ring
    have hmul : 2 * (encA x).length ≤ (3 * k + 18) * (encA x).length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [Nat.add_mul]
  omega

end Parts

/-- Single-pass regular-tape machine for one step of `CatalyticQueryMachine`:
converts `V` from `encPair encS encBool (s, cb)` to `frame (encCatPass ((s, cb), 0, none))`,
scans the input once with `streamRound`, runs the end-of-pass emit/update on `V`, and rewinds
the input head back to `1`. -/
private noncomputable def catWorkPassTM {K : ℕ} {Q SI SE SN SEe SNe : Type*}
    (r : InputReader Bool Q)
    (Im : MultiTapeTM K Bool SI)
    (E : MultiTapeTM K Bool SE) (Nm : MultiTapeTM K Bool SN)
    (Ee : MultiTapeTM K Bool SEe) (Ne : MultiTapeTM K Bool SNe)
    (V N F : Fin K) (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F) :=
  (frozenRound (nop K Bool) Im V N F hVN hVF hNF).seq
    ((whileInput (streamRound r E Nm V N F hVN hVF hNF)).seq
      ((frozenRound Ee Ne V N F hVN hVF hNF).freezeInput.seq (rewindInputOn K Bool)))

private theorem transformsTapes_catWorkPassTM {K : ℕ} {Q SI SE SN SEe SNe : Type*}
    {r : InputReader Bool Q}
    {Im : MultiTapeTM K Bool SI}
    {E : MultiTapeTM K Bool SE} {Nm : MultiTapeTM K Bool SN}
    {Ee : MultiTapeTM K Bool SEe} {Ne : MultiTapeTM K Bool SNe}
    {V N F : Fin K} (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F)
    (x vIn v₀ v₁ em ee vOut : List Bool)
    {tI sI tLoop sLoop tEe sEe tNe sNe : ℕ}
    (hI : TransformsTapes Im (fun _ ws => ws = Function.update (fun _ => []) V vIn)
      (fun _ ws ws' e => ws' = Function.update ws N v₀ ∧ e = []) tI sI)
    (hloop : TransformsTapesAt (whileInput (streamRound r E Nm V N F hVN hVF hNF))
      (fun input p ws => input = x ∧ p.val = 1 ∧ ws = Function.update (fun _ => []) V v₀)
      (fun input _ _ p' ws' e => input = x ∧ p'.val = 1 + x.length ∧
        ws' = Function.update (fun _ => []) V v₁ ∧ e = em) tLoop sLoop)
    (hEe : TransformsTapes Ee (fun _ ws => ws = Function.update (fun _ => []) V v₁)
      (fun _ ws ws' e => ws' = ws ∧ e = ee) tEe sEe)
    (hNe : TransformsTapes Ne (fun _ ws => ws = Function.update (fun _ => []) V v₁)
      (fun _ ws ws' e => ws' = Function.update ws N vOut ∧ e = []) tNe sNe) :
    TransformsTapes (catWorkPassTM r Im E Nm Ee Ne V N F hVN hVF hNF)
      (fun inp ws => inp = x ∧ ws = Function.update (fun _ => []) V vIn)
      (fun _ _ ws' e => ws' = Function.update (fun _ => []) V vOut ∧ e = em ++ ee)
      ((1 + (tI + (3 * (vIn.length + 1) + ((3 * v₀.length + 10) + 3 * (v₀.length + 1))))) +
        (tLoop + ((tEe + (tNe + (3 * (v₁.length + 1) + ((3 * vOut.length + 10) +
          3 * (vOut.length + 1))))) + (x.length + 2))))
      ((K + (sI + ((vIn.length + 1 + K) + ((4 * v₀.length + K + 15) + (v₀.length + 1 + K))))) +
        (sLoop + ((sEe + (sNe + ((v₁.length + 1 + K) + ((4 * vOut.length + K + 15) +
          (vOut.length + 1 + K))))) + K))) := by
  have hnop : TransformsTapes (nop K Bool) (fun _ ws => ws = Function.update (fun _ => []) V vIn)
      (fun _ ws ws' e => ws' = ws ∧ e = []) 1 K :=
    (transformsTapes_nop K Bool).imp (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl le_rfl
  have hprep := ((transformsTapes_frozenRound hVN hVF hNF hnop hI).imp
    (P' := fun inp ws => inp = x ∧ ws = Function.update (fun _ => []) V vIn)
    (Q' := fun _ _ ws' e => ws' = Function.update (fun _ => []) V v₀ ∧ e = [])
    (fun _ _ h => h.2)
    (fun _ _ _ _ _ h => h) le_rfl le_rfl).transformsTapesAt_eq
  have hend := (transformsTapes_frozenRound hVN hVF hNF hEe hNe).freezeInput_eq x (1 + x.length)
  have hrw := (transformsTapesAt_rewindInput (k := K) x).imp
    (P' := fun input p ws => input = x ∧ p.val = 1 + x.length ∧
      ws = Function.update (fun _ => []) V vOut)
    (Q' := fun input _ _ p' ws' e => input = x ∧ p'.val = 1 ∧
      ws' = Function.update (fun _ => []) V vOut ∧ e = [])
    (fun _ _ _ h => h.1)
    (by rintro _ _ _ _ _ _ ⟨hin, _, rfl⟩ ⟨rfl, hws, he⟩
        exact ⟨hin, rfl, hws, he⟩) le_rfl le_rfl
  have hall := hprep.seq_eq (hloop.seq_eq (hend.seq_eq hrw))
  refine (hall.transformsTapes (fun _ _ _ _ _ _ h => Fin.ext h.2.1)).imp
    (fun _ _ ⟨hin, hws⟩ => ⟨hin, rfl, hws⟩)
    (fun _ _ _ _ _ ⟨_, _, hws, he⟩ => ⟨hws, by simpa using he⟩) le_rfl le_rfl

end Simulation

/-- **Catalytic Query Machine Compilation Theorem.**
Let `M : CatalyticQueryMachine σ` run from a start state `start a` (computable in space `O(S a)`),
with all local transition functions computable in linear space in the encoded state. Suppose for
every input `a` and every initial catalyst `cat : ℤ → Bool`, `M` halts at step `timeCat a cat ≤
timeBound a`, restores the catalytic tape identically to `cat`, outputs `encOut (f a)`, keeps all
visited catalytic cells inside a finite set of cardinality `≤ catBound a`, and keeps encoded state
lengths within `c * S a` (where `Nat.log2 (enc a).length + 1 ≤ S a`). Then `f` is computed by a
genuine binary catalytic multi-tape Turing machine in work space `O(S a)` and exact catalytic space
`catBound a`. -/
theorem computableInCatalyticSpaceFrom {α β : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {σ : Type} {encS : σ ↪ List Bool} (M : CatalyticQueryMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encCatStateRead encS) encS
      fun p => (encCatStateRead encS p).length)
    (hcatWrite : ComputableInSpace M.catWrite (encCatStateRead encS) encBool
      fun p => (encCatStateRead encS p).length)
    (hcatMove : ComputableInSpace M.catMove (encCatStateRead encS) (encOption encBool)
      fun p => (encCatStateRead encS p).length)
    (hemit : ComputableInSpace M.emit (encCatStateRead encS) encBits
      fun p => (encCatStateRead encS p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length)
    {start : α → σ} {f : α → β} (timeCat : α → (ℤ → Bool) → ℕ) (timeBound S catBound : α → ℕ)
    (hinit : ComputableInSpace start enc encS S)
    (htimeLe : ∀ a cat, timeCat a cat ≤ timeBound a)
    (hhalt : ∀ a cat, M.halted (M.runFrom (enc a) (start a) cat 0 (timeCat a cat)).1 = true)
    (hpre : ∀ a cat, ∀ t < timeCat a cat, M.halted (M.runFrom (enc a) (start a) cat 0 t).1 = false)
    (hrestore : ∀ a cat, (M.runFrom (enc a) (start a) cat 0 (timeCat a cat)).2.1 = cat)
    (hf : ∀ a cat, encOut (f a) = M.outputFrom (enc a) (start a) cat 0 (timeCat a cat))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hcatSet : ∀ a cat, ∃ C : Finset ℤ, C.card ≤ catBound a ∧
      ∀ t ≤ timeCat a cat, (M.runFrom (enc a) (start a) cat 0 t).2.2 ∈ C)
    (hsize : ∃ c, ∀ a cat, ∀ t ≤ timeCat a cat,
      (encS (M.runFrom (enc a) (start a) cat 0 t).1).length ≤ c * S a) :
    ∃ t c, ComputableInCatalyticTimeAndSpace f enc encOut t (fun a => c * S a) catBound := by
  obtain ⟨cS, hS⟩ := hsize
  have hS1 (a : α) : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  -- Normalize all 10 helper machines directly into clean `TransformsTapes` witnesses.
  have hinitFr : ComputableInSpace start enc (encFramed encS) S :=
    budget_frame hinit
  obtain ⟨TI, cI, ⟨kI, SI, _, tmI, htmI⟩, -⟩ := Internal.NormalForm.space hinitFr
  obtain ⟨kIP, SIP, _, tmIP, tIP, cIP, htmIP⟩ := normalize_onWords (catInitPass_inSpace encS)
  obtain ⟨kE, SE, _, tmE, tE, cE, htmE⟩ := normalize_emit
    (ComputableInSpace.budget_const (encIn := encPair (encCatPass encS) encBool)
      (encB := encBits) ([] : List Bool))
  obtain ⟨kN, SN, _, tmN, tN, cN, htmN⟩ := normalize_onWords (catPassNext_inSpace (M := M) hquery)
  obtain ⟨kPE, SPE, _, tmPE, tPE, cPE, htmPE⟩ :=
    normalize_emit (catPassEmit_inSpace (M := M) hemit hhalted)
  obtain ⟨kPN, SPN, _, tmPN, tPN, cPN, htmPN⟩ :=
    normalize_onWords (catPassEnd_inSpace (M := M) hnext hcatWrite hcatMove hhalted)
  obtain ⟨kW, SW, _, tmW, tW, cW, htmW⟩ := normalize_onWords (catStepOutOpWord_inSpace encS)
  obtain ⟨kU, SU, _, tmU, tU, cU, htmU⟩ := normalize_onWords (catStepOutState_inSpace encS)
  obtain ⟨kC, SC, _, tmC, tC, cC, htmC⟩ := normalize_onWords (catContFlag_inSpace (M := M) hhalted)
  obtain ⟨kF, SF, _, tmF, tF, cF, htmF⟩ := normalize_emit (finish_framed_inSpace (M := M) hfinish)
  -- Allocate `K = M0 + 5` regular work tapes with distinguished slots `V, N, F, C, W`.
  obtain ⟨M0, hM0⟩ :
      ∃ M0, M0 = kI + kIP + kE + kN + kPE + kPN + kW + kU + kC + kF + 12 := ⟨_, rfl⟩
  let K := M0 + 5
  let V : Fin K := ⟨M0, by omega⟩
  let N : Fin K := ⟨M0 + 1, by omega⟩
  let F : Fin K := ⟨M0 + 2, by omega⟩
  let C : Fin K := ⟨M0 + 3, by omega⟩
  let W : Fin K := ⟨M0 + 4, by omega⟩
  have hVN : V ≠ N := by simp [V, N, Fin.ext_iff]
  have hVF : V ≠ F := by simp [V, F, Fin.ext_iff]
  have hNF : N ≠ F := by simp [N, F, Fin.ext_iff]
  have hVC : V ≠ C := by simp [V, C, Fin.ext_iff]
  have hVW : V ≠ W := by simp [V, W, Fin.ext_iff]
  -- Embed each normalized helper onto the shared `K` regular work tapes.
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := K) (by omega) (Fin.last kI) V
  obtain ⟨eIP, hIP⟩ := TransformsTapes.exists_extendTapes_pair (K := K) tmIP
    (by simp [Fin.ext_iff]) (by omega) hVN htmIP
  obtain ⟨eE, hE⟩ := TransformsTapes.exists_extendTapes_self (K := K) tmE (by omega) V htmE
  obtain ⟨eN, hN⟩ := TransformsTapes.exists_extendTapes_pair (K := K) tmN
    (by simp [Fin.ext_iff]) (by omega) hVN htmN
  obtain ⟨ePE, hPE⟩ := TransformsTapes.exists_extendTapes_self (K := K) tmPE (by omega) V htmPE
  obtain ⟨ePN, hPN⟩ := TransformsTapes.exists_extendTapes_pair (K := K) tmPN
    (by simp [Fin.ext_iff]) (by omega) hVN htmPN
  obtain ⟨eW, hW⟩ := TransformsTapes.exists_extendTapes_pair (K := K) tmW
    (by simp [Fin.ext_iff]) (by omega) hVW htmW
  obtain ⟨eU, hU⟩ := TransformsTapes.exists_extendTapes_pair (K := K) tmU
    (by simp [Fin.ext_iff]) (by omega) hVN htmU
  obtain ⟨eC, hC⟩ := TransformsTapes.exists_extendTapes_pair (K := K) tmC
    (by simp [Fin.ext_iff]) (by omega) hVC htmC
  obtain ⟨eF, hF⟩ := TransformsTapes.exists_extendTapes_self (K := K) tmF (by omega) V htmF
  have hI_spec := fun a => (htmI a).outputToWord_onTape heI
  -- Build the concrete catalytic machine `fullTM : MultiTapeTM (K + 1) Bool _`.
  let rBit : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  let workPass := catWorkPassTM rBit
    (tmIP.extendTapes eIP) (tmE.extendTapes eE) (tmN.extendTapes eN)
    (tmPE.extendTapes ePE) (tmPN.extendTapes ePN) V N F hVN hVF hNF
  let unpackTM := frozenRound (nop K Bool) (tmU.extendTapes eU) V N F hVN hVF hNF
  let roundTM :=
    (((clearWork Bool).extendTapes (tapeEmb C)).extendTapes Fin.castSuccEmb).seq <|
    (appendCatBit V).seq <|
    (workPass.extendTapes Fin.castSuccEmb).seq <|
    ((tmW.extendTapes eW).extendTapes Fin.castSuccEmb).seq <|
    (applyCatOp W).seq <|
    (((clearWork Bool).extendTapes (tapeEmb W)).extendTapes Fin.castSuccEmb).seq <|
    (unpackTM.extendTapes Fin.castSuccEmb).seq <|
    ((tmC.extendTapes eC).extendTapes Fin.castSuccEmb)
  let fullTM :=
    ((tmI.outputToWord.extendTapes eI).extendTapes Fin.castSuccEmb).seq <|
    (catRepeatUntilBlank C roundTM).seq <|
    ((tmF.extendTapes eF).extendTapes Fin.castSuccEmb).seq <|
    (((clearWork Bool).extendTapes (tapeEmb V)).extendTapes Fin.castSuccEmb)
  -- Single opaque constant `D` bounding every machine constant.
  obtain ⟨D, hcI, hcIP, hcE, hcN, hcPE, hcPN, hcW, hcU, hcC, hcF, hcS, hKD, h50D⟩ :
      ∃ D : ℕ, cI ≤ D ∧ cIP ≤ D ∧ cE ≤ D ∧ cN ≤ D ∧ cPE ≤ D ∧ cPN ≤ D ∧
        cW ≤ D ∧ cU ≤ D ∧ cC ≤ D ∧ cF ≤ D ∧ cS ≤ D ∧ K ≤ D ∧ 50 ≤ D :=
    ⟨cI + cIP + cE + cN + cPE + cPN + cW + cU + cC + cF + cS + K + 50, by omega⟩
  have hexistTime : ∀ a, ∃ tA : ℕ, ∀ cat : ℤ → Bool,
      ∃ p : fullTM.RunPath (enc a),
        p.head = catInitCfg fullTM (enc a) cat ∧
        p.last.Halted ∧
        p.last.output = encOut (f a) ∧
        p.last.workTapes (Fin.last K) = (fun z => some (cat z)) ∧
        p.length ≤ tA ∧
        workSpace p ≤ K * (2 * (200 * D * D * (4 * (cS * S a) + 2 * S a + 17)) + 1) ∧
        catalyticSpace p ≤ catBound a := by
    intro a
    set lenA := (enc a).length
    -- Every reachable state lies in a finite set (injectively encoded within length `cS * S a`).
    let finiteStates : Set σ := {s | (encS s).length ≤ cS * S a}
    have hfinS : finiteStates.Finite := by
      have hfinL : {l : List Bool | l.length ≤ cS * S a}.Finite :=
        ((Finset.range (cS * S a + 1)).biUnion fun n =>
          (Finset.univ : Finset (Fin n → Bool)).image List.ofFn).finite_toSet.subset
          (by
            intro l hl
            simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image,
              Set.mem_iUnion, Set.mem_Iio, Set.mem_image]
            exact ⟨l.length, Nat.lt_succ_of_le hl, fun i => l[i], Finset.mem_univ _,
              List.ofFn_getElem⟩)
      exact hfinL.preimage encS.injective.injOn
    have hfinPass : {q : CatPassState σ | q.1.1 ∈ finiteStates ∧ q.2.1 ≤ lenA}.Finite :=
      ((hfinS.prod Set.finite_univ).prod ((Set.finite_le_nat lenA).prod Set.finite_univ)).subset
        fun ⟨⟨s, _⟩, j, _⟩ ⟨hs, hj⟩ => ⟨⟨hs, trivial⟩, ⟨hj, trivial⟩⟩
    have hfinOut : {o : CatStepOut σ | o.1 ∈ finiteStates}.Finite :=
      (hfinS.prod Set.finite_univ).subset fun ⟨s, _, _⟩ hs => ⟨hs, trivial⟩
    have hfinSB : {p : σ × Bool | p.1 ∈ finiteStates}.Finite :=
      (hfinS.prod Set.finite_univ).subset fun ⟨s, _⟩ hs => ⟨hs, trivial⟩
    have hfinPB : {p : CatPassState σ × Bool | p.1.1.1 ∈ finiteStates ∧ p.1.2.1 ≤ lenA}.Finite :=
      (hfinPass.prod Set.finite_univ).subset fun ⟨q, _⟩ hq => ⟨hq, trivial⟩
    obtain ⟨T1, hT1⟩ := (hfinSB.image tIP).bddAbove
    obtain ⟨T2, hT2⟩ := (hfinPB.image tE).bddAbove
    obtain ⟨T3, hT3⟩ := (hfinPB.image tN).bddAbove
    obtain ⟨T4, hT4⟩ := (hfinPass.image tPE).bddAbove
    obtain ⟨T5, hT5⟩ := (hfinPass.image tPN).bddAbove
    obtain ⟨T6, hT6⟩ := (hfinOut.image tW).bddAbove
    obtain ⟨T7, hT7⟩ := (hfinOut.image tU).bddAbove
    obtain ⟨T8, hT8⟩ := (hfinS.image tC).bddAbove
    obtain ⟨T9, hT9⟩ := (hfinS.image tF).bddAbove
    set TMax := cI * (TI a + 1) + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 + T9 + 20
    set L := 4 * (cS * S a) + 2 * S a + 16
    set Usp := D * (L + 1)
    set rad := 200 * D * Usp
    have hS1a : 1 ≤ S a := hS1 a
    have hlogA : Nat.log2 lenA + 1 ≤ S a := hlog a
    have hL_le_Usp : L + 1 ≤ Usp := Nat.le_mul_of_pos_left _ (by omega)
    have hD_le_Usp : D ≤ Usp := Nat.le_mul_of_pos_right _ (by omega)
    have hmul5L : ∀ c ≤ D, ∀ x ≤ 5 * L + 5, c * x ≤ 5 * Usp := fun c hc x hx =>
      (Nat.mul_le_mul hc (show x ≤ 5 * (L + 1) by omega)).trans_eq (by ring)
    have hloopRad : 2 * K * (40 * Usp) + 60 * Usp ≤ rad := by
      have h1 : 2 * K * (40 * Usp) ≤ 2 * D * (40 * Usp) := by
        rw [Nat.mul_assoc 2 K, Nat.mul_assoc 2 D]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hKD)
      have h2 : 60 * Usp ≤ D * (60 * Usp) := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : rad = 2 * D * (40 * Usp) + D * (60 * Usp) + 60 * D * Usp := by ring
      omega
    have h60Usp_rad : 60 * Usp ≤ rad := by omega
    set tRoundCost := 2 * TMax + 100 * L + 100
    set tLoopMax := lenA + lenA * tRoundCost + 1
    set tWorkMax := tLoopMax + lenA + 4 * TMax + 100 * L + 200
    set tRoundMax := tWorkMax + 4 * TMax + 100 * L + 200
    set tA := (timeBound a + 1) * (tRoundMax + 1) + 4 * TMax + 100 * L + 200
    refine ⟨tA, fun cat => ?_⟩
    obtain ⟨CatSet, hCatCard, hCatMem⟩ := hcatSet a cat
    set T := timeCat a cat
    have hTle : T ≤ timeBound a := htimeLe a cat
    let cfg (i : ℕ) : CatConfig σ := M.runFrom (enc a) (start a) cat 0 i
    have hcfg_all (i : ℕ) : (encS (cfg i).1).length ≤ cS * S a := by
      rcases le_or_gt i T with h | h
      · exact hS a cat i h
      · rw [show cfg i = cfg T from M.runFrom_eq_of_le (enc a) (hhalt a cat) h.le]
        exact hS a cat T le_rfl
    have hcfg_mem (i : ℕ) : (cfg i).1 ∈ finiteStates := hcfg_all i
    have hpos_all (i : ℕ) : (cfg i).2.2 ∈ CatSet := by
      rcases le_or_gt i T with h | h
      · exact hCatMem i h
      · rw [show cfg i = cfg T from M.runFrom_eq_of_le (enc a) (hhalt a cat) h.le]
        exact hCatMem T le_rfl
    let cs (i : ℕ) : List Bool := if i = 0 then [] else catContFlag M (cfg i).1
    let es (i : ℕ) : List Bool :=
      if M.halted (cfg i).1 then []
      else M.emit ((cfg i).1, (enc a)[M.query (cfg i).1]?, (cfg i).2.1 (cfg i).2.2)
    have hcs_len (i : ℕ) : (cs i).length ≤ 1 := by
      dsimp only [cs, catContFlag]
      split_ifs
      · simp
      · cases M.halted (cfg i).1 <;> simp [flagWord]
    -- Prove one catalytic round specification for every `i ≤ T - 1`.
    have hroundSpec : ∀ i ≤ T - 1, CatTransformsTapes roundTM
        (fun inp ws catCur posCur =>
          inp = enc a ∧
          ws = passTapes V C (frame (encS (cfg i).1)) (cs i) ∧
          catCur = (cfg i).2.1 ∧ posCur = (cfg i).2.2)
        (fun _ _ _ _ ws' cat' pos' em =>
          ws' = passTapes V C (frame (encS (cfg (i + 1)).1)) (cs (i + 1)) ∧
          cat' = (cfg (i + 1)).2.1 ∧ pos' = (cfg (i + 1)).2.2 ∧ em = es i)
        tRoundMax rad CatSet := by
      intro i hi
      set s := (cfg i).1
      set cb := (cfg i).2.1 (cfg i).2.2
      set pos := (cfg i).2.2
      set catI := (cfg i).2.1
      set sb : σ × Bool := (s, cb)
      set pInit : CatPassState σ := (sb, 0, none)
      set pEnd : CatPassState σ := (sb, lenA, (enc a)[M.query s]?)
      set stepOut : CatStepOut σ := catPassEnd M pEnd
      have hstep_eq : cfg (i + 1) =
          (stepOut.1, Function.update catI pos stepOut.2.1,
            pos + (signOfOptionBool stepOut.2.2 : ℤ)) := by
        change M.runFrom (enc a) (start a) cat 0 (i + 1) = _
        rw [M.runFrom_succ]
        change M.step (enc a) (cfg i) = _
        dsimp only [step, stepOut, catPassEnd, pEnd, sb, cb, s, pos, catI]
        by_cases hh : M.halted (cfg i).1
        · simp [hh, signOfOptionBool_none]
        · simp [hh]
      have hs0 : (encS s).length ≤ cS * S a := hcfg_all i
      have hsLen : (encS s).length ≤ L := by omega
      have hs'0 : (encS (cfg (i + 1)).1).length ≤ cS * S a := hcfg_all (i + 1)
      have hs'Len : (encS (cfg (i + 1)).1).length ≤ L := by omega
      have hstepOutSLen : (encS stepOut.1).length ≤ L := by
        rw [show stepOut.1 = (cfg (i + 1)).1 by rw [hstep_eq]]; exact hs'Len
      have hsbLen : (encPair encS encBool sb).length ≤ L := by
        simp only [encPair_apply, length_frame, List.length_append, encBool_apply,
          List.length_singleton, sb]
        omega
      have hmsLen : ∀ j ≤ lenA,
          (encCatPass encS (streamState pInit (catPassNext M) (enc a) j)).length ≤ L := by
        intro j hj
        rw [streamState_catPassNext M (enc a) sb hj]
        refine (length_encCatPass_le encS _).trans ?_
        have hnat := (length_encNat_le_log2 hj).trans hlogA
        dsimp only [sb]
        omega
      have houtLen : (encCatStepOut encS stepOut).length ≤ L := by
        have h0 : (encS stepOut.1).length ≤ cS * S a := by
          rw [show stepOut.1 = (cfg (i + 1)).1 by rw [hstep_eq]]; exact hs'0
        exact (length_encCatStepOut_le encS stepOut).trans (by omega)
      have hlenInit : (encCatPass encS pInit).length ≤ L := hmsLen 0 (Nat.zero_le _)
      have hlenEnd : (encCatPass encS pEnd).length ≤ L := by
        have h := hmsLen lenA le_rfl
        rwa [show streamState pInit (catPassNext M) (enc a) lenA = pEnd from
          streamState_catPassNext_length M (enc a) sb] at h
      -- Step 1: clear `C`.
      have hs1 := (catTransformsTapes_liftWork
        ((transformsTapes_clearWork_tapeEmb C (cs i)).imp
          (P' := fun inp ws => inp = enc a ∧
            ws = passTapes V C (frame (encS s)) (cs i))
          (Q' := fun _ _ ws' em => ws' = Function.update (fun _ => []) V (frame (encS s)) ∧ em = [])
          (fun _ _ ⟨_, h⟩ => by simp [h, passTapes])
          (fun _ _ _ _ ⟨_, h⟩ ⟨h', he⟩ => ⟨by rw [h', h, passTapes, Function.update_idem,
            ← passTapes, passTapes_nil hVC], he⟩) le_rfl le_rfl) pos).imp
        (P' := fun inp ws catCur posCur =>
          inp = enc a ∧ ws = passTapes V C (frame (encS s)) (cs i) ∧
            catCur = catI ∧ posCur = pos)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (fun _ => []) V (frame (encS s)) ∧
            cat' = catI ∧ pos' = pos ∧ em = [])
        (fun _ _ _ _ ⟨h1, h2, _, h4⟩ => ⟨⟨h1, h2⟩, h4⟩)
        (fun _ _ _ _ _ _ _ _ ⟨_, _, rfl, rfl⟩ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h4, h2⟩)
        (by have := hcs_len i; omega : _ ≤ 10) (by have := hcs_len i; omega : _ ≤ rad)
        (Finset.singleton_subset_iff.mpr (hpos_all i))
      -- Step 2: `appendCatBit V`.
      have hpair_eq : frame (encS s) ++ [catI pos] = encPair encS encBool sb := rfl
      have hs2 := (catTransformsTapes_appendCatBit V (frame (encS s)) pos).imp
        (P' := fun inp ws catCur posCur =>
          inp = enc a ∧ ws = Function.update (fun _ => []) V (frame (encS s)) ∧
            catCur = catI ∧ posCur = pos)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (fun _ => []) V (encPair encS encBool sb) ∧
            cat' = catI ∧ pos' = pos ∧ em = [])
        (fun _ _ _ _ ⟨_, h1, _, h3⟩ => ⟨by simp [h1], h3⟩)
        (fun _ _ _ _ _ _ _ _ ⟨_, h1, rfl, rfl⟩ ⟨hws, hcat, hpos, hem⟩ =>
          ⟨by rw [hws, h1, Function.update_idem, hpair_eq], hcat, hpos, hem⟩)
        (by simp [length_frame]; omega : _ ≤ 5 * L + 10)
        (by simp [length_frame]; omega : _ ≤ rad)
        (Finset.singleton_subset_iff.mpr (hpos_all i))
      -- Step 3: `workPass`.
      have hloopW := transformsTapesAt_streamLoop_encoded rBit (fun b => [b])
        (fun _ => List.cons_ne_nil _ _) (fun _ _ => by simp [rBit, InputReader.read])
        hVN hVF hNF pInit (enc a) (catPassNext M) (fun _ => []) hE hN
        (roundCost := fun _ => tRoundCost)
        (sMax := 15 * Usp)
        (lMax := L)
        (by
          intro j hj
          have hst_j := streamState_catPassNext M (enc a) sb hj.le
          have hmem_j : (streamState pInit (catPassNext M) (enc a) j, (enc a)[j]) ∈
              {p : CatPassState σ × Bool | p.1.1.1 ∈ finiteStates ∧ p.1.2.1 ≤ lenA} := by
            rw [hst_j]; exact ⟨hcfg_mem i, hj.le⟩
          have htE_le : tE (streamState pInit (catPassNext M) (enc a) j, (enc a)[j]) ≤ TMax := by
            have := hT2 ⟨_, hmem_j, rfl⟩; omega
          have htN_le : tN (streamState pInit (catPassNext M) (enc a) j, (enc a)[j]) ≤ TMax := by
            have := hT3 ⟨_, hmem_j, rfl⟩; omega
          have hlen_j := hmsLen j hj.le
          have hlen_j1 := hmsLen (j + 1) hj
          simp only [encBool_apply, List.length_singleton]
          omega)
        (by
          intro j hj
          have hlen_j := hmsLen j hj.le
          have hlen_j1 := hmsLen (j + 1) hj
          have hstream_j1 :
              catPassNext M (streamState pInit (catPassNext M) (enc a) j, (enc a)[j]) =
              streamState pInit (catPassNext M) (enc a) (j + 1) :=
            (streamState_succ pInit (catPassNext M) (enc a) hj).symm
          have hpairLen : (encPair (encCatPass encS) encBool
              (streamState pInit (catPassNext M) (enc a) j, (enc a)[j])).length =
              2 * (encCatPass encS (streamState pInit (catPassNext M) (enc a) j)).length + 2 := by
            rw [encPair_apply, List.length_append, length_frame, encBool_apply,
              List.length_singleton]
          have hfrLen : (encFramed (encCatPass encS)
              (catPassNext M (streamState pInit (catPassNext M) (enc a) j, (enc a)[j]))).length =
              2 * (encCatPass encS
                (streamState pInit (catPassNext M) (enc a) (j + 1))).length + 1 := by
            rw [hstream_j1, encFramed_apply, length_frame]
          have b1 := hmul5L cE hcE
            ((encPair (encCatPass encS) encBool
              (streamState pInit (catPassNext M) (enc a) j, (enc a)[j])).length + 1)
            (by omega)
          have b2 := hmul5L cN hcN
            ((encPair (encCatPass encS) encBool
              (streamState pInit (catPassNext M) (enc a) j, (enc a)[j])).length +
             (encFramed (encCatPass encS)
              (catPassNext M (streamState pInit (catPassNext M) (enc a) j, (enc a)[j]))).length + 1)
            (by omega)
          omega)
        hmsLen
        (fun j _ => by simp; omega)
      have hfm : (enc a).flatMap (fun b => [b]) = enc a := by simp
      simp only [hfm, Finset.sum_const, Finset.card_range, smul_eq_mul,
        streamEmit_const_nil] at hloopW
      rw [streamState_catPassNext_length] at hloopW
      have hworkRaw := transformsTapes_catWorkPassTM hVN hVF hNF (enc a)
        (encPair encS encBool sb) (frame (encCatPass encS pInit)) (frame (encCatPass encS pEnd))
        [] (catPassEmit M pEnd) (frame (encCatStepOut encS stepOut))
        (hIP sb) hloopW (hPE pEnd) (hPN pEnd)
      have hmemIP : sb ∈ {p : σ × Bool | p.1 ∈ finiteStates} := hcfg_mem i
      have hmemPE : pEnd ∈ {q : CatPassState σ | q.1.1 ∈ finiteStates ∧ q.2.1 ≤ lenA} :=
        ⟨hcfg_mem i, le_rfl⟩
      have htIP_le : tIP sb ≤ TMax := by have := hT1 ⟨_, hmemIP, rfl⟩; omega
      have htPE_le : tPE pEnd ≤ TMax := by have := hT4 ⟨_, hmemPE, rfl⟩; omega
      have htPN_le : tPN pEnd ≤ TMax := by have := hT5 ⟨_, hmemPE, rfl⟩; omega
      have hworkSpec : TransformsTapes workPass
          (fun inp ws => inp = enc a ∧
            ws = Function.update (fun _ => []) V (encPair encS encBool sb))
          (fun _ _ ws' em =>
            ws' = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)) ∧ em = es i)
          tWorkMax rad := by
        refine hworkRaw.imp (fun _ _ h => h)
          (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, by simpa [es, catPassEmit, pEnd, sb, cb, s] using h2⟩)
          ?_ ?_
        · have hlenA_eq : (enc a).length = lenA := rfl
          rw [hlenA_eq]
          simp only [length_frame]
          omega
        · have b1 := hmul5L cIP hcIP
            ((encPair encS encBool sb).length +
              (encFramed (encCatPass encS) (catInitPass sb)).length + 1)
            (by
              rw [show catInitPass sb = pInit from rfl, encFramed_apply, length_frame]
              omega)
          have b2 := hmul5L cPE hcPE ((encFramed (encCatPass encS) pEnd).length + 1)
            (by rw [encFramed_apply, length_frame]; omega)
          have b3 := hmul5L cPN hcPN
            ((encFramed (encCatPass encS) pEnd).length +
             (encFramed (encCatStepOut encS) (catPassEnd M pEnd)).length + 1)
            (by
              rw [show catPassEnd M pEnd = stepOut from rfl, encFramed_apply, length_frame,
                encFramed_apply, length_frame]
              omega)
          have hloopSp : 2 * K * (15 * Usp + 16 * L + 4 * K + 26) + K ≤ 2 * K * (40 * Usp) + K :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) K
          change _ ≤ rad
          simp only [length_frame]
          omega
      have hs3 := (catTransformsTapes_liftWork hworkSpec pos).imp
        (P' := fun inp ws catCur posCur =>
          inp = enc a ∧ ws = Function.update (fun _ => []) V (encPair encS encBool sb) ∧
            catCur = catI ∧ posCur = pos)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)) ∧
            cat' = catI ∧ pos' = pos ∧ em = es i)
        (fun _ _ _ _ ⟨h1, h2, _, h4⟩ => ⟨⟨h1, h2⟩, h4⟩)
        (fun _ _ _ _ _ _ _ _ ⟨_, _, rfl, rfl⟩ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h4, h2⟩)
        le_rfl le_rfl (Finset.singleton_subset_iff.mpr (hpos_all i))
      -- Step 4: write `catOpWord` to `W`.
      have hmemOut : stepOut ∈ {o : CatStepOut σ | o.1 ∈ finiteStates} := by
        change stepOut.1 ∈ finiteStates
        rw [show stepOut.1 = (cfg (i + 1)).1 by rw [hstep_eq]]; exact hcfg_mem (i + 1)
      have htW_le : tW stepOut ≤ TMax := by have := hT6 ⟨_, hmemOut, rfl⟩; omega
      have htU_le : tU stepOut ≤ TMax := by have := hT7 ⟨_, hmemOut, rfl⟩; omega
      have htC_le : tC (cfg (i + 1)).1 ≤ TMax := by
        have := hT8 ⟨_, hcfg_mem (i + 1), rfl⟩; omega
      have hopWordLen : (catStepOutOpWord stepOut).length ≤ 2 :=
        length_catOpWord_le stepOut.2.1 stepOut.2.2
      have hs4 := (catTransformsTapes_liftWork (hW stepOut) pos).imp
        (P' := fun _ ws catCur posCur =>
          ws = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)) ∧
            catCur = catI ∧ posCur = pos)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (Function.update (fun _ => []) V
            (frame (encCatStepOut encS stepOut))) W (catStepOutOpWord stepOut) ∧
            cat' = catI ∧ pos' = pos ∧ em = [])
        (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
        (fun _ _ _ _ _ _ _ _ ⟨h1, rfl, rfl⟩ ⟨⟨h2, h3⟩, h4, h5⟩ =>
          ⟨by rw [h2, h1]; rfl, h4, h5, h3⟩)
        htW_le
        (by
          have b := hmul5L cW hcW
            ((encFramed (encCatStepOut encS) stepOut).length +
             (encBits (catStepOutOpWord stepOut)).length + 1)
            (by simp only [encFramed_apply, encBits_apply, length_frame]; omega)
          omega : _ ≤ rad)
        (Finset.singleton_subset_iff.mpr (hpos_all i))
      -- Step 5: `applyCatOp W`.
      have hposNext_mem : pos + (signOfOptionBool stepOut.2.2 : ℤ) ∈ CatSet := by
        rw [show pos + (signOfOptionBool stepOut.2.2 : ℤ) = (cfg (i + 1)).2.2 by rw [hstep_eq]]
        exact hpos_all (i + 1)
      have hs5 := (catTransformsTapes_applyCatOp W stepOut.2.1 stepOut.2.2 pos).imp
        (P' := fun _ ws catCur posCur =>
          ws = Function.update (Function.update (fun _ => []) V
            (frame (encCatStepOut encS stepOut))) W (catStepOutOpWord stepOut) ∧
            catCur = catI ∧ posCur = pos)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (Function.update (fun _ => []) V
            (frame (encCatStepOut encS stepOut))) W (catStepOutOpWord stepOut) ∧
            cat' = (cfg (i + 1)).2.1 ∧ pos' = (cfg (i + 1)).2.2 ∧ em = [])
        (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨by simp [h1, catStepOutOpWord], h3⟩)
        (fun _ _ _ _ _ _ _ _ ⟨h1, rfl, rfl⟩ ⟨hws, hcat, hpos, hem⟩ =>
          ⟨by rw [hws, h1], by rw [hcat, hstep_eq], by rw [hpos, hstep_eq], hem⟩)
        le_rfl (by omega : 1 ≤ rad)
        (Finset.insert_subset (hpos_all i) (Finset.singleton_subset_iff.mpr hposNext_mem))
      -- Step 6: clear `W`.
      have hs6 := (catTransformsTapes_liftWork
        ((transformsTapes_clearWork_tapeEmb W (catStepOutOpWord stepOut)).imp
          (P' := fun _ ws => ws = Function.update (Function.update (fun _ => []) V
            (frame (encCatStepOut encS stepOut))) W (catStepOutOpWord stepOut))
          (Q' := fun _ _ ws' em =>
            ws' = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)) ∧ em = [])
          (fun _ _ h => by simp [h])
          (fun _ _ _ _ h ⟨h', he⟩ => ⟨by
            rw [h', h, Function.update_idem]
            funext l
            by_cases hl : l = W
            · subst hl; simp [hVW.symm]
            · simp [hl], he⟩) le_rfl le_rfl) (cfg (i + 1)).2.2).imp
        (P' := fun _ ws catCur posCur =>
          ws = Function.update (Function.update (fun _ => []) V
            (frame (encCatStepOut encS stepOut))) W (catStepOutOpWord stepOut) ∧
            catCur = (cfg (i + 1)).2.1 ∧ posCur = (cfg (i + 1)).2.2)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)) ∧
            cat' = (cfg (i + 1)).2.1 ∧ pos' = (cfg (i + 1)).2.2 ∧ em = [])
        (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
        (fun _ _ _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h4, h2⟩)
        (by omega : _ ≤ 20) (by omega : _ ≤ rad)
        (Finset.singleton_subset_iff.mpr (hpos_all (i + 1)))
      -- Step 7: unpack next state onto `V` via `unpackTM`.
      have hnopU : TransformsTapes (nop K Bool)
          (fun _ ws => ws = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)))
          (fun _ ws ws' em => ws' = ws ∧ em = []) 1 K :=
        (transformsTapes_nop K Bool).imp (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl le_rfl
      have hs7 := (catTransformsTapes_liftWork
        (transformsTapes_frozenRound hVN hVF hNF hnopU (hU stepOut)) (cfg (i + 1)).2.2).imp
        (P' := fun _ ws catCur posCur =>
          ws = Function.update (fun _ => []) V (frame (encCatStepOut encS stepOut)) ∧
            catCur = (cfg (i + 1)).2.1 ∧ posCur = (cfg (i + 1)).2.2)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = Function.update (fun _ => []) V (frame (encS (cfg (i + 1)).1)) ∧
            cat' = (cfg (i + 1)).2.1 ∧ pos' = (cfg (i + 1)).2.2 ∧ em = [])
        (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
        (fun _ _ _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨⟨h1, h2⟩, h3, h4⟩ =>
          ⟨by simpa [catStepOutState, hstep_eq] using h1, h3, h4, h2⟩)
        (by
          simp only [encFramed_apply, length_frame, catStepOutState]
          omega : _ ≤ TMax + 30 * L + 50)
        (by
          have b := hmul5L cU hcU
            ((encFramed (encCatStepOut encS) stepOut).length +
             (encFramed encS (catStepOutState stepOut)).length + 1)
            (by
              rw [encFramed_apply, length_frame, encFramed_apply, length_frame, catStepOutState]
              omega)
          simp only [encFramed_apply, length_frame, catStepOutState] at b ⊢
          omega : _ ≤ rad)
        (Finset.singleton_subset_iff.mpr (hpos_all (i + 1)))
      -- Step 8: compute continuation flag onto `C`.
      have hcsNext : catContFlag M (cfg (i + 1)).1 = cs (i + 1) := by simp [cs]
      have hflLen : (catContFlag M (cfg (i + 1)).1).length ≤ 1 := by
        rw [hcsNext]; exact hcs_len (i + 1)
      have hs8 := (catTransformsTapes_liftWork (hC (cfg (i + 1)).1) (cfg (i + 1)).2.2).imp
        (P' := fun _ ws catCur posCur =>
          ws = Function.update (fun _ => []) V (frame (encS (cfg (i + 1)).1)) ∧
            catCur = (cfg (i + 1)).2.1 ∧ posCur = (cfg (i + 1)).2.2)
        (Q' := fun _ _ _ _ ws' cat' pos' em =>
          ws' = passTapes V C (frame (encS (cfg (i + 1)).1)) (cs (i + 1)) ∧
            cat' = (cfg (i + 1)).2.1 ∧ pos' = (cfg (i + 1)).2.2 ∧ em = [])
        (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
        (fun _ _ _ _ _ _ _ _ ⟨h1, rfl, rfl⟩ ⟨⟨h2, h3⟩, h4, h5⟩ =>
          ⟨by rw [h2, h1]; simp [passTapes, hcsNext], h4, h5, h3⟩)
        htC_le
        (by
          have b := hmul5L cC hcC
            ((encFramed encS (cfg (i + 1)).1).length +
             (encBits (catContFlag M (cfg (i + 1)).1)).length + 1)
            (by simp only [encFramed_apply, encBits_apply, length_frame]; omega)
          omega : _ ≤ rad)
        (Finset.singleton_subset_iff.mpr (hpos_all (i + 1)))
      -- Compose Steps 1–8 via `catTransformsTapes_seq`.
      have h78 := catTransformsTapes_seq hs7 hs8 (fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      have h68 := catTransformsTapes_seq hs6 h78 (fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      have h58 := catTransformsTapes_seq hs5 h68 (fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      have h48 := catTransformsTapes_seq hs4 h58 (fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      have h38 := catTransformsTapes_seq hs3 h48 (fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      have h28 := catTransformsTapes_seq hs2 h38 (fun _ _ _ _ _ _ _ _ hP h =>
        ⟨hP.1, h.1, h.2.1, h.2.2.1⟩)
      have h18 := catTransformsTapes_seq hs1 h28 (fun _ _ _ _ _ _ _ _ hP h =>
        ⟨hP.1, h.1, h.2.1, h.2.2.1⟩)
      refine h18.imp (fun _ _ _ _ h => h) ?_ (by omega) (by simp) (by simp)
      intro _ _ _ _ _ _ _ _ _ hQ
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he1⟩, hQ, ha1⟩
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he2⟩, hQ, ha2⟩
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he3⟩, hQ, ha3⟩
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he4⟩, hQ, ha4⟩
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he5⟩, hQ, ha5⟩
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he6⟩, hQ, ha6⟩
      rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, he7⟩, ⟨hws, hcat, hpos, he8⟩, ha7⟩
      exact ⟨hws, hcat, hpos, by simp [ha1, ha2, ha3, ha4, ha5, ha6, ha7, he1, he2, he3, he4,
        he5, he6, he7, he8]⟩
    -- Assemble the loop over `passes = T - 1` rounds via `catTransformsTapes_repeatUntilBlank`.
    let passes := T - 1
    have hcs_ne : ∀ n < passes, cs (n + 1) ≠ [] := by
      intro n hn
      have hnh : M.halted (cfg (n + 1)).1 = false := hpre a cat (n + 1) (by omega)
      simp [cs, catContFlag, flagWord, hnh]
    have hcs_last : cs (passes + 1) = [] := by
      have hh : M.halted (cfg (passes + 1)).1 = true := by
        rcases Nat.eq_zero_or_pos T with hT0 | hTpos
        · have : cfg (passes + 1) = cfg 0 := by
            change M.runFrom (enc a) (start a) cat 0 (passes + 1) = _
            exact M.runFrom_eq_of_le (enc a) (hT0 ▸ hhalt a cat) (Nat.zero_le _)
          rw [this, show cfg 0 = M.runFrom (enc a) (start a) cat 0 T by rw [hT0]]
          exact hhalt a cat
        · rw [show passes + 1 = T by omega]; exact hhalt a cat
      simp [cs, catContFlag, flagWord, hh]
    let PInv (n : ℕ) (inp : List Bool) (ws : Fin K → List Bool) (catCur : ℤ → Bool)
        (posCur : ℤ) (em : List Bool) : Prop :=
      inp = enc a ∧
      ws = passTapes V C (frame (encS (cfg n).1)) (cs n) ∧
      catCur = (cfg n).2.1 ∧ posCur = (cfg n).2.2 ∧
      em = ((List.range n).map es).flatten
    let RInv (inp : List Bool) (ws : Fin K → List Bool) (catCur : ℤ → Bool)
        (posCur : ℤ) (em : List Bool) : Prop :=
      inp = enc a ∧
      ws = Function.update (fun _ => []) V (frame (encS (cfg (passes + 1)).1)) ∧
      catCur = (cfg (passes + 1)).2.1 ∧ posCur = (cfg (passes + 1)).2.2 ∧
      em = ((List.range (passes + 1)).map es).flatten
    have hloopCat := catTransformsTapes_repeatUntilBlank C (tm := roundTM)
      (P := PInv) (R := RInv) (rounds := passes) (t := tRoundMax) (r := rad) (C := CatSet)
      (fun n hn emitted => (hroundSpec n hn.le).imp
        (fun _ _ _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩)
        (fun _ _ _ _ _ _ _ _ ⟨h1, _, _, _, hem⟩ ⟨hws, hcat, hpos, hem'⟩ =>
          ⟨⟨h1, hws, hcat, hpos, by rw [hem, hem']; simp [List.range_succ]⟩,
            by simpa [hws, passTapes] using hcs_ne n hn,
            by rw [hpos]; exact hpos_all (n + 1)⟩)
        le_rfl le_rfl Finset.Subset.rfl)
      (fun emitted => (hroundSpec passes le_rfl).imp
        (fun _ _ _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩)
        (fun _ _ _ _ _ _ _ _ ⟨h1, _, _, _, hem⟩ ⟨hws, hcat, hpos, hem'⟩ =>
          ⟨⟨h1, by rw [hws, hcs_last, passTapes_nil hVC], hcat, hpos,
              by rw [hem, hem']; simp [List.range_succ]⟩,
            by simp [hws, passTapes, hcs_last],
            by rw [hpos]; exact hpos_all (passes + 1)⟩)
        le_rfl le_rfl Finset.Subset.rfl)
      (fun _ _ _ _ ⟨_, _, _, hpos, _⟩ => hpos ▸ hpos_all 0)
    -- Combine initializer + loop + finalizer + clear `V`.
    have hs0Len : (encS (start a)).length ≤ L := (hcfg_all 0).trans (by omega)
    have hInitCat := (catTransformsTapes_liftWork (hI_spec a) 0).imp
      (P' := fun inp ws catCur posCur =>
        inp = enc a ∧ ws = (fun _ => []) ∧ catCur = cat ∧ posCur = 0)
      (Q' := fun inp _ _ _ ws' cat' pos' em => PInv 0 inp ws' cat' pos' em ∧ em = [])
      (fun _ _ _ _ ⟨h1, h2, _, h4⟩ => ⟨⟨h1, h2⟩, h4⟩)
      (fun _ _ _ _ _ _ _ _ ⟨hinp, _, hcat0, hpos0⟩ ⟨⟨hws, hem⟩, hcat, hpos⟩ =>
        ⟨⟨hinp, by rw [hws]; simp [cs, passTapes_nil hVC, cfg],
          by rw [hcat, hcat0]; rfl, by rw [hpos, hpos0]; rfl, by simp [hem]⟩, hem⟩)
      (by simp only [encFramed_apply, length_frame]; omega : _ ≤ TMax + 10 * L + 20)
      (by
        have b := hmul5L cI hcI (S a + 1) (by omega)
        simp only [encFramed_apply, length_frame]
        omega : _ ≤ rad)
      (Finset.singleton_subset_iff.mpr (hpos_all 0))
    have hsFLen : (encS (cfg (passes + 1)).1).length ≤ L := (hcfg_all (passes + 1)).trans (by omega)
    have htF_le : tF (cfg (passes + 1)).1 ≤ TMax := by
      have := hT9 ⟨_, hcfg_mem (passes + 1), rfl⟩; omega
    have hFinCat := (catTransformsTapes_liftWork (hF (cfg (passes + 1)).1)
        (cfg (passes + 1)).2.2).imp
      (P' := fun _ ws catCur posCur =>
        ws = Function.update (fun _ => []) V (frame (encS (cfg (passes + 1)).1)) ∧
          catCur = (cfg (passes + 1)).2.1 ∧ posCur = (cfg (passes + 1)).2.2)
      (Q' := fun _ _ _ _ ws' cat' pos' em =>
        ws' = Function.update (fun _ => []) V (frame (encS (cfg (passes + 1)).1)) ∧
          cat' = (cfg (passes + 1)).2.1 ∧ pos' = (cfg (passes + 1)).2.2 ∧
          em = M.finish (cfg (passes + 1)).1)
      (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
      (fun _ _ _ _ _ _ _ _ ⟨h1, rfl, rfl⟩ ⟨⟨hws, hem⟩, hcat, hpos⟩ =>
        ⟨by rw [hws, h1], hcat, hpos, hem⟩)
      htF_le
      (by
        have b := hmul5L cF hcF ((encFramed encS (cfg (passes + 1)).1).length + 1)
          (by simp only [encFramed_apply, length_frame]; omega)
        omega : _ ≤ rad)
      (Finset.singleton_subset_iff.mpr (hpos_all (passes + 1)))
    have hClearV := (catTransformsTapes_liftWork
      ((transformsTapes_clearWork_tapeEmb V (frame (encS (cfg (passes + 1)).1))).imp
        (P' := fun _ ws => ws = Function.update (fun _ => []) V (frame (encS (cfg (passes + 1)).1)))
        (Q' := fun _ _ ws' em => ws' = (fun _ => []) ∧ em = [])
        (fun _ _ h => by simp [h])
        (fun _ _ _ _ h ⟨h', he⟩ => ⟨by rw [h', h, Function.update_idem]; simp, he⟩)
        le_rfl le_rfl) (cfg (passes + 1)).2.2).imp
      (P' := fun _ ws catCur posCur =>
        ws = Function.update (fun _ => []) V (frame (encS (cfg (passes + 1)).1)) ∧
          catCur = (cfg (passes + 1)).2.1 ∧ posCur = (cfg (passes + 1)).2.2)
      (Q' := fun _ _ _ _ ws' cat' pos' em =>
        ws' = (fun _ => []) ∧ cat' = (cfg (passes + 1)).2.1 ∧
          pos' = (cfg (passes + 1)).2.2 ∧ em = [])
      (fun _ _ _ _ ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
      (fun _ _ _ _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h4, h2⟩)
      (by simp only [length_frame]; omega : _ ≤ 10 * L + 20)
      (by simp only [length_frame]; omega : _ ≤ rad)
      (Finset.singleton_subset_iff.mpr (hpos_all (passes + 1)))
    have hFC := catTransformsTapes_seq hFinCat hClearV
      (fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    have hLFC := catTransformsTapes_seq hloopCat hFC
      (fun _ _ _ _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
    have hAll := catTransformsTapes_seq hInitCat hLFC (fun _ _ _ _ _ _ _ _ _ h => h.2 ▸ h.1)
    obtain ⟨ws', cat', pos', em, hQ, p, hhead, hlast, hlen, hwin, hcatVis⟩ :=
      hAll (enc a) (fun _ => []) cat 0 [] ⟨rfl, rfl, rfl, rfl⟩
    rcases hQ with ⟨_, _, _, _, _, ⟨-, heI⟩, hQ, ha1⟩
    rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, -, heL⟩, hQ, ha2⟩
    rcases hQ with ⟨_, _, _, _, _, ⟨-, -, -, heF⟩, ⟨-, hcat', -, heC⟩, ha3⟩
    have hemEq : em = ((List.range (passes + 1)).map es).flatten ++
        M.finish (cfg (passes + 1)).1 := by
      simp [ha1, ha2, ha3, heI, heL, heF, heC]
    have hcfgFinal : cfg (passes + 1) = cfg T := by
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · rw [hT0]
        exact M.runFrom_eq_of_le (enc a) (hT0 ▸ hhalt a cat) (Nat.zero_le _)
      · rw [show passes + 1 = T by omega]
    have hOutEq : em = encOut (f a) := by
      rw [hemEq, hf a cat, outputFrom]
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · have hH0 : M.halted (start a) = true := by
          have h := hhalt a cat
          rw [show timeCat a cat = T from rfl, hT0] at h
          exact h
        have hF1 : cfg (passes + 1) = cfg 0 := by simpa [hT0] using hcfgFinal
        rw [hF1, show timeCat a cat = T from rfl, hT0]
        simp [passes, hT0, es, cfg, hH0]
      · rw [show timeCat a cat = T from rfl, show passes + 1 = T by omega]
    have hCatRest : cat' = cat := by
      rw [hcat', hcfgFinal]
      exact hrestore a cat
    refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [catInitCfg_eq_catWordsCfg]; exact hhead
    · rw [hlast]; rfl
    · rw [hlast]; simpa using hOutEq
    · rw [hlast, hCatRest]; simp
    · have hpasses_le : passes + 1 ≤ timeBound a + 1 := by omega
      have hmul_le : (passes + 1) * (tRoundMax + 1) ≤ (timeBound a + 1) * (tRoundMax + 1) :=
        Nat.mul_le_mul_right _ hpasses_le
      calc p.length
          ≤ (TMax + 10 * L + 20) +
              ((passes + 1) * (tRoundMax + 1) + (TMax + (10 * L + 20))) := hlen
        _ ≤ (TMax + 10 * L + 20) +
              ((timeBound a + 1) * (tRoundMax + 1) + (TMax + (10 * L + 20))) :=
            Nat.add_le_add_left (Nat.add_le_add_right hmul_le _) _
        _ ≤ tA := by
            dsimp only [tA]
            have hlin : (TMax + 10 * L + 20) + ((timeBound a + 1) * (tRoundMax + 1) +
                (TMax + (10 * L + 20))) =
                (timeBound a + 1) * (tRoundMax + 1) + 2 * TMax + 20 * L + 40 := by ring
            rw [hlin]
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
              (Nat.mul_le_mul_right TMax (by decide : 2 ≤ 4)) _)
              (Nat.mul_le_mul_right L (by decide : 20 ≤ 100))) (by decide : 40 ≤ 200)
    · have hwin' : WorkInWindow p rad := by simpa [max_self] using hwin
      have hradEq : rad = 200 * D * D * (4 * (cS * S a) + 2 * S a + 17) := by
        dsimp only [rad, Usp, L]; ring
      rw [← hradEq]
      exact hwin'.workSpace_le
    · have hcatVis' : p.visitedByTapeHead (Fin.last K) ⊆ CatSet := by simpa using hcatVis
      exact (Finset.card_le_card hcatVis').trans hCatCard
  -- Assemble the `ComputableInCatalyticTimeAndSpace` witness using `Classical.choose` on `tA`.
  have hfinWork : Finite _ :=
    (fun {S} (_ : MultiTapeTM K Bool S) [h : Finite S] => h) workPass
  have hfinUnpack : Finite _ :=
    (fun {S} (_ : MultiTapeTM K Bool S) [h : Finite S] => h) unpackTM
  have hfinRound : Finite _ :=
    (fun {S} (_ : MultiTapeTM (K + 1) Bool S) [h : Finite S] => h) roundTM
  have hfinFull : Finite _ :=
    (fun {S} (_ : MultiTapeTM (K + 1) Bool S) [h : Finite S] => h) fullTM
  refine ⟨fun a => (hexistTime a).choose,
    K * (2 * (200 * D * D * (4 * cS + 19)) + 1), K, _,
    hfinFull, fullTM, fun a cat => ?_⟩
  obtain ⟨p, hh, hl, ho, hr, hpt, hps, hpc⟩ := (hexistTime a).choose_spec cat
  refine ⟨p, hh, hl, ho, hr, hpt, hps.trans ?_, hpc⟩
  have hS1a := hS1 a
  have hLle : 4 * (cS * S a) + 2 * S a + 17 ≤ (4 * cS + 19) * S a := by
    have : (4 * cS + 19) * S a = 4 * (cS * S a) + 2 * S a + 17 * S a := by ring
    omega
  have h1 : 200 * D * D * (4 * (cS * S a) + 2 * S a + 17) ≤
      200 * D * D * (4 * cS + 19) * S a := by
    rw [Nat.mul_assoc (200 * D * D)]
    exact Nat.mul_le_mul_left _ hLle
  have h1' : 2 * (200 * D * D * (4 * (cS * S a) + 2 * S a + 17)) ≤
      2 * (200 * D * D * (4 * cS + 19)) * S a := by
    rw [Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left 2 h1
  have h2 : 2 * (200 * D * D * (4 * (cS * S a) + 2 * S a + 17)) + 1 ≤
      (2 * (200 * D * D * (4 * cS + 19)) + 1) * S a := by
    rw [Nat.add_mul, one_mul]
    omega
  change K * (2 * (200 * D * D * (4 * (cS * S a) + 2 * S a + 17)) + 1) ≤
    K * (2 * (200 * D * D * (4 * cS + 19)) + 1) * S a
  rw [Nat.mul_assoc K]
  exact Nat.mul_le_mul_left K h2

/-- Fixed-start special case of `CatalyticQueryMachine.computableInCatalyticSpaceFrom`. -/
theorem computableInCatalyticSpace {α β : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {σ : Type} {encS : σ ↪ List Bool} (M : CatalyticQueryMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encCatStateRead encS) encS
      fun p => (encCatStateRead encS p).length)
    (hcatWrite : ComputableInSpace M.catWrite (encCatStateRead encS) encBool
      fun p => (encCatStateRead encS p).length)
    (hcatMove : ComputableInSpace M.catMove (encCatStateRead encS) (encOption encBool)
      fun p => (encCatStateRead encS p).length)
    (hemit : ComputableInSpace M.emit (encCatStateRead encS) encBits
      fun p => (encCatStateRead encS p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length)
    {f : α → β} (timeCat : α → (ℤ → Bool) → ℕ) (timeBound S catBound : α → ℕ)
    (htimeLe : ∀ a cat, timeCat a cat ≤ timeBound a)
    (hhalt : ∀ a cat, M.halted (M.runFrom (enc a) M.init cat 0 (timeCat a cat)).1 = true)
    (hpre : ∀ a cat, ∀ t < timeCat a cat, M.halted (M.runFrom (enc a) M.init cat 0 t).1 = false)
    (hrestore : ∀ a cat, (M.runFrom (enc a) M.init cat 0 (timeCat a cat)).2.1 = cat)
    (hf : ∀ a cat, encOut (f a) = M.outputFrom (enc a) M.init cat 0 (timeCat a cat))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hcatSet : ∀ a cat, ∃ C : Finset ℤ, C.card ≤ catBound a ∧
      ∀ t ≤ timeCat a cat, (M.runFrom (enc a) M.init cat 0 t).2.2 ∈ C)
    (hsize : ∃ c, ∀ a cat, ∀ t ≤ timeCat a cat,
      (encS (M.runFrom (enc a) M.init cat 0 t).1).length ≤ c * S a) :
    ∃ t c, ComputableInCatalyticTimeAndSpace f enc encOut t (fun a => c * S a) catBound :=
  M.computableInCatalyticSpaceFrom hquery hnext hcatWrite hcatMove hemit hhalted hfinish
    timeCat timeBound S catBound (ComputableInSpace.budget_const M.init)
    htimeLe hhalt hpre hrestore hf hlog hcatSet hsize

end CatalyticQueryMachine

end CslibFrontier.Catalytic
