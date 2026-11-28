module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial-Space Oracle Machines (`PSPACE^A`)

This module defines deterministic polynomial-space oracle Turing machines (`PSPACEWithOracle`)
over the multi-tape oracle machine model, proves the basic inclusion `PSPACE ⊆ PSPACE^A` for
every oracle `A`, and proves the relativized closure theorem `PSPACE^A = PSPACE` whenever
`A ∈ PSPACE`.

The collapse proof bounds the halting time of any `S(n)`-space-bounded deterministic oracle
machine by `2 ^ (B(n) + 1)` via a pigeonhole argument on finite configuration encodings, and
then simulates the oracle step iteratively in polynomial space using `ComputableInO.iterate`.

## Main definitions

* `Cslib.Complexity.PSPACEWithOracle`: languages decided by a deterministic polynomial-space
  oracle multi-tape Turing machine with oracle `A`.

## Main results

* `Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`: `PSPACE enc ⊆ PSPACEWithOracle A enc` for
  every oracle `A`.
* `Cslib.Complexity.PSPACEWithOracle_subset_PSPACE`: `PSPACEWithOracle A enc ⊆ PSPACE enc`
  whenever `A ∈ PSPACE encBits`.
* `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`: `PSPACEWithOracle A enc = PSPACE enc` whenever
  `A ∈ PSPACE encBits`.
-/

public section

namespace Cslib.Complexity

open Cslib.Turing
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapePTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Part 1: Deterministic polynomial-space oracle class `PSPACE^A` -/

/-- **Deterministic polynomial-space oracle Turing machine class `PSPACE^A`**: languages decided
by a deterministic oracle multi-tape machine (`MultiTapePTM k Bool Control Unit` with coins fixed
to `false`) whose total work, output, query, and answer storage stays bounded by a polynomial `S`
along every halting run. -/
@[expose] def PSPACEWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Unit) (S : ℕ → ℕ),
      Cslib.PolynomiallyBounded S ∧
      ∀ a : α, ∃ T : ℕ,
        let cfg := fun i => (machine.answerStep (languageOracle A))^[i]
          (FiniteConfig.init machine.initial (enc a))
        (cfg T).tapes.state = none ∧
        (∀ i ≤ T, FiniteConfig.SpaceBound (enc a).length (S (enc a).length) 1 (cfg i)) ∧
        (a ∈ L ↔ (cfg T).tapes.output = encBool true)}

private theorem stackTape_read_last_ne_none {Symbol : Type*} (st : StackTape Symbol)
    (hpos : 0 < st.length) : st.read (st.length - 1) ≠ none := by
  rcases st with ⟨l, hlast⟩
  cases l with
  | nil => simp [StackTape.length] at hpos
  | cons a tl =>
    have hlt : (a :: tl).length - 1 < (a :: tl).length := by simp
    have hget : (a :: tl).getLast? = some ((a :: tl)[(a :: tl).length - 1]'hlt) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
    intro hnone
    apply hlast
    rw [hget]
    have hread : ({ toList := a :: tl, toList_getLast?_ne_some_none := hlast } :
        StackTape Symbol).read ((a :: tl).length - 1) = (a :: tl)[(a :: tl).length - 1]'hlt := by
      rw [StackTape.read_eq_getElem?]
      simp
    rw [← hread]
    exact congrArg some hnone

private theorem biTape_spaceUsed_of_support {Symbol : Type*} {tape : BiTape Symbol}
    {f : ℤ → Option Symbol} {head : ℤ} {s : ℕ}
    (hrep : tape.Represents f head) (hhead : head.natAbs ≤ s)
    (hsupp : ∀ z : ℤ, f z ≠ none → z.natAbs ≤ s) :
    tape.spaceUsed ≤ 2 * s + 1 := by
  have hleft : tape.left.length ≤ (head + s).toNat := by
    by_cases h0 : tape.left.length = 0
    · omega
    · have hne := stackTape_read_last_ne_none tape.left (Nat.pos_of_ne_zero h0)
      have hread : tape.read (Int.negSucc (tape.left.length - 1)) =
          tape.left.read (tape.left.length - 1) := rfl
      rw [← hread, hrep] at hne
      have hbd := hsupp _ hne
      have : Int.negSucc (tape.left.length - 1) = -(tape.left.length : ℤ) := by omega
      rw [this] at hbd
      omega
  have hright : tape.right.length ≤ ((s : ℤ) - head).toNat := by
    by_cases h0 : tape.right.length = 0
    · omega
    · have hne := stackTape_read_last_ne_none tape.right (Nat.pos_of_ne_zero h0)
      have hread : tape.read (Int.ofNat ((tape.right.length - 1) + 1)) =
          tape.right.read (tape.right.length - 1) := rfl
      rw [← hread, hrep] at hne
      have hbd := hsupp _ hne
      have hlen1 : tape.right.length - 1 + 1 = tape.right.length := by omega
      have hof : Int.ofNat ((tape.right.length - 1) + 1) = (tape.right.length : ℤ) := by
        simp [Int.ofNat_eq_natCast, hlen1]
      rw [hof] at hbd
      omega
  unfold BiTape.spaceUsed
  omega

private theorem runFrom_workTape_visited_and_support {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (w : List Bool) (s : ℕ)
    (hsp : tm.RunsInSpace w s) (t : ℕ) (r : Fin k) :
    ((tm.runFrom (tm.initCfg w) t).workTapePos r).natAbs ≤ s ∧
    ∀ z : ℤ, (tm.runFrom (tm.initCfg w) t).workTapes r z ≠ none → z.natAbs ≤ s := by
  have hvis_bound : ∀ (n : ℕ) (i : ℕ), i ≤ n →
      ∀ z : ℤ, min 0 ((tm.runFrom (tm.initCfg w) i).workTapePos r) ≤ z →
        z ≤ max 0 ((tm.runFrom (tm.initCfg w) i).workTapePos r) →
        z ∈ (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) n).visitedByTapeHead r := by
    intro n i hi
    induction i with
    | zero =>
      intro z hlo hhi
      have hpos0 : (tm.runFrom (tm.initCfg w) 0).workTapePos r = 0 := rfl
      simp only [hpos0, min_self, max_self] at hlo hhi
      have hz0 : z = 0 := by omega
      subst hz0
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      refine ⟨tm.initCfg w, ?_, rfl⟩
      exact ⟨⟨0, by omega⟩, rfl⟩
    | succ i ih =>
      intro z hlo hhi
      set p := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) n
      have hstep_pos :
          |(tm.runFrom (tm.initCfg w) (i + 1)).workTapePos r -
            (tm.runFrom (tm.initCfg w) i).workTapePos r| ≤ 1 := by
        have hstepEq : tm.runFrom (tm.initCfg w) (i + 1) =
            tm.step (tm.runFrom (tm.initCfg w) i) :=
          Function.iterate_succ_apply' tm.step i (tm.initCfg w)
        rw [hstepEq]
        cases hst : (tm.runFrom (tm.initCfg w) i).state with
        | none => rw [tm.step_of_halt hst]; simp
        | some q =>
          rw [tm.step_workTapePos_of_state hst r, add_sub_cancel_left]
          cases ((tm.tr q _ _).workTapes r).2 <;> norm_num [SignType.cast]
      rw [abs_le] at hstep_pos
      by_cases hzeq : z = (tm.runFrom (tm.initCfg w) (i + 1)).workTapePos r
      · subst z
        rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
        refine ⟨tm.runFrom (tm.initCfg w) (i + 1), ?_, rfl⟩
        exact ⟨⟨i + 1, by change i + 1 < n + 1; omega⟩, rfl⟩
      · refine ih (by omega) z ?_ ?_ <;> omega
  have hpos_le : ∀ n : ℕ, ((tm.runFrom (tm.initCfg w) n).workTapePos r).natAbs ≤ s := by
    intro n
    set p := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) n
    have hps : p.space ≤ s := (MultiTapeTM.runsInSpace_iff.mp hsp) n
    have hcard : p.spaceUsedByTape r ≤ s := by
      have hle : p.spaceUsedByTape r ≤ ∑ j : Fin k, p.spaceUsedByTape j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      exact hle.trans hps
    let pos := (tm.runFrom (tm.initCfg w) n).workTapePos r
    have hsub : Finset.Icc (min 0 pos) (max 0 pos) ⊆ p.visitedByTapeHead r := fun z hz => by
      rw [Finset.mem_Icc] at hz
      exact hvis_bound n n le_rfl z hz.1 hz.2
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    change (max 0 pos + 1 - min 0 pos).toNat ≤ p.spaceUsedByTape r at hc
    omega
  refine ⟨hpos_le t, ?_⟩
  induction t with
  | zero => intro z hz; exact absurd rfl hz
  | succ t ih =>
    intro z hz
    have hstepEq : tm.runFrom (tm.initCfg w) (t + 1) =
        tm.step (tm.runFrom (tm.initCfg w) t) :=
      Function.iterate_succ_apply' tm.step t (tm.initCfg w)
    rw [hstepEq] at hz
    cases hst : (tm.runFrom (tm.initCfg w) t).state with
    | none => rw [tm.step_of_halt hst] at hz; exact ih z hz
    | some q =>
      rw [tm.step_workTapes_of_state hst r] at hz
      split at hz
      · exact ih z hz
      · by_cases heq : z = (tm.runFrom (tm.initCfg w) t).workTapePos r
        · subst heq; exact hpos_le t
        · rw [Function.update_of_ne heq] at hz; exact ih z hz

private theorem rep_transfer {k : ℕ} {Symbol State : Type}
    {fin : FiniteCfg k Symbol State} {inp : List Symbol} (hIn : fin.input = inp)
    {c : Cfg k Symbol State inp}
    (hR : fin.Represents (hIn.symm ▸ c)) :
    fin.state = c.state ∧ fin.inputSymbol = c.inputSymbol ∧
    fin.workTapeSymbols = c.workTapeSymbols ∧ fin.output = c.output ∧
    (∀ r, (fin.workTapes r).Represents (c.workTapes r) (c.workTapePos r)) ∧
    (∀ act : Action k Symbol State,
      (fin.step act).Represents (hIn.symm ▸ act.apply c)) := by
  rcases fin with ⟨inp', st, ip, wt, out⟩
  dsimp only at hIn
  subst hIn
  exact ⟨hR.state, hR.inputSymbol, hR.workTapeSymbols, hR.output, hR.workTapes, hR.step⟩

/-- Every problem in `PSPACE` lies in `PSPACEWithOracle A` for every oracle `A`. -/
theorem PSPACE_subset_PSPACEWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PSPACE enc ⊆ PSPACEWithOracle A enc := by
  classical
  intro L hL
  obtain ⟨t, s, hs, k, State, hFin, tm, hDec⟩ := mem_PSPACE_iff.mp hL
  obtain ⟨c, d, hsc⟩ := hs.exists_le
  let machine : MultiTapePTM k Bool State Unit :=
    { initial := tm.q₀
      tr := fun q inp work _ _ => .step (tm.tr q inp work) (fun _ => none) (fun _ => 0) }
  let S : ℕ → ℕ := fun n => 2 * (c * (n + 1) ^ d) + 2
  have hS_poly : Cslib.PolynomiallyBounded S := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨2 * c + 2, d, fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    dsimp only [S]
    nlinarith
  refine ⟨k, State, hFin, machine, S, hS_poly, fun a => ?_⟩
  have hDecA := hDec a
  have hSpace : tm.RunsInSpace (enc a) (s a) := hDecA.2.2
  obtain ⟨rp, hrpHead, hrpHalt, hrpOut, hrpLen, _⟩ :=
    (computesInTimeAndSpace_iff_exists_runPath (tm := tm) (input := enc a)
      (output := encBool (indicator L a)) (t := t a) (s := s a)).mp hDecA
  have hRunLast : tm.runFrom (tm.initCfg (enc a)) rp.length = rp.last := by
    rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
  let T := rp.length
  have hHaltT : (tm.runFrom (tm.initCfg (enc a)) T).state = none := hRunLast.symm ▸ hrpHalt
  have hOutT : (tm.runFrom (tm.initCfg (enc a)) T).output = encBool (indicator L a) :=
    hRunLast.symm ▸ hrpOut
  let cfg := fun i => (machine.answerStep (languageOracle A))^[i]
    (FiniteConfig.init machine.initial (enc a))
  have hRep : ∀ i,
      (cfg i).channels = (fun _ => ([], BiTape.nil)) ∧
      ∃ hIn : (cfg i).tapes.input = enc a,
        (cfg i).tapes.Represents (hIn.symm ▸ tm.runFrom (tm.initCfg (enc a)) i) := by
    intro i
    induction i with
    | zero =>
      exact ⟨rfl, rfl, FiniteCfg.represents_init tm.q₀ (enc a)⟩
    | succ i ih =>
      obtain ⟨hCh, hIn, hR⟩ := ih
      obtain ⟨hSt, hInSym, hWtSym, _, _, hStep⟩ := rep_transfer hIn hR
      have hstepEq : cfg (i + 1) = machine.answerStep (languageOracle A) (cfg i) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstepEq]
      unfold answerStep
      cases hs_i : (cfg i).tapes.state with
      | none =>
        have hnone : (tm.runFrom (tm.initCfg (enc a)) i).state = none := hSt.symm.trans hs_i
        have hrunEq :
            tm.runFrom (tm.initCfg (enc a)) (i + 1) = tm.runFrom (tm.initCfg (enc a)) i := by
          have hs' : tm.runFrom (tm.initCfg (enc a)) (i + 1) =
              tm.step (tm.runFrom (tm.initCfg (enc a)) i) :=
            Function.iterate_succ_apply' tm.step i (tm.initCfg (enc a))
          rw [hs', tm.step_of_halt hnone]
        refine ⟨hCh, hIn, ?_⟩
        rw [hrunEq]; exact hR
      | some q =>
        simp only [machine, FiniteConfig.step, Option.toList_none, List.append_nil]
        refine ⟨funext fun _ => by rw [hCh]; rfl, hIn, ?_⟩
        have hstQ : (tm.runFrom (tm.initCfg (enc a)) i).state = some q := hSt.symm.trans hs_i
        have hnext : tm.runFrom (tm.initCfg (enc a)) (i + 1) =
            (tm.tr q (cfg i).tapes.inputSymbol (cfg i).tapes.workTapeSymbols).apply
              (tm.runFrom (tm.initCfg (enc a)) i) := by
          have hs' : tm.runFrom (tm.initCfg (enc a)) (i + 1) =
              tm.step (tm.runFrom (tm.initCfg (enc a)) i) :=
            Function.iterate_succ_apply' tm.step i (tm.initCfg (enc a))
          rw [hs', tm.step_of_state hstQ, hInSym, hWtSym]
        rw [hnext]
        exact hStep _
  have hOutMono : ∀ i j, i ≤ j → (tm.runFrom (tm.initCfg (enc a)) i).output.length ≤
      (tm.runFrom (tm.initCfg (enc a)) j).output.length := by
    intro i j hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine ih.trans ?_
      have hs' : tm.runFrom (tm.initCfg (enc a)) (i + (m + 1)) =
          tm.step (tm.runFrom (tm.initCfg (enc a)) (i + m)) := by
        rw [← Nat.add_assoc]; exact Function.iterate_succ_apply' tm.step (i + m) _
      rw [hs']
      cases hst : (tm.runFrom (tm.initCfg (enc a)) (i + m)).state with
      | none => rw [tm.step_of_halt hst]
      | some q =>
        rw [tm.step_of_state hst]
        simp only [Action.apply, List.length_append]
        omega
  refine ⟨T, ?_, ?_, ?_⟩
  · obtain ⟨_, hIn, hR⟩ := hRep T
    exact (rep_transfer hIn hR).1.trans hHaltT
  · intro i hi
    obtain ⟨hCh, hIn, hR⟩ := hRep i
    obtain ⟨_, _, _, hOutEq, hWtRep, _⟩ := rep_transfer hIn hR
    have hSa : s a ≤ c * ((enc a).length + 1) ^ d := hsc a
    refine ⟨by rw [hIn], ?_, ?_, ?_, ?_⟩
    · intro r
      obtain ⟨hpos, hsupp⟩ := runFrom_workTape_visited_and_support tm (enc a) (s a) hSpace i r
      have hsu := biTape_spaceUsed_of_support (hWtRep r) hpos hsupp
      dsimp only [cfg, S] at hsu ⊢
      omega
    · rw [hOutEq]
      have hlen1 : (tm.runFrom (tm.initCfg (enc a)) i).output.length ≤ 1 := by
        have h1 := hOutMono i T hi
        rw [hOutT] at h1
        exact h1.trans (by rfl)
      dsimp only [S]
      omega
    · intro u; rw [hCh]; simp
    · intro u; rw [hCh]; simp [BiTape.spaceUsed, BiTape.nil, StackTape.length_nil]
  · obtain ⟨_, hIn, hR⟩ := hRep T
    rw [(rep_transfer hIn hR).2.2.2.1, hOutT]
    by_cases ha : a ∈ L
    · simp [ha, indicator]
    · simp [ha, indicator, encBool]

private theorem answerStep_of_halted {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    {cfg : FiniteConfig k Bool Control Unit} (hh : cfg.tapes.state = none) :
    machine.answerStep ans cfg = cfg := by
  unfold answerStep
  rw [hh]

private theorem iterate_answerStep_of_halted {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    {cfg : FiniteConfig k Bool Control Unit} {t n : ℕ} (hle : t ≤ n)
    (hh : ((machine.answerStep ans)^[t] cfg).tapes.state = none) :
    (machine.answerStep ans)^[n] cfg = (machine.answerStep ans)^[t] cfg := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => rfl
  | succ m ih =>
    change (machine.answerStep ans)^[(t + m) + 1] cfg = (machine.answerStep ans)^[t] cfg
    rw [Function.iterate_succ_apply', ih, answerStep_of_halted machine ans hh]

private def finListsLe : ℕ → Finset (List Bool)
  | 0 => {[]}
  | B + 1 =>
    finListsLe B ∪ ((finListsLe B).image (false :: ·) ∪ (finListsLe B).image (true :: ·))

private theorem mem_finListsLe {B : ℕ} {w : List Bool} (hw : w.length ≤ B) :
    w ∈ finListsLe B := by
  induction B generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst this; simp [finListsLe]
  | succ B ih =>
    cases w with
    | nil => exact Finset.mem_union_left _ (ih (by simp))
    | cons b tl =>
      have htl : tl ∈ finListsLe B := ih (by simp at hw; omega)
      cases b
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))

private theorem card_finListsLe (B : ℕ) : (finListsLe B).card < 2 ^ (B + 1) := by
  induction B with
  | zero => simp [finListsLe]
  | succ B ih =>
    have hsub : finListsLe (B + 1) ⊆
        {[]} ∪ ((finListsLe B).image (false :: ·) ∪ (finListsLe B).image (true :: ·)) := by
      intro w hw
      have hlen : w.length ≤ B + 1 := by
        -- Prove membership implies length ≤ B + 1
        have hlenAux : ∀ n x, x ∈ finListsLe n → x.length ≤ n := by
          intro n; induction n with
          | zero => intro x hx; simp only [finListsLe, Finset.mem_singleton] at hx; subst hx; simp
          | succ n ihn =>
            intro x hx
            simp only [finListsLe, Finset.mem_union, Finset.mem_image] at hx
            rcases hx with h | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · have := ihn x h; omega
            · have := ihn y hy; simp; omega
            · have := ihn y hy; simp; omega
        exact hlenAux (B + 1) w hw
      cases w with
      | nil => exact Finset.mem_union_left _ (by simp)
      | cons b tl =>
        have htl : tl ∈ finListsLe B := mem_finListsLe (by simp at hlen; omega)
        cases b
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le {[]}
      ((finListsLe B).image (false :: ·) ∪ (finListsLe B).image (true :: ·))
    have hc3 := Finset.card_union_le ((finListsLe B).image (false :: ·))
      ((finListsLe B).image (true :: ·))
    have hc4 := Finset.card_image_le (s := finListsLe B) (f := (false :: ·))
    have hc5 := Finset.card_image_le (s := finListsLe B) (f := (true :: ·))
    have hpow : 2 ^ (B + 2) = 2 * 2 ^ (B + 1) := by ring
    simp only [Finset.card_singleton] at hc2
    omega

private theorem halting_time_lt_two_pow {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    (init : FiniteConfig k Bool Control Unit) (T B : ℕ)
    (hHalt : ((machine.answerStep ans)^[T] init).tapes.state = none)
    (hLen : ∀ i ≤ T, (encFiniteConfig ((machine.answerStep ans)^[i] init)).length ≤ B) :
    ∃ t₀ < 2 ^ (B + 1), t₀ ≤ T ∧
      ((machine.answerStep ans)^[t₀] init).tapes.state = none := by
  classical
  have hex : ∃ t, ((machine.answerStep ans)^[t] init).tapes.state = none := ⟨T, hHalt⟩
  let t₀ := Nat.find hex
  have ht₀_halt : ((machine.answerStep ans)^[t₀] init).tapes.state = none := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := Nat.find_min' hex hHalt
  have ht₀_min : ∀ i < t₀, ((machine.answerStep ans)^[i] init).tapes.state ≠ none :=
    fun i hi => Nat.find_min hex hi
  by_contra hnot
  push Not at hnot
  have hge : 2 ^ (B + 1) ≤ t₀ := by
    by_contra hlt
    exact hnot t₀ (by omega) ht₀_le ht₀_halt
  let f : Fin (2 ^ (B + 1)) → List Bool := fun i =>
    encFiniteConfig ((machine.answerStep ans)^[i.val] init)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ (B + 1)))), f i ∈ finListsLe B := fun i _ =>
    mem_finListsLe (hLen i.val (by omega))
  have hcard : (finListsLe B).card < (Finset.univ : Finset (Fin (2 ^ (B + 1)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact card_finListsLe B
  obtain ⟨i, _, j, _, hij, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hcfgEq : (machine.answerStep ans)^[i.val] init = (machine.answerStep ans)^[j.val] init :=
    encFiniteConfig.injective hfeq
  have hContra : ∀ a b : ℕ, a < b → b < 2 ^ (B + 1) →
      (machine.answerStep ans)^[a] init = (machine.answerStep ans)^[b] init → False := by
    intro a b hab hb heq
    have hper : ∀ m : ℕ,
        (machine.answerStep ans)^[a + m] init =
          (machine.answerStep ans)^[a + m % (b - a)] init := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm : m < b - a
        · rw [Nat.mod_eq_of_lt hm]
        · have hsub : a + m = (m - (b - a)) + b := by omega
          have hstep1 : (machine.answerStep ans)^[a + m] init =
              (machine.answerStep ans)^[a + (m - (b - a))] init := by
            rw [hsub, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
            congr 1; omega
          rw [hstep1, ih (m - (b - a)) (by omega)]
          congr 2
          rw [← Nat.mod_eq_sub_mod (by omega)]
    have hat : a < t₀ := by omega
    have hbt : b < t₀ := by omega
    have hhit := hper (t₀ - a)
    have hadd : a + (t₀ - a) = t₀ := by omega
    rw [hadd] at hhit
    have hlt_t0 : a + (t₀ - a) % (b - a) < t₀ := by
      have hmod : (t₀ - a) % (b - a) < b - a := Nat.mod_lt _ (by omega)
      omega
    exact ht₀_min _ hlt_t0 (hhit ▸ ht₀_halt)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hContra i.val j.val hlt j.isLt hcfgEq
  · exact hContra j.val i.val hlt i.isLt hcfgEq.symm

/-- **`PSPACE` relative to an oracle in `PSPACE` collapses to `PSPACE`**: simulated in polynomial
space via pigeonhole bound `2 ^ (B + 1)` and `ComputableInO.iterate`. -/
theorem PSPACEWithOracle_subset_PSPACE {α : Type} {A : Set (List Bool)} (enc : α ↪ List Bool)
    (hA : A ∈ PSPACE encBits) : PSPACEWithOracle A enc ⊆ PSPACE enc := by
  classical
  obtain ⟨TA, SA, hSA, g, hg, hgA⟩ := exists_computableInO_of_mem_PSPACE hA
  have hg' : g = fun w => decide (w ∈ A) := funext fun w =>
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hgA w).mpr h),
      fun h => (hgA w).mp (of_decide_eq_true h)⟩
  subst hg'
  rintro L ⟨k, Control, hFin, machine, S, hSpoly, hSpec⟩
  let _ : Fintype Control := Fintype.ofFinite Control
  let _ : Inhabited (FiniteConfig k Bool Control Unit) :=
    ⟨FiniteConfig.init machine.initial []⟩
  obtain ⟨cS, dS, hcS⟩ := Cslib.polynomiallyBounded_iff_le.mp hSpoly
  obtain ⟨e, hstep⟩ := machine.answerStep_inO hg
  obtain ⟨cg, dg, hSg⟩ := hSA.exists_le
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  let Bfn : α → ℕ := fun a =>
    cf * ((enc a).length + cS * ((enc a).length + 1) ^ dS + 1 + 1)
  let Nfn : α → ℕ := fun a => 2 ^ (Bfn a + 1)
  have hB_pt : ComputableInPolyTime Bfn enc encUnary := by
    have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
      ComputableInPolyTime.encoding_length enc
    let q : Polynomial ℕ := Polynomial.C cf *
      (Polynomial.X + Polynomial.C cS * (Polynomial.X + 1) ^ dS + Polynomial.C 2)
    exact pt_of_eq ((ComputableInPolyTime.unary_eval q).comp hlen) fun a => by
      simp [q, Bfn]
  have hN_pt : ComputableInPolyTime Nfn enc encNat := by
    have hbits : ComputableInPolyTime (fun a => List.replicate (Bfn a + 1) false ++ [true])
        enc encBits :=
      bitsAppend ((bitsReplicate false).comp (unary_add' hB_pt (.const 1))) (.const [true])
    refine hbits.of_enc_eq fun a => ?_
    simp only [encBits_apply, encNat_apply, Nfn]
    have htwo : ∀ m : ℕ, Nat.bits (2 ^ m) = List.replicate m false ++ [true] := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 ^ (m + 1) = Nat.bit false (2 ^ m) by simp [Nat.bit_val, pow_succ'],
          Nat.bits_append_bit _ false (fun h => absurd h (Nat.two_pow_pos m).ne'), ih]
        simp [List.replicate_succ]
    exact htwo (Bfn a + 1)
  obtain ⟨dn, _, hn⟩ := hN_pt.exists_degree
  have hinit : ComputableInPolyTime
      (fun a => FiniteConfig.init (k := k) (Oracle := Unit) machine.initial (enc a))
      enc encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init (by fun_prop) _
  obtain ⟨di, _, hinit⟩ := hinit.exists_degree
  have hout : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool Control Unit => decide (cfg.tapes.output = encBool true))
      encFiniteConfig encBool := by
    have ho : ComputableInPolyTime
        (fun cfg : FiniteConfig k Bool Control Unit => cfg.tapes.output)
        encFiniteConfig encBits := by
      fun_prop
    exact pt_of_eq (ComputableInPolyTime.beq ho (.const (encBool true))) fun cfg =>
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])
  obtain ⟨do', _, hout⟩ := hout.exists_degree
  set step := machine.answerStep (languageOracle A)
  have hstep_eq : (machine.answerStep fun q => [decide (q.2 ∈ A)]) = step := rfl
  have htraj : ∀ a : α,
      (∀ i ≤ Nfn a,
        FiniteConfig.SpaceBound (enc a).length (cS * ((enc a).length + 1) ^ dS) 1
          (step^[i] (FiniteConfig.init machine.initial (enc a)))) ∧
      (a ∈ L ↔ (step^[Nfn a] (FiniteConfig.init machine.initial (enc a))).tapes.output =
        encBool true) := by
    intro a
    obtain ⟨T, hHaltT, hSBT, hAccT⟩ := hSpec a
    have hSBT' : ∀ i ≤ T,
        FiniteConfig.SpaceBound (enc a).length (cS * ((enc a).length + 1) ^ dS) 1
          (step^[i] (FiniteConfig.init machine.initial (enc a))) := fun i hi =>
      (hSBT i hi).mono le_rfl (hcS (enc a).length) le_rfl
    have hLenT : ∀ i ≤ T,
        (encFiniteConfig (step^[i] (FiniteConfig.init machine.initial (enc a)))).length ≤
          Bfn a := fun i hi => hcf _ _ _ _ (hSBT' i hi)
    obtain ⟨t₀, ht₀_lt, ht₀_leT, ht₀_halt⟩ :=
      halting_time_lt_two_pow machine (languageOracle A)
        (FiniteConfig.init machine.initial (enc a)) T (Bfn a) hHaltT hLenT
    have hEqN : step^[Nfn a] (FiniteConfig.init machine.initial (enc a)) =
        step^[t₀] (FiniteConfig.init machine.initial (enc a)) :=
      iterate_answerStep_of_halted machine (languageOracle A) (Nat.le_of_lt ht₀_lt) ht₀_halt
    have hEqT : step^[T] (FiniteConfig.init machine.initial (enc a)) =
        step^[t₀] (FiniteConfig.init machine.initial (enc a)) :=
      iterate_answerStep_of_halted machine (languageOracle A) ht₀_leT ht₀_halt
    refine ⟨fun i _ => ?_, ?_⟩
    · by_cases hi : i ≤ t₀
      · exact hSBT' i (hi.trans ht₀_leT)
      · rw [iterate_answerStep_of_halted machine (languageOracle A) (by omega) ht₀_halt]
        exact hSBT' t₀ ht₀_leT
    · dsimp only at hAccT
      rw [hAccT, hEqN, hEqT]
  have hit := ComputableInO.iterate hn.inO hinit.inO (hstep_eq ▸ hstep)
    (R := fun a => (Bfn a + 1) ^ e + wordMax TA (cS * ((enc a).length + 1) ^ dS))
    (Q := fun a => (Bfn a + 1) ^ e + cg * (cS * ((enc a).length + 1) ^ dS + 1) ^ dg)
    (B := Bfn)
    (fun a i hi => by
      have hsb := (htraj a).1 i hi
      have hl : (encFiniteConfig (step^[i] (FiniteConfig.init machine.initial (enc a)))).length ≤
          Bfn a := hcf _ _ _ _ hsb
      have hreq := machine.length_pendingRequest_le hsb
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) e)
        (le_wordMax TA hreq))
    (fun a i hi => by
      have hsb := (htraj a).1 i hi
      have hl : (encFiniteConfig (step^[i] (FiniteConfig.init machine.initial (enc a)))).length ≤
          Bfn a := hcf _ _ _ _ hsb
      have hreq := machine.length_pendingRequest_le hsb
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) e)
        ((hSg _).trans (Nat.mul_le_mul_left cg
          (Nat.pow_le_pow_left (Nat.add_le_add_right hreq 1) dg))))
    (fun a i hi => hcf _ _ _ _ ((htraj a).1 i hi))
  have hlenN : ∀ a, (encNat (Nfn a)).length ≤ Bfn a + 2 := fun a => by
    have htwo : ∀ m : ℕ, (Nat.bits (2 ^ m)).length = m + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 ^ (m + 1) = Nat.bit false (2 ^ m) by simp [Nat.bit_val, pow_succ'],
          Nat.bits_append_bit _ false (fun h => absurd h (Nat.two_pow_pos m).ne')]
        simp [ih]
    rw [encNat_apply, htwo]
  have hcomp := (hout.inO.comp hit).mono_le
    (T' := fun a => _ + (Bfn a + 1) ^ do')
    (S' := fun a => ((enc a).length + 1) ^ dn + ((enc a).length + 1) ^ di +
      ((Bfn a + 1) ^ e + cg * (cS * ((enc a).length + 1) ^ dS + 1) ^ dg) +
      Bfn a + (Bfn a + 2) + (Bfn a + 1) ^ do')
    (fun a =>
      Nat.add_le_add_left
        (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hcf _ _ _ _ ((htraj a).1 (Nfn a) le_rfl)) 1) do') _)
    (fun a => by
      have h1 := hcf _ _ _ _ ((htraj a).1 (Nfn a) le_rfl)
      have h2 := hlenN a
      have h3 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) do'
      have h4 := Nat.add_le_add_left h2 (((enc a).length + 1) ^ dn + ((enc a).length + 1) ^ di +
        ((Bfn a + 1) ^ e + cg * (cS * ((enc a).length + 1) ^ dS + 1) ^ dg) + Bfn a)
      exact Nat.add_le_add h4 h3)
  refine mem_PSPACE_of_computableInO hcomp ?_ fun a => ?_
  · let F : ℕ → ℕ := fun n =>
      let B := cf * (n + cS * (n + 1) ^ dS + 1 + 1)
      (n + 1) ^ dn + (n + 1) ^ di +
        ((B + 1) ^ e + cg * (cS * (n + 1) ^ dS + 1) ^ dg) +
        B + (B + 2) + (B + 1) ^ do'
    have hF : Cslib.PolynomiallyBounded F := by
      dsimp only [F]; fun_prop
    exact PolyBounded.of_polynomiallyBounded (fun a => (enc a).length) hF
  · simp only [Function.comp_apply, decide_eq_true_eq]
    exact (htraj a).2

/-- Relative to any oracle `A ∈ PSPACE`, `PSPACE^A = PSPACE`. -/
theorem PSPACEWithOracle_eq_PSPACE {α : Type} {A : Set (List Bool)} (enc : α ↪ List Bool)
    (hA : A ∈ PSPACE encBits) : PSPACEWithOracle A enc = PSPACE enc :=
  Set.Subset.antisymm (PSPACEWithOracle_subset_PSPACE enc hA) (PSPACE_subset_PSPACEWithOracle A enc)

end Cslib.Complexity
