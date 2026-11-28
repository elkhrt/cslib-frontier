module

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FunProp

/-!
# Polynomial-Time Witness Finder for Dense $\mathrm{GF}[2]$ Linear Systems

This module implements a polynomial-time witness finder `denseSolveWitness` for dense linear
systems over $\mathrm{GF}[2]$ (`Cslib.Complexity.XORSAT.Dense`) via decision-to-search
self-reduction on `Dense.decide`.

At each column step, the algorithm substitutes `false` for the leading variable and queries
`Dense.decide` on the residual system; if satisfiable it commits `false`, otherwise it substitutes
and commits `true`. Repeating once per column produces a satisfying assignment of the declared
width whenever the input system is well-formed and satisfiable.

## Main definitions

* `CslibFrontier.Complexity.XORSAT.Dense.fixFirstVar`: substitute a constant bit for the leading
  variable column of a dense linear system.
* `CslibFrontier.Complexity.XORSAT.Dense.denseSolveWitness`: polynomial-time witness finder
  returning a satisfying bit-list for any well-formed satisfiable dense linear system over
  $\mathrm{GF}[2]$.

## Main results

* `CslibFrontier.Complexity.XORSAT.Dense.denseSolveWitness_correct`: soundness and completeness
  of `denseSolveWitness`.
* `CslibFrontier.Complexity.XORSAT.Dense.computableInPolyTime_denseSolveWitness`: native
  multi-tape Turing machine polynomial-time computability certificate for `denseSolveWitness`.
-/

public section

namespace CslibFrontier.Complexity.XORSAT.Dense

open Cslib.Complexity Cslib.Complexity.XORSAT Cslib.BitString
  Turing.MultiTapeTM ComputableInPolyTime

/-- Substitute the first variable of a dense GF(2) linear system by `b : Bool`. -/
@[expose] def fixFirstVar (b : Bool) (F : Dense.System) : Dense.System :=
  F.map fun r => ⟨r.coeffs.tail, if r.coeffs.headD false && b then !r.rhs else r.rhs⟩

/-- State of the GF(2) witness-finding self-reduction. -/
@[ext] structure WitnessState where
  /-- Remaining number of columns. -/
  rem : ℕ
  /-- Residual dense linear system. -/
  rows : Dense.System
  /-- Prefix of chosen solution bits (stored in reverse order for O(1) cons). -/
  revSol : List Bool
  deriving DecidableEq

/-- Framed encoding of `WitnessState`. -/
enc_structure encWitnessState : WitnessState where
  rem : encUnary, rows : Dense.encSystem, revSol : encBits

/-- One self-reduction step: try setting the next variable to `false`; if still satisfiable,
commit `false`, otherwise commit `true`. -/
@[expose] def witnessStep (s : WitnessState) : WitnessState :=
  let nextRem := s.rem - 1
  let rowsF := fixFirstVar false s.rows
  if Dense.decide ⟨nextRem, rowsF⟩ then
    ⟨nextRem, rowsF, false :: s.revSol⟩
  else
    ⟨nextRem, fixFirstVar true s.rows, true :: s.revSol⟩

/-- Polynomial-time witness finder for `XORSAT.Dense`: returns a bit-list of length `q.width`
satisfying `q.rows` whenever `q` is well-formed and satisfiable. -/
@[expose] def denseSolveWitness (q : Dense.Input) : List Bool :=
  (witnessStep^[q.width] ⟨q.width, q.rows, []⟩).revSol.reverse

private theorem fixFirstVar_width {n : ℕ} {F : Dense.System} (hF : Dense.Width (n + 1) F)
    (b : Bool) : Dense.Width n (fixFirstVar b F) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  simp [hF r hr]

private theorem fixFirstVar_holds_iff (b : Bool) (F : Dense.System) (a : List Bool) :
    Dense.Holds (fixFirstVar b F) a ↔ Dense.Holds F (b :: a) := by
  simp only [Dense.Holds, fixFirstVar, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun r _ => ?_
  have hdot :
      Dense.dot r.coeffs (b :: a) = r.coeffs.headD false * b + Dense.dot r.coeffs.tail a := by
    cases r.coeffs <;> rfl
  rw [hdot]
  cases r.coeffs.headD false <;> cases b <;> cases r.rhs <;> cases Dense.dot r.coeffs.tail a <;>
    decide

private theorem fixFirstVar_sat_iff {n : ℕ} {F : Dense.System} :
    Dense.Satisfiable (n + 1) F ↔
      Dense.Satisfiable n (fixFirstVar false F) ∨ Dense.Satisfiable n (fixFirstVar true F) := by
  constructor
  · rintro ⟨a, ha, hholds⟩
    cases a with
    | nil => simp at ha
    | cons b as =>
      cases b
      · left; exact ⟨as, by simpa using ha, (fixFirstVar_holds_iff false F as).mpr hholds⟩
      · right; exact ⟨as, by simpa using ha, (fixFirstVar_holds_iff true F as).mpr hholds⟩
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨false :: a, by simp [ha], (fixFirstVar_holds_iff false F a).mp h⟩
    · exact ⟨true :: a, by simp [ha], (fixFirstVar_holds_iff true F a).mp h⟩

/-- Correctness of `denseSolveWitness`: on any well-formed satisfiable dense system `q`,
`denseSolveWitness q` has length `q.width` and satisfies every row. -/
theorem denseSolveWitness_correct {q : Dense.Input}
    (hw : Dense.Width q.width q.rows) (hsat : Dense.Satisfiable q.width q.rows) :
    (denseSolveWitness q).length = q.width ∧ Dense.Holds q.rows (denseSolveWitness q) := by
  have hrec : ∀ (n : ℕ) (rows : Dense.System) (acc : List Bool),
      Dense.Width n rows → Dense.Satisfiable n rows →
      let out := (witnessStep^[n] ⟨n, rows, acc⟩).revSol.reverse
      out.length = acc.length + n ∧
      ∃ sol : List Bool, out = acc.reverse ++ sol ∧ sol.length = n ∧ Dense.Holds rows sol := by
    intro n
    induction n with
    | zero =>
      intro rows acc _ ⟨a, ha0, hholds⟩
      have ha_nil : a = [] := List.eq_nil_of_length_eq_zero ha0
      subst ha_nil
      simp only [Function.iterate_zero_apply, List.length_reverse, add_zero]
      exact ⟨trivial, [], by simp, rfl, hholds⟩
    | succ k ih =>
      intro rows acc hwk hsatk
      rw [Function.iterate_succ_apply]
      dsimp only [witnessStep]
      simp only [Nat.add_sub_cancel]
      split_ifs with hdec
      · have hsatF : Dense.Satisfiable k (fixFirstVar false rows) :=
          ((Dense.decide_eq_true_iff _).mp hdec).2
        obtain ⟨hlen, sol, hsol_eq, hsol_len, hsol_holds⟩ :=
          ih (fixFirstVar false rows) (false :: acc) (fixFirstVar_width hwk false) hsatF
        refine ⟨by simp only [List.length_cons, List.length_reverse] at hlen ⊢; omega, false :: sol,
          ?_, by simp [hsol_len], (fixFirstVar_holds_iff false rows sol).mp hsol_holds⟩
        simpa [List.reverse_cons, List.append_assoc] using hsol_eq
      · have hsatT : Dense.Satisfiable k (fixFirstVar true rows) := by
          rcases fixFirstVar_sat_iff.mp hsatk with hF | hT
          · exfalso
            have := (Dense.decide_eq_true_iff ⟨k, fixFirstVar false rows⟩).mpr
              ⟨fixFirstVar_width hwk false, hF⟩
            exact hdec this
          · exact hT
        obtain ⟨hlen, sol, hsol_eq, hsol_len, hsol_holds⟩ :=
          ih (fixFirstVar true rows) (true :: acc) (fixFirstVar_width hwk true) hsatT
        refine ⟨by simp only [List.length_cons, List.length_reverse] at hlen ⊢; omega, true :: sol,
          ?_, by simp [hsol_len], (fixFirstVar_holds_iff true rows sol).mp hsol_holds⟩
        simpa [List.reverse_cons, List.append_assoc] using hsol_eq
  obtain ⟨_, sol, hsol_eq, hsol_len, hsol_holds⟩ := hrec q.width q.rows [] hw hsat
  simp only [List.reverse_nil, List.nil_append] at hsol_eq
  change (denseSolveWitness q) = sol at hsol_eq
  rw [hsol_eq]
  exact ⟨hsol_len, hsol_holds⟩

private theorem length_encSystem_fixFirstVar_le (b : Bool) (F : Dense.System) :
    (Dense.encSystem (fixFirstVar b F)).length ≤ (Dense.encSystem F).length := by
  induction F with
  | nil => rfl
  | cons r rs ih =>
    have htail : r.coeffs.tail.length ≤ r.coeffs.length := by simp
    enc_len [fixFirstVar, Dense.encSystem, List.map_cons, Dense.encRow_apply,
      List.length_singleton] at *

/-- `denseSolveWitness` runs in polynomial time. -/
theorem computableInPolyTime_denseSolveWitness :
    ComputableInPolyTime denseSolveWitness Dense.encInput encBits := by
  have hfix : ComputableInPolyTime (fun p : Bool × Dense.System => fixFirstVar p.1 p.2)
      (encPair encBool Dense.encSystem) Dense.encSystem := by
    unfold fixFirstVar
    let encIn := encPair encBool Dense.encSystem
    refine mapWithInput (snd encBool Dense.encSystem) ?_
    have hcoeff := Dense.encRow_coeffs_polyTime (snd encIn Dense.encRow)
    have hrhs := Dense.encRow_rhs_polyTime (snd encIn Dense.encRow)
    have hb := (fst encBool Dense.encSystem).comp (fst encIn Dense.encRow)
    have hhead : ComputableInPolyTime
        (fun q : (Bool × Dense.System) × Dense.Row => q.2.coeffs.headD false) _ encBool :=
      (headD false).comp hcoeff
    have htail : ComputableInPolyTime
        (fun q : (Bool × Dense.System) × Dense.Row => q.2.coeffs.tail) _ encBits :=
      (tail (encA := encBool)).comp hcoeff
    have hnewRhs := ComputableInPolyTime.ite (hhead.bool_and' hb)
      ((ComputableInPolyTime.of_finite (!·)).comp hrhs) hrhs
    exact Dense.encRow_mk_polyTime htail hnewRhs
  have hstep : ComputableInPolyTime witnessStep encWitnessState encWitnessState := by
    have hrem := encWitnessState_rem_polyTime id'
    have hrows := encWitnessState_rows_polyTime id'
    have hrev := encWitnessState_revSol_polyTime id'
    have hnext := unary_sub' hrem (const 1)
    have hrowsF := hfix.comp ((const false).prod hrows)
    have hrowsT := hfix.comp ((const true).prod hrows)
    have hdec := Dense.computableInPolyTime_decide.comp (Dense.encInput_mk_polyTime hnext hrowsF)
    have hconsF : ComputableInPolyTime (fun s : WitnessState => false :: s.revSol)
        encWitnessState encBits := bitsAppend (const [false]) hrev
    have hconsT : ComputableInPolyTime (fun s : WitnessState => true :: s.revSol)
        encWitnessState encBits := bitsAppend (const [true]) hrev
    exact ite hdec (encWitnessState_mk_polyTime hnext hrowsF hconsF)
      (encWitnessState_mk_polyTime hnext hrowsT hconsT)
  have hinit : ComputableInPolyTime (fun q : Dense.Input => (⟨q.width, q.rows, []⟩ : WitnessState))
      Dense.encInput encWitnessState :=
    encWitnessState_mk_polyTime (Dense.encInput_width_polyTime id')
      (Dense.encInput_rows_polyTime id') (const [])
  have hiter : ComputableInPolyTime
      (fun q : Dense.Input => witnessStep^[q.width] ⟨q.width, q.rows, []⟩)
      Dense.encInput encWitnessState := by
    refine iterate (Dense.encInput_width_polyTime id') hinit hstep
      (bound := fun q => 4 * (Dense.encInput q).length + 32)
      (((PolyBounded.const 4).mul .self).add (.const 32)) ?_
    intro q i hi
    have hstep_inv : ∀ k, (witnessStep^[k] ⟨q.width, q.rows, []⟩).rem ≤ q.width ∧
        (Dense.encSystem (witnessStep^[k] ⟨q.width, q.rows, []⟩).rows).length ≤
          (Dense.encSystem q.rows).length ∧
        (witnessStep^[k] ⟨q.width, q.rows, []⟩).revSol.length = k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [witnessStep]
        split_ifs
        · refine ⟨by dsimp only; omega, (length_encSystem_fixFirstVar_le false _).trans ih.2.1,
            by simp [ih.2.2]⟩
        · refine ⟨by dsimp only; omega, (length_encSystem_fixFirstVar_le true _).trans ih.2.1,
            by simp [ih.2.2]⟩
    obtain ⟨h1, h2, h3⟩ := hstep_inv i
    enc_len [Dense.encInput_apply, encWitnessState_apply] at *
  have hrev_bits : ComputableInPolyTime (List.reverse (α := Bool)) encBits encBits :=
    (bits_encList_polyTime encBool).2.comp
      ((listReverse encBool).comp (bits_encList_polyTime encBool).1)
  exact hrev_bits.comp (encWitnessState_revSol_polyTime hiter)

end CslibFrontier.Complexity.XORSAT.Dense
