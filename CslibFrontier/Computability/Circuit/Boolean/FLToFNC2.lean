module

public import CslibFrontier.Computability.Circuit.Boolean.LogSpaceToNC2

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Logspace-Uniform `FNC^2` Simulation of Deterministic Logspace Functions (`FL`)

This module proves `FL_subset_LogSpaceUniformFNC2`: every deterministic logspace function
`f : α → β` (`ComputableInLogSpace f encIn encOut`) is computed by a logspace-uniform `FNC^2`
circuit family (with framed output encoding).

The proof constructs two `NL` bit-extraction predicates (`hasBit` and `valBit`) on inputs
`frame (encIn a) ++ 1 ^ j`, instantiates their `nlCircuitSpec` circuits in parallel
for all output positions `j < Q n`, and remaps their input wires to the framed host input.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Turing.MultiTapeNTM.ConfigurationGraph

section FLToFNC2

/-- Remap a wire `w` of a subcircuit reading `frame (encIn a) ++ 1 ^ j` (length `2 * n + 1 + j`)
into a host circuit with `n` input wires, gate `0` = `const false` (wire `n`),
gate `1` = `const true` (wire `n + 1`), and subcircuit gates starting at `gateOff`. -/
private def frameSubWire (n m gateOff w : ℕ) : ℕ :=
  if w < m then
    if w < 2 * n then
      if w % 2 = 0 then n + 1 else w / 2
    else if w = 2 * n then n
    else n + 1
  else
    n + gateOff + (w - m)

private theorem frameSubWire_lt {n m gateOff g w : ℕ} (hgo : 2 ≤ gateOff) (hw : w < m + g) :
    frameSubWire n m gateOff w < n + (gateOff + g) := by
  unfold frameSubWire
  split_ifs <;> omega

private theorem budget_frameSubWire {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf gof wf : α → ℕ}
    (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs)
    (hgo : ComputableInSpace gof encIn encNat Bs)
    (hw : ComputableInSpace wf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ frameSubWire (nf x) (mf x) (gof x) (wf x)) encIn encNat Bs := by
  have h2n := budget_natMul (budget_const 2) hn
  have hmod2 := budget_natMod hw (budget_const 2)
  exact (budget_ite (budget_natLt hw hm)
    (budget_ite (budget_natLt hw h2n)
      (budget_ite (budget_natIsZero hmod2) (budget_natAdd hn (budget_const 1))
        (budget_natDiv hw (budget_const 2)))
      (budget_ite (budget_natEq hw h2n) hn (budget_natAdd hn (budget_const 1))))
    (budget_natAdd (budget_natAdd hn hgo) (budget_natSub hw hm))).of_enc_eq fun x ↦ by
      simp [frameSubWire]

/-- Remap a single De Morgan gate `(op, ws)` along `frameSubWire n m gateOff`. -/
private def remapGate (n m gateOff : ℕ) (g : Boolean.Op × List ℕ) : Boolean.Op × List ℕ :=
  (g.1, g.2.map (frameSubWire n m gateOff))

private theorem budget_remapGate {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf gof : α → ℕ} {gf : α → Boolean.Op × List ℕ}
    (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs)
    (hgo : ComputableInSpace gof encIn encNat Bs)
    (hg : ComputableInSpace gf encIn Boolean.encGate Bs)
    (hlen2 : ∀ x, (gf x).2.length ≤ 2) :
    ComputableInSpace (fun x ↦ remapGate (nf x) (mf x) (gof x) (gf x))
      encIn Boolean.encGate Bs := by
  have hop : ComputableInSpace (fun x ↦ (gf x).1) encIn Boolean.encOp Bs := hg.fst'
  have hws : ComputableInSpace (fun x ↦ (gf x).2) encIn (encList encNat) Bs := hg.snd'
  have hlen := budget_length hws
  have hw0 := budget_frameSubWire hn hm hgo (budget_getD hws (budget_const 0))
  have hw1 := budget_frameSubWire hn hm hgo (budget_getD hws (budget_const 1))
  have hnewWs :=
    budget_ite (budget_natIsZero hlen) (budget_const ([] : List ℕ))
      (budget_ite (budget_natEq hlen (budget_const 1))
        (budget_cons hw0 (budget_const []))
        (budget_cons hw0 (budget_cons hw1 (budget_const []))))
  refine (budget_prod hop hnewWs).of_enc_eq fun x ↦ ?_
  congr 1
  have h2 := hlen2 x
  rcases h : (gf x).2 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [remapGate, h]
  · simp [remapGate, h]
  · simp [remapGate, h]
  · simp [h] at h2

private theorem frame_cons (b : Bool) (bs : List Bool) :
    MultiTapeTM.frame (b :: bs) = true :: b :: MultiTapeTM.frame bs := rfl

/-- Correctness of wire remapping: evaluating a shifted subcircuit inside a host trace whose
first two gates (`n` and `n + 1`) hold `false` and `true` matches evaluating the subcircuit on
`frame (List.ofFn x) ++ List.replicate j true`. -/
private theorem eval_remapped_subcircuit (sub : UniformCircuitSpec) (n j gateOff : ℕ)
    (x : BitString n) (hostGates : List (Boolean.Op × List ℕ))
    (hhost_wf : Program.IsCodeFrom Boolean.signature n 0 hostGates)
    (hconst0 : hostGates[0]? = some (.const false, []))
    (hconst1 : hostGates[1]? = some (.const true, []))
    (hsub_gates : ∀ g < sub.numGates (2 * n + 1 + j),
      hostGates[gateOff + g]? = some (remapGate n (2 * n + 1 + j) gateOff
        (sub.gateAt (2 * n + 1 + j, g)))) :
    let m := 2 * n + 1 + j
    let inp : List Bool := frame (List.ofFn x) ++ List.replicate j true
    let subTr := evalCode Boolean.interpretation false inp (sub.gatesList m)
    let hostTr := evalCode Boolean.interpretation false (List.ofFn x) hostGates
    ∀ w < m + sub.numGates m,
      hostTr.getD (frameSubWire n m gateOff w) false = subTr.getD w false := by
  intro m inp subTr hostTr w
  have hinp_len : inp.length = m := by simp [inp, m, length_frame, List.length_ofFn]
  have hhost0 : hostTr.getD n false = false := by
    have h := getD_evalCode Boolean.interpretation false (List.ofFn x)
      (by simpa [List.length_ofFn] using hhost_wf) hconst0
    simpa [hostTr, List.length_ofFn, UniformCircuitSpec.boolInterp_const] using h
  have hhost1 : hostTr.getD (n + 1) false = true := by
    have h := getD_evalCode Boolean.interpretation false (List.ofFn x)
      (by simpa [List.length_ofFn] using hhost_wf) hconst1
    simpa [hostTr, List.length_ofFn, UniformCircuitSpec.boolInterp_const] using h
  have hframe_bit (k : ℕ) (hk : k < m) :
      hostTr.getD (frameSubWire n m gateOff k) false = inp.getD k false := by
    unfold frameSubWire
    simp only [hk, ↓reduceIte]
    have hfl : (frame (List.ofFn x)).length = 2 * n + 1 := by
      rw [length_frame, List.length_ofFn]
    by_cases h2n : k < 2 * n
    · simp only [h2n, ↓reduceIte]
      have hget_app : inp.getD k false = (MultiTapeTM.frame (List.ofFn x)).getD k false := by
        simp only [inp, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show k < (MultiTapeTM.frame (List.ofFn x)).length by omega)]
      rw [hget_app]
      have hdiv : k / 2 < n := by omega
      have hframe_get : ∀ (l : List Bool) (p : ℕ), p < 2 * l.length →
          (MultiTapeTM.frame l).getD p false =
            if p % 2 = 0 then true else l.getD (p / 2) false := by
        intro l
        induction l with
        | nil => intro p hp; simp at hp
        | cons b bs ih =>
          intro p hp
          rcases p with _ | _ | p
          · rw [frame_cons]; rfl
          · rw [frame_cons]; rfl
          · rw [frame_cons, List.getD_cons_succ, List.getD_cons_succ, ih p (by simp at hp; omega)]
            have hmod2 : (p + 1 + 1) % 2 = p % 2 := by omega
            have hdiv2 : (p + 1 + 1) / 2 = p / 2 + 1 := by omega
            rw [hmod2, hdiv2, List.getD_cons_succ]
      rw [hframe_get (List.ofFn x) k (by simpa [List.length_ofFn] using h2n)]
      by_cases heven : k % 2 = 0
      · simp only [heven, ↓reduceIte, hhost1]
      · simp only [heven, ↓reduceIte]
        rw [getD_evalCode_of_lt _ _ _ _ (by simp [List.length_ofFn, hdiv])]
    · simp only [h2n, ↓reduceIte]
      by_cases heq : k = 2 * n
      · simp only [heq, ↓reduceIte, hhost0]
        have hlast : ∀ l : List Bool,
            (MultiTapeTM.frame l).getD (2 * l.length) false = false := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih =>
            rw [frame_cons, List.length_cons,
              show 2 * (bs.length + 1) = (2 * bs.length + 1) + 1 by omega,
              List.getD_cons_succ, List.getD_cons_succ]
            exact ih
        have hget_app :
            inp.getD (2 * n) false = (MultiTapeTM.frame (List.ofFn x)).getD (2 * n) false := by
          simp only [inp, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show 2 * n < (MultiTapeTM.frame (List.ofFn x)).length by
              omega)]
        rw [hget_app]
        simpa [List.length_ofFn] using (hlast (List.ofFn x)).symm
      · simp only [heq, ↓reduceIte, hhost1]
        have hge : 2 * n + 1 ≤ k := by omega
        have hk_sub : k - (2 * n + 1) < j := by omega
        simp [inp, List.getD_eq_getElem?_getD, List.getElem?_append_right (hfl ▸ hge), hfl, hk_sub]
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hwm : w < m
    · rw [hframe_bit w hwm]
      dsimp only [subTr]
      rw [getD_evalCode_of_lt _ _ _ _ (by rw [hinp_len]; exact hwm)]
    · set g := w - m
      have hg : g < sub.numGates m := by omega
      have hw_eq : w = m + g := by omega
      have hfw : frameSubWire n m gateOff w = n + (gateOff + g) := by
        simp only [frameSubWire, hwm, ↓reduceIte, g]; omega
      rw [hfw]
      have hhost_g := getD_evalCode Boolean.interpretation false (List.ofFn x)
        (by simpa [List.length_ofFn] using hhost_wf) (hsub_gates g hg)
      have hsub_get : (sub.gatesList m)[g]? = some (sub.gateAt (m, g)) :=
        sub.getElem?_gatesList m hg
      have hsub_g := getD_evalCode Boolean.interpretation false inp
        (by rw [hinp_len]; exact sub.isCodeFrom_gatesList m) hsub_get
      simp only [List.length_ofFn] at hhost_g
      rw [hinp_len, ← hw_eq] at hsub_g
      dsimp only [hostTr, subTr]
      rw [hhost_g, hsub_g]
      simp only [remapGate]
      congr 1
      funext a
      have hwf := sub.gate_wf m g hg
      have ha_lt : a.val < (sub.gateAt (m, g)).2.length := hwf.1.symm ▸ a.isLt
      rw [List.getElem?_map, List.getElem?_eq_getElem ha_lt, Option.map_some, Option.elim_some,
        Option.elim_some]
      have hw_mem : (sub.gateAt (m, g)).2[a.val] ∈ (sub.gateAt (m, g)).2 := List.getElem_mem ha_lt
      have hw_lt : (sub.gateAt (m, g)).2[a.val] < m + g := hwf.2 _ hw_mem
      exact ih _ (by omega) (by omega)

private theorem frame_getElem?_even (l : List Bool) (i : ℕ) :
    (MultiTapeTM.frame l)[2 * i]? =
      if i < l.length then some true else if i = l.length then some false else none := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [MultiTapeTM.frame]
  | cons b bs ih =>
    cases i with
    | zero => rw [frame_cons]; simp
    | succ i =>
      rw [frame_cons, show 2 * (i + 1) = (2 * i + 1) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ, ih i]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

private theorem frame_getElem?_odd (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (MultiTapeTM.frame l)[2 * i + 1]? = some (l[i]'hi) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rw [frame_cons]; rfl
    | succ i =>
      rw [frame_cons, show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ, ih i (by simpa using hi)]
      rfl

/-- Extracting either `decide (j < w.length)` (`wantVal = false`) or `w.getD j false`
(`wantVal = true`) from `(w, j)` encoded via `encPair encBits encUnary` in deterministic
logspace. -/
private theorem computableInLogSpace_bitsBit (wantVal : Bool) :
    ComputableInLogSpace
      (fun p : List Bool × ℕ ↦
        if wantVal then p.1.getD p.2 false else decide (p.2 < p.1.length))
      (encPair encBits encUnary) encBool := by
  let σ := (Bool × Bool) × (ℕ × ℕ)
  let encS : σ ↪ List Bool := encPair (encPair encBool encBool) (encPair encNat encNat)
  let M : QueryMachine σ :=
    { init := ((false, false), (0, 0))
      query := fun s ↦
        if !s.1.1 then
          if !s.1.2 then 2 * s.2.1 else 2 * s.2.1 + 1 + s.2.2
        else 2 * s.2.2 + 1
      next := fun p ↦
        if !p.1.1.1 then
          if !p.1.1.2 then
            if p.2.getD false then ((false, false), (p.1.2.1 + 1, 0))
            else ((false, true), (p.1.2.1, 0))
          else
            if p.2.isSome then ((false, true), (p.1.2.1, p.1.2.2 + 1))
            else ((true, false), (p.1.2.1, p.1.2.2))
        else ((true, true), (p.1.2.1, p.1.2.2))
      emit := fun p ↦
        if p.1.1.1 && !p.1.1.2 then
          if (if wantVal then decide (p.1.2.2 < p.1.2.1) && p.2.getD false
              else decide (p.1.2.2 < p.1.2.1))
          then [true] else [false]
        else []
      halted := fun s ↦ s.1.1 && s.1.2
      finish := fun _ ↦ [] }
  have hS_ph : ComputableInSpace (fun s : σ ↦ s.1) encS (encPair encBool encBool)
      fun s ↦ (encS s).length := ComputableInSpace.fst _ _
  have hS_p0 : ComputableInSpace (fun s : σ ↦ s.1.1) encS encBool
      fun s ↦ (encS s).length := hS_ph.fst'
  have hS_p1 : ComputableInSpace (fun s : σ ↦ s.1.2) encS encBool
      fun s ↦ (encS s).length := hS_ph.snd'
  have hS_cnt : ComputableInSpace (fun s : σ ↦ s.2) encS (encPair encNat encNat)
      fun s ↦ (encS s).length := ComputableInSpace.snd _ _
  have hS_lenW : ComputableInSpace (fun s : σ ↦ s.2.1) encS encNat
      fun s ↦ (encS s).length := hS_cnt.fst'
  have hS_j : ComputableInSpace (fun s : σ ↦ s.2.2) encS encNat
      fun s ↦ (encS s).length := hS_cnt.snd'
  have hquery : ComputableInSpace M.query encS encNat fun s ↦ (encS s).length :=
    budget_ite (budget_boolNot hS_p0)
      (budget_ite (budget_boolNot hS_p1)
        (budget_natMul (budget_const 2) hS_lenW)
        (budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hS_lenW) (budget_const 1))
          hS_j))
      (budget_natAdd (budget_natMul (budget_const 2) hS_j) (budget_const 1))
  have hhalted : ComputableInSpace M.halted encS encBool fun s ↦ (encS s).length :=
    budget_boolAnd' hS_p0 hS_p1
  have hfinish : ComputableInSpace M.finish encS encBits fun s ↦ (encS s).length :=
    budget_const []
  let encR := QueryMachine.encStateRead encS
  have hR_s : ComputableInSpace (fun p : σ × Option Bool ↦ p.1) encR encS
      fun p ↦ (encR p).length := ComputableInSpace.fst _ _
  have hR_b : ComputableInSpace (fun p : σ × Option Bool ↦ p.2) encR (encOption encBool)
      fun p ↦ (encR p).length := ComputableInSpace.snd _ _
  have hR_p0 : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.1.1) encR encBool
      fun p ↦ (encR p).length := hR_s.fst'.fst'
  have hR_p1 : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.1.2) encR encBool
      fun p ↦ (encR p).length := hR_s.fst'.snd'
  have hR_lenW : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.2.1) encR encNat
      fun p ↦ (encR p).length := hR_s.snd'.fst'
  have hR_j : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.2.2) encR encNat
      fun p ↦ (encR p).length := hR_s.snd'.snd'
  have hnext : ComputableInSpace M.next encR encS fun p ↦ (encR p).length :=
    budget_ite (budget_boolNot hR_p0)
      (budget_ite (budget_boolNot hR_p1)
        (budget_ite (budget_optionGetD false hR_b)
          (budget_prod (budget_const (false, false))
            (budget_prod (budget_natSucc hR_lenW) (budget_const 0)))
          (budget_prod (budget_const (false, true))
            (budget_prod hR_lenW (budget_const 0))))
        (budget_ite (budget_optionIsSome hR_b)
          (budget_prod (budget_const (false, true))
            (budget_prod hR_lenW (budget_natSucc hR_j)))
          (budget_prod (budget_const (true, false))
            (budget_prod hR_lenW hR_j))))
      (budget_prod (budget_const (true, true)) (budget_prod hR_lenW hR_j))
  have hlt_j : ComputableInSpace (fun p : σ × Option Bool ↦ decide (p.1.2.2 < p.1.2.1))
      encR encBool fun p ↦ (encR p).length := budget_natLt hR_j hR_lenW
  have hbit_cond : ComputableInSpace
      (fun p : σ × Option Bool ↦
        if wantVal then decide (p.1.2.2 < p.1.2.1) && p.2.getD false
        else decide (p.1.2.2 < p.1.2.1))
      encR encBool fun p ↦ (encR p).length := by
    cases wantVal
    · exact hlt_j
    · exact budget_boolAnd' hlt_j (budget_optionGetD false hR_b)
  have hemit : ComputableInSpace M.emit encR encBits fun p ↦ (encR p).length :=
    budget_ite (budget_boolAnd' hR_p0 (budget_boolNot hR_p1))
      (budget_ite hbit_cond (budget_const [true]) (budget_const [false]))
      (budget_const [])
  -- Exact trace on `inp = MultiTapeTM.frame w ++ List.replicate j true`.
  have hinp_eq (p : List Bool × ℕ) :
      encPair encBits encUnary p = MultiTapeTM.frame p.1 ++ List.replicate p.2 true := rfl
  have hrun0 (p : List Bool × ℕ) :
      ∀ t ≤ p.1.length, M.run (encPair encBits encUnary p) t = ((false, false), (t, 0)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [QueryMachine.run, Function.iterate_succ_apply']
      change M.step _ (M.run _ t) = _
      rw [ih (by omega)]
      have hread : (encPair encBits encUnary p)[2 * t]? = some true := by
        rw [hinp_eq, List.getElem?_append_left (by rw [length_frame]; omega), frame_getElem?_even]
        simp only [show t < p.1.length by omega, ↓reduceIte]
      simp only [QueryMachine.step, QueryMachine.read, M, hread, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Option.getD_some]
  have hrun1 (p : List Bool × ℕ) :
      ∀ k ≤ p.2, M.run (encPair encBits encUnary p) (p.1.length + 1 + k) =
        ((false, true), (p.1.length, k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, QueryMachine.run, Function.iterate_succ_apply']
      change M.step _ (M.run _ p.1.length) = _
      rw [hrun0 p p.1.length le_rfl]
      have hread : (encPair encBits encUnary p)[2 * p.1.length]? = some false := by
        rw [hinp_eq, List.getElem?_append_left (by rw [length_frame]; omega), frame_getElem?_even]
        simp only [lt_irrefl, ↓reduceIte]
      simp only [QueryMachine.step, QueryMachine.read, M, hread, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Option.getD_some]
    | succ k ih =>
      intro hk
      rw [show p.1.length + 1 + (k + 1) = (p.1.length + 1 + k) + 1 by omega,
        QueryMachine.run, Function.iterate_succ_apply']
      change M.step _ (M.run _ (p.1.length + 1 + k)) = _
      rw [ih (by omega)]
      have hread : (encPair encBits encUnary p)[2 * p.1.length + 1 + k]? = some true := by
        rw [hinp_eq, List.getElem?_append_right (by rw [length_frame]; omega), length_frame,
          Nat.add_sub_cancel_left, List.getElem?_replicate]
        simp only [show k < p.2 by omega, ↓reduceIte]
      simp only [QueryMachine.step, QueryMachine.read, M, hread, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true, Option.isSome_some]
  have hrun2 (p : List Bool × ℕ) :
      M.run (encPair encBits encUnary p) (p.1.length + p.2 + 2) =
        ((true, false), (p.1.length, p.2)) := by
    rw [show p.1.length + p.2 + 2 = (p.1.length + 1 + p.2) + 1 by omega,
      QueryMachine.run, Function.iterate_succ_apply']
    change M.step _ (M.run _ (p.1.length + 1 + p.2)) = _
    rw [hrun1 p p.2 le_rfl]
    have hread : (encPair encBits encUnary p)[2 * p.1.length + 1 + p.2]? = none := by
      rw [hinp_eq, List.getElem?_append_right (by rw [length_frame]; omega), length_frame,
        Nat.add_sub_cancel_left, List.getElem?_replicate]
      simp only [lt_irrefl, ↓reduceIte]
    simp only [QueryMachine.step, QueryMachine.read, M, hread, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Bool.not_true, Option.isSome_none]
  let time (p : List Bool × ℕ) : ℕ := p.1.length + p.2 + 3
  have hrun3 (p : List Bool × ℕ) :
      M.run (encPair encBits encUnary p) (time p) = ((true, true), (p.1.length, p.2)) := by
    dsimp only [time]
    rw [show p.1.length + p.2 + 3 = (p.1.length + p.2 + 2) + 1 by omega,
      QueryMachine.run, Function.iterate_succ_apply']
    change M.step _ (M.run _ (p.1.length + p.2 + 2)) = _
    rw [hrun2 p]
    simp [QueryMachine.step, M]
  have hhalt (p : List Bool × ℕ) :
      M.halted (M.run (encPair encBits encUnary p) (time p)) = true := by
    rw [hrun3 p]; rfl
  have hpre (p : List Bool × ℕ) :
      ∀ t < time p, M.halted (M.run (encPair encBits encUnary p) t) = false := by
    intro t ht
    dsimp only [time] at ht
    rcases le_or_gt t p.1.length with h0 | hgt0
    · rw [hrun0 p t h0]; rfl
    · rcases le_or_gt t (p.1.length + 1 + p.2) with h1 | hgt1
      · have hk : t - (p.1.length + 1) ≤ p.2 := by omega
        have hteq : t = p.1.length + 1 + (t - (p.1.length + 1)) := by omega
        rw [hteq, hrun1 p (t - (p.1.length + 1)) hk]; rfl
      · have hteq : t = p.1.length + p.2 + 2 := by omega
        rw [hteq, hrun2 p]; rfl
  have hout (p : List Bool × ℕ) :
      encBool (if wantVal then p.1.getD p.2 false else decide (p.2 < p.1.length)) =
        M.output (encPair encBits encUnary p) (time p) := by
    rw [M.output_eq_of_not_halted (encPair encBits encUnary p) (hpre p)]
    have hfin : M.finish (M.run (encPair encBits encUnary p) (time p)) = [] := rfl
    rw [hfin, List.append_nil]
    have hsplit : List.range (time p) =
        List.range (p.1.length + p.2 + 2) ++ [p.1.length + p.2 + 2] := by
      dsimp only [time]; exact List.range_succ
    rw [hsplit, List.map_append, List.flatten_append]
    have hpref_nil :
        ((List.range (p.1.length + p.2 + 2)).map fun i ↦
          M.emit (M.run (encPair encBits encUnary p) i,
            M.read (encPair encBits encUnary p) (M.run (encPair encBits encUnary p) i))).flatten =
          [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht_lt : t < p.1.length + p.2 + 2 := List.mem_range.mp ht
      rcases le_or_gt t p.1.length with h0 | hgt0
      · rw [hrun0 p t h0]; rfl
      · have hk : t - (p.1.length + 1) ≤ p.2 := by omega
        have hteq : t = p.1.length + 1 + (t - (p.1.length + 1)) := by omega
        rw [hteq, hrun1 p (t - (p.1.length + 1)) hk]; rfl
    rw [hpref_nil, List.nil_append, List.map_singleton, List.flatten_singleton, hrun2 p]
    simp only [M, QueryMachine.read, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    cases wantVal
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h : decide (p.2 < p.1.length) <;> rfl
    · simp only [↓reduceIte]
      by_cases hlt : p.2 < p.1.length
      · have hread : (encPair encBits encUnary p)[2 * p.2 + 1]? = some (p.1[p.2]'hlt) := by
          rw [hinp_eq, List.getElem?_append_left (by rw [length_frame]; omega),
            frame_getElem?_odd p.1 p.2 hlt]
        rw [hread]
        simp only [hlt, decide_true, Bool.true_and, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        cases p.1[p.2]'hlt <;> rfl
      · simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
          Option.getD_none]
        rfl
  have hsize : ∃ C, ∀ p, ∀ t ≤ time p,
      (encS (M.run (encPair encBits encUnary p) t)).length ≤
        C * (Nat.log2 (encPair encBits encUnary p).length + 1) := by
    refine ⟨16, fun p t ht ↦ ?_⟩
    have hlen_inp : (encPair encBits encUnary p).length = 2 * p.1.length + 1 + p.2 := by
      rw [hinp_eq, List.length_append, length_frame, List.length_replicate]
    have hcnt_le :
        (M.run (encPair encBits encUnary p) t).2.1 ≤ (encPair encBits encUnary p).length ∧
        (M.run (encPair encBits encUnary p) t).2.2 ≤ (encPair encBits encUnary p).length := by
      dsimp only [time] at ht
      rcases le_or_gt t p.1.length with h0 | hgt0
      · rw [hrun0 p t h0]; dsimp only; exact ⟨by omega, by omega⟩
      · rcases le_or_gt t (p.1.length + 1 + p.2) with h1 | hgt1
        · have hk : t - (p.1.length + 1) ≤ p.2 := by omega
          have hteq : t = p.1.length + 1 + (t - (p.1.length + 1)) := by omega
          rw [hteq, hrun1 p (t - (p.1.length + 1)) hk]; dsimp only
          exact ⟨by omega, by omega⟩
        · rcases eq_or_lt_of_le (show p.1.length + p.2 + 2 ≤ t by omega) with rfl | hgt2
          · rw [hrun2 p]; dsimp only; exact ⟨by omega, by omega⟩
          · have hteq : t = time p := by dsimp only [time]; omega
            rw [hteq, hrun3 p]; dsimp only; exact ⟨by omega, by omega⟩
    have hlen_nat : ∀ {m N : ℕ}, m ≤ N → (encNat m).length ≤ Nat.log2 N + 1 := by
      intro m N hm
      rw [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr ?_
      have hlt : N < 2 ^ (Nat.log2 N + 1) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · exact (Nat.log2_lt hN.ne').mp (Nat.lt_succ_self _)
      omega
    have hl1 := hlen_nat hcnt_le.1
    have hl2 := hlen_nat hcnt_le.2
    have hpair : (encS (M.run (encPair encBits encUnary p) t)).length =
        2 * (2 * (encBool (M.run (encPair encBits encUnary p) t).1.1).length + 1 +
          (encBool (M.run (encPair encBits encUnary p) t).1.2).length) + 1 +
          (2 * (encNat (M.run (encPair encBits encUnary p) t).2.1).length + 1 +
            (encNat (M.run (encPair encBits encUnary p) t).2.2).length) := by
      change (MultiTapeTM.frame (MultiTapeTM.frame (encBool _) ++ encBool _) ++
        (MultiTapeTM.frame (encNat _) ++ encNat _)).length = _
      simp only [List.length_append, length_frame]
    have hlb1 : (encBool (M.run (encPair encBits encUnary p) t).1.1).length = 1 := rfl
    have hlb2 : (encBool (M.run (encPair encBits encUnary p) t).1.2).length = 1 := rfl
    rw [hpair, hlb1, hlb2]
    omega
  exact M.computableInLogSpace hquery hnext hemit hhalted hfinish time hhalt hpre hout hsize

/-- Evaluating `nlCircuitSpec ntm c` on an encoded input `y` recovers the Boolean predicate
decided by `ntm`. -/
private theorem nlCircuitSpec_eval_eq_bool {k : ℕ} {St : Type} [Fintype St]
    (ntm : MultiTapeNTM k Bool St) (c : ℕ) {γ : Type} {enc : γ ↪ List Bool}
    {b : γ → Bool}
    (hdec : ntm.DecidesInSpace enc {q | b q = true}
      fun a ↦ c * (Nat.log2 (enc a).length + 1))
    (q : γ) (m : ℕ) (hm : (enc q).length = m)
    (y : BitString m) (hy : List.ofFn y = enc q) :
    ((nlCircuitSpec ntm c).circuit m).eval Boolean.interpretation y
      ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩ = b q := by
  subst hm
  have hiff := nlCircuitSpec_eval_iff ntm c (enc q).length y
  rw [hy] at hiff
  have hruns : ntm.RunsInSpace (enc q) (c * (Nat.log2 (enc q).length + 1)) := (hdec.1 q).1
  have hacc : ntm.Accepts (enc q) ↔ b q = true := (hdec.1 q).2.symm
  have hgraph := accepts_iff_reachable_bad_of_runsInSpace (ntm := ntm) (w := enc q) c hruns
  have hfinal :
      ((nlCircuitSpec ntm c).circuit (enc q).length).eval Boolean.interpretation y
        ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩ = true ↔ b q = true := by
    rw [hiff, ← hacc, hgraph]
    constructor
    · rintro ⟨u, -, hreach, hbad⟩; exact ⟨u, hreach, hbad⟩
    · rintro ⟨u, hreach, hbad⟩
      refine ⟨u, ?_, hreach, hbad⟩
      rw [vertexBound_eq_pow]
      exact reachable_lt_pow_of_runsInSpace c hruns hreach
  exact Bool.eq_iff_iff.mpr hfinal

/-- **`FL ⊆ LogSpaceUniformFNC 2`**: every function computable in deterministic logspace is
computed by a logspace-uniform `FNC^2` circuit family (with framed output). -/
theorem FL_subset_LogSpaceUniformFNC2 {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInLogSpace f encIn encOut) :
    LogSpaceUniformFNC 2 f encIn encOut := by
  -- Polynomial bound `Q n = (n + 2) ^ K'` on `(encOut (f a)).length`.
  obtain ⟨p, hp_poly, hp_le⟩ := hf.polyBounded_length
  obtain ⟨d₀, hd₀⟩ := hp_poly
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hd₀
  set M₀ := (Finset.range (N₀ + 1)).sup p
  set K' := d₀ + M₀ + 1
  let Q (n : ℕ) : ℕ := (n + 2) ^ K'
  have hQ_ge : ∀ a, (encOut (f a)).length ≤ Q (encIn a).length := fun a ↦ by
    refine (hp_le a).trans ?_
    set n := (encIn a).length
    by_cases hn : N₀ ≤ n
    · calc p n ≤ n ^ d₀ := hN₀ n hn
        _ ≤ (n + 2) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
        _ ≤ (n + 2) ^ K' := Nat.pow_le_pow_right (by omega) (by omega)
    · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      calc p n ≤ M₀ := Finset.le_sup (f := p) hmem
        _ ≤ 2 ^ M₀ := Nat.lt_two_pow_self.le
        _ ≤ (n + 2) ^ M₀ := Nat.pow_le_pow_left (by omega) M₀
        _ ≤ (n + 2) ^ K' := Nat.pow_le_pow_right (by omega) (by omega)
  -- Define `hasBit` and `valBit` in `ComputableInLogSpace`.
  have hpair : ComputableInLogSpace (fun q : α × ℕ ↦ (encOut (f q.1), q.2))
      (encPair encIn encUnary) (encPair encBits encUnary) :=
    ComputableInLogSpace.pair
      (hf.encoding_comp.comp (ComputableInLogSpace.fst encIn encUnary))
      (ComputableInLogSpace.snd encIn encUnary)
  let hasBit (q : α × ℕ) : Bool := decide (q.2 < (encOut (f q.1)).length)
  let valBit (q : α × ℕ) : Bool := (encOut (f q.1)).getD q.2 false
  have hhasBit : ComputableInLogSpace hasBit (encPair encIn encUnary) encBool :=
    (computableInLogSpace_bitsBit false).comp hpair
  have hvalBit : ComputableInLogSpace valBit (encPair encIn encUnary) encBool :=
    (computableInLogSpace_bitsBit true).comp hpair
  obtain ⟨kH, StH, hfinH, ntmH, cH, hdecH⟩ :=
    Cslib.Complexity.L_subset_NL (a := {q | hasBit q = true}) ⟨hasBit, hhasBit, fun _ ↦ Iff.rfl⟩
  obtain ⟨kV, StV, hfinV, ntmV, cV, hdecV⟩ :=
    Cslib.Complexity.L_subset_NL (a := {q | valBit q = true}) ⟨valBit, hvalBit, fun _ ↦ Iff.rfl⟩
  have : Fintype StH := Fintype.ofFinite StH
  have : Fintype StV := Fintype.ofFinite StV
  let FH := nlCircuitSpec ntmH cH
  let FV := nlCircuitSpec ntmV cV
  -- Block sizes at input length `n` (padded to `M n = 2 * n + 1 + Q n`).
  let M (n : ℕ) : ℕ := 2 * n + 1 + Q n
  let SH (n : ℕ) : ℕ := FH.numGates (M n)
  let SV (n : ℕ) : ℕ := FV.numGates (M n)
  let Sblk (n : ℕ) : ℕ := SH n + SV n
  have hSH_pos (n : ℕ) : 0 < SH n := nlCircuitSpec_numGates_pos ntmH cH (M n)
  have hSblk_pos (n : ℕ) : 0 < Sblk n := Nat.add_pos_left (hSH_pos n) _
  -- Combined uniform circuit specification `Fout`.
  let gateAtOut (p : ℕ × ℕ) : Boolean.Op × List ℕ :=
    let n := p.1
    let g := p.2
    if g = 0 then (.const false, [])
    else if g = 1 then (.const true, [])
    else
      let g' := g - 2
      let j := g' / Sblk n
      let off := g' % Sblk n
      let mj := 2 * n + 1 + j
      if off < SH n then
        if off < FH.numGates mj then
          remapGate n mj (2 + j * Sblk n) (FH.gateAt (mj, off))
        else (.const false, [])
      else
        let offV := off - SH n
        if offV < FV.numGates mj then
          remapGate n mj (2 + j * Sblk n + SH n) (FV.gateAt (mj, offV))
        else (.const false, [])
  let outputAtOut (p : ℕ × ℕ) : ℕ :=
    let n := p.1
    let idx := p.2
    if idx < 2 * Q n then
      let j := idx / 2
      let mj := 2 * n + 1 + j
      if idx % 2 = 0 then
        frameSubWire n mj (2 + j * Sblk n) (FH.outputAt (mj, 0))
      else
        frameSubWire n mj (2 + j * Sblk n + SH n) (FV.outputAt (mj, 0))
    else n
  -- Space helper for `Q`, `M`, `SH`, `SV`, `Sblk`.
  have haux {γ : Type} {encγ : γ ↪ List Bool} {Bs : γ → ℕ} {nf : γ → ℕ}
      (hn : ComputableInSpace nf encγ encNat Bs) :
      ComputableInSpace (fun x ↦ Q (nf x)) encγ encNat Bs ∧
      ComputableInSpace (fun x ↦ M (nf x)) encγ encNat Bs ∧
      ComputableInSpace (fun x ↦ SH (nf x)) encγ encNat Bs ∧
      ComputableInSpace (fun x ↦ SV (nf x)) encγ encNat Bs ∧
      ComputableInSpace (fun x ↦ Sblk (nf x)) encγ encNat Bs := by
    have hQ := budget_natPow (budget_natAdd hn (budget_const 2)) K'
    have hM := budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn) (budget_const 1)) hQ
    have hSH := budget_comp_linear FH.numGates_inSpace hM
    have hSV := budget_comp_linear FV.numGates_inSpace hM
    exact ⟨hQ, hM, hSH, hSV, budget_natAdd hSH hSV⟩
  -- Polynomial bound on `2 + Q n * Sblk n`.
  obtain ⟨eH, heH⟩ := FH.numGates_poly
  obtain ⟨eV, heV⟩ := FV.numGates_poly
  have hM_le (n : ℕ) : M n + 2 ≤ (n + 2) ^ (K' + 3) := by
    have h1 : 2 * n + 3 ≤ (n + 2) ^ 2 := by
      rw [sq]
      have : 2 * n + 3 ≤ (n + 2) * (n + 2) := by
        have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
        omega
      exact this
    have h2 : Q n ≤ (n + 2) ^ K' := le_rfl
    have h3 : (n + 2) ^ 2 ≤ (n + 2) ^ (K' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ K' ≤ (n + 2) ^ (K' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (n + 2) ^ (K' + 2) + (n + 2) ^ (K' + 2) ≤ (n + 2) ^ (K' + 3) := by
      calc (n + 2) ^ (K' + 2) + (n + 2) ^ (K' + 2)
          = 2 * (n + 2) ^ (K' + 2) := (two_mul _).symm
        _ ≤ (n + 2) * (n + 2) ^ (K' + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (K' + 3) := (pow_succ' _ _).symm
    dsimp only [M]
    omega
  have hnumGates_poly : ∃ d : ℕ, ∀ n, 2 + Q n * Sblk n ≤ (n + 2) ^ d := by
    set Emax := max eH eV
    refine ⟨K' + (K' + 3) * Emax + 3, fun n ↦ ?_⟩
    have hSH_le : SH n ≤ (n + 2) ^ ((K' + 3) * Emax) := by
      calc SH n ≤ (M n + 2) ^ eH := heH (M n)
        _ ≤ (M n + 2) ^ Emax := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        _ ≤ ((n + 2) ^ (K' + 3)) ^ Emax := Nat.pow_le_pow_left (hM_le n) Emax
        _ = (n + 2) ^ ((K' + 3) * Emax) := (pow_mul _ _ _).symm
    have hSV_le : SV n ≤ (n + 2) ^ ((K' + 3) * Emax) := by
      calc SV n ≤ (M n + 2) ^ eV := heV (M n)
        _ ≤ (M n + 2) ^ Emax := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        _ ≤ ((n + 2) ^ (K' + 3)) ^ Emax := Nat.pow_le_pow_left (hM_le n) Emax
        _ = (n + 2) ^ ((K' + 3) * Emax) := (pow_mul _ _ _).symm
    have hSblk_le : Sblk n ≤ 2 * (n + 2) ^ ((K' + 3) * Emax) := by
      dsimp only [Sblk]; omega
    have hprod : Q n * Sblk n ≤ 2 * (n + 2) ^ (K' + (K' + 3) * Emax) := by
      calc Q n * Sblk n ≤ (n + 2) ^ K' * (2 * (n + 2) ^ ((K' + 3) * Emax)) :=
            Nat.mul_le_mul_left _ hSblk_le
        _ = 2 * ((n + 2) ^ K' * (n + 2) ^ ((K' + 3) * Emax)) := mul_left_comm _ _ _
        _ = 2 * (n + 2) ^ (K' + (K' + 3) * Emax) := by rw [← pow_add]
    have h1 : 2 ≤ (n + 2) ^ (K' + (K' + 3) * Emax) := by
      calc 2 ≤ n + 2 := by omega
        _ = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 3 * (n + 2) ^ (K' + (K' + 3) * Emax) ≤ (n + 2) ^ (K' + (K' + 3) * Emax + 3) := by
      have h3le : 3 ≤ (n + 2) ^ 3 := by
        calc 3 ≤ 2 ^ 3 := by decide
          _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 3 * (n + 2) ^ (K' + (K' + 3) * Emax)
          ≤ (n + 2) ^ 3 * (n + 2) ^ (K' + (K' + 3) * Emax) := Nat.mul_le_mul_right _ h3le
        _ = (n + 2) ^ (K' + (K' + 3) * Emax) * (n + 2) ^ 3 := Nat.mul_comm _ _
        _ = (n + 2) ^ (K' + (K' + 3) * Emax + 3) := (pow_add _ _ _).symm
    omega
  -- Construct `Fout : UniformCircuitSpec`.
  let Fout : UniformCircuitSpec :=
    { numGates := fun n ↦ 2 + Q n * Sblk n
      gateAt := gateAtOut
      numOutputs := fun n ↦ 2 * Q n + 1
      outputAt := outputAtOut
      gate_wf := fun n g hg ↦ by
        dsimp only [gateAtOut]
        split_ifs with h0 h1 h2 h3 h4
        · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
        · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
        · set g' := g - 2
          set j := g' / Sblk n
          set off := g' % Sblk n
          set mj := 2 * n + 1 + j
          have hwf := FH.gate_wf mj off h3
          refine ⟨by simpa [remapGate] using hwf.1, fun w hw ↦ ?_⟩
          obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
          have hlt := frameSubWire_lt (n := n) (m := mj) (gateOff := 2 + j * Sblk n) (g := off)
            (by omega) (hwf.2 w₀ hw₀)
          have hdecomp : 2 + j * Sblk n + off = g := by
            have hdm : Sblk n * j + off = g' := Nat.div_add_mod g' (Sblk n)
            have hcomm : j * Sblk n = Sblk n * j := Nat.mul_comm _ _
            omega
          omega
        · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
        · set g' := g - 2
          set j := g' / Sblk n
          set off := g' % Sblk n
          set offV := off - SH n
          set mj := 2 * n + 1 + j
          have hwf := FV.gate_wf mj offV h4
          refine ⟨by simpa [remapGate] using hwf.1, fun w hw ↦ ?_⟩
          obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
          have hlt := frameSubWire_lt (n := n) (m := mj) (gateOff := 2 + j * Sblk n + SH n)
            (g := offV) (by omega) (hwf.2 w₀ hw₀)
          have hdecomp : 2 + j * Sblk n + SH n + offV = g := by
            have hdm : Sblk n * j + off = g' := Nat.div_add_mod g' (Sblk n)
            have hcomm : j * Sblk n = Sblk n * j := Nat.mul_comm _ _
            omega
          omega
        · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
      output_wf := fun n idx hidx ↦ by
        dsimp only [outputAtOut]
        split_ifs with h1 h2
        · set j := idx / 2
          set mj := 2 * n + 1 + j
          have hjQ : j < Q n := by omega
          have hmj_le : mj ≤ M n := by dsimp only [mj, M]; omega
          have hFH_le : FH.numGates mj ≤ SH n := nlCircuitSpec_numGates_mono ntmH cH hmj_le
          have hout := FH.output_wf mj 0 (by rw [nlCircuitSpec_numOutputs]; omega)
          have hlt := frameSubWire_lt (n := n) (m := mj) (gateOff := 2 + j * Sblk n)
            (g := FH.numGates mj) (by omega) hout
          have hjS : j * Sblk n + SH n ≤ Q n * Sblk n := by
            have h1 : (j + 1) * Sblk n ≤ Q n * Sblk n := Nat.mul_le_mul_right _ hjQ
            rw [Nat.succ_mul] at h1
            dsimp only [Sblk] at h1 ⊢
            omega
          omega
        · set j := idx / 2
          set mj := 2 * n + 1 + j
          have hjQ : j < Q n := by omega
          have hmj_le : mj ≤ M n := by dsimp only [mj, M]; omega
          have hFV_le : FV.numGates mj ≤ SV n := nlCircuitSpec_numGates_mono ntmV cV hmj_le
          have hout := FV.output_wf mj 0 (by rw [nlCircuitSpec_numOutputs]; omega)
          have hlt := frameSubWire_lt (n := n) (m := mj) (gateOff := 2 + j * Sblk n + SH n)
            (g := FV.numGates mj) (by omega) hout
          have hjS : j * Sblk n + SH n + SV n ≤ Q n * Sblk n := by
            have h1 : (j + 1) * Sblk n ≤ Q n * Sblk n := Nat.mul_le_mul_right _ hjQ
            rw [Nat.succ_mul] at h1
            dsimp only [Sblk] at h1 ⊢
            omega
          omega
        · omega
      numGates_poly := hnumGates_poly
      numOutputs_poly := ⟨K' + 2, fun n ↦ by
        have h1 : 2 * (n + 2) ^ K' + 1 ≤ 3 * (n + 2) ^ K' := by
          have : 1 ≤ (n + 2) ^ K' := Nat.one_le_pow _ _ (by omega)
          omega
        have h2 : 3 ≤ (n + 2) ^ 2 := by
          calc 3 ≤ 2 ^ 2 := by decide
            _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc 2 * Q n + 1 ≤ 3 * (n + 2) ^ K' := h1
          _ ≤ (n + 2) ^ 2 * (n + 2) ^ K' := Nat.mul_le_mul_right _ h2
          _ = (n + 2) ^ K' * (n + 2) ^ 2 := Nat.mul_comm _ _
          _ = (n + 2) ^ (K' + 2) := (pow_add _ _ _).symm⟩
      numGates_inSpace := by
        have hid : ComputableInSpace (fun n : ℕ ↦ n) encNat encNat fun n ↦ (encNat n).length :=
          ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
        obtain ⟨hQ, -, -, -, hSblk⟩ := haux hid
        exact budget_natAdd (budget_const 2) (budget_natMul hQ hSblk)
      gateAt_inSpace := by
        have hn : ComputableInSpace (fun p : ℕ × ℕ ↦ p.1) (encPair encNat encNat) encNat
            fun p ↦ (encPair encNat encNat p).length := ComputableInSpace.fst encNat encNat
        have hg : ComputableInSpace (fun p : ℕ × ℕ ↦ p.2) (encPair encNat encNat) encNat
            fun p ↦ (encPair encNat encNat p).length := ComputableInSpace.snd encNat encNat
        obtain ⟨-, -, hSH, -, hSblk⟩ := haux hn
        have hg' := budget_natSub hg (budget_const 2)
        have hj := budget_natDiv hg' hSblk
        have hoff := budget_natMod hg' hSblk
        have hmj := budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn)
          (budget_const 1)) hj
        have hbaseH := budget_natAdd (budget_const 2) (budget_natMul hj hSblk)
        have hbaseV := budget_natAdd hbaseH hSH
        have hFH_num := budget_comp_linear FH.numGates_inSpace hmj
        have hFV_num := budget_comp_linear FV.numGates_inSpace hmj
        have hFH_gate := budget_comp_linear FH.gateAt_inSpace (budget_prod hmj hoff)
        have hoffV := budget_natSub hoff hSH
        have hFV_gate := budget_comp_linear FV.gateAt_inSpace (budget_prod hmj hoffV)
        have hlenH : ∀ p : ℕ × ℕ, (FH.gateAt (2 * p.1 + 1 + (p.2 - 2) / Sblk p.1,
            (p.2 - 2) % Sblk p.1)).2.length ≤ 2 := fun p ↦
          nlCircuitSpec_gate_length_le_two ntmH cH _
        have hlenV : ∀ p : ℕ × ℕ, (FV.gateAt (2 * p.1 + 1 + (p.2 - 2) / Sblk p.1,
            (p.2 - 2) % Sblk p.1 - SH p.1)).2.length ≤ 2 := fun p ↦
          nlCircuitSpec_gate_length_le_two ntmV cV _
        have hbranchH := budget_ite (budget_natLt hoff hFH_num)
          (budget_remapGate hn hmj hbaseH hFH_gate hlenH) (budget_gate0 (.const false))
        have hbranchV := budget_ite (budget_natLt hoffV hFV_num)
          (budget_remapGate hn hmj hbaseV hFV_gate hlenV) (budget_gate0 (.const false))
        exact (budget_ite (budget_natIsZero hg) (budget_gate0 (.const false))
          (budget_ite (budget_natEq hg (budget_const 1)) (budget_gate0 (.const true))
            (budget_ite (budget_natLt hoff hSH) hbranchH hbranchV))).of_enc_eq fun _ ↦ by
              simp only [gateAtOut, decide_eq_true_eq]
      numOutputs_inSpace := by
        have hid : ComputableInSpace (fun n : ℕ ↦ n) encNat encNat fun n ↦ (encNat n).length :=
          ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
        obtain ⟨hQ, -⟩ := haux hid
        exact budget_natAdd (budget_natMul (budget_const 2) hQ) (budget_const 1)
      outputAt_inSpace := by
        have hn : ComputableInSpace (fun p : ℕ × ℕ ↦ p.1) (encPair encNat encNat) encNat
            fun p ↦ (encPair encNat encNat p).length := ComputableInSpace.fst encNat encNat
        have hidx : ComputableInSpace (fun p : ℕ × ℕ ↦ p.2) (encPair encNat encNat) encNat
            fun p ↦ (encPair encNat encNat p).length := ComputableInSpace.snd encNat encNat
        obtain ⟨hQ, -, hSH, -, hSblk⟩ := haux hn
        have hj := budget_natDiv hidx (budget_const 2)
        have hmj := budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn)
          (budget_const 1)) hj
        have hbaseH := budget_natAdd (budget_const 2) (budget_natMul hj hSblk)
        have hbaseV := budget_natAdd hbaseH hSH
        have houtH := budget_comp_linear FH.outputAt_inSpace (budget_prod hmj (budget_const 0))
        have houtV := budget_comp_linear FV.outputAt_inSpace (budget_prod hmj (budget_const 0))
        exact (budget_ite (budget_natLt hidx (budget_natMul (budget_const 2) hQ))
          (budget_ite (budget_natIsZero (budget_natMod hidx (budget_const 2)))
            (budget_frameSubWire hn hmj hbaseH houtH)
            (budget_frameSubWire hn hmj hbaseV houtV))
          hn).of_enc_eq fun _ ↦ by simp only [outputAtOut, decide_eq_true_eq] }
  -- Depth bound for `Fout.circuit n`: `1 + max (wireDepth FH) (wireDepth FV) = O((log n) ^ 2)`.
  obtain ⟨CH, hCH⟩ := nlCircuitSpec_wireDepth_le ntmH cH
  obtain ⟨CV, hCV⟩ := nlCircuitSpec_wireDepth_le ntmV cV
  have hFout_depth : ∃ Cd, ∀ n, (Fout.circuit n).depth ≤ Cd * (Nat.log 2 n + 1) ^ 2 := by
    set Cmax := max CH CV
    refine ⟨Cmax * (2 * (K' + 3) + 1) ^ 2 + 1, fun n ↦ ?_⟩
    let layerOut (w : ℕ) : ℕ :=
      if w < n then 0
      else
        let g := w - n
        if g = 0 then 1
        else if g = 1 then 1
        else
          let g' := g - 2
          let j := g' / Sblk n
          let off := g' % Sblk n
          let mj := 2 * n + 1 + j
          if off < SH n then
            if off < FH.numGates mj then 1 + FH.wireDepth mj (mj + off) else 1
          else
            let offV := off - SH n
            if offV < FV.numGates mj then 1 + FV.wireDepth mj (mj + offV) else 1
    have hlogM : Nat.log 2 (M n) + 1 ≤ (2 * (K' + 3) + 1) * (Nat.log 2 n + 1) := by
      have hn2 : n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by
        have hlt := Nat.lt_pow_succ_log_self one_lt_two n
        have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ']
        omega
      have hM_lt : M n < 2 ^ ((K' + 3) * (Nat.log 2 n + 2)) := by
        calc M n < M n + 2 := by omega
          _ ≤ (n + 2) ^ (K' + 3) := hM_le n
          _ ≤ (2 ^ (Nat.log 2 n + 2)) ^ (K' + 3) := Nat.pow_le_pow_left hn2 _
          _ = 2 ^ ((K' + 3) * (Nat.log 2 n + 2)) := by rw [← pow_mul, mul_comm]
      have hlog_lt : Nat.log 2 (M n) < (K' + 3) * (Nat.log 2 n + 2) :=
        (Nat.log_lt_iff_lt_pow one_lt_two (by dsimp only [M]; omega)).mpr hM_lt
      calc Nat.log 2 (M n) + 1 ≤ (K' + 3) * (Nat.log 2 n + 2) := hlog_lt
        _ ≤ (K' + 3) * (2 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * (K' + 3)) * (Nat.log 2 n + 1) := by ring
        _ ≤ (2 * (K' + 3) + 1) * (Nat.log 2 n + 1) := Nat.mul_le_mul_right _ (by omega)
    refine Fout.depth_circuit_le_of_layer n
      ((Cmax * (2 * (K' + 3) + 1) ^ 2 + 1) * (Nat.log 2 n + 1) ^ 2) layerOut
      (fun w hw ↦ by simp [layerOut, hw])
      (fun g _ ↦ by
        simp only [layerOut, show ¬(n + g < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        split_ifs <;> omega)
      ?_ ?_
    · intro g hg w hw
      have hge_n : ¬(n + g < n) := by omega
      change w ∈ (gateAtOut (n, g)).2 at hw
      dsimp only [gateAtOut] at hw
      split_ifs at hw with h0 h1 h2 h3 h4
      · cases hw
      · cases hw
      · set g' := g - 2
        set j := g' / Sblk n
        set off := g' % Sblk n
        set mj := 2 * n + 1 + j
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        have hlayer_g : layerOut (n + g) = 1 + FH.wireDepth mj (mj + off) := by
          dsimp only [layerOut]
          simp only [hge_n, ↓reduceIte, Nat.add_sub_cancel_left, h0, h1]
          change (if off < SH n then
            if off < FH.numGates mj then 1 + FH.wireDepth mj (mj + off) else 1
            else _) = _
          simp only [h2, h3, ↓reduceIte]
        rw [hlayer_g]
        by_cases hw₀m : w₀ < mj
        · have hfw_lt : frameSubWire n mj (2 + j * Sblk n) w₀ < n + 2 := by
            unfold frameSubWire; split_ifs <;> omega
          have hlay_le : layerOut (frameSubWire n mj (2 + j * Sblk n) w₀) ≤ 1 := by
            dsimp only [layerOut]; split_ifs <;> omega
          have hpos := FH.one_le_wireDepth_gate mj h3
          omega
        · have hwf := FH.gate_wf mj off h3
          have hw₀_lt : w₀ < mj + off := hwf.2 w₀ hw₀
          set g₀ := w₀ - mj
          have hg₀_lt : g₀ < off := by omega
          have hfw : frameSubWire n mj (2 + j * Sblk n) w₀ = n + (2 + j * Sblk n + g₀) := by
            simp only [frameSubWire, hw₀m, ↓reduceIte, g₀]; omega
          rw [hfw]
          have hg₀_lt_S : g₀ < Sblk n := by dsimp only [Sblk]; omega
          have hsub2 : 2 + j * Sblk n + g₀ - 2 = j * Sblk n + g₀ := by omega
          have hdiv : (j * Sblk n + g₀) / Sblk n = j := by
            rw [show j * Sblk n + g₀ = g₀ + Sblk n * j by ring,
              Nat.add_mul_div_left _ _ (hSblk_pos n), Nat.div_eq_of_lt hg₀_lt_S, Nat.zero_add]
          have hmod : (j * Sblk n + g₀) % Sblk n = g₀ := by
            rw [show j * Sblk n + g₀ = g₀ + Sblk n * j by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg₀_lt_S]
          have hlay_w : layerOut (n + (2 + j * Sblk n + g₀)) = 1 + FH.wireDepth mj (mj + g₀) := by
            dsimp only [layerOut]
            simp only [show ¬(n + (2 + j * Sblk n + g₀) < n) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, show 2 + j * Sblk n + g₀ ≠ 0 by omega,
              show 2 + j * Sblk n + g₀ ≠ 1 by omega, hsub2, hdiv, hmod]
            change (if g₀ < SH n then
              if g₀ < FH.numGates mj then 1 + FH.wireDepth mj (mj + g₀) else 1
              else _) = _
            simp only [show g₀ < SH n by omega, show g₀ < FH.numGates mj by omega, ↓reduceIte]
          rw [hlay_w, show mj + g₀ = w₀ by omega]
          have hlt := FH.wireDepth_lt_of_mem_gate mj h3 hw₀
          omega
      · cases hw
      · set g' := g - 2
        set j := g' / Sblk n
        set off := g' % Sblk n
        set offV := off - SH n
        set mj := 2 * n + 1 + j
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        have hlayer_g : layerOut (n + g) = 1 + FV.wireDepth mj (mj + offV) := by
          dsimp only [layerOut]
          simp only [hge_n, ↓reduceIte, Nat.add_sub_cancel_left, h0, h1]
          change (if off < SH n then _
            else if offV < FV.numGates mj then 1 + FV.wireDepth mj (mj + offV) else 1) = _
          simp only [h2, h4, ↓reduceIte]
        rw [hlayer_g]
        by_cases hw₀m : w₀ < mj
        · have hfw_lt : frameSubWire n mj (2 + j * Sblk n + SH n) w₀ < n + 2 := by
            unfold frameSubWire; split_ifs <;> omega
          have hlay_le : layerOut (frameSubWire n mj (2 + j * Sblk n + SH n) w₀) ≤ 1 := by
            dsimp only [layerOut]; split_ifs <;> omega
          have hpos := FV.one_le_wireDepth_gate mj h4
          omega
        · have hwf := FV.gate_wf mj offV h4
          have hw₀_lt : w₀ < mj + offV := hwf.2 w₀ hw₀
          set g₀ := w₀ - mj
          have hg₀_lt : g₀ < offV := by omega
          have hoff_lt_S : off < Sblk n := Nat.mod_lt _ (hSblk_pos n)
          have hSHg₀_lt : SH n + g₀ < Sblk n := by omega
          have hfw : frameSubWire n mj (2 + j * Sblk n + SH n) w₀ =
              n + (2 + j * Sblk n + SH n + g₀) := by
            simp only [frameSubWire, hw₀m, ↓reduceIte, g₀]; omega
          rw [hfw]
          have hsub2 : 2 + j * Sblk n + SH n + g₀ - 2 = j * Sblk n + (SH n + g₀) := by omega
          have hdiv : (j * Sblk n + (SH n + g₀)) / Sblk n = j := by
            rw [show j * Sblk n + (SH n + g₀) = (SH n + g₀) + Sblk n * j by ring,
              Nat.add_mul_div_left _ _ (hSblk_pos n), Nat.div_eq_of_lt hSHg₀_lt, Nat.zero_add]
          have hmod : (j * Sblk n + (SH n + g₀)) % Sblk n = SH n + g₀ := by
            rw [show j * Sblk n + (SH n + g₀) = (SH n + g₀) + Sblk n * j by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSHg₀_lt]
          have hlay_w : layerOut (n + (2 + j * Sblk n + SH n + g₀)) =
              1 + FV.wireDepth mj (mj + g₀) := by
            dsimp only [layerOut]
            simp only [show ¬(n + (2 + j * Sblk n + SH n + g₀) < n) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, show 2 + j * Sblk n + SH n + g₀ ≠ 0 by omega,
              show 2 + j * Sblk n + SH n + g₀ ≠ 1 by omega, hsub2, hdiv, hmod]
            change (if SH n + g₀ < SH n then _
              else if g₀ < FV.numGates mj then
                1 + FV.wireDepth mj (mj + g₀) else 1) = _
            simp only [show ¬(SH n + g₀ < SH n) by omega,
              show g₀ < FV.numGates mj by omega, ↓reduceIte]
          rw [hlay_w, show mj + g₀ = w₀ by omega]
          have hlt := FV.wireDepth_lt_of_mem_gate mj h4 hw₀
          omega
      · cases hw
    · intro g hg
      have hge_n : ¬(n + g < n) := by omega
      have h1_le : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h1_bound : 1 ≤ (Cmax * (2 * (K' + 3) + 1) ^ 2 + 1) * (Nat.log 2 n + 1) ^ 2 :=
        le_trans h1_le (Nat.le_mul_of_pos_left _ (by omega))
      simp only [layerOut, hge_n, ↓reduceIte, Nat.add_sub_cancel_left]
      split_ifs with h0 h1 h2 h3 h4
      · exact h1_bound
      · exact h1_bound
      · set g' := g - 2
        set j := g' / Sblk n
        set off := g' % Sblk n
        set mj := 2 * n + 1 + j
        have hjQ : j < Q n := by
          have hg' : g' < Q n * Sblk n := by change g < 2 + Q n * Sblk n at hg; omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hmj_le : mj ≤ M n := by dsimp only [mj, M]; omega
        have hlog_mj : Nat.log 2 mj + 1 ≤ (2 * (K' + 3) + 1) * (Nat.log 2 n + 1) :=
          le_trans (Nat.add_le_add_right (Nat.log_mono_right hmj_le) 1) hlogM
        have hwd := hCH mj (mj + off) (by change mj + off < mj + FH.numGates mj; omega)
        have hle_cmax : FH.wireDepth mj (mj + off) ≤
            Cmax * (2 * (K' + 3) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
          calc FH.wireDepth mj (mj + off)
              ≤ CH * (Nat.log 2 mj + 1) ^ 2 := hwd
            _ ≤ Cmax * (Nat.log 2 mj + 1) ^ 2 := Nat.mul_le_mul_right _ (le_max_left _ _)
            _ ≤ Cmax * ((2 * (K' + 3) + 1) * (Nat.log 2 n + 1)) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_mj 2)
            _ = Cmax * (2 * (K' + 3) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
                rw [Nat.mul_pow, Nat.mul_assoc]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add hle_cmax h1_le
      · exact h1_bound
      · set g' := g - 2
        set j := g' / Sblk n
        set off := g' % Sblk n
        set offV := off - SH n
        set mj := 2 * n + 1 + j
        have hjQ : j < Q n := by
          have hg' : g' < Q n * Sblk n := by change g < 2 + Q n * Sblk n at hg; omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hmj_le : mj ≤ M n := by dsimp only [mj, M]; omega
        have hlog_mj : Nat.log 2 mj + 1 ≤ (2 * (K' + 3) + 1) * (Nat.log 2 n + 1) :=
          le_trans (Nat.add_le_add_right (Nat.log_mono_right hmj_le) 1) hlogM
        have hwd := hCV mj (mj + offV) (by change mj + offV < mj + FV.numGates mj; omega)
        have hle_cmax : FV.wireDepth mj (mj + offV) ≤
            Cmax * (2 * (K' + 3) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
          calc FV.wireDepth mj (mj + offV)
              ≤ CV * (Nat.log 2 mj + 1) ^ 2 := hwd
            _ ≤ Cmax * (Nat.log 2 mj + 1) ^ 2 := Nat.mul_le_mul_right _ (le_max_right _ _)
            _ ≤ Cmax * ((2 * (K' + 3) + 1) * (Nat.log 2 n + 1)) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_mj 2)
            _ = Cmax * (2 * (K' + 3) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
                rw [Nat.mul_pow, Nat.mul_assoc]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add hle_cmax h1_le
      · exact h1_bound
  -- Evaluate `Fout.circuit` on `encIn a` and show `unframe = encOut (f a)`.
  refine LogSpaceUniformFNC.of_circuit Fout.numOutputs Fout.circuit hFout_depth.choose
    (fun n ↦ (Fout.circuit n).size) Fout.polynomiallyBounded_size Fout.computableInLogSpace_code
    (fun n ↦ ⟨le_rfl, hFout_depth.choose_spec n⟩) fun a ↦ ?_
  set n := (encIn a).length
  set x : BitString n := fun i ↦ (encIn a)[i.val]
  have hofFn_x : List.ofFn x = encIn a := by
    apply List.ext_getElem (by rw [List.length_ofFn])
    intro i hi _
    simp [x]
  have hhost_wf : Program.IsCodeFrom Boolean.signature n 0 (Fout.gatesList n) :=
    Fout.isCodeFrom_gatesList n
  have hconst0 : (Fout.gatesList n)[0]? = some (.const false, []) := by
    rw [Fout.getElem?_gatesList n (by change 0 < 2 + Q n * Sblk n; omega)]
    rfl
  have hconst1 : (Fout.gatesList n)[1]? = some (.const true, []) := by
    rw [Fout.getElem?_gatesList n (by change 1 < 2 + Q n * Sblk n; omega)]
    rfl
  have heval_H (j : ℕ) (hj : j < Q n) :
      ((Fout.circuit n).eval Boolean.interpretation x) ⟨2 * j, by dsimp [Fout]; omega⟩ =
        hasBit (a, j) := by
    rw [Fout.eval_circuit_eq n x ⟨2 * j, _⟩]
    have hout_eq : Fout.outputAt (n, 2 * j) =
        frameSubWire n (2 * n + 1 + j) (2 + j * Sblk n) (FH.outputAt (2 * n + 1 + j, 0)) := by
      simp [Fout, outputAtOut, show 2 * j < 2 * Q n by omega,
        show 2 * j / 2 = j by omega]
    rw [hout_eq]
    have hsub_gates : ∀ g < FH.numGates (2 * n + 1 + j),
        (Fout.gatesList n)[2 + j * Sblk n + g]? =
          some (remapGate n (2 * n + 1 + j) (2 + j * Sblk n) (FH.gateAt (2 * n + 1 + j, g))) := by
      intro g hg
      have hFH_le : FH.numGates (2 * n + 1 + j) ≤ SH n :=
        nlCircuitSpec_numGates_mono ntmH cH (by dsimp [M]; omega)
      have hg_lt_S : g < Sblk n := by dsimp [Sblk]; omega
      have hidx_lt : 2 + j * Sblk n + g < Fout.numGates n := by
        have h1 : (j + 1) * Sblk n ≤ Q n * Sblk n := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at h1
        change 2 + j * Sblk n + g < 2 + Q n * Sblk n
        omega
      rw [Fout.getElem?_gatesList n hidx_lt]
      congr 1
      dsimp only [Fout, gateAtOut]
      have hsub2 : 2 + j * Sblk n + g - 2 = j * Sblk n + g := by omega
      have hdiv : (j * Sblk n + g) / Sblk n = j := by
        rw [show j * Sblk n + g = g + Sblk n * j by ring,
          Nat.add_mul_div_left _ _ (hSblk_pos n), Nat.div_eq_of_lt hg_lt_S, Nat.zero_add]
      have hmod : (j * Sblk n + g) % Sblk n = g := by
        rw [show j * Sblk n + g = g + Sblk n * j by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg_lt_S]
      simp only [show 2 + j * Sblk n + g ≠ 0 by omega, show 2 + j * Sblk n + g ≠ 1 by omega,
        ↓reduceIte, hsub2, hdiv, hmod, lt_of_lt_of_le hg hFH_le, hg]
    have hrem := eval_remapped_subcircuit FH n j (2 + j * Sblk n) x (Fout.gatesList n)
      hhost_wf hconst0 hconst1 hsub_gates
      (FH.outputAt (2 * n + 1 + j, 0))
      (FH.output_wf (2 * n + 1 + j) 0 (by rw [nlCircuitSpec_numOutputs]; omega))
    rw [hrem]
    have henc_pair : encPair encIn encUnary (a, j) =
        MultiTapeTM.frame (List.ofFn x) ++ List.replicate j true := by
      rw [hofFn_x]; rfl
    have henc_len : (encPair encIn encUnary (a, j)).length = 2 * n + 1 + j := by
      rw [henc_pair, List.length_append, length_frame, List.length_ofFn, List.length_replicate]
    let y : BitString (2 * n + 1 + j) := fun i ↦
      (encPair encIn encUnary (a, j))[i.val]'(henc_len.symm ▸ i.isLt)
    have hofFn_y : List.ofFn y = MultiTapeTM.frame (List.ofFn x) ++ List.replicate j true := by
      rw [← henc_pair]
      apply List.ext_getElem (by rw [List.length_ofFn, henc_len])
      intro i hi _
      simp [y]
    rw [← hofFn_y, ← FH.eval_circuit_eq (2 * n + 1 + j) y
      ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩]
    exact nlCircuitSpec_eval_eq_bool ntmH cH hdecH (a, j) (2 * n + 1 + j) henc_len y
      (hofFn_y.trans henc_pair.symm)
  have heval_V (j : ℕ) (hj : j < Q n) :
      ((Fout.circuit n).eval Boolean.interpretation x) ⟨2 * j + 1, by dsimp [Fout]; omega⟩ =
        valBit (a, j) := by
    rw [Fout.eval_circuit_eq n x ⟨2 * j + 1, _⟩]
    have hout_eq : Fout.outputAt (n, 2 * j + 1) =
        frameSubWire n (2 * n + 1 + j) (2 + j * Sblk n + SH n)
          (FV.outputAt (2 * n + 1 + j, 0)) := by
      simp [Fout, outputAtOut, show 2 * j + 1 < 2 * Q n by omega,
        show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
    rw [hout_eq]
    have hsub_gates : ∀ g < FV.numGates (2 * n + 1 + j),
        (Fout.gatesList n)[2 + j * Sblk n + SH n + g]? =
          some (remapGate n (2 * n + 1 + j) (2 + j * Sblk n + SH n)
            (FV.gateAt (2 * n + 1 + j, g))) := by
      intro g hg
      have hFV_le : FV.numGates (2 * n + 1 + j) ≤ SV n :=
        nlCircuitSpec_numGates_mono ntmV cV (by dsimp [M]; omega)
      have hg_lt_S : SH n + g < Sblk n := by dsimp [Sblk]; omega
      have hidx_lt : 2 + j * Sblk n + SH n + g < Fout.numGates n := by
        have h1 : (j + 1) * Sblk n ≤ Q n * Sblk n := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at h1
        change 2 + j * Sblk n + SH n + g < 2 + Q n * Sblk n
        dsimp only [Sblk] at h1 ⊢
        omega
      rw [Fout.getElem?_gatesList n hidx_lt]
      congr 1
      dsimp only [Fout, gateAtOut]
      have hsub2 : 2 + j * Sblk n + SH n + g - 2 = j * Sblk n + (SH n + g) := by omega
      have hdiv : (j * Sblk n + (SH n + g)) / Sblk n = j := by
        rw [show j * Sblk n + (SH n + g) = (SH n + g) + Sblk n * j by ring,
          Nat.add_mul_div_left _ _ (hSblk_pos n), Nat.div_eq_of_lt hg_lt_S, Nat.zero_add]
      have hmod : (j * Sblk n + (SH n + g)) % Sblk n = SH n + g := by
        rw [show j * Sblk n + (SH n + g) = (SH n + g) + Sblk n * j by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg_lt_S]
      simp only [show 2 + j * Sblk n + SH n + g ≠ 0 by omega,
        show 2 + j * Sblk n + SH n + g ≠ 1 by omega, ↓reduceIte, hsub2, hdiv, hmod,
        show ¬(SH n + g < SH n) by omega, Nat.add_sub_cancel_left, hg]
    have hrem := eval_remapped_subcircuit FV n j (2 + j * Sblk n + SH n) x (Fout.gatesList n)
      hhost_wf hconst0 hconst1 hsub_gates
      (FV.outputAt (2 * n + 1 + j, 0))
      (FV.output_wf (2 * n + 1 + j) 0 (by rw [nlCircuitSpec_numOutputs]; omega))
    rw [hrem]
    have henc_pair : encPair encIn encUnary (a, j) =
        MultiTapeTM.frame (List.ofFn x) ++ List.replicate j true := by
      rw [hofFn_x]; rfl
    have henc_len : (encPair encIn encUnary (a, j)).length = 2 * n + 1 + j := by
      rw [henc_pair, List.length_append, length_frame, List.length_ofFn, List.length_replicate]
    let y : BitString (2 * n + 1 + j) := fun i ↦
      (encPair encIn encUnary (a, j))[i.val]'(henc_len.symm ▸ i.isLt)
    have hofFn_y : List.ofFn y = MultiTapeTM.frame (List.ofFn x) ++ List.replicate j true := by
      rw [← henc_pair]
      apply List.ext_getElem (by rw [List.length_ofFn, henc_len])
      intro i hi _
      simp [y]
    rw [← hofFn_y, ← FV.eval_circuit_eq (2 * n + 1 + j) y
      ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩]
    exact nlCircuitSpec_eval_eq_bool ntmV cV hdecV (a, j) (2 * n + 1 + j) henc_len y
      (hofFn_y.trans henc_pair.symm)
  have heval_end :
      ((Fout.circuit n).eval Boolean.interpretation x) ⟨2 * Q n, by dsimp [Fout]; omega⟩ =
        false := by
    rw [Fout.eval_circuit_eq n x ⟨2 * Q n, _⟩]
    have hout_eq : Fout.outputAt (n, 2 * Q n) = n := by simp [Fout, outputAtOut]
    rw [hout_eq]
    have h := getD_evalCode Boolean.interpretation false (List.ofFn x)
      (by simpa [List.length_ofFn] using hhost_wf) hconst0
    simpa [List.length_ofFn, UniformCircuitSpec.boolInterp_const] using h
  -- Show `List.ofFn (eval Fout) = frame (encOut (f a)) ++ tail`, hence `unframe = encOut (f a)`.
  set out := List.ofFn ((Fout.circuit n).eval Boolean.interpretation x)
  set wout := encOut (f a)
  have hwout_le : wout.length ≤ Q n := hQ_ge a
  have hprefix : MultiTapeTM.frame wout <+: out := by
    have hlen_le : (MultiTapeTM.frame wout).length ≤ out.length := by
      simp [out, Fout, length_frame]
      omega
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem (by rw [List.length_take, min_eq_left hlen_le])
    intro p hp1 hp2
    rw [List.getElem_take]
    have hp_frame : p < 2 * wout.length + 1 := by simpa [length_frame] using hp1
    have hp_out : p < Fout.numOutputs n := by dsimp only [Fout]; omega
    have hout_get : out[p] =
        ((Fout.circuit n).eval Boolean.interpretation x) ⟨p, hp_out⟩ := by
      simp only [out, List.getElem_ofFn]
    rw [hout_get]
    by_cases hlast : p = 2 * wout.length
    · subst hlast
      have hf_last : ∀ l : List Bool,
          (MultiTapeTM.frame l)[2 * l.length]'(by rw [length_frame]; omega) = false := by
        intro l
        induction l with
        | nil => rfl
        | cons b bs ih =>
          simpa [frame_cons, Nat.mul_add] using ih
      rw [hf_last wout]
      rcases eq_or_lt_of_le hwout_le with hEq | hLt
      · simp only [hEq]
        exact heval_end.symm
      · rw [heval_H wout.length hLt]
        simp [hasBit, wout]
    · have hp2w : p < 2 * wout.length := by omega
      have hj : p / 2 < wout.length := by omega
      have hjQ : p / 2 < Q n := lt_of_lt_of_le hj hwout_le
      have hf_lt : ∀ (l : List Bool) (q : ℕ) (hq : q < 2 * l.length),
          (MultiTapeTM.frame l)[q]'(by rw [length_frame]; omega) =
            if q % 2 = 0 then true else l[q / 2]'(by omega) := by
        intro l
        induction l with
        | nil => intro q hq; simp at hq
        | cons b bs ih =>
          intro q hq
          rcases q with _ | _ | q
          · rfl
          · rfl
          · simp only [frame_cons, List.getElem_cons_succ]
            have hmod2 : (q + 1 + 1) % 2 = q % 2 := by omega
            have hdiv : (q + 1 + 1) / 2 = q / 2 + 1 := by omega
            have hstep := ih q (by simp at hq; omega)
            rw [hstep, hmod2]
            split_ifs with hev
            · rfl
            · simp [hdiv]
      rw [hf_lt wout p hp2w]
      rcases Nat.mod_two_eq_zero_or_one p with hev | hodd
      · simp only [hev, ↓reduceIte]
        have hp_eq : p = 2 * (p / 2) := by omega
        have hget :
            ((Fout.circuit n).eval Boolean.interpretation x) ⟨p, hp_out⟩ =
            ((Fout.circuit n).eval Boolean.interpretation x)
              ⟨2 * (p / 2), by dsimp [Fout]; omega⟩ := by congr 1; exact Fin.ext hp_eq
        rw [hget, heval_H (p / 2) hjQ]
        simp [hasBit, wout, hj]
      · simp only [show p % 2 ≠ 0 by omega, ↓reduceIte]
        have hp_eq : p = 2 * (p / 2) + 1 := by omega
        have hget :
            ((Fout.circuit n).eval Boolean.interpretation x) ⟨p, hp_out⟩ =
            ((Fout.circuit n).eval Boolean.interpretation x)
              ⟨2 * (p / 2) + 1, by dsimp [Fout]; omega⟩ := by congr 1; exact Fin.ext hp_eq
        rw [hget, heval_V (p / 2) hjQ]
        simp [valBit, wout, List.getD_eq_getElem?_getD, hj]
  obtain ⟨tail, htail⟩ := hprefix
  rw [← htail, unframe_frame_append]

end FLToFNC2

end CslibFrontier.Computability.Circuit.Boolean
