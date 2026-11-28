/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Computability.Automata.SuccinctNFA
public import CslibFrontier.Computability.Complexity.BitVectorLogic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Succinct Nondeterministic Finite Automata Recognizing Bit-Vector Formula Models

This module constructs in polynomial time a `CslibFrontier.SuccinctNFA` recognizing the `width`-step
bit-slice words of satisfying assignments `(Fin numVars → BitVec width)` of a fixed-size bitwise
bit-vector formula `φ` (`CslibFrontier.BitVectorLogic.BVFormula`), where `numVars` is given in
unary and
`width` is given in binary. Under standard Lean axioms, each state stores a binary step counter
`0 ≤ j ≤ width` together with one Boolean accumulator flag per equality atom in `φ`.

## Main definitions

* `CslibFrontier.BitVectorLogic.BVAutomatonInput`,
  `CslibFrontier.BitVectorLogic.encBVAutomatonInput`:
  input parameters `(formula, numVars, width)` and their binary encoding.
* `CslibFrontier.BitVectorLogic.wordAssignment`: `BitVec width` assignment reconstructed from a word
  `w : List (BitString numVars)`.

## Main results

* `CslibFrontier.BitVectorLogic.exists_succinctNFA_of_formula`: polynomial-time succinct NFA
  construction recognizing the bit-slice models of `φ`.
-/

public section

namespace CslibFrontier

namespace BitVectorLogic

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Input parameters `(formula, numVars, width)` for building the model-recognizing `SuccinctNFA`,
with `numVars` in unary and `width` in binary. -/
@[ext]
structure BVAutomatonInput where
  /-- Bit-vector formula `φ`. -/
  formula : BVFormula
  /-- Number of bit-vector variables `n` (encoded in unary). -/
  numVars : ℕ
  /-- Bit-width `ℓ` (encoded in binary). -/
  width : ℕ
  deriving DecidableEq, Inhabited

/-- Encoding of `BVAutomatonInput`: `formula` via `encBVFormula`, `numVars` in unary, `width` in
binary. -/
enc_structure encBVAutomatonInput : BVAutomatonInput where
  formula : encBVFormula,
  numVars : encUnary,
  width : encNat

/-- Counter bit-width `width.bits.length + 1` (`= ⌊log₂ width⌋ + 2` for `width ≥ 1`). -/
@[expose] def BVAutomatonInput.cntWidth (p : BVAutomatonInput) : ℕ :=
  p.width.bits.length + 1

/-- State bit-width `cntWidth + eqAtoms.length` of the formula NFA. -/
@[expose] def BVAutomatonInput.stateWidth (p : BVAutomatonInput) : ℕ :=
  p.cntWidth + p.formula.eqAtoms.length

private def natToFixedBits (cw n : ℕ) : List Bool :=
  n.bits ++ List.replicate (cw - n.bits.length) false

private lemma ofBits_natToFixedBits (cw n : ℕ) :
    ofBits (natToFixedBits cw n) = n := by
  rw [ofBits, natToFixedBits, Nat.foldr_bit_append_replicate_false, Nat.foldr_bit_bits]

private lemma length_natToFixedBits {cw n : ℕ} (hle : n.bits.length ≤ cw) :
    (natToFixedBits cw n).length = cw := by
  simp only [natToFixedBits, List.length_append, List.length_replicate]
  omega

/-- Evaluate the Boolean skeleton of `φ.tokens` on precomputed equality-atom flags `flags`. -/
@[expose] def evalSkeletonStep (st : List Bool × List Bool) (tok : Token) :
    List Bool × List Bool :=
  match tok.tag with
  | .eq => (st.1.tail, st.1.headD false :: st.2)
  | .lnot => (st.1, (!(st.2.headD false)) :: st.2.tail)
  | .land => (st.1, (st.2.tail.headD false && st.2.headD false) :: st.2.tail.tail)
  | _ => st

/-- Evaluate the Boolean skeleton of `φ` from the stream of atomic equality flags `flags`. -/
@[expose] def evalFormulaOnFlags (φ : BVFormula) (flags : List Bool) : Bool :=
  (φ.tokens.foldl evalSkeletonStep (flags, [])).2.headD false

private lemma foldl_evalSkeletonStep_term (t : BVTerm) (fl fs : List Bool) :
    t.tokens.foldl evalSkeletonStep (fl, fs) = (fl, fs) := by
  induction t generalizing fl fs with
  | var _ => rfl
  | const _ => rfl
  | bitNot _ ih => simp [List.foldl_append, ih, evalSkeletonStep]
  | bitAnd _ _ ih₁ ih₂ => simp [List.foldl_append, ih₁, ih₂, evalSkeletonStep]
  | bitOr _ _ ih₁ ih₂ => simp [List.foldl_append, ih₁, ih₂, evalSkeletonStep]

/-- Recursive evaluation of `φ`'s Boolean skeleton on a predicate `P : BVTerm × BVTerm → Bool`. -/
@[expose] def BVFormula.evalByAtomPred (P : BVTerm × BVTerm → Bool) : BVFormula → Bool
  | .eq t₁ t₂ => P (t₁, t₂)
  | .not φ => !(φ.evalByAtomPred P)
  | .and φ₁ φ₂ => φ₁.evalByAtomPred P && φ₂.evalByAtomPred P

private lemma foldl_evalSkeletonStep_formula (P : BVTerm × BVTerm → Bool) (φ : BVFormula)
    (rest fs : List Bool) :
    φ.tokens.foldl evalSkeletonStep (φ.eqAtoms.map P ++ rest, fs) =
      (rest, φ.evalByAtomPred P :: fs) := by
  induction φ generalizing rest fs with
  | eq t₁ t₂ =>
    simp [List.foldl_append, foldl_evalSkeletonStep_term, evalSkeletonStep,
      BVFormula.evalByAtomPred]
  | not φ ih =>
    simp [List.foldl_append, ih, evalSkeletonStep, BVFormula.evalByAtomPred]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp [List.foldl_append, List.append_assoc, ih₁, ih₂, evalSkeletonStep,
      BVFormula.evalByAtomPred]

private lemma evalFormulaOnFlags_map (P : BVTerm × BVTerm → Bool) (φ : BVFormula) :
    evalFormulaOnFlags φ (φ.eqAtoms.map P) = φ.evalByAtomPred P := by
  have h := foldl_evalSkeletonStep_formula P φ [] []
  rw [List.append_nil] at h
  simp [evalFormulaOnFlags, h]

private lemma atoms_of_evalTokenStep_single (φ : BVFormula) (a : List Bool) (j : ℕ) :
    (φ.tokens.foldl (evalTokenStep [(a, j)]) ([], [], [])).2.1 =
      φ.eqAtoms.map fun p ↦
        decide (p.1.evalBit (fun v ↦ a.getD v false) j =
          p.2.evalBit (fun v ↦ a.getD v false) j) := by
  have haux : ∀ (ψ : BVFormula) (ts : List (List Bool)) (atoms fs : List Bool),
      (ψ.tokens.foldl (evalTokenStep [(a, j)]) (ts, atoms, fs)).2.1 =
        atoms ++ ψ.eqAtoms.map fun p ↦
          decide (p.1.evalBit (fun v ↦ a.getD v false) j =
            p.2.evalBit (fun v ↦ a.getD v false) j) := by
    intro ψ
    induction ψ with
    | eq t₁ t₂ =>
      intro ts atoms fs
      simp [List.foldl_append, foldl_evalTokenStep_term, Bool.beq_eq_decide_eq]
    | not ψ ih =>
      intro ts atoms fs
      obtain ⟨a₁, h₁⟩ := foldl_evalTokenStep_formula [(a, j)] ψ ts atoms fs
      have hat := ih ts atoms fs
      rw [h₁] at hat
      simp only at hat
      simp [List.foldl_append, h₁, hat]
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro ts atoms fs
      obtain ⟨a₁, h₁⟩ := foldl_evalTokenStep_formula [(a, j)] ψ₁ ts atoms fs
      obtain ⟨a₂, h₂⟩ := foldl_evalTokenStep_formula [(a, j)] ψ₂ ts (atoms ++ a₁)
        (ψ₁.evalSlices [(a, j)] :: fs)
      have hat₁ := ih₁ ts atoms fs
      have hat₂ := ih₂ ts (atoms ++ a₁) (ψ₁.evalSlices [(a, j)] :: fs)
      rw [h₁] at hat₁
      rw [h₂] at hat₂
      simp only at hat₁ hat₂
      have hat₁' : a₁ = ψ₁.eqAtoms.map fun p ↦
          decide (p.1.evalBit (fun v ↦ a.getD v false) j =
            p.2.evalBit (fun v ↦ a.getD v false) j) := List.append_cancel_left hat₁
      have hat₂' : a₂ = ψ₂.eqAtoms.map fun p ↦
          decide (p.1.evalBit (fun v ↦ a.getD v false) j =
            p.2.evalBit (fun v ↦ a.getD v false) j) := List.append_cancel_left hat₂
      rw [BVFormula.tokens_and, BVFormula.eqAtoms_and, List.map_append, List.foldl_append,
        List.foldl_append, h₁, h₂, List.foldl_cons, List.foldl_nil, evalTokenStep_land]
      simp only [List.append_assoc, hat₁', hat₂']
  simpa using haux φ [] [] []

private lemma count_eq_tokens_eq_length_eqAtoms (φ : BVFormula) :
    (φ.tokens.filter fun tok ↦ tok.tag == .eq).length = φ.eqAtoms.length := by
  have hterm : ∀ t : BVTerm, (t.tokens.filter fun tok ↦ tok.tag == .eq) = [] := by
    intro t
    induction t with
    | var _ => rfl
    | const _ => rfl
    | bitNot _ ih => simp [ih]
    | bitAnd _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | bitOr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  induction φ with
  | eq t₁ t₂ => simp [hterm]
  | not _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Reconstruct an assignment `ℕ → BitVec p.width` from a word `w : List (BitString p.numVars)`
(mapping variables `v ≥ p.numVars` to `0`). -/
@[expose] def wordAssignment (p : BVAutomatonInput) (w : List (BitString p.numVars)) (v : ℕ) :
    BitVec p.width :=
  if hv : v < p.numVars then
    BitString.equivBitVec fun j : Fin p.width ↦ (w.getD j.1 (fun _ ↦ false)) ⟨v, hv⟩
  else 0

theorem wordAssignment_apply (p : BVAutomatonInput) (w : List (BitString p.numVars)) (v : ℕ) :
    wordAssignment p w v =
      if hv : v < p.numVars then
        BitString.equivBitVec fun j : Fin p.width ↦ (w.getD j.1 (fun _ ↦ false)) ⟨v, hv⟩
      else 0 :=
  rfl

@[simp]
theorem wordAssignment_of_lt {p : BVAutomatonInput} {w : List (BitString p.numVars)} {v : ℕ}
    (hv : v < p.numVars) :
    wordAssignment p w v =
      BitString.equivBitVec fun j : Fin p.width ↦ (w.getD j.1 (fun _ ↦ false)) ⟨v, hv⟩ := by
  simp [wordAssignment, hv]

@[simp]
theorem wordAssignment_of_ge {p : BVAutomatonInput} {w : List (BitString p.numVars)} {v : ℕ}
    (hv : p.numVars ≤ v) :
    wordAssignment p w v = 0 := by
  simp [wordAssignment, not_lt.mpr hv]

/-- **Polynomial-time succinct NFA construction for bit-vector formulas**: given
`p = ⟨φ, numVars, width⟩ : BVAutomatonInput`, there is a polynomial-time computable family
`M : BVAutomatonInput → SuccinctNFA` with symbol width `p.numVars` and state width
`p.stateWidth = (p.width.bits.length + 1) + φ.eqAtoms.length` such that whenever
`φ.varBound ≤ p.numVars`, `M p` accepts `w` if and only if `w.length = p.width` and
`wordAssignment p w` satisfies `φ` at bit-width `p.width`. -/
theorem exists_succinctNFA_of_formula :
    ∃ M : BVAutomatonInput → SuccinctNFA,
      ComputableInPolyTime M encBVAutomatonInput SuccinctNFA.encSuccinctNFA ∧
      ∃ hsym : ∀ p, (M p).symWidth = p.numVars,
      (∀ p, (M p).stateWidth = p.stateWidth) ∧
      ∀ p, p.formula.varBound ≤ p.numVars → ∀ (w : List (BitString p.numVars)),
        (M p).AcceptsWord (hsym p ▸ w) ↔
          w.length = p.width ∧ p.formula.eval p.width (wordAssignment p w) = true := by
  have hcw_poly : ComputableInPolyTime BVAutomatonInput.cntWidth encBVAutomatonInput encUnary := by
    unfold BVAutomatonInput.cntWidth
    have hw : ComputableInPolyTime BVAutomatonInput.width encBVAutomatonInput encNat := by fun_prop
    exact unary_add' (length_bits.comp (natBits.comp hw)) (const 1)
  have hm_poly : ComputableInPolyTime (fun p : BVAutomatonInput ↦ p.formula.eqAtoms.length)
      encBVAutomatonInput encUnary := by
    have hφ : ComputableInPolyTime BVAutomatonInput.formula encBVAutomatonInput encBVFormula := by
      fun_prop
    have hfilt : ComputableInPolyTime
        (fun p : BVAutomatonInput ↦ p.formula.tokens.filter fun tok ↦ tok.tag == .eq)
        encBVAutomatonInput (encList encToken) := by
      refine filterWithInput (computableInPolyTime_formulaTokens.comp hφ) ?_
      have htag : ComputableInPolyTime (fun q : BVAutomatonInput × Token ↦ q.2.tag)
          (encPair encBVAutomatonInput encToken) (encFinEnum TokenTag) := by fun_prop
      exact htag.beq (const TokenTag.eq)
    exact ((length_list encToken).comp hfilt).of_enc_eq fun p ↦
      congrArg encUnary (count_eq_tokens_eq_length_eqAtoms p.formula).symm
  have hsw_poly : ComputableInPolyTime BVAutomatonInput.stateWidth
      encBVAutomatonInput encUnary := unary_add' hcw_poly hm_poly
  have haw_poly : ComputableInPolyTime BVAutomatonInput.numVars
      encBVAutomatonInput encUnary := by fun_prop
  have htw_poly : ComputableInPolyTime
      (fun p : BVAutomatonInput ↦ p.stateWidth + p.numVars + p.stateWidth)
      encBVAutomatonInput encUnary := unary_add' (unary_add' hsw_poly haw_poly) hsw_poly
  have hfixedBits : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ natToFixedBits q.1 q.2)
      (encPair encUnary encNat) encBits := by
    unfold natToFixedBits
    have hcw : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1) (encPair encUnary encNat) encUnary :=
      fst _ _
    have hn : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.2) (encPair encUnary encNat) encNat :=
      snd _ _
    have hnb := natBits.comp hn
    exact bitsAppend hnb ((bitsReplicate false).comp (unary_sub' hcw (length_bits.comp hnb)))
  have hskel_poly : ComputableInPolyTime
      (fun q : BVFormula × List Bool ↦ evalFormulaOnFlags q.1 q.2)
      (encPair encBVFormula encBits) encBool := by
    unfold evalFormulaOnFlags
    let encSt := encPair encBits encBits
    have hstep : ComputableInPolyTime
        (fun r : (Unit × (List Bool × List Bool)) × Token ↦ evalSkeletonStep r.1.2 r.2)
        (encPair (encPair encUnit encSt) encToken) encSt := by
      have htag : ComputableInPolyTime
          (fun r : (Unit × (List Bool × List Bool)) × Token ↦ r.2.tag)
          (encPair (encPair encUnit encSt) encToken) (encFinEnum TokenTag) := by fun_prop
      refine finite_cases (branch := fun ch (r : (Unit × (List Bool × List Bool)) × Token) ↦
        match ch with
        | .eq => (r.1.2.1.tail, r.1.2.1.headD false :: r.1.2.2)
        | .lnot => (r.1.2.1, (!(r.1.2.2.headD false)) :: r.1.2.2.tail)
        | .land =>
          (r.1.2.1, (r.1.2.2.tail.headD false && r.1.2.2.headD false) :: r.1.2.2.tail.tail)
        | _ => r.1.2) htag fun ch ↦ ?_
      cases ch <;> dsimp only <;> fun_prop
    have hfold : ComputableInPolyTime
        (fun q : BVFormula × List Bool ↦ q.1.tokens.foldl evalSkeletonStep (q.2, []))
        (encPair encBVFormula encBits) encSt := by
      refine foldlWith_of_bounded_growth (encA := encToken) (encL := encList encToken)
        (encB := encSt) (par := fun _ ↦ ()) (list := fun q : BVFormula × List Bool ↦ q.1.tokens)
        (step := fun _ st tok ↦ evalSkeletonStep st tok)
        (const ()) (computableInPolyTime_formulaTokens.comp (fst _ _))
        ((snd _ _).prod (const ([] : List Bool))) hstep
        (growth := fun _ ↦ 4) (PolyBounded.const 4) (fun _ st tok _ ↦ ?_)
      rcases st with ⟨fl, fs⟩
      cases h : tok.tag <;> simp only [evalSkeletonStep, h, encSt, length_encPair, encBits_apply]
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases fl with _ | ⟨_, _⟩ <;> simp <;> omega
      · rcases fs with _ | ⟨_, _⟩ <;> simp
      · rcases fs with _ | ⟨_, _ | ⟨_, _⟩⟩
        · simp
        · simp
        · simp; omega
    exact (headD (encA := encBool) (encL := encBits) false).comp hfold.snd'
  have hatoms_poly : ComputableInPolyTime
      (fun q : BVFormula × (List Bool × ℕ) ↦
        (q.1.tokens.foldl (evalTokenStep [q.2]) ([], [], [])).2.1)
      (encPair encBVFormula (encPair encBits encNat)) encBits :=
    (computableInPolyTime_foldlEvalTokenStep (fst _ _) (cons' (snd _ _) (const []))).snd'.fst'
  let initPred (r : BVAutomatonInput × List Bool) : Bool :=
    (r.2.take r.1.cntWidth == natToFixedBits r.1.cntWidth 0) &&
      (r.2.drop r.1.cntWidth == List.replicate r.1.formula.eqAtoms.length true)
  let accPred (r : BVAutomatonInput × List Bool) : Bool :=
    (r.2.take r.1.cntWidth == natToFixedBits r.1.cntWidth r.1.width) &&
      evalFormulaOnFlags r.1.formula (r.2.drop r.1.cntWidth)
  let transPred (r : BVAutomatonInput × List Bool) : Bool :=
    let sw := r.1.stateWidth
    let cw := r.1.cntWidth
    let aw := r.1.numVars
    let q := r.2.take sw
    let a := (r.2.drop sw).take aw
    let q' := r.2.drop (sw + aw)
    let qCnt := q.take cw
    let qFlags := q.drop cw
    let q'Cnt := q'.take cw
    let q'Flags := q'.drop cw
    let j := ofBits qCnt
    let stepAtoms := (r.1.formula.tokens.foldl (evalTokenStep [(a, j)]) ([], [], [])).2.1
    (qCnt == natToFixedBits cw j) &&
      decide (j < r.1.width) &&
      (q'Cnt == natToFixedBits cw (j + 1)) &&
      (q'Flags == qFlags.zipWith (· && ·) stepAtoms)
  let encIn := encPair encBVAutomatonInput encBits
  have hp1 : ComputableInPolyTime (fun r : BVAutomatonInput × List Bool ↦ r.1)
      encIn encBVAutomatonInput := fst _ _
  have hp2 : ComputableInPolyTime (fun r : BVAutomatonInput × List Bool ↦ r.2)
      encIn encBits := snd _ _
  have hcw_r := hcw_poly.comp hp1
  have hm_r := hm_poly.comp hp1
  have hsw_r := hsw_poly.comp hp1
  have haw_r := haw_poly.comp hp1
  have hw_r : ComputableInPolyTime (fun r : BVAutomatonInput × List Bool ↦ r.1.width)
      encIn encNat := (by fun_prop : ComputableInPolyTime BVAutomatonInput.width _ _).comp hp1
  have hφ_r : ComputableInPolyTime (fun r : BVAutomatonInput × List Bool ↦ r.1.formula)
      encIn encBVFormula :=
    (by fun_prop : ComputableInPolyTime BVAutomatonInput.formula _ _).comp hp1
  have hpInit : ComputableInPolyTime initPred encIn encBool :=
    (bool_and'
      ((bitsTakeWithInput hp2 hcw_r).beq (hfixedBits.comp (hcw_r.prod (const 0))))
      ((bitsDropWithInput hp2 hcw_r).beq ((bitsReplicate true).comp hm_r))).of_enc_eq
      fun r ↦ congrArg encBool (by dsimp only [initPred, Function.comp_apply])
  have hpAcc : ComputableInPolyTime accPred encIn encBool :=
    (bool_and'
      ((bitsTakeWithInput hp2 hcw_r).beq (hfixedBits.comp (hcw_r.prod hw_r)))
      (hskel_poly.comp (hφ_r.prod (bitsDropWithInput hp2 hcw_r)))).of_enc_eq
      fun r ↦ congrArg encBool (by dsimp only [accPred, Function.comp_apply])
  have hpTrans : ComputableInPolyTime transPred encIn encBool := by
    have hq := bitsTakeWithInput hp2 hsw_r
    have ha := bitsTakeWithInput (bitsDropWithInput hp2 hsw_r) haw_r
    have hq' := bitsDropWithInput hp2 (unary_add' hsw_r haw_r)
    have hqCnt := bitsTakeWithInput hq hcw_r
    have hqFlags := bitsDropWithInput hq hcw_r
    have hq'Cnt := bitsTakeWithInput hq' hcw_r
    have hq'Flags := bitsDropWithInput hq' hcw_r
    have hj := bitsToNat.comp hqCnt
    have hstepA := hatoms_poly.comp (hφ_r.prod (ha.prod hj))
    have hz : ComputableInPolyTime (fun ab : List Bool × List Bool ↦ ab.1.zipWith (· && ·) ab.2)
        (encPair encBits encBits) encBits := by fun_prop
    have hzip := hz.comp (hqFlags.prod hstepA)
    exact (bool_and'
      (bool_and'
        (bool_and'
          (hqCnt.beq (hfixedBits.comp (hcw_r.prod hj)))
          (binary_lt' hj hw_r))
        (hq'Cnt.beq (hfixedBits.comp (hcw_r.prod (binary_add' hj (const 1))))))
      (hq'Flags.beq hzip)).of_enc_eq fun r ↦
      congrArg encBool (by dsimp only [transPred, Function.comp_apply])
  obtain ⟨Ci, hCi_p, hCi_e⟩ := SuccinctNFA.exists_paramCircuit hsw_poly hpInit
  obtain ⟨Ca, hCa_p, hCa_e⟩ := SuccinctNFA.exists_paramCircuit hsw_poly hpAcc
  obtain ⟨Ct, hCt_p, hCt_e⟩ := SuccinctNFA.exists_paramCircuit htw_poly hpTrans
  let M (p : BVAutomatonInput) : SuccinctNFA :=
    ⟨p.stateWidth, p.numVars, Ci p, Ca p, Ct p⟩
  refine ⟨M, SuccinctNFA.computableInPolyTime_mk hsw_poly haw_poly hCi_p hCa_p hCt_p,
    fun _ ↦ rfl, fun _ ↦ rfl, fun p hvars w ↦ ?_⟩
  have hbits_le_cw (j : ℕ) (hj : j ≤ p.width) : j.bits.length ≤ p.cntWidth := by
    unfold BVAutomatonInput.cntWidth
    have hj_sz : j.size ≤ p.width.size := Nat.size_le_size hj
    have hp_eq : p.width.bits.length = p.width.size := Nat.size_eq_bits_len p.width
    have hj_eq : j.bits.length = j.size := Nat.size_eq_bits_len j
    omega
  let mkState (j : ℕ) (fl : List Bool) : BitString p.stateWidth :=
    BitString.ofList p.stateWidth (natToFixedBits p.cntWidth j ++ fl)
  have hofFn_mkState (j : ℕ) (hj : j ≤ p.width) (fl : List Bool)
      (hfl : fl.length = p.formula.eqAtoms.length) :
      List.ofFn (mkState j fl) = natToFixedBits p.cntWidth j ++ fl := by
    have htot : (natToFixedBits p.cntWidth j ++ fl).length = p.stateWidth := by
      rw [List.length_append, length_natToFixedBits (hbits_le_cw j hj), hfl]; rfl
    rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length htot.ge,
      List.take_of_length_le htot.le]
  let flagsAfter (u : List (BitString p.numVars)) (k₀ : ℕ) : List Bool :=
    p.formula.eqAtoms.map fun atom ↦
      decide (∀ (idx : ℕ) (hidx : idx < u.length),
        atom.1.evalBit (fun v ↦ (List.ofFn (u[idx]'hidx)).getD v false) (k₀ + idx) =
          atom.2.evalBit (fun v ↦ (List.ofFn (u[idx]'hidx)).getD v false) (k₀ + idx))
  have hrun_iff : ∀ (u : List (BitString p.numVars)) (k₀ : ℕ) (fl₀ : List Bool)
      (qf : BitString p.stateWidth),
      k₀ ≤ p.width → fl₀.length = p.formula.eqAtoms.length →
      ((M p).RunFrom (mkState k₀ fl₀) u qf ↔
        k₀ + u.length ≤ p.width ∧
        qf = mkState (k₀ + u.length) (fl₀.zipWith (· && ·) (flagsAfter u k₀))) := by
    intro u
    induction u with
    | nil =>
      intro k₀ fl₀ qf hk₀ hfl₀
      have hzip_true : fl₀.zipWith (· && ·) (flagsAfter [] k₀) = fl₀ := by
        apply List.ext_getElem (by simp [flagsAfter, hfl₀])
        intro i _ _; simp [flagsAfter]
      simp only [List.length_nil, Nat.add_zero, hk₀, true_and, hzip_true]
      exact ⟨fun hr ↦ (SuccinctNFA.runFrom_nil_iff.mp hr).symm, fun h ↦ by subst h; exact .nil _⟩
    | cons sym rest ih =>
      intro k₀ fl₀ qf hk₀ hfl₀
      let stepFl : List Bool :=
        fl₀.zipWith (· && ·)
          (p.formula.eqAtoms.map fun atom ↦
            decide (atom.1.evalBit (fun v ↦ (List.ofFn sym).getD v false) k₀ =
              atom.2.evalBit (fun v ↦ (List.ofFn sym).getD v false) k₀))
      have hfl1_len : stepFl.length = p.formula.eqAtoms.length := by
        simp [stepFl, hfl₀]
      have hstep_iff : ∀ q₁ : BitString p.stateWidth,
          (M p).HasTrans (mkState k₀ fl₀) sym q₁ ↔
            k₀ < p.width ∧ q₁ = mkState (k₀ + 1) stepFl := by
        intro q₁
        rw [SuccinctNFA.hasTrans_iff]; dsimp only [M]
        rw [hCt_e p _]
        simp only [transPred, SuccinctNFA.ofFn_packTransInput, hofFn_mkState k₀ hk₀ fl₀ hfl₀]
        have hlen_mk : (natToFixedBits p.cntWidth k₀ ++ fl₀).length = p.stateWidth := by
          rw [List.length_append, length_natToFixedBits (hbits_le_cw k₀ hk₀), hfl₀]; rfl
        have hq_take : ((natToFixedBits p.cntWidth k₀ ++ fl₀) ++ List.ofFn sym ++ List.ofFn q₁).take
            p.stateWidth = natToFixedBits p.cntWidth k₀ ++ fl₀ := by
          rw [List.append_assoc, List.take_left' hlen_mk]
        have ha_take : (((natToFixedBits p.cntWidth k₀ ++ fl₀) ++ List.ofFn sym ++
            List.ofFn q₁).drop p.stateWidth).take p.numVars = List.ofFn sym := by
          rw [List.append_assoc, List.drop_left' hlen_mk, List.take_left' (by simp)]
        have hq'_drop : ((natToFixedBits p.cntWidth k₀ ++ fl₀) ++ List.ofFn sym ++
            List.ofFn q₁).drop (p.stateWidth + p.numVars) = List.ofFn q₁ := by
          rw [List.drop_left' (by rw [List.length_append, hlen_mk, List.length_ofFn])]
        rw [hq_take, ha_take, hq'_drop]
        have hcw_len := length_natToFixedBits (hbits_le_cw k₀ hk₀)
        rw [List.take_left' hcw_len, List.drop_left' hcw_len, ofBits_natToFixedBits,
          atoms_of_evalTokenStep_single]
        simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq]
        constructor
        · rintro ⟨⟨hk_lt, hq1_cnt⟩, hq1_fl⟩
          refine ⟨hk_lt, ?_⟩
          have hofFn_q1 : List.ofFn q₁ = (List.ofFn q₁).take p.cntWidth ++
              (List.ofFn q₁).drop p.cntWidth := (List.take_append_drop _ _).symm
          have hmk_eq := hofFn_mkState (k₀ + 1) hk_lt stepFl hfl1_len
          rw [hq1_cnt, hq1_fl, ← hmk_eq] at hofFn_q1
          funext i
          have := congrArg (fun l ↦ l.getD i.1 false) hofFn_q1
          simpa [List.getD_eq_getElem?_getD, i.isLt] using this
        · rintro ⟨hk_lt, rfl⟩
          rw [hofFn_mkState (k₀ + 1) hk_lt stepFl hfl1_len,
            List.take_left' (length_natToFixedBits (hbits_le_cw (k₀ + 1) hk_lt)),
            List.drop_left' (length_natToFixedBits (hbits_le_cw (k₀ + 1) hk_lt))]
          exact ⟨⟨hk_lt, rfl⟩, rfl⟩
      have hflags_cons :
          stepFl.zipWith (· && ·) (flagsAfter rest (k₀ + 1)) =
            fl₀.zipWith (· && ·) (flagsAfter (sym :: rest) k₀) := by
        apply List.ext_getElem (by simp [stepFl, flagsAfter, hfl₀])
        intro i h₁ _
        simp only [stepFl, List.length_zipWith, hfl₀, flagsAfter, List.length_map, min_self] at h₁
        simp only [stepFl, List.getElem_zipWith, flagsAfter, List.getElem_map, Bool.and_assoc]
        congr 1
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        constructor
        · rintro ⟨h0, hrest⟩ idx hidx
          rcases idx with _ | idx
          · exact h0
          · have hidx' : idx < rest.length := by simpa using hidx
            have h := hrest idx hidx'
            rwa [show k₀ + 1 + idx = k₀ + (idx + 1) by omega] at h
        · intro hall
          refine ⟨hall 0 (by simp), fun idx hidx ↦ ?_⟩
          have h := hall (idx + 1) (by simp [hidx])
          rwa [show k₀ + (idx + 1) = k₀ + 1 + idx by omega] at h
      constructor
      · intro hrun
        obtain ⟨q₁, ht, hrest⟩ := SuccinctNFA.runFrom_cons_iff.mp hrun
        obtain ⟨hk_lt, rfl⟩ := (hstep_iff q₁).mp ht
        obtain ⟨hbound, hqf⟩ := (ih (k₀ + 1) stepFl qf hk_lt hfl1_len).mp hrest
        simp only [List.length_cons]
        refine ⟨by omega, ?_⟩
        rw [hqf, hflags_cons]
        congr 1
        omega
      · simp only [List.length_cons]
        rintro ⟨hbound, rfl⟩
        have hk_lt : k₀ < p.width := by omega
        refine .cons ((hstep_iff _).mpr ⟨hk_lt, rfl⟩) ?_
        apply (ih (k₀ + 1) stepFl _ hk_lt hfl1_len).mpr
        refine ⟨by omega, ?_⟩
        rw [hflags_cons]
        congr 1
        omega
  have hinit_iff (q₀ : BitString p.stateWidth) :
      (M p).IsInitial q₀ ↔ q₀ = mkState 0 (List.replicate p.formula.eqAtoms.length true) := by
    rw [SuccinctNFA.isInitial_iff]; dsimp only [M]
    rw [hCi_e p q₀]
    simp only [initPred, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, hf⟩
      have hofFn : List.ofFn q₀ = natToFixedBits p.cntWidth 0 ++
          List.replicate p.formula.eqAtoms.length true := by
        rw [← hc, ← hf, List.take_append_drop]
      rw [← hofFn_mkState 0 (Nat.zero_le _) _ (by simp)] at hofFn
      funext i
      have := congrArg (fun l ↦ l.getD i.1 false) hofFn
      simpa [List.getD_eq_getElem?_getD, i.isLt] using this
    · rintro rfl
      rw [hofFn_mkState 0 (Nat.zero_le _) _ (by simp),
        List.take_left' (length_natToFixedBits (hbits_le_cw 0 (Nat.zero_le _))),
        List.drop_left' (length_natToFixedBits (hbits_le_cw 0 (Nat.zero_le _)))]
      exact ⟨rfl, rfl⟩
  have heval_word_iff (hlen : w.length = p.width) :
      evalFormulaOnFlags p.formula
        ((List.replicate p.formula.eqAtoms.length true).zipWith (· && ·) (flagsAfter w 0)) =
        p.formula.eval p.width (wordAssignment p w) := by
    have hzip_rep : (List.replicate p.formula.eqAtoms.length true).zipWith (· && ·)
        (flagsAfter w 0) = flagsAfter w 0 := by
      apply List.ext_getElem (by simp [flagsAfter])
      intro i _ _; simp [flagsAfter]
    rw [hzip_rep, evalFormulaOnFlags_map]
    have hget_word (j : ℕ) (hj : j < p.width) (v : ℕ) (hv : v < p.numVars) :
        (wordAssignment p w v).getLsbD j =
          (List.ofFn (w[j]'(hj.trans_eq hlen.symm))).getD v false := by
      unfold wordAssignment
      simp only [hv, ↓reduceDIte, BitString.getLsbD_equivBitVec _ ⟨j, hj⟩]
      simp [List.getD_eq_getElem?_getD, hj.trans_eq hlen.symm, hv]
    have hform_eq : ∀ ψ : BVFormula, ψ.varBound ≤ p.numVars →
        ψ.evalByAtomPred (fun atom ↦
          decide (∀ (idx : ℕ) (hidx : idx < w.length),
            atom.1.evalBit (fun v ↦ (List.ofFn (w[idx]'hidx)).getD v false) (0 + idx) =
              atom.2.evalBit (fun v ↦ (List.ofFn (w[idx]'hidx)).getD v false) (0 + idx))) =
          ψ.eval p.width (wordAssignment p w) := by
      intro ψ
      induction ψ with
      | eq t₁ t₂ =>
        intro hvb
        simp only [BVFormula.varBound_eq, max_le_iff] at hvb
        simp only [BVFormula.evalByAtomPred, BVFormula.eval_eq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, BVTerm.eval_eq_iff_forall_bit]
        simp only [Nat.zero_add]
        constructor
        · intro hall j hj
          have hjw : j < w.length := hj.trans_eq hlen.symm
          rw [evalBit_congr_vars j (t := t₁) (fun v hv ↦ hget_word j hj v (hv.trans_le hvb.1)),
            evalBit_congr_vars j (t := t₂) (fun v hv ↦ hget_word j hj v (hv.trans_le hvb.2))]
          exact hall j hjw
        · intro hall j hjw
          have hj : j < p.width := hjw.trans_eq hlen
          have hspec := hall j hj
          rwa [evalBit_congr_vars j (t := t₁) (fun v hv ↦ hget_word j hj v (hv.trans_le hvb.1)),
            evalBit_congr_vars j (t := t₂) (fun v hv ↦ hget_word j hj v (hv.trans_le hvb.2))]
              at hspec
      | not _ ih => intro hvb; simp only [BVFormula.evalByAtomPred, BVFormula.eval_not, ih hvb]
      | and _ _ ih₁ ih₂ =>
        intro hvb
        simp only [BVFormula.varBound_and, max_le_iff] at hvb
        simp only [BVFormula.evalByAtomPred, BVFormula.eval_and, ih₁ hvb.1, ih₂ hvb.2]
    exact hform_eq p.formula hvars
  constructor
  · rintro ⟨q₀, qf, hi, hr, ha⟩
    rw [hinit_iff] at hi
    subst hi
    obtain ⟨hw_le, rfl⟩ := (hrun_iff w 0 _ qf (Nat.zero_le _) (by simp)).mp hr
    simp only [Nat.zero_add] at hw_le ha ⊢
    rw [SuccinctNFA.isAccepting_iff] at ha; dsimp only [M] at ha
    rw [hCa_e p _] at ha
    dsimp only [accPred] at ha
    rw [hofFn_mkState w.length hw_le _ (by simp [flagsAfter]),
      List.take_left' (length_natToFixedBits (hbits_le_cw w.length hw_le)),
      List.drop_left' (length_natToFixedBits (hbits_le_cw w.length hw_le))] at ha
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    have hw_eq : w.length = p.width := by
      have := congrArg ofBits ha.1
      rwa [ofBits_natToFixedBits, ofBits_natToFixedBits] at this
    refine ⟨hw_eq, ?_⟩
    rw [← heval_word_iff hw_eq]
    exact ha.2
  · rintro ⟨hw_eq, heval⟩
    let q₀ := mkState 0 (List.replicate p.formula.eqAtoms.length true)
    let fl_f := (List.replicate p.formula.eqAtoms.length true).zipWith (· && ·) (flagsAfter w 0)
    let qf := mkState p.width fl_f
    refine ⟨q₀, qf, (hinit_iff q₀).mpr rfl, ?_, ?_⟩
    · apply (hrun_iff w 0 _ qf (Nat.zero_le _) (by simp)).mpr
      simp [hw_eq, qf, fl_f]
    · rw [SuccinctNFA.isAccepting_iff]; dsimp only [M]
      rw [hCa_e p qf]
      dsimp only [accPred, qf]
      rw [hofFn_mkState p.width le_rfl fl_f (by simp [fl_f, flagsAfter]),
        List.take_left' (length_natToFixedBits (hbits_le_cw p.width le_rfl)),
        List.drop_left' (length_natToFixedBits (hbits_le_cw p.width le_rfl))]
      simp only [beq_self_eq_true, Bool.true_and, fl_f]
      rwa [heval_word_iff hw_eq]

-- Non-vacuity witness: concrete 2-bit `BVAutomatonInput` satisfied by `[true, false]`.
example :
    let p : BVAutomatonInput := ⟨.eq (.var 0) (.const 1), 1, 2⟩
    let w : List (BitString 1) := [fun _ ↦ true, fun _ ↦ false]
    w.length = p.width ∧ p.formula.eval p.width (wordAssignment p w) = true := by
  decide

end BitVectorLogic

end CslibFrontier
