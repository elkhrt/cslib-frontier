/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Computability.Complexity.BitVectorLogic
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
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
# Slice-Compression Small-Model Property and `NP`-Completeness of Bitwise `BVSAT`

This module proves that fixed-size bitwise bit-vector satisfiability
(`CslibFrontier.BitVectorLogic.BVSAT`) is `NP`-complete under polynomial-time many-one reductions
under
standard Lean axioms, even when both the bit-width `width ≥ 1` and all constant literals
`0 ≤ c < 2 ^ width` are encoded in binary (so `width` may be exponential in the encoded instance
size):

1. **Variable compaction (`compactVars`)**: active variable indices in `φ` are remapped to their
   first-occurrence positions in `φ.tokens.map Token.arg`, bounding variable indices by
   `φ.tokens.length` without changing satisfiability or constant sizes.
2. **Exact slice-compression small-model theorem (`satisfiable_iff_compressed`)**: any satisfying
   `BitVec width` assignment compresses to at most `prefixCount I + tailCount I` bit-slices
   (retaining the low-order bit positions below `maxConstSize` together with at most one tail
   witness slice per falsified equality atom plus one padding slice), and conversely any such
   compressed slice sequence expands to a genuine `BitVec width` model.
3. **`NP`-membership, `NP`-hardness, and `NP`-completeness (`bvsat_mem_NP`, `bvsat_npHard`,
   `bvsat_npComplete`)**: compressed witnesses yield a polynomial-time `NP` verifier, while
   `ThreeSAT` reduces in polynomial time to `BVSAT` at bit-width `1`.

## Main definitions

* `CslibFrontier.BitVectorLogic.BVTerm.relabel`, `CslibFrontier.BitVectorLogic.BVFormula.relabel`,
  `CslibFrontier.BitVectorLogic.compactVars`: variable-index compaction.
* `CslibFrontier.BitVectorLogic.prefixCount`, `CslibFrontier.BitVectorLogic.tailCount`,
  `CslibFrontier.BitVectorLogic.compressedSlices`: compressed tagged bit-slice lists.

## Main results

* `CslibFrontier.BitVectorLogic.satisfiable_iff_compressed`: exact slice-compression
  characterization of
  satisfiability at arbitrary binary bit-widths.
* `CslibFrontier.BitVectorLogic.bvsat_mem_NP`: `BVSAT ∈ NP encBVSATInstance`.
* `CslibFrontier.BitVectorLogic.bvsat_npHard`: `NPHard encBVSATInstance BVSAT`.
* `CslibFrontier.BitVectorLogic.bvsat_npComplete`: `NPComplete encBVSATInstance BVSAT`.
-/

public section

namespace CslibFrontier

namespace BitVectorLogic

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Relabel variable indices in a `BVTerm` along `f : ℕ → ℕ`. -/
@[expose] def BVTerm.relabel (f : ℕ → ℕ) : BVTerm → BVTerm
  | .var idx => .var (f idx)
  | .const val => .const val
  | .bitNot t => .bitNot (t.relabel f)
  | .bitAnd t₁ t₂ => .bitAnd (t₁.relabel f) (t₂.relabel f)
  | .bitOr t₁ t₂ => .bitOr (t₁.relabel f) (t₂.relabel f)

/-- Relabel variable indices in a `BVFormula` along `f : ℕ → ℕ`. -/
@[expose] def BVFormula.relabel (f : ℕ → ℕ) : BVFormula → BVFormula
  | .eq t₁ t₂ => .eq (t₁.relabel f) (t₂.relabel f)
  | .not φ => .not (φ.relabel f)
  | .and φ₁ φ₂ => .and (φ₁.relabel f) (φ₂.relabel f)

private lemma eval_relabel_term (f : ℕ → ℕ) (w : ℕ) (σ : ℕ → BitVec w) (t : BVTerm) :
    (t.relabel f).eval w σ = t.eval w (σ ∘ f) := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | bitNot _ ih => simp [BVTerm.relabel, ih]
  | bitAnd _ _ ih₁ ih₂ => simp [BVTerm.relabel, ih₁, ih₂]
  | bitOr _ _ ih₁ ih₂ => simp [BVTerm.relabel, ih₁, ih₂]

private lemma eval_relabel_formula (f : ℕ → ℕ) (w : ℕ) (σ : ℕ → BitVec w) (φ : BVFormula) :
    (φ.relabel f).eval w σ = φ.eval w (σ ∘ f) := by
  induction φ with
  | eq t₁ t₂ => simp [BVFormula.relabel, eval_relabel_term]
  | not _ ih => simp [BVFormula.relabel, ih]
  | and _ _ ih₁ ih₂ => simp [BVFormula.relabel, ih₁, ih₂]

private lemma tokens_relabel_term (f : ℕ → ℕ) (t : BVTerm) :
    (t.relabel f).tokens =
      t.tokens.map (fun tok ↦ if tok.tag == .var then ⟨.var, f tok.arg⟩ else tok) := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | bitNot _ ih => simp [BVTerm.relabel, ih]
  | bitAnd _ _ ih₁ ih₂ => simp [BVTerm.relabel, ih₁, ih₂]
  | bitOr _ _ ih₁ ih₂ => simp [BVTerm.relabel, ih₁, ih₂]

private lemma tokens_relabel_formula (f : ℕ → ℕ) (φ : BVFormula) :
    (φ.relabel f).tokens =
      φ.tokens.map (fun tok ↦ if tok.tag == .var then ⟨.var, f tok.arg⟩ else tok) := by
  induction φ with
  | eq t₁ t₂ => simp [BVFormula.relabel, tokens_relabel_term]
  | not _ ih => simp [BVFormula.relabel, ih]
  | and _ _ ih₁ ih₂ => simp [BVFormula.relabel, ih₁, ih₂]

private lemma maxConstSize_relabel_term (f : ℕ → ℕ) (t : BVTerm) :
    (t.relabel f).maxConstSize = t.maxConstSize := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | bitNot _ ih => exact ih
  | bitAnd _ _ ih₁ ih₂ => simp [BVTerm.relabel, ih₁, ih₂]
  | bitOr _ _ ih₁ ih₂ => simp [BVTerm.relabel, ih₁, ih₂]

private lemma maxConstSize_relabel_formula (f : ℕ → ℕ) (φ : BVFormula) :
    (φ.relabel f).maxConstSize = φ.maxConstSize := by
  induction φ with
  | eq t₁ t₂ => simp [BVFormula.relabel, maxConstSize_relabel_term]
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [BVFormula.relabel, ih₁, ih₂]

private lemma length_eqAtoms_relabel (f : ℕ → ℕ) (φ : BVFormula) :
    (φ.relabel f).eqAtoms.length = φ.eqAtoms.length := by
  induction φ with
  | eq _ _ => rfl
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [BVFormula.relabel, ih₁, ih₂]

/-- Compact active variable indices of `φ` into `{0, ..., φ.tokens.length - 1}` by first-occurrence
index in `φ.tokens.map Token.arg`. -/
@[expose] def compactVars (φ : BVFormula) : BVFormula :=
  let V := φ.tokens.map Token.arg
  φ.relabel (fun idx ↦ V.idxOf idx)

@[fun_prop]
theorem computableInPolyTime_compactVars :
    ComputableInPolyTime compactVars encBVFormula encBVFormula := by
  have htokens : ComputableInPolyTime (fun φ : BVFormula ↦ φ.tokens)
      encBVFormula (encList encToken) := computableInPolyTime_formulaTokens
  have hV : ComputableInPolyTime (fun φ : BVFormula ↦ φ.tokens.map Token.arg)
      encBVFormula (encList encNat) := (ComputableInPolyTime.map (by fun_prop)).comp htokens
  have hmap : ComputableInPolyTime
      (fun φ : BVFormula ↦
        φ.tokens.map (fun tok ↦
          if tok.tag == .var then
            (⟨.var, (φ.tokens.map Token.arg).idxOf tok.arg⟩ : Token)
          else tok))
      encBVFormula (encList encToken) := by
    refine mapWithInput htokens ?_
    have hp1 : ComputableInPolyTime (fun p : BVFormula × Token ↦ p.1)
        (encPair encBVFormula encToken) encBVFormula := fst _ _
    have htok : ComputableInPolyTime (fun p : BVFormula × Token ↦ p.2)
        (encPair encBVFormula encToken) encToken := snd _ _
    have htag : ComputableInPolyTime (fun p : BVFormula × Token ↦ p.2.tag)
        (encPair encBVFormula encToken) (encFinEnum TokenTag) := by fun_prop
    have harg : ComputableInPolyTime (fun p : BVFormula × Token ↦ p.2.arg)
        (encPair encBVFormula encToken) encNat := by fun_prop
    have hidx : ComputableInPolyTime
        (fun p : BVFormula × Token ↦ (p.1.tokens.map Token.arg).idxOf p.2.arg)
        (encPair encBVFormula encToken) encNat :=
      unary_to_binary.comp (idxOfWithInput (hV.comp hp1) harg)
    have hvarTok : ComputableInPolyTime
        (fun p : BVFormula × Token ↦
          (⟨.var, (p.1.tokens.map Token.arg).idxOf p.2.arg⟩ : Token))
        (encPair encBVFormula encToken) encToken := by
      have hc : ComputableInPolyTime (fun _ : BVFormula × Token ↦ TokenTag.var)
          (encPair encBVFormula encToken) (encFinEnum TokenTag) := const TokenTag.var
      fun_prop
    have hcond : ComputableInPolyTime (fun p : BVFormula × Token ↦ p.2.tag == .var)
        (encPair encBVFormula encToken) encBool := htag.beq (const TokenTag.var)
    exact ite' hcond hvarTok htok
  exact hmap.of_enc_eq fun φ ↦
    congrArg (encList encToken) (tokens_relabel_formula _ φ)

private lemma satisfiable_compactVars_iff (w : ℕ) (φ : BVFormula) :
    (compactVars φ).Satisfiable w ↔ φ.Satisfiable w := by
  constructor
  · rintro ⟨σ', hσ'⟩
    exact ⟨σ' ∘ (φ.tokens.map Token.arg).idxOf, by rwa [compactVars, eval_relabel_formula] at hσ'⟩
  · rintro ⟨σ, hσ⟩
    let V := φ.tokens.map Token.arg
    refine ⟨fun k ↦ σ (V.getD k 0), ?_⟩
    rw [compactVars, eval_relabel_formula]
    have hterm : ∀ t : BVTerm, (∀ tok ∈ t.tokens, tok ∈ φ.tokens) →
        t.eval w ((fun k ↦ σ (V.getD k 0)) ∘ V.idxOf) = t.eval w σ := by
      intro t
      induction t with
      | var idx =>
        intro ht
        have hmem_tok : (⟨.var, idx⟩ : Token) ∈ φ.tokens := ht _ (by simp)
        have hmem_V : idx ∈ V := List.mem_map_of_mem (f := Token.arg) hmem_tok
        have hlt : V.idxOf idx < V.length := List.idxOf_lt_length_iff.mpr hmem_V
        simp only [BVTerm.eval_var, Function.comp_apply, List.getD_eq_getElem V 0 hlt,
          List.getElem_idxOf hlt]
      | const _ => intro _; rfl
      | bitNot _ ih =>
        intro ht; simp only [BVTerm.eval_bitNot, ih fun tok h ↦ ht tok (by simp [h])]
      | bitAnd _ _ ih₁ ih₂ =>
        intro ht
        simp only [BVTerm.eval_bitAnd, ih₁ fun tok h ↦ ht tok (by simp [h]),
          ih₂ fun tok h ↦ ht tok (by simp [h])]
      | bitOr _ _ ih₁ ih₂ =>
        intro ht
        simp only [BVTerm.eval_bitOr, ih₁ fun tok h ↦ ht tok (by simp [h]),
          ih₂ fun tok h ↦ ht tok (by simp [h])]
    have hform : ∀ ψ : BVFormula, (∀ tok ∈ ψ.tokens, tok ∈ φ.tokens) →
        ψ.eval w ((fun k ↦ σ (V.getD k 0)) ∘ V.idxOf) = ψ.eval w σ := by
      intro ψ
      induction ψ with
      | eq t₁ t₂ =>
        intro hψ
        simp only [BVFormula.eval_eq, hterm t₁ fun tok h ↦ hψ tok (by simp [h]),
          hterm t₂ fun tok h ↦ hψ tok (by simp [h])]
      | not _ ih =>
        intro hψ; simp only [BVFormula.eval_not, ih fun tok h ↦ hψ tok (by simp [h])]
      | and _ _ ih₁ ih₂ =>
        intro hψ
        simp only [BVFormula.eval_and, ih₁ fun tok h ↦ hψ tok (by simp [h]),
          ih₂ fun tok h ↦ hψ tok (by simp [h])]
    rw [hform φ fun _ h ↦ h]
    exact hσ

private lemma varBound_compactVars_le (φ : BVFormula) :
    (compactVars φ).varBound ≤ φ.tokens.length := by
  let V := φ.tokens.map Token.arg
  have hVlen : V.length = φ.tokens.length := List.length_map _
  have hterm : ∀ t : BVTerm, (∀ tok ∈ t.tokens, tok ∈ φ.tokens) →
      (t.relabel V.idxOf).varBound ≤ φ.tokens.length := by
    intro t
    induction t with
    | var idx =>
      intro ht
      have hmem_tok : (⟨.var, idx⟩ : Token) ∈ φ.tokens := ht _ (by simp)
      have hmem_V : idx ∈ V := List.mem_map_of_mem (f := Token.arg) hmem_tok
      have hlt : V.idxOf idx < V.length := List.idxOf_lt_length_iff.mpr hmem_V
      simp only [BVTerm.relabel, BVTerm.varBound_var]
      omega
    | const _ => intro _; exact Nat.zero_le _
    | bitNot _ ih =>
      intro ht; exact ih fun tok h ↦ ht tok (by simp [h])
    | bitAnd _ _ ih₁ ih₂ =>
      intro ht
      exact max_le (ih₁ fun tok h ↦ ht tok (by simp [h]))
        (ih₂ fun tok h ↦ ht tok (by simp [h]))
    | bitOr _ _ ih₁ ih₂ =>
      intro ht
      exact max_le (ih₁ fun tok h ↦ ht tok (by simp [h]))
        (ih₂ fun tok h ↦ ht tok (by simp [h]))
  have hform : ∀ ψ : BVFormula, (∀ tok ∈ ψ.tokens, tok ∈ φ.tokens) →
      (ψ.relabel V.idxOf).varBound ≤ φ.tokens.length := by
    intro ψ
    induction ψ with
    | eq t₁ t₂ =>
      intro hψ
      exact max_le (hterm t₁ fun tok h ↦ hψ tok (by simp [h]))
        (hterm t₂ fun tok h ↦ hψ tok (by simp [h]))
    | not _ ih =>
      intro hψ; exact ih fun tok h ↦ hψ tok (by simp [h])
    | and _ _ ih₁ ih₂ =>
      intro hψ
      exact max_le (ih₁ fun tok h ↦ hψ tok (by simp [h]))
        (ih₂ fun tok h ↦ hψ tok (by simp [h]))
  exact hform φ fun _ h ↦ h

/-- Prefix bit-slice count `min B width` and tail bit-slice count `min (M + 1) (width - P)`
where `B = (encBVFormula φ).length` upper-bounds `φ.maxConstSize` and `M = φ.tokens.length`
upper-bounds `φ.eqAtoms.length`. -/
@[expose] def prefixCount (I : BVSATInstance) : ℕ :=
  min (encBVFormula I.formula).length I.width

/-- Number of high-order witness bit-slices needed beyond `prefixCount I` to distinguish all
inequality atoms of `I.formula`. -/
@[expose] def tailCount (I : BVSATInstance) : ℕ :=
  min (I.formula.tokens.length + 1) (I.width - prefixCount I)

/-- Build the compressed tagged slice list from candidate slices `ws : List (List Bool)`. -/
@[expose] def compressedSlices (I : BVSATInstance) (ws : List (List Bool)) :
    List (List Bool × ℕ) :=
  let P := prefixCount I
  let K := tailCount I
  let B := (encBVFormula I.formula).length
  ((List.range P).map fun j ↦ (ws.getD j [], j)) ++
    ((List.range K).map fun r ↦ (ws.getD (P + r) [], B))

private lemma eval_eq_evalSlices_of_atom_iff {w : ℕ} {σ : ℕ → BitVec w}
    {slices : List (List Bool × ℕ)} {ψ : BVFormula}
    (hatom : ∀ p ∈ ψ.eqAtoms,
      (p.1.eval w σ = p.2.eval w σ) ↔
        (∀ s ∈ slices,
          p.1.evalBit (fun v ↦ s.1.getD v false) s.2 =
            p.2.evalBit (fun v ↦ s.1.getD v false) s.2)) :
    ψ.eval w σ = ψ.evalSlices slices := by
  induction ψ with
  | eq t₁ t₂ =>
    simp only [BVFormula.eval_eq, BVFormula.evalSlices_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact hatom (t₁, t₂) (by simp)
  | not ψ ih =>
    simp only [BVFormula.eval_not, BVFormula.evalSlices_not,
      ih fun p hp ↦ hatom p (by simpa using hp)]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BVFormula.eval_and, BVFormula.evalSlices_and,
      ih₁ fun p hp ↦ hatom p (by simp [hp]),
      ih₂ fun p hp ↦ hatom p (by simp [hp])]

private lemma maxConstSize_atom_le {ψ : BVFormula} {p : BVTerm × BVTerm} (hp : p ∈ ψ.eqAtoms) :
    p.1.maxConstSize ≤ ψ.maxConstSize ∧ p.2.maxConstSize ≤ ψ.maxConstSize := by
  induction ψ with
  | eq t₁ t₂ =>
    simp only [BVFormula.eqAtoms_eq, List.mem_singleton] at hp
    subst hp
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  | not ψ ih => exact ih hp
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BVFormula.eqAtoms_and, List.mem_append] at hp
    rcases hp with h | h
    · obtain ⟨h₁, h₂⟩ := ih₁ h
      exact ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_left _ _)⟩
    · obtain ⟨h₁, h₂⟩ := ih₂ h
      exact ⟨h₁.trans (le_max_right _ _), h₂.trans (le_max_right _ _)⟩

private lemma varBound_atom_le {ψ : BVFormula} {p : BVTerm × BVTerm} (hp : p ∈ ψ.eqAtoms) :
    p.1.varBound ≤ ψ.varBound ∧ p.2.varBound ≤ ψ.varBound := by
  induction ψ with
  | eq t₁ t₂ =>
    simp only [BVFormula.eqAtoms_eq, List.mem_singleton] at hp
    subst hp
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  | not ψ ih => exact ih hp
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BVFormula.eqAtoms_and, List.mem_append] at hp
    rcases hp with h | h
    · obtain ⟨h₁, h₂⟩ := ih₁ h
      exact ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_left _ _)⟩
    · obtain ⟨h₁, h₂⟩ := ih₂ h
      exact ⟨h₁.trans (le_max_right _ _), h₂.trans (le_max_right _ _)⟩

/-- **Exact slice-compression small-model theorem**: for any `I : BVSATInstance`, `I.formula` is
satisfiable at `I.width` if and only if there exists a list `ws : List (List Bool)` of
`prefixCount I + tailCount I` bit-slices (each of length `I.formula.tokens.length`) such that
`evalFormulaOnSlices (compactVars I.formula) (compressedSlices I ws) = true`. -/
theorem satisfiable_iff_compressed (I : BVSATInstance) :
    I.formula.Satisfiable I.width ↔
      ∃ ws : List (List Bool),
        ws.length = prefixCount I + tailCount I ∧
        (∀ w ∈ ws, w.length = I.formula.tokens.length) ∧
        evalFormulaOnSlices (compactVars I.formula) (compressedSlices I ws) = true := by
  classical
  rw [← satisfiable_compactVars_iff]
  set ψ := compactVars I.formula
  set W := I.width
  set B := (encBVFormula I.formula).length
  set Nv := I.formula.tokens.length
  set P := prefixCount I
  set K := tailCount I
  have hB_ge : ψ.maxConstSize ≤ B := by
    dsimp only [ψ, compactVars]
    rw [maxConstSize_relabel_formula]
    exact maxConstSize_le_length_encBVFormula I.formula
  have hM_ge : ψ.eqAtoms.length ≤ Nv := by
    dsimp only [ψ, compactVars]
    rw [length_eqAtoms_relabel]
    exact length_eqAtoms_le_tokens I.formula
  have hvb_le : ψ.varBound ≤ Nv := varBound_compactVars_le I.formula
  constructor
  · rintro ⟨σ, hσ⟩
    let sliceAt (j : ℕ) : List Bool := (List.range Nv).map fun v ↦ (σ v).getLsbD j
    have hslice_getD (j v : ℕ) (hv : v < Nv) : (sliceAt j).getD v false = (σ v).getLsbD j := by
      simp [sliceAt, List.getD_eq_getElem?_getD, hv]
    by_cases hWB : W ≤ B
    · have hP_eq : P = W := Nat.min_eq_right hWB
      have hK_eq : K = 0 := by simp only [K, tailCount]; omega
      let ws := (List.range P).map sliceAt
      refine ⟨ws, by simp [ws, hK_eq], ?_, ?_⟩
      · intro w hw
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
        simp [sliceAt]
      · rw [evalFormulaOnSlices_eq, ← hσ]
        symm
        apply eval_eq_evalSlices_of_atom_iff
        intro ⟨t₁, t₂⟩ hp
        obtain ⟨hvb₁, hvb₂⟩ := varBound_atom_le hp
        rw [BVTerm.eval_eq_iff_forall_bit]
        simp only [compressedSlices, K, hK_eq, List.range_zero, List.map_nil, List.append_nil,
          List.mem_map, List.mem_range]
        constructor
        · rintro hall _ ⟨j, hj, rfl⟩
          have hjP : j < P := hj
          have hj_ws : ws.getD j [] = sliceAt j := by
            rw [List.getD_eq_getElem _ _ (by simp [ws, hjP]), List.getElem_map, List.getElem_range]
          rw [hj_ws,
            evalBit_congr_vars j (t := t₁)
              (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₁.trans hvb_le))),
            evalBit_congr_vars j (t := t₂)
              (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₂.trans hvb_le)))]
          exact hall j (hjP.trans_eq hP_eq)
        · intro hall j hj
          have hjP : j < P := hj.trans_eq hP_eq.symm
          have hspec := hall (ws.getD j [], j) ⟨j, hjP, rfl⟩
          have hj_ws : ws.getD j [] = sliceAt j := by
            rw [List.getD_eq_getElem _ _ (by simp [ws, hjP]), List.getElem_map, List.getElem_range]
          rw [hj_ws,
            evalBit_congr_vars j (t := t₁)
              (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₁.trans hvb_le))),
            evalBit_congr_vars j (t := t₂)
              (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₂.trans hvb_le)))] at hspec
          exact hspec
    · push Not at hWB
      have hP_eq : P = B := Nat.min_eq_left hWB.le
      let pickIdx (p : BVTerm × BVTerm) : ℕ :=
        if h : ∃ j, B ≤ j ∧ j < W ∧
            p.1.evalBit (fun v ↦ (σ v).getLsbD j) j ≠ p.2.evalBit (fun v ↦ (σ v).getLsbD j) j
        then h.choose else B
      have hpick_range (p : BVTerm × BVTerm) : B ≤ pickIdx p ∧ pickIdx p < W := by
        dsimp only [pickIdx]
        split_ifs with h
        · exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
        · exact ⟨le_rfl, hWB⟩
      let tailIdxs : List ℕ :=
        if W - B ≤ Nv + 1 then
          (List.range K).map (B + ·)
        else
          (ψ.eqAtoms.map pickIdx) ++ List.replicate (K - ψ.eqAtoms.length) B
      have htail_len : tailIdxs.length = K := by
        dsimp only [tailIdxs]
        split_ifs with hsmall
        · simp
        · have hK_eq : K = Nv + 1 := by simp only [K, tailCount, P, hP_eq]; omega
          simp only [List.length_append, List.length_map, List.length_replicate]
          omega
      have htail_in_BW : ∀ idx ∈ tailIdxs, B ≤ idx ∧ idx < W := by
        intro idx hmem
        dsimp only [tailIdxs] at hmem
        split_ifs at hmem with hsmall
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
          have hr' : r < K := List.mem_range.mp hr
          have hK_le : K ≤ W - B := by
            simp only [K, tailCount, P, hP_eq]
            exact Nat.min_le_right _ _
          omega
        · rcases List.mem_append.mp hmem with hm | hm
          · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
            exact hpick_range p
          · rw [List.eq_of_mem_replicate hm]
            exact ⟨le_rfl, hWB⟩
      let ws : List (List Bool) := ((List.range B).map sliceAt) ++ (tailIdxs.map sliceAt)
      have hws_len : ws.length = P + K := by simp [ws, hP_eq, htail_len]
      have hws_tail (r : ℕ) (hrK : r < K) :
          ws.getD (B + r) [] = sliceAt (tailIdxs[r]'(hrK.trans_eq htail_len.symm)) := by
        have hlen1 : ((List.range B).map sliceAt).length = B := by simp
        rw [List.getD_eq_getElem _ _
            (by simp only [ws, List.length_append, hlen1, List.length_map, htail_len]; omega),
          List.getElem_append_right (by omega)]
        simp [hlen1]
      refine ⟨ws, hws_len, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with h | h <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp [sliceAt])
      · rw [evalFormulaOnSlices_eq, ← hσ]
        symm
        apply eval_eq_evalSlices_of_atom_iff
        intro ⟨t₁, t₂⟩ hp
        obtain ⟨hmc₁, hmc₂⟩ := maxConstSize_atom_le hp
        obtain ⟨hvb₁, hvb₂⟩ := varBound_atom_le hp
        rw [BVTerm.eval_eq_iff_forall_bit]
        simp only [compressedSlices, P, B, hP_eq]
        constructor
        · intro hall s hs
          rcases List.mem_append.mp hs with hs_pre | hs_tail
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs_pre
            have hjB : j < B := List.mem_range.mp hj
            have hget : ws.getD j [] = sliceAt j := by
              rw [List.getD_eq_getElem _ _
                  (by simp only [ws, List.length_append, List.length_map,
                    List.length_range]; omega),
                List.getElem_append_left (by simp [hjB]), List.getElem_map, List.getElem_range]
            rw [hget,
              evalBit_congr_vars j (t := t₁)
                (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₁.trans hvb_le))),
              evalBit_congr_vars j (t := t₂)
                (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₂.trans hvb_le)))]
            exact hall j (hjB.trans hWB)
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs_tail
            have hrK : r < K := List.mem_range.mp hr
            let idx := tailIdxs[r]'(hrK.trans_eq htail_len.symm)
            have hget : ws.getD (B + r) [] = sliceAt idx := hws_tail r hrK
            obtain ⟨hB_idx, hidx_W⟩ := htail_in_BW idx (List.getElem_mem _)
            rw [hget,
              evalBit_congr_vars B (t := t₁)
                (fun v hv ↦ hslice_getD idx v (hv.trans_le (hvb₁.trans hvb_le))),
              evalBit_congr_vars B (t := t₂)
                (fun v hv ↦ hslice_getD idx v (hv.trans_le (hvb₂.trans hvb_le))),
              BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₁) _ (hmc₁.trans hB_ge)
                ((hmc₁.trans hB_ge).trans hB_idx),
              BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₂) _ (hmc₂.trans hB_ge)
                ((hmc₂.trans hB_ge).trans hB_idx)]
            exact hall idx hidx_W
        · intro hall j hjW
          by_cases hjB : j < B
          · have hmem : (ws.getD j [], j) ∈
                ((List.range B).map fun i ↦ (ws.getD i [], i)) ++
                  ((List.range K).map fun r ↦ (ws.getD (B + r) [], B)) :=
              List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hjB, rfl⟩)
            have hspec := hall _ hmem
            have hget : ws.getD j [] = sliceAt j := by
              rw [List.getD_eq_getElem _ _
                  (by simp only [ws, List.length_append, List.length_map,
                    List.length_range]; omega),
                List.getElem_append_left (by simp [hjB]), List.getElem_map, List.getElem_range]
            rw [hget,
              evalBit_congr_vars j (t := t₁)
                (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₁.trans hvb_le))),
              evalBit_congr_vars j (t := t₂)
                (fun v hv ↦ hslice_getD j v (hv.trans_le (hvb₂.trans hvb_le)))] at hspec
            exact hspec
          · push Not at hjB
            by_contra hneq
            have hex : ∃ j', B ≤ j' ∧ j' < W ∧
                t₁.evalBit (fun v ↦ (σ v).getLsbD j') j' ≠
                  t₂.evalBit (fun v ↦ (σ v).getLsbD j') j' := ⟨j, hjB, hjW, hneq⟩
            have hidx_mem : ∃ r : ℕ, ∃ hr : r < K,
                ∃ j_wit : ℕ, B ≤ j_wit ∧ j_wit < W ∧
                  tailIdxs[r]'(hr.trans_eq htail_len.symm) = j_wit ∧
                  t₁.evalBit (fun v ↦ (σ v).getLsbD j_wit) j_wit ≠
                    t₂.evalBit (fun v ↦ (σ v).getLsbD j_wit) j_wit := by
              by_cases hsmall : W - B ≤ Nv + 1
              · have hK_eq : K = W - B := by simp only [K, tailCount, P, hP_eq]; omega
                refine ⟨j - B, by omega, j, hjB, hjW, ?_, hneq⟩
                simp [tailIdxs, hsmall]
                omega
              · have hmem_pick : pickIdx (t₁, t₂) ∈ tailIdxs := by
                  simp only [tailIdxs, hsmall, ↓reduceIte, List.mem_append]
                  exact Or.inl (List.mem_map_of_mem hp)
                obtain ⟨r, hr_len, hr_eq⟩ := List.getElem_of_mem hmem_pick
                have hpick_spec : B ≤ pickIdx (t₁, t₂) ∧ pickIdx (t₁, t₂) < W ∧
                    t₁.evalBit (fun v ↦ (σ v).getLsbD (pickIdx (t₁, t₂))) (pickIdx (t₁, t₂)) ≠
                      t₂.evalBit (fun v ↦ (σ v).getLsbD (pickIdx (t₁, t₂))) (pickIdx (t₁, t₂)) := by
                  dsimp only [pickIdx]
                  simp only [hex, ↓reduceDIte]
                  exact hex.choose_spec
                exact ⟨r, hr_len.trans_eq htail_len, pickIdx (t₁, t₂),
                  hpick_spec.1, hpick_spec.2.1, hr_eq, hpick_spec.2.2⟩
            obtain ⟨r, hrK, j_wit, hjwB, _, hr_eq, hjw_neq⟩ := hidx_mem
            have hmem : (ws.getD (B + r) [], B) ∈
                ((List.range B).map fun i ↦ (ws.getD i [], i)) ++
                  ((List.range K).map fun r' ↦ (ws.getD (B + r') [], B)) :=
              List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hrK, rfl⟩)
            have hspec := hall _ hmem
            have hget : ws.getD (B + r) [] = sliceAt j_wit := by
              rw [hws_tail r hrK, hr_eq]
            rw [hget,
              evalBit_congr_vars B (t := t₁)
                (fun v hv ↦ hslice_getD j_wit v (hv.trans_le (hvb₁.trans hvb_le))),
              evalBit_congr_vars B (t := t₂)
                (fun v hv ↦ hslice_getD j_wit v (hv.trans_le (hvb₂.trans hvb_le))),
              BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₁) _ (hmc₁.trans hB_ge)
                ((hmc₁.trans hB_ge).trans hjwB),
              BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₂) _ (hmc₂.trans hB_ge)
                ((hmc₂.trans hB_ge).trans hjwB)] at hspec
            exact hjw_neq hspec
  · rintro ⟨ws, _, _, heval⟩
    rw [evalFormulaOnSlices_eq] at heval
    let mapIdx (j : ℕ) : ℕ :=
      if j < P then j else P + min (j - P) (K - 1)
    let σ (v : ℕ) : BitVec W :=
      BitString.equivBitVec fun j : Fin W ↦ (ws.getD (mapIdx j.1) []).getD v false
    refine ⟨σ, ?_⟩
    rw [← heval]
    apply eval_eq_evalSlices_of_atom_iff
    intro ⟨t₁, t₂⟩ hp
    obtain ⟨hmc₁, hmc₂⟩ := maxConstSize_atom_le hp
    rw [BVTerm.eval_eq_iff_forall_bit]
    have hσ_bit (v j : ℕ) (hj : j < W) :
        (σ v).getLsbD j = (ws.getD (mapIdx j) []).getD v false :=
      BitString.getLsbD_equivBitVec _ ⟨j, hj⟩
    constructor
    · intro hall s hs
      simp only [compressedSlices, List.mem_append, List.mem_map, List.mem_range] at hs
      rcases hs with ⟨j, hjP, rfl⟩ | ⟨r, hrK, rfl⟩
      · change j < P at hjP
        have hjW : j < W := hjP.trans_le (Nat.min_le_right _ _)
        have hmap_j : mapIdx j = j := by simp [mapIdx, hjP]
        simpa only [fun v ↦ hσ_bit v j hjW, hmap_j] using hall j hjW
      · change r < K at hrK
        have hPB : P = B := by
          have : 0 < K := Nat.zero_lt_of_lt hrK
          simp only [K, tailCount, P, prefixCount] at this ⊢
          omega
        have hKW : K ≤ W - B := by simp only [K, tailCount, P, hPB]; exact Nat.min_le_right _ _
        have hjW : B + r < W := by omega
        have hmap_Br : mapIdx (B + r) = P + r := by
          have hnot : ¬B + r < B := by omega
          simp only [mapIdx, hPB, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
            Nat.min_eq_left (by omega : r ≤ K - 1)]
        have hspec := hall (B + r) hjW
        have hget_Br (v : ℕ) :
            (σ v).getLsbD (B + r) = (ws.getD (prefixCount I + r) []).getD v false := by
          rw [hσ_bit v (B + r) hjW, hmap_Br]
        have hB_def : (encBVFormula I.formula).length = B := rfl
        simpa only [hget_Br, hB_def,
          BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₁) _
            ((hmc₁.trans hB_ge).trans (Nat.le_add_right B r)) (hmc₁.trans hB_ge),
          BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₂) _
            ((hmc₂.trans hB_ge).trans (Nat.le_add_right B r)) (hmc₂.trans hB_ge)] using hspec
    · intro hall j hjW
      by_cases hjP : j < P
      · have hmap_j : mapIdx j = j := by simp [mapIdx, hjP]
        have hmem : (ws.getD j [], j) ∈ compressedSlices I ws := by
          simp only [compressedSlices, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl ⟨j, hjP, rfl⟩
        simpa only [fun v ↦ hσ_bit v j hjW, hmap_j] using hall _ hmem
      · push Not at hjP
        have hPB : P = B := by simp only [P, prefixCount] at hjP ⊢; omega
        have hK_pos : 0 < K := by simp only [K, tailCount, P, hPB]; omega
        let r := min (j - P) (K - 1)
        have hrK : r < K := by dsimp only [r]; omega
        have hnot : ¬j < P := not_lt.mpr hjP
        have hmap_j : mapIdx j = P + r := by simp [mapIdx, hnot, r]
        have hmem : (ws.getD (P + r) [], B) ∈ compressedSlices I ws := by
          simp only [compressedSlices, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨r, hrK, rfl⟩
        have hspec := hall _ hmem
        have hjB : B ≤ j := hPB ▸ hjP
        rw [BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₁) _ ((hmc₁.trans hB_ge).trans hjB)
            (hmc₁.trans hB_ge),
          BVTerm.evalBit_eq_of_ge_maxConstSize (t := t₂) _ ((hmc₂.trans hB_ge).trans hjB)
            (hmc₂.trans hB_ge)]
        simpa only [fun v ↦ hσ_bit v j hjW, hmap_j] using hspec

private lemma wellFormed_iff_tokens (I : BVSATInstance) :
    I.WellFormed ↔
      1 ≤ I.width ∧
      ∀ tok ∈ I.formula.tokens, tok.tag = .const → tok.arg.bits.length ≤ I.width := by
  rw [wellFormed_iff_maxConstSize_le]
  have hterm : ∀ t : BVTerm,
      t.maxConstSize ≤ I.width ↔
        ∀ tok ∈ t.tokens, tok.tag = .const → tok.arg.bits.length ≤ I.width := by
    intro t
    induction t with
    | var _ => simp
    | const c => simp [Nat.size_eq_bits_len]
    | bitNot t ih =>
      simp only [BVTerm.maxConstSize_bitNot, ih, BVTerm.tokens_bitNot, List.mem_append,
        List.mem_singleton]
      exact ⟨fun h tok ht hc ↦ ht.elim (fun hm ↦ h tok hm hc) (fun he ↦ by subst he; cases hc),
        fun h tok ht hc ↦ h tok (Or.inl ht) hc⟩
    | bitAnd t₁ t₂ ih₁ ih₂ =>
      simp only [BVTerm.maxConstSize_bitAnd, max_le_iff, ih₁, ih₂, BVTerm.tokens_bitAnd,
        List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ tok ht hc ↦
          ht.elim (fun hm ↦ hm.elim (fun m1 ↦ h₁ tok m1 hc) (fun m2 ↦ h₂ tok m2 hc))
            (fun he ↦ by subst he; cases hc),
        fun h ↦ ⟨fun tok ht hc ↦ h tok (Or.inl (Or.inl ht)) hc,
          fun tok ht hc ↦ h tok (Or.inl (Or.inr ht)) hc⟩⟩
    | bitOr t₁ t₂ ih₁ ih₂ =>
      simp only [BVTerm.maxConstSize_bitOr, max_le_iff, ih₁, ih₂, BVTerm.tokens_bitOr,
        List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ tok ht hc ↦
          ht.elim (fun hm ↦ hm.elim (fun m1 ↦ h₁ tok m1 hc) (fun m2 ↦ h₂ tok m2 hc))
            (fun he ↦ by subst he; cases hc),
        fun h ↦ ⟨fun tok ht hc ↦ h tok (Or.inl (Or.inl ht)) hc,
          fun tok ht hc ↦ h tok (Or.inl (Or.inr ht)) hc⟩⟩
  have hform : ∀ φ : BVFormula,
      φ.maxConstSize ≤ I.width ↔
        ∀ tok ∈ φ.tokens, tok.tag = .const → tok.arg.bits.length ≤ I.width := by
    intro φ
    induction φ with
    | eq t₁ t₂ =>
      simp only [BVFormula.maxConstSize_eq, max_le_iff, hterm, BVFormula.tokens_eq,
        List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ tok ht hc ↦
          ht.elim (fun hm ↦ hm.elim (fun m1 ↦ h₁ tok m1 hc) (fun m2 ↦ h₂ tok m2 hc))
            (fun he ↦ by subst he; cases hc),
        fun h ↦ ⟨fun tok ht hc ↦ h tok (Or.inl (Or.inl ht)) hc,
          fun tok ht hc ↦ h tok (Or.inl (Or.inr ht)) hc⟩⟩
    | not φ ih =>
      simp only [BVFormula.maxConstSize_not, ih, BVFormula.tokens_not, List.mem_append,
        List.mem_singleton]
      exact ⟨fun h tok ht hc ↦ ht.elim (fun hm ↦ h tok hm hc) (fun he ↦ by subst he; cases hc),
        fun h tok ht hc ↦ h tok (Or.inl ht) hc⟩
    | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [BVFormula.maxConstSize_and, max_le_iff, ih₁, ih₂, BVFormula.tokens_and,
        List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ tok ht hc ↦
          ht.elim (fun hm ↦ hm.elim (fun m1 ↦ h₁ tok m1 hc) (fun m2 ↦ h₂ tok m2 hc))
            (fun he ↦ by subst he; cases hc),
        fun h ↦ ⟨fun tok ht hc ↦ h tok (Or.inl (Or.inl ht)) hc,
          fun tok ht hc ↦ h tok (Or.inl (Or.inr ht)) hc⟩⟩
  rw [hform]

private lemma evalSlices_compressed_congr (I : BVSATInstance) (ws ws' : List (List Bool))
    (hws'_eq : ∀ idx < prefixCount I + tailCount I, ∀ v < I.formula.tokens.length,
      (ws'.getD idx []).getD v false = (ws.getD idx []).getD v false)
    (ψ : BVFormula) (hvb : ψ.varBound ≤ I.formula.tokens.length) :
    ψ.evalSlices (compressedSlices I ws) = ψ.evalSlices (compressedSlices I ws') := by
  induction ψ with
  | eq t₁ t₂ =>
    simp only [BVFormula.varBound_eq, max_le_iff] at hvb
    simp only [BVFormula.evalSlices_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [compressedSlices, List.mem_append, List.mem_map, List.mem_range]
    constructor <;> intro hall s hs
    · rcases hs with ⟨j, hj, rfl⟩ | ⟨r, hr, rfl⟩
      · rw [evalBit_congr_vars j (t := t₁)
            (fun v hv ↦ hws'_eq j (by omega) v (hv.trans_le hvb.1)),
          evalBit_congr_vars j (t := t₂)
            (fun v hv ↦ hws'_eq j (by omega) v (hv.trans_le hvb.2))]
        exact hall _ (Or.inl ⟨j, hj, rfl⟩)
      · rw [evalBit_congr_vars _ (t := t₁)
            (fun v hv ↦ hws'_eq (prefixCount I + r) (by omega) v (hv.trans_le hvb.1)),
          evalBit_congr_vars _ (t := t₂)
            (fun v hv ↦ hws'_eq (prefixCount I + r) (by omega) v (hv.trans_le hvb.2))]
        exact hall _ (Or.inr ⟨r, hr, rfl⟩)
    · rcases hs with ⟨j, hj, rfl⟩ | ⟨r, hr, rfl⟩
      · rw [← evalBit_congr_vars j (t := t₁)
            (fun v hv ↦ hws'_eq j (by omega) v (hv.trans_le hvb.1)),
          ← evalBit_congr_vars j (t := t₂)
            (fun v hv ↦ hws'_eq j (by omega) v (hv.trans_le hvb.2))]
        exact hall _ (Or.inl ⟨j, hj, rfl⟩)
      · rw [← evalBit_congr_vars _ (t := t₁)
            (fun v hv ↦ hws'_eq (prefixCount I + r) (by omega) v (hv.trans_le hvb.1)),
          ← evalBit_congr_vars _ (t := t₂)
            (fun v hv ↦ hws'_eq (prefixCount I + r) (by omega) v (hv.trans_le hvb.2))]
        exact hall _ (Or.inr ⟨r, hr, rfl⟩)
  | not _ ih => simp [ih hvb]
  | and _ _ ih₁ ih₂ =>
    simp only [BVFormula.varBound_and, max_le_iff] at hvb
    simp [ih₁ hvb.1, ih₂ hvb.2]

/-- **`BVSAT` belongs to `NP`**: a nondeterministic polynomial-time
verifier checks `WellFormed` and evaluates `compactVars I.formula` on `compressedSlices I ws`.
-/
theorem bvsat_mem_NP : BVSAT ∈ NP encBVSATInstance := by
  let wfCheck (I : BVSATInstance) : Bool :=
    decide (1 ≤ I.width) &&
      I.formula.tokens.all fun tok ↦
        if tok.tag == .const then decide (tok.arg.bits.length ≤ I.width) else true
  have hwf_poly : ComputableInPolyTime wfCheck encBVSATInstance encBool := by
    have hw : ComputableInPolyTime BVSATInstance.width encBVSATInstance encNat := by fun_prop
    have hφ : ComputableInPolyTime BVSATInstance.formula encBVSATInstance encBVFormula := by
      fun_prop
    have h1 := binary_le' (const 1) hw
    have hall : ComputableInPolyTime
        (fun I : BVSATInstance ↦
          I.formula.tokens.all fun tok ↦
            if tok.tag == .const then decide (tok.arg.bits.length ≤ I.width) else true)
        encBVSATInstance encBool := by
      refine allWithInput (computableInPolyTime_formulaTokens.comp hφ) ?_
      have hp1 : ComputableInPolyTime (fun q : BVSATInstance × Token ↦ q.1)
          (encPair encBVSATInstance encToken) encBVSATInstance := fst _ _
      have htag : ComputableInPolyTime (fun q : BVSATInstance × Token ↦ q.2.tag)
          (encPair encBVSATInstance encToken) (encFinEnum TokenTag) := by fun_prop
      have harg : ComputableInPolyTime (fun q : BVSATInstance × Token ↦ q.2.arg)
          (encPair encBVSATInstance encToken) encNat := by fun_prop
      have hbits_len : ComputableInPolyTime
          (fun q : BVSATInstance × Token ↦ q.2.arg.bits.length)
          (encPair encBVSATInstance encToken) encNat :=
        unary_to_binary.comp (length_bits.comp (natBits.comp harg))
      exact ite' (htag.beq (const TokenTag.const))
        (binary_le' hbits_len (hw.comp hp1)) (const true)
    exact (bool_and' h1 hall).of_enc_eq fun I ↦
      congrArg encBool (by dsimp only [wfCheck, Function.comp_apply])
  have hcs_poly : ComputableInPolyTime
      (fun p : BVSATInstance × List (List Bool) ↦ compressedSlices p.1 p.2)
      (encPair encBVSATInstance (encList encBits))
      (encList (encPair encBits encNat)) := by
    let encIn := encPair encBVSATInstance (encList encBits)
    have hI : ComputableInPolyTime (fun p : BVSATInstance × List (List Bool) ↦ p.1)
        encIn encBVSATInstance := fst _ _
    have hws : ComputableInPolyTime (fun p : BVSATInstance × List (List Bool) ↦ p.2)
        encIn (encList encBits) := snd _ _
    have hw : ComputableInPolyTime (fun p : BVSATInstance × List (List Bool) ↦ p.1.width)
        encIn encNat := (by fun_prop : ComputableInPolyTime BVSATInstance.width _ _).comp hI
    have hφ : ComputableInPolyTime (fun p : BVSATInstance × List (List Bool) ↦ p.1.formula)
        encIn encBVFormula := (by fun_prop : ComputableInPolyTime BVSATInstance.formula _ _).comp hI
    have hB_u : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦ (encBVFormula p.1.formula).length)
        encIn encUnary := (encoding_length encBVFormula).comp hφ
    have hP_u : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦
          min (encBVFormula p.1.formula).length p.1.width)
        encIn encUnary := binary_min_unary' hB_u hw
    have htok_len : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦ p.1.formula.tokens.length + 1)
        encIn encUnary :=
      unary_add' ((length_list encToken).comp (computableInPolyTime_formulaTokens.comp hφ))
        (const 1)
    have hK_u : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦
          min (p.1.formula.tokens.length + 1)
            (p.1.width - min (encBVFormula p.1.formula).length p.1.width))
        encIn encUnary :=
      binary_min_unary' htok_len (binary_sub' hw (unary_to_binary.comp hP_u))
    have hgetWs {idx : (BVSATInstance × List (List Bool)) × ℕ → ℕ}
        (hidx : ComputableInPolyTime idx (encPair encIn encUnary) encUnary) :
        ComputableInPolyTime
          (fun q : (BVSATInstance × List (List Bool)) × ℕ ↦ q.1.2.getD (idx q) [])
          (encPair encIn encUnary) encBits :=
      listGetDWithInput (hws.comp (fst _ _)) hidx []
    have hpart1 : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦
          (List.range (min (encBVFormula p.1.formula).length p.1.width)).map
            fun j ↦ (p.2.getD j [], j))
        encIn (encList (encPair encBits encNat)) :=
      mapWithInput (range.comp hP_u)
        ((hgetWs (snd _ _)).prod (unary_to_binary.comp (snd _ _)))
    have hpart2 : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦
          (List.range
              (min (p.1.formula.tokens.length + 1)
                (p.1.width - min (encBVFormula p.1.formula).length p.1.width))).map
            fun r ↦ (p.2.getD (min (encBVFormula p.1.formula).length p.1.width + r) [],
              (encBVFormula p.1.formula).length))
        encIn (encList (encPair encBits encNat)) :=
      mapWithInput (range.comp hK_u)
        ((hgetWs (unary_add' (hP_u.comp (fst _ _)) (snd _ _))).prod
          (unary_to_binary.comp (hB_u.comp (fst _ _))))
    exact ((listAppend (encPair encBits encNat)).comp (hpart1.prod hpart2)).of_enc_eq fun p ↦
      congrArg (encList (encPair encBits encNat))
        (by dsimp only [compressedSlices, prefixCount, tailCount, Function.comp_apply])
  let checkBVSAT (p : BVSATInstance × List (List Bool)) : Bool :=
    wfCheck p.1 && evalFormulaOnSlices (compactVars p.1.formula) (compressedSlices p.1 p.2)
  have hcheck_poly : ComputableInPolyTime checkBVSAT
      (encPair encBVSATInstance (encList encBits)) encBool := by
    have hI : ComputableInPolyTime (fun p : BVSATInstance × List (List Bool) ↦ p.1)
        (encPair encBVSATInstance (encList encBits)) encBVSATInstance := fst _ _
    have hφ : ComputableInPolyTime
        (fun p : BVSATInstance × List (List Bool) ↦ compactVars p.1.formula)
        (encPair encBVSATInstance (encList encBits)) encBVFormula :=
      computableInPolyTime_compactVars.comp
        ((by fun_prop : ComputableInPolyTime BVSATInstance.formula _ _).comp hI)
    exact (bool_and' (hwf_poly.comp hI)
      (computableInPolyTime_evalFormulaOnSlices hφ hcs_poly)).of_enc_eq fun p ↦
      congrArg encBool (by dsimp only [checkBVSAT, Function.comp_apply])
  have hwf_iff (I : BVSATInstance) : wfCheck I = true ↔ I.WellFormed := by
    rw [wellFormed_iff_tokens]
    simp only [wfCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine and_congr_right fun _ ↦ ⟨fun h tok htok hc ↦ ?_, fun h tok htok ↦ ?_⟩
    · simpa [hc] using h tok htok
    · by_cases hc : tok.tag = .const
      · simp [hc, h tok htok hc]
      · simp [hc]
  let certPoly : Polynomial ℕ := (2 * Polynomial.X + 2) * (2 * Polynomial.X + 2)
  refine mem_NP_of_check (p := certPoly) (.list .bits) hcheck_poly
    (fun I ws h ↦ ?_) (fun I ⟨hWF, hSat⟩ ↦ ?_)
  · simp only [checkBVSAT, Bool.and_eq_true] at h
    refine ⟨(hwf_iff I).mp h.1, ?_⟩
    obtain ⟨ws', hws'_def⟩ : ∃ ws', ws' =
        ((List.range (prefixCount I + tailCount I)).map fun i ↦
          (List.range I.formula.tokens.length).map fun v ↦ (ws.getD i []).getD v false) :=
      ⟨_, rfl⟩
    have hws'_len : ws'.length = prefixCount I + tailCount I := by rw [hws'_def]; simp
    have hws'_mem : ∀ w ∈ ws', w.length = I.formula.tokens.length := by
      rw [hws'_def]
      intro w hw
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
      simp
    have hws'_eq (idx : ℕ) (hidx : idx < prefixCount I + tailCount I) (v : ℕ)
        (hv : v < I.formula.tokens.length) :
        (ws'.getD idx []).getD v false = (ws.getD idx []).getD v false := by
      rw [hws'_def]
      simp [List.getD_eq_getElem?_getD, hidx, hv]
    refine (satisfiable_iff_compressed I).mpr ⟨ws', hws'_len, hws'_mem, ?_⟩
    rw [evalFormulaOnSlices_eq] at h ⊢
    rw [← h.2]
    symm
    exact evalSlices_compressed_congr I ws ws' hws'_eq (compactVars I.formula)
      (varBound_compactVars_le I.formula)
  · obtain ⟨ws, hws_len, hws_mem, heval⟩ := (satisfiable_iff_compressed I).mp hSat
    refine ⟨ws, ?_, ?_⟩
    · simp only [checkBVSAT, Bool.and_eq_true]
      exact ⟨(hwf_iff I).mpr hWF, heval⟩
    · set L := (encBVSATInstance I).length
      have hB_le : (encBVFormula I.formula).length ≤ L := encBVSATInstance_formula_length_le I
      have htok_le : I.formula.tokens.length ≤ L :=
        (length_le_length_encList encToken I.formula.tokens).trans hB_le
      have hP_le : prefixCount I ≤ L := (Nat.min_le_left _ _).trans hB_le
      have hK_le : tailCount I ≤ L + 1 := (Nat.min_le_left _ _).trans (by omega)
      have hlist := length_encList_le encBits ws (b := L) fun w hw ↦ by
        rw [encBits_apply, hws_mem w hw]; exact htok_le
      have hpoly : certPoly.eval L = (2 * L + 2) * (2 * L + 2) := by simp [certPoly]
      rw [hpoly]
      exact hlist.trans (Nat.mul_le_mul (by omega) (by omega))

/-! ### `NP`-hardness and `NP`-completeness of `BVSAT` -/

private def litToBVTerm (l : Logic.PL.Literal ℕ) : BVTerm :=
  if l.2 then .var l.1 else .bitNot (.var l.1)

private def clauseToBVTerm : Logic.PL.Clause ℕ → BVTerm
  | [] => .const 0
  | l :: ls => .bitOr (litToBVTerm l) (clauseToBVTerm ls)

private def cnfToBVFormula : Logic.PL.CNF ℕ → BVFormula
  | [] => .eq (.const 0) (.const 0)
  | c :: cs => .and (.eq (clauseToBVTerm c) (.const 1)) (cnfToBVFormula cs)

private lemma tokens_clauseToBVTerm (c : Logic.PL.Clause ℕ) :
    (clauseToBVTerm c).tokens =
      (c.flatMap fun l ↦ (litToBVTerm l).tokens) ++ [⟨.const, 0⟩] ++
        List.replicate c.length ⟨.bitOr, 0⟩ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [clauseToBVTerm, BVTerm.tokens_bitOr, ih, List.flatMap_cons, List.length_cons,
      List.replicate_succ', List.append_assoc]

private lemma tokens_cnfToBVFormula (φ : Logic.PL.CNF ℕ) :
    (cnfToBVFormula φ).tokens =
      (φ.flatMap fun c ↦ (clauseToBVTerm c).tokens ++ [⟨.const, 1⟩, ⟨.eq, 0⟩]) ++
        [⟨.const, 0⟩, ⟨.const, 0⟩, ⟨.eq, 0⟩] ++
        List.replicate φ.length ⟨.land, 0⟩ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [cnfToBVFormula, BVFormula.tokens_and, BVFormula.tokens_eq, BVTerm.tokens_const, ih,
      List.flatMap_cons, List.length_cons, List.replicate_succ', List.append_assoc,
      List.cons_append, List.nil_append]

private lemma evalBit_clauseToBVTerm (s : ℕ → Bool) (c : Logic.PL.Clause ℕ) :
    (clauseToBVTerm c).evalBit s 0 = c.eval s := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v, pol⟩
    cases pol <;> simp [clauseToBVTerm, litToBVTerm, ih,
      Logic.PL.Clause.eval, Logic.PL.Literal.eval]

private lemma eval_cnfToBVFormula (s : ℕ → Bool) (φ : Logic.PL.CNF ℕ) :
    (cnfToBVFormula φ).eval 1 (fun v ↦ BitString.equivBitVec fun _ : Fin 1 ↦ s v) = φ.eval s := by
  have hget (v : ℕ) : (BitString.equivBitVec fun _ : Fin 1 ↦ s v).getLsbD 0 = s v :=
    BitString.getLsbD_equivBitVec _ ⟨0, Nat.zero_lt_one⟩
  induction φ with
  | nil => simp [cnfToBVFormula, Logic.PL.CNF.eval]
  | cons c cs ih =>
    simp only [cnfToBVFormula, BVFormula.eval_and, BVFormula.eval_eq, ih, Logic.PL.CNF.eval,
      List.all_cons]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BVTerm.eval_eq_iff_forall_bit]
    simp only [Nat.lt_one_iff, forall_eq, hget, evalBit_clauseToBVTerm, BVTerm.evalBit_const]
    change c.eval s = true ↔ c.eval s = true
    rfl

/-- **`BVSAT` is `NP`-hard** under polynomial-time many-one reductions (via `ThreeSAT` at width
`1`). -/
theorem bvsat_npHard : NPHard encBVSATInstance BVSAT := by
  refine ThreeSAT_npHard.trans ?_
  let red (φ : Logic.PL.CNF ℕ) : BVSATInstance :=
    if (φ.all fun c ↦ decide (c.length ≤ 3)) then ⟨1, cnfToBVFormula φ⟩
    else ⟨0, .eq (.const 0) (.const 0)⟩
  have hcnf_poly : ComputableInPolyTime cnfToBVFormula encCNF encBVFormula := by
    have hlit_toks : ComputableInPolyTime
        (fun l : Logic.PL.Literal ℕ ↦ (litToBVTerm l).tokens)
        (encPair encNat encBool) (encList encToken) := by
      have hp : ComputableInPolyTime (fun l : Logic.PL.Literal ℕ ↦ l.2)
          (encPair encNat encBool) encBool := snd _ _
      have hvarTok : ComputableInPolyTime
          (fun l : Logic.PL.Literal ℕ ↦ (⟨.var, l.1⟩ : Token))
          (encPair encNat encBool) encToken := by
        have hc : ComputableInPolyTime (fun _ : Logic.PL.Literal ℕ ↦ TokenTag.var)
            (encPair encNat encBool) (encFinEnum TokenTag) := const TokenTag.var
        fun_prop
      have hpos := cons' hvarTok (const ([] : List Token))
      have hneg := cons' hvarTok (const ([⟨.bitNot, 0⟩] : List Token))
      exact (ite' hp hpos hneg).of_enc_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
    have hcl_toks : ComputableInPolyTime
        (fun c : Logic.PL.Clause ℕ ↦
          (clauseToBVTerm c).tokens ++ [⟨.const, 1⟩, ⟨.eq, 0⟩])
        (encList (encPair encNat encBool)) (encList encToken) := by
      have hflat : ComputableInPolyTime
          (fun c : Logic.PL.Clause ℕ ↦ c.flatMap fun l ↦ (litToBVTerm l).tokens)
          (encList (encPair encNat encBool)) (encList encToken) :=
        flatMapWithInput (f := fun _ l ↦ (litToBVTerm l).tokens) id'
          (hlit_toks.comp (snd _ _))
      have hrep : ComputableInPolyTime
          (fun c : Logic.PL.Clause ℕ ↦ List.replicate c.length (⟨.bitOr, 0⟩ : Token))
          (encList (encPair encNat encBool)) (encList encToken) :=
        replicate (length_list _) (const (⟨.bitOr, 0⟩ : Token))
      have hct1 := (listAppend encToken).comp (hflat.prod (const [⟨.const, 0⟩]))
      have hct := (listAppend encToken).comp (hct1.prod hrep)
      exact ((listAppend encToken).comp (hct.prod (const [⟨.const, 1⟩, ⟨.eq, 0⟩]))).of_enc_eq
        fun c ↦ congrArg (encList encToken)
          (by dsimp only [Function.comp_apply]; rw [tokens_clauseToBVTerm, List.append_assoc])
    have hφ_toks : ComputableInPolyTime
        (fun φ : Logic.PL.CNF ℕ ↦ (cnfToBVFormula φ).tokens)
        encCNF (encList encToken) := by
      unfold encCNF
      have hflat : ComputableInPolyTime
          (fun φ : Logic.PL.CNF ℕ ↦
            φ.flatMap fun c ↦ (clauseToBVTerm c).tokens ++ [⟨.const, 1⟩, ⟨.eq, 0⟩])
          (encList (encList (encPair encNat encBool))) (encList encToken) :=
        flatMapWithInput
          (f := fun _ c ↦ (clauseToBVTerm c).tokens ++ [⟨.const, 1⟩, ⟨.eq, 0⟩]) id'
          (hcl_toks.comp (snd _ _))
      have hrep : ComputableInPolyTime
          (fun φ : Logic.PL.CNF ℕ ↦ List.replicate φ.length (⟨.land, 0⟩ : Token))
          (encList (encList (encPair encNat encBool))) (encList encToken) :=
        replicate (length_list _) (const (⟨.land, 0⟩ : Token))
      have h1 := (listAppend encToken).comp
        (hflat.prod (const [⟨.const, 0⟩, ⟨.const, 0⟩, ⟨.eq, 0⟩]))
      exact ((listAppend encToken).comp (h1.prod hrep)).of_enc_eq
        fun φ ↦ congrArg (encList encToken)
          (by dsimp only [Function.comp_apply]; rw [tokens_cnfToBVFormula])
    exact hφ_toks.of_enc_eq fun _ ↦ rfl
  have hred_poly : ComputableInPolyTime red encCNF encBVSATInstance := by
    have hguard : ComputableInPolyTime
        (fun φ : Logic.PL.CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3))
        encCNF encBool := by
      unfold encCNF
      refine allWithInput id' ?_
      exact unary_le' ((length_list _).comp (snd _ _)) (const 3)
    have hbrT : ComputableInPolyTime
        (fun φ : Logic.PL.CNF ℕ ↦ BVSATInstance.mk 1 (cnfToBVFormula φ))
        encCNF encBVSATInstance := by
      have h1 : ComputableInPolyTime (fun _ : Logic.PL.CNF ℕ ↦ (1 : ℕ)) encCNF encNat := const 1
      fun_prop
    exact (ite' hguard hbrT (const (BVSATInstance.mk 0 (.eq (.const 0) (.const 0))))).of_enc_eq
      fun φ ↦ congrArg encBVSATInstance (by dsimp only [red, Function.comp_apply])
  refine ⟨red, hred_poly, fun φ ↦ ?_⟩
  rw [mem_bvsat_iff]
  simp only [ThreeSAT, Set.mem_ofPred_eq, red]
  by_cases hlen : (φ.all fun c ↦ decide (c.length ≤ 3)) = true
  · simp only [hlen, ↓reduceIte]
    have hlen' : ∀ c ∈ φ, c.length ≤ 3 := by simpa using hlen
    have hwf : (BVSATInstance.mk 1 (cnfToBVFormula φ)).WellFormed := by
      rw [wellFormed_iff_tokens]
      refine ⟨le_rfl, fun tok htok htag ↦ ?_⟩
      rw [tokens_cnfToBVFormula] at htok
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at htok
      rcases htok with (⟨c, _, hc_mem⟩ | (rfl | rfl | rfl)) | ⟨_, rfl⟩
      · rw [tokens_clauseToBVTerm] at hc_mem
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate] at hc_mem
        rcases hc_mem with ((⟨l, _, hl⟩ | rfl) | ⟨_, rfl⟩) | rfl | rfl
        · rcases l with ⟨_, b⟩
          cases b
          · simp only [litToBVTerm, Bool.false_eq_true, ↓reduceIte, BVTerm.tokens_bitNot,
              BVTerm.tokens_var, List.singleton_append, List.mem_cons, List.not_mem_nil,
              or_false] at hl
            rcases hl with rfl | rfl <;> cases htag
          · simp only [litToBVTerm, ↓reduceIte, BVTerm.tokens_var, List.mem_singleton] at hl
            subst hl
            cases htag
        · simp
        · cases htag
        · simp
        · cases htag
      · simp
      · simp
      · cases htag
      · cases htag
    constructor
    · rintro ⟨_, s, hs⟩
      exact ⟨hwf, fun v ↦ BitString.equivBitVec fun _ : Fin 1 ↦ s v,
        by rw [eval_cnfToBVFormula]; exact hs⟩
    · rintro ⟨_, σ, hσ⟩
      refine ⟨hlen', fun v ↦ (σ v).getLsbD 0, ?_⟩
      have hσ_eq : (fun v ↦ BitString.equivBitVec fun _ : Fin 1 ↦ (σ v).getLsbD 0) = σ := by
        funext v
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact BitString.getLsbD_equivBitVec _ ⟨0, Nat.zero_lt_one⟩
      rw [← eval_cnfToBVFormula, hσ_eq]
      exact hσ
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    have hnot_len : ¬∀ c ∈ φ, c.length ≤ 3 := by simpa using hlen
    have hnot_wf : ¬(BVSATInstance.mk 0 (.eq (.const 0) (.const 0))).WellFormed := by
      simp [BVSATInstance.wellFormed_iff]
    tauto

/-- **`BVSAT` is `NP`-complete** under polynomial-time many-one reductions
.
-/
theorem bvsat_npComplete : NPComplete encBVSATInstance BVSAT :=
  ⟨bvsat_mem_NP, bvsat_npHard⟩

-- Non-vacuity witness: a satisfiable 8-bit `BVSATInstance` with bitwise negation and conjunction.
example :
    (⟨8, .and (.eq (.bitAnd (.var 0) (.const 5)) (.const 5))
      (.neq (.bitNot (.var 0)) (.const 0))⟩ : BVSATInstance) ∈ BVSAT := by
  refine ⟨⟨by decide, by
    simp [BVFormula.neq_eq, BVFormula.constantsBelow_and_iff, BVFormula.constantsBelow_eq_iff,
      BVTerm.constantsBelow_bitAnd_iff]⟩,
    ⟨fun _ ↦ 5#8, by decide⟩⟩

end BitVectorLogic

end CslibFrontier
