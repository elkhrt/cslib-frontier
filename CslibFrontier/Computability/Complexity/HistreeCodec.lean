/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Complexity.HistreeCompare
public import CslibFrontier.Computability.Complexity.HistreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.LinearWordOps

/-!
# History-Tree Witness Codec and Streaming Pass-1 Disagreement Finder

This module defines the fixed-length padded bitstring codec (`encodeHistreeWit` /
`decodeHistreeWit`) for succinct history-tree witnesses `HistreeWit` and proves its linear-time
streaming complexity, together with the `O(m^2)` streaming realization of Pass 1
(`findFirstActiveDiffFast`) via active sibling masking and `firstDiffIdx`, all under standard Lean
axioms.

## Main definitions

* `CslibFrontier.Complexity.encHistreeWit`: canonical binary encoding of `HistreeWit`.
* `CslibFrontier.Complexity.histreeWitLen`: fixed encoded bitlength `2 m^2 + 8 m + 8` of a succinct
  history-tree witness at depth `m`.
* `CslibFrontier.Complexity.encodeHistreeWit` / `CslibFrontier.Complexity.decodeHistreeWit`:
  fixed-length encoder and total validating decoder for `HistreeWit`.
* `CslibFrontier.Complexity.maskActive`: zeroes out inactive left-sibling entries according to a
  path mask `u`.
* `CslibFrontier.Complexity.findFirstActiveDiffFast`: streaming realization of
  `findFirstActiveDiff`.

## Main results

* `CslibFrontier.Complexity.length_encodeHistreeWit`,
  `CslibFrontier.Complexity.decodeHistreeWit_valid`,
  `CslibFrontier.Complexity.decodeHistreeWit_encodeHistreeWit`,
  `CslibFrontier.Complexity.computableInO_decodeHistreeWit`: correctness and streaming complexity of
  the fixed-length witness codec.
* `CslibFrontier.Complexity.computableInO_maskActive`,
  `CslibFrontier.Complexity.findFirstActiveDiffFast_eq`,
  `CslibFrontier.Complexity.computableInO_findFirstActiveDiffFast`: equivalence and `O(m^2)`
  complexity
  of the Pass-1 active-disagreement finder.

-/

namespace CslibFrontier.Complexity

open Cslib Turing Turing.MultiTapeTM

public section

/-! ### Fixed-length bitstring codec for `HistreeWit` -/

/-- Canonical binary encoding of `HistreeWit` as `(node, (leftLabels, (leftChild, rightChild)))`. -/
@[expose] def encHistreeWit : HistreeWit ↪ List Bool where
  toFun π :=
    encPair encBits (encPair (encList encBits) (encPair encBits encBits))
      (π.node, (π.leftLabels, (π.leftChild, π.rightChild)))
  inj' π₁ π₂ h := by
    have h1 :=
      (encPair encBits (encPair (encList encBits) (encPair encBits encBits))).injective h
    rcases π₁ with ⟨u₁, z₁, l₁, r₁⟩
    rcases π₂ with ⟨u₂, z₂, l₂, r₂⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Exact encoded length formula for `encHistreeWit`. -/
theorem length_encHistreeWit (π : HistreeWit) :
    (encHistreeWit π).length =
      2 * π.node.length + 1 +
        (2 * (encList encBits π.leftLabels).length + 1 +
          (2 * π.leftChild.length + 1 + π.rightChild.length)) := by
  change (encPair encBits (encPair (encList encBits) (encPair encBits encBits))
    (π.node, (π.leftLabels, (π.leftChild, π.rightChild)))).length = _
  simp only [length_encPair, encBits_apply]

/-- Fixed bitlength `2 m^2 + 8 m + 8` of a padded succinct history-tree witness at depth `m`. -/
@[expose] def histreeWitLen (m : ℕ) : ℕ := 2 * m ^ 2 + 8 * m + 8

/-- Quadratic upper bound on `histreeWitLen m`. -/
theorem histreeWitLen_le_mul_sq (m : ℕ) : histreeWitLen m ≤ 18 * (m + 1) ^ 2 := by
  simp only [histreeWitLen]; nlinarith

private lemma length_encList_bits_le {m : ℕ} (l : List (List Bool))
    (h : ∀ x ∈ l, x.length ≤ m) :
    (encList encBits l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
    have ha : a.length ≤ m := h a (List.mem_cons_self ..)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    nlinarith

/-- Any valid witness has encoded length bounded by `4 m^2 + 12 m + 10`. -/
theorem length_encHistreeWit_le {m : ℕ} {π : HistreeWit} (h : π.Valid m) :
    (encHistreeWit π).length ≤ 4 * m ^ 2 + 12 * m + 10 := by
  rcases h with ⟨hu, hzl, hze, hl, hr⟩
  have hz' : (encList encBits π.leftLabels).length ≤ m * (2 * m + 1) := by
    have h1 := length_encList_bits_le (m := m) π.leftLabels fun z hz => (hze z hz).le
    rwa [hzl] at h1
  rw [length_encHistreeWit]
  nlinarith

/-- Fixed-length bitstring encoding of a succinct witness at depth `m`, padded with `false`. -/
@[expose] def encodeHistreeWit (m : ℕ) (π : HistreeWit) : List Bool :=
  let raw := encList encBits ([π.leftChild, π.rightChild, π.node] ++ π.leftLabels)
  raw ++ List.replicate (histreeWitLen m - raw.length) false

/-- Total validating decoder from an arbitrary bitstring to `Option HistreeWit`. -/
@[expose] def decodeHistreeWit (m : ℕ) (w : List Bool) : Option HistreeWit :=
  let items := (parseFramedList w).take (m + 3)
  let x0 := items.headD []
  let r1 := items.drop 1
  let x1 := r1.headD []
  let r2 := r1.drop 1
  let u := r2.headD []
  let zs := r2.drop 1
  if decide (x0.length = m) && decide (x1.length = m) && decide (u.length < m) &&
      decide (zs.length = m) && zs.all (fun z => decide (z.length = m)) then
    some ⟨u, zs, x0, x1⟩
  else none

/-- Every witness returned by `decodeHistreeWit m w` satisfies `HistreeWit.Valid m`. -/
theorem decodeHistreeWit_valid {m : ℕ} {w : List Bool} {π : HistreeWit}
    (h : decodeHistreeWit m w = some π) : π.Valid m := by
  unfold decodeHistreeWit at h
  dsimp only at h
  split_ifs at h with hcond
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
  exact ⟨hcond.1.1.2, hcond.1.2, hcond.2, hcond.1.1.1.1, hcond.1.1.1.2⟩

/-- Any bitstring whose first `m + 3` framed items match a valid `π` decodes to `some π`. -/
theorem decodeHistreeWit_of_take_parseFramedList {m : ℕ} {w : List Bool} {π : HistreeWit}
    (hπ : π.Valid m)
    (htake : (parseFramedList w).take (m + 3) =
      [π.leftChild, π.rightChild, π.node] ++ π.leftLabels) :
    decodeHistreeWit m w = some π := by
  unfold decodeHistreeWit
  dsimp only
  rw [htake]
  have hall : π.leftLabels.all (fun s => decide (s.length = m)) = true :=
    List.all_eq_true.mpr fun s hs => decide_eq_true (hπ.2.2.1 s hs)
  rcases π with ⟨u, zs, x0, x1⟩
  simp only [List.cons_append, List.nil_append, List.headD_cons, List.drop_succ_cons,
    List.drop_zero] at hπ hall ⊢
  simp [hπ.1, hπ.2.1, hπ.2.2.2.1, hπ.2.2.2.2, hall]

private lemma encList_append_bits (l₁ l₂ : List (List Bool)) :
    encList encBits (l₁ ++ l₂) = encList encBits l₁ ++ encList encBits l₂ := by
  induction l₁ with
  | nil => simp [encList_nil]
  | cons a l₁ ih => rw [List.cons_append, encList_cons, encList_cons, ih, List.append_assoc]

private lemma encList_replicate_nil (k : ℕ) :
    encList encBits (List.replicate k ([] : List Bool)) = List.replicate k false := by
  induction k with
  | zero => simp [encList_nil]
  | succ k ih =>
    rw [List.replicate_succ, encList_cons, encBits_apply, frame_nil, ih, List.replicate_succ]
    rfl

/-- Valid witnesses encode to exact length `histreeWitLen m`. -/
theorem length_encodeHistreeWit {m : ℕ} {π : HistreeWit} (h : π.Valid m) :
    (encodeHistreeWit m π).length = histreeWitLen m := by
  rcases h with ⟨hu, hzl, hze, hl, hr⟩
  have hraw : (encList encBits ([π.leftChild, π.rightChild, π.node] ++ π.leftLabels)).length ≤
      histreeWitLen m := by
    have h1 := length_encList_bits_le (m := m)
      ([π.leftChild, π.rightChild, π.node] ++ π.leftLabels) fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl) | hx
        · exact hl.le
        · exact hr.le
        · exact hu.le
        · exact (hze x hx).le
    simp only [List.length_append, List.length_cons, List.length_nil, hzl] at h1
    simp only [histreeWitLen]
    nlinarith
  simp only [encodeHistreeWit, List.length_append, List.length_replicate]
  omega

/-- `decodeHistreeWit m` is a left inverse to `encodeHistreeWit m` on all valid witnesses. -/
@[simp] theorem decodeHistreeWit_encodeHistreeWit {m : ℕ} {π : HistreeWit} (h : π.Valid m) :
    decodeHistreeWit m (encodeHistreeWit m π) = some π := by
  rcases h with ⟨hu, hzl, hze, hl, hr⟩
  set L := [π.leftChild, π.rightChild, π.node] ++ π.leftLabels
  set pad := histreeWitLen m - (encList encBits L).length
  have hparse : parseFramedList (encodeHistreeWit m π) = L ++ List.replicate pad [] := by
    change parseFramedList (encList encBits L ++ List.replicate pad false) = _
    rw [← encList_replicate_nil pad, ← encList_append_bits, parseFramedList_encList]
  have hLlen : L.length = m + 3 := by
    simp only [L, List.length_append, List.length_cons, List.length_nil, hzl]; omega
  have htake : (parseFramedList (encodeHistreeWit m π)).take (m + 3) = L := by
    rw [hparse, ← hLlen, List.take_left]
  unfold decodeHistreeWit
  dsimp only
  rw [htake]
  have hall : π.leftLabels.all (fun z => decide (z.length = m)) = true := by
    rw [List.all_eq_true]
    intro z hz
    exact decide_eq_true (hze z hz)
  simp only [L, List.cons_append, List.nil_append, List.headD_cons, List.drop_succ_cons,
    List.drop_zero, hl, hr, hu, hzl, hall, decide_true, Bool.and_self, ↓reduceIte]

/-! ### Streaming complexity of `decodeHistreeWit` -/

private def checkLenNext (p : ((ℕ × ℕ) × Bool) × List Bool) : (ℕ × ℕ) × Bool :=
  let m := p.1.1.1
  let rem := p.1.1.2
  let ok := p.1.2
  let z := p.2
  ((m, rem - 1), ok && !decide (rem = 0) && decide (z.length = m))

private def checkLenFinish (s : (ℕ × ℕ) × Bool) : Bool :=
  s.2 && decide (s.1.2 = 0)

private lemma checkLen_foldl (m rem : ℕ) (ok : Bool) (zs : List (List Bool)) :
    checkLenFinish (zs.foldl (fun s z => checkLenNext (s, z)) ((m, rem), ok)) =
      (ok && decide (zs.length = rem) && zs.all (fun z => decide (z.length = m))) := by
  induction zs generalizing rem ok with
  | nil => cases rem <;> simp [checkLenFinish]
  | cons z zs ih =>
    rw [List.foldl_cons]
    have hstep : checkLenNext (((m, rem), ok), z) =
        ((m, rem - 1), ok && !decide (rem = 0) && decide (z.length = m)) := rfl
    rw [hstep, ih]
    simp only [List.length_cons, List.all_cons]
    cases rem with
    | zero => simp
    | succ rem =>
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, decide_false, Bool.not_false,
        Bool.and_true, Nat.add_right_cancel_iff]
      cases ok <;> cases decide (z.length = m) <;> simp

private lemma checkLen_streamState_fst (m rem : ℕ) (ok : Bool) (zs : List (List Bool)) (j : ℕ) :
    (streamState ((m, rem), ok) checkLenNext zs j).1.1 = m ∧
    (streamState ((m, rem), ok) checkLenNext zs j).1.2 = rem - min j zs.length := by
  have haux : ∀ (u : List (List Bool)) (r : ℕ) (b : Bool),
      (u.foldl (fun s z => checkLenNext (s, z)) ((m, r), b)).1.1 = m ∧
      (u.foldl (fun s z => checkLenNext (s, z)) ((m, r), b)).1.2 = r - u.length := by
    intro u
    induction u with
    | nil => intro r b; simp
    | cons a u ih =>
      intro r b
      rw [List.foldl_cons]
      have hstep : checkLenNext (((m, r), b), a) =
          ((m, r - 1), b && !decide (r = 0) && decide (a.length = m)) := rfl
      rw [hstep]
      rcases ih (r - 1) _ with ⟨h1, h2⟩
      exact ⟨h1, by simp only [List.length_cons]; omega⟩
  rw [streamState]
  simpa [List.length_take] using haux (zs.take j) rem ok

private lemma sum_elem_len_le_encList (l : List (List Bool)) :
    ∑ j ∈ Finset.range l.length, (l[j]!.length + 1) ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_frame]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, encBits_apply]
    omega

private lemma computableInO_checkAllLen :
    ComputableInO
      (fun p : ℕ × List (List Bool) =>
        decide (p.2.length = p.1) && p.2.all (fun z => decide (z.length = p.1)))
      (encPair encNat (encList encBits)) encBool
      (fun p => p.2.length * ((encNat p.1).length + 1) + (encList encBits p.2).length +
        (encNat p.1).length + 1)
      (fun p => (encList encBits p.2).length + (encNat p.1).length + 1) := by
  let encS := encPair (encPair encNat encNat) encBool
  have hnextO : ComputableInO checkLenNext (encPair encS encBits) encS
      (fun p => (encNat p.1.1.1).length + (encNat p.1.1.2).length + p.2.length + 1)
      (fun p => (encNat p.1.1.1).length + (encNat p.1.1.2).length + p.2.length + 1) := by
    have hs := ComputableInO.fst encS encBits
    have hz := ComputableInO.snd encS encBits
    have hmr := (ComputableInO.fst (encPair encNat encNat) encBool).comp hs
    have hm := (ComputableInO.fst encNat encNat).comp hmr
    have hrem := (ComputableInO.snd encNat encNat).comp hmr
    have hok := (ComputableInO.snd (encPair encNat encNat) encBool).comp hs
    have hrem' := ComputableInDegree.natPred.inO_one.comp hrem
    have hrem0 := ComputableInDegree.natIsZero.inO_one.comp hrem
    have hnz := ComputableInO.not' hrem0
    have hzlen := ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hz)
    have hzeq := (computableInO_eq_linear encNat).comp (hzlen.prod hm)
    have hok' := ComputableInO.and' (ComputableInO.and' hok hnz) hzeq
    have hres := (hm.prod hrem').prod hok'
    refine (hres.of_enc_eq fun _ => rfl).mono 128 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply, encBool_apply,
          List.length_singleton, encS]
        have h1 : (encNat (p.1.1.2 - 1)).length ≤ (encNat p.1.1.2).length :=
          length_encNat_mono (Nat.sub_le _ _)
        have h2 : (encNat p.2.length).length ≤ p.2.length := length_encNat_le_self _
        omega
  have hfinO : ComputableInO checkLenFinish encS encBool
      (fun s => (encNat s.1.1).length + (encNat s.1.2).length + 1)
      (fun s => (encNat s.1.1).length + (encNat s.1.2).length + 1) := by
    have hmr := ComputableInO.fst (encPair encNat encNat) encBool
    have hrem := (ComputableInO.snd encNat encNat).comp hmr
    have hok := ComputableInO.snd (encPair encNat encNat) encBool
    have h0 := ComputableInDegree.natIsZero.inO_one.comp hrem
    refine (ComputableInO.and' hok h0).mono 16 (fun s => ?_) (fun s => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton]
        omega
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hnextO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encPair encS encBits)
      (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO hfinO
  let D := 20 * (cN + cE + 1)
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : ((ℕ × ℕ) × Bool) × List (List Bool) =>
      checkLenFinish (p.2.foldl (fun s z => checkLenNext (s, z)) p.1))
    (encIn := encPair encS (encList encBits)) (encOut := encBool)
    (encA := encBits) (encS := encS) (encE := encUnit) (encF := encBool)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun p => by simp [streamEmit_const_nil, streamState, encUnit_apply])
    (roundCost := fun p j => D * ((encNat p.1.1.1).length + (encNat p.1.1.2).length +
      p.2[j]!.length + 1))
    (sMax := fun p => D * ((encNat p.1.1.1).length + (encNat p.1.1.2).length +
      (encList encBits p.2).length + 1))
    (lMax := fun p => 8 * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) +
      (encList encBits p.2).length + 16)
    (fun p j hj => by
      have hs0 := checkLen_streamState_fst p.1.1.1 p.1.1.2 p.1.2 p.2 j
      have hs1 := checkLen_streamState_fst p.1.1.1 p.1.1.2 p.1.2 p.2 (j + 1)
      have hr0 : (encNat (streamState p.1 checkLenNext p.2 j).1.2).length ≤
          (encNat p.1.1.2).length := by rw [hs0.2]; exact length_encNat_mono (Nat.sub_le _ _)
      have hr1 : (encNat (streamState p.1 checkLenNext p.2 (j + 1)).1.2).length ≤
          (encNat p.1.1.2).length := by rw [hs1.2]; exact length_encNat_mono (Nat.sub_le _ _)
      have hget : p.2[j]! = p.2[j] := by simp [hj]
      simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton, encS,
        hs0.1, hs1.1, hget, D]
      nlinarith)
    (fun p j hj => by
      have hs0 := checkLen_streamState_fst p.1.1.1 p.1.1.2 p.1.2 p.2 j
      have hr0 : (encNat (streamState p.1 checkLenNext p.2 j).1.2).length ≤
          (encNat p.1.1.2).length := by rw [hs0.2]; exact length_encNat_mono (Nat.sub_le _ _)
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [hs0.1, D]
      nlinarith)
    (fun p j _ => by
      have hs0 := checkLen_streamState_fst p.1.1.1 p.1.1.2 p.1.2 p.2 j
      have hr0 : (encNat (streamState p.1 checkLenNext p.2 j).1.2).length ≤
          (encNat p.1.1.2).length := by rw [hs0.2]; exact length_encNat_mono (Nat.sub_le _ _)
      simp only [length_encPair, encBool_apply, List.length_singleton, encS, hs0.1]; omega)
    (fun p j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha ⊢; omega)
  rcases hc with ⟨kC, SC, hfinC, tmC, htmC⟩
  have hstream : ComputableInO
      (fun p : ((ℕ × ℕ) × Bool) × List (List Bool) =>
        checkLenFinish (p.2.foldl (fun s z => checkLenNext (s, z)) p.1))
      (encPair encS (encList encBits)) encBool
      (fun p => p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + 1) +
        (encList encBits p.2).length + (encNat p.1.1.1).length + (encNat p.1.1.2).length + 1)
      (fun p => (encList encBits p.2).length + (encNat p.1.1.1).length +
        (encNat p.1.1.2).length + 1) := by
    refine ComputableInO.of_bounds
      ⟨kC, SC, hfinC, tmC, fun p => (htmC p).computesInTimeAndSpace⟩
      (c * (8 * cF + 8 * D + 40) + 1) (fun p => ?_) (fun p => ?_) (fun p => by
        simp only [encBool_apply, List.length_singleton]
        exact Nat.mul_pos (Nat.succ_pos _) (by omega))
    · have hsum_el := sum_elem_len_le_encList p.2
      have hsf := checkLen_streamState_fst p.1.1.1 p.1.1.2 p.1.2 p.2 p.2.length
      have hrf : (encNat (streamState p.1 checkLenNext p.2 p.2.length).1.2).length ≤
          (encNat p.1.1.2).length := by rw [hsf.2]; exact length_encNat_mono (Nat.sub_le _ _)
      have hsum_le : ∑ j ∈ Finset.range p.2.length,
          D * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + p.2[j]!.length + 1) ≤
          D * (p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) +
            (encList encBits p.2).length) := by
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left D ?_
        calc ∑ j ∈ Finset.range p.2.length,
              ((encNat p.1.1.1).length + (encNat p.1.1.2).length + p.2[j]!.length + 1)
            = (∑ _j ∈ Finset.range p.2.length,
                ((encNat p.1.1.1).length + (encNat p.1.1.2).length)) +
              (∑ j ∈ Finset.range p.2.length, (p.2[j]!.length + 1)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by omega
          _ ≤ p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) +
              (encList encBits p.2).length := by
                simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
                exact Nat.add_le_add_left hsum_el _
      have hprod : p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) ≤
          p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hD_le : ∑ j ∈ Finset.range p.2.length,
          D * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + p.2[j]!.length + 1) ≤
          D * (p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + 1) +
            (encList encBits p.2).length) :=
        hsum_le.trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hprod _))
      have hin : (encPair encS (encList encBits) p).length ≤
          8 * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) +
            (encList encBits p.2).length + 16 := by
        simp only [length_encPair, encBool_apply, List.length_singleton, encS]; omega
      rw [hsf.1]
      set P := p.2.length * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + 1)
      have hinner :
          cF * ((encNat p.1.1.1).length +
            (encNat (streamState p.1 checkLenNext p.2 p.2.length).1.2).length + 1 + 1) +
            (encPair encS (encList encBits) p).length +
            (∑ j ∈ Finset.range p.2.length,
              D * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + p.2[j]!.length + 1)) +
            (8 * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) +
              (encList encBits p.2).length + 16) + 1 ≤
          (8 * cF + 8 * D + 40) *
            (P + (encList encBits p.2).length + (encNat p.1.1.1).length +
              (encNat p.1.1.2).length + 1 + 1) := by nlinarith
      calc c * _ ≤ c * ((8 * cF + 8 * D + 40) * _) := Nat.mul_le_mul_left c hinner
        _ = (c * (8 * cF + 8 * D + 40)) * _ := (Nat.mul_assoc ..).symm
        _ ≤ (c * (8 * cF + 8 * D + 40) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hsf := checkLen_streamState_fst p.1.1.1 p.1.1.2 p.1.2 p.2 p.2.length
      have hrf : (encNat (streamState p.1 checkLenNext p.2 p.2.length).1.2).length ≤
          (encNat p.1.1.2).length := by rw [hsf.2]; exact length_encNat_mono (Nat.sub_le _ _)
      rw [hsf.1]
      have hinner :
          cF * ((encNat p.1.1.1).length +
            (encNat (streamState p.1 checkLenNext p.2 p.2.length).1.2).length + 1 + 1) +
            D * ((encNat p.1.1.1).length + (encNat p.1.1.2).length +
              (encList encBits p.2).length + 1) +
            (8 * ((encNat p.1.1.1).length + (encNat p.1.1.2).length) +
              (encList encBits p.2).length + 16) + 1 ≤
          (8 * cF + 8 * D + 40) *
            ((encList encBits p.2).length + (encNat p.1.1.1).length +
              (encNat p.1.1.2).length + 1 + 1) := by nlinarith
      calc c * _ ≤ c * ((8 * cF + 8 * D + 40) * _) := Nat.mul_le_mul_left c hinner
        _ = (c * (8 * cF + 8 * D + 40)) * _ := (Nat.mul_assoc ..).symm
        _ ≤ (c * (8 * cF + 8 * D + 40) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hprep : ComputableInO (fun p : ℕ × List (List Bool) => (((p.1, p.1), true), p.2))
      (encPair encNat (encList encBits)) (encPair encS (encList encBits))
      (fun p => (encNat p.1).length + (encList encBits p.2).length + 1)
      (fun p => (encNat p.1).length + (encList encBits p.2).length + 1) := by
    have hm := ComputableInO.fst encNat (encList encBits)
    have hzs := ComputableInO.snd encNat (encList encBits)
    have ht := ComputableInO.constZero (encIn := encPair encNat (encList encBits))
      (encMid := encBool) true
    exact (((hm.prod hm).prod ht).prod hzs).mono 16
      (fun p => by simp only [length_encPair]; omega)
      (fun p => by simp only [length_encPair]; omega)
  have hcomp := hstream.comp hprep
  refine (hcomp.of_enc_eq fun p => by
    simp only [Function.comp_apply, checkLen_foldl, Bool.true_and]).mono 8
      (fun p => ?_) (fun p => ?_)
  · dsimp only
    have h1 : p.2.length * ((encNat p.1).length + (encNat p.1).length + 1) ≤
        2 * (p.2.length * ((encNat p.1).length + 1)) := by
      have : (encNat p.1).length + (encNat p.1).length + 1 ≤ 2 * ((encNat p.1).length + 1) := by
        omega
      calc p.2.length * ((encNat p.1).length + (encNat p.1).length + 1)
          ≤ p.2.length * (2 * ((encNat p.1).length + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (p.2.length * ((encNat p.1).length + 1)) := by ring
    omega
  · dsimp only; omega

private lemma length_encList_drop_le_codec (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.drop k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

private lemma length_headD_le_encList_codec (l : List (List Bool)) :
    (l.headD []).length ≤ (encList encBits l).length := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.headD_cons, encList_cons, List.length_append, length_frame, encBits_apply]; omega

/-- **Streaming complexity of `decodeHistreeWit`**: runs in time
`O(m * (|encNat m| + 1) + |w| + 1)` and space `O(|encNat m| + |w| + 1)`. -/
theorem computableInO_decodeHistreeWit :
    ComputableInO (fun p : ℕ × List Bool => decodeHistreeWit p.1 p.2)
      (encPair encNat encBits) (encOption encHistreeWit)
      (fun p => p.1 * ((encNat p.1).length + 1) + p.2.length + (encNat p.1).length + 1)
      (fun p => p.2.length + (encNat p.1).length + 1) := by
  have hm := ComputableInO.fst encNat encBits
  have hw := ComputableInO.snd encNat encBits
  have hparse := computableInO_parseFramedList.comp hw
  have hm3 : ComputableInO (fun p : ℕ × List Bool => p.1 + 3) (encPair encNat encBits) encNat
      (fun p => ((encNat p.1).length + 1) ^ 2 + p.2.length + 1)
      (fun p => (encNat p.1).length + p.2.length + 1) := by
    have hs1 := ComputableInO.natSucc.comp hm
    have hs2 := ComputableInO.natSucc.comp hs1
    have hs3 := ComputableInO.natSucc.comp hs2
    refine hs3.mono 16 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply]
        have h1 : (encNat (p.1 + 1)).length ≤ (encNat p.1).length + 1 := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
          have := Nat.lt_size_self p.1
          have hpow : 2 ^ (p.1.size + 1) = 2 * 2 ^ p.1.size := by ring
          have h1' : 1 ≤ 2 ^ p.1.size := Nat.one_le_two_pow
          rw [hpow]; omega
        have h2 : (encNat (p.1 + 2)).length ≤ (encNat p.1).length + 2 := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
          have := Nat.lt_size_self p.1
          have hpow : 2 ^ (p.1.size + 2) = 4 * 2 ^ p.1.size := by ring
          have h1' : 1 ≤ 2 ^ p.1.size := Nat.one_le_two_pow
          rw [hpow]; omega
        nlinarith
  have hitems := computableInO_takeFramedList.comp (hm3.prod hparse)
  have h1c := ComputableInO.constZero (encIn := encPair encNat encBits) (encMid := encUnary) 1
  have hx0 := (ComputableInO.headD' (enc := encBits) []).comp_linear hitems
  have hr1 := ComputableInO.drop' hitems h1c
  have hx1 := (ComputableInO.headD' (enc := encBits) []).comp_linear hr1
  have hr2 := ComputableInO.drop' hr1 h1c
  have hu := (ComputableInO.headD' (enc := encBits) []).comp_linear hr2
  have hzs := ComputableInO.drop' hr2 h1c
  have hx0_eq := (computableInO_eq_linear encNat).comp
    ((ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hx0)).prod hm)
  have hx1_eq := (computableInO_eq_linear encNat).comp
    ((ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hx1)).prod hm)
  have hu_lt := ComputableInO.not' (computableInO_natLe_linear.comp
    (hm.prod (ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hu))))
  have hzs_ok := computableInO_checkAllLen.comp (hm.prod hzs)
  have hcond := ComputableInO.and'
    (ComputableInO.and' (ComputableInO.and' hx0_eq hx1_eq) hu_lt) hzs_ok
  have hwit_pair := hu.prod (hzs.prod (hx0.prod hx1))
  have hwit : ComputableInO
      (fun p : ℕ × List Bool =>
        let items := (parseFramedList p.2).take (p.1 + 3)
        let r1 := items.drop 1
        let r2 := r1.drop 1
        HistreeWit.mk (r2.headD []) (r2.drop 1) (items.headD []) (r1.headD []))
      (encPair encNat encBits) encHistreeWit _ _ :=
    hwit_pair.of_enc_eq fun _ => rfl
  have hsome := ComputableInO.some'.comp_linear hwit
  have hnone := ComputableInO.constZero (encIn := encPair encNat encBits)
    (encMid := encOption encHistreeWit) (none : Option HistreeWit)
  have hite := hcond.ite hsome hnone
  have htake_enc_le : ∀ (l : List (List Bool)) (k : ℕ),
      (encList encBits (l.take k)).length ≤ (encList encBits l).length := by
    intro l k
    induction l generalizing k with
    | nil => simp [encList_nil]
    | cons a l ih =>
      cases k with
      | zero => simp [encList_nil]
      | succ k =>
        simp only [List.take_succ_cons, encList_cons, List.length_append]
        exact Nat.add_le_add_left (ih k) _
  have hlt_eq : ∀ a b : ℕ, (!decide (b ≤ a)) = decide (a < b) := fun a b => by
    by_cases h : a < b
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  refine (hite.of_enc_eq fun p => by
    simp only [Function.comp_apply, hlt_eq, decodeHistreeWit, Bool.and_assoc]).mono 2048
      (fun p => ?_) (fun p => ?_)
  · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate]
    set items := (parseFramedList p.2).take (p.1 + 3)
    set r1 := items.drop 1
    set r2 := r1.drop 1
    have hp_le : (encList encBits (parseFramedList p.2)).length ≤ p.2.length + 2 :=
      length_encList_parseFramedList_le p.2
    have hi_le : (encList encBits items).length ≤ p.2.length + 2 :=
      (htake_enc_le _ _).trans hp_le
    have hr1_le : (encList encBits r1).length ≤ p.2.length + 2 :=
      (length_encList_drop_le_codec _ _).trans hi_le
    have hr2_le : (encList encBits r2).length ≤ p.2.length + 2 :=
      (length_encList_drop_le_codec _ _).trans hr1_le
    have hzs_le : (encList encBits (r2.drop 1)).length ≤ p.2.length + 2 :=
      (length_encList_drop_le_codec _ _).trans hr2_le
    have hx0_le : (items.headD []).length ≤ p.2.length + 2 :=
      (length_headD_le_encList_codec items).trans hi_le
    have hx1_le : (r1.headD []).length ≤ p.2.length + 2 :=
      (length_headD_le_encList_codec r1).trans hr1_le
    have hu_le : (r2.headD []).length ≤ p.2.length + 2 :=
      (length_headD_le_encList_codec r2).trans hr2_le
    have hzs_len : (r2.drop 1).length ≤ p.1 + 3 := by
      have h1 : items.length ≤ p.1 + 3 := List.length_take_le _ _
      simp only [r2, r1, List.length_drop]; omega
    have hm3_len : (encNat (p.1 + 3)).length ≤ (encNat p.1).length + 3 := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
      have := Nat.lt_size_self p.1
      have hpow : 2 ^ (p.1.size + 3) = 8 * 2 ^ p.1.size := by ring
      have : 1 ≤ 2 ^ p.1.size := Nat.one_le_two_pow
      rw [hpow]; omega
    have hsq := length_encNat_add_one_sq_le p.1
    have hsz_x0 : (encNat (items.headD []).length).length ≤ p.2.length + 2 :=
      (length_encNat_le_self _).trans hx0_le
    have hsz_x1 : (encNat (r1.headD []).length).length ≤ p.2.length + 2 :=
      (length_encNat_le_self _).trans hx1_le
    have hsz_u : (encNat (r2.headD []).length).length ≤ p.2.length + 2 :=
      (length_encNat_le_self _).trans hu_le
    have hm3_mul : (p.1 + 3) * ((encNat (p.1 + 3)).length + 1) ≤
        4 * (p.1 * ((encNat p.1).length + 1)) + 16 * ((encNat p.1).length + 1) + 4 * p.1 := by
      have : (p.1 + 3) * ((encNat (p.1 + 3)).length + 1) ≤
          (p.1 + 3) * ((encNat p.1).length + 4) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hzs_mul : (r2.drop 1).length * ((encNat p.1).length + 1) ≤
        (p.1 + 3) * ((encNat p.1).length + 1) := Nat.mul_le_mul_right _ hzs_len
    have hp1_le : p.1 ≤ p.1 * ((encNat p.1).length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hmul_3 : (p.1 + 3) * ((encNat p.1).length + 1) =
        p.1 * ((encNat p.1).length + 1) + 3 * ((encNat p.1).length + 1) := by ring
    split_ifs <;> omega
  · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate]
    set items := (parseFramedList p.2).take (p.1 + 3)
    set r1 := items.drop 1
    set r2 := r1.drop 1
    have hp_le : (encList encBits (parseFramedList p.2)).length ≤ p.2.length + 2 :=
      length_encList_parseFramedList_le p.2
    have hi_le : (encList encBits items).length ≤ p.2.length + 2 :=
      (htake_enc_le _ _).trans hp_le
    have hr1_le : (encList encBits r1).length ≤ p.2.length + 2 :=
      (length_encList_drop_le_codec _ _).trans hi_le
    have hr2_le : (encList encBits r2).length ≤ p.2.length + 2 :=
      (length_encList_drop_le_codec _ _).trans hr1_le
    have hzs_le : (encList encBits (r2.drop 1)).length ≤ p.2.length + 2 :=
      (length_encList_drop_le_codec _ _).trans hr2_le
    have hx0_le : (items.headD []).length ≤ p.2.length + 2 :=
      (length_headD_le_encList_codec items).trans hi_le
    have hx1_le : (r1.headD []).length ≤ p.2.length + 2 :=
      (length_headD_le_encList_codec r1).trans hr1_le
    have hu_le : (r2.headD []).length ≤ p.2.length + 2 :=
      (length_headD_le_encList_codec r2).trans hr2_le
    have hm3_len : (encNat (p.1 + 3)).length ≤ (encNat p.1).length + 3 := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
      have := Nat.lt_size_self p.1
      have hpow : 2 ^ (p.1.size + 3) = 8 * 2 ^ p.1.size := by ring
      have : 1 ≤ 2 ^ p.1.size := Nat.one_le_two_pow
      rw [hpow]; omega
    have hsz_x0 : (encNat (items.headD []).length).length ≤ p.2.length + 2 :=
      (length_encNat_le_self _).trans hx0_le
    have hsz_x1 : (encNat (r1.headD []).length).length ≤ p.2.length + 2 :=
      (length_encNat_le_self _).trans hx1_le
    have hsz_u : (encNat (r2.headD []).length).length ≤ p.2.length + 2 :=
      (length_encNat_le_self _).trans hu_le
    split_ifs <;> omega

/-! ### `O(m^2)` streaming realization of Pass 1 (`findFirstActiveDiff`) -/

/-- Mask a list of sibling labels `zs` by a path `u`, keeping `zs[i]` when `u[i] = true` and
replacing inactive entries (`u[i] = false`) with `[]`. -/
@[expose] def maskActive : List Bool → List (List Bool) → List (List Bool)
  | [], _ => []
  | _, [] => []
  | b :: u, z :: zs => (if b then z else []) :: maskActive u zs

@[simp] theorem maskActive_nil_left (zs : List (List Bool)) : maskActive [] zs = [] := rfl

@[simp] theorem maskActive_nil_right (u : List Bool) : maskActive u [] = [] := by
  cases u <;> rfl

theorem length_maskActive (u : List Bool) (zs : List (List Bool)) :
    (maskActive u zs).length = min u.length zs.length := by
  induction u generalizing zs with
  | nil => simp
  | cons b u ih =>
    cases zs with
    | nil => simp
    | cons z zs => simp [maskActive, ih]

theorem getD_maskActive {u : List Bool} {zs : List (List Bool)} {j : ℕ}
    (hu : j < u.length) (hz : j < zs.length) :
    (maskActive u zs).getD j [] = if u.getD j false then zs.getD j [] else [] := by
  induction u generalizing zs j with
  | nil => simp at hu
  | cons b u ih =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      cases j with
      | zero => simp [maskActive]
      | succ j =>
        simpa [maskActive] using ih (by simpa using hu) (by simpa using hz)

theorem length_encList_maskActive_le (u : List Bool) (zs : List (List Bool)) :
    (encList encBits (maskActive u zs)).length ≤ (encList encBits zs).length := by
  induction u generalizing zs with
  | nil => simp [encList_nil]
  | cons b u ih =>
    cases zs with
    | nil => simp [encList_nil]
    | cons z zs =>
      simp only [maskActive, encList_cons, List.length_append, length_frame, encBits_apply]
      have hsub := ih zs
      cases b <;> simp <;> omega

private lemma streamEmit_maskActive (u : List Bool) (zs : List (List Bool)) :
    streamEmit (fun p : List Bool × List Bool => p.1.tail)
      (fun p => encList encBits (if p.1.isEmpty then [] else [if p.1.headD false then p.2 else []]))
      u zs = encList encBits (maskActive u zs) := by
  induction zs generalizing u with
  | nil => simp [streamEmit, encList_nil]
  | cons z zs ih =>
    cases u with
    | nil =>
      simp only [streamEmit, List.isEmpty_nil, ↓reduceIte, encList_nil, List.nil_append,
        List.tail_nil]
      exact ih []
    | cons b u =>
      rw [streamEmit]
      cases b <;>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, encList_cons, encList_nil, List.append_nil, maskActive, ih u]

private lemma length_streamState_tail (u : List Bool) (zs : List (List Bool)) (j : ℕ) :
    (streamState u (fun p : List Bool × List Bool => p.1.tail) zs j).length ≤ u.length := by
  have haux : ∀ (l : List (List Bool)) (v : List Bool),
      (l.foldl (fun s _ => s.tail) v).length ≤ v.length := by
    intro l
    induction l with
    | nil => intro v; exact le_rfl
    | cons _ l ih =>
      intro v; simp only [List.foldl_cons]
      exact (ih v.tail).trans (by simp)
  exact haux (zs.take j) u

/-- Streaming realization of `maskActive` in time `O(|zs| * (|u| + 1) + |encList zs| + |u| + 1)`. -/
theorem computableInO_maskActive :
    ComputableInO (fun p : List Bool × List (List Bool) => maskActive p.1 p.2)
      (encPair encBits (encList encBits)) (encList encBits)
      (fun p => p.2.length * (p.1.length + 1) + (encList encBits p.2).length + p.1.length + 1)
      (fun p => (encList encBits p.2).length + p.1.length + 1) := by
  have hnextO : ComputableInO (fun p : List Bool × List Bool => p.1.tail)
      (encPair encBits encBits) encBits
      (fun p => p.1.length + p.2.length + 1) (fun p => p.1.length + p.2.length + 1) :=
    (computableInO_bitsTail.comp (ComputableInO.fst encBits encBits)).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hemitO : ComputableInO
      (fun p : List Bool × List Bool =>
        if p.1.isEmpty then [] else [if p.1.headD false then p.2 else []])
      (encPair encBits encBits) (encList encBits)
      (fun p => p.1.length + p.2.length + 1) (fun p => p.1.length + p.2.length + 1) := by
    have hu := ComputableInO.fst encBits encBits
    have hz := ComputableInO.snd encBits encBits
    have hemp := computableInO_bitsIsEmpty.comp hu
    have hhd := (computableInO_bitsHeadD false).comp hu
    have hval := hhd.ite hz (ComputableInO.constZero ([] : List Bool))
    have hsing := (ComputableInDegree.of_frame (f := fun a : List Bool => [a]) (encIn := encBits)
      (encMid := encList encBits) fun a => by simp [encList_cons, encList_nil]).inO_one.comp hval
    have hite := hemp.ite (ComputableInO.constZero ([] : List (List Bool))) hsing
    refine hite.mono 32 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply]
        have hnil : ([] : List Bool).length = 0 := rfl
        split_ifs <;> omega
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hnextO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO hemitO
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encBits) (encMid := encUnit) ())
  let D := 8 * (cN + cE + 1)
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : List Bool × List (List Bool) => maskActive p.1 p.2)
    (encIn := encPair encBits (encList encBits)) (encOut := encList encBits)
    (encA := encBits) (encS := encBits) (encE := encList encBits) (encF := encUnit)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun p => by
      rw [encUnit_apply, List.append_nil]
      exact (streamEmit_maskActive p.1 p.2).symm)
    (roundCost := fun p j => D * (p.1.length + p.2[j]!.length + 1))
    (sMax := fun p => D * (p.1.length + (encList encBits p.2).length + 1))
    (lMax := fun p => p.1.length + (encList encBits p.2).length + 1)
    (fun p j hj => by
      have h0 := length_streamState_tail p.1 p.2 j
      have h1 := length_streamState_tail p.1 p.2 (j + 1)
      have hget : p.2[j]! = p.2[j] := by simp [hj]
      simp only [encBits_apply, hget, D]; nlinarith)
    (fun p j hj => by
      have h0 := length_streamState_tail p.1 p.2 j
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [D]; nlinarith)
    (fun p j _ => by
      have h0 := length_streamState_tail p.1 p.2 j
      simp only [encBits_apply]; omega)
    (fun p j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha ⊢; omega)
  rcases hc with ⟨kC, SC, hfinC, tmC, htmC⟩
  refine ComputableInO.of_bounds
    ⟨kC, SC, hfinC, tmC, fun p => (htmC p).computesInTimeAndSpace⟩
    (c * (4 * cF + 4 * D + 16) + 1) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · have hsum_el := sum_elem_len_le_encList p.2
    have hsum_le : ∑ j ∈ Finset.range p.2.length, D * (p.1.length + p.2[j]!.length + 1) ≤
        D * (p.2.length * p.1.length + (encList encBits p.2).length) := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left D ?_
      calc ∑ j ∈ Finset.range p.2.length, (p.1.length + p.2[j]!.length + 1)
          = (∑ _j ∈ Finset.range p.2.length, p.1.length) +
            (∑ j ∈ Finset.range p.2.length, (p.2[j]!.length + 1)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by omega
        _ ≤ p.2.length * p.1.length + (encList encBits p.2).length := by
              simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
              exact Nat.add_le_add_left hsum_el _
    have hprod : p.2.length * p.1.length ≤ p.2.length * (p.1.length + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hD_le : ∑ j ∈ Finset.range p.2.length, D * (p.1.length + p.2[j]!.length + 1) ≤
        D * (p.2.length * (p.1.length + 1) + (encList encBits p.2).length) :=
      hsum_le.trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hprod _))
    have hstF := length_streamState_tail p.1 p.2 p.2.length
    simp only [length_encPair, encBits_apply]
    set P := p.2.length * (p.1.length + 1)
    have hinner :
        cF * ((streamState p.1 (fun q : List Bool × List Bool => q.1.tail) p.2
          p.2.length).length + 1) +
        (2 * p.1.length + 1 + (encList encBits p.2).length) +
        (∑ j ∈ Finset.range p.2.length, D * (p.1.length + p.2[j]!.length + 1)) +
        (p.1.length + (encList encBits p.2).length + 1) + 1 ≤
        (4 * cF + 4 * D + 16) *
          (P + (encList encBits p.2).length + p.1.length + 1 + 1) := by
      nlinarith
    calc c * _ ≤ c * ((4 * cF + 4 * D + 16) * _) := Nat.mul_le_mul_left c hinner
      _ = (c * (4 * cF + 4 * D + 16)) * _ := (Nat.mul_assoc ..).symm
      _ ≤ (c * (4 * cF + 4 * D + 16) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hstF := length_streamState_tail p.1 p.2 p.2.length
    have hinner :
        cF * (0 + 1) + D * (p.1.length + (encList encBits p.2).length + 1) +
        (p.1.length + (encList encBits p.2).length + 1) + 1 ≤
        (4 * cF + 4 * D + 16) * ((encList encBits p.2).length + p.1.length + 1 + 1) := by
      nlinarith
    calc c * _ ≤ c * ((4 * cF + 4 * D + 16) * _) := Nat.mul_le_mul_left c hinner
      _ = (c * (4 * cF + 4 * D + 16)) * _ := (Nat.mul_assoc ..).symm
      _ ≤ (c * (4 * cF + 4 * D + 16) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hm_le := length_encList_maskActive_le p.1 p.2
    calc (encList encBits (maskActive p.1 p.2)).length
        ≤ (encList encBits p.2).length := hm_le
      _ ≤ (encList encBits p.2).length + p.1.length + 1 + 1 := by omega
      _ ≤ (c * (4 * cF + 4 * D + 16) + 1) * _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Streaming `O(m^2)` realization of Pass 1 (`findFirstActiveDiff`). -/
@[expose] def findFirstActiveDiffFast (u : List Bool) (d : ℕ) (zs₁ zs₂ : List (List Bool)) :
    Option (ℕ × List Bool × List Bool) :=
  let uPref := u.take d
  let m1 := maskActive uPref zs₁
  let m2 := maskActive uPref zs₂
  let idx := firstDiffIdx m1 m2
  if idx < d then
    some (idx, (m1.drop idx).headD [], (m2.drop idx).headD [])
  else none

private lemma headD_drop_eq_getD_list (l : List (List Bool)) (k : ℕ) :
    (l.drop k).headD [] = l.getD k [] := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    cases hd : l.drop k with
    | nil => have := congrArg List.length hd; simp at this; omega
    | cons a rest =>
      have h0 : (l.drop k)[0]? = some (l[k]'hk) := by
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk]
      rw [hd] at h0; simpa using h0
  · rw [List.drop_of_length_le (not_lt.mp hk), List.headD_nil,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hk), Option.getD_none]

/-- `findFirstActiveDiffFast` agrees identically with `findFirstActiveDiff` whenever `d` is
bounded by the lengths of `u`, `zs₁`, and `zs₂`. -/
theorem findFirstActiveDiffFast_eq {u : List Bool} {d : ℕ} {zs₁ zs₂ : List (List Bool)}
    (hu : d ≤ u.length) (hz1 : d ≤ zs₁.length) (hz2 : d ≤ zs₂.length) :
    findFirstActiveDiffFast u d zs₁ zs₂ = findFirstActiveDiff u d zs₁ zs₂ := by
  set uPref := u.take d
  have hup_len : uPref.length = d := by simp [uPref, Nat.min_eq_left hu]
  have hup_getD : ∀ j, j < d → uPref.getD j false = u.getD j false := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < uPref.length),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj.trans_le hu),
      Option.getD_some, Option.getD_some]
    simp [uPref]
  set m1 := maskActive uPref zs₁
  set m2 := maskActive uPref zs₂
  have hm1_len : m1.length = d := by rw [length_maskActive, hup_len, Nat.min_eq_left hz1]
  have hm2_len : m2.length = d := by rw [length_maskActive, hup_len, Nat.min_eq_left hz2]
  have hm1_get : ∀ j, j < d → m1.getD j [] = if u.getD j false then zs₁.getD j [] else [] :=
    fun j hj => by
      rw [getD_maskActive (by omega) (hj.trans_le hz1), hup_getD j hj]
  have hm2_get : ∀ j, j < d → m2.getD j [] = if u.getD j false then zs₂.getD j [] else [] :=
    fun j hj => by
      rw [getD_maskActive (by omega) (hj.trans_le hz2), hup_getD j hj]
  rcases firstDiffIdx_spec m1 m2 with ⟨hpre, hne⟩
  have hspec := findFirstActiveDiff_spec u d zs₁ zs₂
  set idx := firstDiffIdx m1 m2
  have hidx_le : idx ≤ d := by simpa [hm1_len] using firstDiffIdx_le_left m1 m2
  unfold findFirstActiveDiffFast
  dsimp only
  change (if idx < d then some (idx, (m1.drop idx).headD [], (m2.drop idx).headD []) else none) = _
  cases hres : findFirstActiveDiff u d zs₁ zs₂ with
  | none =>
    rw [hres] at hspec
    have hge : ¬ idx < d := by
      intro hlt
      have hdiff := hne (by omega) (by omega)
      rw [hm1_get idx hlt, hm2_get idx hlt] at hdiff
      cases hbit : u.getD idx false
      · rw [hbit] at hdiff; simp at hdiff
      · simp only [hbit, ↓reduceIte] at hdiff
        exact hdiff (hspec idx hlt hbit)
    simp [hge]
  | some val =>
    rcases val with ⟨j, a₁, a₂⟩
    rw [hres] at hspec
    rcases hspec with ⟨hjd, hju, ha1, ha2, hne_a, hall⟩
    have hidx_eq : idx = j := by
      rcases lt_trichotomy idx j with hlt | heq | hgt
      · exfalso
        have hdiff := hne (by omega) (by omega)
        rw [hm1_get idx (hlt.trans hjd), hm2_get idx (hlt.trans hjd)] at hdiff
        cases hbit : u.getD idx false
        · rw [hbit] at hdiff; simp at hdiff
        · simp only [hbit, ↓reduceIte] at hdiff
          exact hdiff (hall idx hlt hbit)
      · exact heq
      · exfalso
        have heq_m := hpre j hgt
        rw [hm1_get j hjd, hm2_get j hjd, hju] at heq_m
        simp only [↓reduceIte] at heq_m
        exact hne_a (by rw [ha1, ha2, heq_m])
    subst hidx_eq
    simp only [hjd, ↓reduceIte, headD_drop_eq_getD_list, hm1_get idx hjd, hm2_get idx hjd, hju,
      ha1, ha2]

/-- **`O(m^2)` streaming computability of `findFirstActiveDiffFast`** on `(u, (d, (zs₁, zs₂)))`. -/
theorem computableInO_findFirstActiveDiffFast :
    ComputableInO
      (fun q : List Bool × ℕ × List (List Bool) × List (List Bool) =>
        findFirstActiveDiffFast q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encBits (encPair encUnary (encPair (encList encBits) (encList encBits))))
      (encOption (encPair encUnary (encPair encBits encBits)))
      (fun q => q.1.length + q.2.1 +
        (q.2.2.1.length + q.2.2.2.length) * (q.2.1 + 1) +
        (encList encBits q.2.2.1).length + (encList encBits q.2.2.2).length + 1)
      (fun q => q.1.length + q.2.1 +
        (encList encBits q.2.2.1).length + (encList encBits q.2.2.2).length + 1) := by
  let encIn := encPair encBits (encPair encUnary (encPair (encList encBits) (encList encBits)))
  have hu := ComputableInO.fst encBits (encPair encUnary
    (encPair (encList encBits) (encList encBits)))
  have hr := ComputableInO.snd encBits (encPair encUnary
    (encPair (encList encBits) (encList encBits)))
  have hd := (ComputableInO.fst encUnary (encPair (encList encBits) (encList encBits))).comp hr
  have hzs := (ComputableInO.snd encUnary (encPair (encList encBits) (encList encBits))).comp hr
  have hzs1 := (ComputableInO.fst (encList encBits) (encList encBits)).comp hzs
  have hzs2 := (ComputableInO.snd (encList encBits) (encList encBits)).comp hzs
  have huPref := computableInO_takeBits.comp (hu.prod hd)
  have hm1 := computableInO_maskActive.comp (huPref.prod hzs1)
  have hm2 := computableInO_maskActive.comp (huPref.prod hzs2)
  have hidx := computableInO_firstDiffIdx.comp (hm1.prod hm2)
  have hlt := ComputableInO.not' (computableInO_natLe_linear.comp
    ((ComputableInO.unaryToNat.comp hd).prod (ComputableInO.unaryToNat.comp hidx)))
  have ha1 := (ComputableInO.headD' (enc := encBits) []).comp_linear (ComputableInO.drop' hm1 hidx)
  have ha2 := (ComputableInO.headD' (enc := encBits) []).comp_linear (ComputableInO.drop' hm2 hidx)
  have hsome := ComputableInO.some'.comp_linear (hidx.prod (ha1.prod ha2))
  have hnone := ComputableInO.constZero (encIn := encIn)
    (encMid := encOption (encPair encUnary (encPair encBits encBits))) none
  have hite := hlt.ite hsome hnone
  have hlt_eq : ∀ a b : ℕ, (!decide (b ≤ a)) = decide (a < b) := fun a b => by
    by_cases h : a < b
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  refine (hite.of_enc_eq fun q => by
    simp only [Function.comp_apply, hlt_eq, findFirstActiveDiffFast, decide_eq_true_eq]).mono 2048
      (fun q => ?_) (fun q => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate, encIn]
      set uPref := q.1.take q.2.1
      set m1 := maskActive uPref q.2.2.1
      set m2 := maskActive uPref q.2.2.2
      set idx := firstDiffIdx m1 m2
      have hup_le : uPref.length ≤ q.2.1 := List.length_take_le _ _
      have hm1_le : (encList encBits m1).length ≤ (encList encBits q.2.2.1).length :=
        length_encList_maskActive_le _ _
      have hm2_le : (encList encBits m2).length ≤ (encList encBits q.2.2.2).length :=
        length_encList_maskActive_le _ _
      have hidx_le : idx ≤ q.2.1 := by
        have h1 := firstDiffIdx_le_left m1 m2
        have h2 : m1.length ≤ uPref.length := by rw [length_maskActive]; exact Nat.min_le_left _ _
        omega
      have ha1_le : ((m1.drop idx).headD []).length ≤ (encList encBits q.2.2.1).length :=
        ((length_headD_le_encList_codec _).trans (length_encList_drop_le_codec _ _)).trans hm1_le
      have ha2_le : ((m2.drop idx).headD []).length ≤ (encList encBits q.2.2.2).length :=
        ((length_headD_le_encList_codec _).trans (length_encList_drop_le_codec _ _)).trans hm2_le
      have hnat_d : (encNat q.2.1).length ≤ q.2.1 := length_encNat_le_self _
      have hnat_i : (encNat idx).length ≤ q.2.1 := (length_encNat_le_self _).trans hidx_le
      have hmul1 : q.2.2.1.length * (uPref.length + 1) ≤ q.2.2.1.length * (q.2.1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul2 : q.2.2.2.length * (uPref.length + 1) ≤ q.2.2.2.length * (q.2.1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul_tot : q.2.2.1.length * (q.2.1 + 1) + q.2.2.2.length * (q.2.1 + 1) =
          (q.2.2.1.length + q.2.2.2.length) * (q.2.1 + 1) := by ring
      split_ifs <;> omega

/-- Encoded and component length bounds for `findFirstActiveDiffFast`. -/
theorem findFirstActiveDiffFast_bounds (u : List Bool) (d : ℕ)
    (zs₁ zs₂ : List (List Bool)) (mVal : ℕ) (hd : d ≤ mVal) :
    let p := findFirstActiveDiffFast u d zs₁ zs₂
    (encOption (encPair encUnary (encPair encBits encBits)) p).length ≤
      4 * mVal + 2 * (encList encBits zs₁).length + (encList encBits zs₂).length + 16 ∧
    (p.getD (0, [], [])).1 ≤ mVal ∧
    (p.getD (0, [], [])).2.1.length ≤ (encList encBits zs₁).length ∧
    (p.getD (0, [], [])).2.2.length ≤ (encList encBits zs₂).length := by
  dsimp only [findFirstActiveDiffFast]
  split_ifs with hlt
  · have h1 : (((maskActive (u.take d) zs₁).drop (firstDiffIdx (maskActive (u.take d) zs₁)
        (maskActive (u.take d) zs₂))).headD []).length ≤ (encList encBits zs₁).length :=
      (length_headD_le_encList_codec _).trans
        ((length_encList_drop_le_codec _ _).trans (length_encList_maskActive_le _ _))
    have h2 : (((maskActive (u.take d) zs₂).drop (firstDiffIdx (maskActive (u.take d) zs₁)
        (maskActive (u.take d) zs₂))).headD []).length ≤ (encList encBits zs₂).length :=
      (length_headD_le_encList_codec _).trans
        ((length_encList_drop_le_codec _ _).trans (length_encList_maskActive_le _ _))
    refine ⟨?_, by simp only [Option.getD_some]; omega, h1, h2⟩
    simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate]
    omega
  · simp [encOption_none]

end

end CslibFrontier.Complexity
