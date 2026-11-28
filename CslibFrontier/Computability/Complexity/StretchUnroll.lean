/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Complexity.HistreeCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.LinearWordOps

/-!
# Stretch Amplification and Backwards Unrolling for Weak-to-Strong Range Avoidance

This module constructs the deterministic `m`-fold stretch amplification `ampDouble` mapping any
weakly expanding generator `G : {0, 1}^m → {0, 1}^{m + 1}` (`m ≥ 1`) to a length-doubling
generator `ampDouble m G : {0, 1}^m → {0, 1}^{2m}`, together with its length-clamped multi-tape
realization `ampDoubleClamped` running in time `O((m + 1) * (T + 1) + |x| + 1)` and space
`O(T + |x| + 1)`, and the streaming backwards-unrolling witness codec (`encodeUnrollWit` /
`decodeUnrollWit`) and maximality-based avoidance lemma, all under standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.ampStep`, `CslibFrontier.Complexity.ampDouble`: `m`-fold stretch
  amplification from `m → m + 1` to `m → 2m`, accumulating extra output bits in reverse order for
  linear-pass backwards unrolling.
* `CslibFrontier.Complexity.ampStepClamped`, `CslibFrontier.Complexity.ampDoubleClamped`:
  unconditionally length-clamped multi-tape realization of `ampDouble`.
* `CslibFrontier.Complexity.unrollWitLen`, `CslibFrontier.Complexity.encodeUnrollWit`,
  `CslibFrontier.Complexity.decodeUnrollWit`: fixed-length padded unrolling witness codec placing
  the
  candidate avoiding string `z ∈ {0, 1}^{m + 1}` in the leading `m + 1` raw bits.
* `CslibFrontier.Complexity.checkUnrollChain`: single-pass streaming backwards-unrolling chain
  verifier.

## Main results

* `CslibFrontier.Complexity.length_ampDouble`, `CslibFrontier.Complexity.ampDoubleClamped_eq`,
  `CslibFrontier.Complexity.computableInO_ampDoubleClamped`: exactness and `O((m + 1) * (T + 1))`
  complexity of stretch amplification.
* `CslibFrontier.Complexity.decodeUnrollWit_encodeUnrollWit`,
  `CslibFrontier.Complexity.computableInO_decodeUnrollWit`: round-trip correctness and
  `O((m + 1) * (T + 1) + |w| + 1)` complexity of the unrolling witness decoder.
* `CslibFrontier.Complexity.avoids_of_max_unrollChain`: any maximal-length valid backwards-unrolling
  chain from a string avoiding `ampDouble m G` produces a string `z` avoiding `G`.

-/

namespace CslibFrontier.Complexity

open Cslib Turing Turing.MultiTapeTM

public section

/-! ### `m`-fold stretch amplification `m → 2m` -/

/-- One step of stretch amplification for `G : {0, 1}^m → {0, 1}^{m + 1}`: feeds the current
`m`-bit state through `G`, keeps the leading `m` bits as the next state, and prepends the trailing
extra bit to the accumulator. -/
@[expose] def ampStep (mVal : ℕ) (G : List Bool → List Bool)
    (st : List Bool × List Bool) : List Bool × List Bool :=
  let y := G st.1
  (y.take mVal, y.getD mVal false :: st.2)

/-- `m`-fold stretch amplification `ampDouble mVal G : {0, 1}^{mVal} → {0, 1}^{2 * mVal}`. -/
@[expose] def ampDouble (mVal : ℕ) (G : List Bool → List Bool) (x : List Bool) : List Bool :=
  let st := (ampStep mVal G)^[mVal] (x, [])
  st.1 ++ st.2

@[simp] theorem ampDouble_zero (G : List Bool → List Bool) (x : List Bool) :
    ampDouble 0 G x = x := by
  simp [ampDouble]

/-- Exact output length of `ampDouble`: when `G` maps `{0, 1}^m` to `{0, 1}^{m + 1}`, `ampDouble`
maps `{0, 1}^m` to `{0, 1}^{2m}`. -/
theorem length_ampDouble {mVal : ℕ} {G : List Bool → List Bool}
    (hG : ∀ x, x.length = mVal → (G x).length = mVal + 1)
    {x : List Bool} (hx : x.length = mVal) :
    (ampDouble mVal G x).length = 2 * mVal := by
  have hiter : ∀ k, ((ampStep mVal G)^[k] (x, [])).1.length = mVal ∧
      ((ampStep mVal G)^[k] (x, [])).2.length = k := by
    intro k
    induction k with
    | zero => exact ⟨hx, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨h1, h2⟩
      dsimp only [ampStep]
      have hlen := hG _ h1
      exact ⟨by simp [hlen], by simp [h2]⟩
  have h := hiter mVal
  simp only [ampDouble, List.length_append, h.1, h.2]
  omega

/-- Length-clamped single step of stretch amplification on state `((n, mVal), (s, acc))`. -/
@[expose] def ampStepClamped (G : ℕ → List Bool → List Bool)
    (st : (ℕ × ℕ) × (List Bool × List Bool)) : (ℕ × ℕ) × (List Bool × List Bool) :=
  let n := st.1.1
  let mVal := st.1.2
  let y := G n (st.2.1.take mVal)
  ((n, mVal), (y.take mVal, (y.getD mVal false :: st.2.2).take mVal))

/-- Unconditionally length-clamped multi-tape realization of `ampDouble`. -/
@[expose] def ampDoubleClamped (m : ℕ → ℕ) (G : ℕ → List Bool → List Bool)
    (n : ℕ) (x : List Bool) : List Bool :=
  let st := (ampStepClamped G)^[m n] ((n, m n), (x.take (m n), []))
  st.2.1 ++ st.2.2

private lemma ampStepClamped_inv (G : ℕ → List Bool → List Bool)
    (n mVal : ℕ) (x : List Bool) (k : ℕ) :
    let st := (ampStepClamped G)^[k] ((n, mVal), (x.take mVal, []))
    st.1.1 = n ∧ st.1.2 = mVal ∧ st.2.1.length ≤ mVal ∧ st.2.2.length ≤ mVal := by
  induction k with
  | zero => exact ⟨rfl, rfl, List.length_take_le _ _, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases hst : (ampStepClamped G)^[k] ((n, mVal), (x.take mVal, [])) with
      ⟨⟨n', m'⟩, ⟨s, acc⟩⟩
    rw [hst] at ih
    dsimp only at ih
    rcases ih with ⟨rfl, rfl, _, _⟩
    exact ⟨rfl, rfl, List.length_take_le _ _, List.length_take_le _ _⟩

/-- On length-`m n` inputs, `ampDoubleClamped` agrees identically with `ampDouble`. -/
theorem ampDoubleClamped_eq {m : ℕ → ℕ} {G : ℕ → List Bool → List Bool} {n : ℕ}
    (hG : ∀ x, x.length = m n → (G n x).length = m n + 1)
    {x : List Bool} (hx : x.length = m n) :
    ampDoubleClamped m G n x = ampDouble (m n) (G n) x := by
  have hiter : ∀ k ≤ m n,
      let stC := (ampStepClamped G)^[k] ((n, m n), (x, []))
      let stM := (ampStep (m n) (G n))^[k] (x, [])
      stC.1 = (n, m n) ∧ stC.2 = stM ∧ stM.1.length = m n ∧ stM.2.length = k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, hx, rfl⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨h1, h2, hs, hacc⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases hstM : (ampStep (m n) (G n))^[k] (x, []) with ⟨s, acc⟩
      have hstC : (ampStepClamped G)^[k] ((n, m n), (x, [])) = ((n, m n), (s, acc)) :=
        Prod.ext h1 (h2.trans hstM)
      rw [hstC]
      rw [hstM] at hs hacc
      dsimp only at hs hacc
      have hlen := hG s hs
      have hstep : ampStepClamped G ((n, m n), (s, acc)) =
          ((n, m n), ampStep (m n) (G n) (s, acc)) := by
        dsimp only [ampStepClamped, ampStep]
        rw [List.take_of_length_le hs.le,
          List.take_of_length_le (l := (G n s).getD (m n) false :: acc) (by simp [hacc]; omega)]
      rw [hstep]
      exact ⟨rfl, rfl, by simp [ampStep, hlen], by simp [ampStep, hacc]⟩
  have h := hiter (m n) le_rfl
  unfold ampDoubleClamped ampDouble
  dsimp only
  rw [List.take_of_length_le hx.le, h.2.1]

/-- **`O((m + 1) * (T + 1))` computability of `ampDoubleClamped`**. -/
theorem computableInO_ampDoubleClamped {m T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (fun p : ℕ × List Bool => ampDoubleClamped m G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => (m p.1 + 1) * (T p.1 + 1) + p.2.length + 1)
      (fun p => T p.1 + p.2.length + 1) := by
  let encIn := encPair encUnary encBits
  let encB := encPair (encPair encUnary encUnary) (encPair encBits encBits)
  obtain ⟨CG, hCG⟩ := hG.length_le
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n; have := length_encNat_le_self (m n); omega
  have hn_in := ComputableInO.fst encUnary encBits
  have hx_in := ComputableInO.snd encUnary encBits
  have hmu_in := hm_u.comp hn_in
  have hmb_in := hm_comp.comp hn_in
  have hx_cl := computableInO_takeBits.comp (hx_in.prod hmu_in)
  have hnil := ComputableInO.constZero (encIn := encIn) (encMid := encBits) ([] : List Bool)
  have hcnt : ComputableInO (fun p : ℕ × List Bool => m p.1) encIn encNat
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1) := by
    refine hmb_in.mono 8 (fun p => ?_) (fun p => ?_) <;>
      · simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
        have := hm_le p.1; omega
  have hinit : ComputableInO
      (fun p : ℕ × List Bool => ((p.1, m p.1), (p.2.take (m p.1), []))) encIn encB
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1) := by
    refine ((hn_in.prod hmu_in).prod (hx_cl.prod hnil)).mono 64 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate, encIn]
        have := hm_le p.1; omega
  have hstep : ComputableInO (ampStepClamped G) encB encB
      (fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.length + 1)
      (fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.length + 1) := by
    have hnm := ComputableInO.fst (encPair encUnary encUnary) (encPair encBits encBits)
    have hxy := ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)
    have hn := (ComputableInO.fst encUnary encUnary).comp hnm
    have hm := (ComputableInO.snd encUnary encUnary).comp hnm
    have hs := (ComputableInO.fst encBits encBits).comp hxy
    have hacc := (ComputableInO.snd encBits encBits).comp hxy
    have hy := hG.comp (hn.prod (computableInO_takeBits.comp (hs.prod hm)))
    have hs' := computableInO_takeBits.comp (hy.prod hm)
    have hbit := computableInO_getDBits.comp (hy.prod hm)
    have hbsing := ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits)
      fun b => [b]).inO_one).comp_linear hbit
    have hacc' := computableInO_takeBits.comp ((ComputableInO.bitsAppend' hbsing hacc).prod hm)
    refine ((hnm.prod (hs'.prod hacc')).of_enc_eq fun _ => rfl).mono (64 * CG + 128)
      (fun st => ?_) (fun st => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate, List.length_append, List.length_singleton]
        set Y := T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.length + 1
        have hscl : (st.2.1.take st.1.2).length ≤ st.2.1.length := List.length_take_le' _ _
        have hylen : (G st.1.1 (st.2.1.take st.1.2)).length ≤ CG * (2 * Y) := by
          have h := hCG (st.1.1, st.2.1.take st.1.2)
          simp only [encBits_apply] at h
          exact h.trans (Nat.mul_le_mul_left CG (by omega))
        have hyt : ((G st.1.1 (st.2.1.take st.1.2)).take st.1.2).length ≤
            (G st.1.1 (st.2.1.take st.1.2)).length := List.length_take_le' _ _
        have hRhs : (64 * CG + 128) * (Y + 1) =
            32 * (CG * (2 * Y)) + 64 * CG + 128 * Y + 128 := by ring
        rw [hRhs]
        omega
  have hiter := ComputableInO.iterate hcnt hinit hstep
    (R := fun p => 16 * (T p.1 + 1)) (Q := fun p => 16 * (T p.1 + 1))
    (B := fun p => 32 * (T p.1 + 1))
    (fun p k _ => by
      rcases ampStepClamped_inv G p.1 (m p.1) p.2 k with ⟨h1, h2, h3, h4⟩
      have := hm_le p.1; rw [h1, h2]; omega)
    (fun p k _ => by
      rcases ampStepClamped_inv G p.1 (m p.1) p.2 k with ⟨h1, h2, h3, h4⟩
      have := hm_le p.1; rw [h1, h2]; omega)
    (fun p k _ => by
      rcases ampStepClamped_inv G p.1 (m p.1) p.2 k with ⟨h1, h2, h3, h4⟩
      have := hm_le p.1
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, encB,
        h1, h2]
      omega)
  have hxy_out := (ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp
    hiter
  have hout := ComputableInO.bitsAppend'
    ((ComputableInO.fst encBits encBits).comp hxy_out)
    ((ComputableInO.snd encBits encBits).comp hxy_out)
  refine (hout.of_enc_eq fun _ => rfl).mono 256 (fun p => ?_) (fun p => ?_)
  · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate]
    have hmT := hm_le p.1
    have hsq : ((encNat (m p.1)).length + 1) ^ 2 ≤ 32 * (T p.1 + 1) :=
      (length_encNat_add_one_sq_le _).trans (by omega)
    have hmul : (m p.1 + 1) * (16 * (T p.1 + 1) + 32 * (T p.1 + 1) +
        ((encNat (m p.1)).length + 1) ^ 2) ≤ 80 * ((m p.1 + 1) * (T p.1 + 1)) := by
      have h1 : 16 * (T p.1 + 1) + 32 * (T p.1 + 1) + ((encNat (m p.1)).length + 1) ^ 2 ≤
          80 * (T p.1 + 1) := by omega
      calc (m p.1 + 1) * _ ≤ (m p.1 + 1) * (80 * (T p.1 + 1)) := Nat.mul_le_mul_left _ h1
        _ = 80 * ((m p.1 + 1) * (T p.1 + 1)) := by ring
    have hstF := ampStepClamped_inv G p.1 (m p.1) p.2 (m p.1)
    have h1 := hstF.1; have h2 := hstF.2.1; have h3 := hstF.2.2.1; have h4 := hstF.2.2.2
    have hTle : T p.1 + 1 ≤ (m p.1 + 1) * (T p.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [h1, h2]
    omega
  · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate]
    have hmT := hm_le p.1
    have hnl : (encNat (m p.1)).length ≤ T p.1 := (length_encNat_le_self _).trans (by omega)
    have hstF := ampStepClamped_inv G p.1 (m p.1) p.2 (m p.1)
    have h1 := hstF.1; have h2 := hstF.2.1; have h3 := hstF.2.2.1; have h4 := hstF.2.2.2
    rw [h1, h2]
    omega

/-! ### Streaming backwards-unrolling chain verifier -/

/-- State type for streaming backwards-unrolling verification:
`(((n, mVal), (cur, rRem)), (remLen, ok))`. -/
abbrev UnrollStreamState :=
  ((ℕ × ℕ) × (List Bool × List Bool)) × (List Bool × Bool)

/-- Canonical encoding of `UnrollStreamState`. -/
@[expose] def encUnrollStreamState : UnrollStreamState ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits encBool)

/-- One length-clamped streaming step of backwards-unrolling chain verification. -/
@[expose] def unrollStepClamped (G : ℕ → List Bool → List Bool)
    (p : UnrollStreamState × List Bool) : UnrollStreamState :=
  let st := p.1
  let t := p.2
  let n := st.1.1.1
  let mVal := st.1.1.2
  let cur := st.1.2.1
  let rRem := st.1.2.2
  let remLen := st.2.1
  let ok := st.2.2
  if !ok then st
  else
    let t' := t.take mVal
    let lenOk := decide (t.length = mVal)
    let eqOk := decide (G n t' = cur.take mVal ++ [rRem.headD false])
    (((n, mVal), (t', rRem.tail)), (remLen.tail, lenOk && eqOk))

/-- Single-pass streaming verifier for a backwards-unrolling chain `chain` from `(s_m, r_m)` to `z`,
simultaneously verifying `chain.length = lenTag.length` (when `chain =
  (...).take lenTag.length`). -/
@[expose] def checkUnrollChain (m : ℕ → ℕ) (G : ℕ → List Bool → List Bool)
    (n : ℕ) (s_m r_m z lenTag : List Bool) (chain : List (List Bool)) : Bool :=
  let mVal := m n
  let init : UnrollStreamState :=
    (((n, mVal), (s_m.take mVal, r_m.take mVal)), (lenTag.take mVal, true))
  let stEnd := (chain.take mVal).foldl (fun s t => unrollStepClamped G (s, t)) init
  stEnd.2.2 && stEnd.2.1.isEmpty && decide (z = stEnd.1.2.1 ++ [stEnd.1.2.2.headD false])

private lemma unrollStepClamped_false (G : ℕ → List Bool → List Bool)
    (st : UnrollStreamState) (h : st.2.2 = false) (l : List (List Bool)) :
    l.foldl (fun s t => unrollStepClamped G (s, t)) st = st := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.foldl_cons]
    have hs : unrollStepClamped G (st, t) = st := by
      dsimp only [unrollStepClamped]; rw [h]; rfl
    rw [hs, ih]

/-- Once the validity flag is `false`, `unrollStepClamped` leaves the state unchanged. -/
@[simp] theorem unrollStepClamped_of_false {G : ℕ → List Bool → List Bool}
    {st : UnrollStreamState} {x : List Bool} (h : st.2.2 = false) :
    unrollStepClamped G (st, x) = st := by
  dsimp only [unrollStepClamped]; rw [h]; rfl

/-- Evaluation of `checkUnrollChain` on the empty unrolling chain. -/
@[simp] theorem checkUnrollChain_nil {m : ℕ → ℕ} {G : ℕ → List Bool → List Bool} {n : ℕ}
    {s r z : List Bool} (hs : s.length = m n) (hr : r.length = m n) :
    checkUnrollChain m G n s r z [] [] = decide (z = s ++ [r.headD false]) := by
  unfold checkUnrollChain
  simp [List.take_of_length_le hs.le, List.take_of_length_le hr.le]

/-- Every accepted unrolling chain has `z.length = m n + 1` and all chain links of length `m n`. -/
theorem checkUnrollChain_lengths {m : ℕ → ℕ} {G : ℕ → List Bool → List Bool} {n : ℕ}
    {s r z : List Bool} {chain : List (List Bool)}
    (hs : s.length = m n) (hclen : chain.length < m n)
    (hok : checkUnrollChain m G n s r z (List.replicate chain.length true) chain = true) :
    z.length = m n + 1 ∧ ∀ t ∈ chain, t.length = m n := by
  have haux : ∀ (l : List (List Bool)) (st : UnrollStreamState),
      st.1.1.2 = m n → st.1.2.1.length = m n → st.2.2 = true →
      (l.foldl (fun u x => unrollStepClamped G (u, x)) st).2.2 = true →
      (l.foldl (fun u x => unrollStepClamped G (u, x)) st).1.2.1.length = m n ∧
        ∀ t ∈ l, t.length = m n := by
    intro l; induction l with
    | nil => intro st _ hlen _ _; exact ⟨hlen, fun _ h => nomatch h⟩
    | cons x l ih =>
      intro st hmst hlen hst hok'
      rw [List.foldl_cons] at hok' ⊢
      have hs1 : unrollStepClamped G (st, x) =
          (((st.1.1.1, st.1.1.2), (x.take st.1.1.2, st.1.2.2.tail)),
            (st.2.1.tail, decide (x.length = st.1.1.2) &&
              decide (G st.1.1.1 (x.take st.1.1.2) =
                st.1.2.1.take st.1.1.2 ++ [st.1.2.2.headD false]))) := by
        dsimp only [unrollStepClamped]; rw [hst]; rfl
      rw [hs1] at hok' ⊢
      cases hc : (decide (x.length = st.1.1.2) &&
          decide (G st.1.1.1 (x.take st.1.1.2) =
            st.1.2.1.take st.1.1.2 ++ [st.1.2.2.headD false]))
      · rw [hc] at hok'; rw [unrollStepClamped_false G _ rfl l] at hok'; exact Bool.noConfusion hok'
      · rw [hc] at hok'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hxlen : x.length = m n := hc.1.trans hmst
        have htake : (x.take st.1.1.2).length = m n := by
          rw [hmst, List.take_of_length_le hxlen.le]; exact hxlen
        rcases ih (((st.1.1.1, st.1.1.2), (x.take st.1.1.2, st.1.2.2.tail)),
          (st.2.1.tail, true)) hmst htake rfl hok' with ⟨h1, h2⟩
        exact ⟨h1, fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hxlen
          · exact h2 t ht'⟩
  unfold checkUnrollChain at hok
  dsimp only at hok
  rw [List.take_of_length_le hs.le, List.take_of_length_le hclen.le] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases haux chain _ rfl hs rfl hok.1.1 with ⟨hcur, hmem⟩
  exact ⟨by rw [hok.2, List.length_append, List.length_singleton, hcur], hmem⟩

private lemma drop_tail_eq_drop_succ {α : Type*} (u : List α) (k : ℕ) :
    u.tail.drop k = u.drop (k + 1) := by
  cases u <;> simp

private lemma unrollFold_spec {G : ℕ → List Bool → List Bool} {n mVal : ℕ} :
    ∀ (chain : List (List Bool)) (s r rem : List Bool),
      s.length = mVal → chain.length ≤ r.length →
      (chain.foldl (fun st t => unrollStepClamped G (st, t))
        (((n, mVal), (s, r)), (rem, true))).2.2 = true →
      let stEnd := chain.foldl (fun st t => unrollStepClamped G (st, t))
        (((n, mVal), (s, r)), (rem, true))
      stEnd.1.2.1.length = mVal ∧
      stEnd.1.2.2 = r.drop chain.length ∧
      stEnd.2.1 = rem.drop chain.length ∧
      (ampStep mVal (G n))^[chain.length] (stEnd.1.2.1, r.drop chain.length) = (s, r) := by
  intro chain
  induction chain with
  | nil =>
    intro s r rem hs _ _
    exact ⟨hs, rfl, rfl, rfl⟩
  | cons t rest ih =>
    intro s r rem hs hr hok
    dsimp only
    rw [List.foldl_cons] at hok ⊢
    rcases r with _ | ⟨b, r'⟩
    · simp at hr
    have hstep : unrollStepClamped G ((((n, mVal), (s, b :: r')), (rem, true)), t) =
        (((n, mVal), (t.take mVal, r')),
          (rem.tail, decide (t.length = mVal) && decide (G n (t.take mVal) = s ++ [b]))) := by
      dsimp only [unrollStepClamped]
      rw [List.take_of_length_le hs.le]
      rfl
    rw [hstep] at hok ⊢
    cases hcond : (decide (t.length = mVal) && decide (G n (t.take mVal) = s ++ [b]))
    · rw [hcond] at hok
      rw [unrollStepClamped_false G _ rfl rest] at hok
      exact Bool.noConfusion hok
    · rw [hcond] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨htlen, hGt⟩
      rw [List.take_of_length_le htlen.le] at hGt hok ⊢
      rcases ih t r' rem.tail htlen (by simp at hr; omega) hok with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by simpa using h2, by simpa [drop_tail_eq_drop_succ] using h3, ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply']
      simp only [List.drop_succ_cons]
      rw [h4]
      dsimp only [ampStep]
      rw [hGt, List.take_left' hs, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hs]), Option.getD_some,
        List.getElem_append_right hs.le]
      simp [hs]

private lemma unrollFold_extend {G : ℕ → List Bool → List Bool} {n mVal : ℕ}
    (s r rem : List Bool) (chain : List (List Bool)) (t : List Bool)
    (hs : s.length = mVal) (hrem : rem.length = chain.length) (hchain_ok :
      (chain.foldl (fun st x => unrollStepClamped G (st, x))
        (((n, mVal), (s, r)), (rem, true))).2.2 = true)
    (hr : chain.length < r.length)
    (ht : t.length = mVal)
    (hGt : G n t =
      (chain.foldl (fun st x => unrollStepClamped G (st, x))
        (((n, mVal), (s, r)), (rem, true))).1.2.1 ++
      [((chain.foldl (fun st x => unrollStepClamped G (st, x))
        (((n, mVal), (s, r)), (rem, true))).1.2.2).headD false]) :
    let stEnd' := (chain ++ [t]).foldl (fun st x => unrollStepClamped G (st, x))
      (((n, mVal), (s, r)), (rem ++ [true], true))
    stEnd'.1.1 = (n, mVal) ∧ stEnd'.1.2.1 = t ∧
    stEnd'.1.2.2 = r.drop (chain.length + 1) ∧
    stEnd'.2.1 = rem.drop chain.length ∧ stEnd'.2.2 = true := by
  have hrem_indep : ∀ (l : List (List Bool)) (st : UnrollStreamState) (rem' : List Bool),
      let a := l.foldl (fun u x => unrollStepClamped G (u, x)) st
      let b := l.foldl (fun u x => unrollStepClamped G (u, x)) (st.1, (rem', st.2.2))
      b.1 = a.1 ∧ b.2.2 = a.2.2 ∧ (a.2.2 = true → b.2.1 = rem'.drop l.length) := by
    intro l
    induction l with
    | nil => intro st rem'; exact ⟨rfl, rfl, fun _ => rfl⟩
    | cons x l ih =>
      intro st rem'
      cases hok : st.2.2
      · dsimp only
        rw [unrollStepClamped_false G st hok, unrollStepClamped_false G (st.1, (rem', false)) rfl]
        exact ⟨rfl, hok.symm, fun h => by rw [hok] at h; exact Bool.noConfusion h⟩
      · dsimp only
        rw [List.foldl_cons, List.foldl_cons]
        have hs1 : unrollStepClamped G (st, x) =
            (((st.1.1.1, st.1.1.2), (x.take st.1.1.2, st.1.2.2.tail)),
              (st.2.1.tail, decide (x.length = st.1.1.2) &&
                decide (G st.1.1.1 (x.take st.1.1.2) =
                  st.1.2.1.take st.1.1.2 ++ [st.1.2.2.headD false]))) := by
          dsimp only [unrollStepClamped]; rw [hok]; rfl
        have hs2 : unrollStepClamped G ((st.1, (rem', true)), x) =
            (((st.1.1.1, st.1.1.2), (x.take st.1.1.2, st.1.2.2.tail)),
              (rem'.tail, decide (x.length = st.1.1.2) &&
                decide (G st.1.1.1 (x.take st.1.1.2) =
                  st.1.2.1.take st.1.1.2 ++ [st.1.2.2.headD false]))) := by
          dsimp only [unrollStepClamped]; rfl
        rw [hs1, hs2]
        rcases ih _ rem'.tail with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun ha => by simpa [drop_tail_eq_drop_succ] using h3 ha⟩
  have hind := hrem_indep chain (((n, mVal), (s, r)), (rem, true)) (rem ++ [true])
  have hsp := unrollFold_spec (G := G) (n := n) (mVal := mVal) chain s r rem hs hr.le hchain_ok
  set st1 := chain.foldl (fun st x => unrollStepClamped G (st, x))
    (((n, mVal), (s, r)), (rem, true))
  set st2 := chain.foldl (fun st x => unrollStepClamped G (st, x))
    (((n, mVal), (s, r)), (rem ++ [true], true))
  have h11 : st1.1.1 = (n, mVal) := by
    have haux : ∀ (l : List (List Bool)) (st : UnrollStreamState),
        st.1.1 = (n, mVal) →
          (l.foldl (fun u x => unrollStepClamped G (u, x)) st).1.1 = (n, mVal) := by
      intro l; induction l with
      | nil => intro _ h; exact h
      | cons x l ih =>
        intro st h; rw [List.foldl_cons]; refine ih _ ?_
        dsimp only [unrollStepClamped]; split_ifs <;> exact h
    exact haux chain _ rfl
  have hst2_eq : st2 = (((n, mVal), (st1.1.2.1, r.drop chain.length)),
      ((rem ++ [true]).drop chain.length, true)) := by
    rcases hst2 : st2 with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    dsimp only at hind
    rw [hst2] at hind
    have h1 := hind.1; have h2 := hind.2.1; have h3 := hind.2.2 hchain_ok
    dsimp only at h1 h2 h3
    have ha : a = (n, mVal) := (congrArg Prod.fst h1).trans h11
    have hb : b = (st1.1.2.1, r.drop chain.length) := by
      have h' : b = st1.1.2 := congrArg Prod.snd h1
      rw [h']; exact Prod.ext rfl hsp.2.1
    rw [ha, hb, h3, h2, hchain_ok]
  dsimp only
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (unrollStepClamped G (st2, t)).1.1 = (n, mVal) ∧
    (unrollStepClamped G (st2, t)).1.2.1 = t ∧
    (unrollStepClamped G (st2, t)).1.2.2 = r.drop (chain.length + 1) ∧
    (unrollStepClamped G (st2, t)).2.1 = rem.drop chain.length ∧
    (unrollStepClamped G (st2, t)).2.2 = true
  rw [hst2_eq]
  dsimp only [unrollStepClamped]
  rw [List.take_of_length_le ht.le, List.take_of_length_le hsp.1.le, ← hsp.2.1, hGt,
    decide_eq_true ht, decide_eq_true rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self, true_and, and_true]
  refine ⟨?_, ?_⟩
  · rw [hsp.2.1, List.tail_drop]
  · rw [← hrem, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
      List.tail_cons]

/-- **Combinatorial unrolling avoidance theorem**: if `s_m ++ r_m` avoids `ampDouble mVal G`
and `chain` is a maximal-length (`< mVal`) valid unrolling chain from `(s_m, r_m)` to `z`, then
`z` avoids `G`. -/
theorem avoids_of_max_unrollChain {m : ℕ → ℕ} {G : ℕ → List Bool → List Bool} {n : ℕ}
    {s_m r_m z : List Bool} {chain : List (List Bool)}
    (hs : s_m.length = m n) (hr : r_m.length = m n)
    (hav : AvoidsMap (m n) (2 * m n) (ampDouble (m n) (G n)) (s_m ++ r_m))
    (hclen : chain.length < m n)
    (hok : checkUnrollChain m G n s_m r_m z (List.replicate chain.length true) chain = true)
    (hmax : ∀ (z' : List Bool) (chain' : List (List Bool)),
      chain'.length < m n →
      checkUnrollChain m G n s_m r_m z' (List.replicate chain'.length true) chain' = true →
      chain'.length ≤ chain.length) :
    AvoidsMap (m n) (m n + 1) (G n) z := by
  unfold checkUnrollChain at hok
  dsimp only at hok
  rw [List.take_of_length_le hs.le, List.take_of_length_le hr.le,
    List.take_of_length_le (by simp; omega), List.take_of_length_le hclen.le] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hfold_ok, _⟩, hz_eq⟩
  have hsp := unrollFold_spec (G := G) (n := n) (mVal := m n) chain s_m r_m
    (List.replicate chain.length true) hs (by omega) hfold_ok
  refine ⟨by rw [hz_eq, List.length_append, List.length_singleton, hsp.1], fun t ht hGt => ?_⟩
  by_cases hlt : chain.length + 1 < m n
  · -- Extend `chain` by `t`, contradicting maximality of `chain.length`.
    let stEnd := chain.foldl (fun st x => unrollStepClamped G (st, x))
      (((n, m n), (s_m, r_m)), (List.replicate chain.length true, true))
    have hGt' : G n t = stEnd.1.2.1 ++ [stEnd.1.2.2.headD false] := hGt.trans hz_eq
    have hext := unrollFold_extend s_m r_m (List.replicate chain.length true) chain t
      hs (List.length_replicate) hfold_ok (by omega) ht hGt'
    let z' := t ++ [(r_m.drop (chain.length + 1)).headD false]
    have hok' : checkUnrollChain m G n s_m r_m z'
        (List.replicate (chain ++ [t]).length true) (chain ++ [t]) = true := by
      unfold checkUnrollChain
      dsimp only
      have hlen' : (chain ++ [t]).length = chain.length + 1 := by simp
      have hrep : List.replicate (chain ++ [t]).length true =
          List.replicate chain.length true ++ [true] := by
        rw [hlen', List.replicate_succ']
      rw [List.take_of_length_le hs.le, List.take_of_length_le hr.le,
        List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega), hrep]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hext.2.2.2.2, ?_⟩, ?_⟩
      · rw [hext.2.2.2.1, List.drop_of_length_le (by simp)]
        rfl
      · rw [hext.2.1, hext.2.2.1]
    have hle := hmax z' (chain ++ [t]) (by simp; omega) hok'
    simp at hle
  · -- `chain.length = m n - 1`, so `ampDouble (m n) (G n) t = s_m ++ r_m`, contradicting `hav`.
    have hceq : chain.length = m n - 1 := by omega
    have hdrop_len : (r_m.drop chain.length).length = 1 := by simp [hr, hceq]; omega
    rcases hdrop_eq : r_m.drop chain.length with _ | ⟨b0, rest0⟩
    · rw [hdrop_eq] at hdrop_len; simp at hdrop_len
    have hrest0 : rest0 = [] := by
      rw [hdrop_eq] at hdrop_len; exact List.eq_nil_of_length_eq_zero (by simpa using hdrop_len)
    subst hrest0
    have hstep0 : ampStep (m n) (G n) (t, []) =
        ((chain.foldl (fun st x => unrollStepClamped G (st, x))
          (((n, m n), (s_m, r_m)), (List.replicate chain.length true, true))).1.2.1,
          r_m.drop chain.length) := by
      dsimp only [ampStep]
      rw [hGt, hz_eq, hsp.2.1, hdrop_eq, List.headD_cons,
        List.take_left' hsp.1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hsp.1]), Option.getD_some,
        List.getElem_append_right hsp.1.le]
      simp [hsp.1]
    have hamp : ampDouble (m n) (G n) t = s_m ++ r_m := by
      unfold ampDouble
      have hiter_eq : (ampStep (m n) (G n))^[m n] (t, []) = (s_m, r_m) := by
        have hcnt : (ampStep (m n) (G n))^[m n] (t, []) =
            (ampStep (m n) (G n))^[chain.length + 1] (t, []) :=
          congrArg (fun k => (ampStep (m n) (G n))^[k] (t, [])) (by omega)
        rw [hcnt, Function.iterate_succ_apply, hstep0, hsp.2.2.2]
      rw [hiter_eq]
    exact hav.2 t ht hamp

/-! ### Streaming complexity of `checkUnrollChain` -/

private lemma unrollStream_inv_general (G : ℕ → List Bool → List Bool)
    (st₀ : UnrollStreamState) (chain : List (List Bool)) (j : ℕ) :
    let st := streamState st₀ (unrollStepClamped G) chain j
    st.1.1.1 = st₀.1.1.1 ∧ st.1.1.2 = st₀.1.1.2 ∧
    (st = st₀ ∨
      (st.1.2.1.length ≤ st₀.1.1.2 ∧ st.1.2.2.length ≤ st₀.1.2.2.length ∧
       st.2.1.length ≤ st₀.2.1.length)) := by
  have haux : ∀ (l : List (List Bool)) (st : UnrollStreamState),
      st.1.1.1 = st₀.1.1.1 → st.1.1.2 = st₀.1.1.2 →
      (st = st₀ ∨
        (st.1.2.1.length ≤ st₀.1.1.2 ∧ st.1.2.2.length ≤ st₀.1.2.2.length ∧
         st.2.1.length ≤ st₀.2.1.length)) →
      let res := l.foldl (fun s t => unrollStepClamped G (s, t)) st
      res.1.1.1 = st₀.1.1.1 ∧ res.1.1.2 = st₀.1.1.2 ∧
      (res = st₀ ∨
        (res.1.2.1.length ≤ st₀.1.1.2 ∧ res.1.2.2.length ≤ st₀.1.2.2.length ∧
         res.2.1.length ≤ st₀.2.1.length)) := by
    intro l
    induction l with
    | nil => intro st h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons t l ih =>
      intro st h1 h2 h3
      rw [List.foldl_cons]
      have hur : st.1.2.2.length ≤ st₀.1.2.2.length ∧ st.2.1.length ≤ st₀.2.1.length := by
        rcases h3 with rfl | ⟨_, h, hr⟩
        · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨h, hr⟩
      refine ih _ ?_ ?_ ?_
      · dsimp only [unrollStepClamped]; split_ifs <;> exact h1
      · dsimp only [unrollStepClamped]; split_ifs <;> exact h2
      · dsimp only [unrollStepClamped]
        split_ifs
        · exact h3
        · right
          exact ⟨by rw [← h2]; exact List.length_take_le _ _,
            by simp only [List.length_tail]; omega,
            by simp only [List.length_tail]; omega⟩
  exact haux (chain.take j) st₀ rfl rfl (Or.inl rfl)

private lemma length_encUnrollStreamState_le {n mVal : ℕ} {st : UnrollStreamState}
    (h1 : st.1.1.1 = n) (h2 : st.1.1.2 = mVal)
    (h3 : st.1.2.1.length ≤ mVal) (h4 : st.1.2.2.length ≤ mVal) (h5 : st.2.1.length ≤ mVal) :
    (encUnrollStreamState st).length ≤ 32 * (n + mVal + 1) := by
  rcases st with ⟨⟨⟨n', m'⟩, ⟨cur, rRem⟩⟩, ⟨remLen, ok⟩⟩
  dsimp only at h1 h2 h3 h4 h5
  subst h1; subst h2
  change (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits encBool) _).length ≤ _
  simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, encBool_apply,
    List.length_singleton]
  omega

private lemma length_encUnrollStreamState_stream_le (G : ℕ → List Bool → List Bool)
    (st₀ : UnrollStreamState) (chain : List (List Bool)) (j : ℕ) :
    (encUnrollStreamState (streamState st₀ (unrollStepClamped G) chain j)).length ≤
      (encUnrollStreamState st₀).length + 32 * (st₀.1.1.1 + st₀.1.1.2 + 1) := by
  rcases unrollStream_inv_general G st₀ chain j with ⟨h1, h2, h3⟩
  rcases h3 with heq | ⟨hc, hr, hrem⟩
  · rw [heq]; omega
  · set st := streamState st₀ (unrollStepClamped G) chain j
    have h0 : 2 * st₀.1.2.2.length + 2 * st₀.2.1.length ≤ (encUnrollStreamState st₀).length := by
      change _ ≤ (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
        (encPair encBits encBool) st₀).length
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
        encBool_apply,
        List.length_singleton]
      omega
    change (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
      (encPair encBits encBool) st).length ≤ _
    simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, encBool_apply,
      List.length_singleton, h1, h2]
    omega

private lemma sum_elem_len_le_encList_su (l : List (List Bool)) :
    ∑ j ∈ Finset.range l.length, (l[j]!.length + 1) ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_frame]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, encBits_apply]
    omega

private lemma length_encList_take_le_su (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.take k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with
    | zero => simp [encList_nil]
    | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      exact Nat.add_le_add_left (ih k) _

private lemma length_encList_drop_le_su (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.drop k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

private theorem computableInO_unrollStepClamped {T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (unrollStepClamped G) (encPair encUnrollStreamState encBits) encUnrollStreamState
      (fun p => T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.2.length + 1)
      (fun p => T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.2.length + 1) := by
  let encS := encUnrollStreamState
  obtain ⟨CG, hCG⟩ := hG.length_le
  have hs := ComputableInO.fst encS encBits
  have ht := ComputableInO.snd encS encBits
  have hL := (ComputableInO.fst (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits encBool)).comp hs
  have hR := (ComputableInO.snd (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits encBool)).comp hs
  have hnm := (ComputableInO.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp hL
  have hcr := (ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp hL
  have hn := (ComputableInO.fst encUnary encUnary).comp hnm
  have hm := (ComputableInO.snd encUnary encUnary).comp hnm
  have hcur := (ComputableInO.fst encBits encBits).comp hcr
  have hrRem := (ComputableInO.snd encBits encBits).comp hcr
  have hremLen := (ComputableInO.fst encBits encBool).comp hR
  have hok := (ComputableInO.snd encBits encBool).comp hR
  have ht' := computableInO_takeBits.comp (ht.prod hm)
  have hlenOk := (computableInO_eq_linear encNat).comp
    ((ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' ht)).prod
      (ComputableInO.unaryToNat.comp hm))
  have hout := hG.comp (hn.prod ht')
  have hbit := (computableInO_bitsHeadD false).comp hrRem
  have hbsing := ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits)
    fun b => [b]).inO_one).comp_linear hbit
  have hexp := ComputableInO.bitsAppend' (computableInO_takeBits.comp (hcur.prod hm)) hbsing
  have heqOk := computableInO_eqWords_linear.comp (hout.prod hexp)
  have hrTail := computableInO_bitsTail.comp hrRem
  have hremTail := computableInO_bitsTail.comp hremLen
  have hupd := (hnm.prod (ht'.prod hrTail)).prod (hremTail.prod (ComputableInO.and' hlenOk heqOk))
  have hall := (ComputableInO.not' hok).ite hs hupd
  refine (hall.of_enc_eq fun p => rfl).mono (256 * CG + 512)
      (fun p => ?_) (fun p => ?_) <;>
    · have hS_parts : p.1.1.1.1 + p.1.1.1.2 + p.1.1.2.1.length + p.1.1.2.2.length +
          p.1.2.1.length ≤ (encUnrollStreamState p.1).length := by
        change _ ≤ (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
          (encPair encBits encBool) p.1).length
        simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
          encBool_apply, List.length_singleton]
        omega
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, List.length_append, List.length_singleton, encBool_apply, encS]
      set Y := T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.2.length + 1
      have ht_cl : (p.2.take p.1.1.1.2).length ≤ p.2.length := List.length_take_le' _ _
      have hcur_cl : (p.1.1.2.1.take p.1.1.1.2).length ≤ p.1.1.2.1.length :=
        List.length_take_le' _ _
      have hG_le : (G p.1.1.1.1 (p.2.take p.1.1.1.2)).length ≤ CG * (2 * Y) := by
        have h := hCG (p.1.1.1.1, p.2.take p.1.1.1.2)
        simp only [encBits_apply] at h
        exact h.trans (Nat.mul_le_mul_left CG (by omega))
      have hnt := length_encNat_le_self p.2.length
      have hnm1 := length_encNat_le_self p.1.1.1.2
      have hrt : p.1.1.2.2.tail.length ≤ p.1.1.2.2.length := by simp
      have hremt : p.1.2.1.tail.length ≤ p.1.2.1.length := by simp
      have hRhs : (256 * CG + 512) * (Y + 1) =
          128 * (CG * (2 * Y)) + 256 * CG + 512 * Y + 512 := by ring
      rw [hRhs]
      split_ifs <;> omega

private theorem computableInO_unrollStreamPair {T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun p : UnrollStreamState × List (List Bool) =>
        p.2.foldl (fun s t => unrollStepClamped G (s, t)) p.1)
      (encPair encUnrollStreamState (encList encBits)) encUnrollStreamState
      (fun p => (p.2.length + 1) * (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 +
        p.1.1.1.2 + 1) + (encList encBits p.2).length)
      (fun p => T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
        (encList encBits p.2).length + 1) := by
  have hnextO := computableInO_unrollStepClamped hG
  have hfinO : ComputableInO (fun st : UnrollStreamState => st) encUnrollStreamState
      encUnrollStreamState (fun st => (encUnrollStreamState st).length + 1)
      (fun st => (encUnrollStreamState st).length + 1) :=
    (ComputableInO.id' (encMid := encUnrollStreamState)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hnextO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encPair encUnrollStreamState encBits)
      (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO hfinO
  let D := 128 * (cN + cE + 1)
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : UnrollStreamState × List (List Bool) =>
      p.2.foldl (fun s t => unrollStepClamped G (s, t)) p.1)
    (encIn := encPair encUnrollStreamState (encList encBits)) (encOut := encUnrollStreamState)
    (encA := encBits) (encS := encUnrollStreamState) (encE := encUnit)
    (encF := encUnrollStreamState)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun p => by simp [streamEmit_const_nil, streamState, encUnit_apply])
    (roundCost := fun p j =>
      D * (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
        p.2[j]!.length + 1))
    (sMax := fun p =>
      D * (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
        (encList encBits p.2).length + 1))
    (lMax := fun p =>
      (encUnrollStreamState p.1).length + 32 * (p.1.1.1.1 + p.1.1.1.2 + 1) +
        (encList encBits p.2).length)
    (fun p j hj => by
      have hi0 := unrollStream_inv_general G p.1 p.2 j
      have hl0 := length_encUnrollStreamState_stream_le G p.1 p.2 j
      have hl1 := length_encUnrollStreamState_stream_le G p.1 p.2 (j + 1)
      have hget : p.2[j]! = p.2[j] := by simp [hj]
      simp only [length_encPair, encBits_apply, hi0.1, hget, D]
      nlinarith)
    (fun p j hj => by
      have hi0 := unrollStream_inv_general G p.1 p.2 j
      have hl0 := length_encUnrollStreamState_stream_le G p.1 p.2 j
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [hi0.1, D]
      nlinarith)
    (fun p j _ => by
      have hl0 := length_encUnrollStreamState_stream_le G p.1 p.2 j
      omega)
    (fun p j hj => by
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply]; omega)
  rcases hc with ⟨kC, SC, hfinC, tmC, htmC⟩
  refine ComputableInO.of_bounds
    ⟨kC, SC, hfinC, tmC, fun p => (htmC p).computesInTimeAndSpace⟩
    ((c + 1) * (64 * cF + 64 * D + 256) + 1) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · have hsum_el := sum_elem_len_le_encList_su p.2
    set B := T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 + 1
    have hsum_le : ∑ j ∈ Finset.range p.2.length, D * (B - 1 + p.2[j]!.length + 1) ≤
        D * (p.2.length * B + (encList encBits p.2).length) := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left D ?_
      calc ∑ j ∈ Finset.range p.2.length, (B - 1 + p.2[j]!.length + 1)
          = (∑ _j ∈ Finset.range p.2.length, B) +
            (∑ j ∈ Finset.range p.2.length, p.2[j]!.length) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by omega
        _ ≤ p.2.length * B + (encList encBits p.2).length := by
              simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
              refine Nat.add_le_add_left ?_ _
              exact (Finset.sum_le_sum fun j _ => Nat.le_succ _).trans hsum_el
    have hsum_eq :
        ∑ j ∈ Finset.range p.2.length,
          D * (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
            p.2[j]!.length + 1) =
        ∑ j ∈ Finset.range p.2.length, D * (B - 1 + p.2[j]!.length + 1) := rfl
    have hstF := length_encUnrollStreamState_stream_le G p.1 p.2 p.2.length
    have hB_le : B ≤ (p.2.length + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
    have hPB_le : p.2.length * B ≤ (p.2.length + 1) * B :=
      Nat.mul_le_mul_right B (Nat.le_succ _)
    set P := (p.2.length + 1) * B
    have hB_def : T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 + 1 = B :=
      rfl
    simp only [length_encPair]
    rw [hsum_eq]
    have hinner :
        cF * ((encUnrollStreamState (streamState p.1 (unrollStepClamped G) p.2
          p.2.length)).length + 1 + 1) +
        (2 * (encUnrollStreamState p.1).length + 1 + (encList encBits p.2).length) +
        (∑ j ∈ Finset.range p.2.length, D * (B - 1 + p.2[j]!.length + 1)) +
        ((encUnrollStreamState p.1).length + 32 * (p.1.1.1.1 + p.1.1.1.2 + 1) +
          (encList encBits p.2).length) + 1 ≤
        (64 * cF + 64 * D + 256) * (P + (encList encBits p.2).length + 1) := by
      nlinarith
    calc c * _ ≤ (c + 1) * ((64 * cF + 64 * D + 256) * _) := Nat.mul_le_mul (Nat.le_succ c) hinner
      _ = ((c + 1) * (64 * cF + 64 * D + 256)) * _ := (Nat.mul_assoc ..).symm
      _ ≤ ((c + 1) * (64 * cF + 64 * D + 256) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hstF := length_encUnrollStreamState_stream_le G p.1 p.2 p.2.length
    have hinner :
        cF * ((encUnrollStreamState (streamState p.1 (unrollStepClamped G) p.2
          p.2.length)).length + 1 + 1) +
        D * (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
          (encList encBits p.2).length + 1) +
        ((encUnrollStreamState p.1).length + 32 * (p.1.1.1.1 + p.1.1.1.2 + 1) +
          (encList encBits p.2).length) + 1 ≤
        (64 * cF + 64 * D + 256) *
          (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
            (encList encBits p.2).length + 1 + 1) := by
      nlinarith
    calc c * _ ≤ (c + 1) * ((64 * cF + 64 * D + 256) * _) := Nat.mul_le_mul (Nat.le_succ c) hinner
      _ = ((c + 1) * (64 * cF + 64 * D + 256)) * _ := (Nat.mul_assoc ..).symm
      _ ≤ ((c + 1) * (64 * cF + 64 * D + 256) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hstF := length_encUnrollStreamState_stream_le G p.1 p.2 p.2.length
    have hst_eq : streamState p.1 (unrollStepClamped G) p.2 p.2.length =
        p.2.foldl (fun s t => unrollStepClamped G (s, t)) p.1 := by
      simp [streamState]
    rw [← hst_eq]
    have hinner : (encUnrollStreamState (streamState p.1 (unrollStepClamped G) p.2
          p.2.length)).length ≤
        (64 * cF + 64 * D + 256) *
          (T p.1.1.1.1 + (encUnrollStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
            (encList encBits p.2).length + 1 + 1) := by
      nlinarith
    exact hinner.trans (Nat.mul_le_mul_right _ (by nlinarith))

/-- **`O((m + 1) * (T + 1))` streaming computability of `checkUnrollChain`**. -/
theorem computableInO_checkUnrollChain {m T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun q : ℕ × List Bool × List Bool × List Bool × List Bool × List (List Bool) =>
        checkUnrollChain m G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (encPair encUnary (encPair encBits (encPair encBits (encPair encBits
        (encPair encBits (encList encBits))))))
      encBool
      (fun q => (m q.1 + 1) * (T q.1 + 1) + q.2.1.length + q.2.2.1.length +
        q.2.2.2.1.length + q.2.2.2.2.1.length + (encList encBits q.2.2.2.2.2).length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length +
        q.2.2.2.1.length + q.2.2.2.2.1.length + (encList encBits q.2.2.2.2.2).length + 1) := by
  let encIn := encPair encUnary (encPair encBits (encPair encBits (encPair encBits
    (encPair encBits (encList encBits)))))
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n; have := length_encNat_le_self (m n); omega
  have hgPair := computableInO_unrollStreamPair hG
  have hn := ComputableInO.fst encUnary (encPair encBits (encPair encBits (encPair encBits
    (encPair encBits (encList encBits)))))
  have hr1 := ComputableInO.snd encUnary (encPair encBits (encPair encBits (encPair encBits
    (encPair encBits (encList encBits)))))
  have hsm := (ComputableInO.fst encBits (encPair encBits (encPair encBits
    (encPair encBits (encList encBits))))).comp hr1
  have hr2 := (ComputableInO.snd encBits (encPair encBits (encPair encBits
    (encPair encBits (encList encBits))))).comp hr1
  have hrm := (ComputableInO.fst encBits (encPair encBits (encPair encBits
    (encList encBits)))).comp hr2
  have hr3 := (ComputableInO.snd encBits (encPair encBits (encPair encBits
    (encList encBits)))).comp hr2
  have hz := (ComputableInO.fst encBits (encPair encBits (encList encBits))).comp hr3
  have hr4 := (ComputableInO.snd encBits (encPair encBits (encList encBits))).comp hr3
  have hlt := (ComputableInO.fst encBits (encList encBits)).comp hr4
  have hch := (ComputableInO.snd encBits (encList encBits)).comp hr4
  have hmu := hm_u.comp hn
  have htrue := ComputableInO.constZero (encIn := encIn) (encMid := encBool) true
  have hinit := ((hn.prod hmu).prod
    ((computableInO_takeBits.comp (hsm.prod hmu)).prod
      (computableInO_takeBits.comp (hrm.prod hmu)))).prod
    ((computableInO_takeBits.comp (hlt.prod hmu)).prod htrue)
  have hch_t := ComputableInO.take' hch hmu
  have hprep : ComputableInO
      (fun q : ℕ × List Bool × List Bool × List Bool × List Bool × List (List Bool) =>
        ((((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1))),
          (q.2.2.2.2.1.take (m q.1), true)), q.2.2.2.2.2.take (m q.1)))
      encIn (encPair encUnrollStreamState (encList encBits))
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.1.length +
        q.2.2.2.2.1.length + (encList encBits q.2.2.2.2.2).length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.1.length +
        q.2.2.2.2.1.length + (encList encBits q.2.2.2.2.2).length + 1) := by
    refine (hinit.prod hch_t).mono 256 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate, encIn]
        have hmT := hm_le q.1
        have h1 : (q.2.1.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
        have h2 : (q.2.2.1.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
        have h3 : (q.2.2.2.2.1.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
        have h4 := length_encList_take_le_su q.2.2.2.2.2 (m q.1)
        omega
  have hfold := hgPair.comp hprep
  have hL := (ComputableInO.fst (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits encBool)).comp hfold
  have hR := (ComputableInO.snd (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits encBool)).comp hfold
  have hcr := (ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp hL
  have hcur := (ComputableInO.fst encBits encBits).comp hcr
  have hrRem := (ComputableInO.snd encBits encBits).comp hcr
  have hremLen := (ComputableInO.fst encBits encBool).comp hR
  have hok := (ComputableInO.snd encBits encBool).comp hR
  have hbit := (computableInO_bitsHeadD false).comp hrRem
  have hbsing := ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits)
    fun b => [b]).inO_one).comp_linear hbit
  have hexp := ComputableInO.bitsAppend' hcur hbsing
  have hfin := ComputableInO.and' (ComputableInO.and' hok (computableInO_bitsIsEmpty.comp hremLen))
    (computableInO_eqWords_linear.comp (hz.prod hexp))
  have hparts_le : ∀ sf : UnrollStreamState,
      sf.1.1.1 + sf.1.1.2 + sf.1.2.1.length + sf.1.2.2.length + sf.2.1.length ≤
        (encUnrollStreamState sf).length := fun sf => by
    change _ ≤ (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
      (encPair encBits encBool) sf).length
    simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
      encBool_apply, List.length_singleton]
    omega
  refine (hfin.of_enc_eq fun _ => rfl).mono 8192 (fun q => ?_) (fun q => ?_)
  · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate, encBool_apply, List.length_append, List.length_singleton]
    have hmT := hm_le q.1
    set st0 : UnrollStreamState :=
      (((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1))),
        (q.2.2.2.2.1.take (m q.1), true))
    have hst0 : (encUnrollStreamState st0).length ≤ 32 * (T q.1 + 1) :=
      (length_encUnrollStreamState_le (n := q.1) (mVal := m q.1) rfl rfl (List.length_take_le _ _)
        (List.length_take_le _ _) (List.length_take_le _ _)).trans (by omega)
    set sf := (q.2.2.2.2.2.take (m q.1)).foldl (fun s t => unrollStepClamped G (s, t)) st0
    have hstF : (encUnrollStreamState sf).length ≤ 64 * (T q.1 + 1) := by
      have h1 := length_encUnrollStreamState_stream_le G st0 (q.2.2.2.2.2.take (m q.1))
        (q.2.2.2.2.2.take (m q.1)).length
      simp only [streamState, List.take_length] at h1
      change (encUnrollStreamState sf).length ≤
        (encUnrollStreamState st0).length + 32 * (q.1 + m q.1 + 1) at h1
      omega
    have hpf := hparts_le sf
    have hch_len : (q.2.2.2.2.2.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
    have hch_enc := length_encList_take_le_su q.2.2.2.2.2 (m q.1)
    have hmul : ((q.2.2.2.2.2.take (m q.1)).length + 1) *
        (T q.1 + (encUnrollStreamState st0).length + q.1 + m q.1 + 1) ≤
        64 * ((m q.1 + 1) * (T q.1 + 1)) := by
      have h1 : T q.1 + (encUnrollStreamState st0).length + q.1 + m q.1 + 1 ≤
          64 * (T q.1 + 1) := by omega
      calc _ ≤ (m q.1 + 1) * (64 * (T q.1 + 1)) := Nat.mul_le_mul (by omega) h1
        _ = 64 * ((m q.1 + 1) * (T q.1 + 1)) := by ring
    have hTle : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate, encBool_apply, List.length_append, List.length_singleton]
    have hmT := hm_le q.1
    set st0 : UnrollStreamState :=
      (((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1))),
        (q.2.2.2.2.1.take (m q.1), true))
    have hst0 : (encUnrollStreamState st0).length ≤ 32 * (T q.1 + 1) :=
      (length_encUnrollStreamState_le (n := q.1) (mVal := m q.1) rfl rfl (List.length_take_le _ _)
        (List.length_take_le _ _) (List.length_take_le _ _)).trans (by omega)
    set sf := (q.2.2.2.2.2.take (m q.1)).foldl (fun s t => unrollStepClamped G (s, t)) st0
    have hstF : (encUnrollStreamState sf).length ≤ 64 * (T q.1 + 1) := by
      have h1 := length_encUnrollStreamState_stream_le G st0 (q.2.2.2.2.2.take (m q.1))
        (q.2.2.2.2.2.take (m q.1)).length
      simp only [streamState, List.take_length] at h1
      change (encUnrollStreamState sf).length ≤
        (encUnrollStreamState st0).length + 32 * (q.1 + m q.1 + 1) at h1
      omega
    have hpf := hparts_le sf
    have hch_enc := length_encList_take_le_su q.2.2.2.2.2 (m q.1)
    omega

/-! ### Fixed-length unrolling witness codec (`z` in raw leading `m + 1` bits) -/

/-- Minimum padded bitlength `4 m^2 + 12 m + 12` of an unrolling witness at parameter `m`. -/
@[expose] def unrollWitLen (m : ℕ) : ℕ := 4 * m ^ 2 + 12 * m + 12

@[simp] theorem unrollWitLen_pos (m : ℕ) : 0 < unrollWitLen m := by
  simp [unrollWitLen]

theorem add_one_le_unrollWitLen (m : ℕ) : m + 1 ≤ unrollWitLen m := by
  simp only [unrollWitLen]; nlinarith

theorem unrollWitLen_le_quad (m : ℕ) : unrollWitLen m ≤ 4 * m ^ 2 + 12 * m + 12 := le_rfl

theorem unrollWitLen_le_mul_sq (m : ℕ) : unrollWitLen m ≤ 28 * (m + 1) ^ 2 := by
  simp only [unrollWitLen]; nlinarith

/-- Encode `(z, π, chain)` into a bitstring of exact length `L` (for any `L ≥ unrollWitLen m`)
whose leading `m + 1` raw bits are `z`. -/
@[expose] def encodeUnrollWit (z : List Bool) (π : HistreeWit)
    (chain : List (List Bool)) (L : ℕ) : List Bool :=
  let raw := z ++ encList encBits
    ([π.leftChild, π.rightChild, π.node] ++ π.leftLabels ++
      [List.replicate chain.length true] ++ chain)
  raw ++ List.replicate (L - raw.length) false

/-- Total validating decoder for an unrolling witness `w` at instance `n`, returning the decoded
history-tree witness `π` and validated chain length `k < m n`. -/
@[expose] def decodeUnrollWit (m : ℕ → ℕ) (G : ℕ → List Bool → List Bool)
    (n : ℕ) (w : List Bool) : Option (HistreeWit × ℕ) :=
  let mVal := m n
  let z := w.take (mVal + 1)
  let rest := w.drop (mVal + 1)
  match decodeHistreeWit mVal rest with
  | none => none
  | some π =>
    let tailItems := ((parseFramedList rest).drop (mVal + 3)).take (mVal + 1)
    let lenTag := tailItems.headD []
    let k := (lenTag.take mVal).length
    let chain := (tailItems.drop 1).take k
    if decide (mVal + 1 ≤ w.length) && decide (lenTag.length < mVal) &&
        checkUnrollChain m G n π.leftChild π.rightChild z lenTag chain then
      some (π, k)
    else none

private lemma length_encList_bits_le_su {m : ℕ} (l : List (List Bool))
    (h : ∀ x ∈ l, x.length ≤ m) :
    (encList encBits l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
    have ha : a.length ≤ m := h a (List.mem_cons_self ..)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    nlinarith

private lemma encList_replicate_nil_su (k : ℕ) :
    encList encBits (List.replicate k ([] : List Bool)) = List.replicate k false := by
  induction k with
  | zero => simp [encList_nil]
  | succ k ih =>
    rw [List.replicate_succ, encList_cons, encBits_apply, frame_nil, ih, List.replicate_succ]
    rfl

private lemma encList_append_su (l₁ l₂ : List (List Bool)) :
    encList encBits (l₁ ++ l₂) = encList encBits l₁ ++ encList encBits l₂ := by
  induction l₁ with
  | nil => simp [encList_nil]
  | cons a l₁ ih => rw [List.cons_append, encList_cons, encList_cons, ih, List.append_assoc]

/-- Encoded unrolling witnesses have exact length `L` and preserve `z` in the first `m + 1` bits. -/
theorem encodeUnrollWit_length_and_take {m L : ℕ} {z : List Bool} {π : HistreeWit}
    {chain : List (List Bool)} (hz : z.length = m + 1) (hπ : π.Valid m)
    (hclen : chain.length < m) (hcel : ∀ t ∈ chain, t.length = m) (hL : unrollWitLen m ≤ L) :
    (encodeUnrollWit z π chain L).length = L ∧
    (encodeUnrollWit z π chain L).take (m + 1) = z := by
  set xs := [π.leftChild, π.rightChild, π.node] ++ π.leftLabels ++
    [List.replicate chain.length true] ++ chain
  have hxs_el : ∀ x ∈ xs, x.length ≤ m := by
    intro x hx
    simp only [xs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (((rfl | rfl | rfl) | hx) | rfl) | hx
    · exact hπ.2.2.2.1.le
    · exact hπ.2.2.2.2.le
    · exact hπ.1.le
    · exact (hπ.2.2.1 x hx).le
    · simp; omega
    · exact (hcel x hx).le
  have hxs_len : xs.length ≤ 2 * m + 3 := by
    simp only [xs, List.length_append, List.length_cons, List.length_nil, hπ.2.1]
    omega
  have hraw : (z ++ encList encBits xs).length ≤ unrollWitLen m := by
    have h1 := length_encList_bits_le_su xs hxs_el
    have h2 : xs.length * (2 * m + 1) ≤ (2 * m + 3) * (2 * m + 1) :=
      Nat.mul_le_mul_right _ hxs_len
    simp only [List.length_append, hz, unrollWitLen]
    nlinarith
  refine ⟨?_, ?_⟩
  · change (z ++ encList encBits xs ++
      List.replicate (L - (z ++ encList encBits xs).length) false).length = L
    simp only [List.length_append] at hraw
    simp only [List.length_append, List.length_replicate]
    omega
  · simp only [encodeUnrollWit, List.append_assoc]
    exact List.take_left' hz

/-- Valid round-trip decoding of `encodeUnrollWit`. -/
theorem decodeUnrollWit_encodeUnrollWit {m : ℕ → ℕ} {G : ℕ → List Bool → List Bool} {n L : ℕ}
    {z : List Bool} {π : HistreeWit} {chain : List (List Bool)}
    (hz : z.length = m n + 1) (hπ : π.Valid (m n))
    (hclen : chain.length < m n) (hcel : ∀ t ∈ chain, t.length = m n)
    (hok : checkUnrollChain m G n π.leftChild π.rightChild z
      (List.replicate chain.length true) chain = true)
    (hL : unrollWitLen (m n) ≤ L) :
    decodeUnrollWit m G n (encodeUnrollWit z π chain L) = some (π, chain.length) := by
  have hlt := encodeUnrollWit_length_and_take hz hπ hclen hcel hL
  set w := encodeUnrollWit z π chain L
  set xs := [π.leftChild, π.rightChild, π.node] ++ π.leftLabels ++
    [List.replicate chain.length true] ++ chain
  have hdrop : w.drop (m n + 1) =
      encList encBits xs ++ List.replicate (L - (z ++ encList encBits xs).length) false := by
    dsimp only [w, encodeUnrollWit]
    rw [List.append_assoc, List.drop_left' hz]
  have hparse : parseFramedList (w.drop (m n + 1)) =
      xs ++ List.replicate (L - (z ++ encList encBits xs).length) [] := by
    rw [hdrop, ← encList_replicate_nil_su, ← encList_append_su, parseFramedList_encList]
  have hsplit : xs ++ List.replicate (L - (z ++ encList encBits xs).length) [] =
      ([π.leftChild, π.rightChild, π.node] ++ π.leftLabels) ++
        ([List.replicate chain.length true] ++ chain ++
          List.replicate (L - (z ++ encList encBits xs).length) []) := by
    simp [xs, List.append_assoc]
  have hlen1 : ([π.leftChild, π.rightChild, π.node] ++ π.leftLabels).length = m n + 3 := by
    simp [hπ.2.1]
  have hdecπ : decodeHistreeWit (m n) (w.drop (m n + 1)) = some π :=
    decodeHistreeWit_of_take_parseFramedList hπ (by rw [hparse, hsplit, List.take_left' hlen1])
  have htail : ((parseFramedList (w.drop (m n + 1))).drop (m n + 3)).take (m n + 1) =
      (List.replicate chain.length true :: chain) ++
        (List.replicate (L - (z ++ encList encBits xs).length) []).take
          (m n + 1 - (chain.length + 1)) := by
    rw [hparse, hsplit, List.drop_left' hlen1]
    have hcons : [List.replicate chain.length true] ++ chain ++
        List.replicate (L - (z ++ encList encBits xs).length) [] =
        (List.replicate chain.length true :: chain) ++
          List.replicate (L - (z ++ encList encBits xs).length) [] := by simp
    rw [hcons, List.take_append]
    have hlen2 : (List.replicate chain.length true :: chain).length = chain.length + 1 := by simp
    rw [List.take_of_length_le (l := List.replicate chain.length true :: chain) (by omega), hlen2]
  unfold decodeUnrollWit
  dsimp only
  rw [hdecπ, hlt.1, hlt.2, htail, List.cons_append, List.headD_cons, List.drop_succ_cons,
    List.drop_zero,
    List.take_of_length_le (l := List.replicate chain.length true) (by simp; omega),
    List.length_replicate, List.take_left' (l₁ := chain) rfl]
  simp only [show m n + 1 ≤ L by simp [unrollWitLen] at hL; omega, decide_true, hclen, hok,
    Bool.and_self, ↓reduceIte]

/-- Any witness accepted by `decodeUnrollWit` yields a valid `HistreeWit`, chain length `< m n`,
leading `(m n + 1)`-bit length, and a verified backwards-unrolling chain. -/
theorem decodeUnrollWit_spec {m : ℕ → ℕ} {G : ℕ → List Bool → List Bool} {n : ℕ}
    {w : List Bool} {π : HistreeWit} {k : ℕ}
    (h : decodeUnrollWit m G n w = some (π, k)) :
    π.Valid (m n) ∧ k < m n ∧ (w.take (m n + 1)).length = m n + 1 ∧
    ∃ chain : List (List Bool), chain.length = k ∧
      checkUnrollChain m G n π.leftChild π.rightChild (w.take (m n + 1))
        (List.replicate k true) chain = true := by
  unfold decodeUnrollWit at h
  dsimp only at h
  cases hπ : decodeHistreeWit (m n) (w.drop (m n + 1)) with
  | none => rw [hπ] at h; simp at h
  | some π0 =>
    rw [hπ] at h; dsimp only at h
    split_ifs at h with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hwlen, htag_lt⟩, hchk⟩
    have hv := decodeHistreeWit_valid hπ
    set tailItems := ((parseFramedList (w.drop (m n + 1))).drop (m n + 3)).take (m n + 1)
    set lenTag := tailItems.headD []
    have hkeq : (lenTag.take (m n)).length = lenTag.length := by
      rw [List.take_of_length_le htag_lt.le]
    set chain := (tailItems.drop 1).take (lenTag.take (m n)).length
    refine ⟨hv, by omega, by simp [Nat.min_eq_left hwlen], chain, ?_, ?_⟩
    · -- `checkUnrollChain` checked `stEnd.2.1.isEmpty` (`stEnd.2.1 = lenTag.drop chain.length`).
      have hch_le : chain.length ≤ (lenTag.take (m n)).length := List.length_take_le _ _
      unfold checkUnrollChain at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hdrop_len : ∀ (l : List (List Bool)) (st : UnrollStreamState),
          (l.foldl (fun s t => unrollStepClamped G (s, t)) st).2.2 = true →
          (l.foldl (fun s t => unrollStepClamped G (s, t)) st).2.1 = st.2.1.drop l.length := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons x l ih =>
          intro st hok
          cases hst : st.2.2
          · rw [unrollStepClamped_false G st hst] at hok; rw [hst] at hok
            exact Bool.noConfusion hok
          · rw [List.foldl_cons] at hok ⊢
            have hs : unrollStepClamped G (st, x) =
                (((st.1.1.1, st.1.1.2), (x.take st.1.1.2, st.1.2.2.tail)),
                  (st.2.1.tail, decide (x.length = st.1.1.2) &&
                    decide (G st.1.1.1 (x.take st.1.1.2) =
                      st.1.2.1.take st.1.1.2 ++ [st.1.2.2.headD false]))) := by
              dsimp only [unrollStepClamped]; rw [hst]; rfl
            rw [hs] at hok ⊢
            simpa [drop_tail_eq_drop_succ] using ih _ hok
      have h1 := hdrop_len (chain.take (m n)) _ hchk.1.1
      rw [h1, List.isEmpty_iff, List.drop_eq_nil_iff] at hchk
      have h2 : (chain.take (m n)).length = chain.length := by
        rw [List.take_of_length_le (by omega)]
      have h3 : (lenTag.take (m n)).length ≤ (chain.take (m n)).length := hchk.1.2
      omega
    · -- Replace `lenTag` by `List.replicate (lenTag.take (m n)).length true` in `checkUnrollChain`.
      have hrep_indep : ∀ (l : List (List Bool)) (st : UnrollStreamState) (rem1 rem2 : List Bool),
          rem1.length = rem2.length →
          let a := l.foldl (fun s t => unrollStepClamped G (s, t)) (st.1, (rem1, st.2.2))
          let b := l.foldl (fun s t => unrollStepClamped G (s, t)) (st.1, (rem2, st.2.2))
          a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ a.2.1.length = b.2.1.length := by
        intro l; induction l with
        | nil => intro _ _ _ h; exact ⟨rfl, rfl, h⟩
        | cons x l ih =>
          intro st rem1 rem2 hlen
          cases hst : st.2.2
          · dsimp only
            rw [unrollStepClamped_false G _ rfl, unrollStepClamped_false G _ rfl]
            exact ⟨rfl, rfl, hlen⟩
          · dsimp only
            rw [List.foldl_cons, List.foldl_cons]
            dsimp only [unrollStepClamped]
            exact ih (((st.1.1.1, st.1.1.2), (x.take st.1.1.2, st.1.2.2.tail)),
              (rem1.tail, decide (x.length = st.1.1.2) &&
                decide (G st.1.1.1 (x.take st.1.1.2) =
                  st.1.2.1.take st.1.1.2 ++ [st.1.2.2.headD false])))
              rem1.tail rem2.tail (by simp [hlen])
      unfold checkUnrollChain at hchk ⊢
      dsimp only at hchk ⊢
      have hlen_eq : (lenTag.take (m n)).length =
          ((List.replicate (lenTag.take (m n)).length true).take (m n)).length := by
        rw [List.length_take (l := List.replicate _ true), List.length_replicate,
          Nat.min_eq_right (List.length_take_le _ _)]
      have hri := hrep_indep (chain.take (m n))
        (((n, m n), (π0.leftChild.take (m n), π0.rightChild.take (m n))), (lenTag.take (m n), true))
        (lenTag.take (m n)) ((List.replicate (lenTag.take (m n)).length true).take (m n)) hlen_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
        List.eq_nil_iff_length_eq_zero]
        at hchk ⊢
      rw [← hri.1, ← hri.2.1, ← hri.2.2]
      exact hchk

/-- **`O((m + 1) * (T + 1) + |w| + 1)` computability of `decodeUnrollWit`**. -/
theorem computableInO_decodeUnrollWit {m T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (fun p : ℕ × List Bool => decodeUnrollWit m G p.1 p.2)
      (encPair encUnary encBits) (encOption (encPair encHistreeWit encUnary))
      (fun p => (m p.1 + 1) * (T p.1 + 1) + p.2.length + 1)
      (fun p => (m p.1 + 1) * (T p.1 + 1) + p.2.length + 1) := by
  let encIn := encPair encUnary encBits
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n; have := length_encNat_le_self (m n); omega
  have hn := ComputableInO.fst encUnary encBits
  have hw := ComputableInO.snd encUnary encBits
  have hmu := hm_u.comp hn
  have hmb := hm_comp.comp hn
  have hm1 := ComputableInO.unarySucc'.comp hmu
  have hm2 := ComputableInO.unarySucc'.comp hm1
  have hm3 := ComputableInO.unarySucc'.comp hm2
  have hz := computableInO_takeBits.comp (hw.prod hm1)
  have hrest := computableInO_dropBits.comp (hw.prod hm1)
  have hdecπ := computableInO_decodeHistreeWit.comp (hmb.prod hrest)
  let dummyWit : HistreeWit := ⟨[], [], [], []⟩
  have hπ := hdecπ.optionGetD dummyWit
  have hpairπ : ComputableInO
      (fun p : ℕ × List Bool =>
        let π := (decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1))).getD dummyWit
        (π.node, (π.leftLabels, (π.leftChild, π.rightChild))))
      encIn (encPair encBits (encPair (encList encBits) (encPair encBits encBits))) _ _ :=
    hπ.of_enc_eq fun _ => rfl
  have hch_pair := (ComputableInO.snd (encList encBits) (encPair encBits encBits)).comp
    ((ComputableInO.snd encBits (encPair (encList encBits) (encPair encBits encBits))).comp hpairπ)
  have hlc := (ComputableInO.fst encBits encBits).comp hch_pair
  have hrc := (ComputableInO.snd encBits encBits).comp hch_pair
  have hparse := computableInO_parseFramedList.comp hrest
  have htail := ComputableInO.take' (ComputableInO.drop' hparse hm3) hm1
  have hlenTag := (ComputableInO.headD' (enc := encBits) []).comp_linear htail
  have hk := ComputableInO.bitsLengthUnary' (computableInO_takeBits.comp (hlenTag.prod hmu))
  have h1c := ComputableInO.constZero (encIn := encIn) (encMid := encUnary) 1
  have hchain := ComputableInO.take' (ComputableInO.drop' htail h1c) hk
  have hw_ge := computableInO_natLe_linear.comp
    ((ComputableInO.unaryToNat.comp hm1).prod
      (ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hw)))
  have htag_lt := ComputableInO.not' (computableInO_natLe_linear.comp
    (hmb.prod (ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hlenTag))))
  have hchk := (computableInO_checkUnrollChain hm_le hm_comp hG).comp
    (hn.prod (hlc.prod (hrc.prod (hz.prod (hlenTag.prod hchain)))))
  have hcond := ComputableInO.and' (ComputableInO.and' hw_ge htag_lt) hchk
  have hsome := ComputableInO.some'.comp_linear (hπ.prod hk)
  have hnone := ComputableInO.constZero (encIn := encIn)
    (encMid := encOption (encPair encHistreeWit encUnary)) none
  have hall := hdecπ.optionIsSome.ite (hcond.ite hsome hnone) hnone
  have hlt_eq : ∀ a b : ℕ, (!decide (b ≤ a)) = decide (a < b) := fun a b => by
    by_cases h : a < b
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have hdec_eq : ∀ p : ℕ × List Bool,
      (if (decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1))).isSome = true then
        if (decide (m p.1 + 1 ≤ p.2.length) &&
            !decide (m p.1 ≤ ((((parseFramedList (p.2.drop (m p.1 + 1))).drop
              (m p.1 + 3)).take (m p.1 + 1)).headD []).length) &&
            checkUnrollChain m G p.1
              ((decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1))).getD dummyWit).leftChild
              ((decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1))).getD dummyWit).rightChild
              (p.2.take (m p.1 + 1))
              ((((parseFramedList (p.2.drop (m p.1 + 1))).drop
                (m p.1 + 3)).take (m p.1 + 1)).headD [])
              (((((parseFramedList (p.2.drop (m p.1 + 1))).drop
                (m p.1 + 3)).take (m p.1 + 1)).drop 1).take
                (((((parseFramedList (p.2.drop (m p.1 + 1))).drop
                  (m p.1 + 3)).take (m p.1 + 1)).headD []).take (m p.1)).length)) = true
        then some (((decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1))).getD dummyWit),
            (((((parseFramedList (p.2.drop (m p.1 + 1))).drop
              (m p.1 + 3)).take (m p.1 + 1)).headD []).take (m p.1)).length)
        else none
      else none) = decodeUnrollWit m G p.1 p.2 := by
    intro p
    dsimp only [decodeUnrollWit]
    cases decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1))
    · rfl
    · simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, hlt_eq]
  have hhead_le : ∀ l : List (List Bool), (l.headD []).length ≤ (encList encBits l).length := by
    intro l; cases l with
    | nil => simp
    | cons a l =>
      rw [List.headD_cons, encList_cons, List.length_append, length_frame, encBits_apply]; omega
  refine (hall.of_enc_eq fun p => congrArg (encOption (encPair encHistreeWit encUnary))
    (hdec_eq p).symm).mono 2048 (fun p => ?_) (fun p => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encIn]
      have hmT := hm_le p.1
      have hTle : T p.1 + 1 ≤ (m p.1 + 1) * (T p.1 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hnm : (encNat (m p.1)).length ≤ T p.1 := (length_encNat_le_self _).trans (by omega)
      have hnm1 : (encNat (m p.1 + 1)).length ≤ T p.1 + 1 :=
        (length_encNat_le_self _).trans (by omega)
      have hnw : (encNat p.2.length).length ≤ p.2.length := length_encNat_le_self _
      have hmul_m : m p.1 * ((encNat (m p.1)).length + 1) ≤ (m p.1 + 1) * (T p.1 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hrest_le : (p.2.drop (m p.1 + 1)).length ≤ p.2.length := by simp
      have hz_le : (p.2.take (m p.1 + 1)).length ≤ p.2.length := List.length_take_le' _ _
      have hparse_le : (encList encBits (parseFramedList (p.2.drop (m p.1 + 1)))).length ≤
          p.2.length + 2 :=
        (length_encList_parseFramedList_le _).trans (by omega)
      have hdrop_le : (encList encBits ((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3))).length ≤ p.2.length + 2 :=
        (length_encList_drop_le_su _ _).trans hparse_le
      have htail_le : (encList encBits (((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3)).take (m p.1 + 1))).length ≤ p.2.length + 2 :=
        (length_encList_take_le_su _ _).trans hdrop_le
      have htag_le : ((((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3)).take (m p.1 + 1)).headD []).length ≤ p.2.length + 2 :=
        (hhead_le _).trans htail_le
      have hntag_le : (encNat ((((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3)).take (m p.1 + 1)).headD []).length).length ≤ p.2.length + 2 :=
        (length_encNat_le_self _).trans htag_le
      have hk_le : (((((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3)).take (m p.1 + 1)).headD []).take (m p.1)).length ≤ m p.1 :=
        List.length_take_le _ _
      have hch_d_le : (encList encBits ((((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3)).take (m p.1 + 1)).drop 1)).length ≤ p.2.length + 2 :=
        (length_encList_drop_le_su _ _).trans htail_le
      have hch_le : (encList encBits (((((parseFramedList (p.2.drop (m p.1 + 1))).drop
          (m p.1 + 3)).take (m p.1 + 1)).drop 1).take
          (((((parseFramedList (p.2.drop (m p.1 + 1))).drop
            (m p.1 + 3)).take (m p.1 + 1)).headD []).take (m p.1)).length)).length ≤
          p.2.length + 2 :=
        (length_encList_take_le_su _ _).trans hch_d_le
      have hencπ : (encHistreeWit ((decodeHistreeWit (m p.1)
          (p.2.drop (m p.1 + 1))).getD dummyWit)).length ≤
            16 * ((m p.1 + 1) * (T p.1 + 1)) + 16 := by
        cases hEq : decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1)) with
        | none =>
          simp only [Option.getD_none, dummyWit, length_encHistreeWit, List.length_nil, encList_nil]
          omega
        | some π =>
          have hl := length_encHistreeWit_le (decodeHistreeWit_valid hEq)
          simp only [Option.getD_some]; nlinarith
      have hoptπ : (encOption encHistreeWit (decodeHistreeWit (m p.1)
          (p.2.drop (m p.1 + 1)))).length ≤ 16 * ((m p.1 + 1) * (T p.1 + 1)) + 18 := by
        cases hEq : decodeHistreeWit (m p.1) (p.2.drop (m p.1 + 1)) with
        | none => simp [encOption_none]
        | some π =>
          have hl := length_encHistreeWit_le (decodeHistreeWit_valid hEq)
          simp only [encOption_some, List.length_cons]; nlinarith
      have hπ_parts := length_encHistreeWit ((decodeHistreeWit (m p.1)
        (p.2.drop (m p.1 + 1))).getD dummyWit)
      have h3 : m p.1 + 1 + 1 + 1 = m p.1 + 3 := by omega
      simp only [h3]
      split_ifs <;> omega

end

end CslibFrontier.Complexity
