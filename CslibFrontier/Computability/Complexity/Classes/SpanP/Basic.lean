/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.UP
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.SPP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle

/-!
# `SpanP`: Counting Distinct Accepting Outputs

This module defines `SpanP` and its language-oracle relativization `SpanPWithOracle` as the number
of distinct output strings emitted by accepting paths of a polynomial-time nondeterministic
machine, establishes the fixed-length `NP`-relation characterization and basic closure properties,
characterizes `NP` via `0`/`1` indicators in `SpanP`, and proves the collapse equivalences
`SpanP = #P ↔ NP = UP`, `SpanP ⊆ GapP ↔ NP ⊆ SPP`, and `Low(SpanP) = NP ∩ coNP`.

## Main definitions

* `CslibFrontier.Complexity.SpanP`, `CslibFrontier.Complexity.SpanPWithOracle`: number of distinct
  accepting outputs of a polynomial-time nondeterministic machine.

## Main results

* `CslibFrontier.Complexity.mem_SpanP_iff_exists_NP_fixedLen`,
  `CslibFrontier.Complexity.mem_SpanPWithOracle_iff_exists_NPWithOracle_fixedLen`: fixed-length
  `NP`-relation characterizations.
* `CslibFrontier.Complexity.SharpP_subset_SpanP`: `#P ⊆ SpanP`.
* `CslibFrontier.Complexity.mem_NP_iff_exists_SpanP_indicator`: indicator characterization of `NP`.
* `CslibFrontier.Complexity.SpanP_eq_SharpP_iff_NP_eq_UP`: `SpanP = #P ↔ NP = UP`.
* `CslibFrontier.Complexity.SpanP_subset_GapP_iff_NP_subset_SPP`: `SpanP ⊆ GapP ↔ NP ⊆ SPP`.
* `CslibFrontier.Complexity.SpanPWithOracle_eq_SpanP_iff`: `Low(SpanP) = NP ∩ coNP`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool}

private theorem poly_eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### `SpanP` and its relativizations -/

/-- **`SpanP`**: functions `f(a)` equal to the number of distinct outputs
produced on accepting paths of a polynomial-time nondeterministic machine. -/
@[expose] def SpanP (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (out : α × List Bool → List Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
      ComputableInPolyTime out (encPair enc encBits) encBits ∧
      ∀ a, ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).card = f a }

/-- **`SpanP^A`**: distinct outputs on accepting paths relative to a language oracle `A`. -/
@[expose] def SpanPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (out : α × List Bool → List Bool),
      ComputableInPolyTimeWithOracle A V (encPair enc encBits) encBool ∧
      ComputableInPolyTimeWithOracle A out (encPair enc encBits) encBits ∧
      ∀ a, ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).card = f a }

/-! ### Fixed-length `NP`-relation characterization of `SpanP` -/

/-- Self-delimiting fixed-length code of length `D + 1` for any bit string of length `≤ D`. -/
private def padCode (D : ℕ) (y : List Bool) : List Bool :=
  List.replicate (D - y.length) false ++ true :: y

private theorem length_padCode {D : ℕ} {y : List Bool} (hy : y.length ≤ D) :
    (padCode D y).length = D + 1 := by
  simp [padCode]; omega

private theorem padCode_injective {D : ℕ} {y₁ y₂ : List Bool}
    (heq : padCode D y₁ = padCode D y₂) :
    y₁ = y₂ := by
  have hdrop : ∀ (k : ℕ) (z : List Bool), (List.replicate k false ++ true :: z).dropWhile
      (fun b => !b) = true :: z := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  have h1 := congrArg (List.dropWhile fun b => !b) heq
  simp only [padCode, hdrop, List.cons.injEq, true_and] at h1
  exact h1

/-- Every function computable in polynomial time relative to a language oracle has polynomially
bounded encoded output length. -/
theorem ComputableInPolyTimeWithOracle.exists_poly_length_bound
    {A : Set (List Bool)} {output : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTimeWithOracle A f enc output) :
    ∃ p : Polynomial ℕ, ∀ a, (output (f a)).length ≤ p.eval (enc a).length :=
  hf.polyBounded_length.exists_polynomial

/-- Fixed-length `NP`-relation characterization of `SpanP`. -/
theorem mem_SpanP_iff_exists_NP_fixedLen {f : α → ℕ} :
    f ∈ SpanP enc ↔ ∃ (q : Polynomial ℕ) (R : Set (α × List Bool)),
      R ∈ NP (encPair enc encBits) ∧
      ∀ a, (@Finset.filter _ (fun y : BitString (q.eval (enc a).length) => (a, List.ofFn y) ∈ R)
        (Classical.decPred _) Finset.univ).card = f a := by
  classical
  constructor
  · rintro ⟨p, V, out, hV, hout, hcount⟩
    obtain ⟨po, hpo⟩ := hout.polyBounded_length.exists_polynomial
    -- Bound `(out (a, w)).length` for `|w| = p(|enc a|)` by a polynomial `b(|enc a|)`
    let b : Polynomial ℕ := po.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2)
    have hbound (a : α) (w : List Bool) (hw : w.length = p.eval (enc a).length) :
        (out (a, w)).length ≤ b.eval (enc a).length := by
      have h1 := hpo (a, w)
      have hlen : (encPair enc encBits (a, w)).length =
          2 * (enc a).length + 1 + p.eval (enc a).length := by
        simp only [length_encPair, encBits_apply, hw]
      have h2 : (encPair enc encBits (a, w)).length ≤
          (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2).eval (enc a).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      simpa [b, Polynomial.eval_comp] using h1.trans (poly_eval_mono po h2)
    let R : Set (α × List Bool) :=
      { ay | ∃ w : List Bool, w.length = p.eval (enc ay.1).length ∧
          V (ay.1, w) = true ∧ ay.2 = padCode (b.eval (enc ay.1).length) (out (ay.1, w)) }
    have hR : R ∈ NP (encPair enc encBits) := by
      let Ver : (α × List Bool) × List Bool → Bool := fun x =>
        let a := x.1.1
        let y := x.1.2
        let w := x.2.take (p.eval (enc a).length)
        V (a, w) && decide (y = padCode (b.eval (enc a).length) (out (a, w)))
      have hVer : ComputableInPolyTime Ver (encPair (encPair enc encBits) encBits) encBool := by
        let E := encPair (encPair enc encBits) encBits
        have hay := ComputableInPolyTime.fst (encPair enc encBits) encBits
        have hwraw := ComputableInPolyTime.snd (encPair enc encBits) encBits
        have ha := (ComputableInPolyTime.fst enc encBits).comp hay
        have hy := (ComputableInPolyTime.snd enc encBits).comp hay
        have hpa := ((ComputableInPolyTime.unary_eval p).comp
          (ComputableInPolyTime.encoding_length enc)).comp ha
        have hba := ((ComputableInPolyTime.unary_eval b).comp
          (ComputableInPolyTime.encoding_length enc)).comp ha
        have hw := ComputableInPolyTime.bitsTakeWithInput hwraw hpa
        have hout' := hout.comp (ha.prod hw)
        have hpad : ComputableInPolyTime
            (fun x : (α × List Bool) × List Bool =>
              padCode (b.eval (enc x.1.1).length)
                (out (x.1.1, x.2.take (p.eval (enc x.1.1).length)))) E encBits := by
          unfold padCode
          have houtLen := (ComputableInPolyTime.length encBool (encL := encBits)).comp hout'
          have hrep := (ComputableInPolyTime.bitsReplicate false).comp
            (ComputableInPolyTime.unary_sub.comp (hba.prod houtLen))
          exact ComputableInPolyTime.bitsAppend hrep
            (ComputableInPolyTime.bitsCons (.const true) hout')
        exact ComputableInPolyTime.bool_and' (hV.comp (ha.prod hw))
          (ComputableInPolyTime.decide_eq' hy hpad)
      refine mem_NP.mpr ⟨p, Ver, hVer, fun ay => ?_⟩
      constructor
      · rintro ⟨w, hwlen, hVw, hy⟩
        have hle : (enc ay.1).length ≤ (encPair enc encBits ay).length :=
          length_le_encPair_left enc encBits ay
        have hple := poly_eval_mono p hle
        let wpad := w ++ List.replicate (p.eval (encPair enc encBits ay).length - w.length) false
        refine ⟨wpad, by
          simp only [wpad, List.length_append, List.length_replicate]; omega, ?_⟩
        have htake : wpad.take (p.eval (enc ay.1).length) = w := by
          rw [← hwlen]; simp [wpad]
        simp [Ver, htake, hVw, hy]
      · rintro ⟨w, hwlen, hVw⟩
        simp only [Ver, Bool.and_eq_true, decide_eq_true_eq] at hVw
        have hle : (enc ay.1).length ≤ (encPair enc encBits ay).length :=
          length_le_encPair_left enc encBits ay
        have hple := poly_eval_mono p hle
        exact ⟨w.take (p.eval (enc ay.1).length), by rw [List.length_take]; omega, hVw.1, hVw.2⟩
    refine ⟨b + 1, R, hR, fun a => ?_⟩
    set B := b.eval (enc a).length
    have hB : (b + 1).eval (enc a).length = B + 1 := by simp [B]
    rw [hB, ← hcount a]
    refine Finset.card_bij
      (fun (y : BitString (B + 1)) _ =>
        ((List.ofFn y).dropWhile fun c => !c).tail) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_ofPred_eq] at hy
      obtain ⟨w, hwlen, hVw, hy_eq⟩ := hy
      have hdrop : (padCode B (out (a, w))).dropWhile (fun c => !c) = true :: out (a, w) := by
        unfold padCode
        generalize B - (out (a, w)).length = k
        induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih]
      rw [hy_eq, hdrop, List.tail_cons]
      let bw : BitString (p.eval (enc a).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      exact Finset.mem_image.mpr ⟨bw, by simp [hbw, hVw], by rw [hbw]⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_ofPred_eq] at hy₁ hy₂
      obtain ⟨w₁, _, _, h1⟩ := hy₁
      obtain ⟨w₂, _, _, h2⟩ := hy₂
      have hdrop (z : List Bool) : (padCode B z).dropWhile (fun c => !c) = true :: z := by
        unfold padCode
        generalize B - z.length = k
        induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih]
      rw [h1, h2, hdrop, hdrop, List.tail_cons, List.tail_cons] at heq
      apply List.ofFn_injective
      rw [h1, h2, heq]
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hlen_z : (out (a, List.ofFn w)).length ≤ B := hbound a (List.ofFn w) List.length_ofFn
      have hpc_len : (padCode B (out (a, List.ofFn w))).length = B + 1 := length_padCode hlen_z
      let y : BitString (B + 1) := fun i => (padCode B (out (a, List.ofFn w)))[i.val]'(by omega)
      have hy : List.ofFn y = padCode B (out (a, List.ofFn w)) := by
        apply List.ext_getElem (by simp only [List.length_ofFn, hpc_len])
        intro i hi _; rw [List.getElem_ofFn]
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_ofPred_eq]
        exact ⟨List.ofFn w, List.length_ofFn, hw, hy⟩
      · have hdrop (u : List Bool) : (padCode B u).dropWhile (fun c => !c) = true :: u := by
          unfold padCode
          generalize B - u.length = k
          induction k with
          | zero => simp
          | succ k ih => simp [List.replicate_succ, ih]
        rw [hy, hdrop, List.tail_cons]
  · rintro ⟨q, R, hR, hcount⟩
    obtain ⟨r, VR, hVR, hRiff⟩ := mem_NP.mp hR
    let rBound : Polynomial ℕ := r.comp (Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2)
    let V : α × List Bool → Bool := fun aw =>
      let y := aw.2.take (q.eval (enc aw.1).length)
      let v := (aw.2.drop (q.eval (enc aw.1).length)).take
        (r.eval (encPair enc encBits (aw.1, y)).length)
      VR ((aw.1, y), v)
    let out : α × List Bool → List Bool := fun aw => aw.2.take (q.eval (enc aw.1).length)
    have hq_poly : ComputableInPolyTime (fun aw : α × List Bool => q.eval (enc aw.1).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval q).comp
        (ComputableInPolyTime.encoding_length enc)).comp (ComputableInPolyTime.fst enc encBits)
    have hout : ComputableInPolyTime out (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hq_poly
    have hV : ComputableInPolyTime V (encPair enc encBits) encBool := by
      have ha := ComputableInPolyTime.fst enc encBits
      have hw := ComputableInPolyTime.snd enc encBits
      have hpair := ha.prod hout
      have hlen_r : ComputableInPolyTime
          (fun aw : α × List Bool => r.eval (encPair enc encBits (aw.1, out aw)).length)
          (encPair enc encBits) encUnary :=
        (ComputableInPolyTime.unary_eval r).comp
          ((ComputableInPolyTime.encoding_length (encPair enc encBits)).comp hpair)
      have hv := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hw hq_poly) hlen_r
      exact hVR.comp (hpair.prod hv)
    refine ⟨q + rBound, V, out, hV, hout, fun a => ?_⟩
    rw [← hcount a]
    set Q := q.eval (enc a).length
    set RB := rBound.eval (enc a).length
    have hQR : (q + rBound).eval (enc a).length = Q + RB := by simp [Q, RB]
    rw [hQR]
    have himage : ((Finset.univ.filter fun w : BitString (Q + RB) =>
        V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))) =
        (Finset.univ.filter fun y : BitString Q => (a, List.ofFn y) ∈ R).image List.ofFn := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hVw, rfl⟩
        let y : BitString Q := fun i => w (Fin.castAdd RB i)
        have hy : List.ofFn y = out (a, List.ofFn w) := by
          apply List.ext_getElem (by simp [out, Q])
          intro i hi _; simp [y, out, Q]
        refine ⟨y, ?_, hy⟩
        rw [hRiff]
        have hpair_le : (encPair enc encBits (a, List.ofFn y)).length ≤
            (Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2).eval (enc a).length := by
          simp only [length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        have hrle : r.eval (encPair enc encBits (a, List.ofFn y)).length ≤ RB := by
          simpa [RB, rBound, Polynomial.eval_comp] using poly_eval_mono r hpair_le
        refine ⟨((List.ofFn w).drop Q).take (r.eval (encPair enc encBits (a, List.ofFn y)).length),
          ?_, ?_⟩
        · rw [List.length_take, List.length_drop, List.length_ofFn]; omega
        · have hVw' : V (a, List.ofFn w) = true := hVw
          dsimp only [V] at hVw'
          rw [show q.eval (enc a).length = Q from rfl,
            show (List.ofFn w).take Q = List.ofFn y from hy.symm] at hVw'
          exact hVw'
      · rintro ⟨y, hyR, rfl⟩
        obtain ⟨v, hvlen, hVRv⟩ := (hRiff (a, List.ofFn y)).mp hyR
        have hpair_le : (encPair enc encBits (a, List.ofFn y)).length ≤
            (Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2).eval (enc a).length := by
          simp only [length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        have hrle : r.eval (encPair enc encBits (a, List.ofFn y)).length ≤ RB := by
          simpa [RB, rBound, Polynomial.eval_comp] using poly_eval_mono r hpair_le
        let wlist := List.ofFn y ++ v ++ List.replicate (RB - v.length) false
        have hwlen : wlist.length = Q + RB := by simp [wlist]; omega
        let w : BitString (Q + RB) := fun i => wlist[i.val]'(by omega)
        have hw : List.ofFn w = wlist := by
          apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [w]
        have htake : wlist.take Q = List.ofFn y := by
          simp only [wlist, List.append_assoc]
          rw [List.take_left' List.length_ofFn]
        have hdrop : (wlist.drop Q).take (r.eval (encPair enc encBits (a, List.ofFn y)).length) =
            v := by
          simp only [wlist, List.append_assoc]
          rw [List.drop_left' List.length_ofFn, ← hvlen, List.take_left]
        refine ⟨w, ?_, ?_⟩
        · dsimp only [V]
          rw [hw, show q.eval (enc a).length = Q from rfl, htake, hdrop]
          exact hVRv
        · dsimp only [out]
          rw [hw, show q.eval (enc a).length = Q from rfl, htake]
    rw [himage, Finset.card_image_of_injective _ List.ofFn_injective]

/-- Relativized fixed-length `NP^A`-relation characterization of `SpanP^A`. -/
theorem mem_SpanPWithOracle_iff_exists_NPWithOracle_fixedLen {A : Set (List Bool)} {f : α → ℕ} :
    f ∈ SpanPWithOracle A enc ↔ ∃ (q : Polynomial ℕ) (R : Set (α × List Bool)),
      R ∈ NPWithOracle A (encPair enc encBits) ∧
      ∀ a, (@Finset.filter _ (fun y : BitString (q.eval (enc a).length) => (a, List.ofFn y) ∈ R)
        (Classical.decPred _) Finset.univ).card = f a := by
  classical
  constructor
  · rintro ⟨p, V, out, hV, hout, hcount⟩
    obtain ⟨po, hpo⟩ := hout.polyBounded_length.exists_polynomial
    let b : Polynomial ℕ := po.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2)
    have hbound (a : α) (w : List Bool) (hw : w.length = p.eval (enc a).length) :
        (out (a, w)).length ≤ b.eval (enc a).length := by
      have h1 := hpo (a, w)
      have hlen : (encPair enc encBits (a, w)).length =
          2 * (enc a).length + 1 + p.eval (enc a).length := by
        simp only [length_encPair, encBits_apply, hw]
      have h2 : (encPair enc encBits (a, w)).length ≤
          (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2).eval (enc a).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      simpa [b, Polynomial.eval_comp] using h1.trans (poly_eval_mono po h2)
    let R : Set (α × List Bool) :=
      { ay | ∃ w : List Bool, w.length = p.eval (enc ay.1).length ∧
          V (ay.1, w) = true ∧ ay.2 = padCode (b.eval (enc ay.1).length) (out (ay.1, w)) }
    have hR : R ∈ NPWithOracle A (encPair enc encBits) := by
      let Ver : (α × List Bool) × List Bool → Bool := fun x =>
        let a := x.1.1
        let y := x.1.2
        let w := x.2.take (p.eval (enc a).length)
        V (a, w) && decide (y = padCode (b.eval (enc a).length) (out (a, w)))
      have hVer : ComputableInPolyTimeWithOracle A Ver
          (encPair (encPair enc encBits) encBits) encBool := by
        let E := encPair (encPair enc encBits) encBits
        have hay := ComputableInPolyTime.fst (encPair enc encBits) encBits
        have hwraw := ComputableInPolyTime.snd (encPair enc encBits) encBits
        have ha := (ComputableInPolyTime.fst enc encBits).comp hay
        have hy := (ComputableInPolyTime.snd enc encBits).comp hay
        have hpa := ((ComputableInPolyTime.unary_eval p).comp
          (ComputableInPolyTime.encoding_length enc)).comp ha
        have hba := ((ComputableInPolyTime.unary_eval b).comp
          (ComputableInPolyTime.encoding_length enc)).comp ha
        have hw := ComputableInPolyTime.bitsTakeWithInput hwraw hpa
        have hV' : ComputableInPolyTimeWithOracle A
            (fun x : (α × List Bool) × List Bool =>
              V (x.1.1, x.2.take (p.eval (enc x.1.1).length))) E encBool :=
          hV.preprocess (ha.prod hw)
        have hout' : ComputableInPolyTimeWithOracle A
            (fun x : (α × List Bool) × List Bool =>
              out (x.1.1, x.2.take (p.eval (enc x.1.1).length))) E encBits :=
          hout.preprocess (ha.prod hw)
        have hcheck_out : ComputableInPolyTime
            (fun q : ((α × List Bool) × List Bool) × List Bool =>
              decide (q.1.1.2 = padCode (b.eval (enc q.1.1.1).length) q.2))
            (encPair E encBits) encBool := by
          have hq1 := ComputableInPolyTime.fst E encBits
          have hq2 := ComputableInPolyTime.snd E encBits
          have hba' := hba.comp hq1
          have hy' := hy.comp hq1
          have houtLen := (ComputableInPolyTime.length encBool (encL := encBits)).comp hq2
          have hrep := (ComputableInPolyTime.bitsReplicate false).comp
            (ComputableInPolyTime.unary_sub.comp (hba'.prod houtLen))
          have hpad := ComputableInPolyTime.bitsAppend hrep
            (ComputableInPolyTime.bitsCons (.const true) hq2)
          exact ComputableInPolyTime.decide_eq' hy' hpad
        have heq_o : ComputableInPolyTimeWithOracle A
            (fun x : (α × List Bool) × List Bool =>
              decide (x.1.2 = padCode (b.eval (enc x.1.1).length)
                (out (x.1.1, x.2.take (p.eval (enc x.1.1).length))))) E encBool :=
          ((ComputableInPolyTime.id'.computableInPolyTimeWithOracle A).prod hout').map hcheck_out
        exact (hV'.prod heq_o).map ComputableInPolyTime.bool_and
      refine mem_NPWithOracle.mpr ⟨p, Ver, hVer, fun ay => ?_⟩
      constructor
      · rintro ⟨w, hwlen, hVw, hy⟩
        have hle := length_le_encPair_left enc encBits ay
        have hple := poly_eval_mono p hle
        let wpad := w ++ List.replicate (p.eval (encPair enc encBits ay).length - w.length) false
        refine ⟨wpad, by
          simp only [wpad, List.length_append, List.length_replicate]; omega, ?_⟩
        have htake : wpad.take (p.eval (enc ay.1).length) = w := by
          rw [← hwlen]; simp [wpad]
        simp [Ver, htake, hVw, hy]
      · rintro ⟨w, hwlen, hVw⟩
        simp only [Ver, Bool.and_eq_true, decide_eq_true_eq] at hVw
        have hle := length_le_encPair_left enc encBits ay
        have hple := poly_eval_mono p hle
        exact ⟨w.take (p.eval (enc ay.1).length), by rw [List.length_take]; omega, hVw.1, hVw.2⟩
    refine ⟨b + 1, R, hR, fun a => ?_⟩
    set B := b.eval (enc a).length
    have hB : (b + 1).eval (enc a).length = B + 1 := by simp [B]
    rw [hB, ← hcount a]
    refine Finset.card_bij
      (fun (y : BitString (B + 1)) _ => ((List.ofFn y).dropWhile fun c => !c).tail) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_ofPred_eq] at hy
      obtain ⟨w, hwlen, hVw, hy_eq⟩ := hy
      have hdrop : (padCode B (out (a, w))).dropWhile (fun c => !c) = true :: out (a, w) := by
        unfold padCode
        generalize B - (out (a, w)).length = k
        induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih]
      rw [hy_eq, hdrop, List.tail_cons]
      let bw : BitString (p.eval (enc a).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      exact Finset.mem_image.mpr ⟨bw, by simp [hbw, hVw], by rw [hbw]⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_ofPred_eq] at hy₁ hy₂
      obtain ⟨w₁, _, _, h1⟩ := hy₁
      obtain ⟨w₂, _, _, h2⟩ := hy₂
      have hdrop (z : List Bool) : (padCode B z).dropWhile (fun c => !c) = true :: z := by
        unfold padCode
        generalize B - z.length = k
        induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih]
      rw [h1, h2, hdrop, hdrop, List.tail_cons, List.tail_cons] at heq
      apply List.ofFn_injective
      rw [h1, h2, heq]
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hlen_z : (out (a, List.ofFn w)).length ≤ B := hbound a (List.ofFn w) List.length_ofFn
      have hpc_len : (padCode B (out (a, List.ofFn w))).length = B + 1 := length_padCode hlen_z
      let y : BitString (B + 1) := fun i => (padCode B (out (a, List.ofFn w)))[i.val]'(by omega)
      have hy : List.ofFn y = padCode B (out (a, List.ofFn w)) := by
        apply List.ext_getElem (by simp only [List.length_ofFn, hpc_len])
        intro i hi _; rw [List.getElem_ofFn]
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Set.mem_ofPred_eq]
        exact ⟨List.ofFn w, List.length_ofFn, hw, hy⟩
      · have hdrop (u : List Bool) : (padCode B u).dropWhile (fun c => !c) = true :: u := by
          unfold padCode
          generalize B - u.length = k
          induction k with
          | zero => simp
          | succ k ih => simp [List.replicate_succ, ih]
        rw [hy, hdrop, List.tail_cons]
  · rintro ⟨q, R, hR, hcount⟩
    obtain ⟨r, VR, hVR, hRiff⟩ := mem_NPWithOracle.mp hR
    let rBound : Polynomial ℕ := r.comp (Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2)
    let V : α × List Bool → Bool := fun aw =>
      let y := aw.2.take (q.eval (enc aw.1).length)
      let v := (aw.2.drop (q.eval (enc aw.1).length)).take
        (r.eval (encPair enc encBits (aw.1, y)).length)
      VR ((aw.1, y), v)
    let out : α × List Bool → List Bool := fun aw => aw.2.take (q.eval (enc aw.1).length)
    have hq_poly : ComputableInPolyTime (fun aw : α × List Bool => q.eval (enc aw.1).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval q).comp
        (ComputableInPolyTime.encoding_length enc)).comp (ComputableInPolyTime.fst enc encBits)
    have hout_pt : ComputableInPolyTime out (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hq_poly
    have hV : ComputableInPolyTimeWithOracle A V (encPair enc encBits) encBool := by
      have ha := ComputableInPolyTime.fst enc encBits
      have hw := ComputableInPolyTime.snd enc encBits
      have hpair := ha.prod hout_pt
      have hlen_r : ComputableInPolyTime
          (fun aw : α × List Bool => r.eval (encPair enc encBits (aw.1, out aw)).length)
          (encPair enc encBits) encUnary :=
        (ComputableInPolyTime.unary_eval r).comp
          ((ComputableInPolyTime.encoding_length (encPair enc encBits)).comp hpair)
      have hv := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hw hq_poly) hlen_r
      exact hVR.preprocess (hpair.prod hv)
    refine ⟨q + rBound, V, out, hV, hout_pt.computableInPolyTimeWithOracle A, fun a => ?_⟩
    rw [← hcount a]
    set Q := q.eval (enc a).length
    set RB := rBound.eval (enc a).length
    have hQR : (q + rBound).eval (enc a).length = Q + RB := by simp [Q, RB]
    rw [hQR]
    have himage : ((Finset.univ.filter fun w : BitString (Q + RB) =>
        V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))) =
        (Finset.univ.filter fun y : BitString Q => (a, List.ofFn y) ∈ R).image List.ofFn := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hVw, rfl⟩
        let y : BitString Q := fun i => w (Fin.castAdd RB i)
        have hy : List.ofFn y = out (a, List.ofFn w) := by
          apply List.ext_getElem (by simp [out, Q]); intro i hi _; simp [y, out, Q]
        refine ⟨y, ?_, hy⟩
        rw [hRiff]
        have hpair_le : (encPair enc encBits (a, List.ofFn y)).length ≤
            (Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2).eval (enc a).length := by
          simp only [length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
        have hrle : r.eval (encPair enc encBits (a, List.ofFn y)).length ≤ RB := by
          simpa [RB, rBound, Polynomial.eval_comp] using poly_eval_mono r hpair_le
        refine ⟨((List.ofFn w).drop Q).take (r.eval (encPair enc encBits (a, List.ofFn y)).length),
          ?_, ?_⟩
        · rw [List.length_take, List.length_drop, List.length_ofFn]; omega
        · have hVw' : V (a, List.ofFn w) = true := hVw
          dsimp only [V] at hVw'
          rw [show q.eval (enc a).length = Q from rfl,
            show (List.ofFn w).take Q = List.ofFn y from hy.symm] at hVw'
          exact hVw'
      · rintro ⟨y, hyR, rfl⟩
        obtain ⟨v, hvlen, hVRv⟩ := (hRiff (a, List.ofFn y)).mp hyR
        have hpair_le : (encPair enc encBits (a, List.ofFn y)).length ≤
            (Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2).eval (enc a).length := by
          simp only [length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
        have hrle : r.eval (encPair enc encBits (a, List.ofFn y)).length ≤ RB := by
          simpa [RB, rBound, Polynomial.eval_comp] using poly_eval_mono r hpair_le
        let wlist := List.ofFn y ++ v ++ List.replicate (RB - v.length) false
        have hwlen : wlist.length = Q + RB := by simp [wlist]; omega
        let w : BitString (Q + RB) := fun i => wlist[i.val]'(by omega)
        have hw : List.ofFn w = wlist := by
          apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [w]
        have htake : wlist.take Q = List.ofFn y := by
          simp only [wlist, List.append_assoc]; rw [List.take_left' List.length_ofFn]
        have hdrop : (wlist.drop Q).take (r.eval (encPair enc encBits (a, List.ofFn y)).length) =
            v := by
          simp only [wlist, List.append_assoc]
          rw [List.drop_left' List.length_ofFn, ← hvlen, List.take_left]
        refine ⟨w, ?_, ?_⟩
        · dsimp only [V]
          rw [hw, show q.eval (enc a).length = Q from rfl, htake, hdrop]
          exact hVRv
        · dsimp only [out]
          rw [hw, show q.eval (enc a).length = Q from rfl, htake]
    rw [himage, Finset.card_image_of_injective _ List.ofFn_injective]

/-! ### Basic inclusions and closure properties of `SpanP` -/

/-- `#P ⊆ SpanP`: outputting the witness itself yields distinct outputs on distinct paths. -/
theorem SharpP_subset_SpanP (enc : α ↪ List Bool) : SharpP enc ⊆ SpanP enc := by
  intro f hf
  obtain ⟨p, V, hV, hcount⟩ := mem_SharpP.mp hf
  refine ⟨p, V, Prod.snd, hV, ComputableInPolyTime.snd enc encBits, fun a => ?_⟩
  dsimp only
  rw [Finset.card_image_of_injective _ List.ofFn_injective, hcount a]
  rfl

/-- Constant zero belongs to `SpanP`. -/
theorem SpanP.zero_mem (enc : α ↪ List Bool) : (fun _ : α => (0 : ℕ)) ∈ SpanP enc :=
  SharpP_subset_SpanP enc SharpP.zero_mem

/-- Every `SpanP` function is bounded by `2 ^ p(|enc a|)`. -/
theorem SpanP.exists_le_two_pow {f : α → ℕ} (hf : f ∈ SpanP enc) :
    ∃ p : Polynomial ℕ, ∀ a, f a ≤ 2 ^ p.eval (enc a).length := by
  obtain ⟨p, V, out, _, _, hcount⟩ := hf
  refine ⟨p, fun a => ?_⟩
  rw [← hcount a]
  calc ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).card
      ≤ (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (BitString (p.eval (enc a).length))).card := Finset.card_le_univ _
    _ = 2 ^ p.eval (enc a).length := by simp

/-- `SpanP` is closed under precomposition with polynomial-time functions. -/
theorem SpanP.comp_mem {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : β → ℕ} {h : α → β} (hf : f ∈ SpanP encB) (hh : ComputableInPolyTime h encA encB) :
    (f ∘ h) ∈ SpanP encA := by
  obtain ⟨p, V, out, hV, hout, hcount⟩ := hf
  have hlen : ComputableInPolyTime (fun a : α => p.eval (encB (h a)).length) encA encUnary :=
    (ComputableInPolyTime.unary_eval p).comp ((ComputableInPolyTime.encoding_length encB).comp hh)
  obtain ⟨q, hq⟩ := hlen.polyBounded.exists_polynomial
  let V' : α × List Bool → Bool := fun aw =>
    let d := p.eval (encB (h aw.1)).length
    V (h aw.1, aw.2.take d) && !((aw.2.drop d).any fun b => b)
  let out' : α × List Bool → List Bool := fun aw =>
    out (h aw.1, aw.2.take (p.eval (encB (h aw.1)).length))
  have ha := ComputableInPolyTime.fst encA encBits
  have hw := ComputableInPolyTime.snd encA encBits
  have hd := hlen.comp ha
  have hwt := ComputableInPolyTime.bitsTakeWithInput hw hd
  have hwd := ComputableInPolyTime.bitsDropWithInput hw hd
  have hV' : ComputableInPolyTime V' (encPair encA encBits) encBool :=
    ComputableInPolyTime.bool_and' (hV.comp ((hh.comp ha).prod hwt))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hwd
          (ComputableInPolyTime.snd (encPair encA encBits) encBool)))
  have hout' : ComputableInPolyTime out' (encPair encA encBits) encBits :=
    hout.comp ((hh.comp ha).prod hwt)
  refine ⟨q, V', out', hV', hout', fun a => ?_⟩
  change _ = f (h a)
  rw [← hcount (h a)]
  set Q := q.eval (encA a).length
  set P := p.eval (encB (h a)).length
  have hle : P ≤ Q := hq a
  congr 1
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hVw, rfl⟩
    simp only [V', Bool.and_eq_true, Bool.not_eq_true'] at hVw
    let w' : BitString P := fun i => w ⟨i.val, by omega⟩
    have hw' : List.ofFn w' = (List.ofFn w).take P := by
      apply List.ext_getElem (by simp; omega); intro i hi _; simp [w']
    exact ⟨w', by rw [hw']; exact hVw.1, by simp [out', hw', P]⟩
  · rintro ⟨w', hVw', rfl⟩
    let wl := List.ofFn w' ++ List.replicate (Q - P) false
    have hwl : wl.length = Q := by simp [wl]; omega
    let w : BitString Q := fun i => wl[i.val]'(by omega)
    have hw : List.ofFn w = wl := by
      apply List.ext_getElem (by simp [hwl]); intro i hi _; simp [w]
    have htake : wl.take P = List.ofFn w' := by
      simp only [wl]; rw [List.take_left' List.length_ofFn]
    have hdrop : wl.drop P = List.replicate (Q - P) false := by
      simp only [wl]; rw [List.drop_left' List.length_ofFn]
    refine ⟨w, ?_, ?_⟩
    · simp [V', hw, P, htake, hdrop, hVw']
    · simp [out', hw, P, htake]

/-- `SpanP` is closed under addition (disjointly tag outputs with `false` vs `true`). -/
theorem SpanP.add_mem {f g : α → ℕ} (hf : f ∈ SpanP enc) (hg : g ∈ SpanP enc) :
    (fun a => f a + g a) ∈ SpanP enc := by
  obtain ⟨p₁, V₁, out₁, hV₁, hout₁, hc₁⟩ := hf
  obtain ⟨p₂, V₂, out₂, hV₂, hout₂, hc₂⟩ := hg
  let q : Polynomial ℕ := p₁ + p₂
  let V : α × List Bool → Bool := fun aw =>
    if aw.2.headD false then
      V₂ (aw.1, aw.2.tail.take (p₂.eval (enc aw.1).length)) &&
        !((aw.2.tail.drop (p₂.eval (enc aw.1).length)).any fun b => b)
    else
      V₁ (aw.1, aw.2.tail.take (p₁.eval (enc aw.1).length)) &&
        !((aw.2.tail.drop (p₁.eval (enc aw.1).length)).any fun b => b)
  let out : α × List Bool → List Bool := fun aw =>
    if aw.2.headD false then
      true :: out₂ (aw.1, aw.2.tail.take (p₂.eval (enc aw.1).length))
    else
      false :: out₁ (aw.1, aw.2.tail.take (p₁.eval (enc aw.1).length))
  have ha := ComputableInPolyTime.fst enc encBits
  have hw := ComputableInPolyTime.snd enc encBits
  have hhd := Decoder.bool.computableInPolyTime.comp hw
  have htl := ComputableInPolyTime.bitsTail.comp hw
  have hp1 := ((ComputableInPolyTime.unary_eval p₁).comp
    (ComputableInPolyTime.encoding_length enc)).comp ha
  have hp2 := ((ComputableInPolyTime.unary_eval p₂).comp
    (ComputableInPolyTime.encoding_length enc)).comp ha
  have hV : ComputableInPolyTime V (encPair enc encBits) encBool :=
    hhd.ite'
      (ComputableInPolyTime.bool_and'
        (hV₂.comp (ha.prod (ComputableInPolyTime.bitsTakeWithInput htl hp2)))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
            (ComputableInPolyTime.bitsDropWithInput htl hp2)
            (ComputableInPolyTime.snd (encPair enc encBits) encBool))))
      (ComputableInPolyTime.bool_and'
        (hV₁.comp (ha.prod (ComputableInPolyTime.bitsTakeWithInput htl hp1)))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
            (ComputableInPolyTime.bitsDropWithInput htl hp1)
            (ComputableInPolyTime.snd (encPair enc encBits) encBool))))
  have hout : ComputableInPolyTime out (encPair enc encBits) encBits :=
    hhd.ite'
      (ComputableInPolyTime.bitsCons (.const true)
        (hout₂.comp (ha.prod (ComputableInPolyTime.bitsTakeWithInput htl hp2))))
      (ComputableInPolyTime.bitsCons (.const false)
        (hout₁.comp (ha.prod (ComputableInPolyTime.bitsTakeWithInput htl hp1))))
  refine ⟨q + 1, V, out, hV, hout, fun a => ?_⟩
  set P₁ := p₁.eval (enc a).length
  set P₂ := p₂.eval (enc a).length
  set Q := q.eval (enc a).length
  have hQ : (q + 1).eval (enc a).length = Q + 1 := by simp [Q]
  have hle1 : P₁ ≤ Q := by simp only [Q, q, P₁, Polynomial.eval_add]; omega
  have hle2 : P₂ ≤ Q := by simp only [Q, q, P₂, Polynomial.eval_add]; omega
  rw [hQ]
  let S₁ := (Finset.univ.filter fun w : BitString P₁ => V₁ (a, List.ofFn w) = true).image
    (fun w => false :: out₁ (a, List.ofFn w))
  let S₂ := (Finset.univ.filter fun w : BitString P₂ => V₂ (a, List.ofFn w) = true).image
    (fun w => true :: out₂ (a, List.ofFn w))
  have hEq : ((Finset.univ.filter fun w : BitString (Q + 1) => V (a, List.ofFn w) = true).image
      (fun w => out (a, List.ofFn w))) = S₁ ∪ S₂ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S₁, S₂]
    constructor
    · rintro ⟨w, hVw, rfl⟩
      cases h0 : w 0
      · left
        have hhd0 : (List.ofFn w).headD false = false := by simp [List.ofFn_succ, h0]
        have htl0 : (List.ofFn w).tail = List.ofFn (fun i : Fin Q => w i.succ) := by
          simp [List.ofFn_succ]
        simp only [V, out, hhd0, Bool.false_eq_true, ↓reduceIte, htl0, Bool.and_eq_true] at hVw ⊢
        let w₁ : BitString P₁ := fun i => w (Fin.succ ⟨i.val, by omega⟩)
        have hw₁ : List.ofFn w₁ = (List.ofFn fun i : Fin Q => w i.succ).take P₁ := by
          apply List.ext_getElem (by simp; omega); intro i hi _; simp [w₁]
        exact ⟨w₁, by simpa [hw₁] using hVw.1, by rw [hw₁]⟩
      · right
        have hhd0 : (List.ofFn w).headD false = true := by simp [List.ofFn_succ, h0]
        have htl0 : (List.ofFn w).tail = List.ofFn (fun i : Fin Q => w i.succ) := by
          simp [List.ofFn_succ]
        simp only [V, out, hhd0, ↓reduceIte, htl0, Bool.and_eq_true] at hVw ⊢
        let w₂ : BitString P₂ := fun i => w (Fin.succ ⟨i.val, by omega⟩)
        have hw₂ : List.ofFn w₂ = (List.ofFn fun i : Fin Q => w i.succ).take P₂ := by
          apply List.ext_getElem (by simp; omega); intro i hi _; simp [w₂]
        exact ⟨w₂, by simpa [hw₂] using hVw.1, by rw [hw₂]⟩
    · rintro (⟨w₁, hVw₁, rfl⟩ | ⟨w₂, hVw₂, rfl⟩)
      · let wl := false :: (List.ofFn w₁ ++ List.replicate (Q - P₁) false)
        have hwl : wl.length = Q + 1 := by simp [wl]; omega
        let w : BitString (Q + 1) := fun i => wl[i.val]'(by omega)
        have hw : List.ofFn w = wl := by
          apply List.ext_getElem (by simp only [List.length_ofFn, hwl])
          intro i hi _; rw [List.getElem_ofFn]
        have htake : (List.ofFn w₁ ++ List.replicate (Q - P₁) false).take P₁ = List.ofFn w₁ :=
          List.take_left' List.length_ofFn
        have hdrop : (List.ofFn w₁ ++ List.replicate (Q - P₁) false).drop P₁ =
            List.replicate (Q - P₁) false := List.drop_left' List.length_ofFn
        refine ⟨w, ?_, ?_⟩
        · dsimp only [V]
          rw [hw]
          simp only [wl, List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
            show p₁.eval (enc a).length = P₁ from rfl, htake, hdrop, hVw₁,
            List.any_replicate, ite_self, Bool.not_false, Bool.and_true]
        · dsimp only [out]
          rw [hw]
          simp only [wl, List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
            show p₁.eval (enc a).length = P₁ from rfl, htake]
      · let wl := true :: (List.ofFn w₂ ++ List.replicate (Q - P₂) false)
        have hwl : wl.length = Q + 1 := by simp [wl]; omega
        let w : BitString (Q + 1) := fun i => wl[i.val]'(by omega)
        have hw : List.ofFn w = wl := by
          apply List.ext_getElem (by simp only [List.length_ofFn, hwl])
          intro i hi _; rw [List.getElem_ofFn]
        have htake : (List.ofFn w₂ ++ List.replicate (Q - P₂) false).take P₂ = List.ofFn w₂ :=
          List.take_left' List.length_ofFn
        have hdrop : (List.ofFn w₂ ++ List.replicate (Q - P₂) false).drop P₂ =
            List.replicate (Q - P₂) false := List.drop_left' List.length_ofFn
        refine ⟨w, ?_, ?_⟩
        · dsimp only [V]
          rw [hw]
          simp only [wl, List.headD_cons, ↓reduceIte, List.tail_cons,
            show p₂.eval (enc a).length = P₂ from rfl, htake, hdrop, hVw₂,
            List.any_replicate, ite_self, Bool.not_false, Bool.and_true]
        · dsimp only [out]
          rw [hw]
          simp only [wl, List.headD_cons, ↓reduceIte, List.tail_cons,
            show p₂.eval (enc a).length = P₂ from rfl, htake]
  rw [hEq, Finset.card_union_of_disjoint]
  · have hS1 : S₁.card = f a := by
      have : S₁ = ((Finset.univ.filter fun w : BitString P₁ => V₁ (a, List.ofFn w) = true).image
          (fun w => out₁ (a, List.ofFn w))).image (List.cons false) := by
        simp [S₁, Finset.image_image, Function.comp_def]
      rw [this, Finset.card_image_of_injective _ (List.cons_injective), hc₁ a]
    have hS2 : S₂.card = g a := by
      have : S₂ = ((Finset.univ.filter fun w : BitString P₂ => V₂ (a, List.ofFn w) = true).image
          (fun w => out₂ (a, List.ofFn w))).image (List.cons true) := by
        simp [S₂, Finset.image_image, Function.comp_def]
      rw [this, Finset.card_image_of_injective _ (List.cons_injective), hc₂ a]
    rw [hS1, hS2]
  · rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    cases h

/-- `SpanP` is closed under scaling by `2 ^ k(a)` for unary polynomial-time `k`. -/
theorem SpanP.two_pow_mul_mem {f : α → ℕ} {k : α → ℕ}
    (hf : f ∈ SpanP enc) (hk : ComputableInPolyTime k enc encUnary) :
    (fun a => 2 ^ k a * f a) ∈ SpanP enc := by
  obtain ⟨p, V, out, hV, hout, hcount⟩ := hf
  obtain ⟨pk, hpk⟩ := hk.polyBounded.exists_polynomial
  let V' : α × List Bool → Bool := fun aw =>
    let Dk := pk.eval (enc aw.1).length
    !(((aw.2.take Dk).drop (k aw.1)).any fun b => b) && V (aw.1, aw.2.drop Dk)
  let out' : α × List Bool → List Bool := fun aw =>
    let Dk := pk.eval (enc aw.1).length
    (aw.2.take (k aw.1)) ++ out (aw.1, aw.2.drop Dk)
  have ha := ComputableInPolyTime.fst enc encBits
  have hw := ComputableInPolyTime.snd enc encBits
  have hk' := hk.comp ha
  have hDk := ((ComputableInPolyTime.unary_eval pk).comp
    (ComputableInPolyTime.encoding_length enc)).comp ha
  have hV' : ComputableInPolyTime V' (encPair enc encBits) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
          (ComputableInPolyTime.bitsDropWithInput
            (ComputableInPolyTime.bitsTakeWithInput hw hDk) hk')
          (ComputableInPolyTime.snd (encPair enc encBits) encBool)))
      (hV.comp (ha.prod (ComputableInPolyTime.bitsDropWithInput hw hDk)))
  have hout' : ComputableInPolyTime out' (encPair enc encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hw hk')
      (hout.comp (ha.prod (ComputableInPolyTime.bitsDropWithInput hw hDk)))
  refine ⟨pk + p, V', out', hV', hout', fun a => ?_⟩
  set Dk := pk.eval (enc a).length
  set Dp := p.eval (enc a).length
  have hkle : k a ≤ Dk := hpk a
  have hsum : (pk + p).eval (enc a).length = Dk + Dp := by simp [Dk, Dp]
  rw [hsum]
  let S := (Finset.univ.filter fun w : BitString Dp => V (a, List.ofFn w) = true).image
    (fun w => out (a, List.ofFn w))
  have himg : ((Finset.univ.filter fun w : BitString (Dk + Dp) => V' (a, List.ofFn w) = true).image
      (fun w => out' (a, List.ofFn w))) =
      ((Finset.univ : Finset (BitString (k a))) ×ˢ S).image
        (fun p => List.ofFn p.1 ++ p.2) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      S]
    constructor
    · rintro ⟨w, hVw, rfl⟩
      simp only [V', Bool.and_eq_true, Bool.not_eq_true'] at hVw
      let u : BitString (k a) := fun i => w ⟨i.val, by omega⟩
      let v : BitString Dp := fun i => w ⟨Dk + i.val, by omega⟩
      have hu : List.ofFn u = (List.ofFn w).take (k a) := by
        apply List.ext_getElem (by simp; omega); intro i hi _; simp [u]
      have hv : List.ofFn v = (List.ofFn w).drop Dk := by
        apply List.ext_getElem (by simp); intro i hi _; simp [v]
      refine ⟨(u, out (a, List.ofFn v)), ⟨v, ?_, rfl⟩, ?_⟩
      · simpa [hv] using hVw.2
      · simp [out', hu, hv, Dk]
    · rintro ⟨⟨u, y⟩, ⟨v, hVv, rfl⟩, rfl⟩
      let wl := List.ofFn u ++ List.replicate (Dk - k a) false ++ List.ofFn v
      have hwl : wl.length = Dk + Dp := by simp [wl]; omega
      let w : BitString (Dk + Dp) := fun i => wl[i.val]'(by omega)
      have hw : List.ofFn w = wl := by
        apply List.ext_getElem (by simp [hwl]); intro i hi _; simp [w]
      have hlen1 : (List.ofFn u ++ List.replicate (Dk - k a) false).length = Dk := by simp; omega
      have htakeD : wl.take Dk = List.ofFn u ++ List.replicate (Dk - k a) false :=
        List.take_left' hlen1
      have hdropD : wl.drop Dk = List.ofFn v := List.drop_left' hlen1
      have htakek : wl.take (k a) = List.ofFn u := by
        simp only [wl, List.append_assoc]; exact List.take_left' List.length_ofFn
      have hdropk : (wl.take Dk).drop (k a) = List.replicate (Dk - k a) false := by
        rw [htakeD]; exact List.drop_left' List.length_ofFn
      exact ⟨w, by simp [V', hw, Dk, hdropk, hdropD, hVv],
        by simp [out', hw, Dk, htakek, hdropD]⟩
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, hcount a]
  · intro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ heq
    have hlen_u : (List.ofFn u₁).length = (List.ofFn u₂).length := by simp
    have ⟨h1, h2⟩ := List.append_inj heq hlen_u
    exact Prod.ext (List.ofFn_injective h1) h2

/-! ### Indicator characterization of `NP` and collapse equivalences -/

/-- A language `L` belongs to `NP` if and only if its 0/1 characteristic
function belongs to `SpanP`. -/
theorem mem_NP_iff_exists_SpanP_indicator {L : Set α} :
    L ∈ NP enc ↔ ∃ f ∈ SpanP enc, ∀ a, (a ∈ L ↔ f a = 1) ∧ (a ∉ L ↔ f a = 0) := by
  classical
  constructor
  · intro hL
    obtain ⟨p, V, hV, hLiff⟩ := mem_NP.mp hL
    refine ⟨fun a => if a ∈ L then 1 else 0,
      ⟨p, V, fun _ => [], hV, .const [], fun a => ?_⟩,
      fun a => by by_cases ha : a ∈ L <;> simp [ha]⟩
    by_cases ha : a ∈ L
    · obtain ⟨w, hwlen, hVw⟩ := (hLiff a).mp ha
      let bw : BitString (p.eval (enc a).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      have hne : (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).Nonempty :=
        ⟨bw, by simp [hbw, hVw]⟩
      simp [ha, Finset.image_const hne]
    · have hempty : (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hVw; exact ha ((hLiff a).mpr ⟨List.ofFn w, List.length_ofFn, hVw⟩)
      simp [ha, hempty]
  · rintro ⟨f, ⟨p, V, out, hV, _, hcount⟩, hiff⟩
    refine mem_NP.mpr ⟨p, V, hV, fun a => ?_⟩
    rw [(hiff a).1, ← hcount a]
    constructor
    · intro hcard
      have hne : ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨_, hw⟩ := Finset.Nonempty.of_image hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn _, List.length_ofFn, hw⟩
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval (enc a).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      have hne : (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).Nonempty := ⟨bw, by simp [hbw, hVw]⟩
      have hpos : 0 < ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).card :=
        Finset.card_pos.mpr (hne.image _)
      by_contra hne1
      have hnotL : a ∉ L := fun ha => hne1 (by rw [hcount a]; exact (hiff a).1.mp ha)
      have hzero : f a = 0 := (hiff a).2.mp hnotL
      rw [hcount a] at hpos; omega

/-- Relativized indicator characterization: `L ∈ NP^A` iff its 0/1 indicator is in `SpanP^A`. -/
theorem mem_NPWithOracle_iff_exists_SpanPWithOracle_indicator {A : Set (List Bool)} {L : Set α} :
    L ∈ NPWithOracle A enc ↔
      ∃ f ∈ SpanPWithOracle A enc, ∀ a, (a ∈ L ↔ f a = 1) ∧ (a ∉ L ↔ f a = 0) := by
  classical
  constructor
  · intro hL
    obtain ⟨p, V, hV, hLiff⟩ := mem_NPWithOracle.mp hL
    refine ⟨fun a => if a ∈ L then 1 else 0,
      ⟨p, V, fun _ => [], hV, (ComputableInPolyTime.const []).computableInPolyTimeWithOracle A,
        fun a => ?_⟩,
      fun a => by by_cases ha : a ∈ L <;> simp [ha]⟩
    by_cases ha : a ∈ L
    · obtain ⟨w, hwlen, hVw⟩ := (hLiff a).mp ha
      let bw : BitString (p.eval (enc a).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      have hne : (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).Nonempty := ⟨bw, by simp [hbw, hVw]⟩
      simp [ha, Finset.image_const hne]
    · have hempty : (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hVw; exact ha ((hLiff a).mpr ⟨List.ofFn w, List.length_ofFn, hVw⟩)
      simp [ha, hempty]
  · rintro ⟨f, ⟨p, V, out, hV, _, hcount⟩, hiff⟩
    refine mem_NPWithOracle.mpr ⟨p, V, hV, fun a => ?_⟩
    rw [(hiff a).1, ← hcount a]
    constructor
    · intro hcard
      have hne : ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨_, hw⟩ := Finset.Nonempty.of_image hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn _, List.length_ofFn, hw⟩
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval (enc a).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      have hne : (Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).Nonempty := ⟨bw, by simp [hbw, hVw]⟩
      have hpos : 0 < ((Finset.univ.filter fun w : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn w) = true).image (fun w => out (a, List.ofFn w))).card :=
        Finset.card_pos.mpr (hne.image _)
      by_contra hne1
      have hnotL : a ∉ L := fun ha => hne1 (by rw [hcount a]; exact (hiff a).1.mp ha)
      have hzero : f a = 0 := (hiff a).2.mp hnotL
      rw [hcount a] at hpos; omega

/-- `SpanP = #P` if and only if `NP = UP`. -/
theorem SpanP_eq_SharpP_iff_NP_eq_UP :
    SpanP encBits = SharpP encBits ↔ NP encBits = UP encBits := by
  classical
  constructor
  · intro hEq
    apply Set.Subset.antisymm _ UP_subset_NP
    intro L hL
    obtain ⟨f, hf, hiff⟩ := mem_NP_iff_exists_SpanP_indicator.mp hL
    rw [hEq] at hf
    refine ⟨f, hf, fun x => ?_, fun x => (hiff x).1⟩
    by_cases hx : x ∈ L
    · rw [(hiff x).1.mp hx]
    · rw [(hiff x).2.mp hx]; omega
  · intro hNU
    apply Set.Subset.antisymm _ (SharpP_subset_SpanP encBits)
    intro f hf
    obtain ⟨q, R, hR, hcount⟩ := mem_SpanP_iff_exists_NP_fixedLen.mp hf
    let E := Decoder.pair Decoder.bits Decoder.bits
    let Rbits : Set (List Bool) := { p | E.decode p ∈ R }
    have hRbits_NP : Rbits ∈ NP encBits :=
      PolyTimeReducible.mem_NP ⟨E.decode, E.computableInPolyTime, fun _ => Iff.rfl⟩ hR
    rw [hNU] at hRbits_NP
    obtain ⟨g, hg, hgle, hgiff⟩ := hRbits_NP
    have hg_pair : (fun p : List Bool × List Bool => g (encPair encBits encBits p)) ∈
        SharpP (encPair encBits encBits) :=
      SharpP.comp_mem hg (ComputableInPolyTime.of_eq (f := encPair encBits encBits)
        (encOut := encBits) fun _ => rfl)
    have hsum := SharpP.sum_bits_mem hg_pair
      ((ComputableInPolyTime.unary_eval q).comp (ComputableInPolyTime.encoding_length encBits))
    convert hsum using 1
    funext x
    rw [← hcount x, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmem : encPair encBits encBits (x, List.ofFn y) ∈ Rbits ↔ (x, List.ofFn y) ∈ R := by
      simp only [Rbits, Set.mem_ofPred_eq, E.decode_enc]
    have hle := hgle (encPair encBits encBits (x, List.ofFn y))
    have hiff := hgiff (encPair encBits encBits (x, List.ofFn y))
    by_cases hxy : (x, List.ofFn y) ∈ R
    · simp only [hxy, ↓reduceIte]; exact (hiff.mp (hmem.mpr hxy)).symm
    · have hne1 : g (encPair encBits encBits (x, List.ofFn y)) ≠ 1 :=
        fun h => hxy (hmem.mp (hiff.mpr h))
      simp only [hxy, ↓reduceIte]; omega

/-- `SpanP ⊆ GapP` (viewed in `ℤ`) if and only if `NP ⊆ SPP`. -/
theorem SpanP_subset_GapP_iff_NP_subset_SPP :
    (∀ f ∈ SpanP encBits, (fun x => (f x : ℤ)) ∈ GapP encBits) ↔
      NP encBits ⊆ SPP encBits := by
  classical
  constructor
  · intro hSub L hL
    obtain ⟨f, hf, hiff⟩ := mem_NP_iff_exists_SpanP_indicator.mp hL
    refine ⟨fun x => (f x : ℤ), hSub f hf, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ L
      · right; simp [(hiff x).1.mp hx]
      · left; simp [(hiff x).2.mp hx]
    · simp [(hiff x).1]
  · intro hNS f hf
    obtain ⟨q, R, hR, hcount⟩ := mem_SpanP_iff_exists_NP_fixedLen.mp hf
    let E := Decoder.pair Decoder.bits Decoder.bits
    let Rbits : Set (List Bool) := { p | E.decode p ∈ R }
    have hRbits_SPP : Rbits ∈ SPP encBits :=
      hNS (PolyTimeReducible.mem_NP ⟨E.decode, E.computableInPolyTime, fun _ => Iff.rfl⟩ hR)
    obtain ⟨g, hg, hgrange, hgiff⟩ := hRbits_SPP
    have hg_pair : (fun p : List Bool × List Bool => g (encPair encBits encBits p)) ∈
        GapP (encPair encBits encBits) :=
      GapP.comp_mem hg (ComputableInPolyTime.of_eq (f := encPair encBits encBits)
        (encOut := encBits) fun _ => rfl)
    have hsum := GapP.sum_bits_mem hg_pair
      ((ComputableInPolyTime.unary_eval q).comp (ComputableInPolyTime.encoding_length encBits))
    convert hsum using 1
    funext x
    rw [← hcount x, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmem : encPair encBits encBits (x, List.ofFn y) ∈ Rbits ↔ (x, List.ofFn y) ∈ R := by
      simp only [Rbits, Set.mem_ofPred_eq, E.decode_enc]
    have hiff := hgiff (encPair encBits encBits (x, List.ofFn y))
    rcases hgrange (encPair encBits encBits (x, List.ofFn y)) with h0 | h1
    · have hnot : (x, List.ofFn y) ∉ R := fun h => by
        have := hiff.mp (hmem.mpr h); omega
      simp only [hnot, ↓reduceIte, h0]; rfl
    · have hyes : (x, List.ofFn y) ∈ R := hmem.mp (hiff.mpr h1)
      simp only [hyes, ↓reduceIte, h1]; rfl

/-! ### Lowness for `SpanP`: `Low(SpanP) = NP ∩ coNP` -/

/-- Oracle monotonicity for `SpanP`. -/
theorem SpanP_subset_SpanPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    SpanP enc ⊆ SpanPWithOracle A enc := by
  rintro f ⟨p, V, out, hV, hout, hcount⟩
  exact ⟨p, V, out, hV.computableInPolyTimeWithOracle A,
    hout.computableInPolyTimeWithOracle A, hcount⟩

/-- Every oracle in `NP ∩ coNP` is low for `SpanP`. -/
theorem SpanPWithOracle_eq_SpanP_of_mem_NP_of_mem_coNP {A : Set (List Bool)}
    (hNP : A ∈ NP encBits) (hcoNP : A ∈ coNP encBits) (enc : α ↪ List Bool) :
    SpanPWithOracle A enc = SpanP enc := by
  have hNPeq := NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP hNP hcoNP (encPair enc encBits)
  ext f
  rw [mem_SpanPWithOracle_iff_exists_NPWithOracle_fixedLen, mem_SpanP_iff_exists_NP_fixedLen, hNPeq]

/-- `Low(SpanP) = NP ∩ coNP`. -/
theorem SpanPWithOracle_eq_SpanP_iff {A : Set (List Bool)} :
    SpanPWithOracle A encBits = SpanP encBits ↔ A ∈ NP encBits ∩ coNP encBits := by
  constructor
  · intro hEq
    have hA_NP : A ∈ NPWithOracle A encBits :=
      PWithOracle_subset_NPWithOracle A encBits (mem_PWithOracle_self A)
    have hAc_NP : Aᶜ ∈ NPWithOracle A encBits :=
      PWithOracle_subset_NPWithOracle A encBits (compl_mem_PWithOracle (mem_PWithOracle_self A))
    obtain ⟨fA, hfA, hiffA⟩ := mem_NPWithOracle_iff_exists_SpanPWithOracle_indicator.mp hA_NP
    obtain ⟨fAc, hfAc, hiffAc⟩ := mem_NPWithOracle_iff_exists_SpanPWithOracle_indicator.mp hAc_NP
    rw [hEq] at hfA hfAc
    exact ⟨mem_NP_iff_exists_SpanP_indicator.mpr ⟨fA, hfA, hiffA⟩,
      mem_NP_iff_exists_SpanP_indicator.mpr ⟨fAc, hfAc, hiffAc⟩⟩
  · rintro ⟨hNP, hcoNP⟩
    exact SpanPWithOracle_eq_SpanP_of_mem_NP_of_mem_coNP hNP hcoNP encBits

end CslibFrontier.Complexity
