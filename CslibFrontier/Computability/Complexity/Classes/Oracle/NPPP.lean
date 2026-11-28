module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Quantifier Characterization of `NP^PP`

This module defines the oracle complexity class $\mathrm{NP}^{\mathrm{PP}}$ as the union of
$\mathrm{NP}^A$ over all languages $A \in \mathrm{PP}$ on bit strings, establishes that the
bit-string encoding of `MAJSAT` via `cnfDecoder` is a complete `PP` oracle for
$\mathrm{NP}^{\mathrm{PP}}$, proves closure of `GapP` under uniform polynomial-time unary range
sums, and proves the quantifier characterization $\mathrm{NP}^{\mathrm{PP}} = \exists \cdot
\mathrm{PP}$: a problem $L$ belongs to $\mathrm{NP}^{\mathrm{PP}}$ if and only if there exist
polynomials $p, q$ and a polynomial-time verifier $V((a, y), z)$ such that $a \in L$ iff there
exists a $p(|a|)$-bit witness $y$ for which at least half of all $q(|a|)$-bit strings $z$ make
$V((a, y), z)$ accept.

## Main definitions

* `CslibFrontier.Complexity.NPWithPPOracle`: the oracle class $\mathrm{NP}^{\mathrm{PP}}$.
* `CslibFrontier.Complexity.MAJSATBits`: total bit-string encoding of `MAJSAT` via `cnfDecoder`.

## Main results

* `CslibFrontier.Complexity.MAJSATBits_mem_PP`,
  `CslibFrontier.Complexity.polyTimeReducible_MAJSATBits_of_mem_PP`: `MAJSATBits` is
  `PP`-complete over bit strings.
* `CslibFrontier.Complexity.NPWithPPOracle_eq_NPWithOracle_MAJSATBits`:
  $\mathrm{NP}^{\mathrm{PP}} = \mathrm{NP}^{\mathrm{MAJSATBits}}$.
* `CslibFrontier.Complexity.gapP_sum_range_mem`: uniform polynomial-time unary range sums
  preserve `GapP`.
* `CslibFrontier.Complexity.mem_NPWithPPOracle_iff_exists_PP`: quantifier characterization
  $\mathrm{NP}^{\mathrm{PP}} = \exists \cdot \mathrm{PP}$.
-/

public section

namespace CslibFrontier.Complexity

open scoped List
open Cslib.Logic.PL Cslib.Complexity Turing Turing.MultiTapeTM

/-- The oracle complexity class $\mathrm{NP}^{\mathrm{PP}}$: languages in $\mathrm{NP}^A$ for
some language $A \in \mathrm{PP}$ over bit strings. -/
@[expose] def NPWithPPOracle {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ A ∈ PP encBits, L ∈ NPWithOracle A enc}

section UniversalPPOracleAndRangeSum

private theorem polyTime_of_eq_em6 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, g x = f x) :
    ComputableInPolyTime g encA encB := by
  rwa [show g = f from funext h]

private theorem computableInPolyTime_binaryLe_em6 {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool := by
  have hnot := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hg hf)
  exact polyTime_of_eq_em6 hnot fun x => by
    rw [Bool.eq_iff_iff]; simp

/-- Bit-string encoding of `MAJSAT` through the total decoder `cnfDecoder`. -/
@[expose] def MAJSATBits : Set (List Bool) :=
  {s | cnfDecoder.decode s ∈ MAJSAT}

/-- `MAJSATBits` belongs to `PP` over raw bit strings. -/
theorem MAJSATBits_mem_PP : MAJSATBits ∈ PP encBits :=
  PolyTimeReducible.mem_PP
    ⟨cnfDecoder.decode, cnfDecoder.computableInPolyTime, fun _ => Iff.rfl⟩
    MAJSAT_ppComplete.1

/-- Every problem in `PP` reduces in polynomial time to `MAJSATBits`. -/
theorem polyTimeReducible_MAJSATBits_of_mem_PP {α : Type} {enc : α ↪ List Bool} {B : Set α}
    (hB : B ∈ PP enc) : PolyTimeReducible enc encBits B MAJSATBits := by
  obtain ⟨r, hr, hred⟩ := MAJSAT_ppComplete.2 enc B hB
  refine ⟨fun a => encCNF (r a),
    (ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits) fun _ => rfl).comp hr,
    fun a => ?_⟩
  simp only [MAJSATBits, Set.mem_ofPred_eq, cnfDecoder.decode_enc]
  exact hred a

/-- `NP^PP` equals `NP` relative to the single complete bit-string oracle `MAJSATBits`. -/
theorem NPWithPPOracle_eq_NPWithOracle_MAJSATBits {α : Type} (enc : α ↪ List Bool) :
    NPWithPPOracle enc = NPWithOracle MAJSATBits enc := by
  ext L
  constructor
  · rintro ⟨A, hA, hL⟩
    exact PolyTimeReducible.NPWithOracle_subset (polyTimeReducible_MAJSATBits_of_mem_PP hA) enc hL
  · intro hL
    exact ⟨MAJSATBits, MAJSATBits_mem_PP, hL⟩

/-- Summing a uniform `GapP` family over `i ∈ Finset.range (r a)` for a polynomial-time unary
bound `r` preserves `GapP`. -/
theorem gapP_sum_range_mem {α : Type} {enc : α ↪ List Bool} {g : α × ℕ → ℤ} {r : α → ℕ}
    (hg : g ∈ GapP (encPair enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ Finset.range (r a), g (a, i)) ∈ GapP enc := by
  have hm : ComputableInPolyTime (fun a => (r a).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hr)
  have hof : ComputableInPolyTime (fun x : α × List Bool => ofBits x.2)
      (encPair enc encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp (.snd enc encBits)
  have hr_fst : ComputableInPolyTime (fun x : α × List Bool => r x.1)
      (encPair enc encBits) encUnary :=
    hr.comp (.fst enc encBits)
  have hr_bin : ComputableInPolyTime (fun x : α × List Bool => r x.1)
      (encPair enc encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hr_fst
  have hcond : ComputableInPolyTime (fun x : α × List Bool => decide (ofBits x.2 < r x.1))
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.binary_lt' hof hr_bin
  let idx : α × List Bool → ℕ := fun x => if decide (ofBits x.2 < r x.1) then ofBits x.2 else 0
  have hidx_bin : ComputableInPolyTime idx (encPair enc encBits) encNat :=
    ComputableInPolyTime.ite hcond hof (.const 0)
  have hidx_un : ComputableInPolyTime idx (encPair enc encBits) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hidx_bin hr_fst fun x => by
      dsimp only [idx]
      split_ifs with h
      · exact (of_decide_eq_true h).le
      · exact Nat.zero_le _
  let g' : α × List Bool → ℤ := fun x => if decide (ofBits x.2 < r x.1) then g (x.1, idx x) else 0
  have hg' : g' ∈ GapP (encPair enc encBits) :=
    GapP.ite_mem hcond (GapP.comp_mem hg ((ComputableInPolyTime.fst enc encBits).prod hidx_un))
      GapP.zero_mem
  have hsum := GapP.sum_bits_mem hg' hm
  convert hsum using 1
  ext a
  have hlt : r a < 2 ^ (r a).size := Nat.lt_size_self (r a)
  have hstep : ∑ w : Fin (r a).size → Bool, g' (a, List.ofFn w) =
      ∑ w : Cslib.BitString (r a).size,
        if (Cslib.BitString.equivFin (r a).size w).val < r a then
          g (a, (Cslib.BitString.equivFin (r a).size w).val)
        else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [g', idx, ofBits_ofFn]
    by_cases hw : (Cslib.BitString.equivFin (r a).size w).val < r a
    · simp [hw]
    · simp [hw]
  rw [hstep, (Cslib.BitString.equivFin (r a).size).sum_comp
      (fun k : Fin (2 ^ (r a).size) => if k.val < r a then g (a, k.val) else 0),
    Fin.sum_univ_eq_sum_range (fun k => if k < r a then g (a, k) else 0) (2 ^ (r a).size),
    ← Finset.sum_filter]
  have hfilt : (Finset.range (2 ^ (r a).size)).filter (fun k => k < r a) = Finset.range (r a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hlt, h⟩⟩
  rw [hfilt]

end UniversalPPOracleAndRangeSum

section ToranTheorem

attribute [local irreducible] ComputableInPolyTime

/-- Pad a bit list with `false` bits on the right up to length `k`. -/
private def padFalseTo (k : ℕ) (bs : List Bool) : List Bool :=
  bs ++ List.replicate (k - bs.length) false

private theorem length_padFalseTo {k : ℕ} {bs : List Bool} (h : bs.length ≤ k) :
    (padFalseTo k bs).length = k := by
  simp only [padFalseTo, List.length_append, List.length_replicate]
  omega

private theorem take_padFalseTo {k : ℕ} {bs : List Bool} :
    (padFalseTo k bs).take bs.length = bs := by
  simp [padFalseTo]

/-- **Quantifier characterization of `NP^PP`**: a language lies in $\mathrm{NP}^{\mathrm{PP}}$ if
and only if
there exist polynomials $p, q$ and a polynomial-time verifier $V((a, y), z)$ such that $a \in L$
iff there exists a $p(|a|)$-bit witness $y$ for which at least half of all $q(|a|)$-bit strings
$z$ satisfy $V((a, y), z) = \mathrm{true}$. -/
theorem mem_NPWithPPOracle_iff_exists_PP {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ NPWithPPOracle enc ↔
      ∃ (p q : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
        ComputableInPolyTime V (encPair (encPair enc encBits) encBits) encBool ∧
        ∀ a, a ∈ L ↔
          ∃ y : List Bool, y.length = p.eval (enc a).length ∧
            2 ^ q.eval (enc a).length ≤ 2 * acceptCount V (a, y) (q.eval (enc a).length) := by
  classical
  constructor
  · -- Forward direction: guess `(w, ans, c_0, …, c_{T-1})` and certify all oracle counts in `GapP`.
    rintro ⟨A, hA, p₀, V₀, hV₀, hL⟩
    obtain ⟨pA, VA, hVA, hA_spec⟩ := mem_PP.mp hA
    let fA : List Bool → ℕ := fun q => acceptCount VA q (pA.eval q.length)
    have hfA : fA ∈ SharpP encBits := ⟨pA, VA, hVA, fun _ => rfl⟩
    obtain ⟨k, m, machine, pR, hout⟩ := hV₀.exists_replayOutput
    let pT : Polynomial ℕ := pR.comp (2 * Polynomial.X + 1 + p₀)
    let pB : Polynomial ℕ := pA.comp pT + 1
    let pW : Polynomial ℕ := p₀ + pT + pB
    let pY : Polynomial ℕ := (pT + 2) * pW
    let T : α → ℕ := fun a => pT.eval (enc a).length
    let B : α → ℕ := fun a => pB.eval (enc a).length
    let W : α → ℕ := fun a => pW.eval (enc a).length
    have hT_eq : ∀ a, T a = pR.eval (2 * (enc a).length + 1 + p₀.eval (enc a).length) := by
      intro a
      simp [T, pT, Polynomial.eval_comp]
    have hB_eq : ∀ a, B a = pA.eval (T a) + 1 := by
      intro a
      simp [B, T, pB, Polynomial.eval_comp]
    have hW_ge_p0 : ∀ a, p₀.eval (enc a).length ≤ W a := fun a => by
      simp only [W, pW, Polynomial.eval_add]; omega
    have hW_ge_T : ∀ a, T a ≤ W a := fun a => by
      simp only [W, T, pW, Polynomial.eval_add]; omega
    have hW_ge_B : ∀ a, B a ≤ W a := fun a => by
      simp only [W, B, pW, Polynomial.eval_add]; omega
    have hp0_pt : ComputableInPolyTime (fun a : α => p₀.eval (enc a).length) enc encUnary :=
      (ComputableInPolyTime.unary_eval p₀).comp (ComputableInPolyTime.encoding_length enc)
    have hT_pt : ComputableInPolyTime T enc encUnary :=
      (ComputableInPolyTime.unary_eval pT).comp (ComputableInPolyTime.encoding_length enc)
    have hB_pt : ComputableInPolyTime B enc encUnary :=
      (ComputableInPolyTime.unary_eval pB).comp (ComputableInPolyTime.encoding_length enc)
    have hW_pt : ComputableInPolyTime W enc encUnary :=
      (ComputableInPolyTime.unary_eval pW).comp (ComputableInPolyTime.encoding_length enc)
    let wOf : α × List Bool → List Bool :=
      fun x => (Cslib.BitString.listRow (W x.1) 0 x.2).take (p₀.eval (enc x.1).length)
    let ansOf : α × List Bool → List Bool :=
      fun x => (Cslib.BitString.listRow (W x.1) 1 x.2).take (T x.1)
    let uOf : α × List Bool → List Bool :=
      fun x => encPair enc encBits (x.1, wOf x)
    let countOf : (α × List Bool) × ℕ → ℕ :=
      fun z => ofBits ((Cslib.BitString.listRow (W z.1.1) (z.2 + 2) z.1.2).take (B z.1.1))
    let encX := encPair enc encBits
    let encXU := encPair encX encUnary
    have hw_pt : ComputableInPolyTime wOf encX encBits := by
      have hrow := ComputableInPolyTime.bitsRowWithInput
        (hW_pt.comp (ComputableInPolyTime.fst enc encBits))
        (.const 0) (ComputableInPolyTime.snd enc encBits)
      exact ComputableInPolyTime.bitsTakeWithInput hrow
        (hp0_pt.comp (ComputableInPolyTime.fst enc encBits))
    have hans_pt : ComputableInPolyTime ansOf encX encBits := by
      have hrow := ComputableInPolyTime.bitsRowWithInput
        (hW_pt.comp (ComputableInPolyTime.fst enc encBits))
        (.const 1) (ComputableInPolyTime.snd enc encBits)
      exact ComputableInPolyTime.bitsTakeWithInput hrow
        (hT_pt.comp (ComputableInPolyTime.fst enc encBits))
    have hu_pt : ComputableInPolyTime uOf encX encBits :=
      (ComputableInPolyTime.of_eq (f := encPair enc encBits) (encOut := encBits)
        fun _ => rfl).comp ((ComputableInPolyTime.fst enc encBits).prod hw_pt)
    have hcount_pt : ComputableInPolyTime countOf encXU encNat := by
      have hW_xu : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => W z.1.1) encXU encUnary :=
        hW_pt.comp ((ComputableInPolyTime.fst enc encBits).comp
          (ComputableInPolyTime.fst encX encUnary))
      have hB_xu : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => B z.1.1) encXU encUnary :=
        hB_pt.comp ((ComputableInPolyTime.fst enc encBits).comp
          (ComputableInPolyTime.fst encX encUnary))
      have hy_xu : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => z.1.2) encXU encBits :=
        (ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst encX encUnary)
      have hidx_xu : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => z.2 + 2)
          encXU encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.snd encX encUnary).prod (.const 2))
      have hrow := ComputableInPolyTime.bitsRowWithInput hW_xu hidx_xu hy_xu
      exact ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.bitsTakeWithInput hrow hB_xu)
    have hreplay_arg : ComputableInPolyTime
        (fun z : (α × List Bool) × ℕ => ((uOf z.1, ansOf z.1), z.2))
        encXU (encPair (encPair encBits encBits) encUnary) :=
      ((hu_pt.comp (ComputableInPolyTime.fst encX encUnary)).prod
        (hans_pt.comp (ComputableInPolyTime.fst encX encUnary))).prod
        (ComputableInPolyTime.snd encX encUnary)
    have hisQ_raw := machine.replayPrefix_isQuery_pt.comp hreplay_arg
    have hreq_raw := machine.replayPrefix_pendingRequest_pt.comp hreplay_arg
    let isQ : (α × List Bool) × ℕ → Bool := fun z =>
      (machine.pendingQuery (machine.replayPrefix (uOf z.1) (ansOf z.1) z.2)).isSome
    let reqOf : (α × List Bool) × ℕ → List Bool := fun z =>
      machine.pendingRequest (machine.replayPrefix (uOf z.1) (ansOf z.1) z.2)
    have hisQ_pt : ComputableInPolyTime isQ encXU encBool :=
      polyTime_of_eq_em6 hisQ_raw fun _ => rfl
    have hreq_pt : ComputableInPolyTime reqOf encXU encBits :=
      polyTime_of_eq_em6 hreq_raw fun _ => rfl
    let stepOk : (α × List Bool) → ℕ → Bool := fun x i =>
      let bit := (ansOf x).getD i false
      let ci := countOf (x, i)
      if isQ (x, i) then
        let q := reqOf (x, i)
        if bit then decide (2 ^ pA.eval q.length < ci + ci)
        else decide (ci + ci ≤ 2 ^ pA.eval q.length)
      else !bit && decide (ci = 0)
    have hstepOk_pt : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => stepOk z.1 z.2)
        encXU encBool := by
      have hbit_pt : ComputableInPolyTime (fun z : (α × List Bool) × ℕ =>
          (ansOf z.1).getD z.2 false) encXU encBool :=
        ComputableInPolyTime.bitsGetDWithInput
          (hans_pt.comp (ComputableInPolyTime.fst encX encUnary))
          (ComputableInPolyTime.snd encX encUnary) false
      have hpow_raw := ComputableInPolyTime.binary_two_pow.comp
        ((ComputableInPolyTime.unary_eval pA).comp
          ((ComputableInPolyTime.length encBool).comp
            (ComputableInPolyTime.bitsToList.comp hreq_pt)))
      have hpow_pt : ComputableInPolyTime (fun z : (α × List Bool) × ℕ =>
          2 ^ pA.eval (reqOf z).length) encXU encNat :=
        polyTime_of_eq_em6 hpow_raw fun _ => rfl
      have h2c_pt : ComputableInPolyTime (fun z : (α × List Bool) × ℕ =>
          countOf z + countOf z) encXU encNat :=
        ComputableInPolyTime.binary_add' hcount_pt hcount_pt
      have hlt_pt := ComputableInPolyTime.binary_lt' hpow_pt h2c_pt
      have hle_pt := computableInPolyTime_binaryLe_em6 h2c_pt hpow_pt
      have hq_branch := ComputableInPolyTime.ite hbit_pt hlt_pt hle_pt
      have hcz_pt : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => decide (countOf z = 0))
          encXU encBool :=
        polyTime_of_eq_em6 (ComputableInPolyTime.binary_lt' hcount_pt (.const 1)) fun z => by
          rw [Bool.eq_iff_iff]; simp
      have hnq_branch := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp hbit_pt).prod hcz_pt)
      exact polyTime_of_eq_em6 (ComputableInPolyTime.ite hisQ_pt hq_branch hnq_branch)
        fun _ => rfl
    let checkDet : α × List Bool → Bool := fun x =>
      decide (machine.replayOutput (uOf x) (ansOf x) = [true]) &&
        (List.range (T x.1)).all (stepOk x)
    have hcheck_pt : ComputableInPolyTime checkDet encX encBool := by
      have hout_pt := machine.computableInPolyTime_replayOutput.comp (hu_pt.prod hans_pt)
      have hdec_true : ComputableInPolyTime (fun s : List Bool => decide (s = [true]))
          encBits encBool := by fun_prop
      have heq_pt : ComputableInPolyTime (fun x : α × List Bool =>
          decide (machine.replayOutput (uOf x) (ansOf x) = [true])) encX encBool :=
        polyTime_of_eq_em6 (hdec_true.comp hout_pt) fun _ => rfl
      have hall_pt : ComputableInPolyTime (fun x : α × List Bool =>
          (List.range (T x.1)).all (stepOk x)) encX encBool :=
        ComputableInPolyTime.allWithInput
          (ComputableInPolyTime.range.comp (hT_pt.comp (ComputableInPolyTime.fst enc encBits)))
          hstepOk_pt
      exact polyTime_of_eq_em6 (ComputableInPolyTime.bool_and.comp (heq_pt.prod hall_pt))
        fun _ => rfl
    -- Build the sum-of-squares `GapP` function `S` and `H`.
    let delta : (α × List Bool) × ℕ → ℤ := fun z =>
      if isQ z then (fA (reqOf z) : ℤ) - (countOf z : ℤ) else 0
    have hdelta_gap : delta ∈ GapP encXU := by
      have hfA_req : (fun z => fA (reqOf z)) ∈ SharpP encXU := SharpP.comp_mem hfA hreq_pt
      have hci_sp : countOf ∈ SharpP encXU := mem_SharpP_of_polyTime hcount_pt
      have hdiff : (fun z => (fA (reqOf z) : ℤ) - (countOf z : ℤ)) ∈ GapP encXU :=
        GapP.sub_mem' (SharpP.natCast_mem_GapP hfA_req) (SharpP.natCast_mem_GapP hci_sp)
      exact GapP.ite_mem hisQ_pt hdiff GapP.zero_mem
    have hdelta_sq : (fun z => delta z * delta z) ∈ GapP encXU :=
      GapP.mul_mem hdelta_gap hdelta_gap
    let S : α × List Bool → ℤ := fun x =>
      ∑ i ∈ Finset.range (T x.1), delta (x, i) * delta (x, i)
    have hS_gap : S ∈ GapP encX :=
      gapP_sum_range_mem hdelta_sq (hT_pt.comp (ComputableInPolyTime.fst enc encBits))
    let H : α × List Bool → ℤ := fun x => if checkDet x then 1 - S x else 0
    have hH_gap : H ∈ GapP encX :=
      GapP.ite_mem hcheck_pt (GapP.sub_mem' GapP.one_mem hS_gap) GapP.zero_mem
    have hPP : {x : α × List Bool | 0 < H x} ∈ PP encX :=
      mem_PP_iff_exists_GapP.mpr ⟨H, hH_gap, fun _ => Iff.rfl⟩
    obtain ⟨q₀, V₁, hV₁, hV₁_spec⟩ := mem_PP_iff_decidesByNonstrictMajority.mp hPP
    let q : Polynomial ℕ := q₀.comp (2 * Polynomial.X + 1 + pY)
    refine ⟨pY, q, V₁, hV₁, fun a => ?_⟩
    have hS_nonneg : ∀ x, 0 ≤ S x := fun x =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (delta (x, i))
    have hH_pos_iff : ∀ x, 0 < H x ↔
        checkDet x = true ∧
          ∀ i < T x.1, isQ (x, i) = true → countOf (x, i) = fA (reqOf (x, i)) := by
      intro x
      dsimp only [H]
      by_cases hc : checkDet x = true
      · simp only [hc, ↓reduceIte, true_and]
        have hS0 : 0 < 1 - S x ↔ S x = 0 := by have := hS_nonneg x; omega
        rw [hS0]
        dsimp only [S]
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (delta (x, i))]
        simp only [Finset.mem_range, mul_self_eq_zero]
        constructor
        · intro h i hi hq
          have hdi := h i hi
          simp only [delta, hq, ↓reduceIte, sub_eq_zero, Nat.cast_inj] at hdi
          exact hdi.symm
        · intro h i hi
          dsimp only [delta]
          by_cases hq : isQ (x, i) = true
          · simp only [hq, ↓reduceIte, h i hi hq, sub_self]
          · simp [hq]
      · simp [hc]
    have hq_eq : ∀ y : List Bool, y.length = pY.eval (enc a).length →
        q₀.eval (encPair enc encBits (a, y)).length = q.eval (enc a).length := by
      intro y hy
      rw [length_encPair, encBits_apply, hy]
      simp [q, Polynomial.eval_comp]
    rw [hL a]
    constructor
    · -- `a ∈ L` → pack `(w, ans, fA q_i)` into `y` of length `pY.eval n`.
      rintro ⟨w, hw_len, hw_acc⟩
      let u : List Bool := encPair enc encBits (a, w)
      have hu_len : u.length = 2 * (enc a).length + 1 + p₀.eval (enc a).length := by
        rw [length_encPair, encBits_apply, hw_len]
      let gA : List Bool → Bool := fun s => decide (s ∈ A)
      let ans : List Bool := machine.oracleReplies gA (T a) u
      have hans_len : ans.length = T a := machine.length_oracleReplies gA (T a) u
      let rows : Fin (T a + 2) → List Bool := fun r =>
        if r.val = 0 then padFalseTo (W a) w
        else if r.val = 1 then padFalseTo (W a) ans
        else
          let i := r.val - 2
          let cfg := machine.replayPrefix u ans i
          let ci := if (machine.pendingQuery cfg).isSome then fA (machine.pendingRequest cfg) else 0
          padFalseTo (W a) (Cslib.BitString.lowBits (B a) ci)
      have hrows_len : ∀ r : Fin (T a + 2), (rows r).length = W a := by
        intro r
        dsimp only [rows]
        by_cases h0 : r.val = 0
        · simp only [h0, ↓reduceIte]
          exact length_padFalseTo (hw_len.le.trans (hW_ge_p0 a))
        · by_cases h1 : r.val = 1
          · simp only [h1, ↓reduceIte]
            exact length_padFalseTo (hans_len.le.trans (hW_ge_T a))
          · simp only [h0, h1, ↓reduceIte]
            refine length_padFalseTo ?_
            simp only [Cslib.BitString.lowBits, List.length_map, List.length_range]
            exact hW_ge_B a
      let y : List Bool := (List.ofFn rows).flatten
      have hy_len : y.length = pY.eval (enc a).length := by
        have hfl : y.length = (T a + 2) * W a := by
          rw [List.length_flatten, List.map_ofFn]
          have hsum : (List.ofFn (List.length ∘ rows)).sum =
              (List.ofFn fun _ : Fin (T a + 2) => W a).sum := by
            congr 1
            exact List.ofFn_inj.mpr (funext fun i => hrows_len i)
          rw [hsum, List.ofFn_const, List.sum_replicate, smul_eq_mul]
        rw [hfl]
        simp [pY, T, W]
      refine ⟨y, hy_len, ?_⟩
      rw [← hq_eq y hy_len, ← hV₁_spec (a, y)]
      rw [Set.mem_ofPred_eq, hH_pos_iff (a, y)]
      have hw_rec : wOf (a, y) = w := by
        dsimp only [wOf]
        have h0 := Cslib.BitString.listRow_flatten_ofFn rows hrows_len ⟨0, by omega⟩
        simp only [rows, ↓reduceIte] at h0
        rw [show y = (List.ofFn rows).flatten from rfl, h0, ← hw_len, take_padFalseTo]
      have hans_rec : ansOf (a, y) = ans := by
        dsimp only [ansOf]
        have h1 := Cslib.BitString.listRow_flatten_ofFn rows hrows_len ⟨1, by omega⟩
        simp only [rows, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1
        rw [show y = (List.ofFn rows).flatten from rfl, h1, ← hans_len, take_padFalseTo]
      have hu_rec : uOf (a, y) = u := by
        simp only [uOf, hw_rec, u]
      have hci_rec : ∀ i (hi : i < T a),
          countOf ((a, y), i) =
            if (machine.pendingQuery (machine.replayPrefix u ans i)).isSome then
              fA (machine.pendingRequest (machine.replayPrefix u ans i))
            else 0 := by
        intro i hi
        dsimp only [countOf]
        have hr := Cslib.BitString.listRow_flatten_ofFn rows hrows_len ⟨i + 2, by omega⟩
        simp only [rows, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega,
          show i + 2 - 2 = i by omega, ↓reduceIte] at hr
        rw [show y = (List.ofFn rows).flatten from rfl, hr]
        set ci := if (machine.pendingQuery (machine.replayPrefix u ans i)).isSome then
          fA (machine.pendingRequest (machine.replayPrefix u ans i)) else 0
        have hlen_low : (Cslib.BitString.lowBits (B a) ci).length = B a := by
          simp [Cslib.BitString.lowBits]
        have htake_low : (padFalseTo (W a) (Cslib.BitString.lowBits (B a) ci)).take (B a) =
            Cslib.BitString.lowBits (B a) ci := by
          simpa only [hlen_low] using
            (take_padFalseTo (k := W a) (bs := Cslib.BitString.lowBits (B a) ci))
        rw [htake_low]
        have hci_lt : ci < 2 ^ B a := by
          dsimp only [ci]
          split_ifs with hq
          · have hqlen : (machine.pendingRequest (machine.replayPrefix u ans i)).length ≤ T a := by
              have hle := machine.length_pendingRequest_replayPrefix_le u ans i
              rw [hans_len] at hle
              exact hle.trans (Nat.min_le_right _ _)
            have hle1 : fA (machine.pendingRequest (machine.replayPrefix u ans i)) ≤
                2 ^ pA.eval (machine.pendingRequest (machine.replayPrefix u ans i)).length :=
              acceptCount_le_two_pow
            have hle2 : 2 ^ pA.eval (machine.pendingRequest (machine.replayPrefix u ans i)).length ≤
                2 ^ pA.eval (T a) :=
              Nat.pow_le_pow_right (by norm_num) (pA.eval_mono hqlen)
            have hlt2 : 2 ^ pA.eval (T a) < 2 ^ B a := by
              rw [hB_eq a]
              exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
            omega
          · positivity
        exact ofBits_lowBits hci_lt
      have hcan : ∀ i < T a,
          ans.getD i false =
            if (machine.pendingQuery (machine.replayPrefix u ans i)).isSome then
              gA (machine.pendingRequest (machine.replayPrefix u ans i))
            else false := by
        have h := (machine.eq_oracleReplies_iff gA u ans).mp (by rw [hans_len])
        intro i hi
        exact h i (by omega)
      refine ⟨?_, fun i hi hqi => ?_⟩
      · dsimp only [checkDet]
        rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        constructor
        · rw [hu_rec, hans_rec]
          have hout_a := hout (a, w)
          rw [hu_len, ← hT_eq a] at hout_a
          simpa only [u, ans, gA, hw_acc, encBool_apply] using hout_a
        · intro i hi
          rw [List.mem_range] at hi
          simp only [stepOk, isQ, reqOf, hu_rec, hans_rec, hci_rec i hi, hcan i hi]
          by_cases hq : (machine.pendingQuery (machine.replayPrefix u ans i)).isSome = true
          · simp only [hq, ↓reduceIte]
            set req := machine.pendingRequest (machine.replayPrefix u ans i)
            by_cases hmem : req ∈ A
            · have hg1 : gA req = true := decide_eq_true hmem
              have hlt := (hA_spec req).mp hmem
              simp only [encBits_apply] at hlt
              simp only [hg1, ↓reduceIte, decide_eq_true_eq]
              dsimp only [fA] at *
              omega
            · have hg0 : gA req = false := decide_eq_false hmem
              have hle : ¬2 ^ pA.eval req.length < 2 * fA req := fun h => by
                apply hmem
                exact (hA_spec req).mpr (by simpa [fA, encBits_apply] using h)
              simp only [hg0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
              omega
          · simp [hq]
      · dsimp only [isQ, reqOf] at hqi ⊢
        rw [hu_rec, hans_rec] at hqi ⊢
        simp only [hci_rec i hi, hqi, ↓reduceIte]
    · -- Reverse direction: any `y` with `0 < H (a, y)` certifies the canonical oracle replay.
      rintro ⟨y, hy_len, hmaj⟩
      rw [← hq_eq y hy_len, ← hV₁_spec (a, y), Set.mem_ofPred_eq, hH_pos_iff (a, y)] at hmaj
      obtain ⟨hchk, hcnt⟩ := hmaj
      dsimp only [checkDet] at hchk
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨hrep_out, hall⟩ := hchk
      let w := wOf (a, y)
      let ans := ansOf (a, y)
      let u := uOf (a, y)
      have hw_len : w.length = p₀.eval (enc a).length := by
        simp [w, wOf, hW_ge_p0 a]
      have hans_len : ans.length = T a := by
        simp [ans, ansOf, hW_ge_T a]
      have hu_len : u.length = 2 * (enc a).length + 1 + p₀.eval (enc a).length := by
        rw [show u = encPair enc encBits (a, w) from rfl, length_encPair, encBits_apply, hw_len]
      let gA : List Bool → Bool := fun s => decide (s ∈ A)
      have hans_eq : ans = machine.oracleReplies gA (T a) u := by
        rw [← hans_len, machine.eq_oracleReplies_iff]
        intro i hi
        rw [hans_len] at hi
        have hsi := hall i (List.mem_range.mpr hi)
        dsimp only [stepOk, isQ, reqOf] at hsi
        change (if (machine.pendingQuery (machine.replayPrefix u ans i)).isSome = true then
            if ans.getD i false = true then
              decide (2 ^ pA.eval (machine.pendingRequest (machine.replayPrefix u ans i)).length <
                countOf ((a, y), i) + countOf ((a, y), i))
            else
              decide (countOf ((a, y), i) + countOf ((a, y), i) ≤
                2 ^ pA.eval (machine.pendingRequest (machine.replayPrefix u ans i)).length)
          else !ans.getD i false && decide (countOf ((a, y), i) = 0)) = true at hsi
        by_cases hq : (machine.pendingQuery (machine.replayPrefix u ans i)).isSome = true
        · have hc_eq : countOf ((a, y), i) =
              fA (machine.pendingRequest (machine.replayPrefix u ans i)) :=
            hcnt i hi hq
          simp only [hq, ↓reduceIte, hc_eq] at hsi
          simp only [hq, ↓reduceIte]
          set req := machine.pendingRequest (machine.replayPrefix u ans i)
          cases hbit : ans.getD i false
          · simp only [hbit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsi
            have hnot : req ∉ A := by
              intro hmem
              have hlt := (hA_spec req).mp hmem
              simp only [encBits_apply] at hlt
              dsimp only [fA] at hsi
              omega
            exact (decide_eq_false hnot).symm
          · simp only [hbit, ↓reduceIte, decide_eq_true_eq] at hsi
            have hmem : req ∈ A := (hA_spec req).mpr (by
              simp only [encBits_apply]; dsimp only [fA] at hsi; omega)
            exact (decide_eq_true hmem).symm
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hsi
          simp only [hq, Bool.false_eq_true, ↓reduceIte, hsi.1]
      have hout_a := hout (a, w)
      rw [show encPair enc encBits (a, w) = u from rfl, hu_len, ← hT_eq a,
        ← hans_eq] at hout_a
      have hv_true : V₀ (a, w) = true := by
        have h1 : encBool (V₀ (a, w)) = [true] := hout_a.symm.trans hrep_out
        cases hb : V₀ (a, w)
        · simp [hb, encBool_apply] at h1
        · rfl
      exact ⟨w, hw_len, hv_true⟩
  · -- Backward direction: non-strict majority over `q(|a|)` bits is a `PP` predicate, hence
    -- reduces to `MAJSATBits`.
    rintro ⟨p, q, V, hV, hL⟩
    let encX := encPair enc encBits
    let r : α × List Bool → ℕ := fun x => q.eval (enc x.1).length
    have hr : ComputableInPolyTime r encX encUnary :=
      (ComputableInPolyTime.unary_eval q).comp
        ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))
    let f : α × List Bool → ℕ := fun x => acceptCount V x (r x)
    have hf : f ∈ SharpP encX := mem_SharpP_of_polyTime_length hV hr
    have hpow : (fun x : α × List Bool => 2 ^ r x) ∈ SharpP encX := by
      have h1 := mem_SharpP_of_polyTime_length (enc := encX) (V := fun _ => true) (.const true) hr
      convert h1 using 1
      ext x
      exact (acceptCount_true x (r x)).symm
    let B : Set (α × List Bool) := {x | 2 ^ r x ≤ 2 * f x}
    have hB_PP : B ∈ PP encX := by
      refine mem_PP_iff_exists_GapP.mpr ⟨fun x => ((f x + f x + 1 : ℕ) : ℤ) - (2 ^ r x : ℕ),
        GapP.sub_mem' (SharpP.natCast_mem_GapP (SharpP.add_one_mem (SharpP.add_mem hf hf)))
          (SharpP.natCast_mem_GapP hpow), fun x => ?_⟩
      simp only [B, Set.mem_ofPred_eq, sub_pos, Nat.cast_lt]
      omega
    obtain ⟨red, hred_pt, hred_spec⟩ := polyTimeReducible_MAJSATBits_of_mem_PP hB_PP
    classical
    refine ⟨MAJSATBits, MAJSATBits_mem_PP, p, fun x => decide (red x ∈ MAJSATBits),
      (computableInPolyTimeWithOracle_mem MAJSATBits).preprocess hred_pt, fun a => ?_⟩
    rw [hL a]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [decide_eq_true_iff, ← hred_spec (a, y)]
    rfl

end ToranTheorem


end CslibFrontier.Complexity
