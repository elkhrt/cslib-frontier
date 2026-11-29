/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise

/-!
# Polynomial-Time Turing Reductions Between General Encoded Functions

Extends `Cslib.Complexity.CountingTuringReducible` from natural-number counting functions (`α → ℕ`)
to arbitrary encoded functions `f : α → Y` and `g : β → Z` via length-delimited binary codes
`delimCode encZ (g b) = ofBits (encZ (g b) ++ [true])`.

## Main definitions

* `Cslib.Complexity.delimCode`: injective length-delimited natural-number code of an encoded value.
* `Cslib.Complexity.EncTuringReducible`: polynomial-time Turing reduction between general encoded
  functions `f : α → Y` and `g : β → Z`.
* `Cslib.Complexity.EncCountingHard`: `#P`-hardness under `EncTuringReducible`.
* `Cslib.Complexity.decodeIntBin`, `Cslib.Complexity.decodeRat`, `Cslib.Complexity.decoderRat`:
  total polynomial-time decoders for `encIntBin` and `encRat`.

## Main results

* `Cslib.Complexity.EncTuringReducible.of_batchEncBits`,
  `Cslib.Complexity.EncTuringReducible.of_batchRatBits`: batch constructors for reductions making
  polynomial-time computable lists of oracle queries.
* `Cslib.Complexity.EncTuringReducible.trans`,
  `Cslib.Complexity.EncCountingHard.of_encTuringReducible`: transitivity and hardness transfer.
* `Cslib.Complexity.encTuringReducible_of_countingTuringReducible`: bridge from
  `CountingTuringReducible` to `EncTuringReducible`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

section EncTuringCore

/-- Length-delimited natural-number code of a binary-encoded value `z : Z`. -/
@[expose] def delimCode {Z : Type} (encZ : Z ↪ List Bool) (z : Z) : ℕ :=
  ofBits (encZ z ++ [true])

theorem delimCode_eq_foldr {Z : Type} (encZ : Z ↪ List Bool) (z : Z) :
    delimCode encZ z = (encZ z).foldr Nat.bit 1 := by
  simp [delimCode, ofBits]

theorem delimCode_injective {Z : Type} (encZ : Z ↪ List Bool) :
    Function.Injective (delimCode encZ) := by
  intro a b hab
  have hbits : encZ a ++ [true] = encZ b ++ [true] := by
    have h1 := Nat.bits_foldr_bit_one (encZ a)
    have h2 := Nat.bits_foldr_bit_one (encZ b)
    rw [← delimCode_eq_foldr] at h1 h2
    rw [← h1, ← h2, hab]
  exact encZ.injective (List.append_cancel_right hbits)

theorem size_delimCode {Z : Type} (encZ : Z ↪ List Bool) (z : Z) :
    (delimCode encZ z).size = (encZ z).length + 1 := by
  rw [delimCode_eq_foldr, ← Nat.size_eq_bits_len, Nat.bits_foldr_bit_one]
  simp

/-- Polynomial-time Turing reduction `f ≤_T^P g` between encoded functions `f : α → Y` and
`g : β → Z`, using a bit-graph oracle for the length-delimited binary encoding of `g`. -/
@[expose] def EncTuringReducible {α β Y Z : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool)
    (f : α → Y) (g : β → Z) : Prop :=
  PolyTimeOracleProgram encA encY
    (AnswersBits encB (fun b => delimCode encZ (g b))) (· = f)

/-- A function `g : β → Z` is `#P`-hard under `EncTuringReducible` when every function in `#P`
reduces to `g` in polynomial time. -/
@[expose] def EncCountingHard {β Z : Type} (encB : β ↪ List Bool) (encZ : Z ↪ List Bool)
    (g : β → Z) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpP encA → EncTuringReducible encA encB encNat encZ f g

/-- Total polynomial-time decoder for `encIntBin`. -/
@[expose] def decodeIntBin (w : List Bool) : ℤ :=
  if w.headD false then -(ofBits w.tail : ℤ) else (ofBits w.tail : ℤ)

theorem decodeIntBin_encIntBin (z : ℤ) : decodeIntBin (encIntBin z) = z := by
  cases z with
  | ofNat n =>
    simp only [decodeIntBin, encIntBin_natCast, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
      List.tail_cons, ofBits_bits, Int.ofNat_eq_natCast]
  | negSucc n =>
    simp only [decodeIntBin, encIntBin_negSucc, List.headD_cons, ↓reduceIte, List.tail_cons,
      ofBits_bits]
    omega

@[fun_prop]
theorem computableInPolyTime_decodeIntBin :
    ComputableInPolyTime decodeIntBin encBits encIntBin := by
  have heq : decodeIntBin =
      fun w => if w.headD false then -((ofBits w.tail : ℕ) : ℤ) else ((ofBits w.tail : ℕ) : ℤ) :=
    rfl
  rw [heq]
  have h1 : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
    fun_prop
  have h2 : ComputableInPolyTime (fun w : List Bool => ((ofBits w.tail : ℕ) : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.bitsTail)
  exact ComputableInPolyTime.ite h1 (ComputableInPolyTime.intBin_neg.comp h2) h2

/-- Total polynomial-time decoder for `encRat`. -/
@[expose] def decodeRat (w : List Bool) : ℚ :=
  Rat.divInt (decodeIntBin (unframe w)) (ofBits (dropFrame w) : ℤ)

theorem decodeRat_encRat (q : ℚ) : decodeRat (encRat q) = q := by
  simp only [decodeRat, encRat_apply, encRatData, encPair_apply, unframe_frame_append,
    dropFrame_frame_append, decodeIntBin_encIntBin, encNat_apply, ofBits_bits]
  exact Rat.num_divInt_den q

@[fun_prop]
theorem computableInPolyTime_decodeRat :
    ComputableInPolyTime decodeRat encBits encRat := by
  have hp : ComputableInPolyTime (fun w : List Bool => (unframe w, dropFrame w))
      encBits (encPair encBits encBits) :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have h1 : ComputableInPolyTime unframe encBits encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp hp
  have h2 : ComputableInPolyTime dropFrame encBits encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp hp
  have hnum : ComputableInPolyTime (fun w : List Bool => decodeIntBin (unframe w))
      encBits encIntBin := computableInPolyTime_decodeIntBin.comp h1
  have hden : ComputableInPolyTime (fun w : List Bool => (ofBits (dropFrame w) : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.bitsToNat.comp h2)
  exact ComputableInPolyTime.rat_divInt' hnum hden

/-- Total polynomial-time decoder for `encRat`. -/
@[expose] def decoderRat : Decoder encRat where
  decode := decodeRat
  decode_enc := decodeRat_encRat
  computable := computableInPolyTime_decodeRat.exists_degree

/-- Batch constructor for `EncTuringReducible` querying `delimCode encZ (g b)` for each
`b ∈ queries a` up to `bound a + 1` bits, decoding via `decodeZ`, and combining via `combine`. -/
theorem EncTuringReducible.of_batchEncBits {α β Y Z : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    (decodeY : List Bool → Y) (hdecY_inv : ∀ y, decodeY (encY y) = y)
    (hdecY_pt : ComputableInPolyTime decodeY encBits encY)
    (decodeZ : List Bool → Z) (hdecZ_inv : ∀ z, decodeZ (encZ z) = z)
    (hdecZ_pt : ComputableInPolyTime decodeZ encBits encZ)
    {f : α → Y} {g : β → Z}
    (queries : α → List β) (bound : α → ℕ) (combine : α × List Z → Y)
    (hqueries : ComputableInPolyTime queries encA (encList encB))
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hcombine : ComputableInPolyTime combine (encPair encA (encList encZ)) encY)
    (hsize : ∀ a, ∀ b ∈ queries a, (encZ (g b)).length ≤ bound a)
    (hspec : ∀ a, combine (a, (queries a).map g) = f a) :
    EncTuringReducible encA encB encY encZ f g := by
  classical
  let K : α → ℕ := fun a => bound a + 1
  have hK : ComputableInPolyTime K encA encUnary := by dsimp [K]; fun_prop
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl
  have hdropLast :
      ComputableInPolyTime (List.dropLast : List Bool → List Bool) encBits encBits := by
    have heq : (List.dropLast : List Bool → List Bool) =
        fun l => l.reverse.tail.reverse := by
      funext l
      cases l using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs x => simp
    rw [heq]
    fun_prop
  let decodeDelimZ : ℕ → Z := fun n => decodeZ n.bits.dropLast
  have hdecZ : ComputableInPolyTime decodeDelimZ encNat encZ :=
    hdecZ_pt.comp (hdropLast.comp hbits)
  let combineNat : α × List ℕ → ℕ := fun p =>
    delimCode encY (combine (p.1, p.2.map decodeDelimZ))
  have hdelimY : ComputableInPolyTime (delimCode encY) encY encNat := by
    have heq : (delimCode encY : Y → ℕ) = fun y => ofBits (encY y ++ [true]) :=
      funext fun y => rfl
    rw [heq]
    refine ComputableInPolyTime.bitsToNat.comp ?_
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const [true])
  have hcombineNat : ComputableInPolyTime combineNat (encPair encA (encList encNat)) encNat :=
    hdelimY.comp (hcombine.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.map hdecZ).comp (ComputableInPolyTime.snd _ _))))
  have hnat := PolyTimeOracleProgram.of_batchNatBits
    (encA := encA) (encB := encB) (f := fun a => delimCode encY (f a))
    (g := fun b => delimCode encZ (g b))
    queries K combineNat hqueries hK hcombineNat
    (fun a b hb => by
      rw [size_delimCode]
      exact Nat.add_le_add_right (hsize a b hb) 1)
    (fun a => by
      dsimp [combineNat]
      have hmap : ((queries a).map fun b => delimCode encZ (g b)).map decodeDelimZ =
          (queries a).map g := by
        rw [List.map_map]
        refine List.map_congr_left fun b _ => ?_
        dsimp [decodeDelimZ]
        rw [delimCode_eq_foldr, Nat.bits_foldr_bit_one, List.dropLast_concat, hdecZ_inv]
      rw [hmap, hspec a])
  obtain ⟨prog, hprog, hok⟩ := hnat
  let decodeDelimY : ℕ → Y := fun n => decodeY n.bits.dropLast
  have hdecY : ComputableInPolyTime decodeDelimY encNat encY :=
    hdecY_pt.comp (hdropLast.comp hbits)
  refine ⟨fun a => decodeDelimY <$> prog a, ?_, fun A hA => funext fun a => ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hprog.map hdecY
  · rw [Cslib.OracleComp.interpret_map]
    have hval := congrFun (hok A hA) a
    change decodeDelimY (Cslib.OracleComp.interpret (m := Id) (languageOracle A) (prog a)) = f a
    rw [hval]
    dsimp [decodeDelimY]
    rw [delimCode_eq_foldr, Nat.bits_foldr_bit_one, List.dropLast_concat, hdecY_inv]

/-- Batch constructor for `EncTuringReducible` between rational-valued functions. -/
theorem EncTuringReducible.of_batchRatBits {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℚ} {g : β → ℚ}
    (queries : α → List β) (bound : α → ℕ) (combine : α × List ℚ → ℚ)
    (hqueries : ComputableInPolyTime queries encA (encList encB))
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hcombine : ComputableInPolyTime combine (encPair encA (encList encRat)) encRat)
    (hsize : ∀ a, ∀ b ∈ queries a, (encRat (g b)).length ≤ bound a)
    (hspec : ∀ a, combine (a, (queries a).map g) = f a) :
    EncTuringReducible encA encB encRat encRat f g :=
  EncTuringReducible.of_batchEncBits decodeRat decodeRat_encRat computableInPolyTime_decodeRat
    decodeRat decodeRat_encRat computableInPolyTime_decodeRat
    queries bound combine hqueries hbound hcombine hsize hspec

/-- Any polynomial-time computable function `f` Turing-reduces to any target `g`. -/
theorem EncTuringReducible.of_computableInPolyTime {α β Y Z : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : α → Y} (g : β → Z)
    (hf : ComputableInPolyTime f encA encY) :
    EncTuringReducible encA encB encY encZ f g :=
  PolyTimeOracleProgram.of_polyTime hf fun _ _ => rfl

/-- Preprocessing the input along a polynomial-time map preserves `EncTuringReducible`. -/
theorem EncTuringReducible.preprocess {α α' β Y Z : Type}
    {encA : α ↪ List Bool} {encA' : α' ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}
    {r : α → α'} {f : α' → Y} {g : β → Z}
    (hr : ComputableInPolyTime r encA encA')
    (hf : EncTuringReducible encA' encB encY encZ f g) :
    EncTuringReducible encA encB encY encZ (fun a => f (r a)) g := by
  obtain ⟨prog, hprog, hspec⟩ := hf
  exact ⟨fun a => prog (r a), hprog.preprocess hr, fun A hA =>
    funext fun a => congrFun (hspec A hA) (r a)⟩

/-- Postprocessing the output along a polynomial-time map preserves `EncTuringReducible`. -/
theorem EncTuringReducible.postprocess {α β Y Y' Z : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encY : Y ↪ List Bool} {encY' : Y' ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : α → Y} {g : β → Z} {k : Y → Y'}
    (hk : ComputableInPolyTime k encY encY')
    (hf : EncTuringReducible encA encB encY encZ f g) :
    EncTuringReducible encA encB encY' encZ (fun a => k (f a)) g := by
  obtain ⟨prog, hprog, hspec⟩ := hf
  refine ⟨fun a => k <$> prog a, ?_, fun A hA => funext fun a => ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hprog.map hk
  · rw [Cslib.OracleComp.interpret_map]
    exact congrArg k (congrFun (hspec A hA) a)

private def substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    WordQueryComp Unit (Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :=
  if (machine.pendingQuery cfg).isSome then
    (fun b => machine.receiveBit (cfg, b)) <$> prog (machine.pendingRequest cfg)
  else
    pure (machine.localStep cfg)

private theorem interpret_substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (substCfgStep machine prog cfg) =
      if (machine.pendingQuery cfg).isSome then
        (fun b => machine.receiveBit (cfg, b)) <$>
          Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (prog (machine.pendingRequest cfg))
      else
        pure (machine.localStep cfg) := by
  unfold substCfgStep
  split <;> simp [Cslib.OracleComp.interpret_map]

private theorem isOraclePPTOn_substCfgStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool}
    (hprog : Cslib.Probability.IsOraclePPTOn encBits encBool
      (fun w => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (prog w))) :
    Cslib.Probability.IsOraclePPTOn encFiniteConfig encFiniteConfig
      (fun cfg => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
        (substCfgStep machine prog cfg)) := by
  simp only [interpret_substCfgStep]
  exact Cslib.Probability.IsOraclePPTOn.cond
    ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt)
    ((hprog.preprocess machine.pendingRequest_pt).map_with
      (f := fun cfg b => machine.receiveBit (cfg, b)) machine.receiveBit_pt)
    machine.localStep_pt.isOraclePPTOn

private theorem spaceBound_substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    {inputSize steps : ℕ}
    {cfg next : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit}
    (hcfg : Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps 1 cfg)
    (hnext : next ∈ Cslib.OracleComp.support
      (Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (substCfgStep machine prog cfg))) :
    Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) 1 next := by
  rw [interpret_substCfgStep] at hnext
  split_ifs at hnext with hq
  · obtain ⟨b, -, rfl⟩ := Cslib.OracleComp.mem_supportWith_map_iff.mp hnext
    have hstep := machine.spaceBound_answerStep (fun _ => b) hcfg
    rw [machine.answerStep_bit (fun _ => b)] at hstep
    simpa [hq] using hstep
  · rw [Cslib.OracleComp.eq_of_mem_supportWith_pure hnext]
    have hstep := machine.spaceBound_answerStep (fun _ => false) hcfg
    rw [machine.answerStep_bit (fun _ => false)] at hstep
    simpa [hq] using hstep

private theorem interpret_id_substCfgStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool} {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ∀ w, Cslib.OracleComp.interpret (m := Id) (languageOracle O) (prog w) = g w)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    Cslib.OracleComp.interpret (m := Id) (languageOracle O) (substCfgStep machine prog cfg) =
      machine.answerStep (fun q => [g q.2]) cfg := by
  rw [machine.answerStep_bit]
  unfold substCfgStep
  split_ifs with hq
  · rw [Cslib.OracleComp.interpret_map, hg]; rfl
  · rfl

/-- Transitivity of polynomial-time Turing reductions `f ≤_T^P g ≤_T^P h`, provided `encB` and
`encY` have polynomial-time total decoders. -/
theorem EncTuringReducible.trans {α β γ Y Z W : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool} {encW : W ↪ List Bool}
    (decB : Decoder encB) (decY : Decoder encY)
    {f : α → Y} {g : β → Z} {h : γ → W}
    (hfg : EncTuringReducible encA encB encY encZ f g)
    (hgh : EncTuringReducible encB encC encZ encW g h) :
    EncTuringReducible encA encC encY encW f h := by
  classical
  obtain ⟨progA, hcertA, hspecA⟩ := hfg
  obtain ⟨progB, hcertB, hspecB⟩ := hgh
  let decPair := decB.pair Decoder.nat
  let testBitZ : ℕ × Z → Bool := fun p =>
    let d := delimCode encZ p.2
    d.testBit (min d.size p.1)
  let innerProg : List Bool → WordQueryComp Unit Bool := fun w =>
    let p := decPair.decode w
    if encPair encB encNat p == w then
      (fun z => testBitZ (p.2, z)) <$> progB p.1
    else
      pure false
  have hdecPair_pt : ComputableInPolyTime decPair.decode encBits (encPair encB encNat) :=
    decPair.computableInPolyTime
  have hcond_pt : ComputableInPolyTime
      (fun w => encPair encB encNat (decPair.decode w) == w) encBits encBool := by
    have hre : ComputableInPolyTime (fun w => encPair encB encNat (decPair.decode w))
        encBits encBits :=
      ComputableInPolyTime.encoding_comp hdecPair_pt
    exact (ComputableInPolyTime.decide_eq' hre ComputableInPolyTime.id').of_enc_eq fun w =>
      congrArg encBool (Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm))
  have hdelimZ_pt : ComputableInPolyTime (delimCode encZ) encZ encNat := by
    have heq : (delimCode encZ : Z → ℕ) = fun z => ofBits (encZ z ++ [true]) :=
      funext fun _ => rfl
    rw [heq]
    exact ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.of_eq fun _ => rfl) (ComputableInPolyTime.const [true]))
  have htestBitZ_pt : ComputableInPolyTime
      (fun q : List Bool × Z => testBitZ ((decPair.decode q.1).2, q.2))
      (encPair encBits encZ) encBool := by
    have hidx_bin : ComputableInPolyTime (fun q : List Bool × Z => (decPair.decode q.1).2)
        (encPair encBits encZ) encNat :=
      (ComputableInPolyTime.snd _ _).comp (hdecPair_pt.comp (ComputableInPolyTime.fst _ _))
    have hd : ComputableInPolyTime (fun q : List Bool × Z => delimCode encZ q.2)
        (encPair encBits encZ) encNat :=
      hdelimZ_pt.comp (ComputableInPolyTime.snd _ _)
    have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
      ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl
    have hsize : ComputableInPolyTime (fun q : List Bool × Z => (delimCode encZ q.2).size)
        (encPair encBits encZ) encUnary := by
      have h1 := ComputableInPolyTime.length_bits_comp (hbits.comp hd)
      simpa only [Function.comp_def, Nat.size_eq_bits_len] using h1
    exact ComputableInPolyTime.binary_testBit hd
      (ComputableInPolyTime.binary_min_unary' hsize hidx_bin)
  have hinner_ppt : Cslib.Probability.IsOraclePPTOn encBits encBool
      (fun w => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (innerProg w)) := by
    have h_eq : (fun w => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (innerProg w)) =
        fun w => if encPair encB encNat (decPair.decode w) == w then
          (fun z => testBitZ ((decPair.decode w).2, z)) <$>
            Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (progB (decPair.decode w).1)
        else pure false := funext fun w => by
      dsimp only [innerProg]
      split_ifs <;> simp [Cslib.OracleComp.interpret_map]
    rw [h_eq]
    exact Cslib.Probability.IsOraclePPTOn.cond hcond_pt
      ((hcertB.preprocess ((ComputableInPolyTime.fst _ _).comp hdecPair_pt)).map_with htestBitZ_pt)
      (ComputableInPolyTime.const false).isOraclePPTOn
  have hinner_ans : ∀ {C : Set (List Bool)},
      AnswersBits encC (fun c => delimCode encW (h c)) C →
      AnswersBits encB (fun b => delimCode encZ (g b))
        {w | Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true} := by
    intro C hC b i
    let w := encPair encB encNat (b, i)
    have hdec : decPair.decode w = (b, i) := decPair.decode_enc (b, i)
    have hgb : Cslib.OracleComp.interpret (m := Id) (languageOracle C) (progB b) = g b :=
      congrFun (hspecB C hC) b
    have hval : Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) =
        (delimCode encZ (g b)).testBit i := by
      dsimp only [innerProg, w]
      rw [hdec]
      simp only [beq_self_eq_true, ↓reduceIte, Cslib.OracleComp.interpret_map, hgb]
      change testBitZ (i, g b) = (delimCode encZ (g b)).testBit i
      dsimp only [testBitZ]
      rcases le_total i (delimCode encZ (g b)).size with hi | hi
      · rw [min_eq_right hi]
      · rw [min_eq_left hi, Nat.testBit_eq_false_of_lt (Nat.lt_size_self _),
          Nat.testBit_eq_false_of_lt ((Nat.lt_size_self _).trans_le
            (Nat.pow_le_pow_right two_pos hi))]
    change Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true ↔ _
    rw [hval]
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcertA.exists_fin_run_pure_false
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hcount : ComputableInPolyTime (fun a => c * ((encA a).length + 1) ^ d) encA encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length encA)).of_enc_eq fun a => by simp
  have hinit : ComputableInPolyTime
      (fun a => Turing.MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (encA a)) encA encFiniteConfig := by
    refine (((ComputableInPolyTime.of_eq fun _ => rfl :
        ComputableInPolyTime encA encA encBits).prod
      (ComputableInPolyTime.const (encOut :=
        encPair (encFinite (Option (Fin m)))
          (encPair encUnary (encPair (encPi (Index := Fin k) (encBiTape encBool)) encBits)))
        (some machine.initial, 1, fun _ => Cslib.Turing.BiTape.nil, []))).prod
      (ComputableInPolyTime.const
        (encOut := encPi (Index := Unit) (encPair encBits (encBiTape encBool)))
        fun _ : Unit => ([], Cslib.Turing.BiTape.nil))).of_enc_eq fun a => ?_
    simp [Turing.MultiTapeMachine.FiniteConfig.init, Turing.FiniteCfg.init]
  have hbound : PolyBounded (fun a => (encA a).length)
      (fun a => cf * ((encA a).length + c * ((encA a).length + 1) ^ d + 1 + 1)) := by
    growth_poly
  have hit := (Cslib.Probability.IsOraclePPTOn.iterate_spec hcount hinit
    (isOraclePPTOn_substCfgStep machine hinner_ppt)
    (fun a i cfg => Turing.MultiTapeMachine.FiniteConfig.SpaceBound (encA a).length i 1 cfg)
    (fun _ => Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun _ _ _ _ hinv _ hnext => spaceBound_substCfgStep machine innerProg hinv hnext)
    hbound
    (fun _ _ _ hi hinv => (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  have hout : ComputableInPolyTime
      (fun cfg : Turing.MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit =>
        decY.decode cfg.tapes.output) encFiniteConfig encY :=
    decY.computableInPolyTime.comp (by fun_prop)
  refine ⟨fun a => (fun cfg => decY.decode cfg.tapes.output) <$>
    Cslib.OracleComp.iterate (c * ((encA a).length + 1) ^ d) (substCfgStep machine innerProg)
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a)), ?_,
      fun C hC => funext fun a => ?_⟩
  · simp only [Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_iterate]
    exact hit.map hout
  · rw [Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_id_iterate]
    let B : Set (List Bool) :=
      {w | Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true}
    have hstep_eq : ∀ cfg,
        Cslib.OracleComp.interpret (m := Id) (languageOracle C)
          (substCfgStep machine innerProg cfg) =
        machine.answerStep (languageOracle B) cfg := by
      intro cfg
      rw [interpret_id_substCfgStep machine (g := fun w => decide (w ∈ B)) (fun w => by
        change Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) =
          decide (Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true)
        cases Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) <;> simp)]
      rfl
    simp only [hstep_eq]
    have hrun_val := hrun a (languageOracle B)
    rw [machine.interpret_run_pure_false] at hrun_val
    change decY.decode
      (((machine.answerStep (languageOracle B))^[c * ((encA a).length + 1) ^ d]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output) = f a
    rw [hrun_val, congrFun (hspecA B (hinner_ans hC)) a, decY.decode_enc]

/-- Transfer `#P`-hardness forward along an `EncTuringReducible` reduction. -/
theorem EncCountingHard.of_encTuringReducible {β γ Z W : Type}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {encZ : Z ↪ List Bool} {encW : W ↪ List Bool}
    (decB : Decoder encB) {g : β → Z} {h : γ → W}
    (hg : EncCountingHard encB encZ g)
    (hgh : EncTuringReducible encB encC encZ encW g h) :
    EncCountingHard encC encW h := fun _ encA f hf =>
  (hg encA f hf).trans decB Decoder.nat hgh

/-- Bridge from `CountingTuringReducible` (`AnswersBits` on raw binary naturals) to
`EncTuringReducible` (`AnswersBits ∘ delimCode encNat`) given a polynomial-time unary bit-length
bound. -/
theorem encTuringReducible_of_countingTuringReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (decB : Decoder encB) (bound : β → ℕ)
    (hbound_pt : ComputableInPolyTime bound encB encUnary)
    {f : α → ℕ} {g : β → ℕ}
    (hsize : ∀ b, (g b).size ≤ bound b)
    (hfg : CountingTuringReducible encA encB f g) :
    EncTuringReducible encA encB encNat encNat f g := by
  classical
  obtain ⟨progA, hcertA, hspecA⟩ := hfg
  let decPair := decB.pair Decoder.nat
  let testBitDelim : ℕ × ℕ → Bool := fun p =>
    let d := ofBits p.2.bits.dropLast
    d.testBit (min d.size p.1)
  let innerProg : List Bool → WordQueryComp Unit Bool := fun w =>
    let p := decPair.decode w
    if encPair encB encNat p == w then
      (fun n => testBitDelim (p.2, n)) <$> queryNatBits encB p.1 (bound p.1 + 1)
    else
      pure false
  have hdecPair_pt : ComputableInPolyTime decPair.decode encBits (encPair encB encNat) :=
    decPair.computableInPolyTime
  have hcond_pt : ComputableInPolyTime
      (fun w => encPair encB encNat (decPair.decode w) == w) encBits encBool := by
    have hre : ComputableInPolyTime (fun w => encPair encB encNat (decPair.decode w))
        encBits encBits :=
      ComputableInPolyTime.encoding_comp hdecPair_pt
    exact (ComputableInPolyTime.decide_eq' hre ComputableInPolyTime.id').of_enc_eq fun w =>
      congrArg encBool (Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm))
  have hdropLast :
      ComputableInPolyTime (List.dropLast : List Bool → List Bool) encBits encBits := by
    have heq : (List.dropLast : List Bool → List Bool) =
        fun l => l.reverse.tail.reverse := by
      funext l
      cases l using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs x => simp
    rw [heq]
    fun_prop
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl
  have htest_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ => testBitDelim ((decPair.decode q.1).2, q.2))
      (encPair encBits encNat) encBool := by
    have hidx : ComputableInPolyTime (fun q : List Bool × ℕ => (decPair.decode q.1).2)
        (encPair encBits encNat) encNat :=
      (ComputableInPolyTime.snd _ _).comp (hdecPair_pt.comp (ComputableInPolyTime.fst _ _))
    have hd : ComputableInPolyTime (fun q : List Bool × ℕ => ofBits q.2.bits.dropLast)
        (encPair encBits encNat) encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (hdropLast.comp (hbits.comp (ComputableInPolyTime.snd _ _)))
    have hdsize : ComputableInPolyTime
        (fun q : List Bool × ℕ => (ofBits q.2.bits.dropLast).size)
        (encPair encBits encNat) encUnary := by
      have h1 := ComputableInPolyTime.length_bits_comp (hbits.comp hd)
      simpa only [Function.comp_def, Nat.size_eq_bits_len] using h1
    exact ComputableInPolyTime.binary_testBit hd
      (ComputableInPolyTime.binary_min_unary' hdsize hidx)
  have hinner_ppt : Cslib.Probability.IsOraclePPTOn encBits encBool
      (fun w => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (innerProg w)) := by
    have h_eq : (fun w => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (innerProg w)) =
        fun w => if encPair encB encNat (decPair.decode w) == w then
          (fun n => testBitDelim ((decPair.decode w).2, n)) <$>
            Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
              (queryNatBits encB (decPair.decode w).1 (bound (decPair.decode w).1 + 1))
        else pure false := funext fun w => by
      dsimp only [innerProg]
      split_ifs <;> simp [Cslib.OracleComp.interpret_map]
    rw [h_eq]
    have hq_arg : ComputableInPolyTime
        (fun w => ((decPair.decode w).1, bound (decPair.decode w).1 + 1))
        encBits (encPair encB encUnary) :=
      ((ComputableInPolyTime.fst _ _).comp hdecPair_pt).prod
        (ComputableInPolyTime.unary_add'
          (hbound_pt.comp ((ComputableInPolyTime.fst _ _).comp hdecPair_pt))
          (ComputableInPolyTime.const 1))
    exact Cslib.Probability.IsOraclePPTOn.cond hcond_pt
      (((isOraclePPTOn_queryNatBits encB).preprocess hq_arg).map_with htest_pt)
      (ComputableInPolyTime.const false).isOraclePPTOn
  have hinner_ans : ∀ {C : Set (List Bool)},
      AnswersBits encB (fun b => delimCode encNat (g b)) C →
      AnswersBits encB g
        {w | Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true} := by
    intro C hC b i
    let w := encPair encB encNat (b, i)
    have hdec : decPair.decode w = (b, i) := decPair.decode_enc (b, i)
    have hdelim_size : (delimCode encNat (g b)).size ≤ bound b + 1 := by
      rw [size_delimCode, encNat_apply]
      simpa only [Nat.size_eq_bits_len] using Nat.add_le_add_right (hsize b) 1
    have hqval : Cslib.OracleComp.interpret (m := Id) (languageOracle C)
        (queryNatBits encB b (bound b + 1)) = delimCode encNat (g b) :=
      interpret_queryNatBits hC hdelim_size
    have hval : Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) =
        (g b).testBit i := by
      dsimp only [innerProg, w]
      rw [hdec]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [Cslib.OracleComp.interpret_map, hqval]
      change testBitDelim (i, delimCode encNat (g b)) = (g b).testBit i
      dsimp only [testBitDelim]
      have hdrop : ofBits (delimCode encNat (g b)).bits.dropLast = g b := by
        rw [delimCode_eq_foldr, Nat.bits_foldr_bit_one, List.dropLast_concat, encNat_apply,
          ofBits_bits]
      rw [hdrop]
      rcases le_total i (g b).size with hi | hi
      · rw [min_eq_right hi]
      · rw [min_eq_left hi, Nat.testBit_eq_false_of_lt (Nat.lt_size_self _),
          Nat.testBit_eq_false_of_lt ((Nat.lt_size_self _).trans_le
            (Nat.pow_le_pow_right two_pos hi))]
    change Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true ↔ _
    rw [hval]
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcertA.exists_fin_run_pure_false
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hcount : ComputableInPolyTime (fun a => c * ((encA a).length + 1) ^ d) encA encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length encA)).of_enc_eq fun a => by simp
  have hinit : ComputableInPolyTime
      (fun a => Turing.MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (encA a)) encA encFiniteConfig := by
    refine (((ComputableInPolyTime.of_eq fun _ => rfl :
        ComputableInPolyTime encA encA encBits).prod
      (ComputableInPolyTime.const (encOut :=
        encPair (encFinite (Option (Fin m)))
          (encPair encUnary (encPair (encPi (Index := Fin k) (encBiTape encBool)) encBits)))
        (some machine.initial, 1, fun _ => Cslib.Turing.BiTape.nil, []))).prod
      (ComputableInPolyTime.const
        (encOut := encPi (Index := Unit) (encPair encBits (encBiTape encBool)))
        fun _ : Unit => ([], Cslib.Turing.BiTape.nil))).of_enc_eq fun a => ?_
    simp [Turing.MultiTapeMachine.FiniteConfig.init, Turing.FiniteCfg.init]
  have hbound : PolyBounded (fun a => (encA a).length)
      (fun a => cf * ((encA a).length + c * ((encA a).length + 1) ^ d + 1 + 1)) := by
    growth_poly
  have hit := (Cslib.Probability.IsOraclePPTOn.iterate_spec hcount hinit
    (isOraclePPTOn_substCfgStep machine hinner_ppt)
    (fun a i cfg => Turing.MultiTapeMachine.FiniteConfig.SpaceBound (encA a).length i 1 cfg)
    (fun _ => Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun _ _ _ _ hinv _ hnext => spaceBound_substCfgStep machine innerProg hinv hnext)
    hbound
    (fun _ _ _ hi hinv => (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  have hout : ComputableInPolyTime
      (fun cfg : Turing.MultiTapeMachine.FiniteConfig k Bool (Fin m) Unit =>
        Decoder.nat.decode cfg.tapes.output) encFiniteConfig encNat :=
    Decoder.nat.computableInPolyTime.comp (by fun_prop)
  refine ⟨fun a => (fun cfg => Decoder.nat.decode cfg.tapes.output) <$>
    Cslib.OracleComp.iterate (c * ((encA a).length + 1) ^ d) (substCfgStep machine innerProg)
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a)), ?_,
      fun C hC => funext fun a => ?_⟩
  · simp only [Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_iterate]
    exact hit.map hout
  · rw [Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_id_iterate]
    let B : Set (List Bool) :=
      {w | Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true}
    have hstep_eq : ∀ cfg,
        Cslib.OracleComp.interpret (m := Id) (languageOracle C)
          (substCfgStep machine innerProg cfg) =
        machine.answerStep (languageOracle B) cfg := by
      intro cfg
      rw [interpret_id_substCfgStep machine (g := fun w => decide (w ∈ B)) (fun w => by
        change Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) =
          decide (Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) = true)
        cases Cslib.OracleComp.interpret (m := Id) (languageOracle C) (innerProg w) <;> simp)]
      rfl
    simp only [hstep_eq]
    have hrun_val := hrun a (languageOracle B)
    rw [machine.interpret_run_pure_false] at hrun_val
    change Decoder.nat.decode
      (((machine.answerStep (languageOracle B))^[c * ((encA a).length + 1) ^ d]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output) = f a
    rw [hrun_val, congrFun (hspecA B (hinner_ans hC)) a, Decoder.nat.decode_enc]

end EncTuringCore

end Cslib.Complexity
