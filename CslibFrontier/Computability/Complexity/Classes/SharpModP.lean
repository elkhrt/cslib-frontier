/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Modular Counting Complexity Classes `#_M P` and Transitive Counting Turing Reductions

This module defines the modular function-counting complexity classes `#_M P`
(`CslibFrontier.Complexity.SharpModP`) consisting of functions obtained by reducing a `#P`
function modulo `M : ℕ`, proves uniform decoded oracle substitution and transitivity of
polynomial-time counting Turing reductions (`Cslib.Complexity.CountingTuringReducible`), and
establishes `#_M P`-completeness of modular `#SAT` and modular `#3SAT` for every modulus `M : ℕ`.

## Main definitions

* `CslibFrontier.Complexity.SharpModP`: modular counting function class `#_M P` (`f a = g a % M`
  for some `g ∈ SharpP enc`).
* `CslibFrontier.Complexity.ParityP`: functional parity counting class `⊕P := SharpModP 2`.
* `CslibFrontier.Complexity.SharpModPHard`, `CslibFrontier.Complexity.SharpModPComplete`:
  hardness and completeness for `#_M P` under `Cslib.Complexity.CountingTuringReducible`.

## Main results

* `CslibFrontier.Complexity.countingTuringReducible_trans`: transitivity of
  `CountingTuringReducible` across intermediate encodings with polynomial-time decoders.
* `CslibFrontier.Complexity.SharpModP_zero`, `CslibFrontier.Complexity.mem_SharpModP_one`,
  `CslibFrontier.Complexity.SharpModP.mod_dvd`: `#_0 P = #P`, `#_1 P = {0}`, and divisor
  projection `d ∣ M`.
* `CslibFrontier.Complexity.sharpSAT_mod_sharpModPComplete`,
  `CslibFrontier.Complexity.sharpThreeSAT_mod_sharpModPComplete`: `#_M SAT` and `#_M 3SAT` are
  `#_M P`-complete for all `M : ℕ`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Probability Turing.MultiTapeTM

section OracleSubstitution

private def simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    WordQueryComp Unit (Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :=
  if (machine.pendingQuery cfg).isSome then
    (fun b ↦ machine.receiveBit (cfg, b)) <$> prog (machine.pendingRequest cfg)
  else
    pure (machine.localStep cfg)

private theorem interpret_simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret ProbOracleComp.query (simStep machine prog cfg) =
      if (machine.pendingQuery cfg).isSome then
        (fun b ↦ machine.receiveBit (cfg, b)) <$>
          OracleComp.interpret ProbOracleComp.query (prog (machine.pendingRequest cfg))
      else
        pure (machine.localStep cfg) := by
  unfold simStep
  split <;> simp [OracleComp.interpret_map]

private theorem isOraclePPTOn_simStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool}
    (hprog : IsOraclePPTOn encBits encBool
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (prog w))) :
    IsOraclePPTOn encFiniteConfig encFiniteConfig
      (fun cfg ↦ OracleComp.interpret ProbOracleComp.query (simStep machine prog cfg)) := by
  simp only [interpret_simStep]
  exact IsOraclePPTOn.cond
    ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt)
    ((hprog.preprocess machine.pendingRequest_pt).map_with
      (f := fun cfg b ↦ machine.receiveBit (cfg, b)) machine.receiveBit_pt)
    machine.localStep_pt.isOraclePPTOn

private theorem spaceBound_simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    {inputSize steps : ℕ}
    {cfg next : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit}
    (hcfg : Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps 1 cfg)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (simStep machine prog cfg))) :
    Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) 1 next := by
  rw [interpret_simStep] at hnext
  split_ifs at hnext with hq
  · obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hstep := machine.spaceBound_answerStep (fun _ ↦ b) hcfg
    rw [machine.answerStep_bit (fun _ ↦ b)] at hstep
    simpa [hq] using hstep
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    have hstep := machine.spaceBound_answerStep (fun _ ↦ false) hcfg
    rw [machine.answerStep_bit (fun _ ↦ false)] at hstep
    simpa [hq] using hstep

private theorem interpret_id_simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool} {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ∀ w, OracleComp.interpret (m := Id) (languageOracle O) (prog w) = g w)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret (m := Id) (languageOracle O) (simStep machine prog cfg) =
      machine.answerStep (fun q ↦ [g q.2]) cfg := by
  rw [machine.answerStep_bit]
  unfold simStep
  split_ifs with hq
  · rw [OracleComp.interpret_map, hg]; rfl
  · rfl

/-- Uniform decoded oracle substitution across admissible oracle languages. -/
theorem trans_language_polyTimeOracleProgram {α γ : Type}
    {encA : α ↪ List Bool} {output : γ ↪ List Bool} (D : Decoder output)
    {B : Set (List Bool)} {Admissible : Set (List Bool) → Prop} {f : α → γ}
    (hf : ComputableInPolyTimeWithOracle B f encA output)
    (hB : PolyTimeOracleProgram encBits encBool Admissible
      (fun d ↦ ∀ w, d w = @decide (w ∈ B) (Classical.propDecidable _))) :
    PolyTimeOracleProgram encA output Admissible (· = f) := by
  classical
  obtain ⟨progOut, hcertOut, hOut⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcertOut.exists_fin_run_pure_false
  obtain ⟨progB, hcertB, hspecB⟩ := hB
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hcount : ComputableInPolyTime (fun a ↦ c * ((encA a).length + 1) ^ d) encA encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length encA)).of_enc_eq fun a ↦ by simp
  have hinit : ComputableInPolyTime
      (fun a ↦ Turing.MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (encA a)) encA encFiniteConfig := by
    refine (((ComputableInPolyTime.of_eq fun _ ↦ rfl :
        ComputableInPolyTime encA encA encBits).prod
      (ComputableInPolyTime.const (encOut :=
        encPair (encFinite (Option (Fin m)))
          (encPair encUnary (encPair (encPi (Index := Fin k) (encBiTape encBool)) encBits)))
        (some machine.initial, 1, fun _ ↦ Cslib.Turing.BiTape.nil, []))).prod
      (ComputableInPolyTime.const
        (encOut := encPi (Index := Unit) (encPair encBits (encBiTape encBool)))
        fun _ : Unit ↦ ([], Cslib.Turing.BiTape.nil))).of_enc_eq fun a ↦ ?_
    simp [Turing.MultiTapeMachine.FiniteConfig.init, Turing.FiniteCfg.init]
  have hbound : PolyBounded (fun a ↦ (encA a).length)
      (fun a ↦ cf * ((encA a).length + c * ((encA a).length + 1) ^ d + 1 + 1)) := by growth_poly
  have hit := (IsOraclePPTOn.iterate_spec hcount hinit
    (isOraclePPTOn_simStep machine hcertB)
    (fun a i cfg ↦ Turing.MultiTapeMachine.FiniteConfig.SpaceBound (encA a).length i 1 cfg)
    (fun _ ↦ Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun _ _ _ _ hinv _ hnext ↦ spaceBound_simStep machine progB hinv hnext)
    hbound
    (fun _ _ _ _ hinv ↦ (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  refine ⟨fun a ↦ (fun cfg ↦ D.decode cfg.tapes.output) <$>
    OracleComp.iterate (c * ((encA a).length + 1) ^ d) (simStep machine progB)
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a)), ?_,
    fun A hA ↦ funext fun a ↦ ?_⟩
  · simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact hit.map (by fun_prop)
  · rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
    simp only [interpret_id_simStep machine (hspecB A hA)]
    change D.decode (((machine.answerStep (languageOracle B))^[c * ((encA a).length + 1) ^ d]
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output) = f a
    rw [← machine.interpret_run_pure_false, hrun a (languageOracle B), hOut a, D.decode_enc]

/-- Uniformly deciding `bitGraph encB g` from any oracle answering the bits of `h` whenever
`CountingTuringReducible encB encC g h` and `encB` admits a polynomial-time decoder. -/
theorem bitGraph_polyTimeOracleProgram {β γ : Type}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (D : Decoder encB)
    {g : β → ℕ} {h : γ → ℕ} (hgh : CountingTuringReducible encB encC g h) :
    PolyTimeOracleProgram encBits encBool (AnswersBits encC h)
      (fun d ↦ ∀ w, d w = @decide (w ∈ bitGraph encB g) (Classical.propDecidable _)) := by
  classical
  let D' := D.pair Decoder.nat
  have hdec : ComputableInPolyTime D'.decode encBits (encPair encB encNat) :=
    D'.computableInPolyTime
  obtain ⟨progG, hcertG, hspecG⟩ := hgh
  let progPair : List Bool → WordQueryComp Unit ℕ := fun w ↦ progG (D'.decode w).1
  have hcertPair : IsOraclePPTOn encBits encNat
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (progPair w)) :=
    hcertG.preprocess ((ComputableInPolyTime.fst _ _).comp hdec)
  have hpost : ComputableInPolyTime
      (fun p : List Bool × ℕ ↦
        decide (encPair encB encNat (D'.decode p.1) = p.1) &&
          p.2.testBit (min p.2.size (D'.decode p.1).2))
      (encPair encBits encNat) encBool := by
    have hsize : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.2.size)
        (encPair encBits encNat) encUnary := by
      have hbits := (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits)
        (f := Nat.bits) fun _ ↦ rfl).comp (ComputableInPolyTime.snd encBits encNat)
      simpa only [Function.comp_def, Nat.size_eq_bits_len] using
        ComputableInPolyTime.length_bits_comp hbits
    have hidx : ComputableInPolyTime
        (fun p : List Bool × ℕ ↦ min p.2.size (D'.decode p.1).2)
        (encPair encBits encNat) encUnary :=
      ComputableInPolyTime.binary_min_unary' hsize
        ((ComputableInPolyTime.snd _ _).comp (hdec.comp (ComputableInPolyTime.fst _ _)))
    have hbit := ComputableInPolyTime.binary_testBit (ComputableInPolyTime.snd encBits encNat) hidx
    have hchk : ComputableInPolyTime
        (fun p : List Bool × ℕ ↦ decide (encPair encB encNat (D'.decode p.1) = p.1))
        (encPair encBits encNat) encBool := by
      have hre : ComputableInPolyTime
          (fun p : List Bool × ℕ ↦ encPair encB encNat (D'.decode p.1))
          (encPair encBits encNat) encBits :=
        (hdec.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
      exact ComputableInPolyTime.decide_eq' hre (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (hchk.prod hbit)
  refine ⟨fun w ↦ (fun val ↦ decide (encPair encB encNat (D'.decode w) = w) &&
      val.testBit (min val.size (D'.decode w).2)) <$> progPair w, ?_, fun A hA w ↦ ?_⟩
  · simpa only [OracleComp.interpret_map] using hcertPair.map_with hpost
  · dsimp only
    rw [OracleComp.interpret_map]
    have hval : OracleComp.interpret (m := Id) (languageOracle A) (progPair w) =
        g (D'.decode w).1 := congrFun (hspecG A hA) (D'.decode w).1
    rw [hval]
    change (decide (encPair encB encNat (D'.decode w) = w) &&
        (g (D'.decode w).1).testBit (min (g (D'.decode w).1).size (D'.decode w).2)) =
      decide (w ∈ bitGraph encB g)
    have hmin (n i : ℕ) : n.testBit (min n.size i) = n.testBit i := by
      rcases le_total i n.size with hle | hle
      · rw [min_eq_right hle]
      · rw [min_eq_left hle, Nat.testBit_eq_false_of_lt (Nat.lt_size_self n),
          Nat.testBit_eq_false_of_lt ((Nat.lt_size_self n).trans_le
            (Nat.pow_le_pow_right two_pos hle))]
    rw [hmin]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, bitGraph, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hw, hb⟩ ↦ ⟨D'.decode w, hb, hw⟩,
      fun ⟨x, hb, hw⟩ ↦ by subst hw; rw [D'.decode_enc]; exact ⟨rfl, hb⟩⟩

/-- Transitivity of `CountingTuringReducible` when the intermediate encoding admits a
polynomial-time decoder. -/
theorem countingTuringReducible_trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (D : Decoder encB) {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : CountingTuringReducible encA encB f g)
    (hgh : CountingTuringReducible encB encC g h) :
    CountingTuringReducible encA encC f h := by
  obtain ⟨f', hf', rfl⟩ :=
    hfg.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encB g)
  exact trans_language_polyTimeOracleProgram Decoder.nat hf'
    (bitGraph_polyTimeOracleProgram D hgh)

end OracleSubstitution

section SharpModP

/-- The modular counting function class `#_M P` relative to encoding `enc`: functions `f : α → ℕ`
obtained by reducing a `#P` function modulo `M` (`f a = g a % M`). -/
@[expose]
def SharpModP {α : Type} (M : ℕ) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ g ∈ SharpP enc, ∀ a, f a = g a % M}

/-- The functional parity counting class `⊕P := #_2 P`. -/
abbrev ParityP {α : Type} (enc : α ↪ List Bool) : Set (α → ℕ) :=
  SharpModP 2 enc

/-- Membership characterization for `SharpModP`. -/
theorem mem_SharpModP_iff {α : Type} {M : ℕ} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP M enc ↔ ∃ g ∈ SharpP enc, ∀ a, f a = g a % M := Iff.rfl

/-- Reducing any `#P` function modulo `M` yields a function in `SharpModP M enc`. -/
theorem mod_mem_SharpModP {α : Type} {enc : α ↪ List Bool} {g : α → ℕ}
    (hg : g ∈ SharpP enc) (M : ℕ) : (fun a ↦ g a % M) ∈ SharpModP M enc :=
  ⟨g, hg, fun _ ↦ rfl⟩

/-- `#_0 P` coincides with `#P`. -/
@[simp]
theorem SharpModP_zero {α : Type} (enc : α ↪ List Bool) :
    SharpModP 0 enc = SharpP enc := by
  ext f
  refine ⟨fun ⟨g, hg, hmod⟩ ↦ ?_, fun hf ↦ ⟨f, hf, fun _ ↦ by simp⟩⟩
  have hfg : g = f := funext fun a ↦ by simpa using (hmod a).symm
  rwa [← hfg]

/-- `#_1 P` consists solely of the identically zero function. -/
theorem mem_SharpModP_one {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP 1 enc ↔ f = 0 := by
  refine ⟨fun ⟨_, _, hmod⟩ ↦ funext fun a ↦ by rw [hmod a, Nat.mod_one]; rfl, ?_⟩
  rintro rfl
  exact ⟨0, SharpP.zero_mem, fun _ ↦ by simp⟩

/-- Reduction modulo any divisor `d ∣ M` maps `SharpModP M enc` into `SharpModP d enc`. -/
theorem SharpModP.mod_dvd {α : Type} {M d : ℕ} (hd : d ∣ M) {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : f ∈ SharpModP M enc) : (fun a ↦ f a % d) ∈ SharpModP d enc := by
  rcases hf with ⟨g, hg, hmod⟩
  exact ⟨g, hg, fun a ↦ by dsimp only; rw [hmod a, Nat.mod_mod_of_dvd _ hd]⟩

/-- Precomposition with a polynomial-time function preserves `SharpModP M`. -/
theorem SharpModP.comp_mem {α β : Type} {M : ℕ} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : β → ℕ} {r : α → β} (hf : f ∈ SharpModP M encB)
    (hr : ComputableInPolyTime r encA encB) : (f ∘ r) ∈ SharpModP M encA := by
  rcases hf with ⟨g, hg, hmod⟩
  exact ⟨g ∘ r, SharpP.comp_mem hg hr, fun a ↦ hmod (r a)⟩

/-- Hardness for `#_M P` under polynomial-time counting Turing reductions. -/
@[expose]
def SharpModPHard {β : Type} (M : ℕ) (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpModP M encA → CountingTuringReducible encA encB f g

/-- Completeness for `#_M P` under polynomial-time counting Turing reductions. -/
@[expose]
def SharpModPComplete {β : Type} (M : ℕ) (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  g ∈ SharpModP M encB ∧ SharpModPHard M encB g

/-- Transfer `#_M P`-hardness across a counting Turing reduction when `encB` has a decoder. -/
theorem SharpModPHard.trans {β γ : Type} {M : ℕ}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (D : Decoder encB)
    {g : β → ℕ} {h : γ → ℕ}
    (hg : SharpModPHard M encB g) (hgh : CountingTuringReducible encB encC g h) :
    SharpModPHard M encC h := fun _ encA f hf ↦
  countingTuringReducible_trans D (hg encA f hf) hgh

private lemma sharpSAT_size_le (φ : Cslib.Logic.PL.CNF ℕ) :
    (SharpSAT φ).size ≤ φ.vars.length + 1 := by
  have hle : SharpSAT φ ≤ 2 ^ φ.vars.length :=
    (Cslib.Logic.PL.CNF.modelCount_le_two_pow_numVars φ).trans
      (Nat.pow_le_pow_right (by decide) (List.toFinset_card_le φ.vars))
  exact (Nat.size_le_size hle).trans (by rw [Nat.size_pow])

/-- Single-query builder for `CountingTuringReducible`. -/
theorem countingTuringReducible_of_singleQuery {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (r : α → β) (bound : α → ℕ) (post : α × ℕ → ℕ)
    (hr : ComputableInPolyTime r encA encB)
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hpost : ComputableInPolyTime post (encPair encA encNat) encNat)
    (hsize : ∀ a, (g (r a)).size ≤ bound a)
    (hspec : ∀ a, post (a, g (r a)) = f a) :
    CountingTuringReducible encA encB f g := by
  refine PolyTimeOracleProgram.of_batchNatBits
    (fun a ↦ [r a]) bound (fun p ↦ post (p.1, p.2.headD 0))
    (by fun_prop) hbound ?_
    (fun a b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hsize a)
    (fun a ↦ by simpa using hspec a)
  exact hpost.comp ((ComputableInPolyTime.fst _ _).prod
    ((ComputableInPolyTime.headD 0).comp (ComputableInPolyTime.snd _ _)))

/-- For every modulus `M : ℕ`, `#_M SAT` (`fun φ ↦ SharpSAT φ % M`) is `#_M P`-complete. -/
theorem sharpSAT_mod_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encCNF (fun φ ↦ SharpSAT φ % M) := by
  refine ⟨mod_mem_SharpModP SharpSAT.mem_SharpP M, fun α encA f ⟨h, hh, hmod⟩ ↦ ?_⟩
  obtain ⟨r, hr, hpar⟩ := CookLevin.SharpSAT_sharpPHard encA h hh
  have hbound : ComputableInPolyTime (fun a ↦ (r a).vars.length + 1) encA encUnary := by
    have hv := SAT.computableInPolyTime_vars.comp hr
    have hl := (ComputableInPolyTime.length encNat).comp hv
    fun_prop
  refine countingTuringReducible_of_singleQuery r (fun a ↦ (r a).vars.length + 1)
    (fun p ↦ p.2) hr hbound (ComputableInPolyTime.snd _ _)
    (fun a ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (sharpSAT_size_le (r a)))
    (fun a ↦ by dsimp only; rw [← hpar a, ← hmod a])

/-- For every modulus `M : ℕ`, `#_M 3SAT` (`fun φ ↦ SharpThreeSAT φ % M`) is `#_M P`-complete. -/
theorem sharpThreeSAT_mod_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encCNF (fun φ ↦ SharpThreeSAT φ % M) := by
  refine ⟨mod_mem_SharpModP SharpThreeSAT_sharpPComplete.1 M, fun α encA f ⟨h, hh, hmod⟩ ↦ ?_⟩
  obtain ⟨r, hr, hpar⟩ := SharpThreeSAT_sharpPComplete.2 encA h hh
  have hbound : ComputableInPolyTime (fun a ↦ (r a).vars.length + 1) encA encUnary := by
    have hv := SAT.computableInPolyTime_vars.comp hr
    have hl := (ComputableInPolyTime.length encNat).comp hv
    fun_prop
  have hsize3 : ∀ φ, (SharpThreeSAT φ).size ≤ φ.vars.length + 1 := fun φ ↦ by
    unfold SharpThreeSAT
    split_ifs
    · exact sharpSAT_size_le φ
    · simp
  refine countingTuringReducible_of_singleQuery r (fun a ↦ (r a).vars.length + 1)
    (fun p ↦ p.2) hr hbound (ComputableInPolyTime.snd _ _)
    (fun a ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (hsize3 (r a)))
    (fun a ↦ by dsimp only; rw [← hpar a, ← hmod a])

end SharpModP

end CslibFrontier.Complexity
