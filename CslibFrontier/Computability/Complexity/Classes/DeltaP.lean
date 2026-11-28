/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Advice
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Deterministic Levels `Δ^p_i` and `Δ^p_i/poly` of the Polynomial Hierarchy

This module defines the canonical complete oracle for each level `Σ^p_i` of the polynomial
hierarchy, the deterministic oracle levels `Δ^p_i`, and their non-uniform advice counterparts
`Δ^p_i/poly`, together with basic collapse identities and compositional oracle combinators.

## Main definitions

* `canonicalSigmaPOracle`: the canonical complete oracle for `Σ^p_i` (`∅` at level `0` and
  `encQBF '' SigmaSAT i` for `i ≥ 1`).
* `DeltaP`: the deterministic level `Δ^p_i` of the polynomial hierarchy (`Δ^p_0 = P`,
  `Δ^p_{i+1} = ⋃ O ∈ Σ^p_i, P^O`).
* `DeltaPPoly`: the non-uniform advice class `Δ^p_i/poly`.

## Main results

* `DeltaP_one_eq_P`: `Δ^p_1 = P`.
* `DeltaP_succ_eq_PWithOracle_canonical`: `Δ^p_{i+1} = P^{canonicalSigmaPOracle i}`.
* `SigmaP_succ_eq_NPWithOracle_canonical`: `Σ^p_{i+1} = NP^{canonicalSigmaPOracle i}`.
* `DeltaPPoly_one_eq_PPoly`: `Δ^p_1/poly = P/poly`.
* `oracle_bind_with`, `oracle_comp`: sequential composition for `ComputableInPolyTimeWithOracle`.
-/

public section

namespace CslibFrontier.Computability.Complexity.Classes

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-- Canonical complete oracle for level `i` of the polynomial hierarchy: `∅` at level `0`
(where `P^∅ = P`), and `encQBF '' SigmaSAT i` for `i ≥ 1`. -/
def canonicalSigmaPOracle : ℕ → Set (List Bool)
  | 0 => ∅
  | k + 1 => encQBF '' SigmaSAT (k + 1)

/-- The empty language is in `P`. -/
theorem empty_mem_P_bits : (∅ : Set (List Bool)) ∈ P encBits :=
  ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩

/-- `canonicalSigmaPOracle i` belongs to `Σ^p_i`. -/
theorem canonicalSigmaPOracle_mem_SigmaP (i : ℕ) :
    canonicalSigmaPOracle i ∈ SigmaP i encBits := by
  cases i with
  | zero =>
    rw [canonicalSigmaPOracle, SigmaP_zero]
    exact empty_mem_P_bits
  | succ k =>
    exact (image_SigmaSAT_sigmaPComplete (Nat.succ_pos k)).1

/-- Any function computable in polynomial time relative to an oracle `O ∈ Σ^p_i` is computable
in polynomial time relative to `canonicalSigmaPOracle i`. -/
theorem computableInPolyTimeWithOracle_canonical_of_mem_SigmaP {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {i : ℕ} {O : Set (List Bool)} {f : α → β}
    (hO : O ∈ SigmaP i encBits)
    (hf : ComputableInPolyTimeWithOracle O f encIn encOut) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) f encIn encOut := by
  cases i with
  | zero =>
    rw [SigmaP_zero] at hO
    exact (hf.computableInPolyTime hO).computableInPolyTimeWithOracle _
  | succ k =>
    have hcomp := image_SigmaSAT_sigmaPComplete (Nat.succ_pos k)
    exact hf.of_polyTimeReducible (hcomp.2 encBits O hO)

/-- The deterministic level `Δ^p_i` of the polynomial hierarchy: `Δ^p_0 = P`, and
`Δ^p_{i+1} = ⋃ O ∈ Σ^p_i, P^O`. -/
def DeltaP : ℕ → ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)
  | 0, _, enc => P enc
  | k + 1, _, enc => ⋃ O ∈ SigmaP k encBits, PWithOracle O enc

/-- `Δ^p_1 = P`. -/
theorem DeltaP_one_eq_P {α : Type} (enc : α ↪ List Bool) : DeltaP 1 enc = P enc := by
  ext L
  simp only [DeltaP, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨O, hO, hL⟩
    rw [SigmaP_zero] at hO
    rwa [PWithOracle_eq_P hO enc] at hL
  · intro hL
    exact ⟨∅, SigmaP_zero ▸ empty_mem_P_bits, P_subset_PWithOracle ∅ enc hL⟩

/-- For every `i : ℕ`, `Δ^p_{i+1} = P^{canonicalSigmaPOracle i}`. -/
theorem DeltaP_succ_eq_PWithOracle_canonical (i : ℕ) {α : Type} (enc : α ↪ List Bool) :
    DeltaP (i + 1) enc = PWithOracle (canonicalSigmaPOracle i) enc := by
  cases i with
  | zero =>
    rw [DeltaP_one_eq_P, canonicalSigmaPOracle, PWithOracle_eq_P empty_mem_P_bits enc]
  | succ k =>
    exact iUnion_PWithOracle_eq_PWithOracle_SigmaSAT (Nat.succ_pos k) enc

/-- For every `i : ℕ`, `Σ^p_{i+1} = NP^{canonicalSigmaPOracle i}`. -/
theorem SigmaP_succ_eq_NPWithOracle_canonical (i : ℕ) {α : Type} (enc : α ↪ List Bool) :
    SigmaP (i + 1) enc = NPWithOracle (canonicalSigmaPOracle i) enc := by
  cases i with
  | zero =>
    rw [SigmaP_one, canonicalSigmaPOracle, NPWithOracle_eq_NP empty_mem_P_bits enc]
  | succ k =>
    exact SigmaP_succ_eq_NPWithOracle_SigmaSAT (Nat.succ_pos k) enc

/-- Verifier characterization of `Σ^p_{i+1}` relative to `canonicalSigmaPOracle i`. -/
theorem mem_SigmaP_succ_iff_exists_verifier (i : ℕ) (L : Set (List Bool)) :
    L ∈ SigmaP (i + 1) encBits ↔
      ∃ (pL : Polynomial ℕ) (V : List Bool × List Bool → Bool),
        ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
          (encPair encBits encBits) encBool ∧
        ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true := by
  rw [SigmaP_succ_eq_NPWithOracle_canonical]
  rfl

/-- Non-uniform advice class `Δ^p_i/poly`: languages decided in `Δ^p_i` with polynomial-size
advice depending only on input length. -/
def DeltaPPoly (i : ℕ) : Set (Set (List Bool)) :=
  {L | ∃ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) ∧
    ∃ A ∈ DeltaP i (encPair encBits encBits), ∀ x, x ∈ L ↔ (advice x.length, x) ∈ A}

/-- `Δ^p_1/poly = P/poly`. -/
theorem DeltaPPoly_one_eq_PPoly :
    DeltaPPoly 1 = (Cslib.Circuits.Boolean.PPoly : Set (Set (List Bool))) := by
  rw [Cslib.Circuits.Boolean.PPoly_eq_PAdvice]
  ext L
  simp only [DeltaPPoly, DeltaP_one_eq_P, Cslib.Circuits.Boolean.PAdvice, Set.mem_ofPred_eq]
  rfl

/-- Membership in `Δ^p_{i+1}/poly` via a Boolean decider in `FP^{canonicalSigmaPOracle i}`. -/
theorem mem_DeltaPPoly_succ_of_decider {i : ℕ} {L : Set (List Bool)}
    (advice : ℕ → List Bool) (hadv : PolynomiallyBounded (fun n => (advice n).length))
    (dec : List Bool × List Bool → Bool)
    (hdec : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) dec
      (encPair encBits encBits) encBool)
    (hL : ∀ x, x ∈ L ↔ dec (advice x.length, x) = true) :
    L ∈ DeltaPPoly (i + 1) := by
  refine ⟨advice, hadv, {p | dec p = true}, ?_, hL⟩
  rw [DeltaP_succ_eq_PWithOracle_canonical]
  exact ⟨dec, hdec, fun _ => Iff.rfl⟩

/-- Sequential composition with captured input for oracle polynomial-time functions. -/
theorem oracle_bind_with {α β γ : Type} {A : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → β → γ}
    (hf : ComputableInPolyTimeWithOracle A f encA encB)
    (hg : ComputableInPolyTimeWithOracle A (fun p : α × β => g p.1 p.2)
      (encPair encA encB) encC) :
    ComputableInPolyTimeWithOracle A (fun a => g a (f a)) encA encC := by
  obtain ⟨pf, hpf, hf_eq⟩ := hf
  obtain ⟨pg, hpg, hg_eq⟩ := hg
  refine ⟨fun a => pf a >>= fun b => pg (a, b), ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_bind] using hpf.bind_with hpg
  · simp only [OracleComp.interpret_bind, hf_eq, hg_eq]
    rfl

/-- Composition of two oracle polynomial-time functions. -/
theorem oracle_comp {α β γ : Type} {A : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTimeWithOracle A f encB encC)
    (hg : ComputableInPolyTimeWithOracle A g encA encB) :
    ComputableInPolyTimeWithOracle A (fun a => f (g a)) encA encC :=
  oracle_bind_with hg (hf.preprocess (ComputableInPolyTime.snd encA encB))

end CslibFrontier.Computability.Complexity.Classes
