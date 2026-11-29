module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Division
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Linear-Space Multi-Tape TM Calculus

This module packages `PolyTimeLinearSpace f encIn encOut d`, asserting that `f` is computable by a
multi-tape Turing machine in time `O((|encIn a| + 1)^d)` and charged work space `O(|encIn a|)`.

## Main definitions

* `PolyTimeLinearSpace`: polynomial time of degree `d` and linear charged workspace.

## Main results

* Closure under composition (`comp`, preserving degree `max d₁ d₂`), pairing (`prod`), projections
  (`fst`, `snd`), conditionals (`ite`), concatenation (`append`), framing (`frame`), binary
  arithmetic (`natAdd`, `natSub`, `natMul`, `natDivMod`, `natLt`, `natLe`, `natEq`), options,
  raw-bit lookup (`bitsGetD`), and list lookup (`listGetD`).
-/

public section

open Turing Turing.MultiTapeTM

namespace CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity

/-- `f` is computable in time `O((|encIn a| + 1)^d)` and charged work space `O(|encIn a|)`. -/
@[expose] def PolyTimeLinearSpace {α β : Type} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (d : ℕ) : Prop :=
  ComputableInO f encIn encOut
    (fun a => ((encIn a).length + 1) ^ d) (fun a => (encIn a).length)

namespace PolyTimeLinearSpace

variable {α β γ δ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
  {encOut : γ ↪ List Bool}

/-- Increasing the time degree preserves `PolyTimeLinearSpace`. -/
theorem mono_deg {f : α → β} {d₁ d₂ : ℕ} (h : PolyTimeLinearSpace f encIn encMid d₁)
    (hd : d₁ ≤ d₂) : PolyTimeLinearSpace f encIn encMid d₂ :=
  h.mono_le (fun _ => Nat.pow_le_pow_right (Nat.succ_pos _) hd) fun _ => le_rfl

/-- Any linear-time, linear-space `ComputableInO` certificate gives `PolyTimeLinearSpace` for
every `d ≥ 1`. -/
theorem of_linear_inO {f : α → β} {d : ℕ} (hd : 1 ≤ d)
    (h : ComputableInO f encIn encMid (fun a => (encIn a).length) (fun a => (encIn a).length)) :
    PolyTimeLinearSpace f encIn encMid d :=
  h.mono_le (fun a => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) fun _ => le_rfl

/-- Any `ComputableInDegree f encIn encMid 1 e` gives `PolyTimeLinearSpace` for every `d ≥ 1`. -/
theorem of_deg_one {f : α → β} {e d : ℕ} (hd : 1 ≤ d)
    (h : ComputableInDegree f encIn encMid 1 e) : PolyTimeLinearSpace f encIn encMid d :=
  of_linear_inO hd h.inO_one

/-- Identity map is `PolyTimeLinearSpace` for every `d ≥ 1`. -/
theorem id {d : ℕ} (hd : 1 ≤ d) : PolyTimeLinearSpace (fun a : α => a) encIn encIn d :=
  of_deg_one hd ComputableInDegree.id'

/-- Constant functions are `PolyTimeLinearSpace` for every `d ≥ 1`. -/
theorem const (b : β) {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun _ : α => b) encIn encMid d :=
  of_linear_inO hd (ComputableInO.const b)

/-- Any function on a finite domain is `PolyTimeLinearSpace` for every `d ≥ 1`. -/
theorem of_finite [Finite α] (f : α → β) {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace f encIn encMid d :=
  of_deg_one hd (ComputableInDegree.of_finite f)

/-- Transport across equal encoded outputs. -/
theorem of_enc_eq {f : α → β} {g : α → γ} {d : ℕ}
    (h : PolyTimeLinearSpace f encIn encMid d) (he : ∀ a, encOut (g a) = encMid (f a)) :
    PolyTimeLinearSpace g encIn encOut d :=
  ComputableInO.of_enc_eq h he

/-- First projection of a pair. -/
theorem fst {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (Prod.fst : α × β → α) (encPair encIn encMid) encIn d :=
  of_linear_inO hd (ComputableInO.fst encIn encMid)

/-- Second projection of a pair. -/
theorem snd {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (Prod.snd : α × β → β) (encPair encIn encMid) encMid d :=
  of_linear_inO hd (ComputableInO.snd encIn encMid)

/-- Composition of `PolyTimeLinearSpace` functions keeps degree `max d₁ d₂`. -/
theorem comp {f : β → γ} {g : α → β} {d₁ d₂ : ℕ}
    (hf : PolyTimeLinearSpace f encMid encOut d₁) (hg : PolyTimeLinearSpace g encIn encMid d₂) :
    PolyTimeLinearSpace (fun a => f (g a)) encIn encOut (max d₁ d₂) := by
  obtain ⟨c, hc⟩ := hg.length_le
  have hfg := ComputableInO.comp hf hg
  refine hfg.mono (c + (c + 1) ^ d₁ + 2) (fun a => ?_) (fun a => ?_)
  · have h1 : ((encIn a).length + 1) ^ d₂ ≤ ((encIn a).length + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hlen : (encMid (g a)).length + 1 ≤ (c + 1) * ((encIn a).length + 1) := by
      have hca := hc a
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((encMid (g a)).length + 1) ^ d₁ ≤
        (c + 1) ^ d₁ * ((encIn a).length + 1) ^ max d₁ d₂ := by
      calc ((encMid (g a)).length + 1) ^ d₁
          ≤ ((c + 1) * ((encIn a).length + 1)) ^ d₁ := Nat.pow_le_pow_left hlen d₁
        _ = (c + 1) ^ d₁ * ((encIn a).length + 1) ^ d₁ := mul_pow ..
        _ ≤ (c + 1) ^ d₁ * ((encIn a).length + 1) ^ max d₁ d₂ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    calc ((encIn a).length + 1) ^ d₂ + ((encMid (g a)).length + 1) ^ d₁
        ≤ 1 * ((encIn a).length + 1) ^ max d₁ d₂ +
            (c + 1) ^ d₁ * ((encIn a).length + 1) ^ max d₁ d₂ := by
          rw [Nat.one_mul]; omega
      _ = (1 + (c + 1) ^ d₁) * ((encIn a).length + 1) ^ max d₁ d₂ := by rw [Nat.add_mul]
      _ ≤ (c + (c + 1) ^ d₁ + 2) * (((encIn a).length + 1) ^ max d₁ d₂ + 1) :=
          Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · have hca := hc a
    calc (encIn a).length + (encMid (g a)).length
        ≤ 1 * ((encIn a).length + 1) + c * ((encIn a).length + 1) := by rw [Nat.one_mul]; omega
      _ = (1 + c) * ((encIn a).length + 1) := by rw [Nat.add_mul]
      _ ≤ (c + (c + 1) ^ d₁ + 2) * ((encIn a).length + 1) :=
          Nat.mul_le_mul_right _ (by omega)

/-- Same-degree composition. -/
theorem comp_same {f : β → γ} {g : α → β} {d : ℕ}
    (hf : PolyTimeLinearSpace f encMid encOut d) (hg : PolyTimeLinearSpace g encIn encMid d) :
    PolyTimeLinearSpace (fun a => f (g a)) encIn encOut d := by
  simpa only [max_self] using hf.comp hg

/-- Pairing two `PolyTimeLinearSpace` functions of the same degree. -/
theorem prod {f : α → β} {g : α → γ} {d : ℕ}
    (hf : PolyTimeLinearSpace f encIn encMid d) (hg : PolyTimeLinearSpace g encIn encOut d) :
    PolyTimeLinearSpace (fun a => (f a, g a)) encIn (encPair encMid encOut) d :=
  (ComputableInO.prod hf hg).mono 2 (fun _ => by omega) fun _ => by omega

/-- First projection of a computed pair. -/
theorem fst' {f : α → β × γ} {d : ℕ} (hd : 1 ≤ d)
    (hf : PolyTimeLinearSpace f encIn (encPair encMid encOut) d) :
    PolyTimeLinearSpace (fun a => (f a).1) encIn encMid d :=
  (fst hd).comp_same hf

/-- Second projection of a computed pair. -/
theorem snd' {f : α → β × γ} {d : ℕ} (hd : 1 ≤ d)
    (hf : PolyTimeLinearSpace f encIn (encPair encMid encOut) d) :
    PolyTimeLinearSpace (fun a => (f a).2) encIn encOut d :=
  (snd hd).comp_same hf

/-- Conditional branching in `PolyTimeLinearSpace`. -/
theorem ite {c : α → Bool} {f g : α → β} {d : ℕ}
    (hc : PolyTimeLinearSpace c encIn encBool d)
    (hf : PolyTimeLinearSpace f encIn encMid d) (hg : PolyTimeLinearSpace g encIn encMid d) :
    PolyTimeLinearSpace (fun a => if c a then f a else g a) encIn encMid d :=
  (ComputableInO.ite hc hf hg).mono 2 (fun a => by split_ifs <;> omega)
    fun a => by split_ifs <;> omega

/-- Concatenating two `PolyTimeLinearSpace` outputs. -/
theorem append {enc₂ : δ ↪ List Bool} {f₁ : α → β} {f₂ : α → δ} {g : α → γ} {d : ℕ}
    (h₁ : PolyTimeLinearSpace f₁ encIn encMid d) (h₂ : PolyTimeLinearSpace f₂ encIn enc₂ d)
    (hg : ∀ a, encOut (g a) = encMid (f₁ a) ++ enc₂ (f₂ a)) :
    PolyTimeLinearSpace g encIn encOut d :=
  (ComputableInO.append h₁ h₂ hg).mono 2 (fun _ => by omega) fun _ => by omega

/-- Framing raw bit words. -/
theorem frame {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace Turing.MultiTapeTM.frame encBits encBits d :=
  of_deg_one hd (ComputableInDegree.of_frame (encIn := encBits) (encMid := encBits) fun _ => rfl)

/-- Tail of a raw bit word. -/
theorem bitsTail {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (List.tail : List Bool → List Bool) encBits encBits d :=
  of_deg_one hd (ListEncoding.tail encBool)

/-- Emptiness test for a raw bit word. -/
theorem bitsIsEmpty {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (List.isEmpty : List Bool → Bool) encBits encBool d :=
  of_deg_one hd (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits))

/-- Binary length of a raw bit word (`ComputableInO.lengthNat`). -/
theorem bitsLength {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (List.length : List Bool → ℕ) encBits encNat d :=
  of_linear_inO hd ComputableInO.lengthNat

/-- Binary successor. -/
theorem natSucc {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (· + 1) encNat encNat d :=
  of_deg_one hd ComputableInDegree.natSucc

/-- Binary predecessor. -/
theorem natPred {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (· - 1) encNat encNat d :=
  of_deg_one hd ComputableInDegree.natPred

/-- Binary zero test. -/
theorem natIsZero {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun n => decide (n = 0)) encNat encBool d :=
  of_deg_one hd ComputableInDegree.natIsZero

/-- Binary addition. -/
theorem natAdd {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat d :=
  of_deg_one hd ComputableInDegree.natAdd

/-- Binary strict comparison. -/
theorem natLt {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool d :=
  of_deg_one hd ComputableInDegree.natLt

/-- Binary non-strict comparison. -/
theorem natLe {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encNat encNat) encBool d :=
  of_deg_one hd ComputableInDegree.natLe

/-- Binary equality. -/
theorem natEq {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool d :=
  of_deg_one hd ComputableInDegree.natEq

/-- Binary truncated subtraction `p.1 - p.2` (note: `ComputableInO.natSub` takes `(sub, min)`). -/
theorem natSub {d : ℕ} (hd : 2 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => p.1 - p.2) (encPair encNat encNat) encNat d := by
  have hraw : PolyTimeLinearSpace (fun p : ℕ × ℕ => p.2 - p.1)
      (encPair encNat encNat) encNat d := by
    refine ComputableInO.natSub.mono 2 (fun p => ?_) (fun _ => by omega)
    have hpow : ((encPair encNat encNat p).length + 1) ^ 2 ≤
        ((encPair encNat encNat p).length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hd
    omega
  exact hraw.comp_same ((snd (by omega)).prod (fst (by omega)))

/-- Binary multiplication. -/
theorem natMul {d : ℕ} (hd : 3 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => p.1 * p.2) (encPair encNat encNat) encNat d := by
  refine ComputableInO.natMul.mono 4 (fun p => ?_) (fun _ => by omega)
  have h1 : ((encPair encNat encNat p).length + 1) ^ 3 ≤
      ((encPair encNat encNat p).length + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hd
  omega

/-- Binary long division `(a / b, a % b)` in cubic time and linear space. -/
theorem natDivMod {d : ℕ} (hd : 3 ≤ d) :
    PolyTimeLinearSpace (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encPair encNat encNat) (encPair encNat encNat) d := by
  have hstep : PolyTimeLinearSpace
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => BinaryDiv.divModStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat) 2 := by
    have hs := fst (encIn := encPair encNat (encPair encNat encNat)) (encMid := encBool) (d := 2)
      (by omega)
    have hb := hs.fst' (by omega)
    have hq := (hs.snd' (by omega)).fst' (by omega)
    have hr := (hs.snd' (by omega)).snd' (by omega)
    have hd_bit := (of_finite (encIn := encBool) (encMid := encNat)
      (fun bit : Bool => if bit then 1 else 0) (d := 2) (by omega)).comp_same
        (snd (encIn := encPair encNat (encPair encNat encNat)) (encMid := encBool) (by omega))
    have hr' := (natAdd (d := 2) (by omega)).comp_same
      (((natAdd (d := 2) (by omega)).comp_same (hr.prod hr)).prod hd_bit)
    have hq' := (natAdd (d := 2) (by omega)).comp_same (hq.prod hq)
    have hz := (natIsZero (d := 2) (by omega)).comp_same hb
    have hle := (natLe (d := 2) (by omega)).comp_same (hb.prod hr')
    have hfit := ((natSucc (d := 2) (by omega)).comp_same hq').prod
      ((natSub (d := 2) le_rfl).comp_same (hr'.prod hb))
    refine (hz.ite ((const 0 (by omega)).prod hr')
      (hle.ite hfit (hq'.prod hr'))).of_enc_eq fun p => ?_
    simp only [BinaryDiv.divModStep, two_mul, decide_eq_true_eq]
  have hlist : ComputableInO (fun p : ℕ × ℕ => p.1.bits.reverse) (encPair encNat encNat) encBits
      (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) :=
    ComputableInDegree.bitsReverse.inO_one.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) (f := Nat.bits)
        fun _ => rfl).comp_linear (ComputableInO.fst encNat encNat))
  have hacc_le (p : ℕ × ℕ) (i : ℕ) :
      (encPair encNat encNat
        ((p.1.bits.reverse.take i).foldl (BinaryDiv.divModStep p.2) (0, 0))).length ≤
        3 * (encPair encNat encNat p).length + 1 := by
    have hlen := BinaryDiv.length_encPair_foldl_divModStep_le p.2 (p.1.bits.reverse.take i)
    have htake : (p.1.bits.reverse.take i).length ≤ (encPair encNat encNat p).length := by
      calc (p.1.bits.reverse.take i).length ≤ p.1.bits.reverse.length := List.length_take_le' ..
        _ = (encNat p.1).length := by simp [encNat_apply]
        _ ≤ (encPair encNat encNat p).length := by enc_len
    omega
  have hin_le (p : ℕ × ℕ) (i : ℕ) (hi : i < p.1.bits.reverse.length) :
      (encPair (encPair encNat (encPair encNat encNat)) encBool
        ((p.2, (p.1.bits.reverse.take i).foldl (BinaryDiv.divModStep p.2) (0, 0)),
          p.1.bits.reverse[i])).length + 1 ≤ 16 * (encPair encNat encNat p).length + 16 := by
    have hacc := hacc_le p i
    have hp2 : (encNat p.2).length ≤ (encPair encNat encNat p).length := by enc_len
    rw [length_encPair, length_encPair, encBool_apply, List.length_singleton]
    dsimp only
    omega
  have hfold := ComputableInO.foldlWith (encA := encBool) (encL := encBits)
    (encB := encPair encNat encNat) (encP := encNat)
    (par := Prod.snd) (list := fun p : ℕ × ℕ => p.1.bits.reverse)
    (init := fun _ => (0, 0)) (step := BinaryDiv.divModStep)
    (ComputableInO.snd encNat encNat) hlist (ComputableInO.const (0, 0)) hstep
    (R := fun p => (16 * (encPair encNat encNat p).length + 16) ^ 2)
    (Q := fun p => 16 * (encPair encNat encNat p).length + 16)
    (B := fun p => 3 * (encPair encNat encNat p).length + 1)
    (fun p i hi => Nat.pow_le_pow_left (hin_le p i hi) 2)
    (fun p i hi => (Nat.le_succ _).trans (hin_le p i hi))
    (fun p i _ => hacc_le p i)
  refine (hfold.mono 512 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · have hlen_rev : p.1.bits.reverse.length ≤ (encPair encNat encNat p).length := by
      rw [List.length_reverse, ← encNat_apply]; enc_len
    have hp2 : (encNat p.2).length ≤ (encPair encNat encNat p).length := by enc_len
    have hpow : ((encPair encNat encNat p).length + 1) ^ 3 ≤
        ((encPair encNat encNat p).length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hd
    generalize (encPair encNat encNat p).length = L at *
    have hcube : (L + 1) * ((16 * L + 16) ^ 2 + (3 * L + 1) + L + L) ≤ 300 * (L + 1) ^ 3 := by
      nlinarith only []
    have h1 : (p.1.bits.reverse.length + 1) *
        ((16 * L + 16) ^ 2 + (3 * L + 1) + (encNat p.2).length +
          (encBits p.1.bits.reverse).length) ≤
        (L + 1) * ((16 * L + 16) ^ 2 + (3 * L + 1) + L + L) := by
      apply Nat.mul_le_mul (by omega)
      simp only [encBits_apply]
      omega
    nlinarith only [hcube, h1, hpow]
  · have hlen_rev : p.1.bits.reverse.length ≤ (encPair encNat encNat p).length := by
      rw [List.length_reverse, ← encNat_apply]; enc_len
    have hp2 : (encNat p.2).length ≤ (encPair encNat encNat p).length := by enc_len
    simp only [encBits_apply]
    omega
  · rw [BinaryDiv.divMod_eq]

/-- Option constructor `Option.some`. -/
theorem optionSome {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (Option.some : α → Option α) encIn (encOption encIn) d :=
  of_deg_one hd (ComputableInDegree.optionSome (enc₁ := encIn))

/-- Option predicate `Option.isSome`. -/
theorem optionIsSome {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (Option.isSome : Option α → Bool) (encOption encIn) encBool d :=
  of_deg_one hd (ComputableInDegree.isSome encIn)

/-- Option unwrap `Option.getD`. -/
theorem optionGetD (d₀ : α) {d : ℕ} (hd : 1 ≤ d) :
    PolyTimeLinearSpace (fun o : Option α => o.getD d₀) (encOption encIn) encIn d :=
  of_deg_one hd (ComputableInDegree.optionGetD encIn d₀)

/-- Helper: single-pass fold step for binary-indexed list/bit lookup. -/
private def listGetStep {α : Type} (target : ℕ) (acc : ℕ × Option α) (a : α) : ℕ × Option α :=
  (acc.1 + 1, if acc.1 = target then some a else acc.2)

private lemma foldl_listGetStep {α : Type} (target : ℕ) (l : List α) (j : ℕ) (acc : Option α) :
    l.foldl (listGetStep target) (j, acc) =
      (j + l.length, if j ≤ target ∧ target < j + l.length then l[target - j]? else acc) := by
  induction l generalizing j acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, listGetStep, ih]
    refine Prod.ext (by simp; omega) ?_
    by_cases hjt : j = target
    · subst hjt; simp
    · by_cases hlt : j + 1 ≤ target ∧ target < j + 1 + l.length
      · have h2 : j ≤ target ∧ target < j + (a :: l).length := by simp; omega
        have hsub : target - j = (target - (j + 1)) + 1 := by omega
        simp only [hlt, h2, hsub]; rfl
      · have h2 : ¬ (j ≤ target ∧ target < j + (a :: l).length) := by simp; omega
        simp only [hlt, h2, hjt, ↓reduceIte]

private lemma listGetStep_ptls (enc : α ↪ List Bool) :
    PolyTimeLinearSpace
      (fun q : (ℕ × (ℕ × Option α)) × α => listGetStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encPair encNat (encOption enc))) enc)
      (encPair encNat (encOption enc)) 1 := by
  have hq := fst (encIn := encPair encNat (encPair encNat (encOption enc)))
    (encMid := enc) (d := 1) le_rfl
  have ha_el := snd (encIn := encPair encNat (encPair encNat (encOption enc)))
    (encMid := enc) (d := 1) le_rfl
  have ht := hq.fst' le_rfl
  have hacc := hq.snd' le_rfl
  have hj := hacc.fst' le_rfl
  have ho := hacc.snd' le_rfl
  have hnextj := (natSucc le_rfl).comp_same hj
  have heq := (natEq le_rfl).comp_same (hj.prod ht)
  have hsome := (optionSome le_rfl).comp_same ha_el
  refine (hnextj.prod (heq.ite hsome ho)).of_enc_eq fun q => ?_
  simp [listGetStep]

/-- Binary-indexed bit lookup `w.getD i fallback` in quadratic time and linear space. -/
theorem bitsGetD (fallback : Bool) {d : ℕ} (hd : 2 ≤ d) :
    PolyTimeLinearSpace (fun p : List Bool × ℕ => p.1.getD p.2 fallback)
      (encPair encBits encNat) encBool d := by
  have hacc_le (p : List Bool × ℕ) (i : ℕ) :
      (encPair encNat (encOption encBool)
        ((p.1.take i).foldl (listGetStep p.2) (0, none))).length ≤
        2 * (encPair encBits encNat p).length + 8 := by
    rw [foldl_listGetStep]
    have hlen_i : (encNat (0 + (p.1.take i).length)).length ≤
        (encPair encBits encNat p).length := by
      rw [zero_add]
      calc (encNat (p.1.take i).length).length
          ≤ (p.1.take i).length := length_encNat_le_self _
        _ ≤ p.1.length := List.length_take_le' ..
        _ ≤ (encPair encBits encNat p).length := by enc_len
    have hlen_o : (encOption encBool (if 0 ≤ p.2 ∧ p.2 < 0 + (p.1.take i).length then
        (p.1.take i)[p.2 - 0]? else none)).length ≤ 2 := by
      cases (if 0 ≤ p.2 ∧ p.2 < 0 + (p.1.take i).length then (p.1.take i)[p.2 - 0]? else none) <;>
        simp
    rw [length_encPair]
    dsimp only
    omega
  have hin_le (p : List Bool × ℕ) (i : ℕ) (hi : i < p.1.length) :
      (encPair (encPair encNat (encPair encNat (encOption encBool))) encBool
        ((p.2, (p.1.take i).foldl (listGetStep p.2) (0, none)), p.1[i])).length + 1 ≤
        16 * (encPair encBits encNat p).length + 24 := by
    have hacc := hacc_le p i
    have hp2 : (encNat p.2).length ≤ (encPair encBits encNat p).length := by enc_len
    rw [length_encPair, length_encPair, encBool_apply, List.length_singleton]
    dsimp only
    omega
  have hfold := ComputableInO.foldlWith (encA := encBool) (encL := encBits)
    (encB := encPair encNat (encOption encBool)) (encP := encNat)
    (par := Prod.snd) (list := Prod.fst) (init := fun _ => (0, none))
    (step := listGetStep)
    (ComputableInO.snd encBits encNat) (ComputableInO.fst encBits encNat)
    (ComputableInO.const (0, none)) (listGetStep_ptls encBool)
    (R := fun p => 16 * (encPair encBits encNat p).length + 24)
    (Q := fun p => 16 * (encPair encBits encNat p).length + 24)
    (B := fun p => 2 * (encPair encBits encNat p).length + 8)
    (fun p i hi => by simpa only [pow_one] using hin_le p i hi)
    (fun p i hi => (Nat.le_succ _).trans (hin_le p i hi))
    (fun p i _ => hacc_le p i)
  have hget := (ComputableInDegree.optionGetD encBool fallback).inO_one.comp_linear hfold.snd'
  refine (hget.mono 64 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · have hp1 : p.1.length ≤ (encPair encBits encNat p).length := by enc_len
    have hp2 : (encNat p.2).length ≤ (encPair encBits encNat p).length := by enc_len
    have hpow : ((encPair encBits encNat p).length + 1) ^ 2 ≤
        ((encPair encBits encNat p).length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hd
    simp only [encBits_apply]
    generalize (encPair encBits encNat p).length = L at *
    have hmul : (p.1.length + 1) * (16 * L + 24 + (2 * L + 8) + (encNat p.2).length + p.1.length) ≤
        (L + 1) * (20 * L + 32) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hmul, hpow]
  · have hp1 : p.1.length ≤ (encPair encBits encNat p).length := by enc_len
    have hp2 : (encNat p.2).length ≤ (encPair encBits encNat p).length := by enc_len
    simp only [encBits_apply]
    omega
  · simp only [Function.comp_apply, foldl_listGetStep, zero_add, Nat.zero_le, true_and,
      Nat.sub_zero, List.getD_eq_getElem?_getD]
    by_cases h : p.2 < p.1.length <;> simp [h]

/-- Binary-indexed list lookup `l.getD i d₀` in quadratic time and linear space. -/
theorem listGetD (enc : α ↪ List Bool) (d₀ : α) {d : ℕ} (hd : 2 ≤ d) :
    PolyTimeLinearSpace (fun p : List α × ℕ => p.1.getD p.2 d₀)
      (encPair (encList enc) encNat) enc d := by
  have hacc_le (p : List α × ℕ) (i : ℕ) :
      (encPair encNat (encOption enc)
        ((p.1.take i).foldl (listGetStep p.2) (0, none))).length ≤
        4 * (encPair (encList enc) encNat p).length + 8 := by
    rw [foldl_listGetStep]
    have hlen_l := length_le_length_encList enc p.1
    have hlen_i : (encNat (0 + (p.1.take i).length)).length ≤
        (encPair (encList enc) encNat p).length := by
      rw [zero_add]
      calc (encNat (p.1.take i).length).length
          ≤ (p.1.take i).length := length_encNat_le_self _
        _ ≤ p.1.length := List.length_take_le' ..
        _ ≤ (encList enc p.1).length := hlen_l
        _ ≤ (encPair (encList enc) encNat p).length := by enc_len
    have hlen_o : (encOption enc (if 0 ≤ p.2 ∧ p.2 < 0 + (p.1.take i).length then
        (p.1.take i)[p.2 - 0]? else none)).length ≤
        (encPair (encList enc) encNat p).length + 1 := by
      split_ifs with hcond
      · cases hget : (p.1.take i)[p.2 - 0]? with
        | none => simp
        | some x =>
          have hmem : x ∈ p.1 := List.mem_of_mem_take (List.mem_of_getElem? hget)
          have hx := length_le_encList_of_mem enc hmem
          simp only [encOption_some, List.length_cons]
          enc_len
      · simp
    rw [length_encPair]
    dsimp only
    omega
  have hin_le (p : List α × ℕ) (i : ℕ) (hi : i < p.1.length) :
      (encPair (encPair encNat (encPair encNat (encOption enc))) enc
        ((p.2, (p.1.take i).foldl (listGetStep p.2) (0, none)), p.1[i])).length + 1 ≤
        16 * (encPair (encList enc) encNat p).length + 24 := by
    have hacc := hacc_le p i
    have hp2 : (encNat p.2).length ≤ (encPair (encList enc) encNat p).length := by enc_len
    have hel : (enc p.1[i]).length ≤ (encPair (encList enc) encNat p).length := by
      have := length_le_encList_of_mem enc (List.getElem_mem hi); enc_len
    rw [length_encPair, length_encPair]
    dsimp only
    omega
  have hfold := ComputableInO.foldlWith (encA := enc) (encL := encList enc)
    (encB := encPair encNat (encOption enc)) (encP := encNat)
    (par := Prod.snd) (list := Prod.fst) (init := fun _ => (0, none))
    (step := listGetStep)
    (ComputableInO.snd (encList enc) encNat) (ComputableInO.fst (encList enc) encNat)
    (ComputableInO.const (0, none)) (listGetStep_ptls enc)
    (R := fun p => 16 * (encPair (encList enc) encNat p).length + 24)
    (Q := fun p => 16 * (encPair (encList enc) encNat p).length + 24)
    (B := fun p => 4 * (encPair (encList enc) encNat p).length + 8)
    (fun p i hi => by simpa only [pow_one] using hin_le p i hi)
    (fun p i hi => (Nat.le_succ _).trans (hin_le p i hi))
    (fun p i _ => hacc_le p i)
  have hget := (ComputableInDegree.optionGetD enc d₀).inO_one.comp_linear hfold.snd'
  refine (hget.mono 64 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · have hp1 : p.1.length ≤ (encPair (encList enc) encNat p).length :=
      (length_le_length_encList enc p.1).trans (by enc_len)
    have hl1 : (encList enc p.1).length ≤ (encPair (encList enc) encNat p).length := by enc_len
    have hp2 : (encNat p.2).length ≤ (encPair (encList enc) encNat p).length := by enc_len
    have hpow : ((encPair (encList enc) encNat p).length + 1) ^ 2 ≤
        ((encPair (encList enc) encNat p).length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hd
    generalize (encPair (encList enc) encNat p).length = L at *
    have hmul : (p.1.length + 1) * (16 * L + 24 + (4 * L + 8) + (encNat p.2).length +
        (encList enc p.1).length) ≤ (L + 1) * (22 * L + 32) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hmul, hpow]
  · have hl1 : (encList enc p.1).length ≤ (encPair (encList enc) encNat p).length := by enc_len
    have hp2 : (encNat p.2).length ≤ (encPair (encList enc) encNat p).length := by enc_len
    omega
  · simp only [Function.comp_apply, foldl_listGetStep, zero_add, Nat.zero_le, true_and,
      Nat.sub_zero, List.getD_eq_getElem?_getD]
    by_cases h : p.2 < p.1.length <;> simp [h]

end PolyTimeLinearSpace

end CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity
