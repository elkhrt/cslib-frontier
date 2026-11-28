module

public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ShortDesc
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimePolylog
import CslibFrontier.Computability.Complexity.Classes.Padding.Language
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.Classes.Time.Polynomial
import CslibFrontier.Computability.Complexity.Classes.Time.SampleVerify
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Bounded Complexity Classes (`RTIME`, `NTIME(t, p)`, `AMTIME`) and Universal Verifier

Formalizes one-sided randomized time, bounded-certificate nondeterministic time, and
Arthur–Merlin complexity classes together with their structural relationships:

* `RTIME`: one-sided error randomized time `O(t n)` (built on `SolvesWithErrorInTimeO`
  at `ErrorModel.oneSidedRP (1 / 3)`), with native `MultiTapePTM` compilation and `RP` bridge.
* `NTIMEWithCert`: nondeterministic time `O(t n)` with certificates of size `O(p n)`.
* `AMTIME` and `AMTIMEPerfectSoundness`: Arthur–Merlin protocols with Arthur time `O(t n)` and
  Merlin proofs of length `O(p n)`.
* `prop_amtime_upper_bounds`: perfect-soundness `AMTIME(t, p) ⊆ RTIME(t * 2 ^ O(p))` with exact
  linear dependence on `t` via counted binary-counter bitstring enumeration.
* `NP_subset_RP_of_NTIME_linear_subset_RTIME_poly`: padding transfer from `NTIME(n) ⊆ RTIME(poly)`.
* `LexLang` and `prop_lex`: the lexicographic certificate prefix language `Lex(V) ∈ NTIME(t, p)`.
-/

public section

namespace CslibFrontier

open Cslib Cslib.Complexity Cslib.Complexity.PromiseProblem
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Finset

/-! ### 1. One-sided error randomized time (`RTIME`) -/

section RTIME

variable {α : Type} {enc : α ↪ List Bool}

/-- The one-sided error model with false-negative bound `1 / 3` and zero false positives, matching
acceptance probability at least `2 / 3` on yes-instances and `0` on no-instances. -/
@[expose] noncomputable def rtimeErrorModel : ErrorModel :=
  ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num)

/-- **One-sided error randomized time `RTIME(t(n))`.** Languages solved in time `O(t |enc a|)` with
acceptance probability at least `2 / 3` on yes-instances and `0` on no-instances. -/
@[expose] def RTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {L | SolvesWithErrorInTimeO (ofSet L) enc rtimeErrorModel fun a => (t (enc a).length : ℝ)}

/-- `RTIME` with threshold `2 / 3` coincides with `ErrorModel.rp` (threshold `1 / 2`) by
rate-preserving one-sided amplification. -/
theorem mem_RTIME_iff_rp {L : Set α} {t : ℕ → ℕ} :
    L ∈ RTIME enc t ↔
      SolvesWithErrorInTimeO (ofSet L) enc ErrorModel.rp fun a => (t (enc a).length : ℝ) := by
  change SolvesWithErrorInTimeO (ofSet L) enc rtimeErrorModel _ ↔ _
  simpa only [rtimeErrorModel, ErrorModel.rp] using
    solvesWithErrorInTimeO_oneSidedRP_iff (Q := ofSet L) (enc := enc)
      (T := fun a => (t (enc a).length : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every language in `RTIME enc t` is decided by a halting fair-coin multi-tape machine within
clock `O(t |enc a|)` accepting members with probability at least `2 / 3` and nonmembers with
probability `0`. -/
theorem exists_ptm_of_mem_RTIME {L : Set α} {t : ℕ → ℕ} (h : L ∈ RTIME enc t) :
    ∃ (c : ℕ) (clock : α → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapePTM k Bool State),
      (∀ a, clock a ≤ c * t (enc a).length + c) ∧
      (∀ a, ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (clock a) (machine.initialConfig (enc a)))).support,
          final.tapes.state = none) ∧
      (∀ a ∈ L, (2 / 3 : ℝ) ≤
        ((ProbComp.eval (machine.runClosed (clock a) (enc a))) [true]).toReal) ∧
      (∀ a ∉ L, ((ProbComp.eval (machine.runClosed (clock a) (enc a))) [true]).toReal = 0) := by
  obtain ⟨c, clock, k, State, hfin, machine, hclk, hhalt, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun _ => Nat.cast_nonneg _) h
  refine ⟨c, clock, k, State, hfin, machine, fun a => ?_, hhalt, fun a ha => ?_, fun a ha => ?_⟩
  · exact_mod_cast hclk a
  · have h1 := (hyes a ha).1
    simp only [rtimeErrorModel, ErrorModel.oneSidedRP] at h1
    linarith
  · have h0 := hno a ha
    simp only [rtimeErrorModel, ErrorModel.oneSidedRP] at h0
    exact le_antisymm h0 ENNReal.toReal_nonneg

/-- `RTIME` absorbs multiplicative and additive constants. -/
theorem RTIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : RTIME enc t₁ ⊆ RTIME enc t₂ := fun _ hL =>
  hL.mono C (fun a => by exact_mod_cast h (enc a).length) fun _ => Nat.cast_nonneg _

/-- `RTIME` is monotone in the time bound. -/
theorem RTIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) : RTIME enc t₁ ⊆ RTIME enc t₂ :=
  RTIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `RP` is the union of `RTIME ((n + 1) ^ d)` over all polynomial degrees `d`. -/
theorem mem_RP_iff_exists_mem_RTIME {L : Set α} :
    L ∈ RP enc ↔ ∃ d : ℕ, L ∈ RTIME enc fun n => (n + 1) ^ d := by
  rw [← ofSet_mem_PromiseRP, mem_PromiseRP_iff_exists_solvesWithErrorInTimeO]
  refine exists_congr fun d => ?_
  rw [mem_RTIME_iff_rp]
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Every `RTIME` solver implies a two-sided `ErrorModel.bounded` solver within the same time. -/
theorem RTIME.solvesWithError_bounded {L : Set α} {t : ℕ → ℕ} (h : L ∈ RTIME enc t) :
    SolvesWithErrorInTimeO (ofSet L) enc ErrorModel.bounded fun a => (t (enc a).length : ℝ) :=
  h.oneSidedRP_to_twoSided (fun _ => Nat.cast_nonneg _) (by norm_num) (by norm_num)

/-- Pullback of `RTIME` along a `ComputableInO` many-one reduction. -/
theorem mem_RTIME_of_computableInO_reduction {β : Type} {enc₂ : β ↪ List Bool}
    {A : Set α} {B : Set β} {t₁ t₂ : ℕ → ℕ} {red : α → β} {Tr Sr : α → ℕ} {C : ℕ}
    (hred : ComputableInO red enc enc₂ Tr Sr)
    (hiff : ∀ a, a ∈ A ↔ red a ∈ B)
    (htime : ∀ a, (enc a).length + Tr a + t₂ (enc₂ (red a)).length ≤ C * t₁ (enc a).length + C)
    (hB : B ∈ RTIME enc₂ t₂) :
    A ∈ RTIME enc t₁ := by
  obtain ⟨rB, VB, TrB, SrB, TvB, SvB, cB, hrB, hVB, htimeB, hyesB, hnoB⟩ := hB
  obtain ⟨crB, hlen_rB⟩ := hrB.length_le_time
  let rA : α → ℕ := fun a => rB (red a)
  let VA : α × List Bool → Bool := fun p => VB (red p.1, p.2)
  have hrA : ComputableInO rA enc encUnary _ _ := hrB.comp hred
  have hVA : ComputableInO VA (encPair enc encBits) encBool _ _ :=
    hVB.comp ((hred.comp (ComputableInO.fst enc encBits)).prod (ComputableInO.snd enc encBits))
  refine ⟨rA, VA, _, _, _, _, 20 * (crB + 1) * (cB + 1) * (C + 1), hrA, hVA,
    fun a ρ hρ => ?_, fun a ha => hyesB (red a) ((hiff a).mp ha),
    fun a ha => hnoB (red a) (mt (hiff a).mpr ha)⟩
  have hB_nat : (enc₂ (red a)).length + TrB (red a) + TvB (red a, ρ) ≤
      cB * t₂ (enc₂ (red a)).length + cB := by
    have h1 := htimeB (red a) ρ hρ
    dsimp only at h1
    exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  have hr_len : rB (red a) ≤ crB * (TrB (red a) + 1) := by
    have h1 := hlen_rB (red a)
    simpa only [encUnary_apply, List.length_replicate] using h1
  have hpair_len : (encPair enc encBits (a, ρ)).length = 2 * (enc a).length + 1 + rB (red a) := by
    simp only [length_encPair, encBits_apply, hρ, rA]
  have hred_t := htime a
  have hstep1 : rB (red a) ≤ crB * (cB * t₂ (enc₂ (red a)).length + cB + 1) :=
    hr_len.trans (Nat.mul_le_mul_left crB (by omega))
  have hstep2 : (enc a).length + (Tr a + TrB (red a)) +
      (((encPair enc encBits (a, ρ)).length + Tr a + (encPair enc encBits (a, ρ)).length) +
        TvB (red a, ρ)) ≤
      5 * (enc a).length + 2 * Tr a + 2 * rB (red a) + TrB (red a) + TvB (red a, ρ) + 2 := by
    rw [hpair_len]; omega
  have hstep3 : 5 * (enc a).length + 2 * Tr a + 2 * rB (red a) + TrB (red a) + TvB (red a, ρ) + 2 ≤
      (2 * crB + 1) * (cB * t₂ (enc₂ (red a)).length + cB + 1) +
        5 * ((enc a).length + Tr a) + 2 := by
    have hmul : 2 * rB (red a) ≤ 2 * crB * (cB * t₂ (enc₂ (red a)).length + cB + 1) := by
      have := Nat.mul_le_mul_left 2 hstep1
      rwa [← Nat.mul_assoc] at this
    have : (2 * crB + 1) * (cB * t₂ (enc₂ (red a)).length + cB + 1) =
        2 * crB * (cB * t₂ (enc₂ (red a)).length + cB + 1) +
          (cB * t₂ (enc₂ (red a)).length + cB + 1) := by ring
    omega
  have hstep4 : (2 * crB + 1) * (cB * t₂ (enc₂ (red a)).length + cB + 1) +
      5 * ((enc a).length + Tr a) + 2 ≤
      20 * (crB + 1) * (cB + 1) * (C + 1) * t₁ (enc a).length +
        20 * (crB + 1) * (cB + 1) * (C + 1) := by
    have ht2_le : t₂ (enc₂ (red a)).length ≤ C * t₁ (enc a).length + C := by omega
    have hmul1 : cB * t₂ (enc₂ (red a)).length + cB + 1 ≤
        (cB + 1) * (C + 1) * (t₁ (enc a).length + 1) := by
      have h1 : cB * t₂ (enc₂ (red a)).length ≤ cB * (C * t₁ (enc a).length + C) :=
        Nat.mul_le_mul_left cB ht2_le
      have h2 : cB * (C * t₁ (enc a).length + C) + cB + 1 ≤
          (cB + 1) * (C + 1) * (t₁ (enc a).length + 1) := by
        have : (cB + 1) * (C + 1) * (t₁ (enc a).length + 1) =
            cB * (C * t₁ (enc a).length + C) + cB * t₁ (enc a).length + cB +
              C * t₁ (enc a).length + C + t₁ (enc a).length + 1 := by ring
        omega
      omega
    have hmul2 : (2 * crB + 1) * (cB * t₂ (enc₂ (red a)).length + cB + 1) ≤
        2 * (crB + 1) * ((cB + 1) * (C + 1) * (t₁ (enc a).length + 1)) :=
      Nat.mul_le_mul (by omega) hmul1
    have hmul3 : 5 * ((enc a).length + Tr a) + 2 ≤
        7 * ((crB + 1) * (cB + 1) * (C + 1) * (t₁ (enc a).length + 1)) := by
      have h1 : 1 ≤ (crB + 1) * (cB + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have h2 : (enc a).length + Tr a + 1 ≤ (C + 1) * (t₁ (enc a).length + 1) := by
        have : (C + 1) * (t₁ (enc a).length + 1) =
            C * t₁ (enc a).length + C + t₁ (enc a).length + 1 := by ring
        omega
      have h3 : (C + 1) * (t₁ (enc a).length + 1) ≤
          (crB + 1) * (cB + 1) * (C + 1) * (t₁ (enc a).length + 1) := by
        have := Nat.mul_le_mul_right ((C + 1) * (t₁ (enc a).length + 1)) h1
        simpa [Nat.mul_assoc] using this
      omega
    have hring1 : 2 * (crB + 1) * ((cB + 1) * (C + 1) * (t₁ (enc a).length + 1)) +
        7 * ((crB + 1) * (cB + 1) * (C + 1) * (t₁ (enc a).length + 1)) =
        9 * ((crB + 1) * (cB + 1) * (C + 1) * (t₁ (enc a).length + 1)) := by ring
    have hring2 : 20 * (crB + 1) * (cB + 1) * (C + 1) * t₁ (enc a).length +
        20 * (crB + 1) * (cB + 1) * (C + 1) =
        20 * ((crB + 1) * (cB + 1) * (C + 1) * (t₁ (enc a).length + 1)) := by ring
    omega
  have hnat : (enc a).length + (Tr a + TrB (red a)) +
      (((encPair enc encBits (a, ρ)).length + Tr a + (encPair enc encBits (a, ρ)).length) +
        TvB (red a, ρ)) ≤
      20 * (crB + 1) * (cB + 1) * (C + 1) * t₁ (enc a).length +
        20 * (crB + 1) * (cB + 1) * (C + 1) :=
    hstep2.trans (hstep3.trans hstep4)
  have hreal : (((enc a).length + (Tr a + TrB (red a)) +
      (((encPair enc encBits (a, ρ)).length + Tr a + (encPair enc encBits (a, ρ)).length) +
        TvB (red a, ρ)) : ℕ) : ℝ) ≤
      ((20 * (crB + 1) * (cB + 1) * (C + 1) * t₁ (enc a).length +
        20 * (crB + 1) * (cB + 1) * (C + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_mul] using hreal

end RTIME

/-! ### 2. Nondeterministic time with bounded certificate size (`NTIME(t, p)`) -/

section NTIMEWithCert

variable {α : Type} {enc : α ↪ List Bool}

/-- `V` is a time-`O(t(n))` deterministic verifier for `L` with certificate length `ℓ(n) ≤ O(p(n))`
computable in unary within `O(t(n))`. -/
@[expose] def IsBoundedCertVerifier (enc : α ↪ List Bool) (t p ℓ : ℕ → ℕ)
    (V : α × List Bool → Bool) (L : Set α) : Prop :=
  ∃ (Tℓ Sℓ : α → ℕ) (Tv Sv : α × List Bool → ℕ) (ct cp : ℕ),
    ComputableInO (fun a => ℓ (enc a).length) enc encUnary Tℓ Sℓ ∧
    ComputableInO V (encPair enc encBits) encBool Tv Sv ∧
    (∀ n, ℓ n ≤ cp * p n + cp) ∧
    (∀ a w, w.length = ℓ (enc a).length →
      (enc a).length + Tℓ a + Tv (a, w) ≤ ct * t (enc a).length + ct) ∧
    ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = ℓ (enc a).length ∧ V (a, w) = true

/-- **Nondeterministic time with bounded certificate size `NTIME(t(n), p(n))`.** -/
@[expose] def NTIMEWithCert (enc : α ↪ List Bool) (t p : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ (ℓ : ℕ → ℕ) (V : α × List Bool → Bool), IsBoundedCertVerifier enc t p ℓ V L}

/-- `NTIME(t, p)` is contained in `NTIME(t)`. -/
theorem NTIMEWithCert_subset_NTIME {t p : ℕ → ℕ} : NTIMEWithCert enc t p ⊆ NTIME enc t := by
  rintro L ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ, hV, -, ht, hL⟩
  have hset : L = {a | ∃ w : List Bool, w.length = ℓ (enc a).length ∧ V (a, w) = true} :=
    Set.ext hL
  rw [hset]
  exact setOf_exists_mem_NTIME hℓ hV ht

/-- `NTIME(t, p)` is monotone in both time and certificate bounds up to affine constants. -/
theorem NTIMEWithCert_mono_of_le_mul_add {t₁ t₂ p₁ p₂ : ℕ → ℕ} {Ct Cp : ℕ}
    (ht : ∀ n, t₁ n ≤ Ct * t₂ n + Ct) (hp : ∀ n, p₁ n ≤ Cp * p₂ n + Cp) :
    NTIMEWithCert enc t₁ p₁ ⊆ NTIMEWithCert enc t₂ p₂ := by
  rintro L ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ, hV, hlen, htime, hL⟩
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, ct * Ct + ct, cp * Cp + cp, hℓ, hV, fun n => ?_,
    fun a w hw => ?_, hL⟩
  · have h1 := hlen n
    have h2 := hp n
    nlinarith
  · have h1 := htime a w hw
    have h2 := ht (enc a).length
    nlinarith

/-- For a time-constructible bound `t(n) ≥ n`, every language in `NTIME(t)` lies in
`NTIME(t, t)`. -/
theorem NTIME_subset_NTIMEWithCert {t : ℕ → ℕ} (ht : TimeConstructible t) (hn : ∀ n, n ≤ t n) :
    NTIME enc t ⊆ NTIMEWithCert enc t t := by
  rintro L hL
  obtain ⟨V, c, hV, hVc⟩ := exists_verifier_of_mem_NTIME hL
  let ℓ : ℕ → ℕ := fun n => c * t n + c
  have hlen_enc : ComputableInO (fun a : α => enc a) enc encBits
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    ComputableInO.of_eq fun _ => rfl
  have ht_bin : ComputableInO (fun a : α => t (enc a).length) enc encNat
      (fun a => (enc a).length + t (enc a).length) (fun a => (enc a).length + t (enc a).length) :=
    ht.computableInO.comp hlen_enc
  have ht_un : ComputableInO (fun a : α => t (enc a).length) enc encUnary
      (fun a => ((enc a).length + t (enc a).length) + t (enc a).length)
      (fun a => ((enc a).length + t (enc a).length) + t (enc a).length) :=
    ComputableInO.natToUnary.comp ht_bin
  have hmul : ∀ k : ℕ, ∃ Tk Sk : α → ℕ,
      ComputableInO (fun a : α => k * t (enc a).length) enc encUnary Tk Sk ∧
        ∀ a, Tk a ≤ (k + 1) * ((enc a).length + 2 * t (enc a).length) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun a => (enc a).length, fun _ => 0, ?_, fun a => ?_⟩
      · simpa only [Nat.zero_mul] using
          ComputableInO.constZero (encIn := enc) (encMid := encUnary) 0
      · dsimp only; omega
    | succ k ih =>
      obtain ⟨Tk, Sk, hTk, hTk_le⟩ := ih
      have happ := hTk.append ht_un (encOut := encUnary)
        (g := fun a => (k + 1) * t (enc a).length) fun a => by
          simp only [encUnary_apply, Nat.succ_mul, List.replicate_add]
      refine ⟨_, _, happ, fun a => ?_⟩
      have := hTk_le a
      rw [Nat.succ_mul]
      omega
  obtain ⟨Tmul, Smul, hTmul, hTmul_le⟩ := hmul c
  have hℓ : ComputableInO (fun a : α => ℓ (enc a).length) enc encUnary
      (fun a => Tmul a + (enc a).length) (fun a => Smul a + (enc a).length) :=
    hTmul.append (ComputableInO.const (encIn := enc) (encMid := encUnary) c) fun a => by
      simp only [ℓ, encUnary_apply, List.replicate_add]
  refine ⟨ℓ, V, _, _, _, _, 4 * c + 12, c, hℓ, hV, fun n => le_rfl, fun a w hw => ?_,
    fun a => hVc a (ℓ (enc a).length) le_rfl⟩
  have h1 := hTmul_le a
  have h2 := hn (enc a).length
  simp only [length_encPair, encBits_apply, hw, ℓ] at *
  nlinarith

/-- Any `NTIMEWithCert` language with polynomial time bound lies in `NP`. -/
theorem NTIMEWithCert_poly_subset_NP {t p : ℕ → ℕ} {d : ℕ}
    (ht : ∀ n, t n ≤ d * (n + 1) ^ d + d) :
    NTIMEWithCert enc t p ⊆ NP enc := fun _ hL => by
  rw [mem_NP_iff_exists_mem_NTIME]
  refine ⟨d, ?_⟩
  rw [← NTIME_succ_pow_eq]
  exact NTIME_mono_of_le_mul_add (C := d) ht (NTIMEWithCert_subset_NTIME hL)

end NTIMEWithCert

/-! ### 3. Arthur–Merlin time with bounded proof size (`AMTIME`) -/

section AMTIME

variable {α : Type} {enc : α ↪ List Bool}

/-- Arthur–Merlin verifier `V((a, ρ), y)` with Arthur time `O(t(n))`, coin length `r(a)`, and
Merlin proof length `q(a) ≤ O(p(n))`. When `perfectSoundness = true`, nonmembers are rejected for
every random string `ρ` and every proof `y`. -/
@[expose] def IsAMVerifier (enc : α ↪ List Bool) (t p : ℕ → ℕ)
    (r q : α → ℕ) (V : (α × List Bool) × List Bool → Bool) (perfectSoundness : Bool)
    (L : Set α) : Prop :=
  ∃ (Tr Sr Tq Sq : α → ℕ) (Tv Sv : (α × List Bool) × List Bool → ℕ) (ct cp : ℕ),
    ComputableInO r enc encUnary Tr Sr ∧
    ComputableInO q enc encUnary Tq Sq ∧
    ComputableInO V (encPair (encPair enc encBits) encBits) encBool Tv Sv ∧
    (∀ a, q a ≤ cp * p (enc a).length + cp) ∧
    (∀ a ρ y, ρ.length = r a → y.length = q a →
      (enc a).length + Tr a + Tq a + Tv ((a, ρ), y) ≤ ct * t (enc a).length + ct) ∧
    (∀ a ∈ L, 2 * 2 ^ r a ≤
      3 * (Finset.univ.filter fun ρ : Fin (r a) → Bool =>
        ∃ y : Fin (q a) → Bool, V ((a, List.ofFn ρ), List.ofFn y) = true).card) ∧
    (∀ a ∉ L,
      if perfectSoundness then
        ∀ (ρ : Fin (r a) → Bool) (y : Fin (q a) → Bool), V ((a, List.ofFn ρ), List.ofFn y) = false
      else
        2 * 2 ^ r a ≤
          3 * (Finset.univ.filter fun ρ : Fin (r a) → Bool =>
            ∀ y : Fin (q a) → Bool, V ((a, List.ofFn ρ), List.ofFn y) = false).card)

/-- **Arthur–Merlin time `AMTIME(t(n), p(n))`.** -/
@[expose] def AMTIME (enc : α ↪ List Bool) (t p : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ r q V, IsAMVerifier enc t p r q V false L}

/-- **Arthur–Merlin time `AMTIME(t(n), p(n))` with perfect soundness.** -/
@[expose] def AMTIMEPerfectSoundness (enc : α ↪ List Bool) (t p : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ r q V, IsAMVerifier enc t p r q V true L}

/-- Refinement of `AMTIMEPerfectSoundness` exposing the explicit affine proof-length constant `cp`
so that `prop_amtime_upper_bounds_at` yields a uniform exponent `2 * cp + 1`. -/
@[expose] def AMTIMEPerfectSoundnessAt (enc : α ↪ List Bool) (t p : ℕ → ℕ) (cp : ℕ) :
    Set (Set α) :=
  {L | ∃ (r q : α → ℕ) (V : (α × List Bool) × List Bool → Bool)
      (Tr Sr Tq Sq : α → ℕ) (Tv Sv : (α × List Bool) × List Bool → ℕ) (ct : ℕ),
      ComputableInO r enc encUnary Tr Sr ∧
      ComputableInO q enc encUnary Tq Sq ∧
      ComputableInO V (encPair (encPair enc encBits) encBits) encBool Tv Sv ∧
      (∀ a, q a ≤ cp * p (enc a).length + cp) ∧
      (∀ a ρ y, ρ.length = r a → y.length = q a →
        (enc a).length + Tr a + Tq a + Tv ((a, ρ), y) ≤ ct * t (enc a).length + ct) ∧
      (∀ a ∈ L, 2 * 2 ^ r a ≤
        3 * (Finset.univ.filter fun ρ : Fin (r a) → Bool =>
          ∃ y : Fin (q a) → Bool, V ((a, List.ofFn ρ), List.ofFn y) = true).card) ∧
      (∀ a ∉ L,
        ∀ (ρ : Fin (r a) → Bool) (y : Fin (q a) → Bool),
          V ((a, List.ofFn ρ), List.ofFn y) = false)}

/-- Every `AMTIMEPerfectSoundnessAt` language lies in `AMTIMEPerfectSoundness`. -/
theorem AMTIMEPerfectSoundnessAt_subset {t p : ℕ → ℕ} {cp : ℕ} :
    AMTIMEPerfectSoundnessAt enc t p cp ⊆ AMTIMEPerfectSoundness enc t p := by
  rintro L ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, hr, hq, hV, hqp, htime, hcomp, hsound⟩
  exact ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, cp, hr, hq, hV, hqp, htime, hcomp,
    fun a ha => by simpa only [↓reduceIte] using hsound a ha⟩

/-- Every perfect-soundness `AMTIME(t, p)` language lies in `AMTIME(t, p)`. -/
theorem AMTIMEPerfectSoundness_subset_AMTIME {t p : ℕ → ℕ} :
    AMTIMEPerfectSoundness enc t p ⊆ AMTIME enc t p := by
  rintro L ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, cp, hr, hq, hV, hqp, ht, hcomp, hsound⟩
  refine ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, cp, hr, hq, hV, hqp, ht, hcomp, fun a ha => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hps : ∀ (ρ : Fin (r a) → Bool) (y : Fin (q a) → Bool),
      V ((a, List.ofFn ρ), List.ofFn y) = false := by
    simpa only [↓reduceIte] using hsound a ha
  rw [Finset.filter_true_of_mem fun ρ _ => hps ρ, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  omega

/-- Monotonicity of `AMTIMEPerfectSoundness` in time and proof length up to affine constants. -/
theorem AMTIMEPerfectSoundness_mono_of_le_mul_add {t₁ t₂ p₁ p₂ : ℕ → ℕ} {Ct Cp : ℕ}
    (ht : ∀ n, t₁ n ≤ Ct * t₂ n + Ct) (hp : ∀ n, p₁ n ≤ Cp * p₂ n + Cp) :
    AMTIMEPerfectSoundness enc t₁ p₁ ⊆ AMTIMEPerfectSoundness enc t₂ p₂ := by
  rintro L ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, cp, hr, hq, hV, hqp, htime, hcomp, hsound⟩
  refine ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct * Ct + ct, cp * Cp + cp, hr, hq, hV,
    fun a => by have := hqp a; have := hp (enc a).length; nlinarith,
    fun a ρ y hρ hy => by have := htime a ρ y hρ hy; have := ht (enc a).length; nlinarith,
    hcomp, hsound⟩

/-! #### Linear-overhead existential search over fixed-width bitstrings -/

/-- Little-endian binary increment on a fixed-width bit list. -/
private def incBitsAux : Bool → List Bool → List Bool
  | _, [] => []
  | c, b :: bs => (b ^^ c) :: incBitsAux (b && c) bs

/-- Little-endian binary increment preserving bit length. -/
private def incBits (w : List Bool) : List Bool := incBitsAux true w

private theorem length_incBitsAux (c : Bool) (w : List Bool) :
    (incBitsAux c w).length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [incBitsAux, List.length_cons, ih]

private theorem length_incBits (w : List Bool) : (incBits w).length = w.length :=
  length_incBitsAux true w

/-- Value of a little-endian bit list as a natural number below `2 ^ w.length`. -/
private def lsbVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * lsbVal bs

private theorem lsbVal_lt (w : List Bool) : lsbVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [lsbVal]
  | cons b bs ih =>
    simp only [lsbVal, List.length_cons, pow_succ']
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem lsbVal_replicate_false (q : ℕ) : lsbVal (List.replicate q false) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [List.replicate_succ, lsbVal, Bool.toNat_false, ih, mul_zero, add_zero]

private theorem lsbVal_incBits (w : List Bool) :
    lsbVal (incBits w) = (lsbVal w + 1) % 2 ^ w.length := by
  suffices ∀ (c : Bool) (w : List Bool),
      lsbVal (incBitsAux c w) = (lsbVal w + c.toNat) % 2 ^ w.length from this true w
  intro c w
  induction w generalizing c with
  | nil =>
    cases c <;> simp [incBitsAux, lsbVal]
  | cons b bs ih =>
    simp only [incBitsAux, lsbVal, List.length_cons, pow_succ']
    rw [ih]
    cases b <;> cases c <;> simp only [Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true,
      Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, zero_add, add_zero]
    · rw [Nat.mod_eq_of_lt (lsbVal_lt bs), Nat.mod_eq_of_lt (by have := lsbVal_lt bs; omega)]
    · rw [Nat.mod_eq_of_lt (lsbVal_lt bs), Nat.mod_eq_of_lt (by have := lsbVal_lt bs; omega)]
      omega
    · rw [Nat.mod_eq_of_lt (lsbVal_lt bs), Nat.mod_eq_of_lt (by have := lsbVal_lt bs; omega)]
    · have hdiv : (1 + 2 * lsbVal bs + 1) = 2 * (lsbVal bs + 1) := by omega
      rw [hdiv, Nat.mul_mod_mul_left]

private theorem eq_of_length_eq_of_lsbVal_eq {u v : List Bool}
    (hlen : u.length = v.length) (hval : lsbVal u = lsbVal v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [lsbVal] at hval
      have hab : a = b := by
        cases a <;> cases b
        · rfl
        · simp only [Bool.toNat_false, Bool.toNat_true] at hval; omega
        · simp only [Bool.toNat_false, Bool.toNat_true] at hval; omega
        · rfl
      subst hab
      exact congrArg (a :: ·) (ih hlen (by omega))

private theorem length_iterate_incBits (q k : ℕ) :
    (incBits^[k] (List.replicate q false)).length = q := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', length_incBits, ih]

private theorem lsbVal_iterate_incBits (q k : ℕ) (hk : k < 2 ^ q) :
    lsbVal (incBits^[k] (List.replicate q false)) = k := by
  induction k with
  | zero => simp [lsbVal_replicate_false]
  | succ k ih =>
    rw [Function.iterate_succ_apply', lsbVal_incBits, length_iterate_incBits, ih (by omega),
      Nat.mod_eq_of_lt hk]

private theorem exists_iterate_incBits_eq {q : ℕ} {w : List Bool} (hw : w.length = q) :
    ∃ k < 2 ^ q, incBits^[k] (List.replicate q false) = w := by
  refine ⟨lsbVal w, hw ▸ lsbVal_lt w, eq_of_length_eq_of_lsbVal_eq ?_ ?_⟩
  · rw [length_iterate_incBits, hw]
  · exact lsbVal_iterate_incBits q (lsbVal w) (hw ▸ lsbVal_lt w)

/-- Finite-state transducer computing `incBits` in linear time and zero workspace. -/
private def incBitsT : Transducer Bool Bool where
  q₀ := true
  step c b := (b && c, [b ^^ c])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem run_incBitsT (c : Bool) (w : List Bool) :
    incBitsT.run c w = incBitsAux c w := by
  induction w generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [Transducer.run_cons, ih]
    rfl

private theorem computableInO_incBits :
    ComputableInO incBits encBits encBits (fun w => w.length) (fun w => w.length) := by
  refine ComputableInO.of_bounds
    (incBitsT.computableInTimeAndSpace fun w => (run_incBitsT true w).symm) 12
    (fun w => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun w => by simp only [encBits_apply, length_incBits]; omega)

/-- Finite-state transducer mapping `1^n` to `0^n` in linear time and zero workspace. -/
private def zeroRepT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem run_zeroRepT (n : ℕ) :
    zeroRepT.run () (List.replicate n true) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Transducer.run_cons, ih]
    rfl

/-- **Linear-overhead bounded existential search over fixed-width bitstrings.**
Enumerating all `2 ^ q` bitstrings of length `q` via `incBits` and `ComputableInO.iterate` runs in
time `O((2 ^ q + 1) * (|encC c| + q ^ 2 + T))` — strictly linear in the test time `T`. -/
theorem computableInO_exists_bits_linear {C : Type} [Inhabited C] {encC : C ↪ List Bool}
    {test : C × List Bool → Bool} {Tf Sf : C × List Bool → ℕ}
    (hf : ComputableInO test (encPair encC encBits) encBool Tf Sf)
    {T S : C × ℕ → ℕ}
    (hT : ∀ p w, w.length = p.2 → Tf (p.1, w) ≤ T p)
    (hS : ∀ p w, w.length = p.2 → Sf (p.1, w) ≤ S p) :
    ComputableInO
      (fun p : C × ℕ => decide (∃ w : Fin p.2 → Bool, test (p.1, List.ofFn w) = true))
      (encPair encC encUnary) encBool
      (fun p => (2 ^ p.2 + 1) * ((encC p.1).length + (p.2 + 2) ^ 2 + T p))
      (fun p => (encC p.1).length + p.2 + S p) := by
  let encSt : (C × List Bool) × Bool ↪ List Bool := encPair (encPair encC encBits) encBool
  let step : (C × List Bool) × Bool → (C × List Bool) × Bool :=
    fun st => ((st.1.1, incBits st.1.2), st.2 || test st.1)
  have hiter_eq (c : C) (q : ℕ) (k : ℕ) :
      step^[k] ((c, List.replicate q false), false) =
        ((c, incBits^[k] (List.replicate q false)),
          decide (∃ j < k, test (c, incBits^[j] (List.replicate q false)) = true)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, Function.iterate_succ_apply']
      refine Prod.ext rfl ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, htj⟩ | htk)
        · exact ⟨j, Nat.lt_succ_of_lt hj, htj⟩
        · exact ⟨k, Nat.lt_succ_self k, htk⟩
      · rintro ⟨j, hj, htj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, htj⟩
        · exact Or.inr htj
  have hstep_inO : ComputableInO step encSt encSt
      (fun st => (encSt st).length + Tf st.1) (fun st => (encSt st).length + Sf st.1) := by
    have h1 := ComputableInO.fst (encPair encC encBits) encBool
    have h2 := ComputableInO.snd (encPair encC encBits) encBool
    have hc := (ComputableInO.fst encC encBits).comp_linear h1
    have hw := (ComputableInO.snd encC encBits).comp_linear h1
    have hinc := computableInO_incBits.comp_linear hw
    have hor := (ComputableInDegree.of_finite (encIn := encPair encBool encBool)
      (encMid := encBool) fun q : Bool × Bool => q.1 || q.2).inO_one.comp_linear
      (h2.prod (hf.comp h1))
    refine ((hc.prod hinc).prod hor).mono 8 (fun st => ?_) (fun st => ?_)
    all_goals
      simp only [encSt]
      omega
  have hn_inO : ComputableInO (fun p : C × ℕ => 2 ^ p.2) (encPair encC encUnary) encNat
      (fun p => (encPair encC encUnary p).length) (fun p => (encPair encC encUnary p).length) := by
    have hpow := (ComputableInDegree.two_pow_length encUnary).inO_one
    refine (hpow.comp_linear (ComputableInO.snd encC encUnary)).of_enc_eq fun p => ?_
    simp [encUnary_apply]
  have hinit_inO : ComputableInO (fun p : C × ℕ => ((p.1, List.replicate p.2 false), false))
      (encPair encC encUnary) encSt
      (fun p => (encPair encC encUnary p).length) (fun p => (encPair encC encUnary p).length) := by
    have hrep : ComputableInO (fun n : ℕ => List.replicate n false) encUnary encBits
        (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
      refine ComputableInO.of_bounds
        (zeroRepT.computableInTimeAndSpace fun n => by
          simpa [encUnary_apply] using (run_zeroRepT n).symm) 12
        (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
        (fun _ => Nat.zero_le _)
        (fun n => by simp only [encBits_apply, encUnary_apply, List.length_replicate]; omega)
    refine (((ComputableInO.fst encC encUnary).prod
      (hrep.comp_linear (ComputableInO.snd encC encUnary))).prod
      (ComputableInO.const (encIn := encPair encC encUnary) (encMid := encBool) false)).mono 4
      (fun p => by omega) (fun p => by omega)
  have hloop := ComputableInO.iterate (encB := encSt) hn_inO hinit_inO hstep_inO
    (R := fun p => (4 * (encC p.1).length + 2 * p.2 + 4) + T p)
    (Q := fun p => (4 * (encC p.1).length + 2 * p.2 + 4) + S p)
    (B := fun p => 4 * (encC p.1).length + 2 * p.2 + 4)
    (fun p k _ => by
      rw [hiter_eq]
      have hlen : (encSt ((p.1, incBits^[k] (List.replicate p.2 false)),
          decide (∃ j < k, test (p.1, incBits^[j] (List.replicate p.2 false)) = true))).length =
          4 * (encC p.1).length + 2 * p.2 + 4 := by
        simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
          length_iterate_incBits]
        omega
      have ht := hT p _ (length_iterate_incBits p.2 k)
      dsimp only
      omega)
    (fun p k _ => by
      rw [hiter_eq]
      have hlen : (encSt ((p.1, incBits^[k] (List.replicate p.2 false)),
          decide (∃ j < k, test (p.1, incBits^[j] (List.replicate p.2 false)) = true))).length =
          4 * (encC p.1).length + 2 * p.2 + 4 := by
        simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
          length_iterate_incBits]
        omega
      have hs := hS p _ (length_iterate_incBits p.2 k)
      dsimp only
      omega)
    (fun p k _ => by
      rw [hiter_eq]
      simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
        length_iterate_incBits]
      omega)
  have hproj := (ComputableInO.snd (encPair encC encBits) encBool).comp_linear hloop
  have hspec (p : C × ℕ) :
      (step^[2 ^ p.2] ((p.1, List.replicate p.2 false), false)).2 =
        decide (∃ w : Fin p.2 → Bool, test (p.1, List.ofFn w) = true) := by
    rw [hiter_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨j, -, hj⟩
      set w := incBits^[j] (List.replicate p.2 false)
      have hw : w.length = p.2 := length_iterate_incBits p.2 j
      refine ⟨fun i => w[i.val]'(by omega), ?_⟩
      rwa [show List.ofFn (fun i : Fin p.2 => w[i.val]'(by omega)) = w from
        List.ext_getElem (by simp [hw]) fun i _ _ => by simp]
    · rintro ⟨w, htw⟩
      obtain ⟨k, hk, heq⟩ := exists_iterate_incBits_eq (q := p.2) (w := List.ofFn w)
        List.length_ofFn
      exact ⟨k, hk, heq.symm ▸ htw⟩
  refine (hproj.of_enc_eq fun p => congrArg encBool (hspec p).symm).mono 32 (fun p => ?_)
    (fun p => ?_)
  · have hlen_pow : (encNat (2 ^ p.2)).length ≤ p.2 + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p.2)
    have hpow_sq : ((encNat (2 ^ p.2)).length + 1) ^ 2 ≤ (p.2 + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h1 : p.2 + 2 ≤ (p.2 + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hpair : (encPair encC encUnary p).length = 2 * (encC p.1).length + 1 + p.2 := by
      simp [encUnary_apply]
    have h2 : 1 ≤ 2 ^ p.2 + 1 := Nat.le_add_left 1 _
    rw [hpair]
    nlinarith
  · have hlen_pow : (encNat (2 ^ p.2)).length ≤ p.2 + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p.2)
    have hpair : (encPair encC encUnary p).length = 2 * (encC p.1).length + 1 + p.2 := by
      simp [encUnary_apply]
    rw [hpair]
    omega

/-- Auxiliary exponential domination of `(q + 2) ^ 2 ≤ 8 * 2 ^ q`. -/
private theorem add_two_sq_le_eight_mul_two_pow : ∀ q : ℕ, (q + 2) ^ 2 ≤ 8 * 2 ^ q
  | 0 => by decide
  | 1 => by decide
  | q + 2 => by
    have ih := add_two_sq_le_eight_mul_two_pow (q + 1)
    have hpow : 2 ^ (q + 2) = 2 * 2 ^ (q + 1) := pow_succ' 2 (q + 1)
    have hsq : 2 * (q + 1 + 2) ^ 2 = (q + 2 + 2) ^ 2 + q ^ 2 + 4 * q + 2 := by ring
    omega

/-- Explicit-constant version of `prop_amtime_upper_bounds`: when the Merlin proof length satisfies
`q a ≤ cp * p |enc a| + cp`, the randomized simulation runs in `RTIME(2 ^ ((2*cp+1)*p + (2*cp+1)) *
(t + 1))` with exponent constant `2 * cp + 1` independent of all other verifier parameters. -/
theorem prop_amtime_upper_bounds_at [Inhabited α] {t p : ℕ → ℕ} {cp : ℕ} {L : Set α}
    (hL : L ∈ AMTIMEPerfectSoundnessAt enc t p cp) :
    L ∈ RTIME enc fun n => 2 ^ ((2 * cp + 1) * p n + (2 * cp + 1)) * (t n + 1) := by
  obtain ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, hr, hq, hV, hqp, htime, hcomp, hsound⟩ := hL
  obtain ⟨cr, hlen_r⟩ := hr.length_le_time
  have htr_le (a : α) : (enc a).length + Tr a + Tq a ≤ ct * t (enc a).length + ct := by
    have h := htime a (List.replicate (r a) false) (List.replicate (q a) false)
      (List.length_replicate ..) (List.length_replicate ..)
    omega
  have hr_le (a : α) : r a ≤ cr * (ct * t (enc a).length + ct + 1) := by
    have h1 := hlen_r a
    simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := htr_le a
    exact h1.trans (Nat.mul_le_mul_left cr (by omega))
  let T_test : (α × List Bool) × ℕ → ℕ := fun p =>
    if p.1.2.length = r p.1.1 ∧ p.2 = q p.1.1 then ct * t (enc p.1.1).length + ct
    else (Finset.univ.sup fun y : Fin p.2 → Bool => Tv (p.1, List.ofFn y))
  let S_test : (α × List Bool) × ℕ → ℕ := fun p =>
    Finset.univ.sup fun y : Fin p.2 → Bool => Sv (p.1, List.ofFn y)
  have hsearch := computableInO_exists_bits_linear (C := α × List Bool)
    (encC := encPair enc encBits) hV (T := T_test) (S := S_test)
    (fun p y hy => by
      dsimp only [T_test]
      split_ifs with hcond
      · have h1 := htime p.1.1 p.1.2 y hcond.1 (hy.trans hcond.2)
        rw [Prod.mk.eta] at h1
        omega
      · have hy' : y = List.ofFn (fun i : Fin p.2 => y[i.val]'(by omega)) :=
          List.ext_getElem (by simp [hy]) fun i _ _ => by simp
        conv_lhs => rw [hy']
        exact Finset.le_sup (f := fun z : Fin p.2 → Bool => Tv (p.1, List.ofFn z))
          (Finset.mem_univ _))
    (fun p y hy => by
      dsimp only [S_test]
      have hy' : y = List.ofFn (fun i : Fin p.2 => y[i.val]'(by omega)) :=
          List.ext_getElem (by simp [hy]) fun i _ _ => by simp
      conv_lhs => rw [hy']
      exact Finset.le_sup (f := fun z : Fin p.2 → Bool => Sv (p.1, List.ofFn z))
        (Finset.mem_univ _))
  let W : α × List Bool → Bool := fun x =>
    decide (∃ y : Fin (q x.1) → Bool, V (x, List.ofFn y) = true)
  have hW_inO := hsearch.comp
    ((ComputableInO.of_eq (f := id) (encIn := encPair enc encBits)
      (encMid := encPair enc encBits) fun _ => rfl).prod
      (hq.comp (ComputableInO.fst enc encBits)))
  refine ⟨r, W, Tr, Sr, _, _, 64 * (cr + 1) * (ct + 1), hr, hW_inO,
    fun a ρ hρ => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · -- Time bound: explicit algebraic chain (fast, no heavy `nlinarith`).
    set P : ℕ := 2 ^ ((2 * cp + 1) * p (enc a).length + (2 * cp + 1))
    set T0 : ℕ := t (enc a).length + 1
    set B0 : ℕ := (ct + 1) * T0
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have hT01 : 1 ≤ T0 := Nat.succ_pos _
    have hB01 : 1 ≤ B0 := Nat.mul_pos (Nat.succ_pos ct) hT01
    have hq_p : q a ≤ cp * p (enc a).length + cp := hqp a
    have hpow2 : (2 ^ q a + 1) * 2 ^ q a ≤ 2 * P := by
      have hq1 : 1 ≤ 2 ^ q a := Nat.one_le_two_pow
      have hmul_p : (2 * cp + 1) * p (enc a).length =
          2 * (cp * p (enc a).length) + p (enc a).length := by ring
      calc (2 ^ q a + 1) * 2 ^ q a
          ≤ (2 * 2 ^ q a) * 2 ^ q a := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (2 ^ q a * 2 ^ q a) := Nat.mul_assoc 2 _ _
        _ = 2 * 2 ^ (2 * q a) := by rw [← pow_add, ← two_mul]
        _ ≤ 2 * P := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow1 : 2 ^ q a + 1 ≤ 2 * P :=
      (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow).trans hpow2
    have hpow_sq : (q a + 2) ^ 2 ≤ 8 * 2 ^ q a := add_two_sq_le_eight_mul_two_pow (q a)
    have htr : (enc a).length + Tr a + Tq a ≤ B0 := by
      have := htr_le a
      have hct : ct * t (enc a).length + ct ≤ (ct + 1) * (t (enc a).length + 1) := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      exact this.trans hct
    have hpair_len : (encPair enc encBits (a, ρ)).length ≤ (3 + cr) * B0 := by
      have hr1 := hr_le a
      have hct1 : ct * t (enc a).length + ct + 1 ≤ B0 := by
        dsimp only [B0, T0]; rw [Nat.add_mul, Nat.mul_add]; omega
      have hr2 : r a ≤ cr * B0 := hr1.trans (Nat.mul_le_mul_left cr hct1)
      simp only [length_encPair, encBits_apply, hρ]
      rw [Nat.add_mul]
      omega
    have hTtest : T_test ((a, ρ), q a) ≤ B0 := by
      simp only [T_test, hρ, and_self, ↓reduceIte]
      dsimp only [B0, T0]; rw [Nat.add_mul, Nat.mul_add]; omega
    have h1 : (enc a).length + Tr a + ((encPair enc encBits (a, ρ)).length +
        ((encPair enc encBits (a, ρ)).length + Tq a)) ≤ (7 + 2 * cr) * B0 := by
      have : (7 + 2 * cr) * B0 = B0 + (3 + cr) * B0 + (3 + cr) * B0 := by ring
      omega
    have h2 : (2 ^ q a + 1) * ((encPair enc encBits (a, ρ)).length + T_test ((a, ρ), q a)) ≤
        (8 + 2 * cr) * P * B0 := by
      calc (2 ^ q a + 1) * ((encPair enc encBits (a, ρ)).length + T_test ((a, ρ), q a))
          ≤ (2 * P) * ((3 + cr) * B0 + B0) := Nat.mul_le_mul hpow1 (Nat.add_le_add hpair_len hTtest)
        _ = (8 + 2 * cr) * P * B0 := by ring
    have h3 : (2 ^ q a + 1) * (q a + 2) ^ 2 ≤ 16 * P * B0 := by
      calc (2 ^ q a + 1) * (q a + 2) ^ 2
          ≤ (2 ^ q a + 1) * (8 * 2 ^ q a) := Nat.mul_le_mul_left _ hpow_sq
        _ = 8 * ((2 ^ q a + 1) * 2 ^ q a) := by ring
        _ ≤ 8 * (2 * P) := Nat.mul_le_mul_left 8 hpow2
        _ = 16 * P := by ring
        _ ≤ 16 * P * B0 := Nat.le_mul_of_pos_right _ hB01
    have h4 : (7 + 2 * cr) * B0 ≤ (7 + 2 * cr) * P * B0 := by
      have : B0 ≤ P * B0 := Nat.le_mul_of_pos_left B0 hP1
      calc (7 + 2 * cr) * B0 ≤ (7 + 2 * cr) * (P * B0) := Nat.mul_le_mul_left _ this
        _ = (7 + 2 * cr) * P * B0 := by ring
    have hsum_nat : (enc a).length + Tr a +
        (((encPair enc encBits (a, ρ)).length + ((encPair enc encBits (a, ρ)).length + Tq a)) +
          (2 ^ q a + 1) * ((encPair enc encBits (a, ρ)).length + (q a + 2) ^ 2 +
            T_test ((a, ρ), q a))) ≤
        64 * (cr + 1) * (ct + 1) * (P * T0) + 64 * (cr + 1) * (ct + 1) := by
      have hdist : (2 ^ q a + 1) * ((encPair enc encBits (a, ρ)).length + (q a + 2) ^ 2 +
          T_test ((a, ρ), q a)) =
          (2 ^ q a + 1) * ((encPair enc encBits (a, ρ)).length + T_test ((a, ρ), q a)) +
          (2 ^ q a + 1) * (q a + 2) ^ 2 := by ring
      have hcoef : (7 + 2 * cr) * P * B0 + (8 + 2 * cr) * P * B0 + 16 * P * B0 ≤
          64 * (cr + 1) * (ct + 1) * (P * T0) := by
        have hLHS : (7 + 2 * cr) * P * B0 + (8 + 2 * cr) * P * B0 + 16 * P * B0 =
            (31 + 4 * cr) * (ct + 1) * (P * T0) := by dsimp only [B0]; ring
        rw [hLHS]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
    have hsum_real : (((enc a).length + Tr a +
        (((encPair enc encBits (a, ρ)).length + ((encPair enc encBits (a, ρ)).length + Tq a)) +
          (2 ^ q a + 1) * ((encPair enc encBits (a, ρ)).length + (q a + 2) ^ 2 +
            T_test ((a, ρ), q a))) : ℕ) : ℝ) ≤
        ((64 * (cr + 1) * (ct + 1) * (P * T0) + 64 * (cr + 1) * (ct + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    simpa only [Function.comp_apply, id_eq, Nat.cast_add, Nat.cast_mul, P, T0] using hsum_real
  · -- Completeness on `a ∈ L`: rejection fraction ≤ 1/3.
    have hc := hcomp a ha
    have heq : acceptCount W a (r a) =
        (Finset.univ.filter fun ρ : Fin (r a) → Bool =>
          ∃ y : Fin (q a) → Bool, V ((a, List.ofFn ρ), List.ofFn y) = true).card := by
      refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
      simp only [W, decide_eq_true_eq]
    have hsum := acceptCount_add_acceptCount_not W a (r a)
    have hnat : 3 * acceptCount (fun x => !W x) a (r a) ≤ 2 ^ r a := by omega
    have hreal : (3 : ℝ) * (acceptCount (fun x => !W x) a (r a) : ℝ) ≤ (2 : ℝ) ^ r a := by
      exact_mod_cast hnat
    simp only [rtimeErrorModel, ErrorModel.oneSidedRP]
    linarith
  · -- Perfect soundness on `a ∉ L`: zero false positives.
    have hps := hsound a ha
    have h0 : acceptCount W a (r a) = 0 := by
      rw [acceptCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ρ - hW
      simp only [W, decide_eq_true_eq] at hW
      obtain ⟨y, hVy⟩ := hW
      simp [hps ρ y] at hVy
    simp [rtimeErrorModel, ErrorModel.oneSidedRP, h0]

/-- **Proposition Randomized simulation of Arthur-Merlin protocols.**
Every language in `AMTIME(t(n), p(n))` with perfect soundness lies in `RTIME(t(n) * 2 ^ O(p(n)))`,
preserving linear dependence on `t(n)`. -/
theorem prop_amtime_upper_bounds [Inhabited α] {t p : ℕ → ℕ} {L : Set α}
    (hL : L ∈ AMTIMEPerfectSoundness enc t p) :
    ∃ K : ℕ, L ∈ RTIME enc fun n => 2 ^ (K * p n + K) * (t n + 1) := by
  obtain ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, cp, hr, hq, hV, hqp, htime, hcomp, hsound⟩ := hL
  exact ⟨2 * cp + 1, prop_amtime_upper_bounds_at
    ⟨r, q, V, Tr, Sr, Tq, Sq, Tv, Sv, ct, hr, hq, hV, hqp, htime, hcomp,
      fun a ha => by simpa only [↓reduceIte] using hsound a ha⟩⟩

end AMTIME

/-! ### 4. Padding from `NTIME(n) ⊆ RTIME(poly)` to `NP ⊆ RP` -/

/-- **Padding lemma.** If `NTIME(n) ⊆ RTIME(poly(n))`, then `NP ⊆ RP`. -/
theorem NP_subset_RP_of_NTIME_linear_subset_RTIME_poly
    (h : ∀ L ∈ NTIME encBits (fun n => n), ∃ d : ℕ, L ∈ RTIME encBits fun n => (n + 1) ^ d) :
    NP encBits ⊆ RP encBits := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NP_iff_exists_mem_NTIME.mp hA
  let e : ℕ := k + 2
  obtain ⟨V, cV, hV, hVc⟩ := exists_verifier_of_mem_NTIME hk
  let guard : List Bool → Bool := fun x =>
    decide (((unframe x).length + 1) ^ e ≤ x.length)
  let certLen : List Bool → ℕ := fun x =>
    if guard x then cV * x.length + cV else 0
  let Vpad : List Bool × List Bool → Bool := fun p =>
    if guard p.1 then V (unframe p.1, p.2) else false
  have hguard_poly : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((p.1 + 1) ^ e ≤ p.2))
      (encPair encNat encNat) encBool := by
    have hpow : ComputableInPolyTime (fun m : ℕ => (m + 1) ^ e) encNat encNat := by
      have h1 : ComputableInPolyTime (fun m : ℕ => m + 1) encNat encNat :=
        ComputableInPolyTime.binary_add' .id' (.const 1)
      have hpowAux : ∀ j : ℕ, ComputableInPolyTime (fun m : ℕ => (m + 1) ^ j) encNat encNat := by
        intro j
        induction j with
        | zero =>
          simpa using ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1
        | succ j ih =>
          simpa only [pow_succ] using ComputableInPolyTime.binary_mul' ih h1
      exact hpowAux e
    exact ComputableInPolyTime.binary_le.comp
      ((hpow.comp (.fst encNat encNat)).prod (.snd encNat encNat))
  have hguard_inO : ComputableInO guard encBits encBool
      (fun x => x.length) (fun x => x.length) := by
    have hlens := (ComputableInO.lengthNat.comp ComputableInO.unframe).prod ComputableInO.lengthNat
    refine (hguard_poly.natPair_inO.comp hlens).mono 5 (fun x => ?_) (fun x => ?_)
    all_goals
      have := length_unframe_le x
      simp only [Function.comp_apply]
      omega
  have hlen_cV : ComputableInO (fun x : List Bool => cV * x.length + cV) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
    have hmul : ∀ j : ℕ, ComputableInO (fun x : List Bool => j * x.length) encBits encUnary
        (fun x => x.length) (fun x => x.length) := by
      intro j
      induction j with
      | zero =>
        simpa only [Nat.zero_mul, encBits_apply] using
          (ComputableInO.const (encIn := encBits) (encMid := encUnary) 0)
      | succ j ih =>
        refine (ih.append ComputableInO.lengthUnary (encOut := encUnary)
          (g := fun x => (j + 1) * x.length) fun x => by
            simp only [encUnary_apply, Nat.succ_mul, List.replicate_add]).mono (j + 4)
          (fun x => by
            have : (j + 4) * (x.length + 1) = j * x.length + 4 * x.length + j + 4 := by ring
            omega)
          (fun x => by
            have : (j + 4) * (x.length + 1) = j * x.length + 4 * x.length + j + 4 := by ring
            omega)
    refine ((hmul cV).append (ComputableInO.const (encIn := encBits) (encMid := encUnary) cV)
      (encOut := encUnary) (g := fun x => cV * x.length + cV) fun x => by
        simp only [encUnary_apply, List.replicate_add]).mono (cV + 4)
      (fun x => by
        simp only [encBits_apply]
        have : (cV + 4) * (x.length + 1) = cV * x.length + cV + 4 * x.length + 4 := by ring
        omega)
      (fun x => by
        simp only [encBits_apply]
        have : (cV + 4) * (x.length + 1) = cV * x.length + cV + 4 * x.length + 4 := by ring
        omega)
  have hcertLen : ComputableInO certLen encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
    refine (hguard_inO.ite hlen_cV
      (ComputableInO.const (encIn := encBits) (encMid := encUnary) 0)).mono 4
      (fun x => by simp only [encBits_apply]; split_ifs <;> omega)
      (fun x => by simp only [encBits_apply]; split_ifs <;> omega)
  have hpair_inO := (ComputableInO.unframe.comp (ComputableInO.fst encBits encBits)).prod
    (ComputableInO.snd encBits encBits)
  have hVpad : ComputableInO Vpad (encPair encBits encBits) encBool
      (fun p => (encPair encBits encBits p).length)
      (fun p => (encPair encBits encBits p).length) := by
    refine ((hguard_inO.comp (ComputableInO.fst encBits encBits)).ite (hV.comp hpair_inO)
      (ComputableInO.const (encIn := encPair encBits encBits) (encMid := encBool) false)).mono 8
      (fun p => ?_) (fun p => ?_)
    all_goals
      have := length_unframe_le p.1
      simp only [Function.comp_apply, length_encPair, encBits_apply]
      split_ifs <;> omega
  have hpad_eq : polynomialPadded A e =
      {x | ∃ w : List Bool, w.length = certLen x ∧ Vpad (x, w) = true} := by
    ext x
    simp only [mem_polynomialPadded_iff, Set.mem_ofPred_eq, certLen, Vpad, guard]
    by_cases hg : ((unframe x).length + 1) ^ e ≤ x.length
    · simp only [hg, decide_true, ↓reduceIte, true_and]
      have hle : cV * (unframe x).length ^ k + cV ≤ cV * x.length + cV := by
        have hk1 : (unframe x).length ^ k ≤ ((unframe x).length + 1) ^ k :=
          Nat.pow_le_pow_left (Nat.le_succ _) k
        have hk2 : ((unframe x).length + 1) ^ k ≤ ((unframe x).length + 1) ^ e :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cV ((hk1.trans hk2).trans hg)) cV
      exact hVc (unframe x) (cV * x.length + cV) (by simpa only [encBits_apply] using hle)
    · simp [hg]
  have hB_NTIME : polynomialPadded A e ∈ NTIME encBits (fun n => n) := by
    rw [hpad_eq]
    refine setOf_exists_mem_NTIME hcertLen hVpad (C := cV + 6) fun x w hw => ?_
    simp only [encBits_apply, length_encPair, hw]
    have hcert_le : certLen x ≤ cV * x.length + cV := by
      dsimp only [certLen]; split_ifs <;> omega
    have hmul_add : (cV + 6) * x.length = cV * x.length + 6 * x.length := by ring
    omega
  obtain ⟨d, hd⟩ := h _ hB_NTIME
  have hB_RP : polynomialPadded A e ∈ RP encBits := mem_RP_iff_exists_mem_RTIME.mpr ⟨d, hd⟩
  let red : List Bool → List Bool := fun y => frame y ++ List.replicate ((y.length + 1) ^ e) true
  have hred_poly : ComputableInPolyTime red encBits encBits := by
    have hlen_u :
        ComputableInPolyTime (fun y : List Bool => (y.length + 1) ^ e) encBits encUnary := by
      have h1 : ComputableInPolyTime (fun y : List Bool => y.length + 1) encBits encUnary := by
        fun_prop
      have hpowAux : ∀ j : ℕ,
          ComputableInPolyTime (fun y : List Bool => (y.length + 1) ^ j) encBits encUnary := by
        intro j
        induction j with
        | zero =>
          simpa using ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 1
        | succ j ih =>
          simpa only [pow_succ, Function.comp_def] using
            ComputableInPolyTime.unary_mul.comp (ih.prod h1)
      exact hpowAux e
    exact (ComputableInPolyTime.bitsFrame encBits).bitsAppend
      ((ComputableInPolyTime.bitsReplicate true).comp hlen_u)
  have hred : PolyTimeReducible encBits encBits A (polynomialPadded A e) := by
    refine ⟨red, hred_poly, fun y => ?_⟩
    exact (frame_append_replicate_mem_polynomialPadded_iff (y := y) (k := e) le_rfl).symm
  exact hred.mem_RP hB_RP

/-! ### 5. Lexicographic order and `Lex(V)` (lexicographic witness queries) -/

/-- MSB-first lexicographic `≤` on bit lists (`false < true`). On equal-length lists, this agrees
with numerical order of big-endian integers `0, …, 2^p - 1`. -/
@[expose] def lexLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLe as bs else !a

theorem lexLe_refl (w : List Bool) : lexLe w w = true := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [lexLe, beq_self_eq_true, ↓reduceIte, ih]

theorem lexLe_antisymm {u v : List Bool} (hlen : u.length = v.length)
    (h1 : lexLe u v = true) (h2 : lexLe v u = true) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases a <;> cases b
      · exact congrArg (false :: ·) (ih hlen
          (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h1)
          (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h2))
      · simp [lexLe] at h2
      · simp [lexLe] at h1
      · exact congrArg (true :: ·) (ih hlen
          (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h1)
          (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h2))

theorem lexLe_trans {u v w : List Bool}
    (h1 : lexLe u v = true) (h2 : lexLe v w = true) : lexLe u w = true := by
  induction u generalizing v w with
  | nil => rfl
  | cons a as ih =>
    cases v with
    | nil => simp [lexLe] at h1
    | cons b bs =>
      cases w with
      | nil => simp [lexLe] at h2
      | cons c cs =>
        cases a <;> cases b <;> cases c
        · exact ih (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h1)
            (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h2)
        · rfl
        · simp [lexLe] at h2
        · rfl
        · simp [lexLe] at h1
        · simp [lexLe] at h1
        · simp [lexLe] at h2
        · exact ih (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h1)
            (by simpa only [lexLe, beq_self_eq_true, ↓reduceIte] using h2)

theorem lexLe_total {u v : List Bool} (hlen : u.length = v.length) :
    lexLe u v = true ∨ lexLe v u = true := by
  induction u generalizing v with
  | nil => left; rfl
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases a <;> cases b
      · exact ih hlen
      · left; rfl
      · right; rfl
      · exact ih hlen

/-- Big-endian natural number rank of a bitstring (`0` to `2 ^ w.length - 1`). -/
@[expose] def lexRank (w : List Bool) : ℕ := Cslib.BitString.binaryValue w

private theorem lexRank_cons (b : Bool) (bs : List Bool) :
    lexRank (b :: bs) = b.toNat * 2 ^ bs.length + lexRank bs := by
  simp only [lexRank, Cslib.BitString.binaryValue]
  suffices ∀ (acc : ℕ) (l : List Bool),
      l.foldl (fun v x => 2 * v + x.toNat) acc =
        acc * 2 ^ l.length + l.foldl (fun v x => 2 * v + x.toNat) 0 by
    simpa [List.foldl] using this b.toNat bs
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ']
    rw [ih (2 * acc + x.toNat), ih (2 * 0 + x.toNat)]
    ring

theorem lexRank_lt_two_pow (w : List Bool) : lexRank w < 2 ^ w.length := by
  induction w with
  | nil => simp [lexRank, Cslib.BitString.binaryValue]
  | cons b bs ih =>
    rw [lexRank_cons, List.length_cons, pow_succ']
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- `lexLe` agrees with numeric comparison of big-endian ranks on equal-length bitstrings. -/
theorem lexLe_eq_true_iff_lexRank_le {u v : List Bool} (hlen : u.length = v.length) :
    lexLe u v = true ↔ lexRank u ≤ lexRank v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [lexLe, lexRank]
    | cons => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [lexRank_cons, lexRank_cons, hlen]
      have ha := lexRank_lt_two_pow as
      have hb := lexRank_lt_two_pow bs
      rw [hlen] at ha
      cases a <;> cases b
      · simpa only [lexLe, beq_self_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, zero_add]
          using ih hlen
      · simp only [lexLe, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add]
        constructor
        · intro _; omega
        · intro _; rfl
      · simp only [lexLe, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add]
        constructor
        · intro h; simp at h
        · intro h; omega
      · simp only [lexLe, beq_self_eq_true, ↓reduceIte, Bool.toNat_true, one_mul,
          Nat.add_le_add_iff_left]
        exact ih hlen

/-- Zip transducer computing `lexLe` in linear time. State `none` means all bits seen so far
matched; `some b` freezes the comparison verdict `b`. -/
private def lexLeZip : ZipTransducer (Option Bool) where
  q₀ := none
  step
    | some b, _ => (some b, [])
    | none, (none, _) => (some true, [])
    | none, (some _, none) => (some false, [])
    | none, (some a, some b) => (if a == b then none else some (!a), [])
  final q := [q.getD true]
  length_step_le q x := by rcases x with ⟨x1, x2⟩; cases q <;> cases x1 <;> cases x2 <;> simp
  length_final_le _ := by simp

private theorem run_lexLeZip_some (b : Bool) (u v : List Bool) :
    lexLeZip.run (some b) u v = [b] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [ZipTransducer.run_nil_nil, lexLeZip]
    | cons _ _ ih => rw [ZipTransducer.run_nil_cons]; exact ih
  | cons _ _ ih =>
    cases v with
    | nil => rw [ZipTransducer.run_cons_nil]; exact ih []
    | cons _ _ => rw [ZipTransducer.run_cons_cons]; exact ih _

private theorem run_lexLeZip_none (u v : List Bool) :
    lexLeZip.run none u v = [lexLe u v] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [ZipTransducer.run_nil_nil, lexLeZip, lexLe]
    | cons _ _ =>
      rw [ZipTransducer.run_nil_cons]
      exact run_lexLeZip_some true [] _
  | cons a as ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      exact run_lexLeZip_some false as []
    | cons b bs =>
      rw [ZipTransducer.run_cons_cons]
      change lexLeZip.run (if a == b then none else some (!a)) as bs =
        [if a == b then lexLe as bs else !a]
      split_ifs with h
      · exact ih bs
      · exact run_lexLeZip_some (!a) as bs

/-- `lexLe` on a pair of bitstrings is computable in linear time `O(|u| + |v|)`. -/
theorem computableInO_lexLe :
    ComputableInO (fun p : List Bool × List Bool => lexLe p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => (encPair encBits encBits p).length)
      (fun p => (encPair encBits encBits p).length) :=
  (lexLeZip.computableInDegree fun p => by
    rw [encBool_apply, encBits_apply, encBits_apply]
    exact (run_lexLeZip_none p.1 p.2).symm).inO_one

/-- **The language `Lex(V)`** (lexicographic predecessor witness language): pairs `(z, u)`
with `|u| = ℓ(|z|)`
for which there is an accepted certificate `w` of length `ℓ(|z|)` with `w ≤_lex u`. -/
@[expose] def LexLang (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ) :
    Set (List Bool × List Bool) :=
  {p | p.2.length = ℓ p.1.length ∧
    ∃ w : List Bool, w.length = ℓ p.1.length ∧ V (p.1, w) = true ∧ lexLe w p.2 = true}

/-- **Bounded-certificate verifier for `LexLang`.**
If `V` is a time-`O(t(n))` verifier with certificate length `ℓ(n) ≤ O(p(n))` for monotone growth
functions `t, p` with `n ≤ p n ≤ t n`, then `Lex(V) ∈ NTIME(t(n), p(n))` under
`encPair encBits encBits`. -/
theorem prop_lex {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool} {L : Set (List Bool)}
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (ht_mono : Monotone t) (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n) :
    LexLang V ℓ ∈ NTIMEWithCert (encPair encBits encBits) t p := by
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ, hV_inO, -, htime, -⟩ := hV
  obtain ⟨cℓ, hlen_ℓ⟩ := hℓ.length_le_time
  let Vlex : (List Bool × List Bool) × List Bool → Bool := fun q =>
    if decide (q.1.2.length = ℓ q.1.1.length) then
      lexLe (q.2.take q.1.2.length) q.1.2 && V (q.1.1, q.2.take q.1.2.length)
    else false
  have hℓ_inO : ComputableInO (fun q : (List Bool × List Bool) × List Bool => ℓ q.1.1.length)
      (encPair (encPair encBits encBits) encBits) encUnary
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length + Tℓ q.1.1)
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length + Sℓ q.1.1) :=
    hℓ.comp ((ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits))
  have hulen_inO : ComputableInO (fun q : (List Bool × List Bool) × List Bool => q.1.2.length)
      (encPair (encPair encBits encBits) encBits) encUnary
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length)
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length) :=
    ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.snd encBits encBits).comp_linear
        (ComputableInO.fst (encPair encBits encBits) encBits))
  have hguard_inO : ComputableInO
      (fun q : (List Bool × List Bool) × List Bool => decide (q.1.2.length = ℓ q.1.1.length))
      (encPair (encPair encBits encBits) encBits) encBool
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length + Tℓ q.1.1)
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length + Sℓ q.1.1 +
        ℓ q.1.1.length) := by
    have heq := (ComputableInDegree.natEq).inO_one.comp_linear
      ((ComputableInO.unaryToNat.comp hulen_inO).prod
        (ComputableInO.unaryToNat.comp hℓ_inO))
    refine heq.mono (cℓ + 8) (fun q => ?_) (fun q => ?_)
    · have h1 : q.1.2.length ≤ ((encPair (encPair encBits encBits) encBits) q).length := by
        simp only [length_encPair, encBits_apply]; omega
      have h2 : ℓ q.1.1.length ≤ cℓ * (Tℓ q.1.1 + 1) := by
        simpa only [encBits_apply, encUnary_apply, List.length_replicate] using hlen_ℓ q.1.1
      have hmul : (cℓ + 8) * (((encPair (encPair encBits encBits) encBits) q).length +
          Tℓ q.1.1 + 1) =
          cℓ * ((encPair (encPair encBits encBits) encBits) q).length + cℓ * Tℓ q.1.1 + cℓ +
          8 * ((encPair (encPair encBits encBits) encBits) q).length + 8 * Tℓ q.1.1 + 8 := by ring
      have hmul2 : cℓ * (Tℓ q.1.1 + 1) = cℓ * Tℓ q.1.1 + cℓ := by ring
      omega
    · have h1 : q.1.2.length ≤ ((encPair (encPair encBits encBits) encBits) q).length := by
        simp only [length_encPair, encBits_apply]; omega
      have hmul : (cℓ + 8) * (((encPair (encPair encBits encBits) encBits) q).length +
          Sℓ q.1.1 + ℓ q.1.1.length + 1) =
          cℓ * (((encPair (encPair encBits encBits) encBits) q).length + Sℓ q.1.1 +
            ℓ q.1.1.length + 1) +
          8 * ((encPair (encPair encBits encBits) encBits) q).length + 8 * Sℓ q.1.1 +
          8 * ℓ q.1.1.length + 8 := by ring
      omega
  have htake_inO : ComputableInO
      (fun q : (List Bool × List Bool) × List Bool => q.2.take q.1.2.length)
      (encPair (encPair encBits encBits) encBits) encBits
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length)
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length) := by
    have h := ComputableInDegree.bitsTake.inO_one.comp_linear
      ((ComputableInO.snd (encPair encBits encBits) encBits).prod hulen_inO)
    refine h.mono 4 (fun q => by omega) (fun q => by omega)
  have hlex_inO : ComputableInO
      (fun q : (List Bool × List Bool) × List Bool => lexLe (q.2.take q.1.2.length) q.1.2)
      (encPair (encPair encBits encBits) encBits) encBool
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length)
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length) := by
    have hu := (ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
    refine (computableInO_lexLe.comp_linear (htake_inO.prod hu)).mono 4
      (fun q => by omega) (fun q => by omega)
  have hV_comp : ComputableInO
      (fun q : (List Bool × List Bool) × List Bool => V (q.1.1, q.2.take q.1.2.length))
      (encPair (encPair encBits encBits) encBits) encBool
      (fun q => 2 * ((encPair (encPair encBits encBits) encBits) q).length +
        Tv (q.1.1, q.2.take q.1.2.length))
      (fun q => 2 * ((encPair (encPair encBits encBits) encBits) q).length +
        Sv (q.1.1, q.2.take q.1.2.length)) := by
    have hz := (ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
    refine (hV_inO.comp (hz.prod htake_inO)).mono 2
      (fun q => by simp only [Function.comp_apply]; omega)
      (fun q => by simp only [Function.comp_apply]; omega)
  have hand_inO : ComputableInO
      (fun q : (List Bool × List Bool) × List Bool =>
        lexLe (q.2.take q.1.2.length) q.1.2 && V (q.1.1, q.2.take q.1.2.length))
      (encPair (encPair encBits encBits) encBits) encBool
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length +
        Tv (q.1.1, q.2.take q.1.2.length))
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length +
        Sv (q.1.1, q.2.take q.1.2.length)) := by
    have h := (ComputableInDegree.of_finite (encIn := encPair encBool encBool)
      (encMid := encBool) fun b : Bool × Bool => b.1 && b.2).inO_one.comp_linear
      (hlex_inO.prod hV_comp)
    refine h.mono 4 (fun q => by omega) (fun q => by omega)
  have hVlex_inO : ComputableInO Vlex (encPair (encPair encBits encBits) encBits) encBool
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length + Tℓ q.1.1 +
        if decide (q.1.2.length = ℓ q.1.1.length) then Tv (q.1.1, q.2.take q.1.2.length) else 0)
      (fun q => ((encPair (encPair encBits encBits) encBits) q).length + Sℓ q.1.1 +
        ℓ q.1.1.length +
        if decide (q.1.2.length = ℓ q.1.1.length) then
          Sv (q.1.1, q.2.take q.1.2.length) else 0) := by
    refine (hguard_inO.ite hand_inO
      (ComputableInO.const (encIn := encPair (encPair encBits encBits) encBits)
        (encMid := encBool) false)).mono 4 (fun q => ?_) (fun q => ?_)
    all_goals
      split_ifs <;> omega
  have hcert_inO :
      ComputableInO (fun a : List Bool × List Bool => (encPair encBits encBits a).length)
      (encPair encBits encBits) encUnary
      (fun a => (encPair encBits encBits a).length)
      (fun a => (encPair encBits encBits a).length) :=
    ComputableInO.lengthUnary.comp_linear
      (ComputableInO.of_eq (f := encPair encBits encBits) (encMid := encBits) fun _ => rfl)
  refine ⟨id, Vlex, _, _, _, _, ct + 8, 1, hcert_inO, hVlex_inO,
    fun n => by have := hp_ge n; simp only [id_eq, one_mul]; omega,
    fun a w hw => ?_, fun a => ?_⟩
  · set N := (encPair encBits encBits a).length
    have hz_le : a.1.length ≤ N := by simp only [N, length_encPair, encBits_apply]; omega
    have hN_le_t : N ≤ t N := (hp_ge N).trans (hpt N)
    have htz_le : t a.1.length ≤ t N := ht_mono hz_le
    have hTℓ_le : Tℓ a.1 ≤ ct * t a.1.length + ct := by
      have h0 := htime a.1 (List.replicate (ℓ a.1.length) false) (List.length_replicate ..)
      simp only [encBits_apply] at h0
      omega
    have hpair_len : (encPair (encPair encBits encBits) encBits (a, w)).length = 3 * N + 1 := by
      simp only [length_encPair, encBits_apply, hw, id_eq, N]; omega
    rw [hpair_len]
    by_cases hu : a.2.length = ℓ a.1.length
    · have hdec : decide (a.2.length = ℓ a.1.length) = true := decide_eq_true hu
      simp only [hdec, ↓reduceIte]
      have htake_len : (w.take a.2.length).length = ℓ a.1.length := by
        rw [List.length_take, hw, id_eq]
        have hu_le : a.2.length ≤ N := by simp only [N, length_encPair, encBits_apply]; omega
        rw [Nat.min_eq_left hu_le, hu]
      have htv := htime a.1 (w.take a.2.length) htake_len
      simp only [encBits_apply] at htv
      have hct : ct * t a.1.length ≤ ct * t N := Nat.mul_le_mul_left ct htz_le
      have h8 : (ct + 8) * t N = ct * t N + 8 * t N := by ring
      omega
    · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hct : ct * t a.1.length ≤ ct * t N := Nat.mul_le_mul_left ct htz_le
      have h8 : (ct + 8) * t N = ct * t N + 8 * t N := by ring
      omega
  · simp only [LexLang, Set.mem_ofPred_eq, Vlex, id_eq]
    constructor
    · rintro ⟨hu, w, hw, hVw, hlex⟩
      have hu_le : a.2.length ≤ (encPair encBits encBits a).length := by
        simp only [length_encPair, encBits_apply]; omega
      refine ⟨w ++ List.replicate ((encPair encBits encBits a).length - a.2.length) false,
        by simp only [List.length_append, List.length_replicate, hw, hu]; omega, ?_⟩
      have htake :
          (w ++ List.replicate ((encPair encBits encBits a).length - a.2.length) false).take
            a.2.length = w := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdec : decide (a.2.length = ℓ a.1.length) = true := decide_eq_true hu
      rw [htake]
      simp only [hdec, ↓reduceIte, hlex, hVw, Bool.and_self]
    · rintro ⟨w, hw, hVlex⟩
      by_cases hu : a.2.length = ℓ a.1.length
      · have hdec : decide (a.2.length = ℓ a.1.length) = true := decide_eq_true hu
        simp only [hdec, ↓reduceIte, Bool.and_eq_true] at hVlex
        have hu_le : a.2.length ≤ (encPair encBits encBits a).length := by
          simp only [length_encPair, encBits_apply]; omega
        exact ⟨hu, w.take a.2.length, by rw [List.length_take, hw, Nat.min_eq_left hu_le, hu],
          hVlex.2, hVlex.1⟩
      · simp [hu] at hVlex

end CslibFrontier

