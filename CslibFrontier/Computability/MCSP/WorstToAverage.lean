/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.MCSP.Shannon
public import CslibFrontier.Computability.MCSP.ZeroErrorAverageCase
public import CslibFrontier.Computability.MCSP.Magnification.GapMCSP
public import CslibFrontier.Computability.MCSP.HardnessConsequences
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
public import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.MINKT
public import CslibFrontier.Computability.Kolmogorov.MKtP
public import CslibFrontier.Computability.Kolmogorov.MINKTStar.Hardness
public import CslibFrontier.Computability.Kolmogorov.NisanWigderson
public import CslibFrontier.Computability.Kolmogorov.AverageCase
public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Collapse
public import CslibFrontier.Computability.Complexity.Classes.BPP.KarpLipton
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
public import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry of Time-Bounded Information and Worst-to-Average-Case Meta-Complexity Reductions

This module develops textbook-general foundations linking time-bounded Kolmogorov complexity,
circuit compression measures, reconstructive pseudorandom and hitting-set reductions, errorless
heuristic schemes on uniform distributions, constructive separations via refuters, and
worst-case to average-case meta-complexity implications for `NP` and `PH`.

## Contents

1. **Time-bounded compression measures and symmetry of time-bounded information:**
   * A general transfer from `ComputableInO` multi-tape machines to `timeBoundedAt` bounds,
     yielding polynomial-time post-processing of `K^t` (including pair swap and projections),
     the time-bounded chain rule on `universalTM` and `condUniversalTM`, subadditivity for
     Levin's `Kt`, a direct circuit-to-Kolmogorov compression theorem mapping small circuits
     (`MCSP` / `GapMCSP.yesSet`) to short `K^t` and `Kt` descriptions, and logarithmic `K^t`
     complexity for polynomial-time unary-indexed sequences.
   * Exact finite-time heavy-fiber counting for `timeBoundedAt` and `levinKt`, together with
     time-bounded algorithmic information `timeBoundedInformation` and its approximate symmetry
     equivalence under upper and lower chain bounds.

2. **Errorless heuristic schemes on uniform distributions:**
   * Per-length (`IsErrorlessHeuristicOn`) and asymptotic (`ErrorlessHeuristicScheme`, `InAvgPAt`,
     `InAvgP`) zero-error heuristic schemes for promise problems over `{0, 1}^n`, proved equivalent
     on truth-table lengths to `Cslib.MCSP.IsZeroErrorDecider` and `Cslib.MCSP.SolvesOnAverage`,
     and bridged to `Cslib.Complexity.MildlyHardOnAverageDet`.
   * Conversion of any errorless heuristic for a promise problem with a dense no-set into a dense
     one-sided distinguisher avoiding every yes-instance, instantiated with explicit counting
     bounds for `GapMINKT`, `GapMKtP`, and `GapMCSP`.

3. **Reconstructive pseudorandom generator and hitting-set reductions:**
   * Hitting-set generators and Nisan–Wigderson reconstructive compression from errorless
     heuristics for `GapMINKT`, `GapMKtP`, and `GapMCSP` (both unconditionally and conditioned
     on an auxiliary string via `condUniversalTM`), yielding contrapositive worst-case to
     average-case hardness theorems.
   * Explicit XOR-shift hitting-set win-win and sparse-acceptance lower bounds directly on
     `Cslib.MCSP` and `Cslib.GapMCSP`.

4. **Constructive separations, randomized refuters, amplification, and `R_{K^t}` phase
   transitions:**
   * Deterministic, `ZPP`, and `BPP` refuters, closure of `P` under finite lookup-table patching,
     constant-size list-to-single refuter conversion, majority-of-three doubly-exponential error
     amplification, `ZPP` abort squaring, coin-freezing union bounds, pseudo-deterministic
     list-to-single conversion (with an explicit non-pseudodeterministic two-slot converse),
     prefix constructivization, downward self-reduction local-violation lemmas, and `GF(2)`
     hyperplane separation.
   * Unconditional phase transition for `R_{K^t}` (`incompressibleKT`): no polynomial-time unary
     refuter can refute the constant-false algorithm against `incompressibleKT` for any
     superpolynomial time bound, whereas uniform random sampling succeeds with probability at
     least `2 / 3` at threshold `n - 2`; together with counting bounds for randomized time-bounded
     complexity `rK^t_{2/3}` and general easy-instance refuter barriers.

5. **Worst-case to average-case meta-complexity implications for `NP` and `PH`:**
   * Structural collapses from deterministic or randomized `NP`-hardness of gap meta-complexity
     problems (`GapMCSP`, `GapMINKT`, `GapMKtP`, `MINKTStar`), magnification consequences for
     `PH ≠ P` and `NP ⊄ P/poly`, and constructive separation bridges to `P ≠ NP` and `PH ≠ P`.

6. **Concrete non-vacuity witnesses:**
   * Explicit yes- and no-instances for `GapMCSP` and `GapMKtP`, positive and negative witnesses
     for errorless heuristics, and a concrete refuter separation for parity against eventually
     constant algorithms.
-/

@[expose] public section

namespace Cslib.MCSP.WorstToAverage

open Filter Topology Finset
open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Complexity.PromiseProblem
open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
open _root_.Turing.MultiTapeTM

/-! ## : Time-bounded compression measures and symmetry of time-bounded information -/

section TimeBoundedCompression

/-- Every `ComputableInO` binary-output function yields a direct `timeBoundedAt` upper bound
under `universalTM` with constant program overhead and a linear multiplier on the step bound. -/
theorem exists_timeBoundedAt_of_computableInO {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} {T S : α → ℕ}
    (hf : ComputableInO f encIn encBits T S) :
    ∃ C c : ℕ, ∀ (a : α) (t : ℕ),
      C * (T a + 1) ≤ t →
        timeBoundedAt t (f a) ≤ ((encIn a).length + c : ℕ) := by
  obtain ⟨cT, ⟨k, State, hfin, tm, htm⟩, _⟩ := hf
  obtain ⟨cSim, hsim⟩ := exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨cT, cSim, fun a t ht => ?_⟩
  have hcomp := htm a
  have htm_le :
      (ofMultiTapeTM tm).etimeBoundedComplexity (cT * (T a + 1)) (f a) ≤
        ((encIn a).length : ℕ∞) :=
    etimeBoundedComplexity_ofMultiTapeTM_le hcomp.2.1 hcomp.1
  calc
    timeBoundedAt t (f a)
      ≤ timeBoundedAt (cT * (T a + 1)) (f a) := timeBoundedAt_anti ht
    _ ≤ (ofMultiTapeTM tm).etimeBoundedComplexity (cT * (T a + 1)) (f a) + cSim :=
        hsim (cT * (T a + 1)) (f a)
    _ ≤ ((encIn a).length : ℕ∞) + cSim := add_le_add_left htm_le _
    _ = ((encIn a).length + cSim : ℕ) := by rw [Nat.cast_add]

private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem card_filter_add_card_filter_not {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬ p x).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
    Finset.filter_union_filter_not_eq, Finset.card_univ]

/-- Every positive integer `t` is bounded above by `2 ^ ⌈log₂ t⌉`, which in turn is at most
`2 * t + 1`. -/
theorem two_pow_clog_two_le (t : ℕ) : 2 ^ Nat.clog 2 t ≤ 2 * t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl | h1
    · simp
    · have hpos : 0 < Nat.clog 2 t := Nat.clog_pos one_lt_two h1
      have hpred : 2 ^ (Nat.clog 2 t - 1) < t :=
        (Nat.lt_clog_iff_pow_lt (b := 2) (x := t) (y := Nat.clog 2 t - 1) one_lt_two).mp (by omega)
      calc 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
        _ ≤ 2 * t + 1 := by omega

/-- **Polynomial-time post-processing of `K^t`**: for any polynomial-time function
`g : List Bool → List Bool`, there exist constants `C D c : ℕ` such that whenever `K^t(x) ≤ k`,
`g x` has a description of length at most `k + 2 * ⌈log₂ t⌉ + c` running in time polynomial in
`t` and `k`. -/
theorem exists_timeBoundedAt_comp_le_of_computableInPolyTime
    {g : List Bool → List Bool} (hg : ComputableInPolyTime g encBits encBits) :
    ∃ C D c : ℕ, ∀ {t k : ℕ} {x : List Bool},
      timeBoundedAt t x ≤ k →
        timeBoundedAt
          (C * ((2 * t + 1) ^ D * (k + 2 * Nat.clog 2 t + 2) ^ D + 1)) (g x) ≤
          (k + 2 * Nat.clog 2 t + c : ℕ) := by
  let encA : (ℕ × List Bool) ↪ List Bool := encPair encUnary encBits
  let evalF : (ℕ × List Bool) × ℕ → List Bool :=
    fun a => (universalTMRunFor a.1.2 a.2).elim [] g
  have hEval : ComputableInPolyTime evalF (encPair encA encUnary) encBits := by
    have hp : ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ => a.1.2)
        (encPair encA encUnary) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst encA encUnary)
    have hN : ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ => a.2)
        (encPair encA encUnary) encUnary :=
      ComputableInPolyTime.snd encA encUnary
    have hrun := computableInPolyTime_universalTMRunFor.comp (hp.prod hN)
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × ℕ) × List Bool => g p.2)
        (encPair (encPair encA encUnary) encBits) encBits :=
      hg.comp (ComputableInPolyTime.snd _ encBits)
    exact ComputableInPolyTime.optionElimWithInput hrun (ComputableInPolyTime.const []) hbody
  have hnu : ComputableInPolyTime (fun a : ℕ × List Bool => a.1) encA encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  obtain ⟨C₀, D, hpad⟩ := ComputableInPolyTime.exists_computableInO_pad hEval hnu
  obtain ⟨C₁, cSim, htb⟩ := exists_timeBoundedAt_of_computableInO hpad
  refine ⟨C₁ * (C₀ + 1), D, cSim + 1, fun {t k x} hx => ?_⟩
  obtain ⟨p, hplen, hpx⟩ := timeBoundedAt_le_natCast_iff.mp hx
  set e := Nat.clog 2 t
  have ht_le : t ≤ 2 ^ e := Nat.le_pow_clog one_lt_two t
  have hrun : universalTMRunFor p (2 ^ e) = some x :=
    Option.mem_def.mp (universalTMRunFor_mono p ht_le hpx)
  have hval : evalF ((e, p), 2 ^ e) = g x := by
    simp only [evalF, hrun, Option.elim_some]
  have hlen : (encA (e, p)).length = 2 * e + 1 + p.length := by
    simp only [encA, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  have hlen_le : (encA (e, p)).length + 1 ≤ k + 2 * e + 2 := by omega
  have h2e : 2 ^ (D * e) ≤ (2 * t + 1) ^ D := by
    rw [Nat.mul_comm D e, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_clog_two_le t) D
  have hT_le :
      C₁ * (C₀ * 2 ^ (D * e) * ((encA (e, p)).length + 1) ^ D + 1) ≤
        C₁ * (C₀ + 1) * ((2 * t + 1) ^ D * (k + 2 * e + 2) ^ D + 1) := by
    have hmul : C₀ * 2 ^ (D * e) * ((encA (e, p)).length + 1) ^ D ≤
        (C₀ + 1) * ((2 * t + 1) ^ D * (k + 2 * e + 2) ^ D) := by
      rw [Nat.mul_assoc C₀]
      exact Nat.mul_le_mul (Nat.le_succ C₀)
        (Nat.mul_le_mul h2e (Nat.pow_le_pow_left hlen_le D))
    calc C₁ * (C₀ * 2 ^ (D * e) * ((encA (e, p)).length + 1) ^ D + 1)
        ≤ C₁ * ((C₀ + 1) * ((2 * t + 1) ^ D * (k + 2 * e + 2) ^ D) + (C₀ + 1)) := by
          gcongr; omega
      _ = C₁ * (C₀ + 1) * ((2 * t + 1) ^ D * (k + 2 * e + 2) ^ D + 1) := by ring
  have hbound := htb (e, p)
    (C₁ * (C₀ + 1) * ((2 * t + 1) ^ D * (k + 2 * e + 2) ^ D + 1)) hT_le
  rw [hval] at hbound
  refine hbound.trans ?_
  exact_mod_cast (by omega : (encA (e, p)).length + cSim ≤ k + 2 * e + (cSim + 1))

/-- Swapping the two components of a framed pair of bitstrings. -/
def swapPair (w : List Bool) : List Bool :=
  encPair encBits encBits (dropFrame w, unframe w)

@[simp]
theorem swapPair_encPair (x y : List Bool) :
    swapPair (encPair encBits encBits (x, y)) = encPair encBits encBits (y, x) := by
  simp only [swapPair, encPair_apply, encBits_apply, dropFrame_frame_append, unframe_frame_append]

/-- Swapping the components of a framed pair is computable in polynomial time. -/
theorem computableInPolyTime_swapPair :
    ComputableInPolyTime swapPair encBits encBits := by
  have heq : swapPair = fun w : List Bool => frame (dropFrame w) ++ unframe w := by
    funext w
    simp only [swapPair, encPair_apply, encBits_apply]
  rw [heq]
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.frame.comp ComputableInPolyTime.dropFrame)
    ComputableInPolyTime.unframe

/-- **Time-bounded pair swap symmetry:** `K^{poly}(y, x) ≤ K^t(x, y) + 2 ⌈log₂ t⌉ + O(1)`. -/
theorem exists_timeBoundedAt_swap_pair_le :
    ∃ C D c : ℕ, ∀ {t k : ℕ} {x y : List Bool},
      timeBoundedAt t (encPair encBits encBits (x, y)) ≤ k →
        timeBoundedAt
          (C * ((2 * t + 1) ^ D * (k + 2 * Nat.clog 2 t + 2) ^ D + 1))
          (encPair encBits encBits (y, x)) ≤
          (k + 2 * Nat.clog 2 t + c : ℕ) := by
  obtain ⟨C, D, c, h⟩ := exists_timeBoundedAt_comp_le_of_computableInPolyTime
    computableInPolyTime_swapPair
  refine ⟨C, D, c, fun {t k x y} hxy => ?_⟩
  simpa only [swapPair_encPair] using h hxy

/-- **Time-bounded first projection:** `K^{poly}(x) ≤ K^t(x, y) + 2 ⌈log₂ t⌉ + O(1)`. -/
theorem exists_timeBoundedAt_fst_pair_le :
    ∃ C D c : ℕ, ∀ {t k : ℕ} {x y : List Bool},
      timeBoundedAt t (encPair encBits encBits (x, y)) ≤ k →
        timeBoundedAt
          (C * ((2 * t + 1) ^ D * (k + 2 * Nat.clog 2 t + 2) ^ D + 1)) x ≤
          (k + 2 * Nat.clog 2 t + c : ℕ) := by
  obtain ⟨C, D, c, h⟩ := exists_timeBoundedAt_comp_le_of_computableInPolyTime
    ComputableInPolyTime.unframe
  refine ⟨C, D, c, fun {t k x y} hxy => ?_⟩
  simpa only [encPair_apply, encBits_apply, unframe_frame_append] using h hxy

/-- **Time-bounded second projection:** `K^{poly}(y) ≤ K^t(x, y) + 2 ⌈log₂ t⌉ + O(1)`. -/
theorem exists_timeBoundedAt_snd_pair_le :
    ∃ C D c : ℕ, ∀ {t k : ℕ} {x y : List Bool},
      timeBoundedAt t (encPair encBits encBits (x, y)) ≤ k →
        timeBoundedAt
          (C * ((2 * t + 1) ^ D * (k + 2 * Nat.clog 2 t + 2) ^ D + 1)) y ≤
          (k + 2 * Nat.clog 2 t + c : ℕ) := by
  obtain ⟨C, D, c, h⟩ := exists_timeBoundedAt_comp_le_of_computableInPolyTime
    ComputableInPolyTime.dropFrame
  refine ⟨C, D, c, fun {t k x y} hxy => ?_⟩
  simpa only [encPair_apply, encBits_apply, dropFrame_frame_append] using h hxy

/-- **Time-bounded chain rule (upper bound of symmetry of time-bounded information):**
if `K^{t₁}(x) ≤ k` and `K^{t₂}(y | x) ≤ l`, then `encPair encBits encBits (x, y)` has a
description of length at most `k + l + 2 * k.size + 2 * ⌈log₂ (max t₁ t₂)⌉ + O(1)` running
in time polynomial in `max t₁ t₂` and `k + l`. -/
theorem exists_timeBoundedAt_pair_le :
    ∃ C D c : ℕ, ∀ {t₁ t₂ k l : ℕ} {x y : List Bool},
      timeBoundedAt t₁ x ≤ k →
      condTimeBoundedAt t₂ y x ≤ l →
        timeBoundedAt
          (C * ((2 * max t₁ t₂ + 1) ^ D *
            (k + l + 2 * k.size + 2 * Nat.clog 2 (max t₁ t₂) + 3) ^ D + 1))
          (encPair encBits encBits (x, y)) ≤
          (k + l + 2 * k.size + 2 * Nat.clog 2 (max t₁ t₂) + c : ℕ) := by
  let encA : (ℕ × (ℕ × List Bool)) ↪ List Bool :=
    encPair encUnary (encPair encNat encBits)
  let pairEval : (ℕ × (ℕ × List Bool)) × ℕ → List Bool := fun a =>
    let n := a.1.2.1
    let pq := a.1.2.2
    let m := min n pq.length
    let p := pq.take m
    let q := pq.drop m
    (universalTMRunFor p a.2).elim [] fun x =>
      (condUniversalTMRunFor q x a.2).elim [] fun y =>
        encPair encBits encBits (x, y)
  have hPairEval : ComputableInPolyTime pairEval (encPair encA encUnary) encBits := by
    let encIn := encPair encA encUnary
    have ha : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1) encIn encA :=
      ComputableInPolyTime.fst encA encUnary
    have hN : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.2) encIn encUnary :=
      ComputableInPolyTime.snd encA encUnary
    have hnpq : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1.2)
        encIn (encPair encNat encBits) :=
      (ComputableInPolyTime.snd encUnary (encPair encNat encBits)).comp ha
    have hn : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1.2.1)
        encIn encNat :=
      (ComputableInPolyTime.fst encNat encBits).comp hnpq
    have hpq : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1.2.2)
        encIn encBits :=
      (ComputableInPolyTime.snd encNat encBits).comp hnpq
    have hm : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => min a.1.2.1 a.1.2.2.length)
        encIn encUnary := by
      have hlen : ComputableInPolyTime (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1.2.2.length)
          encIn encUnary :=
        ComputableInPolyTime.length_bits.comp hpq
      simpa only [min_comm] using ComputableInPolyTime.binary_min_unary' hlen hn
    have hp : ComputableInPolyTime
        (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1.2.2.take (min a.1.2.1 a.1.2.2.length))
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput hpq hm
    have hq : ComputableInPolyTime
        (fun a : (ℕ × (ℕ × List Bool)) × ℕ => a.1.2.2.drop (min a.1.2.1 a.1.2.2.length))
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hpq hm
    have hrunX := computableInPolyTime_universalTMRunFor.comp (hp.prod hN)
    have hbodyX : ComputableInPolyTime
        (fun r : ((ℕ × (ℕ × List Bool)) × ℕ) × List Bool =>
          (condUniversalTMRunFor (r.1.1.2.2.drop (min r.1.1.2.1 r.1.1.2.2.length)) r.2 r.1.2).elim
            [] fun y => encPair encBits encBits (r.2, y))
        (encPair encIn encBits) encBits := by
      let encMid := encPair encIn encBits
      have hq' := hq.comp (ComputableInPolyTime.fst encIn encBits)
      have hx' := ComputableInPolyTime.snd encIn encBits
      have hN' := hN.comp (ComputableInPolyTime.fst encIn encBits)
      have hrunY := computableInPolyTime_condUniversalTMRunFor.comp
        (hq'.prod (hx'.prod hN'))
      have hbodyY : ComputableInPolyTime
          (fun s : (((ℕ × (ℕ × List Bool)) × ℕ) × List Bool) × List Bool =>
            encPair encBits encBits (s.1.2, s.2))
          (encPair encMid encBits) encBits := by
        have hx'' := hx'.comp (ComputableInPolyTime.fst encMid encBits)
        have hy'' := ComputableInPolyTime.snd encMid encBits
        have hpair := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hx'') hy''
        simpa only [encPair_apply, encBits_apply, Function.comp_apply] using hpair
      exact ComputableInPolyTime.optionElimWithInput hrunY
        (ComputableInPolyTime.const []) hbodyY
    exact ComputableInPolyTime.optionElimWithInput hrunX
      (ComputableInPolyTime.const []) hbodyX
  have hnu : ComputableInPolyTime (fun a : ℕ × (ℕ × List Bool) => a.1) encA encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encNat encBits)
  obtain ⟨C₀, D, hpad⟩ := ComputableInPolyTime.exists_computableInO_pad hPairEval hnu
  obtain ⟨C₁, cSim, htb⟩ := exists_timeBoundedAt_of_computableInO hpad
  refine ⟨C₁ * (C₀ + 1), D, cSim + 2, fun {t₁ t₂ k l x y} hx hy => ?_⟩
  obtain ⟨p, hplen, hpx⟩ := timeBoundedAt_le_natCast_iff.mp hx
  obtain ⟨q, hqlen, hqy⟩ := condTimeBoundedAt_le_natCast_iff.mp hy
  set t := max t₁ t₂
  set e := Nat.clog 2 t
  have ht₁ : t₁ ≤ 2 ^ e := (le_max_left t₁ t₂).trans (Nat.le_pow_clog one_lt_two t)
  have ht₂ : t₂ ≤ 2 ^ e := (le_max_right t₁ t₂).trans (Nat.le_pow_clog one_lt_two t)
  have hrunX : universalTMRunFor p (2 ^ e) = some x :=
    Option.mem_def.mp (universalTMRunFor_mono p ht₁ hpx)
  have hrunY : condUniversalTMRunFor q x (2 ^ e) = some y :=
    Option.mem_def.mp (condUniversalTMRunFor_mono q x ht₂ hqy)
  let a : ℕ × (ℕ × List Bool) := (e, (p.length, p ++ q))
  have hmin : min p.length (p ++ q).length = p.length := by
    rw [List.length_append]
    exact Nat.min_eq_left (Nat.le_add_right _ _)
  have hval : pairEval (a, 2 ^ e) = encPair encBits encBits (x, y) := by
    simp only [pairEval, a, hmin, List.take_left, List.drop_left, hrunX, hrunY, Option.elim_some]
  have hpsize : p.length.size ≤ k.size := Nat.size_le_size hplen
  have hlen : (encA a).length = 2 * e + 1 + (2 * p.length.size + 1 + (p.length + q.length)) := by
    simp only [encA, a, length_encPair, encUnary_apply, List.length_replicate,
      length_encNat_eq_size, encBits_apply, List.length_append]
  have hlen_le : (encA a).length + 1 ≤ k + l + 2 * k.size + 2 * e + 3 := by omega
  have h2e : 2 ^ (D * e) ≤ (2 * t + 1) ^ D := by
    rw [Nat.mul_comm D e, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_clog_two_le t) D
  have hT_le :
      C₁ * (C₀ * 2 ^ (D * e) * ((encA a).length + 1) ^ D + 1) ≤
        C₁ * (C₀ + 1) *
          ((2 * t + 1) ^ D * (k + l + 2 * k.size + 2 * e + 3) ^ D + 1) := by
    have hmul : C₀ * 2 ^ (D * e) * ((encA a).length + 1) ^ D ≤
        (C₀ + 1) * ((2 * t + 1) ^ D * (k + l + 2 * k.size + 2 * e + 3) ^ D) := by
      rw [Nat.mul_assoc C₀]
      exact Nat.mul_le_mul (Nat.le_succ C₀)
        (Nat.mul_le_mul h2e (Nat.pow_le_pow_left hlen_le D))
    calc C₁ * (C₀ * 2 ^ (D * e) * ((encA a).length + 1) ^ D + 1)
        ≤ C₁ * ((C₀ + 1) * ((2 * t + 1) ^ D * (k + l + 2 * k.size + 2 * e + 3) ^ D) +
            (C₀ + 1)) := by gcongr; omega
      _ = C₁ * (C₀ + 1) *
            ((2 * t + 1) ^ D * (k + l + 2 * k.size + 2 * e + 3) ^ D + 1) := by ring
  have hbound := htb a
    (C₁ * (C₀ + 1) * ((2 * t + 1) ^ D * (k + l + 2 * k.size + 2 * e + 3) ^ D + 1)) hT_le
  rw [hval] at hbound
  refine hbound.trans ?_
  exact_mod_cast (by omega : (encA a).length + cSim ≤ k + l + 2 * k.size + 2 * e + (cSim + 2))

/-- **Linear-factor chain upper bound for Levin's `Kt`:** the joint Levin complexity
`Kt(encPair (x, y))` is bounded by a fixed constant multiple of `Kt(x) + Kt(y | x)` plus a
logarithmic overhead in `Kt(x) + Kt(y | x)` and an additive constant. -/
theorem exists_levinKt_pair_le :
    ∃ M c : ℕ, ∀ x y : List Bool,
      levinKtNat (encPair encBits encBits (x, y)) ≤
        M * (levinKtNat x + condLevinKtNat y x) +
          M * Nat.clog 2 (levinKtNat x + condLevinKtNat y x + 1) + c := by
  obtain ⟨C, D, c₀, hchain⟩ := exists_timeBoundedAt_pair_le
  refine ⟨D + 3, C + c₀ + 10 * (D + 1), fun x y => ?_⟩
  obtain ⟨p, s₁, _, hpx, hopt₁⟩ := exists_length_add_clog_eq_levinKtNat x
  obtain ⟨q, s₂, hqy, hopt₂⟩ :=
    condLevinKt_le_natCast_iff.mp (natCast_condLevinKtNat y x).symm.le
  set Kx := levinKtNat x
  set Ky := condLevinKtNat y x
  have hx_tb : timeBoundedAt s₁ x ≤ (p.length : ℕ) :=
    timeBoundedAt_le_natCast_iff.mpr ⟨p, le_rfl, hpx⟩
  have hy_tb : condTimeBoundedAt s₂ y x ≤ (q.length : ℕ) :=
    condTimeBoundedAt_le_natCast_iff.mpr ⟨q, le_rfl, hqy⟩
  set s := max s₁ s₂
  set e := Nat.clog 2 s
  have he_le : e ≤ Nat.clog 2 s₁ + Nat.clog 2 s₂ := by
    rcases le_total s₁ s₂ with h | h
    · dsimp only [e, s]; rw [max_eq_right h]; omega
    · dsimp only [e, s]; rw [max_eq_left h]; omega
  set B := p.length + q.length + 2 * p.length.size + 2 * e + 3
  set T := C * ((2 * s + 1) ^ D * B ^ D + 1)
  have hjoint := hchain hx_tb hy_tb
  have hkt : levinKt (encPair encBits encBits (x, y)) ≤
      ((p.length + q.length + 2 * p.length.size + 2 * e + c₀ + Nat.clog 2 T : ℕ) : ℕ∞) := by
    refine (levinKt_le_timeBoundedAt_add T _).trans ?_
    rw [Nat.cast_add]
    exact add_le_add_left hjoint _
  have hktNat : levinKtNat (encPair encBits encBits (x, y)) ≤
      p.length + q.length + 2 * p.length.size + 2 * e + c₀ + Nat.clog 2 T :=
    levinKtNat_le_iff.mpr hkt
  have hpsize_le : p.length.size ≤ Nat.clog 2 (Kx + Ky + 1) + 1 := by
    have h1 : p.length < 2 ^ (Nat.clog 2 (Kx + Ky + 1) + 1) := by
      have hle : p.length ≤ Kx + Ky := by omega
      have hpow : Kx + Ky + 1 ≤ 2 ^ Nat.clog 2 (Kx + Ky + 1) :=
        Nat.le_pow_clog one_lt_two _
      have : 2 ^ Nat.clog 2 (Kx + Ky + 1) ≤ 2 ^ (Nat.clog 2 (Kx + Ky + 1) + 1) :=
        Nat.pow_le_pow_right two_pos (Nat.le_succ _)
      omega
    exact Nat.size_le.mpr h1
  have hB_le : B ≤ 5 * (Kx + Ky + 1) := by
    have hps : p.length.size ≤ p.length := Nat.size_le_self _
    omega
  have h2s_le : 2 * s + 1 ≤ 2 ^ (e + 2) := by
    have hs : s ≤ 2 ^ e := Nat.le_pow_clog one_lt_two s
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    calc 2 * s + 1 ≤ 2 * 2 ^ e + 2 ^ e := by omega
      _ ≤ 4 * 2 ^ e := by omega
      _ = 2 ^ (e + 2) := by rw [pow_add]; ring
  have hB_pow : B ≤ 2 ^ (Nat.clog 2 (Kx + Ky + 1) + 3) := by
    have hpow : Kx + Ky + 1 ≤ 2 ^ Nat.clog 2 (Kx + Ky + 1) :=
      Nat.le_pow_clog one_lt_two _
    calc B ≤ 5 * (Kx + Ky + 1) := hB_le
      _ ≤ 8 * 2 ^ Nat.clog 2 (Kx + Ky + 1) := by omega
      _ = 2 ^ (Nat.clog 2 (Kx + Ky + 1) + 3) := by rw [pow_add]; ring
  have hT_pow : T ≤ 2 ^ (C + D * (e + 2) + D * (Nat.clog 2 (Kx + Ky + 1) + 3) + 1) := by
    have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have hA : (2 * s + 1) ^ D ≤ 2 ^ (D * (e + 2)) := by
      rw [Nat.mul_comm D, pow_mul]
      exact Nat.pow_le_pow_left h2s_le D
    have hBp : B ^ D ≤ 2 ^ (D * (Nat.clog 2 (Kx + Ky + 1) + 3)) := by
      rw [Nat.mul_comm D, pow_mul]
      exact Nat.pow_le_pow_left hB_pow D
    have hprod : (2 * s + 1) ^ D * B ^ D ≤
        2 ^ (D * (e + 2) + D * (Nat.clog 2 (Kx + Ky + 1) + 3)) := by
      rw [pow_add]
      exact Nat.mul_le_mul hA hBp
    have h1 : 1 ≤ 2 ^ (D * (e + 2) + D * (Nat.clog 2 (Kx + Ky + 1) + 3)) := Nat.one_le_two_pow
    calc T = C * ((2 * s + 1) ^ D * B ^ D + 1) := rfl
      _ ≤ 2 ^ C * (2 * 2 ^ (D * (e + 2) + D * (Nat.clog 2 (Kx + Ky + 1) + 3))) := by
          exact Nat.mul_le_mul hC (by omega)
      _ = 2 ^ (C + D * (e + 2) + D * (Nat.clog 2 (Kx + Ky + 1) + 3) + 1) := by
          rw [pow_add, pow_add, pow_add]; ring
  have hclogT : Nat.clog 2 T ≤ C + D * (e + 2) + D * (Nat.clog 2 (Kx + Ky + 1) + 3) + 1 :=
    Nat.clog_le_of_le_pow hT_pow
  have hpqe : p.length + q.length + e ≤ Kx + Ky := by omega
  have he_sum : e ≤ Kx + Ky := by omega
  have hlin : (D + 2) * e ≤ (D + 2) * (Kx + Ky) := Nat.mul_le_mul_left _ he_sum
  have hlin2 : (D + 2) * Nat.clog 2 (Kx + Ky + 1) ≤ (D + 3) * Nat.clog 2 (Kx + Ky + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **Circuit-to-Kolmogorov compression theorem (`MCSP` → `K^t`):**
every truth table `T : BitString (2 ^ n)` computable by a De Morgan circuit of size at most `s`
admits a binary description of length at most `certLength n s + 4 * n + 2 * s + O(1)` that outputs
`List.ofFn T` in time polynomial in `2 ^ n` and `s`. -/
theorem exists_timeBoundedAt_truthTable_le_of_mem_MCSP :
    ∃ C D c : ℕ, ∀ (n s : ℕ) (T : BitString (2 ^ n)),
      (⟨n, T, s⟩ : MCSP.Instance) ∈ MCSP →
        timeBoundedAt
          (C * ((2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D + 1))
          (List.ofFn T) ≤
          (certLength n s + 4 * n + 2 * s + c : ℕ) := by
  let encA : ((ℕ × ℕ) × List Bool) ↪ List Bool :=
    encPair (encPair encUnary encUnary) encBits
  let renderTable : ((ℕ × ℕ) × List Bool) × ℕ → List Bool := fun a =>
    let n := a.1.1.1
    let s := a.1.1.2
    let w := a.1.2
    let m := min n (Nat.log 2 a.2)
    (BitString.enumList m).map fun y => MCSP.evalCertificate n s w y
  have hRender : ComputableInPolyTime renderTable (encPair encA encUnary) encBits := by
    let encIn := encPair encA encUnary
    have ha : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => a.1) encIn encA :=
      ComputableInPolyTime.fst encA encUnary
    have hN : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => a.2) encIn encUnary :=
      ComputableInPolyTime.snd encA encUnary
    have hns : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => a.1.1)
        encIn (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp ha
    have hn : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => a.1.1.1) encIn encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp hns
    have hs : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => a.1.1.2) encIn encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp hns
    have hw : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => a.1.2) encIn encBits :=
      (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp ha
    have hlogN : ComputableInPolyTime (fun a : ((ℕ × ℕ) × List Bool) × ℕ => Nat.log 2 a.2)
        encIn encUnary :=
      ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hN)
    have hm : ComputableInPolyTime
        (fun a : ((ℕ × ℕ) × List Bool) × ℕ => min a.1.1.1 (Nat.log 2 a.2)) encIn encUnary := by
      simpa only [Nat.min_def] using
        ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' hn hlogN) hn hlogN
    have hsize : PolynomiallyBounded (fun L => 2 * (L + 1) ^ 2) := by fun_prop
    have hbudget (a : ((ℕ × ℕ) × List Bool) × ℕ) :
        2 ^ min a.1.1.1 (Nat.log 2 a.2) * (2 * min a.1.1.1 (Nat.log 2 a.2) + 1) ≤
          2 * ((encIn a).length + 1) ^ 2 := by
      have hNle : a.2 ≤ (encIn a).length := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hpow : 2 ^ min a.1.1.1 (Nat.log 2 a.2) ≤ a.2 + 1 :=
        (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _)).trans
          (Nat.pow_log_le_add_one 2 a.2)
      have hlin : 2 * min a.1.1.1 (Nat.log 2 a.2) + 1 ≤ 2 * (a.2 + 1) := by
        have h1 : min a.1.1.1 (Nat.log 2 a.2) ≤ Nat.log 2 a.2 := Nat.min_le_right _ _
        have h2 : Nat.log 2 a.2 ≤ a.2 := Nat.log_le_self 2 a.2
        omega
      calc 2 ^ min a.1.1.1 (Nat.log 2 a.2) * (2 * min a.1.1.1 (Nat.log 2 a.2) + 1)
          ≤ (a.2 + 1) * (2 * (a.2 + 1)) := Nat.mul_le_mul hpow hlin
        _ = 2 * (a.2 + 1) ^ 2 := by ring
        _ ≤ 2 * ((encIn a).length + 1) ^ 2 := by gcongr
    have henum : ComputableInPolyTime
        (fun a : ((ℕ × ℕ) × List Bool) × ℕ => BitString.enumList (min a.1.1.1 (Nat.log 2 a.2)))
        encIn (encList encBits) :=
      ComputableInPolyTime.bitsEnumList hm hsize hbudget
    have heval : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool =>
          MCSP.evalCertificate p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)
        (encPair encIn encBits) encBool :=
      MCSP.computableInPolyTime_evalCertificate
        (hn.comp (ComputableInPolyTime.fst encIn encBits))
        (hs.comp (ComputableInPolyTime.fst encIn encBits))
        (hw.comp (ComputableInPolyTime.fst encIn encBits))
        (ComputableInPolyTime.snd encIn encBits)
    have hmap : ComputableInPolyTime renderTable encIn (encList encBool) :=
      ComputableInPolyTime.mapWithInput henum heval
    exact (bits_encList_polyTime encBool).2.comp hmap
  have hnu : ComputableInPolyTime (fun a : (ℕ × ℕ) × List Bool => a.1.1) encA encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  obtain ⟨C₀, D, hpad⟩ := ComputableInPolyTime.exists_computableInO_pad hRender hnu
  obtain ⟨C₁, cSim, htb⟩ := exists_timeBoundedAt_of_computableInO hpad
  refine ⟨C₁ * (C₀ + 1), D, cSim + 3, fun n s T hT => ?_⟩
  obtain ⟨Ccirc, hcomp, hCsize⟩ := MCSP.mem_iff_exists_circuit.mp hT
  dsimp only at Ccirc hcomp hCsize
  obtain ⟨w, hwlen, -, hweval⟩ := MCSP.exists_validCertificate_of_circuit Ccirc hCsize
  have hmin : min n (Nat.log 2 (2 ^ n)) = n := by rw [Nat.log_pow one_lt_two, min_self]
  have hval : renderTable (((n, s), w), 2 ^ n) = List.ofFn T := by
    dsimp only [renderTable]
    rw [hmin, BitString.enumList_eq_ofFn, List.map_ofFn]
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    have h1 := hweval ((BitString.equivFin n).symm i)
    have h2 := Circuit.computes_single_iff.mp hcomp ((BitString.equivFin n).symm i)
    rw [Function.comp_apply, h1, h2]
    simp only [MCSP.Instance.function, MCSP.truthTable_symm_apply, Equiv.apply_symm_apply]
  have hlen : (encA ((n, s), w)).length = 4 * n + 2 * s + 3 + certLength n s := by
    simp only [encA, length_encPair, encUnary_apply, List.length_replicate, encBits_apply, hwlen]
    omega
  have h2n : 2 ^ (D * n) = (2 ^ n) ^ D := by
    rw [Nat.mul_comm D n, pow_mul]
  have hT_le :
      C₁ * (C₀ * 2 ^ (D * n) * ((encA ((n, s), w)).length + 1) ^ D + 1) ≤
        C₁ * (C₀ + 1) * ((2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D + 1) := by
    rw [h2n, show (encA ((n, s), w)).length + 1 = certLength n s + 4 * n + 2 * s + 4 by omega]
    have hmul : C₀ * (2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D ≤
        (C₀ + 1) * ((2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D) := by
      rw [Nat.mul_assoc C₀]
      exact Nat.mul_le_mul_right _ (Nat.le_succ C₀)
    calc C₁ * (C₀ * (2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D + 1)
        ≤ C₁ * ((C₀ + 1) * ((2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D) +
            (C₀ + 1)) := by gcongr; omega
      _ = C₁ * (C₀ + 1) *
            ((2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D + 1) := by ring
  have hbound := htb ((n, s), w)
    (C₁ * (C₀ + 1) * ((2 ^ n) ^ D * (certLength n s + 4 * n + 2 * s + 4) ^ D + 1)) hT_le
  rw [hval] at hbound
  refine hbound.trans ?_
  exact_mod_cast (by omega :
    (encA ((n, s), w)).length + cSim ≤ certLength n s + 4 * n + 2 * s + (cSim + 3))

/-- **Circuit-to-Levin-`Kt` compression theorem (`MCSP` → `Kt`):**
every truth table of a Boolean function on `n` inputs computable by a circuit of size at most `s`
has Levin complexity bounded by `certLength n s + O(n + s + log(certLength n s + 1))`. -/
theorem exists_levinKt_truthTable_le_of_mem_MCSP :
    ∃ D c : ℕ, ∀ (n s : ℕ) (T : BitString (2 ^ n)),
      (⟨n, T, s⟩ : MCSP.Instance) ∈ MCSP →
        levinKt (List.ofFn T) ≤
          (certLength n s + (D + 4) * n + 2 * s +
            D * Nat.clog 2 (certLength n s + 4 * n + 2 * s + 4) + c : ℕ) := by
  obtain ⟨C, D, c₀, hM⟩ := exists_timeBoundedAt_truthTable_le_of_mem_MCSP
  refine ⟨D, c₀ + C + 1, fun n s T hT => ?_⟩
  set B := certLength n s + 4 * n + 2 * s + 4
  set step := C * ((2 ^ n) ^ D * B ^ D + 1)
  have htb := hM n s T hT
  have hBpow : B ^ D ≤ 2 ^ (D * Nat.clog 2 B) := by
    rw [Nat.mul_comm D, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two B) D
  have h2nD : (2 ^ n) ^ D = 2 ^ (D * n) := by rw [← pow_mul, Nat.mul_comm n D]
  have hstep_le : step ≤ 2 ^ (C + D * n + D * Nat.clog 2 B + 1) := by
    have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have hprod : (2 ^ n) ^ D * B ^ D ≤ 2 ^ (D * n + D * Nat.clog 2 B) := by
      rw [h2nD, pow_add]
      exact Nat.mul_le_mul_left _ hBpow
    have h1 : 1 ≤ 2 ^ (D * n + D * Nat.clog 2 B) := Nat.one_le_two_pow
    calc step = C * ((2 ^ n) ^ D * B ^ D + 1) := rfl
      _ ≤ 2 ^ C * (2 * 2 ^ (D * n + D * Nat.clog 2 B)) := Nat.mul_le_mul hC (by omega)
      _ = 2 ^ (C + D * n + D * Nat.clog 2 B + 1) := by rw [pow_add, pow_add, pow_add]; ring
  have hclog : Nat.clog 2 step ≤ C + D * n + D * Nat.clog 2 B + 1 :=
    Nat.clog_le_of_le_pow hstep_le
  refine (levinKt_le_timeBoundedAt_add step (List.ofFn T)).trans ?_
  have hsum : timeBoundedAt step (List.ofFn T) + Nat.clog 2 step ≤
      ((certLength n s + 4 * n + 2 * s + c₀ + Nat.clog 2 step : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact add_le_add_left htb _
  refine hsum.trans ?_
  exact_mod_cast (by nlinarith :
    certLength n s + 4 * n + 2 * s + c₀ + Nat.clog 2 step ≤
      certLength n s + (D + 4) * n + 2 * s + D * Nat.clog 2 B + (c₀ + C + 1))

/-- **Logarithmic `K^t` complexity of unary polynomial-time sequences:**
for any sequence `R : ℕ → List Bool` computable in polynomial time from `n` in unary, every output
`R n` has `K^t(R n) ≤ n.size + O(1)` once `t(|R n|)` exceeds a fixed polynomial in `n`. -/
theorem exists_timeBounded_of_computableInPolyTime_unary
    {R : ℕ → List Bool} (hR : ComputableInPolyTime R encUnary encBits) :
    ∃ C D c : ℕ, ∀ (n : ℕ) (t : ℕ → ℕ),
      C * ((2 * n + 1) ^ D * (n.size + 1) ^ D + 1) ≤ t (R n).length →
        timeBounded t (R n) ≤ (n.size + c : ℕ) := by
  let f : ℕ × ℕ → List Bool := fun a => R (min a.1 a.2)
  have hf : ComputableInPolyTime f (encPair encNat encUnary) encBits := by
    have hmin : ComputableInPolyTime (fun a : ℕ × ℕ => min a.1 a.2)
        (encPair encNat encUnary) encUnary := by
      simpa only [min_comm] using
        ComputableInPolyTime.binary_min_unary'
          (ComputableInPolyTime.snd encNat encUnary)
          (ComputableInPolyTime.fst encNat encUnary)
    exact hR.comp hmin
  have hnu : ComputableInPolyTime Nat.size encNat encUnary :=
    ComputableInPolyTime.binary_size
  obtain ⟨C₀, D, hpad⟩ := ComputableInPolyTime.exists_computableInO_pad hf hnu
  obtain ⟨C₁, cSim, htb⟩ := exists_timeBoundedAt_of_computableInO hpad
  refine ⟨C₁ * (C₀ + 1), D, cSim, fun n t ht => ?_⟩
  have hmin : min n (2 ^ n.size) = n := Nat.min_eq_left (Nat.lt_size_self n).le
  have hval : f (n, 2 ^ n.size) = R n := by simp only [f, hmin]
  have h2size : 2 ^ n.size ≤ 2 * n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hpos : 0 < n.size := Nat.size_pos.mpr hn
      have hpred : 2 ^ (n.size - 1) ≤ n := Nat.size_le.not.mp (by omega) |> not_lt.mp
      calc 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
        _ ≤ 2 * n + 1 := by omega
  have h2D : 2 ^ (D * n.size) ≤ (2 * n + 1) ^ D := by
    rw [Nat.mul_comm D, pow_mul]
    exact Nat.pow_le_pow_left h2size D
  have hT_le :
      C₁ * (C₀ * 2 ^ (D * n.size) * ((encNat n).length + 1) ^ D + 1) ≤ t (R n).length := by
    rw [length_encNat_eq_size]
    have hmul : C₀ * 2 ^ (D * n.size) * (n.size + 1) ^ D ≤
        (C₀ + 1) * ((2 * n + 1) ^ D * (n.size + 1) ^ D) := by
      rw [Nat.mul_assoc C₀]
      exact Nat.mul_le_mul (Nat.le_succ C₀) (Nat.mul_le_mul_right _ h2D)
    calc C₁ * (C₀ * 2 ^ (D * n.size) * (n.size + 1) ^ D + 1)
        ≤ C₁ * ((C₀ + 1) * ((2 * n + 1) ^ D * (n.size + 1) ^ D) + (C₀ + 1)) := by
          gcongr; omega
      _ = C₁ * (C₀ + 1) * ((2 * n + 1) ^ D * (n.size + 1) ^ D + 1) := by ring
      _ ≤ t (R n).length := ht
  have hbound := htb n (t (R n).length) hT_le
  rw [hval, length_encNat_eq_size] at hbound
  exact hbound

/-! ### Finite-time heavy-fiber counting and time-bounded algorithmic information -/

private theorem finite_ncard_setOf_timeBoundedAt_le_lt (t k : ℕ) :
    {z : List Bool | timeBoundedAt t z ≤ k}.Finite ∧
      {z : List Bool | timeBoundedAt t z ≤ k}.ncard < 2 ^ (k + 1) := by
  rw [← Set.encard_lt_coe_iff_finite_ncard_lt]
  exact_mod_cast encard_setOf_timeBoundedAt_le_lt Function.injective_id t k

/-- Only finitely many strings `v` satisfy `K^t(x, v) ≤ k`. -/
theorem finite_setOf_timeBoundedAt_pair_le (t k : ℕ) (x : List Bool) :
    {v : List Bool | timeBoundedAt t (encPair encBits encBits (x, v)) ≤ k}.Finite := by
  have h := encard_setOf_timeBoundedAt_le_lt
    (enc := fun v : List Bool => encPair encBits encBits (x, v))
    (fun v₁ v₂ hv => (Prod.ext_iff.mp ((encPair encBits encBits).injective hv)).2) t k
  exact (Set.encard_lt_coe_iff_finite_ncard_lt.mp (by exact_mod_cast h)).1

/-- Fewer than `2 ^ (k + 1)` strings `v` satisfy `K^t(x, v) ≤ k`. -/
theorem ncard_setOf_timeBoundedAt_pair_le_lt (t k : ℕ) (x : List Bool) :
    {v : List Bool | timeBoundedAt t (encPair encBits encBits (x, v)) ≤ k}.ncard < 2 ^ (k + 1) := by
  have h := encard_setOf_timeBoundedAt_le_lt
    (enc := fun v : List Bool => encPair encBits encBits (x, v))
    (fun v₁ v₂ hv => (Prod.ext_iff.mp ((encPair encBits encBits).injective hv)).2) t k
  exact (Set.encard_lt_coe_iff_finite_ncard_lt.mp (by exact_mod_cast h)).2

private theorem ncard_setOf_timeBoundedAt_pair_le_eq (t k : ℕ) (u : List Bool) :
    {v : List Bool | timeBoundedAt t (encPair encBits encBits (u, v)) ≤ k}.ncard =
      {z ∈ {z : List Bool | timeBoundedAt t z ≤ k ∧ ∃ a b, z = encPair encBits encBits (a, b)} |
        unframe z = u}.ncard := by
  have hinj : Function.Injective (fun v : List Bool => encPair encBits encBits (u, v)) :=
    fun v₁ v₂ h => (Prod.ext_iff.mp ((encPair encBits encBits).injective h)).2
  rw [← Set.ncard_image_of_injective _ hinj]
  refine congrArg Set.ncard (Set.ext fun z => ?_)
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨hv, u, v, rfl⟩, by simp only [encPair_apply, encBits_apply, unframe_frame_append]⟩
  · rintro ⟨⟨hz, a, b, rfl⟩, hu⟩
    simp only [encPair_apply, encBits_apply, unframe_frame_append] at hu
    subst hu
    exact ⟨b, hz, rfl⟩

/-- **Time-bounded heavy-fiber counting:** for every `t k l : ℕ`, fewer than `2 ^ (k + 1 - l)`
strings `u` have at least `2 ^ l` partners `v` with `K^t(encPair (u, v)) ≤ k`. -/
theorem two_pow_mul_ncard_setOf_two_pow_le_ncard_timeBoundedAt_lt (t k l : ℕ) :
    2 ^ l *
      {u : List Bool |
        2 ^ l ≤
          {v : List Bool | timeBoundedAt t (encPair encBits encBits (u, v)) ≤ k}.ncard}.ncard <
      2 ^ (k + 1) := by
  simp only [ncard_setOf_timeBoundedAt_pair_le_eq]
  have hT := finite_ncard_setOf_timeBoundedAt_le_lt t k
  set S : Set (List Bool) :=
    {z : List Bool | timeBoundedAt t z ≤ k ∧ ∃ a b, z = encPair encBits encBits (a, b)}
  have hSfin : S.Finite := hT.1.subset fun _ hz => hz.1
  have hScard : S.ncard < 2 ^ (k + 1) :=
    (Set.ncard_le_ncard (s := S) (t := {z : List Bool | timeBoundedAt t z ≤ k})
      (fun _ hz => hz.1) hT.1).trans_lt hT.2
  exact (Set.mul_ncard_setOf_le_ncard_fiber_le hSfin unframe (2 ^ l)).trans_lt hScard

/-- Under an injective encoding, fewer than `2 ^ (k + 1)` objects have Levin complexity at most
`k`. -/
theorem encard_setOf_levinKt_le_lt {α : Type*} {enc : α → List Bool} (henc : enc.Injective)
    (k : ℕ) : {a | levinKt (enc a) ≤ k}.encard < 2 ^ (k + 1) :=
  (Set.encard_le_encard fun _ ha => (plain_le_levinKt _).trans ha).trans_lt
    (universalTM.encard_setOf_ecomplexity_le_lt henc k)

/-- Fewer than `2 ^ (k + 1)` elements of a finite type have Levin complexity at most `k`. -/
theorem card_filter_levinKt_le_lt {α : Type*} [Fintype α] {enc : α → List Bool}
    (henc : enc.Injective) (k : ℕ) :
    (Finset.univ.filter fun a => levinKt (enc a) ≤ k).card < 2 ^ (k + 1) := by
  have h := encard_setOf_levinKt_le_lt henc k
  rw [← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- **Levin `Kt` heavy-fiber counting:** fewer than `2 ^ (k + 1 - l)` strings `u` have at least
`2 ^ l` partners `v` with `Kt(encPair (u, v)) ≤ k`. -/
theorem two_pow_mul_ncard_setOf_two_pow_le_ncard_levinKt_lt (k l : ℕ) :
    2 ^ l *
      {u : List Bool |
        2 ^ l ≤ {v : List Bool | levinKt (encPair encBits encBits (u, v)) ≤ k}.ncard}.ncard <
      2 ^ (k + 1) := by
  have hT : {z : List Bool | levinKt z ≤ k}.Finite ∧
      {z : List Bool | levinKt z ≤ k}.ncard < 2 ^ (k + 1) := by
    rw [← Set.encard_lt_coe_iff_finite_ncard_lt]
    exact_mod_cast encard_setOf_levinKt_le_lt Function.injective_id k
  set S : Set (List Bool) :=
    {z : List Bool | levinKt z ≤ k ∧ ∃ a b, z = encPair encBits encBits (a, b)}
  have hSfin : S.Finite := hT.1.subset fun _ hz => hz.1
  have hScard : S.ncard < 2 ^ (k + 1) :=
    (Set.ncard_le_ncard (s := S) (t := {z : List Bool | levinKt z ≤ k})
      (fun _ hz => hz.1) hT.1).trans_lt hT.2
  have hfiber (u : List Bool) :
      {v : List Bool | levinKt (encPair encBits encBits (u, v)) ≤ k}.ncard =
        {z ∈ S | unframe z = u}.ncard := by
    have hinj : Function.Injective (fun v : List Bool => encPair encBits encBits (u, v)) :=
      fun _ _ h => (Prod.ext_iff.mp ((encPair encBits encBits).injective h)).2
    rw [← Set.ncard_image_of_injective _ hinj]
    refine congrArg Set.ncard (Set.ext fun z => ?_)
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨hv, u, v, rfl⟩, by simp only [encPair_apply, encBits_apply, unframe_frame_append]⟩
    · rintro ⟨⟨hz, a, b, rfl⟩, hu⟩
      simp only [encPair_apply, encBits_apply, unframe_frame_append] at hu
      subst hu
      exact ⟨b, hz, rfl⟩
  simp only [hfiber]
  exact (Set.mul_ncard_setOf_le_ncard_fiber_le hSfin unframe (2 ^ l)).trans_lt hScard

/-- **Time-bounded algorithmic information** `I^t(x : y) = K^t(y) - K^t(y | x)` in `x` about `y`
at time function `t`. -/
noncomputable def timeBoundedInformation (t : ℕ → ℕ) (x y : List Bool) : ℤ :=
  (timeBoundedNat t y : ℤ) - (condTimeBoundedNat t y x : ℤ)

/-- **Approximate symmetry of time-bounded algorithmic information:**
whenever both `(x, y)` and `(y, x)` satisfy two-sided time-bounded chain bounds with slack `Δ`,
and `K^t(encPair (x, y))` agrees with `K^t(encPair (y, x))` up to `δSwap`, then
`I^t(x : y)` agrees with `K^t(x) + K^t(y) - K^t(x, y)` within `Δ` and satisfies approximate
symmetry `|I^t(x : y) - I^t(y : x)| ≤ 2 * Δ + δSwap`. -/
theorem abs_timeBoundedInformation_sub_le_of_chain_bounds {t : ℕ → ℕ} {x y : List Bool}
    {Δ δSwap : ℕ}
    (hxy : |(timeBoundedNat t (encPair encBits encBits (x, y)) : ℤ) -
      timeBoundedNat t x - condTimeBoundedNat t y x| ≤ Δ)
    (hyx : |(timeBoundedNat t (encPair encBits encBits (y, x)) : ℤ) -
      timeBoundedNat t y - condTimeBoundedNat t x y| ≤ Δ)
    (hswap : |(timeBoundedNat t (encPair encBits encBits (x, y)) : ℤ) -
      timeBoundedNat t (encPair encBits encBits (y, x))| ≤ δSwap) :
    |timeBoundedInformation t x y -
      ((timeBoundedNat t x : ℤ) + timeBoundedNat t y -
        timeBoundedNat t (encPair encBits encBits (x, y)))| ≤ Δ ∧
    |timeBoundedInformation t x y - timeBoundedInformation t y x| ≤ 2 * Δ + δSwap := by
  rw [abs_le] at hxy hyx hswap
  constructor
  · rw [abs_le, timeBoundedInformation]
    omega
  · rw [abs_le, timeBoundedInformation, timeBoundedInformation]
    omega

end TimeBoundedCompression

/-! ## : Errorless heuristic schemes on uniform distributions -/

section ErrorlessHeuristics

/-- A per-length **errorless heuristic** for a promise problem `Q` on bitstrings of length `n`
with failure rate at most `δ`: returning `some true` never contradicts `Q.no`, returning
`some false` never contradicts `Q.yes`, and at most a `δ` fraction of `BitString n` receives
`none` ("don't know"). -/
structure IsErrorlessHeuristicOn (Q : PromiseProblem (List Bool)) (n : ℕ) (δ : ℝ)
    (H : List Bool → Option Bool) : Prop where
  /-- Answering `some true` is never wrong on a no-instance of length `n`. -/
  no_false_positive : ∀ x : BitString n, List.ofFn x ∈ Q.no → H (List.ofFn x) ≠ some true
  /-- Answering `some false` is never wrong on a yes-instance of length `n`. -/
  no_false_negative : ∀ x : BitString n, List.ofFn x ∈ Q.yes → H (List.ofFn x) ≠ some false
  /-- At most a `δ` fraction of inputs of length `n` receive `none`. -/
  unknown_rate_le :
    (((Finset.univ.filter fun x : BitString n => H (List.ofFn x) = none).card : ℝ) /
      (2 : ℝ) ^ n) ≤ δ

/-- An asymptotic **errorless heuristic scheme** for `Q` at failure-rate schedule `δ : ℕ → ℝ`:
for all sufficiently large `n`, `H` is an errorless heuristic on `{0, 1}^n` with failure rate at
most `δ n`. -/
def ErrorlessHeuristicScheme (Q : PromiseProblem (List Bool)) (δ : ℕ → ℝ)
    (H : List Bool → Option Bool) : Prop :=
  ∀ᶠ n in atTop, IsErrorlessHeuristicOn Q n (δ n) H

/-- Promise problems admitting a polynomial-time errorless heuristic scheme with unknown rate at
most `δ n`. -/
def InAvgPAt (δ : ℕ → ℝ) (Q : PromiseProblem (List Bool)) : Prop :=
  ∃ H : List Bool → Option Bool,
    ComputableInPolyTime H encBits (encOption encBool) ∧
    ErrorlessHeuristicScheme Q δ H

/-- **`AvgP` (errorless heuristic schemes on the uniform distribution):** for every positive
polynomial `p`, `Q` admits a deterministic polynomial-time errorless heuristic whose unknown rate
on `{0, 1}^n` is eventually at most `1 / p(n)`. -/
def InAvgP (Q : PromiseProblem (List Bool)) : Prop :=
  ∀ p : Polynomial ℕ, (∀ n, 0 < p.eval n) →
    InAvgPAt (fun n => 1 / ((p.eval n : ℕ) : ℝ)) Q

/-- Relaxing the failure-rate bound preserves `IsErrorlessHeuristicOn`. -/
theorem IsErrorlessHeuristicOn.mono {Q : PromiseProblem (List Bool)} {n : ℕ} {δ₁ δ₂ : ℝ}
    {H : List Bool → Option Bool} (hH : IsErrorlessHeuristicOn Q n δ₁ H) (hδ : δ₁ ≤ δ₂) :
    IsErrorlessHeuristicOn Q n δ₂ H where
  no_false_positive := hH.no_false_positive
  no_false_negative := hH.no_false_negative
  unknown_rate_le := hH.unknown_rate_le.trans hδ

/-- Narrowing a promise preserves `IsErrorlessHeuristicOn`. -/
theorem IsErrorlessHeuristicOn.of_subset {Q₁ Q₂ : PromiseProblem (List Bool)} {n : ℕ} {δ : ℝ}
    {H : List Bool → Option Bool} (hH : IsErrorlessHeuristicOn Q₂ n δ H)
    (hyes : Q₁.yes ⊆ Q₂.yes) (hno : Q₁.no ⊆ Q₂.no) :
    IsErrorlessHeuristicOn Q₁ n δ H where
  no_false_positive x hx := hH.no_false_positive x (hno hx)
  no_false_negative x hx := hH.no_false_negative x (hyes hx)
  unknown_rate_le := hH.unknown_rate_le

/-- Negating the Boolean output of an errorless heuristic solves the complement promise problem
with the same failure rate. -/
theorem IsErrorlessHeuristicOn.compl {Q : PromiseProblem (List Bool)} {n : ℕ} {δ : ℝ}
    {H : List Bool → Option Bool} (hH : IsErrorlessHeuristicOn Q n δ H) :
    IsErrorlessHeuristicOn Qᶜ n δ (fun x => (H x).map Bool.not) where
  no_false_positive x hx h := by
    obtain ⟨b, hb, hnb⟩ := Option.map_eq_some_iff.mp h
    cases b
    · exact hH.no_false_negative x hx hb
    · exact Bool.noConfusion hnb
  no_false_negative x hx h := by
    obtain ⟨b, hb, hnb⟩ := Option.map_eq_some_iff.mp h
    cases b
    · exact Bool.noConfusion hnb
    · exact hH.no_false_positive x hx hb
  unknown_rate_le := by
    have heq : (Finset.univ.filter fun x : BitString n =>
        (H (List.ofFn x)).map Bool.not = none) =
      Finset.univ.filter fun x : BitString n => H (List.ofFn x) = none := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.map_eq_none_iff]
    rw [heq]
    exact hH.unknown_rate_le

/-- Any exact solver `f` for `Q` lifts to an errorless heuristic with zero unknown rate. -/
theorem isErrorlessHeuristicOn_some_of_solvedBy {Q : PromiseProblem (List Bool)}
    {f : List Bool → Bool} (hf : Q.SolvedBy f) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsErrorlessHeuristicOn Q n δ (fun x => some (f x)) where
  no_false_positive x hx h := by
    have h1 := Option.some.inj h
    have h2 := hf.2 _ hx
    exact Bool.noConfusion (h2.symm.trans h1)
  no_false_negative x hx h := by
    have h1 := Option.some.inj h
    have h2 := hf.1 _ hx
    exact Bool.noConfusion (h2.symm.trans h1)
  unknown_rate_le := by simp [hδ]

/-- Every promise problem in `PromiseP encBits` belongs to `InAvgP`. -/
theorem mem_InAvgP_of_mem_PromiseP {Q : PromiseProblem (List Bool)} (hQ : Q ∈ PromiseP encBits) :
    InAvgP Q := by
  obtain ⟨f, hf, hsol⟩ := mem_PromiseP_iff.mp hQ
  intro p hp
  refine ⟨fun x => some (f x), (ComputableInPolyTime.optionSome encBool).comp hf,
    Eventually.of_forall fun n => isErrorlessHeuristicOn_some_of_solvedBy hsol n ?_⟩
  positivity

/-- **Exact bridge from `Cslib.MCSP.IsZeroErrorDecider` to `IsErrorlessHeuristicOn`:**
a zero-error decider for `MCSP[s]` at unknown fraction `1 / k` (`k > 0`) is an errorless
heuristic for `GapMCSP[s, s]` at length `2 ^ n` with unknown rate at most `1 / k`. -/
theorem isErrorlessHeuristicOn_gapMCSP_of_isZeroErrorDecider {s : ℕ → ℕ} {n k : ℕ} (hk : 0 < k)
    {D : BitString (2 ^ n) → Option Bool} (hD : IsZeroErrorDecider s n k D) :
    IsErrorlessHeuristicOn (GapMCSP s s fun _ => le_rfl) (2 ^ n) (1 / (k : ℝ))
      (fun w => D (BitString.ofList (2 ^ n) w)) where
  no_false_positive T hT heq := by
    rw [BitString.ofList_ofFn] at heq
    have hmem := (hD.correct T true heq).mp rfl
    exact Set.disjoint_left.mp (GapMCSP.disjoint_yesSet_noSet fun _ => le_rfl) hmem hT
  no_false_negative T hT heq := by
    rw [BitString.ofList_ofFn] at heq
    have hnot := (hD.correct T false heq).not.mp Bool.false_ne_true
    exact hnot hT
  unknown_rate_le := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hcard :
        (Finset.univ.filter fun T : BitString (2 ^ n) =>
          D (BitString.ofList (2 ^ n) (List.ofFn T)) = none).card =
        (Finset.univ.filter fun T : BitString (2 ^ n) => D T = none).card := by
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.ofList_ofFn]
    rw [hcard, div_le_div_iff₀ (by positivity) hkR, one_mul, mul_comm]
    exact_mod_cast hD.card_unknown_le

/-- **Converse bridge from `IsErrorlessHeuristicOn` to `Cslib.MCSP.IsZeroErrorDecider`:**
an errorless heuristic for `GapMCSP[s, s]` at truth-table length `2 ^ n` with unknown rate
at most `1 / k` yields an `IsZeroErrorDecider s n k`. -/
theorem isZeroErrorDecider_of_isErrorlessHeuristicOn_gapMCSP {s : ℕ → ℕ} {n k : ℕ} (hk : 0 < k)
    {H : List Bool → Option Bool}
    (hH : IsErrorlessHeuristicOn (GapMCSP s s fun _ => le_rfl) (2 ^ n) (1 / (k : ℝ)) H) :
    IsZeroErrorDecider s n k (fun T => H (List.ofFn T)) where
  correct T b hb := by
    cases b
    · refine ⟨fun h => Bool.noConfusion h, fun hmem => ?_⟩
      exact absurd hb (hH.no_false_negative T hmem)
    · refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_contra hnot
      have hno : List.ofFn T ∈ GapMCSP.noSet s :=
        GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP.mpr
          (fun hm => hnot (GapMCSP.ofFn_mem_yesSet_iff_mem_MCSP.mpr hm))
      exact hH.no_false_positive T hno hb
  card_unknown_le := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h := hH.unknown_rate_le
    rw [div_le_div_iff₀ (by positivity) hkR, one_mul, mul_comm] at h
    exact_mod_cast h

/-- **Bridge to `MildlyHardOnAverageDet`:** if a decision problem `A` lies in `InAvgP`, its `0/1`
indicator function cannot be mildly hard on average against deterministic polynomial-time
heuristics. -/
theorem not_mildlyHardOnAverageDet_indicator_of_inAvgP {A : Set (List Bool)}
    [DecidablePred (· ∈ A)] (hA : InAvgP (PromiseProblem.ofSet A)) :
    ¬ MildlyHardOnAverageDet (fun x => if x ∈ A then 1 else 0) := by
  intro hhard
  rw [MildlyHardOnAverageDet, MildlyHardOnAverageDetWith,
    mildlyHardOnAverageFor_isDetPolyTime_iff] at hhard
  obtain ⟨p, hp, hdet⟩ := hhard
  -- Ask for an errorless heuristic with unknown rate at most `1 / (2 * p(n))`.
  let q : Polynomial ℕ := 2 * p
  have hq : ∀ n, 0 < q.eval n := fun n => by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_ofNat]
    have := hp n
    omega
  obtain ⟨H, hHpoly, hHscheme⟩ := hA q hq
  let est : List Bool → ℕ := fun x =>
    match H x with
    | some true => 1
    | some false => 0
    | none => 0
  have hestPoly : ComputableInPolyTime est encBits encNat := by
    have h1 : ComputableInPolyTime (fun x : List Bool => (H x).getD false) encBits encBool :=
      ComputableInPolyTime.optionGetDWithInput hHpoly (ComputableInPolyTime.const false)
    have h2 : ComputableInPolyTime (fun x : List Bool => if (H x).getD false then (1 : ℕ) else 0)
        encBits encNat :=
      ComputableInPolyTime.ite' h1 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    have heq : est = fun x => if (H x).getD false then 1 else 0 := by
      funext x
      cases h : H x with
      | none => simp only [est, h, Option.getD_none, Bool.false_eq_true, ↓reduceIte]
      | some b => cases b <;> simp only [est, h, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    exact h2
  have hbad := hdet est hestPoly
  obtain ⟨n, hHn, hle⟩ := (hHscheme.and hbad).exists
  -- Whenever `H (List.ofFn x) ≠ none`, `est (List.ofFn x)` equals the exact indicator.
  have hcorr_of_ne_none (x : BitString n) (hne : H (List.ofFn x) ≠ none) :
      est (List.ofFn x) = (if List.ofFn x ∈ A then 1 else 0) := by
    cases hval : H (List.ofFn x) with
    | none => exact absurd hval hne
    | some b =>
      cases b
      · have hnot : List.ofFn x ∉ A := fun hm => hHn.no_false_negative x hm hval
        simp only [est, hval, hnot, ↓reduceIte]
      · have hmem : List.ofFn x ∈ A := by
          by_contra hnot
          exact hHn.no_false_positive x hnot hval
        simp only [est, hval, hmem, ↓reduceIte]
  have hprob :
      (((BitString.uniformList n).map fun x =>
        decide (est x = if x ∈ A then 1 else 0)) true).toReal =
      (((Finset.univ.filter fun x : BitString n =>
        est (List.ofFn x) = if List.ofFn x ∈ A then 1 else 0).card : ℝ) / (2 : ℝ) ^ n) := by
    simp only [BitString.uniformList, PMF.map_comp, PMF.map_apply]
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    simp only [Function.comp_apply]
    have hunif (x : Fin n → Bool) :
        (Probability.PMF.uniformOfFintype (Fin n → Bool) x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
      simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat]
    trans (∑ x : BitString n,
        if est (List.ofFn x) = if List.ofFn x ∈ A then 1 else 0 then ((2 : ℝ) ^ n)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : est (List.ofFn x) = if List.ofFn x ∈ A then 1 else 0
      · simp only [hx, decide_true, ↓reduceIte, hunif x]
      · simp only [hx, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hsub :
      (Finset.univ.filter fun x : BitString n => H (List.ofFn x) ≠ none).card ≤
      (Finset.univ.filter fun x : BitString n =>
        est (List.ofFn x) = if List.ofFn x ∈ A then 1 else 0).card :=
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hcorr_of_ne_none x hx
  have hcompl :
      (Finset.univ.filter fun x : BitString n => H (List.ofFn x) = none).card +
      (Finset.univ.filter fun x : BitString n => H (List.ofFn x) ≠ none).card = 2 ^ n := by
    have h1 := card_filter_add_card_filter_not (fun x : BitString n => H (List.ofFn x) = none)
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
  have hunk := hHn.unknown_rate_le
  dsimp only at hunk
  have hqeval : ((q.eval n : ℕ) : ℝ) = 2 * ((p.eval n : ℕ) : ℝ) := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  rw [hqeval] at hunk
  rw [hprob] at hle
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsubR :
      ((Finset.univ.filter fun x : BitString n => H (List.ofFn x) ≠ none).card : ℝ) / (2 : ℝ) ^ n ≤
      ((Finset.univ.filter fun x : BitString n =>
        est (List.ofFn x) = if List.ofFn x ∈ A then 1 else 0).card : ℝ) / (2 : ℝ) ^ n := by
    gcongr
  have hcomplR :
      ((Finset.univ.filter fun x : BitString n => H (List.ofFn x) = none).card : ℝ) / (2 : ℝ) ^ n +
      ((Finset.univ.filter fun x : BitString n => H (List.ofFn x) ≠ none).card : ℝ) / (2 : ℝ) ^ n =
        1 := by
    rw [← add_div, ← Nat.cast_add, hcompl, Nat.cast_pow, Nat.cast_ofNat, div_self h2n.ne']
  have hpPos : (0 : ℝ) < ((p.eval n : ℕ) : ℝ) := Nat.cast_pos.mpr (hp n)
  have hstrict : (1 : ℝ) / (2 * ((p.eval n : ℕ) : ℝ)) < 1 / ((p.eval n : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hpPos]
    linarith
  linarith

/-! ### Errorless heuristics yield dense one-sided distinguishers -/

/-- The deterministic one-sided distinguisher derived from an errorless heuristic `H`:
accepts `y` iff `H` definitively declares `y` a no-instance (`some false`). -/
def errorlessTest (H : List Bool → Option Bool) {m : ℕ} (y : BitString m) : Bool :=
  H (List.ofFn y) == some false

/-- `errorlessTest H` never accepts any yes-instance of `Q`. -/
theorem errorlessTest_eq_false_of_mem_yes {Q : PromiseProblem (List Bool)} {m : ℕ} {δ : ℝ}
    {H : List Bool → Option Bool} (hH : IsErrorlessHeuristicOn Q m δ H)
    {y : BitString m} (hy : List.ofFn y ∈ Q.yes) :
    errorlessTest H y = false := by
  simp only [errorlessTest, beq_eq_false_iff_ne]
  exact hH.no_false_negative y hy

open Classical in
/-- **Dense one-sided distinguisher from an errorless heuristic:**
`errorlessTest H` accepts every no-instance on which `H` does not output `none`, so its density on
`BitString m` is at least `dens {y | List.ofFn y ∈ Q.no} - δ`. -/
theorem dens_errorlessTest_ge {Q : PromiseProblem (List Bool)} {m : ℕ} {δ : ℝ}
    {H : List Bool → Option Bool} (hH : IsErrorlessHeuristicOn Q m δ H) :
    dens {y : BitString m | List.ofFn y ∈ Q.no} - δ ≤
      dens {y : BitString m | errorlessTest H y = true} := by
  have hsub :
      (Finset.univ.filter fun y : BitString m => List.ofFn y ∈ Q.no) ⊆
      (Finset.univ.filter fun y : BitString m => errorlessTest H y = true) ∪
      (Finset.univ.filter fun y : BitString m => H (List.ofFn y) = none) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
    cases hval : H (List.ofFn y) with
    | none => exact Or.inr rfl
    | some b =>
      cases b
      · exact Or.inl (by simp [errorlessTest, hval])
      · exact absurd hval (hH.no_false_positive y hy)
  have hcard :
      (Finset.univ.filter fun y : BitString m => List.ofFn y ∈ Q.no).card ≤
      (Finset.univ.filter fun y : BitString m => errorlessTest H y = true).card +
      (Finset.univ.filter fun y : BitString m => H (List.ofFn y) = none).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv :
      ((Finset.univ.filter fun y : BitString m => List.ofFn y ∈ Q.no).card : ℝ) / (2 : ℝ) ^ m ≤
      ((Finset.univ.filter fun y : BitString m => errorlessTest H y = true).card : ℝ) /
          (2 : ℝ) ^ m +
      ((Finset.univ.filter fun y : BitString m => H (List.ofFn y) = none).card : ℝ) /
          (2 : ℝ) ^ m := by
    rw [← add_div]
    gcongr
    exact_mod_cast hcard
  have hdens (p : BitString m → Prop) [DecidablePred p] :
      (dens (Finset.univ.filter p) : ℝ) = ((Finset.univ.filter p).card : ℝ) / (2 : ℝ) ^ m := by
    simp only [dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [hdens, hdens]
  linarith [hH.unknown_rate_le]

/-- Fixed-length slice of `GapMINKT` as a `PromiseProblem (List Bool)`: yes-instances have
`K^{t₁}(x) ≤ s₁` and no-instances have `K^{t₂}(x) > s₂`. -/
def gapMINKTSlice (t₁ t₂ s₁ s₂ : ℕ) (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) :
    PromiseProblem (List Bool) where
  yes := {x | timeBoundedAt t₁ x ≤ s₁}
  no := {x | (s₂ : ℕ∞) < timeBoundedAt t₂ x}
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    have h1 : timeBoundedAt t₂ x ≤ timeBoundedAt t₁ x := timeBoundedAt_anti ht
    have h2 : timeBoundedAt t₂ x ≤ (s₂ : ℕ∞) := (h1.trans hyes).trans (Nat.cast_le.mpr hs)
    exact hno.not_ge h2

open Classical in
/-- Density lower bound for the no-set of `gapMINKTSlice` on `BitString m`. -/
theorem dens_no_gapMINKTSlice_ge {t₁ t₂ s₁ s₂ m : ℕ} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) :
    1 - ((2 ^ (s₂ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
      dens {y : BitString m | List.ofFn y ∈ (gapMINKTSlice t₁ t₂ s₁ s₂ ht hs).no} := by
  have hbad :
      (Finset.univ.filter fun y : BitString m => timeBoundedAt t₂ (List.ofFn y) ≤ s₂).card <
        2 ^ (s₂ + 1) :=
    card_filter_timeBoundedAt_le_lt (fun _ _ h => List.ofFn_injective h) t₂ s₂
  have hcompl :
      (Finset.univ.filter fun y : BitString m => timeBoundedAt t₂ (List.ofFn y) ≤ s₂).card +
      (Finset.univ.filter fun y : BitString m => (s₂ : ℕ∞) < timeBoundedAt t₂ (List.ofFn y)).card =
        2 ^ m := by
    have h1 := card_filter_add_card_filter_not
      (fun y : BitString m => timeBoundedAt t₂ (List.ofFn y) ≤ s₂)
    simpa only [not_le, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
  have hdens :
      (dens {y : BitString m | List.ofFn y ∈ (gapMINKTSlice t₁ t₂ s₁ s₂ ht hs).no} : ℝ) =
      ((Finset.univ.filter fun y : BitString m =>
        (s₂ : ℕ∞) < timeBoundedAt t₂ (List.ofFn y)).card : ℝ) / (2 : ℝ) ^ m := by
    simp only [dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    refine congrArg (fun S : Finset (BitString m) => (S.card : ℝ) / (2 : ℝ) ^ m) ?_
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gapMINKTSlice, Set.mem_ofPred]
  rw [hdens]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [sub_le_iff_le_add, ← add_div, one_le_div h2m]
  have hnat : 2 ^ m ≤
      (Finset.univ.filter fun y : BitString m => (s₂ : ℕ∞) < timeBoundedAt t₂ (List.ofFn y)).card +
      2 ^ (s₂ + 1) := by omega
  exact_mod_cast hnat

open Classical in
/-- Density lower bound for the no-set of `GapMKtP` on `BitString m`. -/
theorem dens_no_gapMKtP_ge {s₁ s₂ : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n) (m : ℕ) :
    1 - ((2 ^ (s₂ m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
      dens {y : BitString m | List.ofFn y ∈ (GapMKtP s₁ s₂ hs).no} := by
  have hbad :
      (Finset.univ.filter fun y : BitString m => levinKt (List.ofFn y) ≤ s₂ m).card <
        2 ^ (s₂ m + 1) :=
    card_filter_levinKt_le_lt (fun _ _ h => List.ofFn_injective h) (s₂ m)
  have hcompl :
      (Finset.univ.filter fun y : BitString m => levinKt (List.ofFn y) ≤ s₂ m).card +
      (Finset.univ.filter fun y : BitString m => (s₂ m : ℕ∞) < levinKt (List.ofFn y)).card =
        2 ^ m := by
    have h1 := card_filter_add_card_filter_not
      (fun y : BitString m => levinKt (List.ofFn y) ≤ s₂ m)
    simpa only [not_le, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
  have hdens :
      (dens {y : BitString m | List.ofFn y ∈ (GapMKtP s₁ s₂ hs).no} : ℝ) =
      ((Finset.univ.filter fun y : BitString m =>
        (s₂ m : ℕ∞) < levinKt (List.ofFn y)).card : ℝ) / (2 : ℝ) ^ m := by
    simp only [dens, GapMKtP.no_eq, GapMKtP.mem_noSet_iff, List.length_ofFn,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [hdens]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [sub_le_iff_le_add, ← add_div, one_le_div h2m]
  have hnat : 2 ^ m ≤
      (Finset.univ.filter fun y : BitString m => (s₂ m : ℕ∞) < levinKt (List.ofFn y)).card +
      2 ^ (s₂ m + 1) := by omega
  exact_mod_cast hnat

open Classical in
/-- Density lower bound for the no-set of `GapMCSP` on `2 ^ k`-bit truth tables (`k ≥ 16`,
`s₂ k ≤ 2 ^ k / (5 * k)`), from Shannon counting (`MCSP.ncard_setOf_mem_le`). -/
theorem dens_no_gapMCSP_ge {s₁ s₂ : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n) {k : ℕ}
    (hk : 16 ≤ k) (hs₂ : s₂ k ≤ 2 ^ k / (5 * k)) :
    1 - ((2 ^ (2 ^ k / 4) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤
      dens {T : BitString (2 ^ k) | List.ofFn T ∈ (GapMCSP s₁ s₂ hs).no} := by
  have hbad_set :
      {T : BitString (2 ^ k) | (⟨k, T, s₂ k⟩ : MCSP.Instance) ∈ MCSP}.ncard ≤
        2 ^ (2 ^ k / 4) := by
    refine (Set.ncard_le_ncard
      (s := {T : BitString (2 ^ k) | (⟨k, T, s₂ k⟩ : MCSP.Instance) ∈ MCSP})
      (t := {T : BitString (2 ^ k) | (⟨k, T, 2 ^ k / (5 * k)⟩ : MCSP.Instance) ∈ MCSP})
      (fun T hT => MCSP.mem_of_le (T := T) hT hs₂) (Set.toFinite _)).trans
      (MCSP.ncard_setOf_mem_le hk)
  have hbad :
      (Finset.univ.filter fun T : BitString (2 ^ k) =>
        (⟨k, T, s₂ k⟩ : MCSP.Instance) ∈ MCSP).card ≤ 2 ^ (2 ^ k / 4) := by
    simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_univ, true_and] using
      hbad_set
  have hcompl :
      (Finset.univ.filter fun T : BitString (2 ^ k) =>
        (⟨k, T, s₂ k⟩ : MCSP.Instance) ∈ MCSP).card +
      (Finset.univ.filter fun T : BitString (2 ^ k) =>
        (⟨k, T, s₂ k⟩ : MCSP.Instance) ∉ MCSP).card = 2 ^ (2 ^ k) := by
    have h1 := card_filter_add_card_filter_not
      (fun T : BitString (2 ^ k) => (⟨k, T, s₂ k⟩ : MCSP.Instance) ∈ MCSP)
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
  have hfilt :
      (Finset.univ.filter fun T : BitString (2 ^ k) => List.ofFn T ∈ (GapMCSP s₁ s₂ hs).no) =
      Finset.univ.filter fun T : BitString (2 ^ k) =>
        (⟨k, T, s₂ k⟩ : MCSP.Instance) ∉ MCSP := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP
  have hdens :
      (dens {T : BitString (2 ^ k) | List.ofFn T ∈ (GapMCSP s₁ s₂ hs).no} : ℝ) =
      ((Finset.univ.filter fun T : BitString (2 ^ k) =>
        (⟨k, T, s₂ k⟩ : MCSP.Instance) ∉ MCSP).card : ℝ) / (2 : ℝ) ^ (2 ^ k) := by
    rw [hfilt]
    simp only [dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [hdens]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
  rw [sub_le_iff_le_add, ← add_div, one_le_div h2m]
  have hnat : 2 ^ (2 ^ k) ≤
      (Finset.univ.filter fun T : BitString (2 ^ k) =>
        (⟨k, T, s₂ k⟩ : MCSP.Instance) ∉ MCSP).card + 2 ^ (2 ^ k / 4) := by omega
  exact_mod_cast hnat

end ErrorlessHeuristics

/-! ## : Reconstructive PRG and hitting-set reductions -/

section ReconstructiveReductions

/-- A **hitting-set generator** mapping `ℓ`-bit seeds to `m`-bit strings. -/
structure HittingSetGenerator (ℓ m : ℕ) where
  /-- Evaluation of the generator on an `ℓ`-bit seed. -/
  eval : BitString ℓ → BitString m

/-- A deterministic Boolean test `test` **avoids** a hitting-set generator `G` if `test` rejects
every output of `G`. -/
def HittingSetGenerator.Avoids {ℓ m : ℕ} (G : HittingSetGenerator ℓ m)
    (test : BitString m → Bool) : Prop :=
  ∀ z : BitString ℓ, test (G.eval z) = false

/-- The Nisan–Wigderson hitting-set generator built from a design `D` and Boolean function `f`. -/
def nwHittingSetGenerator {ℓ n a m : ℕ} (D : Design ℓ n a m) (f : BitString n → Bool) :
    HittingSetGenerator ℓ m where
  eval z := generator D f z

open Classical in
/-- **Reconstructive compression from an errorless heuristic:**
let `H` be an errorless heuristic for a promise problem `Q` on `BitString m` with failure rate at
most `δ`, where the no-set of `Q` has density at least `ρ + δ`. If a description method `M` runs
the Nisan–Wigderson reconstruction decoder for the negated one-sided test
`fun y => !errorlessTest H y`, and every output of the Nisan–Wigderson generator built from
`C.encode x` lies in `Q.yes`, then
`M.etimeBoundedComplexity t x ≤ m * 2 ^ a + ⌈log₂ m⌉ + ⌈log₂ L⌉ + c`. -/
theorem etimeBoundedComplexity_le_of_errorlessHeuristic
    {α : Type*} {ℓ n a m L c t : ℕ} {M : DescriptionMethod α}
    {D : Design ℓ n a m} {C : ListCode α (Fin n → Bool) Bool L}
    {Q : PromiseProblem (List Bool)} {δ ρ : ℝ} {H : List Bool → Option Bool}
    (I : ReconstructionDecoder M D C (fun y => !errorlessTest H y) c t)
    (hm : 0 < m) (hC : C.ListDecodes (1 / 2 - ρ / m))
    (hH : IsErrorlessHeuristicOn Q m δ H)
    (hdensNo : ρ + δ ≤ dens {y : BitString m | List.ofFn y ∈ Q.no})
    {x : α} (hlow : ∀ z : BitString ℓ, List.ofFn (generator D (C.encode x) z) ∈ Q.yes) :
    M.etimeBoundedComplexity t x ≤ (m * 2 ^ a + Nat.clog 2 m + Nat.clog 2 L + c : ℕ) := by
  refine I.etimeBoundedComplexity_le_of_dens hm hC ?_ (fun z =>
    errorlessTest_eq_false_of_mem_yes hH (hlow z))
  have h1 := dens_errorlessTest_ge hH
  linarith

open Classical in
/-- **Conditional reconstructive compression (time-bounded symmetry-of-information step):**
instantiating `etimeBoundedComplexity_le_of_errorlessHeuristic` with `condUniversalTM w` bounds
`condTimeBoundedAt t x w` from an errorless heuristic avoiding the generator outputs. -/
theorem condTimeBoundedAt_le_of_errorlessHeuristic
    {ℓ n a m L c t : ℕ} {w : List Bool}
    {D : Design ℓ n a m} {C : ListCode (List Bool) (Fin n → Bool) Bool L}
    {Q : PromiseProblem (List Bool)} {δ ρ : ℝ} {H : List Bool → Option Bool}
    (I : ReconstructionDecoder (condUniversalTM w) D C (fun y => !errorlessTest H y) c t)
    (hm : 0 < m) (hC : C.ListDecodes (1 / 2 - ρ / m))
    (hH : IsErrorlessHeuristicOn Q m δ H)
    (hdensNo : ρ + δ ≤ dens {y : BitString m | List.ofFn y ∈ Q.no})
    {x : List Bool} (hlow : ∀ z : BitString ℓ, List.ofFn (generator D (C.encode x) z) ∈ Q.yes) :
    condTimeBoundedAt t x w ≤ (m * 2 ^ a + Nat.clog 2 m + Nat.clog 2 L + c : ℕ) :=
  etimeBoundedComplexity_le_of_errorlessHeuristic I hm hC hH hdensNo hlow

/-- **Worst-to-average-case compression from an errorless heuristic for `GapMINKT`:**
an errorless heuristic for `gapMINKTSlice` compresses every target `x` whose Nisan–Wigderson
outputs have `K^{t₁} ≤ s₁`. -/
theorem etimeBoundedComplexity_le_of_errorlessHeuristic_gapMINKT
    {α : Type*} {ℓ n a m L c t t₁ t₂ s₁ s₂ : ℕ} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂)
    {M : DescriptionMethod α} {D : Design ℓ n a m} {C : ListCode α (Fin n → Bool) Bool L}
    {δ : ℝ} {H : List Bool → Option Bool}
    (I : ReconstructionDecoder M D C (fun y => !errorlessTest H y) c t)
    (hm : 0 < m)
    (hC : C.ListDecodes (1 / 2 - (1 - ((2 ^ (s₂ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ m - δ) / m))
    (hH : IsErrorlessHeuristicOn (gapMINKTSlice t₁ t₂ s₁ s₂ ht hs) m δ H)
    {x : α} (hlow : ∀ z : BitString ℓ,
      timeBoundedAt t₁ (List.ofFn (generator D (C.encode x) z)) ≤ s₁) :
    M.etimeBoundedComplexity t x ≤ (m * 2 ^ a + Nat.clog 2 m + Nat.clog 2 L + c : ℕ) :=
  etimeBoundedComplexity_le_of_errorlessHeuristic I hm hC hH
    (by linarith [dens_no_gapMINKTSlice_ge (m := m) ht hs]) hlow

/-- **Worst-to-average-case compression from an errorless heuristic for `GapMKtP`:**
an errorless heuristic for `GapMKtP[s₁, s₂]` compresses every target `x` whose Nisan–Wigderson
outputs have `Kt ≤ s₁ m`. -/
theorem etimeBoundedComplexity_le_of_errorlessHeuristic_gapMKtP
    {α : Type*} {ℓ n a m L c t : ℕ} {s₁ s₂ : ℕ → ℕ} (hs : ∀ k, s₁ k ≤ s₂ k)
    {M : DescriptionMethod α} {D : Design ℓ n a m} {C : ListCode α (Fin n → Bool) Bool L}
    {δ : ℝ} {H : List Bool → Option Bool}
    (I : ReconstructionDecoder M D C (fun y => !errorlessTest H y) c t)
    (hm : 0 < m)
    (hC : C.ListDecodes (1 / 2 - (1 - ((2 ^ (s₂ m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ m - δ) / m))
    (hH : IsErrorlessHeuristicOn (GapMKtP s₁ s₂ hs) m δ H)
    {x : α} (hlow : ∀ z : BitString ℓ,
      levinKt (List.ofFn (generator D (C.encode x) z)) ≤ s₁ m) :
    M.etimeBoundedComplexity t x ≤ (m * 2 ^ a + Nat.clog 2 m + Nat.clog 2 L + c : ℕ) :=
  etimeBoundedComplexity_le_of_errorlessHeuristic I hm hC hH
    (by linarith [dens_no_gapMKtP_ge hs m])
    (fun z => by
      rw [GapMKtP.yes_eq, mem_MKtPAt_iff, List.length_ofFn]
      exact hlow z)

/-- **Worst-to-average-case compression from an errorless heuristic for `GapMCSP`:**
an errorless heuristic for `GapMCSP[s₁, s₂]` at truth-table length `2 ^ k` (`k ≥ 16`,
`s₂ k ≤ 2 ^ k / (5 * k)`) compresses every target `x` whose Nisan–Wigderson outputs lie in
`GapMCSP.yesSet s₁`. -/
theorem etimeBoundedComplexity_le_of_errorlessHeuristic_gapMCSP
    {α : Type*} {ℓ n a k L c t : ℕ} {s₁ s₂ : ℕ → ℕ} (hs : ∀ r, s₁ r ≤ s₂ r)
    (hk : 16 ≤ k) (hs₂ : s₂ k ≤ 2 ^ k / (5 * k))
    {M : DescriptionMethod α} {D : Design ℓ n a (2 ^ k)} {C : ListCode α (Fin n → Bool) Bool L}
    {δ : ℝ} {H : List Bool → Option Bool}
    (I : ReconstructionDecoder M D C (fun y => !errorlessTest H y) c t)
    (hC : C.ListDecodes
      (1 / 2 - (1 - ((2 ^ (2 ^ k / 4) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ k) - δ) / (2 ^ k : ℕ)))
    (hH : IsErrorlessHeuristicOn (GapMCSP s₁ s₂ hs) (2 ^ k) δ H)
    {x : α} (hlow : ∀ z : BitString ℓ,
      List.ofFn (generator D (C.encode x) z) ∈ GapMCSP.yesSet s₁) :
    M.etimeBoundedComplexity t x ≤ (2 ^ k * 2 ^ a + Nat.clog 2 (2 ^ k) + Nat.clog 2 L + c : ℕ) :=
  etimeBoundedComplexity_le_of_errorlessHeuristic I (Nat.two_pow_pos k) hC hH
    (by linarith [dens_no_gapMCSP_ge hs hk hs₂]) hlow

/-- **Worst-case to average-case hardness contrapositive for `GapMKtP`:**
if some hard string `x` evades descriptions of length `m * 2 ^ a + ⌈log₂ m⌉ + ⌈log₂ L⌉ + c` under
`M` at time `t` while every Nisan–Wigderson output from `C.encode x` lies in `GapMKtP.yesSet s₁`,
then no errorless heuristic `H` for `GapMKtP[s₁, s₂]` at unknown rate `δ` admits such a
reconstruction decoder. -/
theorem not_isErrorlessHeuristicOn_gapMKtP_of_hard_target
    {α : Type*} {ℓ n a m L c t : ℕ} {s₁ s₂ : ℕ → ℕ} (hs : ∀ k, s₁ k ≤ s₂ k)
    {M : DescriptionMethod α} {D : Design ℓ n a m} {C : ListCode α (Fin n → Bool) Bool L}
    {δ : ℝ} {H : List Bool → Option Bool}
    (I : ReconstructionDecoder M D C (fun y => !errorlessTest H y) c t)
    (hm : 0 < m)
    (hC : C.ListDecodes (1 / 2 - (1 - ((2 ^ (s₂ m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ m - δ) / m))
    {x : α} (hlow : ∀ z : BitString ℓ, levinKt (List.ofFn (generator D (C.encode x) z)) ≤ s₁ m)
    (hhard : ((m * 2 ^ a + Nat.clog 2 m + Nat.clog 2 L + c : ℕ) : ℕ∞) <
      M.etimeBoundedComplexity t x) :
    ¬ IsErrorlessHeuristicOn (GapMKtP s₁ s₂ hs) m δ H :=
  fun hH => hhard.not_ge
    (etimeBoundedComplexity_le_of_errorlessHeuristic_gapMKtP hs I hm hC hH hlow)

/-- **Worst-case to average-case hardness contrapositive for `Cslib.MCSP.IsZeroErrorDecider`:**
if some hard string `x` evades short `M`-descriptions while every Nisan–Wigderson output from
`C.encode x` has circuit size at most `s k` (`k ≥ 16`, `s k ≤ 2 ^ k / (5 * k)`), then no
zero-error decider `D_dec` for `MCSP[s]` at unknown fraction `1 / r` admits the corresponding
reconstruction decoder. -/
theorem not_isZeroErrorDecider_of_hard_target
    {α : Type*} {ℓ n a k r L c t : ℕ} {s : ℕ → ℕ}
    (hk : 16 ≤ k) (hr : 0 < r) (hs : s k ≤ 2 ^ k / (5 * k))
    {M : DescriptionMethod α} {D : Design ℓ n a (2 ^ k)} {C : ListCode α (Fin n → Bool) Bool L}
    {Ddec : BitString (2 ^ k) → Option Bool}
    (I : ReconstructionDecoder M D C
      (fun y => !errorlessTest (fun w => Ddec (BitString.ofList (2 ^ k) w)) y) c t)
    (hC : C.ListDecodes
      (1 / 2 - (1 - ((2 ^ (2 ^ k / 4) : ℕ) : ℝ) / (2 : ℝ) ^ (2 ^ k) - 1 / (r : ℝ)) /
        (2 ^ k : ℕ)))
    {x : α} (hlow : ∀ z : BitString ℓ, List.ofFn (generator D (C.encode x) z) ∈ GapMCSP.yesSet s)
    (hhard : ((2 ^ k * 2 ^ a + Nat.clog 2 (2 ^ k) + Nat.clog 2 L + c : ℕ) : ℕ∞) <
      M.etimeBoundedComplexity t x) :
    ¬ IsZeroErrorDecider s k r Ddec :=
  fun hD => hhard.not_ge <|
    etimeBoundedComplexity_le_of_errorlessHeuristic_gapMCSP (fun _ => le_rfl) hk hs I hC
      (isErrorlessHeuristicOn_gapMCSP_of_isZeroErrorDecider hr hD) hlow

/-! ### MCSP hitting-set XOR-shift win-win and sparse-acceptance lower bounds -/

/-- Bitwise XOR of two fixed-length bitstrings. -/
def bitStringXor {m : ℕ} (x y : BitString m) : BitString m :=
  fun i => xor (x i) (y i)

theorem bitStringXor_involutive {m : ℕ} (y : BitString m) :
    Function.Involutive (fun x : BitString m => bitStringXor x y) := by
  intro x
  funext i
  simp only [bitStringXor]
  cases x i <;> cases y i <;> rfl

theorem bitStringXor_injective {m : ℕ} (y : BitString m) :
    Function.Injective (fun x : BitString m => bitStringXor x y) :=
  (bitStringXor_involutive y).injective

/-- **MCSP PRG / hitting-set win-win:**
if a generator `G : BitString s → BitString (2 ^ n)` outputs only truth tables in
`GapMCSP.yesSet s₁`, and its XOR shift by a hard truth table `yHard` lands entirely in
`GapMCSP.noSet s₂` (with `s₁ ≤ s₂`), then every Boolean algorithm `A : BitString (2 ^ n) → Bool`
either misclassifies an output `G z` or misclassifies a shifted output
`bitStringXor (G z) yHard`. -/
theorem mcsp_prg_win_win_counterexample {n s : ℕ} {s₁ s₂ : ℕ → ℕ}
    (G : BitString s → BitString (2 ^ n)) (yHard : BitString (2 ^ n))
    (hG_yes : ∀ z : BitString s, List.ofFn (G z) ∈ GapMCSP.yesSet s₁)
    (hShift_no : ∀ z : BitString s, List.ofFn (bitStringXor (G z) yHard) ∈ GapMCSP.noSet s₂)
    (A : BitString (2 ^ n) → Bool) :
    (∃ z : BitString s, List.ofFn (G z) ∈ GapMCSP.yesSet s₁ ∧ A (G z) = false) ∨
    (∃ z : BitString s, List.ofFn (bitStringXor (G z) yHard) ∈ GapMCSP.noSet s₂ ∧
      A (bitStringXor (G z) yHard) = true) ∨
    (∀ z : BitString s, A (G z) = true ∧ A (bitStringXor (G z) yHard) = false) := by
  by_cases h1 : ∃ z, A (G z) = false
  · obtain ⟨z, hz⟩ := h1
    exact Or.inl ⟨z, hG_yes z, hz⟩
  · by_cases h2 : ∃ z, A (bitStringXor (G z) yHard) = true
    · obtain ⟨z, hz⟩ := h2
      exact Or.inr (Or.inl ⟨z, hShift_no z, hz⟩)
    · refine Or.inr (Or.inr fun z => ⟨?_, ?_⟩)
      · exact Bool.eq_true_of_not_eq_false fun h => h1 ⟨z, h⟩
      · exact Bool.eq_false_of_not_eq_true fun h => h2 ⟨z, h⟩

/-- The XOR-masked algorithm `A'(x) := A (bitStringXor x yHard)` preserves acceptance cardinality
exactly, since `bitStringXor · yHard` is a bijection on `BitString m`. -/
def maskedAlg {m : ℕ} (A : BitString m → Bool) (yHard : BitString m) : BitString m → Bool :=
  fun x => A (bitStringXor x yHard)

theorem card_accept_maskedAlg {m : ℕ} (A : BitString m → Bool) (yHard : BitString m) :
    (Finset.univ.filter fun x : BitString m => maskedAlg A yHard x = true).card =
      (Finset.univ.filter fun x : BitString m => A x = true).card := by
  refine Finset.card_bij (fun x _ => bitStringXor x yHard) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact bitStringXor_injective yHard h
  · intro y hy
    refine ⟨bitStringXor y yHard, ?_, bitStringXor_involutive yHard y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    dsimp only [maskedAlg]
    have hinv : bitStringXor (bitStringXor y yHard) yHard = y := bitStringXor_involutive yHard y
    rw [hinv]
    exact hy

/-- **Unconditional sparse win-win for `MCSP`:** for every `n ≥ 16` and every Boolean algorithm
`A : BitString (2 ^ n) → Bool` on truth tables, either `A` errs on some truth table at threshold
`2 ^ n / (5 * n)`, or `A` accepts at most `2 ^ (2 ^ n / 4)` of the `2 ^ (2 ^ n)` truth tables
(making `!A` a dense one-sided distinguisher avoiding all small-circuit truth tables). -/
theorem mcsp_unconditional_sparse_win_win {n : ℕ} (hn : 16 ≤ n)
    (A : BitString (2 ^ n) → Bool) :
    (∃ T : BitString (2 ^ n), (A T = true) ≠ ((⟨n, T, 2 ^ n / (5 * n)⟩ : MCSP.Instance) ∈ MCSP)) ∨
      (Finset.univ.filter fun T : BitString (2 ^ n) => A T = true).card ≤ 2 ^ (2 ^ n / 4) := by
  classical
  by_cases herr :
      ∃ T : BitString (2 ^ n), (A T = true) ≠ ((⟨n, T, 2 ^ n / (5 * n)⟩ : MCSP.Instance) ∈ MCSP)
  · exact Or.inl herr
  · right
    push Not at herr
    have hsub :
        (Finset.univ.filter fun T : BitString (2 ^ n) => A T = true).card =
        {T : BitString (2 ^ n) | (⟨n, T, 2 ^ n / (5 * n)⟩ : MCSP.Instance) ∈ MCSP}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext T
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, herr T]
    rw [hsub]
    exact MCSP.ncard_setOf_mem_le hn

end ReconstructiveReductions

/-! ## : Constructive separations, randomized refuters, amplification, and `R_{K^t}` -/

section RefutersAndRKt

/-- A deterministic **eventual refuter** `R : ℕ → List Bool` separates language `L` from Boolean
algorithm `A`: for all sufficiently large `n`, `R n` has length `n` and witnesses
`R n ∈ L ↔ A (R n) = false`. -/
def IsRefuterForAgainst (L : Set (List Bool)) (A : List Bool → Bool) (R : ℕ → List Bool) : Prop :=
  ∀ᶠ n in atTop, (R n).length = n ∧ (R n ∈ L ↔ A (R n) = false)

/-- A deterministic **infinitely-often refuter** `R : ℕ → List Bool` produces a length-`n`
counterexample separating `L` from `A` for infinitely many `n`. -/
def IsIORefuterForAgainst (L : Set (List Bool)) (A : List Bool → Bool) (R : ℕ → List Bool) : Prop :=
  ∃ᶠ n in atTop, (R n).length = n ∧ (R n ∈ L ↔ A (R n) = false)

theorem IsRefuterForAgainst.isIORefuterForAgainst {L : Set (List Bool)} {A : List Bool → Bool}
    {R : ℕ → List Bool} (h : IsRefuterForAgainst L A R) :
    IsIORefuterForAgainst L A R :=
  h.frequently

/-- If `L` admits an infinitely-often refuter against `A`, then `A` cannot decide `L`. -/
theorem not_decides_of_isIORefuterForAgainst {L : Set (List Bool)} {A : List Bool → Bool}
    {R : ℕ → List Bool} (h : IsIORefuterForAgainst L A R) :
    ¬ (∀ x : List Bool, x ∈ L ↔ A x = true) := by
  intro hdec
  obtain ⟨n, -, hdis⟩ := h.exists
  have h1 := hdec (R n)
  cases hA : A (R n) <;> simp_all

/-- Finite lookup-table patch of a Boolean algorithm `A` on inputs of length strictly below `N`. -/
def finitePatch (A : List Bool → Bool) (patch : List (List Bool × Bool)) (x : List Bool) : Bool :=
  match patch.find? (fun p => p.1 == x) with
  | some p => p.2
  | none => A x

/-- A language class `C` is **closed under finite patching** if changing membership on finitely
many strings preserves membership in `C`. -/
def ClosedUnderFinitePatching (C : Set (Set (List Bool))) : Prop :=
  ∀ L ∈ C, ∀ N : ℕ, ∀ L' : Set (List Bool),
    (∀ x : List Bool, N ≤ x.length → (x ∈ L' ↔ x ∈ L)) → L' ∈ C

/-- Patching a polynomial-time Boolean algorithm by any finite list of `(input, answer)` pairs
remains computable in polynomial time. -/
theorem computableInPolyTime_finitePatch {A : List Bool → Bool}
    (hA : ComputableInPolyTime A encBits encBool) (patch : List (List Bool × Bool)) :
    ComputableInPolyTime (finitePatch A patch) encBits encBool := by
  induction patch with
  | nil =>
    have heq : finitePatch A [] = A := funext fun _ => rfl
    rw [heq]
    exact hA
  | cons hd tl ih =>
    have heq : finitePatch A (hd :: tl) = fun x =>
        if hd.1 == x then hd.2 else finitePatch A tl x := by
      funext x
      simp only [finitePatch, List.find?_cons]
      cases hd.1 == x <;> rfl
    rw [heq]
    exact ComputableInPolyTime.ite'
      ((ComputableInPolyTime.const hd.1).beq ComputableInPolyTime.id')
      (ComputableInPolyTime.const hd.2) ih

/-- **`P` is closed under finite patching.** -/
theorem P_closedUnderFinitePatching : ClosedUnderFinitePatching (P encBits) := by
  classical
  intro L hL N L' hagree
  obtain ⟨A, hApoly, hAdec⟩ := mem_P.mp hL
  let shortWords : List (List Bool) := (List.range N).flatMap BitString.enumList
  let patch : List (List Bool × Bool) := shortWords.map fun x => (x, decide (x ∈ L'))
  refine mem_P.mpr ⟨finitePatch A patch, computableInPolyTime_finitePatch hApoly patch, fun x => ?_⟩
  by_cases hx : N ≤ x.length
  · have hnone : patch.find? (fun p => p.1 == x) = none := by
      rw [List.find?_eq_none]
      intro p hp
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, hwk⟩ := List.mem_flatMap.mp hw
      have hklt : k < N := List.mem_range.mp hk
      have hwlen : w.length = k := BitString.mem_enumList.mp hwk
      intro hwx
      have hwx' : w = x := beq_iff_eq.mp hwx
      subst hwx'
      omega
    simp only [finitePatch, hnone]
    exact (hagree x hx).trans (hAdec x)
  · have hmemShort : x ∈ shortWords := by
      refine List.mem_flatMap.mpr ⟨x.length, List.mem_range.mpr (by omega), ?_⟩
      exact BitString.mem_enumList.mpr rfl
    have hmemPatch : (x, decide (x ∈ L')) ∈ patch :=
      List.mem_map.mpr ⟨x, hmemShort, rfl⟩
    cases hfind : patch.find? (fun p => p.1 == x) with
    | none =>
      have hfalse := (List.find?_eq_none.mp hfind) _ hmemPatch
      exact absurd (beq_self_eq_true x) hfalse
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_beq : (p.1 == x) = true :=
        List.find?_some (p := fun q : List Bool × Bool => q.1 == x) hfind
      have hp_eq : p.1 = x := beq_iff_eq.mp hp_beq
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hp_mem
      dsimp only at hp_eq
      subst hp_eq
      simp only [finitePatch, hfind, decide_eq_true_eq]

/-- If `L ∉ C` and `C` is closed under finite patching, then every algorithm deciding a language in
`C` disagrees with `L` at infinitely many input lengths. -/
theorem disagrees_frequently_of_not_mem {C : Set (Set (List Bool))}
    (hclosed : ClosedUnderFinitePatching C) {L : Set (List Bool)} (hnot : L ∉ C)
    {A : List Bool → Bool} (hA : {x | A x = true} ∈ C) :
    ∃ᶠ n in atTop, ∃ x : List Bool, x.length = n ∧ (x ∈ L ↔ A x = false) := by
  by_contra h
  rw [Filter.not_frequently, Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hLmem : L ∈ C := hclosed {x | A x = true} hA N L fun x hx => by
    have hno := hN x.length hx
    push Not at hno
    have hx' := hno x rfl
    simp only [Set.mem_ofPred_eq]
    cases hAx : A x <;> simp_all
  exact hnot hLmem

/-! ### Constant-size list-to-single refuter conversion -/

/-- A constant-size list refuter outputting `k` candidate strings at each input length `n`. -/
abbrev ConstSizeListRefuter (k : ℕ) := ℕ → Fin k → List Bool

/-- Branch `j` of a constant-size list refuter as a single-output refuter. -/
def branchRefuter {k : ℕ} (R : ConstSizeListRefuter k) (j : Fin k) : ℕ → List Bool :=
  fun n => R n j

/-- **Constant-size list-to-single refuter conversion:** if a `k`-branch list refuter eventually
contains a valid counterexample at every sufficiently large length `n`, then some fixed branch `j`
is an infinitely-often single-output refuter. -/
theorem exists_single_io_refuter_of_const_list_refuter {k : ℕ} {L : Set (List Bool)}
    {A : List Bool → Bool} (R : ConstSizeListRefuter k)
    (hlist : ∀ᶠ n in atTop, ∃ j : Fin k, (R n j).length = n ∧ (R n j ∈ L ↔ A (R n j) = false)) :
    ∃ j : Fin k, IsIORefuterForAgainst L A (branchRefuter R j) := by
  by_contra hall
  push Not at hall
  have hall_ev : ∀ᶠ n in atTop, ∀ j : Fin k,
      ¬ ((R n j).length = n ∧ (R n j ∈ L ↔ A (R n j) = false)) :=
    Filter.eventually_all.mpr fun j => by
      have hj := hall j
      exact Filter.not_frequently.mp (by simpa [IsIORefuterForAgainst, branchRefuter] using hj)
  obtain ⟨n, ⟨j, hj⟩, hno⟩ := (hlist.and hall_ev).exists
  exact hno j hj

/-! ### Randomized (`BPP` / `ZPP`) refuters and error amplification -/

/-- A randomized coin-indexed refuter reading `r n` random bits at input length `n`. -/
abbrev CoinRefuter (r : ℕ → ℕ) := ∀ n : ℕ, BitString (r n) → List Bool

/-- A zero-error randomized refuter returning either `some x` or `none` ("abort"). -/
abbrev CoinZPPRefuter (r : ℕ → ℕ) := ∀ n : ℕ, BitString (r n) → Option (List Bool)

/-- Number of coins in `BitString (r n)` on which `R` outputs a valid length-`n` counterexample
separating `L` from `A`. -/
noncomputable def refuterGoodCount {r : ℕ → ℕ} (L : Set (List Bool)) (A : List Bool → Bool)
    (R : CoinRefuter r) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : BitString (r n) =>
    (R n w).length = n ∧ (R n w ∈ L ↔ A (R n w) = false)).card

/-- A coin-indexed refuter succeeds with probability at least `num / den` for all large `n`. -/
def IsProbRefuterWithThreshold {r : ℕ → ℕ} (L : Set (List Bool)) (A : List Bool → Bool)
    (R : CoinRefuter r) (num den : ℕ) : Prop :=
  ∀ᶠ n in atTop, num * 2 ^ (r n) ≤ den * refuterGoodCount L A R n

/-- A `BPP` refuter succeeds with probability at least `2 / 3` for all sufficiently large `n`. -/
abbrev IsBPPRefuterForAgainst {r : ℕ → ℕ} (L : Set (List Bool)) (A : List Bool → Bool)
    (R : CoinRefuter r) : Prop :=
  IsProbRefuterWithThreshold L A R 2 3

/-- A `ZPP` refuter never outputs a wrong answer (`some x` is always a valid counterexample) and
outputs `some` on at least `1 / 2` of the random coins for all sufficiently large `n`. -/
def IsZPPRefuterForAgainst {r : ℕ → ℕ} (L : Set (List Bool)) (A : List Bool → Bool)
    (R : CoinZPPRefuter r) : Prop :=
  ∀ᶠ n in atTop,
    (∀ w : BitString (r n), ∀ x, R n w = some x → x.length = n ∧ (x ∈ L ↔ A x = false)) ∧
    2 ^ (r n) ≤ 2 * (Finset.univ.filter fun w : BitString (r n) => (R n w).isSome).card

/-- Every deterministic eventual refuter lifts to a `0`-coin `ZPP` refuter. -/
theorem det_to_zpp_refuter {L : Set (List Bool)} {A : List Bool → Bool} {R : ℕ → List Bool}
    (h : IsRefuterForAgainst L A R) :
    IsZPPRefuterForAgainst (r := fun _ => 0) L A (fun n _ => some (R n)) := by
  filter_upwards [h] with n hn
  refine ⟨fun _ x hx => by cases Option.some.inj hx; exact hn, ?_⟩
  simp

/-- Every `ZPP` refuter (with any fallback string on `none`) with success probability at least
`2 / 3` yields a `BPP` refuter; more generally, any `ZPP` refuter yields a `1 / 2`-threshold
probabilistic refuter. -/
theorem zpp_to_half_prob_refuter {r : ℕ → ℕ} {L : Set (List Bool)} {A : List Bool → Bool}
    {R : CoinZPPRefuter r} (h : IsZPPRefuterForAgainst L A R) :
    IsProbRefuterWithThreshold L A (fun n w => (R n w).getD []) 1 2 := by
  classical
  filter_upwards [h] with n ⟨hsound, hcard⟩
  rw [one_mul]
  refine hcard.trans (Nat.mul_le_mul_left 2 ?_)
  unfold refuterGoodCount
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hw ⊢
  obtain ⟨x, hx⟩ := hw
  simpa only [hx, Option.getD_some] using hsound w x hx

/-- If `L` admits a `BPP` refuter against `A`, then `A` cannot decide `L`. -/
theorem not_decides_of_isBPPRefuterForAgainst {r : ℕ → ℕ} {L : Set (List Bool)}
    {A : List Bool → Bool} {R : CoinRefuter r} (h : IsBPPRefuterForAgainst L A R) :
    ¬ (∀ x : List Bool, x ∈ L ↔ A x = true) := by
  classical
  intro hdec
  obtain ⟨n, hn⟩ := h.exists
  have hzero : refuterGoodCount L A R n = 0 := by
    unfold refuterGoodCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨_, hdis⟩
    have h1 := hdec (R n w)
    cases hA : A (R n w) <;> simp_all
  rw [hzero, Nat.mul_zero] at hn
  have hpos : 0 < 2 * 2 ^ r n := Nat.mul_pos two_pos (Nat.two_pow_pos _)
  omega

/-- Majority of three Booleans. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- **Majority-of-three bad-triple bound:** if `S` is a subset of `Finset.univ : Finset α` with
cardinality `bad`, then the number of triples `(x, y, z)` with at least two coordinates in `S` is
at most `3 * bad ^ 2 * Fintype.card α`. -/
theorem maj3_bad_triples_card_le {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (Finset.univ.filter fun ((a, b, c) : α × α × α) =>
      (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S)).card ≤
      3 * S.card ^ 2 * Fintype.card α := by
  let U : Finset α := Finset.univ
  have hsub :
      (Finset.univ.filter fun ((a, b, c) : α × α × α) =>
        (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S)) ⊆
      (S ×ˢ (S ×ˢ U)) ∪ (S ×ˢ (U ×ˢ S)) ∪ (U ×ˢ (S ×ˢ S)) := by
    intro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_union, Finset.mem_product]
    rcases ht with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · exact Or.inl (Or.inl ⟨ha, hb, Finset.mem_univ c⟩)
    · exact Or.inl (Or.inr ⟨ha, Finset.mem_univ b, hc⟩)
    · exact Or.inr ⟨Finset.mem_univ a, hb, hc⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (S ×ˢ (S ×ˢ U)) (S ×ˢ (U ×ˢ S))
  simp only [Finset.card_product, Finset.card_univ, U] at h1 h2
  nlinarith [pow_two S.card]

/-- **Doubly-exponential error decay under iterated majority-of-three:**
iterating `p ↦ 3 * p ^ 2` `k` times yields `(3 * p) ^ (2 ^ k) / 3`. -/
theorem iteratedMaj3_error_decay (p : ℝ) :
    ∀ k : ℕ, (fun x : ℝ => 3 * x ^ 2)^[k] p = (3 * p) ^ (2 ^ k) / 3 := by
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

/-- **Zero-error (`ZPP`) abort squaring:** running two independent copies of a `ZPP` refuter
squares the abort probability. -/
theorem zppAbortTwo_abort_card_eq {α : Type*} [Fintype α]
    (R : α → Option (List Bool)) :
    (Finset.univ.filter fun p : α × α => (R p.1 <|> R p.2) = none).card =
      (Finset.univ.filter fun a : α => R a = none).card ^ 2 := by
  classical
  have heq :
      (Finset.univ.filter fun p : α × α => (R p.1 <|> R p.2) = none) =
      (Finset.univ.filter fun a : α => R a = none) ×ˢ
        (Finset.univ.filter fun a : α => R a = none) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    cases R a <;> cases R b <;> simp
  rw [heq, Finset.card_product, sq]

/-- **Coin-freezing union bound over a finite query set:**
if a randomized evaluator `eval : Q → BitString m → Bool` disagrees with `target : Q → Bool`
on at most `bad` coins for each query `q ∈ qs`, and `3 * qs.card * bad ≤ 2 ^ m`, then at least
`2 / 3` of all coins `r : BitString m` simultaneously agree with `target` on every `q ∈ qs`. -/
theorem frozen_coin_agrees_on_query_set_two_thirds {Q : Type*} {m bad : ℕ}
    (qs : Finset Q) (eval : Q → BitString m → Bool) (target : Q → Bool)
    (hbad : ∀ q ∈ qs, (Finset.univ.filter fun r : BitString m => eval q r ≠ target q).card ≤ bad)
    (hunion : 3 * (qs.card * bad) ≤ 2 ^ m) :
    2 * 2 ^ m ≤
      3 * (Finset.univ.filter fun r : BitString m => ∀ q ∈ qs, eval q r = target q).card := by
  classical
  let badAll : Finset (BitString m) :=
    Finset.univ.filter fun r : BitString m => ∃ q ∈ qs, eval q r ≠ target q
  have hsub : badAll ⊆ qs.biUnion (fun q => Finset.univ.filter fun r => eval q r ≠ target q) := by
    intro r hr
    simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hr ⊢
    exact hr
  have hbadAll_le : badAll.card ≤ qs.card * bad := by
    calc badAll.card
        ≤ (qs.biUnion fun q => Finset.univ.filter fun r => eval q r ≠ target q).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ qs, (Finset.univ.filter fun r : BitString m => eval q r ≠ target q).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ qs, bad := Finset.sum_le_sum hbad
      _ = qs.card * bad := by simp
  have hcompl :
      badAll.card +
      (Finset.univ.filter fun r : BitString m => ∀ q ∈ qs, eval q r = target q).card = 2 ^ m := by
    have h1 := card_filter_add_card_filter_not
      (fun r : BitString m => ∃ q ∈ qs, eval q r ≠ target q)
    simpa only [badAll, not_exists, not_and, not_not, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] using h1
  omega

/-- A **pseudo-deterministic `k`-slot randomized list refuter** outputs a fixed canonical list of
`k` strings with probability at least `2 / 3`, and at least one slot of that canonical list is a
counterexample. -/
def IsPseudodetListRefuter {k : ℕ} {r : ℕ → ℕ} (L : Set (List Bool)) (A : List Bool → Bool)
    (R : ∀ n, BitString (r n) → Fin k → List Bool) : Prop :=
  ∀ᶠ n in atTop, ∃ canon : Fin k → List Bool,
    2 * 2 ^ (r n) ≤ 3 * (Finset.univ.filter fun w : BitString (r n) => R n w = canon).card ∧
    ∃ j : Fin k, (canon j).length = n ∧ (canon j ∈ L ↔ A (canon j) = false)

/-- **Pseudo-deterministic list-to-single `BPP` refuter conversion:**
if a `k`-slot randomized list refuter is pseudo-deterministic, then some fixed slot `j : Fin k`
succeeds with probability at least `2 / 3` infinitely often. -/
theorem exists_single_io_bpp_refuter_of_pseudodet_list_refuter {k : ℕ} {r : ℕ → ℕ}
    {L : Set (List Bool)} {A : List Bool → Bool}
    {R : ∀ n, BitString (r n) → Fin k → List Bool}
    (h : IsPseudodetListRefuter L A R) :
    ∃ j : Fin k, ∃ᶠ n in atTop,
      2 * 2 ^ (r n) ≤ 3 * refuterGoodCount L A (fun n w => R n w j) n := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨n, ⟨canon, hcanon, j, hjlen, hjdis⟩, hlt⟩ :=
    (h.and (Filter.eventually_all.mpr hall)).exists
  have hsub :
      (Finset.univ.filter fun w : BitString (r n) => R n w = canon).card ≤
      refuterGoodCount L A (fun n w => R n w j) n := by
    unfold refuterGoodCount
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hw]
    exact ⟨hjlen, hjdis⟩
  have hltj := hlt j
  omega

/-- **Explicit non-pseudodeterministic two-slot list-refuter converse:**
flipping one coin to swap a valid counterexample `xGood` and a non-counterexample `xBad` succeeds
as a 2-slot list refuter with probability `1` (100%), yet neither fixed slot exceeds probability
`1 / 2 < 2 / 3`. -/
def swappedTwoSlotListRefuter (xGood xBad : ℕ → List Bool) :
    ℕ → BitString 1 → Fin 2 → List Bool :=
  fun n w j =>
    match w ⟨0, by omega⟩, j with
    | false, ⟨0, _⟩ => xGood n
    | false, ⟨1, _⟩ => xBad n
    | true, ⟨0, _⟩ => xBad n
    | true, ⟨1, _⟩ => xGood n

theorem swappedTwoSlotListRefuter_list_always_succeeds_but_each_slot_half
    {L : Set (List Bool)} {A : List Bool → Bool} {xGood xBad : ℕ → List Bool} (n : ℕ)
    (hgood : (xGood n).length = n ∧ (xGood n ∈ L ↔ A (xGood n) = false))
    (hbad : ¬ ((xBad n).length = n ∧ (xBad n ∈ L ↔ A (xBad n) = false))) :
    (∀ w : BitString 1, ∃ j : Fin 2,
      (swappedTwoSlotListRefuter xGood xBad n w j).length = n ∧
      (swappedTwoSlotListRefuter xGood xBad n w j ∈ L ↔
        A (swappedTwoSlotListRefuter xGood xBad n w j) = false)) ∧
    ∀ j : Fin 2,
      3 * refuterGoodCount L A (fun m w => swappedTwoSlotListRefuter xGood xBad m w j) n <
        2 * 2 ^ 1 := by
  classical
  constructor
  · intro w
    cases hw : w ⟨0, by omega⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simpa only [swappedTwoSlotListRefuter, hw] using hgood
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simpa only [swappedTwoSlotListRefuter, hw] using hgood
  · intro j
    have hcard :
        refuterGoodCount L A (fun m w => swappedTwoSlotListRefuter xGood xBad m w j) n = 1 := by
      unfold refuterGoodCount
      fin_cases j
      · dsimp only
        have heq : (Finset.univ.filter fun w : BitString 1 =>
            (swappedTwoSlotListRefuter xGood xBad n w ⟨0, by omega⟩).length = n ∧
            (swappedTwoSlotListRefuter xGood xBad n w ⟨0, by omega⟩ ∈ L ↔
              A (swappedTwoSlotListRefuter xGood xBad n w ⟨0, by omega⟩) = false)) =
          {fun _ => false} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases hw : w ⟨0, by omega⟩
          · refine iff_of_true (by simpa only [swappedTwoSlotListRefuter, hw] using hgood) ?_
            funext i
            have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hi, hw]
          · refine iff_of_false (by simpa only [swappedTwoSlotListRefuter, hw] using hbad) ?_
            intro h
            have := congrFun h ⟨0, by omega⟩
            rw [hw] at this
            exact Bool.noConfusion this
        rw [heq, Finset.card_singleton]
      · dsimp only
        have heq : (Finset.univ.filter fun w : BitString 1 =>
            (swappedTwoSlotListRefuter xGood xBad n w ⟨1, by omega⟩).length = n ∧
            (swappedTwoSlotListRefuter xGood xBad n w ⟨1, by omega⟩ ∈ L ↔
              A (swappedTwoSlotListRefuter xGood xBad n w ⟨1, by omega⟩) = false)) =
          {fun _ => true} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases hw : w ⟨0, by omega⟩
          · refine iff_of_false (by simpa only [swappedTwoSlotListRefuter, hw] using hbad) ?_
            intro h
            have := congrFun h ⟨0, by omega⟩
            rw [hw] at this
            exact Bool.noConfusion this
          · refine iff_of_true (by simpa only [swappedTwoSlotListRefuter, hw] using hgood) ?_
            funext i
            have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hi, hw]
        rw [heq, Finset.card_singleton]
    rw [hcard]
    norm_num

/-! ### Prefix constructivization, downward self-reductions, and `GF(2)` hyperplane isolation -/

/-- Existence of a disagreeing extension of prefix `p` to total length `n`. -/
def HasDisagreeingExtension (L : Set (List Bool)) (A : List Bool → Bool) (n : ℕ)
    (p : List Bool) : Prop :=
  ∃ s : List Bool, (p ++ s).length = n ∧ (p ++ s ∈ L ↔ A (p ++ s) = false)

/-- Bit-by-bit prefix search using an oracle `hasExt` for disagreeing extensions. -/
def prefixRefuterSearch (hasExt : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, p => p
  | k + 1, p =>
    if hasExt (p ++ [false]) then prefixRefuterSearch hasExt k (p ++ [false])
    else prefixRefuterSearch hasExt k (p ++ [true])

/-- **Soundness of prefix constructivization:** if `hasExt` correctly decides
`HasDisagreeingExtension L A n` and some length-`n` counterexample exists, then
`prefixRefuterSearch hasExt n []` outputs a length-`n` counterexample. -/
theorem prefixRefuterSearch_sound {L : Set (List Bool)} {A : List Bool → Bool}
    {hasExt : List Bool → Bool} {n : ℕ}
    (horacle : ∀ p : List Bool, hasExt p = true ↔ HasDisagreeingExtension L A n p)
    (hex : HasDisagreeingExtension L A n []) :
    let x := prefixRefuterSearch hasExt n []
    x.length = n ∧ (x ∈ L ↔ A x = false) := by
  have hstep : ∀ k p, p.length + k = n → HasDisagreeingExtension L A n p →
      let x := prefixRefuterSearch hasExt k p
      x.length = n ∧ (x ∈ L ↔ A x = false) := by
    intro k
    induction k with
    | zero =>
      intro p hlen ⟨s, hslen, hsdis⟩
      have hs0 : s = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hslen; omega)
      subst hs0
      rw [List.append_nil] at hslen hsdis
      exact ⟨hslen, hsdis⟩
    | succ k ih =>
      intro p hlen ⟨s, hslen, hsdis⟩
      cases s with
      | nil =>
        rw [List.append_nil] at hslen
        omega
      | cons b rest =>
        simp only [prefixRefuterSearch]
        split_ifs with h0
        · exact ih (p ++ [false])
            (by simp only [List.length_append, List.length_singleton]; omega)
            ((horacle _).mp h0)
        · have hb : b = true := by
            cases b
            · exfalso
              apply h0
              exact (horacle _).mpr ⟨rest, by simpa [List.append_assoc] using hslen,
                by simpa [List.append_assoc] using hsdis⟩
            · rfl
          subst hb
          exact ih (p ++ [true])
            (by simp only [List.length_append, List.length_singleton]; omega)
            ⟨rest, by simpa [List.append_assoc] using hslen,
              by simpa [List.append_assoc] using hsdis⟩
  exact hstep n [] (Nat.zero_add n) hex

/-- A **downward self-reduction** for a language `L`: membership of any nonempty string `x` is
determined by a reducer `combine` applied to `L`'s answers on strictly shorter queries
`queries x`. -/
structure DownwardSelfReduction (L : Set (List Bool)) where
  /-- Strictly shorter queries issued for input `x`. -/
  queries : List Bool → List (List Bool)
  /-- Every query for a nonempty string is strictly shorter than `x`. -/
  queries_shorter : ∀ x : List Bool, x ≠ [] → ∀ q ∈ queries x, q.length < x.length
  /-- Combiner reconstructing the answer on `x` from oracle answers on `queries x`. -/
  combine : List Bool → List Bool → Bool
  /-- Base-case answer on the empty string. -/
  baseCorrect : [] ∈ L ↔ combine [] [] = true
  /-- Downward self-reduction soundness on nonempty strings. -/
  stepCorrect : ∀ [DecidablePred (· ∈ L)], ∀ x : List Bool, x ≠ [] →
    (x ∈ L ↔ combine x ((queries x).map fun q => decide (q ∈ L)) = true)

/-- Local violation of a downward self-reduction by a candidate algorithm `A` at input `x`. -/
def violatesLocalDSR {L : Set (List Bool)} (dsr : DownwardSelfReduction L)
    (A : List Bool → Bool) (x : List Bool) : Prop :=
  if x = [] then A [] ≠ dsr.combine [] []
  else A x ≠ dsr.combine x ((dsr.queries x).map A)

/-- **Downward self-reduction local-violation existence:** if `A` disagrees with `L` on some string
`x`, then `A` violates the local downward self-reduction equation at some string `y` with
`y.length ≤ x.length`. -/
theorem dsr_disagreement_implies_local_violation {L : Set (List Bool)}
    (dsr : DownwardSelfReduction L) (A : List Bool → Bool) :
    ∀ n : ℕ, ∀ x : List Bool, x.length ≤ n → (x ∈ L ↔ A x = false) →
      ∃ y : List Bool, y.length ≤ x.length ∧ violatesLocalDSR dsr A y := by
  classical
  intro n
  induction n with
  | zero =>
    intro x hx hdis
    have hxnil : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    subst hxnil
    refine ⟨[], le_rfl, ?_⟩
    simp only [violatesLocalDSR, ↓reduceIte]
    have hb := dsr.baseCorrect
    cases hA : A [] <;> cases hC : dsr.combine [] [] <;> simp_all
  | succ n ih =>
    intro x hx hdis
    by_cases hxnil : x = []
    · subst hxnil
      refine ⟨[], le_rfl, ?_⟩
      simp only [violatesLocalDSR, ↓reduceIte]
      have hb := dsr.baseCorrect
      cases hA : A [] <;> cases hC : dsr.combine [] [] <;> simp_all
    · by_cases hqdis : ∃ q ∈ dsr.queries x, (q ∈ L ↔ A q = false)
      · obtain ⟨q, hqmem, hq⟩ := hqdis
        have hqlt : q.length < x.length := dsr.queries_shorter x hxnil q hqmem
        obtain ⟨y, hyq, hyviol⟩ := ih q (by omega) hq
        exact ⟨y, hyq.trans hqlt.le, hyviol⟩
      · refine ⟨x, le_rfl, ?_⟩
        simp only [violatesLocalDSR, hxnil, ↓reduceIte]
        have hmap : (dsr.queries x).map A = (dsr.queries x).map (fun q => decide (q ∈ L)) := by
          refine List.map_congr_left fun q hqmem => ?_
          have hno : ¬ (q ∈ L ↔ A q = false) := fun h => hqdis ⟨q, hqmem, h⟩
          cases hAq : A q
          · have hnot : q ∉ L := fun hm => hno (iff_of_true hm hAq)
            simp [hnot]
          · have hmem : q ∈ L := by
              by_contra hnot
              exact hno (iff_of_false hnot (hAq ▸ Bool.false_ne_true.symm))
            simp [hmem]
        rw [hmap]
        have hstep := dsr.stepCorrect x hxnil
        cases hAx : A x <;>
          cases hCx : dsr.combine x ((dsr.queries x).map fun q => decide (q ∈ L)) <;>
          simp_all

/-- **Shortest local violation is a genuine counterexample:** if `x` is a minimal-length local
violation of `dsr` by `A`, then `A` genuinely disagrees with `L` at `x`. -/
theorem dsr_shortest_violation_is_counterexample {L : Set (List Bool)}
    (dsr : DownwardSelfReduction L) (A : List Bool → Bool) {x : List Bool}
    (hviol : violatesLocalDSR dsr A x)
    (hmin : ∀ y : List Bool, y.length < x.length → ¬ violatesLocalDSR dsr A y) :
    x ∈ L ↔ A x = false := by
  classical
  by_cases hxnil : x = []
  · subst hxnil
    simp only [violatesLocalDSR, ↓reduceIte] at hviol
    have hb := dsr.baseCorrect
    cases hA : A [] <;> cases hC : dsr.combine [] [] <;> simp_all
  · have hagree : ∀ y : List Bool, y.length < x.length → (y ∈ L ↔ A y = true) := by
      intro y hy
      by_contra hbad
      have hdis : y ∈ L ↔ A y = false := by
        cases hAy : A y <;> simp_all
      obtain ⟨z, hzy, hzviol⟩ :=
        dsr_disagreement_implies_local_violation dsr A y.length y le_rfl hdis
      exact hmin z (hzy.trans_lt hy) hzviol
    have hmap : (dsr.queries x).map A = (dsr.queries x).map (fun q => decide (q ∈ L)) := by
      refine List.map_congr_left fun q hqmem => ?_
      have hq := hagree q (dsr.queries_shorter x hxnil q hqmem)
      cases hAq : A q <;> simp_all
    simp only [violatesLocalDSR, hxnil, ↓reduceIte, hmap] at hviol
    have hstep := dsr.stepCorrect x hxnil
    cases hAx : A x <;>
      cases hCx : dsr.combine x ((dsr.queries x).map fun q => decide (q ∈ L)) <;>
      simp_all

/-- Inner product modulo `2` over `BitString m`: parity of the number of positions where both
bitstrings are `true`. -/
def gf2Dot {m : ℕ} (r x : BitString m) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin m => r i = true ∧ x i = true).card)

/-- **Exact `GF(2)` hyperplane separation:** for any two distinct bitstrings `x ≠ y` in
`BitString m`, the linear functional `r ↦ gf2Dot r x` disagrees with `r ↦ gf2Dot r y` on
exactly half (`2 ^ (m - 1)`) of all `r ∈ BitString m`. -/
theorem gf2Dot_separates_distinct_half {m : ℕ} {x y : BitString m} (hxy : x ≠ y) :
    2 * (Finset.univ.filter fun r : BitString m => gf2Dot r x ≠ gf2Dot r y).card = 2 ^ m := by
  have hex : ∃ i : Fin m, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let flip (r : BitString m) : BitString m := fun i => if i = i₀ then !r i else r i
  have hflip_invol : Function.Involutive flip := by
    intro r
    funext i
    simp only [flip]
    split_ifs <;> simp
  have hflip_dot (r : BitString m) (z : BitString m) :
      gf2Dot (flip r) z = xor (gf2Dot r z) (z i₀) := by
    unfold gf2Dot
    let S := Finset.univ.filter fun i : Fin m => r i = true ∧ z i = true
    let T := Finset.univ.filter fun i : Fin m => flip r i = true ∧ z i = true
    change decide (Odd T.card) = xor (decide (Odd S.card)) (z i₀)
    cases hz : z i₀
    · have hST : T = S := by
        ext i
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, flip]
        by_cases hi : i = i₀
        · subst hi; simp [hz]
        · simp [hi]
      rw [hST, Bool.xor_false]
    · cases hr : r i₀
      · have hnot : i₀ ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hr, Bool.false_eq_true,
            false_and, not_false_eq_true]
        have hT : T = insert i₀ S := by
          ext i
          simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
          by_cases hi : i = i₀
          · subst hi; simp [hr, hz]
          · simp [hi]
        rw [hT, Finset.card_insert_of_notMem hnot, Bool.xor_true]
        rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hnotOdd : ¬ Odd S.card := fun ⟨l, hl⟩ => by omega
          have hodd1 : Odd (S.card + 1) := ⟨k, by omega⟩
          simp [hnotOdd, hodd1]
        · have hodd : Odd S.card := ⟨k, hk⟩
          have heven : ¬ Odd (S.card + 1) := fun ⟨l, hl⟩ => by omega
          simp [hodd, heven]
      · have hS : S = insert i₀ T := by
          ext i
          simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
          by_cases hi : i = i₀
          · subst hi; simp [hr, hz]
          · simp [hi]
        have hnotT : i₀ ∉ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, flip, ↓reduceIte, hr,
            Bool.not_true, Bool.false_eq_true, false_and, not_false_eq_true]
        rw [hS, Finset.card_insert_of_notMem hnotT, Bool.xor_true]
        rcases Nat.even_or_odd T.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hnotOdd : ¬ Odd T.card := fun ⟨l, hl⟩ => by omega
          have hodd1 : Odd (T.card + 1) := ⟨k, by omega⟩
          simp [hnotOdd, hodd1]
        · have hodd : Odd T.card := ⟨k, hk⟩
          have heven : ¬ Odd (T.card + 1) := fun ⟨l, hl⟩ => by omega
          simp [hodd, heven]
  have hflip_ne (r : BitString m) :
      (gf2Dot (flip r) x ≠ gf2Dot (flip r) y) ↔ ¬ (gf2Dot r x ≠ gf2Dot r y) := by
    rw [hflip_dot r x, hflip_dot r y]
    cases hgx : gf2Dot r x <;> cases hgy : gf2Dot r y <;> cases hx : x i₀ <;> cases hy : y i₀ <;>
      simp_all
  have hbij :
      (Finset.univ.filter fun r : BitString m => gf2Dot r x ≠ gf2Dot r y).card =
      (Finset.univ.filter fun r : BitString m => ¬ (gf2Dot r x ≠ gf2Dot r y)).card := by
    refine Finset.card_bij (fun r _ => flip r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact fun h => ((hflip_ne r).mp h) hr
    · intro r₁ _ r₂ _ h
      exact hflip_invol.injective h
    · intro r hr
      refine ⟨flip r, ?_, hflip_invol r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (hflip_ne r).mpr hr
  have hsum := card_filter_add_card_filter_not (fun r : BitString m => gf2Dot r x ≠ gf2Dot r y)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  omega

/-! ### Unconditional `R_{K^t}` phase transition and `rK^t_{2/3}` counting bounds -/

/-- The language `R_{K^t, c}` of `K^t`-incompressible strings at threshold `|x| - c`:
strings `x` with `timeBounded t x ≥ |x| - c`. -/
def incompressibleKT (t : ℕ → ℕ) (c : ℕ) : Set (List Bool) :=
  {x : List Bool | (x.length - c : ℕ) ≤ timeBounded t x}

open Classical in
/-- Exact finite-slice counting lower bound for `incompressibleKT t c` on `BitString n`. -/
theorem card_incompressibleKT_ge (t : ℕ → ℕ) (n c : ℕ) :
    2 ^ n - 2 ^ (n - c) + 1 ≤
      (Finset.univ.filter fun x : BitString n =>
        List.ofFn x ∈ incompressibleKT t c).card := by
  have hlt := two_pow_lt_ncard_setOf_length_eq_le_timeBounded_add t n c
  have heq :
      {x : List Bool | x.length = n ∧ (n - c : ℕ) ≤ timeBounded t x}.ncard =
      (Finset.univ.filter fun x : BitString n => List.ofFn x ∈ incompressibleKT t c).card := by
    rw [← Set.ncard_coe_finset]
    have hbij :
        {x : List Bool | x.length = n ∧ (n - c : ℕ) ≤ timeBounded t x} =
        List.ofFn '' (↑(Finset.univ.filter fun x : BitString n =>
          List.ofFn x ∈ incompressibleKT t c) : Set (BitString n)) := by
      ext w
      constructor
      · rintro ⟨hwlen, htb⟩
        refine ⟨BitString.ofList n w, ?_, BitString.ofFn_ofList hwlen⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [incompressibleKT, Set.mem_ofPred_eq, BitString.ofFn_ofList hwlen, hwlen] using
          htb
      · rintro ⟨x, hx, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        exact ⟨List.length_ofFn, by
          simpa only [incompressibleKT, Set.mem_ofPred_eq, List.length_ofFn] using hx.2⟩
    rw [hbij, Set.ncard_image_of_injective _ List.ofFn_injective]
  rw [heq] at hlt
  have hpow : 2 ^ (n - c) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (Nat.sub_le n c)
  omega

open Classical in
/-- At slack `c = 2` and `n ≥ 2`, at least `2 / 3` of all `n`-bit strings lie in
`incompressibleKT t 2`. -/
theorem incompressibleKT_two_ge_two_thirds (t : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 * 2 ^ n ≤
      3 * (Finset.univ.filter fun x : BitString n => List.ofFn x ∈ incompressibleKT t 2).card := by
  have h := card_incompressibleKT_ge t n 2
  have hpow : 4 * 2 ^ (n - 2) = 2 ^ n := by
    calc 4 * 2 ^ (n - 2) = 2 ^ 2 * 2 ^ (n - 2) := by norm_num
      _ = 2 ^ (2 + (n - 2)) := (pow_add 2 2 (n - 2)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_of_le hn]
  omega

/-- The trivial uniform `n`-coin sampler outputting its `n` random bits directly. -/
def uniformCoinRefuter : CoinRefuter id := fun _ r => List.ofFn r

/-- **Positive side of the `R_{K^t}` phase transition:** uniform `n`-coin sampling is a `BPP`
refuter for `incompressibleKT t 2` against the constant-false algorithm `fun _ => false`. -/
theorem uniformCoinRefuter_is_bpp_refuter_incompressibleKT (t : ℕ → ℕ) :
    IsBPPRefuterForAgainst (incompressibleKT t 2) (fun _ => false) uniformCoinRefuter := by
  classical
  refine eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
  have h := incompressibleKT_two_ge_two_thirds t hn
  have hgood :
      refuterGoodCount (incompressibleKT t 2) (fun _ => false) uniformCoinRefuter n =
      (Finset.univ.filter fun x : BitString n => List.ofFn x ∈ incompressibleKT t 2).card := by
    unfold refuterGoodCount uniformCoinRefuter
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn, id_eq, iff_true]
  rw [hgood]
  exact h

/-- **Negative side of the `R_{K^t}` phase transition (unconditional):**
for every superpolynomial time bound `t` (eventually dominating every monomial `n ^ d`) and every
slack `c_gap`, NO polynomial-time unary refuter `R : ℕ → List Bool` can refute `fun _ => false` on
`incompressibleKT t c_gap` — not even infinitely often. -/
theorem no_polytime_io_refuter_incompressibleKT_against_constFalse
    {t : ℕ → ℕ} (ht_super : ∀ d : ℕ, ∀ᶠ n in atTop, n ^ d ≤ t n) (c_gap : ℕ)
    {R : ℕ → List Bool} (hR : ComputableInPolyTime R encUnary encBits) :
    ¬ IsIORefuterForAgainst (incompressibleKT t c_gap) (fun _ => false) R := by
  intro href
  obtain ⟨C, D, cSim, hbound⟩ := exists_timeBounded_of_computableInPolyTime_unary hR
  have hpoly_le : ∀ᶠ n in atTop,
      C * ((2 * n + 1) ^ D * (n.size + 1) ^ D + 1) ≤ t n := by
    filter_upwards [ht_super (4 * D + C + 1), eventually_ge_atTop 4] with n htn hn4
    have hnsize : n.size + 1 ≤ 2 * n + 1 := by
      have := Nat.size_le_self n
      omega
    have h2n1 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    have hprod : (2 * n + 1) ^ D * (n.size + 1) ^ D ≤ n ^ (4 * D) := by
      calc (2 * n + 1) ^ D * (n.size + 1) ^ D
          ≤ (n ^ 2) ^ D * (n ^ 2) ^ D :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h2n1 D)
              (Nat.pow_le_pow_left (hnsize.trans h2n1) D)
        _ = n ^ (2 * D) * n ^ (2 * D) := by rw [← pow_mul]
        _ = n ^ (4 * D) := by rw [← pow_add]; ring_nf
    have h1 : 1 ≤ n ^ (4 * D) := Nat.one_le_pow _ _ (by omega)
    have hC : C ≤ n ^ C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) C)
    have hstep : C * ((2 * n + 1) ^ D * (n.size + 1) ^ D + 1) ≤ n ^ (4 * D + C + 1) := by
      calc C * ((2 * n + 1) ^ D * (n.size + 1) ^ D + 1)
          ≤ n ^ C * (2 * n ^ (4 * D)) := Nat.mul_le_mul hC (by omega)
        _ ≤ n ^ C * (n * n ^ (4 * D)) := by gcongr; omega
        _ = n ^ (4 * D + C + 1) := by rw [pow_add, pow_add, pow_one]; ring
    exact hstep.trans htn
  have hlog_small : ∀ᶠ n in atTop, n.size + cSim < n - c_gap := by
    filter_upwards [eventually_ge_atTop (2 * (cSim + c_gap + 4) + 16)] with n hn
    have h2size : 2 ^ (n.size - 1) ≤ n := by
      have hpos : 0 < n.size := Nat.size_pos.mpr (by omega)
      exact not_lt.mp (Nat.size_le.not.mp (by omega))
    have hlin : ∀ m : ℕ, 4 ≤ m → 2 * m ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    by_cases hs : 5 ≤ n.size
    · have h1 := hlin (n.size - 1) (by omega)
      omega
    · omega
  obtain ⟨n, ⟨hlen, hdis⟩, htn, hsmall⟩ := (href.and_eventually (hpoly_le.and hlog_small)).exists
  have hmem : R n ∈ incompressibleKT t c_gap := hdis.mpr rfl
  have hle := hbound n t (hlen.symm ▸ htn)
  have hge : ((n - c_gap : ℕ) : ℕ∞) ≤ timeBounded t (R n) := by
    simpa only [incompressibleKT, Set.mem_ofPred_eq, hlen] using hmem
  have hcontra : ((n - c_gap : ℕ) : ℕ∞) ≤ (n.size + cSim : ℕ) := hge.trans hle
  exact (not_le_of_gt hsmall) (Nat.cast_le.mp hcontra)

/-- **Unique heavy output lemma for randomized time-bounded Kolmogorov complexity (`rK^t_{2/3}`):**
for any randomized map `eval : BitString r → List Bool`, at most one output string `x` can be
produced on strictly more than half of the `2 ^ r` coin strings. -/
theorem heavy_output_unique_of_gt_half {r : ℕ} (eval : BitString r → List Bool)
    {x y : List Bool}
    (hx : 2 ^ r < 2 * (Finset.univ.filter fun w : BitString r => eval w = x).card)
    (hy : 2 ^ r < 2 * (Finset.univ.filter fun w : BitString r => eval w = y).card) :
    x = y := by
  by_contra hne
  have hdisj :
      Disjoint (Finset.univ.filter fun w : BitString r => eval w = x)
        (Finset.univ.filter fun w : BitString r => eval w = y) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hunion :
      (Finset.univ.filter fun w : BitString r => eval w = x).card +
      (Finset.univ.filter fun w : BitString r => eval w = y).card ≤ 2 ^ r := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_univ
      ((Finset.univ.filter fun w : BitString r => eval w = x) ∪
        (Finset.univ.filter fun w : BitString r => eval w = y))
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle
  omega

/-- A string `x` has randomized time-bounded complexity `< k` with respect to an indexed family of
randomized decoders `dec : List Bool → BitString r → List Bool` if some program `p` of length `< k`
outputs `x` with probability at least `2 / 3`. -/
def HasRandomizedShortDesc {r : ℕ} (dec : List Bool → BitString r → List Bool)
    (k : ℕ) (x : List Bool) : Prop :=
  ∃ p : List Bool, p.length < k ∧
    2 * 2 ^ r ≤ 3 * (Finset.univ.filter fun w : BitString r => dec p w = x).card

open Classical in
/-- **Randomized incompressibility counting bound (`rK^t_{2/3}`):**
at most `2 ^ k - 1` strings of length `n` satisfy `HasRandomizedShortDesc dec k`, so all but
fewer than `2 ^ k` strings of length `n` are `rK^t_{2/3}`-incompressible; in particular, whenever
`k ≤ n`, at least `2 ^ n - 2 ^ k + 1` strings of length `n` are incompressible. -/
theorem two_pow_lt_card_randomizedIncompressible_add {r : ℕ}
    (dec : List Bool → BitString r → List Bool) (n k : ℕ) :
    2 ^ n <
      (Finset.univ.filter fun x : BitString n =>
        ¬ HasRandomizedShortDesc dec k (List.ofFn x)).card + 2 ^ k := by
  let short := Finset.univ.filter fun x : BitString n =>
    HasRandomizedShortDesc dec k (List.ofFn x)
  have hshort_lt : short.card < 2 ^ k := by
    let chooseProg (x : BitString n) : List Bool :=
      if h : HasRandomizedShortDesc dec k (List.ofFn x) then h.choose else []
    have hchoose {x : BitString n} (hx : x ∈ short) :
        (chooseProg x).length < k ∧
        2 * 2 ^ r ≤ 3 * (Finset.univ.filter fun w : BitString r =>
          dec (chooseProg x) w = List.ofFn x).card := by
      have h : HasRandomizedShortDesc dec k (List.ofFn x) := (Finset.mem_filter.mp hx).2
      simpa only [chooseProg, h, ↓reduceDIte] using h.choose_spec
    have hinj : Set.InjOn chooseProg (short : Set (BitString n)) := by
      intro x hx y hy heq
      have hx' := hchoose hx
      have hy' := hchoose hy
      rw [heq] at hx'
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hxy := heavy_output_unique_of_gt_half (dec (chooseProg y))
        (x := List.ofFn x) (y := List.ofFn y) (by omega) (by omega)
      exact List.ofFn_injective hxy
    have himg : (short : Set (BitString n)).encard ≤ {p : List Bool | p.length < k}.encard :=
      Set.encard_le_encard_of_injOn (fun x hx => (hchoose hx).1) hinj
    have hlt_enc : (short : Set (BitString n)).encard < 2 ^ k := by
      have htop : {p : List Bool | p.length < k}.encard ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp)
          (le_self_add.trans_eq (BitString.encard_setOf_length_lt_add_one k))
      rw [← ENat.add_one_le_iff (ne_top_of_le_ne_top htop himg),
        ← BitString.encard_setOf_length_lt_add_one k]
      exact add_le_add_left himg 1
    rw [Set.encard_coe_eq_coe_finsetCard] at hlt_enc
    exact_mod_cast hlt_enc
  have hcompl := card_filter_add_card_filter_not
    (fun x : BitString n => HasRandomizedShortDesc dec k (List.ofFn x))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcompl
  dsimp only [short] at hshort_lt
  omega

open Classical in
/-- Corollary of `two_pow_lt_card_randomizedIncompressible_add`: for `k ≤ n`, at least
`2 ^ n - 2 ^ k + 1` strings of length `n` are `rK^t_{2/3}`-incompressible. -/
theorem card_randomizedIncompressible_ge {r : ℕ} (dec : List Bool → BitString r → List Bool)
    {n k : ℕ} (hk : k ≤ n) :
    2 ^ n - 2 ^ k + 1 ≤
      (Finset.univ.filter fun x : BitString n =>
        ¬ HasRandomizedShortDesc dec k (List.ofFn x)).card := by
  have h := two_pow_lt_card_randomizedIncompressible_add dec n k
  have hpow : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hk
  omega

/-- **General easy-instance deterministic refuter barrier:** if `A` agrees with `L` on every
string in an "easy" set `Easy`, and a refuter `R` eventually outputs strings inside `Easy`, then
`R` cannot refute `A` on `L` (not even infinitely often). -/
theorem no_io_refuter_when_outputs_land_in_easy_set {L Easy : Set (List Bool)}
    {A : List Bool → Bool} {R : ℕ → List Bool}
    (hagree : ∀ x ∈ Easy, x ∈ L ↔ A x = true)
    (hland : ∀ᶠ n in atTop, R n ∈ Easy) :
    ¬ IsIORefuterForAgainst L A R := by
  intro href
  obtain ⟨n, ⟨-, hdis⟩, heasy⟩ := (href.and_eventually hland).exists
  have h1 := hagree (R n) heasy
  cases hA : A (R n) <;> simp_all

open Classical in
/-- **General easy-instance `BPP` refuter barrier:** if `A` agrees with `L` on `Easy` and for
infinitely many `n`, strictly more than `1 / 3` of coins land in `Easy`, then `R` cannot be a
`BPP` refuter for `L` against `A`. -/
theorem no_bpp_refuter_when_outputs_land_in_easy_set {r : ℕ → ℕ} {L Easy : Set (List Bool)}
    {A : List Bool → Bool} {R : CoinRefuter r}
    (hagree : ∀ x ∈ Easy, x ∈ L ↔ A x = true)
    (hland : ∃ᶠ n in atTop,
      2 ^ (r n) < 3 * (Finset.univ.filter fun w : BitString (r n) => R n w ∈ Easy).card) :
    ¬ IsBPPRefuterForAgainst L A R := by
  intro hbpp
  obtain ⟨n, heasy, hgood⟩ := (hland.and_eventually hbpp).exists
  have hdisj :
      Disjoint
        (Finset.univ.filter fun w : BitString (r n) => R n w ∈ Easy)
        (Finset.univ.filter fun w : BitString (r n) =>
          (R n w).length = n ∧ (R n w ∈ L ↔ A (R n w) = false)) := by
    refine Finset.disjoint_filter.mpr fun w _ hwEasy ⟨_, hwDis⟩ => ?_
    have h1 := hagree (R n w) hwEasy
    cases hA : A (R n w) <;> simp_all
  have hunion :
      (Finset.univ.filter fun w : BitString (r n) => R n w ∈ Easy).card +
      refuterGoodCount L A R n ≤ 2 ^ (r n) := by
    unfold refuterGoodCount
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_univ
      ((Finset.univ.filter fun w : BitString (r n) => R n w ∈ Easy) ∪
        (Finset.univ.filter fun w : BitString (r n) =>
          (R n w).length = n ∧ (R n w ∈ L ↔ A (R n w) = false)))
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle
  omega

end RefutersAndRKt

/-! ## : Worst-case to average-case meta-complexity implications for `NP` and `PH` -/

section MetaComplexityConsequences

/-- **Deterministic `NP`-hardness of a promise problem (such as `GapMCSP`, `GapMINKT`, or
`GapMKtP`) in `PromiseP` collapses `P = NP = BPP = PH` for every encoding.** -/
theorem collapses_of_promise_npHard_mem_PromiseP {β : Type} {encB : β ↪ List Bool}
    {Q : PromiseProblem β} (hHard : PromiseProblem.NPHard encB Q) (hP : Q ∈ PromiseP encB)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc ∧ BPP enc = P enc ∧ PH enc = P enc := by
  have hNPsub : ∀ {γ : Type} (encG : γ ↪ List Bool), NP encG ⊆ P encG :=
    fun encG => hHard.NP_subset_P_of_mem_PromiseP hP encG
  exact ⟨hHard.P_eq_NP_of_mem_PromiseP hP enc,
    BPP_eq_P_of_NP_subset_P hNPsub,
    PH_eq_P_of_NP_subset_P hNPsub⟩

/-- **Randomized one-sided `NP`-hardness of a promise problem in `PromiseBPP` collapses `PH = Σ₂`**
for every encoding, via `NP ⊆ BPP ⊆ P/poly` and the Karp–Lipton theorem. -/
theorem PH_eq_SigmaP_two_of_forall_rpReducible_mem_PromiseBPP {β : Type} {encB : β ↪ List Bool}
    {Q : PromiseProblem β}
    (hHard : ∀ {γ : Type} (encG : γ ↪ List Bool), ∀ A ∈ NP encG,
      RPReducible encG encB (PromiseProblem.ofSet A) Q)
    (hBPP : Q ∈ PromiseBPP encB) {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ BPP enc ∧ PH enc = SigmaP 2 enc := by
  have hNPsub : ∀ {γ : Type} (encG : γ ↪ List Bool), NP encG ⊆ BPP encG :=
    fun encG => NP_subset_BPP_of_forall_rpReducible (hHard encG) hBPP
  exact ⟨hNPsub enc, PH_eq_SigmaP_two_of_NP_subset_BPP hNPsub⟩

/-- **Meta-complexity collapse from `MINKT* ∈ BPP`:** if `MINKT*` is decidable in `BPP`, then
`NP ⊆ BPP` and the polynomial hierarchy collapses to `Σ₂` for every encoding. -/
theorem PH_eq_SigmaP_two_of_MINKTStar_mem_BPP (h : MINKTStar ∈ BPP MINKTStar.enc)
    {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ BPP enc ∧ PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_forall_rpReducible_mem_PromiseBPP
    (fun _ => MINKTStar.rpHard) (ofSet_mem_PromiseBPP.mpr h) enc

/-- **Hardness magnification for `GapMCSP` yields `NP ⊄ P/poly`, `P ≠ NP`, and `PH ≠ P`:**
combining near-linear `GapMCSP` circuit lower bounds with the polynomial-hierarchy collapse
criterion `PH = P ↔ P = NP`. -/
theorem separations_of_gapMCSP_hard {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), ∀ N₀ : ℕ, ∃ n ≥ N₀, ∀ F : BooleanFunction (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈
        GapMCSP.yesSet (fun m => ⌊(2 : ℝ) ^ (β * m) / (10 * m)⌋₊) → F T = true) →
      (∀ T : BitString (2 ^ n), List.ofFn T ∈
        GapMCSP.noSet (fun m => ⌊(2 : ℝ) ^ (β * m)⌋₊) → F T = false) →
      ((2 ^ n : ℕ) : ℝ) ^ (1 + ε) < complexity interpretation (single F)) :
    ¬ (NP encBits ⊆ PPolyOn encBits) ∧ P encBits ≠ NP encBits ∧ PH encBits ≠ P encBits := by
  have h1 := MCSP.not_NP_subset_PPoly_of_gapMCSP_hard hε h
  have h2 := MCSP.P_ne_NP_of_gapMCSP_hard hε h
  have h3 : PH encBits ≠ P encBits := fun hPH =>
    h2 (PH_encBits_eq_P_iff_P_encBits_eq_NP.mp hPH)
  exact ⟨h1, h2, h3⟩

/-- **Zero-error average-case circuit upper bound for `GapMCSP` under `NP ⊆ P/poly`:**
under `NP ⊆ P/poly`, `GapMCSP[s₁, s₂]` admits circuits of size `2 ^ n * c * (n + s₂ n + 1) ^ c`
whose `Option`-lifted evaluation is an errorless heuristic with `0` unknown rate at every length
`2 ^ n`. -/
theorem exists_errorlessHeuristic_gapMCSP_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (s₁ s₂ : ℕ → ℕ) (hs : ∀ m, s₁ m ≤ s₂ m) (n : ℕ),
      ∃ F : BooleanFunction (2 ^ n),
        complexity interpretation (single F) ≤ 2 ^ n * c * (n + s₂ n + 1) ^ c ∧
        IsErrorlessHeuristicOn (GapMCSP s₁ s₂ hs) (2 ^ n) 0
          (fun w => some (F (BitString.ofList (2 ^ n) w))) := by
  obtain ⟨c, hc, hsep⟩ := MCSP.exists_gapMCSP_separator_of_NP_subset_PPoly hNP
  refine ⟨c, hc, fun s₁ s₂ hs n => ?_⟩
  obtain ⟨F, hFsize, hyes, hno⟩ := hsep s₁ s₂ n (hs n)
  refine ⟨F, hFsize, ?_⟩
  refine ⟨fun T hT h => ?_, fun T hT h => ?_, by simp⟩
  · rw [BitString.ofList_ofFn] at h
    exact Bool.noConfusion ((hno T hT).symm.trans (Option.some.inj h))
  · rw [BitString.ofList_ofFn] at h
    exact Bool.noConfusion ((hyes T hT).symm.trans (Option.some.inj h))

/-- **Constructive separation of an `NP` language from `P` implies `P ≠ NP` and `PH ≠ P`:**
if some `L ∈ NP encBits` admits either a deterministic infinitely-often refuter or a `BPP` refuter
against every polynomial-time Boolean algorithm, then `L ∉ P encBits`, `P encBits ≠ NP encBits`,
and `PH encBits ≠ P encBits`. -/
theorem P_ne_NP_and_PH_ne_P_of_constructive_separation_NP {L : Set (List Bool)}
    (hL : L ∈ NP encBits)
    (href : ∀ A : List Bool → Bool, ComputableInPolyTime A encBits encBool →
      (∃ R : ℕ → List Bool, IsIORefuterForAgainst L A R) ∨
      (∃ r : ℕ → ℕ, ∃ R : CoinRefuter r, IsBPPRefuterForAgainst L A R)) :
    L ∉ P encBits ∧ P encBits ≠ NP encBits ∧ PH encBits ≠ P encBits := by
  have hnotP : L ∉ P encBits := by
    intro hLP
    obtain ⟨A, hApoly, hAdec⟩ := mem_P.mp hLP
    rcases href A hApoly with ⟨R, hR⟩ | ⟨r, R, hR⟩
    · exact not_decides_of_isIORefuterForAgainst hR hAdec
    · exact not_decides_of_isBPPRefuterForAgainst hR hAdec
  have hPneNP : P encBits ≠ NP encBits := fun hEq => hnotP (hEq ▸ hL)
  have hPHneP : PH encBits ≠ P encBits := fun hPH =>
    hPneNP (PH_encBits_eq_P_iff_P_encBits_eq_NP.mp hPH)
  exact ⟨hnotP, hPneNP, hPHneP⟩

/-- **Constructive separation of a `PH` language from `P` implies `PH ≠ P` and `P ≠ NP`:**
if some `L ∈ PH encBits` admits a deterministic or `BPP` refuter against every polynomial-time
algorithm, then `PH encBits ≠ P encBits` and hence `P encBits ≠ NP encBits`. -/
theorem PH_ne_P_and_P_ne_NP_of_constructive_separation_PH {L : Set (List Bool)}
    (hL : L ∈ PH encBits)
    (href : ∀ A : List Bool → Bool, ComputableInPolyTime A encBits encBool →
      (∃ R : ℕ → List Bool, IsIORefuterForAgainst L A R) ∨
      (∃ r : ℕ → ℕ, ∃ R : CoinRefuter r, IsBPPRefuterForAgainst L A R)) :
    L ∉ P encBits ∧ PH encBits ≠ P encBits ∧ P encBits ≠ NP encBits := by
  have hnotP : L ∉ P encBits := by
    intro hLP
    obtain ⟨A, hApoly, hAdec⟩ := mem_P.mp hLP
    rcases href A hApoly with ⟨R, hR⟩ | ⟨r, R, hR⟩
    · exact not_decides_of_isIORefuterForAgainst hR hAdec
    · exact not_decides_of_isBPPRefuterForAgainst hR hAdec
  have hPHneP : PH encBits ≠ P encBits := fun hEq => hnotP (hEq ▸ hL)
  have hPneNP : P encBits ≠ NP encBits := fun hEq =>
    hPHneP (PH_encBits_eq_P_iff_P_encBits_eq_NP.mpr hEq)
  exact ⟨hnotP, hPHneP, hPneNP⟩

end MetaComplexityConsequences

/-! ## : Concrete non-vacuity witnesses and checked examples -/

section NonVacuityWitnesses

/-- The all-`false` truth table of length `2 ^ n` lies in `GapMCSP.yesSet (fun _ => 1)`
(a single constant-`false` gate computes the constant-false Boolean function). -/
theorem constFalse_mem_gapMCSP_yesSet (n : ℕ) :
    List.ofFn (fun _ : Fin (2 ^ n) => false) ∈ GapMCSP.yesSet (fun _ => 1) := by
  rw [GapMCSP.ofFn_mem_yesSet_iff]
  refine complexity_le_iff.mpr ?_
  let C : Circuit signature n 1 :=
    ⟨Program.gate Program.empty ⟨Boolean.Op.const false, Fin.elim0⟩,
      fun _ => Wire.gate ⟨0, Nat.zero_lt_one⟩⟩
  refine ⟨C, Circuit.computes_single_iff.mpr fun x => ?_, le_rfl⟩
  simp [C, Circuit.eval, Program.eval, Program.trace, Line.eval, interpretation]
  rfl

/-- For every `n ≥ 16`, `GapMCSP.noSet (fun m => 2 ^ m / (5 * m))` contains a concrete
`2 ^ n`-bit truth table. -/
theorem exists_mem_gapMCSP_noSet_of_le {n : ℕ} (hn : 16 ≤ n) :
    ∃ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) := by
  obtain ⟨T, hT⟩ := MCSP.exists_notMem hn
  exact ⟨T, GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP.mpr hT⟩

/-- Concrete non-vacuity of `GapMKtP`: the empty string lies in `GapMKtP.yesSet` at threshold
`copyOverhead`, and for every `n` there exists a length-`n` string in `GapMKtP.noSet` at any
threshold strictly below `n`. -/
theorem exists_gapMKtP_yes_and_no_witnesses (n : ℕ) :
    [] ∈ GapMKtP.yesSet (fun _ => copyOverhead) ∧
    ∃ x : List Bool, x.length = n ∧ ∀ s : ℕ → ℕ, s n < n → x ∈ GapMKtP.noSet s := by
  constructor
  · rw [GapMKtP.mem_yesSet_iff, mem_MKtPAt_iff]
    have h := levinKt_le_length_add []
    simpa only [List.length_nil, zero_add, Nat.clog_one_right, add_zero] using h
  · obtain ⟨x, hxlen, hplain⟩ := universalTM.exists_length_eq_le_ecomplexity n
    refine ⟨x, hxlen, fun s hsn => ?_⟩
    rw [GapMKtP.mem_noSet_iff, hxlen]
    exact lt_of_lt_of_le (by exact_mod_cast hsn) (hplain.trans (plain_le_levinKt x))

/-- Positive and negative non-vacuity witnesses for `IsErrorlessHeuristicOn`:
1. the constant-`none` heuristic fails `IsErrorlessHeuristicOn Q n δ` whenever `δ < 1`;
2. the constant-`some false` heuristic fails `IsErrorlessHeuristicOn Q n δ` whenever `Q.yes`
   contains some string of length `n`. -/
theorem not_isErrorlessHeuristicOn_const_none {Q : PromiseProblem (List Bool)} {n : ℕ} {δ : ℝ}
    (hδ : δ < 1) :
    ¬ IsErrorlessHeuristicOn Q n δ (fun _ => none) := by
  intro hH
  have hunk := hH.unknown_rate_le
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_self h2n.ne'] at hunk
  linarith

theorem not_isErrorlessHeuristicOn_const_false_of_yes_nonempty {Q : PromiseProblem (List Bool)}
    {n : ℕ} {δ : ℝ} {x : BitString n} (hx : List.ofFn x ∈ Q.yes) :
    ¬ IsErrorlessHeuristicOn Q n δ (fun _ => some false) :=
  fun hH => hH.no_false_negative x hx rfl

/-- The parity language: bitstrings containing an odd number of `true` bits. -/
def parityLang : Set (List Bool) :=
  {x | x.foldl xor false = true}

/-- Concrete refuter separating `parityLang` from any algorithm that is constant on length-`n`
strings (`n ≥ 1`): output `0^n` if `A(0^n) = true`, and `1 0^{n-1}` otherwise. -/
def parityConstRefuter (A : List Bool → Bool) (n : ℕ) : List Bool :=
  if A (List.replicate n false) then List.replicate n false
  else true :: List.replicate (n - 1) false

theorem parityConstRefuter_separates_const {A : List Bool → Bool}
    (hconst : ∀ n, ∀ x y : List Bool, x.length = n → y.length = n → A x = A y) :
    IsRefuterForAgainst parityLang A (parityConstRefuter A) := by
  have hzeros : ∀ m : ℕ, (List.replicate m false).foldl xor false = false := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simpa only [List.replicate_succ, List.foldl_cons, Bool.false_xor] using ih
  have hone : ∀ m : ℕ, (true :: List.replicate m false).foldl xor false = true := by
    intro m
    have hacc : ∀ k : ℕ, (List.replicate k false).foldl xor true = true := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simpa only [List.replicate_succ, List.foldl_cons, Bool.xor_false] using ih
    simpa only [List.foldl_cons, Bool.false_xor] using hacc m
  refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  unfold parityConstRefuter
  split_ifs with hA
  · refine ⟨List.length_replicate, ?_⟩
    simp only [parityLang, Set.mem_ofPred_eq, hzeros, hA, Bool.false_eq_true, Bool.true_eq_false]
  · have hlen : (true :: List.replicate (n - 1) false).length = n := by
      simp only [List.length_cons, List.length_replicate]
      omega
    have hAeq : A (true :: List.replicate (n - 1) false) = false := by
      rw [hconst n _ (List.replicate n false) hlen List.length_replicate]
      exact Bool.eq_false_iff.mpr hA
    refine ⟨hlen, ?_⟩
    simp only [parityLang, Set.mem_ofPred_eq, hone, hAeq]

end NonVacuityWitnesses

end Cslib.MCSP.WorstToAverage
