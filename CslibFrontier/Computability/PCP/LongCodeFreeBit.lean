/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PCP.Robustness
public import CslibFrontier.Computability.PCP.Approximation.FGLSS
public import CslibFrontier.Computability.PCP.Approximation.FGLSSRuntime
public import CslibFrontier.Computability.PCP.Approximation.Hastad
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Foundations.BooleanAnalysis.Linearity
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long Code Encoding, Fourier Dictatorship Testing, and Free-Bit PCP Reductions

This module develops a unified framework connecting Long Code encodings, negation-consistent
folding, Fourier-analytic dictatorship and linearity tests, the free-bit complexity parameter of
probabilistically checkable proof (PCP) verifiers, and quantitative hardness-of-approximation
reductions for Max-3LIN and Max-Clique.

## Overview

1. **Long Code encoding and half-cube folding**:
   The Long Code of `a : α` (`Cslib.BitString.longCode a`) is injective, has singleton Fourier
   spectrum `fourierCoeff (signVal ∘ longCode a) S = [S = {a}]`, and pairs of distinct codewords
   sit at relative Hamming distance `1 / 2`. Folding around a pivot coordinate `x₀ : α` maps any
   Boolean query `f : α → Bool` to its canonical representative `foldPivotArg x₀ f` with bit
   `false` at `x₀`, flipping the answer when `f x₀ = true`. This yields an explicit bijection
   `halfCubeEquivOdd x₀` between unrestricted half-cube proof tables and odd (folded) Long Code
   tables, structurally eliminating all even-degree Fourier mass and enforcing balancedness.
2. **Folded 3-query noisy linearity and dictatorship testing**:
   On folded tables `A : (α → Bool) → Bool`, the noisy 3-query linearity test
   `Cslib.PCP.Hastad.linearProb id δ A A` sums exclusively over odd-cardinality Fourier
   characters. For `0 < δ < 1 / 2`, acceptance probability is at most `1 - δ`, with equality if
   and only if `A` is a Long Code codeword (`linearProb_id_eq_one_sub_iff_exists_longCode`).
   Conversely, any folded table passing with probability at least `1 / 2 + ε` has an odd Fourier
   character with damped coefficient at least `2 * ε`, bounded degree at most
   `log (1 / (2 * ε)) / (2 * δ)`, and a coordinate of `(1 - 2 * δ)`-stable influence at least
   `4 * ε ^ 2`, giving a constant-size dictator list-decoding bound independent of `|α|`.
3. **Graph free-bit Long Code dictatorship test**:
   For any simple edge set `E` on `m` vertices (`IsSimpleEdgeSet E`), sampling `m` independent
   uniform inputs `g : Fin m → (α → Bool)` and checking `A (g u + g v + μ_e) = (A (g u) ^^ A (g v))`
   across all edges `e = (u, v) ∈ E` makes `m + #E` queries while using exactly `m` free bits
   (`2 ^ m` accepting answer patterns out of `2 ^ (m + #E)`). Valid Long Codes pass with
   probability `(1 - δ) ^ #E`. By Plancherel's identity and Cauchy–Schwarz across any active
   edge, any table whose damped Fourier coefficients are bounded by `M` satisfies
   `|graphLinearTestProb E δ A - (1 / 2) ^ #E| ≤ (1 - (1 / 2) ^ #E) * M`. On folded tables with
   bounded `(1 - 2 * δ)`-stable influences, acceptance is at most
   `(1 / 2) ^ #E + (1 - (1 / 2) ^ #E) * √τ`. For the complete graph `K_m`, the ratio of free bits
   to check count is `2 / (m - 1)`, approaching zero as `m → ∞`.
4. **Free-bit complexity of PCP verifiers and FGLSS graph size**:
   A nonadaptive verifier `V : Cslib.Complexity.PCPVerifier α` has free-bit complexity at most
   `f : ℝ` (`HasFreeBits V f`) when each random string admits at most `2 ^ f` self-consistent
   accepting views (`fglssFiberCard V a ρ ≤ 2 ^ f`). This bounds the vertex count of the FGLSS
   conflict graph and its complement by `2 ^ (V.coins a + f)`. Under `k`-fold independent
   repetition (`PCPVerifier.repeatAll k`), free bits scale additively (`k * f`) while
   completeness and soundness raise to the `k`-th power, leaving the amortized free-bit parameter
   `amortizedFreeBits c s f = f / log₂ (c / s)` invariant. When `N ≤ 2 ^ (r + f)` and
   `r ≤ α * log₂ (c / s)`, the resulting clique gap satisfies
   `N ^ (1 / (α + amortizedFreeBits c s f)) ≤ c / s`.
5. **Tight hardness-of-approximation reductions (Max-3LIN and Max-Clique)**:
   Every three-variable parity constraint on distinct variables admits exactly `4 = 2 ^ 2`
   accepting bit triples (`2` free bits). Mapping a 3-LIN system `F` to its explicit 2-free-bit
   consistency graph `threeLinCliqueGraph F` produces `4 * F.length` vertices with exact clique
   number `(1 - F.unsatVal CSP.paritySem) * F.length` in polynomial time. Composing with
   imperfect-completeness hardness of `GapExactThreeLin` establishes NP-hardness of
   `GapCliqueDensity ((1 - δ) / 4) ((1 / 2 + ε) / 4)` for all `1 / 2 + ε < 1 - δ`, and strong
   graph powers amplify this to arbitrarily large constant clique-density ratios
   `((1 - δ) / (1 / 2 + ε)) ^ k` with exact `4 ^ k` vertex blowup.

## Main definitions

* `Cslib.PCP.LongCodeFreeBit.foldPivotArg`, `Cslib.PCP.LongCodeFreeBit.halfCubeEquivOdd`:
  half-cube canonical representative and bijection between raw half-tables and folded tables.
* `Cslib.PCP.LongCodeFreeBit.IsSimpleEdgeSet`, `Cslib.PCP.LongCodeFreeBit.completeGraphEdges`,
  `Cslib.PCP.LongCodeFreeBit.graphLinearTestProb`: multi-edge free-bit Long Code dictatorship
  test.
* `Cslib.PCP.LongCodeFreeBit.acceptingAnswersCard`, `Cslib.PCP.LongCodeFreeBit.fglssFiberCard`,
  `Cslib.PCP.LongCodeFreeBit.HasFreeBits`, `Cslib.PCP.LongCodeFreeBit.IsFreeBitPCPVerifier`,
  `Cslib.PCP.LongCodeFreeBit.FreeBitPCP`, `Cslib.PCP.LongCodeFreeBit.amortizedFreeBits`:
  free-bit complexity parameters and complexity classes for PCP verifiers.
* `Cslib.PCP.LongCodeFreeBit.GapCliqueDensity`, `Cslib.PCP.LongCodeFreeBit.threeLinCliqueGraph`,
  `Cslib.PCP.LongCodeFreeBit.strongProd`, `Cslib.PCP.LongCodeFreeBit.strongPow`:
  free-bit clique density gap problem, 2-free-bit 3-LIN clique graph, and strong graph powers.

## Main results

* `Cslib.PCP.LongCodeFreeBit.eq_longCode_iff_fourierCoeff_singleton`:
  Fourier characterization of Long Code codewords.
* `Cslib.PCP.LongCodeFreeBit.linearProb_id_eq_one_sub_iff_exists_longCode`:
  exact dictator characterization for the folded noisy 3-query linearity test.
* `Cslib.PCP.LongCodeFreeBit.exists_odd_fourierCoeff_and_card_le_of_le_linearProb`,
  `Cslib.PCP.LongCodeFreeBit.card_notable_coords_le_of_le_linearProb`:
  Fourier degree, weight, and constant-size stable-influence list decoding.
* `Cslib.PCP.LongCodeFreeBit.graphLinearTestProb_longCode`,
  `Cslib.PCP.LongCodeFreeBit.abs_graphLinearTestProb_sub_le`,
  `Cslib.PCP.LongCodeFreeBit.graphLinearTestProb_le_of_isOdd_stableInfluence_le`:
  completeness and Fourier soundness of the `m`-free-bit graph dictatorship test.
* `Cslib.PCP.LongCodeFreeBit.card_fglssEdgeList_le_of_hasFreeBits`,
  `Cslib.PCP.LongCodeFreeBit.HasFreeBits.repeatAll`,
  `Cslib.PCP.LongCodeFreeBit.amortizedFreeBits_repeatAll`,
  `Cslib.PCP.LongCodeFreeBit.freeBit_clique_gap_rpow_le`:
  FGLSS vertex count bound, free-bit additivity under repetition, amortized free-bit invariance,
  and quantitative clique-gap exponent trade-off.
* `Cslib.PCP.LongCodeFreeBit.fglssClique_bounds_of_isFreeBitPCPVerifier`,
  `Cslib.PCP.LongCodeFreeBit.polyTimeReducible_GapClique_of_mem_FreeBitPCP`:
  free-bit FGLSS clique bounds and polynomial-time reduction to `GapClique`.
* `Cslib.PCP.LongCodeFreeBit.cliqueNum_threeLinCliqueGraph`,
  `Cslib.PCP.LongCodeFreeBit.GapCliqueDensity_npHard_of_threeLin`,
  `Cslib.PCP.LongCodeFreeBit.GapCliqueDensity_npHard_pow`:
  exact clique number of the 2-free-bit 3-LIN graph and amplified NP-hardness of clique density.
-/

public section

namespace Cslib.PCP.LongCodeFreeBit

open Finset Cslib.BitString Cslib.PCP.Hastad Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have iht := ih (fun i hi => hf i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hga iht hft (hfa.trans hga)

private theorem prod_le_one_of_nonneg {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod_of_nonneg s hf0 hf1).trans_eq (prod_const_one)

/-! ### : Long Code Encoding and Half-Cube Folding -/

section LongCodeFolding

variable {α : Type*}

/-- The Long Code encoding is injective: distinct labels produce distinct Boolean functions. -/
theorem longCode_injective : Function.Injective (longCode (ι := α)) := by
  classical
  intro a b hab
  by_contra hne
  have h := congrFun hab (Function.update (fun _ : α => false) a true)
  simp only [longCode_apply, Function.update_self, Function.update_of_ne (Ne.symm hne)] at h
  exact Bool.noConfusion h

/-- Canonical representative of the antipodal pair `{f, f + 1}` with bit `false` at pivot `x₀`. -/
@[expose] def foldPivotArg (x₀ : α) (f : α → Bool) : α → Bool :=
  if f x₀ then f + fun _ => true else f

/-- The canonical folded representative always evaluates to `false` at the pivot `x₀`. -/
@[simp] theorem foldPivotArg_apply_pivot (x₀ : α) (f : α → Bool) :
    foldPivotArg x₀ f x₀ = false := by
  unfold foldPivotArg
  cases h : f x₀
  · simp [h]
  · simp only [↓reduceIte, Pi.add_apply, h, Bool.add_eq_xor, Bool.xor_self]

/-- Adding the all-`true` vector leaves the canonical folded representative unchanged. -/
@[simp] theorem foldPivotArg_add_const_true (x₀ : α) (f : α → Bool) :
    foldPivotArg x₀ (f + fun _ => true) = foldPivotArg x₀ f := by
  have hinv : (f + fun _ : α => true) + (fun _ : α => true) = f := funext fun x => by
    change (f x + true) + true = f x
    cases f x <;> rfl
  have hpiv : (f + fun _ : α => true) x₀ = !f x₀ := isOdd_longCode x₀ f
  simp only [foldPivotArg, hpiv, hinv]
  cases f x₀ <;> simp

/-- Reading a folded table at `f` is equivalent to reading the table at the half-cube
representative `foldPivotArg x₀ f` and XORing with the pivot bit `f x₀`. -/
theorem foldTable_eq_xor_foldPivotArg (x₀ : α) (B : (α → Bool) → Bool) (f : α → Bool) :
    foldTable x₀ B f = (B (foldPivotArg x₀ f) ^^ f x₀) := by
  simp only [foldTable, foldPivotArg]
  cases f x₀ <;> simp

/-- Folding around a pivot `x₀` is idempotent. -/
@[simp] theorem foldTable_idempotent (x₀ : α) (B : (α → Bool) → Bool) :
    foldTable x₀ (foldTable x₀ B) = foldTable x₀ B :=
  (isOdd_foldTable x₀ B).foldTable_eq x₀

/-- A table is odd (folded) if and only if folding around any pivot leaves it unchanged. -/
theorem isOdd_iff_foldTable_eq (x₀ : α) (B : (α → Bool) → Bool) :
    IsOdd B ↔ foldTable x₀ B = B :=
  ⟨fun h => h.foldTable_eq x₀, fun h => h ▸ isOdd_foldTable x₀ B⟩

/-- Explicit bijection between arbitrary Boolean tables stored on the half-cube
`{f : α → Bool // f x₀ = false}` and odd (negation-consistent) tables on the full cube. -/
@[expose] def halfCubeEquivOdd (x₀ : α) :
    ({f : α → Bool // f x₀ = false} → Bool) ≃ {B : (α → Bool) → Bool // IsOdd B} where
  toFun raw :=
    ⟨fun f => raw ⟨foldPivotArg x₀ f, foldPivotArg_apply_pivot x₀ f⟩ ^^ f x₀, fun f => by
      have hpiv : (f + fun _ : α => true) x₀ = !f x₀ := isOdd_longCode x₀ f
      simp only [foldPivotArg_add_const_true, hpiv]
      cases raw ⟨foldPivotArg x₀ f, foldPivotArg_apply_pivot x₀ f⟩ <;> cases f x₀ <;> rfl⟩
  invFun B := fun f => B.1 f.1
  left_inv raw := by
    funext ⟨f, hf⟩
    have harg : foldPivotArg x₀ f = f := by simp [foldPivotArg, hf]
    simp [harg, hf]
  right_inv B := by
    apply Subtype.ext
    funext f
    have h := (B.2.foldTable_eq x₀)
    have hf := congrFun h f
    rw [foldTable_eq_xor_foldPivotArg] at hf
    exact hf

section Fintype

variable [Fintype α] [DecidableEq α]

/-- The Long Code of `a`, read as `±1` signs, has Fourier coefficient `1` on `{a}` and `0` on
every other subset. -/
theorem fourierCoeff_signVal_longCode (a : α) (S : Finset α) :
    fourierCoeff (fun f => signVal (longCode a f)) S = if S = {a} then 1 else 0 := by
  have h : (fun f : α → Bool => signVal (longCode a f)) = chi ℝ {a} :=
    funext fun f => signVal_longCode a f
  rw [h, fourierCoeff_chi]
  exact if_congr eq_comm rfl rfl

/-- **Fourier characterization of Long Code codewords**: a Boolean function equals `longCode a` if
and only if its singleton Fourier coefficient on `{a}` equals `1`. -/
theorem eq_longCode_iff_fourierCoeff_singleton (B : (α → Bool) → Bool) (a : α) :
    B = longCode a ↔ fourierCoeff (fun f => signVal (B f)) {a} = 1 := by
  constructor
  · rintro rfl
    rw [fourierCoeff_signVal_longCode, ite_eq_left rfl]
  · intro h
    rw [fourierCoeff_signVal] at h
    have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
    have hdist_real : (hammingDist B (parityOn {a}) : ℝ) = 0 := by
      have hdiv : 2 * (hammingDist B (parityOn {a}) : ℝ) / (2 : ℝ) ^ Fintype.card α = 0 := by
        linarith
      have hmul : 2 * (hammingDist B (parityOn {a}) : ℝ) = 0 :=
        (div_eq_zero_iff.mp hdiv).resolve_right hpow.ne'
      linarith
    have hdist : hammingDist B (parityOn {a}) = 0 := by exact_mod_cast hdist_real
    have hEq := hammingDist_eq_zero.mp hdist
    funext f
    rw [congrFun hEq f, parityOn_singleton, longCode_apply]

/-- Distinct Long Code codewords differ on exactly half of the Boolean cube. -/
theorem two_mul_hammingDist_longCode {a b : α} (hab : a ≠ b) :
    2 * hammingDist (longCode a) (longCode b) = 2 ^ Fintype.card α :=
  two_mul_hammingDist_proj hab

/-- Every folded (odd) Boolean function is unbiased: its `±1` expectation is `0`. -/
theorem expect_signVal_eq_zero_of_isOdd {B : (α → Bool) → Bool} (hB : IsOdd B) :
    𝔼 f : α → Bool, signVal (B f) = 0 := by
  simpa only [fourierCoeff_empty] using hB.fourierCoeff_empty

/-- By Parseval's identity, all Fourier energy of a folded (odd) Boolean function lies on subsets
of odd cardinality. -/
theorem sum_odd_fourierCoeff_sq_of_isOdd {B : (α → Bool) → Bool} (hB : IsOdd B) :
    ∑ S with Odd #S, fourierCoeff (fun f => signVal (B f)) S ^ 2 = 1 := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset α))
    (fun S => Odd #S) (fun S => fourierCoeff (fun f => signVal (B f)) S ^ 2)
  have heven : ∑ S ∈ univ.filter (fun S : Finset α => ¬ Odd #S),
      fourierCoeff (fun f => signVal (B f)) S ^ 2 = 0 := by
    refine sum_eq_zero fun S hS => ?_
    have hE : Even #S := Nat.not_odd_iff_even.mp (mem_filter.mp hS).2
    rw [hB.fourierCoeff_of_even hE, sq, mul_zero]
  rw [heven, add_zero, sum_fourierCoeff_sq_signVal] at hsplit
  exact hsplit

/-- Every folded (odd) Boolean function differs from both constant functions on exactly half of
the Boolean cube. -/
theorem two_mul_hammingDist_const_of_isOdd {B : (α → Bool) → Bool} (hB : IsOdd B) (b : Bool) :
    2 * hammingDist B (fun _ => b) = 2 ^ Fintype.card α := by
  have hexp : 𝔼 f : α → Bool, signVal (B f) * signVal b = 0 := by
    rw [← expect_mul, expect_signVal_eq_zero_of_isOdd hB, zero_mul]
  have hcorr := expect_signVal_mul_signVal B (fun _ => b)
  rw [hexp] at hcorr
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  have hreal : (2 : ℝ) * (hammingDist B (fun _ => b) : ℝ) = (2 : ℝ) ^ Fintype.card α := by
    have h1 : 2 * (hammingDist B (fun _ => b) : ℝ) / (2 : ℝ) ^ Fintype.card α = 1 := by linarith
    exact (div_eq_one_iff_eq hpow.ne').mp h1
  exact_mod_cast hreal

end Fintype

end LongCodeFolding

/-! ### : Folded 3-Query Noisy Linearity and Dictatorship Testing -/

section FoldedLinearityTest

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a folded (odd) table `A`, the correlation of the noisy 3-query linearity test sums only
over odd-cardinality characters. -/
theorem linearCorr_id_eq_sum_odd_of_isOdd (δ : ℝ) {A : (α → Bool) → Bool} (hA : IsOdd A) :
    linearCorr id δ A A =
      ∑ S with Odd #S, (1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S ^ 3 := by
  rw [linearCorr_id_eq_sum,
    ← sum_filter_add_sum_filter_not (univ : Finset (Finset α)) (fun S => Odd #S)]
  have heven : ∑ S ∈ univ.filter (fun S : Finset α => ¬ Odd #S),
      (1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S ^ 3 = 0 := by
    refine sum_eq_zero fun S hS => ?_
    have hE : Even #S := Nat.not_odd_iff_even.mp (mem_filter.mp hS).2
    rw [hA.fourierCoeff_of_even hE, zero_pow (by decide : 3 ≠ 0), mul_zero]
  rw [heven, add_zero]

/-- On a folded (odd) table `A`, the acceptance probability of the noisy 3-query linearity test is
`1 / 2 + 1 / 2 * ∑_{|S| odd} (1 - 2 * δ) ^ |S| * F̂(S) ^ 3`. -/
theorem linearProb_id_eq_sum_odd_of_isOdd (δ : ℝ) {A : (α → Bool) → Bool} (hA : IsOdd A) :
    linearProb id δ A A =
      1 / 2 + 1 / 2 *
        ∑ S with Odd #S, (1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S ^ 3 := by
  rw [linearProb_eq_add_linearCorr, linearCorr_id_eq_sum_odd_of_isOdd δ hA]

/-- Exact acceptance probability of the noisy 3-query linearity test on any parity `parityOn S`:
`1 / 2 + 1 / 2 * (1 - 2 * δ) ^ #S`. In particular, constant `false` (`S = ∅`) passes the unfolded
test with probability `1`, illustrating why folding is required for dictatorship testing. -/
theorem linearProb_id_parityOn (δ : ℝ) (S : Finset α) :
    linearProb id δ (parityOn S) (parityOn S) = 1 / 2 + 1 / 2 * (1 - 2 * δ) ^ #S := by
  rw [linearProb_eq_add_linearCorr, linearCorr_id_eq_sum]
  have hsum : ∑ T : Finset α,
      (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (parityOn S g)) T ^ 3 =
      (1 - 2 * δ) ^ #S := by
    rw [sum_eq_single S]
    · simp [fourierCoeff_signVal_parityOn]
    · intro T _ hTS
      simp [fourierCoeff_signVal_parityOn, hTS]
    · intro h
      exact (h (mem_univ S)).elim
  rw [hsum]

/-- **Upper bound on folded noisy linearity testing**: for `0 ≤ δ ≤ 1 / 2`, every folded (odd)
table passes the noisy 3-query linearity test with probability at most `1 - δ`. -/
theorem linearProb_id_le_of_isOdd {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {A : (α → Bool) → Bool} (hA : IsOdd A) :
    linearProb id δ A A ≤ 1 - δ := by
  set F := fourierCoeff (fun g => signVal (A g))
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ ≤ 1 := by linarith
  have hsum : ∑ S with Odd #S, (1 - 2 * δ) ^ #S * F S ^ 3 ≤
      ∑ S with Odd #S, (1 - 2 * δ) * F S ^ 2 := by
    refine sum_le_sum fun S hS => ?_
    have hodd : Odd #S := (mem_filter.mp hS).2
    have hpow : (1 - 2 * δ) ^ #S ≤ 1 - 2 * δ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hρ0 hρ1 (Nat.succ_le_of_lt hodd.pos)
    have hF1 : F S ≤ 1 := (le_abs_self _).trans (abs_fourierCoeff_signVal_le_one A S)
    have hmul : (1 - 2 * δ) ^ #S * F S ≤ 1 - 2 * δ :=
      (mul_le_of_le_one_right (pow_nonneg hρ0 _) hF1).trans hpow
    calc (1 - 2 * δ) ^ #S * F S ^ 3
        = ((1 - 2 * δ) ^ #S * F S) * F S ^ 2 := by ring
      _ ≤ (1 - 2 * δ) * F S ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  rw [← mul_sum, sum_odd_fourierCoeff_sq_of_isOdd hA, mul_one] at hsum
  rw [linearProb_id_eq_sum_odd_of_isOdd δ hA]
  linarith

/-- **Sharp dictator characterization**: for `0 < δ < 1 / 2`, a folded (odd) table `A` achieves
acceptance probability `1 - δ` on the noisy 3-query linearity test if and only if `A` is a Long
Code codeword `longCode x` for some `x : α`. -/
theorem linearProb_id_eq_one_sub_iff_exists_longCode {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {A : (α → Bool) → Bool} (hA : IsOdd A) :
    linearProb id δ A A = 1 - δ ↔ ∃ x : α, A = longCode x := by
  constructor
  · intro heq
    set F := fourierCoeff (fun g => signVal (A g))
    have hρ0 : 0 < 1 - 2 * δ := by linarith
    have hρ1 : 1 - 2 * δ < 1 := by linarith
    have hcorr : ∑ S with Odd #S, (1 - 2 * δ) ^ #S * F S ^ 3 = 1 - 2 * δ := by
      rw [linearProb_id_eq_sum_odd_of_isOdd δ hA] at heq
      linarith
    have hdiff : ∑ S with Odd #S,
        ((1 - 2 * δ) * F S ^ 2 - (1 - 2 * δ) ^ #S * F S ^ 3) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_odd_fourierCoeff_sq_of_isOdd hA, mul_one, hcorr, sub_self]
    have hnonneg : ∀ S ∈ univ.filter (fun S : Finset α => Odd #S),
        0 ≤ (1 - 2 * δ) * F S ^ 2 - (1 - 2 * δ) ^ #S * F S ^ 3 := by
      intro S hS
      have hodd : Odd #S := (mem_filter.mp hS).2
      have hpow : (1 - 2 * δ) ^ #S ≤ 1 - 2 * δ := by
        simpa only [pow_one] using pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.succ_le_of_lt hodd.pos)
      have hF1 : F S ≤ 1 := (le_abs_self _).trans (abs_fourierCoeff_signVal_le_one A S)
      have hmul : (1 - 2 * δ) ^ #S * F S ≤ 1 - 2 * δ :=
        (mul_le_of_le_one_right (pow_nonneg hρ0.le _) hF1).trans hpow
      have hterm : (1 - 2 * δ) ^ #S * F S ^ 3 ≤ (1 - 2 * δ) * F S ^ 2 := by
        calc (1 - 2 * δ) ^ #S * F S ^ 3
            = ((1 - 2 * δ) ^ #S * F S) * F S ^ 2 := by ring
          _ ≤ (1 - 2 * δ) * F S ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      linarith
    have hzero := (sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    have hex : ∃ S ∈ univ.filter (fun S : Finset α => Odd #S), F S ≠ 0 := by
      by_contra! hall
      have h0 : ∑ S with Odd #S, F S ^ 2 = 0 :=
        sum_eq_zero fun S hS => by rw [hall S hS, sq, mul_zero]
      linarith [sum_odd_fourierCoeff_sq_of_isOdd hA]
    obtain ⟨S, hS, hFS⟩ := hex
    have hodd : Odd #S := (mem_filter.mp hS).2
    have hterm_eq : (1 - 2 * δ) ^ #S * F S = 1 - 2 * δ := by
      have hz := hzero S hS
      have hfact : ((1 - 2 * δ) - (1 - 2 * δ) ^ #S * F S) * F S ^ 2 = 0 := by linarith
      have hsq : F S ^ 2 ≠ 0 := pow_ne_zero 2 hFS
      linarith [(mul_eq_zero.mp hfact).resolve_right hsq]
    have hF1 : F S ≤ 1 := (le_abs_self _).trans (abs_fourierCoeff_signVal_le_one A S)
    have hcard1 : #S = 1 := by
      by_contra hne
      have hgt : 1 < #S := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hodd.pos) (Ne.symm hne)
      have hpow_lt : (1 - 2 * δ) ^ #S < 1 - 2 * δ := by
        simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hgt
      have hle : (1 - 2 * δ) ^ #S * F S ≤ (1 - 2 * δ) ^ #S :=
        mul_le_of_le_one_right (pow_nonneg hρ0.le _) hF1
      linarith
    obtain ⟨x, rfl⟩ := card_eq_one.mp hcard1
    have hFx : F {x} = 1 := by
      rw [card_singleton, pow_one] at hterm_eq
      exact mul_left_cancel₀ hρ0.ne' (hterm_eq.trans (mul_one _).symm)
    exact ⟨x, (eq_longCode_iff_fourierCoeff_singleton A x).2 hFx⟩
  · rintro ⟨x, rfl⟩
    exact linearProb_longCode id δ x

/-- **Fourier soundness of the folded noisy 3-query test**: if a folded table `A` passes with
probability at least `1 / 2 + ε` (`ε > 0`), then some odd-cardinality character `S` has damped
Fourier coefficient `(1 - 2 * δ) ^ #S * F̂(S) ≥ 2 * ε`. -/
theorem exists_odd_damped_fourierCoeff_of_le_linearProb {δ ε : ℝ}
    {A : (α → Bool) → Bool} (hA : IsOdd A) (hacc : 1 / 2 + ε ≤ linearProb id δ A A) :
    ∃ S : Finset α, Odd #S ∧
      2 * ε ≤ (1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S := by
  set F := fourierCoeff (fun g => signVal (A g))
  have hodd_ne : (univ.filter (fun S : Finset α => Odd #S)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 := sum_odd_fourierCoeff_sq_of_isOdd hA
    rw [h, sum_empty] at h1
    norm_num at h1
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.filter fun S : Finset α => Odd #S)
    (fun T => (1 - 2 * δ) ^ #T * F T) hodd_ne
  refine ⟨S, (mem_filter.mp hS).2, ?_⟩
  have hsum : ∑ T with Odd #T, (1 - 2 * δ) ^ #T * F T ^ 3 ≤ (1 - 2 * δ) ^ #S * F S := by
    calc ∑ T with Odd #T, (1 - 2 * δ) ^ #T * F T ^ 3
        = ∑ T with Odd #T, ((1 - 2 * δ) ^ #T * F T) * F T ^ 2 :=
          sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ T with Odd #T, ((1 - 2 * δ) ^ #S * F S) * F T ^ 2 :=
          sum_le_sum fun T hT => mul_le_mul_of_nonneg_right (hmax T hT) (sq_nonneg _)
      _ = (1 - 2 * δ) ^ #S * F S * ∑ T with Odd #T, F T ^ 2 := (mul_sum _ _ _).symm
      _ = (1 - 2 * δ) ^ #S * F S := by rw [sum_odd_fourierCoeff_sq_of_isOdd hA, mul_one]
  rw [linearProb_id_eq_sum_odd_of_isOdd δ hA] at hacc
  linarith

/-- **Explicit Fourier weight and degree bound**: for `0 < δ < 1 / 2` and `0 < ε`, any folded
table passing the noisy 3-query linearity test with probability at least `1 / 2 + ε` has an odd
character `S` with `fourierCoeff (signVal ∘ A) S ≥ 2 * ε` and degree
`#S ≤ log (1 / (2 * ε)) / (2 * δ)`. -/
theorem exists_odd_fourierCoeff_and_card_le_of_le_linearProb {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hε : 0 < ε) {A : (α → Bool) → Bool} (hA : IsOdd A)
    (hacc : 1 / 2 + ε ≤ linearProb id δ A A) :
    ∃ S : Finset α, Odd #S ∧
      2 * ε ≤ fourierCoeff (fun g => signVal (A g)) S ∧
      (#S : ℝ) ≤ Real.log (1 / (2 * ε)) / (2 * δ) := by
  obtain ⟨S, hodd, hdamp⟩ := exists_odd_damped_fourierCoeff_of_le_linearProb hA hacc
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ ≤ 1 := by linarith
  have hpow1 : (1 - 2 * δ) ^ #S ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hF_pos : 0 < fourierCoeff (fun g => signVal (A g)) S := by
    by_contra hle
    push Not at hle
    have : (1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hρ0 _) hle
    linarith
  have hF_ge : 2 * ε ≤ fourierCoeff (fun g => signVal (A g)) S :=
    hdamp.trans (mul_le_of_le_one_left hF_pos.le hpow1)
  have hF1 : fourierCoeff (fun g => signVal (A g)) S ≤ 1 :=
    (le_abs_self _).trans (abs_fourierCoeff_signVal_le_one A S)
  have hpow_ge : 2 * ε ≤ (1 - 2 * δ) ^ #S :=
    hdamp.trans (mul_le_of_le_one_right (pow_nonneg hρ0 _) hF1)
  have hexp : (1 - 2 * δ) ^ #S ≤ Real.exp (-(2 * δ * (#S : ℝ))) := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by linarith [Real.add_one_le_exp (-(2 * δ))]
    calc (1 - 2 * δ) ^ #S
        ≤ Real.exp (-(2 * δ)) ^ #S := pow_le_pow_left₀ hρ0 h1 #S
      _ = Real.exp (-(2 * δ * (#S : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog : Real.log (2 * ε) ≤ -(2 * δ * (#S : ℝ)) := by
    have hle := Real.log_le_log (by positivity) (hpow_ge.trans hexp)
    rwa [Real.log_exp] at hle
  have hdeg : (#S : ℝ) ≤ Real.log (1 / (2 * ε)) / (2 * δ) := by
    rw [one_div, Real.log_inv, le_div_iff₀ (by positivity)]
    linarith
  exact ⟨S, hodd, hF_ge, hdeg⟩

/-- **Influential coordinate extraction from the folded linearity test**: if a folded table `A`
passes with probability at least `1 / 2 + ε` (`ε > 0`, `0 ≤ δ ≤ 1 / 2`), then there is a
coordinate `x : α` whose `(1 - 2 * δ)`-stable influence is at least `4 * ε ^ 2`. -/
theorem exists_large_stableInfluence_of_le_linearProb {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hε : 0 < ε) {A : (α → Bool) → Bool} (hA : IsOdd A)
    (hacc : 1 / 2 + ε ≤ linearProb id δ A A) :
    ∃ x : α, 4 * ε ^ 2 ≤ stableInfluence (1 - 2 * δ) x (fun g => signVal (A g)) := by
  obtain ⟨S, hodd, hdamp⟩ := exists_odd_damped_fourierCoeff_of_le_linearProb hA hacc
  obtain ⟨x, hx⟩ := card_pos.mp hodd.pos
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ ≤ 1 := by linarith
  have hsq : 4 * ε ^ 2 ≤ ((1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S) ^ 2 := by
    nlinarith
  have hpow : (1 - 2 * δ) ^ (2 * #S) ≤ (1 - 2 * δ) ^ (#S - 1) :=
    pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  refine ⟨x, hsq.trans ?_⟩
  calc ((1 - 2 * δ) ^ #S * fourierCoeff (fun g => signVal (A g)) S) ^ 2
      = (1 - 2 * δ) ^ (2 * #S) * fourierCoeff (fun g => signVal (A g)) S ^ 2 := by ring
    _ ≤ (1 - 2 * δ) ^ (#S - 1) * fourierCoeff (fun g => signVal (A g)) S ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ ≤ stableInfluence (1 - 2 * δ) x (fun g => signVal (A g)) :=
        pow_mul_fourierCoeff_sq_le_stableInfluence hρ0 hx _

/-- **Constant-size dictator list-decoding bound**: for `0 ≤ δ ≤ 1 / 2` and any `ε`, the number of
coordinates with `(1 - 2 * δ)`-stable influence at least `4 * ε ^ 2` satisfies
`8 * δ * ε ^ 2 * N ≤ 1`, independent of the domain size `|α|`. -/
theorem card_notable_coords_le_of_le_linearProb {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (ε : ℝ) (A : (α → Bool) → Bool) :
    8 * δ * ε ^ 2 *
      #{x : α | 4 * ε ^ 2 ≤ stableInfluence (1 - 2 * δ) x (fun g => signVal (A g))} ≤ 1 := by
  have h := mul_card_filter_le_stableInfluence_signVal_le_one
    (δ := 2 * δ) (by linarith) (by linarith) (4 * ε ^ 2) A
  linarith

/-- **Folded zero-noise BLR soundness**: if a folded table `A` passes the noiseless BLR linearity
test with probability at least `1 - ε`, then `A` is within relative Hamming distance `ε` of some
**odd** (hence non-constant) parity `parityOn S`. -/
theorem exists_odd_hammingDist_parityOn_le_of_isOdd_blr {ε : ℝ} {A : (α → Bool) → Bool}
    (hA : IsOdd A) (hacc : 1 - ε ≤ blrAcceptance A) :
    ∃ S : Finset α, Odd #S ∧
      (hammingDist A (parityOn S) : ℝ) / 2 ^ Fintype.card α ≤ ε := by
  have hblr_eq : blrAcceptance A = linearProb id 0 A A := by
    rw [blrAcceptance_eq_sum_fourierCoeff_pow_three, linearProb_eq_add_linearCorr,
      linearCorr_id_eq_sum]
    congr 2
    refine sum_congr rfl fun S _ => by ring
  rw [hblr_eq] at hacc
  obtain ⟨S, hodd, hdamp⟩ := exists_odd_damped_fourierCoeff_of_le_linearProb
    (δ := 0) (ε := 1 / 2 - ε) hA (by linarith)
  simp only [mul_zero, sub_zero, one_pow, one_mul] at hdamp
  have hdist := fourierCoeff_signVal A S
  rw [mul_div_assoc] at hdist
  exact ⟨S, hodd, by linarith⟩

end FoldedLinearityTest

/-! ### : Multi-Edge Graph Free-Bit Long Code Dictatorship Test -/

section GraphFreeBitTest

/-- A finite set of directed pairs `(u, v)` on `Fin m` represents a simple undirected graph when
every edge satisfies `u < v` (no self-loops and no duplicate opposite orientations). -/
@[expose] def IsSimpleEdgeSet {m : ℕ} (E : Finset (Fin m × Fin m)) : Prop :=
  ∀ e ∈ E, e.1 < e.2

/-- The edge set of the complete graph `K_m` on `Fin m`: all pairs `(u, v)` with `u < v`. -/
@[expose] def completeGraphEdges (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun e : Fin m × Fin m => e.1 < e.2

/-- `completeGraphEdges m` is a simple edge set. -/
theorem isSimpleEdgeSet_completeGraphEdges (m : ℕ) :
    IsSimpleEdgeSet (completeGraphEdges m) := fun _ he => (mem_filter.mp he).2

/-- The complete graph `K_m` has `m * (m - 1) / 2` edges. -/
theorem card_completeGraphEdges (m : ℕ) :
    #(completeGraphEdges m) = m * (m - 1) / 2 := by
  have h2 : 2 * #(completeGraphEdges m) = m * (m - 1) := by
    have hswap : #(univ.filter fun e : Fin m × Fin m => e.2 < e.1) =
        #(completeGraphEdges m) := by
      refine card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hab
        exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hab).2⟩, rfl⟩
    have hdiag : #(univ.filter fun e : Fin m × Fin m => e.1 = e.2) = m := by
      refine (card_bij (fun e _ => e.1) (fun _ _ => mem_univ _) ?_ ?_).trans (by simp)
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have hb₁ : a₁ = b₁ := (mem_filter.mp h₁).2
        have hb₂ : a₂ = b₂ := (mem_filter.mp h₂).2
        exact Prod.ext heq (hb₁.symm.trans (heq.trans hb₂))
      · intro a _
        exact ⟨(a, a), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have hdisj1 : Disjoint (completeGraphEdges m)
        (univ.filter fun e : Fin m × Fin m => e.2 < e.1) :=
      disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hdisj2 : Disjoint
        (completeGraphEdges m ∪ univ.filter fun e : Fin m × Fin m => e.2 < e.1)
        (univ.filter fun e : Fin m × Fin m => e.1 = e.2) := by
      rw [disjoint_left]
      intro e he1 he2
      have heq : e.1 = e.2 := (mem_filter.mp he2).2
      rcases mem_union.mp he1 with h | h
      · exact (ne_of_lt (mem_filter.mp h).2) heq
      · exact (ne_of_gt (mem_filter.mp h).2) heq
    have hunion :
        (completeGraphEdges m ∪ univ.filter fun e : Fin m × Fin m => e.2 < e.1) ∪
          (univ.filter fun e : Fin m × Fin m => e.1 = e.2) = univ := by
      ext e
      simp only [mem_union, completeGraphEdges, mem_filter, mem_univ, true_and, iff_true]
      rcases lt_trichotomy e.1 e.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hcard : #(completeGraphEdges m) + #(completeGraphEdges m) + m = m * m := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hswap, hdiag,
        card_univ, Fintype.card_prod, Fintype.card_fin] at hc
      exact hc
    cases m with
    | zero =>
      simp only [completeGraphEdges, Nat.zero_sub, mul_zero]
      rfl
    | succ k =>
      have hk : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      rw [Nat.add_sub_cancel]
      omega
  omega

/-- **Exact free-bit count of the graph linearity predicate**: on `m + #E` answer bits
`(v : Fin m → Bool, c : E → Bool)`, the predicate requiring `c e = (v e.1 ^^ v e.2)` for every
`e ∈ E` admits exactly `2 ^ m` accepting patterns, regardless of how many edges `#E` are checked. -/
theorem card_graphLinearPredicate_accepting {m : ℕ} (E : Finset (Fin m × Fin m)) :
    #{p : (Fin m → Bool) × (E → Bool) | ∀ e : E, p.2 e = (p.1 e.1.1 ^^ p.1 e.1.2)} = 2 ^ m := by
  have heq : #{p : (Fin m → Bool) × (E → Bool) | ∀ e : E, p.2 e = (p.1 e.1.1 ^^ p.1 e.1.2)} =
      #(univ : Finset (Fin m → Bool)) := by
    refine card_bij (fun p _ => p.1) (fun _ _ => mem_univ _) ?_ ?_
    · intro ⟨v₁, c₁⟩ h₁ ⟨v₂, c₂⟩ h₂ hv
      dsimp only at hv
      subst hv
      refine Prod.ext rfl (funext fun e => ?_)
      rw [(mem_filter.mp h₁).2 e, (mem_filter.mp h₂).2 e]
    · intro v _
      exact ⟨(v, fun e => v e.1.1 ^^ v e.1.2), mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩, rfl⟩
  rw [heq, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Acceptance probability of the `m`-free-bit graph Long Code dictatorship test** on edge set
`E` and noise rate `δ`: sample uniform `g : Fin m → (α → Bool)` and independent `δ`-biased noise
`μ_e : α → Bool` for each `e ∈ E`, and check `A (g e.1 + g e.2 + μ_e) = (A (g e.1) ^^ A (g e.2))`
for every edge `e ∈ E`. -/
noncomputable def graphLinearTestProb {m : ℕ} (E : Finset (Fin m × Fin m)) (δ : ℝ)
    (A : (α → Bool) → Bool) : ℝ :=
  𝔼 g : Fin m → (α → Bool),
    ∏ e ∈ E, bernoulliAverage δ fun μ =>
      if (A (g e.1) ^^ A (g e.2) ^^ A (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0

/-- **Completeness of the graph free-bit Long Code test**: every Long Code codeword `longCode x`
passes all `#E` edge checks simultaneously with probability `(1 - δ) ^ #E`. -/
theorem graphLinearTestProb_longCode {m : ℕ} (E : Finset (Fin m × Fin m)) (δ : ℝ) (x : α) :
    graphLinearTestProb E δ (longCode x) = (1 - δ) ^ #E := by
  have hedge (g : Fin m → (α → Bool)) (e : Fin m × Fin m) :
      (bernoulliAverage δ fun μ =>
        if (longCode x (g e.1) ^^ longCode x (g e.2) ^^
            longCode x (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0) = 1 - δ := by
    have hind (μ : α → Bool) :
        (if (longCode x (g e.1) ^^ longCode x (g e.2) ^^
            longCode x (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0) =
          1 / 2 + 1 / 2 * chi ℝ {x} μ := by
      rw [chi_singleton]
      change (if (g e.1 x ^^ g e.2 x ^^ (g e.1 x + g e.2 x + μ x)) = false then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 * signVal (μ x)
      cases g e.1 x <;> cases g e.2 x <;> cases μ x <;>
        simp [signVal, Bool.add_eq_xor] <;> norm_num
    simp only [hind, bernoulliAverage_add, bernoulliAverage_const, bernoulliAverage_const_mul,
      bernoulliAverage_chi, card_singleton, pow_one]
    ring
  unfold graphLinearTestProb
  have hprod (g : Fin m → (α → Bool)) :
      (∏ e ∈ E, bernoulliAverage δ fun μ =>
        if (longCode x (g e.1) ^^ longCode x (g e.2) ^^
            longCode x (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0) = (1 - δ) ^ #E := by
    rw [prod_congr rfl fun e _ => hedge g e, prod_const]
  simp only [hprod, Fintype.expect_const]

/-- For `0 ≤ δ ≤ 1 / 2` and a Boolean table `A`, the noisy sign function `T_{1 - 2δ}(signVal ∘ A)`
is bounded in absolute value by `1`. -/
private theorem abs_noiseOp_signVal_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (A : (α → Bool) → Bool) (x : α → Bool) :
    |noiseOp (1 - 2 * δ) (fun h => signVal (A h)) x| ≤ 1 := by
  have h1 : (1 - (1 - 2 * δ)) / 2 = δ := by ring
  rw [noiseOp, h1, abs_le]
  constructor
  · calc (-1 : ℝ) = bernoulliAverage δ (fun _ => (-1 : ℝ)) := (bernoulliAverage_const δ (-1)).symm
      _ ≤ bernoulliAverage δ (fun P => signVal (A (x + P))) :=
          bernoulliAverage_mono hδ0 (by linarith) fun P => (abs_le.mp (abs_signVal _).le).1
  · calc bernoulliAverage δ (fun P => signVal (A (x + P)))
        ≤ bernoulliAverage δ (fun _ => (1 : ℝ)) :=
          bernoulliAverage_mono hδ0 (by linarith) fun P => (abs_le.mp (abs_signVal _).le).2
      _ = 1 := bernoulliAverage_const δ 1

/-- Core Fourier + Cauchy–Schwarz convolution bound: for functions `U, V : (α → Bool) → ℝ` with
values in `[-1, 1]` and `F : (α → Bool) → ℝ` with all Fourier coefficients bounded in magnitude
by `M ≥ 0`, `|𝔼 x, 𝔼 y, U x * V y * F (x + y)| ≤ M`. -/
private theorem abs_expect_mul_mul_add_le {U V F : (α → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, |U x| ≤ 1) (hV : ∀ y, |V y| ≤ 1) (hF : ∀ S, |fourierCoeff F S| ≤ M) :
    |𝔼 x : α → Bool, 𝔼 y : α → Bool, U x * V y * F (x + y)| ≤ M := by
  have hconv : (𝔼 x : α → Bool, 𝔼 y : α → Bool, U x * V y * F (x + y)) =
      ∑ S : Finset α, fourierCoeff U S * fourierCoeff V S * fourierCoeff F S := by
    have hinner (x : α → Bool) :
        (𝔼 y : α → Bool, U x * V y * F (x + y)) = U x * convolution V F x := by
      simp only [convolution, mul_assoc, ← mul_expect]
    rw [expect_congr rfl fun x _ => hinner x, expect_mul_eq_sum_fourierCoeff_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_convolution, mul_assoc]
  rw [hconv]
  have hcs : (∑ S : Finset α, |fourierCoeff U S| * |fourierCoeff V S|) ^ 2 ≤ 1 := by
    have h1 := sum_mul_sq_le_sq_mul_sq (univ : Finset (Finset α))
      (fun S => |fourierCoeff U S|) (fun S => |fourierCoeff V S|)
    simp only [sq_abs] at h1
    have hU2 : ∑ S : Finset α, fourierCoeff U S ^ 2 ≤ 1 :=
      sum_fourierCoeff_sq_le_one_of_abs_le_one hU univ
    have hV2 : ∑ S : Finset α, fourierCoeff V S ^ 2 ≤ 1 :=
      sum_fourierCoeff_sq_le_one_of_abs_le_one hV univ
    have hV2_nn : 0 ≤ ∑ S : Finset α, fourierCoeff V S ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hsum_le : ∑ S : Finset α, |fourierCoeff U S| * |fourierCoeff V S| ≤ 1 := by
    have hnn : 0 ≤ ∑ S : Finset α, |fourierCoeff U S| * |fourierCoeff V S| :=
      sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  calc |∑ S : Finset α, fourierCoeff U S * fourierCoeff V S * fourierCoeff F S|
      ≤ ∑ S : Finset α, |fourierCoeff U S * fourierCoeff V S * fourierCoeff F S| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ S : Finset α, |fourierCoeff U S| * |fourierCoeff V S| * |fourierCoeff F S| :=
        sum_congr rfl fun _ _ => by simp only [abs_mul]
    _ ≤ ∑ S : Finset α, |fourierCoeff U S| * |fourierCoeff V S| * M :=
        sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hF S) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ S : Finset α, |fourierCoeff U S| * |fourierCoeff V S|) * M := (sum_mul _ _ _).symm
    _ ≤ M := mul_le_of_le_one_left hM hsum_le

/-- Splitting an expectation over `Fin m → β` along two distinct coordinates `u ≠ v`. -/
private theorem expect_fin_split_two {m : ℕ} {β : Type*} [Fintype β] [Nonempty β]
    {u v : Fin m} (huv : u ≠ v) (Φ : (Fin m → β) → ℝ) :
    (𝔼 g : Fin m → β, Φ g) =
      𝔼 g : Fin m → β, 𝔼 x : β, 𝔼 y : β, Φ (Function.update (Function.update g u x) v y) := by
  have h1 : (𝔼 g : Fin m → β, Φ g) =
      𝔼 x : β, 𝔼 g : Fin m → β, Φ (Function.update g u x) := by
    let e := Equiv.piSplitAt u (fun _ : Fin m => β)
    have hsplit (Ψ : (Fin m → β) → ℝ) :
        (𝔼 g : Fin m → β, Ψ g) =
          𝔼 z : β, 𝔼 r : {i : Fin m // i ≠ u} → β, Ψ (e.symm (z, r)) := by
      rw [← Fintype.expect_equiv e.symm (fun p => Ψ (e.symm p)) Ψ (fun _ => rfl),
        Fintype.expect_prod_type]
    rw [hsplit Φ]
    have hinner (x : β) :
        (𝔼 g : Fin m → β, Φ (Function.update g u x)) =
          𝔼 r : {i : Fin m // i ≠ u} → β, Φ (e.symm (x, r)) := by
      rw [hsplit (fun g => Φ (Function.update g u x))]
      have hconst (z : β) (r : {i : Fin m // i ≠ u} → β) :
          Function.update (e.symm (z, r)) u x = e.symm (x, r) := by
        funext i
        by_cases hi : i = u
        · subst hi
          simp [e]
        · simp [e, hi]
      simp only [hconst]
      exact Fintype.expect_const _
    simp only [hinner]
  have h2 (x : β) :
      (𝔼 g : Fin m → β, Φ (Function.update g u x)) =
        𝔼 y : β, 𝔼 g : Fin m → β, Φ (Function.update (Function.update g u x) v y) := by
    let e := Equiv.piSplitAt v (fun _ : Fin m => β)
    have hsplit (Ψ : (Fin m → β) → ℝ) :
        (𝔼 g : Fin m → β, Ψ g) =
          𝔼 z : β, 𝔼 r : {i : Fin m // i ≠ v} → β, Ψ (e.symm (z, r)) := by
      rw [← Fintype.expect_equiv e.symm (fun p => Ψ (e.symm p)) Ψ (fun _ => rfl),
        Fintype.expect_prod_type]
    rw [hsplit (fun g => Φ (Function.update g u x))]
    have hinner (y : β) :
        (𝔼 g : Fin m → β, Φ (Function.update (Function.update g u x) v y)) =
          𝔼 r : {i : Fin m // i ≠ v} → β, Φ (Function.update (e.symm (y, r)) u x) := by
      rw [hsplit (fun g => Φ (Function.update (Function.update g u x) v y))]
      have hconst (z : β) (r : {i : Fin m // i ≠ v} → β) :
          Function.update (Function.update (e.symm (z, r)) u x) v y =
            Function.update (e.symm (y, r)) u x := by
        funext i
        by_cases hiv : i = v
        · subst hiv
          simp [e, huv.symm]
        · by_cases hiu : i = u
          · subst hiu
            simp [hiv]
          · simp [e, hiv, hiu]
      simp only [hconst]
      exact Fintype.expect_const _
    simp only [hinner]
  rw [h1]
  simp_rw [h2]
  have hswap1 (x : β) :
      (𝔼 y : β, 𝔼 g : Fin m → β, Φ (Function.update (Function.update g u x) v y)) =
        𝔼 g : Fin m → β, 𝔼 y : β, Φ (Function.update (Function.update g u x) v y) :=
    Finset.expect_comm (s := univ) (t := univ)
      (f := fun y g => Φ (Function.update (Function.update g u x) v y))
  simp_rw [hswap1]
  exact Finset.expect_comm (s := univ) (t := univ)
    (f := fun x g => 𝔼 y : β, Φ (Function.update (Function.update g u x) v y))

/-- **Fourier soundness of the `m`-free-bit graph Long Code dictatorship test**: for any simple
edge set `E` on `Fin m`, noise rate `0 ≤ δ ≤ 1 / 2`, Boolean table `A`, and upper bound `M ≥ 0`
on all damped Fourier coefficients `(1 - 2 * δ) ^ #S * |F̂(S)| ≤ M`, the acceptance probability
differs from random guessing `(1 / 2) ^ #E` by at most `(1 - (1 / 2) ^ #E) * M`. -/
theorem abs_graphLinearTestProb_sub_le {m : ℕ} {E : Finset (Fin m × Fin m)}
    (hE : IsSimpleEdgeSet E) {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hM : 0 ≤ M)
    {A : (α → Bool) → Bool}
    (hF : ∀ S : Finset α, (1 - 2 * δ) ^ #S * |fourierCoeff (fun h => signVal (A h)) S| ≤ M) :
    |graphLinearTestProb E δ A - (1 / 2 : ℝ) ^ #E| ≤ (1 - (1 / 2 : ℝ) ^ #E) * M := by
  set F : (α → Bool) → ℝ := fun h => signVal (A h)
  set T : (α → Bool) → ℝ := noiseOp (1 - 2 * δ) F
  set X : (Fin m × Fin m) → (Fin m → (α → Bool)) → ℝ :=
    fun e g => F (g e.1) * F (g e.2) * T (g e.1 + g e.2)
  have hT_abs (x : α → Bool) : |T x| ≤ 1 := abs_noiseOp_signVal_le_one hδ0 hδ1 A x
  have hX_abs (e : Fin m × Fin m) (g : Fin m → (α → Bool)) : |X e g| ≤ 1 := by
    simp only [X, abs_mul, F, abs_signVal, one_mul]
    exact hT_abs _
  have hedge (g : Fin m → (α → Bool)) (e : Fin m × Fin m) :
      (bernoulliAverage δ fun μ =>
        if (A (g e.1) ^^ A (g e.2) ^^ A (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0) =
        1 / 2 * (1 + X e g) := by
    have hind (μ : α → Bool) :
        (if (A (g e.1) ^^ A (g e.2) ^^ A (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0) =
          1 / 2 + 1 / 2 * (F (g e.1) * F (g e.2) * F (g e.1 + g e.2 + μ)) := by
      simp only [F]
      cases A (g e.1) <;> cases A (g e.2) <;> cases A (g e.1 + g e.2 + μ) <;>
        simp only [signVal] <;> norm_num
    have hδeq : (1 - (1 - 2 * δ)) / 2 = δ := by ring
    simp only [hind, bernoulliAverage_add, bernoulliAverage_const, bernoulliAverage_const_mul,
      X, T, noiseOp, hδeq]
    ring
  have hexpand : graphLinearTestProb E δ A - (1 / 2 : ℝ) ^ #E =
      (1 / 2 : ℝ) ^ #E *
        ∑ J ∈ E.powerset.erase ∅, 𝔼 g : Fin m → (α → Bool), ∏ e ∈ J, X e g := by
    have hprod (g : Fin m → (α → Bool)) :
        (∏ e ∈ E, bernoulliAverage δ fun μ =>
          if (A (g e.1) ^^ A (g e.2) ^^ A (g e.1 + g e.2 + μ)) = false then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) ^ #E * ∑ J ∈ E.powerset, ∏ e ∈ J, X e g := by
      rw [prod_congr rfl fun e _ => hedge g e, prod_mul_distrib, prod_const,
        prod_one_add]
    unfold graphLinearTestProb
    simp only [hprod, ← mul_expect, expect_sum_comm]
    rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset E))]
    simp only [prod_empty, Fintype.expect_const]
    ring
  have hterm_bound : ∀ J ∈ E.powerset.erase ∅,
      |𝔼 g : Fin m → (α → Bool), ∏ e ∈ J, X e g| ≤ M := by
    intro J hJ
    obtain ⟨hJne, hJsub⟩ := mem_erase.mp hJ
    have hJE : J ⊆ E := mem_powerset.mp hJsub
    obtain ⟨e₀, he₀J⟩ := nonempty_iff_ne_empty.mpr hJne
    set u := e₀.1
    set v := e₀.2
    have huv : u ≠ v := ne_of_lt (hE e₀ (hJE he₀J))
    set J' := J.erase e₀
    set Ju := J'.filter fun e => e.1 = u ∨ e.2 = u
    set Jv := J'.filter fun e => e.1 = v ∨ e.2 = v
    set Jrest := J'.filter fun e => ¬(e.1 = u ∨ e.2 = u) ∧ ¬(e.1 = v ∨ e.2 = v)
    have hnot_both : ∀ e ∈ J', ¬((e.1 = u ∨ e.2 = u) ∧ (e.1 = v ∨ e.2 = v)) := by
      intro e he ⟨hu, hv⟩
      have heE : e ∈ E := hJE (mem_of_mem_erase he)
      have hlt_e : e.1 < e.2 := hE e heE
      have hlt_0 : u < v := hE e₀ (hJE he₀J)
      have heq : e = e₀ := by
        rcases hu with h1 | h2 <;> rcases hv with h3 | h4
        · exact (huv (h1.symm.trans h3)).elim
        · exact Prod.ext h1 h4
        · exact (lt_asymm hlt_0 (h2 ▸ h3 ▸ hlt_e)).elim
        · exact (huv (h2.symm.trans h4)).elim
      exact (mem_erase.mp he).1 heq
    have hpart (g : Fin m → (α → Bool)) :
        (∏ e ∈ J, X e g) =
          (F (g u) * ∏ e ∈ Ju, X e g) * (F (g v) * ∏ e ∈ Jv, X e g) *
            T (g u + g v) * (∏ e ∈ Jrest, X e g) := by
      have hJ' : ∏ e ∈ J, X e g = X e₀ g * ∏ e ∈ J', X e g :=
        (mul_prod_erase J (fun e => X e g) he₀J).symm
      have hd_uv : Disjoint Ju Jv := disjoint_filter.mpr fun e he hu hv => hnot_both e he ⟨hu, hv⟩
      have hd_r : Disjoint (Ju ∪ Jv) Jrest := by
        rw [disjoint_left]
        intro e he1 he2
        have hr := (mem_filter.mp he2).2
        rcases mem_union.mp he1 with h | h
        · exact hr.1 (mem_filter.mp h).2
        · exact hr.2 (mem_filter.mp h).2
      have hunion : (Ju ∪ Jv) ∪ Jrest = J' := by
        ext e
        simp only [mem_union, Ju, Jv, Jrest, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro he
          by_cases hu : e.1 = u ∨ e.2 = u
          · exact Or.inl (Or.inl ⟨he, hu⟩)
          · by_cases hv : e.1 = v ∨ e.2 = v
            · exact Or.inl (Or.inr ⟨he, hv⟩)
            · exact Or.inr ⟨he, hu, hv⟩
      have hprodJ' : ∏ e ∈ J', X e g =
          (∏ e ∈ Ju, X e g) * (∏ e ∈ Jv, X e g) * (∏ e ∈ Jrest, X e g) := by
        rw [← hunion, prod_union hd_r, prod_union hd_uv]
      rw [hJ', hprodJ']
      simp only [X, u, v]
      ring
    rw [expect_fin_split_two huv]
    refine (abs_expect_le _ _).trans ?_
    refine expect_le univ_nonempty fun g _ => ?_
    let U : (α → Bool) → ℝ := fun x => F x * ∏ e ∈ Ju, X e (Function.update g u x)
    let V : (α → Bool) → ℝ := fun y => F y * ∏ e ∈ Jv, X e (Function.update g v y)
    let W : ℝ := ∏ e ∈ Jrest, X e g
    have hU_abs (x : α → Bool) : |U x| ≤ 1 := by
      simp only [U, abs_mul, F, abs_signVal, one_mul, abs_prod]
      exact prod_le_one_of_nonneg Ju (fun _ _ => abs_nonneg _) fun e _ => hX_abs e _
    have hV_abs (y : α → Bool) : |V y| ≤ 1 := by
      simp only [V, abs_mul, F, abs_signVal, one_mul, abs_prod]
      exact prod_le_one_of_nonneg Jv (fun _ _ => abs_nonneg _) fun e _ => hX_abs e _
    have hW_abs : |W| ≤ 1 := by
      simp only [W, abs_prod]
      exact prod_le_one_of_nonneg Jrest (fun _ _ => abs_nonneg _) fun e _ => hX_abs e _
    have hinner (x y : α → Bool) :
        (∏ e ∈ J, X e (Function.update (Function.update g u x) v y)) =
          W * (U x * V y * T (x + y)) := by
      rw [hpart]
      have hgu : Function.update (Function.update g u x) v y u = x := by
        rw [Function.update_of_ne huv, Function.update_self]
      have hgv : Function.update (Function.update g u x) v y v = y := Function.update_self ..
      have hJu : ∏ e ∈ Ju, X e (Function.update (Function.update g u x) v y) =
          ∏ e ∈ Ju, X e (Function.update g u x) := by
        refine prod_congr rfl fun e he => ?_
        have hnotv : ¬(e.1 = v ∨ e.2 = v) := fun hv =>
          hnot_both e (mem_filter.mp he).1 ⟨(mem_filter.mp he).2, hv⟩
        push Not at hnotv
        simp only [X, Function.update_of_ne hnotv.1, Function.update_of_ne hnotv.2]
      have hJv : ∏ e ∈ Jv, X e (Function.update (Function.update g u x) v y) =
          ∏ e ∈ Jv, X e (Function.update g v y) := by
        refine prod_congr rfl fun e he => ?_
        have hnotu : ¬(e.1 = u ∨ e.2 = u) := fun hu =>
          hnot_both e (mem_filter.mp he).1 ⟨hu, (mem_filter.mp he).2⟩
        push Not at hnotu
        have he1 : Function.update (Function.update g u x) v y e.1 =
            Function.update g v y e.1 := by
          by_cases h1 : e.1 = v
          · simp [h1]
          · simp [h1, hnotu.1]
        have he2 : Function.update (Function.update g u x) v y e.2 =
            Function.update g v y e.2 := by
          by_cases h2 : e.2 = v
          · simp [h2]
          · simp [h2, hnotu.2]
        simp only [X, he1, he2]
      have hJr : ∏ e ∈ Jrest, X e (Function.update (Function.update g u x) v y) = W := by
        refine prod_congr rfl fun e he => ?_
        have ⟨hnotu, hnotv⟩ := (mem_filter.mp he).2
        push Not at hnotu hnotv
        simp only [X, Function.update_of_ne hnotv.1, Function.update_of_ne hnotv.2,
          Function.update_of_ne hnotu.1, Function.update_of_ne hnotu.2]
      rw [hgu, hgv, hJu, hJv, hJr]
      dsimp only [U, V]
      ring
    have hFT : ∀ S : Finset α, |fourierCoeff T S| ≤ M := fun S => by
      rw [show T = noiseOp (1 - 2 * δ) F from rfl, fourierCoeff_noiseOp, abs_mul,
        abs_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * δ) _)]
      exact hF S
    simp only [hinner, ← mul_expect, abs_mul]
    exact (mul_le_mul hW_abs (abs_expect_mul_mul_add_le hM hU_abs hV_abs hFT)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  rw [hexpand, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ #E)]
  have hcard_erase : (#(E.powerset.erase ∅) : ℝ) = (2 : ℝ) ^ #E - 1 := by
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset E)), card_powerset]
    have hpos : 1 ≤ 2 ^ #E := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hmul : (1 / 2 : ℝ) ^ #E * (2 : ℝ) ^ #E = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ #E * |∑ J ∈ E.powerset.erase ∅, 𝔼 g : Fin m → (α → Bool), ∏ e ∈ J, X e g|
      ≤ (1 / 2 : ℝ) ^ #E * ∑ J ∈ E.powerset.erase ∅,
          |𝔼 g : Fin m → (α → Bool), ∏ e ∈ J, X e g| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ #E * ∑ _J ∈ E.powerset.erase ∅, M :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm_bound) (by positivity)
    _ = ((1 / 2 : ℝ) ^ #E * (2 : ℝ) ^ #E - (1 / 2 : ℝ) ^ #E) * M := by
        rw [sum_const, nsmul_eq_mul, hcard_erase]; ring
    _ = (1 - (1 / 2 : ℝ) ^ #E) * M := by rw [hmul]

/-- **Folded no-notables soundness of the graph free-bit dictatorship test**: if `A` is folded
(`IsOdd A`) and every coordinate has `(1 - 2 * δ)`-stable influence at most `τ`, then the
`m`-free-bit graph test on `E` accepts `A` with probability at most
`(1 / 2) ^ #E + (1 - (1 / 2) ^ #E) * √τ`. -/
theorem graphLinearTestProb_le_of_isOdd_stableInfluence_le {m : ℕ}
    {E : Finset (Fin m × Fin m)} (hE : IsSimpleEdgeSet E) {δ τ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (hτ : 0 ≤ τ) {A : (α → Bool) → Bool} (hA : IsOdd A)
    (hinf : ∀ i : α, stableInfluence (1 - 2 * δ) i (fun g => signVal (A g)) ≤ τ) :
    graphLinearTestProb E δ A ≤ (1 / 2 : ℝ) ^ #E + (1 - (1 / 2 : ℝ) ^ #E) * √τ := by
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ ≤ 1 := by linarith
  have hF : ∀ S : Finset α,
      (1 - 2 * δ) ^ #S * |fourierCoeff (fun h => signVal (A h)) S| ≤ √τ := by
    intro S
    rcases Nat.even_or_odd #S with heven | hodd
    · rw [hA.fourierCoeff_of_even heven, abs_zero, mul_zero]
      exact Real.sqrt_nonneg τ
    · obtain ⟨i, hi⟩ := card_pos.mp hodd.pos
      have hsq : ((1 - 2 * δ) ^ #S * |fourierCoeff (fun h => signVal (A h)) S|) ^ 2 ≤ τ := by
        calc ((1 - 2 * δ) ^ #S * |fourierCoeff (fun h => signVal (A h)) S|) ^ 2
            = (1 - 2 * δ) ^ (2 * #S) * fourierCoeff (fun h => signVal (A h)) S ^ 2 := by
              rw [mul_pow, sq_abs, ← pow_mul]; ring_nf
          _ ≤ (1 - 2 * δ) ^ (#S - 1) * fourierCoeff (fun h => signVal (A h)) S ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (sq_nonneg _)
          _ ≤ stableInfluence (1 - 2 * δ) i (fun g => signVal (A g)) :=
              pow_mul_fourierCoeff_sq_le_stableInfluence hρ0 hi _
          _ ≤ τ := hinf i
      have hnn : 0 ≤ (1 - 2 * δ) ^ #S * |fourierCoeff (fun h => signVal (A h)) S| :=
        mul_nonneg (pow_nonneg hρ0 _) (abs_nonneg _)
      exact (Real.le_sqrt hnn hτ).mpr hsq
  have habs := abs_graphLinearTestProb_sub_le hE hδ0 hδ1 (Real.sqrt_nonneg τ) hF
  linarith [(abs_le.mp habs).2]

/-- **Dictator decoding from the graph free-bit test**: if a folded table `A` passes the graph
test on `E` with probability at least `(1 / 2) ^ #E + ε` (`ε > 0`), then some coordinate `i : α`
has `(1 - 2 * δ)`-stable influence at least `ε ^ 2`. -/
theorem exists_large_stableInfluence_of_le_graphLinearTestProb {m : ℕ}
    {E : Finset (Fin m × Fin m)} (hE : IsSimpleEdgeSet E) {δ ε : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) {A : (α → Bool) → Bool} (hA : IsOdd A)
    (hacc : (1 / 2 : ℝ) ^ #E + ε ≤ graphLinearTestProb E δ A) :
    ∃ i : α, ε ^ 2 ≤ stableInfluence (1 - 2 * δ) i (fun g => signVal (A g)) := by
  by_contra! hall
  have hle : graphLinearTestProb E δ A ≤ (1 / 2 : ℝ) ^ #E + (1 - (1 / 2 : ℝ) ^ #E) * ε := by
    have h := graphLinearTestProb_le_of_isOdd_stableInfluence_le hE hδ0 hδ1 (sq_nonneg ε) hA
      (fun i => (hall i).le)
    rwa [Real.sqrt_sq hε.le] at h
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ #E := by positivity
  nlinarith

/-- For the complete graph `K_m` (`m ≥ 2`), the ratio of free bits `m` to check count
`#(completeGraphEdges m)` equals `2 / (m - 1)`, and can be made smaller than any `η > 0`. -/
theorem exists_completeGraph_freeBit_ratio_lt {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) / (#(completeGraphEdges m) : ℝ) < η := by
  let m : ℕ := Nat.ceil (2 / η) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_sub : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hcard : (#(completeGraphEdges m) : ℝ) = (m : ℝ) * (m - 1 : ℕ) / 2 := by
    rw [card_completeGraphEdges]
    have hdvd : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (m - 1), by rw [hk]; ring⟩
      · exact ⟨m * k, by
          have h1 : m - 1 = 2 * k := by omega
          rw [h1]
          ring⟩
    have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    push_cast at hcast
    linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hratio : (m : ℝ) / (#(completeGraphEdges m) : ℝ) = 2 / (m - 1 : ℕ) := by
    rw [hcard]
    field_simp
  refine ⟨m, hm2, ?_⟩
  rw [hratio, div_lt_iff₀ hm_sub]
  have hceil : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
  have hm_gt : (Nat.ceil (2 / η) : ℝ) < (m - 1 : ℕ) := by
    have : Nat.ceil (2 / η) < m - 1 := by omega
    exact_mod_cast this
  have h2 : 2 / η < (m - 1 : ℕ) := hceil.trans_lt hm_gt
  rwa [div_lt_iff₀ hη, mul_comm] at h2

end GraphFreeBitTest

/-! ### : Free-Bit Complexity of PCP Verifiers and FGLSS Graph Size -/

section FreeBitPCP

variable {α : Type}

/-- The number of answer bit strings of length `(V.queries (a, ρ)).length` accepted by `V` on
instance `a` and random string `ρ`. -/
noncomputable def acceptingAnswersCard (V : PCPVerifier α) (a : α) (ρ : List Bool) : ℕ :=
  #{ans : Fin (V.queries (a, ρ)).length → Bool | V.verdict ((a, ρ), List.ofFn ans) = true}

/-- The number of self-consistent accepting views (FGLSS graph vertices) of `V` on instance `a`
with random string `ρ : Fin (V.coins a) → Bool`. -/
noncomputable def fglssFiberCard (V : PCPVerifier α) (a : α) (ρ : Fin (V.coins a) → Bool) : ℕ :=
  letI := Classical.decPred fun ans : Fin (V.queries (a, List.ofFn ρ)).length → Bool =>
    V.IsFGLSSVertex a ⟨ρ, ans⟩
  #{ans : Fin (V.queries (a, List.ofFn ρ)).length → Bool | V.IsFGLSSVertex a ⟨ρ, ans⟩}

/-- Self-consistent accepting views are a subset of all accepting answer tuples. -/
theorem fglssFiberCard_le_acceptingAnswersCard (V : PCPVerifier α) (a : α)
    (ρ : Fin (V.coins a) → Bool) :
    fglssFiberCard V a ρ ≤ acceptingAnswersCard V a (List.ofFn ρ) := by
  classical
  refine card_le_card fun ans hans => ?_
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hans).2.accepts⟩

/-- When `V.queries (a, List.ofFn ρ)` has no duplicate positions, every accepting answer tuple is
automatically self-consistent, so `fglssFiberCard` equals `acceptingAnswersCard`. -/
theorem fglssFiberCard_eq_acceptingAnswersCard_of_nodup (V : PCPVerifier α) (a : α)
    (ρ : Fin (V.coins a) → Bool) (hnd : (V.queries (a, List.ofFn ρ)).Nodup) :
    fglssFiberCard V a ρ = acceptingAnswersCard V a (List.ofFn ρ) := by
  classical
  unfold fglssFiberCard acceptingAnswersCard
  congr 1
  ext ans
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h => h.accepts, fun hacc => ⟨hacc, fun i j hij => ?_⟩⟩
  have hEq : i = j := List.nodup_iff_injective_getElem.mp hnd hij
  subst hEq
  rfl

/-- Every query contributes at most one free bit: `acceptingAnswersCard ≤ 2 ^ q`. -/
theorem acceptingAnswersCard_le_two_pow (V : PCPVerifier α) (a : α) (ρ : List Bool) :
    acceptingAnswersCard V a ρ ≤ 2 ^ (V.queries (a, ρ)).length := by
  calc acceptingAnswersCard V a ρ
      ≤ #(univ : Finset (Fin (V.queries (a, ρ)).length → Bool)) := card_filter_le _ _
    _ = 2 ^ (V.queries (a, ρ)).length := by simp

/-- **Free-bit complexity bound**: a nonadaptive PCP verifier `V` has at most `f : ℝ` free bits
if for every instance `a` and every random string `ρ` of length `V.coins a`, there are at most
`2 ^ f` self-consistent accepting views for `(a, ρ)`. -/
def HasFreeBits (V : PCPVerifier α) (f : ℝ) : Prop :=
  ∀ (a : α) (ρ : Fin (V.coins a) → Bool), (fglssFiberCard V a ρ : ℝ) ≤ (2 : ℝ) ^ f

/-- Bounding all accepting answer strings (ignoring self-consistency) implies `HasFreeBits`. -/
theorem hasFreeBits_of_acceptingAnswersCard_le {V : PCPVerifier α} {f : ℝ}
    (h : ∀ a (ρ : List Bool), ρ.length = V.coins a →
      (acceptingAnswersCard V a ρ : ℝ) ≤ (2 : ℝ) ^ f) :
    HasFreeBits V f := fun a ρ =>
  (Nat.cast_le.mpr (fglssFiberCard_le_acceptingAnswersCard V a ρ)).trans
    (h a (List.ofFn ρ) List.length_ofFn)

/-- A constant query bound `q` immediately implies a free-bit bound `f = q`. -/
theorem hasFreeBits_of_length_queries_le {V : PCPVerifier α} {q : ℕ}
    (hq : ∀ a (ρ : List Bool), ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ q) :
    HasFreeBits V q :=
  hasFreeBits_of_acceptingAnswersCard_le fun a ρ hρ => by
    rw [Real.rpow_natCast]
    exact_mod_cast (acceptingAnswersCard_le_two_pow V a ρ).trans
      (Nat.pow_le_pow_right (by decide) (hq a ρ hρ))

/-- Monotonicity of free-bit complexity in `f`. -/
theorem HasFreeBits.mono {V : PCPVerifier α} {f f' : ℝ} (h : HasFreeBits V f) (hff' : f ≤ f') :
    HasFreeBits V f' := fun a ρ =>
  (h a ρ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hff')

/-- **Exact vertex-count decomposition of the FGLSS graph**: the number of vertices of
`V.fglssGraph a` is the sum of `fglssFiberCard V a ρ` over all random strings `ρ`. -/
theorem natCard_fglssGraph_eq_sum_fglssFiberCard (V : PCPVerifier α) (a : α) :
    Nat.card {v : V.View a // V.IsFGLSSVertex a v} =
      ∑ ρ : Fin (V.coins a) → Bool, fglssFiberCard V a ρ := by
  classical
  let e : {v : V.View a // V.IsFGLSSVertex a v} ≃
      Σ ρ : Fin (V.coins a) → Bool,
        {ans : Fin (V.queries (a, List.ofFn ρ)).length → Bool // V.IsFGLSSVertex a ⟨ρ, ans⟩} :=
    { toFun := fun v => ⟨v.1.random, ⟨v.1.answers, v.2⟩⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [fglssFiberCard, Fintype.card_subtype]

/-- **FGLSS graph size bound from free bits**: if `V` has at most `f` free bits, then the FGLSS
graph `V.fglssGraph a` has at most `2 ^ (V.coins a + f)` vertices. -/
theorem card_fglssGraph_le_of_hasFreeBits {V : PCPVerifier α} {f : ℝ} (hf : HasFreeBits V f)
    (a : α) :
    (Nat.card {v : V.View a // V.IsFGLSSVertex a v} : ℝ) ≤ (2 : ℝ) ^ ((V.coins a : ℝ) + f) := by
  rw [natCard_fglssGraph_eq_sum_fglssFiberCard, Nat.cast_sum]
  calc ∑ ρ : Fin (V.coins a) → Bool, (fglssFiberCard V a ρ : ℝ)
      ≤ ∑ _ρ : Fin (V.coins a) → Bool, (2 : ℝ) ^ f := sum_le_sum fun ρ _ => hf a ρ
    _ = ((2 ^ V.coins a : ℕ) : ℝ) * (2 : ℝ) ^ f := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (2 : ℝ) ^ ((V.coins a : ℝ) + f) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_add two_pos, Real.rpow_natCast]

/-- **Explicit FGLSS edge-list vertex count bound from free bits**: both `V.fglssEdgeList a` and
its complement `(V.fglssEdgeList a).compl` have at most `2 ^ (V.coins a + f)` distinct declared
vertices. -/
theorem card_fglssEdgeList_le_of_hasFreeBits {V : PCPVerifier α} {f : ℝ} (hf : HasFreeBits V f)
    (a : α) :
    ((V.fglssEdgeList a).vertices.toFinset.card : ℝ) ≤ (2 : ℝ) ^ ((V.coins a : ℝ) + f) := by
  have hcard : (V.fglssEdgeList a).vertices.toFinset.card =
      Nat.card {v : V.View a // V.IsFGLSSVertex a v} := by
    rw [← Graph.natCard_vertexSubtype]
    exact (Nat.card_congr (V.fglssGraphIso a).toEquiv).symm
  rw [hcard]
  exact card_fglssGraph_le_of_hasFreeBits hf a

/-- Splitting a `k * r`-bit random string into its `i`-th contiguous block of `r` bits. -/
@[expose] def coinBlock {k r : ℕ} (ρ : Fin (k * r) → Bool) (i : Fin k) : Fin r → Bool :=
  fun j => ρ ⟨i.val * r + j.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hmul : (i.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r hi
    have hj : j.val < r := j.isLt
    linarith [Nat.succ_mul i.val r]⟩

private theorem listRow_ofFn_eq_ofFn_coinBlock {k r : ℕ} (ρ : Fin (k * r) → Bool) (i : Fin k) :
    BitString.listRow r i.val (List.ofFn ρ) = List.ofFn (coinBlock ρ i) := by
  apply List.ext_getElem
  · rw [BitString.length_listRow, List.length_ofFn]
  · intro j hj1 hj2
    rw [BitString.length_listRow] at hj1
    have hlt : i.val * r + j < k * r := by
      have hi : i.val + 1 ≤ k := i.isLt
      have hmul : (i.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r hi
      linarith [Nat.succ_mul i.val r]
    have hdrop_lt : j < (List.drop (i.val * r) (List.ofFn ρ)).length := by
      rw [List.length_drop, List.length_ofFn]
      omega
    simp only [BitString.listRow, List.getElem_take, List.getElem_append_left hdrop_lt,
      List.getElem_drop, List.getElem_ofFn, coinBlock]

/-- **Submultiplicativity of FGLSS fibers under independent repetition**: for any verifier `V`
and `k : ℕ`, each `k`-round random string admits at most the product of the single-round
self-consistent accepting view counts. -/
theorem fglssFiberCard_repeatAll_le (V : PCPVerifier α) (k : ℕ) (a : α)
    (ρ : Fin ((V.repeatAll k).coins a) → Bool) :
    fglssFiberCard (V.repeatAll k) a ρ ≤
      ∏ i : Fin k, fglssFiberCard V a (coinBlock ρ i) := by
  classical
  cases k with
  | zero =>
    have hq : ((V.repeatAll 0).queries (a, List.ofFn ρ)).length = 0 := by
      simp [PCPVerifier.repeatAll, PCPVerifier.repeatQueries]
    have hle1 : fglssFiberCard (V.repeatAll 0) a ρ ≤ 1 := by
      have hle := (fglssFiberCard_le_acceptingAnswersCard (V.repeatAll 0) a ρ).trans
        (acceptingAnswersCard_le_two_pow (V.repeatAll 0) a (List.ofFn ρ))
      rwa [hq, pow_zero] at hle
    exact hle1.trans_eq (Finset.prod_eq_one fun i _ => i.elim0).symm
  | succ k' =>
    let k := k' + 1
    let ρ' : Fin (k * V.coins a) → Bool := ρ
    have hw : V.repeatRowWidth a (List.ofFn ρ') = V.coins a :=
      V.repeatRowWidth_of_le (by
        rw [List.length_ofFn]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k'))
    let proj (ans : Fin ((V.repeatAll k).queries (a, List.ofFn ρ')).length → Bool)
        (i : Fin k) : Fin (V.queries (a, List.ofFn (coinBlock ρ' i))).length → Bool :=
      fun j =>
        let addr := (V.queries (a, List.ofFn (coinBlock ρ' i)))[j]
        (List.ofFn ans).getD (((V.repeatAll k).queries (a, List.ofFn ρ')).idxOf addr) false
    have hmem_proj : ∀ ans : Fin ((V.repeatAll k).queries (a, List.ofFn ρ')).length → Bool,
        (V.repeatAll k).IsFGLSSVertex a ⟨ρ', ans⟩ →
        ∀ i : Fin k, V.IsFGLSSVertex a ⟨coinBlock ρ' i, proj ans i⟩ := by
      intro ans hv i
      constructor
      · have hacc := hv.accepts
        simp only [PCPVerifier.repeatAll, hw, List.all_eq_true, List.mem_range] at hacc
        have hi := hacc i.val i.isLt
        rw [listRow_ofFn_eq_ofFn_coinBlock ρ' i] at hi
        have hlist : List.ofFn (proj ans i) =
            (V.queries (a, List.ofFn (coinBlock ρ' i))).map fun addr =>
              (List.ofFn ans).getD ((V.repeatQueries k (a, List.ofFn ρ')).idxOf addr) false := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_ofFn, List.getElem_map, proj, PCPVerifier.queries_repeatAll]
            rfl
        rw [hlist]
        exact hi
      · intro j₁ j₂ hij
        simp only [proj, hij]
    have hinj : ∀ ans₁, (V.repeatAll k).IsFGLSSVertex a ⟨ρ', ans₁⟩ →
        ∀ ans₂, (V.repeatAll k).IsFGLSSVertex a ⟨ρ', ans₂⟩ →
        proj ans₁ = proj ans₂ → ans₁ = ans₂ := by
      intro ans₁ hv₁ ans₂ hv₂ heq
      funext idx
      let qAll := (V.repeatAll k).queries (a, List.ofFn ρ')
      have hq_mem : qAll[idx] ∈ qAll := List.getElem_mem idx.isLt
      have hq_flat : qAll = (List.range k).flatMap fun i =>
          V.queries (a, BitString.listRow (V.coins a) i (List.ofFn ρ')) := by
        simp only [qAll, PCPVerifier.queries_repeatAll, PCPVerifier.repeatQueries, hw]
      have hmem_flat : qAll[idx] ∈ (List.range k).flatMap fun i =>
          V.queries (a, BitString.listRow (V.coins a) i (List.ofFn ρ')) :=
        hq_flat ▸ hq_mem
      obtain ⟨iVal, hiMem, haddr_mem⟩ := List.mem_flatMap.mp hmem_flat
      let i : Fin k := ⟨iVal, List.mem_range.mp hiMem⟩
      rw [listRow_ofFn_eq_ofFn_coinBlock ρ' i] at haddr_mem
      obtain ⟨jVal, hjLt, haddr_eq⟩ := List.mem_iff_getElem.mp haddr_mem
      let j : Fin (V.queries (a, List.ofFn (coinBlock ρ' i))).length := ⟨jVal, hjLt⟩
      have haddr_eq' : (V.queries (a, List.ofFn (coinBlock ρ' i)))[j] = qAll[idx] := haddr_eq
      have hidxOf_lt : qAll.idxOf ((V.queries (a, List.ofFn (coinBlock ρ' i)))[j]) < qAll.length :=
        List.idxOf_lt_length_iff.mpr (haddr_eq' ▸ hq_mem)
      let idx0 : Fin qAll.length :=
        ⟨qAll.idxOf ((V.queries (a, List.ofFn (coinBlock ρ' i)))[j]), hidxOf_lt⟩
      have hq_idx0 : qAll[idx0] = qAll[idx] := by
        change qAll[qAll.idxOf _] = _
        rw [List.getElem_idxOf]
        exact haddr_eq'
      have hget (ans : Fin ((V.repeatAll k).queries (a, List.ofFn ρ')).length → Bool) :
          proj ans i j = ans idx0 := by
        dsimp only [proj, idx0]
        rw [List.getD_eq_getElem (List.ofFn ans) false (by rw [List.length_ofFn]; exact hidxOf_lt),
          List.getElem_ofFn]
      have hp := congrFun (congrFun heq i) j
      rw [hget ans₁, hget ans₂] at hp
      exact (hv₁.consistent idx0 idx hq_idx0).symm.trans
        (hp.trans (hv₂.consistent idx0 idx hq_idx0))
    let S := (univ : Finset (Fin k)).pi fun i =>
      univ.filter fun ans : Fin (V.queries (a, List.ofFn (coinBlock ρ' i))).length → Bool =>
        V.IsFGLSSVertex a ⟨coinBlock ρ' i, ans⟩
    have hcard_le : fglssFiberCard (V.repeatAll k) a ρ' ≤ #S := by
      refine card_le_card_of_injOn (fun ans i _ => proj ans i) ?_ ?_
      · intro ans hans
        exact mem_pi.mpr fun i _ =>
          mem_filter.mpr ⟨mem_univ _, hmem_proj ans (mem_filter.mp hans).2 i⟩
      · intro ans₁ h₁ ans₂ h₂ hpeq
        refine hinj ans₁ (mem_filter.mp h₁).2 ans₂ (mem_filter.mp h₂).2 ?_
        funext i
        exact congrFun (congrFun hpeq i) (mem_univ i)
    have hS : #S = ∏ i : Fin k, fglssFiberCard V a (coinBlock ρ' i) := by
      rw [card_pi]
      rfl
    exact hcard_le.trans_eq hS

/-- **Additivity of free bits under `k`-fold independent repetition**: if `V` has at most `f` free
bits, then `V.repeatAll k` has at most `k * f` free bits. -/
theorem HasFreeBits.repeatAll {V : PCPVerifier α} {f : ℝ} (hf : HasFreeBits V f) (k : ℕ) :
    HasFreeBits (V.repeatAll k) (k * f) := by
  intro a ρ
  calc (fglssFiberCard (V.repeatAll k) a ρ : ℝ)
      ≤ ((∏ i : Fin k, fglssFiberCard V a (coinBlock ρ i) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (fglssFiberCard_repeatAll_le V k a ρ)
    _ = ∏ i : Fin k, (fglssFiberCard V a (coinBlock ρ i) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ∏ _i : Fin k, (2 : ℝ) ^ f :=
        prod_le_prod_of_nonneg univ (fun _ _ => Nat.cast_nonneg _) fun i _ => hf a (coinBlock ρ i)
    _ = ((2 : ℝ) ^ f) ^ k := by simp only [prod_const, card_univ, Fintype.card_fin]
    _ = (2 : ℝ) ^ ((k : ℝ) * f) := by rw [← Real.rpow_natCast ((2 : ℝ) ^ f) k,
          ← Real.rpow_mul two_pos.le, mul_comm]

/-- A nonadaptive PCP verifier `V` for `A` with completeness `c`, soundness `s`, randomness `r`,
query bound `q`, and free-bit complexity `f`. -/
structure IsFreeBitPCPVerifier (enc : α ↪ List Bool) (c s f : ℝ) (r q : ℕ → ℕ)
    (V : PCPVerifier α) (A : Set α) : Prop where
  /-- Standard completeness, soundness, randomness, and query bounds. -/
  toPCP : IsPCPVerifierWith enc c s r q V A
  /-- At most `f` free bits per random string. -/
  freeBits : HasFreeBits V f

/-- The complexity class `FPCP_{c, s, f}(r, q)` of decision problems admitting a polynomial-time
PCP verifier with completeness `c`, soundness `s`, `O(r n)` random bits, `O(q n)` queries, and
at most `f` free bits. -/
def FreeBitPCP (c s f : ℝ) (r q : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : PCPVerifier α) (c_r c_q : ℕ), V.PolyTime enc ∧
    IsFreeBitPCPVerifier enc c s f (fun n => c_r * r n) (fun n => c_q * q n) V A}

/-- Independent `k`-fold repetition maps a `(c, s, f)`-free-bit verifier to a
`(c ^ k, s ^ k, k * f)`-free-bit verifier. -/
theorem IsFreeBitPCPVerifier.repeatAll {enc : α ↪ List Bool} {c s f : ℝ} {r q : ℕ → ℕ}
    {V : PCPVerifier α} {A : Set α} (hc : 0 ≤ c)
    (h : IsFreeBitPCPVerifier enc c s f r q V A) (k : ℕ) :
    IsFreeBitPCPVerifier enc (c ^ k) (s ^ k) (k * f) (fun n => k * r n) (fun n => k * q n)
      (V.repeatAll k) A :=
  ⟨h.toPCP.repeatAll hc k, h.freeBits.repeatAll k⟩

/-- Independent `k`-fold repetition maps `FreeBitPCP c s f r q enc` into
`FreeBitPCP (c ^ k) (s ^ k) (k * f) r q enc`. -/
theorem FreeBitPCP_subset_repeatAll {enc : α ↪ List Bool} {c s f : ℝ} {r q : ℕ → ℕ}
    (hc : 0 ≤ c) (k : ℕ) :
    FreeBitPCP c s f r q enc ⊆ FreeBitPCP (c ^ k) (s ^ k) (k * f) r q enc := by
  rintro A ⟨V, c_r, c_q, hV, hfpcp⟩
  refine ⟨V.repeatAll k, k * c_r, k * c_q, V.polyTime_repeatAll hV k, ?_⟩
  simpa only [Nat.mul_assoc] using hfpcp.repeatAll hc k

/-- Every problem in `PCPWith c s r (fun _ => q) enc` with constant query bound `q` has a
constant free-bit bound (at most `c_q * q` free bits). -/
theorem exists_mem_FreeBitPCP_of_mem_PCPWith {enc : α ↪ List Bool} {c s : ℝ} {r : ℕ → ℕ} {q : ℕ}
    {A : Set α} (hA : A ∈ PCPWith c s r (fun _ => q) enc) :
    ∃ f : ℕ, A ∈ FreeBitPCP c s f r (fun _ => q) enc := by
  obtain ⟨V, c_r, c_q, hV, hpcp⟩ := hA
  exact ⟨c_q * q, V, c_r, c_q, hV, hpcp, hasFreeBits_of_length_queries_le hpcp.length_queries_le⟩

/-- **Amortized free-bit complexity**: `f / log₂ (c / s)`, measuring free bits spent per bit of
soundness-to-completeness gap. -/
noncomputable def amortizedFreeBits (c s f : ℝ) : ℝ :=
  f / Real.logb 2 (c / s)

/-- **Repetition invariance of amortized free-bit complexity**: for `0 < s < c` and `k ≥ 1`,
`k`-fold independent repetition preserves `amortizedFreeBits`. -/
theorem amortizedFreeBits_repeatAll {c s : ℝ} (hs : 0 < s) (hsc : s < c) (f : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    amortizedFreeBits (c ^ k) (s ^ k) (k * f) = amortizedFreeBits c s f := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hcs_gt : 1 < c / s := (one_lt_div hs).mpr hsc
  have hlog_pos : 0 < Real.logb 2 (c / s) := Real.logb_pos (by norm_num) hcs_gt
  unfold amortizedFreeBits
  rw [← div_pow, Real.logb_pow]
  field_simp

/-- **Necessary randomness lower bound**: if a verifier has soundness `s > 0` on a non-member `a`
whose FGLSS graph is nonempty, then `log₂ (1 / s) ≤ V.coins a`. -/
theorem logb_inv_le_coins_of_nonempty_fglss {enc : α ↪ List Bool} {c s : ℝ} {r q : ℕ → ℕ}
    {V : PCPVerifier α} {A : Set α} (hV : IsPCPVerifierWith enc c s r q V A) (hs : 0 < s)
    {a : α} (ha : a ∉ A) (hne : Nonempty {v : V.View a // V.IsFGLSSVertex a v}) :
    Real.logb 2 (1 / s) ≤ (V.coins a : ℝ) := by
  obtain ⟨v₀⟩ := hne
  have hind1 : 1 ≤ (V.fglssGraph a).indepNum := by
    have hs1 : (V.fglssGraph a).IsIndepSet ({v₀} : Finset _) := by
      intro x hx y hy hxy
      rw [mem_singleton.mp hx, mem_singleton.mp hy] at hxy
      exact (hxy rfl).elim
    simpa only [card_singleton] using hs1.card_le_indepNum
  obtain ⟨π, hπ⟩ := V.exists_acceptCount_eq_indepNum_fglssGraph a
  have hacc_ge : (1 : ℝ) ≤ (V.acceptCount a π : ℝ) := by
    change (1 : ℝ) ≤ (Cslib.Complexity.acceptCount _ a (V.coins a) : ℝ)
    rw [hπ]
    exact_mod_cast hind1
  have hsound := hV.sound a ha π
  rw [PCPVerifier.acceptProb, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ V.coins a)] at hsound
  have hpow_ge : 1 / s ≤ (2 : ℝ) ^ V.coins a := by
    rw [div_le_iff₀ hs]
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_ge
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- **Fundamental free-bit clique-gap exponent trade-off**: if a graph has
`N ≤ 2 ^ (r + f)` vertices with gap `c / s > 1` (`0 < s < c`) and randomness overhead
`r ≤ α * log₂ (c / s)` (`0 < α + amortizedFreeBits c s f`), then
`N ^ (1 / (α + amortizedFreeBits c s f)) ≤ c / s`. At optimal randomness `α → 1`, this yields
exponent `1 / (1 + amortizedFreeBits c s f)`. -/
theorem freeBit_clique_gap_rpow_le {N r f c s α : ℝ} (hN0 : 0 ≤ N) (hs : 0 < s) (hsc : s < c)
    (hdenom : 0 < α + amortizedFreeBits c s f) (hr : r ≤ α * Real.logb 2 (c / s))
    (hN : N ≤ (2 : ℝ) ^ (r + f)) :
    N ^ (1 / (α + amortizedFreeBits c s f)) ≤ c / s := by
  set L := Real.logb 2 (c / s)
  have hcs_gt : 1 < c / s := (one_lt_div hs).mpr hsc
  have hL_pos : 0 < L := Real.logb_pos (by norm_num) hcs_gt
  have h2L : (2 : ℝ) ^ L = c / s := Real.rpow_logb two_pos (by norm_num) (by positivity)
  have hf_eq : f = amortizedFreeBits c s f * L := by
    change f = f / L * L
    field_simp [hL_pos.ne']
  have hN_le : N ≤ (c / s) ^ (α + amortizedFreeBits c s f) := by
    calc N ≤ (2 : ℝ) ^ (r + f) := hN
      _ ≤ (2 : ℝ) ^ (α * L + amortizedFreeBits c s f * L) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ L) ^ (α + amortizedFreeBits c s f) := by
          rw [← add_mul, mul_comm, Real.rpow_mul two_pos.le]
      _ = (c / s) ^ (α + amortizedFreeBits c s f) := by rw [h2L]
  calc N ^ (1 / (α + amortizedFreeBits c s f))
      ≤ ((c / s) ^ (α + amortizedFreeBits c s f)) ^ (1 / (α + amortizedFreeBits c s f)) :=
        Real.rpow_le_rpow hN0 hN_le (by positivity)
    _ = (c / s) ^ ((α + amortizedFreeBits c s f) * (1 / (α + amortizedFreeBits c s f))) := by
        rw [← Real.rpow_mul (by positivity)]
    _ = c / s := by
        rw [mul_one_div_cancel hdenom.ne', Real.rpow_one]

end FreeBitPCP

/-! ### : Free-Bit FGLSS Clique Reduction and Tight 3-LIN / Max-Clique Hardness -/

section FreeBitCliqueReduction

variable {α : Type}

/-- The complement of the explicit FGLSS conflict graph of `V` on `a`: its cliques are sets of
pairwise consistent accepting views, so its clique number equals `V.fglssGraph a |>.indepNum`. -/
@[expose] def fglssToClique (V : PCPVerifier α) (a : α) : Graph :=
  (V.fglssEdgeList a).compl

/-- Under logarithmic randomness and a constant query bound, `fglssToClique V` is polynomial-time
computable. -/
theorem computableInPolyTime_fglssToClique {enc : α ↪ List Bool} {V : PCPVerifier α}
    (hV : V.PolyTime enc) {c d : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ a ρ, ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ d) :
    ComputableInPolyTime (fglssToClique V) enc encGraph :=
  Graph.computableInPolyTime_compl.comp (V.computableInPolyTime_fglssEdgeList hV hcoins hq)

/-- **Free-bit FGLSS clique bounds**: for any `(c, s, f)`-free-bit PCP verifier `V` of `A` and
any instance `a`, the graph `G = fglssToClique V a` satisfies:
1. `|V(G)| ≤ 2 ^ (V.coins a + f)`;
2. if `a ∈ A`, then `c * 2 ^ V.coins a ≤ ω(G)` and `(c / 2 ^ f) * |V(G)| ≤ ω(G)`;
3. if `a ∉ A`, then `ω(G) ≤ s * 2 ^ V.coins a`. -/
theorem fglssClique_bounds_of_isFreeBitPCPVerifier {enc : α ↪ List Bool} {c s f : ℝ}
    {r q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (hV : IsFreeBitPCPVerifier enc c s f r q V A) (hc : 0 ≤ c) (a : α) :
    let G := fglssToClique V a
    (G.vertices.toFinset.card : ℝ) ≤ (2 : ℝ) ^ ((V.coins a : ℝ) + f) ∧
      (a ∈ A → c * (2 : ℝ) ^ V.coins a ≤ G.cliqueNum ∧
        c / (2 : ℝ) ^ f * G.vertices.toFinset.card ≤ G.cliqueNum) ∧
      (a ∉ A → (G.cliqueNum : ℝ) ≤ s * (2 : ℝ) ^ V.coins a) := by
  intro G
  have hverts : G.vertices.toFinset.card = (V.fglssEdgeList a).vertices.toFinset.card := rfl
  have hN : (G.vertices.toFinset.card : ℝ) ≤ (2 : ℝ) ^ ((V.coins a : ℝ) + f) := by
    rw [hverts]
    exact card_fglssEdgeList_le_of_hasFreeBits hV.freeBits a
  have hclq : G.cliqueNum = (V.fglssGraph a).indepNum := by
    dsimp only [G, fglssToClique]
    rw [Graph.cliqueNum_compl, PCPVerifier.indepNum_fglssEdgeList]
  refine ⟨hN, fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨π, hπ⟩ := hV.toPCP.complete a ha
    rw [PCPVerifier.acceptProb, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ V.coins a)] at hπ
    have hacc_le : (V.acceptCount a π : ℝ) ≤ (G.cliqueNum : ℝ) := by
      rw [hclq]
      change (Cslib.Complexity.acceptCount (fun x => V.accepts x.1 π x.2) a (V.coins a) : ℝ) ≤ _
      exact_mod_cast PCPVerifier.acceptCount_le_indepNum_fglssGraph (V := V) (a := a) π
    have hclq_ge : c * (2 : ℝ) ^ V.coins a ≤ (G.cliqueNum : ℝ) := hπ.trans hacc_le
    refine ⟨hclq_ge, ?_⟩
    have h2f : (0 : ℝ) < (2 : ℝ) ^ f := Real.rpow_pos_of_pos two_pos f
    have hdens : c / (2 : ℝ) ^ f * (G.vertices.toFinset.card : ℝ) ≤ c * (2 : ℝ) ^ V.coins a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2f]
      have hrw : (2 : ℝ) ^ ((V.coins a : ℝ) + f) = (2 : ℝ) ^ V.coins a * (2 : ℝ) ^ f := by
        rw [Real.rpow_add two_pos, Real.rpow_natCast]
      rw [hrw] at hN
      calc c * (G.vertices.toFinset.card : ℝ)
          ≤ c * ((2 : ℝ) ^ V.coins a * (2 : ℝ) ^ f) := mul_le_mul_of_nonneg_left hN hc
        _ = c * (2 : ℝ) ^ V.coins a * (2 : ℝ) ^ f := by ring
    exact hdens.trans hclq_ge
  · obtain ⟨π, hπ⟩ := V.exists_acceptCount_eq_indepNum_fglssGraph a
    have hsound := hV.toPCP.sound a ha π
    rw [PCPVerifier.acceptProb, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ V.coins a)]
      at hsound
    change (Cslib.Complexity.acceptCount _ a (V.coins a) : ℝ) ≤ _ at hsound
    rwa [hclq, ← hπ]

/-- **Polynomial-time reduction from `FreeBitPCP` to `GapClique`**: every problem in
`FreeBitPCP 1 s f (log n) (const q) enc` (`s < 1`) reduces in polynomial time to `GapClique s`
via the FGLSS clique construction, with output graphs of at most `2 ^ (V.coins a + f)` vertices. -/
theorem polyTimeReducible_GapClique_of_mem_FreeBitPCP {enc : α ↪ List Bool} {s f : ℝ} {q : ℕ}
    {A : Set α} (hs1 : s < 1)
    (hA : A ∈ FreeBitPCP 1 s f (fun n => Nat.log 2 n + 1) (fun _ => q) enc) :
    PromiseProblem.PolyTimeReducible enc encCliqueInstance (.ofSet A) (GapClique s) := by
  obtain ⟨V, c_r, c_q, hV, hfpcp⟩ := hA
  exact (polyTimeReducible_GapIndependentSet_of_mem_PCPWith hs1
    ⟨V, c_r, c_q, hV, hfpcp.toPCP⟩).trans polyTimeReducible_GapIndependentSet_GapClique

end FreeBitCliqueReduction

/-! ### : 2-Free-Bit 3-LIN Clique Graph and Tight Hardness of Approximation -/

section ThreeLinClique

/-- **The gap problem for clique density** (`GapCliqueDensity c s`): yes-instances are graphs
with `c * |V(G)| ≤ ω(G)` and no-instances are graphs with `s < c` and `ω(G) ≤ s * |V(G)|`, where
`|V(G)|` is the number of distinct declared vertices. -/
@[expose] noncomputable def GapCliqueDensity (c s : ℝ) : PromiseProblem Graph :=
  PromiseProblem.gapMax (fun G => (G.cliqueNum : ℝ))
    (fun G => c * G.vertices.toFinset.card)
    (fun G => s * G.vertices.toFinset.card)

/-- Yes-instances of `GapCliqueDensity c s`. -/
theorem mem_yes_GapCliqueDensity {c s : ℝ} {G : Graph} :
    G ∈ (GapCliqueDensity c s).yes ↔ c * G.vertices.toFinset.card ≤ G.cliqueNum :=
  PromiseProblem.mem_yes_gapMax

/-- No-instances of `GapCliqueDensity c s` when `s < c` and `G` has at least one vertex. -/
theorem mem_no_GapCliqueDensity {c s : ℝ} {G : Graph} (hsc : s < c)
    (hne : 0 < G.vertices.toFinset.card) :
    G ∈ (GapCliqueDensity c s).no ↔ (G.cliqueNum : ℝ) ≤ s * G.vertices.toFinset.card := by
  have hlt : s * (G.vertices.toFinset.card : ℝ) < c * (G.vertices.toFinset.card : ℝ) :=
    mul_lt_mul_of_pos_right hsc (Nat.cast_pos.mpr hne)
  exact PromiseProblem.mem_no_gapMax_of_lt hlt

/-- The `4 = 2 ^ 2` accepting truth assignments (`2` free bits) for a 3-variable parity equation
`x₀ ⊕ x₁ ⊕ x₂ = b`, indexed by the `2` free bits `t ∈ Fin 4`. -/
@[expose] def parityTriple (b : Bool) (t : ℕ) : Bool × Bool × Bool :=
  match t with
  | 0 => (false, false, b)
  | 1 => (false, true, !b)
  | 2 => (true, false, !b)
  | _ => (true, true, b)

/-- Every index `t < 4` gives an assignment satisfying `x₀ ⊕ x₁ ⊕ x₂ = b`. -/
theorem parityTriple_xor (b : Bool) {t : ℕ} (ht : t < 4) :
    let p := parityTriple b t
    (p.1 ^^ p.2.1 ^^ p.2.2) = b := by
  interval_cases t <;> cases b <;> rfl

/-- Distinct indices `t₁, t₂ < 4` yield distinct accepting parity triples. -/
theorem parityTriple_inj (b : Bool) {t₁ t₂ : ℕ} (h₁ : t₁ < 4) (h₂ : t₂ < 4)
    (heq : parityTriple b t₁ = parityTriple b t₂) : t₁ = t₂ := by
  interval_cases t₁ <;> interval_cases t₂ <;> cases b <;> simp_all [parityTriple]

/-- Every triple `(a, c, d)` satisfying `a ⊕ c ⊕ d = b` is uniquely realized by `parityTriple b t`
for some `t < 4` (confirming exactly `4 = 2 ^ 2` accepting patterns, i.e., `2` free bits). -/
theorem exists_parityTriple_eq {b a c d : Bool} (h : (a ^^ c ^^ d) = b) :
    ∃ t < 4, parityTriple b t = (a, c, d) := by
  cases a <;> cases c <;> cases d <;> cases b <;> simp at h
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩

/-- The `3`-variable parity check predicate has exactly `4 = 2 ^ 2` accepting answer tuples. -/
theorem card_accepting_threeParity (b : Bool) :
    #{ans : Fin 3 → Bool | (ans 0 ^^ ans 1 ^^ ans 2) = b} = 2 ^ 2 := by
  have heq : #{ans : Fin 3 → Bool | (ans 0 ^^ ans 1 ^^ ans 2) = b} = #(range 4) := by
    refine card_bij
      (fun ans _ => (ans 0).toNat * 2 + (ans 1).toNat)
      (fun ans _ => mem_range.mpr (by cases ans 0 <;> cases ans 1 <;> decide)) ?_ ?_
    · intro f hf g hg hfg
      have h01 : f 0 = g 0 ∧ f 1 = g 1 := by
        cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hg0 : g 0 <;> cases hg1 : g 1 <;>
          rw [hf0, hf1, hg0, hg1] at hfg <;>
          simp only [Bool.toNat_false, Bool.toNat_true] at hfg <;>
          first | exact ⟨rfl, rfl⟩ | omega
      have hf2 := (mem_filter.mp hf).2
      have hg2 := (mem_filter.mp hg).2
      have h2 : f 2 = g 2 := by
        rw [h01.1, h01.2] at hf2
        cases hg0 : g 0 <;> cases hg1 : g 1 <;> cases hf2' : f 2 <;> cases hg2' : g 2 <;>
          cases b <;>
          simp [hg0, hg1, hf2', hg2'] at hf2 hg2 ⊢
      funext i
      fin_cases i
      · exact h01.1
      · exact h01.2
      · exact h2
    · intro t ht
      have ht4 : t < 4 := mem_range.mp ht
      let p := parityTriple b t
      refine ⟨![p.1, p.2.1, p.2.2], mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
          parityTriple_xor b ht4
      · dsimp only [p]
        interval_cases t <;> cases b <;> rfl
  rw [heq, card_range]
  rfl

/-- Vertex identifier for equation index `i` and accepting assignment index `t ∈ {0, 1, 2, 3}`. -/
@[expose] def threeLinVertex (i t : ℕ) : ℕ :=
  4 * i + t

private theorem threeLinVertex_inj {i₁ t₁ i₂ t₂ : ℕ} (ht₁ : t₁ < 4) (ht₂ : t₂ < 4)
    (h : threeLinVertex i₁ t₁ = threeLinVertex i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  simp only [threeLinVertex] at h
  omega

/-- Encoded variable-value pairs for the `t`-th accepting assignment of a 3-variable parity
constraint `e`. -/
@[expose] def eqViewPairs (e : Constraint Bool ℕ) (t : ℕ) : List (ℕ × Bool) :=
  let p := parityTriple e.rel t
  [(e.scope.headD 0, p.1), (e.scope.tail.headD 0, p.2.1), (e.scope.tail.tail.headD 0, p.2.2)]

/-- Consistency of two 3-variable accepting views: no shared variable receives conflicting
Boolean values. -/
@[expose] def viewsConsistentBool (p₁ p₂ : List (ℕ × Bool)) : Bool :=
  p₁.all fun a => p₂.all fun b => !(decide (a.1 = b.1)) || decide (a.2 = b.2)

private theorem viewsConsistentBool_eq_true_iff (p₁ p₂ : List (ℕ × Bool)) :
    viewsConsistentBool p₁ p₂ = true ↔
      ∀ a ∈ p₁, ∀ b ∈ p₂, a.1 = b.1 → a.2 = b.2 := by
  simp only [viewsConsistentBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or]

/-- **The explicit 2-free-bit FGLSS clique graph of a 3-LIN system** `F : CSP Bool ℕ`:
each equation `i < F.length` yields `4 = 2 ^ 2` vertices `(i, t)` for its `4` accepting parity
triples, and two distinct vertices `(i, t₁)` and `(j, t₂)` are joined by an edge when `i ≠ j`
and their assigned variable values are mutually consistent. -/
@[expose] def threeLinCliqueGraph (F : CSP Bool ℕ) : Graph :=
  let entries : List (ℕ × (ℕ × List (ℕ × Bool))) :=
    F.zipIdx.flatMap fun ei =>
      [0, 1, 2, 3].map fun t => (threeLinVertex ei.2 t, (ei.2, eqViewPairs ei.1 t))
  ⟨entries.map Prod.fst,
    entries.flatMap fun u =>
      (entries.filter fun v =>
        decide (u.2.1 ≠ v.2.1) && viewsConsistentBool u.2.2 v.2.2).map fun v => (u.1, v.1)⟩

private theorem mem_threeLinCliqueGraph_vertices_iff (F : CSP Bool ℕ) (v : ℕ) :
    v ∈ (threeLinCliqueGraph F).vertices ↔ v < 4 * F.length := by
  simp only [threeLinCliqueGraph, List.mem_map, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨u, _, _⟩, ⟨⟨e, i⟩, he, t, ht, hmk⟩, rfl⟩
    have hi : i < F.length := (List.getElem?_eq_some_iff.mp he).1
    have hu : u = 4 * i + t := (Prod.mk.inj hmk).1.symm
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  · intro hv
    have hi : v / 4 < F.length := by omega
    refine ⟨(threeLinVertex (v / 4) (v % 4), (v / 4, eqViewPairs F[v / 4] (v % 4))),
      ⟨(F[v / 4], v / 4), List.getElem?_eq_getElem hi, v % 4, by omega, rfl⟩, ?_⟩
    simp only [threeLinVertex]
    omega

/-- **Exact vertex count of `threeLinCliqueGraph F`**: exactly `4 = 2 ^ 2` vertices per equation. -/
theorem card_vertices_threeLinCliqueGraph (F : CSP Bool ℕ) :
    (threeLinCliqueGraph F).vertices.toFinset.card = 4 * F.length := by
  have hset : (threeLinCliqueGraph F).vertices.toFinset = range (4 * F.length) := by
    ext v
    simp only [List.mem_toFinset, mem_range, mem_threeLinCliqueGraph_vertices_iff]
  rw [hset, card_range]

private theorem threeLinCliqueGraph_adj_iff (F : CSP Bool ℕ) {i₁ t₁ i₂ t₂ : ℕ}
    (hi₁ : i₁ < F.length) (hi₂ : i₂ < F.length) (ht₁ : t₁ < 4) (ht₂ : t₂ < 4) :
    (threeLinCliqueGraph F).toSimpleGraph.Adj (threeLinVertex i₁ t₁) (threeLinVertex i₂ t₂) ↔
      i₁ ≠ i₂ ∧
        viewsConsistentBool (eqViewPairs F[i₁] t₁) (eqViewPairs F[i₂] t₂) = true := by
  have ht_mem : ∀ t < 4, t ∈ ([0, 1, 2, 3] : List ℕ) := fun t ht => by
    interval_cases t <;> simp
  have hcons_symm (p q : List (ℕ × Bool)) :
      viewsConsistentBool p q = true ↔ viewsConsistentBool q p = true := by
    simp only [viewsConsistentBool_eq_true_iff]
    exact ⟨fun h a ha b hb hab => (h b hb a ha hab.symm).symm,
      fun h a ha b hb hab => (h b hb a ha hab.symm).symm⟩
  have hedge_dir : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < F.length) (ha₂ : a₂ < F.length)
      (_hb₁ : b₁ < 4) (_hb₂ : b₂ < 4),
      ((threeLinVertex a₁ b₁, threeLinVertex a₂ b₂) ∈ (threeLinCliqueGraph F).edges ↔
        a₁ ≠ a₂ ∧ viewsConsistentBool (eqViewPairs F[a₁] b₁) (eqViewPairs F[a₂] b₂) = true) := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂
    simp only [threeLinCliqueGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_zipIdx_iff_getElem?, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u₁, u₂, u₃⟩, ⟨⟨e₁, j₁⟩, he₁, s₁, hs₁, hu⟩,
        ⟨v₁, v₂, v₃⟩, ⟨⟨⟨e₂, j₂⟩, he₂, s₂, hs₂, hv⟩, hne, hcons⟩, heq₁, heq₂⟩
      rcases Prod.mk.inj hu with ⟨rfl, hu2⟩
      rcases Prod.mk.inj hu2 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hv with ⟨rfl, hv2⟩
      rcases Prod.mk.inj hv2 with ⟨rfl, rfl⟩
      dsimp only at he₁ he₂ hne hcons heq₁ heq₂
      have hs₁4 : s₁ < 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁
        rcases hs₁ with rfl | rfl | rfl | rfl <;> omega
      have hs₂4 : s₂ < 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₂
        rcases hs₂ with rfl | rfl | rfl | rfl <;> omega
      obtain ⟨hj₁, hs₁_eq⟩ := threeLinVertex_inj hs₁4 hb₁ heq₁
      obtain ⟨hj₂, hs₂_eq⟩ := threeLinVertex_inj hs₂4 hb₂ heq₂
      rw [hj₁] at he₁ hne
      rw [hs₁_eq] at hcons
      rw [hj₂] at he₂ hne
      rw [hs₂_eq] at hcons
      have he₁' : some e₁ = some F[a₁] := he₁.symm.trans (List.getElem?_eq_getElem ha₁)
      have he₂' : some e₂ = some F[a₂] := he₂.symm.trans (List.getElem?_eq_getElem ha₂)
      rw [Option.some.injEq] at he₁' he₂'
      rw [he₁', he₂'] at hcons
      exact ⟨hne, hcons⟩
    · rintro ⟨hne, hcons⟩
      refine ⟨(threeLinVertex a₁ b₁, (a₁, eqViewPairs F[a₁] b₁)),
        ⟨(F[a₁], a₁), List.getElem?_eq_getElem ha₁, b₁, ht_mem b₁ hb₁, rfl⟩,
        (threeLinVertex a₂ b₂, (a₂, eqViewPairs F[a₂] b₂)),
        ⟨⟨(F[a₂], a₂), List.getElem?_eq_getElem ha₂, b₂, ht_mem b₂ hb₂, rfl⟩,
          hne, hcons⟩, rfl, rfl⟩
  rw [Graph.toSimpleGraph_adj, hedge_dir hi₁ hi₂ ht₁ ht₂, hedge_dir hi₂ hi₁ ht₂ ht₁]
  constructor
  · rintro ⟨_, ⟨hne, hcons⟩ | ⟨hne, hcons⟩⟩
    · exact ⟨hne, hcons⟩
    · exact ⟨hne.symm, (hcons_symm _ _).mp hcons⟩
  · rintro ⟨hne, hcons⟩
    refine ⟨fun h => hne (threeLinVertex_inj ht₁ ht₂ h).1, Or.inl ⟨hne, hcons⟩⟩

/-- **Exact clique number of the 2-free-bit 3-LIN graph**: for every system `F` of three-variable
parity equations on distinct variables, `(threeLinCliqueGraph F).cliqueNum` equals the maximum
number of equations in `F` simultaneously satisfiable by a Boolean assignment, i.e.,
`(1 - F.unsatVal CSP.paritySem) * F.length`. -/
theorem cliqueNum_threeLinCliqueGraph {F : CSP Bool ℕ}
    (hF : ∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) :
    ((threeLinCliqueGraph F).cliqueNum : ℝ) =
      (1 - F.unsatVal CSP.paritySem) * F.length := by
  classical
  have hcard_sat_eq (σ : ℕ → Bool) :
      #((univ : Finset (Fin F.length)).filter fun i =>
        Constraint.eval CSP.paritySem σ F[i] = true) =
        F.countP (Constraint.eval CSP.paritySem σ) := by
    have hcomp : F.countP (Constraint.eval CSP.paritySem σ) =
        (List.finRange F.length).countP
          (fun i : Fin F.length => Constraint.eval CSP.paritySem σ F[i]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := F), List.ofFn_eq_map, List.countP_map]
      rfl
    rw [hcomp, List.countP_eq_length_filter]
    have hfin : ((List.finRange F.length).filter
        (fun i : Fin F.length => Constraint.eval CSP.paritySem σ F[i])).toFinset =
        (univ : Finset (Fin F.length)).filter fun i =>
          Constraint.eval CSP.paritySem σ F[i] = true := by
      ext i
      simp
    rw [← hfin, List.toFinset_card_of_nodup ((List.nodup_finRange F.length).filter _)]
  -- Step 1: Any assignment `σ` yields a clique of size `F.countP (Constraint.eval paritySem σ)`.
  have hle_clique : ∀ σ : ℕ → Bool,
      F.countP (Constraint.eval CSP.paritySem σ) ≤ (threeLinCliqueGraph F).cliqueNum := by
    intro σ
    rw [Graph.le_cliqueNum_iff, mem_Clique_iff_mk]
    let satIdx := (univ : Finset (Fin F.length)).filter fun i =>
      Constraint.eval CSP.paritySem σ F[i] = true
    have hsat_len : ∀ i : Fin F.length,
        F[i].scope.length = 3 ∧ F[i].scope.Nodup := fun i => hF F[i] (List.getElem_mem i.isLt)
    have hsat_xor : ∀ i ∈ satIdx,
        (σ (F[i].scope.headD 0) ^^ σ (F[i].scope.tail.headD 0) ^^
            σ (F[i].scope.tail.tail.headD 0)) = F[i].rel := by
      intro i hi
      have heval := (mem_filter.mp hi).2
      obtain ⟨hlen, _⟩ := hsat_len i
      obtain ⟨v₀, v₁, v₂, hv⟩ := List.length_eq_three.mp hlen
      simp only [Constraint.eval, hv, List.map_cons, List.map_nil, CSP.paritySem_three,
        List.headD_cons, List.tail_cons] at heval ⊢
      exact of_decide_eq_true (by simpa only [Bool.beq_eq_decide_eq] using heval)
    let chooseT (i : Fin F.length) : ℕ :=
      if h : i ∈ satIdx then (exists_parityTriple_eq (hsat_xor i h)).choose else 0
    have hchooseT_spec : ∀ i (hi : i ∈ satIdx),
        chooseT i < 4 ∧
          parityTriple F[i.val].rel (chooseT i) =
            (σ (F[i.val].scope.headD 0), σ (F[i.val].scope.tail.headD 0),
              σ (F[i.val].scope.tail.tail.headD 0)) := by
      intro i hi
      simp only [chooseT, dite_eq_left hi]
      exact (exists_parityTriple_eq (hsat_xor i hi)).choose_spec
    let f : Fin F.length → ℕ := fun i => threeLinVertex i.val (chooseT i)
    let S := satIdx.image f
    have hf_inj : Set.InjOn f satIdx := by
      intro i₁ hi₁ i₂ hi₂ heq
      exact Fin.ext (threeLinVertex_inj (hchooseT_spec i₁ hi₁).1 (hchooseT_spec i₂ hi₂).1 heq).1
    refine ⟨S, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      rw [mem_threeLinCliqueGraph_vertices_iff]
      have ht := (hchooseT_spec i hi).1
      simp only [f, threeLinVertex]
      omega
    · intro u hu v hv huv
      obtain ⟨i₁, hi₁, rfl⟩ := mem_image.mp hu
      obtain ⟨i₂, hi₂, rfl⟩ := mem_image.mp hv
      have hne : i₁.val ≠ i₂.val := fun h => huv (by rw [Fin.ext h])
      have ⟨ht₁, hp₁⟩ := hchooseT_spec i₁ hi₁
      have ⟨ht₂, hp₂⟩ := hchooseT_spec i₂ hi₂
      rw [threeLinCliqueGraph_adj_iff F i₁.isLt i₂.isLt ht₁ ht₂]
      refine ⟨hne, (viewsConsistentBool_eq_true_iff _ _).mpr ?_⟩
      intro a ha b hb hab
      have ha' : a.2 = σ a.1 := by
        simp only [eqViewPairs, hp₁, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> rfl
      have hb' : b.2 = σ b.1 := by
        simp only [eqViewPairs, hp₂, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> rfl
      rw [ha', hb', hab]
    · rw [card_image_of_injOn hf_inj, hcard_sat_eq σ]
  -- Step 2: Any clique `S` induces a consistent assignment satisfying at least `#S` equations.
  have hclique_le : ∃ σ : ℕ → Bool,
      (threeLinCliqueGraph F).cliqueNum ≤ F.countP (Constraint.eval CSP.paritySem σ) := by
    have hmem := Graph.le_cliqueNum_iff.mp (le_refl (threeLinCliqueGraph F).cliqueNum)
    obtain ⟨S, hSv, hSclq, hScard⟩ := mem_Clique_iff_mk.mp hmem
    have hlt4 : ∀ u ∈ S, u / 4 < F.length ∧ u % 4 < 4 := fun u hu => by
      have h := (mem_threeLinCliqueGraph_vertices_iff F u).mp (hSv u hu)
      omega
    have hu_eq (u : ℕ) : threeLinVertex (u / 4) (u % 4) = u := by
      simp only [threeLinVertex]; omega
    have hpair : ∀ u (hu : u ∈ S), ∀ v (hv : v ∈ S),
        viewsConsistentBool
          (eqViewPairs (F[u / 4]'((hlt4 u hu).1)) (u % 4))
          (eqViewPairs (F[v / 4]'((hlt4 v hv).1)) (v % 4)) = true := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv
        rw [viewsConsistentBool_eq_true_iff]
        obtain ⟨hlen, hnd⟩ := hF (F[u / 4]'((hlt4 u hu).1)) (List.getElem_mem _)
        obtain ⟨x₀, x₁, x₂, hx⟩ := List.length_eq_three.mp hlen
        rw [hx] at hnd
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnd
        intro a ha b hb hab
        simp only [eqViewPairs, hx, List.headD_cons, List.tail_cons, List.mem_cons,
          List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · rfl
        · exact (hnd.1.1 hab).elim
        · exact (hnd.1.2 hab).elim
        · exact (hnd.1.1 hab.symm).elim
        · rfl
        · exact (hnd.2 hab).elim
        · exact (hnd.1.2 hab.symm).elim
        · exact (hnd.2 hab.symm).elim
        · rfl
      · have hadj := hSclq hu hv huv
        rw [← hu_eq u, ← hu_eq v,
          threeLinCliqueGraph_adj_iff F (hlt4 u hu).1 (hlt4 v hv).1 (hlt4 u hu).2 (hlt4 v hv).2]
          at hadj
        exact hadj.2
    have hdiv_inj : Set.InjOn (fun u => u / 4) S := by
      intro u hu v hv hdiv
      by_contra huv
      have hadj := hSclq hu hv huv
      rw [← hu_eq u, ← hu_eq v,
        threeLinCliqueGraph_adj_iff F (hlt4 u hu).1 (hlt4 v hv).1 (hlt4 u hu).2 (hlt4 v hv).2]
        at hadj
      exact hadj.1 hdiv
    let σ : ℕ → Bool := fun x =>
      decide (∃ u, ∃ hu : u ∈ S,
        (x, true) ∈ eqViewPairs (F[u / 4]'((hlt4 u hu).1)) (u % 4))
    have hread : ∀ u (hu : u ∈ S), ∀ a ∈ eqViewPairs (F[u / 4]'((hlt4 u hu).1)) (u % 4),
        σ a.1 = a.2 := by
      intro u hu a ha
      apply Bool.eq_iff_iff.mpr
      simp only [σ, decide_eq_true_eq]
      constructor
      · rintro ⟨v, hv, hmem⟩
        have hc := (viewsConsistentBool_eq_true_iff _ _).mp (hpair v hv u hu)
          (a.1, true) hmem a ha rfl
        exact hc.symm
      · intro ha2
        refine ⟨u, hu, ?_⟩
        rw [← ha2]
        exact ha
    have hsat_u : ∀ u (hu : u ∈ S),
        Constraint.eval CSP.paritySem σ (F[u / 4]'((hlt4 u hu).1)) = true := by
      intro u hu
      obtain ⟨hlen, _⟩ := hF (F[u / 4]'((hlt4 u hu).1)) (List.getElem_mem _)
      obtain ⟨x₀, x₁, x₂, hx⟩ := List.length_eq_three.mp hlen
      have h0 := hread u hu _
        (show (_, _) ∈ eqViewPairs (F[u / 4]'((hlt4 u hu).1)) (u % 4) from List.mem_cons_self)
      have h1 := hread u hu _
        (show (_, _) ∈ eqViewPairs (F[u / 4]'((hlt4 u hu).1)) (u % 4) from
          List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 := hread u hu _
        (show (_, _) ∈ eqViewPairs (F[u / 4]'((hlt4 u hu).1)) (u % 4) from
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Constraint.eval, hx, List.map_cons, List.map_nil, CSP.paritySem_three]
      simp only [hx, List.headD_cons, List.tail_cons] at h0 h1 h2
      rw [h0, h1, h2, parityTriple_xor _ (hlt4 u hu).2, beq_self_eq_true]
    let satIdx := (univ : Finset (Fin F.length)).filter fun i =>
      Constraint.eval CSP.paritySem σ F[i] = true
    rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · exact ⟨σ, by rw [← hScard, card_empty]; exact Nat.zero_le _⟩
    · have hFpos : 0 < F.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt4 u₀ hu₀).1
      have hcard_le : #S ≤ #satIdx := by
        refine card_le_card_of_injOn (fun u => if hu : u ∈ S then ⟨u / 4, (hlt4 u hu).1⟩
          else ⟨0, hFpos⟩) ?_ ?_
        · intro u hu
          have hu' : u ∈ S := Finset.mem_coe.mp hu
          rw [Finset.mem_coe]
          simp only [dite_eq_left hu', satIdx, mem_filter, mem_univ, true_and]
          exact hsat_u u hu'
        · intro u hu v hv heq
          have hu' : u ∈ S := Finset.mem_coe.mp hu
          have hv' : v ∈ S := Finset.mem_coe.mp hv
          simp only [dite_eq_left hu', dite_eq_left hv', Fin.mk.injEq] at heq
          exact hdiv_inj hu hv heq
      exact ⟨σ, by rw [← hScard, ← hcard_sat_eq σ]; exact hcard_le⟩
  -- Step 3: Match `max_σ countSat σ` with `(1 - unsatVal) * F.length`.
  rcases Nat.eq_zero_or_pos F.length with h0 | hpos
  · have hnil : F = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    have hclq0 : (threeLinCliqueGraph []).cliqueNum = 0 := by
      have hle := Graph.le_card_of_mem_Clique (G := threeLinCliqueGraph [])
        (k := (threeLinCliqueGraph []).cliqueNum) (Graph.le_cliqueNum_iff.mp le_rfl)
      rw [card_vertices_threeLinCliqueGraph] at hle
      omega
    simp [hclq0]
  · have hlen_pos : (0 : ℝ) < F.length := Nat.cast_pos.mpr hpos
    have hsplit (σ : ℕ → Bool) :
        (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) +
          (F.countP (fun c => !Constraint.eval CSP.paritySem σ c) : ℝ) = F.length := by
      exact_mod_cast (List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem σ)
        (l := F)).symm
    apply le_antisymm
    · obtain ⟨σ, hσ⟩ := hclique_le
      have hu := CSP.unsatVal_le CSP.paritySem F σ
      rw [le_div_iff₀ hlen_pos] at hu
      have hcast : ((threeLinCliqueGraph F).cliqueNum : ℝ) ≤
          (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) := Nat.cast_le.mpr hσ
      linarith [hsplit σ]
    · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
      have hu : F.unsatVal CSP.paritySem * F.length =
          (F.countP (fun c => !Constraint.eval CSP.paritySem σ c) : ℝ) := by
        rw [← hσ, div_mul_cancel₀ _ hlen_pos.ne']
      have hcast : (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) ≤
          ((threeLinCliqueGraph F).cliqueNum : ℝ) := Nat.cast_le.mpr (hle_clique σ)
      linarith [hsplit σ]

/-- `threeLinCliqueGraph` is computable in polynomial time under `encCSP encBool encNat` and
`encGraph`. -/
@[fun_prop]
theorem computableInPolyTime_threeLinCliqueGraph :
    ComputableInPolyTime threeLinCliqueGraph (encCSP encBool encNat) encGraph := by
  let encE := encPair encNat (encPair encNat (encList (encPair encNat encBool)))
  have htriple : ComputableInPolyTime (fun p : Bool × ℕ => parityTriple p.1 p.2)
      (encPair encBool encUnary) (encPair encBool (encPair encBool encBool)) := by
    have hp : (fun p : Bool × ℕ => parityTriple p.1 p.2) =
        fun p => if p.2 = 0 then (false, false, p.1)
          else if p.2 = 1 then (false, true, !p.1)
          else if p.2 = 2 then (true, false, !p.1)
          else (true, true, p.1) := by
      funext ⟨b, t⟩
      match t with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | t + 3 => rfl
    rw [hp]
    fun_prop
  have hview : ComputableInPolyTime (fun p : Constraint Bool ℕ × ℕ => eqViewPairs p.1 p.2)
      (encPair (encConstraint encBool encNat) encUnary) (encList (encPair encNat encBool)) := by
    unfold eqViewPairs
    fun_prop
  have hcons : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × List (ℕ × Bool) => viewsConsistentBool p.1 p.2)
      (encPair (encList (encPair encNat encBool)) (encList (encPair encNat encBool))) encBool := by
    unfold viewsConsistentBool
    fun_prop
  have hvtx : ComputableInPolyTime (fun p : ℕ × ℕ => threeLinVertex p.1 p.2)
      (encPair encUnary encUnary) encNat := by
    have h4 : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 + p.2)
        (encPair encUnary encUnary) encUnary :=
      unary_add' (unary_mul' (const 4) (fst encUnary encUnary)) (snd encUnary encUnary)
    exact unary_to_binary.comp h4
  have hentry : ComputableInPolyTime
      (fun p : (Constraint Bool ℕ × ℕ) × ℕ =>
        (threeLinVertex p.1.2 p.2, (p.1.2, eqViewPairs p.1.1 p.2)))
      (encPair (encPair (encConstraint encBool encNat) encUnary) encUnary) encE := by
    have hp := id' (encIn := encPair (encPair (encConstraint encBool encNat) encUnary) encUnary)
    have h1 := hvtx.comp (hp.fst'.snd'.prod hp.snd')
    have h2 := unary_to_binary.comp hp.fst'.snd'
    have h3 := hview.comp (hp.fst'.fst'.prod hp.snd')
    exact h1.prod (h2.prod h3)
  have hzip : ComputableInPolyTime
      (fun F : CSP Bool ℕ => F.zipIdx)
      (encCSP encBool encNat) (encList (encPair (encConstraint encBool encNat) encUnary)) := by
    unfold encCSP
    exact ComputableInPolyTime.zipIdx (encConstraint encBool encNat)
  have hentries : ComputableInPolyTime
      (fun F : CSP Bool ℕ =>
        F.zipIdx.flatMap fun ei =>
          [0, 1, 2, 3].map fun t => (threeLinVertex ei.2 t, (ei.2, eqViewPairs ei.1 t)))
      (encCSP encBool encNat) (encList encE) :=
    (ComputableInPolyTime.flatten encE).comp
      ((ComputableInPolyTime.map
        (ComputableInPolyTime.mapWith hentry
          (id' (encIn := encPair (encConstraint encBool encNat) encUnary))
          (const (encOut := encList encUnary) [0, 1, 2, 3]))).comp hzip)
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
    ComputableInPolyTime.of_finite _
  have hgraph : ComputableInPolyTime
      (fun entries : List (ℕ × (ℕ × List (ℕ × Bool))) =>
        (⟨entries.map Prod.fst,
          entries.flatMap fun u =>
            (entries.filter fun v =>
              decide (u.2.1 ≠ v.2.1) && viewsConsistentBool u.2.2 v.2.2).map fun v =>
                (u.1, v.1)⟩ : Graph))
      (encList encE) encGraph := by
    have hverts : ComputableInPolyTime
        (fun entries : List (ℕ × (ℕ × List (ℕ × Bool))) => entries.map Prod.fst)
        (encList encE) (encList encNat) :=
      ComputableInPolyTime.map (fst encNat (encPair encNat (encList (encPair encNat encBool))))
    have hpred : ComputableInPolyTime
        (fun p : (ℕ × (ℕ × List (ℕ × Bool))) × (ℕ × (ℕ × List (ℕ × Bool))) =>
          decide (p.1.2.1 ≠ p.2.2.1) && viewsConsistentBool p.1.2.2 p.2.2.2)
        (encPair encE encE) encBool := by
      have hp := id' (encIn := encPair encE encE)
      have hne := hnot.comp (decide_eq' hp.fst'.snd'.fst' hp.snd'.snd'.fst')
      have hne_eq : (fun p : (ℕ × (ℕ × List (ℕ × Bool))) × (ℕ × (ℕ × List (ℕ × Bool))) =>
            decide (p.1.2.1 ≠ p.2.2.1)) =
          fun p => !decide (p.1.2.1 = p.2.2.1) := by
        funext p
        by_cases h : p.1.2.1 = p.2.2.1 <;> simp [h]
      have hne' : ComputableInPolyTime
          (fun p : (ℕ × (ℕ × List (ℕ × Bool))) × (ℕ × (ℕ × List (ℕ × Bool))) =>
            decide (p.1.2.1 ≠ p.2.2.1))
          (encPair encE encE) encBool := by
        rw [hne_eq]
        exact hne
      exact bool_and' hne' (hcons.comp (hp.fst'.snd'.snd'.prod hp.snd'.snd'.snd'))
    have hrow : ComputableInPolyTime
        (fun p : List (ℕ × (ℕ × List (ℕ × Bool))) × (ℕ × (ℕ × List (ℕ × Bool))) =>
          (p.1.filter fun v =>
            decide (p.2.2.1 ≠ v.2.1) && viewsConsistentBool p.2.2.2 v.2.2).map fun v =>
              (p.2.1, v.1))
        (encPair (encList encE) encE) (encList (encPair encNat encNat)) := by
      have hp := id' (encIn := encPair (encList encE) encE)
      have hflt := ComputableInPolyTime.filterWith hpred hp.snd' hp.fst'
      have hmk : ComputableInPolyTime
          (fun q : (ℕ × (ℕ × List (ℕ × Bool))) × (ℕ × (ℕ × List (ℕ × Bool))) =>
            (q.1.1, q.2.1))
          (encPair encE encE) (encPair encNat encNat) :=
        (fst encNat _).comp (fst encE encE) |>.prod ((fst encNat _).comp (snd encE encE))
      exact ComputableInPolyTime.mapWith hmk hp.snd' hflt
    have hedges : ComputableInPolyTime
        (fun entries : List (ℕ × (ℕ × List (ℕ × Bool))) =>
          entries.flatMap fun u =>
            (entries.filter fun v =>
              decide (u.2.1 ≠ v.2.1) && viewsConsistentBool u.2.2 v.2.2).map fun v =>
                (u.1, v.1))
        (encList encE) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.flatMapWith hrow (id' (encIn := encList encE))
        (id' (encIn := encList encE))
    exact encGraph_mk_polyTime hverts hedges
  exact hgraph.comp hentries

/-- Replace an empty 3-LIN system with a single satisfiable three-variable parity equation so that
every output clique graph is nonempty. -/
@[expose] def nonemptyThreeLin (F : CSP Bool ℕ) : CSP Bool ℕ :=
  if F.isEmpty then [⟨false, [0, 1, 2]⟩] else F

/-- **2-free-bit polynomial-time reduction from `GapExactThreeLin` to `GapCliqueDensity`**:
for `s < c`, `threeLinCliqueGraph ∘ nonemptyThreeLin` maps `GapExactThreeLin c s` to
`GapCliqueDensity (c / 4) (s / 4)` in polynomial time. -/
theorem polyTimeReducible_GapExactThreeLin_GapCliqueDensity {c s : ℝ} (hc1 : c ≤ 1) (hsc : s < c) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) encGraph
      (GapExactThreeLin c s) (GapCliqueDensity (c / 4) (s / 4)) := by
  have hne_pt : ComputableInPolyTime nonemptyThreeLin (encCSP encBool encNat)
      (encCSP encBool encNat) :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.listIsEmpty' (encConstraint encBool encNat))
      (.const ([⟨false, [0, 1, 2]⟩] : CSP Bool ℕ))
      (ComputableInPolyTime.id' (encIn := encCSP encBool encNat))
  refine ⟨fun F => threeLinCliqueGraph (nonemptyThreeLin F),
    computableInPolyTime_threeLinCliqueGraph.comp hne_pt, fun F hF => ?_, fun F hF => ?_⟩
  · rw [mem_yes_GapExactThreeLin] at hF
    rw [mem_yes_GapCliqueDensity]
    dsimp only
    rcases eq_or_ne F [] with rfl | hne
    · have htriv : nonemptyThreeLin [] = [⟨false, [0, 1, 2]⟩] := rfl
      let F0 : CSP Bool ℕ := [⟨false, [0, 1, 2]⟩]
      rw [htriv, card_vertices_threeLinCliqueGraph,
        cliqueNum_threeLinCliqueGraph (F := F0) (fun e he => by
          rw [List.mem_singleton.mp he]; exact ⟨rfl, by decide⟩)]
      have hsat : CSP.unsatVal CSP.paritySem F0 = 0 :=
        (CSP.unsatVal_eq_zero_iff CSP.paritySem F0).mpr ⟨fun _ => false, by decide⟩
      rw [hsat]
      simp only [F0, List.length_singleton, sub_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
      linarith
    · have hne' : nonemptyThreeLin F = F := by
        simp [nonemptyThreeLin, List.isEmpty_eq_false_iff.mpr hne]
      rw [hne', card_vertices_threeLinCliqueGraph, cliqueNum_threeLinCliqueGraph hF.1]
      push_cast
      have hlen : (0 : ℝ) ≤ F.length := Nat.cast_nonneg _
      nlinarith [hF.2]
  · rw [mem_no_GapExactThreeLin hsc] at hF
    dsimp only
    have hne : F ≠ [] := by
      rintro rfl
      simp only [CSP.unsatVal_nil, sub_zero] at hF
      linarith
    have hne' : nonemptyThreeLin F = F := by
      simp [nonemptyThreeLin, List.isEmpty_eq_false_iff.mpr hne]
    have hcard_pos : 0 < (threeLinCliqueGraph F).vertices.toFinset.card := by
      rw [card_vertices_threeLinCliqueGraph]
      have := List.length_pos_of_ne_nil hne
      omega
    rw [hne', mem_no_GapCliqueDensity (by linarith) hcard_pos, card_vertices_threeLinCliqueGraph,
      cliqueNum_threeLinCliqueGraph hF.1]
    push_cast
    have hlen : (0 : ℝ) ≤ F.length := Nat.cast_nonneg _
    nlinarith [hF.2]

/-- **Tight 2-free-bit NP-hardness of Max-Clique density from folded Long Code 3-LIN**:
for every `δ, ε > 0` with `1 / 2 + ε < 1 - δ`, distinguishing graphs with clique density at least
`(1 - δ) / 4` from those with clique density at most `(1 / 2 + ε) / 4` is NP-hard. -/
theorem GapCliqueDensity_npHard_of_threeLin {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : 1 / 2 + ε < 1 - δ) :
    PromiseProblem.NPHard encGraph (GapCliqueDensity ((1 - δ) / 4) ((1 / 2 + ε) / 4)) :=
  (GapExactThreeLin_npHard hδ hε h).trans
    (polyTimeReducible_GapExactThreeLin_GapCliqueDensity (by linarith) h)

/-! ### Strong Graph Products and Amplified Clique-Density Hardness -/

/-- **The strong graph product `G ⊠ H`** on declared vertex lists: vertices are paired via
`Nat.pair`, and two distinct pairs `(u₁, u₂)` and `(v₁, v₂)` are adjacent iff in each coordinate
they are either equal or adjacent in the corresponding factor graph. -/
@[expose] def strongProd (G H : Graph) : Graph :=
  let vs := G.vertices.flatMap fun u => H.vertices.map fun v => Nat.pair u v
  let es := G.vertices.flatMap fun u₁ =>
    H.vertices.flatMap fun u₂ =>
      (G.vertices.filter fun v₁ => decide (u₁ = v₁) || Graph.adjBool G u₁ v₁).flatMap fun v₁ =>
        (H.vertices.filter fun v₂ =>
            !(decide (u₁ = v₁) && decide (u₂ = v₂)) &&
              (decide (u₂ = v₂) || Graph.adjBool H u₂ v₂)).map fun v₂ =>
          (Nat.pair u₁ u₂, Nat.pair v₁ v₂)
  ⟨vs, es⟩

/-- Exact vertex count of `strongProd G H`: `|V(G ⊠ H)| = |V(G)| * |V(H)|`. -/
theorem card_vertices_strongProd (G H : Graph) :
    (strongProd G H).vertices.toFinset.card =
      G.vertices.toFinset.card * H.vertices.toFinset.card := by
  have hset : (strongProd G H).vertices.toFinset =
      (G.vertices.toFinset ×ˢ H.vertices.toFinset).image fun p => Nat.pair p.1 p.2 := by
    ext w
    simp only [strongProd, List.mem_toFinset, List.mem_flatMap, List.mem_map, mem_image,
      mem_product]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
  rw [hset, card_image_of_injective _ fun p q h =>
      Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2, card_product]

private theorem strongProd_adj_iff (G H : Graph) {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ ∈ G.vertices) (hv₁ : v₁ ∈ G.vertices)
    (hu₂ : u₂ ∈ H.vertices) (hv₂ : v₂ ∈ H.vertices) :
    (strongProd G H).toSimpleGraph.Adj (Nat.pair u₁ u₂) (Nat.pair v₁ v₂) ↔
      (u₁ ≠ v₁ ∨ u₂ ≠ v₂) ∧
        (u₁ = v₁ ∨ G.toSimpleGraph.Adj u₁ v₁) ∧
        (u₂ = v₂ ∨ H.toSimpleGraph.Adj u₂ v₂) := by
  have hedge : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      a₁ ∈ G.vertices → b₁ ∈ G.vertices → a₂ ∈ H.vertices → b₂ ∈ H.vertices →
      ((Nat.pair a₁ a₂, Nat.pair b₁ b₂) ∈ (strongProd G H).edges ↔
        (a₁ ≠ b₁ ∨ a₂ ≠ b₂) ∧
          (a₁ = b₁ ∨ G.toSimpleGraph.Adj a₁ b₁) ∧
          (a₂ = b₂ ∨ H.toSimpleGraph.Adj a₂ b₂)) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
    simp only [strongProd, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨x₁, _, x₂, _, y₁, ⟨_, hxy₁⟩, y₂, ⟨_, hne, hxy₂⟩, hp1, hp2⟩
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp1
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp2
      exact ⟨hne, hxy₁, hxy₂⟩
    · rintro ⟨hne, h1, h2⟩
      exact ⟨a₁, ha₁, a₂, ha₂, b₁, ⟨hb₁, h1⟩, b₂, ⟨hb₂, hne, h2⟩, rfl, rfl⟩
  rw [Graph.toSimpleGraph_adj, hedge hu₁ hv₁ hu₂ hv₂, hedge hv₁ hu₁ hv₂ hu₂]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.imp Ne.symm Ne.symm, h.2.1.imp Eq.symm SimpleGraph.Adj.symm,
        h.2.2.imp Eq.symm SimpleGraph.Adj.symm⟩
  · rintro ⟨hne, h1, h2⟩
    refine ⟨fun heq => ?_, Or.inl ⟨hne, h1, h2⟩⟩
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp heq
    exact hne.elim (fun h => h rfl) (fun h => h rfl)

/-- **Multiplicativity of the clique number under strong graph products**:
`ω(G ⊠ H) = ω(G) * ω(H)`. -/
theorem cliqueNum_strongProd (G H : Graph) :
    (strongProd G H).cliqueNum = G.cliqueNum * H.cliqueNum := by
  classical
  apply le_antisymm
  · obtain ⟨C, hCv, hCclq, hCcard⟩ := mem_Clique_iff_mk.mp
      (Graph.le_cliqueNum_iff.mp (le_refl (strongProd G H).cliqueNum))
    have hmem_pair : ∀ w ∈ C, (Nat.unpair w).1 ∈ G.vertices ∧ (Nat.unpair w).2 ∈ H.vertices := by
      intro w hw
      have h := hCv w hw
      simp only [strongProd, List.mem_flatMap, List.mem_map] at h
      obtain ⟨u, hu, v, hv, rfl⟩ := h
      simpa only [Nat.unpair_pair] using ⟨hu, hv⟩
    let A := C.image fun w => (Nat.unpair w).1
    let B := C.image fun w => (Nat.unpair w).2
    have hA_clq : G.toSimpleGraph.IsClique A := by
      intro u₁ hu₁ v₁ hv₁ huv
      obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp hu₁
      obtain ⟨w₂, hw₂, rfl⟩ := mem_image.mp hv₁
      have hwne : w₁ ≠ w₂ := fun h => huv (by rw [h])
      have hadj := hCclq hw₁ hw₂ hwne
      rw [← Nat.pair_unpair w₁, ← Nat.pair_unpair w₂,
        strongProd_adj_iff G H (hmem_pair w₁ hw₁).1 (hmem_pair w₂ hw₂).1
          (hmem_pair w₁ hw₁).2 (hmem_pair w₂ hw₂).2] at hadj
      exact hadj.2.1.resolve_left huv
    have hB_clq : H.toSimpleGraph.IsClique B := by
      intro u₂ hu₂ v₂ hv₂ huv
      obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp hu₂
      obtain ⟨w₂, hw₂, rfl⟩ := mem_image.mp hv₂
      have hwne : w₁ ≠ w₂ := fun h => huv (by rw [h])
      have hadj := hCclq hw₁ hw₂ hwne
      rw [← Nat.pair_unpair w₁, ← Nat.pair_unpair w₂,
        strongProd_adj_iff G H (hmem_pair w₁ hw₁).1 (hmem_pair w₂ hw₂).1
          (hmem_pair w₁ hw₁).2 (hmem_pair w₂ hw₂).2] at hadj
      exact hadj.2.2.resolve_left huv
    have hA_le : #A ≤ G.cliqueNum :=
      Graph.le_cliqueNum_iff.mpr (mem_Clique_iff_mk.mpr ⟨A, fun x hx => by
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx; exact (hmem_pair w hw).1, hA_clq, rfl⟩)
    have hB_le : #B ≤ H.cliqueNum :=
      Graph.le_cliqueNum_iff.mpr (mem_Clique_iff_mk.mpr ⟨B, fun x hx => by
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx; exact (hmem_pair w hw).2, hB_clq, rfl⟩)
    have hC_le : #C ≤ #A * #B := by
      rw [← card_product]
      exact card_le_card_of_injOn Nat.unpair
        (fun w hw => mem_product.mpr ⟨mem_image_of_mem _ hw, mem_image_of_mem _ hw⟩)
        (fun w₁ _ w₂ _ h => by rw [← Nat.pair_unpair w₁, ← Nat.pair_unpair w₂, h])
    rw [← hCcard]
    exact hC_le.trans (Nat.mul_le_mul hA_le hB_le)
  · obtain ⟨A, hAv, hAclq, hAcard⟩ := mem_Clique_iff_mk.mp
      (Graph.le_cliqueNum_iff.mp (le_refl G.cliqueNum))
    obtain ⟨B, hBv, hBclq, hBcard⟩ := mem_Clique_iff_mk.mp
      (Graph.le_cliqueNum_iff.mp (le_refl H.cliqueNum))
    rw [Graph.le_cliqueNum_iff, mem_Clique_iff_mk]
    refine ⟨(A ×ˢ B).image fun p => Nat.pair p.1 p.2, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hw
      simp only [strongProd, List.mem_flatMap, List.mem_map]
      exact ⟨u, hAv u (mem_product.mp huv).1, v, hBv v (mem_product.mp huv).2, rfl⟩
    · intro x hx y hy hxy
      obtain ⟨⟨u₁, u₂⟩, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨v₁, v₂⟩, hv, rfl⟩ := mem_image.mp hy
      obtain ⟨hu₁, hu₂⟩ := mem_product.mp hu
      obtain ⟨hv₁, hv₂⟩ := mem_product.mp hv
      rw [strongProd_adj_iff G H (hAv u₁ hu₁) (hAv v₁ hv₁) (hBv u₂ hu₂) (hBv v₂ hv₂)]
      refine ⟨?_, ?_, ?_⟩
      · by_contra h
        push Not at h
        exact hxy (by rw [h.1, h.2])
      · by_cases h1 : u₁ = v₁
        · exact Or.inl h1
        · exact Or.inr (hAclq hu₁ hv₁ h1)
      · by_cases h2 : u₂ = v₂
        · exact Or.inl h2
        · exact Or.inr (hBclq hu₂ hv₂ h2)
    · rw [card_image_of_injective _ fun p q h =>
        Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2, card_product, hAcard, hBcard]

/-- Polynomial-time computability of the strong graph product `strongProd`. -/
@[fun_prop]
theorem computableInPolyTime_strongProd :
    ComputableInPolyTime (fun p : Graph × Graph => strongProd p.1 p.2)
      (encPair encGraph encGraph) encGraph := by
  let encGH := encPair encGraph encGraph
  let enc1 := encPair encGH encNat
  let enc2 := encPair enc1 encNat
  let enc3 := encPair enc2 encNat
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
    ComputableInPolyTime.of_finite _
  have hvs : ComputableInPolyTime
      (fun p : Graph × Graph =>
        p.1.vertices.flatMap fun u => p.2.vertices.map fun v => Nat.pair u v)
      encGH (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun p : (Graph × Graph) × ℕ => p.1.2.vertices.map fun v => Nat.pair p.2 v)
        enc1 (encList encNat) := by
      have hp := id' (encIn := enc1)
      exact ComputableInPolyTime.mapWith
        (binary_pair' (fst encNat encNat) (snd encNat encNat))
        hp.snd' (encGraph_vertices_polyTime hp.fst'.snd')
    have hp := id' (encIn := encGH)
    exact ComputableInPolyTime.flatMapWith hmap hp (encGraph_vertices_polyTime hp.fst')
  have hv2_flt : ComputableInPolyTime
      (fun p : (((Graph × Graph) × ℕ) × ℕ) × ℕ =>
        p.1.1.1.2.vertices.filter fun v₂ =>
          !(decide (p.1.1.2 = p.2) && decide (p.1.2 = v₂)) &&
            (decide (p.1.2 = v₂) || Graph.adjBool p.1.1.1.2 p.1.2 v₂))
      enc3 (encList encNat) := by
    have htest : ComputableInPolyTime
        (fun q : ((((Graph × Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          !(decide (q.1.1.1.2 = q.1.2) && decide (q.1.1.2 = q.2)) &&
            (decide (q.1.1.2 = q.2) || Graph.adjBool q.1.1.1.1.2 q.1.1.2 q.2))
        (encPair enc3 encNat) encBool := by
      have hq := id' (encIn := encPair enc3 encNat)
      have heq1 := decide_eq' hq.fst'.fst'.fst'.snd' hq.fst'.snd'
      have heq2 := decide_eq' hq.fst'.fst'.snd' hq.snd'
      have hadj := Graph.computableInPolyTime_adjBool_comp
        hq.fst'.fst'.fst'.fst'.snd' hq.fst'.fst'.snd' hq.snd'
      exact bool_and' (hnot.comp (bool_and' heq1 heq2)) (bool_or' heq2 hadj)
    have hp := id' (encIn := enc3)
    exact ComputableInPolyTime.filterWith htest hp
      (encGraph_vertices_polyTime hp.fst'.fst'.fst'.snd')
  have hstep3 : ComputableInPolyTime
      (fun p : (((Graph × Graph) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.2.vertices.filter fun v₂ =>
          !(decide (p.1.1.2 = p.2) && decide (p.1.2 = v₂)) &&
            (decide (p.1.2 = v₂) || Graph.adjBool p.1.1.1.2 p.1.2 v₂)).map fun v₂ =>
          (Nat.pair p.1.1.2 p.1.2, Nat.pair p.2 v₂))
      enc3 (encList (encPair encNat encNat)) := by
    have hpair : ComputableInPolyTime
        (fun q : ((((Graph × Graph) × ℕ) × ℕ) × ℕ) × ℕ =>
          (Nat.pair q.1.1.1.2 q.1.1.2, Nat.pair q.1.2 q.2))
        (encPair enc3 encNat) (encPair encNat encNat) := by
      have hq := id' (encIn := encPair enc3 encNat)
      exact (binary_pair' hq.fst'.fst'.fst'.snd' hq.fst'.fst'.snd').prod
        (binary_pair' hq.fst'.snd' hq.snd')
    exact ComputableInPolyTime.mapWith hpair (id' (encIn := enc3)) hv2_flt
  have hv1_flt : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ℕ =>
        p.1.1.1.vertices.filter fun v₁ =>
          decide (p.1.2 = v₁) || Graph.adjBool p.1.1.1 p.1.2 v₁)
      enc2 (encList encNat) := by
    have htest : ComputableInPolyTime
        (fun q : (((Graph × Graph) × ℕ) × ℕ) × ℕ =>
          decide (q.1.1.2 = q.2) || Graph.adjBool q.1.1.1.1 q.1.1.2 q.2)
        (encPair enc2 encNat) encBool := by
      have hq := id' (encIn := encPair enc2 encNat)
      exact bool_or' (decide_eq' hq.fst'.fst'.snd' hq.snd')
        (Graph.computableInPolyTime_adjBool_comp hq.fst'.fst'.fst'.fst' hq.fst'.fst'.snd' hq.snd')
    have hp := id' (encIn := enc2)
    exact ComputableInPolyTime.filterWith htest hp (encGraph_vertices_polyTime hp.fst'.fst'.fst')
  have hstep2 : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ℕ =>
        (p.1.1.1.vertices.filter fun v₁ =>
          decide (p.1.2 = v₁) || Graph.adjBool p.1.1.1 p.1.2 v₁).flatMap fun v₁ =>
          (p.1.1.2.vertices.filter fun v₂ =>
            !(decide (p.1.2 = v₁) && decide (p.2 = v₂)) &&
              (decide (p.2 = v₂) || Graph.adjBool p.1.1.2 p.2 v₂)).map fun v₂ =>
            (Nat.pair p.1.2 p.2, Nat.pair v₁ v₂))
      enc2 (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWith hstep3 (id' (encIn := enc2)) hv1_flt
  have hstep1 : ComputableInPolyTime
      (fun p : (Graph × Graph) × ℕ =>
        p.1.2.vertices.flatMap fun u₂ =>
          (p.1.1.vertices.filter fun v₁ =>
            decide (p.2 = v₁) || Graph.adjBool p.1.1 p.2 v₁).flatMap fun v₁ =>
            (p.1.2.vertices.filter fun v₂ =>
              !(decide (p.2 = v₁) && decide (u₂ = v₂)) &&
                (decide (u₂ = v₂) || Graph.adjBool p.1.2 u₂ v₂)).map fun v₂ =>
              (Nat.pair p.2 u₂, Nat.pair v₁ v₂))
      enc1 (encList (encPair encNat encNat)) := by
    have hp := id' (encIn := enc1)
    exact ComputableInPolyTime.flatMapWith hstep2 hp (encGraph_vertices_polyTime hp.fst'.snd')
  have hes : ComputableInPolyTime
      (fun p : Graph × Graph => (strongProd p.1 p.2).edges)
      encGH (encList (encPair encNat encNat)) := by
    have hp := id' (encIn := encGH)
    exact ComputableInPolyTime.flatMapWith hstep1 hp (encGraph_vertices_polyTime hp.fst')
  exact encGraph_mk_polyTime hvs hes

/-- The `k`-th strong graph power `G^{⊠ k}` (`k ≥ 1`), with `strongPow G 0` equal to the single
isolated vertex graph `K₁`. -/
@[expose] def strongPow (G : Graph) : ℕ → Graph
  | 0 => ⟨[0], []⟩
  | k + 1 => strongProd G (strongPow G k)

/-- Exact vertex count of `strongPow G k`: `|V(G^{⊠ k})| = |V(G)| ^ k`. -/
theorem card_vertices_strongPow (G : Graph) (k : ℕ) :
    (strongPow G k).vertices.toFinset.card = G.vertices.toFinset.card ^ k := by
  induction k with
  | zero => simp [strongPow]
  | succ k ih =>
    rw [strongPow, card_vertices_strongProd, ih, pow_succ']

/-- Exact clique number of `strongPow G k`: `ω(G^{⊠ k}) = ω(G) ^ k`. -/
theorem cliqueNum_strongPow (G : Graph) (k : ℕ) :
    (strongPow G k).cliqueNum = G.cliqueNum ^ k := by
  induction k with
  | zero =>
    have h1 : (strongPow G 0).cliqueNum = 1 := by
      apply le_antisymm
      · have hle := Graph.le_card_of_mem_Clique (G := strongPow G 0)
          (k := (strongPow G 0).cliqueNum) (Graph.le_cliqueNum_iff.mp le_rfl)
        simpa [strongPow] using hle
      · rw [Graph.le_cliqueNum_iff, mem_Clique_iff_mk]
        exact ⟨{0}, fun v hv => by simp [strongPow, mem_singleton.mp hv],
          SimpleGraph.isNClique_singleton.mpr rfl⟩
    rw [h1, pow_zero]
  | succ k ih =>
    rw [strongPow, cliqueNum_strongProd, ih, pow_succ']

/-- For any fixed exponent `k : ℕ`, `fun G => strongPow G k` is polynomial-time computable. -/
theorem computableInPolyTime_strongPow (k : ℕ) :
    ComputableInPolyTime (fun G : Graph => strongPow G k) encGraph encGraph := by
  induction k with
  | zero =>
    exact ComputableInPolyTime.const (⟨[0], []⟩ : Graph)
  | succ k ih =>
    exact computableInPolyTime_strongProd.comp
      ((ComputableInPolyTime.id' (encIn := encGraph)).prod ih)

/-- **Clique-density amplification via strong graph powers**: for `0 ≤ s < c` and `k ≥ 1`,
`strongPow · k` reduces `GapCliqueDensity c s` to `GapCliqueDensity (c ^ k) (s ^ k)` in
polynomial time. -/
theorem polyTimeReducible_GapCliqueDensity_pow {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s < c)
    {k : ℕ} (hk : 1 ≤ k) :
    PromiseProblem.PolyTimeReducible encGraph encGraph
      (GapCliqueDensity c s) (GapCliqueDensity (c ^ k) (s ^ k)) := by
  have hc0 : 0 ≤ c := hs0.trans hsc.le
  refine ⟨fun G => strongPow G k, computableInPolyTime_strongPow k, fun G hG => ?_,
    fun G hG => ?_⟩
  · rw [mem_yes_GapCliqueDensity] at hG ⊢
    rw [card_vertices_strongPow, cliqueNum_strongPow, Nat.cast_pow, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc0 (Nat.cast_nonneg _)) hG k
  · rw [GapCliqueDensity, PromiseProblem.mem_no_gapMax] at hG ⊢
    have hpow_lt : s ^ k < c ^ k := pow_lt_pow_left₀ hsc hs0 (by omega)
    rw [card_vertices_strongPow, cliqueNum_strongPow, Nat.cast_pow, Nat.cast_pow]
    have hGcard_pos : 0 < G.vertices.toFinset.card := by
      by_contra h0
      have h0' : G.vertices.toFinset.card = 0 := Nat.eq_zero_of_not_pos h0
      simp only [h0', Nat.cast_zero, mul_zero, lt_self_iff_false] at hG
      exact hG.2
    refine ⟨?_, ?_⟩
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hG.1 k
    · exact mul_lt_mul_of_pos_right hpow_lt (pow_pos (Nat.cast_pos.mpr hGcard_pos) k)

/-- **Amplified NP-hardness of Max-Clique density from the 2-free-bit Long Code 3-LIN PCP**:
for every `δ, ε > 0` with `1 / 2 + ε < 1 - δ` and every `k ≥ 1`, distinguishing graphs of clique
density at least `((1 - δ) / 4) ^ k` from those of clique density at most `((1 / 2 + ε) / 4) ^ k`
(an arbitrarily large constant gap `((1 - δ) / (1 / 2 + ε)) ^ k`) is NP-hard. -/
theorem GapCliqueDensity_npHard_pow {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : 1 / 2 + ε < 1 - δ) {k : ℕ} (hk : 1 ≤ k) :
    PromiseProblem.NPHard encGraph
      (GapCliqueDensity (((1 - δ) / 4) ^ k) (((1 / 2 + ε) / 4) ^ k)) :=
  (GapCliqueDensity_npHard_of_threeLin hδ hε h).trans
    (polyTimeReducible_GapCliqueDensity_pow (by positivity) (by linarith) hk)

end ThreeLinClique

/-! ### : Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Folding the all-`false` constant table on `Fin 3` around coordinate `0` yields `longCode 0`. -/
theorem foldTable_const_false_fin3 :
    foldTable (0 : Fin 3) (fun _ => false) = longCode (0 : Fin 3) := by
  funext f
  simp only [foldTable, longCode_apply]
  cases f 0 <;> rfl

/-- On `Fin 3` at noise rate `1 / 4`, the Long Code `longCode 0` is folded and achieves exact
acceptance probability `3 / 4`, whereas the 3-bit odd parity `parityOn univ` is folded and
achieves strictly lower acceptance probability `9 / 16`, while the unfolded constant `false`
cheats with probability `1`. -/
theorem fin3_dictator_separation_witness :
    IsOdd (longCode (0 : Fin 3)) ∧
    linearProb id (1 / 4 : ℝ) (longCode (0 : Fin 3)) (longCode (0 : Fin 3)) = 3 / 4 ∧
    IsOdd (parityOn (univ : Finset (Fin 3))) ∧
    linearProb id (1 / 4 : ℝ) (parityOn (univ : Finset (Fin 3)))
      (parityOn (univ : Finset (Fin 3))) = 9 / 16 ∧
    ¬ IsOdd (fun _ : Fin 3 → Bool => false) ∧
    linearProb id (1 / 4 : ℝ) (fun _ : Fin 3 → Bool => false)
      (fun _ : Fin 3 → Bool => false) = 1 := by
  refine ⟨isOdd_longCode (0 : Fin 3), ?_, ?_, ?_, ?_, ?_⟩
  · have h := linearProb_longCode id (1 / 4 : ℝ) (0 : Fin 3)
    dsimp only [id_eq] at h
    linarith
  · intro f
    have hadd : parityOn (univ : Finset (Fin 3)) (f + fun _ => true) =
        (parityOn univ f ^^ parityOn univ (fun _ => true)) := parityOn_add univ f _
    have hconst : parityOn (univ : Finset (Fin 3)) (fun _ => true) = true := by decide
    rw [hadd, hconst, Bool.xor_true]
  · rw [linearProb_id_parityOn, card_univ, Fintype.card_fin]
    norm_num
  · intro h
    have h0 := h (fun _ => false)
    simp at h0
  · have hconst : (fun _ : Fin 3 → Bool => false) = parityOn (∅ : Finset (Fin 3)) :=
      funext fun _ => rfl
    rw [hconst, linearProb_id_parityOn]
    norm_num

/-- On the complete graph `K_4`, the graph Long Code dictatorship test uses `4` free bits across
`6` parity checks (strictly sub-unit amortized ratio `4 / 6 = 2 / 3 < 1`) and accepts every Long
Code codeword at noise rate `1 / 4` with probability `(3 / 4) ^ 6`. -/
theorem completeGraph_K4_witness :
    #(completeGraphEdges 4) = 6 ∧
    (4 : ℝ) / (#(completeGraphEdges 4) : ℝ) < 1 ∧
    graphLinearTestProb (completeGraphEdges 4) (1 / 4 : ℝ) (longCode (0 : Fin 2)) =
      (3 / 4 : ℝ) ^ 6 := by
  have hcard : #(completeGraphEdges 4) = 6 := by
    rw [card_completeGraphEdges]
  refine ⟨hcard, ?_, ?_⟩
  · rw [hcard]; norm_num
  · rw [graphLinearTestProb_longCode, hcard]; norm_num

/-- Concrete 3-query, 2-free-bit PCP verifier checking a single parity equation on three distinct
proof locations `{0, 1, 2}` with zero coins (`1` random string). -/
@[expose] def singleParityVerifier : PCPVerifier Bool where
  coins _ := 0
  queries _ := [0, 1, 2]
  verdict
  | ((b, _), ans) => decide ((ans.getD 0 false ^^ ans.getD 1 false ^^ ans.getD 2 false) = b)

/-- `singleParityVerifier` makes `3` queries yet has free-bit complexity `2`, so its FGLSS graph
has at most `4 = 2 ^ 2` vertices (strictly below the naive query bound `8 = 2 ^ 3`). -/
theorem singleParityVerifier_hasFreeBits_two :
    HasFreeBits singleParityVerifier 2 ∧
    ∀ b : Bool, (Nat.card {v : singleParityVerifier.View b //
      singleParityVerifier.IsFGLSSVertex b v} : ℝ) ≤ 4 := by
  have hfb : HasFreeBits singleParityVerifier 2 := by
    refine hasFreeBits_of_acceptingAnswersCard_le fun b ρ _ => ?_
    have hcard : acceptingAnswersCard singleParityVerifier b ρ = 2 ^ 2 := by
      have hset : (univ.filter fun ans : Fin 3 → Bool =>
            singleParityVerifier.verdict ((b, ρ), List.ofFn ans) = true) =
          univ.filter fun ans : Fin 3 → Bool => (ans 0 ^^ ans 1 ^^ ans 2) = b := by
        ext ans
        simp only [mem_filter, mem_univ, true_and, singleParityVerifier, decide_eq_true_eq,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        rfl
      change #(univ.filter fun ans : Fin 3 → Bool =>
          singleParityVerifier.verdict ((b, ρ), List.ofFn ans) = true) = 2 ^ 2
      rw [hset]
      exact card_accepting_threeParity b
    rw [hcard]
    norm_num
  refine ⟨hfb, fun b => ?_⟩
  have h := card_fglssGraph_le_of_hasFreeBits hfb b
  have h0 : (2 : ℝ) ^ ((singleParityVerifier.coins b : ℝ) + 2) = 4 := by
    simp only [singleParityVerifier, Nat.cast_zero, zero_add]
    norm_num
  exact h.trans_eq h0

/-- Concrete non-vacuity of `threeLinCliqueGraph`: a single satisfiable 3-LIN equation produces a
`4`-vertex graph of clique number `1` (density `1 / 4`), while two contradictory equations on the
same three variables produce an `8`-vertex graph of clique number `1` (density `1 / 8`). -/
theorem threeLinCliqueGraph_concrete_witnesses :
    let Fsat : CSP Bool ℕ := [⟨false, [0, 1, 2]⟩]
    let Funsat : CSP Bool ℕ := [⟨false, [0, 1, 2]⟩, ⟨true, [0, 1, 2]⟩]
    (threeLinCliqueGraph Fsat).vertices.toFinset.card = 4 ∧
    (threeLinCliqueGraph Fsat).cliqueNum = 1 ∧
    (threeLinCliqueGraph Funsat).vertices.toFinset.card = 8 ∧
    (threeLinCliqueGraph Funsat).cliqueNum = 1 := by
  intro Fsat Funsat
  have hFsat_sc : ∀ e ∈ Fsat, e.scope.length = 3 ∧ e.scope.Nodup := fun e he => by
    rw [List.mem_singleton.mp he]; exact ⟨rfl, by decide⟩
  have hFunsat_sc : ∀ e ∈ Funsat, e.scope.length = 3 ∧ e.scope.Nodup := fun e he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨rfl, by decide⟩
    · rw [List.mem_singleton.mp he']; exact ⟨rfl, by decide⟩
  have hsat_u : Fsat.unsatVal CSP.paritySem = 0 :=
    (CSP.unsatVal_eq_zero_iff CSP.paritySem Fsat).mpr ⟨fun _ => false, by decide⟩
  have hunsat_u : Funsat.unsatVal CSP.paritySem = 1 / 2 := by
    apply le_antisymm
    · have h := CSP.unsatVal_le CSP.paritySem Funsat (fun _ => false)
      simpa [Funsat, Constraint.eval, CSP.paritySem] using h
    · rw [CSP.le_unsatVal_iff]
      intro σ
      have hcnt : Funsat.countP (fun c => !Constraint.eval CSP.paritySem σ c) = 1 := by
        simp only [Funsat, List.countP_cons, List.countP_nil, Constraint.eval, List.map_cons,
          List.map_nil, CSP.paritySem_three]
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide
      rw [hcnt]
      norm_num [Funsat]
  have hclq_sat : ((threeLinCliqueGraph Fsat).cliqueNum : ℝ) = 1 := by
    rw [cliqueNum_threeLinCliqueGraph hFsat_sc, hsat_u]
    norm_num [Fsat]
  have hclq_unsat : ((threeLinCliqueGraph Funsat).cliqueNum : ℝ) = 1 := by
    rw [cliqueNum_threeLinCliqueGraph hFunsat_sc, hunsat_u]
    norm_num [Funsat]
  exact ⟨card_vertices_threeLinCliqueGraph Fsat, by exact_mod_cast hclq_sat,
    card_vertices_threeLinCliqueGraph Funsat, by exact_mod_cast hclq_unsat⟩

end ConcreteWitnesses

end Cslib.PCP.LongCodeFreeBit
