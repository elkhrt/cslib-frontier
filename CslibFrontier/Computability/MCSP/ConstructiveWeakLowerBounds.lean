/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Logics.Propositional.CNF.Restrict
public import CslibFrontier.Probability.BitString.AffineHash
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Complexity.Classes.BPP.WorstCaseHardness
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Reduction
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.MCSP.Shannon
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Weak Circuit Lower Bounds, Refuters, and Meta-Complexity Consequences

This module formalizes the mathematical theory of constructive separations (via refuter algorithms
producing explicit counterexample inputs witnessing algorithmic failure), weak non-uniform circuit
and algorithmic lower bounds with constructive refuters, and meta-complexity connections linking
constructive lower bounds to range avoidance, the Minimum Circuit Size Problem (`MCSP`), natural
proofs, and derandomization (`P = BPP`).

## Overview

1. **Refuters, constructive separations, finite patching, and list-refuters.**
   A deterministic refuter `R : List Bool → List Bool` for a language `L` against an algorithm `A`
   outputs on each unary input `1 ^ n` a length-`n` binary string witnessing disagreement between
   `A` and `L` for infinitely many `n` (`IsRefuter`). A class `D` of refuters witnesses a
   constructive separation of `L` from a complexity class `C` (`HasConstructiveSeparation`) when
   every `A ∈ C` has a refuter `R ∈ D`. We prove soundness (`notMem_of_hasConstructiveSeparation`),
   closure of `P` under finite lookup-table patching (`closedUnderFinitePatching_P`), finite
   pigeonhole conversion from constant-size list-refuters to single-output refuters
   (`exists_isRefuter_branchRefuter`), and the easy-instance simulation barrier
   (`no_isRefuter_of_eventually_easy`, `P_ne_NP_of_constructive_weak_lower_bound`).

2. **Circuit complexity of refuter outputs and the `P = NP` collapse.**
   Viewing the `2 ^ m`-bit output `R (1 ^ (2 ^ m))` as the truth table of its bit-index Boolean
   function `refuterIndexFunc R m`, hardwiring an `r`-bit length prefix into a circuit for the
   combined `(r + m)`-bit index function bounds the circuit complexity of `R`'s outputs
   (`complexity_refuterIndexFunc_le_of_slice`). Every refuter in `PPolyIndexedRefuters` outputs
   strings of polylogarithmic circuit size (`exists_polylog_MCSP_of_mem_PPolyIndexedRefuters`).
   Under `P = NP`, every refuter in `NPIndexedRefuters` lies in `PPolyIndexedRefuters`
   (`NPIndexedRefuters_subset_PPolyIndexedRefuters_of_P_eq_NP`). Both classes are inhabited by
   `constZeroRefuter`, and sharpness at size zero is witnessed by `parity 2` (`xor4Refuter`).

3. **Binary-tree one-sided streaming `search-MCSP` and streaming lower-bound breakthroughs.**
   Using a dyadic carry-chain state (`CarryChain m`) and exhaustive interval verification
   (`verifyMergedCircuit`), `runStreamingSearchMCSP` solves `search-MCSP` with unconditional
   one-sided soundness (`runStreamingSearchMCSP_sound`) and exact completeness relative to any
   correct circuit-merge oracle (`runStreamingSearchMCSP_complete`), using `m * 2 ^ m` verification
   evaluations versus `2 ^ (m - 1) * (2 ^ m + 1)` for naive linear re-verification
   (`dyadicVerifyWork_eq_and_lt_linearVerifyWork`). Combining this with `Succinct-DISJ` shows that
   `PPolyIndexedRefuters` cannot separate any language from `SuccinctStreamingSolverClass`
   (`not_hasConstructiveSeparation_succinctStreaming`), that lifting a refuter class into
   `PPolyIndexedRefuters` under `Σ₂ ⊆ P/poly` yields `Σ₂ ⊄ P/poly`, and that an
   `NPIndexedRefuters`-constructive separation for `DISJ` against super-polylog streaming solvers
   unconditionally implies `P ≠ NP` (`P_ne_NP_of_streaming_disj_constructive_separation`).

4. **Occam PAC-query learning for `PromiseMAJORITY` and adversarial decision-tree lower bounds.**
   `PromiseMAJORITY` is realized by `strictMajority N` in quadratic De Morgan circuit size
   (`promiseMaj_realized_by_strictMajority`). Using the circuit counting bound
   `computableFunctionsLogBound`, we prove the finite-class Occam PAC union bound on bad `q`-query
   samples (`card_badQuerySamples_le`), two-stage empirical majority soundness
   (`pac_empirical_promiseMaj_correct`), and that an `NPIndexedRefuters`-constructive query
   separation implies `P ≠ NP` (`P_ne_NP_of_promiseMaj_pacQuery_constructive_separation`). As an
   unconditional converse, every `Cslib.DecisionTree` of depth `q` with `2 * q + 2 * g < N` fails to
   distinguish some `PromiseMajYes` and `PromiseMajNo` inputs (`decisionTree_fails_promiseMaj`).

5. **One-tape nondeterministic simulations and subexponential circuit lower bounds.**
   Circuit-guessing verifiers for palindromes (`nondetOneTapePalAccepts`) and dual-circuit `CNF`
   satisfiability (`dualCircuitCnfSatAccepts`) are sound and complete on low-complexity inputs and
   witnesses; refuters against them force bit-index languages outside `SubexpSIZE`
   (`pal_refuter_implies_notMem_subexpSIZE`, `dualCircuitCnfSat_refuter_implies_notMem_subexpSIZE`),
   with `parity 2` witnessing sharpness on palindromes (`pal_xor4_sharpness_witness`).

6. **Range avoidance, `MCSP`, pseudorandom generators, natural proofs, and derandomization.**
   For any stretching map or circuit `G : BitString n → BitString m` (`n < m`), pigeonhole counting
   yields at least `2 ^ m - 2 ^ n` avoiding strings (`card_avoidsRange_ge`,
   `exists_avoidsRange_of_lt`). Avoiding any generator covering small-circuit truth tables produces
   explicit hard functions outside `MCSP`, and conversely any refuter for `MCSP` against the
   universal language `⊤` avoids every low-complexity truth-table generator
   (`complexity_gt_of_avoids_surjective_smallCircuits`,
   `refuter_mcsp_against_top_avoids_lowComplexity_generators`). We formalize clearing-denominators
   PRG fooling (`FoolsWithTol`), XOR-translation invariance of `AltFormula`
   (`prg_translate_fools_altFormula`), PRG separation of `MCSP` (`exists_disagree_mcsp_of_fools`),
   `P ≠ NP` from constructive `MCSP` refuters (`P_ne_NP_of_mcsp_refuter_against_top`), conditional
   `AltFormula` refuters from `Σ₂` circuit hardness
   (`exists_mcsp_altFormula_refuter_of_sigmaP_two_hard`), unconditional sparse win-win `MCSP`
   refuters with a concrete `m = 2, f = 0` dual-branch witness (`exists_mcsp_refuter_via_sparsity`,
   `mcsp_sparsity_win_win_witness_m2_f0`), oblivious list-refuters for `parity`
   (`parity_oblivious_list_refuter`), non-largeness of small-circuit functions
   (`not_isLarge_computableFunctions`), and complete derandomization `P = BPP` from `E`-computable
   exponential `MCSP` refuters or truth-table range avoidance solvers
   (`P_eq_BPP_of_exponential_MCSP_refuter`, `P_eq_BPP_of_rangeAvoidance_solver`).

7. **Pseudo-deterministic list-refuters, `⊕SAT` / `#SAT`, and non-constructivity.**
   Pseudo-deterministic randomized list-refuters collapse to a single branch
   (`exists_branch_of_pseudodet_list_refuter`), with a sharp two-slot `1/2`-barrier counterexample
   (`swapCoinListRefuter_half_barrier`). On `Cslib.Logic.PL.CNF`, cofactor restriction yields exact
   `⊕SAT` self-reducibility (`cnf_parity_cofactor_split`), `3`-query parity violation extraction,
   Valiant–Vazirani odd-parity isolation (`vv_affineHash_isolates_odd_parity`), the win-win refuter
   (`parityP_vv_win_win_refuter`), and `#SAT` `3`-query compression
   (`pp_additivity_violation_three_queries`). Finally, time-bounded Kolmogorov complexity
   (`concreteKt`) yields `> 1 / 2` incompressibility density
   (`card_concreteKt_incompressible_gt_half`) yet blocks uniform refuters against `∅`
   (`no_constructive_separation_RKt_from_P`), one-sided truth-table revealing languages block
   randomized refuters against `⊤` (`no_bpp_refuter_against_top_of_truthTableRevealing`), memoized
   recursion strictly beats unmemoized recursion (`memoizedSolveSatCalls_lt_unmemoized`), and
   non-constructive `NP \ P` languages cannot satisfy constructive paddable completeness
   characterizations (`not_npComplete_and_paddable_of_nonconstructive`).

## Main definitions

* `Cslib.MCSP.IsRefuter`, `Cslib.MCSP.HasConstructiveSeparation`,
  `Cslib.MCSP.ClosedUnderFinitePatching`, `Cslib.MCSP.ConstListRefuter`,
  `Cslib.MCSP.branchRefuter`: deterministic refuters, constructive separations, and list-refuters.
* `Cslib.MCSP.refuterIndexFunc`, `Cslib.MCSP.NPIndexedRefuters`,
  `Cslib.MCSP.PPolyIndexedRefuters`: uniform and nonuniform indexed refuter classes.
* `Cslib.MCSP.CarryChain`, `Cslib.MCSP.runStreamingSearchMCSP`, `Cslib.MCSP.succinctDisj`,
  `Cslib.MCSP.SuccinctStreamingSolverClass`, `Cslib.MCSP.SuperPolylogStreamingDISJClass`:
  binary-tree one-sided streaming `search-MCSP` and streaming classes.
* `Cslib.MCSP.PromiseMajYes`, `Cslib.MCSP.PromiseMajNo`, `Cslib.MCSP.SubQuadPACQueryClass`:
  `PromiseMAJORITY` and PAC-query solver class.
* `Cslib.MCSP.nondetOneTapePalAccepts`, `Cslib.MCSP.dualCircuitCnfSatAccepts`,
  `Cslib.MCSP.SubexpSIZE`: one-tape nondeterministic verifiers and subexponential circuit classes.
* `Cslib.MCSP.AvoidsRange`, `Cslib.MCSP.FoolsWithTol`, `Cslib.MCSP.altFormulaShift`,
  `Cslib.MCSP.maskedMCSP`: range avoidance, PRG fooling, and masked `MCSP`.
* `Cslib.MCSP.concreteKt`, `Cslib.MCSP.oneSidedTableExtractor`,
  `Cslib.MCSP.memoizedSolveSatCalls`, `Cslib.MCSP.unmemoizedSolveSatCalls`:
  time-bounded Kolmogorov complexity and non-constructivity objects.

## Main results

* `Cslib.MCSP.closedUnderFinitePatching_P`, `Cslib.MCSP.exists_isRefuter_branchRefuter`,
  `Cslib.MCSP.P_ne_NP_of_constructive_weak_lower_bound`.
* `Cslib.MCSP.exists_polylog_MCSP_of_mem_PPolyIndexedRefuters`,
  `Cslib.MCSP.NPIndexedRefuters_subset_PPolyIndexedRefuters_of_P_eq_NP`,
  `Cslib.MCSP.xor4Refuter_sharpness_witness`.
* `Cslib.MCSP.runStreamingSearchMCSP_sound`, `Cslib.MCSP.runStreamingSearchMCSP_complete`,
  `Cslib.MCSP.not_hasConstructiveSeparation_succinctStreaming`,
  `Cslib.MCSP.P_ne_NP_of_streaming_disj_constructive_separation`.
* `Cslib.MCSP.card_badQuerySamples_le`, `Cslib.MCSP.pac_empirical_promiseMaj_correct`,
  `Cslib.MCSP.P_ne_NP_of_promiseMaj_pacQuery_constructive_separation`,
  `Cslib.MCSP.decisionTree_fails_promiseMaj`.
* `Cslib.MCSP.pal_refuter_implies_notMem_subexpSIZE`,
  `Cslib.MCSP.dualCircuitCnfSat_refuter_implies_notMem_subexpSIZE`.
* `Cslib.MCSP.card_avoidsRange_ge`, `Cslib.MCSP.complexity_gt_of_avoids_surjective_smallCircuits`,
  `Cslib.MCSP.refuter_mcsp_against_top_avoids_lowComplexity_generators`,
  `Cslib.MCSP.prg_translate_fools_altFormula`, `Cslib.MCSP.exists_disagree_mcsp_of_fools`,
  `Cslib.MCSP.P_ne_NP_of_mcsp_refuter_against_top`,
  `Cslib.MCSP.exists_mcsp_altFormula_refuter_of_sigmaP_two_hard`,
  `Cslib.MCSP.exists_mcsp_refuter_via_sparsity`, `Cslib.MCSP.mcsp_sparsity_win_win_witness_m2_f0`,
  `Cslib.MCSP.parity_oblivious_list_refuter`, `Cslib.MCSP.not_isLarge_computableFunctions`,
  `Cslib.MCSP.P_eq_BPP_of_exponential_MCSP_refuter`,
  `Cslib.MCSP.P_eq_BPP_of_rangeAvoidance_solver`.
* `Cslib.MCSP.exists_branch_of_pseudodet_list_refuter`,
  `Cslib.MCSP.swapCoinListRefuter_half_barrier`, `Cslib.MCSP.cnf_parity_cofactor_split`,
  `Cslib.MCSP.vv_affineHash_isolates_odd_parity`, `Cslib.MCSP.parityP_vv_win_win_refuter`,
  `Cslib.MCSP.pp_additivity_violation_three_queries`,
  `Cslib.MCSP.card_concreteKt_incompressible_gt_half`,
  `Cslib.MCSP.no_constructive_separation_RKt_from_P`,
  `Cslib.MCSP.no_bpp_refuter_against_top_of_truthTableRevealing`,
  `Cslib.MCSP.memoizedSolveSatCalls_lt_unmemoized`.
-/

@[expose] public section

namespace Cslib.MCSP

open Filter Finset Circuits Circuits.Boolean Logic.PL Complexity
open Turing.MultiTapeTM (encBits)
open scoped BigOperators symmDiff

/-! ## : Refuters, Constructive Separations, Finite Patching, and List-Refuters -/

/-- Unary binary string `1 ^ n` of length `n`. -/
def unaryWord (n : ℕ) : List Bool :=
  List.replicate n true

@[simp]
theorem length_unaryWord (n : ℕ) : (unaryWord n).length = n :=
  List.length_replicate

/-- A deterministic refuter `R` for language `L` against candidate language `A` maps each unary
input `1 ^ n` to a string of length `n` and witnesses disagreement between `A` and `L` at
infinitely many input lengths. -/
def IsRefuter (R : List Bool → List Bool) (L A : Language Bool) : Prop :=
  (∀ n : ℕ, (R (unaryWord n)).length = n) ∧
  ∃ᶠ n in atTop, ¬(R (unaryWord n) ∈ A ↔ R (unaryWord n) ∈ L)

/-- A class `D` of refuters witnesses a constructive separation of `L` from a language class `C`
when every `A ∈ C` admits a refuter `R ∈ D` for `L` against `A`. -/
def HasConstructiveSeparation (D : Set (List Bool → List Bool))
    (L : Language Bool) (C : Set (Language Bool)) : Prop :=
  ∀ A ∈ C, ∃ R ∈ D, IsRefuter R L A

/-- Soundness of constructive separation: if `L` is constructively separated from `C`, then
`L ∉ C`. -/
theorem notMem_of_hasConstructiveSeparation {D : Set (List Bool → List Bool)}
    {L : Language Bool} {C : Set (Language Bool)}
    (hSep : HasConstructiveSeparation D L C) : L ∉ C := by
  intro hLC
  obtain ⟨R, -, -, hFreq⟩ := hSep L hLC
  obtain ⟨n, -, hNe⟩ := (Filter.frequently_atTop.mp hFreq) 0
  exact hNe Iff.rfl

/-- Any constructive separation of an `NP` language from `P` implies `P ≠ NP`. -/
theorem P_ne_NP_of_hasConstructiveSeparation {D : Set (List Bool → List Bool)}
    {L : Language Bool} (hLNP : (L : Set (List Bool)) ∈ Complexity.NP encBits)
    (hSep : HasConstructiveSeparation D L (Complexity.P encBits)) :
    Complexity.P encBits ≠ Complexity.NP encBits := by
  intro hEq
  have hNotP : (L : Set (List Bool)) ∉ Complexity.P encBits :=
    notMem_of_hasConstructiveSeparation hSep
  rw [hEq] at hNotP
  exact hNotP hLNP

/-- Finite-table override patching `L` onto `A` on all inputs strictly shorter than `N`. -/
def finitePatch (L A : Language Bool) (N : ℕ) : Language Bool :=
  {w | if w.length < N then w ∈ L else w ∈ A}

/-- A language class `C` is closed under finite lookup-table patching if hardcoding any language
on inputs shorter than `N` preserves membership in `C`. -/
def ClosedUnderFinitePatching (C : Set (Language Bool)) : Prop :=
  ∀ A ∈ C, ∀ (L : Language Bool) (N : ℕ), finitePatch L A N ∈ C

/-- The set of all binary words of length strictly less than `N` is finite. -/
private theorem finite_words_length_lt (N : ℕ) :
    {w : List Bool | w.length < N}.Finite := by
  have hSub : {w : List Bool | w.length < N} ⊆
      ⋃ k < N, ((BitString.enumList k).toFinset : Set (List Bool)) := by
    intro w hw
    exact Set.mem_iUnion₂.mpr ⟨w.length, hw, by simp⟩
  exact ((Set.finite_lt_nat N).biUnion fun k _ =>
    Finset.finite_toSet (BitString.enumList k).toFinset).subset hSub

/-- `P` is closed under finite lookup-table patching: `finitePatch L A N` differs from `A` on a
finite set of short words, and finite languages lie in `P`. -/
theorem closedUnderFinitePatching_P : ClosedUnderFinitePatching (Complexity.P encBits) := by
  intro A hA L N
  let diffSet : Set (List Bool) := (A : Set (List Bool)) ∆ (finitePatch L A N : Set (List Bool))
  have hDiffSub : diffSet ⊆ {w : List Bool | w.length < N} := by
    intro w hw
    by_contra hGe
    have hGe' : ¬w.length < N := hGe
    rcases hw with ⟨hwA, hwNotP⟩ | ⟨hwP, hwNotA⟩
    · apply hwNotP
      change if w.length < N then w ∈ L else w ∈ A
      simp only [hGe', ↓reduceIte]
      exact hwA
    · change if w.length < N then w ∈ L else w ∈ A at hwP
      simp only [hGe', ↓reduceIte] at hwP
      exact hwNotA hwP
  have hDiffFin : diffSet.Finite := (finite_words_length_lt N).subset hDiffSub
  have hDiffP : diffSet ∈ Complexity.P encBits := hDiffFin.mem_P
  have hEq : (finitePatch L A N : Set (List Bool)) = (A : Set (List Bool)) ∆ diffSet :=
    (symmDiff_symmDiff_cancel_left (A : Set (List Bool))
      (finitePatch L A N : Set (List Bool))).symm
  rw [hEq]
  exact Complexity.symmDiff_mem_P hA hDiffP

/-- If `C` is closed under finite lookup-table patching and `L ∉ C`, then every `A ∈ C` disagrees
with `L` at infinitely many input lengths. -/
theorem frequently_exists_disagree_of_notMem {C : Set (Language Bool)} {L : Language Bool}
    (hPatch : ClosedUnderFinitePatching C) (hNotC : L ∉ C) :
    ∀ A ∈ C, ∃ᶠ n in atTop, ∃ w : List Bool, w.length = n ∧ ¬(w ∈ A ↔ w ∈ L) := by
  intro A hAC
  by_contra hNotFreq
  rw [Filter.not_frequently, Filter.eventually_atTop] at hNotFreq
  obtain ⟨N, hN⟩ := hNotFreq
  have hEq : L = finitePatch L A N := by
    ext w
    change w ∈ L ↔ if w.length < N then w ∈ L else w ∈ A
    split_ifs with hlt
    · rfl
    · have hNoEx := hN w.length (by omega)
      push Not at hNoEx
      exact (hNoEx w rfl).symm
  rw [hEq] at hNotC
  exact hNotC (hPatch A hAC L N)

/-- Finite pigeonhole principle for `Filter.Frequently` over `Fin c`: if a finite union of `c`
predicates holds infinitely often, at least one branch holds infinitely often. -/
theorem frequently_fin_exists {c : ℕ} {P : ℕ → Fin c → Prop}
    (h : ∃ᶠ n in atTop, ∃ i : Fin c, P n i) :
    ∃ i : Fin c, ∃ᶠ n in atTop, P n i := by
  induction c with
  | zero =>
    obtain ⟨_, _, i, _⟩ := (Filter.frequently_atTop.mp h) 0
    exact Fin.elim0 i
  | succ c ih =>
    classical
    by_cases h0 : ∃ᶠ n in atTop, P n 0
    · exact ⟨0, h0⟩
    · rw [Filter.not_frequently, Filter.eventually_atTop] at h0
      obtain ⟨N₀, hN₀⟩ := h0
      have hRest : ∃ᶠ n in atTop, ∃ j : Fin c, P n j.succ := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨n, hnMax, i, hPni⟩ := (Filter.frequently_atTop.mp h) (max N N₀)
        refine ⟨n, le_of_max_le_left hnMax, ?_⟩
        cases i using Fin.cases with
        | zero => exact absurd hPni (hN₀ n (le_of_max_le_right hnMax))
        | succ j => exact ⟨j, hPni⟩
      obtain ⟨j, hj⟩ := ih hRest
      exact ⟨j.succ, hj⟩

/-- A constant-size deterministic list-refuter producing `c` candidate strings at each input size
`n`, where branch `i` has strictly increasing length `lenFun i n ≥ n` and infinitely often at
least one candidate separates `A` from `L`. -/
structure ConstListRefuter (c : ℕ) (L A : Language Bool) where
  /-- Candidate strings produced at index `n` for each branch `i : Fin c`. -/
  candidates : ℕ → Fin c → List Bool
  /-- Output length schedule for each branch. -/
  lenFun : Fin c → ℕ → ℕ
  /-- Each branch's output length is strictly increasing. -/
  len_strictMono : ∀ i : Fin c, StrictMono (lenFun i)
  /-- Each branch's output length is at least `n`. -/
  len_ge : ∀ (i : Fin c) (n : ℕ), n ≤ lenFun i n
  /-- Each candidate has its declared scheduled length. -/
  candidate_length : ∀ (n : ℕ) (i : Fin c), (candidates n i).length = lenFun i n
  /-- Infinitely often, at least one candidate separates `A` from `L`. -/
  refutes_frequently :
    ∃ᶠ n in atTop, ∃ i : Fin c, ¬(candidates n i ∈ A ↔ candidates n i ∈ L)

/-- Single-output refuter extracted from branch `i` of a `ConstListRefuter`, padding lengths
outside the range of `lenFun i` with `unaryWord`. -/
noncomputable def branchRefuter {c : ℕ} {L A : Language Bool}
    (LR : ConstListRefuter c L A) (i : Fin c) (inp : List Bool) : List Bool :=
  open scoped Classical in
  let m := inp.length
  if h : ∃ n : ℕ, LR.lenFun i n = m then
    LR.candidates (Classical.choose h) i
  else
    unaryWord m

theorem branchRefuter_at_lenFun {c : ℕ} {L A : Language Bool}
    (LR : ConstListRefuter c L A) (i : Fin c) (n : ℕ) :
    branchRefuter LR i (unaryWord (LR.lenFun i n)) = LR.candidates n i := by
  classical
  unfold branchRefuter
  simp only [length_unaryWord]
  have hEx : ∃ n' : ℕ, LR.lenFun i n' = LR.lenFun i n := ⟨n, rfl⟩
  simp only [hEx, ↓reduceDIte]
  have hEq : Classical.choose hEx = n :=
    (LR.len_strictMono i).injective (Classical.choose_spec hEx)
  rw [hEq]

theorem branchRefuter_length {c : ℕ} {L A : Language Bool}
    (LR : ConstListRefuter c L A) (i : Fin c) (m : ℕ) :
    (branchRefuter LR i (unaryWord m)).length = m := by
  classical
  unfold branchRefuter
  simp only [length_unaryWord]
  split_ifs with h
  · rw [LR.candidate_length, Classical.choose_spec h]
  · exact length_unaryWord m

/-- Every constant-size list-refuter yields at least one branch forming a single-output refuter. -/
theorem exists_isRefuter_branchRefuter {c : ℕ} {L A : Language Bool}
    (LR : ConstListRefuter c L A) :
    ∃ i : Fin c, IsRefuter (branchRefuter LR i) L A := by
  obtain ⟨i, hiFreq⟩ := frequently_fin_exists LR.refutes_frequently
  refine ⟨i, branchRefuter_length LR i, ?_⟩
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨n, hnM, hNe⟩ := (Filter.frequently_atTop.mp hiFreq) M
  refine ⟨LR.lenFun i n, le_trans hnM (LR.len_ge i n), ?_⟩
  simpa [branchRefuter_at_lenFun LR i n] using hNe

/-- Easy-instance simulation barrier: if every length-preserving refuter in `RefuterClass`
eventually lands in a structured subset `EasyInputs` on which `A_sim` agrees with `L`, then no
`R ∈ RefuterClass` refutes `A_sim` on `L`. -/
theorem no_isRefuter_of_eventually_easy
    {RefuterClass : Set (List Bool → List Bool)}
    {EasyInputs : Set (List Bool)} {L A_sim : Language Bool}
    (hRefutersEasy : ∀ R ∈ RefuterClass,
      (∀ n : ℕ, (R (unaryWord n)).length = n) →
      ∀ᶠ n in atTop, R (unaryWord n) ∈ EasyInputs)
    (hSimCorrect : ∀ w ∈ EasyInputs, w ∈ A_sim ↔ w ∈ L) :
    ¬∃ R ∈ RefuterClass, IsRefuter R L A_sim := by
  rintro ⟨R, hRMem, hLen, hFreq⟩
  obtain ⟨N₀, hEasy⟩ := Filter.eventually_atTop.mp (hRefutersEasy R hRMem hLen)
  obtain ⟨n, hnGe, hNe⟩ := (Filter.frequently_atTop.mp hFreq) N₀
  exact hNe (hSimCorrect (R (unaryWord n)) (hEasy n hnGe))

/-- Constructive weak lower-bound amplification to `P ≠ NP`: if `P = NP` yields an algorithm
`A_sim ∈ WeakModel` matching `L` on an easy set that eventually captures all outputs of
`RefuterClass`, then a `RefuterClass`-constructive separation of `L` from `WeakModel` implies
`P ≠ NP`. -/
theorem P_ne_NP_of_constructive_weak_lower_bound
    {RefuterClass : Set (List Bool → List Bool)}
    {WeakModel : Set (Language Bool)} {L : Language Bool}
    (hCollapseSim : Complexity.P encBits = Complexity.NP encBits →
      ∃ (EasyInputs : Set (List Bool)) (A_sim : Language Bool),
        A_sim ∈ WeakModel ∧
        (∀ R ∈ RefuterClass, (∀ n : ℕ, (R (unaryWord n)).length = n) →
          ∀ᶠ n in atTop, R (unaryWord n) ∈ EasyInputs) ∧
        (∀ w ∈ EasyInputs, w ∈ A_sim ↔ w ∈ L))
    (hConstructive : HasConstructiveSeparation RefuterClass L WeakModel) :
    Complexity.P encBits ≠ Complexity.NP encBits := by
  intro hPeqNP
  obtain ⟨EasyInputs, A_sim, hAMem, hEasy, hSim⟩ := hCollapseSim hPeqNP
  obtain ⟨R, hRMem, hRef⟩ := hConstructive A_sim hAMem
  exact no_isRefuter_of_eventually_easy hEasy hSim ⟨R, hRMem, hRef⟩

/-! ## : Low Circuit Complexity of Refuter Outputs and `P = NP` Collapse -/

/-- Every polynomially bounded function `f : ℕ → ℕ` is dominated by `n ^ D` on all `n ≥ 2` for an
explicit exponent `D`. -/
theorem exists_pow_bound_of_polynomiallyBounded {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ D : ℕ, ∀ n : ℕ, 2 ≤ n → f n ≤ n ^ D := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨c + d + d, fun n hn => ?_⟩
  have hc2 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have h2n : 2 ^ c ≤ n ^ c := Nat.pow_le_pow_left hn c
  have hn1 : n + 1 ≤ n * n := by nlinarith
  have hpow : (n + 1) ^ d ≤ n ^ (d + d) := by
    calc (n + 1) ^ d ≤ (n * n) ^ d := Nat.pow_le_pow_left hn1 d
      _ = n ^ d * n ^ d := Nat.mul_pow n n d
      _ = n ^ (d + d) := (pow_add n d d).symm
  calc f n ≤ c * (n + 1) ^ d := hcd n
    _ ≤ n ^ c * n ^ (d + d) := Nat.mul_le_mul (hc2.trans h2n) hpow
    _ = n ^ (c + d + d) := by rw [← pow_add]; ring_nf

/-- Bit-index Boolean function of a refuter `R` at truth-table length `2 ^ m`, viewing
`R (1 ^ (2 ^ m))` as an `m`-variable Boolean function via `MCSP.truthTable`. -/
def refuterIndexFunc (R : List Bool → List Bool) (m : ℕ) : BooleanFunction m :=
  (MCSP.truthTable m).symm (BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))))

@[simp]
theorem truthTable_refuterIndexFunc (R : List Bool → List Bool) (m : ℕ) :
    MCSP.truthTable m (refuterIndexFunc R m) =
      BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))) :=
  (MCSP.truthTable m).apply_symm_apply _

/-- Hardwiring an `r`-bit prefix `encN` into a circuit computing an `(r + m)`-variable function
`F_R` that agrees with `refuterIndexFunc R m` bounds the circuit complexity of `R`'s `2 ^ m`-bit
output by `complexity F_R + 2`. -/
theorem complexity_refuterIndexFunc_le_of_slice {r m s : ℕ}
    (R : List Bool → List Bool) (encN : BitString r) (F_R : BooleanFunction (r + m))
    (hSlice : ∀ z : BitString m, F_R (Fin.append encN z) = refuterIndexFunc R m z)
    (hSize : complexity interpretation (single F_R) ≤ s) :
    complexity interpretation (single (refuterIndexFunc R m)) ≤ s + 2 ∧
    (⟨m, BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))), s + 2⟩ : MCSP.Instance) ∈ MCSP := by
  have hEq : refuterIndexFunc R m = fun z => F_R (substitute (prependInputs encN) z) := by
    funext z
    rw [substitute_prependInputs, hSlice z]
  have hComp : complexity interpretation (single (refuterIndexFunc R m)) ≤ s + 2 := by
    rw [hEq]
    exact (complexity_substitute_le (prependInputs encN) F_R).trans (Nat.add_le_add_right hSize 2)
  refine ⟨hComp, ?_⟩
  rw [MCSP.mem_iff]
  simpa [MCSP.Instance.function, refuterIndexFunc] using hComp

/-- Uniform refuters whose bit-index language lies in `Complexity.NP encBits` with `O(m)`-bit
length prefixes. -/
def NPIndexedRefuters : Set (List Bool → List Bool) :=
  {R | (∀ n : ℕ, (R (unaryWord n)).length = n) ∧
       ∃ (L_idx : Language Bool) (c : ℕ) (encN : ∀ m : ℕ, BitString (c * (m + 1))),
         (L_idx : Set (List Bool)) ∈ Complexity.NP encBits ∧
         ∀ (m : ℕ) (z : BitString m),
           L_idx.slice (c * (m + 1) + m) (Fin.append (encN m) z) = refuterIndexFunc R m z}

/-- Nonuniform refuters whose bit-index language lies in `Circuits.Boolean.PPoly` with `O(m)`-bit
length prefixes. -/
def PPolyIndexedRefuters : Set (List Bool → List Bool) :=
  {R | (∀ n : ℕ, (R (unaryWord n)).length = n) ∧
       ∃ (L_idx : Language Bool) (c : ℕ) (encN : ∀ m : ℕ, BitString (c * (m + 1))),
         L_idx ∈ PPoly ∧
         ∀ (m : ℕ) (z : BitString m),
           L_idx.slice (c * (m + 1) + m) (Fin.append (encN m) z) = refuterIndexFunc R m z}

/-- Concrete all-zero refuter `1 ^ n ↦ 0 ^ n`. -/
def constZeroRefuter (inp : List Bool) : List Bool :=
  List.replicate inp.length false

/-- Non-vacuity witness: `constZeroRefuter` inhabits both `NPIndexedRefuters` and
`PPolyIndexedRefuters`. -/
theorem constZeroRefuter_mem_refuterClasses :
    constZeroRefuter ∈ NPIndexedRefuters ∧ constZeroRefuter ∈ PPolyIndexedRefuters := by
  let empEnc : ∀ m : ℕ, BitString (0 * (m + 1)) := fun _ _ => false
  have hLen : ∀ n : ℕ, (constZeroRefuter (unaryWord n)).length = n := by
    intro n; simp [constZeroRefuter]
  have hIdx : ∀ (m : ℕ) (z : BitString m),
      (0 : Language Bool).slice (0 * (m + 1) + m) (Fin.append (empEnc m) z) =
        refuterIndexFunc constZeroRefuter m z := by
    intro m z
    rw [Language.slice_zero]
    simp only [refuterIndexFunc, MCSP.truthTable_symm_apply, BitString.ofList, constZeroRefuter,
      length_unaryWord]
    have hlt : (BitString.equivFin m z : ℕ) < 2 ^ m := (BitString.equivFin m z).isLt
    simp [List.getD_eq_getElem?_getD, hlt]
  refine ⟨⟨hLen, (0 : Language Bool), 0, empEnc,
      Complexity.P_subset_NP Complexity.empty_mem_P, hIdx⟩,
    ⟨hLen, (0 : Language Bool), 0, empEnc, PPoly.zero_mem, hIdx⟩⟩

/-- Every refuter in `PPolyIndexedRefuters` produces `2 ^ m`-bit truth tables of polylogarithmic
circuit complexity `≤ (m + 2) ^ D` for a fixed exponent `D`. -/
theorem exists_polylog_MCSP_of_mem_PPolyIndexedRefuters {R : List Bool → List Bool}
    (hR : R ∈ PPolyIndexedRefuters) :
    ∃ D : ℕ, ∀ m : ℕ,
      complexity interpretation (single (refuterIndexFunc R m)) ≤ (m + 2) ^ D ∧
      (⟨m, BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))), (m + 2) ^ D⟩ : MCSP.Instance) ∈
        MCSP := by
  rcases hR with ⟨-, L_idx, c, encN, hLPoly, hIdx⟩
  obtain ⟨cL, dL, hLBound⟩ := polynomiallyBounded_iff_le.mp hLPoly
  let g : ℕ → ℕ := fun t => cL * ((c + 1) * t + 1) ^ dL + 2
  have hgPoly : PolynomiallyBounded g := by unfold g; fun_prop
  obtain ⟨D, hD⟩ := exists_pow_bound_of_polynomiallyBounded hgPoly
  refine ⟨D, fun m => ?_⟩
  have hArg : c * (m + 1) + m ≤ (c + 1) * (m + 2) := by ring_nf; omega
  have hSliceLe :
      complexity interpretation (single (L_idx.slice (c * (m + 1) + m))) + 2 ≤ (m + 2) ^ D := by
    calc complexity interpretation (single (L_idx.slice (c * (m + 1) + m))) + 2
        ≤ cL * (c * (m + 1) + m + 1) ^ dL + 2 := Nat.add_le_add_right (hLBound _) 2
      _ ≤ g (m + 2) := by
        dsimp only [g]
        gcongr
      _ ≤ (m + 2) ^ D := hD (m + 2) (by omega)
  have hStep := complexity_refuterIndexFunc_le_of_slice R (encN m)
    (L_idx.slice (c * (m + 1) + m)) (hIdx m) le_rfl
  refine ⟨hStep.1.trans hSliceLe, MCSP.mem_of_le hStep.2 hSliceLe⟩

/-- Under `P = NP`, every `NPIndexedRefuters` member lies in `PPolyIndexedRefuters` and therefore
outputs `2 ^ m`-bit truth tables of polylogarithmic circuit complexity. -/
theorem NPIndexedRefuters_subset_PPolyIndexedRefuters_of_P_eq_NP
    (hPeqNP : Complexity.P encBits = Complexity.NP encBits)
    {R : List Bool → List Bool} (hR : R ∈ NPIndexedRefuters) :
    R ∈ PPolyIndexedRefuters ∧
    ∃ D : ℕ, ∀ m : ℕ,
      complexity interpretation (single (refuterIndexFunc R m)) ≤ (m + 2) ^ D ∧
      (⟨m, BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))), (m + 2) ^ D⟩ : MCSP.Instance) ∈
        MCSP := by
  rcases hR with ⟨hLen, L_idx, c, encN, hLNP, hIdx⟩
  have hLP : (L_idx : Set (List Bool)) ∈ Complexity.P encBits := hPeqNP.symm ▸ hLNP
  have hLPoly : L_idx ∈ PPoly := mem_PPolyOn_encBits_iff.mp (P_subset_PPolyOn hLP)
  have hIn : R ∈ PPolyIndexedRefuters := ⟨hLen, L_idx, c, encN, hLPoly, hIdx⟩
  exact ⟨hIn, exists_polylog_MCSP_of_mem_PPolyIndexedRefuters hIn⟩

/-- Sharpness witness: `parity 2` is not a coordinate projection, so its De Morgan circuit
complexity is at least `1`. -/
theorem one_le_complexity_parity_two :
    1 ≤ complexity interpretation (single (parity 2)) := by
  apply one_le_complexity_single
  intro i hEq
  fin_cases i
  · have h := congrFun hEq (fun j : Fin 2 => decide (j.val = 1))
    revert h; decide
  · have h := congrFun hEq (fun j : Fin 2 => decide (j.val = 0))
    revert h; decide

/-- Concrete nonuniform refuter printing the 4-bit truth table of `parity 2` on `1 ^ 4`. -/
def xor4Refuter (inp : List Bool) : List Bool :=
  if inp.length = 4 then List.ofFn (MCSP.truthTable 2 (parity 2)) else inp

/-- Sharpness of `complexity_refuterIndexFunc_le_of_slice`: `xor4Refuter` outputs a length-4
no-instance of `MCSP` at threshold `0`. -/
theorem xor4Refuter_sharpness_witness :
    (⟨2, BitString.ofList (2 ^ 2) (xor4Refuter (unaryWord (2 ^ 2))), 0⟩ : MCSP.Instance) ∉ MCSP ∧
    1 ≤ complexity interpretation (single (refuterIndexFunc xor4Refuter 2)) := by
  have hOut : BitString.ofList (2 ^ 2) (xor4Refuter (unaryWord (2 ^ 2))) =
      MCSP.truthTable 2 (parity 2) := by
    simp only [xor4Refuter, length_unaryWord, show (2 ^ 2 : ℕ) = 4 by rfl, ↓reduceIte]
    exact BitString.ofList_ofFn (MCSP.truthTable 2 (parity 2))
  have hFunc : refuterIndexFunc xor4Refuter 2 = parity 2 := by
    unfold refuterIndexFunc
    rw [hOut, Equiv.symm_apply_apply]
  refine ⟨?_, by rw [hFunc]; exact one_le_complexity_parity_two⟩
  rw [hOut, MCSP.mk_truthTable_mem_iff]
  have h1 := one_le_complexity_parity_two
  omega

/-! ## : Binary-Tree One-Sided Streaming `search-MCSP` and Streaming Breakthroughs -/

/-- Dyadic carry-chain state holding at most one De Morgan circuit per binary counter slot. -/
abbrev CarryChain (m : ℕ) : Type :=
  List (Option (Circuit signature m 1))

/-- Binary counter value `∑ a_k * 2 ^ k` represented by a carry chain. -/
def carryChainCount {m : ℕ} : CarryChain m → ℕ
  | [] => 0
  | none :: rest => 2 * carryChainCount rest
  | some _ :: rest => 1 + 2 * carryChainCount rest

theorem carryChainCount_replicate_none (m k : ℕ) :
    carryChainCount (List.replicate k (none : Option (Circuit signature m 1))) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, carryChainCount, ih]

theorem carryChainCount_lt_two_pow {m : ℕ} :
    ∀ bs : CarryChain m, carryChainCount bs < 2 ^ bs.length
  | [] => by simp [carryChainCount]
  | none :: rest => by
    have ih := carryChainCount_lt_two_pow rest
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by ring
    simp only [List.length_cons, carryChainCount, hpow]
    omega
  | some _ :: rest => by
    have ih := carryChainCount_lt_two_pow rest
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by ring
    simp only [List.length_cons, carryChainCount, hpow]
    omega

/-- Pointwise agreement of a De Morgan circuit `C` with a truth table `x : BitString (2 ^ m)` on
all indices in the half-open interval `[lo, hi)`. -/
def AgreesOnInterval {m : ℕ} (C : Circuit signature m 1) (x : BitString (2 ^ m))
    (lo hi : ℕ) : Prop :=
  ∀ z : Fin (2 ^ m), lo ≤ z.val → z.val < hi →
    C.eval interpretation ((BitString.equivFin m).symm z) 0 = x z

/-- Executable interval and size verification run after every `Circuit-Min-Merge` call. -/
def verifyMergedCircuit {m : ℕ} (s : ℕ) (x : BitString (2 ^ m))
    (lo hi : ℕ) (D : Circuit signature m 1) : Bool :=
  decide (D.size ≤ s) &&
    (List.finRange (2 ^ m)).all fun z =>
      if lo ≤ z.val ∧ z.val < hi then
        decide (D.eval interpretation ((BitString.equivFin m).symm z) 0 = x z)
      else true

theorem verifyMergedCircuit_eq_true_iff {m s : ℕ} {x : BitString (2 ^ m)}
    {lo hi : ℕ} {D : Circuit signature m 1} :
    verifyMergedCircuit s x lo hi D = true ↔ D.size ≤ s ∧ AgreesOnInterval D x lo hi := by
  unfold verifyMergedCircuit AgreesOnInterval
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hsz, hall⟩
    refine ⟨hsz, fun z hlo hhi => ?_⟩
    have hz := hall z (List.mem_finRange z)
    simp only [hlo, hhi, and_self, ↓reduceIte, decide_eq_true_eq] at hz
    exact hz
  · rintro ⟨hsz, hagr⟩
    refine ⟨hsz, fun z _ => ?_⟩
    split_ifs with h
    · exact decide_eq_true (hagr z h.1 h.2)
    · rfl

/-- Scale-`B` dyadic interval invariant for `CarryChain m`. -/
def ValidCarryAtScale {m : ℕ} (x : BitString (2 ^ m)) (s B : ℕ) : CarryChain m → Prop
  | [] => 0 ≤ B
  | none :: rest => ValidCarryAtScale x s (2 * B) rest
  | some C :: rest =>
    C.size ≤ s ∧
    AgreesOnInterval C x ((2 * B) * carryChainCount rest) ((2 * B) * carryChainCount rest + B) ∧
    ValidCarryAtScale x s (2 * B) rest

theorem validCarryAtScale_replicate_none {m : ℕ} (x : BitString (2 ^ m)) (s : ℕ) :
    ∀ (k B : ℕ), ValidCarryAtScale x s B (List.replicate k (none : Option (Circuit signature m 1)))
  | 0, B => Nat.zero_le B
  | k + 1, B => validCarryAtScale_replicate_none x s k (2 * B)

/-- Candidate `Circuit-Min-Merge` oracle merging two circuits covering adjacent dyadic intervals. -/
abbrev CircuitMinMergeOracle (m : ℕ) : Type :=
  Circuit signature m 1 → Circuit signature m 1 → ℕ → ℕ → ℕ → Option (Circuit signature m 1)

/-- Recursive binary-counter carry insertion with mandatory `verifyMergedCircuit` checks. -/
def carryInsertVerified {m : ℕ} (mergeOra : CircuitMinMergeOracle m)
    (s : ℕ) (x : BitString (2 ^ m)) :
    ℕ → CarryChain m → Circuit signature m 1 → Option (CarryChain m)
  | _, [], _ => none
  | _, none :: rest, D => some (some D :: rest)
  | B, some C :: rest, D =>
    let α := (2 * B) * carryChainCount rest
    let β := α + B
    let γ := α + 2 * B
    match mergeOra C D α β γ with
    | none => none
    | some D' =>
      if verifyMergedCircuit s x α γ D' then
        Option.map (fun rest' => none :: rest')
          (carryInsertVerified mergeOra s x (2 * B) rest D')
      else
        none

theorem carryInsertVerified_sound {m : ℕ} (mergeOra : CircuitMinMergeOracle m)
    (s : ℕ) (x : BitString (2 ^ m)) :
    ∀ (bs : CarryChain m) (B : ℕ) (D : Circuit signature m 1) (bs' : CarryChain m),
      ValidCarryAtScale x s B bs →
      D.size ≤ s →
      AgreesOnInterval D x (B * carryChainCount bs) (B * carryChainCount bs + B) →
      carryInsertVerified mergeOra s x B bs D = some bs' →
      bs'.length = bs.length ∧
      carryChainCount bs' = carryChainCount bs + 1 ∧
      ValidCarryAtScale x s B bs'
  | [], _, _, _, _, _, _, hEq => by simp [carryInsertVerified] at hEq
  | none :: rest, B, D, bs', hVal, hDsz, hDagr, hEq => by
    simp only [carryInsertVerified, Option.some.injEq] at hEq
    subst hEq
    have hmul : (2 * B) * carryChainCount rest = B * (2 * carryChainCount rest) := by ring
    refine ⟨rfl, ?_, hDsz, ?_, hVal⟩
    · simp only [carryChainCount]; omega
    · rw [hmul]; exact hDagr
  | some C :: rest, B, D, bs', hVal, _, _, hEq => by
    rcases hVal with ⟨_, _, hValRest⟩
    dsimp only [carryInsertVerified] at hEq
    cases hOra : mergeOra C D ((2 * B) * carryChainCount rest)
        ((2 * B) * carryChainCount rest + B) ((2 * B) * carryChainCount rest + 2 * B) with
    | none => rw [hOra] at hEq; simp at hEq
    | some D' =>
      rw [hOra] at hEq
      dsimp only at hEq
      split_ifs at hEq with hVer
      rw [Option.map_eq_some_iff] at hEq
      rcases hEq with ⟨rest', hRec, rfl⟩
      rcases verifyMergedCircuit_eq_true_iff.mp hVer with ⟨hD'sz, hD'agr⟩
      have ih := carryInsertVerified_sound mergeOra s x rest (2 * B) D' rest'
        hValRest hD'sz hD'agr hRec
      rcases ih with ⟨hLen, hCnt, hVal'⟩
      refine ⟨by simp [hLen], ?_, hVal'⟩
      simp only [carryChainCount, hCnt]
      ring

/-- Stream the first `p` bits of `x : BitString (2 ^ m)` through the binary-tree carry chain. -/
def streamPrefixMCSP {m : ℕ} (mergeOra : CircuitMinMergeOracle m)
    (s : ℕ) (x : BitString (2 ^ m)) : ℕ → Option (CarryChain m)
  | 0 => some (List.replicate (m + 1) none)
  | p + 1 =>
    match streamPrefixMCSP mergeOra s x p with
    | none => none
    | some bs =>
      if hp : p < 2 ^ m then
        carryInsertVerified mergeOra s x 1 bs ((Formula.const (x ⟨p, hp⟩)).toCircuit)
      else
        none

theorem streamPrefixMCSP_sound {m : ℕ} (mergeOra : CircuitMinMergeOracle m)
    (s : ℕ) (hs : 1 ≤ s) (x : BitString (2 ^ m)) :
    ∀ (p : ℕ) (bs : CarryChain m),
      streamPrefixMCSP mergeOra s x p = some bs →
      bs.length = m + 1 ∧ carryChainCount bs = p ∧ ValidCarryAtScale x s 1 bs
  | 0, bs, hEq => by
    simp only [streamPrefixMCSP, Option.some.injEq] at hEq
    subst hEq
    exact ⟨List.length_replicate, carryChainCount_replicate_none m (m + 1),
      validCarryAtScale_replicate_none x s (m + 1) 1⟩
  | p + 1, bs', hEq => by
    dsimp only [streamPrefixMCSP] at hEq
    cases hPrev : streamPrefixMCSP mergeOra s x p with
    | none => rw [hPrev] at hEq; simp at hEq
    | some bs =>
      rw [hPrev] at hEq
      dsimp only at hEq
      split_ifs at hEq with hp
      rcases streamPrefixMCSP_sound mergeOra s hs x p bs hPrev with ⟨hLen, hCnt, hVal⟩
      have hDsz : ((Formula.const (x ⟨p, hp⟩) : Formula signature m).toCircuit).size ≤ s := by
        simpa [Formula.const, Formula.size] using hs
      have hDagr : AgreesOnInterval
          ((Formula.const (x ⟨p, hp⟩) : Formula signature m).toCircuit) x
          (1 * carryChainCount bs) (1 * carryChainCount bs + 1) := by
        intro z hlo hhi
        rw [hCnt] at hlo hhi
        have hz : z = ⟨p, hp⟩ := Fin.ext (show z.val = p by omega)
        subst hz
        simp [Formula.eval_toCircuit]
      rcases carryInsertVerified_sound mergeOra s x bs 1 _ bs' hVal hDsz hDagr hEq
        with ⟨hLen', hCnt', hVal'⟩
      exact ⟨hLen'.trans hLen, by omega, hVal'⟩

/-- Extract the top-level bucket after all `2 ^ m` bits have been streamed. -/
def extractTopBucket {m : ℕ} (bs : CarryChain m) : Option (Circuit signature m 1) :=
  bs.getLast?.join

/-- Binary-tree one-sided-error streaming `search-MCSP` algorithm on `2 ^ m`-bit truth tables. -/
def runStreamingSearchMCSP {m : ℕ} (mergeOra : CircuitMinMergeOracle m)
    (s : ℕ) (x : BitString (2 ^ m)) : Option (Circuit signature m 1) :=
  (streamPrefixMCSP mergeOra s x (2 ^ m)).bind extractTopBucket

theorem extractTopBucket_of_full_count {m : ℕ} {x : BitString (2 ^ m)} {s : ℕ} :
    ∀ (k B : ℕ) (bs : CarryChain m),
      bs.length = k + 1 →
      carryChainCount bs = 2 ^ k →
      ValidCarryAtScale x s B bs →
      ∃ C : Circuit signature m 1,
        extractTopBucket bs = some C ∧
        C.size ≤ s ∧
        AgreesOnInterval C x 0 (B * 2 ^ k)
  | 0, B, bs, hLen, hCnt, hVal => by
    cases bs with
    | nil => simp at hLen
    | cons o rest =>
      have hNil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hLen)
      subst hNil
      cases o with
      | none => simp [carryChainCount] at hCnt
      | some C =>
        rcases hVal with ⟨hCs, hAgr, -⟩
        refine ⟨C, rfl, hCs, ?_⟩
        simpa [carryChainCount] using hAgr
  | k + 1, B, bs, hLen, hCnt, hVal => by
    cases bs with
    | nil => simp at hLen
    | cons o rest =>
      have hRestLen : rest.length = k + 1 := by simpa using hLen
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      cases o with
      | some C =>
        simp only [carryChainCount, hPow] at hCnt
        omega
      | none =>
        simp only [carryChainCount, hPow] at hCnt
        have hRestCnt : carryChainCount rest = 2 ^ k := by omega
        have hRestNe : rest ≠ [] := by
          intro hNil; rw [hNil] at hRestLen; simp at hRestLen
        rcases extractTopBucket_of_full_count k (2 * B) rest hRestLen hRestCnt hVal
          with ⟨C, hLast, hCs, hAgr⟩
        refine ⟨C, ?_, hCs, ?_⟩
        · unfold extractTopBucket at hLast ⊢
          rw [List.getLast?_cons_of_ne_nil hRestNe]
          exact hLast
        · have hMul : (2 * B) * 2 ^ k = B * 2 ^ (k + 1) := by ring
          rwa [hMul] at hAgr

/-- Unconditional one-sided soundness of binary-tree streaming `search-MCSP`: for EVERY merge
oracle (even adversarial), any returned circuit has size `≤ s` and computes the exact truth table
`x`; hence no-instances of `MCSP` always produce `none`. -/
theorem runStreamingSearchMCSP_sound {m s : ℕ} (hs : 1 ≤ s)
    (mergeOra : CircuitMinMergeOracle m) (x : BitString (2 ^ m)) :
    (∀ C : Circuit signature m 1, runStreamingSearchMCSP mergeOra s x = some C →
      C.size ≤ s ∧ MCSP.truthTable m (fun z => C.eval interpretation z 0) = x) ∧
    ((⟨m, x, s⟩ : MCSP.Instance) ∉ MCSP → runStreamingSearchMCSP mergeOra s x = none) := by
  have hSound : ∀ C : Circuit signature m 1, runStreamingSearchMCSP mergeOra s x = some C →
      C.size ≤ s ∧ MCSP.truthTable m (fun z => C.eval interpretation z 0) = x := by
    intro C hRun
    unfold runStreamingSearchMCSP at hRun
    rw [Option.bind_eq_some_iff] at hRun
    rcases hRun with ⟨bs, hStream, hExt⟩
    rcases streamPrefixMCSP_sound mergeOra s hs x (2 ^ m) bs hStream with ⟨hLen, hCnt, hVal⟩
    rcases extractTopBucket_of_full_count m 1 bs hLen hCnt hVal with ⟨C₀, hExt₀, hCs, hAgr⟩
    rw [hExt₀, Option.some.injEq] at hExt
    subst hExt
    refine ⟨hCs, ?_⟩
    funext idx
    exact hAgr idx (Nat.zero_le _) (by rw [one_mul]; exact idx.isLt)
  refine ⟨hSound, fun hNo => ?_⟩
  cases hOut : runStreamingSearchMCSP mergeOra s x with
  | none => rfl
  | some C =>
    rcases hSound C hOut with ⟨hCs, hTT⟩
    exfalso
    apply hNo
    rw [MCSP.mem_iff_exists_circuit]
    refine ⟨C, Circuit.computes_single_iff.mpr fun z => ?_, hCs⟩
    have := congrFun hTT (BitString.equivFin m z)
    simpa [MCSP.Instance.function] using this

/-- Correctness specification of a `Circuit-Min-Merge` oracle for a target truth table `x` at
circuit-size threshold `s`. -/
def IsCorrectMinMergeFor {m : ℕ} (mergeOra : CircuitMinMergeOracle m)
    (s : ℕ) (x : BitString (2 ^ m)) : Prop :=
  ∀ (C₁ C₂ : Circuit signature m 1) (α β γ : ℕ),
    α < β → β ≤ γ → γ ≤ 2 ^ m →
    C₁.size ≤ s → C₂.size ≤ s →
    AgreesOnInterval C₁ x α β → AgreesOnInterval C₂ x β γ →
    ∃ D' : Circuit signature m 1,
      mergeOra C₁ C₂ α β γ = some D' ∧ D'.size ≤ s ∧ AgreesOnInterval D' x α γ

/-- Ideal merge oracle returning a size-`≤ s` circuit computing `x` whenever `⟨m, x, s⟩ ∈ MCSP`. -/
noncomputable def idealMinMergeOracle {m : ℕ} (s : ℕ) (x : BitString (2 ^ m)) :
    CircuitMinMergeOracle m :=
  open scoped Classical in
  fun _ _ _ _ _ =>
    if h : ∃ C : Circuit signature m 1,
        C.Computes interpretation (single ((MCSP.truthTable m).symm x)) ∧ C.size ≤ s then
      some (Classical.choose h)
    else
      none

theorem idealMinMergeOracle_isCorrect {m s : ℕ} {x : BitString (2 ^ m)}
    (hYes : (⟨m, x, s⟩ : MCSP.Instance) ∈ MCSP) :
    IsCorrectMinMergeFor (idealMinMergeOracle s x) s x := by
  classical
  have hEx : ∃ C : Circuit signature m 1,
      C.Computes interpretation (single ((MCSP.truthTable m).symm x)) ∧ C.size ≤ s :=
    MCSP.mem_iff_exists_circuit.mp hYes
  intro C₁ C₂ α β γ _ _ _ _ _ _ _
  refine ⟨Classical.choose hEx, ?_, (Classical.choose_spec hEx).2, ?_⟩
  · simp [idealMinMergeOracle, hEx]
  · intro z _ _
    have hComp := Circuit.computes_single_iff.mp (Classical.choose_spec hEx).1
      ((BitString.equivFin m).symm z)
    simpa using hComp

private theorem carryInsertVerified_complete_of_scale_cap {m : ℕ}
    (mergeOra : CircuitMinMergeOracle m) (s : ℕ) (x : BitString (2 ^ m))
    (hOra : IsCorrectMinMergeFor mergeOra s x) :
    ∀ (bs : CarryChain m) (B : ℕ) (D : Circuit signature m 1),
      0 < B →
      2 * 2 ^ m ≤ B * 2 ^ bs.length →
      B * (carryChainCount bs + 1) ≤ 2 ^ m →
      ValidCarryAtScale x s B bs →
      D.size ≤ s →
      AgreesOnInterval D x (B * carryChainCount bs) (B * carryChainCount bs + B) →
      ∃ bs' : CarryChain m, carryInsertVerified mergeOra s x B bs D = some bs'
  | [], B, _, _, hScale, hBound, _, _, _ => by
    have hPos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp only [List.length_nil, pow_zero, mul_one, carryChainCount, Nat.zero_add] at hScale hBound
    omega
  | none :: rest, _, D, _, _, _, _, _, _ =>
    ⟨some D :: rest, rfl⟩
  | some C :: rest, B, D, hB, hScale, hBound, hVal, hDsz, hDagr => by
    rcases hVal with ⟨hCsz, hCagr, hValRest⟩
    let α := (2 * B) * carryChainCount rest
    let β := α + B
    let γ := α + 2 * B
    have hScaleRest : 2 * 2 ^ m ≤ (2 * B) * 2 ^ rest.length := by
      have hpow : B * 2 ^ (rest.length + 1) = (2 * B) * 2 ^ rest.length := by ring
      simpa [List.length_cons, hpow] using hScale
    have hDagr' : AgreesOnInterval D x β γ := by
      have h1 : B * carryChainCount (some C :: rest) = β := by
        dsimp only [β, α, carryChainCount]; ring
      have h2 : B * carryChainCount (some C :: rest) + B = γ := by
        dsimp only [γ, α, carryChainCount]; ring
      rwa [← h1, ← h2]
    have hγLe : γ ≤ 2 ^ m := by
      have hEq2 : B * (carryChainCount (some C :: rest) + 1) = γ := by
        dsimp only [γ, α, carryChainCount]; ring
      rwa [← hEq2]
    rcases hOra C D α β γ (by omega) (by omega) hγLe hCsz hDsz hCagr hDagr'
      with ⟨D', hMergeEq, hD'sz, hD'agr⟩
    have hVer : verifyMergedCircuit s x α γ D' = true :=
      verifyMergedCircuit_eq_true_iff.mpr ⟨hD'sz, hD'agr⟩
    have hBoundRest : (2 * B) * (carryChainCount rest + 1) ≤ 2 ^ m := by
      have hEq3 : (2 * B) * (carryChainCount rest + 1) = γ := by dsimp only [γ, α]; ring
      rwa [hEq3]
    rcases carryInsertVerified_complete_of_scale_cap mergeOra s x hOra rest (2 * B) D'
        (by omega) hScaleRest hBoundRest hValRest hD'sz hD'agr
      with ⟨rest', hRec⟩
    refine ⟨none :: rest', ?_⟩
    unfold carryInsertVerified
    change (match mergeOra C D α β γ with
      | none => none
      | some D'' =>
        if verifyMergedCircuit s x α γ D'' then
          Option.map (fun r => none :: r) (carryInsertVerified mergeOra s x (2 * B) rest D'')
        else none) = some (none :: rest')
    rw [hMergeEq]
    dsimp only
    split_ifs
    rw [hRec]
    rfl

/-- Exact completeness of binary-tree streaming `search-MCSP`: whenever `mergeOra` is correct for
`x` at size budget `s ≥ 1`, `runStreamingSearchMCSP` returns a size-`≤ s` circuit computing `x`. -/
theorem runStreamingSearchMCSP_complete {m s : ℕ} (hs : 1 ≤ s)
    (mergeOra : CircuitMinMergeOracle m) (x : BitString (2 ^ m))
    (hOra : IsCorrectMinMergeFor mergeOra s x) :
    ∃ C : Circuit signature m 1,
      runStreamingSearchMCSP mergeOra s x = some C ∧
      C.size ≤ s ∧
      MCSP.truthTable m (fun z => C.eval interpretation z 0) = x := by
  have hStep : ∀ p : ℕ, p ≤ 2 ^ m →
      ∃ bs : CarryChain m, streamPrefixMCSP mergeOra s x p = some bs := by
    intro p
    induction p with
    | zero => intro _; exact ⟨List.replicate (m + 1) none, rfl⟩
    | succ p ih =>
      intro hpLe
      have hpLt : p < 2 ^ m := by omega
      rcases ih (by omega) with ⟨bs, hPrev⟩
      rcases streamPrefixMCSP_sound mergeOra s hs x p bs hPrev with ⟨hLen, hCnt, hVal⟩
      have hScale : 2 * 2 ^ m ≤ 1 * 2 ^ bs.length := by
        rw [hLen]
        have hpow : 1 * 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hDsz : ((Formula.const (x ⟨p, hpLt⟩) : Formula signature m).toCircuit).size ≤ s := by
        simpa [Formula.const, Formula.size] using hs
      have hDagr : AgreesOnInterval
          ((Formula.const (x ⟨p, hpLt⟩) : Formula signature m).toCircuit) x
          (1 * carryChainCount bs) (1 * carryChainCount bs + 1) := by
        intro z hlo hhi
        rw [hCnt] at hlo hhi
        have hz : z = ⟨p, hpLt⟩ := Fin.ext (show z.val = p by omega)
        subst hz
        simp [Formula.eval_toCircuit]
      rcases carryInsertVerified_complete_of_scale_cap mergeOra s x hOra bs 1 _
          (by omega) hScale (by omega) hVal hDsz hDagr with ⟨bs', hIns⟩
      refine ⟨bs', ?_⟩
      simp [streamPrefixMCSP, hPrev, hpLt, hIns]
  rcases hStep (2 ^ m) le_rfl with ⟨bs, hStream⟩
  rcases streamPrefixMCSP_sound mergeOra s hs x (2 ^ m) bs hStream with ⟨hLen, hCnt, hVal⟩
  rcases extractTopBucket_of_full_count m 1 bs hLen hCnt hVal with ⟨C, hExt, -, -⟩
  have hRun : runStreamingSearchMCSP mergeOra s x = some C := by
    unfold runStreamingSearchMCSP
    rw [hStream]
    exact hExt
  rcases (runStreamingSearchMCSP_sound hs mergeOra x).1 C hRun with ⟨hCs', hEval⟩
  exact ⟨C, hRun, hCs', hEval⟩

/-- Total point evaluations performed by dyadic interval verification across all `m` levels. -/
def dyadicVerifyWork (m : ℕ) : ℕ :=
  ∑ k : Fin m, 2 ^ (m - 1 - k.val) * 2 ^ (k.val + 1)

/-- Naive linear-scan verification work if `[0, p]` were re-checked after each bit `p`. -/
def linearVerifyWork (m : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (2 ^ m), (p + 1)

/-- Dyadic verification uses `m * 2 ^ m` evaluations, strictly beating the quadratic
`2 ^ (m - 1) * (2 ^ m + 1)` naive linear scan for all `m ≥ 2`. -/
theorem dyadicVerifyWork_eq_and_lt_linearVerifyWork (m : ℕ) :
    dyadicVerifyWork m = m * 2 ^ m ∧
    2 * linearVerifyWork m = 2 ^ m * (2 ^ m + 1) ∧
    (2 ≤ m → dyadicVerifyWork m < linearVerifyWork m) := by
  have hDyadic : dyadicVerifyWork m = m * 2 ^ m := by
    unfold dyadicVerifyWork
    have hterm : ∀ k : Fin m, 2 ^ (m - 1 - k.val) * 2 ^ (k.val + 1) = 2 ^ m := by
      intro k
      rw [← Nat.pow_add]
      congr 1
      have hk := k.isLt
      omega
    simp [hterm]
  have hGauss : ∀ N : ℕ, 2 * (∑ p ∈ Finset.range N, (p + 1)) = N * (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring
  have hLin : 2 * linearVerifyWork m = 2 ^ m * (2 ^ m + 1) := hGauss (2 ^ m)
  refine ⟨hDyadic, hLin, fun hm => ?_⟩
  have hInd : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1; decide
      · have hrec := ih (by omega)
        have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
  have hPowGt : 2 * m < 2 ^ m + 1 := by have := hInd m hm; omega
  have hMulLt : 2 * (m * 2 ^ m) < 2 ^ m * (2 ^ m + 1) := by
    calc 2 * (m * 2 ^ m) = 2 ^ m * (2 * m) := by ring
      _ < 2 ^ m * (2 ^ m + 1) := Nat.mul_lt_mul_of_pos_left hPowGt (by positivity)
  omega

/-- Verifier-gated streaming witness extractor ensuring zero false positives. -/
def oneSidedWitnessStream (V : List Bool → List Bool → Bool)
    (streamWit : List Bool → Option (List Bool)) (x : List Bool) : Option (List Bool) :=
  match streamWit x with
  | none => none
  | some y => if V x y then some y else none

theorem oneSidedWitnessStream_sound_and_complete (V : List Bool → List Bool → Bool)
    (streamWit : List Bool → Option (List Bool)) (x : List Bool) :
    (∀ y : List Bool, oneSidedWitnessStream V streamWit x = some y → V x y = true) ∧
    (∀ y : List Bool, streamWit x = some y → V x y = true →
      oneSidedWitnessStream V streamWit x = some y) := by
  constructor
  · intro y hOut
    unfold oneSidedWitnessStream at hOut
    cases hSw : streamWit x with
    | none => rw [hSw] at hOut; simp at hOut
    | some w =>
      rw [hSw] at hOut
      dsimp only at hOut
      split_ifs at hOut with hV
      rw [Option.some.injEq] at hOut
      rwa [← hOut]
  · intro y hSw hVy
    simp [oneSidedWitnessStream, hSw, hVy]

/-- Set-Disjointness on `(m + 1)`-variable Boolean functions, where the first bit selects between
Alice's half (`false`) and Bob's half (`true`). -/
noncomputable def disjHalfFunc {m : ℕ} (f : BooleanFunction (m + 1)) : Bool :=
  open scoped Classical in
  decide (∀ z : BitString m, !(f (Fin.cons false z) && f (Fin.cons true z)) = true)

/-- `Succinct-DISJ`: evaluate set-disjointness on the function computed by a De Morgan circuit. -/
noncomputable def succinctDisj {m : ℕ} (C : Circuit signature (m + 1) 1) : Bool :=
  disjHalfFunc fun x => C.eval interpretation x 0

/-- Exact `coNP` witness characterization of `succinctDisj`. -/
theorem succinctDisj_eq_false_iff {m : ℕ} (C : Circuit signature (m + 1) 1) :
    succinctDisj C = false ↔
      ∃ z : BitString m,
        C.eval interpretation (Fin.cons false z) 0 = true ∧
        C.eval interpretation (Fin.cons true z) 0 = true := by
  classical
  unfold succinctDisj disjHalfFunc
  simp

/-- Composing streaming `search-MCSP` with `succinctDisj` decides `disjHalfFunc` on every input
whose merge oracle is correct at budget `s ≥ 1`. -/
theorem streamingSearchMCSP_solves_disj {m s : ℕ} (hs : 1 ≤ s)
    (mergeOra : CircuitMinMergeOracle (m + 1)) (x : BitString (2 ^ (m + 1)))
    (hOra : IsCorrectMinMergeFor mergeOra s x) :
    ((runStreamingSearchMCSP mergeOra s x).map succinctDisj).getD false =
      disjHalfFunc ((MCSP.truthTable (m + 1)).symm x) := by
  rcases runStreamingSearchMCSP_complete hs mergeOra x hOra with ⟨C, hRun, -, hTT⟩
  rw [hRun]
  simp only [Option.map_some, Option.getD_some, succinctDisj]
  have hFun : (fun z => C.eval interpretation z 0) = (MCSP.truthTable (m + 1)).symm x := by
    rw [← hTT, Equiv.symm_apply_apply]
  rw [hFun]

/-- Streaming `Succinct-L` solver running `runStreamingSearchMCSP` at size budget `sfn m` on
`2 ^ m`-bit inputs and agreeing with `L` off powers of two. -/
def succinctStreamingSolver (L : Language Bool) (sfn : ℕ → ℕ) : Language Bool :=
  {w | (∃ m : ℕ, w.length = 2 ^ m ∧
          let x := BitString.ofList (2 ^ m) w
          ∃ C : Circuit signature m 1,
            runStreamingSearchMCSP (idealMinMergeOracle (sfn m) x) (sfn m) x = some C ∧
            List.ofFn (MCSP.truthTable m fun z => C.eval interpretation z 0) ∈ L) ∨
       ((¬∃ m : ℕ, w.length = 2 ^ m) ∧ w ∈ L)}

/-- Class of streaming `Succinct-L` solvers parameterized by a super-constant exponent `f`. -/
def SuccinctStreamingSolverClass (L : Language Bool) (f : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ sfn : ℕ → ℕ,
       (∀ m : ℕ, sfn m ≤ (m + 2) ^ f (2 ^ m)) ∧
       A = succinctStreamingSolver L sfn}

theorem succinctStreamingSolver_mem (L : Language Bool) (f : ℕ → ℕ) :
    succinctStreamingSolver L (fun m => (m + 2) ^ f (2 ^ m)) ∈
      SuccinctStreamingSolverClass L f :=
  ⟨fun m => (m + 2) ^ f (2 ^ m), fun _ => le_rfl, rfl⟩

/-- No language `L` admits a `PPolyIndexedRefuters`-constructive separation from
`SuccinctStreamingSolverClass L f` for any super-constant `f`; consequently, any refuter class
forced into `PPolyIndexedRefuters` under `Σ₂ ⊆ P/poly` yields `Σ₂ ⊄ P/poly` from such a
constructive separation. -/
theorem not_hasConstructiveSeparation_succinctStreaming
    (L : Language Bool) (f : ℕ → ℕ)
    (hf : ∀ D : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → D ≤ f (2 ^ m)) :
    ¬HasConstructiveSeparation PPolyIndexedRefuters L (SuccinctStreamingSolverClass L f) ∧
    (∀ RefClass : Set (List Bool → List Bool),
      (Complexity.SigmaP 2 encBits ⊆ PPolyOn encBits → RefClass ⊆ PPolyIndexedRefuters) →
      HasConstructiveSeparation RefClass L (SuccinctStreamingSolverClass L f) →
      ∃ M ∈ Complexity.SigmaP 2 encBits, M ∉ PPolyOn encBits) := by
  have hNoSep : ¬HasConstructiveSeparation PPolyIndexedRefuters L
      (SuccinctStreamingSolverClass L f) := by
    intro hSep
    let A := succinctStreamingSolver L (fun m => (m + 2) ^ f (2 ^ m))
    rcases hSep A (succinctStreamingSolver_mem L f) with ⟨R, hRMem, hRLen, hFreq⟩
    rcases exists_polylog_MCSP_of_mem_PPolyIndexedRefuters hRMem with ⟨D, hD⟩
    rcases hf D with ⟨M₀, hM₀⟩
    obtain ⟨n, hnGe, hNe⟩ := (Filter.frequently_atTop.mp hFreq) (2 ^ M₀)
    let w := R (unaryWord n)
    by_cases hPow : ∃ m : ℕ, w.length = 2 ^ m
    · rcases hPow with ⟨m, hmSpec⟩
      have hnEq : n = 2 ^ m := by dsimp only [w] at hmSpec; rw [← hRLen n]; exact hmSpec
      have hmGe : M₀ ≤ m := by
        by_contra hLt
        have hPowLt : 2 ^ m < 2 ^ M₀ := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      let x := BitString.ofList (2 ^ m) w
      have hMcspD : (⟨m, x, (m + 2) ^ D⟩ : MCSP.Instance) ∈ MCSP := by
        dsimp only [x, w]; rw [hnEq]; exact (hD m).2
      have hPowLe : (m + 2) ^ D ≤ (m + 2) ^ f (2 ^ m) :=
        Nat.pow_le_pow_right (by omega) (hM₀ m hmGe)
      have hMcspF : (⟨m, x, (m + 2) ^ f (2 ^ m)⟩ : MCSP.Instance) ∈ MCSP :=
        MCSP.mem_of_le hMcspD hPowLe
      have hsPos : 1 ≤ (m + 2) ^ f (2 ^ m) := Nat.one_le_pow _ _ (by omega)
      rcases runStreamingSearchMCSP_complete hsPos
          (idealMinMergeOracle ((m + 2) ^ f (2 ^ m)) x) x (idealMinMergeOracle_isCorrect hMcspF)
        with ⟨C, hRun, -, hTT⟩
      have hIff : w ∈ A ↔ w ∈ L := by
        constructor
        · rintro (⟨m', hm', C', hRun', hMem'⟩ | ⟨hNoPow, hWL⟩)
          · obtain rfl : m' = m := Nat.pow_right_injective le_rfl (hm'.symm.trans hmSpec)
            rw [hRun, Option.some.injEq] at hRun'
            subst hRun'
            rwa [hTT, BitString.ofFn_ofList hmSpec] at hMem'
          · exact absurd ⟨m, hmSpec⟩ hNoPow
        · intro hWL
          refine Or.inl ⟨m, hmSpec, C, hRun, ?_⟩
          rwa [hTT, BitString.ofFn_ofList hmSpec]
      exact hNe hIff
    · have hIff : w ∈ A ↔ w ∈ L := by
        constructor
        · rintro (⟨m, hm, -⟩ | ⟨-, hWL⟩)
          · exact absurd ⟨m, hm⟩ hPow
          · exact hWL
        · intro hWL
          exact Or.inr ⟨hPow, hWL⟩
      exact hNe hIff
  refine ⟨hNoSep, fun RefClass hSub hSep => ?_⟩
  by_contra hAllIn
  push Not at hAllIn
  have hInc : RefClass ⊆ PPolyIndexedRefuters := hSub hAllIn
  exact hNoSep fun A hAMem => by
    rcases hSep A hAMem with ⟨R, hRP, hRef⟩
    exact ⟨R, hInc hRP, hRef⟩

/-- Set-Disjointness language on even powers of two (`2 ^ (m + 1)` bits). -/
def disjPow2Lang : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ (m + 1) ∧
    disjHalfFunc ((MCSP.truthTable (m + 1)).symm (BitString.ofList (2 ^ (m + 1)) w)) = true}

/-- Streaming `DISJ` solver composing `runStreamingSearchMCSP` with `succinctDisj`. -/
def streamingDisjSolver (sfn : ℕ → ℕ) : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ (m + 1) ∧
    let x := BitString.ofList (2 ^ (m + 1)) w
    ((runStreamingSearchMCSP (idealMinMergeOracle (sfn m) x) (sfn m) x).map succinctDisj).getD
      false = true}

/-- Class of super-polylog streaming `DISJ` solvers parameterized by a super-constant `f`. -/
def SuperPolylogStreamingDISJClass (f : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ sfn : ℕ → ℕ,
       (∀ m : ℕ, sfn m ≤ (m + 3) ^ f (2 ^ (m + 1))) ∧
       A = streamingDisjSolver sfn}

theorem streamingDisjSolver_mem (f : ℕ → ℕ) :
    streamingDisjSolver (fun m => (m + 3) ^ f (2 ^ (m + 1))) ∈
      SuperPolylogStreamingDISJClass f :=
  ⟨fun m => (m + 3) ^ f (2 ^ (m + 1)), fun _ => le_rfl, rfl⟩

/-- Constructive streaming `DISJ` lower-bound breakthrough: for any super-constant `f`, an
`NPIndexedRefuters`-constructive separation of `disjPow2Lang` from
`SuperPolylogStreamingDISJClass f` unconditionally implies `P ≠ NP`. -/
theorem P_ne_NP_of_streaming_disj_constructive_separation
    (f : ℕ → ℕ)
    (hf : ∀ D : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → D ≤ f (2 ^ (m + 1)))
    (hConstructive : HasConstructiveSeparation
      NPIndexedRefuters disjPow2Lang (SuperPolylogStreamingDISJClass f)) :
    Complexity.P encBits ≠ Complexity.NP encBits := by
  refine P_ne_NP_of_constructive_weak_lower_bound ?_ hConstructive
  intro hPeqNP
  let A_stream := streamingDisjSolver (fun m => (m + 3) ^ f (2 ^ (m + 1)))
  let EasySet : Set (List Bool) := {w | w ∈ A_stream ↔ w ∈ disjPow2Lang}
  refine ⟨EasySet, A_stream, streamingDisjSolver_mem f, ?_, fun _ hx => hx⟩
  intro R hRMem _
  rcases (NPIndexedRefuters_subset_PPolyIndexedRefuters_of_P_eq_NP hPeqNP hRMem).2 with ⟨D, hD⟩
  have hRLen := hRMem.1
  rcases hf D with ⟨M₀, hM₀⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (M₀ + 1), fun n hnGe => ?_⟩
  change R (unaryWord n) ∈ A_stream ↔ R (unaryWord n) ∈ disjPow2Lang
  let w := R (unaryWord n)
  constructor
  · rintro ⟨m, hmSpec, hRun⟩
    have hnEq : n = 2 ^ (m + 1) := (hRLen n).symm.trans hmSpec
    have hmGe : M₀ ≤ m := by
      by_contra hLt
      have hPowLt : 2 ^ (m + 1) < 2 ^ (M₀ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    let x := BitString.ofList (2 ^ (m + 1)) w
    have hMcspD : (⟨m + 1, x, (m + 3) ^ D⟩ : MCSP.Instance) ∈ MCSP := by
      dsimp only [x, w]; rw [hnEq]
      simpa [Nat.add_assoc] using (hD (m + 1)).2
    have hMcspF : (⟨m + 1, x, (m + 3) ^ f (2 ^ (m + 1))⟩ : MCSP.Instance) ∈ MCSP :=
      MCSP.mem_of_le hMcspD (Nat.pow_le_pow_right (by omega) (hM₀ m hmGe))
    have hEq := streamingSearchMCSP_solves_disj (Nat.one_le_pow _ _ (by omega))
      (idealMinMergeOracle ((m + 3) ^ f (2 ^ (m + 1))) x) x (idealMinMergeOracle_isCorrect hMcspF)
    exact ⟨m, hmSpec, hEq ▸ hRun⟩
  · rintro ⟨m, hmSpec, hDisj⟩
    have hnEq : n = 2 ^ (m + 1) := (hRLen n).symm.trans hmSpec
    have hmGe : M₀ ≤ m := by
      by_contra hLt
      have hPowLt : 2 ^ (m + 1) < 2 ^ (M₀ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    let x := BitString.ofList (2 ^ (m + 1)) w
    have hMcspD : (⟨m + 1, x, (m + 3) ^ D⟩ : MCSP.Instance) ∈ MCSP := by
      dsimp only [x, w]; rw [hnEq]
      simpa [Nat.add_assoc] using (hD (m + 1)).2
    have hMcspF : (⟨m + 1, x, (m + 3) ^ f (2 ^ (m + 1))⟩ : MCSP.Instance) ∈ MCSP :=
      MCSP.mem_of_le hMcspD (Nat.pow_le_pow_right (by omega) (hM₀ m hmGe))
    have hEq := streamingSearchMCSP_solves_disj (Nat.one_le_pow _ _ (by omega))
      (idealMinMergeOracle ((m + 3) ^ f (2 ^ (m + 1))) x) x (idealMinMergeOracle_isCorrect hMcspF)
    exact ⟨m, hmSpec, hEq.trans hDisj⟩

/-! ## : `PromiseMAJORITY` Occam PAC-Query Learning and Decision-Tree Lower Bound -/

/-- `YES`-promise of `PromiseMAJORITY` with margin `g`: `N + 2 * g < 2 * weight x`. -/
def PromiseMajYes (N g : ℕ) (x : BitString N) : Prop :=
  N + 2 * g < 2 * BitString.weight x

/-- `NO`-promise of `PromiseMAJORITY` with margin `g`: `2 * weight x + 2 * g < N`. -/
def PromiseMajNo (N g : ℕ) (x : BitString N) : Prop :=
  2 * BitString.weight x + 2 * g < N

/-- The `YES` and `NO` sides of `PromiseMAJORITY` are disjoint. -/
theorem promiseMaj_disjoint {N g : ℕ} (x : BitString N) :
    ¬(PromiseMajYes N g x ∧ PromiseMajNo N g x) := by
  rintro ⟨hY, hN⟩
  unfold PromiseMajYes PromiseMajNo at *
  omega

/-- `strictMajority N` decides `PromiseMAJORITY` on all promise inputs and has quadratic De Morgan
circuit complexity `≤ 2 + N * (2 * (N + 2))`. -/
theorem promiseMaj_realized_by_strictMajority {N g : ℕ} (x : BitString N) :
    complexity interpretation (single (strictMajority N)) ≤ 2 + N * (2 * (N + 2)) ∧
    (PromiseMajYes N g x → strictMajority N x = true) ∧
    (PromiseMajNo N g x → strictMajority N x = false) := by
  refine ⟨complexity_threshold_le N (N / 2 + 1), ?_, ?_⟩
  · intro hY
    rw [strictMajority, threshold_eq_true_iff]
    unfold PromiseMajYes at hY
    omega
  · intro hN
    rw [← Bool.not_eq_true, strictMajority, threshold_eq_true_iff]
    unfold PromiseMajNo at hN
    omega

/-- A `q`-query sample of coordinate indices into an `N`-bit string. -/
abbrev QuerySample (N q : ℕ) : Type :=
  Fin q → Fin N

/-- Consistency of a Boolean function `h` with truth table `x` on a `q`-query sample `S`. -/
def ConsistentWithQueries {m q : ℕ} (x : BitString (2 ^ m)) (S : QuerySample (2 ^ m) q)
    (h : BooleanFunction m) : Prop :=
  ∀ j : Fin q, MCSP.truthTable m h (S j) = x (S j)

instance instDecidableConsistentWithQueries {m q : ℕ} (x : BitString (2 ^ m))
    (S : QuerySample (2 ^ m) q) (h : BooleanFunction m) :
    Decidable (ConsistentWithQueries x S h) := by
  unfold ConsistentWithQueries
  infer_instance

/-- Whenever `⟨m, x, s⟩ ∈ MCSP`, `Boolean.computableFunctions m s` contains a function consistent
with every query sample `S`. -/
theorem exists_consistent_computableFunction {m s q : ℕ} {x : BitString (2 ^ m)}
    (hYes : (⟨m, x, s⟩ : MCSP.Instance) ∈ MCSP) (S : QuerySample (2 ^ m) q) :
    ∃ h ∈ Boolean.computableFunctions m s, ConsistentWithQueries x S h := by
  refine ⟨(MCSP.truthTable m).symm x, MCSP.mem_iff_mem_computableFunctions.mp hYes, fun j => ?_⟩
  simp

/-- Agreement-count plus Hamming-distance identity on `BitString N`. -/
theorem card_agree_add_hammingDist {N : ℕ} (x y : BitString N) :
    (Finset.univ.filter fun i : Fin N => y i = x i).card + hammingDist x y = N := by
  unfold hammingDist
  have hEq : (Finset.univ.filter fun i : Fin N => y i = x i) =
      (Finset.univ.filter fun i : Fin N => ¬x i ≠ y i) := by
    ext i; simp [eq_comm]
  rw [hEq, add_comm]
  simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i => x i ≠ y i)

/-- Single-hypothesis bad-sample bound: any function `h` at Hamming distance `> e₁` from `x` is
consistent with `x` on at most `(2 ^ m - (e₁ + 1)) ^ q` query samples of size `q`. -/
theorem card_badSamples_single_hypothesis {m q e₁ : ℕ} (x : BitString (2 ^ m))
    (h : BooleanFunction m) (hFar : e₁ < hammingDist x (MCSP.truthTable m h)) :
    (Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
      ConsistentWithQueries x S h).card ≤
      (2 ^ m - (e₁ + 1)) ^ q := by
  set Agree := Finset.univ.filter fun idx : Fin (2 ^ m) => MCSP.truthTable m h idx = x idx
  have hSum := card_agree_add_hammingDist x (MCSP.truthTable m h)
  have hAgreeLe : Agree.card ≤ 2 ^ m - (e₁ + 1) := by dsimp only [Agree]; omega
  have hEqPi : (Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
      ConsistentWithQueries x S h) =
      Fintype.piFinset (fun _ : Fin q => Agree) := by
    ext S
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Agree, Finset.mem_filter, ConsistentWithQueries]
  rw [hEqPi, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left hAgreeLe q

open Classical in
/-- Occam's Razor finite-class PAC union bound over `Boolean.computableFunctions m s`: the number
of `q`-query samples admitting a consistent size-`≤ s` hypothesis at Hamming distance `> e₁` from
`x` is at most `2 ^ computableFunctionsLogBound m s * (2 ^ m - (e₁ + 1)) ^ q`. -/
theorem card_badQuerySamples_le {m s q e₁ : ℕ} (x : BitString (2 ^ m)) :
    (Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
      ∃ h ∈ Boolean.computableFunctions m s,
        ConsistentWithQueries x S h ∧ e₁ < hammingDist x (MCSP.truthTable m h)).card ≤
      2 ^ computableFunctionsLogBound m s * (2 ^ m - (e₁ + 1)) ^ q := by
  have hFin := (Boolean.computableFunctions m s).toFinite
  let BadH := hFin.toFinset.filter fun h => e₁ < hammingDist x (MCSP.truthTable m h)
  have hSub : (Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
      ∃ h ∈ Boolean.computableFunctions m s,
        ConsistentWithQueries x S h ∧ e₁ < hammingDist x (MCSP.truthTable m h)) ⊆
      BadH.biUnion fun h =>
        Finset.univ.filter fun S : QuerySample (2 ^ m) q => ConsistentWithQueries x S h := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨h, hhMem, hCons, hFar⟩
    refine Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨hFin.mem_toFinset.mpr hhMem, hFar⟩, ?_⟩
    simp [hCons]
  calc
    (Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
        ∃ h ∈ Boolean.computableFunctions m s,
          ConsistentWithQueries x S h ∧ e₁ < hammingDist x (MCSP.truthTable m h)).card
      ≤ (BadH.biUnion fun h => Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
          ConsistentWithQueries x S h).card := Finset.card_le_card hSub
    _ ≤ ∑ h ∈ BadH, (Finset.univ.filter fun S : QuerySample (2 ^ m) q =>
          ConsistentWithQueries x S h).card := Finset.card_biUnion_le
    _ ≤ ∑ _h ∈ BadH, (2 ^ m - (e₁ + 1)) ^ q :=
        Finset.sum_le_sum fun h hh =>
          card_badSamples_single_hypothesis x h (Finset.mem_filter.mp hh).2
    _ = BadH.card * (2 ^ m - (e₁ + 1)) ^ q := by simp
    _ ≤ hFin.toFinset.card * (2 ^ m - (e₁ + 1)) ^ q :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = (Boolean.computableFunctions m s).ncard * (2 ^ m - (e₁ + 1)) ^ q := by
        rw [Set.ncard_eq_toFinset_card _ hFin]
    _ ≤ 2 ^ computableFunctionsLogBound m s * (2 ^ m - (e₁ + 1)) ^ q :=
        Nat.mul_le_mul_right _ (card_computableFunctions_le_two_pow m s)

/-- Weight difference between two bit strings is bounded by their Hamming distance. -/
theorem weight_diff_le_hammingDist {N : ℕ} (x y : BitString N) :
    BitString.weight x ≤ BitString.weight y + hammingDist x y ∧
    BitString.weight y ≤ BitString.weight x + hammingDist x y := by
  have hSub : ∀ u v : BitString N,
      BitString.weight u ≤ BitString.weight v + hammingDist u v := by
    intro u v
    have hIncl : (Finset.univ.filter fun i : Fin N => u i = true) ⊆
        (Finset.univ.filter fun i : Fin N => v i = true) ∪
        (Finset.univ.filter fun i : Fin N => u i ≠ v i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases hv : v i = true
      · exact Or.inl hv
      · exact Or.inr (by rw [hi]; exact fun h => hv h.symm)
    exact (Finset.card_le_card hIncl).trans (Finset.card_union_le _ _)
  exact ⟨hSub x y, by rw [hammingDist_comm]; exact hSub y x⟩

/-- Two-stage PAC plus empirical estimation soundness for `PromiseMAJORITY`: if `h` is within
Hamming distance `e₁` of `x` and `estOnes` estimates `weight (truthTable m h)` within `e₂`, with
`e₁ + e₂ ≤ g`, then `decide (2 ^ m ≤ 2 * estOnes)` recovers the promise target bit. -/
theorem pac_empirical_promiseMaj_correct {m g e₁ e₂ estOnes : ℕ}
    {x : BitString (2 ^ m)} {h : BooleanFunction m} {target : Bool}
    (hPromise : if target then PromiseMajYes (2 ^ m) g x else PromiseMajNo (2 ^ m) g x)
    (hPAC : hammingDist x (MCSP.truthTable m h) ≤ e₁)
    (hEstLow : BitString.weight (MCSP.truthTable m h) ≤ estOnes + e₂)
    (hEstHigh : estOnes ≤ BitString.weight (MCSP.truthTable m h) + e₂)
    (hBudget : e₁ + e₂ ≤ g) :
    decide (2 ^ m ≤ 2 * estOnes) = target := by
  have ⟨hDiff1, hDiff2⟩ := weight_diff_le_hammingDist x (MCSP.truthTable m h)
  cases target
  · simp only [Bool.false_eq_true, ↓reduceIte, PromiseMajNo] at hPromise
    rw [decide_eq_false_iff_not]
    omega
  · simp only [↓reduceIte, PromiseMajYes] at hPromise
    rw [decide_eq_true_eq]
    omega

/-- Canonical `PromiseMAJORITY` language on `2 ^ m`-bit strings. -/
def promiseMajPow2Lang : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m ∧ 2 ^ m ≤ 2 * BitString.weight (BitString.ofList (2 ^ m) w)}

/-- PAC-circuit query solver at circuit-size budget `sb m`. -/
def canonicalPACQuerySolver (sb : ℕ → ℕ) : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m ∧
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single ((MCSP.truthTable m).symm (BitString.ofList (2 ^ m) w))) ∧
      C.size ≤ sb m ∧
      2 ^ m ≤ 2 * BitString.weight (MCSP.truthTable m fun z => C.eval interpretation z 0)}

/-- Class of subquadratic-query PAC-learning `PromiseMAJORITY` solvers with circuit budget
`sBudget`. -/
def SubQuadPACQueryClass (sBudget : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ sb : ℕ → ℕ, (∀ m : ℕ, sb m ≤ sBudget m) ∧ A = canonicalPACQuerySolver sb}

theorem canonicalPACQuerySolver_mem (sBudget : ℕ → ℕ) :
    canonicalPACQuerySolver sBudget ∈ SubQuadPACQueryClass sBudget :=
  ⟨sBudget, fun _ => le_rfl, rfl⟩

/-- Constructive query lower-bound breakthrough: for any super-polylogarithmic circuit budget
`sBudget`, an `NPIndexedRefuters`-constructive separation of `promiseMajPow2Lang` from
`SubQuadPACQueryClass sBudget` unconditionally implies `P ≠ NP`. -/
theorem P_ne_NP_of_promiseMaj_pacQuery_constructive_separation
    (sBudget : ℕ → ℕ)
    (hsBudget : ∀ D : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (m + 2) ^ D ≤ sBudget m)
    (hConstructive : HasConstructiveSeparation
      NPIndexedRefuters promiseMajPow2Lang (SubQuadPACQueryClass sBudget)) :
    Complexity.P encBits ≠ Complexity.NP encBits := by
  refine P_ne_NP_of_constructive_weak_lower_bound ?_ hConstructive
  intro hPeqNP
  let A_q := canonicalPACQuerySolver sBudget
  let EasySet : Set (List Bool) := {w | w ∈ A_q ↔ w ∈ promiseMajPow2Lang}
  refine ⟨EasySet, A_q, canonicalPACQuerySolver_mem sBudget, ?_, fun _ hx => hx⟩
  intro R hRMem _
  rcases (NPIndexedRefuters_subset_PPolyIndexedRefuters_of_P_eq_NP hPeqNP hRMem).2 with ⟨D, hD⟩
  have hRLen := hRMem.1
  rcases hsBudget D with ⟨M₀, hM₀⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ M₀, fun n hnGe => ?_⟩
  change R (unaryWord n) ∈ A_q ↔ R (unaryWord n) ∈ promiseMajPow2Lang
  let w := R (unaryWord n)
  constructor
  · rintro ⟨m, hmSpec, C, hComp, -, hWt⟩
    have hTT :
        MCSP.truthTable m (fun z => C.eval interpretation z 0) = BitString.ofList (2 ^ m) w := by
      funext idx
      have hc := Circuit.computes_single_iff.mp hComp ((BitString.equivFin m).symm idx)
      simpa using hc
    rw [hTT] at hWt
    exact ⟨m, hmSpec, hWt⟩
  · rintro ⟨m, hmSpec, hWt⟩
    have hnEq : n = 2 ^ m := (hRLen n).symm.trans hmSpec
    have hmGe : M₀ ≤ m := by
      by_contra hLt
      have hPowLt : 2 ^ m < 2 ^ M₀ := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    let x := BitString.ofList (2 ^ m) w
    have hMcspD : (⟨m, x, (m + 2) ^ D⟩ : MCSP.Instance) ∈ MCSP := by
      dsimp only [x, w]; rw [hnEq]; exact (hD m).2
    have hMcspS : (⟨m, x, sBudget m⟩ : MCSP.Instance) ∈ MCSP :=
      MCSP.mem_of_le hMcspD (hM₀ m hmGe)
    obtain ⟨C, hComp, hSize⟩ := MCSP.mem_iff_exists_circuit.mp hMcspS
    have hTT : MCSP.truthTable m (fun z => C.eval interpretation z 0) = x := by
      funext idx
      have hc := Circuit.computes_single_iff.mp hComp ((BitString.equivFin m).symm idx)
      simpa [MCSP.Instance.function] using hc
    exact ⟨m, hmSpec, C, hComp, hSize, hTT.symm ▸ hWt⟩

/-- Unconditional adversarial converse on `Cslib.DecisionTree`: without low-complexity structure,
every deterministic decision tree `T` of depth `q` with `2 * q + 2 * g < N` outputs the same bit on
some `PromiseMajYes` input and some `PromiseMajNo` input. -/
theorem decisionTree_fails_promiseMaj {N g : ℕ} (T : DecisionTree (Fin N) Bool)
    (hSmall : 2 * T.depth + 2 * g < N) :
    ∃ xYes xNo : BitString N,
      PromiseMajYes N g xYes ∧ PromiseMajNo N g xNo ∧ T.eval xYes = T.eval xNo := by
  let xNo : BitString N := fun _ => false
  let V : Finset (Fin N) := T.queries xNo
  let xYes : BitString N := fun i => decide (i ∉ V)
  have hCardV : V.card ≤ T.depth := T.card_queries_le_depth xNo
  have hCardVLeN : V.card ≤ N := by
    calc V.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ V
      _ = N := by simp
  have hNo : PromiseMajNo N g xNo := by
    unfold PromiseMajNo xNo BitString.weight
    simp
    omega
  have hYes : PromiseMajYes N g xYes := by
    unfold PromiseMajYes
    have hFilt : (Finset.univ.filter fun i : Fin N => xYes i = true) = Vᶜ := by
      ext i; simp [xYes]
    have hWeight : BitString.weight xYes = N - V.card := by
      unfold BitString.weight
      rw [hFilt, Finset.card_compl, Fintype.card_fin]
    omega
  have hSame : T.eval xYes = T.eval xNo := by
    refine T.eval_eq_of_forall_mem_queries fun i hi => ?_
    simp [xYes, xNo, V, hi]
  exact ⟨xYes, xNo, hYes, hNo, hSame⟩

/-! ## : One-Tape Nondeterministic Simulations and Subexponential Circuit Lower Bounds -/

/-- Reversed coordinate index `N - 1 - i` on `Fin N`. -/
def revFin {N : ℕ} (i : Fin N) : Fin N :=
  ⟨N - 1 - i.val, by have := i.isLt; omega⟩

@[simp]
theorem revFin_involutive {N : ℕ} (i : Fin N) : revFin (revFin i) = i := by
  apply Fin.ext
  dsimp only [revFin]
  have := i.isLt
  omega

/-- Palindrome predicate on `BitString N`. -/
def isPalindrome {N : ℕ} (x : BitString N) : Bool :=
  decide (∀ i : Fin N, x i = x (revFin i))

/-- Exact equivalence between `List.ofFn x` being a palindrome and `isPalindrome x = true`. -/
theorem ofFn_eq_reverse_iff_isPalindrome {N : ℕ} (x : BitString N) :
    List.ofFn x = (List.ofFn x).reverse ↔ isPalindrome x = true := by
  unfold isPalindrome
  rw [decide_eq_true_eq]
  constructor
  · intro hEq i
    have hiL : i.val < (List.ofFn x).length := by simp
    have hiR : i.val < (List.ofFn x).reverse.length := by simp
    have hGet := congrArg (fun l : List Bool => l[i.val]?) hEq
    rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR,
      List.getElem_reverse hiR, Option.some.injEq] at hGet
    simp only [List.getElem_ofFn, List.length_ofFn] at hGet
    exact hGet
  · intro hPal
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      rw [List.getElem_reverse hi₂]
      have hiN : i < N := by simpa using hi₁
      simp only [List.getElem_ofFn, List.length_ofFn]
      exact hPal ⟨i, hiN⟩

/-- Nondeterministic circuit-guessing palindrome verifier at circuit-size budget `s`. -/
noncomputable def nondetOneTapePalAccepts (m s : ℕ) (x : BitString (2 ^ m)) : Bool :=
  open scoped Classical in
  decide (∃ f ∈ Boolean.computableFunctions m s,
    MCSP.truthTable m f = x ∧
    ∀ i : Fin (2 ^ m), MCSP.truthTable m f i = MCSP.truthTable m f (revFin i))

/-- Soundness and low-complexity completeness of the nondeterministic circuit-guessing palindrome
verifier. -/
theorem nondetOneTapePal_sound_and_complete (m s : ℕ) (x : BitString (2 ^ m)) :
    (nondetOneTapePalAccepts m s x = true → isPalindrome x = true) ∧
    ((⟨m, x, s⟩ : MCSP.Instance) ∈ MCSP → nondetOneTapePalAccepts m s x = isPalindrome x) := by
  classical
  have hSound : nondetOneTapePalAccepts m s x = true → isPalindrome x = true := by
    intro hAcc
    unfold nondetOneTapePalAccepts at hAcc
    rw [decide_eq_true_eq] at hAcc
    rcases hAcc with ⟨f, -, hTT, hSym⟩
    unfold isPalindrome
    rw [decide_eq_true_eq]
    intro i
    rw [← hTT, hSym i]
  refine ⟨hSound, fun hMcsp => ?_⟩
  have hIn : (MCSP.truthTable m).symm x ∈ computableFunctions m s :=
    MCSP.mem_iff_mem_computableFunctions.mp hMcsp
  cases hPal : isPalindrome x
  · cases hAcc : nondetOneTapePalAccepts m s x
    · rfl
    · exact absurd (hSound hAcc) (by simp [hPal])
  · unfold nondetOneTapePalAccepts
    rw [decide_eq_true_eq]
    unfold isPalindrome at hPal
    rw [decide_eq_true_eq] at hPal
    refine ⟨(MCSP.truthTable m).symm x, hIn, (MCSP.truthTable m).apply_symm_apply x, fun i => ?_⟩
    simpa using hPal i

/-- Concrete sharpness witness on `parity 2`: its truth table is a palindrome requiring at least
one gate and computable within `4` gates, so the verifier rejects at budget `0` and accepts at
budget `4`. -/
theorem pal_xor4_sharpness_witness :
    isPalindrome (MCSP.truthTable 2 (parity 2)) = true ∧
    (⟨2, MCSP.truthTable 2 (parity 2), 0⟩ : MCSP.Instance) ∉ MCSP ∧
    nondetOneTapePalAccepts 2 0 (MCSP.truthTable 2 (parity 2)) = false ∧
    nondetOneTapePalAccepts 2 4 (MCSP.truthTable 2 (parity 2)) = true := by
  have hPal : isPalindrome (MCSP.truthTable 2 (parity 2)) = true := by
    unfold isPalindrome
    rw [decide_eq_true_eq]
    intro i
    fin_cases i <;> decide
  have hNot0 : (⟨2, MCSP.truthTable 2 (parity 2), 0⟩ : MCSP.Instance) ∉ MCSP := by
    rw [MCSP.mk_truthTable_mem_iff]
    have := one_le_complexity_parity_two
    omega
  have hRej0 : nondetOneTapePalAccepts 2 0 (MCSP.truthTable 2 (parity 2)) = false := by
    classical
    unfold nondetOneTapePalAccepts
    rw [decide_eq_false_iff_not]
    rintro ⟨f, hfIn, hTT, -⟩
    have hfEq : f = parity 2 := (MCSP.truthTable 2).injective hTT
    subst hfEq
    exact hNot0 (MCSP.mk_truthTable_mem_iff_mem.mpr hfIn)
  have hCompLe4 : complexity interpretation (single (parity 2)) ≤ 4 := by
    have hEq : parity 2 = fun x : BitString 2 => x 0 ^^ x 1 := by
      funext x
      have h0 := x 0
      have h1 := x 1
      fin_cases x <;> decide
    rw [hEq]
    have hXor := complexity_xor_le (fun x : BitString 2 => x 0) (fun x : BitString 2 => x 1)
    simpa [complexity_single_proj] using hXor
  have hYes4 : (⟨2, MCSP.truthTable 2 (parity 2), 4⟩ : MCSP.Instance) ∈ MCSP := by
    rw [MCSP.mk_truthTable_mem_iff]
    exact hCompLe4
  have hAcc4 : nondetOneTapePalAccepts 2 4 (MCSP.truthTable 2 (parity 2)) = true := by
    rw [(nondetOneTapePal_sound_and_complete 2 4 _).2 hYes4, hPal]
  exact ⟨hPal, hNot0, hRej0, hAcc4⟩

/-- Subexponential circuit class `SIZE (fun k => 2 ^ (k / (c + 1)))`. -/
def SubexpSIZE (c : ℕ) : Set (Language Bool) :=
  Circuits.Boolean.SIZE fun k => 2 ^ (k / (c + 1))

/-- Palindrome language restricted to power-of-two lengths. -/
def palPow2Lang : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m ∧ isPalindrome (BitString.ofList (2 ^ m) w) = true}

/-- Nondeterministic one-tape palindrome solver guessing circuits of size
`≤ 2 ^ (m / (d + 1)) + 2`. -/
def oneTapePalSolver (d : ℕ) : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m ∧
    nondetOneTapePalAccepts m (2 ^ (m / (d + 1)) + 2) (BitString.ofList (2 ^ m) w) = true}

/-- Any refuter separating `palPow2Lang` from `oneTapePalSolver δInv` forces any `(m + m)`-bit
index language realizing its bits outside `SubexpSIZE (2 * δInv + 1)`. -/
theorem pal_refuter_implies_notMem_subexpSIZE (δInv : ℕ)
    (R : List Bool → List Bool)
    (hRef : IsRefuter R palPow2Lang (oneTapePalSolver δInv))
    (L_idx : Language Bool) (encM : ∀ m : ℕ, BitString m)
    (hIdx : ∀ (m : ℕ) (z : BitString m),
      L_idx.slice (m + m) (Fin.append (encM m) z) = refuterIndexFunc R m z) :
    L_idx ∉ SubexpSIZE (2 * δInv + 1) := by
  intro hSubexp
  rcases hRef with ⟨hRLen, hFreq⟩
  obtain ⟨n, -, hNe⟩ := (Filter.frequently_atTop.mp hFreq) 0
  let w := R (unaryWord n)
  by_cases hPow : ∃ m : ℕ, w.length = 2 ^ m
  · rcases hPow with ⟨m, hmSpec⟩
    have hnEq : n = 2 ^ m := by dsimp only [w] at hmSpec; rw [← hRLen n]; exact hmSpec
    have hDivEq : (m + m) / (2 * δInv + 1 + 1) = m / (δInv + 1) := by
      have h1 : m + m = 2 * m := by ring
      have h2 : 2 * δInv + 1 + 1 = 2 * (δInv + 1) := by ring
      rw [h1, h2, Nat.mul_div_mul_left _ _ (by omega)]
    have hSliceSize : complexity interpretation (single (L_idx.slice (m + m))) ≤
        2 ^ (m / (δInv + 1)) := by
      simpa [hDivEq] using hSubexp (m + m)
    have hMcsp := (complexity_refuterIndexFunc_le_of_slice R (encM m)
      (L_idx.slice (m + m)) (hIdx m) hSliceSize).2
    let x := BitString.ofList (2 ^ m) w
    have hMcspX : (⟨m, x, 2 ^ (m / (δInv + 1)) + 2⟩ : MCSP.Instance) ∈ MCSP := by
      dsimp only [x, w]; rw [hnEq]; exact hMcsp
    have hSimEq : nondetOneTapePalAccepts m (2 ^ (m / (δInv + 1)) + 2) x = isPalindrome x :=
      (nondetOneTapePal_sound_and_complete m (2 ^ (m / (δInv + 1)) + 2) x).2 hMcspX
    have hIff : w ∈ oneTapePalSolver δInv ↔ w ∈ palPow2Lang := by
      constructor
      · rintro ⟨m', hm', hAcc⟩
        have hmEq : m' = m := Nat.pow_right_injective le_rfl (hm'.symm.trans hmSpec)
        rw [hmEq] at hAcc
        exact ⟨m, hmSpec, hSimEq ▸ hAcc⟩
      · rintro ⟨m', hm', hPal⟩
        have hmEq : m' = m := Nat.pow_right_injective le_rfl (hm'.symm.trans hmSpec)
        rw [hmEq] at hPal
        exact ⟨m, hmSpec, hSimEq.trans hPal⟩
    exact hNe hIff
  · have hIff : w ∈ oneTapePalSolver δInv ↔ w ∈ palPow2Lang := by
      constructor
      · rintro ⟨m, hm, -⟩; exact absurd ⟨m, hm⟩ hPow
      · rintro ⟨m, hm, -⟩; exact absurd ⟨m, hm⟩ hPow
    exact hNe hIff

/-- Existential `CNF` satisfiability on split input/witness assignments of lengths `2 ^ m` and
`2 ^ w`. -/
noncomputable def nramCnfSatAccepts {m w : ℕ} (Φ : CNF (Fin (2 ^ m + 2 ^ w)))
    (x : BitString (2 ^ m)) : Bool :=
  open scoped Classical in
  decide (∃ y : BitString (2 ^ w), Φ.eval (Fin.append x y) = true)

/-- Dual-circuit-guessing nondeterministic `CNF` verifier at circuit-size budget `s`. -/
noncomputable def dualCircuitCnfSatAccepts {m w : ℕ} (s : ℕ) (Φ : CNF (Fin (2 ^ m + 2 ^ w)))
    (x : BitString (2 ^ m)) : Bool :=
  open scoped Classical in
  decide (∃ f_D ∈ computableFunctions m s, ∃ f_E ∈ computableFunctions w s,
    MCSP.truthTable m f_D = x ∧
    Φ.eval (Fin.append (MCSP.truthTable m f_D) (MCSP.truthTable w f_E)) = true)

/-- Soundness and easy-input/easy-witness completeness of dual-circuit `CNF` verification. -/
theorem dualCircuitCnfSat_sound_and_complete {m w s : ℕ} (Φ : CNF (Fin (2 ^ m + 2 ^ w)))
    (x : BitString (2 ^ m)) :
    (dualCircuitCnfSatAccepts s Φ x = true → nramCnfSatAccepts Φ x = true) ∧
    ((⟨m, x, s⟩ : MCSP.Instance) ∈ MCSP →
      (nramCnfSatAccepts Φ x = true →
        ∃ y : BitString (2 ^ w),
          (⟨w, y, s⟩ : MCSP.Instance) ∈ MCSP ∧ Φ.eval (Fin.append x y) = true) →
      dualCircuitCnfSatAccepts s Φ x = nramCnfSatAccepts Φ x) := by
  classical
  have hSound : dualCircuitCnfSatAccepts s Φ x = true → nramCnfSatAccepts Φ x = true := by
    intro hDual
    unfold dualCircuitCnfSatAccepts at hDual
    rw [decide_eq_true_eq] at hDual
    rcases hDual with ⟨f_D, -, f_E, -, hTT, hEval⟩
    unfold nramCnfSatAccepts
    rw [decide_eq_true_eq]
    exact ⟨MCSP.truthTable w f_E, hTT ▸ hEval⟩
  refine ⟨hSound, fun hXMcsp hEasyWit => ?_⟩
  cases hNram : nramCnfSatAccepts Φ x
  · cases hDual : dualCircuitCnfSatAccepts s Φ x
    · rfl
    · exact absurd (hSound hDual) (by simp [hNram])
  · rcases hEasyWit hNram with ⟨y, hyMcsp, hyEval⟩
    unfold dualCircuitCnfSatAccepts
    rw [decide_eq_true_eq]
    refine ⟨(MCSP.truthTable m).symm x, MCSP.mem_iff_mem_computableFunctions.mp hXMcsp,
      (MCSP.truthTable w).symm y, MCSP.mem_iff_mem_computableFunctions.mp hyMcsp,
      (MCSP.truthTable m).apply_symm_apply x, ?_⟩
    simpa using hyEval

/-- `CNF` family language on power-of-two lengths. -/
def nramCnfSatPow2Lang (Φ : ∀ m : ℕ, CNF (Fin (2 ^ m + 2 ^ m))) : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m ∧ nramCnfSatAccepts (Φ m) (BitString.ofList (2 ^ m) w) = true}

/-- Dual-circuit nondeterministic `CNF` solver at scale `d`. -/
def dualCircuitCnfSatSolver (d : ℕ) (Φ : ∀ m : ℕ, CNF (Fin (2 ^ m + 2 ^ m))) : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m ∧
    dualCircuitCnfSatAccepts (2 ^ (m / (d + 1)) + 2) (Φ m) (BitString.ofList (2 ^ m) w) = true}

/-- Any refuter `B` separating `nramCnfSatPow2Lang Φ` from `dualCircuitCnfSatSolver δInv Φ`, paired
with a satisfying-witness printer `witPrinter`, forces either the input-index language `L_inp` or
the witness-index language `L_wit` outside `SubexpSIZE (2 * δInv + 1)`. -/
theorem dualCircuitCnfSat_refuter_implies_notMem_subexpSIZE (δInv : ℕ)
    (Φ : ∀ m : ℕ, CNF (Fin (2 ^ m + 2 ^ m)))
    (B : List Bool → List Bool)
    (hRef : IsRefuter B (nramCnfSatPow2Lang Φ) (dualCircuitCnfSatSolver δInv Φ))
    (witPrinter : List Bool → List Bool)
    (hWitSat : ∀ m : ℕ,
      let x := BitString.ofList (2 ^ m) (B (unaryWord (2 ^ m)))
      let y := BitString.ofList (2 ^ m) (witPrinter (unaryWord (2 ^ m)))
      nramCnfSatAccepts (Φ m) x = true → (Φ m).eval (Fin.append x y) = true)
    (L_inp L_wit : Language Bool) (encM : ∀ m : ℕ, BitString m)
    (hInpIdx : ∀ (m : ℕ) (z : BitString m),
      L_inp.slice (m + m) (Fin.append (encM m) z) = refuterIndexFunc B m z)
    (hWitIdx : ∀ (m : ℕ) (z : BitString m),
      L_wit.slice (m + m) (Fin.append (encM m) z) = refuterIndexFunc witPrinter m z) :
    L_inp ∉ SubexpSIZE (2 * δInv + 1) ∨ L_wit ∉ SubexpSIZE (2 * δInv + 1) := by
  by_contra hBoth
  push Not at hBoth
  rcases hBoth with ⟨hInpSub, hWitSub⟩
  rcases hRef with ⟨hBLen, hFreq⟩
  obtain ⟨n, -, hNe⟩ := (Filter.frequently_atTop.mp hFreq) 0
  let w := B (unaryWord n)
  by_cases hPow : ∃ m : ℕ, w.length = 2 ^ m
  · rcases hPow with ⟨m, hmSpec⟩
    have hnEq : n = 2 ^ m := by dsimp only [w] at hmSpec; rw [← hBLen n]; exact hmSpec
    have hDivEq : (m + m) / (2 * δInv + 1 + 1) = m / (δInv + 1) := by
      have h1 : m + m = 2 * m := by ring
      have h2 : 2 * δInv + 1 + 1 = 2 * (δInv + 1) := by ring
      rw [h1, h2, Nat.mul_div_mul_left _ _ (by omega)]
    have hSInp : complexity interpretation (single (L_inp.slice (m + m))) ≤
        2 ^ (m / (δInv + 1)) := by simpa [hDivEq] using hInpSub (m + m)
    have hSWit : complexity interpretation (single (L_wit.slice (m + m))) ≤
        2 ^ (m / (δInv + 1)) := by simpa [hDivEq] using hWitSub (m + m)
    have hMcspB := (complexity_refuterIndexFunc_le_of_slice B (encM m)
      (L_inp.slice (m + m)) (hInpIdx m) hSInp).2
    have hMcspY := (complexity_refuterIndexFunc_le_of_slice witPrinter (encM m)
      (L_wit.slice (m + m)) (hWitIdx m) hSWit).2
    let x := BitString.ofList (2 ^ m) w
    let y := BitString.ofList (2 ^ m) (witPrinter (unaryWord (2 ^ m)))
    have hxEq : x = BitString.ofList (2 ^ m) (B (unaryWord (2 ^ m))) := by
      dsimp only [x, w]; rw [hnEq]
    have hMcspX : (⟨m, x, 2 ^ (m / (δInv + 1)) + 2⟩ : MCSP.Instance) ∈ MCSP := hxEq ▸ hMcspB
    have hSimEq : dualCircuitCnfSatAccepts (2 ^ (m / (δInv + 1)) + 2) (Φ m) x =
        nramCnfSatAccepts (Φ m) x := by
      refine (dualCircuitCnfSat_sound_and_complete (Φ m) x).2 hMcspX fun hAcc => ?_
      refine ⟨y, hMcspY, ?_⟩
      rw [hxEq] at hAcc ⊢
      exact hWitSat m hAcc
    have hIff : w ∈ dualCircuitCnfSatSolver δInv Φ ↔ w ∈ nramCnfSatPow2Lang Φ := by
      constructor
      · rintro ⟨m', hm', hAcc⟩
        have hmEq : m' = m := Nat.pow_right_injective le_rfl (hm'.symm.trans hmSpec)
        rw [hmEq] at hAcc
        exact ⟨m, hmSpec, hSimEq ▸ hAcc⟩
      · rintro ⟨m', hm', hAcc⟩
        have hmEq : m' = m := Nat.pow_right_injective le_rfl (hm'.symm.trans hmSpec)
        rw [hmEq] at hAcc
        exact ⟨m, hmSpec, hSimEq.trans hAcc⟩
    exact hNe hIff
  · have hIff : w ∈ dualCircuitCnfSatSolver δInv Φ ↔ w ∈ nramCnfSatPow2Lang Φ := by
      constructor
      · rintro ⟨m, hm, -⟩; exact absurd ⟨m, hm⟩ hPow
      · rintro ⟨m, hm, -⟩; exact absurd ⟨m, hm⟩ hPow
    exact hNe hIff

/-! ## : Range Avoidance, `MCSP`, PRG Fooling, Natural Proofs, and Derandomization -/

/-- A string `y : BitString m` avoids the range of a generator `G : BitString n → BitString m`. -/
def AvoidsRange {n m : ℕ} (G : BitString n → BitString m) (y : BitString m) : Prop :=
  ∀ x : BitString n, G x ≠ y

instance instDecidableAvoidsRange {n m : ℕ} (G : BitString n → BitString m) (y : BitString m) :
    Decidable (AvoidsRange G y) := by
  unfold AvoidsRange
  infer_instance

/-- Quantitative pigeonhole lower bound for Range Avoidance: every map
`G : BitString n → BitString m` leaves at least `2 ^ m - 2 ^ n` strings outside its range. -/
theorem card_avoidsRange_ge {n m : ℕ} (G : BitString n → BitString m) :
    2 ^ m - 2 ^ n ≤ (Finset.univ.filter fun y : BitString m => AvoidsRange G y).card := by
  have hCompl :
      (Finset.univ.filter fun y : BitString m => AvoidsRange G y).card +
        (Finset.univ.image G).card = 2 ^ m := by
    have hNot : (Finset.univ.filter fun y : BitString m => ¬AvoidsRange G y) =
        Finset.univ.image G := by
      ext y
      simp [AvoidsRange]
    rw [← hNot]
    simpa [BitString.card] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString m)))
        (AvoidsRange G)
  have hImgLe : (Finset.univ.image G).card ≤ 2 ^ n :=
    Finset.card_image_le.trans (by simp)
  omega

/-- Every stretching Boolean circuit `C : Circuit signature n m` (`n < m`) has an output string
outside its range. -/
theorem exists_avoidsRange_of_lt {n m : ℕ} (hnm : n < m) (C : Circuit signature n m) :
    ∃ y : BitString m, AvoidsRange (C.eval interpretation) y := by
  have hPowLt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right one_lt_two hnm
  have hSubPos : 0 < 2 ^ m - 2 ^ n := Nat.sub_pos_of_lt hPowLt
  have hPos : 0 < (Finset.univ.filter fun y : BitString m =>
      AvoidsRange (C.eval interpretation) y).card :=
    lt_of_lt_of_le hSubPos (card_avoidsRange_ge (C.eval interpretation))
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hPos
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-- Range avoidance on a generator covering all size-`≤ s` truth tables produces an explicit hard
truth table outside `MCSP[s]`. -/
theorem complexity_gt_of_avoids_surjective_smallCircuits {r m s : ℕ}
    (G : BitString r → BitString (2 ^ m))
    (hCover : ∀ T : BitString (2 ^ m), (⟨m, T, s⟩ : MCSP.Instance) ∈ MCSP →
      ∃ x : BitString r, G x = T)
    {y : BitString (2 ^ m)} (hAvoid : AvoidsRange G y) :
    (⟨m, y, s⟩ : MCSP.Instance) ∉ MCSP ∧
    s < complexity interpretation (single ((MCSP.truthTable m).symm y)) := by
  have hNot : (⟨m, y, s⟩ : MCSP.Instance) ∉ MCSP := by
    intro hMem
    obtain ⟨x, hx⟩ := hCover y hMem
    exact hAvoid x hx
  refine ⟨hNot, ?_⟩
  rw [MCSP.mem_iff] at hNot
  exact not_le.mp hNot

/-- Language of all binary strings whose length is a power of two. Off power-of-two lengths it
agrees with `GapMCSP.yesSet s` (both reject), so any refuter separating `GapMCSP.yesSet s` from
`pow2LengthLang` must output genuine `2 ^ m`-bit no-instances of `MCSP`. -/
def pow2LengthLang : Language Bool :=
  {w | ∃ m : ℕ, w.length = 2 ^ m}

/-- Any refuter `R` separating `GapMCSP.yesSet s` from `pow2LengthLang` produces infinitely many
`2 ^ m`-bit truth tables avoiding the range of EVERY generator whose outputs lie in `MCSP[s]`. -/
theorem refuter_mcsp_against_top_avoids_lowComplexity_generators {s : ℕ → ℕ}
    {R : List Bool → List Bool} (hRef : IsRefuter R (GapMCSP.yesSet s) pow2LengthLang) :
    ∃ᶠ m in atTop,
      let T := BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m)))
      (⟨m, T, s m⟩ : MCSP.Instance) ∉ MCSP ∧
      ∀ (r : ℕ) (G : BitString r → BitString (2 ^ m)),
        (∀ x : BitString r, (⟨m, G x, s m⟩ : MCSP.Instance) ∈ MCSP) →
        AvoidsRange G T := by
  rw [Filter.frequently_atTop]
  intro M
  rcases hRef with ⟨hRLen, hFreq⟩
  obtain ⟨n, hnGe, hNe⟩ := (Filter.frequently_atTop.mp hFreq) (2 ^ M)
  have hPow : ∃ m : ℕ, (R (unaryWord n)).length = 2 ^ m := by
    by_contra hNoPow
    have hNotPow : R (unaryWord n) ∉ pow2LengthLang := hNoPow
    have hNotYes : R (unaryWord n) ∉ GapMCSP.yesSet s := by
      rintro ⟨m, hm, -⟩
      exact hNoPow ⟨m, hm⟩
    exact hNe ⟨fun h => absurd h hNotPow, fun h => absurd h hNotYes⟩
  rcases hPow with ⟨m, hmLen⟩
  have hnEq : n = 2 ^ m := by rw [← hRLen n, hmLen]
  subst hnEq
  have hmGe : M ≤ m := by
    by_contra hLt
    have hPowLt : 2 ^ m < 2 ^ M := Nat.pow_lt_pow_right one_lt_two (by omega)
    omega
  have hNotYes : R (unaryWord (2 ^ m)) ∉ GapMCSP.yesSet s := by
    intro hYes
    exact hNe ⟨fun _ => hYes, fun _ => ⟨m, hmLen⟩⟩
  have hNotMcsp :
      (⟨m, BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))), s m⟩ : MCSP.Instance) ∉ MCSP := by
    rw [← GapMCSP.ofFn_mem_yesSet_iff_mem_MCSP, BitString.ofFn_ofList hmLen]
    exact hNotYes
  refine ⟨m, hmGe, hNotMcsp, fun r G hGYes x hxEq => ?_⟩
  exact hNotMcsp (hxEq ▸ hGYes x)

/-! ### PRG Fooling, `AltFormula` Linear-Translate Invariance, and the `MCSP` Frontier -/

/-- Clearing-denominators two-sided PRG fooling predicate: `G : BitString seedLen → BitString N`
fools `A : BooleanFunction N` within scaled discrepancy `tol` when
`|2 ^ N * #{z | A (G z) = true} - 2 ^ seedLen * #{x | A x = true}| ≤ tol`. -/
def FoolsWithTol {seedLen N : ℕ} (G : BitString seedLen → BitString N)
    (A : BooleanFunction N) (tol : ℕ) : Prop :=
  let lhs : ℤ := ((2 ^ N : ℕ) : ℤ) *
    ((Finset.univ.filter fun z : BitString seedLen => A (G z) = true).card : ℤ)
  let rhs : ℤ := ((2 ^ seedLen : ℕ) : ℤ) *
    ((Finset.univ.filter fun x : BitString N => A x = true).card : ℤ)
  lhs - rhs ≤ (tol : ℤ) ∧ rhs - lhs ≤ (tol : ℤ)

/-- The identity generator fools every Boolean function with zero error. -/
theorem foolsWithTol_id_zero {N : ℕ} (A : BooleanFunction N) :
    FoolsWithTol (id : BitString N → BitString N) A 0 := by
  unfold FoolsWithTol
  simp

/-- Uniform acceptance count is invariant under additive XOR translation `x ↦ x + y` on
`BitString N`. -/
theorem card_filter_comp_add {N : ℕ} (A : BooleanFunction N) (y : BitString N) :
    (Finset.univ.filter fun x : BitString N => A (x + y) = true).card =
      (Finset.univ.filter fun x : BitString N => A x = true).card := by
  refine Finset.card_bij (fun x _ => x + y) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ hEq
    simpa [BitString.add_cancel_right] using congrArg (· + y) hEq
  · intro z hz
    refine ⟨z + y, ?_, BitString.add_cancel_right z y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    simpa [BitString.add_cancel_right] using hz

/-- Shift an `AltFormula N d` by input XOR `x ↦ x + y`, preserving size identically. -/
def altFormulaShift {N d : ℕ} (y : BitString N) (F : AltFormula N d) : AltFormula N d :=
  AltFormula.mapInputs (fun i => (i, !y i)) F

@[simp]
theorem altFormulaShift_size {N d : ℕ} (y : BitString N) (F : AltFormula N d) :
    (altFormulaShift y F).size = F.size :=
  AltFormula.size_mapInputs _ F

@[simp]
theorem altFormulaShift_eval {N d : ℕ} (y : BitString N) (op : AltOp)
    (F : AltFormula N d) (x : BitString N) :
    AltFormula.eval op (altFormulaShift y F) x = AltFormula.eval op F (x + y) := by
  rw [altFormulaShift, AltFormula.eval_mapInputs]
  congr 1
  funext i
  simp only [Literal.eval, Pi.add_apply, Bool.add_eq_xor]
  cases x i <;> cases y i <;> rfl

/-- Linear-translate PRG fooling invariance for `AltFormula`: if `G` fools every `AltFormula N d` of
size `≤ S` within `tol`, then every XOR translate `z ↦ G z + y` also fools them within `tol`. -/
theorem prg_translate_fools_altFormula {seedLen N d S tol : ℕ} (op : AltOp)
    (G : BitString seedLen → BitString N) (y : BitString N)
    (hGFools : ∀ F : AltFormula N d, F.size ≤ S → FoolsWithTol G (AltFormula.eval op F) tol) :
    ∀ A : AltFormula N d, A.size ≤ S →
      FoolsWithTol (fun z => G z + y) (AltFormula.eval op A) tol := by
  intro A hASize
  let F := altFormulaShift y A
  have hBase := hGFools F (by simpa [F] using hASize)
  unfold FoolsWithTol at hBase ⊢
  have hSeedEq : (Finset.univ.filter fun z : BitString seedLen =>
      AltFormula.eval op F (G z) = true) =
      (Finset.univ.filter fun z : BitString seedLen =>
        AltFormula.eval op A (G z + y) = true) := by
    ext z; simp [F]
  have hUnifEq : (Finset.univ.filter fun x : BitString N => AltFormula.eval op F x = true).card =
      (Finset.univ.filter fun x : BitString N => AltFormula.eval op A x = true).card := by
    have hFilt : (Finset.univ.filter fun x : BitString N => AltFormula.eval op F x = true) =
        (Finset.univ.filter fun x : BitString N => AltFormula.eval op A (x + y) = true) := by
      ext x; simp [F]
    rw [hFilt, card_filter_comp_add]
  simpa only [hSeedEq, hUnifEq] using hBase

/-- Hard-translate `MCSP` rejection: XORing a size-`≤ sG` truth table with a truth table of
circuit complexity `> sG + f + 4` yields a no-instance of `MCSP[f]`. -/
theorem mcsp_add_hard_notMem {m sG f : ℕ} {gTT yHard : BitString (2 ^ m)}
    (hgYes : (⟨m, gTT, sG⟩ : MCSP.Instance) ∈ MCSP)
    (hyHard : sG + f + 4 < complexity interpretation (single ((MCSP.truthTable m).symm yHard))) :
    (⟨m, gTT + yHard, f⟩ : MCSP.Instance) ∉ MCSP := by
  intro hXorMem
  have hG : complexity interpretation (single ((MCSP.truthTable m).symm gTT)) ≤ sG := hgYes
  have hX : complexity interpretation (single ((MCSP.truthTable m).symm (gTT + yHard))) ≤ f :=
    hXorMem
  have hEqY : (MCSP.truthTable m).symm yHard =
      fun z => (MCSP.truthTable m).symm gTT z ^^ (MCSP.truthTable m).symm (gTT + yHard) z := by
    funext z
    simp only [MCSP.truthTable_symm_apply, Pi.add_apply, Bool.add_eq_xor]
    cases gTT (BitString.equivFin m z) <;> cases yHard (BitString.equivFin m z) <;> rfl
  have hComb := complexity_xor_le ((MCSP.truthTable m).symm gTT)
    ((MCSP.truthTable m).symm (gTT + yHard))
  rw [← hEqY] at hComb
  omega

/-- PRG separation for `MCSP`: any generator `G` outputting `MCSP[s]` truth tables that fools `A`
within `tol` (where `tol + 2 ^ seedLen * 2 ^ computableFunctionsLogBound m s < 2 ^ seedLen *
2 ^ (2 ^ m)`) witnesses that `A` fails to decide `MCSP[s]`. -/
theorem exists_disagree_mcsp_of_fools {seedLen m s tol : ℕ}
    (G : BitString seedLen → BitString (2 ^ m)) (A : BooleanFunction (2 ^ m))
    (hGYes : ∀ z : BitString seedLen, (⟨m, G z, s⟩ : MCSP.Instance) ∈ MCSP)
    (hFools : FoolsWithTol G A tol)
    (hGap : tol + 2 ^ seedLen * 2 ^ computableFunctionsLogBound m s < 2 ^ seedLen * 2 ^ (2 ^ m)) :
    ∃ x : BitString (2 ^ m), ¬(A x = true ↔ (⟨m, x, s⟩ : MCSP.Instance) ∈ MCSP) := by
  by_contra hAllEq
  push Not at hAllEq
  unfold FoolsWithTol at hFools
  dsimp only at hFools
  have hAllSeed : (Finset.univ.filter fun z : BitString seedLen => A (G z) = true).card =
      2 ^ seedLen := by
    have hU : (Finset.univ.filter fun z : BitString seedLen => A (G z) = true) = Finset.univ := by
      ext z; simp [(hAllEq (G z)).mpr (hGYes z)]
    rw [hU, Finset.card_univ, BitString.card]
  have hSparse : (Finset.univ.filter fun x : BitString (2 ^ m) => A x = true).card ≤
      2 ^ computableFunctionsLogBound m s := by
    have hSetEq : ({T : BitString (2 ^ m) | (⟨m, T, s⟩ : MCSP.Instance) ∈ MCSP}).ncard =
        (Finset.univ.filter fun x : BitString (2 ^ m) => A x = true).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext T
      simpa using (hAllEq T).symm
    rw [← hSetEq, MCSP.ncard_setOf_mem]
    exact card_computableFunctions_le_two_pow m s
  rw [hAllSeed] at hFools
  have hUpper := hFools.1
  have hMulLe : ((2 ^ seedLen : ℕ) : ℤ) *
      ((Finset.univ.filter fun x : BitString (2 ^ m) => A x = true).card : ℤ) ≤
      ((2 ^ seedLen : ℕ) : ℤ) * ((2 ^ computableFunctionsLogBound m s : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hSparse) (by positivity)
  have hGapZ : (tol : ℤ) + ((2 ^ seedLen : ℕ) : ℤ) *
      ((2 ^ computableFunctionsLogBound m s : ℕ) : ℤ) <
      ((2 ^ seedLen : ℕ) : ℤ) * ((2 ^ (2 ^ m) : ℕ) : ℤ) := by
    exact_mod_cast hGap
  linarith

/-- Constructive `MCSP` lower-bound amplification to `P ≠ NP`: for any super-polylog threshold
`f`, an `NPIndexedRefuters` refuter producing infinitely many `2 ^ m`-bit no-instances of
`GapMCSP.yesSet f` (refuting `⊤`) implies `P ≠ NP`. -/
theorem P_ne_NP_of_mcsp_refuter_against_top
    (f : ℕ → ℕ)
    (hfSuperPolylog : ∀ D : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (m + 2) ^ D ≤ f m)
    (hRefuter : ∃ R ∈ NPIndexedRefuters,
      ∃ᶠ m in atTop, R (unaryWord (2 ^ m)) ∉ GapMCSP.yesSet f) :
    Complexity.P encBits ≠ Complexity.NP encBits := by
  intro hPeqNP
  rcases hRefuter with ⟨R, hRMem, hFreq⟩
  rcases (NPIndexedRefuters_subset_PPolyIndexedRefuters_of_P_eq_NP hPeqNP hRMem).2 with ⟨D, hD⟩
  rcases hfSuperPolylog D with ⟨M₀, hM₀⟩
  obtain ⟨m, hmGe, hNotMem⟩ := (Filter.frequently_atTop.mp hFreq) M₀
  have hLen := hRMem.1 (2 ^ m)
  have hYes : (⟨m, BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m))), f m⟩ : MCSP.Instance) ∈ MCSP :=
    MCSP.mem_of_le (hD m).2 (hM₀ m hmGe)
  have hInYes : R (unaryWord (2 ^ m)) ∈ GapMCSP.yesSet f := by
    rw [← BitString.ofFn_ofList hLen, GapMCSP.ofFn_mem_yesSet_iff_mem_MCSP]
    exact hYes
  exact hNotMem hInYes

/-- Conditional PRG win-win `AltFormula` refuter for `MCSP` from `Σ₂` circuit hardness. -/
theorem exists_mcsp_altFormula_refuter_of_sigmaP_two_hard {seedLen m sG f d S tol : ℕ} (op : AltOp)
    (G : BitString seedLen → BitString (2 ^ m))
    (hsGf : sG ≤ f)
    (hGYes : ∀ z : BitString seedLen, (⟨m, G z, sG⟩ : MCSP.Instance) ∈ MCSP)
    (hGFools : ∀ B : AltFormula (2 ^ m) d, B.size ≤ S → FoolsWithTol G (AltFormula.eval op B) tol)
    (hTol : 2 * tol < 2 ^ seedLen * 2 ^ (2 ^ m))
    (hSigmaHard : ∃ F_hard : Language Bool,
      (F_hard : Set (List Bool)) ∈ Complexity.SigmaP 2 encBits ∧
      sG + f + 4 < complexity interpretation (single (F_hard.slice m))) :
    ∃ F_hard : Language Bool, (F_hard : Set (List Bool)) ∈ Complexity.SigmaP 2 encBits ∧
      ∀ A : AltFormula (2 ^ m) d, A.size ≤ S →
        ∃ w : BitString (2 ^ m),
          ((∃ z : BitString seedLen, w = G z) ∨
           (∃ z : BitString seedLen, w = G z + MCSP.truthTable m (F_hard.slice m))) ∧
          ¬(AltFormula.eval op A w = true ↔ (⟨m, w, f⟩ : MCSP.Instance) ∈ MCSP) := by
  rcases hSigmaHard with ⟨F_hard, hSigma2, hFHard⟩
  refine ⟨F_hard, hSigma2, fun A hASize => ?_⟩
  let N := 2 ^ m
  let yHard := MCSP.truthTable m (F_hard.slice m)
  let cntA := (Finset.univ.filter fun x : BitString N => AltFormula.eval op A x = true).card
  by_cases hHalf : 2 * cntA ≤ 2 ^ N
  · have hExFalse : ∃ z : BitString seedLen, AltFormula.eval op A (G z) = false := by
      by_contra hAllTrue
      push Not at hAllTrue
      have hAllTrue' : ∀ z : BitString seedLen, AltFormula.eval op A (G z) = true := fun z => by
        cases hV : AltFormula.eval op A (G z)
        · exact absurd hV (hAllTrue z)
        · rfl
      have hCardSeed : (Finset.univ.filter fun z : BitString seedLen =>
          AltFormula.eval op A (G z) = true).card = 2 ^ seedLen := by
        have hU : (Finset.univ.filter fun z : BitString seedLen =>
            AltFormula.eval op A (G z) = true) = Finset.univ := by ext z; simp [hAllTrue' z]
        rw [hU, Finset.card_univ, BitString.card]
      have hFoolA := hGFools A hASize
      unfold FoolsWithTol at hFoolA
      dsimp only at hFoolA
      rw [hCardSeed] at hFoolA
      have hUpper := hFoolA.1
      have hHalfZ : 2 * (cntA : ℤ) ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast hHalf
      have hTolZ : 2 * (tol : ℤ) < ((2 ^ seedLen : ℕ) : ℤ) * ((2 ^ N : ℕ) : ℤ) := by
        exact_mod_cast hTol
      have hSeedPos : (0 : ℤ) ≤ ((2 ^ seedLen : ℕ) : ℤ) := by positivity
      nlinarith
    rcases hExFalse with ⟨z, hzFalse⟩
    have hMemF : (⟨m, G z, f⟩ : MCSP.Instance) ∈ MCSP := MCSP.mem_of_le (hGYes z) hsGf
    exact ⟨G z, Or.inl ⟨z, rfl⟩, by simp [hzFalse, hMemF]⟩
  · have hHalfGt : 2 ^ N < 2 * cntA := by omega
    have hShiftFools := prg_translate_fools_altFormula op G yHard hGFools A hASize
    have hExTrue : ∃ z : BitString seedLen, AltFormula.eval op A (G z + yHard) = true := by
      by_contra hNoTrue
      push Not at hNoTrue
      have hCardZero : (Finset.univ.filter fun z : BitString seedLen =>
          AltFormula.eval op A (G z + yHard) = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _; exact hNoTrue z
      unfold FoolsWithTol at hShiftFools
      dsimp only at hShiftFools
      rw [hCardZero] at hShiftFools
      have hLower : ((2 ^ seedLen : ℕ) : ℤ) * (cntA : ℤ) ≤ (tol : ℤ) := by
        simpa [N, cntA] using hShiftFools.2
      have hHalfZ : ((2 ^ N : ℕ) : ℤ) < 2 * (cntA : ℤ) := by exact_mod_cast hHalfGt
      have hTolZ : 2 * (tol : ℤ) < ((2 ^ seedLen : ℕ) : ℤ) * ((2 ^ N : ℕ) : ℤ) := by
        exact_mod_cast hTol
      have hSeedPos : (0 : ℤ) < ((2 ^ seedLen : ℕ) : ℤ) := by positivity
      nlinarith
    rcases hExTrue with ⟨z, hzTrue⟩
    have hyHardGt :
        sG + f + 4 < complexity interpretation (single ((MCSP.truthTable m).symm yHard)) := by
      simpa [yHard] using hFHard
    have hNotMem : (⟨m, G z + yHard, f⟩ : MCSP.Instance) ∉ MCSP :=
      mcsp_add_hard_notMem (hGYes z) hyHardGt
    exact ⟨G z + yHard, Or.inr ⟨z, rfl⟩, by simp [hzTrue, hNotMem]⟩

/-- Masked `YES`-free Boolean function `A'(x) = (x ∉ MCSP[f]) ∧ A(x)`. -/
noncomputable def maskedMCSP {m : ℕ} (f : ℕ) (A : BooleanFunction (2 ^ m)) :
    BooleanFunction (2 ^ m) :=
  open scoped Classical in
  fun x => !decide ((⟨m, x, f⟩ : MCSP.Instance) ∈ MCSP) && A x

/-- Sparsity acceptance lower bound for `maskedMCSP`. -/
theorem maskedMCSP_accept_lower_bound (m f : ℕ) (A : BooleanFunction (2 ^ m)) :
    (Finset.univ.filter fun x : BitString (2 ^ m) => A x = true).card ≤
      (Finset.univ.filter fun x : BitString (2 ^ m) => maskedMCSP f A x = true).card +
      (Boolean.computableFunctions m f).ncard := by
  classical
  have hSub : (Finset.univ.filter fun x : BitString (2 ^ m) => A x = true) ⊆
      (Finset.univ.filter fun x : BitString (2 ^ m) => maskedMCSP f A x = true) ∪
      (Finset.univ.filter fun x : BitString (2 ^ m) => (⟨m, x, f⟩ : MCSP.Instance) ∈ MCSP) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, maskedMCSP] at hx ⊢
    by_cases hm : (⟨m, x, f⟩ : MCSP.Instance) ∈ MCSP
    · exact Or.inr hm
    · exact Or.inl (by simp [hm, hx])
  have hCardYes : (Finset.univ.filter fun x : BitString (2 ^ m) =>
      (⟨m, x, f⟩ : MCSP.Instance) ∈ MCSP).card = (Boolean.computableFunctions m f).ncard := by
    rw [← MCSP.ncard_setOf_mem, ← Set.ncard_coe_finset]
    congr 1; ext T; simp
  calc (Finset.univ.filter fun x : BitString (2 ^ m) => A x = true).card
      ≤ ((Finset.univ.filter fun x : BitString (2 ^ m) => maskedMCSP f A x = true) ∪
         (Finset.univ.filter fun x : BitString (2 ^ m) =>
           (⟨m, x, f⟩ : MCSP.Instance) ∈ MCSP)).card := Finset.card_le_card hSub
    _ ≤ (Finset.univ.filter fun x : BitString (2 ^ m) => maskedMCSP f A x = true).card +
        (Finset.univ.filter fun x : BitString (2 ^ m) =>
          (⟨m, x, f⟩ : MCSP.Instance) ∈ MCSP).card := Finset.card_union_le _ _
    _ = (Finset.univ.filter fun x : BitString (2 ^ m) => maskedMCSP f A x = true).card +
        (Boolean.computableFunctions m f).ncard := by rw [hCardYes]

/-- Unconditional sparse win-win refuter for `MCSP[f]`: combining a generator `G` supported on
yes-instances with a generator `G'` fooling `maskedMCSP f A` refutes `A` whenever `MCSP[f]` is
sufficiently sparse. -/
theorem exists_mcsp_refuter_via_sparsity {s₁ s₂ m f tol₁ tol₂ : ℕ}
    (G : BitString s₁ → BitString (2 ^ m))
    (G' : BitString s₂ → BitString (2 ^ m))
    (A : BooleanFunction (2 ^ m))
    (hGYes : ∀ z : BitString s₁, (⟨m, G z, f⟩ : MCSP.Instance) ∈ MCSP)
    (hGFools : FoolsWithTol G A tol₁)
    (hTol₁ : 2 * tol₁ < 2 ^ s₁ * 2 ^ (2 ^ m))
    (hG'Fools : FoolsWithTol G' (maskedMCSP f A) tol₂)
    (hTol₂ : 2 * tol₂ + 2 * 2 ^ s₂ * (Boolean.computableFunctions m f).ncard <
      2 ^ s₂ * 2 ^ (2 ^ m)) :
    ∃ w : BitString (2 ^ m),
      ((∃ z : BitString s₁, w = G z) ∨ (∃ z' : BitString s₂, w = G' z')) ∧
      ¬(A w = true ↔ (⟨m, w, f⟩ : MCSP.Instance) ∈ MCSP) := by
  let N := 2 ^ m
  let cntA := (Finset.univ.filter fun x : BitString N => A x = true).card
  by_cases hHalf : 2 * cntA ≤ 2 ^ N
  · have hExFalse : ∃ z : BitString s₁, A (G z) = false := by
      by_contra hAllTrue
      push Not at hAllTrue
      have hAllTrue' : ∀ z : BitString s₁, A (G z) = true := fun z => by
        cases hV : A (G z)
        · exact absurd hV (hAllTrue z)
        · rfl
      have hCardS₁ : (Finset.univ.filter fun z : BitString s₁ => A (G z) = true).card = 2 ^ s₁ := by
        have hU : (Finset.univ.filter fun z : BitString s₁ => A (G z) = true) = Finset.univ := by
          ext z; simp [hAllTrue' z]
        rw [hU, Finset.card_univ, BitString.card]
      unfold FoolsWithTol at hGFools
      dsimp only at hGFools
      rw [hCardS₁] at hGFools
      have hUpper := hGFools.1
      have hHalfZ : 2 * (cntA : ℤ) ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast hHalf
      have hTolZ : 2 * (tol₁ : ℤ) < ((2 ^ s₁ : ℕ) : ℤ) * ((2 ^ N : ℕ) : ℤ) := by
        exact_mod_cast hTol₁
      have hPos : (0 : ℤ) ≤ ((2 ^ s₁ : ℕ) : ℤ) := by positivity
      nlinarith
    rcases hExFalse with ⟨z, hzF⟩
    exact ⟨G z, Or.inl ⟨z, rfl⟩, by simp [hzF, hGYes z]⟩
  · have hHalfGt : 2 ^ N < 2 * cntA := by omega
    have hMaskedLB := maskedMCSP_accept_lower_bound m f A
    let cntM := (Finset.univ.filter fun x : BitString N => maskedMCSP f A x = true).card
    have hExMasked : ∃ z' : BitString s₂, maskedMCSP f A (G' z') = true := by
      by_contra hNone
      push Not at hNone
      have hCardZero : (Finset.univ.filter fun z' : BitString s₂ =>
          maskedMCSP f A (G' z') = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z' _; exact hNone z'
      unfold FoolsWithTol at hG'Fools
      dsimp only at hG'Fools
      rw [hCardZero] at hG'Fools
      have hLower : ((2 ^ s₂ : ℕ) : ℤ) * (cntM : ℤ) ≤ (tol₂ : ℤ) := by
        simpa [N, cntM] using hG'Fools.2
      have hMlbZ : (cntA : ℤ) ≤ (cntM : ℤ) + ((Boolean.computableFunctions m f).ncard : ℤ) := by
        exact_mod_cast hMaskedLB
      have hHalfZ : ((2 ^ N : ℕ) : ℤ) < 2 * (cntA : ℤ) := by exact_mod_cast hHalfGt
      have hTolZ : 2 * (tol₂ : ℤ) + 2 * ((2 ^ s₂ : ℕ) : ℤ) *
          ((Boolean.computableFunctions m f).ncard : ℤ) <
          ((2 ^ s₂ : ℕ) : ℤ) * ((2 ^ N : ℕ) : ℤ) := by
        exact_mod_cast hTol₂
      have hPos : (0 : ℤ) < ((2 ^ s₂ : ℕ) : ℤ) := by positivity
      nlinarith
    rcases hExMasked with ⟨z', hz'⟩
    unfold maskedMCSP at hz'
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hz'
    have hNotMem : (⟨m, G' z', f⟩ : MCSP.Instance) ∉ MCSP := decide_eq_false_iff_not.mp hz'.1
    exact ⟨G' z', Or.inr ⟨z', rfl⟩, by simp [hNotMem, hz'.2]⟩

/-- Concrete dual-branch non-vacuity witness for `exists_mcsp_refuter_via_sparsity` at `m = 2`,
`f = 0`, exercising both win-win branches against `constFalse` and `constTrue`. -/
theorem mcsp_sparsity_win_win_witness_m2_f0 :
    (∃ w : BitString (2 ^ 2),
      ¬((fun _ : BitString (2 ^ 2) => false) w = true ↔ (⟨2, w, 0⟩ : MCSP.Instance) ∈ MCSP)) ∧
    (∃ w : BitString (2 ^ 2),
      ¬((fun _ : BitString (2 ^ 2) => true) w = true ↔ (⟨2, w, 0⟩ : MCSP.Instance) ∈ MCSP)) := by
  let G : BitString 0 → BitString (2 ^ 2) := fun _ => MCSP.truthTable 2 (fun x : BitString 2 => x 0)
  have hGYes : ∀ z : BitString 0, (⟨2, G z, 0⟩ : MCSP.Instance) ∈ MCSP := by
    intro _
    rw [MCSP.mk_truthTable_mem_iff, complexity_single_proj]
  have hCard0 : (Boolean.computableFunctions 2 0).ncard ≤ 2 := by
    have hSub : Boolean.computableFunctions 2 0 ⊆
        Set.range (fun i : Fin 2 => fun x : BitString 2 => x i) := by
      intro f hf
      rw [mem_computableFunctions_iff_complexity_le] at hf
      by_contra hNotProj
      have hGe1 : 1 ≤ complexity interpretation (single f) :=
        one_le_complexity_single fun i hEq => hNotProj ⟨i, hEq.symm⟩
      omega
    have hRangeEq : Set.range (fun i : Fin 2 => fun x : BitString 2 => x i) =
        ((Finset.univ.image fun i : Fin 2 => fun x : BitString 2 => x i) :
          Set (BooleanFunction 2)) := by
      ext f; simp
    calc (Boolean.computableFunctions 2 0).ncard
        ≤ (Set.range (fun i : Fin 2 => fun x : BitString 2 => x i)).ncard :=
          Set.ncard_le_ncard hSub (Set.finite_range _)
      _ = (Finset.univ.image fun i : Fin 2 => fun x : BitString 2 => x i).card := by
          rw [hRangeEq, Set.ncard_coe_finset]
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by simp
  have hGap2 : 2 * 0 + 2 * 2 ^ 4 * (Boolean.computableFunctions 2 0).ncard <
      2 ^ 4 * 2 ^ (2 ^ 2) := by
    omega
  constructor
  · have hGF0 : FoolsWithTol G (fun _ => false) 0 := by unfold FoolsWithTol; simp
    rcases exists_mcsp_refuter_via_sparsity G id (fun _ => false) hGYes hGF0 (by omega)
        (foolsWithTol_id_zero _) hGap2 with ⟨w, -, hw⟩
    exact ⟨w, hw⟩
  · have hGF1 : FoolsWithTol G (fun _ => true) 0 := by unfold FoolsWithTol; simp
    rcases exists_mcsp_refuter_via_sparsity G id (fun _ => true) hGYes hGF1 (by omega)
        (foolsWithTol_id_zero _) hGap2 with ⟨w, -, hw⟩
    exact ⟨w, hw⟩

/-- Zero-suffix padding `y ++ 0 ^ (N - |y|)` to length `N`. -/
def padRightZeros (y : List Bool) (N : ℕ) : List Bool :=
  y ++ List.replicate (N - y.length) false

theorem length_padRightZeros {y : List Bool} {N : ℕ} (hLe : y.length ≤ N) :
    (padRightZeros y N).length = N := by
  simp only [padRightZeros, List.length_append, List.length_replicate]
  omega

/-- Zero-padding preserves membership in `Language.ofSlices parity`. -/
theorem mem_ofSlices_parity_padRightZeros (y : List Bool) (N : ℕ) :
    padRightZeros y N ∈ Language.ofSlices parity ↔ y ∈ Language.ofSlices parity := by
  have hFoldFalse : ∀ (acc : Bool) (k : ℕ), (List.replicate k false).foldl bne acc = acc := by
    intro acc k
    induction k generalizing acc with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  have hFoldEq : ∀ w : List Bool, w ∈ Language.ofSlices parity ↔ w.foldl bne false = true := by
    intro w
    change parity w.length (fun i => w[i]) = true ↔ w.foldl bne false = true
    rw [← foldl_bne_eq_parity w]
  rw [hFoldEq, hFoldEq, padRightZeros, List.foldl_append, hFoldFalse]

/-- Oblivious list-refuter for `parity`: the `2 ^ m`-element list of zero-padded `m`-bit strings
refutes any language `A` failing to compute `parity m` on the zero-padded `m`-bit slice. -/
theorem parity_oblivious_list_refuter {A : Language Bool} {m N : ℕ} (hmLe : m ≤ N)
    (hFail : ∃ y : BitString m,
      ¬(padRightZeros (List.ofFn y) N ∈ A ↔ parity m y = true)) :
    (BitString.enumList m).length = 2 ^ m ∧
    ∃ w ∈ (BitString.enumList m).map (fun u => padRightZeros u N),
      w.length = N ∧ ¬(w ∈ A ↔ w ∈ Language.ofSlices parity) := by
  refine ⟨BitString.length_enumList m, ?_⟩
  rcases hFail with ⟨y, hyNe⟩
  refine ⟨padRightZeros (List.ofFn y) N,
    List.mem_map.mpr ⟨List.ofFn y, BitString.mem_enumList.mpr List.length_ofFn, rfl⟩,
    length_padRightZeros (by simpa using hmLe), ?_⟩
  rw [mem_ofSlices_parity_padRightZeros]
  have hParityMem : List.ofFn y ∈ Language.ofSlices parity ↔ parity m y = true := by
    rw [← Language.slice_eq_true_iff, Language.slice_ofSlices]
  rwa [hParityMem]

/-- Small-circuit functions (`Boolean.computableFunctions n (2 ^ n / (5 * n))`) evade the largeness
condition of Razborov–Rudich natural proofs (`NaturalProof.IsLarge`). -/
theorem not_isLarge_computableFunctions :
    ¬NaturalProof.IsLarge (fun n => Boolean.computableFunctions n (2 ^ n / (5 * n))) := by
  rintro ⟨c, hc⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hc
  let n := max (max N₀ 16) (4 * c + 9)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnc : 4 * c + 9 ≤ n := le_max_right _ _
  have hLarge := hN₀ n hnN₀
  have hCount := card_computableFunctions_two_pow_div_five_mul_le hn16
  have hComb : 2 ^ 2 ^ n ≤ 2 ^ (c * n + 2 ^ n / 4) := by
    calc 2 ^ 2 ^ n
        ≤ 2 ^ (c * n) * (Boolean.computableFunctions n (2 ^ n / (5 * n))).ncard := hLarge
      _ ≤ 2 ^ (c * n) * 2 ^ (2 ^ n / 4) := Nat.mul_le_mul_left _ hCount
      _ = 2 ^ (c * n + 2 ^ n / 4) := (pow_add 2 _ _).symm
  have hExp : 2 ^ n ≤ c * n + 2 ^ n / 4 := (Nat.pow_le_pow_iff_right one_lt_two).mp hComb
  have hQuad : ∀ k : ℕ, 9 ≤ k → 4 * k * k < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk9 : 9 ≤ k := hk
      have hstep : 4 * (k + 1) * (k + 1) ≤ 2 * (4 * k * k) := by nlinarith
      rw [pow_succ, mul_comm (2 ^ k) 2]
      omega
  have hBig : 4 * n * n < 2 ^ n := hQuad n (by omega)
  have hcn : 4 * (c * n) ≤ 4 * n * n := by nlinarith
  omega

/-- Complete derandomization (`P = BPP`) from an `E`-computable exponential `MCSP` refuter: if the
bit-index language of a refuter `R` lies in `Complexity.E encBits`, and for some `γ > 0` and all
sufficiently large `m` the `2 ^ m`-bit string `R (1 ^ (2 ^ m))` refutes `⊤` on `MCSP` at threshold
`⌊2 ^ (γ * m)⌋`, then `P enc = BPP enc` for every encoding `enc`. -/
theorem P_eq_BPP_of_exponential_MCSP_refuter
    (R : List Bool → List Bool)
    (hE : (Language.ofSlices (refuterIndexFunc R) : Set (List Bool)) ∈ Complexity.E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hHard : ∀ᶠ m : ℕ in atTop,
      (R (unaryWord (2 ^ m))).length = 2 ^ m ∧
      R (unaryWord (2 ^ m)) ∉ GapMCSP.yesSet (fun k => ⌊(2 : ℝ) ^ (γ * k)⌋₊))
    {α : Type} (enc : α ↪ List Bool) :
    Complexity.P enc = Complexity.BPP enc := by
  refine Complexity.P_eq_BPP_of_eventually_two_pow_le_complexity hE hγ ?_ enc
  filter_upwards [hHard] with m ⟨hLen, hNotMem⟩
  rw [Language.slice_ofSlices]
  rw [← BitString.ofFn_ofList hLen, GapMCSP.ofFn_mem_yesSet_iff] at hNotMem
  have hGt : ⌊(2 : ℝ) ^ (γ * m)⌋₊ <
      complexity interpretation (single (refuterIndexFunc R m)) := not_le.mp hNotMem
  have hFloor : (2 : ℝ) ^ (γ * m) < (⌊(2 : ℝ) ^ (γ * m)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hCast : (⌊(2 : ℝ) ^ (γ * m)⌋₊ : ℝ) + 1 ≤
      (complexity interpretation (single (refuterIndexFunc R m)) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hGt
  linarith

/-- Complete derandomization (`P = BPP`) from an `E`-computable truth-table Range Avoidance solver:
if a length-preserving map `R` whose bit-index language lies in `Complexity.E encBits` eventually
avoids a family of truth-table generators `G m` covering all circuits of size `≤ ⌊2 ^ (γ * m)⌋`,
then `P enc = BPP enc` for every encoding `enc`. -/
theorem P_eq_BPP_of_rangeAvoidance_solver
    (R : List Bool → List Bool)
    (hE : (Language.ofSlices (refuterIndexFunc R) : Set (List Bool)) ∈ Complexity.E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (r : ℕ → ℕ)
    (G : ∀ m : ℕ, BitString (r m) → BitString (2 ^ m))
    (hCover : ∀ᶠ m : ℕ in atTop,
      ∀ T : BitString (2 ^ m),
        (⟨m, T, ⌊(2 : ℝ) ^ (γ * m)⌋₊⟩ : MCSP.Instance) ∈ MCSP →
        ∃ x : BitString (r m), G m x = T)
    (hAvoid : ∀ᶠ m : ℕ in atTop,
      (R (unaryWord (2 ^ m))).length = 2 ^ m ∧
      AvoidsRange (G m) (BitString.ofList (2 ^ m) (R (unaryWord (2 ^ m)))))
    {α : Type} (enc : α ↪ List Bool) :
    Complexity.P enc = Complexity.BPP enc := by
  refine P_eq_BPP_of_exponential_MCSP_refuter R hE hγ ?_ enc
  filter_upwards [hCover, hAvoid] with m hCov ⟨hLen, hAv⟩
  refine ⟨hLen, ?_⟩
  rw [← BitString.ofFn_ofList hLen, GapMCSP.ofFn_mem_yesSet_iff_mem_MCSP]
  exact (complexity_gt_of_avoids_surjective_smallCircuits (G m) hCov hAv).1

/-! ## : Pseudo-Deterministic List-Refuters, `⊕SAT` / `#SAT`, and Non-Constructivity -/

/-- Randomized single-output refuter extracted from branch `i` of a randomized list-refuter. -/
noncomputable def randBranchRefuter {Coin : Type} {c : ℕ}
    (RL : ℕ → Coin → Fin c → List Bool) (lenFun : Fin c → ℕ → ℕ)
    (i : Fin c) (inp : List Bool) (r : Coin) : List Bool :=
  open scoped Classical in
  let m := inp.length
  if h : ∃ n : ℕ, lenFun i n = m then
    let cand := RL (Classical.choose h) r i
    if cand.length = m then cand else unaryWord m
  else
    unaryWord m

open Classical in
/-- Pseudo-deterministic randomized list-refuters collapse to a single randomized branch preserving
the exact success-coin lower bound `k`. -/
theorem exists_branch_of_pseudodet_list_refuter {Coin : Type} [Fintype Coin] {c k : ℕ}
    (RL : ℕ → Coin → Fin c → List Bool)
    (canon : ℕ → Fin c → List Bool)
    (lenFun : Fin c → ℕ → ℕ)
    (L A : Language Bool)
    (hStrictMono : ∀ i : Fin c, StrictMono (lenFun i))
    (hLenGe : ∀ (i : Fin c) (n : ℕ), n ≤ lenFun i n)
    (hCanonLen : ∀ (n : ℕ) (i : Fin c), (canon n i).length = lenFun i n)
    (hPseudoDet : ∀ n : ℕ,
      k ≤ (Finset.univ.filter fun r : Coin => ∀ j : Fin c, RL n r j = canon n j).card)
    (hRefFreq : ∃ᶠ n in atTop, ∃ i : Fin c, ¬(canon n i ∈ A ↔ canon n i ∈ L)) :
    ∃ i : Fin c,
      (∀ (m : ℕ) (r : Coin), (randBranchRefuter RL lenFun i (unaryWord m) r).length = m) ∧
      ∃ᶠ m in atTop,
        k ≤ (Finset.univ.filter fun r : Coin =>
          ¬(randBranchRefuter RL lenFun i (unaryWord m) r ∈ A ↔
            randBranchRefuter RL lenFun i (unaryWord m) r ∈ L)).card := by
  obtain ⟨i, hiFreq⟩ := frequently_fin_exists hRefFreq
  refine ⟨i, ?_, ?_⟩
  · intro m r
    unfold randBranchRefuter
    simp only [length_unaryWord]
    split_ifs with hEx hCLen
    · exact hCLen
    · exact length_unaryWord m
    · exact length_unaryWord m
  · rw [Filter.frequently_atTop]
    intro M
    obtain ⟨n, hnM, hNe⟩ := (Filter.frequently_atTop.mp hiFreq) M
    refine ⟨lenFun i n, le_trans hnM (hLenGe i n), ?_⟩
    refine le_trans (hPseudoDet n) (Finset.card_le_card ?_)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hri : RL n r i = canon n i := hr i
    have hBr : randBranchRefuter RL lenFun i (unaryWord (lenFun i n)) r = canon n i := by
      unfold randBranchRefuter
      simp only [length_unaryWord]
      have hEx : ∃ n' : ℕ, lenFun i n' = lenFun i n := ⟨n, rfl⟩
      simp only [hEx, ↓reduceDIte]
      have hChoose : Classical.choose hEx = n :=
        (hStrictMono i).injective (Classical.choose_spec hEx)
      simp only [hChoose, hri, hCanonLen n i, ↓reduceIte]
    rw [hBr]
    exact hNe

/-- Non-pseudo-deterministic two-slot list-refuter swapping `yHard` and `yEasy` on a fair coin. -/
def swapCoinListRefuter (yHard yEasy : List Bool) (r : Bool) : Fin 2 → List Bool
  | ⟨0, _⟩ => if r then yEasy else yHard
  | ⟨1, _⟩ => if r then yHard else yEasy

open Classical in
/-- Sharpness barrier for randomized list-refuter conversion without pseudo-determinism:
`swapCoinListRefuter` succeeds as a list-refuter on `2 / 2` coins, yet every fixed branch succeeds
on only `1 / 2` of coins. -/
theorem swapCoinListRefuter_half_barrier (L A : Language Bool) (yHard yEasy : List Bool)
    (hHard : ¬(yHard ∈ A ↔ yHard ∈ L)) (hEasy : yEasy ∈ A ↔ yEasy ∈ L) :
    (∀ r : Bool, ∃ i : Fin 2,
      ¬(swapCoinListRefuter yHard yEasy r i ∈ A ↔ swapCoinListRefuter yHard yEasy r i ∈ L)) ∧
    (∀ i : Fin 2,
      (Finset.univ.filter fun r : Bool =>
        ¬(swapCoinListRefuter yHard yEasy r i ∈ A ↔
          swapCoinListRefuter yHard yEasy r i ∈ L)).card = 1) := by
  constructor
  · intro r
    cases r
    · exact ⟨⟨0, by omega⟩, hHard⟩
    · exact ⟨⟨1, by omega⟩, hHard⟩
  · intro i
    fin_cases i
    · have hFilt : (Finset.univ.filter fun r : Bool =>
          ¬(swapCoinListRefuter yHard yEasy r ⟨0, by omega⟩ ∈ A ↔
            swapCoinListRefuter yHard yEasy r ⟨0, by omega⟩ ∈ L)) = {false} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases r
        · exact ⟨fun _ => rfl, fun _ => hHard⟩
        · exact ⟨fun h => (h hEasy).elim, Bool.noConfusion⟩
      rw [hFilt, Finset.card_singleton]
    · have hFilt : (Finset.univ.filter fun r : Bool =>
          ¬(swapCoinListRefuter yHard yEasy r ⟨1, by omega⟩ ∈ A ↔
            swapCoinListRefuter yHard yEasy r ⟨1, by omega⟩ ∈ L)) = {true} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases r
        · exact ⟨fun h => (h hEasy).elim, Bool.noConfusion⟩
        · exact ⟨fun _ => rfl, fun _ => hHard⟩
      rw [hFilt, Finset.card_singleton]

/-- Parity of the declared model count of a `CNF` formula (`⊕SAT`). -/
def cnfParitySatOn {V : Type*} [DecidableEq V] (declared : Finset V) (φ : CNF V) : Bool :=
  decide (φ.modelCountOn declared % 2 = 1)

/-- Exact `⊕SAT` cofactor self-reducibility derived directly from
`CNF.modelCountOn_eq_add_restrict`. -/
theorem cnf_parity_cofactor_split {V : Type*} [DecidableEq V] (φ : CNF V)
    (declared : Finset V) {v : V} (hv : v ∈ declared) :
    cnfParitySatOn declared φ =
      (cnfParitySatOn (declared.erase v) (φ.restrict v false) ^^
       cnfParitySatOn (declared.erase v) (φ.restrict v true)) := by
  unfold cnfParitySatOn
  rw [CNF.modelCountOn_eq_add_restrict φ declared hv]
  rcases Nat.mod_two_eq_zero_or_one ((φ.restrict v false).modelCountOn (declared.erase v)) with
    h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one ((φ.restrict v true).modelCountOn (declared.erase v)) with
    h1 | h1
  · have hs : ((φ.restrict v false).modelCountOn (declared.erase v) +
        (φ.restrict v true).modelCountOn (declared.erase v)) % 2 = 0 := by omega
    simp [hs, h0, h1]
  · have hs : ((φ.restrict v false).modelCountOn (declared.erase v) +
        (φ.restrict v true).modelCountOn (declared.erase v)) % 2 = 1 := by omega
    simp [hs, h0, h1]
  · have hs : ((φ.restrict v false).modelCountOn (declared.erase v) +
        (φ.restrict v true).modelCountOn (declared.erase v)) % 2 = 1 := by omega
    simp [hs, h0, h1]
  · have hs : ((φ.restrict v false).modelCountOn (declared.erase v) +
        (φ.restrict v true).modelCountOn (declared.erase v)) % 2 = 0 := by omega
    simp [hs, h0, h1]

/-- Three-query `⊕P` parity violation extraction from a single self-reducibility failure. -/
theorem parityP_xor_violation_three_queries {V : Type*} [DecidableEq V]
    (L A : List Bool → Bool) (R_red : Finset V → CNF V → List Bool)
    (declared : Finset V) {v : V} (hv : v ∈ declared) (φ : CNF V)
    (hSpecF : L (R_red declared φ) = cnfParitySatOn declared φ)
    (hSpec0 : L (R_red (declared.erase v) (φ.restrict v false)) =
      cnfParitySatOn (declared.erase v) (φ.restrict v false))
    (hSpec1 : L (R_red (declared.erase v) (φ.restrict v true)) =
      cnfParitySatOn (declared.erase v) (φ.restrict v true))
    (hViol : A (R_red declared φ) ≠
      (A (R_red (declared.erase v) (φ.restrict v false)) ^^
       A (R_red (declared.erase v) (φ.restrict v true)))) :
    ∃ q ∈ [R_red declared φ, R_red (declared.erase v) (φ.restrict v false),
           R_red (declared.erase v) (φ.restrict v true)], A q ≠ L q := by
  by_contra hAllEq
  push Not at hAllEq
  have eF : A (R_red declared φ) = L (R_red declared φ) := hAllEq _ (by simp)
  have e0 : A (R_red (declared.erase v) (φ.restrict v false)) =
      L (R_red (declared.erase v) (φ.restrict v false)) := hAllEq _ (by simp)
  have e1 : A (R_red (declared.erase v) (φ.restrict v true)) =
      L (R_red (declared.erase v) (φ.restrict v true)) := hAllEq _ (by simp)
  rw [eF, e0, e1, hSpecF, hSpec0, hSpec1, cnf_parity_cofactor_split φ declared hv] at hViol
  exact hViol rfl

/-- Valiant–Vazirani affine-hash odd-parity isolation: an empty solution set hashes to even count
`0` under every affine hash, while every nonempty `S : Finset (BitString M)` has an affine hash
isolating a unique element (odd count `1`). -/
theorem vv_affineHash_isolates_odd_parity {M : ℕ} (S : Finset (BitString M)) :
    (S = ∅ → ∀ (k : ℕ) (p : (Fin k → BitString M) × BitString k),
      (S.filter fun x => BitString.LinearHash.affineHash p x = 0).card % 2 = 0) ∧
    (S.Nonempty →
      ∃ p : (Fin (Nat.log 2 S.card + 2) → BitString M) × BitString (Nat.log 2 S.card + 2),
        (S.filter fun x => BitString.LinearHash.affineHash p x = 0).card = 1 ∧
        (S.filter fun x => BitString.LinearHash.affineHash p x = 0).card % 2 = 1) := by
  constructor
  · intro hEmpty k p
    subst hEmpty
    simp
  · intro hNe
    have hBound := ValiantVazirani.three_mul_two_pow_le_card_filter_card_filter_eq_one hNe
    have hPos : 0 < (Finset.univ.filter fun p :
        (Fin (Nat.log 2 S.card + 2) → BitString M) × BitString (Nat.log 2 S.card + 2) =>
          (S.filter fun x => BitString.LinearHash.affineHash p x = 0).card = 1).card := by
      have hPowPos : 0 < 3 * 2 ^ ((Nat.log 2 S.card + 2) * M + (Nat.log 2 S.card + 2)) := by
        positivity
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hPos
    have hOne := (Finset.mem_filter.mp hp).2
    exact ⟨p, hOne, by rw [hOne]⟩

/-- Win-win refuter case analysis combining Valiant–Vazirani isolation with `⊕SAT` cofactor
self-reducibility. -/
theorem parityP_vv_win_win_refuter {V : Type*} [DecidableEq V]
    (L A : List Bool → Bool) (R_red : Finset V → CNF V → List Bool)
    (qVV : List Bool) (hVVTrue : L qVV = true)
    (dsrList : List (List Bool))
    (declared : Finset V) {v : V} (hv : v ∈ declared) (φ : CNF V)
    (hSpecF : L (R_red declared φ) = cnfParitySatOn declared φ)
    (hSpec0 : L (R_red (declared.erase v) (φ.restrict v false)) =
      cnfParitySatOn (declared.erase v) (φ.restrict v false))
    (hSpec1 : L (R_red (declared.erase v) (φ.restrict v true)) =
      cnfParitySatOn (declared.erase v) (φ.restrict v true))
    (hDSRBranch : A qVV = true →
      (∃ q ∈ dsrList, A q ≠ L q) ∨
      A (R_red declared φ) ≠
        (A (R_red (declared.erase v) (φ.restrict v false)) ^^
         A (R_red (declared.erase v) (φ.restrict v true)))) :
    ∃ q ∈ (if A qVV = false then [qVV]
           else dsrList ++ [R_red declared φ, R_red (declared.erase v) (φ.restrict v false),
                            R_red (declared.erase v) (φ.restrict v true)]),
      A q ≠ L q := by
  split_ifs with hA0
  · exact ⟨qVV, by simp, by simp [hA0, hVVTrue]⟩
  · have hA1 : A qVV = true := by cases h : A qVV <;> simp_all
    rcases hDSRBranch hA1 with ⟨q, hqMem, hqNe⟩ | hViol
    · exact ⟨q, List.mem_append_left _ hqMem, hqNe⟩
    · rcases parityP_xor_violation_three_queries L A R_red declared hv φ hSpecF hSpec0 hSpec1 hViol
        with ⟨q, hqMem, hqNe⟩
      exact ⟨q, List.mem_append_right _ hqMem, hqNe⟩

/-- Three-query compression for `#SAT` additivity violations: whenever threshold queries for
`cnt φ = cnt φ₀ + cnt φ₁` yield inconsistent estimates `c ≠ a + b`, an explicit triple of queries
witnesses an error of `A`. -/
theorem pp_additivity_violation_three_queries {Formula : Type*}
    (L A : List Bool → Bool) (qGe : Formula → ℕ → List Bool) (cnt : Formula → ℕ)
    (hqSpec : ∀ (ψ : Formula) (S : ℕ), L (qGe ψ S) = decide (S ≤ cnt ψ))
    (φ φ₀ φ₁ : Formula) (hAdd : cnt φ = cnt φ₀ + cnt φ₁)
    (c a b : ℕ) (hViol : c ≠ a + b)
    (hcLow : c = 0 ∨ A (qGe φ c) = true) (hcHigh : A (qGe φ (c + 1)) = false)
    (haLow : a = 0 ∨ A (qGe φ₀ a) = true) (haHigh : A (qGe φ₀ (a + 1)) = false)
    (hbLow : b = 0 ∨ A (qGe φ₁ b) = true) (hbHigh : A (qGe φ₁ (b + 1)) = false) :
    ∃ q ∈ (if c < a + b then
             [qGe φ (c + 1), qGe φ₀ a, qGe φ₁ b]
           else
             [qGe φ c, qGe φ₀ (a + 1), qGe φ₁ (b + 1)]),
      A q ≠ L q := by
  split_ifs with hLt
  · by_contra hAllEq
    push Not at hAllEq
    have h1 : A (qGe φ (c + 1)) = L (qGe φ (c + 1)) := hAllEq _ (by simp)
    have h2 : A (qGe φ₀ a) = L (qGe φ₀ a) := hAllEq _ (by simp)
    have h3 : A (qGe φ₁ b) = L (qGe φ₁ b) := hAllEq _ (by simp)
    rw [hcHigh, hqSpec] at h1
    have hCntLt : ¬(c + 1 ≤ cnt φ) := by simpa using h1.symm
    have haLe : a ≤ cnt φ₀ := by
      rcases haLow with rfl | haT
      · exact Nat.zero_le _
      · rw [haT, hqSpec] at h2; simpa using h2.symm
    have hbLe : b ≤ cnt φ₁ := by
      rcases hbLow with rfl | hbT
      · exact Nat.zero_le _
      · rw [hbT, hqSpec] at h3; simpa using h3.symm
    omega
  · by_contra hAllEq
    push Not at hAllEq
    have h1 : A (qGe φ c) = L (qGe φ c) := hAllEq _ (by simp)
    have h2 : A (qGe φ₀ (a + 1)) = L (qGe φ₀ (a + 1)) := hAllEq _ (by simp)
    have h3 : A (qGe φ₁ (b + 1)) = L (qGe φ₁ (b + 1)) := hAllEq _ (by simp)
    have hcLe : c ≤ cnt φ := by
      rcases hcLow with rfl | hcT
      · omega
      · rw [hcT, hqSpec] at h1; simpa using h1.symm
    rw [haHigh, hqSpec] at h2
    rw [hbHigh, hqSpec] at h3
    have haLt : ¬(a + 1 ≤ cnt φ₀) := by simpa using h2.symm
    have hbLt : ¬(b + 1 ≤ cnt φ₁) := by simpa using h3.symm
    omega

/-! ### Time-Bounded Kolmogorov Complexity `K^t` and Non-Constructivity -/

/-- Finset of all binary strings of length at most `n`. -/
def wordsUpTo (n : ℕ) : Finset (List Bool) :=
  ((List.range (n + 1)).flatMap BitString.enumList).toFinset

@[simp]
theorem mem_wordsUpTo {n : ℕ} {w : List Bool} : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  simp only [wordsUpTo, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    BitString.mem_enumList]
  exact ⟨fun ⟨k, hk, hlen⟩ => by omega, fun h => ⟨w.length, by omega, rfl⟩⟩

/-- Finset of all binary strings of exact length `n`. -/
def wordsExact (n : ℕ) : Finset (List Bool) :=
  (BitString.enumList n).toFinset

@[simp]
theorem mem_wordsExact {n : ℕ} {w : List Bool} : w ∈ wordsExact n ↔ w.length = n := by
  simp [wordsExact]

theorem card_wordsExact (n : ℕ) : (wordsExact n).card = 2 ^ n := by
  have hNodup : (BitString.enumList n).Nodup :=
    (BitString.nodup_enum n).map List.ofFn_injective
  rw [wordsExact, List.toFinset_card_of_nodup hNodup, BitString.length_enumList]

/-- Finset of all binary strings strictly shorter than `m`, of cardinality `2 ^ m - 1`. -/
def wordsLt : ℕ → Finset (List Bool)
  | 0 => ∅
  | m + 1 => wordsUpTo m

@[simp]
theorem mem_wordsLt {m : ℕ} {w : List Bool} : w ∈ wordsLt m ↔ w.length < m := by
  cases m with
  | zero => simp [wordsLt]
  | succ m => simp only [wordsLt, mem_wordsUpTo]; omega

theorem card_wordsLt_add_one (m : ℕ) : (wordsLt m).card + 1 = 2 ^ m := by
  induction m with
  | zero => simp [wordsLt]
  | succ m ih =>
    have hUnion : wordsLt (m + 1) = wordsLt m ∪ wordsExact m := by
      ext w; simp only [mem_wordsLt, Finset.mem_union, mem_wordsExact]; omega
    have hDisj : Disjoint (wordsLt m) (wordsExact m) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [mem_wordsLt] at h1
      rw [mem_wordsExact] at h2
      omega
    rw [hUnion, Finset.card_union_of_disjoint hDisj, card_wordsExact]
    have hPow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Concrete `t`-time-bounded Kolmogorov complexity induced by a step-bounded universal evaluator
`evalInTime : ℕ → List Bool → Option (List Bool)`. -/
def concreteKt (evalInTime : ℕ → List Bool → Option (List Bool)) (t : ℕ → ℕ)
    (x : List Bool) : ℕ :=
  let validProgs := (wordsUpTo x.length).filter fun p => evalInTime (t x.length) p == some x
  if h : validProgs.Nonempty then validProgs.inf' h List.length else x.length + 1

/-- Incompressibility counting theorem: for every evaluator `evalInTime`, time bound `t`, and
length `n ≥ 1`, strictly more than half (`≥ 2 ^ (n - 1) + 1`) of all `n`-bit strings satisfy
`n ≤ concreteKt evalInTime t x + 1`. -/
theorem card_concreteKt_incompressible_gt_half
    (evalInTime : ℕ → List Bool → Option (List Bool)) (t : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) + 1 ≤
      ((wordsExact n).filter fun x => n ≤ concreteKt evalInTime t x + 1).card := by
  let comp := (wordsExact n).filter fun x => ¬(n ≤ concreteKt evalInTime t x + 1)
  have hPart : ((wordsExact n).filter fun x => n ≤ concreteKt evalInTime t x + 1).card +
      comp.card = 2 ^ n := by
    rw [← card_wordsExact n]
    exact Finset.card_filter_add_card_filter_not (s := wordsExact n)
      (fun x => n ≤ concreteKt evalInTime t x + 1)
  have hSub : comp ⊆ (wordsLt (n - 1)).image fun p => (evalInTime (t n) p).getD [] := by
    intro x hx
    simp only [comp, Finset.mem_filter, mem_wordsExact] at hx
    have hLt : concreteKt evalInTime t x + 1 < x.length := by omega
    unfold concreteKt at hLt
    dsimp only at hLt
    split_ifs at hLt with hNe
    · obtain ⟨p, hpMem, hpLen⟩ := Finset.exists_mem_eq_inf' hNe List.length
      rw [Finset.mem_filter, mem_wordsUpTo, beq_iff_eq] at hpMem
      refine Finset.mem_image.mpr ⟨p, ?_, ?_⟩
      · rw [mem_wordsLt]; omega
      · rw [hx.1] at hpMem; rw [hpMem.2]; rfl
    · omega
  have hCompLe : comp.card ≤ (wordsLt (n - 1)).card :=
    (Finset.card_le_card hSub).trans Finset.card_image_le
  have hLtCard := card_wordsLt_add_one (n - 1)
  have hPow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    omega
  omega

/-- Language `R_{K^t}` of non-empty `K^t`-incompressible strings (`|x| ≤ Kt x + 1`). -/
def RKtLang (Kt : List Bool → ℕ) : Language Bool :=
  {x | x ≠ [] ∧ x.length ≤ Kt x + 1}

/-- Any class of refuters whose outputs `R (1 ^ n)` have logarithmic `K^t`-complexity
(`Kt (R (1 ^ n)) ≤ Nat.log 2 n + 1 + c_R`) admits NO constructive separation of `RKtLang Kt` from
`P` (since `∅ ∈ P` is never refuted). -/
theorem no_constructive_separation_RKt_from_P
    (Kt : List Bool → ℕ) (P_refuters : Set (List Bool → List Bool))
    (hPolyKt : ∀ R ∈ P_refuters, (∀ n : ℕ, (R (unaryWord n)).length = n) →
      ∃ c_R : ℕ, ∀ᶠ n in atTop, Kt (R (unaryWord n)) ≤ Nat.log 2 n + 1 + c_R) :
    ¬HasConstructiveSeparation P_refuters (RKtLang Kt) (Complexity.P encBits) := by
  intro hSep
  obtain ⟨R, hRP, hLen, hFreq⟩ := hSep (0 : Language Bool) Complexity.empty_mem_P
  obtain ⟨c_R, hEv⟩ := hPolyKt R hRP hLen
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
  obtain ⟨n, hnGe, hNe⟩ := (Filter.frequently_atTop.mp hFreq) (max N₀ (2 * c_R + 8))
  have hBound := hN₀ n (le_of_max_le_left hnGe)
  have hLog : 2 * Nat.log 2 n ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hnPos
    · simp
    · have hPow := Nat.pow_log_le_self 2 (Nat.ne_of_gt hnPos)
      by_cases hL : Nat.log 2 n = 0
      · simp [hL]
      · have h1 : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => decide
          | succ k hk ih =>
            have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
        have h2 := h1 (Nat.log 2 n) (by omega)
        omega
  have hLarge : 2 * c_R + 8 ≤ n := le_of_max_le_right hnGe
  have hNotRKt : R (unaryWord n) ∉ RKtLang Kt := by
    rintro ⟨-, hIncomp⟩
    rw [hLen n] at hIncomp
    omega
  exact hNe ⟨fun h => False.elim h, fun h => absurd h hNotRKt⟩

/-- One-sided witness-checked truth-table extractor. -/
def oneSidedTableExtractor (extractBit : List Bool → List Bool → Bool)
    (extractWit : List Bool → List Bool → List Bool)
    (V_L' : List Bool → List Bool → Bool)
    (z x : List Bool) : Bool :=
  extractBit z x && V_L' x (extractWit z x)

open Classical in
/-- Truth-table-revealing non-constructivity against randomized refuters: if every no-instance of
`L_bar` reveals the truth table and witnesses of an `NP`-verified language `L_prime` at an encoded
length `encLen m`, and no `R ∈ BPP_refuters` decides `L_prime` with one-sided error at threshold
`k` infinitely often, then no `R ∈ BPP_refuters` refutes `⊤` on `L_bar` at threshold `k`. -/
theorem no_bpp_refuter_against_top_of_truthTableRevealing {Coin : Type} [Fintype Coin] {k : ℕ}
    (L_bar L_prime : Language Bool)
    (V_L' : List Bool → List Bool → Bool)
    (encLen : ℕ → ℕ) (hEncMono : StrictMono encLen)
    (extractBit : List Bool → List Bool → Bool)
    (extractWit : List Bool → List Bool → List Bool)
    (hVerSpec : ∀ x : List Bool, x ∈ L_prime ↔ ∃ w : List Bool, V_L' x w = true)
    (hRevealsWithWit : ∀ z : List Bool, z ∉ L_bar →
      ∃ m : ℕ, z.length = encLen m ∧
        ∀ x : List Bool, x.length = m →
          (extractBit z x = true ↔ x ∈ L_prime) ∧
          (x ∈ L_prime → V_L' x (extractWit z x) = true))
    (BPP_refuters : Set (List Bool → Coin → List Bool))
    (hNotInRE : ∀ R ∈ BPP_refuters,
      ¬∃ᶠ m in atTop,
        ∀ x : List Bool, x.length = m →
          (x ∉ L_prime → ∀ r : Coin,
            oneSidedTableExtractor extractBit extractWit V_L'
              (R (unaryWord (encLen m)) r) x = false) ∧
          (x ∈ L_prime →
            k ≤ (Finset.univ.filter fun r : Coin =>
              oneSidedTableExtractor extractBit extractWit V_L'
                (R (unaryWord (encLen m)) r) x = true).card)) :
    ¬∃ R ∈ BPP_refuters,
      (∀ (n : ℕ) (r : Coin), (R (unaryWord n) r).length = n) ∧
      ∃ᶠ n in atTop,
        k ≤ (Finset.univ.filter fun r : Coin => R (unaryWord n) r ∉ L_bar).card := by
  rintro ⟨R, hRMem, hRLen, hFreq⟩
  have hkPos : 1 ≤ k := by
    by_cases hk0 : k = 0
    · exfalso
      subst hk0
      apply hNotInRE R hRMem
      rw [Filter.frequently_atTop]
      intro M
      refine ⟨M, le_rfl, fun x _ => ⟨?_, fun _ => Nat.zero_le _⟩⟩
      intro hNotMem r
      unfold oneSidedTableExtractor
      cases hV : V_L' x (extractWit (R (unaryWord (encLen M)) r) x)
      · simp
      · exact absurd ((hVerSpec x).mpr ⟨_, hV⟩) hNotMem
    · omega
  apply hNotInRE R hRMem
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hNGe, hCoins⟩ := (Filter.frequently_atTop.mp hFreq) (encLen M)
  have hPos : 0 < (Finset.univ.filter fun r : Coin => R (unaryWord N) r ∉ L_bar).card := by omega
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hPos
  obtain ⟨m, hmEq, -⟩ := hRevealsWithWit _ (Finset.mem_filter.mp hr₀).2
  rw [hRLen N r₀] at hmEq
  subst hmEq
  have hmGe : M ≤ m := by
    by_contra hLt
    have := hEncMono (by omega : m < M)
    omega
  refine ⟨m, hmGe, fun x hxLen => ⟨?_, ?_⟩⟩
  · intro hNotMem r
    unfold oneSidedTableExtractor
    cases hV : V_L' x (extractWit (R (unaryWord (encLen m)) r) x)
    · simp
    · exact absurd ((hVerSpec x).mpr ⟨_, hV⟩) hNotMem
  · intro hxMem
    refine le_trans hCoins (Finset.card_le_card ?_)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨m', hm'Eq, hTab⟩ := hRevealsWithWit _ hr
    rw [hRLen (encLen m) r] at hm'Eq
    have hm'Same : m = m' := hEncMono.injective hm'Eq
    subst hm'Same
    rcases hTab x hxLen with ⟨hBit, hWit⟩
    unfold oneSidedTableExtractor
    rw [hBit.mpr hxMem, hWit hxMem]
    rfl

/-- Distinct subproblem count of memoized recursive truth-table `Solve-SAT` at depth `m`. -/
def memoizedSolveSatCalls (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range m, 2 ^ k

/-- Unmemoized recursion-tree call count at depth `m`. -/
def unmemoizedSolveSatCalls : ℕ → ℕ
  | 0 => 1
  | m + 1 => 1 + 2 ^ m * unmemoizedSolveSatCalls m

/-- Memoized `Solve-SAT` makes exactly `2 ^ m` calls, strictly fewer than unmemoized recursion for
every `m ≥ 2` (with concrete check `unmemoizedSolveSatCalls 3 = 21`). -/
theorem memoizedSolveSatCalls_lt_unmemoized (m : ℕ) :
    memoizedSolveSatCalls m = 2 ^ m ∧
    unmemoizedSolveSatCalls 3 = 21 ∧
    (2 ≤ m → memoizedSolveSatCalls m < unmemoizedSolveSatCalls m) := by
  have hMem : ∀ k : ℕ, memoizedSolveSatCalls k = 2 ^ k := by
    intro k
    induction k with
    | zero => simp [memoizedSolveSatCalls]
    | succ k ih =>
      unfold memoizedSolveSatCalls at ih ⊢
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      ring
  refine ⟨hMem m, by decide, ?_⟩
  rw [hMem m]
  intro hm
  have hStrong : ∀ k : ℕ, 2 ≤ k → 2 ^ k < unmemoizedSolveSatCalls k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1; decide
      · have hrec := ih (by omega)
        unfold unmemoizedSolveSatCalls
        have hge2 : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        nlinarith
  exact hStrong m hm

/-- Non-constructive `NP \ P` languages separate `P` from `NP` and cannot satisfy any property
that implies a constructive separation from `P` whenever `P ≠ NP`. -/
theorem not_npComplete_and_paddable_of_nonconstructive
    {FP_refuters : Set (List Bool → List Bool)}
    {ConstructiveProp : Language Bool → Prop}
    (L_bar : Language Bool)
    (hInNP : (L_bar : Set (List Bool)) ∈ Complexity.NP encBits)
    (hNotInP : (L_bar : Set (List Bool)) ∉ Complexity.P encBits)
    (hNoRefuter : ¬HasConstructiveSeparation FP_refuters L_bar (Complexity.P encBits))
    (hConstructive : Complexity.P encBits ≠ Complexity.NP encBits →
      ∀ L : Language Bool, ConstructiveProp L →
        HasConstructiveSeparation FP_refuters L (Complexity.P encBits)) :
    Complexity.P encBits ≠ Complexity.NP encBits ∧ ¬ConstructiveProp L_bar := by
  have hPneNP : Complexity.P encBits ≠ Complexity.NP encBits := by
    intro hEq
    rw [hEq] at hNotInP
    exact hNotInP hInNP
  exact ⟨hPneNP, fun hProp => hNoRefuter (hConstructive hPneNP L_bar hProp)⟩

end Cslib.MCSP
