/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.FineGrainedReduction
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.FineGrained.OrthogonalVectors
public import CslibFrontier.Computability.Complexity.FineGrained.SparseDiameter
public import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.FineGrained.Diameter
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-dimension Orthogonal Vectors and the sparsified split-and-list reduction

An Orthogonal Vectors instance `p = (A, B)` of `N = |A| + |B|` vectors and dimension `d = OV.dim p`
is `c`-low-dimensional (`Cslib.Complexity.OV.IsLowDim`) when `d ≤ c * Nat.size N + c`. The
Low-Dimension Orthogonal Vectors Hypothesis (`Cslib.Complexity.LowDimOVH`) states that for every
`ε > 0` there is a constant `c` such that no algorithm agreeing with `OV` on `c`-low-dimensional
instances runs within time `O((L + 1) ^ (2 - ε))` on instances encoded in length `L`.

Combining clause sparsification with the split-and-list reduction yields an explicit adaptive
oracle reduction `Cslib.Complexity.sparsifyToOVReduction` from `k`-SAT to `OV` whose every oracle
query is `c`-low-dimensional (with `c` depending only on `k` and the target saving `ε`). Any truly
subquadratic decider agreeing with `OV` on `c`-low-dimensional instances therefore solves `k`-SAT
in time `2 ^ ((1 - min ε 1 / 4) * n) * poly(L)`
(`Cslib.Complexity.DecidableInTimeO.decidableInExpTime_KSAT_of_lowDimOV`), establishing
`SETH → LowDimOVH` (`Cslib.Complexity.LowDimOVH_of_SETH`). Conversely, gating a moderate-dimension
`OV` decider behind a quasi-linear low-dimension check (`Cslib.Complexity.OV.isLowDimBool`) proves
`LowDimOVH → OVH` (`Cslib.Complexity.LowDimOVH.ovh`).

## Main definitions

* `Cslib.Complexity.OV.IsLowDim`, `Cslib.Complexity.LowDimOV`: logarithmic-dimension predicate and
  restricted language on the general `encOV` encoding.
* `Cslib.Complexity.LowDimOVH`: the low-dimension orthogonal vectors hypothesis.
* `Cslib.Complexity.sparsifyToOVReduction`: explicit adaptive oracle reduction from `k`-SAT to
  low-dimension `OV`.
* `Cslib.Complexity.OV.isLowDimBool`: executable check of `OV.IsLowDim c`.

## Main results

* `Cslib.Complexity.DecidableInTimeO.decidableInExpTime_KSAT_of_lowDimOV`: unconditional
  sparsified split-and-list runtime transfer from low-dimension `OV` to `k`-SAT.
* `Cslib.Complexity.LowDimOVH_of_SETH`: `SETH → LowDimOVH`.
* `Cslib.Complexity.LowDimOVH.ovh`: `LowDimOVH → OVH`.
* `Cslib.Complexity.LowDimOVH.not_decidableInTimeO_lowDimOV`,
  `Cslib.Complexity.LowDimOVH.not_decidableInTimeO_size`: lower bounds for `LowDimOV c` and in the
  vector-count parameter `N`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Logic.PL Turing Turing.MultiTapeTM

section LowDimOV

/-- An Orthogonal Vectors instance `p = (A, B)` is **`c`-low-dimensional** when its coordinate
dimension is at most `c * Nat.size (|A| + |B|) + c`. -/
@[expose] def OV.IsLowDim (c : ℕ) (p : List (List Bool) × List (List Bool)) : Prop :=
  OV.dim p ≤ c * Nat.size (p.1.length + p.2.length) + c

/-- The restricted Orthogonal Vectors language of `c`-low-dimensional instances on the general
`encOV` encoding. -/
@[expose] def LowDimOV (c : ℕ) : Set (List (List Bool) × List (List Bool)) :=
  {p | p ∈ OV ∧ OV.IsLowDim c p}

/-- **The Low-Dimension Orthogonal Vectors Hypothesis (`LowDimOVH`)**: for every `ε > 0`, there
is a constant `c` such that no algorithm deciding `OV` correctly on all `c`-low-dimensional
instances runs within time `O((L + 1) ^ (2 - ε))` on instances of encoded length `L`. -/
@[expose] def LowDimOVH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℕ,
    ¬∃ S : Set (List (List Bool) × List (List Bool)),
      (∀ p, OV.IsLowDim c p → (p ∈ S ↔ p ∈ OV)) ∧
      DecidableInTimeO S encOV fun p => (((encOV p).length : ℝ) + 1) ^ (2 - ε)

/-- A sparse CNF formula (`ψ.length ≤ occ * ψ.numVars + 1`) maps under split-and-list `toOV` to a
`(2 * occ + 1)`-low-dimensional Orthogonal Vectors instance. -/
theorem OV.isLowDim_toOV_of_clause_bound {occ : ℕ} {ψ : CNF ℕ}
    (hψ : ψ.length ≤ occ * ψ.numVars + 1) :
    OV.IsLowDim (2 * occ + 1) (toOV ψ) := by
  unfold OV.IsLowDim
  have hdim : OV.dim (toOV ψ) ≤ ψ.length := OV.dim_toOV_le ψ
  have hN_ge : 2 ^ (ψ.numVars - ψ.numVars / 2) ≤ (toOV ψ).1.length + (toOV ψ).2.length := by
    rw [length_toOV_fst, length_toOV_snd]
    exact Nat.le_add_left _ _
  have hlt : 2 ^ (ψ.numVars - ψ.numVars / 2) <
      2 ^ Nat.size ((toOV ψ).1.length + (toOV ψ).2.length) :=
    lt_of_le_of_lt hN_ge (Nat.lt_size_self _)
  have hsz : ψ.numVars - ψ.numVars / 2 < Nat.size ((toOV ψ).1.length + (toOV ψ).2.length) :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt
  have hnv : ψ.numVars ≤ 2 * Nat.size ((toOV ψ).1.length + (toOV ψ).2.length) := by omega
  nlinarith

/-- **Adaptive oracle reduction from `k`-SAT to low-dimension `OV`**: depth-first search over the
clause sparsification tree with threshold parameters `(K, α)`, emitting `toOV ψ` as an oracle query
at each sparse leaf `ψ` and accumulating the disjunction of oracle answers. Formulas with a clause
of width exceeding `k` halt immediately with output `false`. -/
@[expose] def sparsifyToOVReduction (K α k : ℕ) : AdaptiveOracleReduction encCNF encOV where
  State := List (CNF ℕ) × Bool
  encState := encPair (encList encCNF) encBool
  init φ :=
    if φ.all (fun c => decide (c.length ≤ k)) then
      ([CNF.Sparsification.normalize φ], false)
    else ([], false)
  query s :=
    match s.1 with
    | [] => none
    | ψ :: _ =>
      if CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K ψ then
        some (toOV ψ)
      else none
  step s ans :=
    match s.1 with
    | [] => none
    | ψ :: rest =>
      if CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K ψ then
        some (rest, s.2 || ans)
      else
        some (CNF.Sparsification.next (ClauseSet.Sparsification.threshold K α) K ψ false ::
          CNF.Sparsification.next (ClauseSet.Sparsification.threshold K α) K ψ true :: rest, s.2)
  finish s := s.2

section SparsifyToOVProof

open ClauseSet.Sparsification (threshold base one_le_threshold BranchingRule)
open CNF.Sparsification (Normalized isSparse isSparse_eq_true_iff next normalize
  normalized_normalize sat_toClauseSet_normalize_iff reduce_sublist dedupClauses_sublist
  toFinset_dedup mem_toClauseSet)
open scoped List

private abbrev spRule {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) :
    BranchingRule (threshold K α) ℕ {ψ : CNF ℕ // Normalized K ψ} :=
  CNF.Sparsification.rule (one_le_threshold hK hα) K

private def spNodeBound (K α : ℕ) (φ : CNF ℕ) : ℕ :=
  (φ.length + φ.numVars * (K * base K α ^ (2 * K))) *
    (2 * (K * (2 * (encCNF φ).length + 1)) + 1)

private def spStateBound (K α : ℕ) (φ : CNF ℕ) : ℕ :=
  2 * ((φ.numVars * (K * base K α ^ (2 * K)) + 1) * (2 * spNodeBound K α φ + 1)) + 2

private theorem sp_exists_of_mem_normalize {φ : CNF ℕ} {C : Clause ℕ} (hC : C ∈ normalize φ) :
    ∃ D ∈ φ, C.toFinset = D.toFinset := by
  have hsub : normalize φ <+ φ.map CNF.Sparsification.dedup :=
    (reduce_sublist _).trans (dedupClauses_sublist _)
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp (hsub.subset hC)
  exact ⟨D, hD, toFinset_dedup D⟩

private theorem sp_length_normalize_le (φ : CNF ℕ) : (normalize φ).length ≤ φ.length :=
  ((reduce_sublist _).trans (dedupClauses_sublist _)).length_le.trans (List.length_map _).le

private theorem sp_mem_vars_normalize {φ : CNF ℕ} :
    ∀ C ∈ (normalize φ).toClauseSet, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset := by
  intro C hC l hl
  obtain ⟨C', hC', rfl⟩ := mem_toClauseSet.mp hC
  obtain ⟨D, hD, hDeq⟩ := sp_exists_of_mem_normalize hC'
  rw [hDeq, List.mem_toFinset] at hl
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl⟩, rfl⟩)

private theorem sp_step_map {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (g : CNF ℕ → Bool)
    (stk : List {ψ : CNF ℕ // Normalized K ψ}) (acc : Bool) :
    Sparsify.step K α g (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        ((spRule hK hα).tree.searchStep (fun acc t => acc || g t.1) (stk, acc)) := by
  cases stk with
  | nil => rfl
  | cons s rest =>
    have hiff := isSparse_eq_true_iff (one_le_threshold hK hα) s.2
    by_cases hs : ClauseSet.Sparsification.Sparse (threshold K α) s.1.toClauseSet
    · have hs' : isSparse (threshold K α) K s.1 = true := hiff.mpr hs
      simp [Sparsify.step, BinaryBranching.searchStep, hs, hs', CNF.Sparsification.rule]
    · have hs' : isSparse (threshold K α) K s.1 = false := by
        simpa using fun h => hs (hiff.mp h)
      simp [Sparsify.step, BinaryBranching.searchStep, hs, hs', spRule, CNF.Sparsification.rule]

private theorem sp_iterate_step_map {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (g : CNF ℕ → Bool)
    (n : ℕ) (stk : List {ψ : CNF ℕ // Normalized K ψ}) (acc : Bool) :
    (Sparsify.step K α g)^[n] (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        (((spRule hK hα).tree.searchStep (fun acc t => acc || g t.1))^[n] (stk, acc)) := by
  induction n generalizing stk acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sp_step_map hK hα]
    obtain ⟨stk', acc'⟩ := (spRule hK hα).tree.searchStep (fun acc t => acc || g t.1) (stk, acc)
    exact ih stk' acc'

private theorem sp_roundStep_eq {K α k : ℕ} (oracle : List (List Bool) × List (List Bool) → Bool)
    (s : (sparsifyToOVReduction K α k).State) :
    (sparsifyToOVReduction K α k).roundStep oracle (some s) =
      if s.1.isEmpty then none
      else some (Sparsify.step K α (fun ψ => oracle (toOV ψ)) s) := by
  rcases s with ⟨stk, acc⟩
  cases stk with
  | nil => rfl
  | cons ψ rest =>
    simp only [AdaptiveOracleReduction.roundStep, sparsifyToOVReduction, Sparsify.step,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    split_ifs with h <;> simp [h]

/-- On any formula `φ`, `sparsifyToOVReduction K α k` halts in `r φ ≤ Sparsify.rounds M φ` rounds,
decides `KSAT k` whenever `oracle` agrees with `OV` on `(2 * occBound K α + 1)`-low-dimensional
instances, and maintains tree invariants on every active state. -/
private theorem sp_run_spec {K α k M : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    (hLB : Sparsify.LeafBound K α M)
    (oracle : List (List Bool) × List (List Bool) → Bool)
    (hOracleLow : ∀ p, OV.IsLowDim (2 * Sparsify.occBound K α + 1) p →
      (oracle p = true ↔ p ∈ OV)) (φ : CNF ℕ) :
    ∃ r ≤ Sparsify.rounds M φ,
      (sparsifyToOVReduction K α k).HaltsIn oracle φ r ∧
      (φ ∈ KSAT k ↔ (sparsifyToOVReduction K α k).outputAt oracle φ r = true) ∧
      ∀ i ≤ r, ∀ s, (sparsifyToOVReduction K α k).stateAt oracle φ i = some s →
        (encPair (encList encCNF) encBool s).length ≤ spStateBound K α φ ∧
        ∀ ψ rest, s.1 = ψ :: rest →
          isSparse (threshold K α) K ψ = true →
          ψ.numVars ≤ φ.numVars ∧
          ψ.length ≤ Sparsify.occBound K α * ψ.numVars + 1 ∧
          (encCNF ψ).length ≤ spNodeBound K α φ := by
  classical
  set R := sparsifyToOVReduction K α k
  set g : CNF ℕ → Bool := fun ψ => oracle (toOV ψ)
  by_cases hw : ∀ c ∈ φ, c.length ≤ k
  · -- Width `≤ k`: trace the sparsification DFS tree
    have hall : (φ.all fun c => decide (c.length ≤ k)) = true := by simpa using hw
    have hinit : R.init φ = ([normalize φ], false) := by
      simp [R, sparsifyToOVReduction, hall]
    let s₀ : {ψ : CNF ℕ // Normalized K ψ} :=
      ⟨normalize φ, normalized_normalize fun C hC => (hw C hC).trans hkK⟩
    have hred := s₀.2.reduced
    have hk0 := s₀.2.card_le
    have hvars0 : ∀ C ∈ (spRule hK hα).toClauseSet s₀, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset :=
      sp_mem_vars_normalize
    have hlen_leaf : ∀ w, (spRule hK hα).tree.IsLeafWord s₀ w →
        w.length ≤ φ.numVars * (K * base K α ^ (2 * K)) :=
      fun w hw => BranchingRule.length_le_of_isLeafWord hK hα hred hk0 φ.vars.toFinset hvars0 hw
    obtain ⟨L, hnd, hL, N, hN, hdfs⟩ := (spRule hK hα).tree.exists_iterate_searchStep
      (BranchingRule.tree_terminating (one_le_threshold hK hα))
      (fun acc t => acc || g t.1) s₀ hlen_leaf
    have hLcard : L.length ≤ 2 ^ (φ.numVars / M + 1) := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (BranchingRule.card_le_of_isLeafWord hK hα hred hk0 φ.vars.toFinset hvars0
        L.toFinset fun w hw => (hL w).mp (List.mem_toFinset.mp hw)).trans (hLB φ.numVars)
    have hN_le : N ≤ Sparsify.rounds M φ := by
      rw [Sparsify.rounds, CNF.length_distinctVars]
      have : 2 * 2 ^ (φ.numVars / M + 1) = 2 ^ (φ.numVars / M + 2) := by
        rw [pow_succ, pow_succ]; ring
      omega
    obtain ⟨hfin, hmid⟩ := hdfs [] false
    -- At step `N`, `Sparsify.step` has empty stack; take the least `r ≤ N` with empty stack.
    have hex_empty : ∃ n, ((Sparsify.step K α g)^[n] ([normalize φ], false)).1 = [] := by
      refine ⟨N, ?_⟩
      change ((Sparsify.step K α g)^[N] ([s₀].map Subtype.val, false)).1 = []
      rw [sp_iterate_step_map hK hα, hfin]
      rfl
    set r := Nat.find hex_empty
    have hr_empty : ((Sparsify.step K α g)^[r] ([normalize φ], false)).1 = [] :=
      Nat.find_spec hex_empty
    have hr_le_N : r ≤ N := Nat.find_min' hex_empty (by
      change ((Sparsify.step K α g)^[N] ([s₀].map Subtype.val, false)).1 = []
      rw [sp_iterate_step_map hK hα, hfin]; rfl)
    have hr_nonempty : ∀ i < r, ((Sparsify.step K α g)^[i] ([normalize φ], false)).1 ≠ [] :=
      fun i hi => Nat.find_min hex_empty hi
    -- `R.stateAt` agrees with `Sparsify.step` through step `r`, then halts at `r + 1`.
    have hstate_agree : ∀ i ≤ r,
        R.stateAt oracle φ i = some ((Sparsify.step K α g)^[i] ([normalize φ], false)) := by
      intro i hi
      induction i with
      | zero =>
        rw [AdaptiveOracleReduction.stateAt, Function.iterate_zero_apply,
          Function.iterate_zero_apply, hinit]
        rfl
      | succ j ih =>
        have hj : j < r := by omega
        rw [AdaptiveOracleReduction.stateAt, Function.iterate_succ_apply']
        change (sparsifyToOVReduction K α k).roundStep oracle (R.stateAt oracle φ j) = _
        rw [ih hj.le]
        have hstep := sp_roundStep_eq (K := K) (α := α) (k := k) oracle
          ((Sparsify.step K α g)^[j] ([normalize φ], false))
        change (sparsifyToOVReduction K α k).roundStep oracle
          (some ((Sparsify.step K α g)^[j] ([normalize φ], false))) = _
        rw [hstep]
        have hne : ((Sparsify.step K α g)^[j] ([normalize φ], false)).1.isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]
          exact hr_nonempty j hj
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
        rfl
    have hhalt_next : R.stateAt oracle φ (r + 1) = none := by
      rw [AdaptiveOracleReduction.stateAt, Function.iterate_succ_apply']
      change (sparsifyToOVReduction K α k).roundStep oracle (R.stateAt oracle φ r) = none
      rw [hstate_agree r le_rfl]
      have hstep := sp_roundStep_eq (K := K) (α := α) (k := k) oracle
        ((Sparsify.step K α g)^[r] ([normalize φ], false))
      change (sparsifyToOVReduction K α k).roundStep oracle
        (some ((Sparsify.step K α g)^[r] ([normalize φ], false))) = none
      rw [hstep]
      have he : ((Sparsify.step K α g)^[r] ([normalize φ], false)).1.isEmpty = true := by
        simp [hr_empty]
      simp only [he, ↓reduceIte]
      rfl
    have hHalts : R.HaltsIn oracle φ r := by
      refine ⟨hhalt_next, fun n hn => ?_⟩
      by_contra hlt
      have hle : n + 1 ≤ r := by omega
      have hsome := hstate_agree (n + 1) hle
      change R.stateAt oracle φ (n + 1) = none at hn
      rw [hsome] at hn
      exact Option.some_ne_none _ hn
    -- Empty stack is a fixed point of `Sparsify.step`, so the final accumulator equals that at `N`.
    have hfixed : ∀ d acc, (Sparsify.step K α g)^[d] ([], acc) = ([], acc) := fun d acc =>
      Function.iterate_fixed (by simp [Sparsify.step]) d
    have hacc_eq : ((Sparsify.step K α g)^[r] ([normalize φ], false)).2 =
        ((Sparsify.step K α g)^[N] ([normalize φ], false)).2 := by
      have hNsplit : N = (N - r) + r := by omega
      have hstate_r : (Sparsify.step K α g)^[r] ([normalize φ], false) =
          ([], ((Sparsify.step K α g)^[r] ([normalize φ], false)).2) :=
        Prod.ext hr_empty rfl
      rw [hNsplit, Function.iterate_add_apply, hstate_r, hfixed]
    -- Helper: properties of any tree node `w`
    have hwalk_refines : ∀ {w : List Bool}, (spRule hK hα).tree.IsNodeWord s₀ w →
        ∀ {C : Clause ℕ}, C ∈ ((spRule hK hα).tree.walk s₀ w).1 →
          ∃ D ∈ φ, C.toFinset ⊆ D.toFinset := by
      intro w hnode C hC
      obtain ⟨D', hD', hCD'⟩ := BranchingRule.refines_walk (one_le_threshold hK hα) hnode
        C.toFinset (mem_toClauseSet.mpr ⟨C, hC, rfl⟩)
      obtain ⟨D'', hD'', rfl⟩ := mem_toClauseSet.mp hD'
      obtain ⟨D, hD, hDeq⟩ := sp_exists_of_mem_normalize hD''
      exact ⟨D, hD, hDeq ▸ hCD'⟩
    have hwalk_numVars : ∀ {w : List Bool}, (spRule hK hα).tree.IsNodeWord s₀ w →
        ((spRule hK hα).tree.walk s₀ w).1.numVars ≤ φ.numVars := by
      intro w hnode
      refine Finset.card_le_card fun v hv => ?_
      have hv' := List.mem_toFinset.mp hv
      obtain ⟨l, hl_flat, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨C, hC, hlC⟩ := List.mem_flatten.mp hl_flat
      obtain ⟨D, hD, hCD⟩ := hwalk_refines hnode hC
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, List.mem_toFinset.mp
          (hCD (List.mem_toFinset.mpr hlC))⟩, rfl⟩)
    have hwalk_sparse_len : ∀ {w : List Bool}, (spRule hK hα).tree.IsNodeWord s₀ w →
        isSparse (threshold K α) K ((spRule hK hα).tree.walk s₀ w).1 = true →
        ((spRule hK hα).tree.walk s₀ w).1.length ≤
          Sparsify.occBound K α * ((spRule hK hα).tree.walk s₀ w).1.numVars + 1 := by
      intro w _ hsp
      set ψ := (spRule hK hα).tree.walk s₀ w
      have hsparse := (isSparse_eq_true_iff (one_le_threshold hK hα) ψ.2).mp hsp
      rw [← Normalized.card_toClauseSet ψ.2]
      refine ClauseSet.Sparsification.card_le_of_sparse (one_le_threshold hK hα) hsparse
        ψ.2.card_le ψ.1.vars.toFinset fun C' hC' l hl => ?_
      obtain ⟨C, hC, rfl⟩ := mem_toClauseSet.mp hC'
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨C, hC, List.mem_toFinset.mp hl⟩, rfl⟩)
    have hwalk_enc : ∀ {w : List Bool}, (spRule hK hα).tree.IsNodeWord s₀ w →
        (encCNF ((spRule hK hα).tree.walk s₀ w).1).length ≤ spNodeBound K α φ := by
      intro w hnode
      set ψ := (spRule hK hα).tree.walk s₀ w
      have hlen_cl : ψ.1.length ≤ φ.length + φ.numVars * (K * base K α ^ (2 * K)) := by
        have h := BranchingRule.card_walk_le hK hα hred hk0 φ.vars.toFinset hvars0 hnode
        change ψ.1.toClauseSet.card ≤ s₀.1.toClauseSet.card + _ at h
        rw [Normalized.card_toClauseSet ψ.2] at h
        refine h.trans (Nat.add_le_add_right ?_ _)
        rw [Normalized.card_toClauseSet s₀.2]
        exact sp_length_normalize_le φ
      refine (length_encList_le _ ψ.1 (b := K * (2 * (encCNF φ).length + 1)) fun C hC => ?_).trans
        (Nat.mul_le_mul_right _ hlen_cl)
      refine (length_encList_le _ C (b := (encCNF φ).length) fun l hl => ?_).trans
        (Nat.mul_le_mul_right _ (ψ.2.length_le C hC))
      obtain ⟨D, hD, hCD⟩ := hwalk_refines hnode hC
      have hmem := List.mem_toFinset.mp (hCD (List.mem_toFinset.mpr hl))
      exact (length_le_encList_of_mem _ hmem).trans (length_le_encList_of_mem _ hD)
    -- Correctness via `hOracleLow` on every leaf
    have hCorrect : φ ∈ KSAT k ↔ R.outputAt oracle φ r = true := by
      have hout : R.outputAt oracle φ r =
          decide (∃ w, (spRule hK hα).tree.IsLeafWord s₀ w ∧
            g ((spRule hK hα).tree.walk s₀ w).1 = true) := by
        have hout0 : R.outputAt oracle φ r =
            ((Sparsify.step K α g)^[r] ([normalize φ], false)).2 := by
          unfold AdaptiveOracleReduction.outputAt
          rw [hstate_agree r le_rfl]
          rfl
        rw [hout0, hacc_eq]
        change ((Sparsify.step K α g)^[N] ([s₀].map Subtype.val, false)).2 = _
        rw [sp_iterate_step_map hK hα, hfin]
        simp only [Prod.map_apply, id_eq]
        rw [List.foldl_or_eq, Bool.false_or, List.any_map, Bool.eq_iff_iff, List.any_eq_true,
          decide_eq_true_iff]
        simp only [hL, Function.comp_apply]
      rw [hout, decide_eq_true_iff]
      have hleaf_iff (w : List Bool) (hleaf : (spRule hK hα).tree.IsLeafWord s₀ w) :
          g ((spRule hK hα).tree.walk s₀ w).1 = true ↔
            ∃ x, ((spRule hK hα).toClauseSet ((spRule hK hα).tree.walk s₀ w)).Sat x := by
        set ψ := (spRule hK hα).tree.walk s₀ w
        have hsp : isSparse (threshold K α) K ψ.1 = true :=
          (isSparse_eq_true_iff (one_le_threshold hK hα) ψ.2).mpr hleaf.isLeaf_walk
        have hlow : OV.IsLowDim (2 * Sparsify.occBound K α + 1) (toOV ψ.1) :=
          OV.isLowDim_toOV_of_clause_bound (hwalk_sparse_len hleaf.isNodeWord hsp)
        calc g ψ.1 = true ↔ toOV ψ.1 ∈ OV := hOracleLow _ hlow
          _ ↔ ψ.1 ∈ SAT := toOV_mem_OV_iff ψ.1
          _ ↔ ∃ x, ψ.1.toClauseSet.Sat x :=
              exists_congr fun x => (CNF.sat_toClauseSet_iff ψ.1 x).symm
      have hsat0 (x : ℕ → Bool) : ((spRule hK hα).toClauseSet s₀).Sat x ↔ φ.eval x = true :=
        sat_toClauseSet_normalize_iff φ x
      refine ⟨fun ⟨_, x, hx⟩ => ?_, fun ⟨w, hleaf, hgw⟩ => ⟨hw, ?_⟩⟩
      · obtain ⟨w, hleaf, hwx⟩ := (BranchingRule.exists_isLeafWord_sat_iff
          (one_le_threshold hK hα) s₀ x).mpr ((hsat0 x).mpr hx)
        exact ⟨w, hleaf, (hleaf_iff w hleaf).mpr ⟨x, hwx⟩⟩
      · obtain ⟨x, hx⟩ := (hleaf_iff w hleaf).mp hgw
        exact ⟨x, (hsat0 x).mp ((BranchingRule.exists_isLeafWord_sat_iff
          (one_le_threshold hK hα) s₀ x).mp ⟨w, hleaf, hx⟩)⟩
    refine ⟨r, hr_le_N.trans hN_le, hHalts, hCorrect, fun i hi s hs => ?_⟩
    have hsi : s = (Sparsify.step K α g)^[i] ([normalize φ], false) := by
      have h1 := hstate_agree i hi
      rw [hs] at h1
      exact Option.some.inj h1
    obtain ⟨stk, L', -, heq, hstk_len, hstk_mem⟩ := hmid i (hi.trans hr_le_N)
    have hs_eq : s = (stk.map Subtype.val, (L'.map ((spRule hK hα).tree.walk s₀)).foldl
        (fun acc t => acc || g t.1) false) := by
      rw [hsi]
      change (Sparsify.step K α g)^[i] ([s₀].map Subtype.val, false) = _
      rw [sp_iterate_step_map hK hα, heq]
      simp
    refine ⟨?_, fun ψ rest hstk_eq hsp => ?_⟩
    · rw [hs_eq]
      have h := length_encList_le encCNF (stk.map Subtype.val)
        (b := spNodeBound K α φ) fun ψ hψ => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
        obtain ⟨w, hnode, -, rfl⟩ := hstk_mem t ht
        exact hwalk_enc hnode
      rw [List.length_map] at h
      have h' := h.trans (Nat.mul_le_mul_right _ hstk_len)
      simp only [length_encPair, encBool_apply, List.length_cons, List.length_nil, spStateBound]
      omega
    · rw [hs_eq] at hstk_eq
      cases stk with
      | nil => simp at hstk_eq
      | cons t ts =>
        simp only [List.map_cons, List.cons.injEq] at hstk_eq
        obtain ⟨rfl, -⟩ := hstk_eq
        obtain ⟨w, hnode, -, rfl⟩ := hstk_mem t List.mem_cons_self
        exact ⟨hwalk_numVars hnode, hwalk_sparse_len hnode hsp, hwalk_enc hnode⟩
  · -- Width `> k`: halts at round `r = 0` with empty stack and output `false`
    have hall : (φ.all fun c => decide (c.length ≤ k)) = false := by simpa using hw
    have hinit : R.init φ = ([], false) := by
      simp [R, sparsifyToOVReduction, hall]
    have hst0 : R.stateAt oracle φ 0 = some ([], false) := by
      rw [AdaptiveOracleReduction.stateAt, Function.iterate_zero_apply, hinit]
      rfl
    have hst1 : R.stateAt oracle φ 1 = none := by
      rw [AdaptiveOracleReduction.stateAt, Function.iterate_one, hinit]
      rfl
    refine ⟨0, Nat.zero_le _, ⟨hst1, fun _ _ => Nat.zero_le _⟩, ?_, fun i hi s hs => ?_⟩
    · have hout0 : R.outputAt oracle φ 0 = false := by
        unfold AdaptiveOracleReduction.outputAt
        rw [hst0]
        rfl
      rw [hout0]
      simp only [Bool.false_eq_true, iff_false]
      intro h
      exact hw h.1
    · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      rw [hst0] at hs
      obtain rfl := Option.some.inj hs
      refine ⟨?_, fun _ _ h _ => by simp at h⟩
      simp only [length_encPair, encList_nil, List.length_nil, encBool_apply, List.length_cons,
        spStateBound]
      omega

open ComputableInPolyTime in
private theorem sp_polyTime_init (K α k : ℕ) :
    ComputableInPolyTime (sparsifyToOVReduction K α k).init encCNF
      (sparsifyToOVReduction K α k).encState := by
  have hnorm := CNF.Sparsification.computableInPolyTime_normalize encNat
  have hall := computableInPolyTime_all_length_le k
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ => (([normalize φ], false) : List (CNF ℕ) × Bool))
      encCNF (encPair (encList encCNF) encBool) := by
    unfold encCNF
    fun_prop
  exact ComputableInPolyTime.ite' hall h1 (ComputableInPolyTime.const ([], false))

open ComputableInPolyTime in
private theorem sp_polyTime_step (K α k : ℕ) :
    ComputableInPolyTime
      (fun p : (sparsifyToOVReduction K α k).State × Bool =>
        (sparsifyToOVReduction K α k).step p.1 p.2)
      (encPair (sparsifyToOVReduction K α k).encState encBool)
      (encOption (sparsifyToOVReduction K α k).encState) := by
  have hsp := CNF.Sparsification.computableInPolyTime_isSparse encNat
    (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
  have hnx := CNF.Sparsification.computableInPolyTime_next encNat
    (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
  have heq : (fun p : (List (CNF ℕ) × Bool) × Bool =>
      if p.1.1.isEmpty then (none : Option (List (CNF ℕ) × Bool))
      else if isSparse (threshold K α) K (p.1.1.headD []) then
        some (p.1.1.tail, p.1.2 || p.2)
      else
        some (next (threshold K α) K (p.1.1.headD []) false ::
          next (threshold K α) K (p.1.1.headD []) true :: p.1.1.tail, p.1.2)) =
      fun p => (sparsifyToOVReduction K α k).step p.1 p.2 := by
    funext ⟨⟨stk, acc⟩, ans⟩
    cases stk with
    | nil => rfl
    | cons ψ rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        List.tail_cons, sparsifyToOVReduction]
      rfl
  change ComputableInPolyTime (fun p : (List (CNF ℕ) × Bool) × Bool =>
      (sparsifyToOVReduction K α k).step p.1 p.2)
    (encPair (encPair (encList encCNF) encBool) encBool)
    (encOption (encPair (encList encCNF) encBool))
  rw [← heq]
  have hE : ComputableInPolyTime (fun p : (List (CNF ℕ) × Bool) × Bool => p.1.1.isEmpty)
      (encPair (encPair (encList encCNF) encBool) encBool) encBool := by fun_prop
  have hH : ComputableInPolyTime (fun p : (List (CNF ℕ) × Bool) × Bool => p.1.1.headD [])
      (encPair (encPair (encList encCNF) encBool) encBool) encCNF := by
    unfold encCNF
    fun_prop
  have hSomePoly : ComputableInPolyTime (some : List (CNF ℕ) × Bool → Option (List (CNF ℕ) × Bool))
      (encPair (encList encCNF) encBool) (encOption (encPair (encList encCNF) encBool)) :=
    ComputableInPolyTime.optionSome (enc := encPair (encList encCNF) encBool)
  have hLeaf : ComputableInPolyTime
      (fun p : (List (CNF ℕ) × Bool) × Bool => (some (p.1.1.tail, p.1.2 || p.2) :
        Option (List (CNF ℕ) × Bool)))
      (encPair (encPair (encList encCNF) encBool) encBool)
      (encOption (encPair (encList encCNF) encBool)) :=
    hSomePoly.comp (by fun_prop)
  have hInner : ComputableInPolyTime
      (fun p : (List (CNF ℕ) × Bool) × Bool =>
        (some (next (threshold K α) K (p.1.1.headD []) false ::
          next (threshold K α) K (p.1.1.headD []) true :: p.1.1.tail, p.1.2) :
          Option (List (CNF ℕ) × Bool)))
      (encPair (encPair (encList encCNF) encBool) encBool)
      (encOption (encPair (encList encCNF) encBool)) := by
    refine hSomePoly.comp ?_
    unfold encCNF
    fun_prop
  exact ComputableInPolyTime.ite' hE (ComputableInPolyTime.const none)
    (ComputableInPolyTime.ite' (hsp.comp hH) hLeaf hInner)

open ComputableInPolyTime in
private theorem sp_exists_computableInO_query (K α k : ℕ) :
    ∃ dQ E : ℕ,
      ComputableInO (sparsifyToOVReduction K α k).query
        (sparsifyToOVReduction K α k).encState (encOption encOV)
        (fun s => ((sparsifyToOVReduction K α k).encState s).length ^ dQ + 1 +
          if s.1.isEmpty = false ∧ isSparse (threshold K α) K (s.1.headD []) = true then
            2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
              ((encCNF (s.1.headD [])).length + 1) ^ E
          else 0)
        (fun s => ((sparsifyToOVReduction K α k).encState s).length ^ dQ + 1 +
          if s.1.isEmpty = false ∧ isSparse (threshold K α) K (s.1.headD []) = true then
            2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
              ((encCNF (s.1.headD [])).length + 1) ^ E
          else 0) := by
  obtain ⟨E, hOV⟩ := exists_computableInO_toOV
  have hsp := CNF.Sparsification.computableInPolyTime_isSparse encNat
    (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
  obtain ⟨dE, _, hE⟩ := (show ComputableInPolyTime (fun s : List (CNF ℕ) × Bool => s.1.isEmpty)
    (encPair (encList encCNF) encBool) encBool by fun_prop).exists_degree
  obtain ⟨dH, _, hH⟩ := (show ComputableInPolyTime (fun s : List (CNF ℕ) × Bool => s.1.headD [])
    (encPair (encList encCNF) encBool) encCNF by unfold encCNF; fun_prop).exists_degree
  obtain ⟨dS, _, hS⟩ := (hsp.comp (show ComputableInPolyTime
    (fun s : List (CNF ℕ) × Bool => s.1.headD [])
    (encPair (encList encCNF) encBool) encCNF by unfold encCNF; fun_prop)).exists_degree
  have hSomeOV : ComputableInO (fun s : List (CNF ℕ) × Bool => some (toOV (s.1.headD [])))
      (encPair (encList encCNF) encBool) (encOption encOV)
      (fun s => ((encPair (encList encCNF) encBool s).length + 1) ^ dH +
        2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
          ((encCNF (s.1.headD [])).length + 1) ^ E)
      (fun s => ((encPair (encList encCNF) encBool s).length + 1) ^ dH +
        2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
          ((encCNF (s.1.headD [])).length + 1) ^ E) :=
    (ComputableInDegree.optionSome (enc₁ := encOV)).inO_one.comp_linear (hOV.comp hH.inO)
  have hq_raw := hE.inO.ite (ComputableInO.const (none : Option _))
    (hS.inO.ite hSomeOV (ComputableInO.const (none : Option _)))
  have hq_eq : (fun s : List (CNF ℕ) × Bool =>
      if s.1.isEmpty then none
      else if isSparse (threshold K α) K (s.1.headD []) then some (toOV (s.1.headD []))
      else none) = (sparsifyToOVReduction K α k).query := by
    funext ⟨stk, acc⟩
    cases stk with
    | nil => rfl
    | cons ψ rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        sparsifyToOVReduction]
      rfl
  dsimp only [Function.comp_apply] at hq_raw
  rw [hq_eq] at hq_raw
  set D := dE + dH + dS + 1
  have hbd (s : List (CNF ℕ) × Bool) :
      (((encPair (encList encCNF) encBool s).length + 1) ^ dE +
        if s.1.isEmpty = true then (encPair (encList encCNF) encBool s).length
        else ((encPair (encList encCNF) encBool s).length + 1) ^ dS +
          if isSparse (threshold K α) K (s.1.headD []) = true then
            ((encPair (encList encCNF) encBool s).length + 1) ^ dH +
              2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
                ((encCNF (s.1.headD [])).length + 1) ^ E
          else (encPair (encList encCNF) encBool s).length) ≤
      (4 * 2 ^ D + 4) *
        ((((encPair (encList encCNF) encBool s).length ^ D + 1) +
          if s.1.isEmpty = false ∧ isSparse (threshold K α) K (s.1.headD []) = true then
            2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
              ((encCNF (s.1.headD [])).length + 1) ^ E
          else 0) + 1) := by
    set L := (encPair (encList encCNF) encBool s).length
    have hpow_le (a : ℕ) (ha : a ≤ D) : (L + 1) ^ a ≤ 2 ^ D * (L ^ D + 1) := by
      have h1 : (L + 1) ^ a ≤ (L + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos L) ha
      have h2 : (L + 1) ^ D ≤ 2 ^ D * (L ^ D + 1) := by
        rcases Nat.eq_zero_or_pos L with hL0 | hL
        · rw [hL0]; simp [Nat.one_le_two_pow]
        · have hL1 : L + 1 ≤ 2 * L := by omega
          calc (L + 1) ^ D ≤ (2 * L) ^ D := Nat.pow_le_pow_left hL1 D
            _ = 2 ^ D * L ^ D := Nat.mul_pow 2 L D
            _ ≤ 2 ^ D * (L ^ D + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact h1.trans h2
    have hL_le : L ≤ L ^ D + 1 :=
      (Nat.le_self_pow (by omega : D ≠ 0) L).trans (Nat.le_succ _)
    have h1 := hpow_le dE (by omega)
    have h2 := hpow_le dS (by omega)
    have h3 := hpow_le dH (by omega)
    have h2D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    set Q := 2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
      ((encCNF (s.1.headD [])).length + 1) ^ E
    have hQ : Q ≤ (4 * 2 ^ D + 4) * Q := Nat.le_mul_of_pos_left Q (by omega)
    cases s.1.isEmpty <;> cases isSparse (threshold K α) K (s.1.headD []) <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, and_true,
        and_false] <;> nlinarith
  exact ⟨D, E, hq_raw.mono (4 * 2 ^ D + 4) hbd hbd⟩

end SparsifyToOVProof

private theorem sp_half_exp (n : ℕ) :
    ((2 ^ (n - n / 2) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (((1 : ℝ) / 2) * n) := by
  have hnat : 2 * (n - n / 2) ≤ n + 1 := by omega
  have hR : ((n - n / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have : (2 * (n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  calc (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (((1 : ℝ) / 2) * n) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ 2 * (2 : ℝ) ^ (((1 : ℝ) / 2) * n) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans (by norm_num)

private theorem sp_nodeBound_le (K α : ℕ) (φ : CNF ℕ) :
    spNodeBound K α φ ≤
      ((1 + K * ClauseSet.Sparsification.base K α ^ (2 * K)) * (6 * K + 1)) *
        ((encCNF φ).length + 1) ^ 2 := by
  set Kx := K * ClauseSet.Sparsification.base K α ^ (2 * K)
  set L := (encCNF φ).length
  have hNL : φ.numVars ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hmL : φ.length ≤ L := length_le_length_encList _ φ
  have h1 : φ.length + φ.numVars * Kx ≤ (1 + Kx) * (L + 1) := by nlinarith
  have h2 : 2 * (K * (2 * L + 1)) + 1 ≤ (6 * K + 1) * (L + 1) := by nlinarith
  calc spNodeBound K α φ ≤ ((1 + Kx) * (L + 1)) * ((6 * K + 1) * (L + 1)) :=
        Nat.mul_le_mul h1 h2
    _ = ((1 + Kx) * (6 * K + 1)) * (L + 1) ^ 2 := by ring

private theorem sp_stateBound_le (K α : ℕ) (φ : CNF ℕ) :
    spStateBound K α φ ≤
      (2 * (K * ClauseSet.Sparsification.base K α ^ (2 * K) + 1) *
        (2 * ((1 + K * ClauseSet.Sparsification.base K α ^ (2 * K)) * (6 * K + 1)) + 1) + 2) *
        ((encCNF φ).length + 1) ^ 3 := by
  set Kx := K * ClauseSet.Sparsification.base K α ^ (2 * K)
  set c₁ := (1 + Kx) * (6 * K + 1)
  set L := (encCNF φ).length
  have hNL : φ.numVars ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have h1 : φ.numVars * Kx + 1 ≤ (Kx + 1) * (L + 1) := by nlinarith
  have h2 : 2 * spNodeBound K α φ + 1 ≤ (2 * c₁ + 1) * (L + 1) ^ 2 := by
    have hnb : spNodeBound K α φ ≤ c₁ * (L + 1) ^ 2 := sp_nodeBound_le K α φ
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos L)
    nlinarith
  have h3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have h4 := Nat.mul_le_mul h1 h2
  have hdef : spStateBound K α φ =
      2 * ((φ.numVars * Kx + 1) * (2 * spNodeBound K α φ + 1)) + 2 := rfl
  have e1 : 2 * (((Kx + 1) * (L + 1)) * ((2 * c₁ + 1) * (L + 1) ^ 2)) + 2 * (L + 1) ^ 3 =
      (2 * (Kx + 1) * (2 * c₁ + 1) + 2) * (L + 1) ^ 3 := by ring
  omega

private theorem sp_localTime_nat_bound {K α k dI dQ dSt Eov c₁ c₂ : ℕ}
    (oracle : List (List Bool) × List (List Bool) → Bool)
    (φ : CNF ℕ) (r : ℕ)
    (hnb : spNodeBound K α φ ≤ c₁ * ((encCNF φ).length + 1) ^ 2)
    (hsb : spStateBound K α φ ≤ c₂ * ((encCNF φ).length + 1) ^ 3)
    (hinv : ∀ i ≤ r, ∀ s, (sparsifyToOVReduction K α k).stateAt oracle φ i = some s →
      (encPair (encList encCNF) encBool s).length ≤ spStateBound K α φ ∧
      ∀ ψ rest, s.1 = ψ :: rest →
        CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K ψ = true →
        ψ.numVars ≤ φ.numVars ∧
        ψ.length ≤ Sparsify.occBound K α * ψ.numVars + 1 ∧
        (encCNF ψ).length ≤ spNodeBound K α φ) :
    (sparsifyToOVReduction K α k).localTime oracle
      (fun φ => ((encCNF φ).length + 1) ^ dI)
      (fun s => ((sparsifyToOVReduction K α k).encState s).length ^ dQ + 1 +
        if s.1.isEmpty = false ∧
            CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K
              (s.1.headD []) = true then
          2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
            ((encCNF (s.1.headD [])).length + 1) ^ Eov else 0)
      (fun p => ((encPair (sparsifyToOVReduction K α k).encState encBool p).length + 1) ^ dSt)
      (fun s => ((sparsifyToOVReduction K α k).encState s).length) φ r ≤
    (1 + c₂) * ((encCNF φ).length + 1) ^ (dI + 3 * dQ + 3 * dSt + 2 * Eov + 6) +
      (r + 1) * (((c₂ + 1) ^ dQ + 1 + (2 * c₂ + 3) ^ dSt + c₂ + 4) *
          ((encCNF φ).length + 1) ^ (dI + 3 * dQ + 3 * dSt + 2 * Eov + 6) +
        2 ^ (φ.numVars - φ.numVars / 2) * ((c₁ + 1) ^ Eov *
          ((encCNF φ).length + 1) ^ (dI + 3 * dQ + 3 * dSt + 2 * Eov + 6))) := by
  set R := sparsifyToOVReduction K α k
  set L := (encCNF φ).length
  set Eall := dI + 3 * dQ + 3 * dSt + 2 * Eov + 6
  set P := (L + 1) ^ Eall
  have hP (a : ℕ) (ha : a ≤ Eall) : (L + 1) ^ a ≤ P :=
    Nat.pow_le_pow_right (Nat.succ_pos L) ha
  have hP_pos : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos L)
  let tQ : R.State → ℕ := fun s => (R.encState s).length ^ dQ + 1 +
    if s.1.isEmpty = false ∧
        CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K
          (s.1.headD []) = true then
      2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
        ((encCNF (s.1.headD [])).length + 1) ^ Eov else 0
  have hround_nat (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :
      R.roundLocalCost oracle tQ
        (fun p => ((encPair R.encState encBool p).length + 1) ^ dSt) φ i ≤
      ((c₂ + 1) ^ dQ + 1 + (2 * c₂ + 3) ^ dSt + c₂ + 4) * P +
        2 ^ (φ.numVars - φ.numVars / 2) * ((c₁ + 1) ^ Eov * P) := by
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    cases hs : R.stateAt oracle φ i with
    | none =>
      simp only [AdaptiveOracleReduction.roundLocalCost, hs]
      exact Nat.zero_le _
    | some s =>
      have hspec := hinv i hi' s hs
      have hlen_s : (R.encState s).length ≤ c₂ * (L + 1) ^ 3 := hspec.1.trans hsb
      have h1 : (R.encState s).length ^ dQ ≤ (c₂ + 1) ^ dQ * P := by
        calc (R.encState s).length ^ dQ
            ≤ (c₂ * (L + 1) ^ 3) ^ dQ := Nat.pow_le_pow_left hlen_s dQ
          _ = c₂ ^ dQ * (L + 1) ^ (3 * dQ) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (c₂ + 1) ^ dQ * P :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _) (hP (3 * dQ) (by omega))
      have h2 :
          ((encPair R.encState encBool (s, (R.query s).elim false oracle)).length + 1) ^ dSt ≤
          (2 * c₂ + 3) ^ dSt * P := by
        have hpair :
            (encPair R.encState encBool (s, (R.query s).elim false oracle)).length + 1 ≤
            (2 * c₂ + 3) * (L + 1) ^ 3 := by
          simp only [length_encPair, encBool_apply, List.length_cons, List.length_nil]
          have : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos L)
          nlinarith
        calc _ ≤ ((2 * c₂ + 3) * (L + 1) ^ 3) ^ dSt := Nat.pow_le_pow_left hpair dSt
          _ = (2 * c₂ + 3) ^ dSt * (L + 1) ^ (3 * dSt) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (2 * c₂ + 3) ^ dSt * P := Nat.mul_le_mul_left _ (hP (3 * dSt) (by omega))
      have h3 : (R.encState s).length ≤ c₂ * P :=
        hlen_s.trans (Nat.mul_le_mul_left c₂ (hP 3 (by omega)))
      have h4 :
          (if s.1.isEmpty = false ∧
              CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K
                (s.1.headD []) = true then
            2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
              ((encCNF (s.1.headD [])).length + 1) ^ Eov else 0) ≤
          2 ^ (φ.numVars - φ.numVars / 2) * ((c₁ + 1) ^ Eov * P) := by
        split_ifs with hc
        · cases hstk : s.1 with
          | nil => simp [hstk] at hc
          | cons ψ rest =>
            simp only [hstk, List.headD_cons] at hc ⊢
            obtain ⟨hnv, -, henc⟩ := hspec.2 ψ rest hstk hc.2
            have hexp : 2 ^ (ψ.numVars - ψ.numVars / 2) ≤ 2 ^ (φ.numVars - φ.numVars / 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have hcl_enc : (encCNF ψ).length + 1 ≤ (c₁ + 1) * (L + 1) ^ 2 := by
              have hcl1 : (encCNF ψ).length ≤ c₁ * (L + 1) ^ 2 := henc.trans hnb
              have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos L)
              nlinarith
            have hpow_enc : ((encCNF ψ).length + 1) ^ Eov ≤ (c₁ + 1) ^ Eov * P := by
              calc ((encCNF ψ).length + 1) ^ Eov
                  ≤ ((c₁ + 1) * (L + 1) ^ 2) ^ Eov := Nat.pow_le_pow_left hcl_enc Eov
                _ = (c₁ + 1) ^ Eov * (L + 1) ^ (2 * Eov) := by rw [Nat.mul_pow, ← pow_mul]
                _ ≤ (c₁ + 1) ^ Eov * P := Nat.mul_le_mul_left _ (hP (2 * Eov) (by omega))
            exact Nat.mul_le_mul hexp hpow_enc
        · exact Nat.zero_le _
      simp only [AdaptiveOracleReduction.roundLocalCost, hs, tQ]
      have hdist : ((c₂ + 1) ^ dQ + 1 + (2 * c₂ + 3) ^ dSt + c₂ + 4) * P =
          (c₂ + 1) ^ dQ * P + P + (2 * c₂ + 3) ^ dSt * P + c₂ * P + 4 * P := by ring
      omega
  have hfin_nat : (R.stateAt oracle φ r).elim 0 (fun s => (R.encState s).length) ≤ c₂ * P := by
    cases hs : R.stateAt oracle φ r with
    | none => simp
    | some s =>
      simp only [Option.elim_some]
      exact (hinv r le_rfl s hs).1.trans (hsb.trans (Nat.mul_le_mul_left c₂ (hP 3 (by omega))))
  have hinit_nat : (L + 1) ^ dI ≤ P := hP dI (by omega)
  have hs : ∑ i ∈ Finset.range (r + 1),
      R.roundLocalCost oracle tQ
        (fun p => ((encPair R.encState encBool p).length + 1) ^ dSt) φ i ≤
      (r + 1) * (((c₂ + 1) ^ dQ + 1 + (2 * c₂ + 3) ^ dSt + c₂ + 4) * P +
        2 ^ (φ.numVars - φ.numVars / 2) * ((c₁ + 1) ^ Eov * P)) :=
    (Finset.sum_le_sum hround_nat).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]))
  change R.localTime oracle (fun φ => ((encCNF φ).length + 1) ^ dI) tQ
      (fun p => ((encPair R.encState encBool p).length + 1) ^ dSt)
      (fun s => (R.encState s).length) φ r ≤ _
  unfold AdaptiveOracleReduction.localTime
  dsimp only
  have hinit_eq : ((encCNF φ).length + 1) ^ dI = (L + 1) ^ dI := rfl
  rw [hinit_eq]
  have h12 : (1 + c₂) * P = P + c₂ * P := by ring
  omega

private theorem sp_localTime_real_combine {LT c₂ A B P r n : ℕ} {ε₀ : ℝ}
    (hε₁ : ε₀ ≤ 1)
    (hnat : LT ≤ (1 + c₂) * P + (r + 1) * (A * P + 2 ^ (n - n / 2) * (B * P)))
    (hrounds : ((r + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ ((ε₀ / 4) * n)) :
    (LT : ℝ) ≤
      ((1 + c₂ + 5 * (A + 2 * B) : ℕ) : ℝ) *
        ((2 : ℝ) ^ ((1 - ε₀ / 4) * n) * (P : ℝ)) + ((1 + c₂ + 5 * (A + 2 * B) : ℕ) : ℝ) := by
  have hcast :
      (LT : ℝ) ≤ ((1 + c₂ : ℕ) : ℝ) * (P : ℝ) +
        ((r + 1 : ℕ) : ℝ) * ((A : ℝ) * (P : ℝ) +
          ((2 ^ (n - n / 2) : ℕ) : ℝ) * ((B : ℝ) * (P : ℝ))) := by
    exact_mod_cast hnat
  set Tval : ℝ := (2 : ℝ) ^ ((1 - ε₀ / 4) * n) * (P : ℝ)
  have hX_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - ε₀ / 4) * n) :=
    Real.one_le_rpow (by norm_num) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ _)])
  have hX_ge_r : (2 : ℝ) ^ ((ε₀ / 4) * n) ≤ (2 : ℝ) ^ ((1 - ε₀ / 4) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ _)])
  have hX_ge_both : (2 : ℝ) ^ ((ε₀ / 4) * n) * (2 : ℝ) ^ (((1 : ℝ) / 2) * n) ≤
      (2 : ℝ) ^ ((1 - ε₀ / 4) * n) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ _)]
  have hPR : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hsub1 : ((r + 1 : ℕ) : ℝ) * (P : ℝ) ≤ 5 * Tval := by
    have := mul_le_mul_of_nonneg_right
      (hrounds.trans (mul_le_mul_of_nonneg_left hX_ge_r (by norm_num))) hPR
    dsimp only [Tval]; linarith
  have hsub2 : ((r + 1 : ℕ) : ℝ) * (((2 ^ (n - n / 2) : ℕ) : ℝ) * (P : ℝ)) ≤ 10 * Tval := by
    have hmul1 : ((r + 1 : ℕ) : ℝ) * ((2 ^ (n - n / 2) : ℕ) : ℝ) ≤
        (5 * (2 : ℝ) ^ ((ε₀ / 4) * n)) * (2 * (2 : ℝ) ^ (((1 : ℝ) / 2) * n)) :=
      mul_le_mul hrounds (sp_half_exp n) (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 hPR
    dsimp only [Tval]
    nlinarith [mul_le_mul_of_nonneg_right hX_ge_both hPR]
  have hP_le_T : (P : ℝ) ≤ Tval := le_mul_of_one_le_left hPR hX_ge1
  have hstep1 := mul_le_mul_of_nonneg_left hsub1 (Nat.cast_nonneg A)
  have hstep2 := mul_le_mul_of_nonneg_left hsub2 (Nat.cast_nonneg B)
  have hstep3 := mul_le_mul_of_nonneg_left hP_le_T (by positivity : (0 : ℝ) ≤ 1 + (c₂ : ℝ))
  have hC_nn : (0 : ℝ) ≤ ((1 + c₂ + 5 * (A + 2 * B) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast' :
      (LT : ℝ) ≤ (1 + (c₂ : ℝ)) * (P : ℝ) +
        (A : ℝ) * (((r + 1 : ℕ) : ℝ) * (P : ℝ)) +
        (B : ℝ) * (((r + 1 : ℕ) : ℝ) * (((2 ^ (n - n / 2) : ℕ) : ℝ) * (P : ℝ))) := by
    refine hcast.trans (le_of_eq ?_)
    push_cast; ring
  have hC_eq : ((1 + c₂ + 5 * (A + 2 * B) : ℕ) : ℝ) * Tval =
      (1 + (c₂ : ℝ)) * Tval + (A : ℝ) * (5 * Tval) + (B : ℝ) * (10 * Tval) := by
    push_cast; ring
  linarith [hcast', hstep1, hstep2, hstep3, hC_nn, hC_eq]

private theorem sp_localTime_bound {K α k dI dQ dSt Eov : ℕ} {ε₀ : ℝ}
    (hε₁ : ε₀ ≤ 1)
    (oracle : List (List Bool) × List (List Bool) → Bool)
    (r : CNF ℕ → ℕ)
    (hrounds : ∀ φ, ((r φ + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ ((ε₀ / 4) * φ.numVars))
    (hinv : ∀ φ, ∀ i ≤ r φ, ∀ s, (sparsifyToOVReduction K α k).stateAt oracle φ i = some s →
      (encPair (encList encCNF) encBool s).length ≤ spStateBound K α φ ∧
      ∀ ψ rest, s.1 = ψ :: rest →
        CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K ψ = true →
        ψ.numVars ≤ φ.numVars ∧
        ψ.length ≤ Sparsify.occBound K α * ψ.numVars + 1 ∧
        (encCNF ψ).length ≤ spNodeBound K α φ) :
    ∃ C_loc : ℕ, ∀ φ : CNF ℕ,
      ((sparsifyToOVReduction K α k).localTime oracle
        (fun φ => ((encCNF φ).length + 1) ^ dI)
        (fun s => ((sparsifyToOVReduction K α k).encState s).length ^ dQ + 1 +
          if s.1.isEmpty = false ∧
              CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K
                (s.1.headD []) = true then
            2 ^ ((s.1.headD []).numVars - (s.1.headD []).numVars / 2) *
              ((encCNF (s.1.headD [])).length + 1) ^ Eov else 0)
        (fun p => ((encPair (sparsifyToOVReduction K α k).encState encBool p).length + 1) ^ dSt)
        (fun s => ((sparsifyToOVReduction K α k).encState s).length) φ (r φ) : ℝ) ≤
      C_loc * ((2 : ℝ) ^ ((1 - ε₀ / 4) * φ.numVars) *
        (((encCNF φ).length : ℝ) + 1) ^ (dI + 3 * dQ + 3 * dSt + 2 * Eov + 6)) + C_loc := by
  set Kx := K * ClauseSet.Sparsification.base K α ^ (2 * K)
  set c₁ := (1 + Kx) * (6 * K + 1)
  set c₂ := 2 * (Kx + 1) * (2 * c₁ + 1) + 2
  set A := (c₂ + 1) ^ dQ + 1 + (2 * c₂ + 3) ^ dSt + c₂ + 4
  set B := (c₁ + 1) ^ Eov
  refine ⟨1 + c₂ + 5 * (A + 2 * B), fun φ => ?_⟩
  have hnat := sp_localTime_nat_bound (K := K) (α := α) (k := k) (dI := dI) (dQ := dQ)
    (dSt := dSt) (Eov := Eov) (c₁ := c₁) (c₂ := c₂) oracle φ (r φ)
    (sp_nodeBound_le K α φ) (sp_stateBound_le K α φ) (hinv φ)
  have hcomb := sp_localTime_real_combine (c₂ := c₂) (A := A) (B := B) hε₁ hnat (hrounds φ)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcomb

private theorem sp_queryCost_bound {K α k Eall : ℕ} (hE2 : 2 ≤ Eall) {ε ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hεε : ε₀ ≤ ε)
    (oracle : List (List Bool) × List (List Bool) → Bool)
    (r : CNF ℕ → ℕ)
    (hrounds : ∀ φ, ((r φ + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ ((ε₀ / 4) * φ.numVars))
    (hinv : ∀ φ, ∀ i ≤ r φ, ∀ s, (sparsifyToOVReduction K α k).stateAt oracle φ i = some s →
      (encPair (encList encCNF) encBool s).length ≤ spStateBound K α φ ∧
      ∀ ψ rest, s.1 = ψ :: rest →
        CNF.Sparsification.isSparse (ClauseSet.Sparsification.threshold K α) K ψ = true →
        ψ.numVars ≤ φ.numVars ∧
        ψ.length ≤ Sparsify.occBound K α * ψ.numVars + 1 ∧
        (encCNF ψ).length ≤ spNodeBound K α φ) :
    ∃ C_q : ℕ, ∀ φ : CNF ℕ,
      (sparsifyToOVReduction K α k).queryCost oracle
        (fun p => (((encOV p).length : ℝ) + 1) ^ (2 - ε)) φ (r φ) ≤
      C_q * ((2 : ℝ) ^ ((1 - ε₀ / 4) * φ.numVars) *
        (((encCNF φ).length : ℝ) + 1) ^ Eall) + C_q := by
  set R := sparsifyToOVReduction K α k
  let C_q : ℕ := 5 * (20 * (Sparsify.occBound K α + 2)) ^ 2
  refine ⟨C_q, fun φ => ?_⟩
  set L := (encCNF φ).length
  have hNL : φ.numVars ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hP2 : ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ Eall :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hE2
  have hper_round (i : ℕ) (hi : i ∈ Finset.range (r φ + 1)) :
      (match R.queryAt oracle φ i with
        | none => (0 : ℝ)
        | some q => (((encOV q).length : ℝ) + 1) ^ (2 - ε)) ≤
      ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) * ((L : ℝ) + 1) ^ 2 := by
    have hi' : i ≤ r φ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    cases hs : R.stateAt oracle φ i with
    | none =>
      simp only [AdaptiveOracleReduction.queryAt, hs, Option.bind_none]
      positivity
    | some s =>
      simp only [AdaptiveOracleReduction.queryAt, hs, Option.bind_some]
      cases hstk : s.1 with
      | nil =>
        simp only [R, sparsifyToOVReduction, hstk]
        positivity
      | cons ψ rest =>
        simp only [R, sparsifyToOVReduction, hstk]
        split_ifs with hsp
        · obtain ⟨hnv, hcl, -⟩ := (hinv φ i hi' s hs).2 ψ rest hstk hsp
          have hN : (toOV ψ).1.length + (toOV ψ).2.length ≤
              2 * 2 ^ (φ.numVars - φ.numVars / 2) := by
            rw [length_toOV_fst, length_toOV_snd]
            have h1 : 2 ^ (ψ.numVars / 2) ≤ 2 ^ (φ.numVars - φ.numVars / 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 2 ^ (ψ.numVars - ψ.numVars / 2) ≤ 2 ^ (φ.numVars - φ.numVars / 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hdim : OV.dim (toOV ψ) + 1 ≤ (Sparsify.occBound K α + 2) * (L + 1) := by
            have h1 := (OV.dim_toOV_le ψ).trans hcl
            nlinarith
          have hlen_nat : (encOV (toOV ψ)).length + 1 ≤
              10 * (Sparsify.occBound K α + 2) * 2 ^ (φ.numVars - φ.numVars / 2) * (L + 1) := by
            have h1 := OV.length_encOV_le (toOV ψ)
            have h2 : 1 ≤ 2 ^ (φ.numVars - φ.numVars / 2) := Nat.one_le_two_pow
            have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN) hdim
            nlinarith
          have hlenR : ((encOV (toOV ψ)).length : ℝ) + 1 ≤
              ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) *
                (2 : ℝ) ^ (((1 : ℝ) / 2) * φ.numVars) * ((L : ℝ) + 1) := by
            have hcast : ((encOV (toOV ψ)).length : ℝ) + 1 ≤
                10 * ((Sparsify.occBound K α + 2 : ℕ) : ℝ) *
                  ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) * ((L : ℝ) + 1) := by
              have : (((encOV (toOV ψ)).length + 1 : ℕ) : ℝ) ≤
                  ((10 * (Sparsify.occBound K α + 2) *
                    2 ^ (φ.numVars - φ.numVars / 2) * (L + 1) : ℕ) : ℝ) := by
                exact_mod_cast hlen_nat
              push_cast at this ⊢
              linarith
            have hh := sp_half_exp φ.numVars
            calc ((encOV (toOV ψ)).length : ℝ) + 1
                ≤ 10 * ((Sparsify.occBound K α + 2 : ℕ) : ℝ) *
                    ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) * ((L : ℝ) + 1) := hcast
              _ ≤ 10 * ((Sparsify.occBound K α + 2 : ℕ) : ℝ) *
                    (2 * (2 : ℝ) ^ (((1 : ℝ) / 2) * φ.numVars)) * ((L : ℝ) + 1) := by gcongr
              _ = ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) *
                    (2 : ℝ) ^ (((1 : ℝ) / 2) * φ.numVars) * ((L : ℝ) + 1) := by
                  push_cast; ring
          have h1_le : (1 : ℝ) ≤ ((encOV (toOV ψ)).length : ℝ) + 1 := by
            linarith [(Nat.cast_nonneg (encOV (toOV ψ)).length : (0 : ℝ) ≤ _)]
          have hC_ge1 : (1 : ℝ) ≤ ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ 20 * (Sparsify.occBound K α + 2) by omega)
          have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
          calc (((encOV (toOV ψ)).length : ℝ) + 1) ^ (2 - ε)
              ≤ (((encOV (toOV ψ)).length : ℝ) + 1) ^ (2 - ε₀) :=
                Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
            _ ≤ (((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) *
                  (2 : ℝ) ^ (((1 : ℝ) / 2) * φ.numVars) * ((L : ℝ) + 1)) ^ (2 - ε₀) :=
                Real.rpow_le_rpow (by positivity) hlenR (by linarith)
            _ = ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ (2 - ε₀) *
                  (((2 : ℝ) ^ (((1 : ℝ) / 2) * φ.numVars)) ^ (2 - ε₀) *
                    ((L : ℝ) + 1) ^ (2 - ε₀)) := by
                rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
            _ ≤ ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ (2 : ℝ) *
                  ((2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) * ((L : ℝ) + 1) ^ (2 : ℝ)) := by
                have h2eq : ((2 : ℝ) ^ (((1 : ℝ) / 2) * φ.numVars)) ^ (2 - ε₀) =
                    (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) := by
                  rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
                rw [h2eq]
                refine mul_le_mul
                  (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity))
                  (by positivity) (by positivity)
            _ = ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ 2 *
                  (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) * ((L : ℝ) + 1) ^ 2 := by
                rw [Real.rpow_two, Real.rpow_two]; ring
        · positivity
  have hsum : R.queryCost oracle (fun p => (((encOV p).length : ℝ) + 1) ^ (2 - ε)) φ (r φ) ≤
      ((r φ + 1 : ℕ) : ℝ) *
        (((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) * ((L : ℝ) + 1) ^ 2) := by
    unfold AdaptiveOracleReduction.queryCost
    set B : ℝ := ((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) * ((L : ℝ) + 1) ^ 2
    refine (Finset.sum_le_card_nsmul _ _ B fun i hi => ?_).trans_eq ?_
    · have hi' := hper_round i hi
      cases hq : R.queryAt oracle φ i <;> simpa [hq, B] using hi'
    · rw [Finset.card_range, nsmul_eq_mul]
  have hr_exp := hrounds φ
  have hexp_comb : (2 : ℝ) ^ ((ε₀ / 4) * φ.numVars) * (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) =
      (2 : ℝ) ^ ((1 - ε₀ / 4) * φ.numVars) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hstep1 : R.queryCost oracle (fun p => (((encOV p).length : ℝ) + 1) ^ (2 - ε)) φ (r φ) ≤
      (C_q : ℝ) * ((2 : ℝ) ^ ((1 - ε₀ / 4) * φ.numVars) * ((L : ℝ) + 1) ^ Eall) := by
    calc R.queryCost oracle (fun p => (((encOV p).length : ℝ) + 1) ^ (2 - ε)) φ (r φ)
        ≤ (5 * (2 : ℝ) ^ ((ε₀ / 4) * φ.numVars)) *
            (((20 * (Sparsify.occBound K α + 2) : ℕ) : ℝ) ^ 2 *
              (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars) * ((L : ℝ) + 1) ^ 2) :=
          hsum.trans (mul_le_mul_of_nonneg_right hr_exp (by positivity))
      _ = (C_q : ℝ) *
            (((2 : ℝ) ^ ((ε₀ / 4) * φ.numVars) * (2 : ℝ) ^ ((1 - ε₀ / 2) * φ.numVars)) *
              ((L : ℝ) + 1) ^ 2) := by
          dsimp only [C_q]; push_cast; ring
      _ = (C_q : ℝ) * ((2 : ℝ) ^ ((1 - ε₀ / 4) * φ.numVars) * ((L : ℝ) + 1) ^ 2) := by
          rw [hexp_comb]
      _ ≤ (C_q : ℝ) * ((2 : ℝ) ^ ((1 - ε₀ / 4) * φ.numVars) * ((L : ℝ) + 1) ^ Eall) := by
          gcongr
  have hC_nn : (0 : ℝ) ≤ (C_q : ℝ) := Nat.cast_nonneg C_q
  linarith

/-- **Unconditional sparsified split-and-list reduction**: for every clause width `k` and
saving `ε > 0`, there is a dimension constant `c` such that any `O((L + 1) ^ (2 - ε))`-time
decider agreeing with `OV` on `c`-low-dimensional instances decides `k`-SAT in time
`2 ^ ((1 - min ε 1 / 4) * n) · poly(L)`. -/
theorem DecidableInTimeO.decidableInExpTime_KSAT_of_lowDimOV (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ S : Set (List (List Bool) × List (List Bool)),
      (∀ p, OV.IsLowDim c p → (p ∈ S ↔ p ∈ OV)) →
      DecidableInTimeO S encOV (fun p => (((encOV p).length : ℝ) + 1) ^ (2 - ε)) →
      DecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - min ε 1 / 4) := by
  classical
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₁ : ε₀ ≤ 1 := min_le_right ε 1
  have hεε : ε₀ ≤ ε := min_le_left ε 1
  set K := max k 1
  have hK : 1 ≤ K := le_max_right _ _
  have hkK : k ≤ K := le_max_left _ _
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε₀)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM_bound : 1 / (M : ℝ) ≤ ε₀ / 4 := by
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 4)]
    have h1 := (div_lt_iff₀ hε₀).mp hM
    linarith
  obtain ⟨α, hα, hcount⟩ :=
    ClauseSet.Sparsification.exists_sum_choose_le hK (ε := 1 / M) (by positivity)
  have hLB : Sparsify.LeafBound K α M := fun N => by
    have hlt : N < M * (N / M + 1) := by
      have := Nat.mod_lt N (Nat.cast_pos.mp hMpos)
      have := Nat.div_add_mod N M
      nlinarith
    have hltR : (N : ℝ) < M * ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    have h2 : (1 / M : ℝ) * N ≤ ((N / M + 1 : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
      linarith
    exact_mod_cast (hcount N).trans
      (Real.rpow_natCast 2 _ ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)
  refine ⟨2 * Sparsify.occBound K α + 1, fun S hS_agree hS_dec => ?_⟩
  set R := sparsifyToOVReduction K α k
  let oracle : List (List Bool) × List (List Bool) → Bool := fun p => decide (p ∈ S)
  have hOracle : ∀ p, p ∈ S ↔ oracle p = true := fun p => by simp [oracle]
  have hOracleLow : ∀ p, OV.IsLowDim (2 * Sparsify.occBound K α + 1) p →
      (oracle p = true ↔ p ∈ OV) := fun p hp => (hOracle p).symm.trans (hS_agree p hp)
  have hrun := fun φ => sp_run_spec hK hα hkK hLB oracle hOracleLow φ
  let r : CNF ℕ → ℕ := fun φ => (hrun φ).choose
  have hr_spec (φ : CNF ℕ) := (hrun φ).choose_spec
  obtain ⟨dI, _, hIdeg⟩ := (sp_polyTime_init K α k).exists_degree
  obtain ⟨dQ, Eov, hQuery⟩ := sp_exists_computableInO_query K α k
  obtain ⟨dSt, _, hStdeg⟩ := (sp_polyTime_step K α k).exists_degree
  have hFinish : ComputableInO R.finish R.encState encBool
      (fun s => (R.encState s).length) (fun s => (R.encState s).length) :=
    ComputableInO.snd (encList encCNF) encBool
  have hrounds (φ : CNF ℕ) : ((r φ + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ ((ε₀ / 4) * φ.numVars) := by
    have h1 : r φ + 1 ≤ 5 * 2 ^ (φ.numVars / M) :=
      (Nat.add_le_add_right (hr_spec φ).1 1).trans (Sparsify.rounds_add_one_le M φ)
    have h2 : ((2 ^ (φ.numVars / M) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((ε₀ / 4) * φ.numVars) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : ((φ.numVars / M : ℕ) : ℝ) ≤ (φ.numVars : ℝ) / M := Nat.cast_div_le
      have hmul := mul_le_mul_of_nonneg_right hM_bound (Nat.cast_nonneg φ.numVars)
      linarith [show (1 / (M : ℝ)) * (φ.numVars : ℝ) = (φ.numVars : ℝ) / M by ring]
    have h1R : ((r φ + 1 : ℕ) : ℝ) ≤ 5 * ((2 ^ (φ.numVars / M) : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hinv (φ : CNF ℕ) := (hr_spec φ).2.2.2
  obtain ⟨C_loc, hLocal⟩ := sp_localTime_bound (dI := dI) (dQ := dQ) (dSt := dSt) (Eov := Eov)
    hε₁ oracle r hrounds hinv
  obtain ⟨C_q, hQCost⟩ := sp_queryCost_bound (Eall := dI + 3 * dQ + 3 * dSt + 2 * Eov + 6)
    (by omega) hε₀ hε₁ hεε oracle r hrounds hinv
  exact ⟨dI + 3 * dQ + 3 * dSt + 2 * Eov + 6,
    R.decidableInTimeO_of_oracle hIdeg.inO hQuery hStdeg.inO hFinish
      (fun φ => by positivity) oracle hOracle (fun φ => (hr_spec φ).2.1)
      (fun φ => (hr_spec φ).2.2.1) hLocal hQCost hS_dec⟩

/-- **`SETH` implies the Low-Dimension Orthogonal Vectors Hypothesis (`LowDimOVH`)**:
combining clause sparsification with split-and-list rules out truly subquadratic algorithms even on
instances of dimension `O(log N)`. -/
theorem LowDimOVH_of_SETH (hSETH : SETH) : LowDimOVH := by
  intro ε hε
  obtain ⟨k, hk⟩ := hSETH (min ε 1 / 4) (by positivity)
  obtain ⟨c, hc⟩ := DecidableInTimeO.decidableInExpTime_KSAT_of_lowDimOV k hε
  exact ⟨c, fun ⟨S, hagree, hdec⟩ => hk (hc S hagree hdec)⟩

/-- Under `LowDimOVH`, the exact restricted language `LowDimOV c` admits no truly subquadratic
decider. -/
theorem LowDimOVH.not_decidableInTimeO_lowDimOV (hL : LowDimOVH) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ¬DecidableInTimeO (LowDimOV c) encOV fun p =>
      (((encOV p).length : ℝ) + 1) ^ (2 - ε) := by
  obtain ⟨c, hc⟩ := hL ε hε
  exact ⟨c, fun hdec => hc ⟨LowDimOV c, fun p hp => ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩, hdec⟩⟩

/-- Under `LowDimOVH`, no algorithm agreeing with `OV` on `c`-low-dimensional instances runs in
time `O(N ^ (2 - ε) + L)` where `N` is the number of vectors and `L` is the encoded length. -/
theorem LowDimOVH.not_decidableInTimeO_size (hL : LowDimOVH) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ¬∃ S : Set (List (List Bool) × List (List Bool)),
      (∀ p, OV.IsLowDim c p → (p ∈ S ↔ p ∈ OV)) ∧
      DecidableInTimeO S encOV fun p =>
        ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) + (encOV p).length := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  obtain ⟨c, hc⟩ := hL ε₀ hε₀
  refine ⟨c, fun ⟨S, hagree, hdec⟩ =>
    hc ⟨S, hagree, hdec.mono 2 (fun p => ?_) (fun p => by positivity)⟩⟩
  have hNL : p.1.length + p.2.length ≤ (encOV p).length := by
    have h1 := length_le_length_encList encBits p.1
    have h2 := length_le_length_encList encBits p.2
    rw [encOV, length_encPair]
    omega
  have hL1 : (1 : ℝ) ≤ ((encOV p).length : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)]
  have h1 : ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) ≤
      (((encOV p).length : ℝ) + 1) ^ (2 - ε₀) := by
    rcases Nat.eq_zero_or_pos (p.1.length + p.2.length) with h0 | h0
    · rw [h0, Nat.cast_zero]
      by_cases h2 : 2 - ε = 0
      · rw [h2, Real.rpow_zero]
        exact Real.one_le_rpow hL1 (by linarith [min_le_right ε 1])
      · rw [Real.zero_rpow h2]; positivity
    · have hN1 : (1 : ℝ) ≤ ((p.1.length + p.2.length : ℕ) : ℝ) := by exact_mod_cast h0
      have hNL_R : ((p.1.length + p.2.length : ℕ) : ℝ) ≤ ((encOV p).length : ℝ) + 1 := by
        exact_mod_cast Nat.le_succ_of_le hNL
      calc ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε)
          ≤ ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε₀) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left ε 1])
        _ ≤ (((encOV p).length : ℝ) + 1) ^ (2 - ε₀) :=
            Real.rpow_le_rpow (by positivity) hNL_R (by linarith [min_le_right ε 1])
  have h2 : ((encOV p).length : ℝ) ≤ (((encOV p).length : ℝ) + 1) ^ (2 - ε₀) := by
    calc ((encOV p).length : ℝ) ≤ ((encOV p).length : ℝ) + 1 := by linarith
      _ = (((encOV p).length : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (((encOV p).length : ℝ) + 1) ^ (2 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [min_le_right ε 1])
  push_cast at h1 ⊢
  linarith


/-- Executable low-dimension predicate on Orthogonal Vectors instances. -/
@[expose] def OV.isLowDimBool (c : ℕ) (p : List (List Bool) × List (List Bool)) : Bool :=
  decide (OV.dim p ≤ c * Nat.size (p.1.length + p.2.length) + c)

theorem OV.isLowDimBool_eq_true_iff (c : ℕ) (p : List (List Bool) × List (List Bool)) :
    OV.isLowDimBool c p = true ↔ OV.IsLowDim c p := by
  simp [OV.isLowDimBool, OV.IsLowDim]

private theorem OV.dim_le_encOV (p : List (List Bool) × List (List Bool)) :
    OV.dim p ≤ (encOV p).length := by
  refine OV.dim_le fun v hv => ?_
  rw [encOV, length_encPair]
  rcases List.mem_append.mp hv with hv | hv
  · have h := length_le_encList_of_mem encBits hv
    rw [encBits_apply] at h
    omega
  · have h := length_le_encList_of_mem encBits hv
    rw [encBits_apply] at h
    omega

private theorem OV.count_le_encOV (p : List (List Bool) × List (List Bool)) :
    p.1.length + p.2.length ≤ (encOV p).length := by
  have h1 := length_le_length_encList encBits p.1
  have h2 := length_le_length_encList encBits p.2
  rw [encOV, length_encPair]
  omega

/-- Testing `OV.IsLowDim c p` takes quasi-linear time `O((L + 1) * (log L + 1) ^ D)`. -/
theorem OV.exists_computableInO_isLowDimBool (c : ℕ) :
    ∃ D : ℕ, ComputableInO (OV.isLowDimBool c) encOV encBool
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D)
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D) := by
  obtain ⟨D₀, hDC⟩ := OV.exists_computableInO_dimAndCount
  let check : ℕ × ℕ → Bool := fun q => decide (q.1 ≤ c * Nat.size q.2 + c)
  have hCheckPoly : ComputableInPolyTime check (encPair encNat encNat) encBool := by
    have hsize : ComputableInPolyTime (fun q : ℕ × ℕ => Nat.size q.2)
        (encPair encNat encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encNat encNat))
    have hrhs : ComputableInPolyTime (fun q : ℕ × ℕ => c * Nat.size q.2 + c)
        (encPair encNat encNat) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const c).prod hsize)).prod (ComputableInPolyTime.const c))
    exact ComputableInPolyTime.binary_le.comp ((ComputableInPolyTime.fst encNat encNat).prod hrhs)
  obtain ⟨dC, _, hCheckDeg⟩ := hCheckPoly.exists_degree
  have hcomp : ComputableInO (OV.isLowDimBool c) encOV encBool
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D₀ +
        ((encPair encNat encNat (OV.dim p, p.1.length + p.2.length)).length + 1) ^ dC)
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D₀ +
        ((encPair encNat encNat (OV.dim p, p.1.length + p.2.length)).length + 1) ^ dC) :=
    hCheckDeg.inO.comp hDC
  refine ⟨D₀ + dC, hcomp.mono (3 ^ dC + 1) (fun p => ?_) (fun p => ?_)⟩ <;>
  · set L := (encOV p).length with hL
    have hpair : (encPair encNat encNat (OV.dim p, p.1.length + p.2.length)).length + 1 ≤
        3 * (Nat.size L + 1) := by
      rw [length_encPair, encNat_apply, encNat_apply]
      dsimp only
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      have hd : (OV.dim p).size ≤ L.size := Nat.size_le_size (OV.dim_le_encOV p)
      have hn : (p.1.length + p.2.length).size ≤ L.size := Nat.size_le_size (OV.count_le_encOV p)
      omega
    set A := (L + 1) * (Nat.size L + 1) ^ (D₀ + dC)
    have hpowC : ((encPair encNat encNat (OV.dim p, p.1.length + p.2.length)).length + 1) ^ dC ≤
        3 ^ dC * A :=
      calc ((encPair encNat encNat (OV.dim p, p.1.length + p.2.length)).length + 1) ^ dC
          ≤ (3 * (Nat.size L + 1)) ^ dC := Nat.pow_le_pow_left hpair dC
        _ = 3 ^ dC * (Nat.size L + 1) ^ dC := Nat.mul_pow _ _ _
        _ ≤ 3 ^ dC * (Nat.size L + 1) ^ (D₀ + dC) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))
        _ ≤ 3 ^ dC * A :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hD0 : (L + 1) * (Nat.size L + 1) ^ D₀ ≤ A :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))
    calc (L + 1) * (Nat.size L + 1) ^ D₀ +
          ((encPair encNat encNat (OV.dim p, p.1.length + p.2.length)).length + 1) ^ dC
        ≤ A + 3 ^ dC * A := Nat.add_le_add hD0 hpowC
      _ ≤ (3 ^ dC + 1) * (A + 1) := by
          have hdist : (3 ^ dC + 1) * (A + 1) = (A + 3 ^ dC * A) + (3 ^ dC + 1) := by ring
          rw [hdist]
          exact Nat.le_add_right _ _

/-- **`LowDimOVH` implies `OVH`**: gating a moderate-dimension `OV` decider running in time
`N ^ (2 - ε) * (d + 1) ^ e` behind the quasi-linear low-dimension check `OV.isLowDimBool` yields
a truly subquadratic decider for `LowDimOV c`. -/
theorem LowDimOVH.ovh (hL : LowDimOVH) : OVH := by
  intro ε hε e hOV
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₁ : ε₀ ≤ 1 := min_le_right ε 1
  have hεε : ε₀ ≤ ε := min_le_left ε 1
  obtain ⟨c, hc⟩ := hL (ε₀ / 2) (by positivity)
  obtain ⟨D, hTest⟩ := OV.exists_computableInO_isLowDimBool c
  obtain ⟨g, t, cG, hgO, hgOV, htG⟩ := hOV.exists_computableInO
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    Nat.exists_size_add_one_pow_le_mul_rpow D (ε := ε₀ / 4) (by positivity)
  obtain ⟨K₂, hK₂, hK₂b⟩ :=
    Nat.exists_size_add_one_pow_le_mul_rpow e (ε := ε₀ / 2) (by positivity)
  have hdec := hTest.ite hgO (ComputableInO.const false)
  set C_all : ℝ := K₁ + 1 + cG * (((c + 1) ^ e : ℕ) : ℝ) * K₂ + cG
  refine hc ⟨LowDimOV c, fun p hp => ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩, ?_⟩
  refine (DecidableInTimeO.of_computableInO hdec (fun p => ?_) (fun p => le_rfl)).mono
    (⌈C_all⌉₊ + 1) (fun p => ?_) (fun p => by positivity)
  · simp only [LowDimOV, Set.mem_ofPred_eq, hgOV, ← OV.isLowDimBool_eq_true_iff]
    cases OV.isLowDimBool c p <;> simp
  · set L := (encOV p).length
    set X : ℝ := (L : ℝ) + 1
    have hX1 : 1 ≤ X := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hX0 : 0 < X := by linarith
    have hTtest : (((L + 1) * (Nat.size L + 1) ^ D : ℕ) : ℝ) ≤ K₁ * X ^ (2 - ε₀ / 2) := by
      have h1 : (((L + 1) * (Nat.size L + 1) ^ D : ℕ) : ℝ) ≤ K₁ * X ^ (1 + ε₀ / 4) := by
        push_cast
        rw [Real.rpow_add hX0, Real.rpow_one]
        have := hK₁b L
        push_cast at this
        calc X * ((Nat.size L : ℝ) + 1) ^ D ≤ X * (K₁ * X ^ (ε₀ / 4)) := by gcongr
          _ = K₁ * (X * X ^ (ε₀ / 4)) := by ring
      have h2 : X ^ (1 + ε₀ / 4) ≤ X ^ (2 - ε₀ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hK₁))
    have hXge1 : (1 : ℝ) ≤ X ^ (2 - ε₀ / 2) := Real.one_le_rpow hX1 (by linarith)
    have hCceil : C_all ≤ ((⌈C_all⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil C_all
      push_cast; linarith
    change ((((L + 1) * (Nat.size L + 1) ^ D +
      if OV.isLowDimBool c p then t p else L : ℕ) : ℝ)) ≤ _
    split_ifs with hlow
    · have hlowP : OV.IsLowDim c p := (OV.isLowDimBool_eq_true_iff c p).mp hlow
      have hNL : p.1.length + p.2.length ≤ L := OV.count_le_encOV p
      have hNpow : ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) ≤ X ^ (2 - ε₀) := by
        rcases Nat.eq_zero_or_pos (p.1.length + p.2.length) with h0 | h0
        · rw [h0, Nat.cast_zero]
          by_cases h2 : 2 - ε = 0
          · rw [h2, Real.rpow_zero]
            exact Real.one_le_rpow hX1 (by linarith)
          · rw [Real.zero_rpow h2]; positivity
        · have hN1 : (1 : ℝ) ≤ ((p.1.length + p.2.length : ℕ) : ℝ) := by exact_mod_cast h0
          have hNX : ((p.1.length + p.2.length : ℕ) : ℝ) ≤ X := by
            dsimp only [X]
            have : (p.1.length + p.2.length : ℕ) ≤ L + 1 := Nat.le_succ_of_le hNL
            exact_mod_cast this
          exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans
            (Real.rpow_le_rpow (by positivity) hNX (by linarith))
      have hd_nat : OV.dim p + 1 ≤ (c + 1) * (Nat.size L + 1) := by
        have hsz : Nat.size (p.1.length + p.2.length) ≤ Nat.size L := Nat.size_le_size hNL
        unfold OV.IsLowDim at hlowP
        nlinarith
      have hdpow : ((OV.dim p : ℝ) + 1) ^ e ≤ (((c + 1) ^ e : ℕ) : ℝ) * K₂ * X ^ (ε₀ / 2) := by
        have h1 : ((OV.dim p : ℝ) + 1) ≤ ((c + 1 : ℕ) : ℝ) * ((Nat.size L : ℝ) + 1) := by
          exact_mod_cast hd_nat
        have h2 := hK₂b L
        push_cast at h2
        calc ((OV.dim p : ℝ) + 1) ^ e
            ≤ (((c + 1 : ℕ) : ℝ) * ((Nat.size L : ℝ) + 1)) ^ e :=
              pow_le_pow_left₀ (by positivity) h1 e
          _ = (((c + 1) ^ e : ℕ) : ℝ) * ((Nat.size L : ℝ) + 1) ^ e := by
              rw [mul_pow]; push_cast; rfl
          _ ≤ (((c + 1) ^ e : ℕ) : ℝ) * (K₂ * X ^ (ε₀ / 2)) := by gcongr
          _ = (((c + 1) ^ e : ℕ) : ℝ) * K₂ * X ^ (ε₀ / 2) := by ring
      have hprod : ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) * ((OV.dim p : ℝ) + 1) ^ e ≤
          (((c + 1) ^ e : ℕ) : ℝ) * K₂ * X ^ (2 - ε₀ / 2) := by
        have hcombine : X ^ (2 - ε₀) * X ^ (ε₀ / 2) = X ^ (2 - ε₀ / 2) := by
          rw [← Real.rpow_add hX0]; congr 1; ring
        calc ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) * ((OV.dim p : ℝ) + 1) ^ e
            ≤ X ^ (2 - ε₀) * ((((c + 1) ^ e : ℕ) : ℝ) * K₂ * X ^ (ε₀ / 2)) :=
              mul_le_mul hNpow hdpow (by positivity) (by positivity)
          _ = (((c + 1) ^ e : ℕ) : ℝ) * K₂ * (X ^ (2 - ε₀) * X ^ (ε₀ / 2)) := by ring
          _ = (((c + 1) ^ e : ℕ) : ℝ) * K₂ * X ^ (2 - ε₀ / 2) := by rw [hcombine]
      have ht_le : (t p : ℝ) ≤ (cG * (((c + 1) ^ e : ℕ) : ℝ) * K₂ + cG) * X ^ (2 - ε₀ / 2) := by
        have h1 := htG p
        have hcG : (0 : ℝ) ≤ cG := Nat.cast_nonneg cG
        have h2 := mul_le_mul_of_nonneg_left hprod hcG
        have h3 : (cG : ℝ) ≤ cG * X ^ (2 - ε₀ / 2) := le_mul_of_one_le_right hcG hXge1
        linarith
      have hCall_le : C_all * X ^ (2 - ε₀ / 2) ≤ ((⌈C_all⌉₊ + 1 : ℕ) : ℝ) * X ^ (2 - ε₀ / 2) :=
        mul_le_mul_of_nonneg_right hCceil (by positivity)
      have hnn_c : (0 : ℝ) ≤ ((⌈C_all⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hX_nn : (0 : ℝ) ≤ X ^ (2 - ε₀ / 2) := by positivity
      push_cast at hTtest hCall_le hnn_c ⊢
      dsimp only [C_all] at hCall_le
      nlinarith
    · have hL_le : (L : ℝ) ≤ X ^ (2 - ε₀ / 2) :=
        calc (L : ℝ) ≤ X := by linarith
          _ = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ (2 - ε₀ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have hCall_le : C_all * X ^ (2 - ε₀ / 2) ≤ ((⌈C_all⌉₊ + 1 : ℕ) : ℝ) * X ^ (2 - ε₀ / 2) :=
        mul_le_mul_of_nonneg_right hCceil (by positivity)
      have hnn_c : (0 : ℝ) ≤ ((⌈C_all⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hX_nn : (0 : ℝ) ≤ X ^ (2 - ε₀ / 2) := by positivity
      have hrest_nn : (0 : ℝ) ≤ cG * (((c + 1) ^ e : ℕ) : ℝ) * K₂ + cG := by positivity
      push_cast at hTtest hCall_le hnn_c ⊢
      dsimp only [C_all] at hCall_le
      nlinarith

end LowDimOV

end Cslib.Complexity
