/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.MCSP.Partial
public import CslibFrontier.Computability.MCSP.PartialHardness.Reduction
public import CslibFrontier.Computability.MCSP.PartialNP
public import CslibFrontier.Computability.MCSP.SuccinctNP
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Partial Boolean Function Circuit Minimization and NP-Hardness Reductions

This module develops standalone foundations and polynomial-time `NP`-hardness reductions for partial
Boolean truth-table minimization over `Fin N → Option Bool` and `Cslib.PartialMCSP.Instance`,
composing directly with `Cslib.PartialMCSP`, `Cslib.SuccinctMCSP`, `Cslib.Circuits.Boolean`,
`Cslib.Logic.PL.DNF`, `Cslib.Complexity.SetCover`, and `Cslib.Complexity.VertexCover`.

## Main definitions

* `Cslib.PartialMCSP.PartialTable.Consistent`, `Cslib.PartialMCSP.PartialTable.Refines`: entrywise
  consistency of total truth tables with partial truth tables `Fin N → Option Bool`, and the
  refinement partial order on partial truth tables.
* `Cslib.PartialMCSP.setCoverPartialInstance`, `Cslib.PartialMCSP.setCoverToSuccinct`: exact
  combinatorial reductions from unweighted Set Cover to partial truth-table circuit minimization
  over the full De Morgan basis, in full-table and succinct sample-list representations.
* `Cslib.PartialMCSP.PartialDNFMCSP`, `Cslib.PartialMCSP.dnfVerifier`: partial truth-table DNF
  minimization on `PartialMCSP.Instance` and its explicit fixed-width DNF witness verifier.
* `Cslib.PartialMCSP.evenCode`, `Cslib.PartialMCSP.oddCode`, `Cslib.PartialMCSP.TripartiteGraph`,
  `Cslib.PartialMCSP.tripartiteToPartialDNF`, `Cslib.PartialMCSP.vertexCoverToPartialDNF`:
  parity-subcube coding, 3-partite vertex cover, and the deterministic polynomial-time reduction
  from `VertexCover` to `PartialDNFMCSP` on full partial truth tables.

## Main results

* `Cslib.PartialMCSP.PartialTable.consistent_iff_agreesWith`,
  `Cslib.PartialMCSP.mem_of_refines`, `Cslib.PartialMCSP.mem_binaryGate_of_refines`: consistency
  and refinement monotonicity for partial truth tables and `PartialMCSP`.
* `Cslib.Complexity.SetCover_npHard`, `Cslib.Complexity.SetCover_npComplete`: exact unweighted
  Set Cover is `NP`-complete.
* `Cslib.PartialMCSP.setCoverPartialInstance_mem_iff`,
  `Cslib.PartialMCSP.setCoverPartialInstance_mem_binaryGate_iff`: exact equivalence between
  unweighted Set Cover and full De Morgan circuit minimization on the induced partial truth table.
* `Cslib.PartialMCSP.polyTimeReducible_SetCover_SuccinctMCSP`,
  `Cslib.PartialMCSP.polyTimeReducible_SetCover_SuccinctMCSP_encBinary`,
  `Cslib.SuccinctMCSP.npHard`, `Cslib.SuccinctMCSP.npComplete`,
  `Cslib.SuccinctMCSP.npHard_encBinary`, `Cslib.SuccinctMCSP.npComplete_encBinary`: deterministic
  polynomial-time `NP`-completeness of `SuccinctMCSP` under both unary and binary threshold
  encodings via Set Cover.
* `Cslib.PartialMCSP.PartialDNFMCSP_mem_NP`,
  `Cslib.PartialMCSP.PartialDNFMCSP_mem_NP_encBinary`: `NP` membership of `PartialDNFMCSP` under
  both unary and binary threshold encodings.
* `Cslib.PartialMCSP.term_eq_of_forall_parity_true_eval_false`: parity-subcube rigidity for
  conjunctive terms vanishing on all odd-parity assignments.
* `Cslib.PartialMCSP.tripartiteToPartialDNF_mem_iff`,
  `Cslib.PartialMCSP.vertexCoverToPartialDNF_mem_iff`,
  `Cslib.PartialMCSP.polyTimeReducible_VertexCover_PartialDNFMCSP`,
  `Cslib.PartialMCSP.polyTimeReducible_VertexCover_PartialDNFMCSP_encBinary`,
  `Cslib.PartialMCSP.PartialDNFMCSP_npHard`, `Cslib.PartialMCSP.PartialDNFMCSP_npComplete`,
  `Cslib.PartialMCSP.PartialDNFMCSP_npHard_encBinary`,
  `Cslib.PartialMCSP.PartialDNFMCSP_npComplete_encBinary`,
  `Cslib.PartialMCSP.polyTimeReducible_SetCover_PartialDNFMCSP`,
  `Cslib.PartialMCSP.polyTimeReducible_SetCover_PartialDNFMCSP_encBinary`: deterministic
  polynomial-time `NP`-completeness of `PartialDNFMCSP` on full partial truth tables.
* `Cslib.PartialMCSP.rpReducible_SetCover_PartialMCSP`,
  `Cslib.PartialMCSP.rpReducible_SetCover_PartialMCSP_encBinary`,
  `Cslib.PartialMCSP.rpReducible_GapSetCoverFn_PartialMCSP`,
  `Cslib.PartialMCSP.rpReducible_GapSetCover_PartialMCSP`: randomized one-sided-error reductions
  from `SetCover` and `GapSetCover` to general `PartialMCSP`.
* Non-vacuity witness theorems demonstrating sharp membership thresholds for `SetCover`,
  `setCoverPartialInstance`, `setCoverToSuccinct`, `PartialDNFMCSP`, and
  `vertexCoverToPartialDNF`.
-/

public section

namespace Cslib

open Circuits Circuits.Boolean Complexity Logic.PL Turing.MultiTapeTM

/-! ### Partial Boolean truth tables `Fin N → Option Bool` and refinement -/

namespace PartialMCSP

namespace PartialTable

variable {N : ℕ}

/-- A total truth table `y : Fin N → Bool` is consistent with a partial truth table
`T : Fin N → Option Bool` when `y` agrees with `T` at every specified (`some`) entry. -/
@[expose] def Consistent (T : Fin N → Option Bool) (y : Fin N → Bool) : Prop :=
  ∀ i b, T i = some b → y i = b

/-- Partial truth table `T₂` refines `T₁` when every entry specified by `T₁` is also specified
with the same Boolean value by `T₂`. -/
@[expose] def Refines (T₁ T₂ : Fin N → Option Bool) : Prop :=
  ∀ i b, T₁ i = some b → T₂ i = some b

theorem Refines.refl (T : Fin N → Option Bool) : Refines T T :=
  fun _ _ h => h

theorem Refines.trans {T₁ T₂ T₃ : Fin N → Option Bool}
    (h₁₂ : Refines T₁ T₂) (h₂₃ : Refines T₂ T₃) : Refines T₁ T₃ :=
  fun i b h => h₂₃ i b (h₁₂ i b h)

theorem Refines.antisymm {T₁ T₂ : Fin N → Option Bool}
    (h₁₂ : Refines T₁ T₂) (h₂₁ : Refines T₂ T₁) : T₁ = T₂ := by
  funext i
  cases h₁ : T₁ i with
  | none =>
    cases h₂ : T₂ i with
    | none => rfl
    | some b =>
      have := h₂₁ i b h₂
      rw [h₁] at this
      cases this
  | some b => exact (h₁₂ i b h₁).symm

/-- Consistency is preserved when relaxing a partial truth table to a coarser one. -/
theorem Consistent.of_refines {T₁ T₂ : Fin N → Option Bool} {y : Fin N → Bool}
    (href : Refines T₁ T₂) (hcons : Consistent T₂ y) : Consistent T₁ y :=
  fun i b h => hcons i b (href i b h)

/-- For a partial truth table of length `2 ^ n`, consistency with `MCSP.truthTable n f` is
equivalent to `PartialMCSP.Instance.AgreesWith f`. -/
theorem consistent_iff_agreesWith {n s : ℕ} {T : Fin (2 ^ n) → Option Bool}
    {f : BooleanFunction n} :
    Consistent T (MCSP.truthTable n f) ↔ (⟨n, T, s⟩ : PartialMCSP.Instance).AgreesWith f := by
  simpa only [Consistent, MCSP.truthTable_apply] using
    (Instance.agreesWith_iff_table (x := ⟨n, T, s⟩) (f := f)).symm

end PartialTable

/-- Relaxing specified entries of a partial truth table to don't-care (`none`) preserves
membership in `PartialMCSP`. -/
theorem mem_of_refines {n s : ℕ} {T₁ T₂ : Fin (2 ^ n) → Option Bool}
    (href : PartialTable.Refines T₁ T₂) (h : (⟨n, T₂, s⟩ : Instance) ∈ PartialMCSP) :
    (⟨n, T₁, s⟩ : Instance) ∈ PartialMCSP := by
  rw [mem_iff_exists_circuit_table] at h ⊢
  obtain ⟨c, hsize, hagree⟩ := h
  exact ⟨c, hsize, fun i b hi => hagree i b (href i b hi)⟩

/-- Relaxing specified entries of a partial truth table to don't-care (`none`) preserves
membership in `PartialMCSP.BinaryGate`. -/
theorem mem_binaryGate_of_refines {n s : ℕ} {T₁ T₂ : Fin (2 ^ n) → Option Bool}
    (href : PartialTable.Refines T₁ T₂) (h : (⟨n, T₂, s⟩ : Instance) ∈ BinaryGate) :
    (⟨n, T₁, s⟩ : Instance) ∈ BinaryGate := by
  obtain ⟨c, hcost, hagree⟩ := h
  refine ⟨c, hcost, Instance.agreesWith_iff_table.mpr fun i b hi => ?_⟩
  exact Instance.agreesWith_iff_table.mp hagree i b (href i b hi)

end PartialMCSP

/-! ### Exact `NP`-completeness of unweighted Set Cover -/

namespace Complexity

/-- Exact unweighted Set Cover is `NP`-hard under `encSetCover`. -/
theorem SetCover_npHard : NPHard encSetCover SetCover := by
  refine (GapSetCover_npHard (by norm_num : (1 : ℝ) < 2)).npHard_of_subset ?_ ?_
  · rintro ⟨S, k⟩ hyes
    rw [GapSetCover, mem_yes_GapSetCoverFn] at hyes
    exact mem_SetCover_iff_optCoverSize.mpr hyes
  · refine Set.disjoint_left.mpr fun ⟨S, k⟩ hmem hno => ?_
    rw [mem_SetCover_iff_optCoverSize] at hmem
    rw [GapSetCover, mem_no_GapSetCoverFn] at hno
    have h1 : (S.optCoverSize : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.2
    linarith [hno.2.1, hno.2.2]

/-- Exact unweighted Set Cover is `NP`-complete under `encSetCover`. -/
theorem SetCover_npComplete : NPComplete encSetCover SetCover :=
  ⟨SetCover_mem_NP, SetCover_npHard⟩

end Complexity

/-! ### Exact Set Cover reduction to partial truth-table circuit minimization -/

namespace PartialMCSP

/-- Characteristic input vector `χ_u : BitString S.sets.length` recording which candidate sets of
`S` contain the ground element `u`. -/
@[expose] def setCoverCharVec (S : SetSystem) (u : ℕ) : BitString S.sets.length :=
  fun j => decide (u ∈ S.sets[j])

/-- Partial truth table induced by a set system `S` and cover bound `k`: the all-zeros input is
mapped to `some false`, each element characteristic vector `χ_u` (`u ∈ S.ground`) is mapped to
`some true`, and all other inputs are don't-care (`none`), with circuit-size threshold `k - 1`. -/
@[expose] def setCoverPartialInstance (S : SetSystem) (k : ℕ) : Instance where
  arity := S.sets.length
  table i :=
    let x := (BitString.equivFin S.sets.length).symm i
    if x = fun _ => false then some false
    else if decide (∃ u ∈ S.ground, setCoverCharVec S u = x) then some true
    else none
  threshold := k - 1

@[simp] theorem setCoverPartialInstance_arity (S : SetSystem) (k : ℕ) :
    (setCoverPartialInstance S k).arity = S.sets.length := rfl

@[simp] theorem setCoverPartialInstance_threshold (S : SetSystem) (k : ℕ) :
    (setCoverPartialInstance S k).threshold = k - 1 := rfl

theorem setCoverPartialInstance_partialFunction_zero (S : SetSystem) (k : ℕ) :
    (setCoverPartialInstance S k).partialFunction (fun _ => false) = some false := by
  dsimp only [Instance.partialFunction, setCoverPartialInstance]
  rw [Equiv.symm_apply_apply]
  exact ite_eq_left rfl

theorem setCoverPartialInstance_partialFunction_charVec {S : SetSystem} (hcov : S.Coverable)
    (k : ℕ) {u : ℕ} (hu : u ∈ S.ground) :
    (setCoverPartialInstance S k).partialFunction (setCoverCharVec S u) = some true := by
  obtain ⟨C, hC⟩ := hcov
  obtain ⟨j, -, huj⟩ := hC u hu
  have hne : setCoverCharVec S u ≠ fun _ => false := fun h => by
    have h0 := congrFun h j
    simp only [setCoverCharVec, decide_eq_false_iff_not] at h0
    exact h0 huj
  dsimp only [Instance.partialFunction, setCoverPartialInstance]
  rw [Equiv.symm_apply_apply, ite_eq_right hne, ite_eq_left (decide_eq_true ⟨u, hu, rfl⟩)]

/-- Construct a De Morgan circuit computing the disjunction of the variables in a nonempty finite
set `C : Finset (Fin n)` using exactly `C.card - 1` binary `OR` gates. -/
private theorem exists_orCircuit_of_nonempty {n : ℕ} {C : Finset (Fin n)} (hC : C.Nonempty) :
    ∃ c : Circuit signature n 1,
      c.size = C.card - 1 ∧
      ∀ x : BitString n, c.eval interpretation x 0 = decide (∃ j ∈ C, x j = true) := by
  have hpos : 0 < C.toList.length := by
    rw [Finset.length_toList]
    exact hC.card_pos
  let F : PosFormula n := PosFormula.orFin C.toList.length hpos fun i =>
    PosFormula.var (C.toList[i])
  have hleaf : F.leafSize = C.toList.length := by
    simpa [F] using PosFormula.leafSize_orFin_of_eq C.toList.length hpos
      (fun i => PosFormula.var (C.toList[i])) 1 (fun _ => rfl)
  have hsize : F.size = C.card - 1 := by
    have h1 := F.size_add_one
    rw [hleaf, Finset.length_toList] at h1
    omega
  refine ⟨F.toCircuit, by simpa using hsize, fun x => ?_⟩
  rw [PosFormula.eval_toCircuit]
  dsimp only [F]
  rw [PosFormula.eval_orFin, decide_eq_decide]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨C.toList[i], Finset.mem_toList.mp (List.getElem_mem i.isLt), by simpa using hi⟩
  · rintro ⟨j, hjC, hjx⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hjC)
    exact ⟨⟨idx, hidx⟩, by simpa using hjx⟩

/-- **Exact combinatorial equivalence (binary-gate measure):** for any coverable set system `S`
with nonempty ground set and any `1 ≤ k`, `(S, k)` admits a set cover of size at most `k` if and
only if `setCoverPartialInstance S k` lies in `PartialMCSP.BinaryGate`. -/
theorem setCoverPartialInstance_mem_binaryGate_iff {S : SetSystem} (hcov : S.Coverable)
    (hne : S.ground ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    (S, k) ∈ SetCover ↔ setCoverPartialInstance S k ∈ BinaryGate := by
  rw [mem_SetCover_iff]
  constructor
  · rintro ⟨C, hC, hcard⟩
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil S.ground hne
    obtain ⟨j₀, hj₀, -⟩ := hC u₀ hu₀
    obtain ⟨c, hcsize, hceval⟩ := exists_orCircuit_of_nonempty ⟨j₀, hj₀⟩
    refine ⟨c, (c.program.cost_binaryCost_le).trans ?_, fun y b hy => ?_⟩
    · rw [setCoverPartialInstance_threshold]
      omega
    · change c.eval interpretation y 0 = b
      let y' : BitString S.sets.length := y
      change c.eval interpretation y' 0 = b
      rw [hceval y']
      have hy' : (setCoverPartialInstance S k).partialFunction y' = some b := hy
      dsimp only [Instance.partialFunction, setCoverPartialInstance] at hy'
      rw [Equiv.symm_apply_apply] at hy'
      split_ifs at hy' with h0 h1
      · cases hy'
        subst h0
        simp
      · cases hy'
        rw [decide_eq_true_iff] at h1 ⊢
        obtain ⟨u, hu, hu_eq⟩ := h1
        obtain ⟨j, hjC, huj⟩ := hC u hu
        exact ⟨j, hjC, by rw [← hu_eq]; simp only [setCoverCharVec, decide_eq_true_eq]; exact huj⟩
  · rintro ⟨c, hcost, hagree⟩
    have hcost' : c.program.cost binaryCost ≤ k - 1 := hcost
    let c' : Circuit signature S.sets.length 1 := c
    refine ⟨c'.inputSupport, fun u hu => ?_, ?_⟩
    · have h0 : c'.eval interpretation (fun _ => false) 0 = false :=
        hagree _ false (setCoverPartialInstance_partialFunction_zero S k)
      have hu1 : c'.eval interpretation (setCoverCharVec S u) 0 = true :=
        hagree _ true (setCoverPartialInstance_partialFunction_charVec hcov k hu)
      by_contra hmiss
      push Not at hmiss
      have heq : c'.eval interpretation (setCoverCharVec S u) =
          c'.eval interpretation (fun _ => false) := by
        refine c'.dependsOn_eval interpretation fun j hj => ?_
        simp only [setCoverCharVec, decide_eq_false_iff_not]
        exact hmiss j (Finset.mem_coe.mp hj)
      have hcontra := congrFun heq 0
      rw [hu1, h0] at hcontra
      exact Bool.false_ne_true hcontra.symm
    · have hsupp : c'.inputSupport.card ≤ 1 + c'.program.cost binaryCost :=
        c'.card_inputSupport_le_cost_binaryCost
      have hcost'' : c'.program.cost binaryCost ≤ k - 1 := hcost'
      omega

/-- **Exact combinatorial equivalence (all-gates De Morgan circuit measure):** for any coverable
set system `S` with nonempty ground set and any `1 ≤ k`, `(S, k)` admits a set cover of size at
most `k` if and only if `setCoverPartialInstance S k` lies in `PartialMCSP`. -/
theorem setCoverPartialInstance_mem_iff {S : SetSystem} (hcov : S.Coverable)
    (hne : S.ground ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    (S, k) ∈ SetCover ↔ setCoverPartialInstance S k ∈ PartialMCSP := by
  constructor
  · rw [mem_SetCover_iff]
    rintro ⟨C, hC, hcard⟩
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil S.ground hne
    obtain ⟨j₀, hj₀, -⟩ := hC u₀ hu₀
    obtain ⟨c, hcsize, hceval⟩ := exists_orCircuit_of_nonempty ⟨j₀, hj₀⟩
    rw [mem_iff_exists_circuit]
    refine ⟨c, ?_, fun y b hy => ?_⟩
    · rw [setCoverPartialInstance_threshold]
      omega
    · change c.eval interpretation y 0 = b
      let y' : BitString S.sets.length := y
      change c.eval interpretation y' 0 = b
      rw [hceval y']
      have hy' : (setCoverPartialInstance S k).partialFunction y' = some b := hy
      dsimp only [Instance.partialFunction, setCoverPartialInstance] at hy'
      rw [Equiv.symm_apply_apply] at hy'
      split_ifs at hy' with h0 h1
      · cases hy'
        subst h0
        simp
      · cases hy'
        rw [decide_eq_true_iff] at h1 ⊢
        obtain ⟨u, hu, hu_eq⟩ := h1
        obtain ⟨j, hjC, huj⟩ := hC u hu
        exact ⟨j, hjC, by rw [← hu_eq]; simp only [setCoverCharVec, decide_eq_true_eq]; exact huj⟩
  · intro h
    exact (setCoverPartialInstance_mem_binaryGate_iff hcov hne hk).mpr (mem_binaryGate_of_mem h)

/-! ### Polynomial-time reduction from Set Cover to `SuccinctMCSP` -/

/-- Canonical fixed yes-instance of `SuccinctMCSP` (arity 1, no samples, threshold 0). -/
@[expose] def succinctYesFallback : SuccinctMCSP.Instance :=
  ⟨1, ∅, 0⟩

/-- Canonical fixed no-instance of `SuccinctMCSP` (arity 1, contradictory samples at `0`). -/
@[expose] def succinctNoFallback : SuccinctMCSP.Instance :=
  ⟨1, {(fun _ => false, false), (fun _ => false, true)}, 0⟩

theorem succinctYesFallback_mem : succinctYesFallback ∈ SuccinctMCSP :=
  ⟨⟨.empty, fun _ => Wire.input (0 : Fin 1)⟩, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩

theorem succinctNoFallback_notMem : succinctNoFallback ∉ SuccinctMCSP :=
  SuccinctMCSP.notMem_of_mem_samples (x := succinctNoFallback) (y := fun _ => false)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.mem_insert_self _ _)

/-- **Total reduction from unweighted Set Cover to `SuccinctMCSP`**: maps empty-ground instances
to `succinctYesFallback`, uncoverable or zero-budget nonempty-ground instances to
`succinctNoFallback`, and coverable positive-budget instances `(S, k)` to the succinct sample-set
view of `setCoverPartialInstance S (min k S.sets.length)`. -/
@[expose] def setCoverToSuccinct (p : SetSystem × ℕ) : SuccinctMCSP.Instance :=
  if p.1.ground.isEmpty then succinctYesFallback
  else if !p.1.coverableBool || decide (p.2 = 0) then succinctNoFallback
  else (setCoverPartialInstance p.1 (min p.2 p.1.sets.length)).toSuccinct

/-- Membership equivalence for `setCoverToSuccinct`. -/
theorem setCoverToSuccinct_mem_iff (p : SetSystem × ℕ) :
    p ∈ SetCover ↔ setCoverToSuccinct p ∈ SuccinctMCSP := by
  rcases p with ⟨S, k⟩
  unfold setCoverToSuccinct
  by_cases hnil : S.ground = []
  · have hemp : S.ground.isEmpty = true := by simp [hnil]
    rw [ite_eq_left hemp]
    exact ⟨fun _ => succinctYesFallback_mem,
      fun _ => ⟨∅, fun u hu => by simp [hnil] at hu, Nat.zero_le _⟩⟩
  · have hemp : S.ground.isEmpty = false := by simpa using hnil
    rw [ite_eq_right (by simp [hemp])]
    by_cases hbad : !S.coverableBool || decide (k = 0)
    · rw [ite_eq_left hbad]
      refine ⟨fun hmem => False.elim ?_, fun h => absurd h succinctNoFallback_notMem⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad
      rcases hbad with hnc | rfl
      · have hcov : S.Coverable := (mem_SetCover_iff_optCoverSize.mp hmem).1
        rw [← SetSystem.coverableBool_eq_true_iff] at hcov
        rw [hcov] at hnc
        cases hnc
      · obtain ⟨C, hC, hcard⟩ := hmem
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil S.ground hnil
        obtain ⟨j, hj, -⟩ := hC u₀ hu₀
        have : 0 < C.card := Finset.card_pos.mpr ⟨j, hj⟩
        omega
    · rw [ite_eq_right hbad, toSuccinct_mem_iff]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false',
        decide_eq_false_iff_not] at hbad
      have hcov : S.Coverable := (SetSystem.coverableBool_eq_true_iff S).mp hbad.1
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hbad.2
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil S.ground hnil
      have ⟨C₀, hC₀⟩ := hcov
      obtain ⟨j₀, -, -⟩ := hC₀ u₀ hu₀
      have hnpos : 1 ≤ S.sets.length := Nat.pos_of_ne_zero (by have := j₀.isLt; omega)
      have hminpos : 1 ≤ min k S.sets.length := le_min hkpos hnpos
      rw [← setCoverPartialInstance_mem_iff hcov hnil hminpos,
        mem_SetCover_iff_optCoverSize, mem_SetCover_iff_optCoverSize]
      refine and_congr_right fun _ => ?_
      have hopt_le : S.optCoverSize ≤ S.sets.length := by
        obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
        exact hcard ▸ (Finset.card_le_univ C).trans_eq (Fintype.card_fin _)
      exact ⟨fun hk => le_min hk hopt_le, fun h => h.trans (min_le_left _ _)⟩

/-! #### Polynomial-time computability of `setCoverToSuccinct` -/

/-- Canonical numeric key matching the order of `SuccinctMCSP.enumSamples`. -/
private def sampleKey (p : List Bool × Bool) : ℕ :=
  2 * BitString.binaryValue p.1.reverse + p.2.toNat

/-- Linear preorder on raw sample entries induced by `sampleKey`. -/
private def sampleLe (p q : List Bool × Bool) : Prop :=
  sampleKey p ≤ sampleKey q

private instance : DecidableRel sampleLe :=
  fun p q => inferInstanceAs (Decidable (sampleKey p ≤ sampleKey q))

private instance : Std.Total sampleLe :=
  ⟨fun p q => le_total (sampleKey p) (sampleKey q)⟩

private instance : IsTrans (List Bool × Bool) sampleLe :=
  ⟨fun _ _ _ => le_trans⟩

private theorem sampleKey_ofFn {n : ℕ} (y : BitString n) (b : Bool) :
    sampleKey (List.ofFn y, b) = 2 * (BitString.equivFin n y : ℕ) + b.toNat := by
  simp only [sampleKey, BitString.binaryValue_reverse_ofFn]

private theorem sampleKey_injective_of_length_eq {n : ℕ} {p q : List Bool × Bool}
    (hp : p.1.length = n) (hq : q.1.length = n) (heq : sampleKey p = sampleKey q) : p = q := by
  have hy₁ : p.1 = List.ofFn (BitString.ofList n p.1) := (BitString.ofFn_ofList hp).symm
  have hy₂ : q.1 = List.ofFn (BitString.ofList n q.1) := (BitString.ofFn_ofList hq).symm
  rcases p with ⟨w₁, b₁⟩
  rcases q with ⟨w₂, b₂⟩
  dsimp only at hy₁ hy₂
  rw [hy₁, hy₂, sampleKey_ofFn, sampleKey_ofFn] at heq
  have hb : b₁.toNat = b₂.toNat := by
    cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at heq ⊢ <;> omega
  have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | cases hb
  have hv : (BitString.equivFin n (BitString.ofList n w₁) : ℕ) =
      (BitString.equivFin n (BitString.ofList n w₂) : ℕ) := by omega
  have hfn : BitString.ofList n w₁ = BitString.ofList n w₂ :=
    (BitString.equivFin n).injective (Fin.ext hv)
  exact Prod.ext (hy₁.trans ((congrArg List.ofFn hfn).trans hy₂.symm)) hb'

private theorem length_flatMap_pair {α : Type*} (l : List α) :
    (l.flatMap fun y => [(y, false), (y, true)]).length = l.length * 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem getElem_flatMap_pair {α : Type*} (m : ℕ) (f : Fin m → α) (j : ℕ)
    (hj : j < m * 2) :
    ((List.ofFn f).flatMap fun y => [(y, false), (y, true)])[j]'(by
      rw [length_flatMap_pair, List.length_ofFn]; exact hj) =
    (f ⟨j / 2, by omega⟩, decide (j % 2 = 1)) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatMap_cons]
    rcases j with _ | _ | j
    · simp
    · simp
    · have hj' : j < m * 2 := by omega
      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [ih (fun i => f i.succ) j hj']
      refine Prod.ext (congrArg f (Fin.ext ?_)) ?_
      · simp only [Fin.val_succ]
        omega
      · simp only [decide_eq_decide]
        omega

private theorem pairwise_sampleLe_enumSamples (n : ℕ) :
    ((SuccinctMCSP.enumSamples n).map fun p => (List.ofFn p.1, p.2)).Pairwise sampleLe := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlen : ((SuccinctMCSP.enumSamples n).map fun p => (List.ofFn p.1, p.2)).length =
      2 ^ n * 2 := by
    simp
  have hi' : i < 2 ^ n * 2 := hi.trans_eq hlen
  have hj' : j < 2 ^ n * 2 := hj.trans_eq hlen
  have hget (k : ℕ) (hk : k < 2 ^ n * 2) :
      ((SuccinctMCSP.enumSamples n).map fun p => (List.ofFn p.1, p.2))[k]'(by simpa using hk) =
        (List.ofFn ((BitString.equivFin n).symm ⟨k / 2, by omega⟩), decide (k % 2 = 1)) := by
    simp only [List.getElem_map, SuccinctMCSP.enumSamples, BitString.enum_eq_ofFn]
    rw [getElem_flatMap_pair (2 ^ n) (BitString.equivFin n).symm k hk]
  rw [hget i hi', hget j hj']
  simp only [sampleLe, sampleKey_ofFn, Equiv.apply_symm_apply]
  have hmod (t : ℕ) : 2 * (t / 2) + (decide (t % 2 = 1)).toNat = t := by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
  rw [hmod i, hmod j]
  exact hij.le

/-- Executable raw-sample list for a coverable positive-budget set system `S`. -/
private def rawSetCoverSamples (S : SetSystem) : List (List Bool × Bool) :=
  (((List.replicate S.sets.length false, false) ::
    S.ground.map fun u => (S.sets.map fun A => decide (u ∈ A), true)).eraseDupsBy
      fun a b => decide (a = b)).insertionSort sampleLe

private theorem ofFn_setCoverCharVec (S : SetSystem) (u : ℕ) :
    List.ofFn (setCoverCharVec S u) = S.sets.map fun A => decide (u ∈ A) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp [setCoverCharVec]

private theorem rawSamples_setCoverPartialInstance_toSuccinct {S : SetSystem} (hcov : S.Coverable)
    (k : ℕ) :
    SuccinctMCSP.rawSamples (setCoverPartialInstance S k).toSuccinct =
      rawSetCoverSamples S := by
  classical
  set x := setCoverPartialInstance S k
  set L₁ := SuccinctMCSP.rawSamples x.toSuccinct
  set L₂ := rawSetCoverSamples S
  have hlen₁ : ∀ p ∈ L₁, p.1.length = S.sets.length := by
    intro p hp
    obtain ⟨y, -, hy⟩ := SuccinctMCSP.mem_rawSamples_iff.mp hp
    rw [← hy, List.length_ofFn]
    rfl
  have hmem_iff : ∀ p : List Bool × Bool, p ∈ L₁ ↔ p ∈ L₂ := by
    intro ⟨w, b⟩
    have hL2 : (w, b) ∈ L₂ ↔ (w = List.replicate S.sets.length false ∧ b = false) ∨
        ∃ u ∈ S.ground, (S.sets.map fun A => decide (u ∈ A)) = w ∧ b = true := by
      simp only [L₂, rawSetCoverSamples, List.mem_insertionSort, List.mem_eraseDupsBy_eq,
        List.mem_cons, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨u, hu, rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨u, hu, rfl, rfl⟩
    rw [hL2, SuccinctMCSP.mem_rawSamples_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ((y : BitString x.arity), b) ∈
          x.definedFinset.image (fun z => (z, x.completion z)) := hy
      obtain ⟨y', hy'def, heq⟩ := Finset.mem_image.mp hy'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      let z : BitString S.sets.length := y'
      have hzdef : (setCoverPartialInstance S k).partialFunction z |>.isSome := by
        simpa only [Instance.definedFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
          hy'def
      dsimp only [Instance.partialFunction, setCoverPartialInstance] at hzdef
      rw [Equiv.symm_apply_apply] at hzdef
      have hcomp : x.completion y' =
          ((setCoverPartialInstance S k).partialFunction z).getD false := rfl
      rw [hcomp]
      dsimp only [Instance.partialFunction, setCoverPartialInstance]
      rw [Equiv.symm_apply_apply]
      split_ifs at hzdef with h0 h1
      · left
        refine ⟨?_, by simp [h0]⟩
        change List.ofFn (z : BitString S.sets.length) = List.replicate S.sets.length false
        rw [h0]
        exact List.ext_getElem (by simp) (by simp)
      · right
        rw [decide_eq_true_iff] at h1
        obtain ⟨u, hu, hu_eq⟩ := h1
        have hy'eq : List.ofFn y' = S.sets.map (fun A => decide (u ∈ A)) := by
          have : z = setCoverCharVec S u := hu_eq.symm
          exact (congrArg List.ofFn this).trans (ofFn_setCoverCharVec S u)
        refine ⟨u, hu, hy'eq.symm, by simp [h0,
          show ∃ v ∈ S.ground, setCoverCharVec S v = z from ⟨u, hu, hu_eq⟩]⟩
      · simp at hzdef
    · rintro (⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
      · let z0 : BitString x.arity := fun _ => false
        have hofFn0 : List.ofFn z0 = List.replicate S.sets.length false := by
          change List.ofFn (fun _ : Fin S.sets.length => false) = List.replicate S.sets.length false
          exact List.ext_getElem (by simp) (by simp)
        refine ⟨z0, ?_, hofFn0⟩
        change (z0, false) ∈ x.definedFinset.image (fun z => (z, x.completion z))
        rw [Finset.mem_image]
        refine ⟨z0, ?_, Prod.ext rfl ?_⟩
        · rw [Instance.definedFinset, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hz : x.partialFunction z0 = some false :=
            setCoverPartialInstance_partialFunction_zero S k
          rw [hz]
          rfl
        · dsimp only [Instance.completion]
          have hz : x.partialFunction z0 = some false :=
            setCoverPartialInstance_partialFunction_zero S k
          rw [hz]
          rfl
      · let zu : BitString x.arity := setCoverCharVec S u
        refine ⟨zu, ?_, ofFn_setCoverCharVec S u⟩
        change (zu, true) ∈ x.definedFinset.image (fun z => (z, x.completion z))
        rw [Finset.mem_image]
        refine ⟨zu, ?_, Prod.ext rfl ?_⟩
        · rw [Instance.definedFinset, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hz : x.partialFunction zu = some true :=
            setCoverPartialInstance_partialFunction_charVec hcov k hu
          rw [hz]
          rfl
        · dsimp only [Instance.completion]
          have hz : x.partialFunction zu = some true :=
            setCoverPartialInstance_partialFunction_charVec hcov k hu
          rw [hz]
          rfl
  have hnd₁ : L₁.Nodup := by
    refine (SuccinctMCSP.nodup_enumSamples S.sets.length).filter _ |>.map_on ?_
    intro p _ q _ h
    exact Prod.ext (List.ofFn_injective (congrArg (Prod.fst : List Bool × Bool → List Bool) h))
      (congrArg (Prod.snd : List Bool × Bool → Bool) h)
  have hnd₂ : L₂.Nodup :=
    (List.perm_insertionSort sampleLe _).nodup_iff.mpr (List.nodup_eraseDupsBy_eq _)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem_iff
  have hlen₂ : ∀ p ∈ L₂, p.1.length = S.sets.length := fun p hp => hlen₁ p (hperm.mem_iff.mpr hp)
  have hp₁ : L₁.Pairwise sampleLe :=
    (pairwise_sampleLe_enumSamples S.sets.length).sublist (List.filter_sublist.map _)
  have hp₂ : L₂.Pairwise sampleLe := List.pairwise_insertionSort sampleLe _
  exact hperm.eq_of_pairwise (fun p q hp hq hpq hqp =>
    sampleKey_injective_of_length_eq (hlen₁ p hp) (hlen₂ q hq) (le_antisymm hpq hqp)) hp₁ hp₂

/-- Executable raw tuple matching `SuccinctMCSP.toRaw (setCoverToSuccinct p)`. -/
private def setCoverToSuccinctRaw (p : SetSystem × ℕ) :
    (ℕ × List (List Bool × Bool)) × ℕ :=
  if p.1.ground.isEmpty then ((1, []), 0)
  else if !p.1.coverableBool || decide (p.2 = 0) then ((1, [([false], false), ([false], true)]), 0)
  else ((p.1.sets.length, rawSetCoverSamples p.1), min p.2 p.1.sets.length - 1)

private theorem toRaw_setCoverToSuccinct (p : SetSystem × ℕ) :
    SuccinctMCSP.toRaw (setCoverToSuccinct p) = setCoverToSuccinctRaw p := by
  rcases p with ⟨S, k⟩
  unfold setCoverToSuccinct setCoverToSuccinctRaw
  split_ifs with h1 h2
  · simp [SuccinctMCSP.toRaw_apply, succinctYesFallback, SuccinctMCSP.rawSamples]
  · simp only [SuccinctMCSP.toRaw_apply, succinctNoFallback, Prod.mk.injEq, and_true, true_and]
    decide
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_false_iff_not] at h2
    have hcov : S.Coverable := (SetSystem.coverableBool_eq_true_iff S).mp h2.1
    rw [SuccinctMCSP.toRaw_apply, rawSamples_setCoverPartialInstance_toSuccinct hcov]
    rfl

section SetCoverPolyTime

attribute [local irreducible] ComputableInPolyTime

private theorem computableInPolyTime_sampleKey :
    ComputableInPolyTime sampleKey (encPair encBits encBool) encNat := by
  unfold sampleKey
  have hval : ComputableInPolyTime (fun p : List Bool × Bool => BitString.binaryValue p.1.reverse)
      (encPair encBits encBool) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.fst encBits encBool))
  have hb : ComputableInPolyTime (fun p : List Bool × Bool => p.2.toNat)
      (encPair encBits encBool) encNat :=
    (ComputableInPolyTime.of_finite Bool.toNat).comp (ComputableInPolyTime.snd encBits encBool)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hval) hb

private theorem computableInPolyTime_rawSetCoverSamples :
    ComputableInPolyTime rawSetCoverSamples encSetSystem
      (encList (encPair encBits encBool)) := by
  let encSample := encPair encBits encBool
  have hsets : ComputableInPolyTime SetSystem.sets encSetSystem encNatSetList :=
    computableInPolyTime_setSystemSets
  have hground : ComputableInPolyTime SetSystem.ground encSetSystem (encList encNat) :=
    computableInPolyTime_setSystemGround
  have hn : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hsets
  have hzero :
      ComputableInPolyTime (fun S : SetSystem => (List.replicate S.sets.length false, false))
        encSetSystem encSample :=
    ((ComputableInPolyTime.bitsReplicate false).comp hn).prod (ComputableInPolyTime.const false)
  have hrow : ComputableInPolyTime
      (fun q : SetSystem × ℕ => (q.1.sets.map fun A => decide (q.2 ∈ A), true))
      (encPair encSetSystem encNat) encSample := by
    have hbits : ComputableInPolyTime
        (fun q : SetSystem × ℕ => q.1.sets.map fun A => decide (q.2 ∈ A))
        (encPair encSetSystem encNat) encBits :=
      ComputableInPolyTime.mapToBitsWithInput
        (hsets.comp (ComputableInPolyTime.fst encSetSystem encNat))
        (ComputableInPolyTime.decide_mem
          (ComputableInPolyTime.snd (encPair encSetSystem encNat) (encList encNat))
          ((ComputableInPolyTime.snd encSetSystem encNat).comp
            (ComputableInPolyTime.fst (encPair encSetSystem encNat) (encList encNat))))
    exact hbits.prod (ComputableInPolyTime.const true)
  have hbase : ComputableInPolyTime
      (fun S : SetSystem => (List.replicate S.sets.length false, false) ::
        S.ground.map fun u => (S.sets.map fun A => decide (u ∈ A), true))
      encSetSystem (encList encSample) :=
    (ComputableInPolyTime.cons encSample).comp
      (hzero.prod (ComputableInPolyTime.mapWithInput hground hrow))
  have hdedup : ComputableInPolyTime
      (fun S : SetSystem => ((List.replicate S.sets.length false, false) ::
        S.ground.map fun u => (S.sets.map fun A => decide (u ∈ A), true)).eraseDupsBy
          fun a b => decide (a = b))
      encSetSystem (encList encSample) :=
    ComputableInPolyTime.eraseDupsByWithInput hbase
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encSetSystem encSample).comp
          (ComputableInPolyTime.fst (encPair encSetSystem encSample) encSample))
        (ComputableInPolyTime.snd (encPair encSetSystem encSample) encSample))
  have hrel : ComputableInPolyTime
      (fun q : (SetSystem × (List Bool × Bool)) × (List Bool × Bool) =>
        decide (sampleLe q.1.2 q.2))
      (encCapturedComparison encSetSystem encSample) encBool :=
    ComputableInPolyTime.binary_le'
      (computableInPolyTime_sampleKey.comp
        ((ComputableInPolyTime.snd encSetSystem encSample).comp
          (ComputableInPolyTime.fst (encPair encSetSystem encSample) encSample)))
      (computableInPolyTime_sampleKey.comp
        (ComputableInPolyTime.snd (encPair encSetSystem encSample) encSample))
  unfold rawSetCoverSamples
  exact ComputableInPolyTime.insertionSortWithInput hdedup hrel

/-- The Set Cover to `SuccinctMCSP` reduction is computable in polynomial time under the unary
threshold encoding `SuccinctMCSP.enc`. -/
theorem computableInPolyTime_setCoverToSuccinct :
    ComputableInPolyTime setCoverToSuccinct encSetCover SuccinctMCSP.enc := by
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have hk : ComputableInPolyTime (fun p : SetSystem × ℕ => p.2) encSetCover encNat :=
    ComputableInPolyTime.snd encSetSystem encNat
  have hn : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length) encSetCover encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp
      (computableInPolyTime_setSystemSets.comp hS)
  have hmin : ComputableInPolyTime (fun p : SetSystem × ℕ => min p.2 p.1.sets.length)
      encSetCover encUnary :=
    (ComputableInPolyTime.binary_min_unary' hn hk).of_enc_eq fun p =>
      congrArg encUnary (min_comm _ _)
  have hthresh : ComputableInPolyTime (fun p : SetSystem × ℕ => min p.2 p.1.sets.length - 1)
      encSetCover encUnary :=
    ComputableInPolyTime.unary_sub' hmin (ComputableInPolyTime.const 1)
  have hemp : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground.isEmpty)
      encSetCover encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp
      (computableInPolyTime_setSystemGround.comp hS)
  have hbad : ComputableInPolyTime (fun p : SetSystem × ℕ => !p.1.coverableBool || decide (p.2 = 0))
      encSetCover encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (SetSystem.computableInPolyTime_coverableBool.comp hS))
      (ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const 0))
  have hraw : ComputableInPolyTime setCoverToSuccinctRaw encSetCover
      (encPair SuccinctMCSP.encArityAndSamples encUnary) := by
    unfold setCoverToSuccinctRaw
    exact ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const ((1, []), 0))
      (ComputableInPolyTime.ite' hbad
        (ComputableInPolyTime.const ((1, [([false], false), ([false], true)]), 0))
        ((hn.prod (computableInPolyTime_rawSetCoverSamples.comp hS)).prod hthresh))
  exact hraw.of_enc_eq fun p => by
    rw [SuccinctMCSP.enc_apply, toRaw_setCoverToSuccinct]

/-- The Set Cover to `SuccinctMCSP` reduction is computable in polynomial time under the binary
threshold encoding `SuccinctMCSP.encBinary`. -/
theorem computableInPolyTime_setCoverToSuccinct_encBinary :
    ComputableInPolyTime setCoverToSuccinct encSetCover SuccinctMCSP.encBinary :=
  SuccinctMCSP.computableInPolyTime_id_enc_encBinary.comp computableInPolyTime_setCoverToSuccinct

end SetCoverPolyTime

/-- Unweighted Set Cover reduces in polynomial time to `SuccinctMCSP` (unary threshold). -/
theorem polyTimeReducible_SetCover_SuccinctMCSP :
    PolyTimeReducible encSetCover SuccinctMCSP.enc SetCover SuccinctMCSP :=
  ⟨setCoverToSuccinct, computableInPolyTime_setCoverToSuccinct, setCoverToSuccinct_mem_iff⟩

/-- Unweighted Set Cover reduces in polynomial time to `SuccinctMCSP` (binary threshold). -/
theorem polyTimeReducible_SetCover_SuccinctMCSP_encBinary :
    PolyTimeReducible encSetCover SuccinctMCSP.encBinary SetCover SuccinctMCSP :=
  ⟨setCoverToSuccinct, computableInPolyTime_setCoverToSuccinct_encBinary,
    setCoverToSuccinct_mem_iff⟩

/-! ### Partial truth-table DNF minimization (`PartialDNFMCSP`) and `NP` membership -/

/-- **Partial DNF Minimization (`PartialDNFMCSP`)**: the partial truth-table instances
`x : PartialMCSP.Instance` that agree with some disjunctive normal form formula on `x.arity`
variables having at most `x.threshold` terms. -/
@[expose] def PartialDNFMCSP : Set Instance :=
  {x | ∃ φ : DNF (Fin x.arity), φ.length ≤ x.threshold ∧ x.AgreesWith fun y => φ.eval y}

theorem mem_PartialDNFMCSP_iff {x : Instance} :
    x ∈ PartialDNFMCSP ↔
      ∃ φ : DNF (Fin x.arity), φ.length ≤ x.threshold ∧ x.AgreesWith fun y => φ.eval y :=
  Iff.rfl

/-- Raising the term threshold preserves membership in `PartialDNFMCSP`. -/
theorem PartialDNFMCSP_mem_of_le {n s t : ℕ} {T : Fin (2 ^ n) → Option Bool}
    (h : (⟨n, T, s⟩ : Instance) ∈ PartialDNFMCSP) (hst : s ≤ t) :
    (⟨n, T, t⟩ : Instance) ∈ PartialDNFMCSP := by
  obtain ⟨φ, hlen, hagree⟩ := h
  exact ⟨φ, hlen.trans hst, hagree⟩

/-- Relaxing specified entries of a partial truth table preserves membership in
`PartialDNFMCSP`. -/
theorem PartialDNFMCSP_mem_of_refines {n s : ℕ} {T₁ T₂ : Fin (2 ^ n) → Option Bool}
    (href : PartialTable.Refines T₁ T₂) (h : (⟨n, T₂, s⟩ : Instance) ∈ PartialDNFMCSP) :
    (⟨n, T₁, s⟩ : Instance) ∈ PartialDNFMCSP := by
  obtain ⟨φ, hlen, hagree⟩ := h
  refine ⟨φ, hlen, Instance.agreesWith_iff_table.mpr fun i b hi => ?_⟩
  exact Instance.agreesWith_iff_table.mp hagree i b (href i b hi)

/-- Evaluate slot `t` of a fixed-width DNF certificate `w` on `n` variables at bit list `y`.
Slot `t` occupies bits `[t * (2 * n + 1), (t + 1) * (2 * n + 1))`: bit `0` is the active flag,
and for each variable `i < n`, bits `1 + 2 * i` and `1 + 2 * i + 1` give presence and polarity. -/
@[expose] def evalDNFSlot (w : List Bool) (n t : ℕ) (y : List Bool) : Bool :=
  let base := t * (2 * n + 1)
  w.getD base false &&
    (List.range n).all fun i =>
      !w.getD (base + 1 + 2 * i) false ||
        (y.getD i false == w.getD (base + 1 + 2 * i + 1) false)

/-- Evaluate the first `S` term slots of a fixed-width DNF certificate `w` on `n` variables. -/
@[expose] def evalDNFCert (w : List Bool) (n S : ℕ) (y : List Bool) : Bool :=
  (List.range S).any fun t => evalDNFSlot w n t y

/-- Raw table verifier for `PartialDNFMCSP`, capping the term budget at `min T.length s`. -/
@[expose] def dnfTableVerifier : (List (Option Bool) × ℕ) × List Bool → Bool
  | ((T, s), w) =>
    let n := Nat.log 2 T.length
    let S := min T.length s
    (BitString.enumList n).all fun y =>
      (tableEntry T y).getD (evalDNFCert w n S y) == evalDNFCert w n S y

/-- The `NP` verifier for `PartialDNFMCSP`. -/
@[expose] def dnfVerifier (p : Instance × List Bool) : Bool :=
  dnfTableVerifier ((List.ofFn p.1.table, p.1.threshold), p.2)

/-- Polynomial bounding the certificate length for `PartialDNFMCSP`. -/
@[expose] noncomputable def dnfCertPolynomial : Polynomial ℕ :=
  3 * (Polynomial.X + 1) ^ 2

private def decodeDNFSlot (w : List Bool) (n t : ℕ) : Term (Fin n) :=
  ((List.finRange n).filter fun i => w.getD (t * (2 * n + 1) + 1 + 2 * i.val) false).map
    fun i => (i, w.getD (t * (2 * n + 1) + 1 + 2 * i.val + 1) false)

private def decodeDNFCert (w : List Bool) (n S : ℕ) : DNF (Fin n) :=
  ((List.range S).filter fun t => w.getD (t * (2 * n + 1)) false).map
    fun t => decodeDNFSlot w n t

private theorem length_decodeDNFCert_le (w : List Bool) (n S : ℕ) :
    (decodeDNFCert w n S).length ≤ S := by
  unfold decodeDNFCert
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq (List.length_range)

private theorem getD_ofFn_lt {α : Type*} {n : ℕ} (f : Fin n → α) {i : ℕ} (hi : i < n) (d : α) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

private theorem eval_decodeDNFSlot (w : List Bool) (n t : ℕ) (y : BitString n) :
    (decodeDNFSlot w n t).eval y =
      (List.range n).all fun i =>
        !w.getD (t * (2 * n + 1) + 1 + 2 * i) false ||
          ((List.ofFn y).getD i false == w.getD (t * (2 * n + 1) + 1 + 2 * i + 1) false) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff]
  simp only [decodeDNFSlot, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h i hi
    by_cases hpres : w.getD (t * (2 * n + 1) + 1 + 2 * i) false = true
    · right
      rw [getD_ofFn_lt _ hi]
      exact h _ ⟨⟨i, hi⟩, hpres, rfl⟩
    · left
      exact Bool.eq_false_iff.mpr hpres
  · rintro h l ⟨i, hpres, rfl⟩
    have hi := h i.val i.isLt
    rcases hi with hfalse | heq
    · rw [hpres] at hfalse
      cases hfalse
    · rwa [getD_ofFn_lt _ i.isLt] at heq

private theorem eval_decodeDNFCert (w : List Bool) (n S : ℕ) (y : BitString n) :
    (decodeDNFCert w n S).eval y = evalDNFCert w n S (List.ofFn y) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
  simp only [decodeDNFCert, evalDNFCert, evalDNFSlot, List.mem_map, List.mem_filter,
    List.mem_range, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨t, ⟨ht, hact⟩, rfl⟩, heval⟩
    exact ⟨t, ht, hact, by rwa [← eval_decodeDNFSlot]⟩
  · rintro ⟨t, ht, hact, heval⟩
    exact ⟨decodeDNFSlot w n t, ⟨t, ⟨ht, hact⟩, rfl⟩, by rwa [eval_decodeDNFSlot]⟩

/-- **Soundness of `dnfVerifier`**: any accepted certificate witnesses membership in
`PartialDNFMCSP`. -/
theorem mem_PartialDNFMCSP_of_dnfVerifier {x : Instance} {w : List Bool}
    (hw : dnfVerifier (x, w) = true) : x ∈ PartialDNFMCSP := by
  simp only [dnfVerifier, dnfTableVerifier, List.length_ofFn, Nat.log_pow Nat.one_lt_two,
    List.all_eq_true] at hw
  refine ⟨decodeDNFCert w x.arity (min (2 ^ x.arity) x.threshold),
    (length_decodeDNFCert_le w x.arity _).trans (min_le_right _ _), fun y b hy => ?_⟩
  have hmem : List.ofFn y ∈ BitString.enumList x.arity :=
    BitString.mem_enumList.mpr List.length_ofFn
  have hcheck := hw (List.ofFn y) hmem
  rw [tableEntry_ofFn x y, hy, Option.getD_beq_self_eq_true_iff] at hcheck
  dsimp only
  rw [eval_decodeDNFCert]
  exact hcheck b rfl

private def encodeTermSlot {n : ℕ} (c : Term (Fin n)) : List Bool :=
  if decide (∃ i : Fin n, (i, true) ∈ c ∧ (i, false) ∈ c) then
    List.replicate (2 * n + 1) false
  else
    true :: ((List.finRange n).flatMap fun i =>
      [decide ((i, true) ∈ c ∨ (i, false) ∈ c), decide ((i, true) ∈ c)])

private theorem length_encodeTermSlot {n : ℕ} (c : Term (Fin n)) :
    (encodeTermSlot c).length = 2 * n + 1 := by
  unfold encodeTermSlot
  split_ifs
  · simp
  · simp [List.length_flatMap, Nat.mul_comm]

private theorem evalDNFSlot_append {w extra : List Bool} {n t : ℕ} {y : List Bool}
    (hlen : (t + 1) * (2 * n + 1) ≤ w.length) :
    evalDNFSlot (w ++ extra) n t y = evalDNFSlot w n t y := by
  have hget {idx : ℕ} (hidx : idx < w.length) :
      (w ++ extra).getD idx false = w.getD idx false := by
    rw [List.getD_eq_getElem _ _ (hidx.trans_le (List.length_append ▸ Nat.le_add_right _ _)),
      List.getD_eq_getElem _ _ hidx, List.getElem_append_left hidx]
  dsimp only [evalDNFSlot]
  have h0 : t * (2 * n + 1) < w.length := by nlinarith
  rw [hget h0]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun i hi => ?_
  have hi' : i < n := List.mem_range.mp hi
  have h1 : t * (2 * n + 1) + 1 + 2 * i < w.length := by nlinarith
  have h2 : t * (2 * n + 1) + 1 + 2 * i + 1 < w.length := by nlinarith
  rw [hget h1, hget h2]

private theorem getD_flatMap_eq_length {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) (t r : ℕ) (ht : t < l.length) (hr : r < k) (d : β) :
    (l.flatMap f).getD (t * k + r) d = (f l[t]).getD r d := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    rw [List.flatMap_cons]
    have hfa : (f a).length = k := hf a List.mem_cons_self
    cases t with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have hr' : r < (f a).length := hfa.symm ▸ hr
      rw [List.getD_eq_getElem _ _ (hr'.trans_le (List.length_append ▸ Nat.le_add_right _ _)),
        List.getD_eq_getElem _ _ hr', List.getElem_append_left hr']
    | succ t =>
      have ht' : t < l.length := Nat.lt_of_succ_lt_succ ht
      have hge : (f a).length ≤ (t + 1) * k + r := by rw [hfa]; nlinarith
      have hsub : (t + 1) * k + r - (f a).length = t * k + r := by
        rw [hfa, Nat.add_mul, Nat.one_mul]
        omega
      have hlen_tail : (l.flatMap f).length = l.length * k := by
        rw [List.length_flatMap]
        have hmap : l.map (fun b => (f b).length) = List.replicate l.length k :=
          List.ext_getElem (by simp) fun i hi₁ _ => by
            have hi' : i < l.length := by simpa using hi₁
            simp only [List.getElem_map, List.getElem_replicate]
            exact hf l[i] (List.mem_cons_of_mem a (List.getElem_mem hi'))
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have hlt_all : (t + 1) * k + r < (f a ++ l.flatMap f).length := by
        rw [List.length_append, hfa, hlen_tail]
        nlinarith
      rw [List.getD_eq_getElem _ _ hlt_all, List.getElem_append_right hge]
      have hlt_tail : t * k + r < (l.flatMap f).length := by rw [hlen_tail]; nlinarith
      have hrew := ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) t ht'
      rw [List.getD_eq_getElem _ _ hlt_tail] at hrew
      simpa only [hsub, List.getElem_cons_succ] using hrew

private theorem evalDNFSlot_encodeTermSlot {n : ℕ} (slots : List (Term (Fin n))) (t : ℕ)
    (ht : t < slots.length) (y : BitString n) :
    evalDNFSlot (slots.flatMap encodeTermSlot) n t (List.ofFn y) = slots[t].eval y := by
  have hlen : ∀ c ∈ slots, (encodeTermSlot c).length = 2 * n + 1 :=
    fun c _ => length_encodeTermSlot c
  have hslot (r : ℕ) (hr : r < 2 * n + 1) :
      (slots.flatMap encodeTermSlot).getD (t * (2 * n + 1) + r) false =
        (encodeTermSlot slots[t]).getD r false :=
    getD_flatMap_eq_length slots encodeTermSlot (2 * n + 1) hlen t r ht hr false
  set c := slots[t]
  dsimp only [evalDNFSlot]
  have h0 := hslot 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0]
  by_cases hcontra : ∃ i : Fin n, (i, true) ∈ c ∧ (i, false) ∈ c
  · have henc : encodeTermSlot c = List.replicate (2 * n + 1) false := by
      simp [encodeTermSlot, hcontra]
    obtain ⟨i, hT, hF⟩ := hcontra
    have hfalse : c.eval y = false := by
      rw [Bool.eq_false_iff]
      intro hev
      have h1 := (Term.eval_eq_true_iff y c).mp hev (i, true) hT
      have h2 := (Term.eval_eq_true_iff y c).mp hev (i, false) hF
      rw [h1] at h2
      cases h2
    rw [henc]
    simp [hfalse]
  · have henc : encodeTermSlot c =
        true :: (List.finRange n).flatMap fun i =>
          [decide ((i, true) ∈ c ∨ (i, false) ∈ c), decide ((i, true) ∈ c)] := by
      simp [encodeTermSlot, hcontra]
    push Not at hcontra
    rw [henc, List.getD_cons_zero, Bool.true_and, Bool.eq_iff_iff, List.all_eq_true,
      Term.eval_eq_true_iff]
    have hpair (i : ℕ) (hi : i < n) :
        ((List.finRange n).flatMap fun j =>
          [decide ((j, true) ∈ c ∨ (j, false) ∈ c), decide ((j, true) ∈ c)]).getD (2 * i) false =
            decide ((⟨i, hi⟩, true) ∈ c ∨ (⟨i, hi⟩, false) ∈ c) ∧
        ((List.finRange n).flatMap fun j =>
          [decide ((j, true) ∈ c ∨ (j, false) ∈ c), decide ((j, true) ∈ c)]).getD
            (2 * i + 1) false =
          decide ((⟨i, hi⟩, true) ∈ c) := by
      have hf : ∀ j ∈ List.finRange n,
          ([decide ((j, true) ∈ c ∨ (j, false) ∈ c), decide ((j, true) ∈ c)] : List Bool).length =
            2 := fun _ _ => rfl
      have h1 := getD_flatMap_eq_length (List.finRange n)
        (fun j => [decide ((j, true) ∈ c ∨ (j, false) ∈ c), decide ((j, true) ∈ c)]) 2 hf
        i 0 (by simp [hi]) (by omega) false
      have h2 := getD_flatMap_eq_length (List.finRange n)
        (fun j => [decide ((j, true) ∈ c ∨ (j, false) ∈ c), decide ((j, true) ∈ c)]) 2 hf
        i 1 (by simp [hi]) (by omega) false
      simp only [Nat.mul_comm i 2, Nat.add_zero, List.getElem_finRange] at h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    constructor
    · intro hall l hl
      have hmem := hall l.1.val (List.mem_range.mpr l.1.isLt)
      have h1 := hslot (1 + 2 * l.1.val) (by omega)
      have h2 := hslot (1 + 2 * l.1.val + 1) (by omega)
      rw [show t * (2 * n + 1) + 1 + 2 * l.1.val = t * (2 * n + 1) + (1 + 2 * l.1.val) by omega,
        h1, show t * (2 * n + 1) + (1 + 2 * l.1.val) + 1 =
          t * (2 * n + 1) + (1 + 2 * l.1.val + 1) by omega, h2, henc] at hmem
      rw [show 1 + 2 * l.1.val = (2 * l.1.val).succ by omega, List.getD_cons_succ,
        show (2 * l.1.val).succ + 1 = (2 * l.1.val + 1).succ by omega, List.getD_cons_succ,
        (hpair l.1.val l.1.isLt).1, (hpair l.1.val l.1.isLt).2,
        getD_ofFn_lt _ l.1.isLt] at hmem
      rcases l with ⟨i, b⟩
      cases b
      · have hnotT : (i, true) ∉ c := fun hT => hcontra i hT hl
        simp only [Fin.eta, hl, or_true, decide_true, Bool.not_true, hnotT, decide_false,
          Bool.false_or, beq_iff_eq] at hmem
        exact hmem
      · simp only [Fin.eta, hl, true_or, decide_true, Bool.not_true, Bool.false_or,
          beq_iff_eq] at hmem
        exact hmem
    · intro hall i hi
      have hi' : i < n := List.mem_range.mp hi
      have h1 := hslot (1 + 2 * i) (by omega)
      have h2 := hslot (1 + 2 * i + 1) (by omega)
      rw [show t * (2 * n + 1) + 1 + 2 * i = t * (2 * n + 1) + (1 + 2 * i) by omega, h1,
        show t * (2 * n + 1) + (1 + 2 * i) + 1 = t * (2 * n + 1) + (1 + 2 * i + 1) by omega,
        h2, henc, show 1 + 2 * i = (2 * i).succ by omega, List.getD_cons_succ,
        show (2 * i).succ + 1 = (2 * i + 1).succ by omega, List.getD_cons_succ,
        (hpair i hi').1, (hpair i hi').2, getD_ofFn_lt _ hi']
      by_cases hT : (⟨i, hi'⟩, true) ∈ c
      · simp [hT, hall (⟨i, hi'⟩, true) hT]
      · by_cases hF : (⟨i, hi'⟩, false) ∈ c
        · simp [hT, hF, hall (⟨i, hi'⟩, false) hF]
        · simp [hT, hF]

/-- Canonical full minterm for an input `z : BitString n`. -/
private def mintermOf {n : ℕ} (z : BitString n) : Term (Fin n) :=
  (List.finRange n).map fun i => (i, z i)

private theorem eval_mintermOf {n : ℕ} (z y : BitString n) :
    (mintermOf z).eval y = decide (y = z) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, decide_eq_true_iff]
  simp only [mintermOf, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- **Completeness of `dnfVerifier`**: every instance `x ∈ PartialDNFMCSP` has a certificate of
length `min (2 ^ x.arity) x.threshold * (2 * x.arity + 1)` accepted whatever trailing bits follow
it. -/
theorem exists_dnfVerifier_append {x : Instance} (hx : x ∈ PartialDNFMCSP) :
    ∃ u : List Bool,
      u.length = min (2 ^ x.arity) x.threshold * (2 * x.arity + 1) ∧
      ∀ extra, dnfVerifier (x, u ++ extra) = true := by
  obtain ⟨φ, hlen, hagree⟩ := hx
  set S := min (2 ^ x.arity) x.threshold
  have hbuild : ∃ ψ : DNF (Fin x.arity), ψ.length ≤ S ∧ x.AgreesWith fun y => ψ.eval y := by
    by_cases hlt : x.threshold ≤ 2 ^ x.arity
    · exact ⟨φ, by simp [S, Nat.min_eq_right hlt, hlen], hagree⟩
    · have hS : S = 2 ^ x.arity := Nat.min_eq_left (by omega)
      let ψ : DNF (Fin x.arity) :=
        ((List.finRange (2 ^ x.arity)).filter fun idx => x.table idx == some true).map
          fun idx => mintermOf ((BitString.equivFin x.arity).symm idx)
      refine ⟨ψ, ?_, fun y b hy => ?_⟩
      · rw [hS]
        exact (List.length_map _).trans_le ((List.length_filter_le _ _).trans_eq (by simp))
      · rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
        simp only [ψ, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        constructor
        · rintro ⟨_, ⟨idx, hidx, rfl⟩, hev⟩
          rw [eval_mintermOf, decide_eq_true_iff] at hev
          subst hev
          rw [Instance.partialFunction, Equiv.apply_symm_apply, hidx] at hy
          exact (Option.some.inj hy).symm
        · intro hb
          subst hb
          refine ⟨mintermOf y, ⟨BitString.equivFin x.arity y, hy, by simp⟩,
            by simp [eval_mintermOf]⟩
  obtain ⟨ψ, hψlen, hψagree⟩ := hbuild
  let pad : List Bool := List.replicate ((S - ψ.length) * (2 * x.arity + 1)) false
  let u : List Bool := ψ.flatMap encodeTermSlot ++ pad
  have hflat_len : (ψ.flatMap encodeTermSlot).length = ψ.length * (2 * x.arity + 1) := by
    rw [List.length_flatMap]
    have hmap : ψ.map (fun c => (encodeTermSlot c).length) =
        List.replicate ψ.length (2 * x.arity + 1) :=
      List.ext_getElem (by simp) fun i _ _ => by simp [length_encodeTermSlot]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hu_len : u.length = S * (2 * x.arity + 1) := by
    simp only [u, pad, List.length_append, hflat_len, List.length_replicate]
    rw [← Nat.add_mul, Nat.add_sub_of_le hψlen]
  refine ⟨u, hu_len, fun extra => ?_⟩
  simp only [dnfVerifier, dnfTableVerifier, List.length_ofFn, Nat.log_pow Nat.one_lt_two,
    List.all_eq_true]
  intro y hy
  have hy_len : y.length = x.arity := BitString.mem_enumList.mp hy
  let y' : BitString x.arity := BitString.ofList x.arity y
  have hy'_eq : List.ofFn y' = y := BitString.ofFn_ofList hy_len
  rw [← hy'_eq, tableEntry_ofFn x y', Option.getD_beq_self_eq_true_iff]
  intro b hb
  have heval : evalDNFCert (u ++ extra) x.arity S (List.ofFn y') = ψ.eval y' := by
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
    simp only [evalDNFCert, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨t, ht, hslot⟩
      have hpre : evalDNFSlot u x.arity t (List.ofFn y') = true := by
        rwa [evalDNFSlot_append (hu_len ▸ Nat.mul_le_mul_right _ ht)] at hslot
      by_cases htψ : t < ψ.length
      · have hslot_eq : evalDNFSlot u x.arity t (List.ofFn y') =
            evalDNFSlot (ψ.flatMap encodeTermSlot) x.arity t (List.ofFn y') :=
          evalDNFSlot_append (hflat_len ▸ Nat.mul_le_mul_right _ htψ)
        rw [hslot_eq, evalDNFSlot_encodeTermSlot ψ t htψ y'] at hpre
        exact ⟨ψ[t], List.getElem_mem htψ, hpre⟩
      · exfalso
        have hge : (ψ.flatMap encodeTermSlot).length ≤ t * (2 * x.arity + 1) := by
          rw [hflat_len]; exact Nat.mul_le_mul_right _ (Nat.le_of_not_lt htψ)
        have hlt : t * (2 * x.arity + 1) < u.length := by
          rw [hu_len]; nlinarith
        have hget0 : u.getD (t * (2 * x.arity + 1)) false = false := by
          rw [List.getD_eq_getElem _ _ hlt]
          simp only [u, List.getElem_append_right hge, pad, List.getElem_replicate]
        simp only [evalDNFSlot, hget0, Bool.false_and] at hpre
        cases hpre
    · rintro ⟨c, hc, hcev⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨t, ht.trans_le hψlen, ?_⟩
      rw [evalDNFSlot_append (hu_len ▸ Nat.mul_le_mul_right _ (ht.trans_le hψlen)),
        evalDNFSlot_append (hflat_len ▸ Nat.mul_le_mul_right _ ht),
        evalDNFSlot_encodeTermSlot ψ t ht y']
      exact hcev
  rw [heval]
  exact hψagree y' b hb

private theorem dnfCertLength_le (encT : ℕ ↪ List Bool) (x : Instance) :
    min (2 ^ x.arity) x.threshold * (2 * x.arity + 1) ≤
      dnfCertPolynomial.eval (encPair encTable encT (toRaw x)).length := by
  have htable : 2 ^ x.arity ≤ (encTable (List.ofFn x.table)).length := by
    have h := SizedListEncoding.length_le (encA := encOption encBool)
      (encL := encTable) (List.ofFn x.table)
    simpa using h
  have hT : 2 ^ x.arity ≤ (encPair encTable encT (toRaw x)).length := by
    rw [toRaw_apply, length_encPair]
    dsimp only
    omega
  have hn : x.arity ≤ (encPair encTable encT (toRaw x)).length :=
    Nat.lt_two_pow_self.le.trans hT
  have hmin : min (2 ^ x.arity) x.threshold ≤ (encPair encTable encT (toRaw x)).length :=
    (min_le_left _ _).trans hT
  simp only [dnfCertPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  nlinarith

/-- `dnfVerifier` verifies `PartialDNFMCSP` under `PartialMCSP.enc` (unary threshold). -/
theorem isVerifier_dnf : IsVerifier enc dnfCertPolynomial dnfVerifier PartialDNFMCSP := by
  refine IsVerifier.of_padding (fun _ _ _ hw => mem_PartialDNFMCSP_of_dnfVerifier hw) fun x hx => ?_
  obtain ⟨u, hu, hV⟩ := exists_dnfVerifier_append hx
  exact ⟨u, hu ▸ dnfCertLength_le encUnary x, fun _ => hV _⟩

/-- `dnfVerifier` verifies `PartialDNFMCSP` under `PartialMCSP.encBinary` (binary threshold). -/
theorem isVerifier_dnf_encBinary :
    IsVerifier encBinary dnfCertPolynomial dnfVerifier PartialDNFMCSP := by
  refine IsVerifier.of_padding (fun _ _ _ hw => mem_PartialDNFMCSP_of_dnfVerifier hw) fun x hx => ?_
  obtain ⟨u, hu, hV⟩ := exists_dnfVerifier_append hx
  exact ⟨u, hu ▸ dnfCertLength_le encNat x, fun _ => hV _⟩

section DNFVerifierPolyTime

attribute [local irreducible] ComputableInPolyTime

private theorem computableInPolyTime_evalDNFSlot {γ : Type} {encIn : γ ↪ List Bool}
    {w y : γ → List Bool} {n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => evalDNFSlot (w a) (n a) (t a) (y a)) encIn encBool := by
  have hstride : ComputableInPolyTime (fun a => 2 * n a + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 1)
  have hbase : ComputableInPolyTime (fun a => t a * (2 * n a + 1)) encIn encUnary :=
    ComputableInPolyTime.unary_mul' ht hstride
  have hact : ComputableInPolyTime (fun a => (w a).getD (t a * (2 * n a + 1)) false)
      encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw hbase false
  have hfst := ComputableInPolyTime.fst encIn encUnary
  have hsnd := ComputableInPolyTime.snd encIn encUnary
  have hidx1 : ComputableInPolyTime
      (fun p : γ × ℕ => t p.1 * (2 * n p.1 + 1) + 1 + 2 * p.2)
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hbase.comp hfst) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hsnd)
  have hidx2 : ComputableInPolyTime
      (fun p : γ × ℕ => t p.1 * (2 * n p.1 + 1) + 1 + 2 * p.2 + 1)
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hidx1 (ComputableInPolyTime.const 1)
  have hlit : ComputableInPolyTime
      (fun p : γ × ℕ =>
        !(w p.1).getD (t p.1 * (2 * n p.1 + 1) + 1 + 2 * p.2) false ||
          ((y p.1).getD p.2 false ==
            (w p.1).getD (t p.1 * (2 * n p.1 + 1) + 1 + 2 * p.2 + 1) false))
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (hw.comp hfst) hidx1 false))
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.bitsGetDWithInput (hy.comp hfst) hsnd false)
        (ComputableInPolyTime.bitsGetDWithInput (hw.comp hfst) hidx2 false))
  have hall : ComputableInPolyTime
      (fun a => (List.range (n a)).all fun i =>
        !(w a).getD (t a * (2 * n a + 1) + 1 + 2 * i) false ||
          ((y a).getD i false == (w a).getD (t a * (2 * n a + 1) + 1 + 2 * i + 1) false))
      encIn encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) hlit
  unfold evalDNFSlot
  exact ComputableInPolyTime.bool_and' hact hall

private theorem computableInPolyTime_evalDNFCert {γ : Type} {encIn : γ ↪ List Bool}
    {w y : γ → List Bool} {n S : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => evalDNFCert (w a) (n a) (S a) (y a)) encIn encBool := by
  unfold evalDNFCert
  exact ComputableInPolyTime.anyWithInput (ComputableInPolyTime.unary_range' hS)
    (computableInPolyTime_evalDNFSlot (hw.comp (ComputableInPolyTime.fst encIn encUnary))
      (hn.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.snd encIn encUnary)
      (hy.comp (ComputableInPolyTime.fst encIn encUnary)))

/-- The raw table verifier for `PartialDNFMCSP` is computable in polynomial time. -/
theorem computableInPolyTime_dnfTableVerifier :
    ComputableInPolyTime dnfTableVerifier
      (encPair (encPair encTable encNat) encBits) encBool := by
  let encIn := encPair (encPair encTable encNat) encBits
  have hT : ComputableInPolyTime (fun r : (List (Option Bool) × ℕ) × List Bool => r.1.1)
      encIn encTable :=
    (ComputableInPolyTime.fst encTable encNat).comp (ComputableInPolyTime.fst _ _)
  have hlen : ComputableInPolyTime (fun r : (List (Option Bool) × ℕ) × List Bool => r.1.1.length)
      encIn encUnary := (ComputableInPolyTime.length_list (encOption encBool)).comp hT
  have hn : ComputableInPolyTime
      (fun r : (List (Option Bool) × ℕ) × List Bool => Nat.log 2 r.1.1.length) encIn encUnary :=
    ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hlen)
  have hs : ComputableInPolyTime (fun r : (List (Option Bool) × ℕ) × List Bool => r.1.2)
      encIn encNat := (ComputableInPolyTime.snd encTable encNat).comp (ComputableInPolyTime.fst _ _)
  have hS : ComputableInPolyTime
      (fun r : (List (Option Bool) × ℕ) × List Bool => min r.1.1.length r.1.2) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen hs
  have hw : ComputableInPolyTime (fun r : (List (Option Bool) × ℕ) × List Bool => r.2)
      encIn encBits := ComputableInPolyTime.snd _ _
  have hsize : PolynomiallyBounded (fun L => L * L) := by fun_prop
  have hbudget (r : (List (Option Bool) × ℕ) × List Bool) :
      2 ^ Nat.log 2 r.1.1.length * (2 * Nat.log 2 r.1.1.length + 1) ≤
        (encIn r).length * (encIn r).length := by
    set t := r.1.1.length
    have hlen_enc : t ≤ (encTable r.1.1).length :=
      SizedListEncoding.length_le (encA := encOption encBool) (encL := encTable) r.1.1
    have ht_enc : 2 * t + 1 ≤ (encIn r).length := by
      enc_len [encIn]
    have hpow : 2 ^ Nat.log 2 t ≤ t + 1 := Nat.pow_log_le_add_one 2 t
    have hlog : 2 * Nat.log 2 t + 1 ≤ 2 * t + 1 := by
      have := Nat.log_le_self 2 t
      omega
    calc 2 ^ Nat.log 2 t * (2 * Nat.log 2 t + 1)
        ≤ (t + 1) * (2 * t + 1) := Nat.mul_le_mul hpow hlog
      _ ≤ (encIn r).length * (encIn r).length := Nat.mul_le_mul (by omega) ht_enc
  have henum : ComputableInPolyTime
      (fun r : (List (Option Bool) × ℕ) × List Bool => BitString.enumList (Nat.log 2 r.1.1.length))
      encIn (encList encBits) :=
    ComputableInPolyTime.bitsEnumList hn hsize hbudget
  have hfst := ComputableInPolyTime.fst encIn encBits
  have hsnd := ComputableInPolyTime.snd encIn encBits
  have hout : ComputableInPolyTime
      (fun q : ((List (Option Bool) × ℕ) × List Bool) × List Bool =>
        evalDNFCert q.1.2 (Nat.log 2 q.1.1.1.length) (min q.1.1.1.length q.1.1.2) q.2)
      (encPair encIn encBits) encBool :=
    computableInPolyTime_evalDNFCert (hw.comp hfst) (hn.comp hfst) (hS.comp hfst) hsnd
  have hentry : ComputableInPolyTime
      (fun q : ((List (Option Bool) × ℕ) × List Bool) × List Bool => tableEntry q.1.1.1 q.2)
      (encPair encIn encBits) (encOption encBool) :=
    computableInPolyTime_tableEntry.comp ((hT.comp hfst).prod hsnd)
  have hcheck : ComputableInPolyTime
      (fun q : ((List (Option Bool) × ℕ) × List Bool) × List Bool =>
        (tableEntry q.1.1.1 q.2).getD
          (evalDNFCert q.1.2 (Nat.log 2 q.1.1.1.length) (min q.1.1.1.length q.1.1.2) q.2) ==
          evalDNFCert q.1.2 (Nat.log 2 q.1.1.1.length) (min q.1.1.1.length q.1.1.2) q.2)
      (encPair encIn encBits) encBool :=
    ComputableInPolyTime.beq (ComputableInPolyTime.optionGetDWithInput hentry hout) hout
  unfold dnfTableVerifier
  exact ComputableInPolyTime.allWithInput henum hcheck

/-- `dnfVerifier` is computable in polynomial time under `PartialMCSP.encBinary`. -/
theorem computableInPolyTime_dnfVerifier_encBinary :
    ComputableInPolyTime dnfVerifier (encPair encBinary encBits) encBool := by
  have hraw : ComputableInPolyTime
      (fun p : Instance × List Bool => ((List.ofFn p.1.table, p.1.threshold), p.2))
      (encPair encBinary encBits)
      (encPair (encPair encTable encNat) encBits) :=
    .of_eq fun _ => rfl
  exact computableInPolyTime_dnfTableVerifier.comp hraw

/-- `dnfVerifier` is computable in polynomial time under `PartialMCSP.enc`. -/
theorem computableInPolyTime_dnfVerifier :
    ComputableInPolyTime dnfVerifier (encPair enc encBits) encBool :=
  computableInPolyTime_dnfVerifier_encBinary.comp
    ((computableInPolyTime_id_enc_encBinary.comp (ComputableInPolyTime.fst enc encBits)).prod
      (ComputableInPolyTime.snd enc encBits))

end DNFVerifierPolyTime

/-- **`PartialDNFMCSP` is in `NP`** under `PartialMCSP.enc` (unary threshold). -/
theorem PartialDNFMCSP_mem_NP : PartialDNFMCSP ∈ NP enc :=
  ⟨dnfCertPolynomial, dnfVerifier, computableInPolyTime_dnfVerifier, isVerifier_dnf⟩

/-- **`PartialDNFMCSP` is in `NP`** under `PartialMCSP.encBinary` (binary threshold). -/
theorem PartialDNFMCSP_mem_NP_encBinary : PartialDNFMCSP ∈ NP encBinary :=
  ⟨dnfCertPolynomial, dnfVerifier, computableInPolyTime_dnfVerifier_encBinary,
    isVerifier_dnf_encBinary⟩

end PartialMCSP

namespace SuccinctMCSP

/-- **`SuccinctMCSP` is `NP`-hard** under `SuccinctMCSP.enc` (unary threshold). -/
theorem npHard : NPHard enc SuccinctMCSP :=
  SetCover_npHard.trans PartialMCSP.polyTimeReducible_SetCover_SuccinctMCSP

/-- **`SuccinctMCSP` is `NP`-complete** under `SuccinctMCSP.enc` (unary threshold). -/
theorem npComplete : NPComplete enc SuccinctMCSP :=
  ⟨mem_NP, npHard⟩

/-- **`SuccinctMCSP` is `NP`-hard** under `SuccinctMCSP.encBinary` (binary threshold). -/
theorem npHard_encBinary : NPHard encBinary SuccinctMCSP :=
  SetCover_npHard.trans PartialMCSP.polyTimeReducible_SetCover_SuccinctMCSP_encBinary

/-- **`SuccinctMCSP` is `NP`-complete** under `SuccinctMCSP.encBinary` (binary threshold). -/
theorem npComplete_encBinary : NPComplete encBinary SuccinctMCSP :=
  ⟨mem_NP_encBinary, npHard_encBinary⟩

end SuccinctMCSP

/-! ### Deterministic `NP`-completeness of `PartialDNFMCSP` via parity-subcube coding -/

namespace PartialMCSP

/-! #### Parity-subcube coding and rigidity -/

/-- Even-parity codeword of length `ℓ + 1` encoding an index `i : Fin (2 ^ ℓ)`: the first `ℓ`
coordinates are the binary representation of `i`, and the final coordinate is their parity bit. -/
def evenCode (ℓ : ℕ) (i : Fin (2 ^ ℓ)) : BitString (ℓ + 1) :=
  Fin.snoc ((BitString.equivFin ℓ).symm i) (parity ℓ ((BitString.equivFin ℓ).symm i))

/-- Canonical odd-parity sentinel of length `ℓ + 1`: coordinate `0` is `true` and all remaining
coordinates are `false`. -/
def oddCode (ℓ : ℕ) : BitString (ℓ + 1) :=
  (BitString.equivFin (ℓ + 1)).symm ⟨1, Nat.one_lt_two_pow (Nat.succ_ne_zero ℓ)⟩

/-- Extract the low `ℓ` coordinates of an `(ℓ + 1)`-bit string as an index in `Fin (2 ^ ℓ)`. -/
def lowIdx (ℓ : ℕ) (x : BitString (ℓ + 1)) : Fin (2 ^ ℓ) :=
  BitString.equivFin ℓ fun j => x j.castSucc

/-- Every `evenCode ℓ i` has even parity (`false`). -/
theorem parity_evenCode (ℓ : ℕ) (i : Fin (2 ^ ℓ)) :
    parity (ℓ + 1) (evenCode ℓ i) = false := by
  rw [evenCode, parity_snoc, Bool.xor_self]

/-- Coordinate evaluation of `oddCode ℓ`: only coordinate `0` is `true`. -/
theorem oddCode_apply (ℓ : ℕ) (j : Fin (ℓ + 1)) :
    oddCode ℓ j = decide (j.val = 0) := by
  rw [oddCode, BitString.equivFin_symm_apply]
  rcases j with ⟨_ | k, hk⟩
  · simp
  · simp [Nat.testBit_succ]

/-- `oddCode ℓ` has odd parity (`true`). -/
theorem parity_oddCode (ℓ : ℕ) : parity (ℓ + 1) (oddCode ℓ) = true := by
  rw [parity, parityOn_eq_sum, Fin.sum_univ_succ]
  simp only [oddCode_apply, Fin.val_zero, decide_true, Fin.val_succ, Nat.succ_ne_zero,
    decide_false]
  have hzero : (∑ _ : Fin ℓ, (false : Bool)) = false := Finset.sum_const_zero
  rw [hzero]
  rfl

/-- `evenCode ℓ` is inverted on its low coordinates by `lowIdx ℓ`. -/
theorem lowIdx_evenCode (ℓ : ℕ) (i : Fin (2 ^ ℓ)) : lowIdx ℓ (evenCode ℓ i) = i := by
  have hfun : (fun j : Fin ℓ => evenCode ℓ i j.castSucc) = (BitString.equivFin ℓ).symm i := by
    ext j
    exact Fin.snoc_castSucc _ _ j
  rw [lowIdx, hfun, Equiv.apply_symm_apply]

/-- `evenCode ℓ` is injective. -/
theorem evenCode_injective (ℓ : ℕ) : Function.Injective (evenCode ℓ) := by
  intro i₁ i₂ h
  have := congrArg (lowIdx ℓ) h
  simpa only [lowIdx_evenCode] using this

/-- Every even-parity `(ℓ + 1)`-bit string is uniquely recovered from its low `ℓ` coordinates. -/
theorem evenCode_lowIdx_of_parity_false {ℓ : ℕ} {x : BitString (ℓ + 1)}
    (hx : parity (ℓ + 1) x = false) : evenCode ℓ (lowIdx ℓ x) = x := by
  let xlo : BitString ℓ := fun j => x j.castSucc
  have hxsnoc : x = Fin.snoc xlo (x (Fin.last ℓ)) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [xlo]
  have hlast : x (Fin.last ℓ) = parity ℓ xlo := by
    have hp := hx
    rw [hxsnoc, parity_snoc] at hp
    cases h1 : parity ℓ xlo <;> cases h2 : x (Fin.last ℓ)
    · rfl
    · rw [h1, h2] at hp
      cases hp
    · rw [h1, h2] at hp
      cases hp
    · rfl
  rw [evenCode, lowIdx, Equiv.symm_apply_apply, ← hlast]
  exact hxsnoc.symm

/-- **Parity-subcube rigidity:** any conjunctive term `t` that evaluates to `false` on every
odd-parity input cannot accept both an even-parity input `x` and a distinct input `y`. -/
theorem term_eq_of_forall_parity_true_eval_false {b : ℕ} {t : Term (Fin b)}
    (hodd : ∀ z : BitString b, parity b z = true → t.eval z = false)
    {x y : BitString b} (hx : parity b x = false)
    (htx : t.eval x = true) (hty : t.eval y = true) : x = y := by
  by_contra hne
  have hex : ∃ i : Fin b, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hnotmem : ∀ l ∈ t, l.1 ≠ i := by
    intro l hl hli
    have h1 := (Term.eval_eq_true_iff x t).mp htx l hl
    have h2 := (Term.eval_eq_true_iff y t).mp hty l hl
    rw [hli] at h1 h2
    exact hi (h1.trans h2.symm)
  have hpar : parity b (Function.update x i (!x i)) = true := by
    rw [parity_update_not, hx]
    rfl
  have hev : t.eval (Function.update x i (!x i)) = true := by
    rw [Term.eval_update_of_forall_ne hnotmem, htx]
  rw [hodd _ hpar] at hev
  cases hev

/-! #### Three-block coordinate decomposition -/

/-- Split a `(3 * b)`-bit string into three `b`-bit blocks. -/
private def split3 (b : ℕ) (y : BitString (3 * b)) : BitString b × BitString b × BitString b :=
  (fun j => y ⟨j.val, by omega⟩,
   fun j => y ⟨b + j.val, by omega⟩,
   fun j => y ⟨2 * b + j.val, by omega⟩)

/-- Join three `b`-bit blocks into a `(3 * b)`-bit string. -/
private def join3 (b : ℕ) (x : BitString b × BitString b × BitString b) : BitString (3 * b) :=
  fun r =>
    if h₁ : r.val < b then x.1 ⟨r.val, h₁⟩
    else if h₂ : r.val < 2 * b then x.2.1 ⟨r.val - b, by omega⟩
    else x.2.2 ⟨r.val - 2 * b, by omega⟩

private theorem split3_join3 (b : ℕ) (x : BitString b × BitString b × BitString b) :
    split3 b (join3 b x) = x := by
  rcases x with ⟨x₁, x₂, x₃⟩
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simp only [split3, join3, j.isLt, dite_true]
  · simp only [split3, join3, show ¬(b + j.val < b) by omega, show b + j.val < 2 * b by omega,
      dite_false, dite_true]
    exact congrArg x₂ (Fin.ext (by dsimp; omega))
  · simp only [split3, join3, show ¬(2 * b + j.val < b) by omega,
      show ¬(2 * b + j.val < 2 * b) by omega, dite_false]
    exact congrArg x₃ (Fin.ext (by dsimp; omega))

private theorem join3_split3 (b : ℕ) (y : BitString (3 * b)) :
    join3 b (split3 b y) = y := by
  ext r
  simp only [join3, split3]
  split_ifs with h₁ h₂
  · rfl
  · exact congrArg y (Fin.ext (by dsimp; omega))
  · exact congrArg y (Fin.ext (by dsimp; omega))

/-- Project a term on `3 * b` variables to its literals in block 1, 2, or 3. -/
private def projTerm1 (b : ℕ) (t : Term (Fin (3 * b))) : Term (Fin b) :=
  t.filterMap fun l => if h : l.1.val < b then some (⟨l.1.val, h⟩, l.2) else none

private def projTerm2 (b : ℕ) (t : Term (Fin (3 * b))) : Term (Fin b) :=
  t.filterMap fun l =>
    if h : b ≤ l.1.val ∧ l.1.val < 2 * b then some (⟨l.1.val - b, by omega⟩, l.2) else none

private def projTerm3 (b : ℕ) (t : Term (Fin (3 * b))) : Term (Fin b) :=
  t.filterMap fun l =>
    if h : 2 * b ≤ l.1.val then some (⟨l.1.val - 2 * b, by omega⟩, l.2) else none

private theorem eval_join3_eq_and (b : ℕ) (t : Term (Fin (3 * b)))
    (x₁ x₂ x₃ : BitString b) :
    t.eval (join3 b (x₁, x₂, x₃)) =
      ((projTerm1 b t).eval x₁ && (projTerm2 b t).eval x₂ && (projTerm3 b t).eval x₃) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, Term.eval_eq_true_iff,
    Term.eval_eq_true_iff, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  constructor
  · intro hall
    refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩
    · simp only [projTerm1, List.mem_filterMap] at hl
      obtain ⟨⟨r, pol⟩, hr, heq⟩ := hl
      dsimp only at heq
      split_ifs at heq with h₁
      cases heq
      have h := hall (r, pol) hr
      simpa only [join3, h₁, dite_true] using h
    · simp only [projTerm2, List.mem_filterMap] at hl
      obtain ⟨⟨r, pol⟩, hr, heq⟩ := hl
      dsimp only at heq
      split_ifs at heq with h₂
      cases heq
      have h := hall (r, pol) hr
      have hn₁ : ¬ r.val < b := by omega
      simpa only [join3, hn₁, h₂.2, dite_false, dite_true] using h
    · simp only [projTerm3, List.mem_filterMap] at hl
      obtain ⟨⟨r, pol⟩, hr, heq⟩ := hl
      dsimp only at heq
      split_ifs at heq with h₃
      cases heq
      have h := hall (r, pol) hr
      have hn₁ : ¬ r.val < b := by omega
      have hn₂ : ¬ r.val < 2 * b := by omega
      simpa only [join3, hn₁, hn₂, dite_false] using h
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ ⟨r, pol⟩ hr
    simp only [join3]
    split_ifs with hr₁ hr₂
    · exact h₁ (⟨r.val, hr₁⟩, pol) (by
        simp only [projTerm1, List.mem_filterMap]
        exact ⟨(r, pol), hr, by simp [hr₁]⟩)
    · exact h₂ (⟨r.val - b, by omega⟩, pol) (by
        simp only [projTerm2, List.mem_filterMap]
        exact ⟨(r, pol), hr, by
          have : b ≤ r.val ∧ r.val < 2 * b := by omega
          simp [this]⟩)
    · exact h₃ (⟨r.val - 2 * b, by omega⟩, pol) (by
        simp only [projTerm3, List.mem_filterMap]
        exact ⟨(r, pol), hr, by
          have : 2 * b ≤ r.val := by omega
          simp [this]⟩)

/-- If a term on `3 * b` variables vanishes on all triples of odd-parity blocks, then at least one
of its three block projections vanishes on all odd-parity `b`-bit strings. -/
private theorem exists_projTerm_forall_parity_true_eval_false {b : ℕ} {t : Term (Fin (3 * b))}
    (hodd : ∀ x₁ x₂ x₃ : BitString b,
      parity b x₁ = true → parity b x₂ = true → parity b x₃ = true →
        t.eval (join3 b (x₁, x₂, x₃)) = false) :
    (∀ z : BitString b, parity b z = true → (projTerm1 b t).eval z = false) ∨
    (∀ z : BitString b, parity b z = true → (projTerm2 b t).eval z = false) ∨
    (∀ z : BitString b, parity b z = true → (projTerm3 b t).eval z = false) := by
  by_contra h
  push Not at h
  obtain ⟨⟨z₁, hp₁, he₁⟩, ⟨z₂, hp₂, he₂⟩, ⟨z₃, hp₃, he₃⟩⟩ := h
  have ht₁ : (projTerm1 b t).eval z₁ = true := Bool.eq_true_of_not_eq_false he₁
  have ht₂ : (projTerm2 b t).eval z₂ = true := Bool.eq_true_of_not_eq_false he₂
  have ht₃ : (projTerm3 b t).eval z₃ = true := Bool.eq_true_of_not_eq_false he₃
  have hev := eval_join3_eq_and b t z₁ z₂ z₃
  rw [ht₁, ht₂, ht₃, hodd z₁ z₂ z₃ hp₁ hp₂ hp₃] at hev
  cases hev

/-- Term matching block 1, 2, or 3 to a fixed `b`-bit string `x`. -/
private def termBlock1 (b : ℕ) (x : BitString b) : Term (Fin (3 * b)) :=
  (List.finRange b).map fun j => (⟨j.val, by omega⟩, x j)

private def termBlock2 (b : ℕ) (x : BitString b) : Term (Fin (3 * b)) :=
  (List.finRange b).map fun j => (⟨b + j.val, by omega⟩, x j)

private def termBlock3 (b : ℕ) (x : BitString b) : Term (Fin (3 * b)) :=
  (List.finRange b).map fun j => (⟨2 * b + j.val, by omega⟩, x j)

private theorem eval_termBlock1 (b : ℕ) (x x₁ x₂ x₃ : BitString b) :
    (termBlock1 b x).eval (join3 b (x₁, x₂, x₃)) = decide (x₁ = x) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, decide_eq_true_iff]
  simp only [termBlock1, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h
    ext j
    simpa only [join3, j.isLt, dite_true] using h j
  · rintro rfl j
    simp only [join3, j.isLt, dite_true]

private theorem eval_termBlock2 (b : ℕ) (x x₁ x₂ x₃ : BitString b) :
    (termBlock2 b x).eval (join3 b (x₁, x₂, x₃)) = decide (x₂ = x) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, decide_eq_true_iff]
  simp only [termBlock2, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h
    ext j
    have hj := h j
    simp only [join3, show ¬(b + j.val < b) by omega, show b + j.val < 2 * b by omega,
      dite_false, dite_true] at hj
    simpa only [Nat.add_sub_cancel_left] using hj
  · rintro rfl j
    simp only [join3, show ¬(b + j.val < b) by omega, show b + j.val < 2 * b by omega,
      dite_false, dite_true]
    exact congrArg x₂ (Fin.ext (by dsimp; omega))

private theorem eval_termBlock3 (b : ℕ) (x x₁ x₂ x₃ : BitString b) :
    (termBlock3 b x).eval (join3 b (x₁, x₂, x₃)) = decide (x₃ = x) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, decide_eq_true_iff]
  simp only [termBlock3, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h
    ext j
    have hj := h j
    simp only [join3, show ¬(2 * b + j.val < b) by omega,
      show ¬(2 * b + j.val < 2 * b) by omega, dite_false] at hj
    simpa only [Nat.add_sub_cancel_left] using hj
  · rintro rfl j
    simp only [join3, show ¬(2 * b + j.val < b) by omega,
      show ¬(2 * b + j.val < 2 * b) by omega, dite_false]
    exact congrArg x₃ (Fin.ext (by dsimp; omega))

/-! #### Three-partite vertex cover and exact reduction to `PartialDNFMCSP` -/

/-- A 3-partite graph with vertex parts `Fin n₁`, `Fin n₂`, `Fin n₃` and edge lists `edges₁₂`,
`edges₂₃`, `edges₃₁` joining consecutive parts. -/
structure TripartiteGraph where
  /-- Size of part 1. -/
  n₁ : ℕ
  /-- Size of part 2. -/
  n₂ : ℕ
  /-- Size of part 3. -/
  n₃ : ℕ
  /-- Edges from part 1 to part 2. -/
  edges₁₂ : List (ℕ × ℕ)
  /-- Edges from part 2 to part 3. -/
  edges₂₃ : List (ℕ × ℕ)
  /-- Edges from part 3 to part 1. -/
  edges₃₁ : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- All endpoints in a 3-partite graph lie within the declared part sizes. -/
def TripartiteGraph.WellFormed (H : TripartiteGraph) : Prop :=
  (∀ e ∈ H.edges₁₂, e.1 < H.n₁ ∧ e.2 < H.n₂) ∧
  (∀ e ∈ H.edges₂₃, e.1 < H.n₂ ∧ e.2 < H.n₃) ∧
  (∀ e ∈ H.edges₃₁, e.1 < H.n₃ ∧ e.2 < H.n₁)

/-- A triple of vertex subsets `(S₁, S₂, S₃)` covers all edges of a 3-partite graph `H`. -/
def TripartiteGraph.IsCover (H : TripartiteGraph)
    (S₁ : Finset (Fin H.n₁)) (S₂ : Finset (Fin H.n₂)) (S₃ : Finset (Fin H.n₃)) : Prop :=
  (∀ e ∈ H.edges₁₂, (∃ u ∈ S₁, u.val = e.1) ∨ (∃ v ∈ S₂, v.val = e.2)) ∧
  (∀ e ∈ H.edges₂₃, (∃ v ∈ S₂, v.val = e.1) ∨ (∃ w ∈ S₃, w.val = e.2)) ∧
  (∀ e ∈ H.edges₃₁, (∃ w ∈ S₃, w.val = e.1) ∨ (∃ u ∈ S₁, u.val = e.2))

/-- A 3-partite graph admits a vertex cover of total size at most `k`. -/
def TripartiteGraph.HasCover (H : TripartiteGraph) (k : ℕ) : Prop :=
  ∃ (S₁ : Finset (Fin H.n₁)) (S₂ : Finset (Fin H.n₂)) (S₃ : Finset (Fin H.n₃)),
    H.IsCover S₁ S₂ S₃ ∧ S₁.card + S₂.card + S₃.card ≤ k

/-- Partial truth-table entry for the 3-block parity-subcube encoding of a 3-partite graph `H`. -/
def tripartiteTableEntry (H : TripartiteGraph) (ℓ : ℕ)
    (x₁ x₂ x₃ : BitString (ℓ + 1)) : Option Bool :=
  let p₁ := parity (ℓ + 1) x₁
  let p₂ := parity (ℓ + 1) x₂
  let p₃ := parity (ℓ + 1) x₃
  if p₁ && p₂ && p₃ then
    some false
  else if !p₁ && !p₂ && decide (x₃ = oddCode ℓ) &&
      decide (((lowIdx ℓ x₁ : ℕ), (lowIdx ℓ x₂ : ℕ)) ∈ H.edges₁₂) then
    some true
  else if decide (x₁ = oddCode ℓ) && !p₂ && !p₃ &&
      decide (((lowIdx ℓ x₂ : ℕ), (lowIdx ℓ x₃ : ℕ)) ∈ H.edges₂₃) then
    some true
  else if !p₁ && decide (x₂ = oddCode ℓ) && !p₃ &&
      decide (((lowIdx ℓ x₃ : ℕ), (lowIdx ℓ x₁ : ℕ)) ∈ H.edges₃₁) then
    some true
  else
    none

/-- Full partial truth-table instance of `PartialDNFMCSP` constructed from a 3-partite graph `H`
and cover budget `k`. Its arity is `3 * (⌈log₂ M⌉ + 1)` with `M = max (max H.n₁ H.n₂) (max H.n₃ 1)`,
so the table size is `8 * (2 ^ ⌈log₂ M⌉) ^ 3 = O(M ^ 3)`. -/
def tripartiteToPartialDNF (H : TripartiteGraph) (k : ℕ) : Instance :=
  let ℓ := Nat.clog 2 (max (max H.n₁ H.n₂) (max H.n₃ 1))
  { arity := 3 * (ℓ + 1)
    table := fun idx =>
      let y := (BitString.equivFin (3 * (ℓ + 1))).symm idx
      let (x₁, x₂, x₃) := split3 (ℓ + 1) y
      tripartiteTableEntry H ℓ x₁ x₂ x₃
    threshold := k }

private theorem tripartiteToPartialDNF_partialFunction (H : TripartiteGraph) (k : ℕ)
    (x₁ x₂ x₃ : BitString (Nat.clog 2 (max (max H.n₁ H.n₂) (max H.n₃ 1)) + 1)) :
    (tripartiteToPartialDNF H k).partialFunction (join3 _ (x₁, x₂, x₃)) =
      tripartiteTableEntry H (Nat.clog 2 (max (max H.n₁ H.n₂) (max H.n₃ 1))) x₁ x₂ x₃ := by
  dsimp only [Instance.partialFunction, tripartiteToPartialDNF]
  rw [Equiv.symm_apply_apply, split3_join3]

private theorem tripartiteTableEntry_all_odd (H : TripartiteGraph) (ℓ : ℕ)
    {x₁ x₂ x₃ : BitString (ℓ + 1)}
    (h₁ : parity (ℓ + 1) x₁ = true) (h₂ : parity (ℓ + 1) x₂ = true)
    (h₃ : parity (ℓ + 1) x₃ = true) :
    tripartiteTableEntry H ℓ x₁ x₂ x₃ = some false := by
  simp [tripartiteTableEntry, h₁, h₂, h₃]

private theorem tripartiteTableEntry_edge₁₂ (H : TripartiteGraph) (ℓ : ℕ)
    {u v : Fin (2 ^ ℓ)} (he : ((u : ℕ), (v : ℕ)) ∈ H.edges₁₂) :
    tripartiteTableEntry H ℓ (evenCode ℓ u) (evenCode ℓ v) (oddCode ℓ) = some true := by
  dsimp only [tripartiteTableEntry]
  rw [parity_evenCode, parity_evenCode, parity_oddCode, lowIdx_evenCode, lowIdx_evenCode]
  simp [he]

private theorem tripartiteTableEntry_edge₂₃ (H : TripartiteGraph) (ℓ : ℕ)
    {v w : Fin (2 ^ ℓ)} (he : ((v : ℕ), (w : ℕ)) ∈ H.edges₂₃) :
    tripartiteTableEntry H ℓ (oddCode ℓ) (evenCode ℓ v) (evenCode ℓ w) = some true := by
  dsimp only [tripartiteTableEntry]
  rw [parity_evenCode, parity_evenCode, parity_oddCode, lowIdx_evenCode, lowIdx_evenCode]
  simp [he]

private theorem tripartiteTableEntry_edge₃₁ (H : TripartiteGraph) (ℓ : ℕ)
    {w u : Fin (2 ^ ℓ)} (he : ((w : ℕ), (u : ℕ)) ∈ H.edges₃₁) :
    tripartiteTableEntry H ℓ (evenCode ℓ u) (oddCode ℓ) (evenCode ℓ w) = some true := by
  dsimp only [tripartiteTableEntry]
  rw [parity_evenCode, parity_evenCode, parity_oddCode, lowIdx_evenCode, lowIdx_evenCode]
  simp [he]

/-- **Exact equivalence between 3-partite vertex cover and `PartialDNFMCSP`:** for every
well-formed 3-partite graph `H` and budget `k`, `H` has a vertex cover of size at most `k` if and
only if `tripartiteToPartialDNF H k ∈ PartialDNFMCSP`. -/
theorem tripartiteToPartialDNF_mem_iff {H : TripartiteGraph} (hH : H.WellFormed) (k : ℕ) :
    H.HasCover k ↔ tripartiteToPartialDNF H k ∈ PartialDNFMCSP := by
  classical
  set M := max (max H.n₁ H.n₂) (max H.n₃ 1)
  set ℓ := Nat.clog 2 M
  have hMle : M ≤ 2 ^ ℓ := Nat.le_pow_clog (by omega : 1 < 2) M
  have hn₁ : H.n₁ ≤ 2 ^ ℓ :=
    ((le_max_left H.n₁ H.n₂).trans (le_max_left _ _)).trans hMle
  have hn₂ : H.n₂ ≤ 2 ^ ℓ :=
    ((le_max_right H.n₁ H.n₂).trans (le_max_left _ _)).trans hMle
  have hn₃ : H.n₃ ≤ 2 ^ ℓ :=
    ((le_max_left H.n₃ 1).trans (le_max_right _ _)).trans hMle
  rw [mem_PartialDNFMCSP_iff]
  constructor
  · rintro ⟨S₁, S₂, S₃, hcov, hcard⟩
    let φ₁ : DNF (Fin (3 * (ℓ + 1))) :=
      S₁.toList.map fun u => termBlock1 (ℓ + 1) (evenCode ℓ ⟨u.val, lt_of_lt_of_le u.isLt hn₁⟩)
    let φ₂ : DNF (Fin (3 * (ℓ + 1))) :=
      S₂.toList.map fun v => termBlock2 (ℓ + 1) (evenCode ℓ ⟨v.val, lt_of_lt_of_le v.isLt hn₂⟩)
    let φ₃ : DNF (Fin (3 * (ℓ + 1))) :=
      S₃.toList.map fun w => termBlock3 (ℓ + 1) (evenCode ℓ ⟨w.val, lt_of_lt_of_le w.isLt hn₃⟩)
    refine ⟨φ₁ ++ φ₂ ++ φ₃, ?_, fun y b hy => ?_⟩
    · change (φ₁ ++ φ₂ ++ φ₃).length ≤ k
      simp only [φ₁, φ₂, φ₃, List.length_append, List.length_map, Finset.length_toList]
      exact hcard
    · let y' : BitString (3 * (ℓ + 1)) := y
      have hy_join : y' = join3 (ℓ + 1) (split3 (ℓ + 1) y') := (join3_split3 (ℓ + 1) y').symm
      rcases hsp : split3 (ℓ + 1) y' with ⟨x₁, x₂, x₃⟩
      rw [hsp] at hy_join
      have hy_entry : tripartiteTableEntry H ℓ x₁ x₂ x₃ = some b := by
        have hpf : (tripartiteToPartialDNF H k).partialFunction (join3 (ℓ + 1) (x₁, x₂, x₃)) =
            some b := by
          rw [← hy_join]
          exact hy
        rwa [tripartiteToPartialDNF_partialFunction] at hpf
      change (φ₁ ++ φ₂ ++ φ₃).eval y' = b
      rw [hy_join]
      dsimp only [tripartiteTableEntry] at hy_entry
      split_ifs at hy_entry with hodd he₁₂ he₂₃ he₃₁
      · cases hy_entry
        simp only [Bool.and_eq_true] at hodd
        rw [Bool.eq_false_iff]
        intro htr
        obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff _ _).mp htr
        simp only [List.mem_append, φ₁, φ₂, φ₃, List.mem_map, Finset.mem_toList] at ht
        rcases ht with (⟨u, -, rfl⟩ | ⟨v, -, rfl⟩) | ⟨w, -, rfl⟩
        · rw [eval_termBlock1, decide_eq_true_iff] at hte
          have hp := congrArg (parity (ℓ + 1)) hte
          rw [hodd.1.1, parity_evenCode] at hp
          cases hp
        · rw [eval_termBlock2, decide_eq_true_iff] at hte
          have hp := congrArg (parity (ℓ + 1)) hte
          rw [hodd.1.2, parity_evenCode] at hp
          cases hp
        · rw [eval_termBlock3, decide_eq_true_iff] at hte
          have hp := congrArg (parity (ℓ + 1)) hte
          rw [hodd.2, parity_evenCode] at hp
          cases hp
      · cases hy_entry
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he₁₂
        have hx₁ : evenCode ℓ (lowIdx ℓ x₁) = x₁ := evenCode_lowIdx_of_parity_false he₁₂.1.1.1
        have hx₂ : evenCode ℓ (lowIdx ℓ x₂) = x₂ := evenCode_lowIdx_of_parity_false he₁₂.1.1.2
        rw [DNF.eval_eq_true_iff]
        rcases hcov.1 _ he₁₂.2 with ⟨u, huS, huval⟩ | ⟨v, hvS, hvval⟩
        · refine ⟨termBlock1 (ℓ + 1) (evenCode ℓ ⟨u.val, lt_of_lt_of_le u.isLt hn₁⟩), ?_, ?_⟩
          · simp only [List.mem_append, φ₁, List.mem_map, Finset.mem_toList]
            exact Or.inl (Or.inl ⟨u, huS, rfl⟩)
          · rw [eval_termBlock1, decide_eq_true_iff, ← hx₁]
            exact congrArg (evenCode ℓ) (Fin.ext huval.symm)
        · refine ⟨termBlock2 (ℓ + 1) (evenCode ℓ ⟨v.val, lt_of_lt_of_le v.isLt hn₂⟩), ?_, ?_⟩
          · simp only [List.mem_append, φ₂, List.mem_map, Finset.mem_toList]
            exact Or.inl (Or.inr ⟨v, hvS, rfl⟩)
          · rw [eval_termBlock2, decide_eq_true_iff, ← hx₂]
            exact congrArg (evenCode ℓ) (Fin.ext hvval.symm)
      · cases hy_entry
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he₂₃
        have hx₂ : evenCode ℓ (lowIdx ℓ x₂) = x₂ := evenCode_lowIdx_of_parity_false he₂₃.1.1.2
        have hx₃ : evenCode ℓ (lowIdx ℓ x₃) = x₃ := evenCode_lowIdx_of_parity_false he₂₃.1.2
        rw [DNF.eval_eq_true_iff]
        rcases hcov.2.1 _ he₂₃.2 with ⟨v, hvS, hvval⟩ | ⟨w, hwS, hwval⟩
        · refine ⟨termBlock2 (ℓ + 1) (evenCode ℓ ⟨v.val, lt_of_lt_of_le v.isLt hn₂⟩), ?_, ?_⟩
          · simp only [List.mem_append, φ₂, List.mem_map, Finset.mem_toList]
            exact Or.inl (Or.inr ⟨v, hvS, rfl⟩)
          · rw [eval_termBlock2, decide_eq_true_iff, ← hx₂]
            exact congrArg (evenCode ℓ) (Fin.ext hvval.symm)
        · refine ⟨termBlock3 (ℓ + 1) (evenCode ℓ ⟨w.val, lt_of_lt_of_le w.isLt hn₃⟩), ?_, ?_⟩
          · simp only [List.mem_append, φ₃, List.mem_map, Finset.mem_toList]
            exact Or.inr ⟨w, hwS, rfl⟩
          · rw [eval_termBlock3, decide_eq_true_iff, ← hx₃]
            exact congrArg (evenCode ℓ) (Fin.ext hwval.symm)
      · cases hy_entry
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he₃₁
        have hx₁ : evenCode ℓ (lowIdx ℓ x₁) = x₁ := evenCode_lowIdx_of_parity_false he₃₁.1.1.1
        have hx₃ : evenCode ℓ (lowIdx ℓ x₃) = x₃ := evenCode_lowIdx_of_parity_false he₃₁.1.2
        rw [DNF.eval_eq_true_iff]
        rcases hcov.2.2 _ he₃₁.2 with ⟨w, hwS, hwval⟩ | ⟨u, huS, huval⟩
        · refine ⟨termBlock3 (ℓ + 1) (evenCode ℓ ⟨w.val, lt_of_lt_of_le w.isLt hn₃⟩), ?_, ?_⟩
          · simp only [List.mem_append, φ₃, List.mem_map, Finset.mem_toList]
            exact Or.inr ⟨w, hwS, rfl⟩
          · rw [eval_termBlock3, decide_eq_true_iff, ← hx₃]
            exact congrArg (evenCode ℓ) (Fin.ext hwval.symm)
        · refine ⟨termBlock1 (ℓ + 1) (evenCode ℓ ⟨u.val, lt_of_lt_of_le u.isLt hn₁⟩), ?_, ?_⟩
          · simp only [List.mem_append, φ₁, List.mem_map, Finset.mem_toList]
            exact Or.inl (Or.inl ⟨u, huS, rfl⟩)
          · rw [eval_termBlock1, decide_eq_true_iff, ← hx₁]
            exact congrArg (evenCode ℓ) (Fin.ext huval.symm)
  · rintro ⟨φ, hlen, hagree⟩
    let φ' : DNF (Fin (3 * (ℓ + 1))) := φ
    have hterm_odd : ∀ t ∈ φ', ∀ x₁ x₂ x₃ : BitString (ℓ + 1),
        parity (ℓ + 1) x₁ = true → parity (ℓ + 1) x₂ = true → parity (ℓ + 1) x₃ = true →
          t.eval (join3 (ℓ + 1) (x₁, x₂, x₃)) = false := by
      intro t ht x₁ x₂ x₃ hp₁ hp₂ hp₃
      have hφ0 : φ'.eval (join3 (ℓ + 1) (x₁, x₂, x₃)) = false :=
        hagree _ false (by
          rw [tripartiteToPartialDNF_partialFunction]
          exact tripartiteTableEntry_all_odd H ℓ hp₁ hp₂ hp₃)
      rw [Bool.eq_false_iff]
      intro hte
      have : φ'.eval (join3 (ℓ + 1) (x₁, x₂, x₃)) = true :=
        (DNF.eval_eq_true_iff _ _).mpr ⟨t, ht, hte⟩
      rw [hφ0] at this
      cases this
    let P₁ (t : Term (Fin (3 * (ℓ + 1)))) : Prop :=
      (∀ z : BitString (ℓ + 1), parity (ℓ + 1) z = true → (projTerm1 (ℓ + 1) t).eval z = false) ∧
      ∃ u : Fin H.n₁, (projTerm1 (ℓ + 1) t).eval (evenCode ℓ ⟨u.val, lt_of_lt_of_le u.isLt hn₁⟩) =
        true
    let P₂ (t : Term (Fin (3 * (ℓ + 1)))) : Prop :=
      (∀ z : BitString (ℓ + 1), parity (ℓ + 1) z = true → (projTerm2 (ℓ + 1) t).eval z = false) ∧
      ∃ v : Fin H.n₂, (projTerm2 (ℓ + 1) t).eval (evenCode ℓ ⟨v.val, lt_of_lt_of_le v.isLt hn₂⟩) =
        true
    let P₃ (t : Term (Fin (3 * (ℓ + 1)))) : Prop :=
      (∀ z : BitString (ℓ + 1), parity (ℓ + 1) z = true → (projTerm3 (ℓ + 1) t).eval z = false) ∧
      ∃ w : Fin H.n₃, (projTerm3 (ℓ + 1) t).eval (evenCode ℓ ⟨w.val, lt_of_lt_of_le w.isLt hn₃⟩) =
        true
    let pick (t : Term (Fin (3 * (ℓ + 1)))) : Option (Fin H.n₁ ⊕ Fin H.n₂ ⊕ Fin H.n₃) :=
      if h₁ : P₁ t then some (Sum.inl (Classical.choose h₁.2))
      else if h₂ : P₂ t then some (Sum.inr (Sum.inl (Classical.choose h₂.2)))
      else if h₃ : P₃ t then some (Sum.inr (Sum.inr (Classical.choose h₃.2)))
      else none
    let picked : Finset (Fin H.n₁ ⊕ Fin H.n₂ ⊕ Fin H.n₃) := (φ'.filterMap pick).toFinset
    let S₁ : Finset (Fin H.n₁) :=
      Finset.univ.filter fun u => Sum.inl u ∈ picked
    let S₂ : Finset (Fin H.n₂) :=
      Finset.univ.filter fun v => Sum.inr (Sum.inl v) ∈ picked
    let S₃ : Finset (Fin H.n₃) :=
      Finset.univ.filter fun w => Sum.inr (Sum.inr w) ∈ picked
    have hcard_le : S₁.card + S₂.card + S₃.card ≤ φ'.length := by
      let emb₁ : Fin H.n₁ ↪ Fin H.n₁ ⊕ Fin H.n₂ ⊕ Fin H.n₃ := ⟨Sum.inl, Sum.inl_injective⟩
      let emb₂ : Fin H.n₂ ↪ Fin H.n₁ ⊕ Fin H.n₂ ⊕ Fin H.n₃ :=
        ⟨fun v => Sum.inr (Sum.inl v), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
      let emb₃ : Fin H.n₃ ↪ Fin H.n₁ ⊕ Fin H.n₂ ⊕ Fin H.n₃ :=
        ⟨fun w => Sum.inr (Sum.inr w), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩
      have hd₁₂ : Disjoint (S₁.map emb₁) (S₂.map emb₂) := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ha₁
        obtain ⟨v, -, h⟩ := Finset.mem_map.mp ha₂
        cases h
      have hd₁₃ : Disjoint (S₁.map emb₁) (S₃.map emb₃) := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₃
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ha₁
        obtain ⟨w, -, h⟩ := Finset.mem_map.mp ha₃
        cases h
      have hd₂₃ : Disjoint (S₂.map emb₂) (S₃.map emb₃) := by
        rw [Finset.disjoint_left]
        intro a ha₂ ha₃
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp ha₂
        obtain ⟨w, -, h⟩ := Finset.mem_map.mp ha₃
        cases h
      have hsub : (S₁.map emb₁ ∪ S₂.map emb₂) ∪ S₃.map emb₃ ⊆ picked := by
        intro a ha
        simp only [Finset.mem_union, Finset.mem_map, S₁, S₂, S₃, Finset.mem_filter,
          Finset.mem_univ, true_and, emb₁, emb₂, emb₃, Function.Embedding.coeFn_mk] at ha
        rcases ha with (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨w, hw, rfl⟩ <;> assumption
      have hsum : S₁.card + S₂.card + S₃.card =
          ((S₁.map emb₁ ∪ S₂.map emb₂) ∪ S₃.map emb₃).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩),
          Finset.card_union_of_disjoint hd₁₂, Finset.card_map, Finset.card_map, Finset.card_map]
      calc S₁.card + S₂.card + S₃.card
          = ((S₁.map emb₁ ∪ S₂.map emb₂) ∪ S₃.map emb₃).card := hsum
        _ ≤ picked.card := Finset.card_le_card hsub
        _ ≤ (φ'.filterMap pick).length := List.toFinset_card_le _
        _ ≤ φ'.length := List.length_filterMap_le _ _
    have hmem_S₁ {t : Term (Fin (3 * (ℓ + 1)))} (ht : t ∈ φ') (h₁ : P₁ t) (u : Fin H.n₁)
        (hu : (projTerm1 (ℓ + 1) t).eval (evenCode ℓ ⟨u.val, lt_of_lt_of_le u.isLt hn₁⟩) = true) :
        u ∈ S₁ := by
      have heq_code := term_eq_of_forall_parity_true_eval_false h₁.1 (parity_evenCode _ _)
        (Classical.choose_spec h₁.2) hu
      have heq_u : Classical.choose h₁.2 = u :=
        Fin.ext (congrArg (Fin.val : Fin (2 ^ ℓ) → ℕ) (evenCode_injective ℓ heq_code))
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, picked, List.mem_toFinset,
        List.mem_filterMap]
      refine ⟨t, ht, ?_⟩
      simp only [pick, h₁, dite_true, heq_u]
    have hmem_S₂ {t : Term (Fin (3 * (ℓ + 1)))} (ht : t ∈ φ') (hn1 : ¬P₁ t) (h₂ : P₂ t)
        (v : Fin H.n₂)
        (hv : (projTerm2 (ℓ + 1) t).eval (evenCode ℓ ⟨v.val, lt_of_lt_of_le v.isLt hn₂⟩) = true) :
        v ∈ S₂ := by
      have heq_code := term_eq_of_forall_parity_true_eval_false h₂.1 (parity_evenCode _ _)
        (Classical.choose_spec h₂.2) hv
      have heq_v : Classical.choose h₂.2 = v :=
        Fin.ext (congrArg (Fin.val : Fin (2 ^ ℓ) → ℕ) (evenCode_injective ℓ heq_code))
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, picked, List.mem_toFinset,
        List.mem_filterMap]
      refine ⟨t, ht, ?_⟩
      simp only [pick, hn1, h₂, dite_false, dite_true, heq_v]
    have hmem_S₃ {t : Term (Fin (3 * (ℓ + 1)))} (ht : t ∈ φ') (hn1 : ¬P₁ t) (hn2 : ¬P₂ t)
        (h₃ : P₃ t) (w : Fin H.n₃)
        (hw : (projTerm3 (ℓ + 1) t).eval (evenCode ℓ ⟨w.val, lt_of_lt_of_le w.isLt hn₃⟩) = true) :
        w ∈ S₃ := by
      have heq_code := term_eq_of_forall_parity_true_eval_false h₃.1 (parity_evenCode _ _)
        (Classical.choose_spec h₃.2) hw
      have heq_w : Classical.choose h₃.2 = w :=
        Fin.ext (congrArg (Fin.val : Fin (2 ^ ℓ) → ℕ) (evenCode_injective ℓ heq_code))
      simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and, picked, List.mem_toFinset,
        List.mem_filterMap]
      refine ⟨t, ht, ?_⟩
      simp only [pick, hn1, hn2, h₃, dite_false, dite_true, heq_w]
    refine ⟨S₁, S₂, S₃, ⟨?_, ?_, ?_⟩, hcard_le.trans hlen⟩
    · intro ⟨u, v⟩ he
      obtain ⟨hu, hv⟩ := hH.1 (u, v) he
      let uF : Fin H.n₁ := ⟨u, hu⟩
      let vF : Fin H.n₂ := ⟨v, hv⟩
      have hφ1 : φ'.eval (join3 (ℓ + 1)
          (evenCode ℓ ⟨u, lt_of_lt_of_le hu hn₁⟩,
           evenCode ℓ ⟨v, lt_of_lt_of_le hv hn₂⟩, oddCode ℓ)) = true :=
        hagree _ true (by
          rw [tripartiteToPartialDNF_partialFunction]
          exact tripartiteTableEntry_edge₁₂ H ℓ he)
      obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff _ _).mp hφ1
      rw [eval_join3_eq_and, Bool.and_eq_true, Bool.and_eq_true] at hte
      rcases exists_projTerm_forall_parity_true_eval_false (hterm_odd t ht) with
        hodd₁ | hodd₂ | hodd₃
      · exact Or.inl ⟨uF, hmem_S₁ ht ⟨hodd₁, uF, hte.1.1⟩ uF hte.1.1, rfl⟩
      · by_cases hP₁ : P₁ t
        · exact Or.inl ⟨uF, hmem_S₁ ht hP₁ uF hte.1.1, rfl⟩
        · exact Or.inr ⟨vF, hmem_S₂ ht hP₁ ⟨hodd₂, vF, hte.1.2⟩ vF hte.1.2, rfl⟩
      · have hcontra := hodd₃ (oddCode ℓ) (parity_oddCode ℓ)
        rw [hte.2] at hcontra
        cases hcontra
    · intro ⟨v, w⟩ he
      obtain ⟨hv, hw⟩ := hH.2.1 (v, w) he
      let vF : Fin H.n₂ := ⟨v, hv⟩
      let wF : Fin H.n₃ := ⟨w, hw⟩
      have hφ1 : φ'.eval (join3 (ℓ + 1)
          (oddCode ℓ, evenCode ℓ ⟨v, lt_of_lt_of_le hv hn₂⟩,
           evenCode ℓ ⟨w, lt_of_lt_of_le hw hn₃⟩)) = true :=
        hagree _ true (by
          rw [tripartiteToPartialDNF_partialFunction]
          exact tripartiteTableEntry_edge₂₃ H ℓ he)
      obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff _ _).mp hφ1
      rw [eval_join3_eq_and, Bool.and_eq_true, Bool.and_eq_true] at hte
      have hnP₁ : ¬P₁ t := fun hP₁ => by
        have hcontra := hP₁.1 (oddCode ℓ) (parity_oddCode ℓ)
        rw [hte.1.1] at hcontra
        cases hcontra
      rcases exists_projTerm_forall_parity_true_eval_false (hterm_odd t ht) with
        hodd₁ | hodd₂ | hodd₃
      · have hcontra := hodd₁ (oddCode ℓ) (parity_oddCode ℓ)
        rw [hte.1.1] at hcontra
        cases hcontra
      · exact Or.inl ⟨vF, hmem_S₂ ht hnP₁ ⟨hodd₂, vF, hte.1.2⟩ vF hte.1.2, rfl⟩
      · by_cases hP₂ : P₂ t
        · exact Or.inl ⟨vF, hmem_S₂ ht hnP₁ hP₂ vF hte.1.2, rfl⟩
        · exact Or.inr ⟨wF, hmem_S₃ ht hnP₁ hP₂ ⟨hodd₃, wF, hte.2⟩ wF hte.2, rfl⟩
    · intro ⟨w, u⟩ he
      obtain ⟨hw, hu⟩ := hH.2.2 (w, u) he
      let wF : Fin H.n₃ := ⟨w, hw⟩
      let uF : Fin H.n₁ := ⟨u, hu⟩
      have hφ1 : φ'.eval (join3 (ℓ + 1)
          (evenCode ℓ ⟨u, lt_of_lt_of_le hu hn₁⟩, oddCode ℓ,
           evenCode ℓ ⟨w, lt_of_lt_of_le hw hn₃⟩)) = true :=
        hagree _ true (by
          rw [tripartiteToPartialDNF_partialFunction]
          exact tripartiteTableEntry_edge₃₁ H ℓ he)
      obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff _ _).mp hφ1
      rw [eval_join3_eq_and, Bool.and_eq_true, Bool.and_eq_true] at hte
      have hnP₂ : ¬P₂ t := fun hP₂ => by
        have hcontra := hP₂.1 (oddCode ℓ) (parity_oddCode ℓ)
        rw [hte.1.2] at hcontra
        cases hcontra
      rcases exists_projTerm_forall_parity_true_eval_false (hterm_odd t ht) with
        hodd₁ | hodd₂ | hodd₃
      · exact Or.inr ⟨uF, hmem_S₁ ht ⟨hodd₁, uF, hte.1.1⟩ uF hte.1.1, rfl⟩
      · have hcontra := hodd₂ (oddCode ℓ) (parity_oddCode ℓ)
        rw [hte.1.2] at hcontra
        cases hcontra
      · by_cases hP₁ : P₁ t
        · exact Or.inr ⟨uF, hmem_S₁ ht hP₁ uF hte.1.1, rfl⟩
        · exact Or.inl ⟨wF, hmem_S₃ ht hP₁ hnP₂ ⟨hodd₃, wF, hte.2⟩ wF hte.2, rfl⟩

/-! #### Two-subdivision reduction from `VertexCover` to `PartialDNFMCSP` -/

/-- Edges of `G` with both endpoints declared and distinct. -/
def declaredNonLoopEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    G.vertices.any (fun v => v == e.1) &&
      G.vertices.any (fun v => v == e.2) &&
      !(e.1 == e.2)

private theorem mem_declaredNonLoopEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ declaredNonLoopEdges G ↔
      e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp only [declaredNonLoopEdges, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨he, ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩, hne⟩
    exact ⟨he, hu₁, hu₂, hne⟩
  · rintro ⟨he, hu₁, hu₂, hne⟩
    exact ⟨he, ⟨⟨e.1, hu₁, rfl⟩, ⟨e.2, hu₂, rfl⟩⟩, hne⟩

/-- 2-subdivision of a graph `G` into a 3-partite graph: part 1 indexes `G.distinctVertices`, and
each declared non-loop edge `e = (u, v)` at index `i` is subdivided into the 3-edge path
`(u, a_i) — (a_i, b_i) — (b_i, v)` across parts 1, 2, 3. -/
def subdivideGraph (G : Graph) : TripartiteGraph :=
  let V := G.distinctVertices
  let E₀ := declaredNonLoopEdges G
  { n₁ := V.length
    n₂ := E₀.length
    n₃ := E₀.length
    edges₁₂ := E₀.zipIdx.map fun p => (V.idxOf p.1.1, p.2)
    edges₂₃ := (List.range E₀.length).map fun i => (i, i)
    edges₃₁ := E₀.zipIdx.map fun p => (p.2, V.idxOf p.1.2) }

theorem subdivideGraph_wellFormed (G : Graph) : (subdivideGraph G).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [subdivideGraph, List.mem_map] at he
    obtain ⟨⟨ed, idx⟩, hmem, rfl⟩ := he
    have hinfo := List.mem_zipIdx hmem
    have hlt : idx < (declaredNonLoopEdges G).length := by omega
    have hget : ed = (declaredNonLoopEdges G)[idx]'hlt := by simpa using hinfo.2.2
    have hed : ed ∈ declaredNonLoopEdges G := hget ▸ List.getElem_mem hlt
    have hu : ed.1 ∈ G.distinctVertices :=
      Graph.mem_distinctVertices.mpr (mem_declaredNonLoopEdges.mp hed).2.1
    exact ⟨List.idxOf_lt_length_iff.mpr hu, hlt⟩
  · intro e he
    simp only [subdivideGraph, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact ⟨hi, hi⟩
  · intro e he
    simp only [subdivideGraph, List.mem_map] at he
    obtain ⟨⟨ed, idx⟩, hmem, rfl⟩ := he
    have hinfo := List.mem_zipIdx hmem
    have hlt : idx < (declaredNonLoopEdges G).length := by omega
    have hget : ed = (declaredNonLoopEdges G)[idx]'hlt := by simpa using hinfo.2.2
    have hed : ed ∈ declaredNonLoopEdges G := hget ▸ List.getElem_mem hlt
    have hv : ed.2 ∈ G.distinctVertices :=
      Graph.mem_distinctVertices.mpr (mem_declaredNonLoopEdges.mp hed).2.2.1
    exact ⟨hlt, List.idxOf_lt_length_iff.mpr hv⟩

/-- Exact vertex-cover equivalence for the 2-subdivision `subdivideGraph G`. -/
theorem subdivideGraph_hasCover_iff (G : Graph) (k : ℕ) :
    (subdivideGraph G).HasCover (k + (declaredNonLoopEdges G).length) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k := by
  classical
  set V := G.distinctVertices
  set E₀ := declaredNonLoopEdges G
  have hnd : V.Nodup := G.nodup_distinctVertices
  constructor
  · rintro ⟨S₁, S₂, S₃, hcov, hcard⟩
    let S₁' : Finset (Fin V.length) := S₁
    let S₂' : Finset (Fin E₀.length) := S₂
    let S₃' : Finset (Fin E₀.length) := S₃
    have hcard' : S₁'.card + S₂'.card + S₃'.card ≤ k + E₀.length := hcard
    have hunion : S₂' ∪ S₃' = Finset.univ := by
      ext j
      rw [Finset.mem_union]
      simp only [Finset.mem_univ, iff_true]
      have he : (j.val, j.val) ∈ (subdivideGraph G).edges₂₃ := by
        simp only [subdivideGraph, List.mem_map, List.mem_range]
        exact ⟨j.val, j.isLt, rfl⟩
      rcases hcov.2.1 _ he with ⟨v, hv, hveq⟩ | ⟨w, hw, hweq⟩
      · have hjv : j = v := Fin.ext hveq.symm
        exact Or.inl (hjv ▸ hv)
      · have hjw : j = w := Fin.ext hweq.symm
        exact Or.inr (hjw ▸ hw)
    have hcard₂₃ : E₀.length + (S₂' ∩ S₃').card = S₂'.card + S₃'.card := by
      have h := Finset.card_union_add_card_inter S₂' S₃'
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h
      exact h
    let S : Finset ℕ :=
      (S₁'.image fun i : Fin V.length => V[i.val]'i.isLt) ∪
      ((S₂' ∩ S₃').image fun j : Fin E₀.length => (E₀[j.val]'j.isLt).1)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
        exact Graph.mem_distinctVertices.mp (List.getElem_mem i.isLt)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact (mem_declaredNonLoopEdges.mp (List.getElem_mem j.isLt)).2.1
    · intro u hu v hv hadj
      rw [Graph.toSimpleGraph_adj] at hadj
      obtain ⟨hne, hdir⟩ := hadj
      have hcov_edge : ∀ a b, (a, b) ∈ E₀ → a ∈ S ∨ b ∈ S := by
        intro a b hab
        obtain ⟨j, hjlt, hjeq⟩ := List.mem_iff_getElem.mp hab
        let jF : Fin E₀.length := ⟨j, hjlt⟩
        have hzip : ((a, b), j) ∈ E₀.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [hjeq, hjlt]
        by_cases hj₂ : jF ∈ S₂'
        · by_cases hj₃ : jF ∈ S₃'
          · left
            refine Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨jF, Finset.mem_inter.mpr ⟨hj₂, hj₃⟩, ?_⟩)
            simp [jF, hjeq]
          · right
            have he₃₁ : (j, V.idxOf b) ∈ (subdivideGraph G).edges₃₁ := by
              simp only [subdivideGraph, List.mem_map]
              exact ⟨((a, b), j), hzip, rfl⟩
            rcases hcov.2.2 _ he₃₁ with ⟨w, hw, hweq⟩ | ⟨i, hi, hieq⟩
            · have hjw : jF = w := Fin.ext hweq.symm
              exact absurd (hjw ▸ hw) hj₃
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
              have hbV : b ∈ V :=
                Graph.mem_distinctVertices.mpr (mem_declaredNonLoopEdges.mp hab).2.2.1
              have hidx : V.idxOf b < V.length := List.idxOf_lt_length_iff.mpr hbV
              have hival : i.val = V.idxOf b := hieq
              simp only [hival, List.getElem_idxOf hidx]
        · left
          have he₁₂ : (V.idxOf a, j) ∈ (subdivideGraph G).edges₁₂ := by
            simp only [subdivideGraph, List.mem_map]
            exact ⟨((a, b), j), hzip, rfl⟩
          rcases hcov.1 _ he₁₂ with ⟨i, hi, hieq⟩ | ⟨w, hw, hweq⟩
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
            have haV : a ∈ V :=
              Graph.mem_distinctVertices.mpr (mem_declaredNonLoopEdges.mp hab).2.1
            have hidx : V.idxOf a < V.length := List.idxOf_lt_length_iff.mpr haV
            have hival : i.val = V.idxOf a := hieq
            simp only [hival, List.getElem_idxOf hidx]
          · have hjw : jF = w := Fin.ext hweq.symm
            exact absurd (hjw ▸ hw) hj₂
      rcases hdir with huv | hvu
      · exact hcov_edge u v (mem_declaredNonLoopEdges.mpr ⟨huv, hu, hv, hne⟩)
      · exact (hcov_edge v u (mem_declaredNonLoopEdges.mpr ⟨hvu, hv, hu, hne.symm⟩)).symm
    · have hS_le : S.card ≤ S₁'.card + (S₂' ∩ S₃').card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      omega
  · rintro ⟨S, hSV, hS, hcard⟩
    let S₁ : Finset (Fin V.length) := Finset.univ.filter fun i => V[i.val]'i.isLt ∈ S
    let S₂ : Finset (Fin E₀.length) := Finset.univ.filter fun j => (E₀[j.val]'j.isLt).1 ∉ S
    let S₃ : Finset (Fin E₀.length) := Finset.univ.filter fun j => (E₀[j.val]'j.isLt).1 ∈ S
    have hS₁_le : S₁.card ≤ S.card := by
      have hinj : Function.Injective (fun i : Fin V.length => V[i.val]'i.isLt) := by
        intro i₁ i₂ h
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hsub : S₁.image (fun i : Fin V.length => V[i.val]'i.isLt) ⊆ S := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp hi).2
      calc S₁.card = (S₁.image (fun i : Fin V.length => V[i.val]'i.isLt)).card :=
            (Finset.card_image_of_injective S₁ hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
    have hS₂₃ : S₂.card + S₃.card = E₀.length := by
      have hd : Disjoint S₂ S₃ := by
        rw [Finset.disjoint_left]
        intro j hj₂ hj₃
        exact (Finset.mem_filter.mp hj₂).2 (Finset.mem_filter.mp hj₃).2
      have hu : S₂ ∪ S₃ = Finset.univ := by
        ext j
        simp only [S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em' _
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    refine ⟨S₁, S₂, S₃, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      simp only [subdivideGraph, List.mem_map] at he
      obtain ⟨⟨ed, idx⟩, hzip, rfl⟩ := he
      have hinfo := List.mem_zipIdx hzip
      have hlt : idx < E₀.length := by simpa only [E₀, Nat.zero_add] using hinfo.2.1
      have hget : E₀[idx]'hlt = ed := by simpa only [E₀, Nat.sub_zero] using hinfo.2.2.symm
      by_cases hu : ed.1 ∈ S
      · left
        have hed : ed ∈ E₀ := hget ▸ List.getElem_mem hlt
        have huV : ed.1 ∈ V :=
          Graph.mem_distinctVertices.mpr (mem_declaredNonLoopEdges.mp hed).2.1
        have hidx : V.idxOf ed.1 < V.length := List.idxOf_lt_length_iff.mpr huV
        refine ⟨⟨V.idxOf ed.1, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa only [List.getElem_idxOf hidx] using hu
      · right
        refine ⟨⟨idx, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa only [hget] using hu
    · intro e he
      simp only [subdivideGraph, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      by_cases hu : (E₀[i]'hi).1 ∈ S
      · exact Or.inr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · exact Or.inl ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    · intro e he
      simp only [subdivideGraph, List.mem_map] at he
      obtain ⟨⟨ed, idx⟩, hzip, rfl⟩ := he
      have hinfo := List.mem_zipIdx hzip
      have hlt : idx < E₀.length := by simpa only [E₀, Nat.zero_add] using hinfo.2.1
      have hget : E₀[idx]'hlt = ed := by simpa only [E₀, Nat.sub_zero] using hinfo.2.2.symm
      by_cases hu : ed.1 ∈ S
      · left
        refine ⟨⟨idx, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa only [hget] using hu
      · right
        have hed : ed ∈ E₀ := hget ▸ List.getElem_mem hlt
        obtain ⟨hedE, huG, hvG, hne⟩ := mem_declaredNonLoopEdges.mp hed
        have hadj : G.toSimpleGraph.Adj ed.1 ed.2 :=
          Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl hedE⟩
        have hv : ed.2 ∈ S := (hS ed.1 huG ed.2 hvG hadj).resolve_left hu
        have hvV : ed.2 ∈ V := Graph.mem_distinctVertices.mpr hvG
        have hidx : V.idxOf ed.2 < V.length := List.idxOf_lt_length_iff.mpr hvV
        refine ⟨⟨V.idxOf ed.2, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa only [List.getElem_idxOf hidx] using hv
    · change S₁.card + S₂.card + S₃.card ≤ k + E₀.length
      omega

/-- Fixed no-instance of `PartialDNFMCSP`: constant `true` on `1` variable with threshold `0`. -/
private def partialDNFNoFallback : Instance :=
  ⟨1, ![some true, some true], 0⟩

private theorem partialDNFNoFallback_not_mem : partialDNFNoFallback ∉ PartialDNFMCSP := by
  rw [mem_PartialDNFMCSP_iff]
  rintro ⟨φ, hlen, hagree⟩
  have hnil : φ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  subst hnil
  have h0 : DNF.eval (fun _ => false) ([] : DNF (Fin 1)) = true :=
    hagree (fun _ => false) true (by
      change partialDNFNoFallback.table (BitString.equivFin 1 (fun _ => false)) = some true
      have hidx : (BitString.equivFin 1 (fun _ => false) : ℕ) = 0 := by
        rw [BitString.val_equivFin_eq_ofBits]; rfl
      have hfin : BitString.equivFin 1 (fun _ => false) = 0 := Fin.ext hidx
      rw [hfin]
      rfl)
  cases h0

/-- **Deterministic polynomial-time reduction from `VertexCover` to `PartialDNFMCSP`** on full
partial truth tables (`PartialMCSP.Instance`): if `x.k ≤ |distinctVertices|`, apply the
2-subdivision `subdivideGraph` followed by the 3-block parity-subcube reduction
`tripartiteToPartialDNF`; otherwise return the fixed no-instance `partialDNFNoFallback`. -/
def vertexCoverToPartialDNF (x : VertexCoverInstance) : Instance :=
  let V := x.graph.distinctVertices
  let E₀ := declaredNonLoopEdges x.graph
  if x.k ≤ V.length then
    tripartiteToPartialDNF (subdivideGraph x.graph) (min V.length x.k + E₀.length)
  else
    partialDNFNoFallback

/-- **Exact correctness of `vertexCoverToPartialDNF`:**
`vertexCoverToPartialDNF x ∈ PartialDNFMCSP ↔ x ∈ VertexCover`. -/
theorem vertexCoverToPartialDNF_mem_iff (x : VertexCoverInstance) :
    vertexCoverToPartialDNF x ∈ PartialDNFMCSP ↔ x ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices]
  dsimp only [vertexCoverToPartialDNF]
  split_ifs with hk
  · rw [Nat.min_eq_right hk, ← tripartiteToPartialDNF_mem_iff (subdivideGraph_wellFormed x.graph),
      subdivideGraph_hasCover_iff]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  · exact ⟨fun h => absurd h partialDNFNoFallback_not_mem, fun h => absurd h.1 hk⟩

/-! #### Polynomial-time computability of `vertexCoverToPartialDNF` -/

/-- Parity of the binary expansion of a natural number. -/
private def natParity (q : ℕ) : Bool :=
  q.bits.foldl bne false

private theorem natParity_eq_parity {b q : ℕ} (hq : q < 2 ^ b) :
    natParity q = parity b ((BitString.equivFin b).symm ⟨q, hq⟩) := by
  induction q using Nat.binaryRec' generalizing b with
  | zero =>
    have hfun : (BitString.equivFin b).symm ⟨0, hq⟩ = fun _ => false := by
      ext i
      simp [BitString.equivFin_symm_apply]
    rw [hfun, natParity, parity, parityOn_eq_sum]
    exact (Finset.sum_const_zero (s := Finset.univ)).symm
  | bit c n h ih =>
    cases b with
    | zero =>
      have hne : Nat.bit c n ≠ 0 := by
        intro h0
        rw [Nat.bit_val] at h0
        cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at h0
        · exact Bool.false_ne_true (h (by omega))
        · omega
      omega
    | succ b =>
      have hn : n < 2 ^ b := by
        rw [Nat.bit_val, Nat.pow_succ'] at hq
        cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at hq <;> omega
      have hfold (a : Bool) (l : List Bool) : l.foldl bne a = (a ^^ l.foldl bne false) := by
        induction l generalizing a with
        | nil => cases a <;> rfl
        | cons x xs ihs =>
          rw [List.foldl_cons, List.foldl_cons, Bool.false_bne, ihs, ihs x]
          cases a <;> cases x <;> cases List.foldl bne false xs <;> rfl
      rw [natParity, Nat.bits_append_bit n c h, List.foldl_cons, Bool.false_bne, hfold,
        ← natParity, ih hn]
      conv_rhs => rw [parity, parityOn_eq_sum, Fin.sum_univ_succ, Bool.add_eq_xor]
      congr 1
      · rw [BitString.equivFin_symm_apply]
        change c = (Nat.bit c n).testBit 0
        rw [Nat.testBit_zero, Nat.bit_val]
        cases c <;> simp
      · rw [parity, parityOn_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [BitString.equivFin_symm_apply, BitString.equivFin_symm_apply]
        change n.testBit i.val = (Nat.bit c n).testBit (i.val + 1)
        rw [Nat.testBit_succ, Nat.bit_val]
        have hdiv : (2 * n + c.toNat) / 2 = n := by
          cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
        rw [hdiv]

/-- Executable list enumerating `(tripartiteToPartialDNF H k).table` directly from `H`. -/
private def tripartiteTableList (H : TripartiteGraph) : List (Option Bool) :=
  let M := max (max H.n₁ H.n₂) (max H.n₃ 1)
  let powL := 2 ^ Nat.clog 2 M
  let powB := 2 * powL
  let powB2 := powB * powB
  let total := powB2 * powB
  (List.range total).map fun z =>
    let q₁ := z % powB
    let q₂ := (z / powB) % powB
    let q₃ := z / powB2
    let p₁ := natParity q₁
    let p₂ := natParity q₂
    let p₃ := natParity q₃
    if p₁ && p₂ && p₃ then
      some false
    else if !p₁ && !p₂ && (q₃ == 1) &&
        H.edges₁₂.any (fun e => e == (q₁ % powL, q₂ % powL)) then
      some true
    else if (q₁ == 1) && !p₂ && !p₃ &&
        H.edges₂₃.any (fun e => e == (q₂ % powL, q₃ % powL)) then
      some true
    else if !p₁ && (q₂ == 1) && !p₃ &&
        H.edges₃₁.any (fun e => e == (q₃ % powL, q₁ % powL)) then
      some true
    else
      none

private theorem ofFn_tripartiteToPartialDNF_table (H : TripartiteGraph) (k : ℕ) :
    List.ofFn (tripartiteToPartialDNF H k).table = tripartiteTableList H := by
  set M := max (max H.n₁ H.n₂) (max H.n₃ 1)
  set ℓ := Nat.clog 2 M
  set powL := 2 ^ ℓ
  set powB := 2 * powL
  set powB2 := powB * powB
  have hpowB : powB = 2 ^ (ℓ + 1) := by rw [Nat.pow_succ']
  have hpowB2 : powB2 = 2 ^ (2 * (ℓ + 1)) := by
    rw [show powB2 = powB * powB from rfl, hpowB, ← Nat.pow_add, two_mul]
  have htotal : powB2 * powB = 2 ^ (3 * (ℓ + 1)) := by
    rw [hpowB2, hpowB, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  refine List.ext_getElem ?_ fun z hz₁ hz₂ => ?_
  · simp only [tripartiteToPartialDNF, tripartiteTableList, List.length_ofFn, List.length_map,
      List.length_range]
    exact htotal.symm
  · have hz : z < 2 ^ (3 * (ℓ + 1)) := by
      simpa only [tripartiteToPartialDNF, List.length_ofFn] using hz₁
    have hz_tot : z < powB2 * powB := htotal ▸ hz
    simp only [List.getElem_ofFn, tripartiteTableList, List.getElem_map, List.getElem_range]
    dsimp only [tripartiteToPartialDNF]
    set q₁ := z % powB
    set q₂ := (z / powB) % powB
    set q₃ := z / powB2
    have hq₁ : q₁ < 2 ^ (ℓ + 1) := hpowB ▸ Nat.mod_lt z (by positivity)
    have hq₂ : q₂ < 2 ^ (ℓ + 1) := hpowB ▸ Nat.mod_lt (z / powB) (by positivity)
    have hq₃ : q₃ < 2 ^ (ℓ + 1) := by
      rw [← hpowB]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [Nat.mul_comm] using hz_tot)
    have hsplit : split3 (ℓ + 1) ((BitString.equivFin (3 * (ℓ + 1))).symm ⟨z, hz⟩) =
        ((BitString.equivFin (ℓ + 1)).symm ⟨q₁, hq₁⟩,
         (BitString.equivFin (ℓ + 1)).symm ⟨q₂, hq₂⟩,
         (BitString.equivFin (ℓ + 1)).symm ⟨q₃, hq₃⟩) := by
      refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
      · simp only [split3, BitString.equivFin_symm_apply, q₁, hpowB, Nat.testBit_mod_two_pow,
          j.isLt, decide_true, Bool.true_and]
      · simp only [split3, BitString.equivFin_symm_apply, q₂, hpowB, Nat.testBit_mod_two_pow,
          Nat.testBit_div_two_pow, j.isLt, decide_true, Bool.true_and]
        rw [Nat.add_comm]
      · simp only [split3, BitString.equivFin_symm_apply, q₃, hpowB2, Nat.testBit_div_two_pow]
        rw [Nat.add_comm]
    rw [hsplit]
    have hpar₁ : natParity q₁ = parity (ℓ + 1) ((BitString.equivFin (ℓ + 1)).symm ⟨q₁, hq₁⟩) :=
      natParity_eq_parity hq₁
    have hpar₂ : natParity q₂ = parity (ℓ + 1) ((BitString.equivFin (ℓ + 1)).symm ⟨q₂, hq₂⟩) :=
      natParity_eq_parity hq₂
    have hpar₃ : natParity q₃ = parity (ℓ + 1) ((BitString.equivFin (ℓ + 1)).symm ⟨q₃, hq₃⟩) :=
      natParity_eq_parity hq₃
    have hodd_eq {q : ℕ} (hq : q < 2 ^ (ℓ + 1)) :
        (q == 1) = decide ((BitString.equivFin (ℓ + 1)).symm ⟨q, hq⟩ = oddCode ℓ) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, oddCode,
        (BitString.equivFin (ℓ + 1)).symm.injective.eq_iff, Fin.ext_iff]
    have hlow_eq {q : ℕ} (hq : q < 2 ^ (ℓ + 1)) :
        (lowIdx ℓ ((BitString.equivFin (ℓ + 1)).symm ⟨q, hq⟩) : ℕ) = q % powL := by
      have hfun : (fun j : Fin ℓ => ((BitString.equivFin (ℓ + 1)).symm ⟨q, hq⟩) j.castSucc) =
          (BitString.equivFin ℓ).symm ⟨q % powL, Nat.mod_lt q (by positivity)⟩ := by
        ext j
        simp only [BitString.equivFin_symm_apply, powL, Nat.testBit_mod_two_pow, j.isLt,
          decide_true, Bool.true_and]
        rfl
      rw [lowIdx, hfun, Equiv.apply_symm_apply]
    have hany_eq (L : List (ℕ × ℕ)) (p : ℕ × ℕ) :
        L.any (fun e => e == p) = decide (p ∈ L) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
      simp only [beq_iff_eq]
      exact ⟨fun ⟨e, he, h⟩ => h ▸ he, fun hp => ⟨p, hp, rfl⟩⟩
    unfold tripartiteTableEntry
    rw [← hpar₁, ← hpar₂, ← hpar₃, hlow_eq hq₁, hlow_eq hq₂, hlow_eq hq₃,
      ← hodd_eq hq₁, ← hodd_eq hq₂, ← hodd_eq hq₃, hany_eq, hany_eq, hany_eq]

private def vertexCoverToPartialDNFRaw (x : VertexCoverInstance) : List (Option Bool) × ℕ :=
  let V := x.graph.distinctVertices
  let E₀ := declaredNonLoopEdges x.graph
  if decide (x.k ≤ V.length) then
    (tripartiteTableList (subdivideGraph x.graph), min V.length x.k + E₀.length)
  else
    ([some true, some true], 0)

private theorem toRaw_vertexCoverToPartialDNF (x : VertexCoverInstance) :
    toRaw (vertexCoverToPartialDNF x) = vertexCoverToPartialDNFRaw x := by
  dsimp only [vertexCoverToPartialDNF, vertexCoverToPartialDNFRaw]
  simp only [decide_eq_true_eq]
  split_ifs with h₁
  · rw [toRaw_apply, ofFn_tripartiteToPartialDNF_table]
    rfl
  · simp only [toRaw_apply, partialDNFNoFallback, Prod.mk.injEq, and_true]
    rfl

section PartialDNFHardnessPolyTime

attribute [local irreducible] ComputableInPolyTime

private theorem computableInPolyTime_natParity :
    ComputableInPolyTime natParity encUnary encBool := by
  have hbits : ComputableInPolyTime Nat.bits encUnary encBits :=
    ComputableInPolyTime.natBits.comp ComputableInPolyTime.unary_to_binary
  have hstep : ComputableInPolyTime (fun p : Bool × Bool => p.1 != p.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  unfold natParity
  exact ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBool)
    hbits (ComputableInPolyTime.const false) hstep (B := fun _ => 1)
    (PolyBounded.const 1) (fun _ _ _ => by simp)

private theorem computableInPolyTime_declaredNonLoopEdges :
    ComputableInPolyTime declaredNonLoopEdges encGraph (encList (encPair encNat encNat)) := by
  have hfst := ComputableInPolyTime.fst encGraph (encPair encNat encNat)
  have hsnd := ComputableInPolyTime.snd encGraph (encPair encNat encNat)
  have hV : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.vertices)
      (encPair encGraph (encPair encNat encNat)) (encList encNat) :=
    encGraph_vertices_polyTime hfst
  have hfst₂ := ComputableInPolyTime.fst (encPair encGraph (encPair encNat encNat)) encNat
  have hsnd₂ := ComputableInPolyTime.snd (encPair encGraph (encPair encNat encNat)) encNat
  have he₁ : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1)
      (encPair encGraph (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hsnd
  have he₂ : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2)
      (encPair encGraph (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hsnd
  have hm₁ : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => p.1.vertices.any fun v => v == p.2.1)
      (encPair encGraph (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.anyWithInput hV (ComputableInPolyTime.beq hsnd₂ (he₁.comp hfst₂))
  have hm₂ : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => p.1.vertices.any fun v => v == p.2.2)
      (encPair encGraph (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.anyWithInput hV (ComputableInPolyTime.beq hsnd₂ (he₂.comp hfst₂))
  have hne : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => !(p.2.1 == p.2.2))
      (encPair encGraph (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq he₁ he₂)
  unfold declaredNonLoopEdges
  exact ComputableInPolyTime.filterWithInput
    (encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph)))
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hm₁ hm₂) hne)

private theorem computableInPolyTime_tripartiteTableList_subdivide :
    ComputableInPolyTime (fun G : Graph => tripartiteTableList (subdivideGraph G))
      encGraph encTable := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hE : ComputableInPolyTime declaredNonLoopEdges encGraph
      (encList (encPair encNat encNat)) :=
    computableInPolyTime_declaredNonLoopEdges
  have hn₁ : ComputableInPolyTime (fun G : Graph => (subdivideGraph G).n₁) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hn₂ : ComputableInPolyTime (fun G : Graph => (subdivideGraph G).n₂) encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hn₃ : ComputableInPolyTime (fun G : Graph => (subdivideGraph G).n₃) encGraph encUnary := hn₂
  have hzip : ComputableInPolyTime (fun G : Graph => (declaredNonLoopEdges G).zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hE
  have hz_fst := ComputableInPolyTime.fst encGraph (encPair (encPair encNat encNat) encUnary)
  have hz_snd := ComputableInPolyTime.snd encGraph (encPair (encPair encNat encNat) encUnary)
  have he₁₂ : ComputableInPolyTime (fun G : Graph => (subdivideGraph G).edges₁₂)
      encGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput hzip
      ((ComputableInPolyTime.idxOfWithInput (hV.comp hz_fst)
        ((ComputableInPolyTime.fst encNat encNat).comp
          ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp hz_snd))).prod
        ((ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp hz_snd))
  have he₂₃ : ComputableInPolyTime (fun G : Graph => (subdivideGraph G).edges₂₃)
      encGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn₂)
      ((ComputableInPolyTime.snd encGraph encUnary).prod
        (ComputableInPolyTime.snd encGraph encUnary))
  have he₃₁ : ComputableInPolyTime (fun G : Graph => (subdivideGraph G).edges₃₁)
      encGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput hzip
      (((ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp hz_snd).prod
        (ComputableInPolyTime.idxOfWithInput (hV.comp hz_fst)
          ((ComputableInPolyTime.snd encNat encNat).comp
            ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp hz_snd))))
  have hM : ComputableInPolyTime
      (fun G : Graph => max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
        (max (subdivideGraph G).n₃ 1))
      encGraph encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (hn₁.prod hn₂)).prod
        (ComputableInPolyTime.unary_max.comp (hn₃.prod (ComputableInPolyTime.const 1))))
  have hpowL : ComputableInPolyTime
      (fun G : Graph => 2 ^ Nat.clog 2
        (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
          (max (subdivideGraph G).n₃ 1)))
      encGraph encUnary :=
    ComputableInPolyTime.unary_pow_clog_const hM 2 2
  have hpowB : ComputableInPolyTime
      (fun G : Graph => 2 * 2 ^ Nat.clog 2
        (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
          (max (subdivideGraph G).n₃ 1)))
      encGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hpowL
  have hpowB2 : ComputableInPolyTime
      (fun G : Graph =>
        (2 * 2 ^ Nat.clog 2
          (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
            (max (subdivideGraph G).n₃ 1))) *
        (2 * 2 ^ Nat.clog 2
          (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
            (max (subdivideGraph G).n₃ 1))))
      encGraph encUnary :=
    ComputableInPolyTime.unary_mul' hpowB hpowB
  have htotal : ComputableInPolyTime
      (fun G : Graph =>
        ((2 * 2 ^ Nat.clog 2
          (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
            (max (subdivideGraph G).n₃ 1))) *
         (2 * 2 ^ Nat.clog 2
          (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
            (max (subdivideGraph G).n₃ 1)))) *
        (2 * 2 ^ Nat.clog 2
          (max (max (subdivideGraph G).n₁ (subdivideGraph G).n₂)
            (max (subdivideGraph G).n₃ 1))))
      encGraph encUnary :=
    ComputableInPolyTime.unary_mul' hpowB2 hpowB
  have hfst := ComputableInPolyTime.fst encGraph encUnary
  have hsnd := ComputableInPolyTime.snd encGraph encUnary
  have hq₁ := ComputableInPolyTime.unary_mod' hsnd (hpowB.comp hfst)
  have hq₂ := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_div' hsnd (hpowB.comp hfst)) (hpowB.comp hfst)
  have hq₃ := ComputableInPolyTime.unary_div' hsnd (hpowB2.comp hfst)
  have hp₁ := computableInPolyTime_natParity.comp hq₁
  have hp₂ := computableInPolyTime_natParity.comp hq₂
  have hp₃ := computableInPolyTime_natParity.comp hq₃
  have hl₁ := ComputableInPolyTime.unary_mod' hq₁ (hpowL.comp hfst)
  have hl₂ := ComputableInPolyTime.unary_mod' hq₂ (hpowL.comp hfst)
  have hl₃ := ComputableInPolyTime.unary_mod' hq₃ (hpowL.comp hfst)
  have he_fst := ComputableInPolyTime.fst (encPair encGraph encUnary) (encPair encUnary encUnary)
  have he_snd := ComputableInPolyTime.snd (encPair encGraph encUnary) (encPair encUnary encUnary)
  have hmem₁₂ := ComputableInPolyTime.anyWithInput
    (test := fun (q : Graph × ℕ) (e : ℕ × ℕ) =>
      let powL := 2 ^ Nat.clog 2
        (max (max (subdivideGraph q.1).n₁ (subdivideGraph q.1).n₂)
          (max (subdivideGraph q.1).n₃ 1))
      let powB := 2 * powL
      e == (q.2 % powB % powL, q.2 / powB % powB % powL))
    (he₁₂.comp hfst)
    (ComputableInPolyTime.beq he_snd ((hl₁.comp he_fst).prod (hl₂.comp he_fst)))
  have hmem₂₃ := ComputableInPolyTime.anyWithInput
    (test := fun (q : Graph × ℕ) (e : ℕ × ℕ) =>
      let powL := 2 ^ Nat.clog 2
        (max (max (subdivideGraph q.1).n₁ (subdivideGraph q.1).n₂)
          (max (subdivideGraph q.1).n₃ 1))
      let powB := 2 * powL
      let powB2 := powB * powB
      e == (q.2 / powB % powB % powL, q.2 / powB2 % powL))
    (he₂₃.comp hfst)
    (ComputableInPolyTime.beq he_snd ((hl₂.comp he_fst).prod (hl₃.comp he_fst)))
  have hmem₃₁ := ComputableInPolyTime.anyWithInput
    (test := fun (q : Graph × ℕ) (e : ℕ × ℕ) =>
      let powL := 2 ^ Nat.clog 2
        (max (max (subdivideGraph q.1).n₁ (subdivideGraph q.1).n₂)
          (max (subdivideGraph q.1).n₃ 1))
      let powB := 2 * powL
      let powB2 := powB * powB
      e == (q.2 / powB2 % powL, q.2 % powB % powL))
    (he₃₁.comp hfst)
    (ComputableInPolyTime.beq he_snd ((hl₃.comp he_fst).prod (hl₁.comp he_fst)))
  have hcond0 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hp₁ hp₂) hp₃
  have hcond1 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp hp₁)
        (ComputableInPolyTime.bool_not.comp hp₂))
      (ComputableInPolyTime.beq hq₃ (ComputableInPolyTime.const 1)))
    hmem₁₂
  have hcond2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq hq₁ (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.bool_not.comp hp₂))
      (ComputableInPolyTime.bool_not.comp hp₃))
    hmem₂₃
  have hcond3 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp hp₁)
        (ComputableInPolyTime.beq hq₂ (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.bool_not.comp hp₃))
    hmem₃₁
  have hbody : ComputableInPolyTime _ (encPair encGraph encUnary) (encOption encBool) :=
    ComputableInPolyTime.ite hcond0
      (ComputableInPolyTime.const (encOut := encOption encBool) (some false))
      (ComputableInPolyTime.ite hcond1
        (ComputableInPolyTime.const (encOut := encOption encBool) (some true))
        (ComputableInPolyTime.ite hcond2
          (ComputableInPolyTime.const (encOut := encOption encBool) (some true))
          (ComputableInPolyTime.ite hcond3
            (ComputableInPolyTime.const (encOut := encOption encBool) (some true))
            (ComputableInPolyTime.const (encOut := encOption encBool) none))))
  unfold tripartiteTableList
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' htotal) hbody

/-- `vertexCoverToPartialDNF` is computable in polynomial time into `PartialMCSP.enc` (unary
threshold). -/
theorem computableInPolyTime_vertexCoverToPartialDNF :
    ComputableInPolyTime vertexCoverToPartialDNF encVertexCoverInstance enc := by
  have hG : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime
      (ComputableInPolyTime.id' (encIn := encVertexCoverInstance))
  have hk : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime
      (ComputableInPolyTime.id' (encIn := encVertexCoverInstance))
  have hVlen : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp
      Graph.computableInPolyTime_distinctVertices).comp hG
  have hElen : ComputableInPolyTime
      (fun x : VertexCoverInstance => (declaredNonLoopEdges x.graph).length)
      encVertexCoverInstance encUnary :=
    ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      computableInPolyTime_declaredNonLoopEdges).comp hG
  have hle : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_le' hk (ComputableInPolyTime.unary_to_binary.comp hVlen)
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance => min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.binary_min_unary' hVlen hk
  have hthr : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        min x.graph.distinctVertices.length x.k + (declaredNonLoopEdges x.graph).length)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hmin hElen
  have htab : ComputableInPolyTime
      (fun x : VertexCoverInstance => tripartiteTableList (subdivideGraph x.graph))
      encVertexCoverInstance encTable :=
    computableInPolyTime_tripartiteTableList_subdivide.comp hG
  have hraw : ComputableInPolyTime vertexCoverToPartialDNFRaw encVertexCoverInstance
      (encPair encTable encUnary) := by
    unfold vertexCoverToPartialDNFRaw
    exact ComputableInPolyTime.ite hle (htab.prod hthr)
      (ComputableInPolyTime.const ([some true, some true], 0))
  exact hraw.of_enc_eq fun x => by
    simp only [enc, Function.Embedding.trans_apply, toRaw_vertexCoverToPartialDNF]

/-- `vertexCoverToPartialDNF` is computable in polynomial time into `PartialMCSP.encBinary`
(binary threshold). -/
theorem computableInPolyTime_vertexCoverToPartialDNF_encBinary :
    ComputableInPolyTime vertexCoverToPartialDNF encVertexCoverInstance encBinary :=
  computableInPolyTime_id_enc_encBinary.comp computableInPolyTime_vertexCoverToPartialDNF

end PartialDNFHardnessPolyTime

/-- **`VertexCover` reduces in deterministic polynomial time to `PartialDNFMCSP`** under
`PartialMCSP.enc` (unary threshold). -/
theorem polyTimeReducible_VertexCover_PartialDNFMCSP :
    PolyTimeReducible encVertexCoverInstance enc VertexCover PartialDNFMCSP :=
  ⟨vertexCoverToPartialDNF, computableInPolyTime_vertexCoverToPartialDNF,
    fun x => (vertexCoverToPartialDNF_mem_iff x).symm⟩

/-- **`VertexCover` reduces in deterministic polynomial time to `PartialDNFMCSP`** under
`PartialMCSP.encBinary` (binary threshold). -/
theorem polyTimeReducible_VertexCover_PartialDNFMCSP_encBinary :
    PolyTimeReducible encVertexCoverInstance encBinary VertexCover PartialDNFMCSP :=
  ⟨vertexCoverToPartialDNF, computableInPolyTime_vertexCoverToPartialDNF_encBinary,
    fun x => (vertexCoverToPartialDNF_mem_iff x).symm⟩

/-- **`PartialDNFMCSP` is `NP`-hard** under `PartialMCSP.enc` (unary threshold). -/
theorem PartialDNFMCSP_npHard : NPHard enc PartialDNFMCSP :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_PartialDNFMCSP

/-- **`PartialDNFMCSP` is `NP`-complete** under `PartialMCSP.enc` (unary threshold). -/
theorem PartialDNFMCSP_npComplete : NPComplete enc PartialDNFMCSP :=
  ⟨PartialDNFMCSP_mem_NP, PartialDNFMCSP_npHard⟩

/-- **`PartialDNFMCSP` is `NP`-hard** under `PartialMCSP.encBinary` (binary threshold). -/
theorem PartialDNFMCSP_npHard_encBinary : NPHard encBinary PartialDNFMCSP :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_PartialDNFMCSP_encBinary

/-- **`PartialDNFMCSP` is `NP`-complete** under `PartialMCSP.encBinary` (binary threshold). -/
theorem PartialDNFMCSP_npComplete_encBinary : NPComplete encBinary PartialDNFMCSP :=
  ⟨PartialDNFMCSP_mem_NP_encBinary, PartialDNFMCSP_npHard_encBinary⟩

/-- **`SetCover` reduces in deterministic polynomial time to `PartialDNFMCSP`** under
`PartialMCSP.enc` (unary threshold). -/
theorem polyTimeReducible_SetCover_PartialDNFMCSP :
    PolyTimeReducible (encPair encSetSystem encNat) enc SetCover PartialDNFMCSP :=
  PartialDNFMCSP_npHard (encPair encSetSystem encNat) SetCover SetCover_mem_NP

/-- **`SetCover` reduces in deterministic polynomial time to `PartialDNFMCSP`** under
`PartialMCSP.encBinary` (binary threshold). -/
theorem polyTimeReducible_SetCover_PartialDNFMCSP_encBinary :
    PolyTimeReducible (encPair encSetSystem encNat) encBinary SetCover PartialDNFMCSP :=
  PartialDNFMCSP_npHard_encBinary (encPair encSetSystem encNat) SetCover SetCover_mem_NP

/-! ### Randomized reductions from `SetCover` and `GapSetCover` to general `PartialMCSP` -/

/-- `GapSetCoverFn r` reduces deterministically via the identity map to the exact decision problem
`SetCover` (viewed as a promise problem). -/
private theorem polyTimeReducible_GapSetCoverFn_SetCover (r : SetSystem → ℝ) :
    PromiseProblem.PolyTimeReducible (encPair encSetSystem encNat) (encPair encSetSystem encNat)
      (GapSetCoverFn r) (PromiseProblem.ofSet SetCover) := by
  refine ⟨id, ComputableInPolyTime.id', fun p hp => ?_, fun p hp => ?_⟩
  · rcases p with ⟨S, k⟩
    rw [mem_yes_GapSetCoverFn] at hp
    obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hp.1
    change (S, k) ∈ SetCover
    rw [mem_SetCover_iff]
    exact ⟨C, hC, hcard.le.trans hp.2⟩
  · rcases p with ⟨S, k⟩
    rw [mem_no_GapSetCoverFn] at hp
    change (S, k) ∉ SetCover
    rw [mem_SetCover_iff]
    rintro ⟨C, hC, hcard⟩
    have hopt : S.optCoverSize ≤ k := (SetSystem.optCoverSize_le hC).trans hcard
    have hopt' : (S.optCoverSize : ℝ) ≤ (k : ℝ) := by exact_mod_cast hopt
    linarith

/-- **`SetCover` reduces to general `PartialMCSP`** by a polynomial-time randomized reduction with
one-sided error under `PartialMCSP.enc` (unary threshold). -/
theorem rpReducible_SetCover_PartialMCSP :
    PromiseProblem.RPReducible (encPair encSetSystem encNat) enc
      (PromiseProblem.ofSet SetCover) (PromiseProblem.ofSet PartialMCSP) :=
  rpHard SetCover SetCover_mem_NP

/-- **`SetCover` reduces to general `PartialMCSP`** by a polynomial-time randomized reduction with
one-sided error under `PartialMCSP.encBinary` (binary threshold). -/
theorem rpReducible_SetCover_PartialMCSP_encBinary :
    PromiseProblem.RPReducible (encPair encSetSystem encNat) encBinary
      (PromiseProblem.ofSet SetCover) (PromiseProblem.ofSet PartialMCSP) :=
  rpHard_encBinary SetCover SetCover_mem_NP

/-- **`GapSetCoverFn r` reduces to general `PartialMCSP`** by a polynomial-time randomized
reduction with one-sided error under `PartialMCSP.enc`. -/
theorem rpReducible_GapSetCoverFn_PartialMCSP (r : SetSystem → ℝ) :
    PromiseProblem.RPReducible (encPair encSetSystem encNat) enc
      (GapSetCoverFn r) (PromiseProblem.ofSet PartialMCSP) :=
  (polyTimeReducible_GapSetCoverFn_SetCover r).trans_rpReducible rpReducible_SetCover_PartialMCSP

/-- **`GapSetCover c` reduces to general `PartialMCSP`** by a polynomial-time randomized reduction
with one-sided error under `PartialMCSP.enc`. -/
theorem rpReducible_GapSetCover_PartialMCSP (c : ℝ) :
    PromiseProblem.RPReducible (encPair encSetSystem encNat) enc
      (GapSetCover c) (PromiseProblem.ofSet PartialMCSP) :=
  rpReducible_GapSetCoverFn_PartialMCSP (fun _ => c)

/-- **`GapSetCover c` reduces to general `PartialMCSP`** by a polynomial-time randomized reduction
with one-sided error under `PartialMCSP.encBinary`. -/
theorem rpReducible_GapSetCover_PartialMCSP_encBinary (c : ℝ) :
    PromiseProblem.RPReducible (encPair encSetSystem encNat) encBinary
      (GapSetCover c) (PromiseProblem.ofSet PartialMCSP) :=
  (polyTimeReducible_GapSetCoverFn_SetCover (fun _ => c)).trans_rpReducible
    rpReducible_SetCover_PartialMCSP_encBinary

/-! ### Concrete non-vacuity witness theorems -/

/-- Two-element ground set `[0, 1]` covered by two disjoint singletons `[[0], [1]]`. -/
def exampleSetSystem : SetSystem :=
  ⟨[0, 1], [[0], [1]]⟩

theorem exampleSetSystem_coverable : exampleSetSystem.Coverable := by
  refine ⟨Finset.univ, fun u hu => ?_⟩
  simp only [exampleSetSystem, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨⟨0, by simp [exampleSetSystem]⟩, Finset.mem_univ _, by simp [exampleSetSystem]⟩
  · exact ⟨⟨1, by simp [exampleSetSystem]⟩, Finset.mem_univ _, by simp [exampleSetSystem]⟩

/-- `(exampleSetSystem, 2) ∈ SetCover` (two sets cover both elements). -/
theorem exampleSetSystem_mem_SetCover_two : (exampleSetSystem, 2) ∈ SetCover := by
  rw [mem_SetCover_iff]
  refine ⟨Finset.univ, fun u hu => ?_, ?_⟩
  · simp only [exampleSetSystem, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨⟨0, by simp [exampleSetSystem]⟩, Finset.mem_univ _, by simp [exampleSetSystem]⟩
    · exact ⟨⟨1, by simp [exampleSetSystem]⟩, Finset.mem_univ _, by simp [exampleSetSystem]⟩
  · rw [Finset.card_univ, Fintype.card_fin]
    simp [exampleSetSystem]

/-- `(exampleSetSystem, 1) ∉ SetCover` (no single set covers both `0` and `1`). -/
theorem exampleSetSystem_not_mem_SetCover_one : (exampleSetSystem, 1) ∉ SetCover := by
  rw [mem_SetCover_iff]
  rintro ⟨C, hC, hcard⟩
  obtain ⟨j₀, hj₀, h0⟩ := hC 0 (by simp [exampleSetSystem])
  obtain ⟨j₁, hj₁, h1⟩ := hC 1 (by simp [exampleSetSystem])
  have hne : j₀ ≠ j₁ := by
    rintro rfl
    rcases j₀ with ⟨_ | _ | k, hlt⟩
    · simp [exampleSetSystem] at h1
    · simp [exampleSetSystem] at h0
    · simp [exampleSetSystem] at hlt
  have h2 : 2 ≤ C.card := by
    have hsub : ({j₀, j₁} : Finset _) ⊆ C := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  omega

/-- Sharp circuit-size witness for `setCoverPartialInstance`: `setCoverPartialInstance` on
`exampleSetSystem` belongs to `PartialMCSP` at cover size `2` (circuit threshold `1`) and does not
belong at cover size `1` (circuit threshold `0`). -/
theorem exampleSetSystem_partialMCSP_sharp :
    setCoverPartialInstance exampleSetSystem 2 ∈ PartialMCSP ∧
    setCoverPartialInstance exampleSetSystem 1 ∉ PartialMCSP := by
  have hne : exampleSetSystem.ground ≠ [] := by simp [exampleSetSystem]
  refine ⟨(setCoverPartialInstance_mem_iff exampleSetSystem_coverable hne (by omega)).mp
      exampleSetSystem_mem_SetCover_two,
    fun h => exampleSetSystem_not_mem_SetCover_one
      ((setCoverPartialInstance_mem_iff exampleSetSystem_coverable hne (by omega)).mpr h)⟩

/-- Sharp witness for `setCoverToSuccinct`: `setCoverToSuccinct (exampleSetSystem, 2) ∈
SuccinctMCSP` while `setCoverToSuccinct (exampleSetSystem, 1) ∉ SuccinctMCSP`. -/
theorem exampleSetSystem_succinctMCSP_sharp :
    setCoverToSuccinct (exampleSetSystem, 2) ∈ SuccinctMCSP ∧
    setCoverToSuccinct (exampleSetSystem, 1) ∉ SuccinctMCSP :=
  ⟨(setCoverToSuccinct_mem_iff _).mp exampleSetSystem_mem_SetCover_two,
    fun h => exampleSetSystem_not_mem_SetCover_one ((setCoverToSuccinct_mem_iff _).mpr h)⟩

/-- Two-variable parity (XOR) partial truth table with DNF term threshold `s`. -/
def xorPartialInstance (s : ℕ) : Instance :=
  ⟨2, ![some false, some true, some true, some false], s⟩

/-- Sharp DNF-size witness: two-variable XOR requires exactly 2 DNF terms. -/
theorem xorPartialInstance_sharp :
    xorPartialInstance 2 ∈ PartialDNFMCSP ∧ xorPartialInstance 1 ∉ PartialDNFMCSP := by
  constructor
  · rw [mem_PartialDNFMCSP_iff]
    change ∃ φ : DNF (Fin 2), φ.length ≤ 2 ∧
      ∀ y : BitString 2, ∀ b : Bool, (xorPartialInstance 2).partialFunction y = some b →
        φ.eval y = b
    refine ⟨[[(0, true), (1, false)], [(0, false), (1, true)]], le_rfl, fun y b hy => ?_⟩
    have hval : (xorPartialInstance 2).table (BitString.equivFin 2 y) = some b := hy
    rcases hy0 : y 0 <;> rcases hy1 : y 1
    · have hidx : BitString.equivFin 2 y = 0 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; simp [Nat.ofBits, Fin.foldr_succ, hy0, hy1])
      rw [hidx] at hval; cases hval
      simp [DNF.eval, Term.eval, Literal.eval, hy0, hy1]
    · have hidx : BitString.equivFin 2 y = 2 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; simp [Nat.ofBits, Fin.foldr_succ, hy0, hy1])
      rw [hidx] at hval; cases hval
      simp [DNF.eval, Term.eval, Literal.eval, hy0, hy1]
    · have hidx : BitString.equivFin 2 y = 1 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; simp [Nat.ofBits, Fin.foldr_succ, hy0, hy1])
      rw [hidx] at hval; cases hval
      simp [DNF.eval, Term.eval, Literal.eval, hy0, hy1]
    · have hidx : BitString.equivFin 2 y = 3 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; simp [Nat.ofBits, Fin.foldr_succ, hy0, hy1])
      rw [hidx] at hval; cases hval
      simp [DNF.eval, Term.eval, Literal.eval, hy0, hy1]
  · rw [mem_PartialDNFMCSP_iff]
    change ¬∃ φ : DNF (Fin 2), φ.length ≤ 1 ∧
      ∀ y : BitString 2, ∀ b : Bool, (xorPartialInstance 1).partialFunction y = some b →
        φ.eval y = b
    rintro ⟨φ, hlen, hagree⟩
    let y00 : BitString 2 := fun _ => false
    let y10 : BitString 2 := ![true, false]
    let y01 : BitString 2 := ![false, true]
    have h00 : φ.eval y00 = false := hagree y00 false (by
      change (xorPartialInstance 1).table (BitString.equivFin 2 y00) = some false
      have hidx : BitString.equivFin 2 y00 = 0 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; rfl)
      rw [hidx]; rfl)
    have h10 : φ.eval y10 = true := hagree y10 true (by
      change (xorPartialInstance 1).table (BitString.equivFin 2 y10) = some true
      have hidx : BitString.equivFin 2 y10 = 1 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; rfl)
      rw [hidx]; rfl)
    have h01 : φ.eval y01 = true := hagree y01 true (by
      change (xorPartialInstance 1).table (BitString.equivFin 2 y01) = some true
      have hidx : BitString.equivFin 2 y01 = 2 := Fin.ext (by
        rw [BitString.val_equivFin_eq_ofBits]; rfl)
      rw [hidx]; rfl)
    rcases φ with _ | ⟨t, _ | ⟨_, _⟩⟩
    · cases h10
    · simp only [DNF.eval_cons, DNF.eval_nil, Bool.or_false] at h00 h10 h01
      have hall : ∀ l ∈ t, False := by
        intro ⟨v, pol⟩ hl
        have h1 := (Term.eval_eq_true_iff y10 t).mp h10 (v, pol) hl
        have h2 := (Term.eval_eq_true_iff y01 t).mp h01 (v, pol) hl
        fin_cases v
        · change true = pol at h1
          change false = pol at h2
          rw [← h1] at h2
          cases h2
        · change false = pol at h1
          change true = pol at h2
          rw [← h1] at h2
          cases h2
      have ht00 : t.eval y00 = true :=
        (Term.eval_eq_true_iff y00 t).mpr fun l hl => (hall l hl).elim
      rw [ht00] at h00
      cases h00
    · simp at hlen

/-- Single-edge graph `K₂` on vertices `[0, 1]` for testing `vertexCoverToPartialDNF`. -/
def exampleEdgeGraph : Graph :=
  ⟨[0, 1], [(0, 1)]⟩

/-- Sharp witness for `vertexCoverToPartialDNF`: `K₂` has a vertex cover of size `1` but not `0`,
so its reduced `PartialDNFMCSP` instance separates threshold `1` from `0`. -/
theorem exampleEdgeGraph_vertexCoverToPartialDNF_sharp :
    vertexCoverToPartialDNF ⟨exampleEdgeGraph, 1⟩ ∈ PartialDNFMCSP ∧
    vertexCoverToPartialDNF ⟨exampleEdgeGraph, 0⟩ ∉ PartialDNFMCSP := by
  rw [vertexCoverToPartialDNF_mem_iff, vertexCoverToPartialDNF_mem_iff,
    mem_VertexCover_iff_mk, mem_VertexCover_iff_mk]
  constructor
  · refine ⟨{0}, fun v hv => by simp [exampleEdgeGraph, Finset.mem_singleton.mp hv],
      fun u _ v _ hadj => ?_, by simp⟩
    rw [Graph.toSimpleGraph_adj] at hadj
    simp only [exampleEdgeGraph, List.mem_singleton, Prod.mk.injEq] at hadj
    rcases hadj.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Finset.mem_singleton_self 0)
    · exact Or.inr (Finset.mem_singleton_self 0)
  · rintro ⟨S, -, hS, hcard⟩
    have h0 : S = ∅ := Finset.card_eq_zero.mp hcard
    subst h0
    have hadj : exampleEdgeGraph.toSimpleGraph.Adj 0 1 :=
      Graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl (by simp [exampleEdgeGraph])⟩
    have hcov := hS 0 (by simp [exampleEdgeGraph]) 1 (by simp [exampleEdgeGraph]) hadj
    simp at hcov

end PartialMCSP

end Cslib
