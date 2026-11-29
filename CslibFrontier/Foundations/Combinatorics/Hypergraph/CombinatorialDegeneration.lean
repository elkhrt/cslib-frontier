/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import CslibFrontier.Foundations.Combinatorics.Hypergraph.DirectedShannonCapacity
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Logic.Relation

/-!
# Combinatorial Degenerations and Acyclic Sets in Directed Hypergraphs

This module develops combinatorial degenerations for subsets of `k`-tuples, the associated
hypergraph capacity lower bound `Θ(H) ≥ β(H)`, the integer linear programming characterization of
`β(H)`, the acyclic set method, and the full-capacity characterization for finite directed graphs.

## Main definitions

* `CslibFrontier.Combinatorics.IsCombDegen`: combinatorial degeneration `Ψ ⊵ Φ` via integer weights.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.IsCombDegenSubset`,
  `CslibFrontier.Combinatorics.DirectedUniformHypergraph.betaParam`: diagonal degeneration subsets
  and the parameter `β(H)`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.IsILPFeasible`,
  `CslibFrontier.Combinatorics.DirectedUniformHypergraph.ilpMaxVal`: integer linear program
  formulation of `β(H)`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.assocDigraph`,
  `CslibFrontier.Combinatorics.DirectedUniformHypergraph.induce`,
  `CslibFrontier.Combinatorics.DirectedUniformHypergraph.IsAcyclicSet`: associated digraph,
  induced subhypergraph, and acyclic vertex sets.

## Main results

* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.card_pow_div_le_indepNum_strongPow`:
  `α(H^{⊠ n}) ≥ |S|^n / (n + 1)^{|S|}` for any combinatorial degeneration subset `S`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.card_le_shannonCapacity_of_combDegen`:
  `|S| ≤ Θ(H)`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.exists_ilpMaxVal_eq_betaParam`:
  equivalence of `β(H)` and the integer linear program optimum for large `M`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.card_le_shannonCapacity_of_isAcyclicSet`:
  `|A| ≤ Θ(H)` for any acyclic set `A`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.shannonCapacity_eq_card_iff_combDegen`:
  a finite directed graph satisfies `Θ(G) = |V|` iff `G` admits a combinatorial degeneration on `V`.
-/

namespace CslibFrontier.Combinatorics

open Filter Topology BigOperators

/-- `Φ` is a *combinatorial degeneration* of `Ψ` if `Φ ⊆ Ψ` and there exist integer weight
functions `u i : I i → ℤ` summing to `0` on `Φ` and strictly positive on `Ψ \ Φ`. -/
@[expose] public def IsCombDegen {k : ℕ} {I : Fin k → Type*}
    (Ψ Φ : Set (∀ i : Fin k, I i)) : Prop :=
  Φ ⊆ Ψ ∧ ∃ u : ∀ i : Fin k, I i → ℤ,
    (∀ x ∈ Φ, ∑ i : Fin k, u i (x i) = 0) ∧
    (∀ x ∈ Ψ \ Φ, 0 < ∑ i : Fin k, u i (x i))

/-- The diagonal embedding `{(v, …, v) : v ∈ S}` of a vertex subset `S ⊆ V` into `Fin k → V`. -/
@[expose] public def diagSet (k : ℕ) {V : Type*} (S : Set V) : Set (Fin k → V) :=
  (fun v _ => v) '' S

namespace DirectedUniformHypergraph

variable {k : ℕ} {V : Type*}

/-- A subset `S ⊆ V` admits a combinatorial degeneration in `H` if
`IsCombDegen H.support (diagSet k S)`. -/
@[expose] public def IsCombDegenSubset (H : DirectedUniformHypergraph k V) (S : Set V) : Prop :=
  IsCombDegen H.support (diagSet k S)

/-- Characterization of `IsCombDegenSubset` via weights on the induced subhypergraph `H[S]`. -/
public theorem isCombDegenSubset_of_induced [Finite V] (hk : 1 ≤ k)
    (H : DirectedUniformHypergraph k V) (S : Set V)
    (u : Fin k → V → ℤ)
    (hdiag : ∀ v ∈ S, ∑ i : Fin k, u i v = 0)
    (hedge : ∀ e ∈ H.edges, (∀ i : Fin k, e i ∈ S) → 0 < ∑ i : Fin k, u i (e i)) :
    H.IsCombDegenSubset S := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact H.const_mem_support v
  let B : ℤ := ↑((Finset.univ : Finset (Fin k × V)).sup fun p => (u p.1 p.2).natAbs)
  have hB : ∀ i v, -B ≤ u i v := by
    intro i v
    have h1 : (u i v).natAbs ≤ (Finset.univ : Finset (Fin k × V)).sup
        fun p => (u p.1 p.2).natAbs :=
      Finset.le_sup (f := fun p : Fin k × V => (u p.1 p.2).natAbs) (Finset.mem_univ (i, v))
    have h2 : -(u i v).natAbs ≤ u i v := by
      have := neg_le_abs (u i v)
      omega
    linarith [Int.ofNat_le.mpr h1]
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  let M : ℤ := (k : ℤ) * B + 1
  have hM : 0 < M := by positivity
  let w : Fin k → V → ℤ := fun i v => if v ∈ S then u i v else M
  have hw_ge : ∀ i v, -B ≤ w i v := by
    intro i v
    dsimp [w]
    split_ifs
    · exact hB i v
    · linarith
  refine ⟨w, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    simpa [w, hv] using hdiag v hv
  · rintro e ⟨heSupp, heNot⟩
    rcases heSupp with heEdge | ⟨v, hv⟩
    · by_cases hall : ∀ i : Fin k, e i ∈ S
      · have : ∑ i : Fin k, w i (e i) = ∑ i : Fin k, u i (e i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [w, hall i]
        rw [this]
        exact hedge e heEdge hall
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hsplit : ∑ i : Fin k, w i (e i) =
            w i₀ (e i₀) + ∑ i ∈ Finset.univ.erase i₀, w i (e i) :=
          (Finset.add_sum_erase Finset.univ (fun i => w i (e i)) (Finset.mem_univ i₀)).symm
        rw [hsplit]
        have hw0 : w i₀ (e i₀) = M := by simp [w, hi₀]
        have hrest : ((Finset.univ.erase i₀).card : ℤ) * (-B) ≤
            ∑ i ∈ Finset.univ.erase i₀, w i (e i) := by
          calc ((Finset.univ.erase i₀).card : ℤ) * (-B)
              = ∑ _i ∈ Finset.univ.erase i₀, (-B) := by simp [Finset.sum_const]
            _ ≤ ∑ i ∈ Finset.univ.erase i₀, w i (e i) :=
              Finset.sum_le_sum fun i _ => hw_ge i (e i)
        have hcard : (Finset.univ.erase i₀).card = k - 1 := by
          simp [Finset.card_erase_of_mem]
        rw [hcard] at hrest
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk
        rw [hk1] at hrest
        linarith
    · have heq : e = fun _ => v := funext hv
      subst heq
      have hvS : v ∉ S := fun hmem => heNot ⟨v, hmem, rfl⟩
      have hsum : ∑ i : Fin k, w i v = (k : ℤ) * M := by
        simp [w, hvS, Finset.sum_const]
      rw [hsum]
      have hkpos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
      exact mul_pos hkpos hM

/-- If `H.IsCombDegenSubset S`, then `α(H^{⊠ n}) ≥ |S|^n / (n + 1)^{|S|}` for all `n : ℕ`. -/
public theorem card_pow_div_le_indepNum_strongPow [Finite V]
    (H : DirectedUniformHypergraph k V) (S : Finset V)
    (hdeg : H.IsCombDegenSubset (S : Set V)) (n : ℕ) :
    ((S.card : ℝ) ^ n) / ((n + 1 : ℝ) ^ S.card) ≤ ((H.strongPow n).indepNum : ℝ) := by
  classical
  obtain ⟨-, u, hzero, hpos⟩ := hdeg
  let Words : Finset (Fin n → V) := Fintype.piFinset fun _ : Fin n => S
  have hWords_card : Words.card = S.card ^ n := by
    simp [Words]
  let Types : Finset (S → Fin (n + 1)) := Finset.univ
  have hTypes_card : Types.card = (n + 1) ^ S.card := by
    simp [Types, Fintype.card_fin]
  let typeOf : (Fin n → V) → (S → Fin (n + 1)) := fun x s =>
    ⟨(Finset.univ.filter fun j : Fin n => x j = s.1).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩
  have hTypes_ne : Types.Nonempty := by
    refine ⟨fun _ => ⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
  have hmul_le : (Types.card : ℝ) * (((S.card : ℝ) ^ n) / ((n + 1 : ℝ) ^ S.card)) ≤
      (Words.card : ℝ) := by
    rw [hTypes_card, hWords_card]
    have hden : (0 : ℝ) < ((n + 1 : ℝ) ^ S.card) := by positivity
    push_cast
    rw [mul_div_cancel₀ _ hden.ne']
  obtain ⟨T, -, hT⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Words) (t := Types) (f := typeOf)
    (fun _ _ => Finset.mem_univ _) hTypes_ne
    (by simpa only [nsmul_eq_mul] using hmul_le)
  let I : Finset (Fin n → V) := Words.filter fun x => typeOf x = T
  have hI_indep : (H.strongPow n).IsIndepSet (I : Set (Fin n → V)) := by
    intro e he
    by_contra hall
    push Not at hall
    have hmemW : ∀ i : Fin k, e i ∈ Words := fun i => (Finset.mem_filter.mp (hall i)).1
    have htype : ∀ i : Fin k, typeOf (e i) = T := fun i => (Finset.mem_filter.mp (hall i)).2
    have hsum_zero : ∑ j : Fin n, ∑ i : Fin k, u i (e i j) = 0 := by
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin k, ∑ j : Fin n, u i (e i j) =
          ∑ s : S, ((T s : ℕ) : ℤ) * u i s.1 := by
        intro i
        have hmemS : ∀ j : Fin n, e i j ∈ S := fun j =>
          (Fintype.mem_piFinset.mp (hmemW i)) j
        have hfib : ∑ j : Fin n, u i (e i j) =
            ∑ s ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin n => e i j = s), u i (e i j) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => e i j)
            (fun j _ => hmemS j)]
        rw [hfib, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin n => e i j = s.1), u i (e i j) =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin n => e i j = s.1), u i s.1 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.mp hj).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        congr 2
        have := congrFun (htype i) s
        exact congrArg (fun a : Fin (n + 1) => (a : ℕ)) this
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.mul_sum]
      have hz := hzero (fun _ => s.1) ⟨s.1, s.2, rfl⟩
      rw [hz, mul_zero]
    have hnonneg : ∀ j : Fin n, 0 ≤ ∑ i : Fin k, u i (e i j) := by
      intro j
      rcases he.1 j with hjE | ⟨v, hv⟩
      · have hnot : (fun i => e i j) ∉ diagSet k (S : Set V) := by
          rintro ⟨w, -, hw⟩
          have hw' : (fun _ : Fin k => w) = (fun i => e i j) := hw
          rw [← hw'] at hjE
          exact H.const_not_mem_edges w hjE
        exact (hpos _ ⟨Or.inl hjE, hnot⟩).le
      · have hval : ∑ i : Fin k, u i (e i j) = ∑ i : Fin k, u i v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show e i j = v from hv i]
        rw [hval]
        by_cases hvS : v ∈ (S : Set V)
        · exact (hzero _ ⟨v, hvS, rfl⟩).ge
        · have hnot : (fun _ : Fin k => v) ∉ diagSet k (S : Set V) := by
            rintro ⟨w, hwS, hw⟩
            have : w = v := by
              obtain ⟨j₀, hj₀⟩ := he.2
              by_cases hk0 : k = 0
              · subst hk0
                obtain ⟨a, _, -⟩ := H.loopless _ hj₀
                exact Fin.elim0 a
              · exact congrFun hw ⟨0, Nat.pos_of_ne_zero hk0⟩
            exact hvS (this ▸ hwS)
          exact (hpos _ ⟨H.const_mem_support v, hnot⟩).le
    obtain ⟨j₀, hj₀⟩ := he.2
    have hstrict : 0 < ∑ i : Fin k, u i (e i j₀) := by
      have hnot : (fun i => e i j₀) ∉ diagSet k (S : Set V) := by
        rintro ⟨w, -, hw⟩
        have hw' : (fun _ : Fin k => w) = (fun i => e i j₀) := hw
        rw [← hw'] at hj₀
        exact H.const_not_mem_edges w hj₀
      exact hpos _ ⟨Or.inl hj₀, hnot⟩
    have hsum_pos : 0 < ∑ j : Fin n, ∑ i : Fin k, u i (e i j) :=
      Finset.sum_pos' (fun j _ => hnonneg j) ⟨j₀, Finset.mem_univ j₀, hstrict⟩
    linarith
  calc ((S.card : ℝ) ^ n) / ((n + 1 : ℝ) ^ S.card)
      ≤ (I.card : ℝ) := hT
    _ ≤ ((H.strongPow n).indepNum : ℝ) := Nat.cast_le.mpr (card_le_indepNum hI_indep)

private lemma tendsto_add_two_rpow_inv_succ :
    Tendsto (fun n : ℕ => ((n + 2 : ℝ) ^ ((n + 1 : ℝ)⁻¹))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n + 2 : ℝ)) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun n : ℕ => ((n + 2 : ℝ) / (n + 1 : ℝ))) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at this
      refine this.congr fun n => ?_
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hmul := h2.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr fun n => ?_
    have hpos2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hpos2]
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun n => ?_
  have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  simp only [Function.comp_apply, Real.rpow_def_of_pos hpos, div_eq_mul_inv]

/-- Combinatorial degeneration lower bound for Shannon capacity: if `H.support` admits a
combinatorial degeneration to the diagonal on `S`, then `Θ(H) ≥ |S|`. -/
public theorem card_le_shannonCapacity_of_combDegen [Finite V]
    (H : DirectedUniformHypergraph k V) (S : Finset V)
    (hdeg : H.IsCombDegenSubset (S : Set V)) :
    (S.card : ℝ) ≤ H.shannonCapacity := by
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero]
    exact H.shannonCapacity_nonneg
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hlim : Tendsto
      (fun n : ℕ => (S.card : ℝ) / (((n + 2 : ℝ) ^ ((n + 1 : ℝ)⁻¹)) ^ S.card))
      atTop (𝓝 (S.card : ℝ)) := by
    have hden : Tendsto (fun n : ℕ => ((n + 2 : ℝ) ^ ((n + 1 : ℝ)⁻¹)) ^ S.card) atTop (𝓝 1) := by
      simpa using tendsto_add_two_rpow_inv_succ.pow S.card
    have hd : Tendsto (fun n : ℕ => (S.card : ℝ) / (((n + 2 : ℝ) ^ ((n + 1 : ℝ)⁻¹)) ^ S.card))
        atTop (𝓝 ((S.card : ℝ) / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    simpa only [div_one] using hd
  refine le_of_tendsto_of_tendsto' hlim H.tendsto_shannonCapacity fun n => ?_
  have hbound : ((S.card : ℝ) ^ (n + 1)) / ((n + 2 : ℝ) ^ S.card) ≤
      ((H.strongPow (n + 1)).indepNum : ℝ) := by
    have hb := H.card_pow_div_le_indepNum_strongPow S hdeg (n + 1)
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rwa [hcast] at hb
  have hden_pos : (0 : ℝ) < ((n + 2 : ℝ) ^ S.card) := by positivity
  have hroot : (((S.card : ℝ) ^ (n + 1)) / ((n + 2 : ℝ) ^ S.card)) ^ ((n + 1 : ℝ)⁻¹) ≤
      ((H.strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹) := by
    gcongr
  refine le_trans ?_ hroot
  rw [Real.div_rpow (by positivity) (by positivity)]
  have hpow_left : ((S.card : ℝ) ^ (n + 1)) ^ ((n + 1 : ℝ)⁻¹) = (S.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSpos.le,
      Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [hpow_left]
  have heq : (((n + 2 : ℝ) ^ S.card) ^ ((n + 1 : ℝ)⁻¹)) =
      ((n + 2 : ℝ) ^ ((n + 1 : ℝ)⁻¹)) ^ S.card := by
    rw [← Real.rpow_natCast (n + 2 : ℝ) S.card,
      ← Real.rpow_mul (by positivity),
      mul_comm (S.card : ℝ),
      Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [heq]

/-- `β(H)` is the maximum size of a subset `S ⊆ V` admitting a combinatorial degeneration in `H`. -/
@[expose] public noncomputable def betaParam
    (H : DirectedUniformHypergraph k V) : ℕ :=
  sSup {s : ℕ | ∃ S : Finset V, H.IsCombDegenSubset (S : Set V) ∧ S.card = s}

public lemma bddAbove_betaParam_set [Finite V] (H : DirectedUniformHypergraph k V) :
    BddAbove {s : ℕ | ∃ S : Finset V, H.IsCombDegenSubset (S : Set V) ∧ S.card = s} := by
  let _ := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro s ⟨S, -, rfl⟩
  exact S.card_le_univ

public lemma card_le_betaParam [Finite V] {H : DirectedUniformHypergraph k V} {S : Finset V}
    (hS : H.IsCombDegenSubset (S : Set V)) : S.card ≤ H.betaParam :=
  le_csSup (bddAbove_betaParam_set H) ⟨S, hS, rfl⟩

public lemma exists_combDegenSubset_card_eq_betaParam [Finite V]
    (H : DirectedUniformHypergraph k V) (hk : 1 ≤ k) :
    ∃ S : Finset V, H.IsCombDegenSubset (S : Set V) ∧ S.card = H.betaParam := by
  have hempty : H.IsCombDegenSubset ((∅ : Finset V) : Set V) := by
    refine isCombDegenSubset_of_induced hk H ((∅ : Finset V) : Set V)
      (fun _ _ => 0) (by simp) ?_
    intro e _ hall
    exfalso
    have h0 := hall ⟨0, hk⟩
    exact (Finset.notMem_empty _) (Finset.mem_coe.mp h0)
  have hne : {s : ℕ | ∃ S : Finset V, H.IsCombDegenSubset (S : Set V) ∧ S.card = s}.Nonempty :=
    ⟨0, ∅, hempty, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_betaParam_set H)

/-- `β(H) ≤ Θ(H)` for every finite directed `k`-uniform hypergraph with `k ≥ 1`. -/
public theorem betaParam_le_shannonCapacity [Finite V] (H : DirectedUniformHypergraph k V)
    (hk : 1 ≤ k) : (H.betaParam : ℝ) ≤ H.shannonCapacity := by
  obtain ⟨S, hS, hcard⟩ := exists_combDegenSubset_card_eq_betaParam H hk
  rw [← hcard]
  exact card_le_shannonCapacity_of_combDegen H S hS

private lemma Iso.isCombDegenSubset_image {W : Type*} {G : DirectedUniformHypergraph k V}
    {H : DirectedUniformHypergraph k W} (iso : G.Iso H) {S : Set V}
    (hS : G.IsCombDegenSubset S) : H.IsCombDegenSubset (iso.toEquiv '' S) := by
  obtain ⟨-, u, hzero, hpos⟩ := hS
  refine ⟨?_, fun i w => u i (iso.toEquiv.symm w), ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact H.const_mem_support w
  · rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    simpa using hzero (fun _ => v) ⟨v, hv, rfl⟩
  · rintro e ⟨heSupp, heNot⟩
    have hpreSupp : (iso.toEquiv.symm ∘ e) ∈ G.support := by
      rcases heSupp with heE | ⟨w, hw⟩
      · left
        rw [← iso.map_mem_edges_iff]
        have : iso.toEquiv ∘ (iso.toEquiv.symm ∘ e) = e := by ext i; simp
        rwa [this]
      · exact Or.inr ⟨iso.toEquiv.symm w, fun i => congrArg iso.toEquiv.symm (hw i)⟩
    have hpreNot : (iso.toEquiv.symm ∘ e) ∉ diagSet k S := by
      rintro ⟨v, hv, heq⟩
      apply heNot
      refine ⟨iso.toEquiv v, ⟨v, hv, rfl⟩, ?_⟩
      ext i
      have h1 := congrFun heq i
      have h2 := congrArg iso.toEquiv h1
      simpa using h2
    exact hpos (iso.toEquiv.symm ∘ e) ⟨hpreSupp, hpreNot⟩

private lemma Iso.betaParam_le {W : Type*} [Finite V] [Finite W]
    {G : DirectedUniformHypergraph k V} {H : DirectedUniformHypergraph k W}
    (iso : G.Iso H) (hk : 1 ≤ k) : G.betaParam ≤ H.betaParam := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_combDegenSubset_card_eq_betaParam G hk
  have himg : H.IsCombDegenSubset ((S.image iso.toEquiv : Finset W) : Set W) := by
    rw [Finset.coe_image]
    exact iso.isCombDegenSubset_image hS
  rw [← hcard, ← Finset.card_image_of_injective S iso.toEquiv.injective]
  exact card_le_betaParam himg

/-- Isomorphic finite hypergraphs have equal combinatorial degeneration parameter `β`. -/
public theorem Iso.betaParam_eq {W : Type*} [Finite V] [Finite W]
    {G : DirectedUniformHypergraph k V} {H : DirectedUniformHypergraph k W}
    (iso : G.Iso H) (hk : 1 ≤ k) : G.betaParam = H.betaParam :=
  le_antisymm (iso.betaParam_le hk) (iso.symm.betaParam_le hk)

/-- Feasibility predicate for the integer linear program characterizing `β(H)` with big-`M` bound
`M : ℕ`. -/
@[expose] public def IsILPFeasible (H : DirectedUniformHypergraph k V) (M : ℕ)
    (t : V → ℤ) (u : Fin k → V → ℤ) : Prop :=
  (∀ v : V, t v = 0 ∨ t v = 1) ∧
  (∀ e ∈ H.edges, 1 ≤ ∑ i : Fin k, u i (e i)) ∧
  (∀ v : V, 1 - t v ≤ ∑ i : Fin k, u i v ∧ ∑ i : Fin k, u i v ≤ (M : ℤ) * (1 - t v))

/-- Maximum objective value of the integer linear program for `β(H)` with parameter `M`. -/
@[expose] public noncomputable def ilpMaxVal [Fintype V] (H : DirectedUniformHypergraph k V)
    (M : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ (t : V → ℤ) (u : Fin k → V → ℤ),
    H.IsILPFeasible M t u ∧ (∑ v : V, t v) = (s : ℤ)}

/-- Every feasible solution of the integer linear program yields a combinatorial degeneration of
size `∑ v, t v`. -/
public theorem ilpFeasible_imp_combDegen [Fintype V] {H : DirectedUniformHypergraph k V} {M : ℕ}
    {t : V → ℤ} {u : Fin k → V → ℤ} (hfeas : H.IsILPFeasible M t u) :
    let S : Finset V := Finset.univ.filter fun v => t v = 1
    H.IsCombDegenSubset (S : Set V) ∧ (S.card : ℤ) = ∑ v : V, t v := by
  classical
  obtain ⟨ht, hedge, hdiag⟩ := hfeas
  let S : Finset V := Finset.univ.filter fun v => t v = 1
  refine ⟨⟨?_, u, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact H.const_mem_support v
  · rintro _ ⟨v, hv, rfl⟩
    have hv1 : t v = 1 := (Finset.mem_filter.mp hv).2
    have ⟨h1, h2⟩ := hdiag v
    rw [hv1] at h1 h2
    linarith
  · rintro e ⟨heSupp, heNot⟩
    rcases heSupp with heEdge | ⟨v, hv⟩
    · linarith [hedge e heEdge]
    · have heq : e = fun _ => v := funext hv
      subst heq
      have hv0 : t v = 0 := by
        rcases ht v with h0 | h1
        · exact h0
        · exact absurd ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩, rfl⟩ heNot
      have ⟨h1, _⟩ := hdiag v
      rw [hv0] at h1
      linarith
  · have hsum : ∑ v : V, t v = ∑ v ∈ S, (1 : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      · intro v _ hvnot
        rcases ht v with h0 | h1
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩) hvnot
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For sufficiently large `M`, the integer linear program optimum equals `β(H)`. -/
public theorem exists_ilpMaxVal_eq_betaParam [Fintype V] (H : DirectedUniformHypergraph k V)
    (hk : 1 ≤ k) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → H.ilpMaxVal M = H.betaParam := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_combDegenSubset_card_eq_betaParam H hk
  obtain ⟨-, u, hzero, hpos⟩ := hS
  let M₀ : ℕ := (Finset.univ : Finset V).sup fun v => (∑ i : Fin k, u i v).toNat
  refine ⟨M₀, fun M hM => le_antisymm ?_ ?_⟩
  · refine csSup_le' ?_
    rintro s ⟨t, u', hfeas, hsum⟩
    have ⟨hdeg, hcard⟩ := ilpFeasible_imp_combDegen hfeas
    have hseq : (Finset.univ.filter fun v => t v = 1).card = s := by omega
    rw [← hseq]
    exact card_le_betaParam hdeg
  · rw [← hScard]
    refine le_csSup ?_ ?_
    · refine ⟨Fintype.card V, ?_⟩
      rintro s ⟨t, u', hfeas, hsum⟩
      have ⟨_, hcard⟩ := ilpFeasible_imp_combDegen hfeas
      have hle := (Finset.univ.filter fun v => t v = 1).card_le_univ
      omega
    · let t : V → ℤ := fun v => if v ∈ S then 1 else 0
      refine ⟨t, u, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro v; dsimp [t]; split_ifs <;> simp
      · intro e he
        have hnot : e ∉ diagSet k (S : Set V) := by
          rintro ⟨v, -, rfl⟩
          exact H.const_not_mem_edges v he
        linarith [hpos e ⟨Or.inl he, hnot⟩]
      · intro v
        by_cases hv : v ∈ S
        · have hz := hzero (fun _ => v) ⟨v, hv, rfl⟩
          simp [t, hv, hz]
        · have hnot : (fun _ : Fin k => v) ∉ diagSet k (S : Set V) := by
            rintro ⟨w, hwS, hw⟩
            have : w = v := congrFun hw ⟨0, hk⟩
            exact hv (this ▸ hwS)
          have hp := hpos (fun _ => v) ⟨H.const_mem_support v, hnot⟩
          have hleM₀ : ∑ i : Fin k, u i v ≤ (M₀ : ℤ) := by
            have h1 : (∑ i : Fin k, u i v).toNat ≤ M₀ :=
              Finset.le_sup (f := fun v : V => (∑ i : Fin k, u i v).toNat) (Finset.mem_univ v)
            have h2 : ∑ i : Fin k, u i v = ↑(∑ i : Fin k, u i v).toNat :=
              (Int.toNat_of_nonneg hp.le).symm
            rw [h2]
            exact Int.ofNat_le.mpr h1
          have hleM : (M₀ : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
          simp only [t, hv, ↓reduceIte, sub_zero, mul_one]
          exact ⟨by linarith, le_trans hleM₀ hleM⟩
      · simp [t]

/-- Associated digraph of a directed `k`-uniform hypergraph (`k ≥ 2`): `(a, b)` is an edge iff
some hyperedge begins with `(a, b)`. -/
@[expose] public def assocDigraph (hk : 2 ≤ k) (H : DirectedUniformHypergraph k V) : Digraph V where
  Adj a b := ∃ e ∈ H.edges, e ⟨0, by omega⟩ = a ∧ e ⟨1, by omega⟩ = b

/-- Induced subhypergraph `H[A]` on a vertex subset `A ⊆ V`. -/
@[expose] public def induce (H : DirectedUniformHypergraph k V) (A : Set V) :
    DirectedUniformHypergraph k A where
  edges := {e | (Subtype.val ∘ e) ∈ H.edges}
  loopless := fun e he => by
    obtain ⟨i, j, hij⟩ := H.loopless _ he
    exact ⟨i, j, fun h => hij (congrArg Subtype.val h)⟩

/-- A subset `A ⊆ V` is an *acyclic set* of `H` if the associated digraph of `H[A]` has no
directed cycle. -/
@[expose] public def IsAcyclicSet (hk : 2 ≤ k) (H : DirectedUniformHypergraph k V) (A : Set V) :
    Prop :=
  ∀ a : A, ¬ Relation.TransGen ((H.induce A).assocDigraph hk).Adj a a

private lemma exists_topological_order {α : Type*} [Finite α] {r : α → α → Prop}
    (hacyc : ∀ a : α, ¬ Relation.TransGen r a a) :
    ∃ f : α → ℕ, ∀ a b : α, r a b → f a < f b := by
  classical
  let _ := Fintype.ofFinite α
  refine ⟨fun a => (Finset.univ.filter fun x => Relation.TransGen r x a).card, ?_⟩
  intro a b hab
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, Relation.TransGen.tail hx.2 hab⟩
  · intro heq
    have ha_in : a ∈ Finset.univ.filter fun x => Relation.TransGen r x b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.TransGen.single hab⟩
    rw [← heq, Finset.mem_filter] at ha_in
    exact hacyc a ha_in.2

/-- Every acyclic set `A` of `H` yields a combinatorial degeneration on `A`. -/
public theorem isCombDegenSubset_of_isAcyclicSet [Finite V] (hk : 2 ≤ k)
    (H : DirectedUniformHypergraph k V) (A : Set V) (hA : H.IsAcyclicSet hk A) :
    H.IsCombDegenSubset A := by
  classical
  obtain ⟨f, hf⟩ := exists_topological_order hA
  let g : V → ℤ := fun v => if hv : v ∈ A then (f ⟨v, hv⟩ : ℤ) else 0
  let u : Fin k → V → ℤ := fun i v =>
    if i.1 = 0 then -g v else if i.1 = 1 then g v else 0
  refine isCombDegenSubset_of_induced (by omega) H A u ?_ ?_
  · intro v _
    have hsplit : ∑ i : Fin k, u i v =
        u ⟨0, by omega⟩ v + u ⟨1, by omega⟩ v +
        ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, u i v := by
      have h0 := Finset.add_sum_erase Finset.univ (fun i => u i v)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      have h1mem : (⟨1, by omega⟩ : Fin k) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      have h1 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) (fun i => u i v) h1mem
      linarith
    rw [hsplit]
    have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, u i v = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
      simp [u, hi0, hi1]
    rw [hrest, add_zero]
    simp [u]
  · intro e he hall
    have hsplit : ∑ i : Fin k, u i (e i) =
        u ⟨0, by omega⟩ (e ⟨0, by omega⟩) + u ⟨1, by omega⟩ (e ⟨1, by omega⟩) +
        ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, u i (e i) := by
      have h0 := Finset.add_sum_erase Finset.univ (fun i => u i (e i))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      have h1mem : (⟨1, by omega⟩ : Fin k) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      have h1 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) (fun i => u i (e i)) h1mem
      linarith
    rw [hsplit]
    have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, u i (e i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
      simp [u, hi0, hi1]
    rw [hrest, add_zero]
    have hadj : ((H.induce A).assocDigraph hk).Adj
        ⟨e ⟨0, by omega⟩, hall _⟩ ⟨e ⟨1, by omega⟩, hall _⟩ :=
      ⟨fun i => ⟨e i, hall i⟩, he, rfl, rfl⟩
    have hlt := hf _ _ hadj
    simp only [u, ↓reduceIte, Nat.one_ne_zero, g, hall ⟨0, by omega⟩, hall ⟨1, by omega⟩,
      ↓reduceDIte]
    omega

/-- For any acyclic set `A` of a finite directed `k`-uniform hypergraph `H` (`k ≥ 2`),
`Θ(H) ≥ |A|`. -/
public theorem card_le_shannonCapacity_of_isAcyclicSet [Finite V] (hk : 2 ≤ k)
    (H : DirectedUniformHypergraph k V) (A : Finset V) (hA : H.IsAcyclicSet hk (A : Set V)) :
    (A.card : ℝ) ≤ H.shannonCapacity :=
  card_le_shannonCapacity_of_combDegen H A (isCombDegenSubset_of_isAcyclicSet hk H A hA)

private lemma exists_simple_cycle_of_transGen {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) {v : α} (hcycle : Relation.TransGen r v v) :
    ∃ (L : ℕ) (_hL : 2 ≤ L) (c : Fin L → α),
      Function.Injective c ∧
      ∀ i : Fin L, r (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hex : ∃ L : ℕ, ∃ (_hL : 1 ≤ L) (c : Fin L → α),
      ∀ i : Fin L, r (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    have hwalk : ∀ {a b : α}, Relation.TransGen r a b →
        ∃ (m : ℕ) (w : Fin (m + 2) → α), w 0 = a ∧ w (Fin.last (m + 1)) = b ∧
          ∀ i : Fin (m + 1), r (w i.castSucc) (w i.succ) := by
      intro a b h
      induction h with
      | single hab =>
        refine ⟨0, fun i => if i = 0 then a else _, rfl, rfl, fun i => ?_⟩
        fin_cases i
        exact hab
      | @tail b c _ hbc ih =>
        obtain ⟨m, w, hw0, hwl, hwstep⟩ := ih
        refine ⟨m + 1, Fin.snoc w c, ?_, ?_, ?_⟩
        · simp [hw0]
        · simp
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [Fin.snoc_last, Fin.snoc_castSucc, hwl] using hbc
          · have h2 : j.castSucc.succ = j.succ.castSucc := rfl
            rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hwstep j
    obtain ⟨m, w, hw0, hwl, hwstep⟩ := hwalk hcycle
    refine ⟨m + 1, Nat.succ_pos m, fun i => w i.castSucc, fun i => ?_⟩
    dsimp only
    by_cases hlast : i.1 + 1 < m + 1
    · have hmod : (i.1 + 1) % (m + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlast
      have hidx : (⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)).castSucc =
          i.succ := by ext; simp [hmod]
      rw [hidx]
      exact hwstep i
    · have hi : i.1 = m := by omega
      have hmod : (i.1 + 1) % (m + 1) = 0 := by rw [hi, Nat.mod_self]
      have hidx : (⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)).castSucc =
          0 := by ext; simp [hmod]
      rw [hidx, hw0, ← hwl]
      have hisucc : i.succ = Fin.last (m + 1) := by ext; simp [hi]
      rw [← hisucc]
      exact hwstep i
  let P : ℕ → Prop := fun L => ∃ (_hL : 1 ≤ L) (c : Fin L → α),
    ∀ i : Fin L, r (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
  let L := Nat.find hex
  have hLspec : P L := Nat.find_spec hex
  obtain ⟨_, c, hc⟩ := hLspec
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL_eq : L = 1 := by omega
    have := hc ⟨0, by omega⟩
    have h0 : (⟨(0 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
      ext; simp [hL_eq]
    rw [h0] at this
    exact hirr (c ⟨0, by omega⟩) this
  refine ⟨L, hL2, c, ?_, hc⟩
  intro i j hij
  by_contra hne
  have hij_lt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  rcases hij_lt with hlt | hlt
  · let L' := j.1 - i.1
    have hL'pos : 1 ≤ L' := by omega
    have hL'lt : L' < L := by omega
    have hP' : P L' := by
      refine ⟨hL'pos, fun t => c ⟨i.1 + t.1, by omega⟩, fun t => ?_⟩
      dsimp only
      by_cases ht : t.1 + 1 < L'
      · have hmod : (t.1 + 1) % L' = t.1 + 1 := Nat.mod_eq_of_lt ht
        have hstep := hc ⟨i.1 + t.1, by omega⟩
        have hmodL : (i.1 + t.1 + 1) % L = i.1 + t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hidx1 : (⟨i.1 + (⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ : Fin L').1,
            by omega⟩ : Fin L) = ⟨(i.1 + t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only; rw [hmod, hmodL]; omega
        rw [hidx1]
        exact hstep
      · have htlast : t.1 + 1 = L' := by omega
        have hmod : (t.1 + 1) % L' = 0 := by rw [htlast, Nat.mod_self]
        have hstep := hc ⟨i.1 + t.1, by omega⟩
        have hmodL : (i.1 + t.1 + 1) % L = j.1 := by
          rw [show i.1 + t.1 + 1 = j.1 by omega]
          exact Nat.mod_eq_of_lt j.2
        have hidx1 : (⟨i.1 + (⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ : Fin L').1,
            by omega⟩ : Fin L) = i := by
          ext; simp [hmod]
        have hidx2 : (⟨(i.1 + t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
          ext; exact hmodL
        have heqc : c j = c i := hij.symm
        rw [hidx1, ← heqc]
        convert hstep using 2
        exact hidx2.symm
    exact Nat.find_min hex hL'lt hP'
  · let L' := i.1 - j.1
    have hL'pos : 1 ≤ L' := by omega
    have hL'lt : L' < L := by omega
    have hP' : P L' := by
      refine ⟨hL'pos, fun t => c ⟨j.1 + t.1, by omega⟩, fun t => ?_⟩
      dsimp only
      by_cases ht : t.1 + 1 < L'
      · have hmod : (t.1 + 1) % L' = t.1 + 1 := Nat.mod_eq_of_lt ht
        have hstep := hc ⟨j.1 + t.1, by omega⟩
        have hmodL : (j.1 + t.1 + 1) % L = j.1 + t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hidx1 : (⟨j.1 + (⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ : Fin L').1,
            by omega⟩ : Fin L) = ⟨(j.1 + t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only; rw [hmod, hmodL]; omega
        rw [hidx1]
        exact hstep
      · have htlast : t.1 + 1 = L' := by omega
        have hmod : (t.1 + 1) % L' = 0 := by rw [htlast, Nat.mod_self]
        have hstep := hc ⟨j.1 + t.1, by omega⟩
        have hmodL : (j.1 + t.1 + 1) % L = i.1 := by
          rw [show j.1 + t.1 + 1 = i.1 by omega]
          exact Nat.mod_eq_of_lt i.2
        have hidx1 : (⟨j.1 + (⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ : Fin L').1,
            by omega⟩ : Fin L) = j := by
          ext; simp [hmod]
        have hidx2 : (⟨(j.1 + t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
          ext; exact hmodL
        rw [hidx1, ← hij]
        convert hstep using 2
        exact hidx2.symm
    exact Nat.find_min hex hL'lt hP'

private lemma indepNum_strongPow_le_of_matrix_factor [Finite V]
    (G : DirectedUniformHypergraph 2 V) {W : Type*} [Fintype W]
    (A : Matrix V W (ZMod 2)) (B : Matrix W V (ZMod 2))
    (hdiag : ∀ v : V, (A * B) v v = 1)
    (hoff : ∀ u v : V, u ≠ v → ![u, v] ∉ G.edges → (A * B) u v = 0)
    (n : ℕ) :
    (G.strongPow n).indepNum ≤ (Fintype.card W) ^ n := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hS, hScard⟩ := exists_isIndepSet_card_eq_indepNum (G.strongPow n)
  rw [← hScard]
  let f : (S → ZMod 2) →ₗ[ZMod 2] ((Fin n → W) → ZMod 2) :=
    { toFun := fun x y => ∑ s : S, x s * ∏ t : Fin n, A (s.1 t) (y t)
      map_add' := fun x₁ x₂ => by
        ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext y; simp [mul_assoc, Finset.mul_sum] }
  let g : ((Fin n → W) → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun z s => ∑ y : Fin n → W, z y * ∏ t : Fin n, B (y t) (s.1 t)
      map_add' := fun z₁ z₂ => by
        ext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        ext s; simp [mul_assoc, Finset.mul_sum] }
  have hgf : ∀ x : S → ZMod 2, g (f x) = x := by
    intro x
    ext s₂
    change ∑ y : Fin n → W, (∑ s₁ : S, x s₁ * ∏ t : Fin n, A (s₁.1 t) (y t)) *
        ∏ t : Fin n, B (y t) (s₂.1 t) = x s₂
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ s₁ : S,
        ∑ y : Fin n → W, x s₁ * (∏ t : Fin n, A (s₁.1 t) (y t)) *
          ∏ t : Fin n, B (y t) (s₂.1 t) =
        x s₁ * ∏ t : Fin n, (A * B) (s₁.1 t) (s₂.1 t) := by
      intro s₁
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
      congr 1
      have hprod : ∏ t : Fin n, (A * B) (s₁.1 t) (s₂.1 t) =
          ∏ t : Fin n, ∑ w : W, A (s₁.1 t) w * B w (s₂.1 t) := rfl
      rw [hprod, Fintype.prod_sum]
    simp_rw [hinner]
    rw [Finset.sum_eq_single s₂]
    · simp [hdiag]
    · intro s₁ _ hne
      have hnotedge : ![s₁.1, s₂.1] ∉ (G.strongPow n).edges := by
        intro hedge
        obtain ⟨i, hi⟩ := hS _ hedge
        fin_cases i
        · exact hi s₁.2
        · exact hi s₂.2
      have hnefun : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
      have hex : ∃ t : Fin n, s₁.1 t ≠ s₂.1 t ∧ ![s₁.1 t, s₂.1 t] ∉ G.edges := by
        by_contra hall
        push Not at hall
        apply hnotedge
        rw [mem_strongPow_edges_iff]
        have hsupp : ∀ t : Fin n, (fun i : Fin 2 => ![s₁.1, s₂.1] i t) ∈ G.support := by
          intro t
          by_cases hst : s₁.1 t = s₂.1 t
          · refine Or.inr ⟨s₁.1 t, fun i => ?_⟩
            fin_cases i <;> simp [hst]
          · left
            have he := hall t hst
            convert he using 1
            ext i; fin_cases i <;> rfl
        have hdiff : ∃ t : Fin n, s₁.1 t ≠ s₂.1 t := by
          by_contra hsame
          push Not at hsame
          exact hnefun (funext hsame)
        obtain ⟨t₀, ht₀⟩ := hdiff
        refine ⟨hsupp, t₀, ?_⟩
        have he := hall t₀ ht₀
        convert he using 1
        ext i; fin_cases i <;> rfl
      obtain ⟨t₀, ht₀ne, ht₀not⟩ := hex
      have hzero : ∏ t : Fin n, (A * B) (s₁.1 t) (s₂.1 t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀) (hoff _ _ ht₀ne ht₀not)
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ s₂) hnot
  have hfinj : Function.Injective f := Function.LeftInverse.injective hgf
  have hcard : Fintype.card (S → ZMod 2) ≤ Fintype.card ((Fin n → W) → ZMod 2) :=
    Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

/-- Full-capacity characterization for finite directed graphs (`k = 2`): `Θ(G) = |V|` if and only
if `G` admits a combinatorial degeneration on all of `V`. -/
public theorem shannonCapacity_eq_card_iff_combDegen [Fintype V]
    (G : DirectedUniformHypergraph 2 V) :
    G.shannonCapacity = Fintype.card V ↔ G.IsCombDegenSubset Set.univ := by
  classical
  constructor
  · intro hcap
    by_contra hnot
    have hnotacyc : ¬ G.IsAcyclicSet (le_refl 2) Set.univ := fun hacyc =>
      hnot (isCombDegenSubset_of_isAcyclicSet (le_refl 2) G Set.univ hacyc)
    simp only [IsAcyclicSet, not_forall, not_not] at hnotacyc
    obtain ⟨v₀, hv₀⟩ := hnotacyc
    have hirr : ∀ a : (Set.univ : Set V),
        ¬ ((G.induce Set.univ).assocDigraph (le_refl 2)).Adj a a := by
      rintro a ⟨e, he, h0, h1⟩
      have heq : (Subtype.val ∘ e) = fun _ => a.1 := by
        ext i
        fin_cases i
        · exact congrArg Subtype.val h0
        · exact congrArg Subtype.val h1
      change (Subtype.val ∘ e) ∈ G.edges at he
      rw [heq] at he
      exact G.const_not_mem_edges a.1 he
    obtain ⟨L, hL2, c, hcinj, hcedge⟩ := exists_simple_cycle_of_transGen hirr hv₀
    let next : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let prev : Fin L → Fin L := fun j => ⟨(j.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : ∀ j : Fin L, next (prev j) = j := by
      intro j
      ext
      simp only [next, prev]
      have hj : j.1 < L := j.2
      rw [Nat.mod_add_mod]
      have : j.1 + L - 1 + 1 = j.1 + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hprev_next : ∀ i : Fin L, prev (next i) = i := by
      intro i
      ext
      simp only [next, prev]
      have hi : i.1 < L := i.2
      have h1 : (i.1 + 1) % L + L - 1 = (i.1 + 1) % L + (L - 1) := by omega
      rw [h1, Nat.mod_add_mod]
      have h2 : i.1 + 1 + (L - 1) = i.1 + L := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hprev_ne : ∀ j : Fin L, prev j ≠ j := by
      intro j heq
      have := congrArg next heq
      rw [hnext_prev] at this
      have hval := congrArg Fin.val this
      simp only [next] at hval
      have hj : j.1 < L := j.2
      by_cases hlast : j.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have hjl : j.1 + 1 = L := by omega
        rw [hjl, Nat.mod_self] at hval; omega
    let cv : Fin L → V := fun i => (c i).1
    have hcvinj : Function.Injective cv := fun i j h => hcinj (Subtype.ext h)
    have hcv_edge : ∀ i : Fin L, ![cv i, cv (next i)] ∈ G.edges := by
      intro i
      obtain ⟨e, he, h0, h1⟩ := hcedge i
      have heq : (Subtype.val ∘ e) = ![cv i, cv (next i)] := by
        ext t
        fin_cases t
        · exact congrArg Subtype.val h0
        · exact congrArg Subtype.val h1
      change (Subtype.val ∘ e) ∈ G.edges at he
      rwa [← heq]
    let M : Matrix V V (ZMod 2) := fun u w =>
      if u = w ∨ ∃ i : Fin L, u = cv i ∧ w = cv (next i) then 1 else 0
    have hrow_sum : ∀ w : V, ∑ i : Fin L, M (cv i) w = 0 := by
      intro w
      by_cases hw : ∃ j : Fin L, w = cv j
      · obtain ⟨j, rfl⟩ := hw
        have hterm : ∀ i : Fin L, M (cv i) (cv j) = if i = j ∨ i = prev j then 1 else 0 := by
          intro i
          simp only [M]
          congr 1
          refine propext ⟨?_, ?_⟩
          · rintro (heq | ⟨i', hi', hnext'⟩)
            · exact Or.inl (hcvinj heq)
            · right
              have hii' : i = i' := hcvinj hi'
              have hnj : next i' = j := (hcvinj hnext').symm
              rw [hii', ← hnj, hprev_next]
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨prev j, rfl, congrArg cv (hnext_prev j).symm⟩
        simp_rw [hterm]
        have hsum_pair : ∑ i : Fin L, (if i = j ∨ i = prev j then (1 : ZMod 2) else 0) =
            (1 : ZMod 2) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hmem : prev j ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨hprev_ne j, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hmem]
          have hrest : ∑ i ∈ (Finset.univ.erase j).erase (prev j),
              (if i = j ∨ i = prev j then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have h1 : i ≠ prev j := (Finset.mem_erase.mp hi).1
            have h2 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [h1, h2]
          simp [hrest]
        rw [hsum_pair]
        decide
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hfalse : ¬ (cv i = w ∨ ∃ i' : Fin L, cv i = cv i' ∧ w = cv (next i')) := by
          rintro (rfl | ⟨i', -, rfl⟩)
          · exact hw ⟨i, rfl⟩
          · exact hw ⟨next i', rfl⟩
        simp [M, hfalse]
    let c0 : Fin L := ⟨0, by omega⟩
    let W := {v : V // v ≠ cv c0}
    let A : Matrix V W (ZMod 2) := fun u w =>
      if u = cv c0 then (if ∃ i : Fin L, i ≠ c0 ∧ w.1 = cv i then 1 else 0)
      else (if w.1 = u then 1 else 0)
    let B : Matrix W V (ZMod 2) := fun w v => M w.1 v
    have hAB : ∀ u v : V, (A * B) u v = M u v := by
      intro u v
      change ∑ w : W, A u w * M w.1 v = M u v
      by_cases hu : u = cv c0
      · subst hu
        simp only [A, ↓reduceIte]
        have hsum1 : ∑ w : W, (if ∃ i : Fin L, i ≠ c0 ∧ w.1 = cv i then (1 : ZMod 2) else 0) *
            M w.1 v = ∑ i ∈ Finset.univ.erase c0, M (cv i) v := by
          let f : Fin L → W := fun i =>
            if hi : i = c0 then ⟨cv (next c0), fun h => hprev_ne (next c0)
              (by rw [hprev_next]; exact (hcvinj h).symm)⟩
            else ⟨cv i, fun h => hi (hcvinj h)⟩
          have hsum_eq : ∑ w : W,
              (if ∃ i : Fin L, i ≠ c0 ∧ w.1 = cv i then (1 : ZMod 2) else 0) * M w.1 v =
              ∑ w ∈ (Finset.univ.erase c0).image f, M w.1 v := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            · refine Finset.sum_congr rfl fun w hw => ?_
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
              have hine : i ≠ c0 := (Finset.mem_erase.mp hi).1
              have hex : ∃ i' : Fin L, i' ≠ c0 ∧ (f i).1 = cv i' :=
                ⟨i, hine, by simp [f, hine]⟩
              simp [hex]
            · intro w _ hnot
              have hnex : ¬ ∃ i : Fin L, i ≠ c0 ∧ w.1 = cv i := by
                rintro ⟨i, hine, hwi⟩
                apply hnot
                refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hine, Finset.mem_univ i⟩, ?_⟩
                ext
                simp [f, hine, hwi]
              simp [hnex]
          rw [hsum_eq, Finset.sum_image]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hine : i ≠ c0 := (Finset.mem_erase.mp hi).1
            simp [f, hine]
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 : i₁ ≠ c0 := (Finset.mem_erase.mp hi₁).1
            have h2 : i₂ ≠ c0 := (Finset.mem_erase.mp hi₂).1
            have hval := congrArg Subtype.val heq
            simp only [f, h1, h2, ↓reduceDIte] at hval
            exact hcvinj hval
        rw [hsum1]
        have htot := hrow_sum v
        rw [← Finset.add_sum_erase Finset.univ (fun i => M (cv i) v) (Finset.mem_univ c0)] at htot
        have hchar : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact hchar (M (cv c0) v) (∑ i ∈ Finset.univ.erase c0, M (cv i) v) htot
      · simp only [A, hu, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨u, hu⟩ : W)]
        · simp
        · intro w _ hne
          have hval : w.1 ≠ u := fun h => hne (Subtype.ext h)
          simp [hval]
        · intro hnot
          exact absurd (Finset.mem_univ (⟨u, hu⟩ : W)) hnot
    have hcardW : Fintype.card W = Fintype.card V - 1 := by
      have h1 : Fintype.card {v : V // v = cv c0} = 1 :=
        Fintype.card_unique
      rw [Fintype.card_subtype_compl, h1]
    have hcap_le : G.shannonCapacity ≤ (Fintype.card V - 1 : ℕ) := by
      refine shannonCapacity_le fun n _ => ?_
      rw [← hcardW]
      have hbound := indepNum_strongPow_le_of_matrix_factor G A B
        (fun v => by rw [hAB]; simp [M])
        (fun u v huv hne => by
          rw [hAB]
          have hnotM : ¬ (u = v ∨ ∃ i : Fin L, u = cv i ∧ v = cv (next i)) := by
            rintro (rfl | ⟨i, rfl, rfl⟩)
            · exact huv rfl
            · exact hne (hcv_edge i)
          simp [M, hnotM])
        n
      exact_mod_cast hbound
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨cv c0⟩
    rw [hcap] at hcap_le
    have hlt : ((Fintype.card V - 1 : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.sub_lt hVpos Nat.one_pos
    linarith
  · intro hdeg
    refine le_antisymm G.shannonCapacity_le_card ?_
    have h := card_le_shannonCapacity_of_combDegen G Finset.univ (by simpa using hdeg)
    simpa using h

end DirectedUniformHypergraph

end CslibFrontier.Combinatorics
