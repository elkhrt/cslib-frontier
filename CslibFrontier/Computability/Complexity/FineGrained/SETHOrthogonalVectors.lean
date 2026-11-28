/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Exponents
public import CslibFrontier.Computability.Complexity.FineGrained.FineGrainedReduction
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.FineGrained.OrthogonalVectors
public import CslibFrontier.Computability.Complexity.FineGrained.Diameter
public import CslibFrontier.Computability.Complexity.FineGrained.LowDimOV
public import CslibFrontier.Computability.Complexity.FineGrained.SparseDiameter
public import CslibFrontier.Computability.Complexity.FineGrained.Reduction
public import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-grained reductions from `k`-SAT to Orthogonal Vectors and Graph Diameter

This module brings together the fine-grained complexity framework connecting the Exponential Time
Hypothesis (`ETH`), the Strong Exponential Time Hypothesis (`SETH`), Orthogonal Vectors (`OV`),
and Graph Diameter on multi-tape Turing machines. It re-exports the general reduction definitions
(`FineGrainedReduction`), the deduplicated sparse diameter gadget and rational approximation
separation (`SparseDiameter`), and the sparsified split-and-list reduction to low-dimension `OV`
(`LowDimOV`), and proves the end-to-end conditional lower bounds and fine-grained reductions:

1. **`SETH → ETH` and fine-grained `SAT ≤_{m,FGR} OV`**:
   * `Cslib.Complexity.SETH.eth`: `SETH` implies `ETH` via clause sparsification and width
     reduction to 3-SAT.
   * `Cslib.Complexity.exists_fineGrainedManyOneReducible_SAT_OV`,
     `Cslib.Complexity.exists_fineGrainedManyOneReducible_KSAT_OV`: split-and-list as an explicit
     fine-grained many-one reduction from `SAT` and `k`-SAT to `OV`.
2. **Tight fine-grained reductions to Graph Diameter**:
   * `Cslib.Complexity.fineGrainedManyOneReducible_OV_diamThree`,
     `Cslib.Complexity.fineGrainedTuringReducible_OV_diamLeTwo`: fine-grained many-one and Turing
     reductions from `OV` to deciding diameter `3` and diameter at most `2` via the deduplicated
     single-pass gadget `OV.toSparseDiameter`.
   * `Cslib.Complexity.exists_fineGrainedManyOneReducible_SAT_diamThree`,
     `Cslib.Complexity.exists_fineGrainedTuringReducible_SAT_diamLeTwo`,
     `Cslib.Complexity.exists_fineGrainedTuringReducible_KSAT_diamLeTwo`: transitive reductions
     from `SAT` and `k`-SAT to Graph Diameter.
3. **Sparse-graph quadratic lower bounds under `LowDimOVH` and `SETH`**:
   * `Cslib.Complexity.DecidableInTimeO.decidableInTimeO_lowDimOV_of_sparseDiameter`: unconditional
     runtime transfer from `Graph.IsLogSparse` diameter separation to low-dimension `OV`.
   * `Cslib.Complexity.not_decidableInTimeO_sparseDiameter_of_lowDimOVH`,
     `Cslib.Complexity.not_decidableInTimeO_sparseDiameter_vertices_of_lowDimOVH`,
     `Cslib.Complexity.not_decidableInTimeO_sparseDiameter_vertices_of_SETH`: quadratic lower
     bounds `O(|V| ^ (2 - ε) + L)` on log-sparse graphs (`|E| = O(|V| log |V|)`).
4. **Tight `(3 / 2 - ε)`-approximation hardness of Graph Diameter**:
   * `Cslib.Complexity.not_computableInTimeO_diameterApprox_of_OVH`,
     `Cslib.Complexity.not_computableInTimeO_diameterApprox_size_of_OVH`: under `OVH`, no
     subquadratic `ρ`-approximation with `ρ < 3 / 2` exists on general graphs.
   * `Cslib.Complexity.not_computableInTimeO_sparseDiameterApprox_of_lowDimOVH`,
     `Cslib.Complexity.not_computableInTimeO_sparseDiameterApprox_of_SETH`: under `LowDimOVH`
     (and hence `SETH`), no `O(|V| ^ (2 - ε) + L)`-time `ρ`-approximation with `ρ < 3 / 2` exists
     even on log-sparse graphs.
5. **Non-vacuity witnesses and tightness of `3 / 2`**:
   * Concrete positive and negative witnesses for `OV.IsLowDim`, `toOV`, `OV.toSparseDiameter`,
     `Graph.IsLogSparse`, and `FineGrainedManyOneReducible`.
   * `Cslib.Complexity.isDiameterApproxOn_threeHalves_tight`: a constant-time `3 / 2`-estimator on
     graphs of diameter `2` or `3`, showing that the threshold `ρ < 3 / 2` is tight.

## Main definitions

* `Cslib.Complexity.satExpTime`, `Cslib.Complexity.ovQuadTime`, `Cslib.Complexity.graphQuadTime`:
  canonical baseline time functions for `SAT`, `OV`, and Graph Diameter.

## Main results

* `Cslib.Complexity.SETH.eth`: `SETH → ETH`.
* `Cslib.Complexity.exists_fineGrainedManyOneReducible_SAT_OV`,
  `Cslib.Complexity.exists_fineGrainedManyOneReducible_KSAT_OV`: split-and-list fine-grained
  many-one reductions from `SAT` and `k`-SAT to `OV`.
* `Cslib.Complexity.fineGrainedManyOneReducible_OV_diamThree`,
  `Cslib.Complexity.fineGrainedTuringReducible_OV_diamLeTwo`,
  `Cslib.Complexity.exists_fineGrainedManyOneReducible_SAT_diamThree`,
  `Cslib.Complexity.exists_fineGrainedTuringReducible_SAT_diamLeTwo`: tight fine-grained
  reductions to Graph Diameter.
* `Cslib.Complexity.not_decidableInTimeO_sparseDiameter_vertices_of_lowDimOVH`,
  `Cslib.Complexity.not_decidableInTimeO_sparseDiameter_vertices_of_SETH`: sparse-graph quadratic
  diameter lower bounds.
* `Cslib.Complexity.not_computableInTimeO_diameterApprox_of_OVH`,
  `Cslib.Complexity.not_computableInTimeO_sparseDiameterApprox_of_lowDimOVH`,
  `Cslib.Complexity.not_computableInTimeO_sparseDiameterApprox_of_SETH`: `(3 / 2 - ε)`-approximation
  hardness of Graph Diameter.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Logic.PL Turing Turing.MultiTapeTM

/-! ### : `SETH → ETH` and fine-grained many-one reductions `SAT ≤_{m,FGR} OV` -/

section SETHAndSATToOV

/-- Baseline exponential runtime `2 ^ n * (L + 1) ^ D` for CNF formulas with `n` distinct
variables and encoding length `L`. -/
@[expose] noncomputable def satExpTime (D : ℕ) (φ : CNF ℕ) : ℝ :=
  (2 : ℝ) ^ (φ.numVars : ℝ) * (((encCNF φ).length : ℝ) + 1) ^ D

/-- Baseline quadratic runtime `(L + 1) ^ 2` for Orthogonal Vectors instances of encoding length
`L`. -/
@[expose] noncomputable def ovQuadTime (p : List (List Bool) × List (List Bool)) : ℝ :=
  (((encOV p).length : ℝ) + 1) ^ 2

/-- Baseline quadratic runtime `(L + 1) ^ 2` for Graph instances of encoding length `L`. -/
@[expose] noncomputable def graphQuadTime (G : Graph) : ℝ :=
  (((encGraph G).length : ℝ) + 1) ^ 2

theorem one_le_satExpTime (D : ℕ) (φ : CNF ℕ) : 1 ≤ satExpTime D φ := by
  unfold satExpTime
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (φ.numVars : ℝ) :=
    Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2 : (1 : ℝ) ≤ (((encCNF φ).length : ℝ) + 1) ^ D :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (encCNF φ).length : (0 : ℝ) ≤ _)])
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem one_le_ovQuadTime (p : List (List Bool) × List (List Bool)) : 1 ≤ ovQuadTime p := by
  unfold ovQuadTime
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)])

theorem one_le_graphQuadTime (G : Graph) : 1 ≤ graphQuadTime G := by
  unfold graphQuadTime
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg (encGraph G).length : (0 : ℝ) ≤ _)])

private theorem toThreeSAT_numVars_le_of_width {k : ℕ} {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ k) :
    (toThreeSAT φ).numVars ≤ 3 * (k + 1) * φ.length := by
  have hwidth : ∀ c ∈ toThreeSAT φ, c.length ≤ 3 := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa using CNF.length_le_three_of_mem_to3CNF hd
  have hcl : (toThreeSAT φ).length ≤ φ.length + φ.vars.length := by
    clear hφ hwidth
    rw [toThreeSAT, CNF.relabel, List.length_map, CNF.length_to3CNF, CNF.length_vars]
    induction φ with
    | nil => simp
    | cons c φ ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hmax : max 1 (c.length - 2) ≤ 1 + c.length := max_le (by omega) (by omega)
      calc max 1 (c.length - 2) + (φ.map fun c => max 1 (c.length - 2)).sum
          ≤ (1 + c.length) + (φ.length + (φ.map List.length).sum) := Nat.add_le_add hmax ih
        _ = φ.length + 1 + (c.length + (φ.map List.length).sum) := by omega
  have hvars : φ.vars.length ≤ k * φ.length := CNF.length_vars_le_mul_length hφ
  have hnv : (toThreeSAT φ).numVars ≤ 3 * (toThreeSAT φ).length := CNF.numVars_le_mul_length hwidth
  nlinarith

/-- **`SETH` implies `ETH`**: subexponential-time 3-SAT combined with clause-width reduction and
clause sparsification yields sub-`2 ^ (n / 2)` algorithms for `k`-SAT for every fixed width `k`. -/
theorem SETH.eth (hSETH : SETH) : ETH := by
  rw [ETH_iff_not_decidableInSubexpTime]
  intro hsub3
  obtain ⟨k, hk⟩ := hSETH (1 / 2) (by norm_num)
  refine hk ?_
  obtain ⟨c, hc⟩ := exists_decidableInExpTime_numVars_of_length k (ε := 1 / 4) (by norm_num)
  let reduce : CNF ℕ → CNF ℕ := fun φ =>
    if φ.all (fun cl => decide (cl.length ≤ k)) then toThreeSAT φ else [[]]
  have hcomp : ComputableInPolyTime reduce encCNF encCNF :=
    ComputableInPolyTime.ite' (computableInPolyTime_all_length_le k)
      computableInPolyTime_toThreeSAT (ComputableInPolyTime.const [[]])
  have hmem (φ : CNF ℕ) : φ ∈ KSAT k ↔ reduce φ ∈ ThreeSAT := by
    dsimp only [reduce]
    split_ifs with hw
    · have hφ : ∀ cl ∈ φ, cl.length ≤ k := by simpa using hw
      rw [mem_ThreeSAT_toThreeSAT_iff]
      exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩
    · have hφ : ¬∀ cl ∈ φ, cl.length ≤ k := by simpa using hw
      refine ⟨fun h => (hφ h.1).elim, fun h => ?_⟩
      obtain ⟨σ, hσ⟩ := h.2
      simp at hσ
  have hμ (φ : CNF ℕ) : (reduce φ).numVars ≤ (3 * (k + 1) + 1) * φ.length + (3 * (k + 1) + 1) := by
    dsimp only [reduce]
    split_ifs with hw
    · have h := toThreeSAT_numVars_le_of_width (k := k) (by simpa using hw)
      nlinarith
    · have h0 : CNF.numVars ([[]] : CNF ℕ) = 0 := by
        simp [CNF.numVars, CNF.vars]
      rw [h0]
      exact Nat.zero_le _
  have hsubK : DecidableInSubexpTime (KSAT k) encCNF List.length :=
    hsub3.of_reduction hcomp hmem hμ
  have hδpos : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 1)) := by positivity
  have hexp := hc (1 / (4 * ((c : ℝ) + 1))) hδpos.le (hsubK _ hδpos)
  refine hexp.mono ?_
  have hmul : (c : ℝ) * (1 / (4 * ((c : ℝ) + 1))) ≤ 1 / 4 := by
    have hpos : (0 : ℝ) < 4 * ((c : ℝ) + 1) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  linarith

/-- **Split-and-list as a fine-grained many-one reduction from `SAT` to `OV`**: for a fixed
polynomial exponent `D`, `(SAT, 2^n · (L+1)^D) ≤_{m,FGR} (OV, (L_OV + 1)^2)`. -/
theorem exists_fineGrainedManyOneReducible_SAT_OV :
    ∃ D : ℕ, FineGrainedManyOneReducible encCNF encOV SAT (satExpTime D) OV ovQuadTime := by
  obtain ⟨E, htoOV⟩ := exists_computableInO_toOV
  refine ⟨2 * E + 4, fun ε hε0 hε1 => ?_⟩
  set δ := min ε (1 / 2)
  have hδ0 : 0 < δ := lt_min hε0 (by norm_num)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hε1
  have hδε : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, hδ0, hδ1, toOV, 400, fun φ => (toOV_mem_OV_iff φ).symm, ?_, fun φ => ?_⟩
  · refine (ComputableInTimeO.of_computableInO htoOV (T := fun φ =>
        2 * (satExpTime (2 * E + 4) φ) ^ (1 - δ)) fun φ => ?_).mono 2
        (fun φ => le_add_of_nonneg_right (by norm_num))
        (fun φ => Real.rpow_nonneg (zero_le_one.trans (one_le_satExpTime _ φ)) _)
    set L : ℝ := ((encCNF φ).length : ℝ) + 1
    have hL1 : 1 ≤ L := by linarith [(Nat.cast_nonneg (encCNF φ).length : (0 : ℝ) ≤ _)]
    have hhalf_nat : 2 * (φ.numVars - φ.numVars / 2) ≤ φ.numVars + 1 := by omega
    have hhalf : ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ ((φ.numVars : ℝ) + 1) / 2 := by
      have : (2 * (φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ (φ.numVars : ℝ) + 1 := by
        exact_mod_cast hhalf_nat
      linarith
    have h2pow : ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (((φ.numVars : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((φ.numVars : ℝ) * (1 / 2)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ 2 * (2 : ℝ) ^ ((φ.numVars : ℝ) * (1 / 2)) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans (by norm_num)
    have hLpow : L ^ E ≤ (L ^ (2 * E + 4)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast
      linarith
    have hsqrt : (satExpTime (2 * E + 4) φ) ^ ((1 : ℝ) / 2) ≤
        (satExpTime (2 * E + 4) φ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_satExpTime _ φ) (by linarith)
    have hprod : ((2 ^ (φ.numVars - φ.numVars / 2) * ((encCNF φ).length + 1) ^ E : ℕ) : ℝ) ≤
        2 * (satExpTime (2 * E + 4) φ) ^ ((1 : ℝ) / 2) := by
      have hcast : ((2 ^ (φ.numVars - φ.numVars / 2) * ((encCNF φ).length + 1) ^ E : ℕ) : ℝ) =
          ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) * L ^ E := by
        dsimp only [L]; push_cast; rfl
      rw [hcast]
      have hsplit : (satExpTime (2 * E + 4) φ) ^ ((1 : ℝ) / 2) =
          ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) * (L ^ (2 * E + 4)) ^ ((1 : ℝ) / 2) := by
        unfold satExpTime
        rw [Real.mul_rpow (by positivity) (by positivity)]
      rw [hsplit]
      calc ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) * L ^ E
          ≤ (2 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2)) *
              (L ^ (2 * E + 4)) ^ ((1 : ℝ) / 2) :=
            mul_le_mul h2pow hLpow (by positivity) (by positivity)
        _ = 2 * (((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) *
              (L ^ (2 * E + 4)) ^ ((1 : ℝ) / 2)) := by ring
    exact hprod.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  · set L : ℝ := ((encCNF φ).length : ℝ) + 1
    have hL1 : 1 ≤ L := by linarith [(Nat.cast_nonneg (encCNF φ).length : (0 : ℝ) ≤ _)]
    have hN : (toOV φ).1.length + (toOV φ).2.length ≤ 2 * 2 ^ (φ.numVars - φ.numVars / 2) := by
      rw [length_toOV_fst, length_toOV_snd]
      have : 2 ^ (φ.numVars / 2) ≤ 2 ^ (φ.numVars - φ.numVars / 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdim : OV.dim (toOV φ) ≤ (encCNF φ).length :=
      (OV.dim_toOV_le φ).trans (length_le_length_encList _ φ)
    have hlen_nat : (encOV (toOV φ)).length + 1 ≤
        10 * 2 ^ (φ.numVars - φ.numVars / 2) * ((encCNF φ).length + 1) := by
      have h1 := OV.length_encOV_le (toOV φ)
      have h2 : 1 ≤ 2 ^ (φ.numVars - φ.numVars / 2) := Nat.one_le_two_pow
      have h4 : OV.dim (toOV φ) + 1 ≤ (encCNF φ).length + 1 := Nat.add_le_add_right hdim 1
      have h5 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN) h4
      nlinarith
    have hhalf_nat : 2 * (φ.numVars - φ.numVars / 2) ≤ φ.numVars + 1 := by omega
    have hhalf : ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ ((φ.numVars : ℝ) + 1) / 2 := by
      have : (2 * (φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ (φ.numVars : ℝ) + 1 := by
        exact_mod_cast hhalf_nat
      linarith
    have hlenR : ((encOV (toOV φ)).length : ℝ) + 1 ≤
        20 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) * L := by
      have hcast : ((encOV (toOV φ)).length : ℝ) + 1 ≤
          10 * ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) * L := by
        have : (((encOV (toOV φ)).length + 1 : ℕ) : ℝ) ≤
            ((10 * 2 ^ (φ.numVars - φ.numVars / 2) * ((encCNF φ).length + 1) : ℕ) : ℝ) := by
          exact_mod_cast hlen_nat
        dsimp only [L]
        push_cast at this ⊢
        linarith
      have h2pow : ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) ≤
          2 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        calc (2 : ℝ) ^ ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (((φ.numVars : ℝ) + 1) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((φ.numVars : ℝ) * (1 / 2)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ 2 * (2 : ℝ) ^ ((φ.numVars : ℝ) * (1 / 2)) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans (by norm_num)
      calc ((encOV (toOV φ)).length : ℝ) + 1
          ≤ 10 * ((2 ^ (φ.numVars - φ.numVars / 2) : ℕ) : ℝ) * L := hcast
        _ ≤ 10 * (2 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2)) * L := by gcongr
        _ = 20 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) * L := by ring
    have hbase : (ovQuadTime (toOV φ)) ^ (1 - ε) =
        (((encOV (toOV φ)).length : ℝ) + 1) ^ (2 * (1 - ε)) := by
      unfold ovQuadTime
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    rw [hbase]
    have hexp_pos : 0 ≤ 2 * (1 - ε) := by linarith
    have h20 : (20 : ℝ) ^ (2 * (1 - ε)) ≤ 400 := by
      calc (20 : ℝ) ^ (2 * (1 - ε)) ≤ (20 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 400 := by norm_num
    have hL2 : L ^ (2 * (1 - ε)) ≤ (L ^ (2 * E + 4)) ^ (1 - ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have h1 : (2 : ℝ) ≤ ((2 * E + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * E + 4)
      nlinarith
    have h2eq : (((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 * (1 - ε)) =
        ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ (1 - ε) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hstep1 : (((encOV (toOV φ)).length : ℝ) + 1) ^ (2 * (1 - ε)) ≤
        400 * (satExpTime (2 * E + 4) φ) ^ (1 - ε) := by
      calc (((encOV (toOV φ)).length : ℝ) + 1) ^ (2 * (1 - ε))
          ≤ (20 * ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2) * L) ^ (2 * (1 - ε)) :=
            Real.rpow_le_rpow (by positivity) hlenR hexp_pos
        _ = (20 : ℝ) ^ (2 * (1 - ε)) *
              ((((2 : ℝ) ^ (φ.numVars : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 * (1 - ε)) *
                L ^ (2 * (1 - ε))) := by
            rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ 400 * (((2 : ℝ) ^ (φ.numVars : ℝ)) ^ (1 - ε) * (L ^ (2 * E + 4)) ^ (1 - ε)) := by
            rw [h2eq]
            exact mul_le_mul h20 (mul_le_mul_of_nonneg_left hL2 (by positivity))
              (by positivity) (by norm_num)
        _ = 400 * (satExpTime (2 * E + 4) φ) ^ (1 - ε) := by
            unfold satExpTime
            rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hmono : (satExpTime (2 * E + 4) φ) ^ (1 - ε) ≤
        (satExpTime (2 * E + 4) φ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_satExpTime _ φ) (by linarith)
    push_cast
    nlinarith

/-- **Fine-grained many-one reduction from `k`-SAT to `OV`**: filtering clauses of width `> k`
in polynomial time and applying `toOV` yields
`(KSAT k, 2^n · (L+1)^D) ≤_{m,FGR} (OV, (L_OV+1)^2)`. -/
theorem exists_fineGrainedManyOneReducible_KSAT_OV (k : ℕ) :
    ∃ D : ℕ, FineGrainedManyOneReducible encCNF encOV (KSAT k) (satExpTime D) OV ovQuadTime := by
  obtain ⟨D₀, hSAT⟩ := exists_fineGrainedManyOneReducible_SAT_OV
  let filt : CNF ℕ → CNF ℕ := fun φ =>
    if φ.all (fun cl => decide (cl.length ≤ k)) then φ else [[]]
  have hcomp : ComputableInPolyTime filt encCNF encCNF :=
    ComputableInPolyTime.ite' (computableInPolyTime_all_length_le k)
      ComputableInPolyTime.id' (ComputableInPolyTime.const [[]])
  obtain ⟨dF, _, hFdeg⟩ := hcomp.exists_degree
  set D := max D₀ (2 * dF + 2)
  have hKtoSAT :
      FineGrainedManyOneReducible encCNF encCNF (KSAT k) (satExpTime D) SAT (satExpTime D₀) := by
    intro ε hε0 hε1
    set δ := min ε (1 / 2)
    have hδ0 : 0 < δ := lt_min hε0 (by norm_num)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hε1
    refine ⟨δ, hδ0, hδ1, filt, ((encCNF [[]]).length + 1) ^ D₀ + 1, fun φ => ?_, ?_, fun φ => ?_⟩
    · dsimp only [filt]
      split_ifs with hw
      · exact ⟨fun h => h.2, fun h => ⟨by simpa using hw, h⟩⟩
      · have hφ : ¬∀ cl ∈ φ, cl.length ≤ k := by simpa using hw
        exact ⟨fun h => (hφ h.1).elim, fun ⟨σ, hσ⟩ => by simp at hσ⟩
    · refine (ComputableInTimeO.of_computableInO hFdeg.inO (T := fun φ =>
          (satExpTime D φ) ^ (1 - δ)) fun φ => ?_).mono 1
          (fun φ => by simp)
          (fun φ => Real.rpow_nonneg (zero_le_one.trans (one_le_satExpTime D φ)) _)
      set L : ℝ := ((encCNF φ).length : ℝ) + 1
      have hL1 : 1 ≤ L := by linarith [(Nat.cast_nonneg (encCNF φ).length : (0 : ℝ) ≤ _)]
      have hpow : L ^ dF ≤ (L ^ D) ^ (1 - δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        have hD : (2 * dF + 2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right D₀ (2 * dF + 2)
        have h1d : (1 : ℝ) / 2 ≤ 1 - δ := by linarith [min_le_right ε (1 / 2)]
        nlinarith
      have h2ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ (1 - δ) :=
        Real.one_le_rpow (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)) (by linarith)
      have hsplit : (satExpTime D φ) ^ (1 - δ) =
          ((2 : ℝ) ^ (φ.numVars : ℝ)) ^ (1 - δ) * (L ^ D) ^ (1 - δ) := by
        unfold satExpTime
        rw [Real.mul_rpow (by positivity) (by positivity)]
      rw [hsplit]
      push_cast
      exact hpow.trans (le_mul_of_one_le_left (by positivity) h2ge1)
    · have hD0 : D₀ ≤ D := le_max_left _ _
      have hbase_mono : satExpTime D₀ φ ≤ satExpTime D φ := by
        unfold satExpTime
        gcongr
        linarith [(Nat.cast_nonneg (encCNF φ).length : (0 : ℝ) ≤ _)]
      dsimp only [filt]
      split_ifs with hw
      · have h1 : (satExpTime D₀ φ) ^ (1 - ε) ≤ (satExpTime D φ) ^ (1 - δ) :=
          (Real.rpow_le_rpow (zero_le_one.trans (one_le_satExpTime D₀ φ)) hbase_mono
            (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (one_le_satExpTime D φ)
              (by linarith [min_le_left ε (1 / 2)]))
        have hC1 : (1 : ℝ) ≤ (((encCNF [[]]).length + 1) ^ D₀ + 1 : ℕ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        have hnn : (0 : ℝ) ≤ (satExpTime D φ) ^ (1 - δ) :=
          Real.rpow_nonneg (zero_le_one.trans (one_le_satExpTime D φ)) _
        nlinarith
      · have hnil : satExpTime D₀ [[]] = (((encCNF [[]]).length : ℝ) + 1) ^ D₀ := by
          unfold satExpTime
          have h0 : CNF.numVars ([[]] : CNF ℕ) = 0 := by simp [CNF.numVars, CNF.vars]
          rw [h0]
          simp
        rw [hnil]
        have hle1 : ((((encCNF [[]]).length : ℝ) + 1) ^ D₀) ^ (1 - ε) ≤
            (((encCNF [[]]).length : ℝ) + 1) ^ D₀ :=
          (Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by linarith [(Nat.cast_nonneg (encCNF [[]]).length : (0 : ℝ) ≤ _)]))
            (by linarith : 1 - ε ≤ 1)).trans (by rw [Real.rpow_one])
        have hC_ge : (((encCNF [[]]).length : ℝ) + 1) ^ D₀ ≤
            ((((encCNF [[]]).length + 1) ^ D₀ + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hnn : (0 : ℝ) ≤ (satExpTime D φ) ^ (1 - δ) :=
          Real.rpow_nonneg (zero_le_one.trans (one_le_satExpTime D φ)) _
        nlinarith
  exact ⟨D, hKtoSAT.trans hSAT fun φ => zero_le_one.trans (one_le_satExpTime D φ)⟩

end SETHAndSATToOV

/-! ### : Tight fine-grained reductions from `OV` and `SAT` to Graph Diameter -/

section OVAndSATToDiameter

/-- **Fine-grained many-one reduction from `OV` to any diameter-`3` versus diameter-`2` separator**:
the deduplicated streaming gadget `OV.toSparseDiameter` reduces `(OV, (L + 1) ^ 2)` to
`(B, (L_G + 1) ^ 2)` for every graph property `B` containing all diameter-`3` graphs and no
diameter-`2` graphs. -/
theorem fineGrainedManyOneReducible_OV_diameterSep {B : Set Graph}
    (hB₃ : ∀ G : Graph, G.induced.ediam = 3 → G ∈ B)
    (hB₂ : ∀ G : Graph, G.induced.ediam = 2 → G ∉ B) :
    FineGrainedManyOneReducible encOV encGraph OV ovQuadTime B graphQuadTime := by
  obtain ⟨D, hred⟩ := OV.exists_computableInO_toSparseDiameter
  obtain ⟨cR, hcR⟩ := hred.length_le
  intro ε hε0 hε1
  set δ : ℝ := ε / 4 with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by linarith [hδ_def]
  obtain ⟨K₁, hK₁, hK₁b⟩ := Nat.exists_size_add_one_pow_le_mul_rpow D (ε := 1 / 4) (by norm_num)
  obtain ⟨K₂, hK₂, hK₂b⟩ := Nat.exists_size_add_one_pow_le_mul_rpow D (ε := ε / 4) (by positivity)
  set C₁ : ℝ := cR * (K₂ + 1) + 1
  have hC₁1 : 1 ≤ C₁ := by
    have : (0 : ℝ) ≤ cR * (K₂ + 1) := by positivity
    linarith
  refine ⟨δ, hδ0, hδ1, OV.toSparseDiameter, ⌈C₁ ^ 2⌉₊ + 1, fun p => ?_, ?_, fun p => ?_⟩
  · have hdiam := OV.ediam_toSparseDiameter p
    by_cases hp : p ∈ OV <;> simp only [hp, ↓reduceIte] at hdiam
    · exact ⟨fun _ => hB₃ _ hdiam, fun _ => hp⟩
    · exact ⟨fun h => (hp h).elim, fun hB => (hB₂ _ hdiam hB).elim⟩
  · refine (ComputableInTimeO.of_computableInO hred
        (T := fun p => K₁ * (ovQuadTime p) ^ (1 - δ)) fun p => ?_).mono (⌈K₁⌉₊ + 1)
        (fun p => ?_) (fun p => Real.rpow_nonneg (zero_le_one.trans (one_le_ovQuadTime p)) _)
    · set X : ℝ := ((encOV p).length : ℝ) + 1
      have hX1 : 1 ≤ X := by linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)]
      have hX0 : 0 < X := by linarith
      have h1 : ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D : ℕ) : ℝ) ≤
          K₁ * X ^ ((5 : ℝ) / 4) := by
        push_cast
        have hK := hK₁b (encOV p).length
        push_cast at hK
        have h54 : X ^ ((5 : ℝ) / 4) = X * X ^ ((1 : ℝ) / 4) := by
          rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add hX0, Real.rpow_one]
        rw [h54]
        calc X * ((Nat.size (encOV p).length : ℝ) + 1) ^ D
            ≤ X * (K₁ * X ^ ((1 : ℝ) / 4)) := by gcongr
          _ = K₁ * (X * X ^ ((1 : ℝ) / 4)) := by ring
      have hpow : X ^ ((5 : ℝ) / 4) ≤ (ovQuadTime p) ^ (1 - δ) := by
        unfold ovQuadTime
        rw [← Real.rpow_two, ← Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hδ_def])
      exact h1.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hK₁))
    · have hK : K₁ ≤ ((⌈K₁⌉₊ + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil K₁; push_cast; linarith
      have hnn : (0 : ℝ) ≤ (ovQuadTime p) ^ (1 - δ) :=
        Real.rpow_nonneg (zero_le_one.trans (one_le_ovQuadTime p)) _
      have hc_nn : (0 : ℝ) ≤ ((⌈K₁⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  · set X : ℝ := ((encOV p).length : ℝ) + 1
    have hX1 : 1 ≤ X := by linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)]
    have hX0 : 0 < X := by linarith
    have hT : ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D : ℕ) : ℝ) ≤
        K₂ * X ^ (1 + ε / 4) := by
      push_cast
      rw [Real.rpow_add hX0, Real.rpow_one]
      have hK := hK₂b (encOV p).length
      push_cast at hK
      calc X * ((Nat.size (encOV p).length : ℝ) + 1) ^ D
          ≤ X * (K₂ * X ^ (ε / 4)) := by gcongr
        _ = K₂ * (X * X ^ (ε / 4)) := by ring
    have hLG : ((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1 ≤ C₁ * X ^ (1 + ε / 4) := by
      have h' : ((encGraph (OV.toSparseDiameter p)).length : ℝ) ≤
          cR * ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D : ℕ) + 1) := by
        exact_mod_cast hcR p
      have hXp : 1 ≤ X ^ (1 + ε / 4) := Real.one_le_rpow hX1 (by positivity)
      have hcR0 : (0 : ℝ) ≤ cR := Nat.cast_nonneg cR
      have := mul_le_mul_of_nonneg_left hT hcR0
      dsimp only [C₁]
      nlinarith
    have hbase : (graphQuadTime (OV.toSparseDiameter p)) ^ (1 - ε) =
        (((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1) ^ (2 * (1 - ε)) := by
      unfold graphQuadTime
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    have htarget : (ovQuadTime p) ^ (1 - δ) = X ^ (2 * (1 - δ)) := by
      unfold ovQuadTime
      rw [← Real.rpow_two, ← Real.rpow_mul hX0.le]
    rw [hbase, htarget]
    have hstep : (((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1) ^ (2 * (1 - ε)) ≤
        C₁ ^ 2 * X ^ (2 * (1 - δ)) := by
      calc (((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1) ^ (2 * (1 - ε))
          ≤ (C₁ * X ^ (1 + ε / 4)) ^ (2 * (1 - ε)) :=
            Real.rpow_le_rpow (by positivity) hLG (by linarith)
        _ = C₁ ^ (2 * (1 - ε)) * X ^ ((1 + ε / 4) * (2 * (1 - ε))) := by
            rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hX0.le]
        _ ≤ C₁ ^ (2 : ℝ) * X ^ (2 * (1 - δ)) := by
            refine mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hC₁1 (by linarith))
              (Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith [hδ_def]))
              (by positivity) (by positivity)
        _ = C₁ ^ 2 * X ^ (2 * (1 - δ)) := by rw [Real.rpow_two]
    have hceil : C₁ ^ 2 ≤ ((⌈C₁ ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (C₁ ^ 2); push_cast; linarith
    have hnn : (0 : ℝ) ≤ X ^ (2 * (1 - δ)) := by positivity
    have hc_nn : (0 : ℝ) ≤ ((⌈C₁ ^ 2⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Fine-grained many-one reduction `(OV, L^2) ≤_{m,FGR} ({G | ediam = 3}, L^2)`.** -/
theorem fineGrainedManyOneReducible_OV_diamThree :
    FineGrainedManyOneReducible encOV encGraph OV ovQuadTime
      {G : Graph | G.induced.ediam = 3} graphQuadTime :=
  fineGrainedManyOneReducible_OV_diameterSep (fun _ h => h) fun _ h h3 => by
    change _ = 3 at h3
    rw [h] at h3
    exact absurd h3 (by decide)

private theorem fineGrainedManyOneReducible_OV_diamLeTwoCompl :
    FineGrainedManyOneReducible encOV encGraph OV ovQuadTime
      ({G : Graph | G.induced.ediam ≤ 2}ᶜ) graphQuadTime :=
  fineGrainedManyOneReducible_OV_diameterSep
    (fun _ h => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, h]
      decide)
    (fun _ h => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, h]
      exact le_rfl)

/-- **Fine-grained Turing reduction `(OV, L^2) ≤_{T,FGR} ({G | ediam ≤ 2}, L^2)`**, via one negated
oracle query to the deduplicated sparse diameter gadget. -/
theorem fineGrainedTuringReducible_OV_diamLeTwo :
    FineGrainedTuringReducible encOV encGraph OV ovQuadTime
      {G : Graph | G.induced.ediam ≤ 2} graphQuadTime := by
  simpa only [compl_compl] using
    (fineGrainedManyOneReducible_OV_diamLeTwoCompl.toTuring
      fun p => zero_le_one.trans (one_le_ovQuadTime p)).compl_right
      fun p => zero_le_one.trans (one_le_ovQuadTime p)

/-- **Transitive fine-grained many-one reduction from `SAT` to diameter `3`**:
`(SAT, 2^n · (L+1)^D) ≤_{m,FGR} ({G | ediam = 3}, (L_G+1)^2)`. -/
theorem exists_fineGrainedManyOneReducible_SAT_diamThree :
    ∃ D : ℕ, FineGrainedManyOneReducible encCNF encGraph SAT (satExpTime D)
      {G : Graph | G.induced.ediam = 3} graphQuadTime := by
  obtain ⟨D, hSAT_OV⟩ := exists_fineGrainedManyOneReducible_SAT_OV
  exact ⟨D, hSAT_OV.trans fineGrainedManyOneReducible_OV_diamThree
    fun φ => zero_le_one.trans (one_le_satExpTime D φ)⟩

/-- **Transitive fine-grained Turing reduction from `SAT` to diameter at most `2`**:
`(SAT, 2^n · (L+1)^D) ≤_{T,FGR} ({G | ediam ≤ 2}, (L_G+1)^2)`. -/
theorem exists_fineGrainedTuringReducible_SAT_diamLeTwo :
    ∃ D : ℕ, FineGrainedTuringReducible encCNF encGraph SAT (satExpTime D)
      {G : Graph | G.induced.ediam ≤ 2} graphQuadTime := by
  obtain ⟨D, hSAT_OV⟩ := exists_fineGrainedManyOneReducible_SAT_OV
  have hSAT_compl := hSAT_OV.trans fineGrainedManyOneReducible_OV_diamLeTwoCompl
    fun φ => zero_le_one.trans (one_le_satExpTime D φ)
  exact ⟨D, by
    simpa only [compl_compl] using
      (hSAT_compl.toTuring fun φ => zero_le_one.trans (one_le_satExpTime D φ)).compl_right
        fun φ => zero_le_one.trans (one_le_satExpTime D φ)⟩

/-- **Transitive fine-grained Turing reduction from `k`-SAT to diameter at most `2`**. -/
theorem exists_fineGrainedTuringReducible_KSAT_diamLeTwo (k : ℕ) :
    ∃ D : ℕ, FineGrainedTuringReducible encCNF encGraph (KSAT k) (satExpTime D)
      {G : Graph | G.induced.ediam ≤ 2} graphQuadTime := by
  obtain ⟨D, hK_OV⟩ := exists_fineGrainedManyOneReducible_KSAT_OV k
  have hK_compl := hK_OV.trans fineGrainedManyOneReducible_OV_diamLeTwoCompl
    fun φ => zero_le_one.trans (one_le_satExpTime D φ)
  exact ⟨D, by
    simpa only [compl_compl] using
      (hK_compl.toTuring fun φ => zero_le_one.trans (one_le_satExpTime D φ)).compl_right
        fun φ => zero_le_one.trans (one_le_satExpTime D φ)⟩

end OVAndSATToDiameter

/-! ### : Sparse-graph quadratic diameter lower bounds under `LowDimOVH` and `SETH` -/

section SparseDiameterLowerBounds

/-- **Unconditional sparse-diameter to low-dimension `OV` transfer**: any procedure separating
diameter `≤ 2` from diameter `3` on `(2 * c + 5)`-log-sparse graphs within time
`O((L + 1) ^ (2 - ε))` yields a decider agreeing with `OV` on `c`-low-dimensional instances within
time `O((L_OV + 1) ^ (2 - min ε 1 / 2))`. -/
theorem DecidableInTimeO.decidableInTimeO_lowDimOV_of_sparseDiameter (c : ℕ) {ε : ℝ} (hε : 0 < ε)
    {S : Set Graph}
    (hS₂ : ∀ G : Graph, Graph.IsLogSparse (2 * c + 5) G → G.induced.ediam ≤ 2 → G ∈ S)
    (hS₃ : ∀ G : Graph, Graph.IsLogSparse (2 * c + 5) G → G.induced.ediam = 3 → G ∉ S)
    (hS : DecidableInTimeO S encGraph fun G => (((encGraph G).length : ℝ) + 1) ^ (2 - ε)) :
    ∃ S' : Set (List (List Bool) × List (List Bool)),
      (∀ p, OV.IsLowDim c p → (p ∈ S' ↔ p ∈ OV)) ∧
      DecidableInTimeO S' encOV fun p => (((encOV p).length : ℝ) + 1) ^ (2 - min ε 1 / 2) := by
  obtain ⟨g, t, cg, hg, hgS, ht⟩ := hS.exists_computableInO
  obtain ⟨D, hred⟩ := OV.exists_computableInO_toSparseDiameter
  obtain ⟨cR, hcR⟩ := hred.length_le
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₁ : ε₀ ≤ 1 := min_le_right ε 1
  have hεε : ε₀ ≤ ε := min_le_left ε 1
  obtain ⟨K, hK, hKb⟩ := Nat.exists_size_add_one_pow_le_mul_rpow D (ε := ε₀ / 4) (by positivity)
  have hdec := ComputableInO.not' (hg.comp hred)
  set r : ℝ := 2 - ε₀ / 2 with hr_def
  set C₁ : ℝ := cR * (K + 1) + 1
  have hC₁1 : 1 ≤ C₁ := by
    have : (0 : ℝ) ≤ cR * (K + 1) := by positivity
    linarith
  set C₂ : ℝ := K + cg * C₁ ^ 2 + cg
  refine ⟨{p | OV.toSparseDiameter p ∉ S}, fun p hlow => ?_, ?_⟩
  · have hsp : Graph.IsLogSparse (2 * c + 5) (OV.toSparseDiameter p) :=
      OV.isLogSparse_toSparseDiameter hlow
    have hdiam := OV.ediam_toSparseDiameter p
    simp only [Set.mem_ofPred_eq]
    by_cases hp : p ∈ OV <;> simp only [hp, ↓reduceIte] at hdiam
    · exact ⟨fun _ => hp, fun _ => hS₃ _ hsp hdiam⟩
    · exact ⟨fun hnot => (hnot (hS₂ _ hsp hdiam.le)).elim, fun h => (hp h).elim⟩
  · refine (DecidableInTimeO.of_computableInO hdec (fun p => ?_) (fun p => le_rfl)).mono
        (⌈C₂⌉₊ + 1) (fun p => ?_) (fun p => by positivity)
    · simp only [Set.mem_ofPred_eq, Function.comp_apply, Bool.not_eq_true', hgS]
      cases g (OV.toSparseDiameter p) <;> simp
    · set X : ℝ := ((encOV p).length : ℝ) + 1
      have hX1 : 1 ≤ X := by linarith [(Nat.cast_nonneg (encOV p).length : (0 : ℝ) ≤ _)]
      have hX0 : 0 < X := by linarith
      have hT : ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D : ℕ) : ℝ) ≤
          K * X ^ (1 + ε₀ / 4) := by
        push_cast
        rw [Real.rpow_add hX0, Real.rpow_one]
        have := hKb (encOV p).length
        push_cast at this
        calc X * ((Nat.size (encOV p).length : ℝ) + 1) ^ D ≤ X * (K * X ^ (ε₀ / 4)) := by gcongr
          _ = K * (X * X ^ (ε₀ / 4)) := by ring
      have hLG : ((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1 ≤ C₁ * X ^ (1 + ε₀ / 4) := by
        have h' : ((encGraph (OV.toSparseDiameter p)).length : ℝ) ≤
            cR * ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D : ℕ) + 1) := by
          exact_mod_cast hcR p
        have hXp : 1 ≤ X ^ (1 + ε₀ / 4) := Real.one_le_rpow hX1 (by positivity)
        have hcR0 : (0 : ℝ) ≤ cR := Nat.cast_nonneg cR
        have := mul_le_mul_of_nonneg_left hT hcR0
        dsimp only [C₁]
        nlinarith
      have hLG1 : (1 : ℝ) ≤ ((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg (encGraph (OV.toSparseDiameter p)).length : (0 : ℝ) ≤ _)]
      have hLGr : (((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1) ^ (2 - ε) ≤
          C₁ ^ 2 * X ^ r := by
        calc (((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1) ^ (2 - ε)
            ≤ (((encGraph (OV.toSparseDiameter p)).length : ℝ) + 1) ^ (2 - ε₀) :=
              Real.rpow_le_rpow_of_exponent_le hLG1 (by linarith)
          _ ≤ (C₁ * X ^ (1 + ε₀ / 4)) ^ (2 - ε₀) :=
              Real.rpow_le_rpow (by positivity) hLG (by linarith)
          _ = C₁ ^ (2 - ε₀) * X ^ ((1 + ε₀ / 4) * (2 - ε₀)) := by
              rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hX0.le]
          _ ≤ C₁ ^ (2 : ℝ) * X ^ r := by
              refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC₁1 (by linarith))
                (Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith [hr_def]))
                (by positivity) (by positivity)
          _ = C₁ ^ 2 * X ^ r := by rw [Real.rpow_two]
      have htLG : (t (OV.toSparseDiameter p) : ℝ) ≤ cg * (C₁ ^ 2 * X ^ r) + cg :=
        (ht _).trans (by
          have := mul_le_mul_of_nonneg_left hLGr (Nat.cast_nonneg cg)
          linarith)
      have hXr : X ^ (1 + ε₀ / 4) ≤ X ^ r :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hr_def])
      have hXge1 : (1 : ℝ) ≤ X ^ r := Real.one_le_rpow hX1 (by linarith [hr_def])
      have hC2 : C₂ ≤ ((⌈C₂⌉₊ + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil C₂; push_cast; linarith
      have hc_nn : (0 : ℝ) ≤ ((⌈C₂⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcg_nn : (0 : ℝ) ≤ cg := Nat.cast_nonneg cg
      change ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D +
        t (OV.toSparseDiameter p) : ℕ) : ℝ) ≤ _
      have hsum : ((((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D : ℕ) : ℝ) +
          (t (OV.toSparseDiameter p) : ℝ) ≤ C₂ * X ^ r := by
        dsimp only [C₂]
        have h1 : K * X ^ (1 + ε₀ / 4) ≤ K * X ^ r :=
          mul_le_mul_of_nonneg_left hXr (zero_le_one.trans hK)
        have h2 : (cg : ℝ) ≤ cg * X ^ r := le_mul_of_one_le_right hcg_nn hXge1
        linarith
      have hmul : C₂ * X ^ r ≤ ((⌈C₂⌉₊ + 1 : ℕ) : ℝ) * X ^ r :=
        mul_le_mul_of_nonneg_right hC2 (by positivity)
      push_cast at hsum hmul hc_nn ⊢
      linarith

/-- **Sparse-graph diameter lower bound in encoded length under `LowDimOVH`**: for every `ε > 0`
there is a sparsity constant `C` such that no algorithm separates diameter `≤ 2` from diameter `3`
on `Graph.IsLogSparse C` graphs in time `O((L + 1) ^ (2 - ε))`. -/
theorem not_decidableInTimeO_sparseDiameter_of_lowDimOVH (hL : LowDimOVH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ S : Set Graph,
      (∀ G : Graph, Graph.IsLogSparse C G → G.induced.ediam ≤ 2 → G ∈ S) →
      (∀ G : Graph, Graph.IsLogSparse C G → G.induced.ediam = 3 → G ∉ S) →
      ¬DecidableInTimeO S encGraph fun G => (((encGraph G).length : ℝ) + 1) ^ (2 - ε) := by
  obtain ⟨c, hc⟩ := hL (min ε 1 / 2) (half_pos (lt_min hε one_pos))
  exact ⟨2 * c + 5, fun S hS₂ hS₃ hdec =>
    hc (hdec.decidableInTimeO_lowDimOV_of_sparseDiameter c hε hS₂ hS₃)⟩

/-- **Sparse-graph quadratic diameter lower bound in `|V|` under `LowDimOVH`**: for every `ε > 0`
there is a sparsity constant `C` such that on `C`-log-sparse graphs (`|E| = O(|V| log |V|)`), no
algorithm separates diameter `≤ 2` from diameter `3` in time `O(|V| ^ (2 - ε) + L)`. -/
theorem not_decidableInTimeO_sparseDiameter_vertices_of_lowDimOVH (hL : LowDimOVH) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℕ, ∀ S : Set Graph,
      (∀ G : Graph, Graph.IsLogSparse C G → G.induced.ediam ≤ 2 → G ∈ S) →
      (∀ G : Graph, Graph.IsLogSparse C G → G.induced.ediam = 3 → G ∉ S) →
      ¬DecidableInTimeO S encGraph fun G =>
        (G.vertices.length : ℝ) ^ (2 - ε) + (encGraph G).length := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  obtain ⟨C, hC⟩ := not_decidableInTimeO_sparseDiameter_of_lowDimOVH hL hε₀
  refine ⟨C, fun S hS₂ hS₃ hdec => hC S hS₂ hS₃
    (hdec.mono 2 (fun G => ?_) (fun G => by positivity))⟩
  have hVL : G.vertices.length ≤ (encGraph G).length := G.length_vertices_le_encGraph
  have hL1 : (1 : ℝ) ≤ ((encGraph G).length : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg (encGraph G).length : (0 : ℝ) ≤ _)]
  have h1 : (G.vertices.length : ℝ) ^ (2 - ε) ≤
      (((encGraph G).length : ℝ) + 1) ^ (2 - ε₀) := by
    rcases Nat.eq_zero_or_pos G.vertices.length with h0 | h0
    · rw [h0, Nat.cast_zero]
      by_cases h2 : 2 - ε = 0
      · rw [h2, Real.rpow_zero]
        exact Real.one_le_rpow hL1 (by linarith [min_le_right ε 1])
      · rw [Real.zero_rpow h2]; positivity
    · have hV1 : (1 : ℝ) ≤ G.vertices.length := by exact_mod_cast h0
      have hVLe : (G.vertices.length : ℝ) ≤ ((encGraph G).length : ℝ) + 1 := by
        exact_mod_cast Nat.le_succ_of_le hVL
      exact (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [min_le_left ε 1])).trans
        (Real.rpow_le_rpow (by positivity) hVLe (by linarith [min_le_right ε 1]))
  have h2 : ((encGraph G).length : ℝ) ≤ (((encGraph G).length : ℝ) + 1) ^ (2 - ε₀) :=
    calc ((encGraph G).length : ℝ) ≤ ((encGraph G).length : ℝ) + 1 := by linarith
      _ = (((encGraph G).length : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (((encGraph G).length : ℝ) + 1) ^ (2 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [min_le_right ε 1])
  push_cast
  linarith

/-- **Sparse-graph quadratic diameter lower bound directly from `SETH`**: under `SETH`, for every
`ε > 0`, there is a sparsity constant `C` such that separating diameter `≤ 2` from diameter `3` on
`C`-log-sparse graphs (`|E| = O(|V| log |V|)`) requires more than `O(|V| ^ (2 - ε) + L)` time. -/
theorem not_decidableInTimeO_sparseDiameter_vertices_of_SETH (hSETH : SETH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ S : Set Graph,
      (∀ G : Graph, Graph.IsLogSparse C G → G.induced.ediam ≤ 2 → G ∈ S) →
      (∀ G : Graph, Graph.IsLogSparse C G → G.induced.ediam = 3 → G ∉ S) →
      ¬DecidableInTimeO S encGraph fun G =>
        (G.vertices.length : ℝ) ^ (2 - ε) + (encGraph G).length :=
  not_decidableInTimeO_sparseDiameter_vertices_of_lowDimOVH (LowDimOVH_of_SETH hSETH) hε

end SparseDiameterLowerBounds

/-! ### : `(3 / 2 - ε)`-approximation hardness of Graph Diameter -/

section DiameterApproximationHardness

/-- **Inapproximability of Graph Diameter within `< 3 / 2` under `OVH`** (in encoded length):
for every `ε > 0` and approximation ratio `ρ < 3 / 2`, no `O(L ^ (2 - ε))`-time algorithm outputs
a rational `ρ`-approximation to graph diameter. -/
theorem not_computableInTimeO_diameterApprox_of_OVH (hOVH : OVH) {ε ρ : ℝ} (hε : 0 < ε)
    (hρ : ρ < 3 / 2) {est : Graph → ℕ × ℕ} (hApprox : IsDiameterApprox ρ est) :
    ¬ComputableInTimeO est encGraph (encPair encNat encNat)
      fun G => ((encGraph G).length : ℝ) ^ (2 - ε) := by
  intro hComp
  obtain ⟨S, hS₂, hS₃, hdec⟩ := hComp.decidableInTimeO_diameterSep_of_approxOn hρ
    (fun G => Real.rpow_nonneg (Nat.cast_nonneg _) _) hApprox
  exact not_decidableInTimeO_diameter_of_OVH hOVH hε
    (fun G h => hS₂ G trivial h) (fun G h => hS₃ G trivial h) hdec

/-- **Inapproximability of Graph Diameter within `< 3 / 2` under `OVH`** (in `|V| + |E|`):
for every `ε > 0` and `ρ < 3 / 2`, no `O((|V| + |E|) ^ (2 - ε) + L)`-time algorithm outputs a
rational `ρ`-approximation to graph diameter. -/
theorem not_computableInTimeO_diameterApprox_size_of_OVH (hOVH : OVH) {ε ρ : ℝ} (hε : 0 < ε)
    (hρ : ρ < 3 / 2) {est : Graph → ℕ × ℕ} (hApprox : IsDiameterApprox ρ est) :
    ¬ComputableInTimeO est encGraph (encPair encNat encNat)
      fun G => ((G.vertices.length + G.edges.length : ℕ) : ℝ) ^ (2 - ε) + (encGraph G).length := by
  intro hComp
  obtain ⟨S, hS₂, hS₃, hdec⟩ := hComp.decidableInTimeO_diameterSep_of_approxOn hρ
    (fun G => by positivity) hApprox
  exact not_decidableInTimeO_diameter_size_of_OVH hOVH hε
    (fun G h => hS₂ G trivial h) (fun G h => hS₃ G trivial h) hdec

/-- **Inapproximability of Sparse Graph Diameter within `< 3 / 2` under `LowDimOVH`**:
for every `ε > 0` and `ρ < 3 / 2`, there is a sparsity constant `C` such that no
`O(|V| ^ (2 - ε) + L)`-time algorithm outputs a rational `ρ`-approximation to diameter on
`C`-log-sparse graphs (`|E| = O(|V| log |V|)`). -/
theorem not_computableInTimeO_sparseDiameterApprox_of_lowDimOVH (hL : LowDimOVH) {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : ρ < 3 / 2) :
    ∃ C : ℕ, ∀ est : Graph → ℕ × ℕ,
      IsDiameterApproxOn (Graph.IsLogSparse C) ρ est →
      ¬ComputableInTimeO est encGraph (encPair encNat encNat)
        fun G => (G.vertices.length : ℝ) ^ (2 - ε) + (encGraph G).length := by
  obtain ⟨C, hC⟩ := not_decidableInTimeO_sparseDiameter_vertices_of_lowDimOVH hL hε
  refine ⟨C, fun est hApprox hComp => ?_⟩
  obtain ⟨S, hS₂, hS₃, hdec⟩ := hComp.decidableInTimeO_diameterSep_of_approxOn hρ
    (fun G => by positivity) hApprox
  exact hC S hS₂ hS₃ hdec

/-- **Inapproximability of Sparse Graph Diameter within `< 3 / 2` directly from `SETH`**. -/
theorem not_computableInTimeO_sparseDiameterApprox_of_SETH (hSETH : SETH) {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : ρ < 3 / 2) :
    ∃ C : ℕ, ∀ est : Graph → ℕ × ℕ,
      IsDiameterApproxOn (Graph.IsLogSparse C) ρ est →
      ¬ComputableInTimeO est encGraph (encPair encNat encNat)
        fun G => (G.vertices.length : ℝ) ^ (2 - ε) + (encGraph G).length :=
  not_computableInTimeO_sparseDiameterApprox_of_lowDimOVH (LowDimOVH_of_SETH hSETH) hε hρ

end DiameterApproximationHardness

/-! ### : Concrete non-vacuity witnesses and tightness of `3 / 2` -/

section Examples

/-- Concrete positive witness: `([[true, false]], [[false, true]])` is `1`-low-dimensional and lies
in `LowDimOV 1`. -/
theorem OV.isLowDim_example_true :
    OV.IsLowDim 1 ([[true, false]], [[false, true]]) ∧
      ([[true, false]], [[false, true]]) ∈ LowDimOV 1 := by
  have hlow : OV.IsLowDim 1 ([[true, false]], [[false, true]]) := by
    unfold OV.IsLowDim OV.dim listMax
    decide
  have horth : ([[true, false]], [[false, true]]) ∈ OV :=
    ⟨[true, false], by simp, [false, true], by simp, by decide⟩
  exact ⟨hlow, horth, hlow⟩

/-- Concrete negative witness: `([[true, true, true, true]], [[]])` fails `OV.IsLowDim 1` since its
dimension `4` exceeds `1 * Nat.size 2 + 1 = 3`. -/
theorem OV.not_isLowDim_example_false :
    ¬OV.IsLowDim 1 ([[true, true, true, true]], [[]]) := by
  unfold OV.IsLowDim OV.dim listMax
  decide

/-- Concrete satisfiable 2-CNF witness for the split-and-list map `toOV`. -/
theorem toOV_example_sat :
    toOV [[(0, true), (1, false)], [(0, false), (1, true)]] ∈ OV :=
  (toOV_mem_OV_iff _).mpr ⟨fun _ => true, by decide⟩

/-- Concrete unsatisfiable 1-CNF witness for the split-and-list map `toOV`. -/
theorem toOV_example_unsat :
    toOV [[(0, true)], [(0, false)]] ∉ OV :=
  mt (toOV_mem_OV_iff _).mp fun ⟨σ, hσ⟩ => by cases h : σ 0 <;> simp [h] at hσ

/-- Concrete orthogonal witness for `OV.toSparseDiameter`: extended diameter `3`, duplicate-free
lists, exact vertex count `8`, and `Graph.IsLogSparse 7`. -/
theorem toSparseDiameter_example_orth :
    let G := OV.toSparseDiameter ([[true, false]], [[false, true]])
    G.induced.ediam = 3 ∧ G.vertices.Nodup ∧ G.edges.Nodup ∧ G.vertices.length = 8 ∧
      Graph.IsLogSparse 7 G := by
  have horth : ([[true, false]], [[false, true]]) ∈ OV := OV.isLowDim_example_true.2.1
  have hlow : OV.IsLowDim 1 ([[true, false]], [[false, true]]) := OV.isLowDim_example_true.1
  have hdiam : (OV.toSparseDiameter ([[true, false]], [[false, true]])).induced.ediam = 3 := by
    have h := OV.ediam_toSparseDiameter ([[true, false]], [[false, true]])
    simpa only [horth, ↓reduceIte] using h
  have hdim : OV.dim ([[true, false]], [[false, true]]) = 2 := by
    unfold OV.dim listMax; decide
  have hlen : (OV.toSparseDiameter ([[true, false]], [[false, true]])).vertices.length = 8 := by
    rw [OV.length_toSparseDiameter_vertices, hdim]
    rfl
  have hsp : Graph.IsLogSparse 7 (OV.toSparseDiameter ([[true, false]], [[false, true]])) := by
    have h := OV.isLogSparse_toSparseDiameter hlow
    have h7 : 2 * 1 + 5 = 7 := by norm_num
    rwa [h7] at h
  exact ⟨hdiam, OV.toSparseDiameter_vertices_nodup _, OV.toSparseDiameter_edges_nodup _, hlen, hsp⟩

/-- Concrete non-orthogonal witness for `OV.toSparseDiameter`: extended diameter `2` and
`Graph.IsLogSparse 7`. -/
theorem toSparseDiameter_example_nonOrth :
    let G := OV.toSparseDiameter ([[true, false]], [[true, true]])
    G.induced.ediam = 2 ∧ Graph.IsLogSparse 7 G := by
  have hno : ([[true, false]], [[true, true]]) ∉ OV := by
    rintro ⟨a, ha, b, hb, horth⟩
    simp only [List.mem_singleton] at ha hb
    subst ha; subst hb
    rcases horth 0 with h | h <;> simp at h
  have hlow : OV.IsLowDim 1 ([[true, false]], [[true, true]]) := by
    unfold OV.IsLowDim OV.dim listMax; decide
  have hdiam : (OV.toSparseDiameter ([[true, false]], [[true, true]])).induced.ediam = 2 := by
    have h := OV.ediam_toSparseDiameter ([[true, false]], [[true, true]])
    simpa only [hno, ↓reduceIte] using h
  have hsp : Graph.IsLogSparse 7 (OV.toSparseDiameter ([[true, false]], [[true, true]])) := by
    have h := OV.isLogSparse_toSparseDiameter hlow
    have h7 : 2 * 1 + 5 = 7 := by norm_num
    rwa [h7] at h
  exact ⟨hdiam, hsp⟩

/-- Concrete empty-instance witness for `OV.toSparseDiameter`: padding vertices keep diameter `2`
with exactly `4` vertices. -/
theorem toSparseDiameter_example_empty :
    (OV.toSparseDiameter ([], [])).induced.ediam = 2 ∧
      (OV.toSparseDiameter ([], [])).vertices.length = 4 := by
  have hno : (([], []) : List (List Bool) × List (List Bool)) ∉ OV := by
    rintro ⟨a, ha, -⟩
    simp at ha
  have hdiam : (OV.toSparseDiameter ([], [])).induced.ediam = 2 := by
    have h := OV.ediam_toSparseDiameter ([], [])
    simpa only [hno, ↓reduceIte] using h
  have hlen : (OV.toSparseDiameter ([], [])).vertices.length = 4 := by
    rw [OV.length_toSparseDiameter_vertices]
    rfl
  exact ⟨hdiam, hlen⟩

/-- Non-vacuity witness for `FineGrainedManyOneReducible` on `OV` with `ovQuadTime`. -/
theorem fineGrainedManyOneReducible_OV_refl :
    FineGrainedManyOneReducible encOV encOV OV ovQuadTime OV ovQuadTime :=
  FineGrainedManyOneReducible.refl one_le_ovQuadTime ⟨1 / 2, by norm_num, 1, fun p => by
    have hpow : (ovQuadTime p) ^ (1 - (1 : ℝ) / 2) = ((encOV p).length : ℝ) + 1 := by
      unfold ovQuadTime
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    push_cast
    linarith⟩

/-- **Tightness of the `3 / 2` approximation threshold**: on graphs of diameter `2` or `3`, the
constant estimator `(3, 1)` achieves exact factor `3 / 2` in constant time `O(1)`. -/
theorem isDiameterApproxOn_threeHalves_tight :
    IsDiameterApproxOn (fun G : Graph => G.induced.ediam = 2 ∨ G.induced.ediam = 3)
      (3 / 2) (fun _ => (3, 1)) ∧
    ComputableInTimeO (fun _ : Graph => (3, 1)) encGraph (encPair encNat encNat) (fun _ => 1) := by
  refine ⟨fun G hG => ⟨Nat.one_pos, fun d hd => ?_⟩, ?_⟩
  · rcases hG with h2 | h3
    · have hd2 : d = 2 := by
        have : (d : ℕ∞) = 2 := hd.symm.trans h2
        exact_mod_cast this
      subst hd2
      norm_num
    · have hd3 : d = 3 := by
        have : (d : ℕ∞) = 3 := hd.symm.trans h3
        exact_mod_cast this
      subst hd3
      norm_num
  · obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const (α := Graph) (encIn := encGraph)
      (encOut := encPair encNat encNat) (3, 1)
    exact ⟨c, fun _ => c, fun _ => 0, fun _ => by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)], hc⟩

/-- Non-vacuity witness for `IsDiameterApprox`: exact finite diameter achieves factor `1`. -/
theorem isDiameterApprox_exact_one :
    IsDiameterApprox 1 (fun G : Graph => (G.induced.ediam.toNat, 1)) := by
  intro G _
  refine ⟨Nat.one_pos, fun d hd => ?_⟩
  simp [hd]

end Examples

end Cslib.Complexity
