/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Classes.LowerBounds
public import CslibFrontier.Computability.Communication.Corruption
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combined corruption and `1`-monochromatic lower bounds and separations

This module formalizes the combined corruption and `1`-monochromatic rectangle lower-bound engine
for `P^{NP[1],cc}`, `ZPP^{NP[1],cc}`, and `coDP^cc`, connects it to `Cslib.Communication.Corrupted`,
and applies it to establish exponential separations between `US^cc`, `MA^cc`, `coDP^cc`, and
`ZPP^{NP[1],cc}`:

1. **Combined corruption + `1`-monochromatic rectangle engine**:
   - `IsOneMono` and `HasCorrMonoBound`: a pair of probability distributions `(μ₀, μ₁)` supported
     on `0`- and `1`-inputs such that every rectangle satisfies `μ₀(R) ≤ C · μ₁(R) + δ` and every
     `1`-monochromatic rectangle satisfies `μ₁(R) ≤ δ`.
   - `hasCorrMonoBound_to_corrupted`: embeds any total `HasCorrMonoBound` instance directly into
     `Cslib.Communication.Corrupted` on the balanced mixture `(μ₀ + μ₁) / 2`.
   - `corrMono_zppNP1_and_coDP_lb`: lower bounds `P^{NP[1],cc}`, `ZPP^{NP[1],cc}`, and `coDP^cc`.
   - `corrMono_neither_half_alone_suffices`: shows that neither the `1`-monochromatic bound alone
     (satisfied by `EQ_n`) nor the corruption bound alone (shared by `INTER_n`) rules out
     logarithmic-cost `P^{NP[1],cc}` protocols.
2. **Unique set intersection (`Unique-Inter_n`) and `US^cc` separations**:
   - First-principles hypergeometric concentration (`hypergeom_low_degree_tail_bound`) and
     partition-involution corruption bound (`disj_corr_bound`) on `n = 128 * s - 1`.
   - `1`-monochromatic rectangle bound (`uniqueInter_oneMono_bound`) on `Unique-Inter_n`.
   - Exponential separations `US^cc ⊈ ZPP^{NP[1],cc}` and `US^cc ⊈ coDP^cc`
     (`us_not_sub_zppNP1_and_coDP`).
3. **Block equality (`Block-EQ_{m, b}`) and `MA^cc ⊈ ZPP^{NP[1],cc}`**:
   - Constant-depth `MA^cc` upper bound for `Block-EQ_{m, b}` (`O(log m)` Merlin bits + 4 Arthur
     communication bits).
   - Valid-triple block embedding (`validBlockTriples`, `blockPhiA`, `blockPhiB`) lifting the
     set-disjointness corruption and `1`-monochromatic bounds to `Block-EQ_{128s-1, 8+s}`,
     yielding an `Ω(√N)` lower bound for `P^{NP[1],cc}` and `ZPP^{NP[1],cc}` (`ma_not_sub_zppNP1`).

## Main definitions

* `Cslib.Communication.Classes.IsOneMono`, `Cslib.Communication.Classes.HasCorrMonoBound`:
  combined corruption and `1`-monochromatic rectangle lower-bound interface.
* `Cslib.Communication.Classes.uniqueInterFunc`, `Cslib.Communication.Classes.bitStringOfFinset`,
  `Cslib.Communication.Classes.partTriples`, `Cslib.Communication.Classes.disjMu0`,
  `Cslib.Communication.Classes.disjMu1`: unique-intersection problem and hard distributions.
* `Cslib.Communication.Classes.blockEqFunc`, `Cslib.Communication.Classes.validBlockTriples`,
  `Cslib.Communication.Classes.blockPhiA`, `Cslib.Communication.Classes.blockPhiB`: block-equality
  problem and randomized block-embedding gadgets.

## Main results

* `Cslib.Communication.Classes.hasCorrMonoBound_to_corrupted`: bridge to
  `Cslib.Communication.Corrupted`.
* `Cslib.Communication.Classes.corrMono_zppNP1_and_coDP_lb`: lower bounds for `P^{NP[1],cc}`,
  `ZPP^{NP[1],cc}`, and `coDP^cc`.
* `Cslib.Communication.Classes.corrMono_neither_half_alone_suffices`: necessity of both halves.
* `Cslib.Communication.Classes.uniqueInter_corr_and_mono`,
  `Cslib.Communication.Classes.us_not_sub_zppNP1_and_coDP`: `US^cc ⊈ ZPP^{NP[1],cc}` and
  `US^cc ⊈ coDP^cc`.
* `Cslib.Communication.Classes.ma_not_sub_zppNP1`: `MA^cc ⊈ ZPP^{NP[1],cc}`.
-/

@[expose] public section

namespace Cslib.Communication.Classes

open scoped BigOperators
open Cslib.Communication

/-! ##. Combined corruption + `1`-monochromatic lower-bound engine -/

/-- A combinatorial rectangle `R` is `1`-monochromatic for `F` if `R` contains no valid `0`-inputs
of `F`. -/
def IsOneMono {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (F : CommProb X Y) (R : CommRect X Y) : Prop :=
  ∀ (x : X) (y : Y), R.mem x y = true → F.dom x y = true → F.val x y = true

/-- Combined `(C, δ)` corruption and `1`-monochromatic rectangle bound for `F`: probability
distributions `μ₀` (supported on valid `0`-inputs) and `μ₁` (supported on valid `1`-inputs) with
`0 < C`, `0 ≤ δ`, `μ₀(R) ≤ C · μ₁(R) + δ` on every rectangle `R`, and `μ₁(R) ≤ δ` on every
`1`-monochromatic rectangle `R`. -/
def HasCorrMonoBound {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (F : CommProb X Y) (μ₀ μ₁ : X × Y → ℝ) (C δ : ℝ) : Prop :=
  IsProbWeight μ₀ ∧
  IsProbWeight μ₁ ∧
  (∀ p : X × Y, ¬(F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = false) → μ₀ p = 0) ∧
  (∀ p : X × Y, ¬(F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = true) → μ₁ p = 0) ∧
  0 < C ∧ 0 ≤ δ ∧
  (∀ R : CommRect X Y, rectMass μ₀ R ≤ C * rectMass μ₁ R + δ) ∧
  (∀ R : CommRect X Y, IsOneMono F R → rectMass μ₁ R ≤ δ)

/-- Bridge to `Cslib.Communication.Corrupted`: every total `HasCorrMonoBound` instance gives a
balanced mixture `ν : PMF (X × Y)` assigning probability `1 / 2` to `F⁻¹(false)` under which `F` is
`(1 / C, δ / (2 * C))`-corrupted on `false`. -/
theorem hasCorrMonoBound_to_corrupted {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {F : X → Y → Bool} {μ₀ μ₁ : X × Y → ℝ} {C δ : ℝ}
    (hB : HasCorrMonoBound (CommProb.ofTotal F) μ₀ μ₁ C δ) :
    ∃ ν : PMF (X × Y),
      (ν.toOuterMeasure {q | F q.1 q.2 = false}).toReal = 1 / 2 ∧
      Corrupted ν F false (1 / C) (δ / (2 * C)) := by
  classical
  rcases hB with ⟨hμ₀, hμ₁, hsupp₀, hsupp₁, hC_pos, _, hcorr, _⟩
  have hnn : ∀ p : X × Y, 0 ≤ (μ₀ p + μ₁ p) / 2 :=
    fun p => div_nonneg (add_nonneg (hμ₀.1 p) (hμ₁.1 p)) zero_le_two
  let ν : PMF (X × Y) := PMF.ofFintype (fun p => ENNReal.ofReal ((μ₀ p + μ₁ p) / 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hnn p]
    have h1 : (∑ p : X × Y, (μ₀ p + μ₁ p) / 2) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hμ₀.2, hμ₁.2]
      norm_num
    rw [h1, ENNReal.ofReal_one])
  have hν_toReal : ∀ p : X × Y, (ν p).toReal = (μ₀ p + μ₁ p) / 2 := fun p => by
    simp only [ν, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn p)]
  have hzero_on_true : ∀ p : X × Y, F p.1 p.2 = true → μ₀ p = 0 := fun p ht =>
    hsupp₀ p (by simp [CommProb.ofTotal, ht])
  have hzero_on_false : ∀ p : X × Y, F p.1 p.2 = false → μ₁ p = 0 := fun p hf =>
    hsupp₁ p (by simp [CommProb.ofTotal, hf])
  refine ⟨ν, ?_, fun A B => ?_⟩
  · rw [Probability.PMF.toOuterMeasure_apply_toReal]
    trans ∑ p : X × Y, μ₀ p / 2
    · refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · have hF : F p.1 p.2 = false := hp
        rw [hν_toReal, hzero_on_false p hF, add_zero]
      · have hF : F p.1 p.2 = true := by cases h : F p.1 p.2 <;> simp_all
        rw [hzero_on_true p hF, zero_div]
    · simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hμ₀.2]
  · let R : CommRect X Y := ⟨A, B⟩
    have hmass0 : (∑ x ∈ A, ∑ y ∈ B, if F x y = false then (ν (x, y)).toReal else 0) =
        rectMass μ₀ R / 2 := by
      unfold rectMass
      rw [Fintype.sum_prod_type, Finset.sum_div]
      have hrow : ∀ x : X,
          (∑ y : Y, if R.mem x y = true then μ₀ (x, y) else 0) / 2 =
          if x ∈ A then ∑ y ∈ B, if F x y = false then (ν (x, y)).toReal else 0 else 0 := by
        intro x
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte, Finset.sum_div]
          have hinner : ∀ y : Y,
              (if R.mem x y = true then μ₀ (x, y) else 0) / 2 =
              if y ∈ B then (if F x y = false then (ν (x, y)).toReal else 0) else 0 := by
            intro y
            by_cases hy : y ∈ B
            · simp only [R, CommRect.mem, hx, hy, decide_true, Bool.and_self, ↓reduceIte,
                hν_toReal]
              cases hF : F x y
              · simp only [↓reduceIte, hzero_on_false (x, y) hF, add_zero]
              · simp only [Bool.true_eq_false, ↓reduceIte, hzero_on_true (x, y) hF, zero_div]
            · simp [R, CommRect.mem, hx, hy]
          simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_zero fun y _ => by simp [R, CommRect.mem, hx], zero_div]
      simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hmass1 : (∑ x ∈ A, ∑ y ∈ B, if F x y = false then 0 else (ν (x, y)).toReal) =
        rectMass μ₁ R / 2 := by
      unfold rectMass
      rw [Fintype.sum_prod_type, Finset.sum_div]
      have hrow : ∀ x : X,
          (∑ y : Y, if R.mem x y = true then μ₁ (x, y) else 0) / 2 =
          if x ∈ A then ∑ y ∈ B, if F x y = false then 0 else (ν (x, y)).toReal else 0 := by
        intro x
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte, Finset.sum_div]
          have hinner : ∀ y : Y,
              (if R.mem x y = true then μ₁ (x, y) else 0) / 2 =
              if y ∈ B then (if F x y = false then 0 else (ν (x, y)).toReal) else 0 := by
            intro y
            by_cases hy : y ∈ B
            · simp only [R, CommRect.mem, hx, hy, decide_true, Bool.and_self, ↓reduceIte,
                hν_toReal]
              cases hF : F x y
              · simp only [↓reduceIte, hzero_on_false (x, y) hF, zero_div]
              · simp only [Bool.true_eq_false, ↓reduceIte, hzero_on_true (x, y) hF, zero_add]
            · simp [R, CommRect.mem, hx, hy]
          simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_zero fun y _ => by simp [R, CommRect.mem, hx], zero_div]
      simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hmass0, hmass1]
    have hc := div_le_div_of_nonneg_right (hcorr R) (by positivity : (0 : ℝ) ≤ 2 * C)
    have h2C : (2 * C : ℝ) ≠ 0 := by positivity
    have h1 : (1 / C) * (rectMass μ₀ R / 2) = rectMass μ₀ R / (2 * C) := by
      field_simp [hC_pos.ne']
    have h2 : (C * rectMass μ₁ R + δ) / (2 * C) = rectMass μ₁ R / 2 + δ / (2 * C) := by
      field_simp [hC_pos.ne']
    linarith

/-- **Combined corruption + `1`-monochromatic lower-bound engine**:
under `HasCorrMonoBound F μ₀ μ₁ C δ`:
1. every deterministic `P^{NP[1],cc}` protocol of witness length `k` and depth `≤ c` satisfies
   `1 ≤ (C + 2) * 2^(c + k) * δ`;
2. every `ZPP^{NP[1],cc}` protocol of witness length `k`, depth `≤ c`, and abort probability `≤ η`
   satisfies `1 - (1 + C) * η ≤ (C + 2) * 2^(c + k) * δ`;
3. every `coDP^cc` protocol of cost `k` satisfies `1 ≤ (C + 1) * 4^k * δ`. -/
theorem corrMono_zppNP1_and_coDP_lb {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {F : CommProb X Y} {μ₀ μ₁ : X × Y → ℝ} {C δ : ℝ}
    (hB : HasCorrMonoBound F μ₀ μ₁ C δ) :
    (∀ {k c : ℕ} (PiFam : PNP1Protocol X Y Bool k),
      PiFam.base.depth ≤ c → ComputesPNP1 PiFam F →
      1 ≤ (C + 2) * (2 ^ (c + k) : ℝ) * δ) ∧
    (∀ {Ω : Type} [Fintype Ω] {k c : ℕ} {η : ℝ} (w : Ω → ℝ)
        (PiFam : Ω → PNP1Protocol X Y TernaryOut k),
      (∀ ω, (PiFam ω).base.depth ≤ c) → ComputesZPPNP1 w PiFam F η →
      1 - (1 + C) * η ≤ (C + 2) * (2 ^ (c + k) : ℝ) * δ) ∧
    (∀ {k : ℕ} (PiFam : DPProtocol X Y k),
      ComputesCoDP PiFam F → 1 ≤ (C + 1) * (4 ^ k : ℝ) * δ) := by
  classical
  rcases hB with ⟨hμ₀, hμ₁, hsupp₀, hsupp₁, hC_pos, hδ_nn, hcorr, hmono⟩
  have hsingle_ternary : ∀ {k c : ℕ} (P : PNP1Protocol X Y TernaryOut k),
      P.base.depth ≤ c →
      (∀ x y, F.dom x y = true →
        P.eval x y = TernaryOut.ofBool (F.val x y) ∨ P.eval x y = .bot) →
      let abort₀ := ∑ p : X × Y, if P.eval p.1 p.2 = .bot then μ₀ p else 0
      let abort₁ := ∑ p : X × Y, if P.eval p.1 p.2 = .bot then μ₁ p else 0
      1 ≤ abort₀ + C * abort₁ + (C + 2) * (2 ^ (c + k) : ℝ) * δ := by
    intro k c P hPc hzero abort₀ abort₁
    have hLf_card : (P.base.leafCount : ℝ) ≤ (2 ^ c : ℝ) := by
      have hle := le_trans (Protocol.leafCount_le_two_pow_depth P.base)
        (Nat.pow_le_pow_right (by omega) hPc)
      exact_mod_cast hle
    have hleaf_bound : ∀ ℓ : Fin P.base.leafCount,
        (∑ p : X × Y,
          if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot then μ₀ p else 0) ≤
        C * (∑ p : X × Y,
          if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) +
        ((C + 1) * (2 ^ k : ℝ) + 1) * δ := by
      intro ℓ
      let ld := P.base.leafOutput ℓ
      let R_ℓ := protocolLeafRect P.base ℓ
      let S_w : Fin (2 ^ k) → CommRect X Y := fun w => R_ℓ.inter (ld.1.rects w)
      have heval_at_ℓ : ∀ p : X × Y, P.base.leaf p.1 p.2 = ℓ →
          P.eval p.1 p.2 = ld.2 (decide (1 ≤ ld.1.hitCount p.1 p.2)) := by
        intro p hp
        unfold PNP1Protocol.eval
        dsimp only
        have h1 : P.base.run p.1 p.2 = ld := by
          rw [Protocol.run_eq_leafOutput_leaf P.base p.1 p.2, hp]
        rw [h1]
      have hno_one_μ₀ : ∀ p : X × Y, P.eval p.1 p.2 = .one → μ₀ p = 0 := by
        intro p hp1
        by_cases h0 : F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = false
        · rcases hzero p.1 p.2 h0.1 with hok | hbot
          · rw [h0.2, TernaryOut.ofBool] at hok; rw [hp1] at hok; cases hok
          · rw [hp1] at hbot; cases hbot
        · exact hsupp₀ p h0
      let W_ℓ := ∑ p : X × Y,
        if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot ∧ 1 ≤ ld.1.hitCount p.1 p.2 then
          μ₀ p else 0
      let N_ℓ := ∑ p : X × Y,
        if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot ∧ ¬(1 ≤ ld.1.hitCount p.1 p.2) then
          μ₀ p else 0
      have hsplit_WN : (∑ p : X × Y,
          if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot then μ₀ p else 0) = W_ℓ + N_ℓ := by
        dsimp only [W_ℓ, N_ℓ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot <;>
          by_cases h2 : 1 ≤ ld.1.hitCount p.1 p.2 <;> simp [h1, h2]
      have hW_le : W_ℓ ≤ (2 ^ k : ℝ) * δ := by
        cases hot : ld.2 true
        · have hSw_μ1_zero : ∀ w : Fin (2 ^ k), rectMass μ₁ (S_w w) = 0 := by
            intro w
            unfold rectMass
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hm
            · simp only [S_w, R_ℓ, CommRect.mem_inter, Bool.and_eq_true,
                mem_protocolLeafRect_iff] at hm
              by_cases h1 : F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = true
              · have hc1 : 1 ≤ ld.1.hitCount p.1 p.2 :=
                  Finset.one_le_card.mpr ⟨w, by simp [hm.2]⟩
                have hp := heval_at_ℓ p hm.1
                simp only [hc1, decide_true, hot] at hp
                rcases hzero p.1 p.2 h1.1 with hok | hbot
                · rw [h1.2, TernaryOut.ofBool, hp] at hok; cases hok
                · rw [hp] at hbot; cases hbot
              · exact hsupp₁ p h1
            · rfl
          have hSw_μ0_le : ∀ w : Fin (2 ^ k), rectMass μ₀ (S_w w) ≤ δ := fun w => by
            have hc := hcorr (S_w w)
            rw [hSw_μ1_zero w] at hc
            linarith
          have hW_cov : W_ℓ ≤ ∑ w : Fin (2 ^ k), rectMass μ₀ (S_w w) := by
            dsimp only [W_ℓ, rectMass]
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hp
            · rcases Finset.one_le_card.mp hp.2.2 with ⟨w₀, hw₀⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
              have hm₀ : (S_w w₀).mem p.1 p.2 = true := by
                simp [S_w, R_ℓ, CommRect.mem_inter, mem_protocolLeafRect_iff, hp.1, hw₀]
              calc μ₀ p = if (S_w w₀).mem p.1 p.2 = true then μ₀ p else 0 := by
                    simp only [hm₀, ↓reduceIte]
                _ ≤ ∑ w : Fin (2 ^ k), if (S_w w).mem p.1 p.2 = true then μ₀ p else 0 :=
                    Finset.single_le_sum
                      (f := fun w => if (S_w w).mem p.1 p.2 = true then μ₀ p else 0)
                      (fun w _ => by
                        by_cases h : (S_w w).mem p.1 p.2 = true
                        · simp only [h, ↓reduceIte]; exact hμ₀.1 p
                        · simp [h])
                      (Finset.mem_univ w₀)
            · exact Finset.sum_nonneg fun w _ => by
                by_cases h : (S_w w).mem p.1 p.2 = true
                · simp only [h, ↓reduceIte]; exact hμ₀.1 p
                · simp [h]
          calc W_ℓ ≤ ∑ w : Fin (2 ^ k), rectMass μ₀ (S_w w) := hW_cov
            _ ≤ ∑ _w : Fin (2 ^ k), δ := Finset.sum_le_sum fun w _ => hSw_μ0_le w
            _ = (2 ^ k : ℝ) * δ := by simp
        · have hW0 : W_ℓ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hp
            · have hev := heval_at_ℓ p hp.1
              simp only [hp.2.2, decide_true, hot] at hev
              exact hno_one_μ₀ p hev
            · rfl
          rw [hW0]
          positivity
        · have hW0 : W_ℓ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hp
            · have hev := heval_at_ℓ p hp.1
              simp only [hp.2.2, decide_true, hot] at hev
              exact absurd hev hp.2.1
            · rfl
          rw [hW0]
          positivity
      have hN_le : N_ℓ ≤
          C * (∑ p : X × Y,
            if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) +
          (C * (2 ^ k : ℝ) + 1) * δ := by
        cases hof : ld.2 false
        · have hN_le_R : N_ℓ ≤ rectMass μ₀ R_ℓ := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 ((mem_protocolLeafRect_iff P.base ℓ p.1 p.2).mpr h1.1)
            · exact hμ₀.1 p
            · exact le_rfl
          have hR_μ1_wit : rectMass μ₁ R_ℓ =
              ∑ p : X × Y,
                if P.base.leaf p.1 p.2 = ℓ ∧ 1 ≤ ld.1.hitCount p.1 p.2 then μ₁ p else 0 := by
            unfold rectMass
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hℓ : P.base.leaf p.1 p.2 = ℓ
            · have hm : R_ℓ.mem p.1 p.2 = true :=
                (mem_protocolLeafRect_iff P.base ℓ p.1 p.2).mpr hℓ
              simp only [hm, ↓reduceIte]
              by_cases hw : 1 ≤ ld.1.hitCount p.1 p.2
              · simp only [hℓ, hw, and_self, ↓reduceIte]
              · simp only [hw, and_false, ↓reduceIte]
                by_cases h1 : F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = true
                · have hev := heval_at_ℓ p hℓ
                  simp only [hw, decide_false, hof] at hev
                  rcases hzero p.1 p.2 h1.1 with hok | hbot
                  · rw [h1.2, TernaryOut.ofBool, hev] at hok; cases hok
                  · rw [hev] at hbot; cases hbot
                · exact hsupp₁ p h1
            · have hm : R_ℓ.mem p.1 p.2 ≠ true := fun h =>
                hℓ ((mem_protocolLeafRect_iff P.base ℓ p.1 p.2).mp h)
              simp [hm, hℓ]
          cases hot : ld.2 true
          · have hR_μ1_zero : rectMass μ₁ R_ℓ = 0 := by
              rw [hR_μ1_wit]
              refine Finset.sum_eq_zero fun p _ => ?_
              split_ifs with hp
              · by_cases h1 : F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = true
                · have hev := heval_at_ℓ p hp.1
                  simp only [hp.2, decide_true, hot] at hev
                  rcases hzero p.1 p.2 h1.1 with hok | hbot
                  · rw [h1.2, TernaryOut.ofBool, hev] at hok; cases hok
                  · rw [hev] at hbot; cases hbot
                · exact hsupp₁ p h1
              · rfl
            have hc := hcorr R_ℓ
            rw [hR_μ1_zero, mul_zero, zero_add] at hc
            have hnn_ab : 0 ≤ C * (∑ p : X × Y,
                if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) :=
              mul_nonneg hC_pos.le
                (Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ₁.1 p; linarith])
            have hnn_C : 0 ≤ C * (2 ^ k : ℝ) * δ := by positivity
            linarith
          · have hSw_mono : ∀ w : Fin (2 ^ k), IsOneMono F (S_w w) := by
              intro w x y hm hdom
              simp only [S_w, R_ℓ, CommRect.mem_inter, Bool.and_eq_true,
                mem_protocolLeafRect_iff] at hm
              have hc1 : 1 ≤ ld.1.hitCount x y := Finset.one_le_card.mpr ⟨w, by simp [hm.2]⟩
              have hev := heval_at_ℓ (x, y) hm.1
              simp only [hc1, decide_true, hot] at hev
              rcases hzero x y hdom with hok | hbot
              · rw [hev] at hok
                cases hFv : F.val x y
                · rw [hFv, TernaryOut.ofBool] at hok; cases hok
                · rfl
              · rw [hev] at hbot; cases hbot
            have hR_μ1_le : rectMass μ₁ R_ℓ ≤ (2 ^ k : ℝ) * δ := by
              rw [hR_μ1_wit]
              have hcov : (∑ p : X × Y,
                  if P.base.leaf p.1 p.2 = ℓ ∧ 1 ≤ ld.1.hitCount p.1 p.2 then μ₁ p else 0) ≤
                  ∑ w : Fin (2 ^ k), rectMass μ₁ (S_w w) := by
                unfold rectMass
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun p _ => ?_
                split_ifs with hp
                · rcases Finset.one_le_card.mp hp.2 with ⟨w₀, hw₀⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
                  have hm₀ : (S_w w₀).mem p.1 p.2 = true := by
                    simp [S_w, R_ℓ, CommRect.mem_inter, mem_protocolLeafRect_iff, hp.1, hw₀]
                  calc μ₁ p = if (S_w w₀).mem p.1 p.2 = true then μ₁ p else 0 := by
                        simp only [hm₀, ↓reduceIte]
                    _ ≤ ∑ w : Fin (2 ^ k), if (S_w w).mem p.1 p.2 = true then μ₁ p else 0 :=
                        Finset.single_le_sum
                          (f := fun w => if (S_w w).mem p.1 p.2 = true then μ₁ p else 0)
                          (fun w _ => by
                            by_cases h : (S_w w).mem p.1 p.2 = true
                            · simp only [h, ↓reduceIte]; exact hμ₁.1 p
                            · simp [h])
                          (Finset.mem_univ w₀)
                · exact Finset.sum_nonneg fun w _ => by
                    by_cases h : (S_w w).mem p.1 p.2 = true
                    · simp only [h, ↓reduceIte]; exact hμ₁.1 p
                    · simp [h]
              calc (∑ p : X × Y,
                    if P.base.leaf p.1 p.2 = ℓ ∧ 1 ≤ ld.1.hitCount p.1 p.2 then μ₁ p else 0)
                  ≤ ∑ w : Fin (2 ^ k), rectMass μ₁ (S_w w) := hcov
                _ ≤ ∑ _w : Fin (2 ^ k), δ :=
                    Finset.sum_le_sum fun w _ => hmono (S_w w) (hSw_mono w)
                _ = (2 ^ k : ℝ) * δ := by simp
            have hc := hcorr R_ℓ
            have hmul := mul_le_mul_of_nonneg_left hR_μ1_le hC_pos.le
            have hnn_ab : 0 ≤ C * (∑ p : X × Y,
                if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) :=
              mul_nonneg hC_pos.le
                (Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ₁.1 p; linarith])
            linarith
          · have hR_μ1_abort : rectMass μ₁ R_ℓ ≤
                ∑ p : X × Y,
                  if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0 := by
              rw [hR_μ1_wit]
              refine Finset.sum_le_sum fun p _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso
                have hev := heval_at_ℓ p h1.1
                simp only [h1.2, decide_true, hot] at hev
                exact h2 ⟨h1.1, hev⟩
              · exact hμ₁.1 p
              · exact le_rfl
            have hc := hcorr R_ℓ
            have hmul := mul_le_mul_of_nonneg_left hR_μ1_abort hC_pos.le
            have hnn_C : 0 ≤ C * (2 ^ k : ℝ) * δ := by positivity
            linarith
        · have hN0 : N_ℓ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hp
            · have hev := heval_at_ℓ p hp.1
              simp only [hp.2.2, decide_false, hof] at hev
              exact hno_one_μ₀ p hev
            · rfl
          rw [hN0]
          have hnn1 : 0 ≤ C * (∑ p : X × Y,
              if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) :=
            mul_nonneg hC_pos.le
              (Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ₁.1 p; linarith])
          have hnn2 : 0 ≤ (C * (2 ^ k : ℝ) + 1) * δ := by positivity
          linarith
        · have hN0 : N_ℓ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hp
            · have hev := heval_at_ℓ p hp.1
              simp only [hp.2.2, decide_false, hof] at hev
              exact absurd hev hp.2.1
            · rfl
          rw [hN0]
          have hnn1 : 0 ≤ C * (∑ p : X × Y,
              if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) :=
            mul_nonneg hC_pos.le
              (Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ₁.1 p; linarith])
          have hnn2 : 0 ≤ (C * (2 ^ k : ℝ) + 1) * δ := by positivity
          linarith
      linarith
    have hnonabort_sum :
        (∑ p : X × Y, if P.eval p.1 p.2 ≠ .bot then μ₀ p else 0) =
        ∑ ℓ : Fin P.base.leafCount, ∑ p : X × Y,
          if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot then μ₀ p else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : P.eval p.1 p.2 ≠ .bot <;> simp [hb]
    have habort1_sum :
        abort₁ = ∑ ℓ : Fin P.base.leafCount, ∑ p : X × Y,
          if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0 := by
      dsimp only [abort₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : P.eval p.1 p.2 = .bot <;> simp [hb]
    have h1_split : 1 = abort₀ + ∑ p : X × Y, if P.eval p.1 p.2 ≠ .bot then μ₀ p else 0 := by
      rw [← hμ₀.2]
      dsimp only [abort₀]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : P.eval p.1 p.2 = .bot <;> simp [hb]
    have hsum_leaves :
        (∑ ℓ : Fin P.base.leafCount, ∑ p : X × Y,
          if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 ≠ .bot then μ₀ p else 0) ≤
        C * abort₁ + (P.base.leafCount : ℝ) * (((C + 1) * (2 ^ k : ℝ) + 1) * δ) := by
      calc
        _ ≤ ∑ ℓ : Fin P.base.leafCount,
              (C * (∑ p : X × Y,
                if P.base.leaf p.1 p.2 = ℓ ∧ P.eval p.1 p.2 = .bot then μ₁ p else 0) +
               ((C + 1) * (2 ^ k : ℝ) + 1) * δ) :=
            Finset.sum_le_sum fun ℓ _ => hleaf_bound ℓ
        _ = C * abort₁ + (P.base.leafCount : ℝ) * (((C + 1) * (2 ^ k : ℝ) + 1) * δ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← habort1_sum]
            simp
    have herr_le : (P.base.leafCount : ℝ) * (((C + 1) * (2 ^ k : ℝ) + 1) * δ) ≤
        (C + 2) * (2 ^ (c + k) : ℝ) * δ := by
      have h1k : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.two_pow_pos k
      have hk_term : (C + 1) * (2 ^ k : ℝ) + 1 ≤ (C + 2) * (2 ^ k : ℝ) := by linarith
      calc
        (P.base.leafCount : ℝ) * (((C + 1) * (2 ^ k : ℝ) + 1) * δ)
          ≤ (2 ^ c : ℝ) * (((C + 2) * (2 ^ k : ℝ)) * δ) := by
            refine mul_le_mul hLf_card (mul_le_mul_of_nonneg_right hk_term hδ_nn)
              (by positivity) (by positivity)
        _ = (C + 2) * (2 ^ (c + k) : ℝ) * δ := by rw [pow_add]; ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro k c PiFam hdepth hPNP
    let P_t : PNP1Protocol X Y TernaryOut k :=
      ⟨PiFam.base.bind fun ld => .output (ld.1, fun b => TernaryOut.ofBool (ld.2 b))⟩
    have hd_t : P_t.base.depth ≤ c := by
      dsimp only [P_t]
      refine le_trans (Protocol.depth_bind_le (d := 0) fun _ => by simp) ?_
      omega
    have hz_t : ∀ x y, F.dom x y = true →
        P_t.eval x y = TernaryOut.ofBool (F.val x y) ∨ P_t.eval x y = .bot := by
      intro x y hdom; left
      simp [P_t, PNP1Protocol.eval, Protocol.run_bind, Protocol.run_output, ← hPNP x y hdom]
    have hb := hsingle_ternary P_t hd_t hz_t
    have hpt_not_bot : ∀ p : X × Y, P_t.eval p.1 p.2 ≠ .bot := by
      intro p
      dsimp only [P_t, PNP1Protocol.eval]
      rw [Protocol.run_bind, Protocol.run_output]
      dsimp only
      cases (PiFam.base.run p.1 p.2).2
        (decide (1 ≤ (PiFam.base.run p.1 p.2).1.hitCount p.1 p.2)) <;>
        simp [TernaryOut.ofBool]
    have hab0 : (∑ p : X × Y, if P_t.eval p.1 p.2 = .bot then μ₀ p else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [hpt_not_bot p]
    have hab1 : (∑ p : X × Y, if P_t.eval p.1 p.2 = .bot then μ₁ p else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [hpt_not_bot p]
    dsimp only at hb
    rw [hab0, hab1] at hb
    linarith
  · intro Ω _ k c η w PiFam hdepth ⟨hw, hZ⟩
    have hω_ineq : ∀ ω : Ω,
        w ω ≤ w ω * (∑ p : X × Y, if (PiFam ω).eval p.1 p.2 = .bot then μ₀ p else 0) +
              C * (w ω * (∑ p : X × Y, if (PiFam ω).eval p.1 p.2 = .bot then μ₁ p else 0)) +
              w ω * ((C + 2) * (2 ^ (c + k) : ℝ) * δ) := by
      intro ω
      have hb := hsingle_ternary (PiFam ω) (hdepth ω) (fun x y hd => (hZ x y hd).1 ω)
      have hm := mul_le_mul_of_nonneg_left hb (hw.1 ω)
      linarith
    have hsum_ω := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hω_ineq ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw.2, one_mul] at hsum_ω
    have hab_bound : ∀ (μ : X × Y → ℝ), IsProbWeight μ →
        (∀ p : X × Y, F.dom p.1 p.2 = false → μ p = 0) →
        (∑ ω : Ω, w ω * ∑ p : X × Y, if (PiFam ω).eval p.1 p.2 = .bot then μ p else 0) ≤ η := by
      intro μ hμ hdom0
      have hswap :
          (∑ ω : Ω, w ω * ∑ p : X × Y, if (PiFam ω).eval p.1 p.2 = .bot then μ p else 0) =
          ∑ p : X × Y, μ p *
            (∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).eval p.1 p.2 = .bot), w ω) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hterm : ∀ ω : Ω,
            w ω * (if (PiFam ω).eval p.1 p.2 = TernaryOut.bot then μ p else 0) =
            if (PiFam ω).eval p.1 p.2 = TernaryOut.bot then μ p * w ω else 0 := fun ω => by
          split_ifs <;> ring
        simp_rw [hterm, ← Finset.sum_filter]
      rw [hswap]
      calc
        _ ≤ ∑ p : X × Y, μ p * η := by
            refine Finset.sum_le_sum fun p _ => ?_
            cases hdp : F.dom p.1 p.2
            · rw [hdom0 p hdp]; simp
            · exact mul_le_mul_of_nonneg_left (hZ p.1 p.2 hdp).2 (hμ.1 p)
        _ = (∑ p : X × Y, μ p) * η := (Finset.sum_mul _ _ _).symm
        _ = η := by rw [hμ.2, one_mul]
    have hab0 := hab_bound μ₀ hμ₀ (fun p hd => hsupp₀ p (by simp [hd]))
    have hab1 := hab_bound μ₁ hμ₁ (fun p hd => hsupp₁ p (by simp [hd]))
    have hCab1 := mul_le_mul_of_nonneg_left hab1 hC_pos.le
    linarith
  · intro k PiFam hCoDP
    have hTu_mono : ∀ u : Fin (2 ^ k), IsOneMono F (PiFam.neg.rects u) := by
      intro u x y hm hdom
      have h := hCoDP x y hdom
      dsimp only [ComputesCoDP, ComputesDP, CommProb.neg, DPProtocol.eval] at h
      have hc1 : 1 ≤ PiFam.neg.hitCount x y := Finset.one_le_card.mpr ⟨u, by simp [hm]⟩
      have hne0 : PiFam.neg.hitCount x y ≠ 0 := by omega
      cases hFv : F.val x y <;> simp [hne0, hFv] at h ⊢
    have hSw_μ1 : ∀ w : Fin (2 ^ k), rectMass μ₁ (PiFam.pos.rects w) ≤ (2 ^ k : ℝ) * δ := by
      intro w
      have hcov : rectMass μ₁ (PiFam.pos.rects w) ≤
          ∑ u : Fin (2 ^ k), rectMass μ₁ (PiFam.neg.rects u) := by
        unfold rectMass
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs with hmw
        · by_cases h1 : F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = true
          · have h := hCoDP p.1 p.2 h1.1
            have hc_pos : 1 ≤ PiFam.pos.hitCount p.1 p.2 :=
              Finset.one_le_card.mpr ⟨w, by simp [hmw]⟩
            simp only [CommProb.neg, h1.2, Bool.not_true, DPProtocol.eval, hc_pos, decide_true,
              Bool.true_and, decide_eq_false_iff_not] at h
            have hc_neg : 1 ≤ PiFam.neg.hitCount p.1 p.2 := by omega
            rcases Finset.one_le_card.mp hc_neg with ⟨u₀, hu₀⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
            calc μ₁ p = if (PiFam.neg.rects u₀).mem p.1 p.2 = true then μ₁ p else 0 := by
                  simp only [hu₀, ↓reduceIte]
              _ ≤ ∑ u : Fin (2 ^ k),
                    if (PiFam.neg.rects u).mem p.1 p.2 = true then μ₁ p else 0 :=
                  Finset.single_le_sum
                    (f := fun u => if (PiFam.neg.rects u).mem p.1 p.2 = true then μ₁ p else 0)
                    (fun u _ => by split_ifs <;> [exact hμ₁.1 p; linarith])
                    (Finset.mem_univ u₀)
          · rw [hsupp₁ p h1]; simp
        · exact Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hμ₁.1 p; linarith]
      calc rectMass μ₁ (PiFam.pos.rects w)
          ≤ ∑ u : Fin (2 ^ k), rectMass μ₁ (PiFam.neg.rects u) := hcov
        _ ≤ ∑ _u : Fin (2 ^ k), δ := Finset.sum_le_sum fun u _ => hmono _ (hTu_mono u)
        _ = (2 ^ k : ℝ) * δ := by simp
    have h1_cov : (1 : ℝ) ≤ ∑ w : Fin (2 ^ k), rectMass μ₀ (PiFam.pos.rects w) := by
      rw [← hμ₀.2]
      unfold rectMass
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases h0 : F.dom p.1 p.2 = true ∧ F.val p.1 p.2 = false
      · have h := hCoDP p.1 p.2 h0.1
        simp only [CommProb.neg, h0.2, Bool.not_false, DPProtocol.eval, Bool.and_eq_true,
          decide_eq_true_eq] at h
        rcases Finset.one_le_card.mp h.1 with ⟨w₀, hw₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
        calc μ₀ p = if (PiFam.pos.rects w₀).mem p.1 p.2 = true then μ₀ p else 0 := by
              simp only [hw₀, ↓reduceIte]
          _ ≤ ∑ w : Fin (2 ^ k), if (PiFam.pos.rects w).mem p.1 p.2 = true then μ₀ p else 0 :=
              Finset.single_le_sum
                (f := fun w => if (PiFam.pos.rects w).mem p.1 p.2 = true then μ₀ p else 0)
                (fun w _ => by split_ifs <;> [exact hμ₀.1 p; linarith])
                (Finset.mem_univ w₀)
      · rw [hsupp₀ p h0]; simp
    have hsum_Sw : (∑ w : Fin (2 ^ k), rectMass μ₀ (PiFam.pos.rects w)) ≤
        (2 ^ k : ℝ) * (C * ((2 ^ k : ℝ) * δ) + δ) := by
      calc
        _ ≤ ∑ _w : Fin (2 ^ k), (C * ((2 ^ k : ℝ) * δ) + δ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hc := hcorr (PiFam.pos.rects w)
            have hm := mul_le_mul_of_nonneg_left (hSw_μ1 w) hC_pos.le
            linarith
        _ = (2 ^ k : ℝ) * (C * ((2 ^ k : ℝ) * δ) + δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h4k : (2 ^ k : ℝ) * (2 ^ k : ℝ) = (4 ^ k : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have h1_le_2k : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.two_pow_pos k
    have hstep : (2 ^ k : ℝ) * (C * ((2 ^ k : ℝ) * δ) + δ) ≤ (C + 1) * (4 ^ k : ℝ) * δ := by
      have h2k_le_4k : (2 ^ k : ℝ) * δ ≤ (4 ^ k : ℝ) * δ := by
        rw [← h4k]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hδ_nn
      calc (2 ^ k : ℝ) * (C * ((2 ^ k : ℝ) * δ) + δ)
          = C * ((2 ^ k : ℝ) * (2 ^ k : ℝ)) * δ + (2 ^ k : ℝ) * δ := by ring
        _ = C * (4 ^ k : ℝ) * δ + (2 ^ k : ℝ) * δ := by rw [h4k]
        _ ≤ C * (4 ^ k : ℝ) * δ + (4 ^ k : ℝ) * δ := by linarith
        _ = (C + 1) * (4 ^ k : ℝ) * δ := by ring
    linarith

/-- **Necessity of both halves of the corruption + `1`-monochromatic hypothesis**:
1. `EQ_n` satisfies the `1`-monochromatic bound `μ₁(R) ≤ 1 / 2^n` under the uniform diagonal
   distribution `μ₁`, yet admits a `P^{NP[1],cc}` protocol of cost `k` whenever `2 * n ≤ 2 ^ k`.
2. `INTER_n` admits a `P^{NP[1],cc}` protocol of cost `k` whenever `n ≤ 2 ^ k`, even though any
   disjoint-vs-uniquely-intersecting corruption pair `(μ₀, μ₁)` is supported on `INTER_n⁻¹(0)` and
   `INTER_n⁻¹(1)`. -/
theorem corrMono_neither_half_alone_suffices (n : ℕ) :
    (∃ μ₁ : BitString n × BitString n → ℝ,
      IsProbWeight μ₁ ∧
      (∀ p, ¬(eqFunc n p.1 p.2 = true) → μ₁ p = 0) ∧
      (∀ R : CommRect (BitString n) (BitString n),
        IsOneMono (CommProb.ofTotal (eqFunc n)) R → rectMass μ₁ R ≤ (1 : ℝ) / (2 ^ n : ℝ)) ∧
      ∀ {k : ℕ}, 2 * n ≤ 2 ^ k →
        ∃ PiFam : PNP1Protocol (BitString n) (BitString n) Bool k,
          PiFam.cost = k ∧ ComputesPNP1 PiFam (CommProb.ofTotal (eqFunc n))) ∧
    (∀ {k : ℕ}, n ≤ 2 ^ k →
      ∃ PiFam : PNP1Protocol (BitString n) (BitString n) Bool k,
        PiFam.cost = k ∧ ComputesPNP1 PiFam (CommProb.ofTotal (interFunc n))) := by
  refine ⟨?_, fun {k} hk => ?_⟩
  · let μ₁ : BitString n × BitString n → ℝ := fun p =>
      if p.1 = p.2 then (1 : ℝ) / (2 ^ n : ℝ) else 0
    have hpw : IsProbWeight μ₁ := by
      refine ⟨fun p => by dsimp [μ₁]; split_ifs <;> positivity, ?_⟩
      dsimp only [μ₁]
      rw [Fintype.sum_prod_type]
      have hrow : ∀ x : BitString n,
          (∑ y : BitString n, if x = y then (1 : ℝ) / (2 ^ n : ℝ) else 0) =
          (1 : ℝ) / (2 ^ n : ℝ) := fun x => by simp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      field_simp [hpos.ne']
    refine ⟨μ₁, hpw, fun p hp => ?_, fun R hmono => ?_, fun {k} hk => ?_⟩
    · simp only [eqFunc, decide_eq_true_eq] at hp
      simp [μ₁, hp]
    · let DiagR := Finset.univ.filter fun x : BitString n => R.mem x x = true
      have hle1 : DiagR.card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro x₁ x₂ hx₁ hx₂
        have hm₁ := (Finset.mem_filter.mp hx₁).2
        have hm₂ := (Finset.mem_filter.mp hx₂).2
        simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm₁ hm₂
        have hcross : R.mem x₁ x₂ = true := by simp [CommRect.mem, hm₁.1, hm₂.2]
        have heq := hmono x₁ x₂ hcross rfl
        simpa [CommProb.ofTotal, eqFunc] using heq
      have hmass_eq : rectMass μ₁ R = (DiagR.card : ℝ) / (2 ^ n : ℝ) := by
        unfold rectMass
        rw [Fintype.sum_prod_type]
        have hrow : ∀ x : BitString n,
            (∑ y : BitString n, if R.mem x y = true then μ₁ (x, y) else 0) =
            if x ∈ DiagR then (1 : ℝ) / (2 ^ n : ℝ) else 0 := by
          intro x
          have hterm : ∀ y : BitString n,
              (if R.mem x y = true then μ₁ (x, y) else 0) =
              if y = x ∧ R.mem x x = true then (1 : ℝ) / (2 ^ n : ℝ) else 0 := by
            intro y
            by_cases hyx : y = x
            · subst hyx; simp [μ₁]
            · have hxy : x ≠ y := fun h => hyx h.symm
              simp [μ₁, hxy, hyx]
          simp_rw [hterm]
          by_cases hx : R.mem x x = true <;> simp [DiagR, hx]
        simp_rw [hrow, ← Finset.sum_filter]
        have hf : (Finset.univ.filter fun x => x ∈ DiagR) = DiagR := by ext x; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hmass_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
    · have hco := (neq_and_inter_rectFamily_specs.1 hk).2.2
      exact ⟨⟨.output (neqRectFamily hk, Bool.not)⟩, by simp [PNP1Protocol.cost],
        (np_conp_to_pNP1_to_zppNP1 _ _).2.1 hco⟩
  · have hnp := (neq_and_inter_rectFamily_specs.2 hk).1
    exact ⟨⟨.output (interRectFamily hk, id)⟩, by simp [PNP1Protocol.cost],
      (np_conp_to_pNP1_to_zppNP1 _ _).1 hnp⟩

/-! ##. Set-disjointness corruption, `1`-monochromatic bound, and `US^cc` separations -/

/-- Unique set intersection `Unique-Inter_n(x, y) := decide (|x ∩ y| = 1)`. -/
def uniqueInterFunc (n : ℕ) (x y : BitString n) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card = 1)

/-- Characteristic bit string of a subset `S : Finset (Fin n)`. -/
def bitStringOfFinset {n : ℕ} (S : Finset (Fin n)) : BitString n :=
  fun i => decide (i ∈ S)

@[simp]
theorem bitStringOfFinset_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    bitStringOfFinset S i = decide (i ∈ S) := rfl

theorem bitStringOfFinset_injective {n : ℕ} : Function.Injective (@bitStringOfFinset n) := by
  intro S T h
  ext i
  have hi := congrFun h i
  simpa [bitStringOfFinset] using hi

/-- Hypergeometric lower-tail concentration bound: for `1 ≤ s`, `|U| = 64s`, and `S₀ ⊆ U` of size
`8s`, the fraction of `32s`-subsets of `U` intersecting `S₀` in fewer than `s` elements is at most
`s / 2^(s + 1)`. -/
theorem hypergeom_low_degree_tail_bound (s : ℕ) (hs : 1 ≤ s)
    {U S₀ : Finset (Fin (128 * s - 1))} (hU : U.card = 64 * s) (hS0_sub : S₀ ⊆ U)
    (hS0 : S₀.card = 8 * s) :
    2 ^ (s + 1) *
      ((U.powersetCard (32 * s)).filter fun x => (x ∩ S₀).card < s).card ≤
      s * Nat.choose (64 * s) (32 * s) := by
  let U_compl := U \ S₀
  have hUc : U_compl.card = 56 * s := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS0_sub
    dsimp [U_compl]; omega
  let term : ℕ → ℕ := fun j => Nat.choose (8 * s) j * Nat.choose (56 * s) (32 * s - j)
  have hterm_2s_le : term (2 * s) ≤ Nat.choose (64 * s) (32 * s) := by
    have hprod_card : ((S₀.powersetCard (2 * s)) ×ˢ (U_compl.powersetCard (30 * s))).card =
        term (2 * s) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS0, hUc]
      dsimp [term]
      congr 2
      omega
    have hinj : ((S₀.powersetCard (2 * s)) ×ˢ (U_compl.powersetCard (30 * s))).card ≤
        (U.powersetCard (32 * s)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1 ∪ p.2)
        (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
      · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_powersetCard.mp hp1 with ⟨hs1, hc1⟩
        rcases Finset.mem_powersetCard.mp hp2 with ⟨hs2, hc2⟩
        have hd : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left hs1
          (Finset.disjoint_of_subset_right hs2 disjoint_sdiff_self_right)
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset (hs1.trans hS0_sub) (hs2.trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint hd, hc1, hc2]
        omega
      · dsimp only at heq
        rcases Finset.mem_product.mp h₁ with ⟨h1a, h1b⟩
        rcases Finset.mem_product.mp h₂ with ⟨h2a, h2b⟩
        have hs1a := (Finset.mem_powersetCard.mp h1a).1
        have hs1b := (Finset.mem_powersetCard.mp h1b).1
        have hs2a := (Finset.mem_powersetCard.mp h2a).1
        have hs2b := (Finset.mem_powersetCard.mp h2b).1
        have hcap1 : (p₁.1 ∪ p₁.2) ∩ S₀ = p₁.1 := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, haS⟩ => h.elim id fun hb => absurd haS (Finset.mem_sdiff.mp (hs1b hb)).2,
                 fun ha => ⟨Or.inl ha, hs1a ha⟩⟩
        have hcap2 : (p₂.1 ∪ p₂.2) ∩ S₀ = p₂.1 := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, haS⟩ => h.elim id fun hb => absurd haS (Finset.mem_sdiff.mp (hs2b hb)).2,
                 fun ha => ⟨Or.inl ha, hs2a ha⟩⟩
        have heq1 : p₁.1 = p₂.1 := by rw [← hcap1, ← hcap2, heq]
        have hdiff1 : (p₁.1 ∪ p₁.2) \ S₀ = p₁.2 := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hna⟩ => h.elim (fun ha => absurd (hs1a ha) hna) id,
                 fun hb => ⟨Or.inr hb, (Finset.mem_sdiff.mp (hs1b hb)).2⟩⟩
        have hdiff2 : (p₂.1 ∪ p₂.2) \ S₀ = p₂.2 := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hna⟩ => h.elim (fun ha => absurd (hs2a ha) hna) id,
                 fun hb => ⟨Or.inr hb, (Finset.mem_sdiff.mp (hs2b hb)).2⟩⟩
        have heq2 : p₁.2 = p₂.2 := by rw [← hdiff1, ← hdiff2, heq]
        exact Prod.ext heq1 heq2
    rw [Finset.card_powersetCard, hU] at hinj
    omega
  have hstep : ∀ j < 2 * s, 2 * term j ≤ term (j + 1) := by
    intro j hj
    have hid1 : (j + 1) * Nat.choose (8 * s) (j + 1) = (8 * s - j) * Nat.choose (8 * s) j := by
      rw [Nat.mul_comm (j + 1), Nat.choose_succ_right_eq, Nat.mul_comm]
    have hchoose_id2 : (24 * s + j + 1) * Nat.choose (56 * s) (32 * s - (j + 1)) =
        (32 * s - j) * Nat.choose (56 * s) (32 * s - j) := by
      have h1 := Nat.choose_succ_right_eq (56 * s) (32 * s - (j + 1))
      have hs1 : 32 * s - (j + 1) + 1 = 32 * s - j := by omega
      have hs2 : 56 * s - (32 * s - (j + 1)) = 24 * s + j + 1 := by omega
      rw [hs1, hs2] at h1
      linarith
    have hden_pos : 0 < (j + 1) * (32 * s - j) := Nat.mul_pos (by omega) (by omega)
    have hmul_rhs : ((j + 1) * (32 * s - j)) * term (j + 1) =
        ((8 * s - j) * (32 * s - j)) *
          (Nat.choose (8 * s) j * Nat.choose (56 * s) (32 * s - (j + 1))) := by
      dsimp only [term]
      calc ((j + 1) * (32 * s - j)) *
            (Nat.choose (8 * s) (j + 1) * Nat.choose (56 * s) (32 * s - (j + 1)))
          = ((j + 1) * Nat.choose (8 * s) (j + 1)) *
            ((32 * s - j) * Nat.choose (56 * s) (32 * s - (j + 1))) := by ring
        _ = ((8 * s - j) * Nat.choose (8 * s) j) *
            ((32 * s - j) * Nat.choose (56 * s) (32 * s - (j + 1))) := by rw [hid1]
        _ = _ := by ring
    have hmul_lhs : ((j + 1) * (32 * s - j)) * (2 * term j) =
        (2 * (j + 1) * (24 * s + j + 1)) *
          (Nat.choose (8 * s) j * Nat.choose (56 * s) (32 * s - (j + 1))) := by
      dsimp only [term]
      calc ((j + 1) * (32 * s - j)) *
            (2 * (Nat.choose (8 * s) j * Nat.choose (56 * s) (32 * s - j)))
          = 2 * (j + 1) * Nat.choose (8 * s) j *
            ((32 * s - j) * Nat.choose (56 * s) (32 * s - j)) := by ring
        _ = 2 * (j + 1) * Nat.choose (8 * s) j *
            ((24 * s + j + 1) * Nat.choose (56 * s) (32 * s - (j + 1))) := by
            rw [← hchoose_id2]
        _ = _ := by ring
    have hquad : 2 * (j + 1) * (24 * s + j + 1) ≤ (8 * s - j) * (32 * s - j) := by
      calc 2 * (j + 1) * (24 * s + j + 1)
          ≤ 2 * (2 * s) * (26 * s) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
        _ = 104 * (s * s) := by ring
        _ ≤ 180 * (s * s) := Nat.mul_le_mul_right _ (by norm_num)
        _ = (6 * s) * (30 * s) := by ring
        _ ≤ (8 * s - j) * (32 * s - j) := Nat.mul_le_mul (by omega) (by omega)
    have hprod_le : ((j + 1) * (32 * s - j)) * (2 * term j) ≤
        ((j + 1) * (32 * s - j)) * term (j + 1) := by
      rw [hmul_lhs, hmul_rhs]
      exact Nat.mul_le_mul_right _ hquad
    exact Nat.le_of_mul_le_mul_left hprod_le hden_pos
  have hiter : ∀ d j : ℕ, j + d ≤ 2 * s → 2 ^ d * term j ≤ term (j + d) := by
    intro d
    induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      have h1 := hstep (j + d) (by omega)
      have h2 := ih j (by omega)
      calc 2 ^ (d + 1) * term j = 2 * (2 ^ d * term j) := by rw [pow_succ]; ring
        _ ≤ 2 * term (j + d) := Nat.mul_le_mul_left 2 h2
        _ ≤ term (j + d + 1) := h1
  have hterm_le : ∀ j < s, 2 ^ (s + 1) * term j ≤ Nat.choose (64 * s) (32 * s) := by
    intro j hj
    have hd := hiter (2 * s - j) j (by omega)
    have hadd : j + (2 * s - j) = 2 * s := by omega
    rw [hadd] at hd
    have hpow : 2 ^ (s + 1) ≤ 2 ^ (2 * s - j) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (Nat.mul_le_mul_right _ hpow) (le_trans hd hterm_2s_le)
  have hcard_slice : ∀ j < s,
      ((U.powersetCard (32 * s)).filter fun x => (x ∩ S₀).card = j).card = term j := by
    intro j hj
    let ProdJ := (S₀.powersetCard j) ×ˢ (U_compl.powersetCard (32 * s - j))
    have hbij :
        ((U.powersetCard (32 * s)).filter fun x => (x ∩ S₀).card = j).card = ProdJ.card := by
      refine Finset.card_bij (fun x _ => (x ∩ S₀, x \ S₀))
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hxU, hxj⟩
          rcases Finset.mem_powersetCard.mp hxU with ⟨hsub, hcard⟩
          refine Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hxj⟩,
             Finset.mem_powersetCard.mpr
              ⟨Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl S₀), ?_⟩⟩
          dsimp only
          have := Finset.card_inter_add_card_sdiff x S₀
          omega)
        (fun x₁ _ x₂ _ heq => by
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          ext a
          by_cases ha : a ∈ S₀
          · have := Finset.ext_iff.mp h1 a; simpa [ha] using this
          · have := Finset.ext_iff.mp h2 a; simpa [ha] using this)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_powersetCard.mp hp1 with ⟨hs1, hc1⟩
          rcases Finset.mem_powersetCard.mp hp2 with ⟨hs2, hc2⟩
          have hd : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left hs1
            (Finset.disjoint_of_subset_right hs2 disjoint_sdiff_self_right)
          have hcap : (p.1 ∪ p.2) ∩ S₀ = p.1 := by
            ext a; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, haS⟩ => h.elim id fun hb => absurd haS (Finset.mem_sdiff.mp (hs2 hb)).2,
                   fun ha => ⟨Or.inl ha, hs1 ha⟩⟩
          have hdiff : (p.1 ∪ p.2) \ S₀ = p.2 := by
            ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hna⟩ => h.elim (fun ha => absurd (hs1 ha) hna) id,
                   fun hb => ⟨Or.inr hb, (Finset.mem_sdiff.mp (hs2 hb)).2⟩⟩
          refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset (hs1.trans hS0_sub) (hs2.trans Finset.sdiff_subset), ?_⟩,
            by rw [hcap, hc1]⟩, Prod.ext hcap hdiff⟩
          rw [Finset.card_union_of_disjoint hd, hc1, hc2]; omega)
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS0, hUc]
  have hbiu : ((U.powersetCard (32 * s)).filter fun x => (x ∩ S₀).card < s) =
      (Finset.range s).biUnion fun j =>
        (U.powersetCard (32 * s)).filter fun x => (x ∩ S₀).card = j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨(x ∩ S₀).card, hlt, hx, rfl⟩,
           fun ⟨j, hj, hx, heq⟩ => ⟨hx, heq ▸ hj⟩⟩
  rw [hbiu, Finset.card_biUnion]
  · rw [Finset.mul_sum]
    calc
      (∑ j ∈ Finset.range s,
          2 ^ (s + 1) * ((U.powersetCard (32 * s)).filter fun x => (x ∩ S₀).card = j).card)
        ≤ ∑ _j ∈ Finset.range s, Nat.choose (64 * s) (32 * s) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [hcard_slice j (Finset.mem_range.mp hj)]
          exact hterm_le j (Finset.mem_range.mp hj)
      _ = s * Nat.choose (64 * s) (32 * s) := by simp
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)

/-- Partition pairs `(U, i)` of `Fin (128 * s - 1)` with `|U| = 64s` and `i ∈ U`, corresponding to
ordered partitions `(U \ {i}, univ \ U, i)`. -/
def partTriples (s : ℕ) : Finset (Finset (Fin (128 * s - 1)) × Fin (128 * s - 1)) :=
  ((Finset.univ : Finset (Fin (128 * s - 1))).powersetCard (64 * s)).biUnion fun U =>
    U.map ⟨fun i => (U, i), fun _ _ h => (Prod.mk.inj h).2⟩

open Classical in
/-- Indicator that `(p.1, p.2)` is realized by a disjoint `0`-pair (`|x| = |y| = 32s`) under
partition triple `ui`. -/
noncomputable def disjHit0 (s : ℕ)
    (ui : Finset (Fin (128 * s - 1)) × Fin (128 * s - 1))
    (p : BitString (128 * s - 1) × BitString (128 * s - 1)) : Bool :=
  decide
    ((∃ xS ∈ (ui.1.erase ui.2).powersetCard (32 * s), bitStringOfFinset xS = p.1) ∧
     (∃ yS ∈ ((Finset.univ : Finset (Fin (128 * s - 1))) \ ui.1).powersetCard (32 * s),
       bitStringOfFinset yS = p.2))

theorem disjHit0_eq_true_iff (s : ℕ)
    (ui : Finset (Fin (128 * s - 1)) × Fin (128 * s - 1))
    (p : BitString (128 * s - 1) × BitString (128 * s - 1)) :
    disjHit0 s ui p = true ↔
      (∃ xS ∈ (ui.1.erase ui.2).powersetCard (32 * s), bitStringOfFinset xS = p.1) ∧
      (∃ yS ∈ ((Finset.univ : Finset (Fin (128 * s - 1))) \ ui.1).powersetCard (32 * s),
        bitStringOfFinset yS = p.2) := by
  classical
  simp [disjHit0]

open Classical in
/-- Indicator that `(p.1, p.2)` is realized by a uniquely intersecting `1`-pair meeting at `ui.2`
under partition triple `ui`. -/
noncomputable def disjHit1 (s : ℕ)
    (ui : Finset (Fin (128 * s - 1)) × Fin (128 * s - 1))
    (p : BitString (128 * s - 1) × BitString (128 * s - 1)) : Bool :=
  decide
    ((∃ x' ∈ (ui.1.erase ui.2).powersetCard (32 * s - 1),
        bitStringOfFinset (insert ui.2 x') = p.1) ∧
     (∃ y' ∈ ((Finset.univ : Finset (Fin (128 * s - 1))) \ ui.1).powersetCard (32 * s - 1),
        bitStringOfFinset (insert ui.2 y') = p.2))

theorem disjHit1_eq_true_iff (s : ℕ)
    (ui : Finset (Fin (128 * s - 1)) × Fin (128 * s - 1))
    (p : BitString (128 * s - 1) × BitString (128 * s - 1)) :
    disjHit1 s ui p = true ↔
      (∃ x' ∈ (ui.1.erase ui.2).powersetCard (32 * s - 1),
        bitStringOfFinset (insert ui.2 x') = p.1) ∧
      (∃ y' ∈ ((Finset.univ : Finset (Fin (128 * s - 1))) \ ui.1).powersetCard (32 * s - 1),
        bitStringOfFinset (insert ui.2 y') = p.2) := by
  classical
  simp [disjHit1]

/-- Hard disjoint `0`-distribution on pairs of `32s`-subsets of `Fin (128 * s - 1)`. -/
noncomputable def disjMu0 (s : ℕ) :
    BitString (128 * s - 1) × BitString (128 * s - 1) → ℝ :=
  let Z : ℝ := ((partTriples s).card : ℝ) * (Nat.choose (64 * s - 1) (32 * s) : ℝ) ^ 2
  fun p => (∑ ui ∈ partTriples s, if disjHit0 s ui p = true then (1 : ℝ) else 0) / Z

/-- Hard uniquely-intersecting `1`-distribution on pairs of `32s`-subsets of `Fin (128 * s - 1)`. -/
noncomputable def disjMu1 (s : ℕ) :
    BitString (128 * s - 1) × BitString (128 * s - 1) → ℝ :=
  let Z : ℝ := ((partTriples s).card : ℝ) * (Nat.choose (64 * s - 1) (32 * s - 1) : ℝ) ^ 2
  fun p => (∑ ui ∈ partTriples s, if disjHit1 s ui p = true then (1 : ℝ) else 0) / Z

/-- Cardinality, rectangle-mass decompositions, probability-weight laws, and support laws for
`(disjMu0 s, disjMu1 s)`. -/
theorem disj_rect_and_prob_specs (s : ℕ) (hs : 1 ≤ s) :
    let n := 128 * s - 1
    let PT := partTriples s
    let c0 := Nat.choose (64 * s - 1) (32 * s)
    let Z : ℝ := (PT.card : ℝ) * (c0 : ℝ) ^ 2
    PT.card = Nat.choose n (64 * s) * (64 * s) ∧
    c0 = Nat.choose (64 * s - 1) (32 * s - 1) ∧
    Nat.choose (64 * s) (32 * s) = 2 * c0 ∧
    0 < Z ∧
    (∀ R : CommRect (BitString n) (BitString n),
      rectMass (disjMu0 s) R =
      (∑ ui ∈ PT,
        (((ui.1.erase ui.2).powersetCard (32 * s)).filter
          (fun xS => bitStringOfFinset xS ∈ R.leftSet)).card *
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
          (fun yS => bitStringOfFinset yS ∈ R.rightSet)).card : ℝ) / Z) ∧
    (∀ R : CommRect (BitString n) (BitString n),
      rectMass (disjMu1 s) R =
      (∑ ui ∈ PT,
        (((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
          (fun x' => bitStringOfFinset (insert ui.2 x') ∈ R.leftSet)).card *
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1)).filter
          (fun y' => bitStringOfFinset (insert ui.2 y') ∈ R.rightSet)).card : ℝ) / Z) ∧
    IsProbWeight (disjMu0 s) ∧
    IsProbWeight (disjMu1 s) ∧
    (∀ p : BitString n × BitString n,
      ¬((CommProb.ofTotal (uniqueInterFunc n)).dom p.1 p.2 = true ∧
        (CommProb.ofTotal (uniqueInterFunc n)).val p.1 p.2 = false) →
      disjMu0 s p = 0) ∧
    (∀ p : BitString n × BitString n,
      ¬((CommProb.ofTotal (uniqueInterFunc n)).dom p.1 p.2 = true ∧
        (CommProb.ofTotal (uniqueInterFunc n)).val p.1 p.2 = true) →
      disjMu1 s p = 0) := by
  intro n PT c0 Z
  have hPT_card : PT.card = Nat.choose n (64 * s) * (64 * s) := by
    dsimp only [PT, partTriples]
    rw [Finset.card_biUnion]
    · have hc : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (64 * s),
          (U.map ⟨fun i => (U, i), fun _ _ h => (Prod.mk.inj h).2⟩).card = 64 * s := by
        intro U hU
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hU).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro U₁ _ U₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_map.mp h1 with ⟨_, _, heq1⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, heq2⟩
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hchoose_symm : c0 = Nat.choose (64 * s - 1) (32 * s - 1) := by
    dsimp only [c0]
    have hsub : 64 * s - 1 - (32 * s) = 32 * s - 1 := by omega
    conv_rhs => rw [← hsub]
    exact (Nat.choose_symm (by omega : 32 * s ≤ 64 * s - 1)).symm
  have hchoose_double : Nat.choose (64 * s) (32 * s) = 2 * c0 := by
    dsimp only [c0]
    have h := Nat.add_one_mul_choose_eq (64 * s - 1) (32 * s - 1)
    have hs1 : 64 * s - 1 + 1 = 64 * s := by omega
    have hs2 : 32 * s - 1 + 1 = 32 * s := by omega
    rw [hs1, hs2, ← hchoose_symm] at h
    dsimp only [c0] at h
    have hpos : 0 < 32 * s := by omega
    have hmul : (32 * s) * Nat.choose (64 * s) (32 * s) =
        (32 * s) * (2 * Nat.choose (64 * s - 1) (32 * s)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have hc0_pos : 0 < c0 := Nat.choose_pos (by omega)
  have hPT_pos : 0 < PT.card := by
    rw [hPT_card]
    exact Nat.mul_pos (Nat.choose_pos (by dsimp [n]; omega)) (by omega)
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr hPT_pos) (pow_pos (Nat.cast_pos.mpr hc0_pos) 2)
  have hTA_card : ∀ ui ∈ PT, (ui.1.erase ui.2).card = 64 * s - 1 := by
    rintro ⟨U₀, i₀⟩ hui
    dsimp only [PT, partTriples] at hui
    rcases Finset.mem_biUnion.mp hui with ⟨U, hU, him⟩
    rcases Finset.mem_map.mp him with ⟨i, hiU, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [Finset.card_erase_of_mem hiU, (Finset.mem_powersetCard.mp hU).2]
  have hTB_card : ∀ ui ∈ PT, ((Finset.univ : Finset (Fin n)) \ ui.1).card = 64 * s - 1 := by
    rintro ⟨U₀, i₀⟩ hui
    dsimp only [PT, partTriples] at hui
    rcases Finset.mem_biUnion.mp hui with ⟨U, hU, him⟩
    rcases Finset.mem_map.mp him with ⟨i, _, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hcU := (Finset.mem_powersetCard.mp hU).2
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ, Fintype.card_fin, hcU] at hadd
    dsimp [n] at *; omega
  have hrect_mu0 : ∀ R : CommRect (BitString n) (BitString n),
      rectMass (disjMu0 s) R =
      (∑ ui ∈ PT,
        (((ui.1.erase ui.2).powersetCard (32 * s)).filter
          (fun xS => bitStringOfFinset xS ∈ R.leftSet)).card *
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
          (fun yS => bitStringOfFinset yS ∈ R.rightSet)).card : ℝ) / Z := by
    intro R
    unfold rectMass disjMu0
    change (∑ p : BitString n × BitString n, if R.mem p.1 p.2 = true then _ / Z else 0) = _
    have hdiv : ∀ p : BitString n × BitString n,
        (if R.mem p.1 p.2 = true then
          (∑ ui ∈ PT, if disjHit0 s ui p = true then (1 : ℝ) else 0) / Z else 0) =
        (∑ ui ∈ PT, if R.mem p.1 p.2 = true ∧ disjHit0 s ui p = true then (1 : ℝ) else 0) / Z := by
      intro p
      by_cases hm : R.mem p.1 p.2 = true
      · simp only [hm, true_and, ↓reduceIte]
      · simp [hm]
    rw [Finset.sum_congr rfl fun p _ => hdiv p]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ui _ => ?_
    let FA := ((ui.1.erase ui.2).powersetCard (32 * s)).filter
      fun xS => bitStringOfFinset xS ∈ R.leftSet
    let FB := (((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
      fun yS => bitStringOfFinset yS ∈ R.rightSet
    let S0 := Finset.univ.filter fun p : BitString n × BitString n =>
      R.mem p.1 p.2 = true ∧ disjHit0 s ui p = true
    have hbij : S0.card = (FA ×ˢ FB).card := by
      symm
      refine Finset.card_bij (fun q _ => (bitStringOfFinset q.1, bitStringOfFinset q.2))
        (fun q hq => by
          rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
          rcases Finset.mem_filter.mp hq1 with ⟨hxP, hxR⟩
          rcases Finset.mem_filter.mp hq2 with ⟨hyP, hyR⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [CommRect.mem, hxR, hyR],
            (disjHit0_eq_true_iff s ui _).mpr ⟨⟨q.1, hxP, rfl⟩, ⟨q.2, hyP, rfl⟩⟩⟩)
        (fun q₁ _ q₂ _ h => Prod.ext (bitStringOfFinset_injective (Prod.mk.inj h).1)
          (bitStringOfFinset_injective (Prod.mk.inj h).2))
        (fun p hp => by
          rcases p with ⟨p1, p2⟩
          rcases (Finset.mem_filter.mp hp).2 with ⟨hm, hhit⟩
          rcases (disjHit0_eq_true_iff s ui (p1, p2)).mp hhit with
            ⟨⟨xS, hxP, rfl⟩, ⟨yS, hyP, rfl⟩⟩
          simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm
          exact ⟨(xS, yS), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hxP, hm.1⟩, Finset.mem_filter.mpr ⟨hyP, hm.2⟩⟩, rfl⟩)
    have hsum0 : (S0.card : ℝ) =
        ∑ p : BitString n × BitString n,
          if R.mem p.1 p.2 = true ∧ disjHit0 s ui p = true then (1 : ℝ) else 0 := by
      have hc : (S0.card : ℝ) = ∑ _p ∈ S0, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [S0] at hc
      rw [hc, Finset.sum_filter]
    rw [← hsum0, hbij, Finset.card_product, Nat.cast_mul]
  have hrect_mu1 : ∀ R : CommRect (BitString n) (BitString n),
      rectMass (disjMu1 s) R =
      (∑ ui ∈ PT,
        (((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
          (fun x' => bitStringOfFinset (insert ui.2 x') ∈ R.leftSet)).card *
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1)).filter
          (fun y' => bitStringOfFinset (insert ui.2 y') ∈ R.rightSet)).card : ℝ) / Z := by
    intro R
    unfold rectMass disjMu1
    have hZ_eq : ((PT.card : ℝ) * (Nat.choose (64 * s - 1) (32 * s - 1) : ℝ) ^ 2) = Z := by
      dsimp [Z, c0]; rw [← hchoose_symm]
    change (∑ p : BitString n × BitString n,
      if R.mem p.1 p.2 = true then
        _ / ((PT.card : ℝ) * (Nat.choose (64 * s - 1) (32 * s - 1) : ℝ) ^ 2) else 0) = _
    rw [hZ_eq]
    have hdiv : ∀ p : BitString n × BitString n,
        (if R.mem p.1 p.2 = true then
          (∑ ui ∈ PT, if disjHit1 s ui p = true then (1 : ℝ) else 0) / Z else 0) =
        (∑ ui ∈ PT, if R.mem p.1 p.2 = true ∧ disjHit1 s ui p = true then (1 : ℝ) else 0) / Z := by
      intro p
      by_cases hm : R.mem p.1 p.2 = true
      · simp only [hm, true_and, ↓reduceIte]
      · simp [hm]
    rw [Finset.sum_congr rfl fun p _ => hdiv p]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ui hui => ?_
    have hi_in_U : ui.2 ∈ ui.1 := by
      rcases ui with ⟨U₀, i₀⟩
      dsimp only [PT, partTriples] at hui
      rcases Finset.mem_biUnion.mp hui with ⟨U, _, him⟩
      rcases Finset.mem_map.mp him with ⟨i, hiU, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hiU
    let FA1 := ((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
      fun x' => bitStringOfFinset (insert ui.2 x') ∈ R.leftSet
    let FB1 := (((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1)).filter
      fun y' => bitStringOfFinset (insert ui.2 y') ∈ R.rightSet
    let S1 := Finset.univ.filter fun p : BitString n × BitString n =>
      R.mem p.1 p.2 = true ∧ disjHit1 s ui p = true
    have hbij : S1.card = (FA1 ×ˢ FB1).card := by
      symm
      refine Finset.card_bij
        (fun q _ =>
          (bitStringOfFinset (insert ui.2 q.1), bitStringOfFinset (insert ui.2 q.2)))
        (fun q hq => by
          rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
          rcases Finset.mem_filter.mp hq1 with ⟨hxP, hxR⟩
          rcases Finset.mem_filter.mp hq2 with ⟨hyP, hyR⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [CommRect.mem, hxR, hyR],
            (disjHit1_eq_true_iff s ui _).mpr ⟨⟨q.1, hxP, rfl⟩, ⟨q.2, hyP, rfl⟩⟩⟩)
        (fun q₁ hq₁ q₂ hq₂ h => by
          have he1 := bitStringOfFinset_injective (Prod.mk.inj h).1
          have he2 := bitStringOfFinset_injective (Prod.mk.inj h).2
          have hni1 : ui.2 ∉ q₁.1 := fun hm => Finset.notMem_erase ui.2 ui.1
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).1).1).1
              hm)
          have hni2 : ui.2 ∉ q₂.1 := fun hm => Finset.notMem_erase ui.2 ui.1
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq₂).1).1).1
              hm)
          have hnj1 : ui.2 ∉ q₁.2 := fun hm => (Finset.mem_sdiff.mp
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).2).1).1
              hm)).2 hi_in_U
          have hnj2 : ui.2 ∉ q₂.2 := fun hm => (Finset.mem_sdiff.mp
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq₂).2).1).1
              hm)).2 hi_in_U
          have hq1_eq : q₁.1 = q₂.1 := by
            rw [← Finset.erase_insert hni1, ← Finset.erase_insert hni2, he1]
          have hq2_eq : q₁.2 = q₂.2 := by
            rw [← Finset.erase_insert hnj1, ← Finset.erase_insert hnj2, he2]
          exact Prod.ext hq1_eq hq2_eq)
        (fun p hp => by
          rcases p with ⟨p1, p2⟩
          rcases (Finset.mem_filter.mp hp).2 with ⟨hm, hhit⟩
          rcases (disjHit1_eq_true_iff s ui (p1, p2)).mp hhit with
            ⟨⟨x', hxP, rfl⟩, ⟨y', hyP, rfl⟩⟩
          simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm
          exact ⟨(x', y'), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hxP, hm.1⟩, Finset.mem_filter.mpr ⟨hyP, hm.2⟩⟩, rfl⟩)
    have hsum1 : (S1.card : ℝ) =
        ∑ p : BitString n × BitString n,
          if R.mem p.1 p.2 = true ∧ disjHit1 s ui p = true then (1 : ℝ) else 0 := by
      have hc : (S1.card : ℝ) = ∑ _p ∈ S1, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [S1] at hc
      rw [hc, Finset.sum_filter]
    rw [← hsum1, hbij, Finset.card_product, Nat.cast_mul]
  have hpw0 : IsProbWeight (disjMu0 s) := by
    refine ⟨fun p => by
      unfold disjMu0
      refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by positivity)
      split_ifs <;> positivity, ?_⟩
    have hu := hrect_mu0 (CommRect.univ (BitString n) (BitString n))
    have hall : ∀ p : BitString n × BitString n,
        (CommRect.univ (BitString n) (BitString n)).mem p.1 p.2 = true := fun _ => by
      simp [CommRect.univ, CommRect.mem]
    have hsum1 : (∑ p : BitString n × BitString n, disjMu0 s p) =
        rectMass (disjMu0 s) (CommRect.univ (BitString n) (BitString n)) := by
      unfold rectMass
      exact Finset.sum_congr rfl fun p _ => by simp [hall p]
    rw [hsum1, hu]
    have hterm : ∀ ui ∈ PT,
        ((((ui.1.erase ui.2).powersetCard (32 * s)).filter
          (fun xS => bitStringOfFinset xS ∈
            (CommRect.univ (BitString n) (BitString n)).leftSet)).card *
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
          (fun yS => bitStringOfFinset yS ∈
            (CommRect.univ (BitString n) (BitString n)).rightSet)).card : ℝ) =
        (c0 : ℝ) ^ 2 := by
      intro ui hui
      have hf1 : ((ui.1.erase ui.2).powersetCard (32 * s)).filter
          (fun xS => bitStringOfFinset xS ∈ (CommRect.univ (BitString n) (BitString n)).leftSet) =
          (ui.1.erase ui.2).powersetCard (32 * s) := by ext; simp [CommRect.univ]
      have hf2 : (((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
          (fun yS => bitStringOfFinset yS ∈ (CommRect.univ (BitString n) (BitString n)).rightSet) =
          ((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s) := by
        ext; simp [CommRect.univ]
      rw [hf1, hf2, Finset.card_powersetCard, Finset.card_powersetCard,
        hTA_card ui hui, hTB_card ui hui]
      dsimp [c0]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact div_self hZ_pos.ne'
  have hpw1 : IsProbWeight (disjMu1 s) := by
    refine ⟨fun p => by
      unfold disjMu1
      refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by positivity)
      split_ifs <;> positivity, ?_⟩
    have hu := hrect_mu1 (CommRect.univ (BitString n) (BitString n))
    have hall : ∀ p : BitString n × BitString n,
        (CommRect.univ (BitString n) (BitString n)).mem p.1 p.2 = true := fun _ => by
      simp [CommRect.univ, CommRect.mem]
    have hsum1 : (∑ p : BitString n × BitString n, disjMu1 s p) =
        rectMass (disjMu1 s) (CommRect.univ (BitString n) (BitString n)) := by
      unfold rectMass
      exact Finset.sum_congr rfl fun p _ => by simp [hall p]
    rw [hsum1, hu]
    have hterm : ∀ ui ∈ PT,
        ((((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
          (fun x' => bitStringOfFinset (insert ui.2 x') ∈
            (CommRect.univ (BitString n) (BitString n)).leftSet)).card *
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1)).filter
          (fun y' => bitStringOfFinset (insert ui.2 y') ∈
            (CommRect.univ (BitString n) (BitString n)).rightSet)).card : ℝ) =
        (c0 : ℝ) ^ 2 := by
      intro ui hui
      have hf1 : ((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
          (fun x' => bitStringOfFinset (insert ui.2 x') ∈
            (CommRect.univ (BitString n) (BitString n)).leftSet) =
          (ui.1.erase ui.2).powersetCard (32 * s - 1) := by ext; simp [CommRect.univ]
      have hf2 : (((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1)).filter
          (fun y' => bitStringOfFinset (insert ui.2 y') ∈
            (CommRect.univ (BitString n) (BitString n)).rightSet) =
          ((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1) := by
        ext; simp [CommRect.univ]
      rw [hf1, hf2, Finset.card_powersetCard, Finset.card_powersetCard, hTA_card ui hui,
        hTB_card ui hui, ← hchoose_symm]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact div_self hZ_pos.ne'
  have hsupp0 : ∀ p : BitString n × BitString n,
      ¬((CommProb.ofTotal (uniqueInterFunc n)).dom p.1 p.2 = true ∧
        (CommProb.ofTotal (uniqueInterFunc n)).val p.1 p.2 = false) →
      disjMu0 s p = 0 := by
    intro p hp
    simp only [CommProb.ofTotal, true_and, Bool.not_eq_false] at hp
    unfold disjMu0
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun ui _ => ?_
    split_ifs with hex
    · exfalso
      rcases (disjHit0_eq_true_iff s ui p).mp hex with ⟨⟨xS, hxS, hx_eq⟩, ⟨yS, hyS, hy_eq⟩⟩
      have hsubA := (Finset.mem_powersetCard.mp hxS).1
      have hsubB := (Finset.mem_powersetCard.mp hyS).1
      have hemp : (Finset.univ.filter fun j : Fin n => p.1 j = true ∧ p.2 j = true) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hj1, hj2⟩
        rw [← hx_eq, bitStringOfFinset_apply, decide_eq_true_eq] at hj1
        rw [← hy_eq, bitStringOfFinset_apply, decide_eq_true_eq] at hj2
        have hjU : j ∈ ui.1 := Finset.erase_subset ui.2 ui.1 (hsubA hj1)
        exact (Finset.mem_sdiff.mp (hsubB hj2)).2 hjU
      simp [uniqueInterFunc, hemp] at hp
    · rfl
  have hsupp1 : ∀ p : BitString n × BitString n,
      ¬((CommProb.ofTotal (uniqueInterFunc n)).dom p.1 p.2 = true ∧
        (CommProb.ofTotal (uniqueInterFunc n)).val p.1 p.2 = true) →
      disjMu1 s p = 0 := by
    intro p hp
    simp only [CommProb.ofTotal, true_and] at hp
    unfold disjMu1
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun ui hui => ?_
    split_ifs with hex
    · exfalso
      apply hp
      rcases (disjHit1_eq_true_iff s ui p).mp hex with ⟨⟨x', hx', hx_eq⟩, ⟨y', hy', hy_eq⟩⟩
      have hsubA := (Finset.mem_powersetCard.mp hx').1
      have hsubB := (Finset.mem_powersetCard.mp hy').1
      have hiU : ui.2 ∈ ui.1 := by
        rcases ui with ⟨U₀, i₀⟩
        dsimp only [PT, partTriples] at hui
        rcases Finset.mem_biUnion.mp hui with ⟨U, _, him⟩
        rcases Finset.mem_map.mp him with ⟨i, hi, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hi
      have hsingle :
          (Finset.univ.filter fun j : Fin n => p.1 j = true ∧ p.2 j = true) = {ui.2} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← hx_eq, ← hy_eq]
        simp only [bitStringOfFinset_apply, decide_eq_true_eq, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | hjA, h2 | hjB⟩
          · exact h1
          · subst h1; exfalso; exact (Finset.mem_sdiff.mp (hsubB hjB)).2 hiU
          · exact h2
          · exfalso
            have hjU : j ∈ ui.1 := Finset.erase_subset ui.2 ui.1 (hsubA hjA)
            exact (Finset.mem_sdiff.mp (hsubB hjB)).2 hjU
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      simp [uniqueInterFunc, hsingle]
    · rfl
  exact ⟨hPT_card, hchoose_symm, hchoose_double, hZ_pos, hrect_mu0, hrect_mu1,
    hpw0, hpw1, hsupp0, hsupp1⟩

/-- **Set-disjointness corruption bound**: for every `s ≥ 1` and every rectangle `R`,
`rectMass (disjMu0 s) R ≤ 1024 * rectMass (disjMu1 s) R + 36000 * s^2 / 2^s`. -/
theorem disj_corr_bound (s : ℕ) (hs : 1 ≤ s)
    (R : CommRect (BitString (128 * s - 1)) (BitString (128 * s - 1))) :
    rectMass (disjMu0 s) R ≤
      (1024 : ℝ) * rectMass (disjMu1 s) R + 36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ) := by
  let n := 128 * s - 1
  let PT := partTriples s
  let c0 := Nat.choose (64 * s - 1) (32 * s)
  let Z : ℝ := (PT.card : ℝ) * (c0 : ℝ) ^ 2
  let δ : ℝ := 36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ)
  have hsp := disj_rect_and_prob_specs s hs
  have hPT_card : PT.card = Nat.choose n (64 * s) * (64 * s) := hsp.1
  have hchoose_double : Nat.choose (64 * s) (32 * s) = 2 * c0 := hsp.2.2.1
  have hZ_pos : 0 < Z := hsp.2.2.2.1
  have hrect_mu0 := hsp.2.2.2.2.1
  have hrect_mu1 := hsp.2.2.2.2.2.1
  clear hsp
  let a0 : Finset (Fin n) × Fin n → ℕ := fun ui =>
    (((ui.1.erase ui.2).powersetCard (32 * s)).filter
      fun xS => bitStringOfFinset xS ∈ R.leftSet).card
  let b0 : Finset (Fin n) × Fin n → ℕ := fun ui =>
    ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
      fun yS => bitStringOfFinset yS ∈ R.rightSet).card
  let a1 : Finset (Fin n) × Fin n → ℕ := fun ui =>
    (((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
      fun x' => bitStringOfFinset (insert ui.2 x') ∈ R.leftSet).card
  let b1 : Finset (Fin n) × Fin n → ℕ := fun ui =>
    ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s - 1)).filter
      fun y' => bitStringOfFinset (insert ui.2 y') ∈ R.rightSet).card
  have hside_lemma : ∀ (S_side : Finset (BitString n)) (U : Finset (Fin n)),
      U.card = 64 * s →
      let A_U := (U.powersetCard (32 * s)).filter fun z => bitStringOfFinset z ∈ S_side
      let cnt0 : Fin n → ℕ := fun i =>
        (((U.erase i).powersetCard (32 * s)).filter fun z => bitStringOfFinset z ∈ S_side).card
      let cnt1 : Fin n → ℕ := fun i =>
        (((U.erase i).powersetCard (32 * s - 1)).filter
          fun z' => bitStringOfFinset (insert i z') ∈ S_side).card
      (∀ i ∈ U, cnt0 i ≤ A_U.card) ∧
      (∑ i ∈ U, cnt0 i) = (32 * s) * A_U.card ∧
      (s * Nat.choose (64 * s) (32 * s) < 2 ^ s * A_U.card →
        (U.filter fun i => 16 * cnt1 i < A_U.card).card < 8 * s) := by
    intro S_side U hU A_U cnt0 cnt1
    have hcnt0_le : ∀ i ∈ U, cnt0 i ≤ A_U.card := by
      intro i _
      refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_filter.mp hz with ⟨hzP, hzS⟩
      rcases Finset.mem_powersetCard.mp hzP with ⟨hsub, hcard⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.erase_subset i U), hcard⟩, hzS⟩
    have hsum_cnt0 : (∑ i ∈ U, cnt0 i) = (32 * s) * A_U.card := by
      have hlhs : (∑ i ∈ U, cnt0 i) =
          ∑ i ∈ U, (A_U.filter fun z => i ∉ z).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [cnt0]
        congr 1; ext z
        simp only [A_U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
        tauto
      rw [hlhs]
      have hswap : (∑ i ∈ U, (A_U.filter fun z => i ∉ z).card) =
          ∑ z ∈ A_U, (U.filter fun i => i ∉ z).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hfiber : ∀ z ∈ A_U, (U.filter fun i => i ∉ z).card = 32 * s := by
        intro z hz
        rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz).1 with ⟨hsub, hcard⟩
        have heq : (U.filter fun i => i ∉ z) = U \ z := by ext i; simp [Finset.mem_sdiff]
        rw [heq]
        have := Finset.card_sdiff_add_card_eq_card hsub
        omega
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
    refine ⟨hcnt0_le, hsum_cnt0, fun hlarge => ?_⟩
    by_contra hge_bad
    push Not at hge_bad
    rcases Finset.exists_subset_card_eq hge_bad with ⟨S₀, hS0_bad, hS0_card⟩
    have hS0_U : S₀ ⊆ U := hS0_bad.trans (Finset.filter_subset _ _)
    have hcnt1_eq : ∀ i ∈ U, cnt1 i = (A_U.filter fun z => i ∈ z).card := by
      intro i hiU
      dsimp only [cnt1]
      refine Finset.card_bij (fun z' _ => insert i z')
        (fun z' hz' => by
          rcases Finset.mem_filter.mp hz' with ⟨hzP, hzS⟩
          rcases Finset.mem_powersetCard.mp hzP with ⟨hsub, hcard⟩
          have hni : i ∉ z' := fun hm => Finset.notMem_erase i U (hsub hm)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hiU (hsub.trans (Finset.erase_subset i U)),
             by rw [Finset.card_insert_of_notMem hni]; omega⟩,
            hzS⟩, Finset.mem_insert_self i z'⟩)
        (fun z₁ hz₁ z₂ hz₂ h => by
          have h1 : i ∉ z₁ := fun hm => Finset.notMem_erase i U
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz₁).1).1 hm)
          have h2 : i ∉ z₂ := fun hm => Finset.notMem_erase i U
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz₂).1).1 hm)
          rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h])
        (fun z hz => by
          rcases Finset.mem_filter.mp hz with ⟨hzA, hiz⟩
          rcases Finset.mem_filter.mp hzA with ⟨hzP, hzS⟩
          rcases Finset.mem_powersetCard.mp hzP with ⟨hsub, hcard⟩
          refine ⟨z.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase i hsub, by rw [Finset.card_erase_of_mem hiz, hcard]⟩,
            by rwa [Finset.insert_erase hiz]⟩, Finset.insert_erase hiz⟩)
    have hS0_pos : S₀.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_deg : 16 * (∑ z ∈ A_U, (z ∩ S₀).card) < (8 * s) * A_U.card := by
      have hswap : (∑ z ∈ A_U, (z ∩ S₀).card) = ∑ i ∈ S₀, (A_U.filter fun z => i ∈ z).card := by
        have hc : ∀ z ∈ A_U, (z ∩ S₀).card = (S₀.filter fun i => i ∈ z).card := fun z _ => by
          congr 1; ext i; simp [and_comm]
        rw [Finset.sum_congr rfl hc]
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc
        (∑ i ∈ S₀, 16 * (A_U.filter fun z => i ∈ z).card)
          = ∑ i ∈ S₀, 16 * cnt1 i :=
              Finset.sum_congr rfl fun i hi => by rw [← hcnt1_eq i (hS0_U hi)]
        _ < ∑ _i ∈ S₀, A_U.card :=
              Finset.sum_lt_sum_of_nonempty hS0_pos fun i hi =>
                (Finset.mem_filter.mp (hS0_bad hi)).2
        _ = (8 * s) * A_U.card := by rw [Finset.sum_const, hS0_card, smul_eq_mul]
    let High := A_U.filter fun z => s ≤ (z ∩ S₀).card
    let Low := A_U.filter fun z => (z ∩ S₀).card < s
    have hpart_HL : High.card + Low.card = A_U.card := by
      have hd : Disjoint High Low := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hu : High ∪ Low = A_U := by
        ext z
        simp only [High, Low, Finset.mem_union, Finset.mem_filter]
        by_cases h : s ≤ (z ∩ S₀).card
        · exact ⟨fun h1 => h1.elim And.left And.left, fun hz => Or.inl ⟨hz, h⟩⟩
        · exact ⟨fun h1 => h1.elim And.left And.left, fun hz => Or.inr ⟨hz, Nat.lt_of_not_le h⟩⟩
      have hc := Finset.card_union_of_disjoint hd
      rw [hu] at hc; omega
    have hHigh_sum : s * High.card ≤ ∑ z ∈ A_U, (z ∩ S₀).card := by
      calc
        s * High.card = ∑ _z ∈ High, s := by simp [mul_comm]
        _ ≤ ∑ z ∈ High, (z ∩ S₀).card :=
            Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
        _ ≤ ∑ z ∈ A_U, (z ∩ S₀).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Nat.zero_le _
    have hs_mul : (8 * s) * High.card < (8 * s) * Low.card := by
      have h16 := Nat.mul_le_mul_left 16 hHigh_sum
      have hexp1 : 16 * (s * High.card) = 2 * ((8 * s) * High.card) := by ring
      have hexp2 : (8 * s) * A_U.card = (8 * s) * High.card + (8 * s) * Low.card := by
        rw [← hpart_HL, mul_add]
      omega
    have hH_lt_L : High.card < Low.card :=
      (Nat.mul_lt_mul_left (by omega : 0 < 8 * s)).mp hs_mul
    have hAU_le_2Low : A_U.card ≤ 2 * Low.card := by omega
    have hLow_sub : Low ⊆ (U.powersetCard (32 * s)).filter fun z => (z ∩ S₀).card < s := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzA, hlt⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzA).1, hlt⟩
    have hLow_tail := hypergeom_low_degree_tail_bound s hs hU hS0_U hS0_card
    have hLow_le :
        Low.card ≤ ((U.powersetCard (32 * s)).filter fun z => (z ∩ S₀).card < s).card :=
      Finset.card_le_card hLow_sub
    have hcontra : 2 ^ s * A_U.card ≤ s * Nat.choose (64 * s) (32 * s) := by
      calc
        2 ^ s * A_U.card ≤ 2 ^ s * (2 * Low.card) := Nat.mul_le_mul_left _ hAU_le_2Low
        _ = 2 ^ (s + 1) * Low.card := by rw [pow_succ]; ring
        _ ≤ 2 ^ (s + 1) *
              ((U.powersetCard (32 * s)).filter fun z => (z ∩ S₀).card < s).card :=
            Nat.mul_le_mul_left _ hLow_le
        _ ≤ s * Nat.choose (64 * s) (32 * s) := hLow_tail
    omega
  let swapUV : Finset (Fin n) × Fin n → Finset (Fin n) × Fin n := fun ui =>
    (insert ui.2 ((Finset.univ : Finset (Fin n)) \ ui.1), ui.2)
  have hswap_mem : ∀ ui ∈ PT, swapUV ui ∈ PT := by
    rintro ⟨U₀, i₀⟩ hui
    dsimp only [PT, partTriples] at hui ⊢
    rcases Finset.mem_biUnion.mp hui with ⟨U, hU, him⟩
    rcases Finset.mem_map.mp him with ⟨i, hiU, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hni : i ∉ (Finset.univ : Finset (Fin n)) \ U :=
      fun hm => (Finset.mem_sdiff.mp hm).2 hiU
    have hcV : (insert i ((Finset.univ : Finset (Fin n)) \ U)).card = 64 * s := by
      rw [Finset.card_insert_of_notMem hni]
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      rw [Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hU).2] at hadd
      dsimp [n] at *; omega
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcV⟩,
      Finset.mem_map.mpr ⟨i, Finset.mem_insert_self _ _, rfl⟩⟩
  have hswap_inv : ∀ ui ∈ PT, swapUV (swapUV ui) = ui := by
    rintro ⟨U₀, i₀⟩ hui
    dsimp only [PT, partTriples] at hui
    rcases Finset.mem_biUnion.mp hui with ⟨U, _, him⟩
    rcases Finset.mem_map.mp him with ⟨i, hiU, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only [swapUV]
    congr 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hxi : x = i
    · subst hxi; tauto
    · tauto
  have hswap_sets : ∀ ui ∈ PT,
      (swapUV ui).1.erase (swapUV ui).2 = (Finset.univ : Finset (Fin n)) \ ui.1 ∧
      (Finset.univ : Finset (Fin n)) \ (swapUV ui).1 = ui.1.erase ui.2 := by
    rintro ⟨U₀, i₀⟩ hui
    dsimp only [PT, partTriples] at hui
    rcases Finset.mem_biUnion.mp hui with ⟨U, _, him⟩
    rcases Finset.mem_map.mp him with ⟨i, hiU, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only [swapUV]
    have hni : i ∉ (Finset.univ : Finset (Fin n)) \ U :=
      fun hm => (Finset.mem_sdiff.mp hm).2 hiU
    refine ⟨Finset.erase_insert hni, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi; tauto
    · tauto
  have hone_side_bad_sum : ∀ (S_A S_B : Finset (BitString n)),
      let cntA0 : Finset (Fin n) × Fin n → ℕ := fun ui =>
        (((ui.1.erase ui.2).powersetCard (32 * s)).filter
          fun z => bitStringOfFinset z ∈ S_A).card
      let cntA1 : Finset (Fin n) × Fin n → ℕ := fun ui =>
        (((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
          fun z' => bitStringOfFinset (insert ui.2 z') ∈ S_A).card
      let cntB0 : Finset (Fin n) × Fin n → ℕ := fun ui =>
        ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
          fun z => bitStringOfFinset z ∈ S_B).card
      4 * (∑ ui ∈ PT.filter (fun ui => 16 * cntA1 ui < cntA0 ui),
            2 ^ s * (cntA0 ui * cntB0 ui)) ≤
      2 ^ s * (∑ ui ∈ PT, cntA0 ui * cntB0 ui) +
      4 * PT.card * (2 * s * c0 ^ 2) := by
    intro S_A S_B cntA0 cntA1 cntB0
    let USet := (Finset.univ : Finset (Fin n)).powersetCard (64 * s)
    have hU_bound : ∀ U ∈ USet,
        4 * (∑ i ∈ U.filter (fun i => 16 * cntA1 (U, i) < cntA0 (U, i)),
              2 ^ s * (cntA0 (U, i) * cntB0 (U, i))) ≤
        2 ^ s * (∑ i ∈ U, cntA0 (U, i) * cntB0 (U, i)) +
        4 * (64 * s) * (2 * s * c0 ^ 2) := by
      intro U hU
      have hcU : U.card = 64 * s := (Finset.mem_powersetCard.mp hU).2
      let A_U := (U.powersetCard (32 * s)).filter fun z => bitStringOfFinset z ∈ S_A
      have hsl := hside_lemma S_A U hcU
      let b_U := ((((Finset.univ : Finset (Fin n)) \ U).powersetCard (32 * s)).filter
        fun z => bitStringOfFinset z ∈ S_B).card
      have hb_eq : ∀ i, cntB0 (U, i) = b_U := fun _ => rfl
      have hb_le_c0 : b_U ≤ c0 := by
        calc b_U ≤ (((Finset.univ : Finset (Fin n)) \ U).powersetCard (32 * s)).card :=
            Finset.card_filter_le _ _
          _ = c0 := by
            rw [Finset.card_powersetCard]
            have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
            rw [Finset.card_univ, Fintype.card_fin, hcU] at hadd
            have hs_eq : ((Finset.univ : Finset (Fin n)) \ U).card = 64 * s - 1 := by
              dsimp [n] at *; omega
            rw [hs_eq]
      by_cases hlarge : s * Nat.choose (64 * s) (32 * s) < 2 ^ s * A_U.card
      · have hbad_lt := hsl.2.2 hlarge
        let BadI := U.filter fun i => 16 * cntA1 (U, i) < cntA0 (U, i)
        have hsub_bad : BadI ⊆ U.filter (fun i => 16 * cntA1 (U, i) < A_U.card) := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiU, hlt⟩
          have hle := hsl.1 i hiU
          exact Finset.mem_filter.mpr ⟨hiU, lt_of_lt_of_le hlt hle⟩
        have hBadI_le : BadI.card ≤ 8 * s :=
          le_of_lt (lt_of_le_of_lt (Finset.card_le_card hsub_bad) hbad_lt)
        have hsum_bad :
            (∑ i ∈ BadI, cntA0 (U, i) * cntB0 (U, i)) ≤ (8 * s) * (A_U.card * b_U) := by
          calc
            (∑ i ∈ BadI, cntA0 (U, i) * cntB0 (U, i))
              ≤ ∑ _i ∈ BadI, A_U.card * b_U := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [hb_eq i]
                exact Nat.mul_le_mul_right b_U (hsl.1 i (Finset.mem_filter.mp hi).1)
            _ = BadI.card * (A_U.card * b_U) := by simp
            _ ≤ (8 * s) * (A_U.card * b_U) := Nat.mul_le_mul_right _ hBadI_le
        have hsum_all : (∑ i ∈ U, cntA0 (U, i) * cntB0 (U, i)) = (32 * s) * (A_U.card * b_U) := by
          have hs0 : (∑ i ∈ U, cntA0 (U, i)) = (32 * s) * A_U.card := hsl.2.1
          simp_rw [hb_eq]
          rw [← Finset.sum_mul, hs0, mul_assoc]
        have hfactor : 4 * (∑ i ∈ BadI, 2 ^ s * (cntA0 (U, i) * cntB0 (U, i))) =
            2 ^ s * (4 * ∑ i ∈ BadI, cntA0 (U, i) * cntB0 (U, i)) := by
          rw [← Finset.mul_sum]; ring
        have h4_bad : 4 * (∑ i ∈ BadI, cntA0 (U, i) * cntB0 (U, i)) ≤
            (32 * s) * (A_U.card * b_U) := by
          have := Nat.mul_le_mul_left 4 hsum_bad
          have hr : 4 * ((8 * s) * (A_U.card * b_U)) = (32 * s) * (A_U.card * b_U) := by ring
          omega
        have h2s_le := Nat.mul_le_mul_left (2 ^ s) h4_bad
        rw [hfactor, hsum_all]
        exact le_trans h2s_le (Nat.le_add_right _ _)
      · push Not at hlarge
        rw [hchoose_double] at hlarge
        have hterm_le : ∀ i ∈ U, 2 ^ s * (cntA0 (U, i) * cntB0 (U, i)) ≤ 2 * s * c0 ^ 2 := by
          intro i hiU
          rw [hb_eq i]
          have ha_le : 2 ^ s * cntA0 (U, i) ≤ s * (2 * c0) :=
            le_trans (Nat.mul_le_mul_left _ (hsl.1 i hiU)) hlarge
          calc 2 ^ s * (cntA0 (U, i) * b_U) = (2 ^ s * cntA0 (U, i)) * b_U := by ring
            _ ≤ (s * (2 * c0)) * c0 := Nat.mul_le_mul ha_le hb_le_c0
            _ = 2 * s * c0 ^ 2 := by ring
        have hle_U : (∑ i ∈ U.filter (fun i => 16 * cntA1 (U, i) < cntA0 (U, i)),
            2 ^ s * (cntA0 (U, i) * cntB0 (U, i))) ≤ (64 * s) * (2 * s * c0 ^ 2) := by
          calc
            _ ≤ ∑ i ∈ U, 2 ^ s * (cntA0 (U, i) * cntB0 (U, i)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => Nat.zero_le _
            _ ≤ ∑ _i ∈ U, 2 * s * c0 ^ 2 := Finset.sum_le_sum hterm_le
            _ = (64 * s) * (2 * s * c0 ^ 2) := by rw [Finset.sum_const, hcU, smul_eq_mul]
        calc 4 * (∑ i ∈ U.filter (fun i => 16 * cntA1 (U, i) < cntA0 (U, i)),
              2 ^ s * (cntA0 (U, i) * cntB0 (U, i)))
            ≤ 4 * ((64 * s) * (2 * s * c0 ^ 2)) := Nat.mul_le_mul_left 4 hle_U
          _ = 0 + 4 * (64 * s) * (2 * s * c0 ^ 2) := by ring
          _ ≤ 2 ^ s * (∑ i ∈ U, cntA0 (U, i) * cntB0 (U, i)) +
              4 * (64 * s) * (2 * s * c0 ^ 2) :=
              Nat.add_le_add_right (Nat.zero_le _) _
    have hbiu_filter : (∑ ui ∈ PT.filter (fun ui => 16 * cntA1 ui < cntA0 ui),
        2 ^ s * (cntA0 ui * cntB0 ui)) =
        ∑ U ∈ USet, ∑ i ∈ U.filter (fun i => 16 * cntA1 (U, i) < cntA0 (U, i)),
          2 ^ s * (cntA0 (U, i) * cntB0 (U, i)) := by
      have hf : PT.filter (fun ui => 16 * cntA1 ui < cntA0 ui) =
          USet.biUnion fun U =>
            (U.filter (fun i => 16 * cntA1 (U, i) < cntA0 (U, i))).image (fun i => (U, i)) := by
        ext ⟨U, i⟩
        simp only [PT, partTriples, USet, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨⟨U', hU', i', hi', heq⟩, hlt⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨U', hU', i', ⟨hi', hlt⟩, rfl⟩
        · rintro ⟨U', hU', i', ⟨hi', hlt⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨U', hU', i', hi', rfl⟩, hlt⟩
      rw [hf, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun U _ =>
          Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
      · intro U₁ _ U₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
          exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    have hbiu_all : (∑ ui ∈ PT, cntA0 ui * cntB0 ui) =
        ∑ U ∈ USet, ∑ i ∈ U, cntA0 (U, i) * cntB0 (U, i) := by
      dsimp only [PT, partTriples]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun U _ => Finset.sum_map _ _ _
      · intro U₁ _ U₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          rcases Finset.mem_map.mp h1 with ⟨_, _, heq1⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, heq2⟩
          exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [hbiu_filter, Finset.mul_sum, hbiu_all, Finset.mul_sum]
    have hsum_U := Finset.sum_le_sum hU_bound
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_U
    have hcard_US : USet.card * (4 * (64 * s) * (2 * s * c0 ^ 2)) =
        4 * PT.card * (2 * s * c0 ^ 2) := by
      rw [hPT_card]
      have hcU : USet.card = Nat.choose n (64 * s) := by
        simp [USet, Finset.card_powersetCard]
      rw [hcU]; ring
    linarith only [hsum_U, hcard_US]
  have hbadA := hone_side_bad_sum R.leftSet R.rightSet
  have hbadB_raw := hone_side_bad_sum R.rightSet R.leftSet
  let cntB0' : Finset (Fin n) × Fin n → ℕ := fun ui =>
    (((ui.1.erase ui.2).powersetCard (32 * s)).filter
      fun z => bitStringOfFinset z ∈ R.rightSet).card
  let cntB1' : Finset (Fin n) × Fin n → ℕ := fun ui =>
    (((ui.1.erase ui.2).powersetCard (32 * s - 1)).filter
      fun z' => bitStringOfFinset (insert ui.2 z') ∈ R.rightSet).card
  let cntA0' : Finset (Fin n) × Fin n → ℕ := fun ui =>
    ((((Finset.univ : Finset (Fin n)) \ ui.1).powersetCard (32 * s)).filter
      fun z => bitStringOfFinset z ∈ R.leftSet).card
  have hswap_all : (∑ ui ∈ PT, cntB0' ui * cntA0' ui) = ∑ ui ∈ PT, a0 ui * b0 ui := by
    refine Finset.sum_bij (fun ui _ => swapUV ui) hswap_mem
      (fun ui₁ h₁ ui₂ h₂ h => by rw [← hswap_inv ui₁ h₁, ← hswap_inv ui₂ h₂, h])
      (fun vi hvi => ⟨swapUV vi, hswap_mem vi hvi, hswap_inv vi hvi⟩)
      (fun ui hui => ?_)
    rcases hswap_sets ui hui with ⟨he1, he2⟩
    have hb_eq : cntB0' ui = b0 (swapUV ui) := by dsimp only [cntB0', b0]; rw [← he2]
    have ha_eq : cntA0' ui = a0 (swapUV ui) := by dsimp only [cntA0', a0]; rw [← he1]
    rw [hb_eq, ha_eq, mul_comm]
  have hswap_filt : (∑ ui ∈ PT.filter (fun ui => 16 * b1 ui < b0 ui),
      2 ^ s * (a0 ui * b0 ui)) =
      ∑ vi ∈ PT.filter (fun vi => 16 * cntB1' vi < cntB0' vi),
        2 ^ s * (cntB0' vi * cntA0' vi) := by
    refine Finset.sum_bij (fun ui _ => swapUV ui)
      (fun ui hui => by
        rcases Finset.mem_filter.mp hui with ⟨huPT, hlt⟩
        rcases hswap_sets ui huPT with ⟨he1, _⟩
        have hb0_eq : cntB0' (swapUV ui) = b0 ui := by dsimp only [cntB0', b0]; rw [he1]
        have hb1_eq : cntB1' (swapUV ui) = b1 ui := by
          dsimp only [cntB1', b1, swapUV]; rw [he1]
        exact Finset.mem_filter.mpr ⟨hswap_mem ui huPT, by rw [hb0_eq, hb1_eq]; exact hlt⟩)
      (fun ui₁ h₁ ui₂ h₂ h => by
        rw [← hswap_inv ui₁ (Finset.mem_filter.mp h₁).1,
            ← hswap_inv ui₂ (Finset.mem_filter.mp h₂).1, h])
      (fun vi hvi => by
        rcases Finset.mem_filter.mp hvi with ⟨hvPT, hlt⟩
        rcases hswap_sets (swapUV vi) (hswap_mem vi hvPT) with ⟨he1, _⟩
        rw [hswap_inv vi hvPT] at he1
        have hb0_eq : b0 (swapUV vi) = cntB0' vi := by dsimp only [cntB0', b0]; rw [← he1]
        have hb1_eq : b1 (swapUV vi) = cntB1' vi := by
          dsimp only [cntB1', b1, swapUV]; rw [← he1]
        exact ⟨swapUV vi, Finset.mem_filter.mpr ⟨hswap_mem vi hvPT,
          by rw [hb0_eq, hb1_eq]; exact hlt⟩, hswap_inv vi hvPT⟩)
      (fun ui hui => by
        have huPT := (Finset.mem_filter.mp hui).1
        rcases hswap_sets ui huPT with ⟨he1, he2⟩
        have hb0_eq : cntB0' (swapUV ui) = b0 ui := by dsimp only [cntB0', b0]; rw [he1]
        have ha0_eq : cntA0' (swapUV ui) = a0 ui := by dsimp only [cntA0', a0]; rw [he2]
        rw [hb0_eq, ha0_eq, mul_comm (a0 ui) (b0 ui)])
  have hbadB : 4 * (∑ ui ∈ PT.filter (fun ui => 16 * b1 ui < b0 ui),
      2 ^ s * (a0 ui * b0 ui)) ≤
      2 ^ s * (∑ ui ∈ PT, a0 ui * b0 ui) + 4 * PT.card * (2 * s * c0 ^ 2) := by
    rw [hswap_filt, ← hswap_all]
    exact hbadB_raw
  let Good := PT.filter fun ui => a0 ui ≤ 16 * a1 ui ∧ b0 ui ≤ 16 * b1 ui
  let BadA := PT.filter fun ui => 16 * a1 ui < a0 ui
  let BadB := PT.filter fun ui => 16 * b1 ui < b0 ui
  have hcov_PT : (∑ ui ∈ PT, 2 ^ s * (a0 ui * b0 ui)) ≤
      (∑ ui ∈ Good, 2 ^ s * (a0 ui * b0 ui)) +
      (∑ ui ∈ BadA, 2 ^ s * (a0 ui * b0 ui)) +
      (∑ ui ∈ BadB, 2 ^ s * (a0 ui * b0 ui)) := by
    have hpt : ∀ ui ∈ PT,
        2 ^ s * (a0 ui * b0 ui) ≤
        (if ui ∈ Good then 2 ^ s * (a0 ui * b0 ui) else 0) +
        (if ui ∈ BadA then 2 ^ s * (a0 ui * b0 ui) else 0) +
        (if ui ∈ BadB then 2 ^ s * (a0 ui * b0 ui) else 0) := by
      intro ui hui
      by_cases ha : 16 * a1 ui < a0 ui
      · have hmA : ui ∈ BadA := Finset.mem_filter.mpr ⟨hui, ha⟩
        simp only [hmA, ↓reduceIte]; omega
      · by_cases hb : 16 * b1 ui < b0 ui
        · have hmB : ui ∈ BadB := Finset.mem_filter.mpr ⟨hui, hb⟩
          simp only [hmB, ↓reduceIte]; omega
        · have hmG : ui ∈ Good := Finset.mem_filter.mpr ⟨hui, by omega, by omega⟩
          simp only [hmG, ↓reduceIte]; omega
    have hs_sum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.sum_filter] at hs_sum
    have hfG : PT.filter (fun ui => ui ∈ Good) = Good := by
      ext ui; simp only [Finset.mem_filter, Good]; tauto
    have hfA : PT.filter (fun ui => ui ∈ BadA) = BadA := by
      ext ui; simp only [Finset.mem_filter, BadA]; tauto
    have hfB : PT.filter (fun ui => ui ∈ BadB) = BadB := by
      ext ui; simp only [Finset.mem_filter, BadB]; tauto
    rwa [hfG, hfA, hfB] at hs_sum
  have hGood_le : (∑ ui ∈ Good, 2 ^ s * (a0 ui * b0 ui)) ≤
      256 * (2 ^ s * ∑ ui ∈ PT, a1 ui * b1 ui) := by
    have h1 : (∑ ui ∈ Good, 2 ^ s * (a0 ui * b0 ui)) ≤
        ∑ ui ∈ Good, 256 * (2 ^ s * (a1 ui * b1 ui)) := by
      refine Finset.sum_le_sum fun ui hui => ?_
      rcases (Finset.mem_filter.mp hui).2 with ⟨ha, hb⟩
      have hmul : a0 ui * b0 ui ≤ (16 * a1 ui) * (16 * b1 ui) := Nat.mul_le_mul ha hb
      calc 2 ^ s * (a0 ui * b0 ui)
          ≤ 2 ^ s * ((16 * a1 ui) * (16 * b1 ui)) := Nat.mul_le_mul_left _ hmul
        _ = 256 * (2 ^ s * (a1 ui * b1 ui)) := by ring
    calc (∑ ui ∈ Good, 2 ^ s * (a0 ui * b0 ui))
        ≤ ∑ ui ∈ Good, 256 * (2 ^ s * (a1 ui * b1 ui)) := h1
      _ ≤ ∑ ui ∈ PT, 256 * (2 ^ s * (a1 ui * b1 ui)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.zero_le _
      _ = 256 * ∑ ui ∈ PT, 2 ^ s * (a1 ui * b1 ui) := (Finset.mul_sum _ _ _).symm
      _ = 256 * (2 ^ s * ∑ ui ∈ PT, a1 ui * b1 ui) := by rw [← Finset.mul_sum]
  have htot_nat : 2 ^ s * (∑ ui ∈ PT, a0 ui * b0 ui) ≤
      512 * (2 ^ s * ∑ ui ∈ PT, a1 ui * b1 ui) + 8 * s * PT.card * c0 ^ 2 := by
    rw [← Finset.mul_sum] at hcov_PT
    have hbadA_clean : 4 * (∑ ui ∈ BadA, 2 ^ s * (a0 ui * b0 ui)) ≤
        2 ^ s * (∑ ui ∈ PT, a0 ui * b0 ui) + 4 * PT.card * (2 * s * c0 ^ 2) := hbadA
    have hbadB_clean : 4 * (∑ ui ∈ BadB, 2 ^ s * (a0 ui * b0 ui)) ≤
        2 ^ s * (∑ ui ∈ PT, a0 ui * b0 ui) + 4 * PT.card * (2 * s * c0 ^ 2) := hbadB
    have hc1 : 4 * PT.card * (2 * s * c0 ^ 2) = 8 * (s * PT.card * c0 ^ 2) := by ring
    have hc2 : 8 * s * PT.card * c0 ^ 2 = 8 * (s * PT.card * c0 ^ 2) := by ring
    rw [hc1] at hbadA_clean hbadB_clean
    rw [hc2]
    linarith only [hcov_PT, hGood_le, hbadA_clean, hbadB_clean]
  rw [hrect_mu0 R, hrect_mu1 R]
  change (∑ ui ∈ PT, (a0 ui : ℝ) * (b0 ui : ℝ)) / Z ≤
    (1024 : ℝ) * ((∑ ui ∈ PT, (a1 ui : ℝ) * (b1 ui : ℝ)) / Z) + δ
  have hreal : (2 ^ s : ℝ) * (∑ ui ∈ PT, (a0 ui : ℝ) * (b0 ui : ℝ)) ≤
      512 * ((2 ^ s : ℝ) * ∑ ui ∈ PT, (a1 ui : ℝ) * (b1 ui : ℝ)) +
      8 * (s : ℝ) * Z := by
    have hcast : ((2 ^ s * (∑ ui ∈ PT, a0 ui * b0 ui) : ℕ) : ℝ) ≤
        ((512 * (2 ^ s * ∑ ui ∈ PT, a1 ui * b1 ui) + 8 * s * PT.card * c0 ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    push_cast at hcast
    dsimp only [Z]
    linarith only [hcast]
  have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hreal (mul_nonneg h2s_pos.le hZ_pos.le)
  have hlhs_eq :
      ((2 ^ s : ℝ) * ∑ ui ∈ PT, (a0 ui : ℝ) * (b0 ui : ℝ)) / ((2 ^ s : ℝ) * Z) =
      (∑ ui ∈ PT, (a0 ui : ℝ) * (b0 ui : ℝ)) / Z := by
    field_simp [h2s_pos.ne', hZ_pos.ne']
  have hrhs_eq :
      (512 * ((2 ^ s : ℝ) * ∑ ui ∈ PT, (a1 ui : ℝ) * (b1 ui : ℝ)) + 8 * (s : ℝ) * Z) /
      ((2 ^ s : ℝ) * Z) =
      512 * ((∑ ui ∈ PT, (a1 ui : ℝ) * (b1 ui : ℝ)) / Z) + 8 * (s : ℝ) / (2 ^ s : ℝ) := by
    field_simp [h2s_pos.ne', hZ_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hdiv
  have hmu1_nn : 0 ≤ (∑ ui ∈ PT, (a1 ui : ℝ) * (b1 ui : ℝ)) / Z :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hZ_pos.le
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h8_le_δ : 8 * (s : ℝ) / (2 ^ s : ℝ) ≤ δ := by
    dsimp only [δ]
    refine div_le_div_of_nonneg_right ?_ h2s_pos.le
    nlinarith only [hs_ge1]
  linarith only [hdiv, hmu1_nn, h8_le_δ]

/-- **`1`-monochromatic bound for `Unique-Inter`**: every `1`-monochromatic rectangle `R` for
`uniqueInterFunc (128 * s - 1)` satisfies `rectMass (disjMu1 s) R ≤ 36000 * s^2 / 2^s`. -/
theorem uniqueInter_oneMono_bound (s : ℕ) (hs : 1 ≤ s)
    (R : CommRect (BitString (128 * s - 1)) (BitString (128 * s - 1)))
    (hR_mono : IsOneMono (CommProb.ofTotal (uniqueInterFunc (128 * s - 1))) R) :
    rectMass (disjMu1 s) R ≤ 36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ) := by
  let n := 128 * s - 1
  let PT := partTriples s
  let c0 := Nat.choose (64 * s - 1) (32 * s)
  let Z : ℝ := (PT.card : ℝ) * (c0 : ℝ) ^ 2
  let δ : ℝ := 36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ)
  have hsp := disj_rect_and_prob_specs s hs
  have hPT_card : PT.card = Nat.choose n (64 * s) * (64 * s) := hsp.1
  have hchoose_symm : c0 = Nat.choose (64 * s - 1) (32 * s - 1) := hsp.2.1
  have hchoose_double : Nat.choose (64 * s) (32 * s) = 2 * c0 := hsp.2.2.1
  have hZ_pos : 0 < Z := hsp.2.2.2.1
  clear hsp
  have hpt_ub : ∀ p : BitString n × BitString n,
      disjMu1 s p ≤ (Nat.choose (64 * s) (32 * s) : ℝ) / Z := by
    intro p
    unfold disjMu1
    have hZ_eq : ((PT.card : ℝ) * (Nat.choose (64 * s - 1) (32 * s - 1) : ℝ) ^ 2) = Z := by
      dsimp [Z, c0]; rw [← hchoose_symm]
    change _ / ((PT.card : ℝ) * (Nat.choose (64 * s - 1) (32 * s - 1) : ℝ) ^ 2) ≤ _
    rw [hZ_eq]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    let HitPT := PT.filter fun ui => disjHit1 s ui p = true
    have hsum_hit : (∑ ui ∈ PT, if disjHit1 s ui p = true then (1 : ℝ) else 0) =
        (HitPT.card : ℝ) := by
      symm
      have hc : (HitPT.card : ℝ) = ∑ _ui ∈ HitPT, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [HitPT] at hc
      rw [hc, Finset.sum_filter]
    rw [hsum_hit]
    by_cases hne : HitPT.Nonempty
    · rcases hne with ⟨ui₀, hui₀⟩
      rcases Finset.mem_filter.mp hui₀ with ⟨hu0PT, hhit0⟩
      rcases (disjHit1_eq_true_iff s ui₀ p).mp hhit0 with
        ⟨⟨x₀', hx₀', hx₀_eq⟩, ⟨y₀', hy₀', hy₀_eq⟩⟩
      let xSet := insert ui₀.2 x₀'
      let ySet := insert ui₀.2 y₀'
      have hi0_U : ui₀.2 ∈ ui₀.1 := by
        rcases ui₀ with ⟨U₀, i₀⟩
        dsimp only [PT, partTriples] at hu0PT
        rcases Finset.mem_biUnion.mp hu0PT with ⟨U, _, him⟩
        rcases Finset.mem_map.mp him with ⟨i, hi, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hi
      have hxSet_card : xSet.card = 32 * s := by
        have hni : ui₀.2 ∉ x₀' := fun hm =>
          Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp hx₀').1 hm)
        rw [Finset.card_insert_of_notMem hni, (Finset.mem_powersetCard.mp hx₀').2]
        omega
      have hySet_card : ySet.card = 32 * s := by
        have hni : ui₀.2 ∉ y₀' := fun hm =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hy₀').1 hm)).2 hi0_U
        rw [Finset.card_insert_of_notMem hni, (Finset.mem_powersetCard.mp hy₀').2]
        omega
      have hxy_inter : xSet ∩ ySet = {ui₀.2} := by
        ext j
        simp only [xSet, ySet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | hjA, h2 | hjB⟩
          · exact h1
          · subst h1; exfalso
            exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hy₀').1 hjB)).2 hi0_U
          · exact h2
          · exfalso
            have hjU : j ∈ ui₀.1 :=
              Finset.erase_subset _ _ ((Finset.mem_powersetCard.mp hx₀').1 hjA)
            exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hy₀').1 hjB)).2 hjU
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      let Rem := (Finset.univ : Finset (Fin n)) \ (xSet ∪ ySet)
      have hRem_card : Rem.card = 64 * s := by
        dsimp only [Rem]
        have hcard_u : (xSet ∪ ySet).card = 64 * s - 1 := by
          have := Finset.card_union_add_card_inter xSet ySet
          rw [hxy_inter, Finset.card_singleton, hxSet_card, hySet_card] at this
          omega
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (xSet ∪ ySet))
        rw [Finset.card_univ, Fintype.card_fin, hcard_u] at hadd
        have hn_eq : n = 128 * s - 1 := rfl
        omega
      have hinj : HitPT.card ≤ (Rem.powersetCard (32 * s)).card := by
        refine Finset.card_le_card_of_injOn (fun ui => ui.1 \ xSet)
          (fun ui hui => ?_)
          (fun ui₁ h₁ ui₂ h₂ heq => ?_)
        · rcases Finset.mem_filter.mp hui with ⟨huPT, hhit⟩
          rcases (disjHit1_eq_true_iff s ui p).mp hhit with
            ⟨⟨x', hx', hx_eq⟩, ⟨y', hy', hy_eq⟩⟩
          have hx_set : insert ui.2 x' = xSet :=
            bitStringOfFinset_injective (hx_eq.trans hx₀_eq.symm)
          have hy_set : insert ui.2 y' = ySet :=
            bitStringOfFinset_injective (hy_eq.trans hy₀_eq.symm)
          have hiU : ui.2 ∈ ui.1 := by
            rcases ui with ⟨U₁, i₁⟩
            dsimp only [PT, partTriples] at huPT
            rcases Finset.mem_biUnion.mp huPT with ⟨U, _, him⟩
            rcases Finset.mem_map.mp him with ⟨i, hi, heq'⟩
            rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
            exact hi
          have hx_sub_U : xSet ⊆ ui.1 := by
            rw [← hx_set]
            exact Finset.insert_subset hiU
              ((Finset.mem_powersetCard.mp hx').1.trans (Finset.erase_subset _ _))
          have hy'_disj_U : Disjoint y' ui.1 := Finset.disjoint_of_subset_left
            (Finset.mem_powersetCard.mp hy').1 disjoint_sdiff_self_left
          have hsub_Rem : ui.1 \ xSet ⊆ Rem := by
            intro j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjU, hjnx⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
            simp only [Finset.mem_union, not_or]
            refine ⟨hjnx, fun hjy => ?_⟩
            rw [← hy_set, Finset.mem_insert] at hjy
            rcases hjy with rfl | hjy'
            · exact hjnx (hx_set ▸ Finset.mem_insert_self _ _)
            · exact Finset.disjoint_left.mp hy'_disj_U hjy' hjU
          have hcU : ui.1.card = 64 * s := by
            rcases ui with ⟨U₁, i₁⟩
            dsimp only [PT, partTriples] at huPT
            rcases Finset.mem_biUnion.mp huPT with ⟨U, hU, him⟩
            rcases Finset.mem_map.mp him with ⟨i, _, heq'⟩
            rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
            exact (Finset.mem_powersetCard.mp hU).2
          have hdiff_c : (ui.1 \ xSet).card = 32 * s := by
            have := Finset.card_sdiff_add_card_eq_card hx_sub_U
            omega
          exact Finset.mem_powersetCard.mpr ⟨hsub_Rem, hdiff_c⟩
        · have hchar : ∀ ui ∈ HitPT, ui.2 = ui₀.2 ∧ xSet ⊆ ui.1 := by
            intro ui hui
            rcases Finset.mem_filter.mp hui with ⟨huPT, hhit⟩
            rcases (disjHit1_eq_true_iff s ui p).mp hhit with
              ⟨⟨x', hx', hx_eq⟩, ⟨y', _, hy_eq⟩⟩
            have hx_set : insert ui.2 x' = xSet :=
              bitStringOfFinset_injective (hx_eq.trans hx₀_eq.symm)
            have hy_set : insert ui.2 y' = ySet :=
              bitStringOfFinset_injective (hy_eq.trans hy₀_eq.symm)
            have hiU : ui.2 ∈ ui.1 := by
              rcases ui with ⟨U₁, i₁⟩
              dsimp only [PT, partTriples] at huPT
              rcases Finset.mem_biUnion.mp huPT with ⟨U, _, him⟩
              rcases Finset.mem_map.mp him with ⟨i, hi, heq'⟩
              rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
              exact hi
            have hui_in_inter : ui.2 ∈ xSet ∩ ySet := by
              rw [← hx_set, ← hy_set]
              exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
            rw [hxy_inter, Finset.mem_singleton] at hui_in_inter
            refine ⟨hui_in_inter, ?_⟩
            rw [← hx_set]
            exact Finset.insert_subset hiU
              ((Finset.mem_powersetCard.mp hx').1.trans (Finset.erase_subset _ _))
          rcases hchar ui₁ h₁ with ⟨hi1, hsub1⟩
          rcases hchar ui₂ h₂ with ⟨hi2, hsub2⟩
          dsimp only at heq
          have hU_eq : ui₁.1 = ui₂.1 := by
            rw [← Finset.sdiff_union_of_subset hsub1, ← Finset.sdiff_union_of_subset hsub2, heq]
          exact Prod.ext hU_eq (hi1.trans hi2.symm)
      rw [Finset.card_powersetCard, hRem_card] at hinj
      exact_mod_cast hinj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  let RPairs := Finset.univ.filter fun p : BitString n × BitString n => R.mem p.1 p.2 = true
  have hRPairs_le : RPairs.card ≤ n * 2 ^ (n - 1) := by
    let R_i : Fin n → Finset (BitString n × BitString n) := fun i =>
      RPairs.filter fun p => p.1 i = true ∧ p.2 i = true
    have hcov_R : RPairs ⊆ (Finset.univ : Finset (Fin n)).biUnion R_i := by
      intro p hp
      have hm := (Finset.mem_filter.mp hp).2
      have huniq := hR_mono p.1 p.2 hm rfl
      simp only [CommProb.ofTotal, uniqueInterFunc, decide_eq_true_eq] at huniq
      change (Finset.univ.filter fun i : Fin n => p.1 i = true ∧ p.2 i = true).card = 1 at huniq
      have h1 : 1 ≤ (Finset.univ.filter fun i : Fin n => p.1 i = true ∧ p.2 i = true).card := by
        omega
      rcases Finset.one_le_card.mp h1 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hi).2⟩⟩
    have hRi_le : ∀ i : Fin n, (R_i i).card ≤ 2 ^ (n - 1) := by
      intro i
      let UB : Finset (Fin n) := (Finset.univ.erase i).filter fun j =>
        ∃ y ∈ R.rightSet, y i = true ∧ y j = true
      let UA : Finset (Fin n) := (Finset.univ.erase i) \ UB
      have hUB_sub : UB ⊆ Finset.univ.erase i := Finset.filter_subset _ _
      have hsum_cards : UA.card + UB.card = n - 1 := by
        have := Finset.card_sdiff_add_card_eq_card hUB_sub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          at this
        exact this
      have hinj_i : (R_i i).card ≤ (UA.powerset ×ˢ UB.powerset).card := by
        refine Finset.card_le_card_of_injOn
          (fun p => (UA.filter (fun j => p.1 j = true), UB.filter (fun j => p.2 j = true)))
          (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        rcases Finset.mem_filter.mp hp₁ with ⟨hp1R, hx1i, hy1i⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp2R, hx2i, hy2i⟩
        have hm1 := (Finset.mem_filter.mp hp1R).2
        have hm2 := (Finset.mem_filter.mp hp2R).2
        simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm1 hm2
        have hx_false_UB : ∀ p : BitString n × BitString n,
            p.1 ∈ R.leftSet → p.1 i = true → ∀ j ∈ UB, p.1 j = false := by
          intro p hxL hxi j hjUB
          rcases Finset.mem_filter.mp hjUB with ⟨hjne, y', hy'R, hy'i, hy'j⟩
          have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hjne).1
          cases hxj : p.1 j
          · rfl
          · exfalso
            have hcross : R.mem p.1 y' = true := by simp [CommRect.mem, hxL, hy'R]
            have huniq := hR_mono p.1 y' hcross rfl
            simp only [CommProb.ofTotal, uniqueInterFunc, decide_eq_true_eq] at huniq
            change (Finset.univ.filter fun k : Fin n => p.1 k = true ∧ y' k = true).card = 1
              at huniq
            have hsub2 : ({i, j} : Finset (Fin n)) ⊆
                Finset.univ.filter (fun k : Fin n => p.1 k = true ∧ y' k = true) := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk'
              · simp [hxi, hy'i]
              · rw [Finset.mem_singleton.mp hk']; simp [hxj, hy'j]
            have hc2 :
                2 ≤ (Finset.univ.filter fun k : Fin n => p.1 k = true ∧ y' k = true).card := by
              calc 2 = ({i, j} : Finset (Fin n)).card := by
                    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hj_ne_i]),
                      Finset.card_singleton]
                _ ≤ _ := Finset.card_le_card hsub2
            omega
        have hy_false_notUB : ∀ p : BitString n × BitString n,
            p.2 ∈ R.rightSet → p.2 i = true → ∀ j : Fin n, j ≠ i → j ∉ UB → p.2 j = false := by
          intro p hyR hyi j hjne hjnUB
          cases hyj : p.2 j
          · rfl
          · exfalso
            exact hjnUB (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩,
              p.2, hyR, hyi, hyj⟩)
        dsimp only at heq
        have heqA := (Prod.mk.inj heq).1
        have heqB := (Prod.mk.inj heq).2
        have hp1_eq : p₁.1 = p₂.1 := by
          funext j
          by_cases hji : j = i
          · subst hji; exact hx1i.trans hx2i.symm
          · by_cases hjUB : j ∈ UB
            · rw [hx_false_UB p₁ hm1.1 hx1i j hjUB, hx_false_UB p₂ hm2.1 hx2i j hjUB]
            · have hjUA : j ∈ UA := Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjUB⟩
              have hiff : (p₁.1 j = true) ↔ (p₂.1 j = true) := by
                have := Finset.ext_iff.mp heqA j
                simpa [hjUA] using this
              exact Bool.eq_iff_iff.mpr hiff
        have hp2_eq : p₁.2 = p₂.2 := by
          funext j
          by_cases hji : j = i
          · subst hji; exact hy1i.trans hy2i.symm
          · by_cases hjUB : j ∈ UB
            · have hiff : (p₁.2 j = true) ↔ (p₂.2 j = true) := by
                have := Finset.ext_iff.mp heqB j
                simpa [hjUB] using this
              exact Bool.eq_iff_iff.mpr hiff
            · rw [hy_false_notUB p₁ hm1.2 hy1i j hji hjUB,
                  hy_false_notUB p₂ hm2.2 hy2i j hji hjUB]
        exact Prod.ext hp1_eq hp2_eq
      calc (R_i i).card ≤ (UA.powerset ×ˢ UB.powerset).card := hinj_i
        _ = 2 ^ UA.card * 2 ^ UB.card := by simp [Finset.card_product, Finset.card_powerset]
        _ = 2 ^ (n - 1) := by rw [← pow_add, hsum_cards]
    calc RPairs.card ≤ ((Finset.univ : Finset (Fin n)).biUnion R_i).card :=
        Finset.card_le_card hcov_R
      _ ≤ ∑ i : Fin n, (R_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 2 ^ (n - 1) := Finset.sum_le_sum fun i _ => hRi_le i
      _ = n * 2 ^ (n - 1) := by simp
  have hmass_le : rectMass (disjMu1 s) R ≤
      ((n * 2 ^ (n - 1) * Nat.choose (64 * s) (32 * s) : ℕ) : ℝ) / Z := by
    unfold rectMass
    rw [← Finset.sum_filter]
    calc
      (∑ p ∈ RPairs, disjMu1 s p)
        ≤ ∑ _p ∈ RPairs, (Nat.choose (64 * s) (32 * s) : ℝ) / Z :=
            Finset.sum_le_sum fun p _ => hpt_ub p
      _ = (RPairs.card : ℝ) * ((Nat.choose (64 * s) (32 * s) : ℝ) / Z) := by simp
      _ ≤ ((n * 2 ^ (n - 1) : ℕ) : ℝ) * ((Nat.choose (64 * s) (32 * s) : ℝ) / Z) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hRPairs_le)
              (div_nonneg (Nat.cast_nonneg _) hZ_pos.le)
      _ = ((n * 2 ^ (n - 1) * Nat.choose (64 * s) (32 * s) : ℕ) : ℝ) / Z := by push_cast; ring
  have hcentral_lb : ∀ m : ℕ, 2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    intro m
    rw [← Nat.sum_range_choose (2 * m)]
    calc
      (∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j)
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := Nat.choose_le_middle j (2 * m)
          have hm : (2 * m) / 2 = m := by omega
          rwa [hm] at h
      _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp
  have hPT_central : PT.card = n * Nat.choose (128 * s - 2) (64 * s - 1) := by
    rw [hPT_card]
    have h := Nat.add_one_mul_choose_eq (128 * s - 2) (64 * s - 1)
    have hs1 : 128 * s - 2 + 1 = n := by dsimp [n]; omega
    have hs2 : 64 * s - 1 + 1 = 64 * s := by omega
    rw [hs1, hs2] at h
    linarith only [h]
  have hc1 := hcentral_lb (64 * s - 1)
  have he1 : 2 * (64 * s - 1) = n - 1 := by dsimp [n]; omega
  have he1' : n - 1 + 1 = n := by dsimp [n]; omega
  rw [he1, he1'] at hc1
  have hc2 := hcentral_lb (32 * s)
  have he2 : 2 * (32 * s) = 64 * s := by omega
  rw [he2, hchoose_double] at hc2
  rw [hchoose_double] at hmass_le
  have h2s_le_64 : 2 ^ s ≤ 2 ^ (64 * s) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2s_c0 : 2 ^ s ≤ 2 * (64 * s + 1) * c0 := by
    have hr : (64 * s + 1) * (2 * c0) = 2 * (64 * s + 1) * c0 := by ring
    omega
  have hnum_den : (n * 2 ^ (n - 1) * (2 * c0)) * 2 ^ s ≤
      (36000 * s ^ 2) * (PT.card * c0 ^ 2) := by
    rw [hPT_central]
    have hp1 : (n * 2 ^ (n - 1) * (2 * c0)) * 2 ^ s ≤
        (n * (n * Nat.choose (128 * s - 2) (64 * s - 1)) * (2 * c0)) *
          (2 * (64 * s + 1) * c0) := by
      refine Nat.mul_le_mul ?_ h2s_c0
      exact Nat.mul_le_mul_right (2 * c0) (Nat.mul_le_mul_left n hc1)
    have hconst : 4 * n * (64 * s + 1) ≤ 36000 * s ^ 2 := by
      calc 4 * n * (64 * s + 1)
          ≤ 4 * (128 * s) * (65 * s) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by dsimp [n]; omega)) (by omega)
        _ = 33280 * s ^ 2 := by ring
        _ ≤ 36000 * s ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    have hrearr : (n * (n * Nat.choose (128 * s - 2) (64 * s - 1)) * (2 * c0)) *
        (2 * (64 * s + 1) * c0) =
        (4 * n * (64 * s + 1)) * ((n * Nat.choose (128 * s - 2) (64 * s - 1)) * c0 ^ 2) := by
      ring
    rw [hrearr] at hp1
    exact le_trans hp1 (Nat.mul_le_mul_right _ hconst)
  have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  refine le_trans hmass_le ?_
  change _ ≤ δ
  dsimp only [δ]
  rw [div_le_div_iff₀ hZ_pos h2s_pos]
  dsimp only [Z]
  have hreal : (((n * 2 ^ (n - 1) * (2 * c0)) * 2 ^ s : ℕ) : ℝ) ≤
      (((36000 * s ^ 2) * (PT.card * c0 ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnum_den
  push_cast at hreal ⊢
  linarith only [hreal]

/-- Combined corruption and `1`-monochromatic bound for `Unique-Inter_{128s - 1}` (`s ≥ 1`) with
`C = 1024` and `δ = 36000 * s^2 / 2^s`. -/
theorem uniqueInter_corr_and_mono (s : ℕ) (hs : 1 ≤ s) :
    HasCorrMonoBound
      (CommProb.ofTotal (uniqueInterFunc (128 * s - 1)))
      (disjMu0 s) (disjMu1 s)
      (1024 : ℝ) (36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ)) := by
  rcases disj_rect_and_prob_specs s hs with
    ⟨_, _, _, _, _, _, hpw0, hpw1, hsupp0, hsupp1⟩
  exact ⟨hpw0, hpw1, hsupp0, hsupp1, by norm_num, by positivity,
    fun R => disj_corr_bound s hs R,
    fun R hR => uniqueInter_oneMono_bound s hs R hR⟩

/-- **Exponential `US^cc` separations (`US^cc ⊈ ZPP^{NP[1],cc}` and `US^cc ⊈ coDP^cc`)**:
1. `Unique-Inter_n ∈ US^cc` of cost `k` whenever `n ≤ 2 ^ k` (via `interRectFamily`);
2. For all `s ≥ 1` (`n = 128 * s - 1`):
   - every `ZPP^{NP[1],cc}` protocol with abort probability `≤ 1 / 2050` satisfies
     `2 ^ s ≤ 73872000 * s ^ 2 * 2 ^ (c + k)`;
   - every `coDP^cc` protocol of cost `k` satisfies `2 ^ s ≤ 36900000 * s ^ 2 * 4 ^ k`. -/
theorem us_not_sub_zppNP1_and_coDP :
    (∀ {n k : ℕ} (hk : n ≤ 2 ^ k),
      ComputesUS (interRectFamily hk) (CommProb.ofTotal (uniqueInterFunc n))) ∧
    (∀ (s : ℕ), 1 ≤ s →
      (∀ {Ω : Type} [Fintype Ω] {k c : ℕ} (w : Ω → ℝ)
          (PiFam : Ω → PNP1Protocol (BitString (128 * s - 1))
            (BitString (128 * s - 1)) TernaryOut k),
        (∀ ω, (PiFam ω).base.depth ≤ c) →
        ComputesZPPNP1 w PiFam (CommProb.ofTotal (uniqueInterFunc (128 * s - 1)))
          (1 / 2050 : ℝ) →
        2 ^ s ≤ 73872000 * s ^ 2 * 2 ^ (c + k)) ∧
      (∀ {k : ℕ} (PiFam : DPProtocol (BitString (128 * s - 1)) (BitString (128 * s - 1)) k),
        ComputesCoDP PiFam (CommProb.ofTotal (uniqueInterFunc (128 * s - 1))) →
        2 ^ s ≤ 36900000 * s ^ 2 * 4 ^ k)) := by
  refine ⟨fun {n k} hk x y _ => ?_, fun s hs => ?_⟩
  · have hhit : (interRectFamily hk).hitCount x y =
        (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card := by
      unfold RectFamily.hitCount
      refine Finset.card_bij
        (fun w hw => ⟨w.val, by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [interRectFamily] at hm
          by_cases hlt : w.val < n
          · exact hlt
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm⟩)
        (fun w hw => by
          have hm := (Finset.mem_filter.mp hw).2
          simp only [interRectFamily] at hm
          by_cases hlt : w.val < n
          · simp only [hlt, ↓reduceDIte, CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
              Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact hm
          · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
              decide_false, Bool.and_self, Bool.false_eq_true] at hm)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun i hi => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by
          rcases (Finset.mem_filter.mp hi).2 with ⟨hxi, hyi⟩
          simp [interRectFamily, i.isLt, CommRect.mem, hxi, hyi], rfl⟩)
    rw [hhit]
    rfl
  · have hLB := corrMono_zppNP1_and_coDP_lb (uniqueInter_corr_and_mono s hs)
    have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
    refine ⟨fun {Ω} _ {k c} w PiFam hd hZ => ?_, fun {k} PiFam hCo => ?_⟩
    · have hb := hLB.2.1 w PiFam hd hZ
      have hmul := mul_le_mul_of_nonneg_right hb h2s_pos.le
      have hsimp :
          ((1024 : ℝ) + 2) * (2 ^ (c + k) : ℝ) *
            (36000 * (s : ℝ) ^ 2 / (2 ^ s : ℝ)) * (2 ^ s : ℝ) =
          36936000 * (s : ℝ) ^ 2 * (2 ^ (c + k) : ℝ) := by
        field_simp [h2s_pos.ne']
        ring
      rw [hsimp] at hmul
      have hreal : (2 ^ s : ℝ) ≤ 73872000 * (s : ℝ) ^ 2 * (2 ^ (c + k) : ℝ) := by linarith
      exact_mod_cast hreal
    · have hb := hLB.2.2 PiFam hCo
      have hmul := mul_le_mul_of_nonneg_right hb h2s_pos.le
      have hsimp :
          ((1024 : ℝ) + 1) * (4 ^ k : ℝ) *
            (36000 * (s : ℝ) ^ 2 / (2 ^ s : ℝ)) * (2 ^ s : ℝ) =
          36900000 * (s : ℝ) ^ 2 * (4 ^ k : ℝ) := by
        field_simp [h2s_pos.ne']
        ring
      rw [hsimp] at hmul
      have hreal : (2 ^ s : ℝ) ≤ 36900000 * (s : ℝ) ^ 2 * (4 ^ k : ℝ) := by linarith
      exact_mod_cast hreal

/-! ##. Block-equality (`Block-EQ_{m, b}`) and `MA^cc ⊈ ZPP^{NP[1],cc}` -/

/-- Block-equality `Block-EQ_{m, b}(x, y) := decide (∃ i : Fin m, x i = y i)`. -/
def blockEqFunc (m b : ℕ) (x y : Fin m → BitString b) : Bool :=
  decide (∃ i : Fin m, x i = y i)

/-- Ordered triples of pairwise distinct `b`-bit strings `(z, x⁰, y⁰)` used as block-embedding
gadgets (`x⁰ ≠ y⁰`, `x⁰ ≠ z`, `z ≠ y⁰`, `z = z`). -/
def validBlockTriples (b : ℕ) : Finset (BitString b × BitString b × BitString b) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- Alice's half of the block-embedding map `Φ_Ξ`. -/
def blockPhiA {m b : ℕ} (Ξ : Fin m → BitString b × BitString b × BitString b)
    (u : BitString m) : Fin m → BitString b :=
  fun i => if u i then (Ξ i).1 else (Ξ i).2.1

/-- Bob's half of the block-embedding map `Φ_Ξ`. -/
def blockPhiB {m b : ℕ} (Ξ : Fin m → BitString b × BitString b × BitString b)
    (v : BitString m) : Fin m → BitString b :=
  fun i => if v i then (Ξ i).1 else (Ξ i).2.2

/-- **Exponential separation `MA^cc ⊈ ZPP^{NP[1],cc}` via `Block-EQ_{m, b}`**:
for `m = 128 * s - 1` and `b = 8 + s` (`s ≥ 1`, input size `N = m * b = Θ(s^2)`):
1. `Block-EQ_{m, b} ∈ MA^cc` at Merlin witness length `k` (`m ≤ 2 ^ k`) and Arthur depth `≤ 4`;
2. Averaging `(disjMu0 s, disjMu1 s)` over all valid block embeddings `Φ_Ξ` yields
   `HasCorrMonoBound (CommProb.ofTotal (blockEqFunc m b))` with `C = 1024` and
   `δ = 36000 * s^2 / 2^s`;
3. Every `P^{NP[1],cc}` protocol satisfies `2 ^ s ≤ 36936000 * s ^ 2 * 2 ^ (c + k)` and every
   `ZPP^{NP[1],cc}` protocol with abort `≤ 1 / 2050` satisfies
   `2 ^ s ≤ 73872000 * s ^ 2 * 2 ^ (c + k)` (`c + k = Ω(√N)`). -/
theorem ma_not_sub_zppNP1 :
    (∀ {m b k : ℕ}, 1 ≤ m → m ≤ 2 ^ k →
      ∃ (w : Fin (2 ^ b) × Fin (2 ^ b) → ℝ)
        (PiFam : Fin (2 ^ k) → Fin (2 ^ b) × Fin (2 ^ b) →
          Protocol (Fin m → BitString b) (Fin m → BitString b) Bool),
        (∀ idx coin, (PiFam idx coin).depth ≤ 4) ∧
        ComputesMA w PiFam (CommProb.ofTotal (blockEqFunc m b))) ∧
    (∀ (s : ℕ), 1 ≤ s →
      let m := 128 * s - 1
      let b := 8 + s
      (∃ μ₀_blk μ₁_blk : (Fin m → BitString b) × (Fin m → BitString b) → ℝ,
        HasCorrMonoBound (CommProb.ofTotal (blockEqFunc m b))
          μ₀_blk μ₁_blk (1024 : ℝ) (36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ))) ∧
      (∀ {k c : ℕ} (PiFam : PNP1Protocol (Fin m → BitString b) (Fin m → BitString b) Bool k),
        PiFam.base.depth ≤ c → ComputesPNP1 PiFam (CommProb.ofTotal (blockEqFunc m b)) →
        2 ^ s ≤ 36936000 * s ^ 2 * 2 ^ (c + k)) ∧
      (∀ {Ω : Type} [Fintype Ω] {k c : ℕ} (w : Ω → ℝ)
          (PiFam : Ω → PNP1Protocol (Fin m → BitString b) (Fin m → BitString b) TernaryOut k),
        (∀ ω, (PiFam ω).base.depth ≤ c) →
        ComputesZPPNP1 w PiFam (CommProb.ofTotal (blockEqFunc m b)) (1 / 2050 : ℝ) →
        2 ^ s ≤ 73872000 * s ^ 2 * 2 ^ (c + k))) := by
  refine ⟨?_, fun s hs => ?_⟩
  · intro m b k hm hmk
    let w := prodWeight (unifCoinWeight b) (unifCoinWeight b)
    have hpw := isProbWeight_prodWeight
      (isProbWeight_unifCoinWeight b) (isProbWeight_unifCoinWeight b)
    let checkEq1 : Fin m → Fin (2 ^ b) →
        Protocol (Fin m → BitString b) (Fin m → BitString b) Bool :=
      fun i c => ((neqRPProto b c).comap (fun x => x i) (fun y => y i)).map Bool.not
    let PiFam : Fin (2 ^ k) → Fin (2 ^ b) × Fin (2 ^ b) →
        Protocol (Fin m → BitString b) (Fin m → BitString b) Bool :=
      fun idx coin =>
        let i : Fin m := if h : idx.val < m then ⟨idx.val, h⟩ else ⟨0, hm⟩
        (checkEq1 i coin.1).bind fun ok1 => if ok1 then checkEq1 i coin.2 else .output false
    refine ⟨w, PiFam, fun idx coin => ?_, hpw, fun x y _ => ?_⟩
    · dsimp only [PiFam, checkEq1]
      refine le_trans (Protocol.depth_bind_le (d := 2) fun ok1 => ?_) ?_
      · cases ok1
        · simp
        · simp [neqRPProto, neqHashProto]
      · simp [neqRPProto, neqHashProto]
    · have hrp := (neq_rp_two_bits b).2.2
      have hrun_chk : ∀ (j : Fin m) (c : Fin (2 ^ b)),
          (checkEq1 j c).run x y = !(neqRPProto b c).run (x j) (y j) := by
        intro j c
        simp [checkEq1, Protocol.run_map, Protocol.run_comap]
      by_cases hex : ∃ i : Fin m, x i = y i
      · have hval : (CommProb.ofTotal (blockEqFunc m b)).val x y = true := decide_eq_true hex
        simp only [hval, ↓reduceIte]
        rcases hex with ⟨i, hi⟩
        let idx : Fin (2 ^ k) := ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩
        refine ⟨idx, ?_⟩
        have hall : ∀ coin : Fin (2 ^ b) × Fin (2 ^ b), (PiFam idx coin).run x y = true := by
          intro coin
          have h0 := hrp (x i) (y i) rfl
          have hcond0 : (CommProb.ofTotal (neqFunc b)).val (x i) (y i) ≠ true := by
            simp [CommProb.ofTotal, neqFunc, hi]
          simp only [hcond0] at h0
          have hidx_i : (if h : idx.val < m then (⟨idx.val, h⟩ : Fin m) else ⟨0, hm⟩) = i := by
            simp only [idx, i.isLt, ↓reduceDIte]
          dsimp only [PiFam]
          rw [hidx_i, Protocol.run_bind, hrun_chk i coin.1, h0 coin.1]
          simp [hrun_chk i coin.2, h0 coin.2]
        have hun : (Finset.univ.filter fun coin => (PiFam idx coin).run x y = true) =
            Finset.univ := by
          ext coin; simp [hall coin]
        rw [hun, hpw.2]; norm_num
      · have hval : (CommProb.ofTotal (blockEqFunc m b)).val x y ≠ true := by
          dsimp [CommProb.ofTotal, blockEqFunc]
          rw [decide_eq_false hex]; exact Bool.false_ne_true
        simp only [hval]
        push Not at hex
        intro idx
        let i : Fin m := if h : idx.val < m then ⟨idx.val, h⟩ else ⟨0, hm⟩
        have hne_i : x i ≠ y i := hex i
        have h1 := hrp (x i) (y i) rfl
        have hcond1 : (CommProb.ofTotal (neqFunc b)).val (x i) (y i) = true := decide_eq_true hne_i
        simp only [hcond1, ↓reduceIte] at h1
        let Catch := Finset.univ.filter fun c : Fin (2 ^ b) =>
          (neqRPProto b c).run (x i) (y i) = true
        let Miss := Finset.univ.filter fun c : Fin (2 ^ b) =>
          (neqRPProto b c).run (x i) (y i) = false
        change (1 / 2 : ℝ) ≤ ∑ c ∈ Catch, unifCoinWeight b c at h1
        have hd_CM : Disjoint Catch Miss := by
          rw [Finset.disjoint_filter]; intro c _ a b0; rw [a] at b0; cases b0
        have hu_CM : Catch ∪ Miss = Finset.univ := by
          ext c; simp [Catch, Miss]
        have hs_CM :
            (∑ c ∈ Catch, unifCoinWeight b c) + (∑ c ∈ Miss, unifCoinWeight b c) = 1 := by
          rw [← Finset.sum_union hd_CM, hu_CM, (isProbWeight_unifCoinWeight b).2]
        have hM_le : ∑ c ∈ Miss, unifCoinWeight b c ≤ 1 / 2 := by linarith
        have hM_nn : 0 ≤ ∑ c ∈ Miss, unifCoinWeight b c :=
          Finset.sum_nonneg fun c _ => (isProbWeight_unifCoinWeight b).1 c
        let Acc := Miss ×ˢ Miss
        have hrun_idx : ∀ c1 c2 : Fin (2 ^ b),
            (PiFam idx (c1, c2)).run x y =
              ((!(neqRPProto b c1).run (x i) (y i)) &&
               (!(neqRPProto b c2).run (x i) (y i))) := by
          intro c1 c2
          change ((checkEq1 i c1).bind
            fun ok1 => if ok1 then checkEq1 i c2 else Protocol.output false).run x y = _
          rw [Protocol.run_bind, hrun_chk i c1]
          cases (neqRPProto b c1).run (x i) (y i) <;>
            simp [hrun_chk i c2]
        have hAcc_filt : (Finset.univ.filter fun coin : Fin (2 ^ b) × Fin (2 ^ b) =>
            (PiFam idx coin).run x y = true) = Acc := by
          ext ⟨c1, c2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Acc, Miss, Finset.mem_product,
            hrun_idx]
          cases (neqRPProto b c1).run (x i) (y i) <;>
            cases (neqRPProto b c2).run (x i) (y i) <;> simp
        have hAcc_eq : (∑ coin ∈ Acc, w coin) =
            (∑ c ∈ Miss, unifCoinWeight b c) * (∑ c ∈ Miss, unifCoinWeight b c) := by
          unfold Acc w prodWeight
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
        let Rej := Finset.univ.filter fun coin : Fin (2 ^ b) × Fin (2 ^ b) =>
          (PiFam idx coin).run x y = false
        have hd_RA : Disjoint Rej Acc := by
          rw [← hAcc_filt, Finset.disjoint_filter]
          intro coin _ h1 h2; rw [h1] at h2; cases h2
        have hu_RA : Rej ∪ Acc = Finset.univ := by
          rw [← hAcc_filt]
          ext coin
          cases h : (PiFam idx coin).run x y <;> simp [Rej, h]
        have hsum_RA : (∑ coin ∈ Rej, w coin) + (∑ coin ∈ Acc, w coin) = 1 := by
          rw [← Finset.sum_union hd_RA, hu_RA, hpw.2]
        have hAcc_le : ∑ coin ∈ Acc, w coin ≤ 1 / 4 := by rw [hAcc_eq]; nlinarith
        change (3 / 4 : ℝ) ≤ ∑ coin ∈ Rej, w coin
        linarith
  · intro m b
    have hdisj := uniqueInter_corr_and_mono s hs
    let VT := validBlockTriples b
    have h2b_ge4 : 4 ≤ 2 ^ b := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by dsimp [b]; omega)
    have hVT_card : VT.card = 2 ^ b * (2 ^ b - 1) * (2 ^ b - 2) := by
      have heq : VT = (Finset.univ : Finset (BitString b)).biUnion fun z =>
          ((Finset.univ : Finset (BitString b)).erase z).biUnion fun x0 =>
            (((Finset.univ : Finset (BitString b)).erase z).erase x0).image
              (fun y0 => (z, x0, y0)) := by
        ext ⟨z, x0, y0⟩
        simp only [VT, validBlockTriples, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨_, h1, h2, h3⟩
          exact ⟨z, Finset.mem_univ z, x0, ⟨h1.symm, Finset.mem_univ x0⟩,
            y0, ⟨h3.symm, h2.symm, Finset.mem_univ y0⟩, rfl⟩
        · rintro ⟨z', _, x0', ⟨hx0z, _⟩, y0', ⟨hy0x, hy0z, _⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact ⟨Finset.mem_univ _, hx0z.symm, hy0z.symm, hy0x.symm⟩
      rw [heq, Finset.card_biUnion]
      · have hc1 : ∀ z ∈ (Finset.univ : Finset (BitString b)),
            (((Finset.univ : Finset (BitString b)).erase z).biUnion fun x0 =>
              (((Finset.univ : Finset (BitString b)).erase z).erase x0).image
                (fun y0 => (z, x0, y0))).card =
            (2 ^ b - 1) * (2 ^ b - 2) := by
          intro z _
          rw [Finset.card_biUnion]
          · have hc2 : ∀ x0 ∈ (Finset.univ : Finset (BitString b)).erase z,
                ((((Finset.univ : Finset (BitString b)).erase z).erase x0).image
                  (fun y0 => (z, x0, y0))).card =
                2 ^ b - 2 := by
              intro x0 hx0
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                Finset.card_erase_of_mem hx0,
                Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
              simp; omega
            rw [Finset.sum_congr rfl hc2, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, smul_eq_mul]
            simp
          · intro x1 _ x2 _ hne
            exact Finset.disjoint_left.mpr fun t h1 h2 => by
              rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
              exact hne ((Prod.mk.inj (Prod.mk.inj heq1).2).1.trans
                (Prod.mk.inj (Prod.mk.inj heq2).2).1.symm)
        rw [Finset.sum_congr rfl hc1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        simp [Nat.mul_assoc]
      · intro z1 _ z2 _ hne
        exact Finset.disjoint_left.mpr fun t h1 h2 => by
          rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
          rcases Finset.mem_image.mp h1' with ⟨_, _, heq1⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
          rcases Finset.mem_image.mp h2' with ⟨_, _, heq2⟩
          exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    have hVT_pos : 0 < VT.card := by
      rw [hVT_card]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    let XiSet : Finset (Fin m → BitString b × BitString b × BitString b) :=
      Fintype.piFinset fun _ => VT
    have hXi_card : XiSet.card = VT.card ^ m := by simp [XiSet, Fintype.card_piFinset]
    have hXi_pos : 0 < XiSet.card := by rw [hXi_card]; exact pow_pos hVT_pos m
    let pushAvg : (BitString m × BitString m → ℝ) →
        (Fin m → BitString b) × (Fin m → BitString b) → ℝ :=
      fun ν q =>
        (∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
          if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0) /
        (XiSet.card : ℝ)
    let μ₀_blk := pushAvg (disjMu0 s)
    let μ₁_blk := pushAvg (disjMu1 s)
    have hpush_rect : ∀ (ν : BitString m × BitString m → ℝ)
        (R : CommRect (Fin m → BitString b) (Fin m → BitString b)),
        rectMass (pushAvg ν) R =
        (∑ Ξ ∈ XiSet, rectMass ν (R.comap (blockPhiA Ξ) (blockPhiB Ξ))) / (XiSet.card : ℝ) := by
      intro ν R
      unfold rectMass pushAvg
      have hite_mul : ∀ q : (Fin m → BitString b) × (Fin m → BitString b),
          (if R.mem q.1 q.2 = true then
            (∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
              if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0) /
              (XiSet.card : ℝ)
           else 0) =
          (if R.mem q.1 q.2 = true then (1 : ℝ) else 0) *
            ((∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
              if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0) *
              (XiSet.card : ℝ)⁻¹) := fun q => by
        rw [div_eq_mul_inv]
        split_ifs <;> ring
      simp_rw [hite_mul]
      have hpull : (∑ q : (Fin m → BitString b) × (Fin m → BitString b),
          (if R.mem q.1 q.2 = true then (1 : ℝ) else 0) *
            ((∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
              if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0) *
              (XiSet.card : ℝ)⁻¹)) =
          (∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
            if (R.comap (blockPhiA Ξ) (blockPhiB Ξ)).mem uv.1 uv.2 = true then ν uv else 0) *
            (XiSet.card : ℝ)⁻¹ := by
        have hstep1 : ∀ q : (Fin m → BitString b) × (Fin m → BitString b),
            (if R.mem q.1 q.2 = true then (1 : ℝ) else 0) *
              ((∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
                if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0) *
                (XiSet.card : ℝ)⁻¹) =
            (∑ Ξ ∈ XiSet, ∑ uv : BitString m × BitString m,
              (if R.mem q.1 q.2 = true then (1 : ℝ) else 0) *
                (if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0)) *
              (XiSet.card : ℝ)⁻¹ := fun q => by
          rw [← mul_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun Ξ _ => Finset.mul_sum _ _ _
        simp_rw [hstep1]
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Ξ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun uv _ => ?_
        have hsingle : ∀ q : (Fin m → BitString b) × (Fin m → BitString b),
            (if R.mem q.1 q.2 = true then (1 : ℝ) else 0) *
              (if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then ν uv else 0) =
            if q = (blockPhiA Ξ uv.1, blockPhiB Ξ uv.2) then
              (if R.mem (blockPhiA Ξ uv.1) (blockPhiB Ξ uv.2) = true then ν uv else 0)
            else 0 := by
          rintro ⟨q1, q2⟩
          by_cases h1 : blockPhiA Ξ uv.1 = q1 <;> by_cases h2 : blockPhiB Ξ uv.2 = q2
          · subst h1; subst h2
            by_cases hm : R.mem (blockPhiA Ξ uv.1) (blockPhiB Ξ uv.2) = true <;> simp [hm]
          · dsimp only
            have hc : ¬(blockPhiA Ξ uv.1 = q1 ∧ blockPhiB Ξ uv.2 = q2) := fun h => h2 h.2
            have hp : ¬((q1, q2) = (blockPhiA Ξ uv.1, blockPhiB Ξ uv.2)) := fun h =>
              h2 (Prod.mk.inj h).2.symm
            simp only [hc, hp, ↓reduceIte, mul_zero]
          · dsimp only
            have hc : ¬(blockPhiA Ξ uv.1 = q1 ∧ blockPhiB Ξ uv.2 = q2) := fun h => h1 h.1
            have hp : ¬((q1, q2) = (blockPhiA Ξ uv.1, blockPhiB Ξ uv.2)) := fun h =>
              h1 (Prod.mk.inj h).1.symm
            simp only [hc, hp, ↓reduceIte, mul_zero]
          · dsimp only
            have hc : ¬(blockPhiA Ξ uv.1 = q1 ∧ blockPhiB Ξ uv.2 = q2) := fun h => h1 h.1
            have hp : ¬((q1, q2) = (blockPhiA Ξ uv.1, blockPhiB Ξ uv.2)) := fun h =>
              h1 (Prod.mk.inj h).1.symm
            simp only [hc, hp, ↓reduceIte, mul_zero]
        simp_rw [hsingle]
        simp [CommRect.mem_comap]
      rw [hpull, div_eq_mul_inv]
    have hphi_eq_iff : ∀ Ξ ∈ XiSet, ∀ (u v : BitString m) (i : Fin m),
        blockPhiA Ξ u i = blockPhiB Ξ v i ↔ (u i = true ∧ v i = true) := by
      intro Ξ hΞ u v i
      have hiVT := Fintype.mem_piFinset.mp hΞ i
      rcases (Finset.mem_filter.mp hiVT).2 with ⟨h1, h2, h3⟩
      unfold blockPhiA blockPhiB
      cases u i <;> cases v i
      · simp [h3]
      · simp [Ne.symm h1]
      · simp [h2]
      · simp
    have hpw_push : ∀ ν, IsProbWeight ν → IsProbWeight (pushAvg ν) := by
      intro ν hν
      refine ⟨fun q => div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun uv _ => by split_ifs <;> [exact hν.1 uv; linarith])
        (Nat.cast_nonneg _), ?_⟩
      have hu := hpush_rect ν (CommRect.univ _ _)
      have hsum1 : (∑ q : (Fin m → BitString b) × (Fin m → BitString b), pushAvg ν q) =
          rectMass (pushAvg ν) (CommRect.univ _ _) := by
        unfold rectMass
        exact Finset.sum_congr rfl fun q _ => by simp [CommRect.univ, CommRect.mem]
      have hsum2 : ∀ Ξ ∈ XiSet,
          rectMass ν ((CommRect.univ _ _).comap (blockPhiA Ξ) (blockPhiB Ξ)) = 1 := by
        intro Ξ _
        unfold rectMass
        have heq : (∑ uv : BitString m × BitString m,
            if ((CommRect.univ _ _).comap (blockPhiA Ξ) (blockPhiB Ξ)).mem uv.1 uv.2 = true then
              ν uv else 0) =
            ∑ uv : BitString m × BitString m, ν uv :=
          Finset.sum_congr rfl fun uv _ => by
            rw [CommRect.mem_comap]
            simp [CommRect.univ, CommRect.mem]
        rw [heq, hν.2]
      rw [hsum1, hu, Finset.sum_congr rfl hsum2, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpos : (0 : ℝ) < (XiSet.card : ℝ) := by exact_mod_cast hXi_pos
      exact div_self hpos.ne'
    have hsupp0_blk : ∀ q,
        ¬((CommProb.ofTotal (blockEqFunc m b)).dom q.1 q.2 = true ∧
          (CommProb.ofTotal (blockEqFunc m b)).val q.1 q.2 = false) →
        μ₀_blk q = 0 := by
      intro q hq
      simp only [CommProb.ofTotal, true_and, Bool.not_eq_false] at hq
      dsimp only [μ₀_blk, pushAvg]
      rw [div_eq_zero_iff]; left
      refine Finset.sum_eq_zero fun Ξ hΞ => Finset.sum_eq_zero fun uv _ => ?_
      split_ifs with heq
      · rw [← heq.1, ← heq.2] at hq
        simp only [blockEqFunc, decide_eq_true_eq] at hq
        rcases hq with ⟨i, hi⟩
        have huv_i := (hphi_eq_iff Ξ hΞ uv.1 uv.2 i).mp hi
        unfold disjMu0
        rw [div_eq_zero_iff]; left
        refine Finset.sum_eq_zero fun ui _ => ?_
        split_ifs with hex
        · exfalso
          rcases (disjHit0_eq_true_iff s ui uv).mp hex with ⟨⟨xS, hxS, hx_eq⟩, ⟨yS, hyS, hy_eq⟩⟩
          have hi_xS : i ∈ xS := by
            have := huv_i.1
            rw [← hx_eq, bitStringOfFinset_apply, decide_eq_true_eq] at this; exact this
          have hi_yS : i ∈ yS := by
            have := huv_i.2
            rw [← hy_eq, bitStringOfFinset_apply, decide_eq_true_eq] at this; exact this
          have hiU : i ∈ ui.1 := Finset.erase_subset _ _ ((Finset.mem_powersetCard.mp hxS).1 hi_xS)
          exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hyS).1 hi_yS)).2 hiU
        · rfl
      · rfl
    have hsupp1_blk : ∀ q,
        ¬((CommProb.ofTotal (blockEqFunc m b)).dom q.1 q.2 = true ∧
          (CommProb.ofTotal (blockEqFunc m b)).val q.1 q.2 = true) →
        μ₁_blk q = 0 := by
      intro q hq
      simp only [CommProb.ofTotal, true_and] at hq
      dsimp only [μ₁_blk, pushAvg]
      rw [div_eq_zero_iff]; left
      refine Finset.sum_eq_zero fun Ξ hΞ => Finset.sum_eq_zero fun uv _ => ?_
      split_ifs with heq
      · by_cases hu1 : uniqueInterFunc m uv.1 uv.2 = true
        · exfalso; apply hq
          rw [← heq.1, ← heq.2]
          simp only [uniqueInterFunc, decide_eq_true_eq] at hu1
          have h1 :
              1 ≤ (Finset.univ.filter fun i : Fin m => uv.1 i = true ∧ uv.2 i = true).card := by
            omega
          rcases Finset.one_le_card.mp h1 with ⟨i, hi⟩
          simp only [blockEqFunc, decide_eq_true_eq]
          exact ⟨i, (hphi_eq_iff Ξ hΞ uv.1 uv.2 i).mpr (Finset.mem_filter.mp hi).2⟩
        · have hu0 : uniqueInterFunc (128 * s - 1) uv.1 uv.2 = false := Bool.eq_false_iff.mpr hu1
          exact hdisj.2.2.2.1 uv (by simp [CommProb.ofTotal, hu0])
      · rfl
    let δ : ℝ := 36000 * ((s : ℝ) ^ 2) / (2 ^ s : ℝ)
    have hcorr_blk : ∀ R, rectMass μ₀_blk R ≤ (1024 : ℝ) * rectMass μ₁_blk R + δ := by
      intro R
      rw [hpush_rect (disjMu0 s) R, hpush_rect (disjMu1 s) R]
      have hpos : (0 : ℝ) < (XiSet.card : ℝ) := by exact_mod_cast hXi_pos
      have hsum_le :
          (∑ Ξ ∈ XiSet, rectMass (disjMu0 s) (R.comap (blockPhiA Ξ) (blockPhiB Ξ))) ≤
          ∑ Ξ ∈ XiSet,
            ((1024 : ℝ) * rectMass (disjMu1 s) (R.comap (blockPhiA Ξ) (blockPhiB Ξ)) + δ) :=
        Finset.sum_le_sum fun Ξ _ => hdisj.2.2.2.2.2.2.1 _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hdiv := div_le_div_of_nonneg_right hsum_le hpos.le
      have heq_r :
          (1024 * (∑ Ξ ∈ XiSet, rectMass (disjMu1 s) (R.comap (blockPhiA Ξ) (blockPhiB Ξ))) +
            (XiSet.card : ℝ) * δ) / (XiSet.card : ℝ) =
          1024 * ((∑ Ξ ∈ XiSet, rectMass (disjMu1 s) (R.comap (blockPhiA Ξ) (blockPhiB Ξ))) /
            (XiSet.card : ℝ)) + δ := by
        field_simp [hpos.ne']
      linarith
    have hmono_blk : ∀ R : CommRect (Fin m → BitString b) (Fin m → BitString b),
        IsOneMono (CommProb.ofTotal (blockEqFunc m b)) R →
        rectMass μ₁_blk R ≤ δ := by
      intro R hR_mono
      have hpt_blk : ∀ q : (Fin m → BitString b) × (Fin m → BitString b),
          μ₁_blk q ≤ (1 : ℝ) / (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) := by
        intro q
        have hswap_q : μ₁_blk q =
            ∑ uv : BitString m × BitString m, disjMu1 s uv *
              (((XiSet.filter fun Ξ =>
                  blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2).card : ℝ) /
               (XiSet.card : ℝ)) := by
          dsimp only [μ₁_blk, pushAvg]
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun uv _ => ?_
          have hc : (∑ Ξ ∈ XiSet,
              if blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2 then disjMu1 s uv else 0) =
              disjMu1 s uv * ((XiSet.filter fun Ξ =>
                blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hc, mul_div_assoc]
        have hfiber_uv : ∀ uv : BitString m × BitString m,
            uniqueInterFunc m uv.1 uv.2 = true →
            ((XiSet.filter fun Ξ =>
                blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2).card : ℝ) /
              (XiSet.card : ℝ) ≤
            (1 : ℝ) / (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) := by
          intro uv huv1
          simp only [uniqueInterFunc, decide_eq_true_eq] at huv1
          have h1 :
              1 ≤ (Finset.univ.filter fun i : Fin m => uv.1 i = true ∧ uv.2 i = true).card := by
            omega
          rcases Finset.one_le_card.mp h1 with ⟨i₀, hi₀⟩
          have hi₀_mem := (Finset.mem_filter.mp hi₀).2
          have hrest_not_both : ∀ j : Fin m, j ≠ i₀ → ¬(uv.1 j = true ∧ uv.2 j = true) := by
            intro j hjne hboth
            have hsub2 : ({i₀, j} : Finset (Fin m)) ⊆
                Finset.univ.filter (fun k : Fin m => uv.1 k = true ∧ uv.2 k = true) := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk'
              · exact hi₀
              · rw [Finset.mem_singleton.mp hk']
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth⟩
            have hc2 :
                2 ≤ (Finset.univ.filter fun k : Fin m => uv.1 k = true ∧ uv.2 k = true).card := by
              calc 2 = ({i₀, j} : Finset (Fin m)).card := by
                    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hjne]),
                      Finset.card_singleton]
                _ ≤ _ := Finset.card_le_card hsub2
            omega
          let Fib : Fin m → Finset (BitString b × BitString b × BitString b) := fun j =>
            VT.filter fun t =>
              (if uv.1 j then t.1 else t.2.1) = q.1 j ∧
              (if uv.2 j then t.1 else t.2.2) = q.2 j
          have hsub_pi :
              (XiSet.filter fun Ξ => blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2) ⊆
              Fintype.piFinset Fib := by
            intro Ξ hΞ
            rcases Finset.mem_filter.mp hΞ with ⟨hΞ_in, hA, hB⟩
            refine Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hΞ_in j, ?_⟩
            exact ⟨congrFun hA j, congrFun hB j⟩
          have hFib_i0 : (Fib i₀).card ≤ (2 ^ b - 1) * (2 ^ b - 2) := by
            let S1 := (Finset.univ : Finset (BitString b)).erase (q.1 i₀)
            have hbiu0 : Fib i₀ ⊆ S1.biUnion fun x0 =>
                (S1.erase x0).image (fun y0 => (q.1 i₀, x0, y0)) := by
              rintro ⟨z, x0, y0⟩ ht
              rcases Finset.mem_filter.mp ht with ⟨htVT, he1, he2⟩
              simp only [hi₀_mem.1, hi₀_mem.2, ↓reduceIte] at he1 he2
              rcases (Finset.mem_filter.mp htVT).2 with ⟨hd1, hd2, hd3⟩
              subst he1
              refine Finset.mem_biUnion.mpr
                ⟨x0, Finset.mem_erase.mpr ⟨hd1.symm, Finset.mem_univ _⟩, ?_⟩
              exact Finset.mem_image.mpr ⟨y0, Finset.mem_erase.mpr ⟨hd3.symm,
                Finset.mem_erase.mpr ⟨hd2.symm, Finset.mem_univ _⟩⟩, rfl⟩
            calc (Fib i₀).card ≤ (S1.biUnion _).card := Finset.card_le_card hbiu0
              _ ≤ ∑ x0 ∈ S1, ((S1.erase x0).image _).card := Finset.card_biUnion_le
              _ ≤ ∑ _x0 ∈ S1, (2 ^ b - 2) := by
                  refine Finset.sum_le_sum fun x0 hx0 => ?_
                  refine le_trans Finset.card_image_le ?_
                  rw [Finset.card_erase_of_mem hx0,
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                  simp; omega
              _ = (2 ^ b - 1) * (2 ^ b - 2) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, smul_eq_mul]
                  simp
          have hFib_other : ∀ j : Fin m, j ≠ i₀ → (Fib j).card ≤ 2 ^ b - 2 := by
            intro j hjne
            have hnb := hrest_not_both j hjne
            cases hu1 : uv.1 j <;> cases hu2 : uv.2 j
            · let Free := ((Finset.univ : Finset (BitString b)).erase (q.1 j)).erase (q.2 j)
              have hsub_f : (Fib j).card ≤ Free.card := by
                refine Finset.card_le_card_of_injOn (fun t => t.1)
                  (fun t ht => by
                    rcases Finset.mem_filter.mp ht with ⟨htVT, he1, he2⟩
                    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at he1 he2
                    rcases (Finset.mem_filter.mp htVT).2 with ⟨hd1, hd2, _⟩
                    exact Finset.mem_erase.mpr ⟨by rw [← he2]; exact hd2,
                      Finset.mem_erase.mpr ⟨by rw [← he1]; exact hd1, Finset.mem_univ _⟩⟩)
                  (fun t₁ h₁ t₂ h₂ hz => by
                    rcases Finset.mem_filter.mp h₁ with ⟨_, ha1, hb1⟩
                    rcases Finset.mem_filter.mp h₂ with ⟨_, ha2, hb2⟩
                    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at ha1 hb1 ha2 hb2
                    exact Prod.ext hz (Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)))
              by_cases hqq : q.1 j = q.2 j
              · have hemp : Fib j = ∅ := by
                  ext t
                  simp only [Fib, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro htVT he1 he2
                  simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at he1 he2
                  exact (Finset.mem_filter.mp htVT).2.2.2 (he1.trans (hqq.trans he2.symm))
                rw [hemp]; simp
              · calc (Fib j).card ≤ Free.card := hsub_f
                  _ = 2 ^ b - 2 := by
                    rw [Finset.card_erase_of_mem
                        (Finset.mem_erase.mpr ⟨Ne.symm hqq, Finset.mem_univ _⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                    simp; omega
            · let Free := ((Finset.univ : Finset (BitString b)).erase (q.1 j)).erase (q.2 j)
              have hsub_f : (Fib j).card ≤ Free.card := by
                refine Finset.card_le_card_of_injOn (fun t => t.2.2)
                  (fun t ht => by
                    rcases Finset.mem_filter.mp ht with ⟨htVT, he1, he2⟩
                    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at he1 he2
                    rcases (Finset.mem_filter.mp htVT).2 with ⟨_, hd2, hd3⟩
                    exact Finset.mem_erase.mpr ⟨by rw [← he2]; exact hd2.symm,
                      Finset.mem_erase.mpr ⟨by rw [← he1]; exact hd3.symm, Finset.mem_univ _⟩⟩)
                  (fun t₁ h₁ t₂ h₂ hz => by
                    rcases Finset.mem_filter.mp h₁ with ⟨_, ha1, hb1⟩
                    rcases Finset.mem_filter.mp h₂ with ⟨_, ha2, hb2⟩
                    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at ha1 hb1 ha2 hb2
                    exact Prod.ext (hb1.trans hb2.symm) (Prod.ext (ha1.trans ha2.symm) hz))
              by_cases hqq : q.1 j = q.2 j
              · have hemp : Fib j = ∅ := by
                  ext t
                  simp only [Fib, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro htVT he1 he2
                  simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at he1 he2
                  exact (Finset.mem_filter.mp htVT).2.1 (he2.trans (hqq.symm.trans he1.symm))
                rw [hemp]; simp
              · calc (Fib j).card ≤ Free.card := hsub_f
                  _ = 2 ^ b - 2 := by
                    rw [Finset.card_erase_of_mem
                        (Finset.mem_erase.mpr ⟨Ne.symm hqq, Finset.mem_univ _⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                    simp; omega
            · let Free := ((Finset.univ : Finset (BitString b)).erase (q.1 j)).erase (q.2 j)
              have hsub_f : (Fib j).card ≤ Free.card := by
                refine Finset.card_le_card_of_injOn (fun t => t.2.1)
                  (fun t ht => by
                    rcases Finset.mem_filter.mp ht with ⟨htVT, he1, he2⟩
                    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at he1 he2
                    rcases (Finset.mem_filter.mp htVT).2 with ⟨hd1, _, hd3⟩
                    exact Finset.mem_erase.mpr ⟨by rw [← he2]; exact hd3,
                      Finset.mem_erase.mpr ⟨by rw [← he1]; exact hd1.symm, Finset.mem_univ _⟩⟩)
                  (fun t₁ h₁ t₂ h₂ hz => by
                    rcases Finset.mem_filter.mp h₁ with ⟨_, ha1, hb1⟩
                    rcases Finset.mem_filter.mp h₂ with ⟨_, ha2, hb2⟩
                    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at ha1 hb1 ha2 hb2
                    exact Prod.ext (ha1.trans ha2.symm) (Prod.ext hz (hb1.trans hb2.symm)))
              by_cases hqq : q.1 j = q.2 j
              · have hemp : Fib j = ∅ := by
                  ext t
                  simp only [Fib, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro htVT he1 he2
                  simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at he1 he2
                  exact (Finset.mem_filter.mp htVT).2.2.1 (he1.trans (hqq.trans he2.symm))
                rw [hemp]; simp
              · calc (Fib j).card ≤ Free.card := hsub_f
                  _ = 2 ^ b - 2 := by
                    rw [Finset.card_erase_of_mem
                        (Finset.mem_erase.mpr ⟨Ne.symm hqq, Finset.mem_univ _⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                    simp; omega
            · exact absurd ⟨hu1, hu2⟩ hnb
          have hprod_Fib : (Fintype.piFinset Fib).card ≤ (2 ^ b - 1) * (2 ^ b - 2) ^ m := by
            rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have herase_le :
                (∏ j ∈ Finset.univ.erase i₀, (Fib j).card) ≤ (2 ^ b - 2) ^ (m - 1) := by
              calc
                (∏ j ∈ Finset.univ.erase i₀, (Fib j).card)
                  ≤ ∏ _j ∈ Finset.univ.erase i₀, (2 ^ b - 2) :=
                    Finset.prod_le_prod fun j hj => hFib_other j (Finset.mem_erase.mp hj).1
                _ = (2 ^ b - 2) ^ (m - 1) := by
                    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                      Finset.card_univ, Fintype.card_fin]
            have hm_pos : 1 ≤ m := by dsimp [m]; omega
            calc (Fib i₀).card * (∏ j ∈ Finset.univ.erase i₀, (Fib j).card)
                ≤ ((2 ^ b - 1) * (2 ^ b - 2)) * (2 ^ b - 2) ^ (m - 1) :=
                  Nat.mul_le_mul hFib_i0 herase_le
              _ = (2 ^ b - 1) * ((2 ^ b - 2) * (2 ^ b - 2) ^ (m - 1)) := by ring
              _ = (2 ^ b - 1) * (2 ^ b - 2) ^ m := by
                  congr 1; rw [← pow_succ', Nat.sub_add_cancel hm_pos]
          have hcard_filt_le := le_trans (Finset.card_le_card hsub_pi) hprod_Fib
          have hden_pos : (0 : ℝ) < ((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1) := by
            have : 1 ≤ 2 ^ b - 1 := by omega
            positivity
          have hXi_pos_r : (0 : ℝ) < (XiSet.card : ℝ) := by exact_mod_cast hXi_pos
          rw [div_le_div_iff₀ hXi_pos_r hden_pos, one_mul]
          have hm_pos : 1 ≤ m := by dsimp [m]; omega
          have hexact_den :
              ((2 ^ b - 1) * (2 ^ b - 2) ^ m) * ((2 ^ b) ^ m * (2 ^ b - 1) ^ (m - 1)) =
              XiSet.card := by
            rw [hXi_card, hVT_card, mul_pow, mul_pow]
            calc ((2 ^ b - 1) * (2 ^ b - 2) ^ m) * ((2 ^ b) ^ m * (2 ^ b - 1) ^ (m - 1))
                = (2 ^ b) ^ m * ((2 ^ b - 1) * (2 ^ b - 1) ^ (m - 1)) * (2 ^ b - 2) ^ m := by ring
              _ = (2 ^ b) ^ m * (2 ^ b - 1) ^ m * (2 ^ b - 2) ^ m := by
                  rw [← pow_succ', Nat.sub_add_cancel hm_pos]
          have hnat_mul := Nat.mul_le_mul_right ((2 ^ b) ^ m * (2 ^ b - 1) ^ (m - 1)) hcard_filt_le
          rw [hexact_den] at hnat_mul
          have hreal_mul :
              (((XiSet.filter fun Ξ =>
                  blockPhiA Ξ uv.1 = q.1 ∧ blockPhiB Ξ uv.2 = q.2).card *
                ((2 ^ b) ^ m * (2 ^ b - 1) ^ (m - 1)) : ℕ) : ℝ) ≤ (XiSet.card : ℝ) := by
            exact_mod_cast hnat_mul
          push_cast at hreal_mul
          linarith
        rw [hswap_q]
        calc
          _ ≤ ∑ uv : BitString m × BitString m,
                disjMu1 s uv *
                  ((1 : ℝ) / (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1))) := by
              refine Finset.sum_le_sum fun uv _ => ?_
              by_cases hu1 : uniqueInterFunc m uv.1 uv.2 = true
              · exact mul_le_mul_of_nonneg_left (hfiber_uv uv hu1) (hdisj.2.1.1 uv)
              · have hu0 : uniqueInterFunc (128 * s - 1) uv.1 uv.2 = false :=
                  Bool.eq_false_iff.mpr hu1
                rw [hdisj.2.2.2.1 uv (by simp [CommProb.ofTotal, hu0]), zero_mul, zero_mul]
          _ = (∑ uv, disjMu1 s uv) *
                ((1 : ℝ) / (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1))) :=
              (Finset.sum_mul _ _ _).symm
          _ = (1 : ℝ) / (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) := by
              rw [hdisj.2.1.2, one_mul]
      have hrect_card_le : R.leftSet.card * R.rightSet.card ≤
          (m * (2 ^ b) ^ (m - 1)) * (m * (2 ^ b) ^ (m - 1)) := by
        by_cases hempL : R.leftSet = ∅
        · rw [hempL]; simp
        · by_cases hempR : R.rightSet = ∅
          · rw [hempR]; simp
          · rcases Finset.nonempty_iff_ne_empty.mpr hempL with ⟨x₀, hx₀⟩
            rcases Finset.nonempty_iff_ne_empty.mpr hempR with ⟨y₀, hy₀⟩
            have hside_card : ∀ (S : Finset (Fin m → BitString b)) (z₀ : Fin m → BitString b),
                (∀ x ∈ S, ∃ i : Fin m, x i = z₀ i) → S.card ≤ m * (2 ^ b) ^ (m - 1) := by
              intro S z₀ hhit
              have hcov : S ⊆ (Finset.univ : Finset (Fin m)).biUnion fun i =>
                  S.filter fun x => x i = z₀ i := by
                intro x hx
                rcases hhit x hx with ⟨i, hi⟩
                exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
              have hslice : ∀ i : Fin m,
                  (S.filter fun x => x i = z₀ i).card ≤ (2 ^ b) ^ (m - 1) := by
                intro i
                let Rest := Fintype.piFinset fun _ : ↑(Finset.univ.erase i) =>
                  (Finset.univ : Finset (BitString b))
                have hinj_s : (S.filter fun x => x i = z₀ i).card ≤ Rest.card := by
                  refine Finset.card_le_card_of_injOn
                    (fun x (j : ↑(Finset.univ.erase i)) => x j.1)
                    (fun _ _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _)
                    (fun x₁ hx₁ x₂ hx₂ heq => by
                      funext j
                      by_cases hji : j = i
                      · subst hji
                        exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
                      · exact congrFun heq ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩)
                calc (S.filter fun x => x i = z₀ i).card ≤ Rest.card := hinj_s
                  _ = (2 ^ b) ^ (m - 1) := by
                    dsimp only [Rest]
                    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
                      Finset.card_univ, Fintype.card_coe,
                      Finset.card_erase_of_mem (Finset.mem_univ i)]
                    simp
              calc S.card ≤ ((Finset.univ : Finset (Fin m)).biUnion _).card :=
                    Finset.card_le_card hcov
                _ ≤ ∑ i : Fin m, (S.filter fun x => x i = z₀ i).card := Finset.card_biUnion_le
                _ ≤ ∑ _i : Fin m, (2 ^ b) ^ (m - 1) := Finset.sum_le_sum fun i _ => hslice i
                _ = m * (2 ^ b) ^ (m - 1) := by simp
            have hL := hside_card R.leftSet y₀ fun x hx => by
              have hm : R.mem x y₀ = true := by simp [CommRect.mem, hx, hy₀]
              simpa [CommProb.ofTotal, blockEqFunc] using hR_mono x y₀ hm rfl
            have hR := hside_card R.rightSet x₀ fun y hy => by
              have hm : R.mem x₀ y = true := by simp [CommRect.mem, hx₀, hy]
              have heq := hR_mono x₀ y hm rfl
              simp only [CommProb.ofTotal, blockEqFunc, decide_eq_true_eq] at heq
              rcases heq with ⟨i, hi⟩
              exact ⟨i, hi.symm⟩
            exact Nat.mul_le_mul hL hR
      have hmass_prod : rectMass μ₁_blk R ≤
          ((R.leftSet.card * R.rightSet.card : ℕ) : ℝ) /
            (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) := by
        unfold rectMass
        have hf : (∑ q : (Fin m → BitString b) × (Fin m → BitString b),
            if R.mem q.1 q.2 = true then μ₁_blk q else 0) =
            ∑ q ∈ R.leftSet ×ˢ R.rightSet, μ₁_blk q := by
          rw [← Finset.sum_filter]
          congr 1; ext ⟨q1, q2⟩; simp [CommRect.mem]
        rw [hf]
        calc
          (∑ q ∈ R.leftSet ×ˢ R.rightSet, μ₁_blk q)
            ≤ ∑ _q ∈ R.leftSet ×ˢ R.rightSet,
                (1 : ℝ) / (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) :=
              Finset.sum_le_sum fun q _ => hpt_blk q
          _ = ((R.leftSet.card * R.rightSet.card : ℕ) : ℝ) /
                (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
      have h2m_le_2b : 2 * m ≤ 2 ^ b := by
        have hs_pow : s ≤ 2 ^ s := le_of_lt (Nat.lt_two_pow_self)
        have hpow8 : 2 ^ b = 256 * 2 ^ s := by dsimp [b]; rw [pow_add]; norm_num
        dsimp [m]; omega
      have hbern :
          (1 / 2 : ℝ) * ((2 ^ b : ℝ) ^ (m - 1)) ≤ ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1) := by
        have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
        have hp_sub : ((2 ^ b - 1 : ℕ) : ℝ) / (2 ^ b : ℝ) = 1 - (1 : ℝ) / (2 ^ b : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ b)]
          push_cast
          field_simp [h2b_pos.ne']
        have hbern_ind : ∀ (k : ℕ) {p : ℝ},
            0 ≤ p → p ≤ 1 → 1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
          intro k
          induction k with
          | zero => intro p _ _; simp
          | succ k ih =>
            intro p hp0 hp1
            have hk := ih hp0 hp1
            have hmul := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ 1 - p)
            rw [← pow_succ] at hmul
            push_cast
            have hkp : 0 ≤ (k : ℝ) * p ^ 2 := by positivity
            have hid : (1 - (k : ℝ) * p) * (1 - p) =
                1 - ((k : ℝ) + 1) * p + (k : ℝ) * p ^ 2 := by ring
            linarith
        have hp0 : 0 ≤ (1 : ℝ) / (2 ^ b : ℝ) := by positivity
        have hp1 : (1 : ℝ) / (2 ^ b : ℝ) ≤ 1 := by
          rw [div_le_one h2b_pos]; exact_mod_cast (by omega : 1 ≤ 2 ^ b)
        have hbi := hbern_ind (m - 1) hp0 hp1
        rw [← hp_sub, div_pow] at hbi
        have hm2b : ((m - 1 : ℕ) : ℝ) / (2 ^ b : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2b_pos (by positivity)]
          have : 2 * (m - 1) ≤ 2 ^ b := by omega
          have hr : (2 * (m - 1 : ℕ) : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast this
          linarith
        have hhalf : (1 / 2 : ℝ) ≤ 1 - ((m - 1 : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ b : ℝ)) := by
          have : ((m - 1 : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ b : ℝ)) =
              ((m - 1 : ℕ) : ℝ) / (2 ^ b : ℝ) := by ring
          linarith
        have hle_div :
            (1 / 2 : ℝ) ≤ (((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) / ((2 ^ b : ℝ) ^ (m - 1)) :=
          le_trans hhalf hbi
        exact (le_div_iff₀ (by positivity)).mp hle_div
      have hm_pos : 1 ≤ m := by dsimp [m]; omega
      have hden_pos : (0 : ℝ) < ((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1) := by
        have : 1 ≤ 2 ^ b - 1 := by omega
        positivity
      have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
      refine le_trans hmass_prod ?_
      have hnum_le : ((R.leftSet.card * R.rightSet.card : ℕ) : ℝ) ≤
          (m : ℝ) ^ 2 * ((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1)) := by
        calc ((R.leftSet.card * R.rightSet.card : ℕ) : ℝ)
            ≤ (((m * (2 ^ b) ^ (m - 1)) * (m * (2 ^ b) ^ (m - 1)) : ℕ) : ℝ) := by
              exact_mod_cast hrect_card_le
          _ = (m : ℝ) ^ 2 * ((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1)) := by
              push_cast; ring
      have hden_lb :
          (1 / 2 : ℝ) * ((2 ^ b : ℝ) * ((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1))) ≤
          ((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1) := by
        have hpow_m : (2 ^ b : ℝ) ^ m = (2 ^ b : ℝ) * (2 ^ b : ℝ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
        rw [hpow_m]
        have hm1 := mul_le_mul_of_nonneg_left hbern
          (by positivity : (0 : ℝ) ≤ (2 ^ b : ℝ) * (2 ^ b : ℝ) ^ (m - 1))
        linarith
      rw [div_le_iff₀ hden_pos]
      have hm_le_128s : (m : ℝ) ≤ 128 * (s : ℝ) := by
        have : m ≤ 128 * s := by dsimp [m]; omega
        exact_mod_cast this
      have h2b_eq : (2 ^ b : ℝ) = 256 * (2 ^ s : ℝ) := by
        dsimp [b]; rw [pow_add]; norm_num
      have hδ_prod : (m : ℝ) ^ 2 ≤ δ * ((1 / 2 : ℝ) * (2 ^ b : ℝ)) := by
        dsimp only [δ]
        rw [h2b_eq]
        have heq_rhs :
            (36000 * (s : ℝ) ^ 2 / (2 ^ s : ℝ)) * ((1 / 2 : ℝ) * (256 * (2 ^ s : ℝ))) =
            36000 * 128 * (s : ℝ) ^ 2 := by
          field_simp [h2s_pos.ne']; ring
        rw [heq_rhs]
        have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hP_nn : 0 ≤ ((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1)) := by positivity
      calc
        ((R.leftSet.card * R.rightSet.card : ℕ) : ℝ)
          ≤ (m : ℝ) ^ 2 * (((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1))) := by linarith
        _ ≤ (δ * ((1 / 2 : ℝ) * (2 ^ b : ℝ))) *
              (((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1))) :=
            mul_le_mul_of_nonneg_right hδ_prod hP_nn
        _ = δ * ((1 / 2 : ℝ) *
              ((2 ^ b : ℝ) * ((2 ^ b : ℝ) ^ (m - 1)) * ((2 ^ b : ℝ) ^ (m - 1)))) := by ring
        _ ≤ δ * (((2 ^ b : ℝ) ^ m) * ((2 ^ b - 1 : ℕ) : ℝ) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hden_lb hdisj.2.2.2.2.2.1
    have hBlkBound : HasCorrMonoBound (CommProb.ofTotal (blockEqFunc m b))
        μ₀_blk μ₁_blk (1024 : ℝ) δ :=
      ⟨hpw_push _ hdisj.1, hpw_push _ hdisj.2.1, hsupp0_blk, hsupp1_blk,
       by norm_num, hdisj.2.2.2.2.2.1, hcorr_blk, hmono_blk⟩
    have hLB := corrMono_zppNP1_and_coDP_lb hBlkBound
    have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
    refine ⟨⟨μ₀_blk, μ₁_blk, hBlkBound⟩, fun {k c} PiFam hd hP => ?_,
      fun {Ω} _ {k c} w PiFam hd hZ => ?_⟩
    · have hb := hLB.1 PiFam hd hP
      have hmul := mul_le_mul_of_nonneg_right hb h2s_pos.le
      dsimp only [δ] at hmul
      have hsimp :
          ((1024 : ℝ) + 2) * (2 ^ (c + k) : ℝ) *
            (36000 * (s : ℝ) ^ 2 / (2 ^ s : ℝ)) * (2 ^ s : ℝ) =
          36936000 * (s : ℝ) ^ 2 * (2 ^ (c + k) : ℝ) := by
        field_simp [h2s_pos.ne']; ring
      rw [hsimp] at hmul
      have hreal : (2 ^ s : ℝ) ≤ 36936000 * (s : ℝ) ^ 2 * (2 ^ (c + k) : ℝ) := by linarith
      exact_mod_cast hreal
    · have hb := hLB.2.1 w PiFam hd hZ
      have hmul := mul_le_mul_of_nonneg_right hb h2s_pos.le
      dsimp only [δ] at hmul
      have hsimp :
          ((1024 : ℝ) + 2) * (2 ^ (c + k) : ℝ) *
            (36000 * (s : ℝ) ^ 2 / (2 ^ s : ℝ)) * (2 ^ s : ℝ) =
          36936000 * (s : ℝ) ^ 2 * (2 ^ (c + k) : ℝ) := by
        field_simp [h2s_pos.ne']; ring
      rw [hsimp] at hmul
      have hreal : (2 ^ s : ℝ) ≤ 73872000 * (s : ℝ) ^ 2 * (2 ^ (c + k) : ℝ) := by linarith
      exact_mod_cast hreal

end Cslib.Communication.Classes
