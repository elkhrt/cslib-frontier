module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.Extractor.LeftoverHash
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bad-Input Bounds for Strong Seeded Extractors and Pairwise-Independent Hashing

This module establishes counting bounds on inputs that distinguish the output of a strong seeded
extractor from uniform, together with a counterexample showing that no hash family fixing `0`
across all seeds can be strictly pairwise independent on non-trivial output lengths.

## Main results

* `CslibFrontier.Probability.Extractor.strongExtractor_bad_inputs_lt`: for any `(k, ε)`-strong
  seeded extractor `Ext : BitString n → BitString d → BitString m` and any Boolean distinguisher
  `A : BitString d × BitString m → Bool`, strictly fewer than `2 ^ k` inputs `x : BitString n`
  satisfy `Pr_r[A(r, Ext x r) = true] < Pr_{r, z}[A(r, z) = true] - ε`.
* `CslibFrontier.Probability.Extractor.strongExtractor_bad_inputs_le`: weak inequality corollary
  bounding the bad-input set cardinality by `2 ^ k`.
* `CslibFrontier.Probability.Extractor.not_isPairwiseIndependentHash_of_zero_fixed`: for `m ≥ 1`,
  no hash family `h : BitString n → BitString d → BitString m` with `∀ r, h 0 r = 0` is strictly
  pairwise independent.
-/

public section

namespace CslibFrontier.Probability.Extractor

open Cslib Cslib.Probability

/-- For any `(k, ε)`-strong seeded extractor `Ext : BitString n → BitString d → BitString m` and
any Boolean distinguisher `A : BitString d × BitString m → Bool`, strictly fewer than `2 ^ k`
inputs `x : BitString n` satisfy `Pr_r[A(r, Ext x r) = true] < Pr_{r, z}[A(r, z) = true] - ε`. -/
theorem strongExtractor_bad_inputs_lt {n d m : ℕ}
    {Ext : BitString n → BitString d → BitString m} {k ε : ℝ}
    (hExt : IsStrongExtractor Ext k ε)
    (A : BitString d × BitString m → Bool) :
    ((Finset.univ.filter fun x : BitString n ↦
      ((Finset.univ.filter fun r : BitString d ↦ A (r, Ext x r) = true).card : ℝ) / (2 : ℝ) ^ d <
        ((Finset.univ.filter fun rz : BitString d × BitString m ↦ A rz = true).card : ℝ) /
          (2 : ℝ) ^ (d + m) - ε).card : ℝ) < (2 : ℝ) ^ k := by
  classical
  let μ : ℝ := ((Finset.univ.filter fun rz : BitString d × BitString m ↦ A rz = true).card : ℝ) /
    (2 : ℝ) ^ (d + m)
  let pX (x : BitString n) : ℝ :=
    ((Finset.univ.filter fun r : BitString d ↦ A (r, Ext x r) = true).card : ℝ) / (2 : ℝ) ^ d
  let Bad : Finset (BitString n) := Finset.univ.filter fun x ↦ pX x < μ - ε
  change (Bad.card : ℝ) < (2 : ℝ) ^ k
  by_cases hne : Bad.Nonempty
  · by_contra hge
    push Not at hge
    let X : PMF (BitString n) := Cslib.Probability.PMF.uniformOfFinset Bad hne
    have hcardPos : (0 : ℝ) < Bad.card := by exact_mod_cast hne.card_pos
    have hkMin : k ≤ Cslib.Probability.PMF.minEntropy X := by
      rw [Cslib.Probability.PMF.minEntropy_uniformOfFinset]
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hcardPos]
      exact hge
    have hdistJoint := hExt X hkMin
    let jointX : PMF (BitString d × BitString m) :=
      X.bind fun x ↦ (PMF.uniformOfFintype (BitString d)).map fun r ↦ (r, Ext x r)
    let jointU : PMF (BitString d × BitString m) :=
      PMF.uniformOfFintype (BitString d × BitString m)
    let score (rz : BitString d × BitString m) : ℝ := if A rz = true then 1 else 0
    have hscoreDiff :
        |(∑ rz, (jointX rz).toReal * score rz) - ∑ rz, (jointU rz).toReal * score rz| ≤ ε := by
      let signed (rz : BitString d × BitString m) : ℝ :=
        if A rz = true then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
      have hshift : ∀ Q : PMF (BitString d × BitString m),
          ∑ rz, (Q rz).toReal * signed rz = (∑ rz, (Q rz).toReal * score rz) - 1 / 2 := by
        intro Q
        have hrel : ∀ rz, (Q rz).toReal * signed rz =
            (Q rz).toReal * score rz - (1 / 2 : ℝ) * (Q rz).toReal := by
          intro rz
          by_cases hA : A rz = true <;> simp [signed, score, hA] <;> ring
        simp_rw [hrel, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Cslib.Probability.PMF.sum_toReal]
        ring
      have hbnd := Cslib.Probability.PMF.abs_sum_mul_sub_le jointX jointU signed (bound := 1 / 2)
        (fun rz ↦ by by_cases hA : A rz = true <;> simp [signed, hA])
      rw [hshift jointX, hshift jointU] at hbnd
      have hsub : ((∑ rz, (jointX rz).toReal * score rz) - 1 / 2) -
          ((∑ rz, (jointU rz).toReal * score rz) - 1 / 2) =
          (∑ rz, (jointX rz).toReal * score rz) - ∑ rz, (jointU rz).toReal * score rz := by ring
      rw [hsub] at hbnd
      linarith [hdistJoint]
    have hUval : ∑ rz, (jointU rz).toReal * score rz = μ := by
      have happly : ∀ rz, (jointU rz).toReal = 1 / (2 : ℝ) ^ (d + m) := by
        intro rz
        simp only [jointU, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, BitString, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat]
        rw [pow_add, one_div, mul_inv, mul_comm]
      simp only [happly, score, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hXval : ∑ rz, (jointX rz).toReal * score rz =
        (∑ x ∈ Bad, pX x) / (Bad.card : ℝ) := by
      have hexp : ∑ rz, (jointX rz).toReal * score rz =
          ∑ x : BitString n, (X x).toReal * pX x := by
        simp only [jointX, PMF.bind_apply, tsum_fintype]
        have hinner : ∀ (x : BitString n) (rz : BitString d × BitString m),
            (X x * ((PMF.uniformOfFintype (BitString d)).map (fun r ↦ (r, Ext x r))) rz) ≠ ⊤ :=
          fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
        simp_rw [ENNReal.toReal_sum (fun x _ ↦ hinner x _), Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
        congr 1
        have hmapSum : ∑ rz : BitString d × BitString m,
            (((PMF.uniformOfFintype (BitString d)).map (fun r ↦ (r, Ext x r))) rz).toReal *
              score rz =
            ∑ r : BitString d,
              ((PMF.uniformOfFintype (BitString d)) r).toReal * score (r, Ext x r) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single (Ext x r)]
          · congr 1
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single r]
            · simp
            · intro r' _ hr'
              have hnePair : (r, Ext x r) ≠ (r', Ext x r') := fun hp ↦ hr' (Prod.mk.inj hp).1.symm
              simp [hnePair]
            · simp
          · intro z _ hz
            have h0 : ((PMF.uniformOfFintype (BitString d)).map (fun r' ↦ (r', Ext x r'))) (r, z) =
                0 := by
              rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
              intro r' _
              have hnePair : (r, z) ≠ (r', Ext x r') := by
                intro hp
                have hrEq : r = r' := (Prod.mk.inj hp).1
                subst hrEq
                exact hz (Prod.mk.inj hp).2
              simp [hnePair]
            simp [h0]
          · simp
        rw [hmapSum]
        have hUr : ∀ r : BitString d,
            ((PMF.uniformOfFintype (BitString d)) r).toReal = 1 / (2 : ℝ) ^ d := by
          intro r
          simp [BitString, PMF.uniformOfFintype_apply]
        simp only [hUr, score, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [pX]
        ring
      rw [hexp]
      have hXapp : ∀ x : BitString n,
          (X x).toReal = if x ∈ Bad then 1 / (Bad.card : ℝ) else 0 := by
        intro x
        by_cases hx : x ∈ Bad <;> simp [X, PMF.uniformOfFinset_apply, hx]
      simp only [hXapp, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      rw [← Finset.mul_sum]
      ring
    rw [hUval, hXval] at hscoreDiff
    have hsumLt : ∑ x ∈ Bad, pX x < (Bad.card : ℝ) * (μ - ε) := by
      calc ∑ x ∈ Bad, pX x
        _ < ∑ _x ∈ Bad, (μ - ε) :=
            Finset.sum_lt_sum_of_nonempty hne fun x hx ↦ (Finset.mem_filter.1 hx).2
        _ = (Bad.card : ℝ) * (μ - ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdivLt : (∑ x ∈ Bad, pX x) / (Bad.card : ℝ) < μ - ε :=
      (div_lt_iff₀ hcardPos).2 (by linarith)
    have hgeLow : μ - ε ≤ (∑ x ∈ Bad, pX x) / (Bad.card : ℝ) := by
      have := (abs_le.1 hscoreDiff).1
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Weak inequality corollary bounding the bad-input cardinality of a `(k, ε)`-strong seeded
extractor by `2 ^ k`. -/
theorem strongExtractor_bad_inputs_le {n d m : ℕ}
    {Ext : BitString n → BitString d → BitString m} {k ε : ℝ}
    (hExt : IsStrongExtractor Ext k ε)
    (A : BitString d × BitString m → Bool) :
    ((Finset.univ.filter fun x : BitString n ↦
      ((Finset.univ.filter fun r : BitString d ↦ A (r, Ext x r) = true).card : ℝ) / (2 : ℝ) ^ d <
        ((Finset.univ.filter fun rz : BitString d × BitString m ↦ A rz = true).card : ℝ) /
          (2 : ℝ) ^ (d + m) - ε).card : ℝ) ≤ (2 : ℝ) ^ k :=
  (strongExtractor_bad_inputs_lt hExt A).le

/-- No hash family `h : BitString n → BitString d → BitString m` fixing the zero vector across all
seeds can be strictly pairwise independent whenever `m ≥ 1`. -/
theorem not_isPairwiseIndependentHash_of_zero_fixed {n d m : ℕ} (hm : 1 ≤ m)
    (h : BitString n → BitString d → BitString m)
    (hzero : ∀ r : BitString d, h 0 r = 0) :
    ¬ IsPairwiseIndependentHash (fun r x ↦ h x r) := by
  intro hpw
  let ones : BitString m := fun _ ↦ true
  have honesNe : (0 : BitString m) ≠ ones := by
    intro heq
    have := congrFun heq ⟨0, hm⟩
    simp [ones] at this
  have hdens := hpw.dens_filter_apply_eq 0 ones
  have hemp : (Finset.univ.filter fun r : BitString d ↦ h 0 r = ones) = ∅ := by
    ext r
    simp [hzero r, honesNe]
  rw [hemp, Finset.dens_empty] at hdens
  have hne : ((Fintype.card (BitString m) : NNRat))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact hne hdens.symm

end CslibFrontier.Probability.Extractor
