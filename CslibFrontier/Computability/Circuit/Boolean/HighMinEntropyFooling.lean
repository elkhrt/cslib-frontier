module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Braverman.Approximation
public import CslibFrontier.Probability.SmallBias.AlmostIndependent
public import CslibFrontier.Computability.Circuit.Boolean.MultiSwitching
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Probability.Fooling.OneSided
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Fooling constant-depth unbounded fan-in circuits with high-min-entropy distributions

This module proves fooling bounds for constant-depth unbounded fan-in Boolean circuits under
almost `k`-wise indistinguishable distributions with high min-entropy, with independence
`k = (log s)^O(d) * (r + q)` strictly linear in the entropy deficiency `r` and inverse-error
exponent `q`.

The proof combines:
1. Two-distribution Fourier smoothing from `δ`-close `k`-coordinate marginals to exact `k`-wise
   indistinguishability with pointwise probability overhead at most `2 * m^k * δ / 2^m`.
2. Multilinear error-tolerant majority polynomials `errTolMaj k₀` of degree `2 * k₀ - 1`.
3. Potential-function black-box boosting of low-degree circuit approximations.
4. Multi-switching Fourier tail bounds and one-sided squaring transfer from uniform to
   high-min-entropy distributions.

## Main definitions

* `Cslib.Circuits.Boolean.IsKWiseIndistinguishable`: exact agreement of Fourier biases up to
  degree `k`.
* `Cslib.Circuits.Boolean.elemSym`, `Cslib.Circuits.Boolean.errTolMaj`: elementary symmetric and
  error-tolerant majority polynomials.
* `Cslib.Circuits.Boolean.ac0FoolingK`: explicit independence threshold linear in `r + q`.

## Main results

* `Cslib.Circuits.Boolean.exists_kWiseIndistinguishable_dist_le_of_dist_map_restrict_le`:
  two-distribution Fourier smoothing with pointwise max-probability bound.
* `Cslib.Circuits.Boolean.ac0_fools_kWiseIndistinguishable_of_minEntropy`: fooling under exact
  `k`-wise indistinguishability and min-entropy at least `m - r`.
* `Cslib.Circuits.Boolean.ac0_fools_almostKWiseIndistinguishable_of_minEntropy`: fooling under
  `δ`-almost `k`-wise indistinguishability and min-entropy at least `m - r`.
* `Cslib.Circuits.Boolean.ac0_fools_almostKWiseIndependent`: fooling under `δ`-almost `k`-wise
  independence.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Probability.PMF Finset
open scoped BigOperators

/-! ### Exact `k`-wise indistinguishability and two-distribution Fourier smoothing -/

section Smoothing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two distributions on `ι → Bool` are *`k`-wise indistinguishable* if all their Fourier biases on
coordinate sets of size at most `k` agree. -/
@[expose] def IsKWiseIndistinguishable (k : ℕ) (D₁ D₂ : PMF (ι → Bool)) : Prop :=
  ∀ S : Finset ι, #S ≤ k → bias D₁ S = bias D₂ S

/-- Exact `k`-wise indistinguishable distributions assign equal expectations to every function of
degree at most `k`. -/
theorem IsKWiseIndistinguishable.sum_mul_eq_of_mem_lowDegree {k : ℕ} {D₁ D₂ : PMF (ι → Bool)}
    (hD : IsKWiseIndistinguishable k D₁ D₂) {P : (ι → Bool) → ℝ} (hP : P ∈ lowDegree ℝ ι k) :
    ∑ x, (D₁ x).toReal * P x = ∑ x, (D₂ x).toReal * P x := by
  rw [sum_mul_eq_sum_fourierCoeff_mul_bias, sum_mul_eq_sum_fourierCoeff_mul_bias]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : #S ≤ k
  · rw [hD S hS]
  · rw [fourierCoeff_eq_zero_of_mem_lowDegree hP (not_le.1 hS), zero_mul, zero_mul]

/-- If every `k`-subset marginal of `D₁` and `D₂` is within statistical distance `δ`, then their
Fourier biases on every nonempty set of size at most `k` differ by at most `2 * δ`. -/
theorem abs_bias_sub_bias_le_of_dist_map_restrict_le {D₁ D₂ : PMF (ι → Bool)} {k : ℕ} {δ : ℝ}
    (hD : ∀ T : Finset ι, #T ≤ k → dist (D₁.map T.restrict) (D₂.map T.restrict) ≤ δ)
    {S : Finset ι} (hSk : #S ≤ k) : |bias D₁ S - bias D₂ S| ≤ 2 * δ := by
  have hmap : S = (univ : Finset S).map (Function.Embedding.subtype (· ∈ S)) := by
    ext i; simp
  have hb1 := bias_map_restrict D₁ S (univ : Finset S)
  have hb2 := bias_map_restrict D₂ S (univ : Finset S)
  rw [← hmap] at hb1 hb2
  have hscore (u : S → Bool) : |chi ℝ (univ : Finset S) u| ≤ 1 := by rw [abs_chi]
  have hdiff := abs_sum_mul_sub_le (D₁.map S.restrict) (D₂.map S.restrict)
    (fun u => chi ℝ (univ : Finset S) u) hscore
  change |bias (D₁.map S.restrict) univ - bias (D₂.map S.restrict) univ| ≤ _ at hdiff
  rw [mul_one, hb1, hb2] at hdiff
  exact hdiff.trans (mul_le_mul_of_nonneg_left (hD S hSk) (by norm_num))

/-- **Two-distribution Fourier smoothing with min-entropy preservation**: if `D₁, D₂` have
`δ`-close `k`-marginals, there exist exact `k`-wise indistinguishable distributions `D₁', D₂'`
within statistical distance `(card ι) ^ k * δ` of `D₁, D₂` respectively, such that
`(D₁' x).toReal ≤ (D₁ x).toReal + 2 * (card ι) ^ k * δ / 2 ^ (card ι)` for every `x`. -/
theorem exists_kWiseIndistinguishable_dist_le_of_dist_map_restrict_le {D₁ D₂ : PMF (ι → Bool)}
    {k : ℕ} {δ : ℝ}
    (hD : ∀ T : Finset ι, #T ≤ k → dist (D₁.map T.restrict) (D₂.map T.restrict) ≤ δ) :
    ∃ D₁' D₂' : PMF (ι → Bool),
      IsKWiseIndistinguishable k D₁' D₂' ∧
      dist D₁ D₁' ≤ (Fintype.card ι : ℝ) ^ k * δ ∧
      dist D₂ D₂' ≤ (Fintype.card ι : ℝ) ^ k * δ ∧
      ∀ x : ι → Bool,
        (D₁' x).toReal ≤ (D₁ x).toReal +
          2 * (Fintype.card ι : ℝ) ^ k * δ / (2 : ℝ) ^ Fintype.card ι := by
  classical
  have hδ : 0 ≤ δ := dist_nonneg.trans (hD ∅ (Nat.zero_le k))
  let lowSets : Finset (Finset ι) := univ.filter fun S => S.Nonempty ∧ #S ≤ k
  let dS : Finset ι → ℝ := fun S => bias D₁ S - bias D₂ S
  let B : ℝ := ∑ S ∈ lowSets, |dS S|
  let N : ℝ := (2 : ℝ) ^ Fintype.card ι
  let Δ : (ι → Bool) → ℝ := fun x => ∑ S ∈ lowSets, dS S * chi ℝ S x
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hN : 0 < N := by positivity
  have h1B : 0 < 1 + B / 2 := by linarith
  have hΔ_abs (x : ι → Bool) : |Δ x| ≤ B := abs_sum_mul_chi_le lowSets dS x
  have hB_sub (x : ι → Bool) : 0 ≤ B - Δ x := sub_nonneg.mpr ((le_abs_self _).trans (hΔ_abs x))
  have hB_add (x : ι → Bool) : 0 ≤ B + Δ x := by linarith [(abs_le.1 (hΔ_abs x)).1]
  have hB_le : B ≤ 2 * (Fintype.card ι : ℝ) ^ k * δ := by
    calc
      B ≤ ∑ _S ∈ lowSets, (2 * δ) :=
        sum_le_sum fun S hS => abs_bias_sub_bias_le_of_dist_map_restrict_le hD (mem_filter.1 hS).2.2
      _ = (#lowSets : ℝ) * (2 * δ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) ^ k * (2 * δ) := by
        gcongr
        exact_mod_cast card_filter_nonempty_card_le_pow (ι := ι) k
      _ = 2 * (Fintype.card ι : ℝ) ^ k * δ := by ring
  let w₁ : (ι → Bool) → ℝ := fun x => ((D₁ x).toReal + (B - Δ x) / (2 * N)) / (1 + B / 2)
  let w₂ : (ι → Bool) → ℝ := fun x => ((D₂ x).toReal + (B + Δ x) / (2 * N)) / (1 + B / 2)
  have hw₁_nn (x : ι → Bool) : 0 ≤ w₁ x :=
    div_nonneg (add_nonneg ENNReal.toReal_nonneg (div_nonneg (hB_sub x) (by positivity))) h1B.le
  have hw₂_nn (x : ι → Bool) : 0 ≤ w₂ x :=
    div_nonneg (add_nonneg ENNReal.toReal_nonneg (div_nonneg (hB_add x) (by positivity))) h1B.le
  have hsum_Δ : ∑ x, Δ x = 0 := by
    simp only [Δ]
    rw [sum_comm]
    refine sum_eq_zero fun S hS => ?_
    rw [← mul_sum, sum_chi, ite_eq_right (mem_filter.mp hS).2.1.ne_empty, mul_zero]
  have hcard_cube : (Fintype.card (ι → Bool) : ℝ) = N := by
    simp [Fintype.card_bool, N]
  have hsum_corr₁ : ∑ x, (B - Δ x) / (2 * N) = B / 2 := by
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard_cube, hsum_Δ,
      sub_zero]
    field_simp [hN.ne']
  have hsum_corr₂ : ∑ x, (B + Δ x) / (2 * N) = B / 2 := by
    rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard_cube, hsum_Δ,
      add_zero]
    field_simp [hN.ne']
  have hsum_w₁ : ∑ x, w₁ x = 1 := by
    simp only [w₁, ← sum_div, sum_add_distrib, sum_toReal, hsum_corr₁]
    field_simp [h1B.ne']
  have hsum_w₂ : ∑ x, w₂ x = 1 := by
    simp only [w₂, ← sum_div, sum_add_distrib, sum_toReal, hsum_corr₂]
    field_simp [h1B.ne']
  have hsum_enn₁ : ∑ x, ENNReal.ofReal (w₁ x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw₁_nn x), hsum_w₁, ENNReal.ofReal_one]
  have hsum_enn₂ : ∑ x, ENNReal.ofReal (w₂ x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw₂_nn x), hsum_w₂, ENNReal.ofReal_one]
  let D₁' : PMF (ι → Bool) := PMF.ofFintype (fun x => ENNReal.ofReal (w₁ x)) hsum_enn₁
  let D₂' : PMF (ι → Bool) := PMF.ofFintype (fun x => ENNReal.ofReal (w₂ x)) hsum_enn₂
  have hD₁'_toReal (x : ι → Bool) : (D₁' x).toReal = w₁ x := ENNReal.toReal_ofReal (hw₁_nn x)
  have hD₂'_toReal (x : ι → Bool) : (D₂' x).toReal = w₂ x := ENNReal.toReal_ofReal (hw₂_nn x)
  refine ⟨D₁', D₂', ?_, ?_, ?_, ?_⟩
  · -- Exact `k`-wise indistinguishability
    intro U hUk
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    have hU_mem : U ∈ lowSets := mem_filter.2 ⟨mem_univ U, hUne, hUk⟩
    have hsum_Δ_U : ∑ x, Δ x * chi ℝ U x = dS U * N := by
      simp only [Δ, sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, chi_mul_chi, sum_chi, ← bot_eq_empty, symmDiff_eq_bot, mul_ite,
        mul_zero, sum_ite_eq', ite_eq_left hU_mem, N]
    have hb1 : bias D₁' U = (bias D₁ U - dS U / 2) / (1 + B / 2) := by
      have hexp (x : ι → Bool) : (D₁' x).toReal * chi ℝ U x =
          ((D₁ x).toReal * chi ℝ U x + (B * chi ℝ U x - Δ x * chi ℝ U x) / (2 * N)) /
            (1 + B / 2) := by
        rw [hD₁'_toReal]; ring
      rw [bias, sum_congr rfl fun x _ => hexp x, ← sum_div, sum_add_distrib, ← sum_div,
        sum_sub_distrib, ← mul_sum, sum_chi, ite_eq_right hUne.ne_empty, hsum_Δ_U, ← bias]
      field_simp [hN.ne', h1B.ne']
      ring
    have hb2 : bias D₂' U = (bias D₂ U + dS U / 2) / (1 + B / 2) := by
      have hexp (x : ι → Bool) : (D₂' x).toReal * chi ℝ U x =
          ((D₂ x).toReal * chi ℝ U x + (B * chi ℝ U x + Δ x * chi ℝ U x) / (2 * N)) /
            (1 + B / 2) := by
        rw [hD₂'_toReal]; ring
      rw [bias, sum_congr rfl fun x _ => hexp x, ← sum_div, sum_add_distrib, ← sum_div,
        sum_add_distrib, ← mul_sum, sum_chi, ite_eq_right hUne.ne_empty, hsum_Δ_U, ← bias]
      field_simp [hN.ne', h1B.ne']
      ring
    rw [hb1, hb2]
    dsimp only [dS]
    ring
  · -- `dist D₁ D₁' ≤ (card ι)^k * δ`
    have hterm (x : ι → Bool) :
        |(D₁ x).toReal - (D₁' x).toReal| ≤
          ((B - Δ x) / (2 * N) + (B / 2) * (D₁ x).toReal) / (1 + B / 2) := by
      have h1 : 0 ≤ (B / 2) * (D₁ x).toReal := mul_nonneg (by linarith) ENNReal.toReal_nonneg
      have h2 : 0 ≤ (B - Δ x) / (2 * N) := div_nonneg (hB_sub x) (by positivity)
      rw [hD₁'_toReal,
        show (D₁ x).toReal - w₁ x = ((B / 2) * (D₁ x).toReal - (B - Δ x) / (2 * N)) / (1 + B / 2) by
          simp only [w₁]; field_simp [h1B.ne']; ring,
        abs_div, abs_of_pos h1B]
      exact div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) h1B.le
    rw [dist_eq]
    calc
      (∑ x, |(D₁ x).toReal - (D₁' x).toReal|) / 2
          ≤ (∑ x, ((B - Δ x) / (2 * N) + (B / 2) * (D₁ x).toReal) / (1 + B / 2)) / 2 := by
        gcongr with x; exact hterm x
      _ = (B / 2) / (1 + B / 2) := by
        rw [← sum_div, sum_add_distrib, hsum_corr₁, ← mul_sum, sum_toReal, mul_one]; ring
      _ ≤ B / 2 := div_le_self (by linarith) (by linarith)
      _ ≤ (Fintype.card ι : ℝ) ^ k * δ := by linarith
  · -- `dist D₂ D₂' ≤ (card ι)^k * δ`
    have hterm (x : ι → Bool) :
        |(D₂ x).toReal - (D₂' x).toReal| ≤
          ((B + Δ x) / (2 * N) + (B / 2) * (D₂ x).toReal) / (1 + B / 2) := by
      have h1 : 0 ≤ (B / 2) * (D₂ x).toReal := mul_nonneg (by linarith) ENNReal.toReal_nonneg
      have h2 : 0 ≤ (B + Δ x) / (2 * N) := div_nonneg (hB_add x) (by positivity)
      rw [hD₂'_toReal,
        show (D₂ x).toReal - w₂ x = ((B / 2) * (D₂ x).toReal - (B + Δ x) / (2 * N)) / (1 + B / 2) by
          simp only [w₂]; field_simp [h1B.ne']; ring,
        abs_div, abs_of_pos h1B]
      exact div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) h1B.le
    rw [dist_eq]
    calc
      (∑ x, |(D₂ x).toReal - (D₂' x).toReal|) / 2
          ≤ (∑ x, ((B + Δ x) / (2 * N) + (B / 2) * (D₂ x).toReal) / (1 + B / 2)) / 2 := by
        gcongr with x; exact hterm x
      _ = (B / 2) / (1 + B / 2) := by
        rw [← sum_div, sum_add_distrib, hsum_corr₂, ← mul_sum, sum_toReal, mul_one]; ring
      _ ≤ B / 2 := div_le_self (by linarith) (by linarith)
      _ ≤ (Fintype.card ι : ℝ) ^ k * δ := by linarith
  · -- Pointwise max-probability bound on `D₁'`
    intro x
    rw [hD₁'_toReal]
    have hnum_nn : 0 ≤ (D₁ x).toReal + (B - Δ x) / (2 * N) :=
      add_nonneg ENNReal.toReal_nonneg (div_nonneg (hB_sub x) (by positivity))
    have hB2 : B - Δ x ≤ 2 * B := by linarith [(abs_le.1 (hΔ_abs x)).1]
    calc
      ((D₁ x).toReal + (B - Δ x) / (2 * N)) / (1 + B / 2)
          ≤ (D₁ x).toReal + (B - Δ x) / (2 * N) := div_le_self hnum_nn (by linarith)
      _ ≤ (D₁ x).toReal + (2 * B) / (2 * N) := by gcongr
      _ = (D₁ x).toReal + B / N := by field_simp [hN.ne']
      _ ≤ (D₁ x).toReal + 2 * (Fintype.card ι : ℝ) ^ k * δ / N := by gcongr

end Smoothing

/-! ### Circuit support-size bound -/

section CircuitSupport

variable {m : ℕ}

/-- A function on `BitString m` that depends only on coordinates in `supp` has degree at most
`#supp`. -/
private theorem mem_lowDegree_of_depends_on {supp : Finset (Fin m)} {F : BitString m → ℝ}
    (hdep : ∀ x y : BitString m, (∀ i ∈ supp, x i = y i) → F x = F y) :
    F ∈ lowDegree ℝ (Fin m) #supp := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro U hU
  have hnot_sub : ¬ U ⊆ supp := fun hsub => absurd (card_le_card hsub) (not_le.2 hU)
  obtain ⟨i, hiU, hiS⟩ := not_subset.1 hnot_sub
  let flip : BitString m ≃ BitString m :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by
        funext j
        rcases eq_or_ne j i with rfl | hne
        · simp
        · simp [hne]
      right_inv := fun x => by
        funext j
        rcases eq_or_ne j i with rfl | hne
        · simp
        · simp [hne] }
  have hF_flip (x : BitString m) : F (flip x) = F x := hdep _ _ fun j hj => by
    have hne : j ≠ i := fun h => hiS (h ▸ hj)
    simp [flip, hne]
  have hchi_flip (x : BitString m) : chi ℝ U (flip x) = -chi ℝ U x := by
    simp only [chi_eq_prod_signVal]
    rw [← mul_prod_erase _ _ hiU, ← mul_prod_erase _ _ hiU]
    have hrest : ∏ j ∈ U.erase i, signVal (flip x j) = ∏ j ∈ U.erase i, signVal (x j) :=
      prod_congr rfl fun j hj => by simp [flip, (mem_erase.1 hj).1]
    rw [hrest]
    have hsign : signVal (flip x i) = -signVal (x i) := by
      change signVal (Function.update x i (!x i) i) = -signVal (x i)
      rw [Function.update_self]; cases x i <;> norm_num
    rw [hsign, neg_mul]
  have heq : fourierCoeff F U = -fourierCoeff F U := by
    calc
      fourierCoeff F U = (∑ x, F x * chi ℝ U x) / Fintype.card (BitString m) :=
        Fintype.expect_eq_sum_div_card _
      _ = (∑ x, F (flip x) * chi ℝ U (flip x)) / Fintype.card (BitString m) := by
        congr 1; exact (flip.sum_comp (fun x => F x * chi ℝ U x)).symm
      _ = -((∑ x, F x * chi ℝ U x) / Fintype.card (BitString m)) := by
        simp_rw [hF_flip, hchi_flip, mul_neg, sum_neg_distrib, neg_div]
      _ = -fourierCoeff F U := by rw [← Fintype.expect_eq_sum_div_card]; rfl
  linarith

/-- Any circuit of size `s` and fan-in at most `r` computes a function of degree at most
`s * r + 1`. -/
theorem bitVal_eval_mem_lowDegree_of_size_mul_fanIn (C : Circuit Unbounded.signature m 1)
    {r : ℕ} (hfan : C.FanInAtMost r) :
    (fun x => bitVal ℝ (C.eval Unbounded.interpretation x 0)) ∈
      lowDegree ℝ (Fin m) (C.size * r + 1) := by
  classical
  let wireInput : Wire m C.size → Finset (Fin m)
    | .input i => {i}
    | .gate _ => ∅
  let supp : Finset (Fin m) :=
    wireInput (C.outputs 0) ∪
      univ.biUnion fun k : Fin C.size =>
        univ.biUnion fun a : Fin (C.program.lines k).op.arity =>
          wireInput ((C.program.lines k).wires a)
  have hcard_wire (w : Wire m C.size) : #(wireInput w) ≤ 1 := by
    cases w <;> simp [wireInput]
  have hcard_supp : #supp ≤ C.size * r + 1 := by
    calc
      #supp ≤ #(wireInput (C.outputs 0)) +
          #(univ.biUnion fun k : Fin C.size =>
            univ.biUnion fun a : Fin (C.program.lines k).op.arity =>
              wireInput ((C.program.lines k).wires a)) := card_union_le _ _
      _ ≤ 1 + ∑ k : Fin C.size,
            #(univ.biUnion fun a : Fin (C.program.lines k).op.arity =>
              wireInput ((C.program.lines k).wires a)) :=
        Nat.add_le_add (hcard_wire _) card_biUnion_le
      _ ≤ 1 + ∑ k : Fin C.size, ∑ a : Fin (C.program.lines k).op.arity,
            #(wireInput ((C.program.lines k).wires a)) :=
        Nat.add_le_add_left (sum_le_sum fun _ _ => card_biUnion_le) 1
      _ ≤ 1 + ∑ k : Fin C.size, ∑ _a : Fin (C.program.lines k).op.arity, 1 :=
        Nat.add_le_add_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hcard_wire _) 1
      _ ≤ 1 + ∑ _k : Fin C.size, r := by
        refine Nat.add_le_add_left (sum_le_sum fun k _ => ?_) 1
        simpa using Program.fanInAtMost_iff.1 hfan k
      _ = C.size * r + 1 := by simp [Nat.add_comm]
  have hdep : ∀ x y : BitString m, (∀ i ∈ supp, x i = y i) →
      bitVal ℝ (C.eval Unbounded.interpretation x 0) =
        bitVal ℝ (C.eval Unbounded.interpretation y 0) := by
    intro x y hxy
    congr 1
    have hwire : ∀ w : Wire m C.size,
        (∀ i ∈ wireInput w, x i = y i) →
        C.program.trace Unbounded.interpretation x w =
          C.program.trace Unbounded.interpretation y w := by
      intro w
      refine C.program.wire_induction (P := fun w => (∀ i ∈ wireInput w, x i = y i) →
        C.program.trace Unbounded.interpretation x w =
          C.program.trace Unbounded.interpretation y w) (fun i hi => ?_) (fun k ih _ => ?_) w
      · exact hi i (mem_singleton_self i)
      · simp only [Program.trace_gate]
        congr 1
        funext a
        refine ih a fun i hi => hxy i (mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _,
          mem_biUnion.2 ⟨a, mem_univ _, hi⟩⟩))
    exact hwire (C.outputs 0) fun i hi => hxy i (mem_union_left _ hi)
  exact lowDegree_mono hcard_supp (mem_lowDegree_of_depends_on hdep)

end CircuitSupport

/-! ### Harsha–Srinivasan error-tolerant majority polynomial -/

section ErrTolMaj

/-- Elementary alternating binomial identity underlying Harsha–Srinivasan's error-tolerant
majority polynomial: `[X ^ r] ((1 + X) ^ (-(a + 1)) * (1 + X) ^ (a + 1)) = δ_{r, 0}`. -/
private theorem sum_neg_one_pow_choose_mul_choose :
    ∀ (a r : ℕ),
      ∑ j ∈ range (r + 1),
          (-1 : ℝ) ^ j * (Nat.choose (a + j) j : ℝ) * (Nat.choose (a + 1) (r - j) : ℝ) =
        if r = 0 then 1 else 0 := by
  intro a
  induction a with
  | zero =>
    intro r
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add, Nat.choose_self, Nat.cast_one,
        mul_one]
      have hsub : ∀ j ∈ range (r + 2),
          (-1 : ℝ) ^ j * (Nat.choose 1 (r + 1 - j) : ℝ) =
            (if j = r then (-1 : ℝ) ^ r else 0) + (if j =
              r + 1 then (-1 : ℝ) ^ (r + 1) else 0) := by
        intro j hj
        have hjl : j < r + 2 := mem_range.1 hj
        by_cases h1 : j = r
        · subst h1; simp
        · by_cases h2 : j = r + 1
          · subst h2; simp
          · have hgt : 1 < r + 1 - j := by omega
            simp [h1, h2, Nat.choose_eq_zero_of_lt hgt]
      rw [sum_congr rfl hsub, sum_add_distrib]
      have hr1 : r ∈ range (r + 2) := mem_range.2 (by omega)
      have hr2 : r + 1 ∈ range (r + 2) := mem_range.2 (by omega)
      rw [sum_ite_eq' _ r, sum_ite_eq' _ (r + 1), ite_eq_left hr1, ite_eq_left hr2, pow_succ]
      ring
  | succ a ih =>
    intro r
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      -- Split `C(a + 2, r + 1 - j) = C(a + 1, r + 1 - j) + C(a + 1, r - j)` (for `j ≤ r`)
      have hsplit1 : ∀ j ∈ range (r + 2),
          (-1 : ℝ) ^ j * (Nat.choose (a + 1 + j) j : ℝ) * (Nat.choose (a + 2) (r + 1 - j) : ℝ) =
            (-1 : ℝ) ^ j * (Nat.choose (a + 1 + j) j : ℝ) * (Nat.choose (a + 1) (r + 1 - j) : ℝ) +
            if j ≤ r then
              (-1 : ℝ) ^ j * (Nat.choose (a + 1 + j) j : ℝ) * (Nat.choose (a + 1) (r - j) : ℝ)
            else 0 := by
        intro j hj
        have hjl : j < r + 2 := mem_range.1 hj
        by_cases hjr : j ≤ r
        · have hsub : r + 1 - j = (r - j) + 1 := by omega
          rw [ite_eq_left hjr, hsub, Nat.choose_succ_succ (a + 1) (r - j)]
          push_cast; ring
        · have hjeq : j = r + 1 := by omega
          subst hjeq
          simp
      rw [sum_congr rfl hsplit1, sum_add_distrib]
      have hpart2 : ∑ j ∈ range (r + 2),
            (if j ≤ r then
              (-1 : ℝ) ^ j * (Nat.choose (a + 1 + j) j : ℝ) * (Nat.choose (a + 1) (r - j) : ℝ)
            else 0) =
          ∑ j ∈ range (r + 1),
            (-1 : ℝ) ^ j * (Nat.choose (a + 1 + j) j : ℝ) * (Nat.choose (a + 1) (r - j) : ℝ) := by
        rw [sum_range_succ, ite_eq_right (by omega : ¬ r + 1 ≤ r), add_zero]
        refine sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hj))
      -- Split `C(a + 1 + j, j) = C(a + j, j) + C(a + j, j - 1)` (for `1 ≤ j`) in the first sum!
      have hsplit2 : ∀ j ∈ range (r + 2),
          (-1 : ℝ) ^ j * (Nat.choose (a + 1 + j) j : ℝ) * (Nat.choose (a + 1) (r + 1 - j) : ℝ) =
            (-1 : ℝ) ^ j * (Nat.choose (a + j) j : ℝ) * (Nat.choose (a + 1) (r + 1 - j) : ℝ) +
            if 1 ≤ j then
              (-1 : ℝ) ^ j * (Nat.choose (a + j) (j - 1) : ℝ) * (Nat.choose (a + 1) (r + 1 - j) : ℝ)
            else 0 := by
        intro j _
        rcases j with _ | j
        · simp
        · rw [ite_eq_left (by omega : 1 ≤ j + 1), Nat.add_sub_cancel,
            show a + 1 + (j + 1) = (a + (j + 1)) + 1 by omega,
            Nat.choose_succ_succ (a + (j + 1)) j]
          push_cast; ring
      rw [sum_congr rfl hsplit2, sum_add_distrib, hpart2]
      have hih := ih (r + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hih
      rw [hih, zero_add]
      -- Reindex `j = i + 1` in the `1 ≤ j` sum to cancel `hpart2` term-by-term!
      rw [sum_range_succ', ite_eq_right (by omega : ¬ 1 ≤ 0), add_zero]
      rw [← sum_add_distrib]
      refine sum_eq_zero fun i _ => ?_
      rw [ite_eq_left (by omega : 1 ≤ i + 1), Nat.add_sub_cancel,
        show r + 1 - (i + 1) = r - i by omega,
        show a + (i + 1) = a + 1 + i by omega,
        show Nat.choose (a + 1 + i) i = Nat.choose (a + 1 + i) i from rfl, pow_succ]
      ring

/-- Elementary symmetric polynomial of degree `j` in `m₀` real variables. -/
@[expose] def elemSym {m₀ : ℕ} (j : ℕ) (y : Fin m₀ → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin m₀)).powersetCard j, ∏ i ∈ S, y i

/-- **Harsha–Srinivasan error-tolerant majority polynomial** on `2 * k₀ - 1` real inputs. -/
@[expose] def errTolMaj (k₀ : ℕ) (y : Fin (2 * k₀ - 1) → ℝ) : ℝ :=
  ∑ j ∈ range k₀, (-1 : ℝ) ^ j * (Nat.choose (k₀ - 1 + j) j : ℝ) * elemSym (k₀ + j) y

/-- `errTolMaj k₀ y = 0` whenever at least `k₀` coordinates of `y` are `0`. -/
theorem errTolMaj_eq_zero_of_card_zero {k₀ : ℕ} (hk : 1 ≤ k₀) {y : Fin (2 * k₀ - 1) → ℝ}
    (hz : k₀ ≤ #{i : Fin (2 * k₀ - 1) | y i = 0}) : errTolMaj k₀ y = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have hsym : elemSym (k₀ + j) y = 0 := by
    refine sum_eq_zero fun S hS => ?_
    have hSc : #S = k₀ + j := (mem_powersetCard.1 hS).2
    have hne : (S ∩ univ.filter fun i => y i = 0).Nonempty := by
      have hu := card_union_add_card_inter S (univ.filter fun i => y i = 0)
      have hle : #(S ∪ univ.filter fun i => y i = 0) ≤ 2 * k₀ - 1 :=
        (card_le_univ _).trans (by simp)
      exact card_pos.1 (by omega)
    obtain ⟨i, hi⟩ := hne
    exact prod_eq_zero (mem_inter.1 hi).1 (mem_filter.1 (mem_inter.1 hi).2).2
  rw [hsym, mul_zero]

/-- `errTolMaj k₀ y = 1` whenever at least `k₀` coordinates of `y` are `1`, regardless of the
remaining `k₀ - 1` real coordinates. -/
theorem errTolMaj_eq_one_of_card_one {k₀ : ℕ} (hk : 1 ≤ k₀) {y : Fin (2 * k₀ - 1) → ℝ}
    (ho : k₀ ≤ #{i : Fin (2 * k₀ - 1) | y i = 1}) : errTolMaj k₀ y = 1 := by
  classical
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq ho
  have hA1 : ∀ i ∈ A, y i = 1 := fun i hi => (mem_filter.1 (hAsub hi)).2
  let B : Finset (Fin (2 * k₀ - 1)) := Aᶜ
  have hBcard : #B = k₀ - 1 := by
    have h1 := card_compl A
    simp only [Fintype.card_fin] at h1
    dsimp only [B]
    omega
  have hdisj : Disjoint A B := disjoint_compl_right
  -- Express `elemSym (k₀ + j) y` by splitting `S = S_A ∪ T` with `S_A ⊆ A`, `T ⊆ B`.
  have helem : ∀ j < k₀, elemSym (k₀ + j) y =
      ∑ T ∈ B.powerset,
        (if j ≤ #T then (Nat.choose k₀ (#T - j) : ℝ) else 0) * ∏ i ∈ T, y i := by
    intro j hj
    dsimp only [elemSym]
    rw [← sum_fiberwise_of_maps_to (g := fun S => S ∩ B) (t := B.powerset)
      (fun S _ => mem_powerset.2 inter_subset_right)]
    refine sum_congr rfl fun T hT => ?_
    have hTB : T ⊆ B := mem_powerset.1 hT
    have hTle : #T ≤ k₀ - 1 := (card_le_card hTB).trans hBcard.le
    by_cases hjT : j ≤ #T
    · rw [ite_eq_left hjT]
      have hcard_need : k₀ + j - #T ≤ k₀ := by omega
      have hbij : ∑ S ∈ ((univ : Finset (Fin (2 * k₀ - 1))).powersetCard (k₀ + j)).filter
              (fun S => S ∩ B = T), ∏ i ∈ S, y i =
            ∑ U ∈ A.powersetCard (k₀ + j - #T), ∏ i ∈ T, y i := by
        refine sum_bij (fun S _ => S ∩ A) (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ h => ?_)
          (fun U hU => ?_) (fun S hS => ?_)
        · obtain ⟨hS1, hST⟩ := mem_filter.1 hS
          have hSc := (mem_powersetCard.1 hS1).2
          have hpart : S ∩ A ∪ S ∩ B = S := by
            ext i; simp only [mem_union, mem_inter, B, mem_compl]; tauto
          have hdj : Disjoint (S ∩ A) (S ∩ B) := hdisj.mono inter_subset_right inter_subset_right
          have hadd := card_union_of_disjoint hdj
          rw [hpart, hST] at hadd
          exact mem_powersetCard.2 ⟨inter_subset_right, by omega⟩
        · have hST₁ := (mem_filter.1 hS₁).2
          have hST₂ := (mem_filter.1 hS₂).2
          ext i
          by_cases hiA : i ∈ A
          · have h1 := Finset.ext_iff.1 h i
            simp only [mem_inter, hiA, and_true] at h1
            exact h1
          · have hiB : i ∈ B := mem_compl.2 hiA
            have h1 := Finset.ext_iff.1 (hST₁.trans hST₂.symm) i
            simp only [mem_inter, hiB, and_true] at h1
            exact h1
        · obtain ⟨hUA, hUc⟩ := mem_powersetCard.1 hU
          have hdjUT : Disjoint U T := hdisj.mono hUA hTB
          refine ⟨U ∪ T, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [card_union_of_disjoint hdjUT]; omega
          · ext i; simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hiU | hiT, hiB⟩
              · exact absurd hiB (disjoint_left.1 hdisj (hUA hiU))
              · exact hiT
            · intro hiT; exact ⟨Or.inr hiT, hTB hiT⟩
          · ext i; simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hiU | hiT, hiA⟩
              · exact hiU
              · exact absurd hiA (disjoint_right.1 hdisj (hTB hiT))
            · intro hiU; exact ⟨Or.inl hiU, hUA hiU⟩
        · have hST := (mem_filter.1 hS).2
          have hpart : S ∩ A ∪ T = S := by
            rw [← hST]; ext i; simp only [mem_union, mem_inter, B, mem_compl]; tauto
          have hdj : Disjoint (S ∩ A) T := hdisj.mono inter_subset_right hTB
          rw [← hpart, prod_union hdj,
            prod_eq_one (fun i hi => hA1 i (mem_inter.1 hi).2), one_mul]
      rw [hbij, sum_const, card_powersetCard, hAcard, nsmul_eq_mul,
        ← Nat.choose_symm hcard_need, show k₀ - (k₀ + j - #T) = #T - j by omega]
    · rw [ite_eq_right hjT, zero_mul]
      refine sum_eq_zero fun S hS => ?_
      obtain ⟨hS1, hST⟩ := mem_filter.1 hS
      have hSc := (mem_powersetCard.1 hS1).2
      have hpart : S ∩ A ∪ S ∩ B = S := by
        ext i; simp only [mem_union, mem_inter, B, mem_compl]; tauto
      have hdj : Disjoint (S ∩ A) (S ∩ B) := hdisj.mono inter_subset_right inter_subset_right
      have hadd := card_union_of_disjoint hdj
      rw [hpart, hST] at hadd
      have hleA : #(S ∩ A) ≤ k₀ := (card_le_card inter_subset_right).trans hAcard.le
      omega
  dsimp only [errTolMaj]
  rw [sum_congr rfl fun j hj => by rw [helem j (mem_range.1 hj)]]
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_eq_single ∅]
  · simp only [card_empty, prod_empty, mul_one]
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [hj0]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro T hT hT0
    have hTpos : 0 < #T := card_pos.2 (nonempty_iff_ne_empty.2 hT0)
    have hTle : #T ≤ k₀ - 1 := (card_le_card (mem_powerset.1 hT)).trans hBcard.le
    have hpull : ∑ j ∈ range k₀,
          (-1 : ℝ) ^ j * (Nat.choose (k₀ - 1 + j) j : ℝ) *
            ((if j ≤ #T then (Nat.choose k₀ (#T - j) : ℝ) else 0) * ∏ i ∈ T, y i) =
        (∑ j ∈ range (#T + 1),
          (-1 : ℝ) ^ j * (Nat.choose (k₀ - 1 + j) j : ℝ) * (Nat.choose k₀ (#T - j) : ℝ)) *
          ∏ i ∈ T, y i := by
      rw [sum_mul]
      have hsub : range (#T + 1) ⊆ range k₀ := Finset.range_mono (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hj))]; ring
      · intro j _ hj
        rw [mem_range] at hj
        rw [ite_eq_right (by omega), zero_mul, mul_zero]
    rw [hpull]
    have hzero := sum_neg_one_pow_choose_mul_choose (k₀ - 1) #T
    rw [Nat.sub_add_cancel hk, ite_eq_right (by omega : #T ≠ 0)] at hzero
    rw [hzero, zero_mul]
  · intro h; exact absurd (empty_mem_powerset B) h

/-- Degree bound for composing `errTolMaj k₀` with functions of degree at most `D₀`. -/
theorem errTolMaj_mem_lowDegree {m k₀ D₀ : ℕ} (hk : 1 ≤ k₀)
    {f : Fin (2 * k₀ - 1) → BitString m → ℝ} (hf : ∀ i, f i ∈ lowDegree ℝ (Fin m) D₀) :
    (fun x => errTolMaj k₀ fun i => f i x) ∈ lowDegree ℝ (Fin m) ((2 * k₀ - 1) * D₀) := by
  have heq : (fun x => errTolMaj k₀ fun i => f i x) =
      ∑ j ∈ range k₀, ((-1 : ℝ) ^ j * (Nat.choose (k₀ - 1 + j) j : ℝ)) •
        ∑ S ∈ (univ : Finset (Fin (2 * k₀ - 1))).powersetCard (k₀ + j), ∏ i ∈ S, f i := by
    funext x
    simp [errTolMaj, elemSym, Finset.sum_apply, Finset.prod_apply]
  rw [heq]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS => ?_)
  have hSc : #S = k₀ + j := (mem_powersetCard.1 hS).2
  have hSle : #S ≤ 2 * k₀ - 1 := by have := mem_range.1 hj; omega
  exact lowDegree_mono (Nat.mul_le_mul_right D₀ hSle)
    (prod_mem_lowDegree S (a := D₀) fun i _ => hf i)

/-- Sup-norm bound for `errTolMaj k₀` on inputs bounded by `2 ^ E₀`. -/
theorem abs_errTolMaj_le {k₀ E₀ : ℕ} (hk : 1 ≤ k₀) {y : Fin (2 * k₀ - 1) → ℝ}
    (hy : ∀ i, |y i| ≤ (2 : ℝ) ^ E₀) :
    |errTolMaj k₀ y| ≤ (2 : ℝ) ^ (k₀ * (5 + 2 * E₀)) := by
  let m₀ := 2 * k₀ - 1
  have hm₀ : m₀ ≤ 2 * k₀ := by omega
  have helem (j : ℕ) (hj : j < k₀) : |elemSym (k₀ + j) y| ≤ (2 : ℝ) ^ m₀ * ((2 : ℝ) ^ E₀) ^ m₀ := by
    calc
      |elemSym (k₀ + j) y| ≤ ∑ S ∈ (univ : Finset (Fin m₀)).powersetCard (k₀ + j),
            |∏ i ∈ S, y i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (univ : Finset (Fin m₀)).powersetCard (k₀ + j), ((2 : ℝ) ^ E₀) ^ (k₀ + j) := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_prod, ← (mem_powersetCard.1 hS).2]
        calc
          ∏ i ∈ S, |y i| ≤ ∏ _i ∈ S, (2 : ℝ) ^ E₀ := by gcongr with i _; exact hy i
          _ = ((2 : ℝ) ^ E₀) ^ #S := by rw [prod_const]
      _ = (Nat.choose m₀ (k₀ + j) : ℝ) * ((2 : ℝ) ^ E₀) ^ (k₀ + j) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ m₀ * ((2 : ℝ) ^ E₀) ^ m₀ := by
        refine mul_le_mul ?_ (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega))
          (by positivity) (by positivity)
        exact_mod_cast Nat.choose_le_two_pow m₀ (k₀ + j)
  calc
    |errTolMaj k₀ y| ≤ ∑ j ∈ range k₀,
          |(-1 : ℝ) ^ j * (Nat.choose (k₀ - 1 + j) j : ℝ) * elemSym (k₀ + j) y| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range k₀, (2 : ℝ) ^ m₀ * ((2 : ℝ) ^ m₀ * ((2 : ℝ) ^ E₀) ^ m₀) := by
      refine sum_le_sum fun j hj => ?_
      have hjl := mem_range.1 hj
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul ?_ (helem j hjl) (abs_nonneg _) (by positivity)
      have hch : Nat.choose (k₀ - 1 + j) j ≤ 2 ^ m₀ :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hch
    _ = (k₀ : ℝ) * ((2 : ℝ) ^ m₀ * ((2 : ℝ) ^ m₀ * ((2 : ℝ) ^ E₀) ^ m₀)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ (2 * k₀) * ((2 : ℝ) ^ (2 * k₀) * ((2 : ℝ) ^ E₀) ^ (2 * k₀))) := by
      have hk2 : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := k₀)).le
      have h2m : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ (2 * k₀) := pow_le_pow_right₀ one_le_two hm₀
      have hEm : ((2 : ℝ) ^ E₀) ^ m₀ ≤ ((2 : ℝ) ^ E₀) ^ (2 * k₀) :=
        pow_le_pow_right₀ (one_le_pow₀ one_le_two) hm₀
      gcongr
    _ = (2 : ℝ) ^ (k₀ * (5 + 2 * E₀)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; ring

end ErrTolMaj

/-! ### Potential-function boosting of Braverman's approximation -/

section Boosting

variable {m : ℕ}

/-- Potential-function iterative construction of `j` Braverman approximations `(f_i, W_i)` whose
exponential miss-count potential `∑_x ν(x) · 4 ^ #{i < j | W_i x = true}` is at most
`(19 / 16) ^ j`. -/
private theorem exists_potential_boost_seq (ν : PMF (BitString m)) {ℓ s₀ r_fan : ℕ}
    (hℓs : 2 ≤ ℓ * s₀) (hr : r_fan < 2 ^ ℓ) (C : Circuit Unbounded.signature m 1)
    (hC : C.FanInAtMost r_fan) (hsmall : (41 / 50 : ℝ) ^ s₀ * C.size ≤ 1 / 16) :
    ∀ j : ℕ,
      ∃ (f : Fin j → BitString m → ℝ) (W : Fin j → Circuit Unbounded.signature m 1),
        (∀ i, f i ∈ lowDegree ℝ (Fin m) ((ℓ * s₀) ^ C.depth)) ∧
        (∀ i x, |f i x| ≤ 2 ^ (2 * (ℓ + 1) * ((ℓ * s₀) ^ C.depth - 1))) ∧
        (∀ i, (W i).size ≤ C.size * ((ℓ * s₀ + 1) * (r_fan + 1) ^ 2 + 3) + 1 ∧
          (W i).depth ≤ C.depth + 6) ∧
        (∀ i x, (W i).eval Unbounded.interpretation x 0 = false →
          f i x = bitVal ℝ (C.eval Unbounded.interpretation x 0)) ∧
        ∑ x, (ν x).toReal *
            (4 : ℝ) ^ #{i : Fin j | (W i).eval Unbounded.interpretation x 0 = true} ≤
          (19 / 16 : ℝ) ^ j := by
  classical
  intro j
  induction j with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩
    simp [sum_toReal]
  | succ j ih =>
    obtain ⟨f, W, hf_deg, hf_abs, hW_sz, hf_ex, hΦ⟩ := ih
    let cnt (x : BitString m) : ℕ := #{i : Fin j | (W i).eval Unbounded.interpretation x 0 = true}
    let Φ : ℝ := ∑ x, (ν x).toReal * (4 : ℝ) ^ (cnt x)
    have hΦ_ge1 : 1 ≤ Φ := by
      have h1 : (1 : ℝ) = ∑ x, (ν x).toReal * 1 := by simp [sum_toReal]
      rw [h1]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact one_le_pow₀ (by norm_num)
    have hΦ_pos : 0 < Φ := lt_of_lt_of_le zero_lt_one hΦ_ge1
    let w (x : BitString m) : ℝ := (ν x).toReal * (4 : ℝ) ^ (cnt x) / Φ
    have hw_nn (x : BitString m) : 0 ≤ w x := by positivity
    have hsum_w : ∑ x, w x = 1 := by
      simp only [w, ← sum_div]
      exact div_self hΦ_pos.ne'
    have hsum_enn : ∑ x, ENNReal.ofReal (w x) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw_nn x), hsum_w, ENNReal.ofReal_one]
    let ν' : PMF (BitString m) := PMF.ofFintype (fun x => ENNReal.ofReal (w x)) hsum_enn
    have hν'_toReal (x : BitString m) : (ν' x).toReal = w x := ENNReal.toReal_ofReal (hw_nn x)
    obtain ⟨f_new, hf_new_deg, hf_new_abs, W_new, hW_new_s, hW_new_d, hW_new_prob, hf_new_ex⟩ :=
      Braverman.exists_lowDegree_approx ν' hℓs hr C hC
    refine ⟨Fin.snoc f f_new, Fin.snoc W W_new, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using hf_new_deg
      · simpa using hf_deg k
    · intro i x; refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using hf_new_abs x
      · simpa using hf_abs k x
    · intro i; refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using And.intro hW_new_s hW_new_d
      · simpa using hW_sz k
    · intro i x; refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using hf_new_ex x
      · simpa using hf_ex k x
    · -- Potential step: `Φ_{j+1} = Φ + 3 * Φ * ν'(W_new = true) ≤ (19 / 16) * Φ ≤ (19 / 16)^(j+1)`
      have hcnt_succ (x : BitString m) :
          #{i : Fin (j + 1) |
              (Fin.snoc (α := fun _ => Circuit Unbounded.signature m 1) W W_new i).eval
                Unbounded.interpretation x 0 = true} =
            cnt x + if W_new.eval Unbounded.interpretation x 0 = true then 1 else 0 := by
        rw [card_filter, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, cnt, card_filter]
      have hterm (x : BitString m) :
          (ν x).toReal * (4 : ℝ) ^
              #{i : Fin (j + 1) |
                (Fin.snoc (α := fun _ => Circuit Unbounded.signature m 1) W W_new i).eval
                  Unbounded.interpretation x 0 = true} =
            (ν x).toReal * (4 : ℝ) ^ cnt x +
              if W_new.eval Unbounded.interpretation x 0 = true then
                3 * ((ν x).toReal * (4 : ℝ) ^ cnt x)
              else 0 := by
        rw [hcnt_succ]
        split_ifs
        · rw [pow_succ]; ring
        · simp
      rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib, ← sum_filter]
      have hmiss_eq : ∑ x with W_new.eval Unbounded.interpretation x 0 = true,
            3 * ((ν x).toReal * (4 : ℝ) ^ cnt x) =
          3 * Φ * ∑ x with W_new.eval Unbounded.interpretation x 0 = true, (ν' x).toReal := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [hν'_toReal]; dsimp only [w]; field_simp [hΦ_pos.ne']
      rw [hmiss_eq]
      have hmiss_le : ∑ x with W_new.eval Unbounded.interpretation x 0 = true, (ν' x).toReal ≤
          1 / 16 := hW_new_prob.trans hsmall
      calc
        Φ + 3 * Φ * ∑ x with W_new.eval Unbounded.interpretation x 0 = true, (ν' x).toReal
            ≤ Φ + 3 * Φ * (1 / 16) := by gcongr
        _ = (19 / 16 : ℝ) * Φ := by ring
        _ ≤ (19 / 16 : ℝ) * (19 / 16 : ℝ) ^ j := by gcongr
        _ = (19 / 16 : ℝ) ^ (j + 1) := by rw [pow_succ']

/-- **Boosted Braverman approximation** with error probability `≤ 2 ^ (-k₀)` under an arbitrary
distribution `ν`, using `2 * k₀ - 1` witness circuits combined by majority and Harsha–Srinivasan's
`errTolMaj` polynomial. -/
private theorem exists_boosted_lowDegree_approx (ν : PMF (BitString m)) {ℓ s₀ r_fan k₀ : ℕ}
    (hk : 1 ≤ k₀) (hℓs : 2 ≤ ℓ * s₀) (hr : r_fan < 2 ^ ℓ) (C : Circuit Unbounded.signature m 1)
    (hC : C.FanInAtMost r_fan) (hsmall : (41 / 50 : ℝ) ^ s₀ * C.size ≤ 1 / 16) :
    ∃ (P : BitString m → ℝ) (W : Fin (2 * k₀ - 1) → Circuit Unbounded.signature m 1),
      P ∈ lowDegree ℝ (Fin m) ((2 * k₀ - 1) * (ℓ * s₀) ^ C.depth) ∧
      (∀ x, |P x| ≤ (2 : ℝ) ^ (k₀ * (5 + 4 * (ℓ + 1) * (ℓ * s₀) ^ C.depth))) ∧
      (∀ i, (W i).size ≤ C.size * ((ℓ * s₀ + 1) * (r_fan + 1) ^ 2 + 3) + 1 ∧
        (W i).depth ≤ C.depth + 6) ∧
      let E : BitString m → Bool := fun x =>
        decide (k₀ ≤ #{i : Fin (2 * k₀ - 1) | (W i).eval Unbounded.interpretation x 0 = true})
      (∑ x, (ν x).toReal * bitVal ℝ (E x) ≤ (1 / 2 : ℝ) ^ k₀) ∧
      (∀ x, E x = false → P x = bitVal ℝ (C.eval Unbounded.interpretation x 0)) := by
  classical
  obtain ⟨f, W, hf_deg, hf_abs, hW_sz, hf_ex, hΦ⟩ :=
    exists_potential_boost_seq ν hℓs hr C hC hsmall (2 * k₀ - 1)
  let P : BitString m → ℝ := fun x => errTolMaj k₀ fun i => f i x
  let E : BitString m → Bool := fun x =>
    decide (k₀ ≤ #{i : Fin (2 * k₀ - 1) | (W i).eval Unbounded.interpretation x 0 = true})
  refine ⟨P, W, errTolMaj_mem_lowDegree hk hf_deg, ?_, hW_sz, ?_, ?_⟩
  · -- Sup-norm bound on `P`
    intro x
    have hf_abs' (i : Fin (2 * k₀ - 1)) :
        |f i x| ≤ (2 : ℝ) ^ (2 * (ℓ + 1) * (ℓ * s₀) ^ C.depth) :=
      (hf_abs i x).trans (pow_le_pow_right₀ one_le_two
        (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)))
    exact (abs_errTolMaj_le hk hf_abs').trans_eq (by congr 1; ring)
  · -- Markov bound `ν(E = true) ≤ Φ / 4^k₀ ≤ (19/16)^(2 k₀) / 4^k₀ ≤ (1/2)^k₀`
    have h4E : (4 : ℝ) ^ k₀ * ∑ x, (ν x).toReal * bitVal ℝ (E x) ≤
        ∑ x, (ν x).toReal *
          (4 : ℝ) ^ #{i : Fin (2 * k₀ - 1) | (W i).eval Unbounded.interpretation x 0 = true} := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases hEx : E x = true
      · have hge : k₀ ≤ #{i : Fin (2 * k₀ - 1) | (W i).eval Unbounded.interpretation x 0 = true} :=
          of_decide_eq_true hEx
        rw [hEx, bitVal_true, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hge) ENNReal.toReal_nonneg
      · have hEf : E x = false := Bool.eq_false_iff.2 hEx
        rw [hEf, bitVal_false, mul_zero, mul_zero]
        positivity
    have hpow_le : (19 / 16 : ℝ) ^ (2 * k₀ - 1) ≤ (2 : ℝ) ^ k₀ := by
      have h1 : (19 / 16 : ℝ) ^ (2 * k₀ - 1) ≤ (19 / 16 : ℝ) ^ (2 * k₀) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (19 / 16 : ℝ) ^ (2 * k₀) = ((19 / 16 : ℝ) ^ 2) ^ k₀ := by rw [pow_mul]
      have h3 : ((19 / 16 : ℝ) ^ 2) ^ k₀ ≤ (2 : ℝ) ^ k₀ :=
        pow_le_pow_left₀ (by positivity) (by norm_num) k₀
      exact h1.trans (h2 ▸ h3)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k₀ := by positivity
    rw [show (1 / 2 : ℝ) ^ k₀ = (2 : ℝ) ^ k₀ / (4 : ℝ) ^ k₀ by
      rw [← div_pow]; congr 1; norm_num]
    rw [le_div_iff₀ h4pos, mul_comm]
    exact h4E.trans (hΦ.trans hpow_le)
  · -- Exactness where `E x = false`
    intro x hEf
    have hlt : #{i : Fin (2 * k₀ - 1) | (W i).eval Unbounded.interpretation x 0 = true} < k₀ :=
      Nat.lt_of_not_ge (of_decide_eq_false hEf)
    have hfalse_card :
        k₀ ≤ #{i : Fin (2 * k₀ - 1) | (W i).eval Unbounded.interpretation x 0 = false} := by
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k₀ - 1))))
        (fun i => (W i).eval Unbounded.interpretation x 0 = true)
      have hfl : (univ.filter fun i : Fin (2 * k₀ - 1) =>
            ¬ (W i).eval Unbounded.interpretation x 0 = true) =
          univ.filter fun i : Fin (2 * k₀ - 1) =>
            (W i).eval Unbounded.interpretation x 0 = false := by
        ext i; cases (W i).eval Unbounded.interpretation x 0 <;> simp
      rw [hfl, card_univ, Fintype.card_fin] at hsplit
      omega
    cases hCx : C.eval Unbounded.interpretation x 0 with
    | false =>
      rw [bitVal_false]
      refine errTolMaj_eq_zero_of_card_zero hk (hfalse_card.trans (card_le_card fun i hi => ?_))
      have hWi := (mem_filter.1 hi).2
      have hfi := hf_ex i x hWi
      rw [hCx, bitVal_false] at hfi
      exact mem_filter.2 ⟨mem_univ _, hfi⟩
    | true =>
      rw [bitVal_true]
      refine errTolMaj_eq_one_of_card_one hk (hfalse_card.trans (card_le_card fun i hi => ?_))
      have hWi := (mem_filter.1 hi).2
      have hfi := hf_ex i x hWi
      rw [hCx, bitVal_true] at hfi
      exact mem_filter.2 ⟨mem_univ _, hfi⟩

end Boosting

/-! ### One-sided min-entropy transfer, Lemma `high-min-entropy fooling`,
  and Lemma `almost k-wise fooling` -/

section Fooling

variable {m : ℕ}

/-- One-sided transfer for `k`-wise indistinguishable distributions `(D₁, D₂)` when `D₁` has
pointwise mass at most `M / 2 ^ m`. -/
private theorem sum_bitVal_sub_le_of_kWiseIndistinguishable_of_witness
    {D₁ D₂ : PMF (BitString m)} {k D t_F : ℕ} {M L : ℝ} (hM : 0 ≤ M)
    (hD : IsKWiseIndistinguishable k D₁ D₂)
    (hH : ∀ x, (D₁ x).toReal ≤ M / (2 : ℝ) ^ m)
    {F E : BitString m → Bool} {f e : BitString m → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin m) D) (he : e ∈ lowDegree ℝ (Fin m) t_F)
    (hk : 2 * (D + t_F) ≤ k) (hfE : ∀ x, E x = false → f x = bitVal ℝ (F x))
    (hL : ∀ x, |f x| ≤ L) :
    (∑ x, (D₁ x).toReal * bitVal ℝ (F x)) - ∑ x, (D₂ x).toReal * bitVal ℝ (F x) ≤
      (∑ x, (D₂ x).toReal * bitVal ℝ (E x)) +
        M * (2 * 𝔼 x, bitVal ℝ (E x) + 2 * L ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) := by
  let g : BitString m → ℝ := fun x => f x * (1 - e x)
  let p : BitString m → ℝ := fun x => 1 - (1 - g x) ^ 2
  have hg_deg : g ∈ lowDegree ℝ (Fin m) (D + t_F) :=
    mul_mem_lowDegree hf (one_sub_mem_lowDegree he)
  have hp_deg : p ∈ lowDegree ℝ (Fin m) k :=
    lowDegree_mono hk (one_sub_one_sub_sq_mem_lowDegree hg_deg)
  have hg0 : ∀ x, (F x || E x) = false → g x = 0 := fun x hx =>
    mul_one_sub_eq_zero_of_or_eq_false (hfE x) hx
  have hp_le : ∀ x, p x ≤ bitVal ℝ (F x || E x) := fun x => by
    dsimp only [p]
    exact one_sub_one_sub_sq_le_bitVal (F' := fun y => F y || E y) (f := g) (hg0 x)
  have h1 : ∑ x, (D₁ x).toReal * bitVal ℝ (F x) ≤
      ∑ x, (D₁ x).toReal * bitVal ℝ (F x || E x) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    cases F x <;> cases E x <;> norm_num
  have h2 : ∑ x, (D₁ x).toReal * (bitVal ℝ (F x || E x) - p x) ≤
      M * 𝔼 x, (bitVal ℝ (F x || E x) - p x) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc', ← div_mul_eq_mul_div, mul_sum]
    refine sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hH x) (sub_nonneg.2 (hp_le x))
  have h3 : 𝔼 x, (bitVal ℝ (F x || E x) - p x) ≤
      2 * 𝔼 x, bitVal ℝ (E x) + 2 * L ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2 := by
    rw [expect_bitVal_sub_one_sub_one_sub_sq hg0]
    exact expect_sq_bitVal_or_sub_mul_one_sub_le hfE hL
  have h4 : ∑ x, (D₁ x).toReal * p x = ∑ x, (D₂ x).toReal * p x :=
    hD.sum_mul_eq_of_mem_lowDegree hp_deg
  have h5 : ∑ x, (D₂ x).toReal * p x ≤
      (∑ x, (D₂ x).toReal * bitVal ℝ (F x)) + ∑ x, (D₂ x).toReal * bitVal ℝ (E x) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((hp_le x).trans ?_) ENNReal.toReal_nonneg
    cases F x <;> cases E x <;> norm_num
  have hsub : ∑ x, (D₁ x).toReal * (bitVal ℝ (F x || E x) - p x) =
      (∑ x, (D₁ x).toReal * bitVal ℝ (F x || E x)) - ∑ x, (D₁ x).toReal * p x := by
    simp_rw [mul_sub, sum_sub_distrib]
  have h23 : (∑ x, (D₁ x).toReal * bitVal ℝ (F x || E x)) - ∑ x, (D₁ x).toReal * p x ≤
      M * (2 * 𝔼 x, bitVal ℝ (E x) + 2 * L ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) := by
    rw [← hsub]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hM)
  linarith

/-- Two-sided transfer for `k`-wise indistinguishable distributions `(D₁, D₂)` when `D₁` has
pointwise mass at most `M / 2 ^ m`. -/
private theorem abs_sum_bitVal_sub_le_of_kWiseIndistinguishable_of_witness
    {D₁ D₂ : PMF (BitString m)} {k D t_F : ℕ} {M L : ℝ} (hM : 0 ≤ M) (hL0 : 0 ≤ L)
    (hD : IsKWiseIndistinguishable k D₁ D₂)
    (hH : ∀ x, (D₁ x).toReal ≤ M / (2 : ℝ) ^ m)
    {F E : BitString m → Bool} {f e : BitString m → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin m) D) (he : e ∈ lowDegree ℝ (Fin m) t_F)
    (hk : 2 * (D + t_F) ≤ k) (hfE : ∀ x, E x = false → f x = bitVal ℝ (F x))
    (hL : ∀ x, |f x| ≤ L) :
    |(∑ x, (D₁ x).toReal * bitVal ℝ (F x)) - ∑ x, (D₂ x).toReal * bitVal ℝ (F x)| ≤
      (∑ x, (D₂ x).toReal * bitVal ℝ (E x)) +
        M * (2 * 𝔼 x, bitVal ℝ (E x) + 2 * (L + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) := by
  have hup := sum_bitVal_sub_le_of_kWiseIndistinguishable_of_witness hM hD hH hf he hk hfE hL
  have hL_sq : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have hup' : (∑ x, (D₁ x).toReal * bitVal ℝ (F x)) - ∑ x, (D₂ x).toReal * bitVal ℝ (F x) ≤
      (∑ x, (D₂ x).toReal * bitVal ℝ (E x)) +
        M * (2 * 𝔼 x, bitVal ℝ (E x) + 2 * (L + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) := by
    have hsq_nn : 0 ≤ 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    have hmul : 2 * L ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2 ≤
        2 * (L + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2 := by gcongr
    have hMmul : M * (2 * 𝔼 x, bitVal ℝ (E x) + 2 * L ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) ≤
        M * (2 * 𝔼 x, bitVal ℝ (E x) + 2 * (L + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  have hdn := sum_bitVal_sub_le_of_kWiseIndistinguishable_of_witness (F := fun x => !F x)
    (L := L + 1) hM hD hH (one_sub_mem_lowDegree hf) he hk
    (fun x hx => by
      change (1 : ℝ) - f x = bitVal ℝ (!F x)
      rw [bitVal_not, hfE x hx])
    (fun x => by
      change |(1 : ℝ) - f x| ≤ L + 1
      have := hL x
      rw [abs_le] at this ⊢; constructor <;> linarith)
  have hnot_eq (p : PMF (BitString m)) :
      ∑ x, (p x).toReal * bitVal ℝ (!F x) = 1 - ∑ x, (p x).toReal * bitVal ℝ (F x) := by
    simp only [bitVal_not, mul_sub, mul_one, sum_sub_distrib, sum_toReal]
  rw [hnot_eq D₁, hnot_eq D₂] at hdn
  rw [abs_le]
  exact ⟨by linarith, hup'⟩

/-- Explicit closed-form independence threshold `k = (r + q + 7) * (2048 * (clog 2 (s + 2) + 1)) ^
(3 * d + 8)` (`(log s) ^ O(d) * (r + log (1 / ε))`) for fooling depth-`d` size-`s` AC⁰ circuits
with error `2 ^ (-q)` under entropy deficiency `r`. -/
@[expose] def ac0FoolingK (s d r q : ℕ) : ℕ :=
  (r + q + 7) * (2048 * (Nat.clog 2 (s + 2) + 1)) ^ (3 * d + 8)

private noncomputable def avgUniformLocal (X : PMF (BitString m)) : PMF (BitString m) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
    cond b X (Cslib.Probability.PMF.uniformOfFintype (BitString m))

private theorem toReal_avgUniformLocal (X : PMF (BitString m)) (x : BitString m) :
    (avgUniformLocal X x).toReal =
      ((X x).toReal + (Cslib.Probability.PMF.uniformOfFintype (BitString m) x).toReal) / 2 := by
  rw [avgUniformLocal, bind_apply_toReal, Fintype.sum_bool]
  simp only [uniformOfFintype_apply, Fintype.card_bool, Bool.cond_true, Bool.cond_false]
  norm_num
  ring

/-- Helper arithmetic bound on raw `(L, d, r, q)` avoiding `whnf` expansion of nested `let`s. -/
private theorem ac0FoolingK_ge_req_aux {L d r q : ℕ} (hL2 : 2 ≤ L) :
    let s₀ := 8 * L + 24
    let D₀ := (L * s₀) ^ d
    let k₀ := r + q + 7
    let m₀ := 2 * k₀ - 1
    let t := 7 * L + 9
    let E_sup := k₀ * (5 + 4 * (L + 1) * D₀)
    let R := r + 2 * E_sup + t + q + 6
    let t_F := 4 * (R + m₀ * t + 1) * (128 * t + 1) ^ (d + 6)
    2 * (m₀ * D₀ + t_F) ≤ k₀ * (2048 * L) ^ (3 * d + 8) := by
  have hB_ge : 4096 ≤ 2048 * L := Nat.mul_le_mul_left 2048 hL2
  have hLs₀ : L * (8 * L + 24) ≤ (2048 * L) ^ 2 := by nlinarith
  have hD₀ : (L * (8 * L + 24)) ^ d ≤ (2048 * L) ^ (2 * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hLs₀ d
  have hD₀_ge1 : 1 ≤ (L * (8 * L + 24)) ^ d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  have hB2d_ge1 : 1 ≤ (2048 * L) ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have ht_le : 7 * L + 9 ≤ 12 * L := by omega
  have h128t : 128 * (7 * L + 9) + 1 ≤ 2048 * L := by omega
  have h5_le : 5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d ≤
      12 * L * (2048 * L) ^ (2 * d) := by
    have h1 : 5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d ≤
        12 * L * (L * (8 * L + 24)) ^ d := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left (12 * L) hD₀)
  have hE_sup : (r + q + 7) * (5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d) ≤
      (r + q + 7) * (12 * L * (2048 * L) ^ (2 * d)) := Nat.mul_le_mul_left _ h5_le
  have hm₀_le : 2 * (r + q + 7) - 1 ≤ 2 * (r + q + 7) := Nat.sub_le _ 1
  have hA1 : r + (7 * L + 9) + q + 6 + 1 ≤ (r + q + 7) * (3 * L) := by nlinarith
  have hA : r + (7 * L + 9) + q + 6 + 1 ≤ (r + q + 7) * (3 * L * (2048 * L) ^ (2 * d)) := by
    rw [← mul_assoc]
    exact hA1.trans (Nat.le_mul_of_pos_right _ hB2d_ge1)
  have hB' : (2 * (r + q + 7) - 1) * (7 * L + 9) ≤
      (r + q + 7) * (24 * L * (2048 * L) ^ (2 * d)) := by
    have h1 : (2 * (r + q + 7) - 1) * (7 * L + 9) ≤ (r + q + 7) * (24 * L) :=
      (Nat.mul_le_mul hm₀_le ht_le).trans_eq (by ring)
    rw [← mul_assoc]
    exact h1.trans (Nat.le_mul_of_pos_right _ hB2d_ge1)
  have hRmt : (r + 2 * ((r + q + 7) * (5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d)) +
        (7 * L + 9) + q + 6) + (2 * (r + q + 7) - 1) * (7 * L + 9) + 1 ≤
      (r + q + 7) * (64 * L * (2048 * L) ^ (2 * d)) := by
    have hsum_le : (r + (7 * L + 9) + q + 6 + 1) +
          2 * ((r + q + 7) * (5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d)) +
          (2 * (r + q + 7) - 1) * (7 * L + 9) ≤
        (r + q + 7) * (3 * L * (2048 * L) ^ (2 * d)) +
          2 * ((r + q + 7) * (12 * L * (2048 * L) ^ (2 * d))) +
          (r + q + 7) * (24 * L * (2048 * L) ^ (2 * d)) :=
      Nat.add_le_add (Nat.add_le_add hA (Nat.mul_le_mul_left 2 hE_sup)) hB'
    have h51 : (r + q + 7) * (51 * L * (2048 * L) ^ (2 * d)) ≤
        (r + q + 7) * (64 * L * (2048 * L) ^ (2 * d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L (by norm_num)))
    calc
      (r + 2 * ((r + q + 7) * (5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d)) +
            (7 * L + 9) + q + 6) + (2 * (r + q + 7) - 1) * (7 * L + 9) + 1
          = (r + (7 * L + 9) + q + 6 + 1) +
              2 * ((r + q + 7) * (5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d)) +
              (2 * (r + q + 7) - 1) * (7 * L + 9) := by ring
      _ ≤ (r + q + 7) * (3 * L * (2048 * L) ^ (2 * d)) +
            2 * ((r + q + 7) * (12 * L * (2048 * L) ^ (2 * d))) +
            (r + q + 7) * (24 * L * (2048 * L) ^ (2 * d)) := hsum_le
      _ = (r + q + 7) * (51 * L * (2048 * L) ^ (2 * d)) := by ring
      _ ≤ (r + q + 7) * (64 * L * (2048 * L) ^ (2 * d)) := h51
  have htF_le : 2 * (4 * ((r + 2 * ((r + q + 7) * (5 + 4 * (L + 1) * (L * (8 * L + 24)) ^ d)) +
        (7 * L + 9) + q + 6) + (2 * (r + q + 7) - 1) * (7 * L + 9) + 1) *
        (128 * (7 * L + 9) + 1) ^ (d + 6)) ≤
      (r + q + 7) * (512 * L * (2048 * L) ^ (3 * d + 6)) := by
    calc
      2 * (4 * _ * (128 * (7 * L + 9) + 1) ^ (d + 6))
          ≤ 2 * (4 * ((r + q + 7) * (64 * L * (2048 * L) ^ (2 * d))) *
              (2048 * L) ^ (d + 6)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hRmt)
          (Nat.pow_le_pow_left h128t (d + 6)))
      _ = (r + q + 7) * (512 * L * ((2048 * L) ^ (2 * d) * (2048 * L) ^ (d + 6))) := by ring
      _ = (r + q + 7) * (512 * L * (2048 * L) ^ (3 * d + 6)) := by
        rw [← pow_add, show 2 * d + (d + 6) = 3 * d + 6 by omega]
  have hmD_le : 2 * ((2 * (r + q + 7) - 1) * (L * (8 * L + 24)) ^ d) ≤
      (r + q + 7) * (4 * (2048 * L) ^ (3 * d + 6)) := by
    have hD_big : (L * (8 * L + 24)) ^ d ≤ (2048 * L) ^ (3 * d + 6) :=
      hD₀.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hm₀_le hD_big)).trans_eq (by ring)
  have hsq_le : 4 + 512 * L ≤ (2048 * L) ^ 2 := by nlinarith
  dsimp only
  calc
    2 * ((2 * (r + q + 7) - 1) * (L * (8 * L + 24)) ^ d + _)
        = 2 * ((2 * (r + q + 7) - 1) * (L * (8 * L + 24)) ^ d) + 2 * _ := by ring
    _ ≤ (r + q + 7) * (4 * (2048 * L) ^ (3 * d + 6)) +
          (r + q + 7) * (512 * L * (2048 * L) ^ (3 * d + 6)) := Nat.add_le_add hmD_le htF_le
    _ = (r + q + 7) * ((4 + 512 * L) * (2048 * L) ^ (3 * d + 6)) := by ring
    _ ≤ (r + q + 7) * ((2048 * L) ^ 2 * (2048 * L) ^ (3 * d + 6)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq_le)
    _ = (r + q + 7) * (2048 * L) ^ (3 * d + 8) := by
      rw [← pow_add, show 2 + (3 * d + 6) = 3 * d + 8 by omega]

/-- Arithmetic bound showing `ac0FoolingK s d r q` exceeds `2 * (deg P + t_F)` from boosted
Braverman + Håstad multi-switching. -/
private theorem ac0FoolingK_ge_req (s d r q : ℕ) :
    let L := Nat.clog 2 (s + 2) + 1
    let s₀ := 8 * L + 24
    let D₀ := (L * s₀) ^ d
    let k₀ := r + q + 7
    let m₀ := 2 * k₀ - 1
    let t := 7 * L + 9
    let E_sup := k₀ * (5 + 4 * (L + 1) * D₀)
    let R := r + 2 * E_sup + t + q + 6
    let t_F := 4 * (R + m₀ * t + 1) * (128 * t + 1) ^ (d + 6)
    2 * (m₀ * D₀ + t_F) ≤ ac0FoolingK s d r q :=
  ac0FoolingK_ge_req_aux (by
    have h1 : 1 ≤ Nat.clog 2 (s + 2) := Nat.clog_pos (by norm_num) (by omega)
    omega)

/-- Exact `k`-wise indistinguishable fooling theorem (`δ = 0` case):
if `D₁', D₂'` are exact `k`-wise indistinguishable with `k ≥ ac0FoolingK s d r q` and `D₁'` has
pointwise mass at most `2 ^ (r + 2) / 2 ^ m`, then any depth-`d`, size-`s`, fan-in-`s` AC⁰ circuit
distinguishes `D₁'` and `D₂'` by at most `1 / 2 ^ q`. -/
theorem ac0_fools_kWiseIndistinguishable_of_minEntropy {D₁' D₂' : PMF (BitString m)}
    {s d r q k : ℕ} (C : Circuit Unbounded.signature m 1)
    (hsize : C.size ≤ s) (hfan : C.FanInAtMost s) (hd : C.depth ≤ d)
    (hk : ac0FoolingK s d r q ≤ k)
    (hD : IsKWiseIndistinguishable k D₁' D₂')
    (hH : ∀ x, (D₁' x).toReal ≤ (2 : ℝ) ^ (r + 2) / (2 : ℝ) ^ m) :
    |(∑ x, (D₁' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
      ∑ x, (D₂' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| ≤
      1 / (2 : ℝ) ^ q := by
  classical
  -- Case 1: `C.size * s + 1 ≤ k`, so `bitVal ∘ C` already has degree `≤ k` (0 error!).
  by_cases htriv : C.size * s + 1 ≤ k
  · have hdeg : (fun x => bitVal ℝ (C.eval Unbounded.interpretation x 0)) ∈
        lowDegree ℝ (Fin m) k :=
      lowDegree_mono htriv (bitVal_eval_mem_lowDegree_of_size_mul_fanIn C hfan)
    rw [hD.sum_mul_eq_of_mem_lowDegree hdeg, sub_self, abs_zero]
    positivity
  -- Case 2: `k < C.size * s + 1`, so `k₀ ≤ k ≤ s ^ 2` and witness total gate count is `poly(s)`!
  have hk_lt : k < s * s + 1 :=
    (Nat.lt_of_not_ge htriv).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right s hsize) 1)
  set L := Nat.clog 2 (s + 2) + 1
  set s₀ := 8 * L + 24
  set D₀ := (L * s₀) ^ d
  set k₀ := r + q + 7
  set m₀ := 2 * k₀ - 1
  set t := 7 * L + 9
  set E_sup := k₀ * (5 + 4 * (L + 1) * D₀)
  set R := r + 2 * E_sup + t + q + 6
  set t_F := 4 * (R + m₀ * t + 1) * (128 * t + 1) ^ (d + 6)
  have hL2 : 2 ≤ L := by
    have h1 : 1 ≤ Nat.clog 2 (s + 2) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hs_lt_pow : s + 2 ≤ 2 ^ L := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (s + 2)
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have hs_lt : s < 2 ^ L := by omega
  have hℓs₀ : 2 ≤ L * s₀ := by dsimp only [s₀]; nlinarith
  have hk₀_pos : 1 ≤ k₀ := by dsimp only [k₀]; omega
  have hsmall : (41 / 50 : ℝ) ^ s₀ * C.size ≤ 1 / 16 := by
    have hp : (41 / 50 : ℝ) ^ s₀ ≤ (1 / 2 : ℝ) ^ (2 * L + 6) := by
      rw [show s₀ = 4 * (2 * L + 6) by dsimp only [s₀]; ring, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hC_le : (C.size : ℝ) ≤ (2 : ℝ) ^ L := by
      have : C.size ≤ 2 ^ L := hsize.trans hs_lt.le
      exact_mod_cast this
    have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ one_le_two
    calc
      (41 / 50 : ℝ) ^ s₀ * C.size ≤ (1 / 2 : ℝ) ^ (2 * L + 6) * (2 : ℝ) ^ L := by gcongr
      _ = 1 / 64 / (2 : ℝ) ^ L := by
        rw [one_div_pow, pow_add, pow_mul']; field_simp; ring
      _ ≤ 1 / 64 / 1 := by gcongr
      _ ≤ 1 / 16 := by norm_num
  -- Boost Braverman approximation under `ν = (D₂' + U) / 2`.
  let ν := avgUniformLocal D₂'
  obtain ⟨P, W, hP_deg0, hP_abs0, hW_sz, hνE, hPE⟩ :=
    exists_boosted_lowDegree_approx ν hk₀_pos hℓs₀ hs_lt C hfan hsmall
  let E : BitString m → Bool := fun x =>
    decide (k₀ ≤ #{i : Fin m₀ | (W i).eval Unbounded.interpretation x 0 = true})
  have hD_le : (L * s₀) ^ C.depth ≤ D₀ := Nat.pow_le_pow_right (by omega) hd
  have hP_deg : P ∈ lowDegree ℝ (Fin m) (m₀ * D₀) :=
    lowDegree_mono (Nat.mul_le_mul_left m₀ hD_le) hP_deg0
  have hP_abs (x : BitString m) : |P x| ≤ (2 : ℝ) ^ E_sup :=
    (hP_abs0 x).trans (pow_le_pow_right₀ one_le_two
      (Nat.mul_le_mul_left k₀ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hD_le) 5)))
  -- Total gate count `G = ∑ (W i).size ≤ 2 ^ t`!
  have hk₀_le_s2 : k₀ ≤ s * s := by
    have h1 : k₀ ≤ ac0FoolingK s d r q :=
      Nat.le_mul_of_pos_right k₀ (Nat.pow_pos (by positivity))
    have := (h1.trans hk).trans_lt hk_lt
    omega
  have hG_le : (∑ i : Fin m₀, (W i).size) ≤ 2 ^ t := by
    have hm₀_le : m₀ ≤ 2 * 2 ^ (2 * L) := by
      have h1 : s * s ≤ 2 ^ (2 * L) := by
        rw [show 2 * L = L + L by ring, pow_add]
        exact Nat.mul_le_mul hs_lt.le hs_lt.le
      have : m₀ ≤ 2 * k₀ := by omega
      exact this.trans (Nat.mul_le_mul_left 2 (hk₀_le_s2.trans h1))
    have hW_each : ∀ i : Fin m₀, (W i).size ≤ 2 ^ (5 * L + 8) := fun i => by
      have hsz := (hW_sz i).1
      have hL2pow : L ≤ 2 ^ L := (Nat.lt_two_pow_self (n := L)).le
      have hLs1 : L * s₀ + 1 ≤ 2 ^ (2 * L + 6) := by
        have h1 : L * s₀ + 1 ≤ 33 * L ^ 2 := by dsimp only [s₀]; nlinarith
        have h2 : L ^ 2 ≤ 2 ^ (2 * L) := by
          rw [sq, show 2 * L = L + L by ring, pow_add]
          exact Nat.mul_le_mul hL2pow hL2pow
        calc
          L * s₀ + 1 ≤ 33 * L ^ 2 := h1
          _ ≤ 64 * 2 ^ (2 * L) := Nat.mul_le_mul (by norm_num) h2
          _ = 2 ^ (2 * L + 6) := by rw [pow_add]; ring
      have hs1_sq : (s + 1) ^ 2 ≤ 2 ^ (2 * L) := by
        rw [sq, show 2 * L = L + L by ring, pow_add]
        exact Nat.mul_le_mul (by omega) (by omega)
      have hmid : (L * s₀ + 1) * (s + 1) ^ 2 + 3 ≤ 2 ^ (4 * L + 7) := by
        have hmul : (L * s₀ + 1) * (s + 1) ^ 2 ≤ 2 ^ (4 * L + 6) := by
          calc
            (L * s₀ + 1) * (s + 1) ^ 2 ≤ 2 ^ (2 * L + 6) * 2 ^ (2 * L) :=
              Nat.mul_le_mul hLs1 hs1_sq
            _ = 2 ^ (4 * L + 6) := by rw [← pow_add]; congr 1; ring
        have h3 : 3 ≤ 2 ^ (4 * L + 6) :=
          (show 3 ≤ 2 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc
          (L * s₀ + 1) * (s + 1) ^ 2 + 3 ≤ 2 ^ (4 * L + 6) + 2 ^ (4 * L + 6) := by omega
          _ = 2 ^ (4 * L + 7) := by rw [pow_succ]; ring
      have h1 : 1 ≤ 2 ^ (5 * L + 7) := Nat.one_le_two_pow
      calc
        (W i).size ≤ C.size * ((L * s₀ + 1) * (s + 1) ^ 2 + 3) + 1 := hsz
        _ ≤ 2 ^ L * 2 ^ (4 * L + 7) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (hsize.trans hs_lt.le) hmid) 1
        _ = 2 ^ (5 * L + 7) + 1 := by rw [← pow_add]; congr 2; ring
        _ ≤ 2 ^ (5 * L + 7) + 2 ^ (5 * L + 7) := Nat.add_le_add_left h1 _
        _ = 2 ^ (5 * L + 8) := by rw [pow_succ]; ring
    calc
      ∑ i : Fin m₀, (W i).size ≤ ∑ _i : Fin m₀, 2 ^ (5 * L + 8) :=
        sum_le_sum fun i _ => hW_each i
      _ = m₀ * 2 ^ (5 * L + 8) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (2 * 2 ^ (2 * L)) * 2 ^ (5 * L + 8) := Nat.mul_le_mul_right _ hm₀_le
      _ = 2 ^ t := by dsimp only [t]; rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; ring
  -- Multi-switching Fourier tail bound for `E`!
  let comb : (Fin m₀ → Bool) → Bool := fun v => decide (k₀ ≤ #{i : Fin m₀ | v i = true})
  have hE_eq : E = fun x => comb fun i => (W i).eval Unbounded.interpretation x 0 := rfl
  have htF_ok : 2 * max 8 (2 * (R + m₀ * t + 1)) * (128 * t + 1) ^ (d + 6) ≤ t_F + 1 := by
    have hge8 : 8 ≤ 2 * (R + m₀ * t + 1) := by dsimp only [R]; omega
    rw [max_eq_right hge8]
    exact Nat.le_succ_of_le (le_of_eq (by dsimp only [t_F]; ring))
  have htail := sum_fourierCoeff_sq_comp_le_of_circuitFamily W comb (by dsimp only [R]; omega)
    (by dsimp only [t]; omega) hG_le (fun i => (hW_sz i).2.trans (Nat.add_le_add_right hd 6)) htF_ok
  obtain ⟨e, he_deg, he_sq⟩ := exists_mem_lowDegree_expect_sq_bitVal_sub_eq E t_F
  -- Unpack `D₂'(E) ≤ 2 * 2^(-k₀)` and `U(E) ≤ 2 * 2^(-k₀)` from `ν(E) ≤ 2^(-k₀)`.
  have hD₂E_add_UE : (∑ x, (D₂' x).toReal * bitVal ℝ (E x)) + 𝔼 x, bitVal ℝ (E x) ≤
      2 * (1 / 2 : ℝ) ^ k₀ := by
    rw [← sum_uniformOfFintype_mul]
    have hrew : (∑ x, (D₂' x).toReal * bitVal ℝ (E x)) +
          ∑ x, (Cslib.Probability.PMF.uniformOfFintype (BitString m) x).toReal * bitVal ℝ (E x) =
        2 * ∑ x, (ν x).toReal * bitVal ℝ (E x) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [toReal_avgUniformLocal]; ring
    rw [hrew]; linarith
  have hE_nn (x : BitString m) : 0 ≤ bitVal ℝ (E x) := by cases E x <;> norm_num
  have hD₂E_nn : 0 ≤ ∑ x, (D₂' x).toReal * bitVal ℝ (E x) :=
    sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hE_nn x)
  have hUE_nn : 0 ≤ 𝔼 x, bitVal ℝ (E x) := expect_nonneg fun x _ => hE_nn x
  have hD₂E : ∑ x, (D₂' x).toReal * bitVal ℝ (E x) ≤ 2 * (1 / 2 : ℝ) ^ k₀ := by linarith
  have hUE : 𝔼 x, bitVal ℝ (E x) ≤ 2 * (1 / 2 : ℝ) ^ k₀ := by linarith
  -- Apply two-sided transfer with `M = 2 ^ (r + 2)` and `L_P = 2 ^ E_sup`!
  have hdeg_ok : 2 * (m₀ * D₀ + t_F) ≤ k := (ac0FoolingK_ge_req s d r q).trans hk
  have hmain := abs_sum_bitVal_sub_le_of_kWiseIndistinguishable_of_witness (M := (2 : ℝ) ^ (r + 2))
    (L := (2 : ℝ) ^ E_sup) (by positivity) (by positivity) hD hH hP_deg he_deg hdeg_ok hPE hP_abs
  -- Bound the 3 error terms cleanly: `≤ 1/8 + 1/8 + 1/4 ≤ 1` times `1 / 2^q`!
  have hterm1 : 2 * (1 / 2 : ℝ) ^ k₀ ≤ (1 / 8 : ℝ) / (2 : ℝ) ^ q := by
    rw [one_div_pow, show k₀ = q + (r + 7) by dsimp only [k₀]; omega, pow_add, mul_one_div]
    have h2r : (16 : ℝ) ≤ (2 : ℝ) ^ (r + 7) := by
      have : (2 : ℕ) ^ 4 ≤ 2 ^ (r + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 7) := by positivity
    rw [div_le_div_iff₀ (mul_pos hq_pos hr_pos) hq_pos]
    nlinarith
  have hterm2 : (2 : ℝ) ^ (r + 2) * (2 * (2 * (1 / 2 : ℝ) ^ k₀)) ≤ (1 / 8 : ℝ) / (2 : ℝ) ^ q := by
    rw [one_div_pow, show k₀ = (r + 2) + q + 5 by dsimp only [k₀]; omega,
      pow_add (2 : ℝ) ((r + 2) + q) 5, pow_add (2 : ℝ) (r + 2) q]
    have hq_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 2) := by positivity
    have h5 : (2 : ℝ) ^ 5 = 32 := by norm_num
    rw [h5]
    have hlhs : (2 : ℝ) ^ (r + 2) * (2 * (2 * (1 / ((2 : ℝ) ^ (r + 2) * (2 : ℝ) ^ q * 32)))) =
        (1 / 8 : ℝ) / (2 : ℝ) ^ q := by
      field_simp [hq_pos.ne', hr_pos.ne']
      norm_num
    exact hlhs.le
  have hterm3 : (2 : ℝ) ^ (r + 2) *
        (2 * ((2 : ℝ) ^ E_sup + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ q := by
    have hEsq : ((2 : ℝ) ^ E_sup + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * E_sup + 2) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ E_sup := one_le_pow₀ one_le_two
      calc
        ((2 : ℝ) ^ E_sup + 1) ^ 2 ≤ ((2 : ℝ) ^ E_sup + (2 : ℝ) ^ E_sup) ^ 2 := by gcongr
        _ = (2 * (2 : ℝ) ^ E_sup) ^ 2 := by ring
        _ = (2 : ℝ) ^ (2 * E_sup + 2) := by
          rw [mul_pow, ← pow_mul, pow_add, mul_comm E_sup 2]; ring
    have hGR : (∑ i : Fin m₀, ((W i).size : ℝ)) ≤ (2 : ℝ) ^ t := by
      rw [← Nat.cast_sum]; exact_mod_cast hG_le
    have htail_le : 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2 ≤ (2 : ℝ) ^ t / (2 * (2 : ℝ) ^ R) := by
      rw [he_sq]
      calc
        (∑ U with t_F < #U, fourierCoeff (fun x => signVal (E x)) U ^ 2) / 4
            ≤ (2 * (∑ i : Fin m₀, ((W i).size : ℝ)) / (2 : ℝ) ^ R) / 4 :=
          div_le_div_of_nonneg_right (by simpa only [hE_eq] using htail) (by norm_num)
        _ ≤ (2 * (2 : ℝ) ^ t / (2 : ℝ) ^ R) / 4 := by gcongr
        _ = (2 : ℝ) ^ t / (2 * (2 : ℝ) ^ R) := by ring
    calc
      (2 : ℝ) ^ (r + 2) * (2 * ((2 : ℝ) ^ E_sup + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2)
          ≤ (2 : ℝ) ^ (r + 2) *
              (2 * (2 : ℝ) ^ (2 * E_sup + 2) * ((2 : ℝ) ^ t / (2 * (2 : ℝ) ^ R))) := by
        gcongr
      _ = (2 : ℝ) ^ (r + 2 + (2 * E_sup + 2) + t) / (2 : ℝ) ^ R := by
        have hR_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
        have h2c : (2 : ℝ) * (2 : ℝ) ^ (2 * E_sup + 2) * ((2 : ℝ) ^ t / (2 * (2 : ℝ) ^ R)) =
            (2 : ℝ) ^ (2 * E_sup + 2) * (2 : ℝ) ^ t / (2 : ℝ) ^ R := by
          field_simp [hR_pos.ne']
        rw [h2c, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      _ = (1 / 4 : ℝ) / (2 : ℝ) ^ q := by
        have hR_eq : R = (r + 2 + (2 * E_sup + 2) + t) + q + 2 := by dsimp only [R]; omega
        rw [hR_eq, pow_add (2 : ℝ) ((r + 2 + (2 * E_sup + 2) + t) + q) 2,
          pow_add (2 : ℝ) (r + 2 + (2 * E_sup + 2) + t) q]
        have h1 : (0 : ℝ) < (2 : ℝ) ^ (r + 2 + (2 * E_sup + 2) + t) := by positivity
        have h2 : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h4]
        field_simp [h1.ne', h2.ne']
  have hcomb : (∑ x, (D₂' x).toReal * bitVal ℝ (E x)) +
        (2 : ℝ) ^ (r + 2) *
          (2 * 𝔼 x, bitVal ℝ (E x) +
            2 * ((2 : ℝ) ^ E_sup + 1) ^ 2 * 𝔼 x, (bitVal ℝ (E x) - e x) ^ 2) ≤
      1 / (2 : ℝ) ^ q := by
    have hmul_UE : (2 : ℝ) ^ (r + 2) * (2 * 𝔼 x, bitVal ℝ (E x)) ≤
        (2 : ℝ) ^ (r + 2) * (2 * (2 * (1 / 2 : ℝ) ^ k₀)) := by gcongr
    have hq_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hsum_q : (1 / 8 : ℝ) / (2 : ℝ) ^ q + (1 / 8 : ℝ) / (2 : ℝ) ^ q +
        (1 / 4 : ℝ) / (2 : ℝ) ^ q ≤ 1 / (2 : ℝ) ^ q := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hq_pos.le
    linarith
  exact hmain.trans hcomb

/-- Fooling under almost `k`-wise indistinguishability and high min-entropy:
Let `D₁, D₂` be two distributions on `m` bits whose `k`-coordinate marginals are `δ`-close in
statistical distance, where `D₁` has min-entropy at least `m - r` (`∀ x, (D₁ x).toReal ≤ 2^r / 2^m`)
and `k ≥ ac0FoolingK s d r q = (log s) ^ O(d) * (r + q)`. Then any AC⁰ circuit of size at most `s`,
fan-in at most `s`, and depth at most `d` distinguishes `D₁` and `D₂` by at most
`1 / 2 ^ q + 2 * m ^ k * δ` (hence at most `1 / 2 ^ q + 4 * m ^ k * δ`). -/
theorem ac0_fools_almostKWiseIndistinguishable_of_minEntropy {D₁ D₂ : PMF (BitString m)}
    {s d r q k : ℕ} {δ : ℝ} (C : Circuit Unbounded.signature m 1)
    (hsize : C.size ≤ s) (hfan : C.FanInAtMost s) (hd : C.depth ≤ d)
    (hk : ac0FoolingK s d r q ≤ k)
    (hD : ∀ T : Finset (Fin m), #T ≤ k → dist (D₁.map T.restrict) (D₂.map T.restrict) ≤ δ)
    (hH : ∀ x : BitString m, (D₁ x).toReal ≤ (2 : ℝ) ^ r / (2 : ℝ) ^ m) :
    |(∑ x, (D₁ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
      ∑ x, (D₂ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| ≤
      1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (hD ∅ (Nat.zero_le k))
  have hbit0 (x : BitString m) : 0 ≤ bitVal ℝ (C.eval Unbounded.interpretation x 0) := by
    cases C.eval Unbounded.interpretation x 0 <;> norm_num
  have hbit1 (x : BitString m) : bitVal ℝ (C.eval Unbounded.interpretation x 0) ≤ 1 := by
    cases C.eval Unbounded.interpretation x 0 <;> norm_num
  -- Trivial case: if `1 ≤ (m : ℝ) ^ k * δ`, the RHS is at least `2` while the LHS is at most `1`.
  by_cases hbig : 1 ≤ (m : ℝ) ^ k * δ
  · have hle1 : |(∑ x, (D₁ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
        ∑ x, (D₂ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| ≤ 1 := by
      have hb (p : PMF (BitString m)) :
          0 ≤ ∑ x, (p x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0) ∧
          ∑ x, (p x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0) ≤ 1 := by
        refine ⟨sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hbit0 x), ?_⟩
        calc
          ∑ x, (p x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)
              ≤ ∑ x, (p x).toReal * 1 :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbit1 x) ENNReal.toReal_nonneg
          _ = 1 := by simp [sum_toReal]
      rw [abs_le]
      constructor <;> linarith [(hb D₁).1, (hb D₁).2, (hb D₂).1, (hb D₂).2]
    have hq_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ q := by positivity
    linarith
  -- Main case: `(m : ℝ) ^ k * δ < 1`, apply two-distribution Fourier smoothing!
  push Not at hbig
  obtain ⟨D₁', D₂', hInd, hdist₁, hdist₂, hpt⟩ :=
    exists_kWiseIndistinguishable_dist_le_of_dist_map_restrict_le hD
  simp only [Fintype.card_fin] at hdist₁ hdist₂ hpt
  have hH' : ∀ x : BitString m, (D₁' x).toReal ≤ (2 : ℝ) ^ (r + 2) / (2 : ℝ) ^ m := fun x => by
    have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ one_le_two
    calc
      (D₁' x).toReal ≤ (D₁ x).toReal + 2 * (m : ℝ) ^ k * δ / (2 : ℝ) ^ m := hpt x
      _ ≤ (2 : ℝ) ^ r / (2 : ℝ) ^ m + 2 / (2 : ℝ) ^ m := by
        refine add_le_add (hH x) (div_le_div_of_nonneg_right (by linarith) (by positivity))
      _ = ((2 : ℝ) ^ r + 2) / (2 : ℝ) ^ m := by ring
      _ ≤ (2 : ℝ) ^ (r + 2) / (2 : ℝ) ^ m := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [pow_add]; norm_num; linarith
  have hexact := ac0_fools_kWiseIndistinguishable_of_minEntropy C hsize hfan hd hk hInd hH'
  have hs1 := (abs_sum_mul_sub_le_dist D₁ D₁' _ hbit0 hbit1).trans hdist₁
  have hdist₂' : dist D₂' D₂ ≤ (m : ℝ) ^ k * δ := by rwa [dist_comm]
  have hs2 := (abs_sum_mul_sub_le_dist D₂' D₂ _ hbit0 hbit1).trans hdist₂'
  have htri : |(∑ x, (D₁ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
        ∑ x, (D₂ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| ≤
      |(∑ x, (D₁ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
        ∑ x, (D₁' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| +
      |(∑ x, (D₁' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
        ∑ x, (D₂' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| +
      |(∑ x, (D₂' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
        ∑ x, (D₂ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0)| := by
    have h1 := abs_sub_le
      (∑ x, (D₁ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0))
      (∑ x, (D₁' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0))
      (∑ x, (D₂ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0))
    have h2 := abs_sub_le
      (∑ x, (D₁' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0))
      (∑ x, (D₂' x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0))
      (∑ x, (D₂ x).toReal * bitVal ℝ (C.eval Unbounded.interpretation x 0))
    linarith
  linarith

/-- Fooling under almost `k`-wise independence:
Any `δ`-almost `k`-wise independent distribution `D` on `m` bits with
`k ≥ ac0FoolingK s d 0 q = (log s) ^ O(d) * q` fools every AC⁰ circuit of size at most `s`,
fan-in at most `s`, and depth at most `d` with error at most `1 / 2 ^ q + 2 * m ^ k * δ`
(equivalently `1 / 2 ^ q + m ^ k * δ_L1` where `δ_L1 = 2 * δ` is the `ℓ₁` marginal error). -/
theorem ac0_fools_almostKWiseIndependent {D : PMF (BitString m)} {s d q k : ℕ} {δ : ℝ}
    (C : Circuit Unbounded.signature m 1) (hsize : C.size ≤ s) (hfan : C.FanInAtMost s)
    (hd : C.depth ≤ d) (hk : ac0FoolingK s d 0 q ≤ k)
    (hD : ∀ T : Finset (Fin m), #T ≤ k →
      dist (D.map T.restrict) (Cslib.Probability.PMF.uniformOfFintype (T → Bool)) ≤ δ) :
    Fools D (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ)
      fun x => bitVal ℝ (C.eval Unbounded.interpretation x 0) := by
  let U := Cslib.Probability.PMF.uniformOfFintype (BitString m)
  have hU_restrict : ∀ T : Finset (Fin m),
      U.map T.restrict = Cslib.Probability.PMF.uniformOfFintype (T → Bool) := fun T => by
    ext u
    have hsum_fib : ∑ x : BitString m,
          (if u = T.restrict x then ((2 : ℝ) ^ m)⁻¹ else 0) = ((2 : ℝ) ^ #T)⁻¹ := by
      let e : BitString m ≃ (T → Bool) × ({i : Fin m // i ∉ T} → Bool) :=
        { toFun := fun x => (T.restrict x, fun i => x i.1)
          invFun := fun p i => if h : i ∈ T then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
          left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
            · simp [hi]
            · simp [hi] }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hres (a : T → Bool) (b : {i : Fin m // i ∉ T} → Bool) :
          T.restrict (e.symm (a, b)) = a := funext fun ⟨i, hi⟩ => by simp [e, hi]
      simp_rw [hres]
      rw [sum_eq_single u]
      · simp only [↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul]
        have hcomp : Fintype.card {i : Fin m // i ∉ T} = m - #T := by
          have := Fintype.card_subtype_compl (fun i : Fin m => i ∈ T)
          simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
        have hle : #T ≤ m := (card_le_univ T).trans (by simp)
        have hpow : (2 : ℝ) ^ (m - #T) * (2 : ℝ) ^ #T = (2 : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hcomp]; push_cast
        have h1 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h2 : (0 : ℝ) < (2 : ℝ) ^ #T := by positivity
        field_simp [h1.ne', h2.ne']; linarith
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (mem_univ _) h
    have htoReal : ((U.map T.restrict) u).toReal =
        ((Cslib.Probability.PMF.uniformOfFintype (T → Bool)) u).toReal := by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      trans (∑ x : BitString m, if u = T.restrict x then ((2 : ℝ) ^ m)⁻¹ else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : u = T.restrict x
        · simp only [hx, ↓reduceIte, U, uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          norm_cast
        · simp only [hx, ↓reduceIte, ENNReal.toReal_zero]
      · rw [hsum_fib, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        norm_cast
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 htoReal
  have hD' : ∀ T : Finset (Fin m), #T ≤ k → dist (U.map T.restrict) (D.map T.restrict) ≤ δ :=
    fun T hT => by rw [hU_restrict T, dist_comm]; exact hD T hT
  have hH : ∀ x : BitString m, (U x).toReal ≤ (2 : ℝ) ^ 0 / (2 : ℝ) ^ m := fun x => by
    simp [U, uniformOfFintype_apply, Fintype.card_bool]
  have hres := ac0_fools_almostKWiseIndistinguishable_of_minEntropy C hsize hfan hd hk hD' hH
  rw [Fools, abs_sub_comm, ← sum_uniformOfFintype_mul]; exact hres

end Fooling

end Cslib.Circuits.Boolean
