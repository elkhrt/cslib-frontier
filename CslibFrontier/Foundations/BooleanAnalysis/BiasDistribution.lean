module

public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.Product

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Bias Distributions and Multilinear Restriction Averaging

Product Bernoulli distributions `biasPMF z` with coordinate sign expectations `z ∈ [-1, 1]^ι`,
their exact Fourier multilinear evaluation (`sum_biasPMF_mul`), and the exact restriction-averaging
increment identity (`multilinearEval_add_sub`) expressing `f̃(S + z) - f̃(S)` as an average over
random partial assignments `outside J y` with `y ~ biasPMF (2 • S)`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.signBitPMF`, `biasPMF`: product Bernoulli
  distributions with bias `z`.
* `CslibFrontier.Foundations.BooleanAnalysis.multilinearEval`: multilinear Fourier extension
  `f̃(z)`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.sum_biasPMF_mul`:
  `𝔼_{x ~ biasPMF z}[f x] = multilinearEval f z`.
* `CslibFrontier.Foundations.BooleanAnalysis.multilinearEval_add_sub`: exact restriction-averaging
  increment law.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Product Bias Distribution and Multilinear Fourier Extension -/

/-- A single coordinate distribution on `Bool` with sign mean `c ∈ [-1, 1]`:
`Pr[false] = (1 + c) / 2` and `Pr[true] = (1 - c) / 2`. -/
noncomputable def signBitPMF (c : ℝ) (hc : |c| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal ((1 + c * signVal b) / 2)) (by
    have h1 : 0 ≤ (1 + c) / 2 := by linarith [(abs_le.mp hc).1]
    have h2 : 0 ≤ (1 + -c) / 2 := by linarith [(abs_le.mp hc).2]
    rw [Fintype.sum_bool]
    simp only [signVal_true, signVal_false, mul_neg, mul_one]
    rw [← ENNReal.ofReal_add h2 h1]
    have hsum : (1 + -c) / 2 + (1 + c) / 2 = 1 := by ring
    rw [hsum, ENNReal.ofReal_one])

@[simp] theorem signBitPMF_toReal (c : ℝ) (hc : |c| ≤ 1) (b : Bool) :
    (signBitPMF c hc b).toReal = (1 + c * signVal b) / 2 := by
  unfold signBitPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  cases b
  · simp; linarith [(abs_le.mp hc).1]
  · simp; linarith [(abs_le.mp hc).2]

/-- Product distribution on `ι → Bool` with independent coordinates having sign means `z a`. -/
noncomputable def biasPMF {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1) :
    PMF (ι → Bool) :=
  PMF.pi (fun a => signBitPMF (z a) (hz a))

theorem biasPMF_toReal {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (x : ι → Bool) :
    (biasPMF z hz x).toReal = ∏ a, (1 + z a * signVal (x a)) / 2 := by
  simp [biasPMF, PMF.pi_apply, ENNReal.toReal_prod]

/-- The multilinear Fourier extension `f̃(z) = ∑_S f̂(S) ∏_{a ∈ S} z_a`. -/
noncomputable def multilinearEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, Cslib.BitString.fourierCoeff f S * ∏ a ∈ S, z a

@[simp] theorem multilinearEval_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : multilinearEval f 0 = Finset.univ.expect f := by
  unfold multilinearEval
  rw [Finset.sum_eq_single ∅]
  · simp [Cslib.BitString.fourierCoeff]
  · intro S _ hS
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hprod : (∏ i ∈ S, (0 : ι → ℝ) i) = 0 := Finset.prod_eq_zero ha rfl
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Expectation of a character `χ_S` under `biasPMF z` equals `∏_{a ∈ S} z_a`. -/
theorem sum_biasPMF_mul_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1) (S : Finset ι) :
    ∑ x : ι → Bool, (biasPMF z hz x).toReal * chi ℝ S x = ∏ a ∈ S, z a := by
  have hterm (x : ι → Bool) :
      (biasPMF z hz x).toReal * chi ℝ S x =
        ∏ a : ι, ((1 + z a * signVal (x a)) / 2) * (if a ∈ S then signVal (x a) else 1) := by
    rw [biasPMF_toReal, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      cases x a <;> simp
    · simp [ha]
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun a b => ((1 + z a * signVal b) / 2) * (if a ∈ S then signVal b else 1))]
  have hcoord (a : ι) :
      ∑ b : Bool, ((1 + z a * signVal b) / 2) * (if a ∈ S then signVal b else 1) =
        if a ∈ S then z a else 1 := by
    rw [Fintype.sum_bool]
    by_cases ha : a ∈ S <;> simp [ha] <;> ring
  simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter]

/-- Expectation of any `f` under `biasPMF z` equals its multilinear extension `f̃(z)`. -/
theorem sum_biasPMF_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (z : ι → ℝ) (hz : ∀ a, |z a| ≤ 1) :
    ∑ x : ι → Bool, (biasPMF z hz x).toReal * f x = multilinearEval f z := by
  have hexp (x : ι → Bool) :
      f x = ∑ S : Finset ι, Cslib.BitString.fourierCoeff f S * chi ℝ S x :=
    (Cslib.BitString.sum_fourierCoeff_mul_chi f x).symm
  calc ∑ x : ι → Bool, (biasPMF z hz x).toReal * f x
      = ∑ x : ι → Bool, ∑ S : Finset ι,
          Cslib.BitString.fourierCoeff f S * ((biasPMF z hz x).toReal * chi ℝ S x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hexp x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ S : Finset ι, Cslib.BitString.fourierCoeff f S *
          ∑ x : ι → Bool, (biasPMF z hz x).toReal * chi ℝ S x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum ..).symm
    _ = multilinearEval f z := by
        simp_rw [sum_biasPMF_mul_chi]; rfl

/-! ### Exact Restriction-Averaging Identity for Multilinear Increments -/

/-- Exact Fourier coefficient of a restricted function `w ↦ f ((outside J y).fill w)`. -/
theorem fourierCoeff_outside_fill {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (J : Finset ι) (y : ι → Bool) (A : Finset ι) :
    Cslib.BitString.fourierCoeff (fun w => f ((PartialAssignment.outside J y).fill w)) A =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
        Cslib.BitString.fourierCoeff f T * chi ℝ (T \ J) y := by
  have hfill (w : ι → Bool) :
      f ((PartialAssignment.outside J y).fill w) =
        ∑ T : Finset ι,
          (Cslib.BitString.fourierCoeff f T * chi ℝ (T \ J) y) * chi ℝ (T ∩ J) w := by
    rw [PartialAssignment.fill_outside, ← Cslib.BitString.sum_fourierCoeff_mul_chi f]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hchi : chi ℝ T (J.piecewise w y) = chi ℝ (T \ J) y * chi ℝ (T ∩ J) w := by
      have hdisj : Disjoint (T \ J) (T ∩ J) :=
        Finset.disjoint_left.mpr fun a ha1 ha2 =>
          (Finset.mem_sdiff.mp ha1).2 (Finset.mem_inter.mp ha2).2
      have hunion : (T \ J) ∪ (T ∩ J) = T := Finset.sdiff_union_inter T J
      conv_lhs => rw [← hunion]
      rw [chi, Finset.prod_union hdisj, chi, chi]
      congr 1
      · refine Finset.prod_congr rfl fun a ha => ?_
        have hnot : a ∉ J := (Finset.mem_sdiff.mp ha).2
        simp [Finset.piecewise, hnot]
      · refine Finset.prod_congr rfl fun a ha => ?_
        have hmem : a ∈ J := (Finset.mem_inter.mp ha).2
        simp [Finset.piecewise, hmem]
    rw [hchi]; ring
  simp_rw [hfill]
  rw [Cslib.BitString.fourierCoeff_sum_mul]
  have horth (T : Finset ι) :
      Cslib.BitString.fourierCoeff (chi ℝ (T ∩ J)) A = if T ∩ J = A then 1 else 0 := by
    rw [Cslib.BitString.fourierCoeff, Cslib.BitString.expect_chi_mul_chi]
  simp_rw [horth, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- Counting subsets `J ⊆ univ` with `T ∩ J = A`: when `A ⊆ T`, there are `2 ^ (|ι| - |T|)`. -/
private theorem card_filter_inter_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T A : Finset ι) (hAT : A ⊆ T) :
    (Finset.univ.filter fun J : Finset ι => T ∩ J = A).card =
      2 ^ (Fintype.card ι - T.card) := by
  have hbij : (Finset.univ.filter fun J : Finset ι => T ∩ J = A).card =
      (Tᶜ.powerset).card := by
    refine Finset.card_bij (fun J _ => J \ T)
      (fun J _ => Finset.mem_powerset.mpr (Finset.subset_compl_iff_disjoint_left.mpr
        disjoint_sdiff_self_right))
      (fun J₁ h₁ J₂ h₂ heq => ?_)
      (fun K hK => ?_)
    · have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      have hu1 : (J₁ \ T) ∪ (T ∩ J₁) = J₁ := by
        rw [Finset.inter_comm]; exact Finset.sdiff_union_inter J₁ T
      have hu2 : (J₂ \ T) ∪ (T ∩ J₂) = J₂ := by
        rw [Finset.inter_comm]; exact Finset.sdiff_union_inter J₂ T
      rw [← hu1, ← hu2, h1, h2, heq]
    · have hdisj : Disjoint K T :=
        Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp hK)
      refine ⟨K ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxT, hxK | hxA⟩
          · exact absurd hxT (Finset.disjoint_left.mp hdisj hxK)
          · exact hxA
        · intro hxA; exact ⟨hAT hxA, Or.inr hxA⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxK | hxA, hxT⟩
          · exact hxK
          · exact absurd (hAT hxA) hxT
        · intro hxK; exact ⟨Or.inl hxK, Finset.disjoint_left.mp hdisj hxK⟩
  rw [hbij, Finset.card_powerset, Finset.card_compl]

/-- Exact **restriction-averaging increment identity**: for any `S, z : ι → ℝ` with
`∀ a, |S a| ≤ 1 / 2`, the increment `f̃(S + z) - f̃(S)` equals the average over random subsets `J`
and `y ~ biasPMF (2 • S)` of `∑_{A ≠ ∅} (f_{outside J y})^(A) ∏_{a ∈ A} (2 z_a)`. -/
theorem multilinearEval_add_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S z : ι → ℝ) (hS : ∀ a, |S a| ≤ 1 / 2) :
    have h2S : ∀ a, |(2 : ℝ) * S a| ≤ 1 := fun a => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hS a]
    multilinearEval f (fun a => S a + z a) - multilinearEval f S =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ J : Finset ι,
        ∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
          ∑ A ∈ Finset.univ.filter (· ≠ ∅),
            Cslib.BitString.fourierCoeff (fun w => f ((PartialAssignment.outside J y).fill w)) A *
              ∏ a ∈ A, (2 * z a) := by
  intro h2S
  -- Step 1: expand `multilinearEval f (S + z) - multilinearEval f S` over pairs `(T, A)` with
  -- `∅ ≠ A ⊆ T`.
  have hlhs : multilinearEval f (fun a => S a + z a) - multilinearEval f S =
      ∑ A ∈ Finset.univ.filter (· ≠ ∅),
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι => A ⊆ T),
          Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a) := by
    unfold multilinearEval
    rw [← Finset.sum_sub_distrib]
    have hterm (T : Finset ι) :
        Cslib.BitString.fourierCoeff f T * (∏ a ∈ T, (S a + z a)) -
          Cslib.BitString.fourierCoeff f T * (∏ a ∈ T, S a) =
        ∑ A ∈ T.powerset.filter (· ≠ ∅),
          Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a) := by
      have hprod := Finset.prod_add (s := T) S z
      rw [hprod]
      have hsplit : ∑ A ∈ T.powerset, (∏ a ∈ A, S a) * (∏ a ∈ T \ A, z a) =
          ∑ A ∈ T.powerset, (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a) := by
        refine Finset.sum_bij (fun A _ => T \ A)
          (fun A _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun A₁ h₁ A₂ h₂ heq => by
            have h1 := Finset.mem_powerset.mp h₁
            have h2 := Finset.mem_powerset.mp h₂
            rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq])
          (fun B hB => ⟨T \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩)
          (fun A hA => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)])
      rw [hsplit]
      have h0 : ∅ ∈ T.powerset := Finset.empty_mem_powerset T
      rw [← Finset.add_sum_erase _ _ h0, Finset.sdiff_empty, Finset.prod_empty, mul_one,
        mul_add, add_sub_cancel_left, Finset.mul_sum]
      have herase : T.powerset.erase ∅ = T.powerset.filter (· ≠ ∅) := by
        ext A; simp [and_comm]
      rw [herase]
      refine Finset.sum_congr rfl fun A _ => by ring
    simp_rw [hterm]
    have hexpand (T : Finset ι) :
        ∑ A ∈ T.powerset.filter (· ≠ ∅),
          Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a) =
        ∑ A ∈ Finset.univ.filter (· ≠ ∅),
          if A ⊆ T then
            Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a)
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext A; simp [and_comm]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_filter]
  -- Step 2: evaluate the RHS for each `A ≠ ∅`.
  rw [hlhs]
  have hrhs_inner (A : Finset ι) :
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ J : Finset ι,
        ∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
          (Cslib.BitString.fourierCoeff (fun w => f ((PartialAssignment.outside J y).fill w)) A *
            ∏ a ∈ A, (2 * z a)) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => A ⊆ T),
        Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a) := by
    have hy_sum (J : Finset ι) :
        ∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
          (Cslib.BitString.fourierCoeff (fun w => f ((PartialAssignment.outside J y).fill w)) A *
            ∏ a ∈ A, (2 * z a)) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
          Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) * (∏ a ∈ A, (2 * z a)) := by
      simp_rw [fourierCoeff_outside_fill]
      calc ∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
            ((∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
                Cslib.BitString.fourierCoeff f T * chi ℝ (T \ J) y) * ∏ a ∈ A, (2 * z a))
          = ∑ y : ι → Bool, ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
              Cslib.BitString.fourierCoeff f T *
                ((biasPMF (fun a => 2 * S a) h2S y).toReal * chi ℝ (T \ J) y) *
                ∏ a ∈ A, (2 * z a) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => by ring
        _ = ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
              Cslib.BitString.fourierCoeff f T *
                (∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal * chi ℝ (T \ J) y) *
                ∏ a ∈ A, (2 * z a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
              Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) *
                (∏ a ∈ A, (2 * z a)) := by
            refine Finset.sum_congr rfl fun T hT => ?_
            have hTJ : T ∩ J = A := (Finset.mem_filter.mp hT).2
            have hsdiff : T \ J = T \ A := by
              rw [← hTJ, Finset.sdiff_inter_self_left]
            rw [sum_biasPMF_mul_chi, hsdiff]
    simp_rw [hy_sum]
    have hswap :
        ∑ J : Finset ι,
          ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
            Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) * (∏ a ∈ A, (2 * z a)) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι => A ⊆ T),
          ((2 : ℝ) ^ (Fintype.card ι - T.card)) *
            (Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) *
              (∏ a ∈ A, (2 * z a))) := by
      have hite (J : Finset ι) :
          ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ∩ J = A),
            Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) * (∏ a ∈ A, (2 * z a)) =
          ∑ T : Finset ι,
            if T ∩ J = A then
              Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) * (∏ a ∈ A, (2 * z a))
            else 0 := by rw [← Finset.sum_filter]
      simp_rw [hite]
      rw [Finset.sum_comm]
      have htermT (T : Finset ι) :
          (∑ J : Finset ι, if T ∩ J = A then
            Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) * (∏ a ∈ A, (2 * z a))
            else 0) =
          if A ⊆ T then
            ((2 : ℝ) ^ (Fintype.card ι - T.card)) *
              (Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, (2 * S a)) *
                (∏ a ∈ A, (2 * z a)))
          else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hAT : A ⊆ T
        · rw [ite_eq_left hAT, card_filter_inter_eq T A hAT, Nat.cast_pow, Nat.cast_ofNat]
        · rw [ite_eq_right hAT]
          have hempty : (Finset.univ.filter fun J : Finset ι => T ∩ J = A) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro J _ heq; exact hAT (heq ▸ Finset.inter_subset_left)
          simp [hempty]
      simp_rw [htermT, ← Finset.sum_filter]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
    have hprodS : ∏ a ∈ T \ A, (2 * S a) = (2 : ℝ) ^ (T \ A).card * ∏ a ∈ T \ A, S a := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hprodZ : ∏ a ∈ A, (2 * z a) = (2 : ℝ) ^ A.card * ∏ a ∈ A, z a := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcard_sum : (T \ A).card + A.card = T.card := by
      rw [Finset.card_sdiff_of_subset hAT, Nat.sub_add_cancel (Finset.card_le_card hAT)]
    have hTle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) *
        ((2 : ℝ) ^ (T \ A).card * (2 : ℝ) ^ A.card) = (2 : ℝ) ^ Fintype.card ι := by
      rw [← pow_add, hcard_sum, ← pow_add, Nat.sub_add_cancel hTle]
    rw [hprodS, hprodZ]
    have h2ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
    calc ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((2 : ℝ) ^ (Fintype.card ι - T.card) *
          (Cslib.BitString.fourierCoeff f T * ((2 : ℝ) ^ (T \ A).card * ∏ a ∈ T \ A, S a) *
            ((2 : ℝ) ^ A.card * ∏ a ∈ A, z a)))
        = (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
            ((2 : ℝ) ^ (Fintype.card ι - T.card) * ((2 : ℝ) ^ (T \ A).card * (2 : ℝ) ^ A.card))) *
            (Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a)) := by ring
      _ = Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a) := by
          rw [hpow, inv_mul_cancel₀ h2ne, one_mul]
  calc ∑ A ∈ Finset.univ.filter (· ≠ ∅),
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι => A ⊆ T),
          Cslib.BitString.fourierCoeff f T * (∏ a ∈ T \ A, S a) * (∏ a ∈ A, z a)
      = ∑ A ∈ Finset.univ.filter (· ≠ ∅),
          ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ J : Finset ι,
            ∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
              (Cslib.BitString.fourierCoeff
                  (fun w => f ((PartialAssignment.outside J y).fill w)) A *
                ∏ a ∈ A, (2 * z a)) :=
        Finset.sum_congr rfl fun A _ => (hrhs_inner A).symm
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ J : Finset ι,
          ∑ y : ι → Bool, (biasPMF (fun a => 2 * S a) h2S y).toReal *
            ∑ A ∈ Finset.univ.filter (· ≠ ∅),
              Cslib.BitString.fourierCoeff
                  (fun w => f ((PartialAssignment.outside J y).fill w)) A *
                ∏ a ∈ A, (2 * z a) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm

end CslibFrontier.Foundations.BooleanAnalysis
