/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reed-Muller Bias Concentration and List-Decoding Bounds (BEHL / KLP)

Formalizes:
* `signBias`: the `±1` bias of a function `(ι → Bool) → ZMod 2`.
* `card_submodule_add_bias_ge_le`: Cauchy-Schwarz shift reduction reducing shifted bias
  `A + h` to unshifted bias `D` without additive loss.
* `card_lowDegree_one_add_bias_ge_le`: Parseval bound for random affine polynomials.
* `finrank_lowDegree_restrict_ge` and `exists_linearIndependent_eval_of_card_ge`:
  exact Wei-style lower bound `rmMinDim a (#S)` on the dimension of `lowDegree (ZMod 2) (Fin s) a`
  restricted to any subset `S : Finset (BitString s)`.
* `behl_bias_concentration`: Ben-Eliezer–Hod–Lovett exponential bias concentration for uniform
  random polynomials in `lowDegree (ZMod 2) (Fin k) r`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis.LowDegree

open Cslib Cslib.BitString
open Finset Module

/-! ### Signed Bias and Cauchy-Schwarz Shift Reduction -/

/-- The signed bias `𝔼_y [(-1)^(f y)]` of `f : (ι → Bool) → ZMod 2`. -/
@[expose] noncomputable def signBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ZMod 2) : ℝ :=
  (∑ y : ι → Bool, if f y = 1 then (-1 : ℝ) else 1) / (2 ^ Fintype.card ι : ℝ)

theorem signBias_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ZMod 2) :
    signBias f =
      (∑ y : ι → Bool, if f y = 1 then (-1 : ℝ) else 1) / (2 ^ Fintype.card ι : ℝ) := rfl

theorem abs_signBias_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ZMod 2) :
    |signBias f| ≤ 1 := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [signBias, abs_div, abs_of_pos hden]
  refine (div_le_one hden).mpr ?_
  calc
    |∑ y : ι → Bool, if f y = 1 then (-1 : ℝ) else 1|
      ≤ ∑ y : ι → Bool, |if f y = 1 then (-1 : ℝ) else 1| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _y : ι → Bool, (1 : ℝ) := Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    _ = (2 : ℝ) ^ Fintype.card ι := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool]

private lemma zmod2_val_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma signFactor_mul (a b : ZMod 2) :
    (if a + b = 1 then (-1 : ℝ) else 1) =
      (if a = 1 then (-1 : ℝ) else 1) * (if b = 1 then (-1 : ℝ) else 1) := by
  rcases zmod2_val_cases a with rfl | rfl <;> rcases zmod2_val_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · simp [show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma signBias_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ZMod 2) :
    signBias (fun y => h y + 1) = -signBias h := by
  simp only [signBias]
  rw [← neg_div]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy_cases : h y = 0 ∨ h y = 1 := by
    rcases zmod2_val_cases (h y) with h0 | h1 <;> [exact Or.inl h0; exact Or.inr h1]
  rcases hy_cases with hy | hy
  · simp [hy]
  · simp [hy, show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma card_submodule_add_bias_pos_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) ((ι → Bool) → ZMod 2)) [Fintype V]
    (h : (ι → Bool) → ZMod 2) {η : ℝ} (hη : 0 < η) :
    (#(Finset.univ.filter fun A : V => η ≤ signBias (A.1 + h)) : ℝ) ≤
      (2 / η ^ 2) * #(Finset.univ.filter fun D : V => η ^ 2 / 2 ≤ |signBias D.1|) := by
  classical
  let L : Finset V := Finset.univ.filter fun A : V => η ≤ signBias (A.1 + h)
  let Bad : Finset V := Finset.univ.filter fun D : V => η ^ 2 / 2 ≤ |signBias D.1|
  by_cases hL0 : L.card = 0
  · simp only [L] at hL0
    rw [hL0, Nat.cast_zero]
    positivity
  have hL_pos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
  let χ : ((ι → Bool) → ZMod 2) → (ι → Bool) → ℝ := fun f y => if f y = 1 then (-1 : ℝ) else 1
  have hS_le : (L.card : ℝ) * η ≤ ∑ A ∈ L, signBias (A.1 + h) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun A hA => (Finset.mem_filter.mp hA).2
  have hsum_eq : ∑ A ∈ L, signBias (A.1 + h) =
      (∑ y : ι → Bool, χ h y * ∑ A ∈ L, χ A.1 y) / (2 ^ Fintype.card ι : ℝ) := by
    simp only [signBias, χ]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Pi.add_apply, signFactor_mul, mul_comm]
  have hcs : (∑ y : ι → Bool, χ h y * ∑ A ∈ L, χ A.1 y) ^ 2 ≤
      (2 ^ Fintype.card ι : ℝ) * ∑ y : ι → Bool, (∑ A ∈ L, χ A.1 y) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ι → Bool)))
      (f := fun y => χ h y * ∑ A ∈ L, χ A.1 y)
    have hcard : (#(Finset.univ : Finset (ι → Bool)) : ℝ) = (2 ^ Fintype.card ι : ℝ) := by
      simp [Finset.card_univ, Fintype.card_bool]
    rw [hcard] at h1
    refine h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun y _ => ?_))
    rw [mul_pow]
    have hχ2 : χ h y ^ 2 = 1 := by simp only [χ]; split_ifs <;> norm_num
    rw [hχ2, one_mul]
  have h2pow_pos : (0 : ℝ) < (2 ^ Fintype.card ι : ℝ) := by positivity
  have hsq_le : ((L.card : ℝ) * η) ^ 2 ≤
      (∑ y : ι → Bool, (∑ A ∈ L, χ A.1 y) ^ 2) / (2 ^ Fintype.card ι : ℝ) := by
    have hpos_lhs : 0 ≤ (L.card : ℝ) * η := mul_nonneg hL_pos.le hη.le
    have hsq1 : ((L.card : ℝ) * η) ^ 2 ≤ (∑ A ∈ L, signBias (A.1 + h)) ^ 2 :=
      pow_le_pow_left₀ hpos_lhs hS_le 2
    rw [hsum_eq, div_pow] at hsq1
    refine hsq1.trans ?_
    rw [div_le_div_iff₀ (pow_pos h2pow_pos 2) h2pow_pos]
    calc
      (∑ y : ι → Bool, χ h y * ∑ A ∈ L, χ A.1 y) ^ 2 * (2 : ℝ) ^ Fintype.card ι
        ≤ ((2 ^ Fintype.card ι : ℝ) * ∑ y : ι → Bool, (∑ A ∈ L, χ A.1 y) ^ 2) *
            (2 : ℝ) ^ Fintype.card ι := mul_le_mul_of_nonneg_right hcs h2pow_pos.le
      _ = (∑ y : ι → Bool, (∑ A ∈ L, χ A.1 y) ^ 2) * ((2 : ℝ) ^ Fintype.card ι) ^ 2 := by ring
  have hexpand : (∑ y : ι → Bool, (∑ A ∈ L, χ A.1 y) ^ 2) / (2 ^ Fintype.card ι : ℝ) =
      ∑ A₁ ∈ L, ∑ A₂ ∈ L, signBias (A₁.1 + A₂.1) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, signBias, χ]
    simp_rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A₂ _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.add_apply, signFactor_mul, mul_comm]
  rw [hexpand] at hsq_le
  have hbad_count : ∀ A₁ : V,
      (∑ A₂ ∈ L, if A₁ + A₂ ∈ Bad then (1 : ℝ) else 0) ≤ (Bad.card : ℝ) := by
    intro A₁
    have hsub : (L.filter fun A₂ => A₁ + A₂ ∈ Bad).image (fun A₂ => A₁ + A₂) ⊆ Bad := by
      intro D hD
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hD
      exact (Finset.mem_filter.mp hA₂).2
    have hinj : Function.Injective (fun A₂ : V => A₁ + A₂) := add_right_injective A₁
    have hcard : (L.filter fun A₂ => A₁ + A₂ ∈ Bad).card ≤ Bad.card := by
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub
    have hsum : (∑ A₂ ∈ L, if A₁ + A₂ ∈ Bad then (1 : ℝ) else 0) =
        ((L.filter fun A₂ => A₁ + A₂ ∈ Bad).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum]
    exact_mod_cast hcard
  have hsplit_pair : ∑ A₁ ∈ L, ∑ A₂ ∈ L, signBias (A₁.1 + A₂.1) ≤
      (L.card : ℝ) ^ 2 * (η ^ 2 / 2) + (L.card : ℝ) * (Bad.card : ℝ) := by
    calc
      ∑ A₁ ∈ L, ∑ A₂ ∈ L, signBias (A₁.1 + A₂.1)
        ≤ ∑ A₁ ∈ L, ∑ A₂ ∈ L,
            ((if A₁ + A₂ ∈ Bad then (1 : ℝ) else 0) + η ^ 2 / 2) := by
          refine Finset.sum_le_sum fun A₁ _ => Finset.sum_le_sum fun A₂ _ => ?_
          by_cases hbad : A₁ + A₂ ∈ Bad
          · simp only [hbad, ↓reduceIte]
            have hb1 : signBias (A₁.1 + A₂.1) ≤ 1 := (le_abs_self _).trans (abs_signBias_le_one _)
            linarith [sq_nonneg η]
          · simp only [hbad, ↓reduceIte, zero_add]
            have hnb : ¬ η ^ 2 / 2 ≤ |signBias (A₁ + A₂).1| := fun hm =>
              hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact (le_abs_self _).trans (not_le.mp hnb).le
      _ = (∑ A₁ ∈ L, ∑ A₂ ∈ L, if A₁ + A₂ ∈ Bad then (1 : ℝ) else 0) +
            (L.card : ℝ) ^ 2 * (η ^ 2 / 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (L.card : ℝ) * (Bad.card : ℝ) + (L.card : ℝ) ^ 2 * (η ^ 2 / 2) := by
          gcongr
          calc
            ∑ A₁ ∈ L, ∑ A₂ ∈ L, (if A₁ + A₂ ∈ Bad then (1 : ℝ) else 0)
              ≤ ∑ _A₁ ∈ L, (Bad.card : ℝ) := Finset.sum_le_sum fun A₁ _ => hbad_count A₁
            _ = (L.card : ℝ) * (Bad.card : ℝ) := by simp [nsmul_eq_mul]
      _ = (L.card : ℝ) ^ 2 * (η ^ 2 / 2) + (L.card : ℝ) * (Bad.card : ℝ) := add_comm _ _
  have hmain : (L.card : ℝ) ^ 2 * (η ^ 2 / 2) ≤ (L.card : ℝ) * (Bad.card : ℝ) := by
    have h1 := hsq_le.trans hsplit_pair
    linarith [show ((L.card : ℝ) * η) ^ 2 = 2 * ((L.card : ℝ) ^ 2 * (η ^ 2 / 2)) by ring]
  have hη2 : 0 < η ^ 2 / 2 := by positivity
  have hcancel : (L.card : ℝ) * (η ^ 2 / 2) ≤ (Bad.card : ℝ) := by
    nlinarith
  rw [show (2 / η ^ 2) * (Bad.card : ℝ) = (Bad.card : ℝ) / (η ^ 2 / 2) by field_simp]
  exact (le_div_iff₀ hη2).mpr hcancel

/-- **Cauchy-Schwarz shift reduction**: counting elements `A ∈ V` where `A + h` has bias `≥ η`
reduces to counting elements `D ∈ V` with unshifted bias `≥ η² / 2`. -/
theorem card_submodule_add_bias_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) ((ι → Bool) → ZMod 2)) [Fintype V]
    (h : (ι → Bool) → ZMod 2) {η : ℝ} (hη : 0 < η) :
    (#(Finset.univ.filter fun A : V => η ≤ |signBias (A.1 + h)|) : ℝ) ≤
      (4 / η ^ 2) * #(Finset.univ.filter fun D : V => η ^ 2 / 2 ≤ |signBias D.1|) := by
  classical
  let L_all := Finset.univ.filter fun A : V => η ≤ |signBias (A.1 + h)|
  let L_pos := Finset.univ.filter fun A : V => η ≤ signBias (A.1 + h)
  let L_neg := Finset.univ.filter fun A : V => η ≤ signBias (A.1 + fun y => h y + 1)
  have hsub : L_all ⊆ L_pos ∪ L_neg := by
    intro A hA
    rw [Finset.mem_union]
    have hmem := (Finset.mem_filter.mp hA).2
    have hneg_eq : (A.1 + fun y => h y + 1) = fun y => (A.1 + h) y + 1 := by
      funext y; simp only [Pi.add_apply]; ring
    rcases le_abs.mp hmem with hp | hn
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [hneg_eq, signBias_add_one]
      exact hn
  have hcard_le : (L_all.card : ℝ) ≤ (L_pos.card : ℝ) + (L_neg.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : (L_pos.card : ℝ) ≤ _ := card_submodule_add_bias_pos_ge_le V h hη
  have h2 : (L_neg.card : ℝ) ≤ _ := card_submodule_add_bias_pos_ge_le V (fun y => h y + 1) hη
  rw [show (4 / η ^ 2) * (#(Finset.univ.filter fun D : V => η ^ 2 / 2 ≤ |signBias D.1|) : ℝ) =
      (2 / η ^ 2) * (#(Finset.univ.filter fun D : V => η ^ 2 / 2 ≤ |signBias D.1|) : ℝ) +
      (2 / η ^ 2) * (#(Finset.univ.filter fun D : V => η ^ 2 / 2 ≤ |signBias D.1|) : ℝ) by ring]
  exact hcard_le.trans (add_le_add h1 h2)

/-! ### Base Case `r = 1` via Parseval's Identity -/

private lemma zmod2_sum_eq_parityOn {α : Type*} (S : Finset α) (x : α → Bool) :
    ∑ i ∈ S, bitVal (ZMod 2) (x i) = if parityOn S x then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [parityOn_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, parityOn_insert ha, ih]
    cases x a <;> cases parityOn S x <;> simp [bitVal, show (1 : ZMod 2) + 1 = 0 from rfl]

private lemma zmod2_sum_decide_odd {α : Type*} (S : Finset α) (x : α → Bool) :
    (∑ i ∈ S, bitVal (ZMod 2) (x i) = 1 ↔ (-1 : ℝ) ^ (parityOn S x).toNat = -1) ∧
      (∑ i ∈ S, bitVal (ZMod 2) (x i) = 0 ↔ (-1 : ℝ) ^ (parityOn S x).toNat = 1) := by
  rw [zmod2_sum_eq_parityOn]
  cases parityOn S x
  · simp
    norm_num
  · simp
    norm_num

/-- Parseval bound for random degree-`≤ 1` polynomials shifted by any function `h`. -/
theorem card_lowDegree_one_add_bias_ge_le (k : ℕ) (h : BitString k → ZMod 2)
    [Fintype (lowDegree (ZMod 2) (Fin k) 1)] {η : ℝ} (hη : 0 < η) :
    (#(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) 1 => η ≤ |signBias (h + P.1)|) : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin k) 1) : ℝ) ≤
      1 / (η ^ 2 * (2 ^ k : ℝ)) := by
  classical
  let fB : BitString k → Bool := fun y => decide (h y = 1)
  let fR : BitString k → ℝ := fun y => signVal (fB y)
  have hfR_eq (y : BitString k) : fR y = if h y = 1 then (-1 : ℝ) else 1 := by
    simp only [fR, fB]
    by_cases hy : h y = 1
    · simp [hy, signVal]
    · simp [hy, signVal]
  have hf_sq : ∑ S : Finset (Fin k), fourierCoeff fR S ^ 2 = 1 :=
    sum_fourierCoeff_sq_signVal fB
  let P_of : ZMod 2 × Finset (Fin k) → lowDegree (ZMod 2) (Fin k) 1 := fun ⟨c, S⟩ =>
    ⟨fun y => c + ∑ i ∈ S, bitVal (ZMod 2) (y i), by
      refine Submodule.add_mem _ (const_mem_lowDegree 1 c) ?_
      have hsum : (fun y : BitString k => ∑ i ∈ S, bitVal (ZMod 2) (y i)) =
          ∑ i ∈ S, fun y : BitString k => bitVal (ZMod 2) (y i) := by
        funext y; simp [Finset.sum_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => bitVal_mem_lowDegree i⟩
  have hP_surj : Function.Surjective P_of := by
    intro ⟨g, hg⟩
    have hg_ind : ∀ g : BitString k → ZMod 2, g ∈ lowDegree (ZMod 2) (Fin k) 1 →
        ∃ c : ZMod 2, ∃ S : Finset (Fin k),
          g = fun y => c + ∑ i ∈ S, bitVal (ZMod 2) (y i) := by
      intro g hg
      rw [lowDegree] at hg
      induction hg using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨T, hT, rfl⟩ := hu
        by_cases hT0 : T = ∅
        · refine ⟨1, ∅, ?_⟩
          subst hT0; funext y; simp [monomial]
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
          have hT_eq : T = {i} := by
            ext j; constructor
            · intro hj
              have hle : #({i, j} : Finset (Fin k)) ≤ #T := Finset.card_le_card (by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption)
              by_contra hne
              have hij : i ≠ j := fun h => hne (by simp [h])
              rw [Finset.card_pair hij] at hle
              rw [Set.mem_ofPred_eq] at hT
              omega
            · intro hj; simp only [Finset.mem_singleton] at hj; exact hj ▸ hi
          refine ⟨0, {i}, ?_⟩
          subst hT_eq; funext y; simp [monomial]
      | zero => exact ⟨0, ∅, funext fun _ => by simp⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        obtain ⟨c₁, S₁, rfl⟩ := ih₁
        obtain ⟨c₂, S₂, rfl⟩ := ih₂
        refine ⟨c₁ + c₂, symmDiff S₁ S₂, funext fun y => ?_⟩
        have hsd : ∑ i ∈ symmDiff S₁ S₂, bitVal (ZMod 2) (y i) =
            (∑ i ∈ S₁, bitVal (ZMod 2) (y i)) + ∑ i ∈ S₂, bitVal (ZMod 2) (y i) := by
          have hs1 : ∑ i ∈ S₁, bitVal (ZMod 2) (y i) =
              ∑ i ∈ S₁ \ S₂, bitVal (ZMod 2) (y i) + ∑ i ∈ S₁ ∩ S₂, bitVal (ZMod 2) (y i) := by
            conv_lhs => rw [← Finset.sdiff_union_inter S₁ S₂]
            exact Finset.sum_union (Finset.disjoint_sdiff_inter S₁ S₂)
          have hs2 : ∑ i ∈ S₂, bitVal (ZMod 2) (y i) =
              ∑ i ∈ S₂ \ S₁, bitVal (ZMod 2) (y i) + ∑ i ∈ S₁ ∩ S₂, bitVal (ZMod 2) (y i) := by
            conv_lhs => rw [← Finset.sdiff_union_inter S₂ S₁, Finset.inter_comm]
            exact Finset.sum_union
              (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S₂ S₁)
          rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, hs1, hs2]
          have h2 : ∑ i ∈ S₁ ∩ S₂, bitVal (ZMod 2) (y i) +
              ∑ i ∈ S₁ ∩ S₂, bitVal (ZMod 2) (y i) = 0 := by
            rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
          calc
            ∑ i ∈ S₁ \ S₂, bitVal (ZMod 2) (y i) + ∑ i ∈ S₂ \ S₁, bitVal (ZMod 2) (y i)
              = (∑ i ∈ S₁ \ S₂, bitVal (ZMod 2) (y i) + ∑ i ∈ S₂ \ S₁, bitVal (ZMod 2) (y i)) +
                  (∑ i ∈ S₁ ∩ S₂, bitVal (ZMod 2) (y i) +
                    ∑ i ∈ S₁ ∩ S₂, bitVal (ZMod 2) (y i)) := by rw [h2, add_zero]
            _ = _ := by ring
        rw [Pi.add_apply, hsd]; ring
      | smul a u _ ih =>
        obtain ⟨c, S, rfl⟩ := ih
        rcases zmod2_val_cases a with rfl | rfl
        · exact ⟨0, ∅, by rw [zero_smul]; funext _; simp⟩
        · exact ⟨c, S, by rw [one_smul]⟩
    obtain ⟨c, S, hcs⟩ := hg_ind g hg
    exact ⟨⟨c, S⟩, Subtype.ext hcs.symm⟩
  have hP_inj : Function.Injective P_of := by
    rintro ⟨c₁, S₁⟩ ⟨c₂, S₂⟩ heq
    have hfun : (fun y : BitString k => c₁ + ∑ i ∈ S₁, bitVal (ZMod 2) (y i)) =
        (fun y => c₂ + ∑ i ∈ S₂, bitVal (ZMod 2) (y i)) := congrArg Subtype.val heq
    have h0 := congrFun hfun 0
    have hz0 (T : Finset (Fin k)) : ∑ i ∈ T, bitVal (ZMod 2) ((0 : BitString k) i) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [hz0 S₁, hz0 S₂, add_zero, add_zero] at h0
    subst h0
    have hS : S₁ = S₂ := by
      ext i
      let ei : BitString k := fun j => decide (j = i)
      have hei := congrFun hfun ei
      simp only [ei, add_left_cancel_iff] at hei
      have hsum_ei (T : Finset (Fin k)) :
          ∑ j ∈ T, bitVal (ZMod 2) (decide (j = i)) = if i ∈ T then 1 else 0 := by
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceIte]
          rw [← Finset.add_sum_erase T _ hi]
          have hz : ∑ j ∈ T.erase i, bitVal (ZMod 2) (decide (j = i)) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_erase.mp hj).1, bitVal]
          rw [hz, add_zero]
          simp [bitVal]
        · simp only [hi, ↓reduceIte]
          exact Finset.sum_eq_zero fun j hj => by
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            simp [hne, bitVal]
      rw [hsum_ei S₁, hsum_ei S₂] at hei
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all
    subst hS; rfl
  let eqv : ZMod 2 × Finset (Fin k) ≃ lowDegree (ZMod 2) (Fin k) 1 :=
    Equiv.ofBijective P_of ⟨hP_inj, hP_surj⟩
  have hcard_V : Fintype.card (lowDegree (ZMod 2) (Fin k) 1) = 2 * 2 ^ k := by
    rw [← Fintype.card_congr eqv, Fintype.card_prod, ZMod.card 2, Fintype.card_finset,
      Fintype.card_fin]
  have hbias_eq (c : ZMod 2) (S : Finset (Fin k)) :
      |signBias (h + (P_of ⟨c, S⟩).1)| = |fourierCoeff fR S| := by
    have heq_f : signBias (h + (P_of ⟨c, S⟩).1) =
        (if c = 0 then (1 : ℝ) else -1) * fourierCoeff fR S := by
      rw [signBias, fourierCoeff, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul,
        div_eq_inv_mul]
      have hcard_k : (Fintype.card (Fin k → Bool) : ℝ) = (2 ^ k : ℝ) := by
        simp [Fintype.card_bool]
      have hcard_bs : Fintype.card (Fin k) = k := Fintype.card_fin k
      rw [hcard_k, hcard_bs]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hchi : chi ℝ S y = (-1 : ℝ) ^ (parityOn S y).toNat :=
        chi_eq_neg_one_pow_parityOn S y
      have hval_sum := zmod2_sum_decide_odd S y
      have hps : (if ∑ i ∈ S, bitVal (ZMod 2) (y i) = 1 then (-1 : ℝ) else 1) = chi ℝ S y := by
        rw [hchi]
        by_cases hs : ∑ i ∈ S, bitVal (ZMod 2) (y i) = 1
        · simp only [hs, ↓reduceIte]; exact (hval_sum.1.mp hs).symm
        · have hs0 : ∑ i ∈ S, bitVal (ZMod 2) (y i) = 0 := by
            rcases zmod2_val_cases (∑ i ∈ S, bitVal (ZMod 2) (y i)) with h0 | h1
            · exact h0
            · exact absurd h1 hs
          simp only [hs, ↓reduceIte]; exact (hval_sum.2.mp hs0).symm
      have hc_sign : (if c = 1 then (-1 : ℝ) else 1) = if c = 0 then (1 : ℝ) else -1 := by
        rcases zmod2_val_cases c with rfl | rfl <;> simp
      have hprod_mul : (if (h + (P_of ⟨c, S⟩).1) y = 1 then (-1 : ℝ) else 1) =
          (if c = 0 then (1 : ℝ) else -1) * (fR y * chi ℝ S y) := by
        change (if h y + (c + ∑ i ∈ S, bitVal (ZMod 2) (y i)) = 1 then (-1 : ℝ) else 1) = _
        rw [signFactor_mul, signFactor_mul, hps, hc_sign, hfR_eq]
        ring
      rw [hprod_mul]
      ring
    rw [heq_f, abs_mul]
    split_ifs <;> simp
  have hcount_S : (#(Finset.univ.filter fun S : Finset (Fin k) => η ≤ |fourierCoeff fR S|) : ℝ) ≤
      1 / η ^ 2 := by
    let T := Finset.univ.filter fun S : Finset (Fin k) => η ≤ |fourierCoeff fR S|
    have hsum_le : (T.card : ℝ) * η ^ 2 ≤ ∑ S : Finset (Fin k), fourierCoeff fR S ^ 2 := by
      calc
        (T.card : ℝ) * η ^ 2 = ∑ _S ∈ T, η ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ S ∈ T, fourierCoeff fR S ^ 2 := Finset.sum_le_sum fun S hS => by
            have := (Finset.mem_filter.mp hS).2
            rw [← sq_abs (fourierCoeff fR S)]
            exact pow_le_pow_left₀ hη.le this 2
        _ ≤ ∑ S : Finset (Fin k), fourierCoeff fR S ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [hf_sq] at hsum_le
    exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr hsum_le
  have hcard_filter :
      #(Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) 1 => η ≤ |signBias (h + P.1)|) =
        2 * #(Finset.univ.filter fun S : Finset (Fin k) => η ≤ |fourierCoeff fR S|) := by
    let FL := Finset.univ.filter fun P : lowDegree (ZMod 2) (Fin k) 1 => η ≤ |signBias (h + P.1)|
    let FR := (Finset.univ : Finset (ZMod 2)) ×ˢ
      (Finset.univ.filter fun S : Finset (Fin k) => η ≤ |fourierCoeff fR S|)
    have heq_card : FL.card = FR.card := by
      refine Finset.card_nbij (fun P => (eqv.symm P)) ?_ ?_ ?_
      · intro P hP
        have h1 := (Finset.mem_filter.mp hP).2
        have hP_eq : P = P_of (eqv.symm P) := (eqv.apply_symm_apply P).symm
        rw [hP_eq, hbias_eq] at h1
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h1⟩⟩
      · intro a _ b _ heq; exact eqv.symm.injective heq
      · intro ⟨c, S⟩ hcs
        have hS := (Finset.mem_filter.mp (Finset.mem_product.mp hcs).2).2
        refine ⟨P_of ⟨c, S⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hbias_eq]; exact hS
        · exact eqv.symm_apply_apply ⟨c, S⟩
    rw [heq_card, Finset.card_product, Finset.card_univ, ZMod.card 2]
  rw [hcard_filter, hcard_V, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (2 : ℝ) * (#(Finset.univ.filter fun S : Finset (Fin k) => η ≤ |fourierCoeff fR S|) : ℝ) /
        (2 * (2 ^ k : ℝ))
      = (#(Finset.univ.filter fun S : Finset (Fin k) => η ≤ |fourierCoeff fR S|) : ℝ) /
          (2 ^ k : ℝ) := by field_simp
    _ ≤ (1 / η ^ 2) / (2 ^ k : ℝ) := by gcongr
    _ = 1 / (η ^ 2 * (2 ^ k : ℝ)) := by rw [div_div]

/-! ### Reed-Muller Restriction Dimension Theorem (Wei Lower Bound) -/

/-- Binomial sum `∑_{i ≤ a} C(m, i)` for integer `a`, returning `0` when `a < 0`. -/
@[expose] def sumChoose (m : ℕ) (a : ℤ) : ℕ :=
  if a < 0 then 0 else ∑ i ∈ Finset.range (a.toNat + 1), m.choose i

theorem sumChoose_eq (m : ℕ) (a : ℤ) :
    sumChoose m a = if a < 0 then 0 else ∑ i ∈ Finset.range (a.toNat + 1), m.choose i := rfl

theorem sumChoose_neg (m : ℕ) {a : ℤ} (ha : a < 0) : sumChoose m a = 0 := by
  simp [sumChoose, ha]

theorem sumChoose_zero (m : ℕ) : sumChoose m 0 = 1 := by
  simp [sumChoose]

theorem sumChoose_one (m : ℕ) : sumChoose m 1 = 1 + m := by
  simp [sumChoose, Finset.sum_range_succ]

theorem sumChoose_mono_right (m : ℕ) {a b : ℤ} (hab : a ≤ b) :
    sumChoose m a ≤ sumChoose m b := by
  by_cases ha : a < 0
  · simp [sumChoose, ha]
  · have hb : ¬b < 0 := by omega
    simp only [sumChoose, ha, hb, ↓reduceIte]
    refine Finset.sum_le_sum_of_subset (Finset.range_mono ?_)
    omega

theorem sumChoose_succ (m : ℕ) (a : ℤ) :
    sumChoose (m + 1) a = sumChoose m a + sumChoose m (a - 1) := by
  by_cases ha : a < 0
  · have ha1 : a - 1 < 0 := by omega
    simp [sumChoose, ha, ha1]
  · by_cases ha0 : a = 0
    · subst ha0; simp [sumChoose]
    · have ha_pos : 0 < a := by omega
      have ha1_nonneg : ¬a - 1 < 0 := by omega
      simp only [sumChoose, ha, ha1_nonneg, ↓reduceIte]
      have hk : a.toNat = (a - 1).toNat + 1 := by omega
      rw [hk, Finset.sum_range_succ' (fun i => (m + 1).choose i), Nat.choose_zero_right]
      simp_rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      rw [Finset.sum_add_distrib, ← hk]
      have h1 : 1 + ∑ x ∈ Finset.range a.toNat, m.choose (x + 1) =
          ∑ x ∈ Finset.range (a.toNat + 1), m.choose x := by
        rw [Finset.sum_range_succ' (fun i => m.choose i), Nat.choose_zero_right, add_comm]
      linarith

theorem sumChoose_mono_left {m n : ℕ} (hmn : m ≤ n) (a : ℤ) :
    sumChoose m a ≤ sumChoose n a := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih => exact ih.trans (by rw [sumChoose_succ]; exact Nat.le_add_right _ _)

private lemma sumChoose_sub_pred (m : ℕ) (a : ℤ) :
    sumChoose m a - sumChoose m (a - 1) = if a < 0 then 0 else m.choose a.toNat := by
  by_cases ha : a < 0
  · have ha1 : a - 1 < 0 := by omega
    simp [sumChoose, ha, ha1]
  · by_cases ha0 : a = 0
    · subst ha0; simp [sumChoose]
    · have ha1 : ¬a - 1 < 0 := by omega
      simp only [sumChoose, ha, ha1, ↓reduceIte]
      have hk : a.toNat = (a - 1).toNat + 1 := by omega
      rw [hk, Finset.sum_range_succ, Nat.add_sub_cancel_left]

private lemma sumChoose_card_filter (s a : ℕ) :
    sumChoose s (a : ℤ) = #{S : Finset (Fin s) | #S ≤ a} := by
  simp only [sumChoose, show ¬(a : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast]
  have hpart : (Finset.univ.filter fun S : Finset (Fin s) => #S ≤ a) =
      (Finset.range (a + 1)).biUnion fun i => Finset.powersetCard i Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, subset_univ]
    exact ⟨fun h => ⟨#S, Nat.lt_succ_of_le h, rfl⟩, fun ⟨i, hi, heq⟩ => heq ▸ Nat.le_of_lt_succ hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have := (Finset.mem_powersetCard.mp hSi).2
    have := (Finset.mem_powersetCard.mp hSj).2
    omega

/-- Minimum dimension of `RM(a, s)` restricted to any subset of size `N`. -/
@[expose] def rmMinDim (a : ℤ) (N : ℕ) : ℕ :=
  if N = 0 then 0 else sumChoose (Nat.log 2 N) a + rmMinDim (a - 1) (N - 2 ^ Nat.log 2 N)
termination_by N
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero (by assumption)) (Nat.pow_pos (by omega))

private lemma rmMinDim_zero_right (a : ℤ) : rmMinDim a 0 = 0 := by
  rw [rmMinDim]; simp

private lemma rmMinDim_neg {a : ℤ} (ha : a < 0) (N : ℕ) : rmMinDim a N = 0 := by
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases hN : N = 0
    · subst hN; exact rmMinDim_zero_right a
    · rw [rmMinDim]
      simp only [hN, ↓reduceIte, sumChoose_neg _ ha, zero_add]
      have hlt : N - 2 ^ Nat.log 2 N < N := Nat.sub_lt (Nat.pos_of_ne_zero hN) (by positivity)
      exact ih _ hlt (by omega)

private lemma rmMinDim_zero_left {N : ℕ} (hN : 0 < N) : rmMinDim 0 N = 1 := by
  rw [rmMinDim]
  simp only [hN.ne', ↓reduceIte, sumChoose_zero]
  rw [rmMinDim_neg (by omega), add_zero]

private lemma rmMinDim_two_pow (m : ℕ) (a : ℤ) : rmMinDim a (2 ^ m) = sumChoose m a := by
  have hne : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  rw [rmMinDim]
  simp only [hne, ↓reduceIte]
  rw [Nat.log_pow (by omega), Nat.sub_self, rmMinDim_zero_right, add_zero]

private lemma rmMinDim_eq_add {N m : ℕ} (a : ℤ) (h1 : 2 ^ m ≤ N) (h2 : N < 2 ^ (m + 1)) :
    rmMinDim a N = sumChoose m a + rmMinDim (a - 1) (N - 2 ^ m) := by
  have h2pos : 0 < 2 ^ m := by positivity
  have hN0 : N ≠ 0 := by omega
  have hlog : Nat.log 2 N = m := (Nat.log_eq_iff (by omega)).mpr ⟨h1, h2⟩
  rw [rmMinDim]
  simp only [hN0, ↓reduceIte, hlog]

private lemma rmMinDim_mono_left {a b : ℤ} (hab : a ≤ b) (N : ℕ) :
    rmMinDim a N ≤ rmMinDim b N := by
  induction N using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
    by_cases hN : N = 0
    · subst hN; simp [rmMinDim_zero_right]
    · conv_lhs => rw [rmMinDim]; simp only [hN, ↓reduceIte]
      conv_rhs => rw [rmMinDim]; simp only [hN, ↓reduceIte]
      have hlt : N - 2 ^ Nat.log 2 N < N := Nat.sub_lt (Nat.pos_of_ne_zero hN) (by positivity)
      exact Nat.add_le_add (sumChoose_mono_right _ hab) (ih _ hlt (by omega))

private lemma rmMinDim_diff_le_choose (k : ℕ) (b : ℤ) (N : ℕ) (hN : N ≤ 2 ^ k) :
    rmMinDim b N - rmMinDim (b - 1) N ≤ if b < 0 then 0 else k.choose b.toNat := by
  induction k generalizing b N with
  | zero =>
    rw [pow_zero] at hN
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
    · simp [rmMinDim_zero_right]
    · rw [show (1 : ℕ) = 2 ^ 0 from rfl, rmMinDim_two_pow, rmMinDim_two_pow, sumChoose_sub_pred]
  | succ k ih =>
    rcases eq_or_lt_of_le hN with rfl | hlt
    · rw [rmMinDim_two_pow, rmMinDim_two_pow, sumChoose_sub_pred]
    · by_cases hhalf : N < 2 ^ k
      · refine (ih b N hhalf.le).trans ?_
        split_ifs
        · exact le_rfl
        · exact (Nat.choose_le_succ k b.toNat).trans_eq rfl
      · push Not at hhalf
        rw [rmMinDim_eq_add b hhalf hlt, rmMinDim_eq_add (b - 1) hhalf hlt]
        have hm1 : rmMinDim (b - 1) (N - 2 ^ k) ≤ rmMinDim b (N - 2 ^ k) :=
          rmMinDim_mono_left (by omega) _
        have hm2 : rmMinDim (b - 2) (N - 2 ^ k) ≤ rmMinDim (b - 1) (N - 2 ^ k) :=
          rmMinDim_mono_left (by omega) _
        have hsc : sumChoose k (b - 1) ≤ sumChoose k b := sumChoose_mono_right k (by omega)
        have hdiff_eq : (sumChoose k b + rmMinDim (b - 1) (N - 2 ^ k)) -
            (sumChoose k (b - 1) + rmMinDim (b - 2) (N - 2 ^ k)) =
            (sumChoose k b - sumChoose k (b - 1)) +
              (rmMinDim (b - 1) (N - 2 ^ k) - rmMinDim (b - 2) (N - 2 ^ k)) := by
          omega
        rw [show b - 1 - 1 = b - 2 by omega, hdiff_eq, sumChoose_sub_pred]
        have hR : N - 2 ^ k ≤ 2 ^ k := by rw [pow_succ'] at hlt; omega
        have ihR := ih (b - 1) (N - 2 ^ k) hR
        rw [show b - 1 - 1 = b - 2 by omega] at ihR
        by_cases hb : b < 0
        · have hb1 : b - 1 < 0 := by omega
          have hb2 : b - 2 < 0 := by omega
          rw [rmMinDim_neg hb1, rmMinDim_neg hb2]
          simp [hb]
        · by_cases hb0 : b = 0
          · subst hb0
            have hneg1 : rmMinDim (-1 : ℤ) (N - 2 ^ k) = 0 := rmMinDim_neg (by omega) _
            have hneg2 : rmMinDim (-2 : ℤ) (N - 2 ^ k) = 0 := rmMinDim_neg (by omega) _
            simp [hneg1, hneg2]
          · have hb1 : ¬b - 1 < 0 := by omega
            simp only [hb, hb1, ↓reduceIte] at ihR ⊢
            have hbk : b.toNat = (b - 1).toNat + 1 := by omega
            rw [hbk, Nat.choose_succ_succ, Nat.succ_eq_add_one]
            omega

private lemma rmMinDim_diff_mono (b : ℤ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    rmMinDim b N₁ - rmMinDim (b - 1) N₁ ≤ rmMinDim b N₂ - rmMinDim (b - 1) N₂ := by
  induction N₂ using Nat.strong_induction_on generalizing b N₁ with
  | ind N₂ ih =>
    by_cases h1 : N₁ = 0
    · subst h1; simp [rmMinDim_zero_right]
    have h2 : N₂ ≠ 0 := by omega
    let m := Nat.log 2 N₂
    have h2_ge : 2 ^ m ≤ N₂ := Nat.pow_log_le_self 2 h2
    have h2_lt : N₂ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) N₂
    rw [rmMinDim_eq_add b h2_ge h2_lt, rmMinDim_eq_add (b - 1) h2_ge h2_lt]
    have hm1 : rmMinDim (b - 1) (N₂ - 2 ^ m) ≤ rmMinDim b (N₂ - 2 ^ m) :=
      rmMinDim_mono_left (by omega) _
    have hm2 : rmMinDim (b - 2) (N₂ - 2 ^ m) ≤ rmMinDim (b - 1) (N₂ - 2 ^ m) :=
      rmMinDim_mono_left (by omega) _
    have hsc : sumChoose m (b - 1) ≤ sumChoose m b := sumChoose_mono_right m (by omega)
    have hdiff2 : (sumChoose m b + rmMinDim (b - 1) (N₂ - 2 ^ m)) -
        (sumChoose m (b - 1) + rmMinDim (b - 2) (N₂ - 2 ^ m)) =
        (sumChoose m b - sumChoose m (b - 1)) +
          (rmMinDim (b - 1) (N₂ - 2 ^ m) - rmMinDim (b - 2) (N₂ - 2 ^ m)) := by omega
    rw [show b - 1 - 1 = b - 2 by omega, hdiff2]
    by_cases h1_lt : N₁ ≤ 2 ^ m
    · have hle := (rmMinDim_diff_le_choose m b N₁ h1_lt).trans_eq (sumChoose_sub_pred m b).symm
      omega
    · push Not at h1_lt
      have h1_ge : 2 ^ m ≤ N₁ := h1_lt.le
      have h1_lt2 : N₁ < 2 ^ (m + 1) := lt_of_le_of_lt hN h2_lt
      rw [rmMinDim_eq_add b h1_ge h1_lt2, rmMinDim_eq_add (b - 1) h1_ge h1_lt2]
      have hn1 : rmMinDim (b - 1) (N₁ - 2 ^ m) ≤ rmMinDim b (N₁ - 2 ^ m) :=
        rmMinDim_mono_left (by omega) _
      have hn2 : rmMinDim (b - 2) (N₁ - 2 ^ m) ≤ rmMinDim (b - 1) (N₁ - 2 ^ m) :=
        rmMinDim_mono_left (by omega) _
      have hdiff1 : (sumChoose m b + rmMinDim (b - 1) (N₁ - 2 ^ m)) -
          (sumChoose m (b - 1) + rmMinDim (b - 2) (N₁ - 2 ^ m)) =
          (sumChoose m b - sumChoose m (b - 1)) +
            (rmMinDim (b - 1) (N₁ - 2 ^ m) - rmMinDim (b - 2) (N₁ - 2 ^ m)) := by omega
      rw [show b - 1 - 1 = b - 2 by omega, hdiff1]
      have hlt2 : N₂ - 2 ^ m < N₂ := by
        have : 0 < 2 ^ m := by positivity
        omega
      have ihR := ih (N₂ - 2 ^ m) hlt2 (b - 1) (N₁ := N₁ - 2 ^ m) (by omega)
      rw [show b - 1 - 1 = b - 2 by omega] at ihR
      omega

private lemma rmMinDim_ge_sumChoose {m N : ℕ} (hN : 2 ^ m ≤ N) (a : ℤ) :
    sumChoose m a ≤ rmMinDim a N := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hN)
  have hm : m ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by omega) hN0).mpr hN
  rw [rmMinDim]
  simp only [hN0, ↓reduceIte]
  exact (sumChoose_mono_left hm a).trans (Nat.le_add_right _ _)

private lemma rmMinDim_pair_and_cover (k : ℕ) :
    (∀ (a : ℤ) (N₀ N₁ : ℕ), N₁ ≤ N₀ → N₀ ≤ 2 ^ k →
      rmMinDim a (N₀ + N₁) ≤ rmMinDim a N₀ + rmMinDim (a - 1) N₁) ∧
    (∀ (b : ℤ) (N₀ N₁ : ℕ), N₀ ≤ 2 ^ k → N₁ ≤ 2 ^ k → 2 ^ k ≤ N₀ + N₁ →
      sumChoose k b + rmMinDim b (N₀ + N₁ - 2 ^ k) ≤ rmMinDim b N₀ + rmMinDim b N₁) := by
  induction k with
  | zero =>
    rw [pow_zero]
    constructor
    · intro a N₀ N₁ h10 h01
      have h1a : rmMinDim a 1 = sumChoose 0 a := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, rmMinDim_two_pow]
      have h1b : rmMinDim (a - 1) 1 = sumChoose 0 (a - 1) := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, rmMinDim_two_pow]
      interval_cases N₀ <;> interval_cases N₁
      · simp [rmMinDim_zero_right]
      · simp [rmMinDim_zero_right]
      · rw [show (1 + 1 : ℕ) = 2 ^ 1 from rfl, rmMinDim_two_pow, h1a, h1b, sumChoose_succ]
    · intro b N₀ N₁ h0 h1 hsum
      have h1_eq : rmMinDim b 1 = sumChoose 0 b := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, rmMinDim_two_pow]
      interval_cases N₀ <;> interval_cases N₁ <;> try omega
      · simp only [Nat.zero_add, Nat.sub_self, rmMinDim_zero_right, add_zero, h1_eq]
        exact le_rfl
      · simp only [Nat.sub_self, rmMinDim_zero_right, add_zero, h1_eq]
        exact le_rfl
      · simp only [Nat.add_sub_cancel, h1_eq]
        exact le_rfl
  | succ k ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hB : ∀ (b : ℤ) (N₀ N₁ : ℕ), N₀ ≤ 2 ^ (k + 1) → N₁ ≤ 2 ^ (k + 1) →
        2 ^ (k + 1) ≤ N₀ + N₁ →
        sumChoose (k + 1) b + rmMinDim b (N₀ + N₁ - 2 ^ (k + 1)) ≤
          rmMinDim b N₀ + rmMinDim b N₁ := by
      suffices hsym : ∀ (b : ℤ) (N₀ N₁ : ℕ), N₁ ≤ N₀ → N₀ ≤ 2 ^ (k + 1) → N₁ ≤ 2 ^ (k + 1) →
          2 ^ (k + 1) ≤ N₀ + N₁ →
          sumChoose (k + 1) b + rmMinDim b (N₀ + N₁ - 2 ^ (k + 1)) ≤
            rmMinDim b N₀ + rmMinDim b N₁ by
        intro b N₀ N₁ h0 h1 hs
        rcases le_total N₁ N₀ with hle | hle
        · exact hsym b N₀ N₁ hle h0 h1 hs
        · rw [add_comm N₀ N₁, add_comm (rmMinDim b N₀) (rmMinDim b N₁)]
          exact hsym b N₁ N₀ hle h1 h0 (by omega)
      intro b N₀ N₁ hN10 hN0 hN1 hsum
      by_cases hN0_eq : N₀ = 2 ^ (k + 1)
      · subst hN0_eq
        rw [rmMinDim_two_pow, show 2 ^ (k + 1) + N₁ - 2 ^ (k + 1) = N₁ by omega]
      have hN0_lt : N₀ < 2 ^ (k + 1) := lt_of_le_of_ne hN0 hN0_eq
      have hN0_ge : 2 ^ k ≤ N₀ := by rw [pow_succ'] at hN0_lt; omega
      rw [rmMinDim_eq_add b hN0_ge hN0_lt]
      have hlt_x : N₀ - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hN0_lt; omega
      by_cases hN1_ge : 2 ^ k ≤ N₁
      · have hN1_lt : N₁ < 2 ^ (k + 1) := lt_of_le_of_lt hN10 hN0_lt
        rw [rmMinDim_eq_add b hN1_ge hN1_lt]
        by_cases hxy : 2 ^ k ≤ (N₀ - 2 ^ k) + (N₁ - 2 ^ k)
        · have hsub_eq : N₀ + N₁ - 2 ^ (k + 1) =
              2 ^ k + ((N₀ - 2 ^ k) + (N₁ - 2 ^ k) - 2 ^ k) := by rw [pow_succ']; omega
          rw [hsub_eq]
          have hsub_ge : 2 ^ k ≤ 2 ^ k + ((N₀ - 2 ^ k) + (N₁ - 2 ^ k) - 2 ^ k) := by omega
          have hsub_lt : 2 ^ k + ((N₀ - 2 ^ k) + (N₁ - 2 ^ k) - 2 ^ k) < 2 ^ (k + 1) := by
            rw [pow_succ']; omega
          rw [rmMinDim_eq_add b hsub_ge hsub_lt, sumChoose_succ]
          have heqR : 2 ^ k + ((N₀ - 2 ^ k) + (N₁ - 2 ^ k) - 2 ^ k) - 2 ^ k =
              (N₀ - 2 ^ k) + (N₁ - 2 ^ k) - 2 ^ k := by omega
          rw [heqR]
          have hB' := ihB (b - 1) (N₀ - 2 ^ k) (N₁ - 2 ^ k) hlt_x.le (by omega) hxy
          omega
        · push Not at hxy
          have hsub_eq : N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + (N₁ - 2 ^ k) := by
            rw [pow_succ']; omega
          rw [hsub_eq, sumChoose_succ]
          have hA' := ihA (b - 1) (N₀ - 2 ^ k) (N₁ - 2 ^ k) (by omega) hlt_x.le
          have hmono := rmMinDim_mono_left (show (b - 1) - 1 ≤ b - 1 by omega) (N₁ - 2 ^ k)
          have hdiff_z := rmMinDim_diff_le_choose k b ((N₀ - 2 ^ k) + (N₁ - 2 ^ k)) hxy.le
          have hdiff_c := sumChoose_sub_pred k b
          have hsc_le : sumChoose k (b - 1) ≤ sumChoose k b := sumChoose_mono_right k (by omega)
          have hdm_le : rmMinDim (b - 1) ((N₀ - 2 ^ k) + (N₁ - 2 ^ k)) ≤
              rmMinDim b ((N₀ - 2 ^ k) + (N₁ - 2 ^ k)) := rmMinDim_mono_left (by omega) _
          omega
      · push Not at hN1_ge
        have hxN1 : 2 ^ k ≤ (N₀ - 2 ^ k) + N₁ := by rw [pow_succ'] at hsum; omega
        have hsub_eq : N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + N₁ - 2 ^ k := by
          rw [pow_succ']; omega
        rw [hsub_eq, sumChoose_succ]
        have hB' := ihB (b - 1) (N₀ - 2 ^ k) N₁ hlt_x.le hN1_ge.le hxN1
        have hmono := rmMinDim_mono_left (show b - 1 ≤ b by omega) ((N₀ - 2 ^ k) + N₁ - 2 ^ k)
        have hdiff_z := rmMinDim_diff_mono b (show (N₀ - 2 ^ k) + N₁ - 2 ^ k ≤ N₁ by omega)
        have hmonoN1 := rmMinDim_mono_left (show b - 1 ≤ b by omega) N₁
        omega
    refine ⟨?_, hB⟩
    intro a N₀ N₁ hN10 hN0
    by_cases hN1_zero : N₁ = 0
    · subst hN1_zero; simp [rmMinDim_zero_right]
    by_cases hN0_eq : N₀ = 2 ^ (k + 1)
    · subst hN0_eq
      by_cases hN1_eq : N₁ = 2 ^ (k + 1)
      · subst hN1_eq
        rw [show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) by ring,
          rmMinDim_two_pow, rmMinDim_two_pow, rmMinDim_two_pow, sumChoose_succ]
      · have hN1_lt : N₁ < 2 ^ (k + 1) := lt_of_le_of_ne hN10 hN1_eq
        have hsum_ge : 2 ^ (k + 1) ≤ 2 ^ (k + 1) + N₁ := by omega
        have hsum_lt : 2 ^ (k + 1) + N₁ < 2 ^ (k + 2) := by
          rw [show 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring]; omega
        rw [rmMinDim_two_pow, rmMinDim_eq_add a hsum_ge hsum_lt,
          show 2 ^ (k + 1) + N₁ - 2 ^ (k + 1) = N₁ by omega]
    have hN0_lt : N₀ < 2 ^ (k + 1) := lt_of_le_of_ne hN0 hN0_eq
    by_cases hN0_half : N₀ < 2 ^ k
    · exact ihA a N₀ N₁ hN10 hN0_half.le
    push Not at hN0_half
    have hR0_lt : N₀ - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hN0_lt; omega
    rw [rmMinDim_eq_add a hN0_half hN0_lt]
    by_cases hN1_half : 2 ^ k ≤ N₁
    · have hN1_lt : N₁ < 2 ^ (k + 1) := lt_of_le_of_lt hN10 hN0_lt
      have hsum_ge : 2 ^ (k + 1) ≤ N₀ + N₁ := by rw [pow_succ']; omega
      have hsum_lt : N₀ + N₁ < 2 ^ (k + 2) := by
        rw [show 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring]; omega
      rw [rmMinDim_eq_add a hsum_ge hsum_lt, rmMinDim_eq_add (a - 1) hN1_half hN1_lt]
      have heq_rem : N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + (N₁ - 2 ^ k) := by
        rw [pow_succ']; omega
      rw [heq_rem, sumChoose_succ]
      have hA' := ihA (a - 1) (N₀ - 2 ^ k) (N₁ - 2 ^ k) (by omega) hR0_lt.le
      omega
    · push Not at hN1_half
      by_cases hsum_small : (N₀ - 2 ^ k) + N₁ < 2 ^ k
      · have hsum_ge : 2 ^ k ≤ N₀ + N₁ := by omega
        have hsum_lt : N₀ + N₁ < 2 ^ (k + 1) := by rw [pow_succ']; omega
        rw [rmMinDim_eq_add a hsum_ge hsum_lt,
          show N₀ + N₁ - 2 ^ k = (N₀ - 2 ^ k) + N₁ by omega]
        rcases le_total N₁ (N₀ - 2 ^ k) with hle | hle
        · have hA' := ihA (a - 1) (N₀ - 2 ^ k) N₁ hle hR0_lt.le
          have hmono := rmMinDim_mono_left (show (a - 1) - 1 ≤ a - 1 by omega) N₁
          omega
        · have hA' := ihA (a - 1) N₁ (N₀ - 2 ^ k) hle hN1_half.le
          have hmono := rmMinDim_mono_left (show (a - 1) - 1 ≤ a - 1 by omega) (N₀ - 2 ^ k)
          rw [add_comm (N₀ - 2 ^ k) N₁]
          omega
      · push Not at hsum_small
        have hsum_ge : 2 ^ (k + 1) ≤ N₀ + N₁ := by rw [pow_succ']; omega
        have hsum_lt : N₀ + N₁ < 2 ^ (k + 2) := by
          rw [show 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring]; omega
        rw [rmMinDim_eq_add a hsum_ge hsum_lt]
        have heq_rem : N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + N₁ - 2 ^ k := by
          rw [pow_succ']; omega
        rw [heq_rem]
        have hB' := ihB (a - 1) (N₀ - 2 ^ k) N₁ hR0_lt.le hN1_half.le hsum_small
        rw [sumChoose_succ]
        omega

/-- Evaluation map from `lowDegree (ZMod 2) (Fin s) a` to `S → ZMod 2`. -/
@[expose] noncomputable def evalSub {s : ℕ} (S : Finset (BitString s)) (a : ℕ) :
    lowDegree (ZMod 2) (Fin s) a →ₗ[ZMod 2] (S → ZMod 2) where
  toFun p x := p.1 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma liftTail_mem_lowDegree {s b : ℕ} {f : BitString s → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin s) b) :
    (fun x : BitString (s + 1) => f (Fin.tail x)) ∈ lowDegree (ZMod 2) (Fin (s + 1)) b := by
  rw [lowDegree] at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨T, hT, rfl⟩ := hu
    have hmon : (fun x : BitString (s + 1) => monomial (ZMod 2) T (Fin.tail x)) =
        monomial (ZMod 2) (T.map ⟨Fin.succ, Fin.succ_injective s⟩) := by
      funext x
      simp only [monomial, Finset.prod_map, Function.Embedding.coeFn_mk]
      rfl
    rw [hmon]
    refine monomial_mem_lowDegree ?_
    simpa [Finset.card_map] using hT
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

/-- **Wei Reed-Muller Restriction Dimension Theorem**: restricting `lowDegree (ZMod 2) (Fin s) a`
to any subset `S : Finset (BitString s)` yields dimension at least `rmMinDim a (#S)`. -/
theorem finrank_lowDegree_restrict_ge (s a : ℕ) (S : Finset (BitString s)) :
    rmMinDim (a : ℤ) S.card ≤ finrank (ZMod 2) (LinearMap.range (evalSub S a)) := by
  induction s generalizing a with
  | zero =>
    by_cases hS : S.Nonempty
    · have hS1 : S.card = 1 := by
        have hle : S.card ≤ Fintype.card (BitString 0) := Finset.card_le_univ S
        have hc0 : Fintype.card (BitString 0) = 1 := by simp
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      rw [hS1, show (1 : ℕ) = 2 ^ 0 from rfl, rmMinDim_two_pow, sumChoose]
      simp only [show ¬(a : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast,
        Finset.sum_range_succ', Nat.choose_zero_right]
      have hch : ∀ i ∈ Finset.range a, (0 : ℕ).choose (i + 1) = 0 := fun i _ =>
        Nat.choose_eq_zero_of_lt (Nat.succ_pos i)
      rw [Finset.sum_eq_zero hch, zero_add]
      have hne : LinearMap.range (evalSub S a) ≠ ⊥ := by
        intro hbot
        have hone : evalSub S a ⟨1, one_mem_lowDegree a⟩ = 0 := by
          rw [← Submodule.mem_bot (R := ZMod 2), ← hbot]
          exact LinearMap.mem_range_self _ _
        obtain ⟨x0, hx0⟩ := hS
        have h0 := congrFun hone ⟨x0, hx0⟩
        simp [evalSub] at h0
      exact Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, rmMinDim_zero_right]
      exact Nat.zero_le _
  | succ s' ih =>
    cases a with
    | zero =>
      by_cases hS : S.Nonempty
      · rw [Nat.cast_zero, rmMinDim_zero_left (Finset.card_pos.mpr hS)]
        have hne : LinearMap.range (evalSub S 0) ≠ ⊥ := by
          intro hbot
          have hone : evalSub S 0 ⟨1, one_mem_lowDegree 0⟩ = 0 := by
            rw [← Submodule.mem_bot (R := ZMod 2), ← hbot]
            exact LinearMap.mem_range_self _ _
          obtain ⟨x0, hx0⟩ := hS
          have h0 := congrFun hone ⟨x0, hx0⟩
          simp [evalSub] at h0
        exact Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, rmMinDim_zero_right]
        exact Nat.zero_le _
    | succ a' =>
      let S₀ : Finset (BitString s') := Finset.univ.filter fun x' => Fin.cons false x' ∈ S
      let S₁ : Finset (BitString s') := Finset.univ.filter fun x' => Fin.cons true x' ∈ S
      have hpart_card : S.card = S₀.card + S₁.card := by
        let f : BitString (s' + 1) → Bool × BitString s' := fun x => (x 0, Fin.tail x)
        have hfinj : Function.Injective f := by
          intro x y hxy
          have h0 : x 0 = y 0 := congrArg Prod.fst hxy
          have ht : Fin.tail x = Fin.tail y := congrArg Prod.snd hxy
          funext i
          refine Fin.cases h0 (fun j => congrFun ht j) i
        have him : S.image f = ({false} : Finset Bool) ×ˢ S₀ ∪ ({true} : Finset Bool) ×ˢ S₁ := by
          ext ⟨b, x'⟩
          simp only [Finset.mem_image, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S₁, f]
          constructor
          · rintro ⟨x, hx, hbx⟩
            have hb : x 0 = b := congrArg Prod.fst hbx
            have ht : Fin.tail x = x' := congrArg Prod.snd hbx
            have hcons : Fin.cons b x' = x := by
              funext i; exact Fin.cases hb.symm (fun j => (congrFun ht j).symm) i
            cases b
            · left; exact ⟨rfl, hcons ▸ hx⟩
            · right; exact ⟨rfl, hcons ▸ hx⟩
          · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
            · exact ⟨Fin.cons false x', hx, rfl⟩
            · exact ⟨Fin.cons true x', hx, rfl⟩
        rw [← Finset.card_image_of_injective S hfinj, him, Finset.card_union_of_disjoint]
        · simp
        · rw [Finset.disjoint_left]
          intro ⟨b, x'⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
          exact Bool.false_ne_true (h1.1.symm.trans h2.1)
      have hcard_ui : (S₀ ∪ S₁).card + (S₀ ∩ S₁).card = S.card := by
        rw [Finset.card_union_add_card_inter, hpart_card]
      have hrm_le : rmMinDim ((a' + 1 : ℕ) : ℤ) S.card ≤
          rmMinDim ((a' + 1 : ℕ) : ℤ) (S₀ ∪ S₁).card + rmMinDim (a' : ℤ) (S₀ ∩ S₁).card := by
        rw [← hcard_ui]
        have h1 : (S₀ ∩ S₁).card ≤ (S₀ ∪ S₁).card :=
          Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
        have h2 : (S₀ ∪ S₁).card ≤ 2 ^ s' := by
          simpa [Fintype.card_bool] using Finset.card_le_univ (S₀ ∪ S₁)
        have hpair := (rmMinDim_pair_and_cover s').1 ((a' + 1 : ℕ) : ℤ) (S₀ ∪ S₁).card
          (S₀ ∩ S₁).card h1 h2
        simpa [Nat.cast_add, add_sub_cancel_right] using hpair
      let D : LinearMap.range (evalSub S (a' + 1)) →ₗ[ZMod 2] (↥(S₀ ∩ S₁) → ZMod 2) :=
        { toFun := fun y x' =>
            let hx := Finset.mem_inter.mp x'.2
            y.1 ⟨Fin.cons true x'.1, (Finset.mem_filter.mp hx.2).2⟩ -
              y.1 ⟨Fin.cons false x'.1, (Finset.mem_filter.mp hx.1).2⟩
          map_add' := fun y₁ y₂ => funext fun x' => by
            simp only [Submodule.coe_add, Pi.add_apply]; ring
          map_smul' := fun c y => funext fun x' => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      have hD_range : LinearMap.range (evalSub (S₀ ∩ S₁) a') ≤ LinearMap.range D := by
        rintro _ ⟨⟨f₁, hf₁⟩, rfl⟩
        let p : BitString (s' + 1) → ZMod 2 := fun x => bitVal (ZMod 2) (x 0) * f₁ (Fin.tail x)
        have hp_mem : p ∈ lowDegree (ZMod 2) (Fin (s' + 1)) (a' + 1) := by
          rw [add_comm a' 1]
          exact mul_mem_lowDegree (bitVal_mem_lowDegree 0) (liftTail_mem_lowDegree hf₁)
        refine ⟨⟨evalSub S (a' + 1) ⟨p, hp_mem⟩, LinearMap.mem_range_self _ _⟩, funext fun x' => ?_⟩
        change p (Fin.cons true x'.1) - p (Fin.cons false x'.1) = f₁ x'.1
        simp [p, bitVal]
      let Φ₀ : (↥S → ZMod 2) →ₗ[ZMod 2] (↥(S₀ ∪ S₁) → ZMod 2) :=
        { toFun := fun y x' =>
            if h0 : Fin.cons false x'.1 ∈ S then y ⟨Fin.cons false x'.1, h0⟩
            else if h1 : Fin.cons true x'.1 ∈ S then y ⟨Fin.cons true x'.1, h1⟩
            else 0
          map_add' := fun y₁ y₂ => funext fun x' => by
            by_cases h0 : Fin.cons false x'.1 ∈ S <;>
              by_cases h1 : Fin.cons true x'.1 ∈ S <;> simp [h0, h1]
          map_smul' := fun c y => funext fun x' => by
            by_cases h0 : Fin.cons false x'.1 ∈ S <;>
              by_cases h1 : Fin.cons true x'.1 ∈ S <;> simp [h0, h1] }
      let Φ : LinearMap.ker D →ₗ[ZMod 2] (↥(S₀ ∪ S₁) → ZMod 2) :=
        { toFun := fun y => Φ₀ y.1.1
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun c y => by simp }
      have hΦ_range : LinearMap.range (evalSub (S₀ ∪ S₁) (a' + 1)) ≤ LinearMap.range Φ := by
        rintro _ ⟨⟨f₀, hf₀⟩, rfl⟩
        let p : BitString (s' + 1) → ZMod 2 := fun x => f₀ (Fin.tail x)
        have hp_mem : p ∈ lowDegree (ZMod 2) (Fin (s' + 1)) (a' + 1) := liftTail_mem_lowDegree hf₀
        have hy_ker : (⟨evalSub S (a' + 1) ⟨p, hp_mem⟩, LinearMap.mem_range_self _ _⟩ :
            LinearMap.range (evalSub S (a' + 1))) ∈ LinearMap.ker D := by
          rw [LinearMap.mem_ker]
          funext x'
          change p (Fin.cons true x'.1) - p (Fin.cons false x'.1) = 0
          simp [p]
        refine ⟨⟨⟨evalSub S (a' + 1) ⟨p, hp_mem⟩, LinearMap.mem_range_self _ _⟩, hy_ker⟩,
          funext fun x' => ?_⟩
        change (if h0 : Fin.cons false x'.1 ∈ S then p (Fin.cons false x'.1)
          else if h1 : Fin.cons true x'.1 ∈ S then p (Fin.cons true x'.1) else 0) = f₀ x'.1
        have hxU : Fin.cons false x'.1 ∈ S ∨ Fin.cons true x'.1 ∈ S := by
          rcases Finset.mem_union.mp x'.2 with h0 | h1
          · exact Or.inl (Finset.mem_filter.mp h0).2
          · exact Or.inr (Finset.mem_filter.mp h1).2
        by_cases h0 : Fin.cons false x'.1 ∈ S
        · simp [h0, p]
        · have h1 : Fin.cons true x'.1 ∈ S := hxU.resolve_left h0
          simp [h0, h1, p]
      have hnull := LinearMap.finrank_range_add_finrank_ker D
      have hΦ_le : finrank (ZMod 2) (LinearMap.range Φ) ≤ finrank (ZMod 2) (LinearMap.ker D) :=
        LinearMap.finrank_range_le Φ
      have ih1 := ih (a' + 1) (S₀ ∪ S₁)
      have ih2 := ih a' (S₀ ∩ S₁)
      have hr1 : finrank (ZMod 2) (LinearMap.range (evalSub (S₀ ∪ S₁) (a' + 1))) ≤
          finrank (ZMod 2) (LinearMap.range Φ) := Submodule.finrank_mono hΦ_range
      have hr2 : finrank (ZMod 2) (LinearMap.range (evalSub (S₀ ∩ S₁) a')) ≤
          finrank (ZMod 2) (LinearMap.range D) := Submodule.finrank_mono hD_range
      omega

/-- Monomial evaluation vector of degree `≤ a` at a bitstring `x : BitString s`. -/
@[expose] def evalMonoVec (s a : ℕ) (x : BitString s) :
    {T : Finset (Fin s) // #T ≤ a} → ZMod 2 :=
  fun T => monomial (ZMod 2) T.1 x

theorem evalMonoVec_apply (s a : ℕ) (x : BitString s) (T : {T : Finset (Fin s) // #T ≤ a}) :
    evalMonoVec s a x T = monomial (ZMod 2) T.1 x := rfl

/-- Any subset `S : Finset (BitString s)` of cardinality at least `2 ^ m` contains
`t = sumChoose m a` points whose degree-`≤ a` monomial evaluation vectors are linearly independent.
-/
theorem exists_linearIndependent_eval_of_card_ge (s a m : ℕ)
    (S : Finset (BitString s)) (hS : 2 ^ m ≤ S.card) :
    ∃ xs : Fin (sumChoose m (a : ℤ)) → BitString s,
      (∀ j, xs j ∈ S) ∧
        LinearIndependent (ZMod 2) (fun j => evalMonoVec s a (xs j)) := by
  classical
  let M : Matrix S {T : Finset (Fin s) // #T ≤ a} (ZMod 2) :=
    Matrix.of fun x T => monomial (ZMod 2) T.1 x.1
  have hrange_eq : LinearMap.range M.mulVecLin = LinearMap.range (evalSub S a) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨⟨∑ T, v T • monomial (ZMod 2) T.1, Submodule.sum_mem _ fun T _ =>
        Submodule.smul_mem _ _ (monomial_mem_lowDegree T.2)⟩, funext fun x => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        evalSub, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    · rintro _ ⟨⟨p, hp⟩, rfl⟩
      have hmem : ∀ q : BitString s → ZMod 2, q ∈ lowDegree (ZMod 2) (Fin s) a →
          (fun x : S => q x.1) ∈ LinearMap.range M.mulVecLin := by
        intro q hq
        rw [lowDegree] at hq
        induction hq using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨T, hT, rfl⟩ := hu
          refine ⟨Pi.single ⟨T, hT⟩ 1, funext fun x => ?_⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
          rw [Finset.sum_eq_single ⟨T, hT⟩]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hmem_u; exact absurd (Finset.mem_univ _) hmem_u
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => exact Submodule.smul_mem _ c ih
      exact hmem p hp
  have hdim_eval :
      sumChoose m (a : ℤ) ≤ finrank (ZMod 2) (LinearMap.range M.transpose.mulVecLin) := by
    have h1 : sumChoose m (a : ℤ) ≤ rmMinDim (a : ℤ) S.card := rmMinDim_ge_sumChoose hS a
    have h2 : rmMinDim (a : ℤ) S.card ≤ finrank (ZMod 2) (LinearMap.range (evalSub S a)) :=
      finrank_lowDegree_restrict_ge s a S
    have h3 : finrank (ZMod 2) (LinearMap.range (evalSub S a)) =
        finrank (ZMod 2) (LinearMap.range M.mulVecLin) := by rw [hrange_eq]
    have h4 : finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
        finrank (ZMod 2) (LinearMap.range M.transpose.mulVecLin) := by
      change M.rank = M.transpose.rank
      exact (Matrix.rank_transpose M).symm
    omega
  have hspan_eq : LinearMap.range M.transpose.mulVecLin =
      Submodule.span (ZMod 2) (Set.range fun x : S => evalMonoVec s a x.1) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      have hvec : M.transpose.mulVecLin c = ∑ x : S, c x • evalMonoVec s a x.1 := by
        funext T
        simp [Matrix.mulVec, dotProduct, M, evalMonoVec, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine ⟨Pi.single x 1, funext fun T => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.transpose_apply,
        Matrix.of_apply, evalMonoVec]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · intro hx; exact absurd (Finset.mem_univ _) hx
  rw [hspan_eq] at hdim_eval
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range fun x : S => evalMonoVec s a x.1)
  have hb_fin : b.Finite := Set.toFinite b
  let bFin : Finset ({T : Finset (Fin s) // #T ≤ a} → ZMod 2) := hb_fin.toFinset
  have hle_b : sumChoose m (a : ℤ) ≤ bFin.card := by
    have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) b) ≤ bFin.card := by
      rw [show b = (bFin : Set ({T : Finset (Fin s) // #T ≤ a} → ZMod 2)) by
        simp [bFin]]
      exact (finrank_span_le_card _).trans_eq (by simp)
    rw [hb_span] at h1
    omega
  let emb : Fin (sumChoose m (a : ℤ)) ↪ bFin :=
    (Fin.castLEEmb hle_b).trans (bFin.equivFin).symm.toEmbedding
  have hx_ex : ∀ j : Fin (sumChoose m (a : ℤ)),
      ∃ x : S, evalMonoVec s a x.1 = (emb j).1 := fun j => by
    have hmem : (emb j).1 ∈ b := (hb_fin.mem_toFinset).mp (emb j).2
    exact hb_sub hmem
  choose x_of hx_eq using hx_ex
  refine ⟨fun j => (x_of j).1, fun j => (x_of j).2, ?_⟩
  have heq_fun : (fun j => evalMonoVec s a (x_of j).1) = fun j => ((emb j).1 : _) :=
    funext hx_eq
  rw [heq_fun]
  have hli_fin : LinearIndependent (ZMod 2) (fun u : bFin => (u.1 : _)) :=
    hb_li.comp (fun u : bFin => ⟨u.1, (hb_fin.mem_toFinset).mp u.2⟩) (by
      rintro ⟨u₁, _⟩ ⟨u₂, _⟩ h
      cases h
      rfl)
  exact hli_fin.comp emb emb.injective

end CslibFrontier.Foundations.BooleanAnalysis.LowDegree

