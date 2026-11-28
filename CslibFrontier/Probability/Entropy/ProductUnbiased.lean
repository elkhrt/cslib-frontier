module

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Coordinate Entropy Subadditivity and Biased Coordinates in Product Spaces

This module proves finite-product Shannon entropy subadditivity and the Razborov–Rothvoss
entropy/Pinsker bound showing that any dense subset `Y ⊆ ∏_{i : Fin m} X i` of a bounded-alphabet
finite product space has at most `β m` coordinates whose marginal distribution deviates
multiplicatively from uniform by more than `1 + α`.

## Main definitions

* `CslibFrontier.IsUnbiasedCoord`: multiplicative `(1 + α)`-unbiasedness of coordinate `i`
  for a subset `Y ⊆ ∀ i : Fin m, X i`.

## Main results

* `CslibFrontier.entropy_le_sum_entropy_map_eval`: multi-coordinate subadditivity of finite
  Shannon entropy `H(P) ≤ ∑ i : Fin m, H(P.map (fun y ↦ y i))`.
* `CslibFrontier.isUnbiasedCoord_iff_prob`: equivalence between denominator-free counting form
  and conditional-probability ratio form of `IsUnbiasedCoord`.
* `CslibFrontier.exists_pos_card_biasedCoords_le`: for any `α, β > 0` and alphabet bound `q`,
  there exists `δ > 0` such that any subset `Y ⊆ ∏ X i` with `|Y| ≥ 2^(-δ m) |∏ X i|` has at most
  `β m` coordinates failing `IsUnbiasedCoord Y α`.
-/

public section

namespace CslibFrontier

open Finset Cslib.Probability.PMF

/-- Multi-coordinate subadditivity of finite Shannon entropy on a product space `∀ i : Fin m, X i`:
`H(P) ≤ ∑ i : Fin m, H(P.map (fun y ↦ y i))`. -/
theorem entropy_le_sum_entropy_map_eval {m : ℕ} {X : Fin m → Type*} [∀ i, Finite (X i)]
    (P : PMF (∀ i : Fin m, X i)) :
    entropy P ≤ ∑ i : Fin m, entropy (P.map fun y ↦ y i) := by
  induction m with
  | zero =>
    have hsub : P.support.Subsingleton := fun a _ b _ ↦ Subsingleton.elim a b
    rw [entropy_eq_zero_of_subsingleton_support P hsub]
    simp
  | succ m ih =>
    let split : (∀ i : Fin (m + 1), X i) ≃ X 0 × (∀ i : Fin m, X i.succ) :=
      { toFun := fun y ↦ (y 0, fun i ↦ y i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    let Q : PMF (X 0 × (∀ i : Fin m, X i.succ)) := P.map split
    have hQ : entropy Q = entropy P := entropy_map_of_injective P split.injective
    have hsub := entropy_le_entropy_map_fst_add_entropy_map_snd Q
    have hfst : Q.map Prod.fst = P.map (fun y ↦ y 0) := by
      rw [PMF.map_comp]; rfl
    have hsnd : Q.map Prod.snd = P.map (fun y (i : Fin m) ↦ y i.succ) := by
      rw [PMF.map_comp]; rfl
    have hih := ih (P.map fun y (i : Fin m) ↦ y i.succ)
    have hmap_succ : ∀ i : Fin m,
        ((P.map fun y (j : Fin m) ↦ y j.succ).map fun z ↦ z i) = P.map (fun y ↦ y i.succ) :=
      fun i ↦ by rw [PMF.map_comp]; rfl
    simp_rw [hmap_succ] at hih
    rw [hfst, hsnd] at hsub
    rw [Fin.sum_univ_succ]
    linarith [hQ, hsub, hih]

/-- Coordinate `i` of a subset `Y ⊆ ∀ i : Fin m, X i` is `α`-unbiased if for every `j : X i`,
`(|Y| : ℝ) ≤ (1 + α) * (|X i| * |{y ∈ Y | y i = j}|)` and
`(|X i| * |{y ∈ Y | y i = j}| : ℝ) ≤ (1 + α) * |Y|`. -/
def IsUnbiasedCoord {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Y : Finset (∀ i : Fin m, X i)) (α : ℝ) (i : Fin m) : Prop :=
  ∀ j : X i,
    (Y.card : ℝ) ≤ (1 + α) * ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ∧
    ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ≤ (1 + α) * (Y.card : ℝ)

/-- Characterization of `IsUnbiasedCoord`. -/
theorem isUnbiasedCoord_iff {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (Y : Finset (∀ i : Fin m, X i)) (α : ℝ) (i : Fin m) :
    IsUnbiasedCoord Y α i ↔
      ∀ j : X i,
        (Y.card : ℝ) ≤ (1 + α) * ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ∧
        ((Fintype.card (X i) : ℝ) * (Y.filter fun y ↦ y i = j).card) ≤ (1 + α) * (Y.card : ℝ) := by
  rfl

/-- Equivalence of `IsUnbiasedCoord` with the conditional-probability ratio form when `α > 0`
and all coordinates are nonempty. -/
theorem isUnbiasedCoord_iff_prob {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    {Y : Finset (∀ i : Fin m, X i)} {α : ℝ} (hα : 0 < α) (i : Fin m) :
    IsUnbiasedCoord Y α i ↔
      ∀ j : X i,
        (1 / (1 + α)) * ((Y.card : ℝ) / Fintype.card (∀ r, X r)) ≤
          ((Y.filter fun y ↦ y i = j).card : ℝ) /
            ((Fintype.card (∀ r, X r) : ℝ) / Fintype.card (X i)) ∧
        ((Y.filter fun y ↦ y i = j).card : ℝ) /
            ((Fintype.card (∀ r, X r) : ℝ) / Fintype.card (X i)) ≤
          (1 + α) * ((Y.card : ℝ) / Fintype.card (∀ r, X r)) := by
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have hXi : (0 : ℝ) < Fintype.card (X i) := by exact_mod_cast Fintype.card_pos (α := X i)
  have hX : (0 : ℝ) < Fintype.card (∀ r, X r) := by
    exact_mod_cast Fintype.card_pos (α := ∀ r, X r)
  constructor <;> intro h j
  · rcases h j with ⟨hlo, hhi⟩
    constructor
    · rw [div_div_eq_mul_div, one_div, inv_mul_eq_div, div_div, div_le_div_iff₀
        (mul_pos hX h1α) hX]
      nlinarith
    · rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hX hX]
      nlinarith
  · rcases h j with ⟨hlo, hhi⟩
    constructor
    · rw [div_div_eq_mul_div, one_div, inv_mul_eq_div, div_div, div_le_div_iff₀
        (mul_pos hX h1α) hX] at hlo
      nlinarith
    · rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hX hX] at hhi
      nlinarith

/-- For every `α, β > 0` and alphabet bound `q ∈ ℕ`, there exists `δ > 0` such that for any
finite product `X = ∏_{i : Fin m} X i` with `|X i| ≤ q` and any `Y ⊆ X` with
`|Y| ≥ 2 ^ (-δ * m) * |X|`, at most `β * m` coordinates `i : Fin m` fail to be `α`-unbiased. -/
theorem exists_pos_card_biasedCoords_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (X : Fin m → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Fintype.card (X i) ≤ q) →
        ∀ (Y : Finset (∀ i : Fin m, X i)),
          (2 : ℝ) ^ (-δ * (m : ℝ)) * (Fintype.card (∀ i : Fin m, X i) : ℝ) ≤ (Y.card : ℝ) →
          ∀ B : Finset (Fin m), (∀ i ∈ B, ¬ IsUnbiasedCoord Y α i) →
            (B.card : ℝ) ≤ β * (m : ℝ) := by
  classical
  let q' : ℕ := max q 1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1)
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := α / ((1 + α) * (q' : ℝ))
  have hc_pos : 0 < c := div_pos hα (mul_pos h1α hq'_pos)
  let δ : ℝ := β * (2 * c ^ 2) / Real.log 2
  have hδ_pos : 0 < δ := div_pos (mul_pos hβ (by positivity)) hlog2
  refine ⟨δ, hδ_pos, fun m X _ _ _ hq Y hY B hB ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hB0 : B = ∅ := Finset.eq_empty_of_isEmpty B
    simp [hB0]
  have hX_pos : (0 : ℝ) < Fintype.card (∀ i : Fin m, X i) := by
    exact_mod_cast Fintype.card_pos (α := ∀ i : Fin m, X i)
  have hY_pos_real : (0 : ℝ) < (Y.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hX_pos) hY
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hY_pos_real)
  let P : PMF (∀ i : Fin m, X i) := uniformOfFinset Y hY_ne
  let P_i (i : Fin m) : PMF (X i) := P.map fun y ↦ y i
  let U_i (i : Fin m) : PMF (X i) := uniformOfFintype (X i)
  have hHP : entropy P = Real.logb 2 (Y.card : ℝ) := entropy_uniformOfFinset Y hY_ne
  have hcard_prod : (Fintype.card (∀ i : Fin m, X i) : ℝ) =
      ∏ i : Fin m, (Fintype.card (X i) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  have hlogX : Real.logb 2 (Fintype.card (∀ i : Fin m, X i) : ℝ) =
      ∑ i : Fin m, Real.logb 2 (Fintype.card (X i) : ℝ) := by
    rw [hcard_prod]
    exact Real.logb_prod Finset.univ (fun i : Fin m ↦ (Fintype.card (X i) : ℝ)) fun i _ ↦ by
      exact_mod_cast (Fintype.card_pos (α := X i)).ne'
  have hHP_ge : ∑ i : Fin m, Real.logb 2 (Fintype.card (X i) : ℝ) - δ * (m : ℝ) ≤ entropy P := by
    rw [hHP, ← hlogX]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hX_pos) hY
    rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hX_pos.ne',
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  let : ∀ i : Fin m, MeasurableSpace (X i) := fun _ ↦ ⊤
  have : ∀ i : Fin m, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hKL_i : ∀ i : Fin m,
      entropy (P_i i) = Real.logb 2 (Fintype.card (X i)) -
        (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal / Real.log 2 :=
    fun i ↦ entropy_eq_logb_card_sub_klDiv (P_i i)
  have hsub := entropy_le_sum_entropy_map_eval P
  have hsum_KL : ∑ i : Fin m,
      (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal ≤
      (δ * Real.log 2) * (m : ℝ) := by
    have h1 : ∑ i : Fin m,
        (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal / Real.log 2 ≤
        δ * (m : ℝ) := by
      have h2 : ∑ i : Fin m, entropy (P_i i) =
          (∑ i : Fin m, Real.logb 2 (Fintype.card (X i))) -
          ∑ i : Fin m,
            (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal / Real.log 2 := by
        simp_rw [hKL_i, Finset.sum_sub_distrib]
      linarith
    rw [← Finset.sum_div, div_le_iff₀ hlog2] at h1
    linarith
  have hPinsker : ∀ i : Fin m,
      2 * dist (P_i i) (U_i i) ^ 2 ≤
        (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal := by
    intro i
    have hsupp : (P_i i).support ⊆ (U_i i).support := fun a _ ↦ by
      simp [U_i, PMF.mem_support_iff]
    rw [toReal_klDiv_toMeasure hsupp]
    exact two_mul_dist_sq_le_sum_mul_log_div hsupp
  have hbiased_dist : ∀ i : Fin m, ¬ IsUnbiasedCoord Y α i → c ≤ dist (P_i i) (U_i i) := by
    intro i hbi
    rw [IsUnbiasedCoord] at hbi
    push Not at hbi
    rcases hbi with ⟨j, hj⟩
    have hPij : ((P_i i).toOuterMeasure {j}).toReal =
        ((Y.filter fun y ↦ y i = j).card : ℝ) / (Y.card : ℝ) := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simp only [P_i, PMF.map_apply, P, uniformOfFinset_apply]
      have hY_ne0 : (Y.card : ENNReal) ≠ 0 := by exact_mod_cast hY_ne.card_pos.ne'
      rw [tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
        split_ifs <;> simp [hY_ne0]]
      calc _ = ∑ y : (∀ r : Fin m, X r), if y ∈ Y ∧ y i = j then (Y.card : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases h1 : y ∈ Y <;> by_cases h2 : y i = j
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h2]
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h2]
        _ = ((Y.filter fun y ↦ y i = j).card : ℝ) / (Y.card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              div_eq_mul_inv]
            have hfilt : (Finset.univ.filter fun y : ∀ r : Fin m, X r ↦ y ∈ Y ∧ y i = j) =
                Y.filter fun y ↦ y i = j := by ext y; simp
            rw [hfilt]
    have hUij : ((U_i i).toOuterMeasure {j}).toReal = (Fintype.card (X i) : ℝ)⁻¹ := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simp only [U_i, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hdist := abs_toOuterMeasure_toReal_sub_le_dist (P_i i) (U_i i) {j}
    rw [hPij, hUij] at hdist
    have hXi_pos : (0 : ℝ) < (Fintype.card (X i) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := X i)
    have hXi_le : (Fintype.card (X i) : ℝ) ≤ (q' : ℝ) := by
      exact_mod_cast (hq i).trans (le_max_left q 1)
    let cnt : ℝ := ((Y.filter fun y ↦ y i = j).card : ℝ)
    by_cases hlt : (1 + α) * ((Fintype.card (X i) : ℝ) * cnt) < (Y.card : ℝ)
    · have h1 : α / ((1 + α) * (Fintype.card (X i) : ℝ)) ≤
          (Fintype.card (X i) : ℝ)⁻¹ - cnt / (Y.card : ℝ) := by
        rw [inv_eq_one_div, div_sub_div _ _ hXi_pos.ne' hY_pos_real.ne',
          div_le_div_iff₀ (mul_pos h1α hXi_pos) (mul_pos hXi_pos hY_pos_real)]
        nlinarith
      have h2 : c ≤ α / ((1 + α) * (Fintype.card (X i) : ℝ)) := by
        dsimp only [c]
        exact div_le_div_of_nonneg_left hα.le (mul_pos h1α hXi_pos)
          (mul_le_mul_of_nonneg_left hXi_le h1α.le)
      have h3 : (Fintype.card (X i) : ℝ)⁻¹ - cnt / (Y.card : ℝ) ≤
          |cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact (h2.trans h1).trans (h3.trans hdist)
    · have hgt : (1 + α) * (Y.card : ℝ) < (Fintype.card (X i) : ℝ) * cnt := hj (not_lt.mp hlt)
      have h1 : α / (Fintype.card (X i) : ℝ) ≤
          cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹ := by
        rw [inv_eq_one_div, div_sub_div _ _ hY_pos_real.ne' hXi_pos.ne',
          div_le_div_iff₀ hXi_pos (mul_pos hY_pos_real hXi_pos)]
        nlinarith
      have h2 : c ≤ α / (Fintype.card (X i) : ℝ) := by
        dsimp only [c]
        have hden : (Fintype.card (X i) : ℝ) ≤ (1 + α) * (q' : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_left hα.le hXi_pos hden
      have h3 : cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹ ≤
          |cnt / (Y.card : ℝ) - (Fintype.card (X i) : ℝ)⁻¹| := le_abs_self _
      exact (h2.trans h1).trans (h3.trans hdist)
  have hmarkov : (B.card : ℝ) * (2 * c ^ 2) ≤ (δ * Real.log 2) * (m : ℝ) := by
    calc (B.card : ℝ) * (2 * c ^ 2)
        = ∑ _i ∈ B, (2 * c ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, 2 * dist (P_i i) (U_i i) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hd := hbiased_dist i (hB i hi)
          have hsq : c ^ 2 ≤ dist (P_i i) (U_i i) ^ 2 :=
            sq_le_sq' (by linarith [dist_nonneg (x := P_i i) (y := U_i i)]) hd
          linarith
      _ ≤ ∑ i : Fin m, 2 * dist (P_i i) (U_i i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ by positivity
      _ ≤ ∑ i : Fin m,
            (InformationTheory.klDiv (P_i i).toMeasure (U_i i).toMeasure).toReal :=
          Finset.sum_le_sum fun i _ ↦ hPinsker i
      _ ≤ (δ * Real.log 2) * (m : ℝ) := hsum_KL
  have hδ_mul : δ * Real.log 2 = β * (2 * c ^ 2) := by
    dsimp only [δ]
    field_simp [hlog2.ne']
  rw [hδ_mul] at hmarkov
  have h2c : (0 : ℝ) < 2 * c ^ 2 := by positivity
  nlinarith

end CslibFrontier
