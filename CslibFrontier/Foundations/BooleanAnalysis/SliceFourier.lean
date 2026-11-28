module

public import CslibFrontier.Foundations.BooleanAnalysis.SliceBasis

import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filmus's Orthogonal Basis Theorem, Norm Bounds, and Slice Fourier Weights

This module establishes two-sided `L²` norm bounds and `L∞` bounds for Filmus's slice basis
functions, counts top sets (`|ℬ_{n, d}| = C(n, d) - C(n, d - 1)`), proves Filmus's orthogonal
basis theorem and its Boolean-duality counterpart for `r > n / 2`, and develops Young–Fourier
coefficients, level weights, and Parseval / truncated `L²` approximation identities.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.youngFourierCoeff`: Young–Fourier coefficients
  `f̂(B)`.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceLevelWeight`, `sliceWeightGt`,
  `sliceWeightLe`: slice Fourier level weights `W^d`, `W^{> d}`, and `W^{≤ d}`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.filmus_normSq_le`, `filmus_normSq_ge`,
  `filmus_supNorm_le`: quantitative `L²` and `L∞` norm bounds for `χ_B`.
* `CslibFrontier.Foundations.BooleanAnalysis.card_topSet`, `sum_card_topSet_eq_choose`:
  exact top-set cardinality formula.
* `CslibFrontier.Foundations.BooleanAnalysis.filmus_orthogonal_basis`,
  `filmus_dual_orthogonal_basis`: orthogonal spanning bases for all real functions on `Slice n r`.
* `CslibFrontier.Foundations.BooleanAnalysis.slice_parseval`, `sliceNormSq_sub_approx`:
  slice Parseval identity and truncated `L²` approximation identity.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Norm and `L∞` bounds for Filmus's basis functions -/

/-- Upper bound `‖χ_B‖₂² ≤ n^(2d)`. -/
theorem filmus_normSq_le {n r d : ℕ} (hr : r ≤ n) (B : TopSet n d) :
    sliceNormSq (fun x : Slice n r => chiBasis B x.1) ≤ (n : ℝ) ^ (2 * d) := by
  have h2d : 2 * d ≤ n := two_mul_le_of_topSet B
  rw [filmus_normSq_formula hr B]
  have hprod_le :
      (∏ i : Fin d,
        ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)) / 2) *
      (2 : ℝ) ^ d ≤ (n : ℝ) ^ (2 * d) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]
    calc ∏ i : Fin d, ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ))
        ≤ ∏ _i : Fin d, ((n : ℝ) * (n : ℝ)) := by
          refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun i _ => ?_
          have hlt := (B.1 i).2
          have h1 : (((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : (B.1 i).1 + 1 - 2 * i.1 ≤ n)
          have h2 : (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : (B.1 i).1 - 2 * i.1 ≤ n)
          exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((n : ℝ) ^ 2) ^ d := by simp [sq]
      _ = (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
  have hratio_le :
      ((r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h2d))]
    have hnat : r.descFactorial d * (n - r).descFactorial d ≤ n.descFactorial (2 * d) := by
      have h1 := sliceBinomWeight_mul_descFactorial n r d h2d hr
      have h2 := sliceBinomWeight_le_choose n r d hr
      have hch_pos : 0 < n.choose r := Nat.choose_pos hr
      have hmul : n.choose r * (r.descFactorial d * (n - r).descFactorial d) ≤
          n.choose r * n.descFactorial (2 * d) := by
        calc n.choose r * (r.descFactorial d * (n - r).descFactorial d)
            = n.choose r * r.descFactorial d * (n - r).descFactorial d := by ring
          _ = sliceBinomWeight n r d * n.descFactorial (2 * d) := h1.symm
          _ ≤ n.choose r * n.descFactorial (2 * d) := Nat.mul_le_mul_right _ h2
      exact Nat.le_of_mul_le_mul_left hmul hch_pos
    exact_mod_cast hnat
  calc _ ≤ (n : ℝ) ^ (2 * d) * 1 :=
        mul_le_mul hprod_le hratio_le (by positivity) (by positivity)
    _ = (n : ℝ) ^ (2 * d) := mul_one _

/-- Lower bound `‖χ_B‖₂² ≥ 2^(-5 d)` when `n / 4 ≤ r ≤ 3 n / 4` and `d ≤ n / 8`. -/
theorem filmus_normSq_ge {n r d : ℕ} (hn : 1 ≤ n) (hr1 : n ≤ 4 * r) (hr2 : 4 * r ≤ 3 * n)
    (hd : 8 * d ≤ n) (B : TopSet n d) :
    ((1 : ℝ) / 32) ^ d ≤ sliceNormSq (fun x : Slice n r => chiBasis B x.1) := by
  have hr : r ≤ n := by omega
  rw [filmus_normSq_formula hr B]
  have hprod_ge : (1 : ℝ) ≤
      ∏ i : Fin d,
        ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)) / 2 := by
    calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin d,
            ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)) / 2 := by
          refine prod_le_prod_of_nonneg (fun _ _ => by norm_num) fun i _ => ?_
          have hge := ((isTopSet_iff B.1).mp B.2).2 i
          have h1 : (2 : ℝ) ≤ (((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ (B.1 i).1 + 1 - 2 * i.1)
          have h2 : (1 : ℝ) ≤ (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ (B.1 i).1 - 2 * i.1)
          nlinarith
  have hdesc_r : ((n : ℝ) / 8) ^ d ≤ (r.descFactorial d : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ((n : ℝ) / 8) ^ d
        = ∏ _i ∈ Finset.range d, ((n : ℝ) / 8) := by simp [div_pow]
      _ ≤ ∏ i ∈ Finset.range d, ((r - i : ℕ) : ℝ) := by
          refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun i hi => ?_
          have hid : i < d := Finset.mem_range.mp hi
          have hri : i ≤ r := by omega
          rw [Nat.cast_sub hri]
          have : (n : ℝ) ≤ 8 * ((r : ℝ) - (i : ℝ)) := by
            have hnat : n ≤ 8 * (r - i) := by omega
            have hcast : (n : ℝ) ≤ ((8 * (r - i) : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast [Nat.cast_sub hri] at hcast
            linarith
          linarith
  have hdesc_nr : ((n : ℝ) / 8) ^ d ≤ ((n - r).descFactorial d : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ((n : ℝ) / 8) ^ d
        = ∏ _i ∈ Finset.range d, ((n : ℝ) / 8) := by simp [div_pow]
      _ ≤ ∏ i ∈ Finset.range d, ((n - r - i : ℕ) : ℝ) := by
          refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun i hi => ?_
          have hid : i < d := Finset.mem_range.mp hi
          have hnri : i ≤ n - r := by omega
          rw [Nat.cast_sub hnri, Nat.cast_sub hr]
          have hnat : n ≤ 8 * (n - r - i) := by omega
          have hcast : (n : ℝ) ≤ ((8 * (n - r - i) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast [Nat.cast_sub hnri, Nat.cast_sub hr] at hcast
          linarith
  have hdesc_n : (n.descFactorial (2 * d) : ℝ) ≤ (n : ℝ) ^ (2 * d) := by
    exact_mod_cast Nat.descFactorial_le_pow n (2 * d)
  have hdesc_pos : (0 : ℝ) < (n.descFactorial (2 * d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio : ((1 : ℝ) / 64) ^ d ≤
      ((r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ) := by
    calc ((1 : ℝ) / 64) ^ d
        = (((n : ℝ) / 8) ^ d * ((n : ℝ) / 8) ^ d) / (n : ℝ) ^ (2 * d) := by
          rw [← mul_pow, pow_mul]
          field_simp
          ring
      _ ≤ ((r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ)) /
            (n.descFactorial (2 * d) : ℝ) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul hdesc_r hdesc_nr (by positivity) (by positivity))
            hdesc_pos hdesc_n
  calc ((1 : ℝ) / 32) ^ d
      = 1 * (2 : ℝ) ^ d * ((1 : ℝ) / 64) ^ d := by
        rw [one_mul, ← mul_pow]
        norm_num
    _ ≤ (∏ i : Fin d,
          ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)) / 2) *
        (2 : ℝ) ^ d *
        (((r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ)) /
          (n.descFactorial (2 * d) : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hprod_ge (by positivity)) hratio
          (by positivity) (by positivity)

/-- Upper bound `‖χ_B‖_∞ ≤ n^d`. -/
theorem filmus_supNorm_le {n r d : ℕ} (B : TopSet n d) :
    sliceSupNorm (fun x : Slice n r => chiBasis B x.1) ≤ (n : ℝ) ^ d := by
  rw [sliceSupNorm_le_iff _ (by positivity)]
  intro x
  rw [chiBasis_eq_sum]
  calc |∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), chiPair A B.1 x.1|
      ≤ ∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), |chiPair A B.1 x.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), (1 : ℝ) :=
        Finset.sum_le_sum fun A _ => abs_chiPair_le_one A B.1 x.1
    _ = ((Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).card : ℝ) := by
        simp
    _ ≤ (n : ℝ) ^ d := by
        have hle : (Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).card ≤
            Fintype.card (Fin d → Fin n) := by
          calc (Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).card
              ≤ Fintype.card (Fin d ↪ Fin n) := Finset.card_le_univ _
            _ ≤ Fintype.card (Fin d → Fin n) :=
                Fintype.card_le_of_injective (fun f : Fin d ↪ Fin n => (f : Fin d → Fin n))
                  (fun _ _ h => DFunLike.ext' h)
        simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle

/-! ### Cardinality of `ℬ_{n, d}` and completeness of the orthogonal basis -/

/-- Exact cardinality of `TopSet n d`: `C(n, d) - C(n, d - 1)` for `1 ≤ d ≤ n / 2`, `1` for
`d = 0`, and `0` for `2 d > n`. -/
theorem card_topSet (n d : ℕ) :
    Fintype.card (TopSet n d) =
      if 2 * d ≤ n then (if d = 0 then 1 else n.choose d - n.choose (d - 1)) else 0 := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero =>
      simp only [mul_zero, le_refl, ↓reduceIte]
      let _ : Unique (TopSet 0 0) :=
        ⟨⟨⟨⟨Fin.elim0, fun i _ _ => i.elim0⟩,
            (isTopSet_iff _).mpr ⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩,
         fun B => Subtype.ext (DFunLike.ext _ _ fun i => i.elim0)⟩
      exact Fintype.card_unique
    | succ d =>
      simp only [show ¬ 2 * (d + 1) ≤ 0 by omega, ↓reduceIte]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun B => by have := two_mul_le_of_topSet B; omega⟩
  | succ m ih =>
    by_cases h2d : 2 * d ≤ m + 1
    · cases d with
      | zero =>
        simp only [mul_zero, Nat.zero_le, ↓reduceIte]
        let _ : Unique (TopSet (m + 1) 0) :=
          ⟨⟨⟨⟨Fin.elim0, fun i _ _ => i.elim0⟩,
              (isTopSet_iff _).mpr ⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩,
           fun B => Subtype.ext (DFunLike.ext _ _ fun i => i.elim0)⟩
        exact Fintype.card_unique
      | succ d' =>
        simp only [h2d, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have hmd : 2 * d' + 1 ≤ m := by omega
        let e : TopSet (m + 1) (d' + 1) ≃ TopSet m (d' + 1) ⊕ TopSet m d' :=
          { toFun := fun B =>
              if h : (B.1 (Fin.last d')).1 = m then Sum.inr (topSetInit B h)
              else Sum.inl (topSetRestrictLt B fun i => by
                have hle : (B.1 i).1 ≤ (B.1 (Fin.last d')).1 :=
                  ((isTopSet_iff B.1).mp B.2).1.monotone (Fin.le_last i)
                have hlt := (B.1 (Fin.last d')).2
                omega)
            invFun := fun s => match s with
              | Sum.inl B' => topSetLift B'
              | Sum.inr B' => topSetSnoc B' hmd
            left_inv := fun B => by
              dsimp only
              split_ifs with h
              · ext i
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · rw [topSetSnoc_last, h]
                · rw [topSetSnoc_castSucc, topSetInit_val]
              · ext i
                rw [topSetLift_val, topSetRestrictLt_val]
            right_inv := fun s => by
              cases s with
              | inl B' =>
                dsimp only
                have hne : ((topSetLift B').1 (Fin.last d')).1 ≠ m := by
                  rw [topSetLift_val]
                  exact ne_of_lt (B'.1 (Fin.last d')).2
                simp only [hne, ↓reduceDIte]
                congr 1
                ext i
                rw [topSetRestrictLt_val, topSetLift_val]
              | inr B' =>
                dsimp only
                have heq : ((topSetSnoc B' hmd).1 (Fin.last d')).1 = m := topSetSnoc_last B' hmd
                simp only [heq, ↓reduceDIte]
                congr 1
                ext i
                rw [topSetInit_val, topSetSnoc_castSucc] }
        rw [Fintype.card_congr e, Fintype.card_sum, ih (d' + 1), ih d']
        by_cases h2d_m : 2 * (d' + 1) ≤ m
        · have h2d'_m : 2 * d' ≤ m := by omega
          simp only [h2d_m, h2d'_m, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          cases d' with
          | zero =>
            simp only [↓reduceIte, zero_add, Nat.choose_one_right, Nat.choose_zero_right]
            omega
          | succ d'' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hle1 : m.choose (d'' + 1) ≤ m.choose (d'' + 2) :=
              choose_le_choose_of_le_of_le_half (by omega) (by omega)
            have hle2 : m.choose d'' ≤ m.choose (d'' + 1) :=
              choose_le_choose_of_le_of_le_half (by omega) (by omega)
            rw [Nat.choose_succ_succ m (d'' + 1), Nat.choose_succ_succ m d'']
            simp only [Nat.succ_eq_add_one, show d'' + 1 + 1 = d'' + 2 from rfl]
            omega
        · have hm_eq : m = 2 * d' + 1 := by omega
          have h2d'_m : 2 * d' ≤ m := by omega
          simp only [h2d_m, h2d'_m, ↓reduceIte, zero_add]
          cases d' with
          | zero =>
            subst hm_eq
            simp
          | succ d'' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hsymm : m.choose (d'' + 2) = m.choose (d'' + 1) := by
              rw [← Nat.choose_symm (by omega : d'' + 2 ≤ m)]
              congr 1; omega
            rw [show d'' + 1 + 1 = d'' + 2 from rfl, Nat.choose_succ_succ m (d'' + 1),
              Nat.choose_succ_succ m d'']
            simp only [Nat.succ_eq_add_one, hsymm]
            have hle : m.choose d'' ≤ m.choose (d'' + 1) :=
              choose_le_choose_of_le_of_le_half (by omega) (by omega)
            omega
    · simp only [h2d, ↓reduceIte]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun B => by have := two_mul_le_of_topSet B; omega⟩

/-- Telescoping count: `∑_{d ≤ r} |ℬ_{n, d}| = C(n, r)` whenever `2 r ≤ n`. -/
theorem sum_card_topSet_eq_choose {n r : ℕ} (hr : 2 * r ≤ n) :
    ∑ d ∈ Finset.range (r + 1), Fintype.card (TopSet n d) = n.choose r := by
  induction r with
  | zero => simp [card_topSet]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega), card_topSet]
    simp only [hr, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hle : n.choose r ≤ n.choose (r + 1) :=
      choose_le_choose_of_le_of_le_half (by omega) (by omega)
    omega

/-- Total number of top sets of degree at most `r` equals `C(n, r)` for `2 r ≤ n`. -/
theorem card_sigma_topSet_eq_choose {n r : ℕ} (hr : 2 * r ≤ n) :
    Fintype.card (Σ d : Fin (r + 1), TopSet n d.1) = n.choose r := by
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun d => Fintype.card (TopSet n d))]
  exact sum_card_topSet_eq_choose hr

/-- Upper bound `∑_{d ≤ D} |ℬ_{n, d}| ≤ (n + 1)^D`. -/
theorem sum_card_topSet_le_pow (n D : ℕ) :
    (∑ d ∈ Finset.range (D + 1), Fintype.card (TopSet n d)) ≤ (n + 1) ^ D := by
  have hle_choose : ∀ d, Fintype.card (TopSet n d) ≤ n.choose d := by
    intro d
    rw [card_topSet]
    split_ifs with h2d hd0
    · subst hd0; simp
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  calc ∑ d ∈ Finset.range (D + 1), Fintype.card (TopSet n d)
      ≤ ∑ d ∈ Finset.range (D + 1), n.choose d := Finset.sum_le_sum fun d _ => hle_choose d
    _ ≤ (n + 1) ^ D := by
        induction D with
        | zero => simp
        | succ D ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hch : n.choose (D + 1) ≤ n ^ (D + 1) := by
            rw [Nat.choose_eq_descFactorial_div_factorial]
            exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n (D + 1))
          have hpow : n ^ (D + 1) ≤ n * (n + 1) ^ D := by
            rw [pow_succ']
            exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) D)
          nlinarith

/-! ### Young–Fourier coefficients and Filmus's Basis Theorem -/

/-- The Young–Fourier coefficient `f̂(B) = ⟨f, χ_B⟩ / ‖χ_B‖₂²` (for `r ≤ n / 2`) or
`⟨f, χ_{B̄}⟩ / ‖χ_{B̄}‖₂²` (for `r > n / 2`). -/
noncomputable def youngFourierCoeff {n r d : ℕ} (f : Slice n r → ℝ) (B : TopSet n d) : ℝ :=
  if 2 * r ≤ n then
    sliceInner f (fun x : Slice n r => chiBasis B x.1) /
      sliceNormSq (fun x : Slice n r => chiBasis B x.1)
  else
    sliceInner f (fun x : Slice n r => chiBasisDual B x.1) /
      sliceNormSq (fun x : Slice n r => chiBasisDual B x.1)

/-- For `2 r ≤ n`, the Young–Fourier coefficient simplifies to `⟨f, χ_B⟩ / ‖χ_B‖₂²`. -/
theorem youngFourierCoeff_of_le_half {n r d : ℕ} (hr : 2 * r ≤ n) (f : Slice n r → ℝ)
    (B : TopSet n d) :
    youngFourierCoeff f B =
      sliceInner f (fun x : Slice n r => chiBasis B x.1) /
        sliceNormSq (fun x : Slice n r => chiBasis B x.1) := by
  simp [youngFourierCoeff, hr]

/-- For `n < 2 r`, the Young–Fourier coefficient simplifies to `⟨f, χ_{B̄}⟩ / ‖χ_{B̄}‖₂²`. -/
theorem youngFourierCoeff_of_gt_half {n r d : ℕ} (hr : n < 2 * r) (f : Slice n r → ℝ)
    (B : TopSet n d) :
    youngFourierCoeff f B =
      sliceInner f (fun x : Slice n r => chiBasisDual B x.1) /
        sliceNormSq (fun x : Slice n r => chiBasisDual B x.1) := by
  simp [youngFourierCoeff, not_le.mpr hr]

/-- The dual basis has the exact same `L²` norm as the primal basis. -/
theorem sliceNormSq_chiBasisDual {n r d : ℕ} (B : TopSet n d) :
    sliceNormSq (fun x : Slice n r => chiBasisDual B x.1) =
      sliceNormSq (fun x : Slice n r => chiBasis B x.1) := by
  rw [sliceNormSq_eq_inner, sliceNormSq_eq_inner, sliceInner_eq_sum_div, sliceInner_eq_sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chiBasisDual_eq_neg_one_pow_mul]
  have hsq : ((-1 : ℝ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℝ) ^ d * chiBasis B x.1 * ((-1 : ℝ) ^ d * chiBasis B x.1)
      = ((-1 : ℝ) ^ d) ^ 2 * (chiBasis B x.1 * chiBasis B x.1) := by ring
    _ = chiBasis B x.1 * chiBasis B x.1 := by rw [hsq, one_mul]

/-- The dual basis has the exact same `L∞` norm as the primal basis. -/
theorem sliceSupNorm_chiBasisDual {n r d : ℕ} (B : TopSet n d) :
    sliceSupNorm (fun x : Slice n r => chiBasisDual B x.1) =
      sliceSupNorm (fun x : Slice n r => chiBasis B x.1) := by
  refine sliceSupNorm_congr_abs fun x => ?_
  rw [chiBasisDual_eq_neg_one_pow_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Filmus's Orthogonal Basis Theorem**:
for `r ≤ n / 2`, `{χ_B : B ∈ ℬ_{n, d}, d ≤ r}` is an orthogonal basis of `Slice n r → ℝ`,
so every `f : Slice n r → ℝ` has the unique expansion
`f(x) = ∑_{d ≤ r} ∑_{B ∈ ℬ_{n, d}} f̂(B) χ_B(x)`. -/
theorem filmus_orthogonal_basis {n r : ℕ} (hr : 2 * r ≤ n) (f : Slice n r → ℝ) :
    (∀ x : Slice n r,
      f x = ∑ d : Fin (r + 1), ∑ B : TopSet n d.1, youngFourierCoeff f B * chiBasis B x.1) ∧
    (∀ c : (Σ d : Fin (r + 1), TopSet n d.1) → ℝ,
      (∀ x : Slice n r, f x = ∑ p, c p * chiBasis p.2 x.1) →
      ∀ p, c p = youngFourierCoeff f p.2) := by
  let ι := Σ d : Fin (r + 1), TopSet n d.1
  let v : ι → (Slice n r → ℝ) := fun p x => chiBasis p.2 x.1
  have horth : ∀ p q : ι, p ≠ q → sliceInner (v p) (v q) = 0 := by
    intro p q hpq
    refine sliceInner_chiBasis_eq_zero p.2 q.2 ?_
    intro hEq
    apply hpq
    rcases p with ⟨⟨d₁, hd₁⟩, B₁⟩
    rcases q with ⟨⟨d₂, hd₂⟩, B₂⟩
    obtain ⟨rfl, hB⟩ := Sigma.mk.inj_iff.mp hEq
    exact Sigma.ext rfl hB
  have hnorm_pos : ∀ p : ι, 0 < sliceNormSq (v p) := fun p =>
    sliceNormSq_chiBasis_pos (by omega) (Nat.lt_succ_iff.mp p.1.2) (by have := p.1.2; omega) p.2
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hzero : sliceInner (∑ q : ι, c q • v q) (v p) = 0 := by
      rw [hc]
      exact sliceInner_zero_left (v p)
    have hexp : sliceInner (∑ q : ι, c q • v q) (v p) = c p * sliceNormSq (v p) := by
      have h1 : (∑ q : ι, c q • v q) = fun x => ∑ q : ι, c q * v q x := by
        funext x; simp
      rw [h1, sliceInner_sum_left]
      rw [Finset.sum_eq_single p]
      · rw [sliceInner_smul_left, ← sliceNormSq_eq_inner]
      · intro q _ hqp
        rw [sliceInner_smul_left, horth q p hqp, mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hexp] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (ne_of_gt (hnorm_pos p))
  have hcard : Fintype.card ι = Module.finrank ℝ (Slice n r → ℝ) := by
    rw [Module.finrank_pi, card_slice, card_sigma_topSet_eq_choose hr]
  let b : Module.Basis ι ℝ (Slice n r → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  have hspan : ∀ g : Slice n r → ℝ, ∃ c : ι → ℝ, ∀ x, g x = ∑ p : ι, c p * v p x := by
    intro g
    refine ⟨fun p => b.repr g p, fun x => ?_⟩
    have hsum := b.sum_repr g
    have hx := congrFun hsum x
    simpa [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx.symm
  have huniq : ∀ c : ι → ℝ,
      (∀ x : Slice n r, f x = ∑ p : ι, c p * v p x) →
      ∀ p : ι, c p = youngFourierCoeff f p.2 := by
    intro c hc p
    rw [youngFourierCoeff_of_le_half hr]
    have hinner : sliceInner f (v p) = c p * sliceNormSq (v p) := by
      have hf : f = fun x => ∑ q : ι, c q * v q x := funext hc
      rw [hf, sliceInner_sum_left, Finset.sum_eq_single p]
      · rw [sliceInner_smul_left, ← sliceNormSq_eq_inner]
      · intro q _ hqp
        rw [sliceInner_smul_left, horth q p hqp, mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hinner, mul_div_cancel_right₀ _ (ne_of_gt (hnorm_pos p))]
  obtain ⟨c, hc⟩ := hspan f
  have hceq := huniq c hc
  refine ⟨fun x => ?_, huniq⟩
  rw [hc x, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun B _ => ?_
  rw [hceq ⟨d, B⟩]

/-- **Boolean Duality Corollary**:
for `r > n / 2` (with `r ≤ n`), `{χ_{B̄} : B ∈ ℬ_{n, d}, d ≤ n - r}` is an orthogonal basis of
`Slice n r → ℝ`, with `‖χ_{B̄}‖₂² = ‖χ_B‖₂²` and `‖χ_{B̄}‖_∞ = ‖χ_B‖_∞`. -/
theorem filmus_dual_orthogonal_basis {n r : ℕ} (hr1 : n < 2 * r) (hr2 : r ≤ n)
    (f : Slice n r → ℝ) :
    (∀ x : Slice n r,
      f x = ∑ d : Fin (n - r + 1), ∑ B : TopSet n d.1,
        youngFourierCoeff f B * chiBasisDual B x.1) ∧
    (∀ c : (Σ d : Fin (n - r + 1), TopSet n d.1) → ℝ,
      (∀ x : Slice n r, f x = ∑ p, c p * chiBasisDual p.2 x.1) →
      ∀ p, c p = youngFourierCoeff f p.2) := by
  have hnr : 2 * (n - r) ≤ n := by omega
  let f' : Slice n (n - r) → ℝ := fun y => f ((sliceComplEquiv hr2).symm y)
  have hprimal := filmus_orthogonal_basis hnr f'
  have hcoeff : ∀ (d : ℕ) (B : TopSet n d),
      youngFourierCoeff f B = youngFourierCoeff f' B := by
    intro d B
    rw [youngFourierCoeff_of_gt_half hr1, youngFourierCoeff_of_le_half hnr]
    have hinner : sliceInner f (fun x : Slice n r => chiBasisDual B x.1) =
        sliceInner f' (fun y : Slice n (n - r) => chiBasis B y.1) := by
      have h := sliceInner_compl hr2 f' (fun y : Slice n (n - r) => chiBasis B y.1)
      rw [← h]
      congr 1
      · funext x
        dsimp only [f']
        rw [← sliceComplEquiv_apply hr2 x, (sliceComplEquiv hr2).symm_apply_apply x]
      · funext x
        rw [chiBasisDual_eq_compl]
        congr 1
        funext i
        exact (sliceCompl_val x i).symm
    have hnorm : sliceNormSq (fun x : Slice n r => chiBasisDual B x.1) =
        sliceNormSq (fun y : Slice n (n - r) => chiBasis B y.1) := by
      rw [sliceNormSq_eq_inner, sliceNormSq_eq_inner]
      have h := sliceInner_compl hr2 (fun y : Slice n (n - r) => chiBasis B y.1)
        (fun y : Slice n (n - r) => chiBasis B y.1)
      rw [← h]
      congr 1 <;>
      · funext x
        rw [chiBasisDual_eq_compl]
        congr 1
        funext i
        exact (sliceCompl_val x i).symm
    rw [hinner, hnorm]
  refine ⟨fun x => ?_, fun c hc p => ?_⟩
  · have hx := hprimal.1 (sliceCompl x)
    have hfx : f' (sliceCompl x) = f x := by
      dsimp only [f']
      rw [← sliceComplEquiv_apply hr2 x, (sliceComplEquiv hr2).symm_apply_apply x]
    rw [hfx] at hx
    rw [hx]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun B _ => ?_
    rw [hcoeff d.1 B, chiBasisDual_eq_compl]
    congr 2
    funext i
    exact sliceCompl_val x i
  · rw [hcoeff p.1.1 p.2]
    refine hprimal.2 c (fun y => ?_) p
    have hy := hc ((sliceComplEquiv hr2).symm y)
    dsimp only [f']
    rw [hy]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [chiBasisDual_eq_compl]
    congr 1
    funext i
    rw [sliceComplEquiv_symm_val hr2 y i, Bool.not_not]

/-! ### Fourier level weights on a slice -/

/-- Total Fourier weight `W^d(f) = ∑_{B ∈ ℬ_{n, d}} f̂(B)² ‖χ_B‖₂²` at level `d`. -/
noncomputable def sliceLevelWeight {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) : ℝ :=
  ∑ B : TopSet n d,
    youngFourierCoeff f B ^ 2 * sliceNormSq (fun x : Slice n r => chiBasis B x.1)

/-- Explicit sum formula for `sliceLevelWeight`. -/
theorem sliceLevelWeight_eq_sum {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    sliceLevelWeight f d =
      ∑ B : TopSet n d,
        youngFourierCoeff f B ^ 2 * sliceNormSq (fun x : Slice n r => chiBasis B x.1) := by rfl

/-- Weight `W^{> d}(f)` strictly above degree `d`. -/
noncomputable def sliceWeightGt {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) : ℝ :=
  ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => d < d'), sliceLevelWeight f d'

/-- Explicit sum formula for `sliceWeightGt`. -/
theorem sliceWeightGt_eq_sum {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    sliceWeightGt f d =
      ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => d < d'),
        sliceLevelWeight f d' := by rfl

/-- Weight `W^{≤ d}(f)` up to degree `d`. -/
noncomputable def sliceWeightLe {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) : ℝ :=
  ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => d' ≤ d), sliceLevelWeight f d'

/-- Explicit sum formula for `sliceWeightLe`. -/
theorem sliceWeightLe_eq_sum {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    sliceWeightLe f d =
      ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => d' ≤ d),
        sliceLevelWeight f d' := by rfl

theorem sliceLevelWeight_nonneg {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    0 ≤ sliceLevelWeight f d :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sliceNormSq_nonneg _)

theorem sliceWeightGt_nonneg {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    0 ≤ sliceWeightGt f d :=
  Finset.sum_nonneg fun d' _ => sliceLevelWeight_nonneg f d'

theorem sliceWeightLe_nonneg {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    0 ≤ sliceWeightLe f d :=
  Finset.sum_nonneg fun d' _ => sliceLevelWeight_nonneg f d'

theorem sliceWeightLe_add_sliceWeightGt {n r : ℕ} (f : Slice n r → ℝ) (d : ℕ) :
    sliceWeightLe f d + sliceWeightGt f d =
      ∑ d' ∈ Finset.range (min r (n - r) + 1), sliceLevelWeight f d' := by
  unfold sliceWeightLe sliceWeightGt
  have h := Finset.sum_filter_add_sum_filter_not (Finset.range (min r (n - r) + 1))
    (fun d' => d' ≤ d) (sliceLevelWeight f)
  simpa only [not_le] using h

/-- **Parseval's identity on a slice** for arbitrary real functions `f : Slice n r → ℝ`:
`∑_{d ≤ min(r, n - r)} W^d(f) = ‖f‖₂²`. -/
theorem slice_parseval {n r : ℕ} (hr : r ≤ n) (f : Slice n r → ℝ) :
    ∑ d ∈ Finset.range (min r (n - r) + 1), sliceLevelWeight f d = sliceNormSq f := by
  by_cases hhalf : 2 * r ≤ n
  · have hmin : min r (n - r) = r := Nat.min_eq_left (by omega)
    rw [hmin]
    have hexp := (filmus_orthogonal_basis hhalf f).1
    have hf : f = fun x =>
        ∑ d : Fin (r + 1), ∑ B : TopSet n d.1, youngFourierCoeff f B * chiBasis B x.1 :=
      funext hexp
    have hinner : sliceNormSq f =
        ∑ d : Fin (r + 1), ∑ B : TopSet n d.1,
          youngFourierCoeff f B * sliceInner (fun x : Slice n r => chiBasis B x.1) f := by
      rw [sliceNormSq_eq_inner]
      conv_lhs => arg 1; rw [hf]
      rw [sliceInner_sum_left]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sliceInner_sum_left]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [sliceInner_smul_left]
    rw [hinner, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold sliceLevelWeight
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [youngFourierCoeff_of_le_half hhalf, sliceInner_comm]
    have hpos : 0 < sliceNormSq (fun x : Slice n r => chiBasis B x.1) :=
      sliceNormSq_chiBasis_pos hr (Nat.lt_succ_iff.mp d.2) (by have := d.2; omega) B
    field_simp [ne_of_gt hpos]
  · have hgt : n < 2 * r := not_le.mp hhalf
    have hmin : min r (n - r) = n - r := Nat.min_eq_right (by omega)
    rw [hmin]
    have hexp := (filmus_dual_orthogonal_basis hgt hr f).1
    have hf : f = fun x =>
        ∑ d : Fin (n - r + 1), ∑ B : TopSet n d.1, youngFourierCoeff f B * chiBasisDual B x.1 :=
      funext hexp
    have hinner : sliceNormSq f =
        ∑ d : Fin (n - r + 1), ∑ B : TopSet n d.1,
          youngFourierCoeff f B * sliceInner (fun x : Slice n r => chiBasisDual B x.1) f := by
      rw [sliceNormSq_eq_inner]
      conv_lhs => arg 1; rw [hf]
      rw [sliceInner_sum_left]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sliceInner_sum_left]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [sliceInner_smul_left]
    rw [hinner, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold sliceLevelWeight
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [youngFourierCoeff_of_gt_half hgt, sliceInner_comm, sliceNormSq_chiBasisDual]
    have hpos : 0 < sliceNormSq (fun x : Slice n r => chiBasis B x.1) :=
      sliceNormSq_chiBasis_pos hr (by have := d.2; omega) (Nat.lt_succ_iff.mp d.2) B
    field_simp [ne_of_gt hpos]

/-- Plancherel / squared `L²` distance between `f` and a truncated Young–Fourier approximation
`g = ∑_{d ≤ D} ∑_{B ∈ ℬ_{n, d}} c(B) χ_B` (or `χ_{B̄}`). -/
theorem sliceNormSq_sub_approx {n r D : ℕ} (hr : r ≤ n) (hD : D ≤ min r (n - r))
    (f : Slice n r → ℝ) (c : ∀ d : ℕ, TopSet n d → ℝ) :
    sliceNormSq (fun x : Slice n r =>
        f x - ∑ d ∈ Finset.range (D + 1), ∑ B : TopSet n d,
          c d B * (if 2 * r ≤ n then chiBasis B x.1 else chiBasisDual B x.1)) =
      (∑ d ∈ Finset.range (D + 1), ∑ B : TopSet n d,
        (youngFourierCoeff f B - c d B) ^ 2 *
          sliceNormSq (fun x : Slice n r => chiBasis B x.1)) +
      sliceWeightGt f D := by
  let g : Slice n r → ℝ := fun x =>
    ∑ d ∈ Finset.range (D + 1), ∑ B : TopSet n d,
      c d B * (if 2 * r ≤ n then chiBasis B x.1 else chiBasisDual B x.1)
  have hg_coeff : ∀ d (hd : d ≤ min r (n - r)) (B : TopSet n d),
      youngFourierCoeff g B = if d ≤ D then c d B else 0 := by
    intro d hd B
    by_cases hhalf : 2 * r ≤ n
    · rw [youngFourierCoeff_of_le_half hhalf]
      have hg_eq : g = fun x =>
          ∑ d' ∈ Finset.range (D + 1), ∑ B' : TopSet n d', c d' B' * chiBasis B' x.1 := by
        funext x; simp [g, hhalf]
      rw [hg_eq, sliceInner_sum_left]
      by_cases hdD : d ≤ D
      · simp only [hdD, ↓reduceIte]
        rw [Finset.sum_eq_single d]
        · rw [sliceInner_sum_left, Finset.sum_eq_single B]
          · rw [sliceInner_smul_left, ← sliceNormSq_eq_inner]
            have hpos := sliceNormSq_chiBasis_pos hr (by omega : d ≤ r) (by omega : d ≤ n - r) B
            exact mul_div_cancel_right₀ _ (ne_of_gt hpos)
          · intro B' _ hne
            rw [sliceInner_smul_left,
              sliceInner_chiBasis_eq_zero B' B (by intro h; exact hne (by simpa using h)),
              mul_zero]
          · intro hB; exact absurd (Finset.mem_univ B) hB
        · intro d' _ hd'ne
          rw [sliceInner_sum_left]
          refine Finset.sum_eq_zero fun B' _ => ?_
          rw [sliceInner_smul_left,
            sliceInner_chiBasis_eq_zero B' B (by intro h; exact hd'ne (congrArg Sigma.fst h)),
            mul_zero]
        · intro hdmem; exact absurd (Finset.mem_range.mpr (by omega)) hdmem
      · simp only [hdD, ↓reduceIte]
        have hzero : (∑ d' ∈ Finset.range (D + 1),
            sliceInner (fun x : Slice n r => ∑ B' : TopSet n d', c d' B' * chiBasis B' x.1)
              (fun x : Slice n r => chiBasis B x.1)) = 0 := by
          refine Finset.sum_eq_zero fun d' hd' => ?_
          have hd'ne : d' ≠ d := by have := Finset.mem_range.mp hd'; omega
          rw [sliceInner_sum_left]
          refine Finset.sum_eq_zero fun B' _ => ?_
          rw [sliceInner_smul_left,
            sliceInner_chiBasis_eq_zero B' B (by intro h; exact hd'ne (congrArg Sigma.fst h)),
            mul_zero]
        rw [hzero, zero_div]
    · have hgt : n < 2 * r := not_le.mp hhalf
      rw [youngFourierCoeff_of_gt_half hgt]
      have hg_eq : g = fun x =>
          ∑ d' ∈ Finset.range (D + 1), ∑ B' : TopSet n d', c d' B' * chiBasisDual B' x.1 := by
        funext x; simp [g, hhalf]
      have horth_dual : ∀ d₁ d₂ (B₁ : TopSet n d₁) (B₂ : TopSet n d₂),
          (⟨d₁, B₁⟩ : Σ d, TopSet n d) ≠ ⟨d₂, B₂⟩ →
          sliceInner (fun x : Slice n r => chiBasisDual B₁ x.1)
            (fun x : Slice n r => chiBasisDual B₂ x.1) = 0 := by
        intro d₁ d₂ B₁ B₂ hne
        simp_rw [chiBasisDual_eq_neg_one_pow_mul]
        rw [sliceInner_smul_left, sliceInner_comm, sliceInner_smul_left, sliceInner_comm,
          sliceInner_chiBasis_eq_zero B₁ B₂ hne, mul_zero, mul_zero]
      rw [hg_eq, sliceInner_sum_left]
      by_cases hdD : d ≤ D
      · simp only [hdD, ↓reduceIte]
        rw [Finset.sum_eq_single d]
        · rw [sliceInner_sum_left, Finset.sum_eq_single B]
          · rw [sliceInner_smul_left, ← sliceNormSq_eq_inner]
            have hpos : 0 < sliceNormSq (fun x : Slice n r => chiBasisDual B x.1) := by
              rw [sliceNormSq_chiBasisDual]
              exact sliceNormSq_chiBasis_pos hr (by omega) (by omega) B
            exact mul_div_cancel_right₀ _ (ne_of_gt hpos)
          · intro B' _ hne
            rw [sliceInner_smul_left,
              horth_dual d d B' B (by intro h; exact hne (by simpa using h)), mul_zero]
          · intro hB; exact absurd (Finset.mem_univ B) hB
        · intro d' _ hd'ne
          rw [sliceInner_sum_left]
          refine Finset.sum_eq_zero fun B' _ => ?_
          rw [sliceInner_smul_left,
            horth_dual d' d B' B (by intro h; exact hd'ne (congrArg Sigma.fst h)), mul_zero]
        · intro hdmem; exact absurd (Finset.mem_range.mpr (by omega)) hdmem
      · simp only [hdD, ↓reduceIte]
        have hzero : (∑ d' ∈ Finset.range (D + 1),
            sliceInner (fun x : Slice n r => ∑ B' : TopSet n d', c d' B' * chiBasisDual B' x.1)
              (fun x : Slice n r => chiBasisDual B x.1)) = 0 := by
          refine Finset.sum_eq_zero fun d' hd' => ?_
          have hd'ne : d' ≠ d := by have := Finset.mem_range.mp hd'; omega
          rw [sliceInner_sum_left]
          refine Finset.sum_eq_zero fun B' _ => ?_
          rw [sliceInner_smul_left,
            horth_dual d' d B' B (by intro h; exact hd'ne (congrArg Sigma.fst h)), mul_zero]
        rw [hzero, zero_div]
  have hsub_coeff : ∀ d (B : TopSet n d),
      youngFourierCoeff (fun x => f x - g x) B =
        youngFourierCoeff f B - youngFourierCoeff g B := by
    intro d B
    unfold youngFourierCoeff
    split_ifs <;> rw [sliceInner_sub_left, sub_div]
  rw [← slice_parseval hr (fun x => f x - g x), ← sliceWeightLe_add_sliceWeightGt _ D]
  congr 1
  · unfold sliceWeightLe
    have hfilt : (Finset.range (min r (n - r) + 1)).filter (fun d' => d' ≤ D) =
        Finset.range (D + 1) := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdD : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    unfold sliceLevelWeight
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hsub_coeff, hg_coeff d (hdD.trans hD) B]
    simp only [hdD, ↓reduceIte]
  · unfold sliceWeightGt
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d ≤ min r (n - r) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
    have hd2 : D < d := (Finset.mem_filter.mp hd).2
    unfold sliceLevelWeight
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hsub_coeff, hg_coeff d hd1 B]
    simp only [not_le.mpr hd2, ↓reduceIte, sub_zero]

end CslibFrontier.Foundations.BooleanAnalysis
