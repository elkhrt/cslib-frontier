module

public import CslibFrontier.Computability.Circuit.Arithmetic.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.Monotone.Structure

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Decomposition and Discrepancy-Sensitivity Bounds for Monotone Circuits

This module establishes a quantitative connection between best-partition communication discrepancy
and the monotone arithmetic circuit complexity of small perturbations of the complete
set-multilinear polynomial `F_{n,m}`:

- **Rectangular decomposition**: every monotone polynomial decomposes into a positive linear
  combination of `{0, 1}`-coefficient polynomials whose weights sum to its `L∞` norm
  (`monotone_eq_sum_zeroOne`), and every monotone ordered product `a * b` on disjoint block sets
  decomposes into a positive linear combination of `{0, 1}`-rectangular products
  (`monotone_product_rectangular_decomp`).
- **Signed measure bounds**: the signed measure `signedMeasure` induced by a distribution `Δ`
  and a `{0, 1}`-coefficient set-multilinear polynomial `f` satisfies `|ℳ(a * b)| ≤ γ` on
  unit-norm nearly-balanced products (`signedMeasure_product_le`) and `|ℳ(F_{n,m} ± ε * f)| ≥ ε / 3`
  when `γ < 1 / 3` and `ε ≥ 6γ / (1 - 3γ)` (`signedMeasure_sub_ge`, `signedMeasure_add_ge`).
- **Discrepancy-sensitivity lower bounds**: any monotone arithmetic circuit computing
  `F_{n,m} - ε * f` has size at least `ε / (3γ)` (`discrepancy_sensitivity_sub`), and any
  monotone arithmetic circuit computing `F_{n,m} + ε * f` has size at least
  `ε / (3 * (1 + ε) * γ)` (`discrepancy_sensitivity_add_general`), sharpening to `ε / (6γ)` for
  `ε ≤ 1` (`discrepancy_sensitivity_add`).

## Main definitions

- `CslibFrontier.Circuit.Arithmetic.Monotone.signedMeasure`

## Main results

- `CslibFrontier.Circuit.Arithmetic.Monotone.monotone_eq_sum_zeroOne`
- `CslibFrontier.Circuit.Arithmetic.Monotone.polyInfNorm_mul_disjoint`
- `CslibFrontier.Circuit.Arithmetic.Monotone.monotone_product_rectangular_decomp`
- `CslibFrontier.Circuit.Arithmetic.Monotone.abs_signedMeasure_product_le_norm_mul`
- `CslibFrontier.Circuit.Arithmetic.Monotone.signedMeasure_product_le`
- `CslibFrontier.Circuit.Arithmetic.Monotone.signedMeasure_sub_ge`
- `CslibFrontier.Circuit.Arithmetic.Monotone.signedMeasure_add_ge`
- `CslibFrontier.Circuit.Arithmetic.Monotone.discrepancy_sensitivity_sub`
- `CslibFrontier.Circuit.Arithmetic.Monotone.discrepancy_sensitivity_add_general`
- `CslibFrontier.Circuit.Arithmetic.Monotone.discrepancy_sensitivity_add`
-/

public section

namespace CslibFrontier.Circuit.Arithmetic.Monotone

open Finset MvPolynomial Cslib.Circuits Cslib.Communication

/-! ### 1. Rectangular Decomposition of Monotone Polynomials -/

section RectangularDecomp

private theorem monotone_eq_sum_zeroOne_aux {σ : Type*} :
    ∀ (k : ℕ) (a : MvPolynomial σ ℝ), IsMonotonePoly a → a.support.card ≤ k →
      ∃ (r : ℕ) (w : Fin r → ℝ) (α : Fin r → MvPolynomial σ ℝ),
        (∀ i, 0 < w i) ∧
        (∀ i, IsZeroOnePoly (α i)) ∧
        (∀ i, (α i).support ⊆ a.support) ∧
        (∑ i : Fin r, w i = polyInfNorm a) ∧
        a = ∑ i : Fin r, w i • α i := by
  intro k
  induction k with
  | zero =>
    intro a _ hcard
    have h0 : a = 0 := MvPolynomial.support_eq_empty.mp (Finset.card_eq_zero.mp
      (Nat.eq_zero_of_le_zero hcard))
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, ?_, ?_⟩ <;> simp [h0]
  | succ k ih =>
    intro a ha hcard
    classical
    by_cases hne : a.support.Nonempty
    · let pmin : ℝ := a.support.inf' hne (fun m ↦ a.coeff m)
      obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun m ↦ a.coeff m)
      have hpmin_pos : 0 < pmin := by
        change 0 < a.support.inf' hne (fun m ↦ a.coeff m)
        rw [hm₀_eq]
        exact lt_of_le_of_ne (ha.coeff_nonneg m₀) (Ne.symm (MvPolynomial.mem_support_iff.mp hm₀))
      have hpmin_le : ∀ m ∈ a.support, pmin ≤ a.coeff m :=
        fun m hm ↦ Finset.inf'_le (fun m ↦ a.coeff m) hm
      let α₀ : MvPolynomial σ ℝ := ∑ m ∈ a.support, MvPolynomial.monomial m (1 : ℝ)
      have hα₀_coeff : ∀ m, α₀.coeff m = if m ∈ a.support then 1 else 0 := by
        intro m
        simp only [α₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hm : m ∈ a.support
        · rw [ite_eq_left hm, Finset.sum_eq_single m]
          · simp
          · intro m' _ hm'
            exact ite_eq_right hm'
          · intro hnot; exact absurd hm hnot
        · rw [ite_eq_right hm]
          exact Finset.sum_eq_zero fun m' hm' ↦ ite_eq_right (fun h : m' = m ↦ hm (h ▸ hm'))
      have hα₀_zo : IsZeroOnePoly α₀ := isZeroOnePoly_of_forall fun m ↦ by
        rw [hα₀_coeff]; split_ifs <;> simp
      have hα₀_supp : α₀.support ⊆ a.support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff, hα₀_coeff] at hm
        by_contra hnot
        simp [hnot] at hm
      let a' : MvPolynomial σ ℝ := a - pmin • α₀
      have ha'_coeff : ∀ m, a'.coeff m = if m ∈ a.support then a.coeff m - pmin else 0 := by
        intro m
        rw [coeff_sub_eq, MvPolynomial.coeff_smul, smul_eq_mul, hα₀_coeff]
        by_cases hm : m ∈ a.support
        · simp [hm]
        · simp [hm, MvPolynomial.notMem_support_iff.mp hm]
      have ha'_mono : IsMonotonePoly a' := isMonotonePoly_of_forall fun m ↦ by
        rw [ha'_coeff]
        split_ifs with hm
        · linarith [hpmin_le m hm]
        · exact le_rfl
      have ha'_supp : a'.support ⊆ a.support.erase m₀ := by
        intro m hm
        rw [MvPolynomial.mem_support_iff, ha'_coeff] at hm
        by_cases hmem : m ∈ a.support
        · rw [ite_eq_left hmem] at hm
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hm ?_, hmem⟩
          rw [heq]
          change a.coeff m₀ - a.support.inf' hne (fun m ↦ a.coeff m) = 0
          rw [hm₀_eq, sub_self]
        · simp [hmem] at hm
      have ha'_card : a'.support.card ≤ k := by
        have hlt := (Finset.card_le_card ha'_supp).trans_eq (Finset.card_erase_of_mem hm₀)
        have hpos : 0 < a.support.card := hne.card_pos
        omega
      have hnorm_eq : polyInfNorm a' + pmin = polyInfNorm a := by
        refine le_antisymm ?_ ?_
        · have hle_a' : polyInfNorm a' ≤ polyInfNorm a - pmin := by
            refine polyInfNorm_le_of_forall ?_ fun m ↦ ?_
            · linarith [ha.coeff_le_polyInfNorm m₀, hm₀_eq]
            · rw [abs_of_nonneg (ha'_mono.coeff_nonneg m), ha'_coeff]
              split_ifs with hm
              · linarith [ha.coeff_le_polyInfNorm m]
              · linarith [ha.coeff_le_polyInfNorm m₀, hm₀_eq]
          linarith
        · refine polyInfNorm_le_of_forall (add_nonneg (polyInfNorm_nonneg a') hpmin_pos.le)
            fun m ↦ ?_
          rw [abs_of_nonneg (ha.coeff_nonneg m)]
          by_cases hm : m ∈ a.support
          · have h1 : a.coeff m - pmin ≤ polyInfNorm a' := by
              have := ha'_mono.coeff_le_polyInfNorm m
              rwa [ha'_coeff, ite_eq_left hm] at this
            linarith
          · rw [MvPolynomial.notMem_support_iff.mp hm]
            linarith [polyInfNorm_nonneg a']
      obtain ⟨r, w, α, hw, hzo, hsupp, hsum_w, heq_a'⟩ := ih a' ha'_mono ha'_card
      refine ⟨r + 1, Fin.cons pmin w, Fin.cons α₀ α, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hpmin_pos hw i
      · intro i; refine Fin.cases hα₀_zo hzo i
      · intro i
        refine Fin.cases hα₀_supp
          (fun j ↦ (hsupp j).trans (ha'_supp.trans (Finset.erase_subset _ _))) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← heq_a']
        simp [a']
    · have h0 : a = 0 := MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, ?_, ?_⟩ <;> simp [h0]

/-- Any monotone polynomial `a` can be written as a
finite positive linear combination `∑ i, w i • α i` of `{0, 1}`-coefficient polynomials with
`∑ i, w i = ‖a‖_∞` and `(α i).support ⊆ a.support`. -/
theorem monotone_eq_sum_zeroOne {σ : Type*} {a : MvPolynomial σ ℝ} (ha : IsMonotonePoly a) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (α : Fin r → MvPolynomial σ ℝ),
      (∀ i, 0 < w i) ∧
      (∀ i, IsZeroOnePoly (α i)) ∧
      (∀ i, (α i).support ⊆ a.support) ∧
      (∑ i : Fin r, w i = polyInfNorm a) ∧
      a = ∑ i : Fin r, w i • α i :=
  monotone_eq_sum_zeroOne_aux a.support.card a ha le_rfl

/-- Partial exponent vector of a map on a subset `S ⊆ Fin n`. -/
private noncomputable def partialExp {n m : ℕ} (S : Finset (Fin n))
    (τ : {i : Fin n // i ∈ S} → Fin m) : (Fin n × Fin m) →₀ ℕ :=
  ∑ i : {i : Fin n // i ∈ S}, Finsupp.single (i.1, τ i) 1

private theorem partialExp_apply {n m : ℕ} (S : Finset (Fin n))
    (τ : {i : Fin n // i ∈ S} → Fin m) (i : Fin n) (j : Fin m) :
    partialExp S τ (i, j) = if h : i ∈ S then if τ ⟨i, h⟩ = j then 1 else 0 else 0 := by
  classical
  unfold partialExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro k _ hki
      have hne : k.1 ≠ i := fun h ↦ hki (Subtype.ext h)
      simp [hne]
    · simp
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.1 ≠ i := fun h ↦ hi (h ▸ k.2)
    simp [hne]

private theorem partialExp_injective {n m : ℕ} (S : Finset (Fin n)) :
    Function.Injective (partialExp (n := n) (m := m) S) := by
  intro τ₁ τ₂ h
  funext ⟨i, hi⟩
  have heq := DFunLike.congr_fun h (i, τ₁ ⟨i, hi⟩)
  rw [partialExp_apply, partialExp_apply, dite_eq_left hi, dite_eq_left hi, ite_eq_left rfl] at heq
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at heq
  exact Nat.one_ne_zero heq

private theorem partialExp_add_compl {n m : ℕ} (A : Finset (Fin n))
    (τ : {i : Fin n // i ∈ A} → Fin m) (θ : {i : Fin n // i ∉ A} → Fin m) :
    partialExp A τ + partialExp Aᶜ (fun i ↦ θ ⟨i.1, Finset.mem_compl.mp i.2⟩) =
      setMultilinearExp (combineMaps A τ θ) := by
  ext ⟨i, j⟩
  rw [Finsupp.add_apply, partialExp_apply, partialExp_apply, setMultilinearExp_apply]
  by_cases hi : i ∈ A
  · have hic : i ∉ Aᶜ := by simp [hi]
    simp [hi, hic]
  · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
    simp [hi, hic]

private theorem partialExp_eq_blockMonomial {n m : ℕ} (S : Finset (Fin n))
    (τ : {i : Fin n // i ∈ S} → Fin m) :
    partialExp S τ = MvPolynomial.blockMonomial (Prod.fst : Fin n × Fin m → Fin n) S
      (fun i ↦ ⟨(i.1, τ i), rfl⟩) := by
  ext ⟨i, j⟩
  rw [partialExp_apply, MvPolynomial.blockMonomial_apply]
  by_cases hi : i ∈ S
  · simp [hi, Prod.mk.injEq]
  · simp [hi]

private theorem coeff_mul_partialExp_disjoint {n m : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    {a b : MvPolynomial (Fin n × Fin m) ℝ}
    (ha : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) S a)
    (hb : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) T b)
    (τ : {i : Fin n // i ∈ S} → Fin m) (θ : {i : Fin n // i ∈ T} → Fin m) :
    (a * b).coeff (partialExp S τ + partialExp T θ) =
      a.coeff (partialExp S τ) * b.coeff (partialExp T θ) := by
  classical
  let r : MvPolynomial.BlockChoice (Prod.fst : Fin n × Fin m → Fin n) S :=
    fun i ↦ ⟨(i.1, τ i), rfl⟩
  let c : MvPolynomial.BlockChoice (Prod.fst : Fin n × Fin m → Fin n) T :=
    fun i ↦ ⟨(i.1, θ i), rfl⟩
  have h := MvPolynomial.coeff_mul_blockMonomial ha hb hST
    Finset.subset_union_left Finset.subset_union_right r c
  rw [partialExp_eq_blockMonomial, partialExp_eq_blockMonomial, h]
  have h1 : MvPolynomial.blockMonomial Prod.fst (S ∩ S)
        (MvPolynomial.BlockChoice.restrict Finset.inter_subset_left r) +
      MvPolynomial.blockMonomial Prod.fst (T ∩ S)
        (MvPolynomial.BlockChoice.restrict Finset.inter_subset_left c) =
      MvPolynomial.blockMonomial Prod.fst S r := by
    ext ⟨i, j⟩
    rw [Finsupp.add_apply, MvPolynomial.blockMonomial_inter_apply,
      MvPolynomial.blockMonomial_inter_apply]
    by_cases hi : i ∈ S
    · have hiT : i ∉ T := Finset.disjoint_left.mp hST hi
      simp [hi, MvPolynomial.blockMonomial_apply_of_notMem Prod.fst c (v := (i, j)) hiT]
    · simp [hi, MvPolynomial.blockMonomial_apply_of_notMem Prod.fst r (v := (i, j)) hi]
  have h2 : MvPolynomial.blockMonomial Prod.fst (S ∩ T)
        (MvPolynomial.BlockChoice.restrict Finset.inter_subset_left r) +
      MvPolynomial.blockMonomial Prod.fst (T ∩ T)
        (MvPolynomial.BlockChoice.restrict Finset.inter_subset_left c) =
      MvPolynomial.blockMonomial Prod.fst T c := by
    ext ⟨i, j⟩
    rw [Finsupp.add_apply, MvPolynomial.blockMonomial_inter_apply,
      MvPolynomial.blockMonomial_inter_apply]
    by_cases hi : i ∈ T
    · have hiS : i ∉ S := Finset.disjoint_right.mp hST hi
      simp [hi, MvPolynomial.blockMonomial_apply_of_notMem Prod.fst r (v := (i, j)) hiS]
    · simp [hi, MvPolynomial.blockMonomial_apply_of_notMem Prod.fst c (v := (i, j)) hi]
  rw [h1, h2]

/-- For monotone set-multilinear polynomials `a` and `b` on disjoint block sets `S` and `T`,
the `L∞` norm is multiplicative: `‖a * b‖_∞ = ‖a‖_∞ * ‖b‖_∞`. -/
theorem polyInfNorm_mul_disjoint {n m : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    {a b : MvPolynomial (Fin n × Fin m) ℝ}
    (ha_mono : IsMonotonePoly a) (hb_mono : IsMonotonePoly b)
    (ha_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) S a)
    (hb_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) T b) :
    polyInfNorm (a * b) = polyInfNorm a * polyInfNorm b := by
  classical
  have hab_mono : IsMonotonePoly (a * b) := ha_mono.mul hb_mono
  refine le_antisymm ?_ ?_
  · refine polyInfNorm_le_of_forall
      (mul_nonneg (polyInfNorm_nonneg a) (polyInfNorm_nonneg b)) fun e ↦ ?_
    rw [abs_of_nonneg (hab_mono.coeff_nonneg e)]
    by_cases he : e ∈ (a * b).support
    · obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
      obtain ⟨r, hr⟩ := ha_sm e₁ he₁
      obtain ⟨c, hc⟩ := hb_sm e₂ he₂
      let τ : {i : Fin n // i ∈ S} → Fin m := fun i ↦ (r i).1.2
      let θ : {i : Fin n // i ∈ T} → Fin m := fun i ↦ (c i).1.2
      have hτ : partialExp S τ = e₁ := by
        rw [← hr, partialExp_eq_blockMonomial]
        congr 1; funext i; exact Subtype.ext (Prod.ext (r i).2.symm rfl)
      have hθ : partialExp T θ = e₂ := by
        rw [← hc, partialExp_eq_blockMonomial]
        congr 1; funext i; exact Subtype.ext (Prod.ext (c i).2.symm rfl)
      rw [← hτ, ← hθ, coeff_mul_partialExp_disjoint hST ha_sm hb_sm]
      exact mul_le_mul (ha_mono.coeff_le_polyInfNorm _) (hb_mono.coeff_le_polyInfNorm _)
        (hb_mono.coeff_nonneg _) (polyInfNorm_nonneg a)
    · rw [MvPolynomial.notMem_support_iff.mp he]
      exact mul_nonneg (polyInfNorm_nonneg a) (polyInfNorm_nonneg b)
  · by_cases ha0 : a.support.Nonempty
    · by_cases hb0 : b.support.Nonempty
      · obtain ⟨e₁, he₁, he₁_eq⟩ := Finset.exists_mem_eq_sup' ha0 (fun e ↦ |a.coeff e|)
        obtain ⟨e₂, he₂, he₂_eq⟩ := Finset.exists_mem_eq_sup' hb0 (fun e ↦ |b.coeff e|)
        obtain ⟨r, hr⟩ := ha_sm e₁ he₁
        obtain ⟨c, hc⟩ := hb_sm e₂ he₂
        let τ : {i : Fin n // i ∈ S} → Fin m := fun i ↦ (r i).1.2
        let θ : {i : Fin n // i ∈ T} → Fin m := fun i ↦ (c i).1.2
        have hτ : partialExp S τ = e₁ := by
          rw [← hr, partialExp_eq_blockMonomial]
          congr 1; funext i; exact Subtype.ext (Prod.ext (r i).2.symm rfl)
        have hθ : partialExp T θ = e₂ := by
          rw [← hc, partialExp_eq_blockMonomial]
          congr 1; funext i; exact Subtype.ext (Prod.ext (c i).2.symm rfl)
        have hna : polyInfNorm a = a.coeff e₁ := by
          rw [polyInfNorm_eq_sup'_of_nonempty ha0, he₁_eq,
            abs_of_nonneg (ha_mono.coeff_nonneg e₁)]
        have hnb : polyInfNorm b = b.coeff e₂ := by
          rw [polyInfNorm_eq_sup'_of_nonempty hb0, he₂_eq,
            abs_of_nonneg (hb_mono.coeff_nonneg e₂)]
        rw [hna, hnb, ← hτ, ← hθ, ← coeff_mul_partialExp_disjoint hST ha_sm hb_sm]
        exact hab_mono.coeff_le_polyInfNorm _
      · have hb_zero : b = 0 := MvPolynomial.support_eq_empty.mp
          (Finset.not_nonempty_iff_eq_empty.mp hb0)
        simp [hb_zero]
    · have ha_zero : a = 0 := MvPolynomial.support_eq_empty.mp
        (Finset.not_nonempty_iff_eq_empty.mp ha0)
      simp [ha_zero]

/-- Rectangular decomposition of a monotone ordered product: let `a * b` be a product of
monotone set-multilinear polynomials
on disjoint block sets `S` and `T`. Then `a * b` can be written as a positive linear combination
`∑ p, w p • (α p.1 * β p.2)` of `{0, 1}`-coefficient rectangular products with
`∑ p, w p = ‖a * b‖_∞`. -/
theorem monotone_product_rectangular_decomp {n m : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    {a b : MvPolynomial (Fin n × Fin m) ℝ}
    (ha_mono : IsMonotonePoly a) (hb_mono : IsMonotonePoly b)
    (ha_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) S a)
    (hb_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) T b) :
    ∃ (r₁ r₂ : ℕ) (w : Fin r₁ × Fin r₂ → ℝ)
      (α : Fin r₁ → MvPolynomial (Fin n × Fin m) ℝ)
      (β : Fin r₂ → MvPolynomial (Fin n × Fin m) ℝ),
      (∀ p, 0 < w p) ∧
      (∀ i, IsZeroOnePoly (α i) ∧ MvPolynomial.IsSetMultilinear Prod.fst S (α i)) ∧
      (∀ j, IsZeroOnePoly (β j) ∧ MvPolynomial.IsSetMultilinear Prod.fst T (β j)) ∧
      (∑ p : Fin r₁ × Fin r₂, w p = polyInfNorm (a * b)) ∧
      a * b = ∑ p : Fin r₁ × Fin r₂, w p • (α p.1 * β p.2) := by
  obtain ⟨r₁, w₁, α, hw₁, hzo₁, hsupp₁, hsum₁, ha_eq⟩ := monotone_eq_sum_zeroOne ha_mono
  obtain ⟨r₂, w₂, β, hw₂, hzo₂, hsupp₂, hsum₂, hb_eq⟩ := monotone_eq_sum_zeroOne hb_mono
  refine ⟨r₁, r₂, fun p ↦ w₁ p.1 * w₂ p.2, α, β,
    fun p ↦ mul_pos (hw₁ p.1) (hw₂ p.2),
    fun i ↦ ⟨hzo₁ i, fun e he ↦ ha_sm e (hsupp₁ i he)⟩,
    fun j ↦ ⟨hzo₂ j, fun e he ↦ hb_sm e (hsupp₂ j he)⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hsum₁, hsum₂,
      polyInfNorm_mul_disjoint hST ha_mono hb_mono ha_sm hb_sm]
  · conv_lhs => rw [ha_eq, hb_eq]
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm]

end RectangularDecomp

/-! ### 2. The Signed Measure `ℳ` and & 4.2 -/

/-- The signed linear measure `ℳ` on polynomials induced by a distribution `Δ` over
`Fin n → Fin m` and a `{0, 1}`-coefficient set-multilinear polynomial `f`:
`ℳ(κ_ν) = +Δ(ν)` if `f[κ_ν] = 1` and `-Δ(ν)` otherwise. -/
noncomputable def signedMeasure {n m : ℕ} (Δ : PMF (Fin n → Fin m))
    (f p : MvPolynomial (Fin n × Fin m) ℝ) : ℝ := by
  classical
  exact ∑ ν : Fin n → Fin m,
    p.coeff (setMultilinearExp ν) * (Δ ν).toReal *
      (if f.coeff (setMultilinearExp ν) = 1 then 1 else -1)

section SignedMeasureProps

variable {n m : ℕ} (Δ : PMF (Fin n → Fin m)) (f : MvPolynomial (Fin n × Fin m) ℝ)

/-- `signedMeasure` is additive in the polynomial argument. -/
theorem signedMeasure_add (p q : MvPolynomial (Fin n × Fin m) ℝ) :
    signedMeasure Δ f (p + q) = signedMeasure Δ f p + signedMeasure Δ f q := by
  classical
  unfold signedMeasure
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

/-- `signedMeasure` respects subtraction in the polynomial argument. -/
theorem signedMeasure_sub (p q : MvPolynomial (Fin n × Fin m) ℝ) :
    signedMeasure Δ f (p - q) = signedMeasure Δ f p - signedMeasure Δ f q := by
  classical
  unfold signedMeasure
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [coeff_sub_eq]
  ring

/-- `signedMeasure` is homogeneous under scalar multiplication. -/
theorem signedMeasure_smul (c : ℝ) (p : MvPolynomial (Fin n × Fin m) ℝ) :
    signedMeasure Δ f (c • p) = c * signedMeasure Δ f p := by
  classical
  unfold signedMeasure
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

/-- `signedMeasure` pulls out constant polynomial factors `C c`. -/
theorem signedMeasure_C_mul (c : ℝ) (p : MvPolynomial (Fin n × Fin m) ℝ) :
    signedMeasure Δ f (MvPolynomial.C c * p) = c * signedMeasure Δ f p := by
  rw [MvPolynomial.C_mul', signedMeasure_smul]

/-- `signedMeasure` commutes with finite sums. -/
theorem signedMeasure_sum {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial (Fin n × Fin m) ℝ) :
    signedMeasure Δ f (∑ i ∈ s, p i) = ∑ i ∈ s, signedMeasure Δ f (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signedMeasure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, signedMeasure_add, ih, Finset.sum_insert ha]

/-- For a `{0, 1}`-rectangular product `α * β` on `(A, Aᶜ)`, `|ℳ(α * β)|` is bounded by the
communication discrepancy `Disc_{Δ_A, Δ_B}(C_P^f)`. -/
private theorem abs_signedMeasure_rect_le {A : Finset (Fin n)}
    {α β : MvPolynomial (Fin n × Fin m) ℝ}
    (hα_zo : IsZeroOnePoly α) (hβ_zo : IsZeroOnePoly β)
    (hα_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) A α)
    (hβ_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Aᶜ β) :
    |signedMeasure Δ f (α * β)| ≤ discrepancy (splitPMF A Δ) (commFunc f A) := by
  classical
  let RA : Finset ({i : Fin n // i ∈ A} → Fin m) :=
    Finset.univ.filter fun τ ↦ α.coeff (partialExp A τ) = 1
  let RB : Finset ({i : Fin n // i ∉ A} → Fin m) :=
    Finset.univ.filter fun θ ↦
      β.coeff (partialExp Aᶜ (fun i ↦ θ ⟨i.1, Finset.mem_compl.mp i.2⟩)) = 1
  have hsum_eq : signedMeasure Δ f (α * β) =
      -(∑ τ ∈ RA, ∑ θ ∈ RB,
        (splitPMF A Δ (τ, θ)).toReal * Cslib.BitString.signVal (commFunc f A τ θ)) := by
    unfold signedMeasure
    rw [← Equiv.sum_comp (splitFunEquiv A).symm, Fintype.sum_prod_type]
    rw [← Finset.sum_neg_distrib]
    have houter : ∀ τ : {i : Fin n // i ∈ A} → Fin m,
        ∑ θ : {i : Fin n // i ∉ A} → Fin m,
            (α * β).coeff (setMultilinearExp ((splitFunEquiv A).symm (τ, θ))) *
              (Δ ((splitFunEquiv A).symm (τ, θ))).toReal *
              (if f.coeff (setMultilinearExp ((splitFunEquiv A).symm (τ, θ))) = 1 then 1 else -1) =
          if τ ∈ RA then
            -(∑ θ ∈ RB, (splitPMF A Δ (τ, θ)).toReal * Cslib.BitString.signVal (commFunc f A τ θ))
          else 0 := by
      intro τ
      have hterm : ∀ θ : {i : Fin n // i ∉ A} → Fin m,
          (α * β).coeff (setMultilinearExp (combineMaps A τ θ)) =
            (if τ ∈ RA then 1 else 0) * (if θ ∈ RB then 1 else 0) := by
        intro θ
        rw [← partialExp_add_compl A τ θ,
          coeff_mul_partialExp_disjoint disjoint_compl_right hα_sm hβ_sm]
        have h1 : α.coeff (partialExp A τ) = if τ ∈ RA then 1 else 0 := by
          rcases hα_zo.coeff_eq_zero_or_one (partialExp A τ) with h | h <;> simp [RA, h]
        have h2 : β.coeff (partialExp Aᶜ (fun i ↦ θ ⟨i.1, Finset.mem_compl.mp i.2⟩)) =
            if θ ∈ RB then 1 else 0 := by
          rcases hβ_zo.coeff_eq_zero_or_one
            (partialExp Aᶜ (fun i ↦ θ ⟨i.1, Finset.mem_compl.mp i.2⟩)) with h | h <;> simp [RB, h]
        rw [h1, h2]
      by_cases hτ : τ ∈ RA
      · rw [ite_eq_left hτ, ← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [splitFunEquiv_symm_apply]
        rw [hterm θ, ite_eq_left hτ, one_mul, splitPMF_apply]
        by_cases hθ : θ ∈ RB
        · have hβ1 : β.coeff (partialExp Aᶜ fun i ↦ θ ⟨i.1, Finset.mem_compl.mp i.2⟩) = 1 :=
            (Finset.mem_filter.mp hθ).2
          rw [ite_eq_left hθ, one_mul, ite_eq_left hβ1]
          by_cases hf1 : f.coeff (setMultilinearExp (combineMaps A τ θ)) = 1
          · have hc : commFunc f A τ θ = true := (commFunc_eq_true_iff f A τ θ).mpr hf1
            simp [hf1, hc, Cslib.BitString.signVal]
          · have hc : commFunc f A τ θ = false := by
              cases h : commFunc f A τ θ
              · rfl
              · exact absurd ((commFunc_eq_true_iff f A τ θ).mp h) hf1
            simp [hf1, hc, Cslib.BitString.signVal]
        · have hβne : β.coeff (partialExp Aᶜ fun i ↦ θ ⟨i.1, Finset.mem_compl.mp i.2⟩) ≠ 1 :=
            fun h ↦ hθ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [ite_eq_right hθ, zero_mul, ite_eq_right hβne, zero_mul]
      · rw [ite_eq_right hτ]
        refine Finset.sum_eq_zero fun θ _ ↦ ?_
        rw [splitFunEquiv_symm_apply]
        rw [hterm θ, ite_eq_right hτ, zero_mul, zero_mul, zero_mul]
    simp_rw [houter, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_eq, abs_neg]
  exact abs_sum_le_discrepancy (splitPMF A Δ) (commFunc f A) RA RB

/-- Scaled signed-measure upper bound: for every distribution `Δ`, every
partition `(A, Aᶜ)`, and monotone set-multilinear polynomials `a` on `A` and `b` on `Aᶜ`,
`|ℳ(a * b)| ≤ ‖a * b‖_∞ * Disc_{Δ_A, Δ_B}(C_P^f)`. -/
theorem abs_signedMeasure_product_le_norm_mul {A : Finset (Fin n)}
    {a b : MvPolynomial (Fin n × Fin m) ℝ}
    (ha_mono : IsMonotonePoly a) (hb_mono : IsMonotonePoly b)
    (ha_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) A a)
    (hb_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Aᶜ b) :
    |signedMeasure Δ f (a * b)| ≤
      polyInfNorm (a * b) * discrepancy (splitPMF A Δ) (commFunc f A) := by
  obtain ⟨r₁, r₂, w, α, β, hw, hα, hβ, hsum_w, hdecomp⟩ :=
    monotone_product_rectangular_decomp disjoint_compl_right ha_mono hb_mono ha_sm hb_sm
  conv_lhs => rw [hdecomp, signedMeasure_sum]
  calc |∑ p : Fin r₁ × Fin r₂, signedMeasure Δ f (w p • (α p.1 * β p.2))|
      ≤ ∑ p : Fin r₁ × Fin r₂, |signedMeasure Δ f (w p • (α p.1 * β p.2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : Fin r₁ × Fin r₂, w p * |signedMeasure Δ f (α p.1 * β p.2)| := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [signedMeasure_smul, abs_mul, abs_of_pos (hw p)]
    _ ≤ ∑ p : Fin r₁ × Fin r₂, w p * discrepancy (splitPMF A Δ) (commFunc f A) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left
            (abs_signedMeasure_rect_le Δ f (hα p.1).1 (hβ p.2).1 (hα p.1).2 (hβ p.2).2)
            (hw p).le
    _ = (∑ p : Fin r₁ × Fin r₂, w p) * discrepancy (splitPMF A Δ) (commFunc f A) := by
        rw [Finset.sum_mul]
    _ = polyInfNorm (a * b) * discrepancy (splitPMF A Δ) (commFunc f A) := by
        rw [hsum_w]

/-- Signed-measure upper bound: for every distribution `Δ` and every nearly-balanced
ordered product polynomial `a * b` with `‖a * b‖_∞ ≤ 1`,
`|ℳ(a * b)| ≤ Disc_{Δ_A, Δ_B}(C_P^f)`. -/
theorem signedMeasure_product_le {A : Finset (Fin n)}
    {a b : MvPolynomial (Fin n × Fin m) ℝ}
    (ha_mono : IsMonotonePoly a) (hb_mono : IsMonotonePoly b)
    (ha_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) A a)
    (hb_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Aᶜ b)
    (hnorm : polyInfNorm (a * b) ≤ 1) :
    |signedMeasure Δ f (a * b)| ≤ discrepancy (splitPMF A Δ) (commFunc f A) :=
  (abs_signedMeasure_product_le_norm_mul Δ f ha_mono hb_mono ha_sm hb_sm).trans
    (mul_le_of_le_one_left discrepancy_nonneg hnorm)

/-- `|ℳ(F_{n,m})| ≤ bestPartitionDiscrepancy Δ f` whenever `n ≥ 2`. -/
private theorem abs_signedMeasure_fullSetMultilinear_le (hn : 2 ≤ n) :
    |signedMeasure Δ f (fullSetMultilinear n m)| ≤ bestPartitionDiscrepancy Δ f := by
  obtain ⟨A, hA⟩ := exists_isNearlyBalanced hn
  let a : MvPolynomial (Fin n × Fin m) ℝ := ∏ i ∈ A, ∑ j : Fin m, MvPolynomial.X (i, j)
  let b : MvPolynomial (Fin n × Fin m) ℝ := ∏ i ∈ Aᶜ, ∑ j : Fin m, MvPolynomial.X (i, j)
  have hprod : a * b = fullSetMultilinear n m := by
    rw [fullSetMultilinear_eq_prod]
    dsimp only [a, b]
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have ha_mono : IsMonotonePoly a :=
    IsMonotonePoly.prod A fun i _ ↦ IsMonotonePoly.sum Finset.univ fun j _ ↦ isMonotonePoly_X _
  have hb_mono : IsMonotonePoly b :=
    IsMonotonePoly.prod Aᶜ fun i _ ↦ IsMonotonePoly.sum Finset.univ fun j _ ↦ isMonotonePoly_X _
  have ha_sm : MvPolynomial.IsSetMultilinear Prod.fst A a := by
    have h := MvPolynomial.IsSetMultilinear.prod (K := ℝ)
      (blk := (Prod.fst : Fin n × Fin m → Fin n))
      A (T := fun i ↦ {i}) (fun i _ j _ hij ↦ Finset.disjoint_singleton.mpr hij)
      (fun i _ ↦ MvPolynomial.IsSetMultilinear.sum Finset.univ fun j _ ↦
        MvPolynomial.isSetMultilinear_X Prod.fst (i, j))
    simpa [a] using h
  have hb_sm : MvPolynomial.IsSetMultilinear Prod.fst Aᶜ b := by
    have h := MvPolynomial.IsSetMultilinear.prod (K := ℝ)
      (blk := (Prod.fst : Fin n × Fin m → Fin n))
      Aᶜ (T := fun i ↦ {i}) (fun i _ j _ hij ↦ Finset.disjoint_singleton.mpr hij)
      (fun i _ ↦ MvPolynomial.IsSetMultilinear.sum Finset.univ fun j _ ↦
        MvPolynomial.isSetMultilinear_X Prod.fst (i, j))
    simpa [b] using h
  have hnorm : polyInfNorm (a * b) ≤ 1 := by
    rw [hprod]
    refine polyInfNorm_le_of_forall zero_le_one fun e ↦ ?_
    rcases (isZeroOnePoly_fullSetMultilinear n m).coeff_eq_zero_or_one e with h | h <;> simp [h]
  rw [← hprod]
  exact (signedMeasure_product_le Δ f ha_mono hb_mono ha_sm hb_sm hnorm).trans
    (discrepancy_le_bestPartitionDiscrepancy Δ f hA)

/-- Lower bound `ℳ(f) ≥ (1 - γ) / 2` for `{0, 1}`-coefficient `f`. -/
private theorem signedMeasure_self_ge (hn : 2 ≤ n) (hf_zo : IsZeroOnePoly f) :
    (1 - bestPartitionDiscrepancy Δ f) / 2 ≤ signedMeasure Δ f f := by
  classical
  set γ := bestPartitionDiscrepancy Δ f
  have hF : |signedMeasure Δ f (fullSetMultilinear n m)| ≤ γ :=
    abs_signedMeasure_fullSetMultilinear_le Δ f hn
  let S1 := Finset.univ.filter fun ν : Fin n → Fin m ↦ f.coeff (setMultilinearExp ν) = 1
  let S2 := Finset.univ.filter fun ν : Fin n → Fin m ↦ f.coeff (setMultilinearExp ν) ≠ 1
  have hsum_Δ : (∑ ν ∈ S1, (Δ ν).toReal) + (∑ ν ∈ S2, (Δ ν).toReal) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    have hts := Δ.tsum_coe
    rw [tsum_fintype] at hts
    have := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun ν _ ↦ Δ.apply_ne_top ν), ENNReal.toReal_one] at this
  have hMF : signedMeasure Δ f (fullSetMultilinear n m) =
      (∑ ν ∈ S1, (Δ ν).toReal) - (∑ ν ∈ S2, (Δ ν).toReal) := by
    unfold signedMeasure
    simp_rw [coeff_fullSetMultilinear_setMultilinearExp, one_mul, mul_ite, mul_neg, mul_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ν : Fin n → Fin m ↦ f.coeff (setMultilinearExp ν) = 1)]
    have h1 : ∑ ν ∈ S1, (if f.coeff (setMultilinearExp ν) = 1 then (Δ ν).toReal
        else -(Δ ν).toReal) = ∑ ν ∈ S1, (Δ ν).toReal :=
      Finset.sum_congr rfl fun ν hν ↦ ite_eq_left (Finset.mem_filter.mp hν).2
    have h2 : ∑ ν ∈ S2, (if f.coeff (setMultilinearExp ν) = 1 then (Δ ν).toReal
        else -(Δ ν).toReal) = -(∑ ν ∈ S2, (Δ ν).toReal) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν hν ↦ ite_eq_right (Finset.mem_filter.mp hν).2
    change (∑ ν ∈ S1, _) + (∑ ν ∈ S2, _) = _
    rw [h1, h2, sub_eq_add_neg]
  have hMf : signedMeasure Δ f f = ∑ ν ∈ S1, (Δ ν).toReal := by
    unfold signedMeasure
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rcases hf_zo.coeff_eq_zero_or_one (setMultilinearExp ν) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hMF, abs_le] at hF
  rw [hMf]
  linarith

/-- Signed-measure lower bound for subtractive perturbations: let `f` be a `{0, 1}`-coefficient
set-multilinear
polynomial on `n ≥ 2` blocks, `γ = Disc_Δ(C^f) < 1 / 3`, and `ε ≥ 6γ / (1 - 3γ)`.
Then `|ℳ(F_{n,m} - ε * f)| ≥ ε / 3`. -/
theorem signedMeasure_sub_ge (hn : 2 ≤ n) (hf_zo : IsZeroOnePoly f) {ε : ℝ}
    (hγ : bestPartitionDiscrepancy Δ f < 1 / 3)
    (hε : 6 * bestPartitionDiscrepancy Δ f / (1 - 3 * bestPartitionDiscrepancy Δ f) ≤ ε) :
    ε / 3 ≤ |signedMeasure Δ f (fullSetMultilinear n m - MvPolynomial.C ε * f)| := by
  set γ := bestPartitionDiscrepancy Δ f
  have hγ_nn : 0 ≤ γ := bestPartitionDiscrepancy_nonneg hn Δ f
  have hden : 0 < 1 - 3 * γ := by linarith
  have hε_nn : 0 ≤ ε := le_trans (by positivity) hε
  have hmul : 6 * γ ≤ ε * (1 - 3 * γ) := (div_le_iff₀ hden).mp hε
  have hF : |signedMeasure Δ f (fullSetMultilinear n m)| ≤ γ :=
    abs_signedMeasure_fullSetMultilinear_le Δ f hn
  have hf_ge : (1 - γ) / 2 ≤ signedMeasure Δ f f := signedMeasure_self_ge Δ f hn hf_zo
  rw [signedMeasure_sub, signedMeasure_C_mul]
  have htri : ε * signedMeasure Δ f f - |signedMeasure Δ f (fullSetMultilinear n m)| ≤
      |signedMeasure Δ f (fullSetMultilinear n m) - ε * signedMeasure Δ f f| := by
    have h1 := abs_sub_abs_le_abs_sub (ε * signedMeasure Δ f f)
      (signedMeasure Δ f (fullSetMultilinear n m))
    rw [abs_sub_comm] at h1
    have h2 : ε * signedMeasure Δ f f ≤ |ε * signedMeasure Δ f f| := le_abs_self _
    linarith
  nlinarith

/-- Signed-measure lower bound for additive perturbations `F_{n,m} + ε * f`: under `γ < 1 / 3`
and `ε ≥ 6γ / (1 - 3γ)`,
`|ℳ(F_{n,m} + ε * f)| ≥ ε / 3`. -/
theorem signedMeasure_add_ge (hn : 2 ≤ n) (hf_zo : IsZeroOnePoly f) {ε : ℝ}
    (hγ : bestPartitionDiscrepancy Δ f < 1 / 3)
    (hε : 6 * bestPartitionDiscrepancy Δ f / (1 - 3 * bestPartitionDiscrepancy Δ f) ≤ ε) :
    ε / 3 ≤ |signedMeasure Δ f (fullSetMultilinear n m + MvPolynomial.C ε * f)| := by
  set γ := bestPartitionDiscrepancy Δ f
  have hγ_nn : 0 ≤ γ := bestPartitionDiscrepancy_nonneg hn Δ f
  have hden : 0 < 1 - 3 * γ := by linarith
  have hε_nn : 0 ≤ ε := le_trans (by positivity) hε
  have hmul : 6 * γ ≤ ε * (1 - 3 * γ) := (div_le_iff₀ hden).mp hε
  have hF : |signedMeasure Δ f (fullSetMultilinear n m)| ≤ γ :=
    abs_signedMeasure_fullSetMultilinear_le Δ f hn
  have hf_ge : (1 - γ) / 2 ≤ signedMeasure Δ f f := signedMeasure_self_ge Δ f hn hf_zo
  rw [signedMeasure_add, signedMeasure_C_mul]
  have htri : ε * signedMeasure Δ f f - |signedMeasure Δ f (fullSetMultilinear n m)| ≤
      |signedMeasure Δ f (fullSetMultilinear n m) + ε * signedMeasure Δ f f| := by
    have h1 := abs_sub_abs_le_abs_sub (ε * signedMeasure Δ f f)
      (-signedMeasure Δ f (fullSetMultilinear n m))
    rw [sub_neg_eq_add, add_comm, abs_neg] at h1
    have h2 : ε * signedMeasure Δ f f ≤ |ε * signedMeasure Δ f f| := le_abs_self _
    linarith
  nlinarith

end SignedMeasureProps

/-! ### 3. Discrepancy-Sensitivity Monotone Circuit Lower Bounds -/

/-- Discrepancy-sensitivity monotone circuit lower bound (subtractive perturbation):
For `n > 2`, `m > 0`, a `{0, 1}`-coefficient set-multilinear polynomial `f` on `Fin n × Fin m`,
a distribution `Δ` over `Fin n → Fin m` with `γ = Disc_Δ(C^f) < 1 / 3`, and
`ε ≥ 6γ / (1 - 3γ)`, every monotone arithmetic circuit computing `F_{n,m} - ε * f` has size at
least `ε / (3γ)`. -/
theorem discrepancy_sensitivity_sub {n m : ℕ} (hn : 2 < n) (hm : 0 < m)
    {f : MvPolynomial (Fin n × Fin m) ℝ}
    (hf_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ f)
    (hf_zo : IsZeroOnePoly f) (Δ : PMF (Fin n → Fin m)) {ε : ℝ}
    (hγ : bestPartitionDiscrepancy Δ f < 1 / 3)
    (hε : 6 * bestPartitionDiscrepancy Δ f / (1 - 3 * bestPartitionDiscrepancy Δ f) ≤ ε)
    (c : MonotoneCircuit n m)
    (hc : monotoneCircuitPoly c = fullSetMultilinear n m - MvPolynomial.C ε * f) :
    ε / (3 * bestPartitionDiscrepancy Δ f) ≤ (c.size : ℝ) := by
  set γ := bestPartitionDiscrepancy Δ f
  have hγ_pos : 0 < γ := bestPartitionDiscrepancy_pos (by omega) hm Δ f
  have hden : 0 < 1 - 3 * γ := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  -- Automatically `ε ≤ 1` because `c` is monotone and `f` has at least one `1`-coefficient.
  have hε_le_one : ε ≤ 1 := by
    have hMf_pos : 0 < signedMeasure Δ f f := by
      have := signedMeasure_self_ge Δ f (by omega) hf_zo
      linarith
    have hex : ∃ ν : Fin n → Fin m, f.coeff (setMultilinearExp ν) = 1 := by
      by_contra! hne
      have h0 : signedMeasure Δ f f = 0 := by
        unfold signedMeasure
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        rcases hf_zo.coeff_eq_zero_or_one (setMultilinearExp ν) with h0 | h1
        · simp [h0]
        · exact absurd h1 (hne ν)
      linarith
    obtain ⟨ν, hν⟩ := hex
    have hmono := (isMonotonePoly_monotoneCircuitPoly c).coeff_nonneg (setMultilinearExp ν)
    rw [hc, coeff_sub_eq, MvPolynomial.coeff_C_mul,
      coeff_fullSetMultilinear_setMultilinearExp, hν, mul_one] at hmono
    linarith
  set g := fullSetMultilinear n m - MvPolynomial.C ε * f
  have hg_sm : MvPolynomial.IsSetMultilinear Prod.fst Finset.univ g := by
    have h1 := isSetMultilinear_fullSetMultilinear n m
    have h2 : MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (-(MvPolynomial.C ε * f)) := by
      rw [← neg_mul, ← map_neg MvPolynomial.C, MvPolynomial.C_mul']
      exact hf_sm.smul (-ε)
    simpa [g, sub_eq_add_neg] using h1.add h2
  have hg_norm : polyInfNorm g ≤ 1 := by
    refine polyInfNorm_le_of_forall zero_le_one fun e ↦ ?_
    have hge0 : 0 ≤ g.coeff e := hc ▸ (isMonotonePoly_monotoneCircuitPoly c).coeff_nonneg e
    rw [abs_of_nonneg hge0]
    rw [coeff_sub_eq, MvPolynomial.coeff_C_mul]
    have hF_le : (fullSetMultilinear n m).coeff e ≤ 1 := by
      rcases (isZeroOnePoly_fullSetMultilinear n m).coeff_eq_zero_or_one e with h | h <;> linarith
    have hf_nn : 0 ≤ f.coeff e := hf_zo.isMonotonePoly.coeff_nonneg e
    nlinarith
  obtain ⟨S, a, b, ha_mono, hb_mono, hbal, ha_sm, hb_sm, hle, hsum⟩ :=
    monotone_circuit_structure hn c hc hg_sm
  have hlow : ε / 3 ≤ |signedMeasure Δ f g| :=
    signedMeasure_sub_ge Δ f (by omega) hf_zo hγ hε
  have hup : |signedMeasure Δ f g| ≤ (c.size : ℝ) * γ := by
    calc |signedMeasure Δ f g|
        = |∑ t : Fin c.size, signedMeasure Δ f (a t * b t)| := by
          rw [hsum, signedMeasure_sum]
      _ ≤ ∑ t : Fin c.size, |signedMeasure Δ f (a t * b t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin c.size, γ := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hnorm_t : polyInfNorm (a t * b t) ≤ 1 :=
            (polyInfNorm_le_of_polyLe ((ha_mono t).mul (hb_mono t)) (hle t)).trans hg_norm
          exact (signedMeasure_product_le Δ f (ha_mono t) (hb_mono t) (ha_sm t) (hb_sm t)
            hnorm_t).trans (discrepancy_le_bestPartitionDiscrepancy Δ f (hbal t))
      _ = (c.size : ℝ) * γ := by simp
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Discrepancy-sensitivity monotone circuit lower bound (additive perturbation, general `ε`):
For `n > 2`, `m > 0`, `{0, 1}`-coefficient set-multilinear `f`, `γ = Disc_Δ(C^f) < 1 / 3`, and
`ε ≥ 6γ / (1 - 3γ)`, every monotone arithmetic circuit computing `F_{n,m} + ε * f` has size at
least `ε / (3 * (1 + ε) * γ)`. -/
theorem discrepancy_sensitivity_add_general {n m : ℕ} (hn : 2 < n) (hm : 0 < m)
    {f : MvPolynomial (Fin n × Fin m) ℝ}
    (hf_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ f)
    (hf_zo : IsZeroOnePoly f) (Δ : PMF (Fin n → Fin m)) {ε : ℝ}
    (hγ : bestPartitionDiscrepancy Δ f < 1 / 3)
    (hε : 6 * bestPartitionDiscrepancy Δ f / (1 - 3 * bestPartitionDiscrepancy Δ f) ≤ ε)
    (c : MonotoneCircuit n m)
    (hc : monotoneCircuitPoly c = fullSetMultilinear n m + MvPolynomial.C ε * f) :
    ε / (3 * (1 + ε) * bestPartitionDiscrepancy Δ f) ≤ (c.size : ℝ) := by
  set γ := bestPartitionDiscrepancy Δ f
  have hγ_pos : 0 < γ := bestPartitionDiscrepancy_pos (by omega) hm Δ f
  have hden : 0 < 1 - 3 * γ := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set g' := fullSetMultilinear n m + MvPolynomial.C ε * f
  have hg'_sm : MvPolynomial.IsSetMultilinear Prod.fst Finset.univ g' := by
    have h1 := isSetMultilinear_fullSetMultilinear n m
    have h2 : MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (MvPolynomial.C ε * f) := by
      rw [MvPolynomial.C_mul']
      exact hf_sm.smul ε
    exact h1.add h2
  have hg'_norm : polyInfNorm g' ≤ 1 + ε := by
    refine polyInfNorm_le_of_forall (by positivity) fun e ↦ ?_
    have hge0 : 0 ≤ g'.coeff e := hc ▸ (isMonotonePoly_monotoneCircuitPoly c).coeff_nonneg e
    rw [abs_of_nonneg hge0]
    simp only [g', AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
    have hF_le : (fullSetMultilinear n m).coeff e ≤ 1 := by
      rcases (isZeroOnePoly_fullSetMultilinear n m).coeff_eq_zero_or_one e with h | h <;> linarith
    have hf_le : f.coeff e ≤ 1 := by
      rcases hf_zo.coeff_eq_zero_or_one e with h | h <;> linarith
    nlinarith
  obtain ⟨S, a, b, ha_mono, hb_mono, hbal, ha_sm, hb_sm, hle, hsum⟩ :=
    monotone_circuit_structure hn c hc hg'_sm
  have hlow : ε / 3 ≤ |signedMeasure Δ f g'| :=
    signedMeasure_add_ge Δ f (by omega) hf_zo hγ hε
  have hup : |signedMeasure Δ f g'| ≤ (c.size : ℝ) * ((1 + ε) * γ) := by
    calc |signedMeasure Δ f g'|
        = |∑ t : Fin c.size, signedMeasure Δ f (a t * b t)| := by
          rw [hsum, signedMeasure_sum]
      _ ≤ ∑ t : Fin c.size, |signedMeasure Δ f (a t * b t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin c.size, (1 + ε) * γ := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hnorm_t : polyInfNorm (a t * b t) ≤ 1 + ε :=
            (polyInfNorm_le_of_polyLe ((ha_mono t).mul (hb_mono t)) (hle t)).trans hg'_norm
          have h1 := abs_signedMeasure_product_le_norm_mul Δ f (ha_mono t) (hb_mono t)
            (ha_sm t) (hb_sm t)
          have h2 : discrepancy (splitPMF (S t) Δ) (commFunc f (S t)) ≤ γ :=
            discrepancy_le_bestPartitionDiscrepancy Δ f (hbal t)
          exact h1.trans (mul_le_mul hnorm_t h2 discrepancy_nonneg (by positivity))
      _ = (c.size : ℝ) * ((1 + ε) * γ) := by simp
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Discrepancy-sensitivity monotone circuit lower bound (additive perturbation, `ε ≤ 1`):
For `n > 2`, `m > 0`, `{0, 1}`-coefficient set-multilinear `f`, `γ = Disc_Δ(C^f) < 1 / 12`, and
`6γ / (1 - 12γ) ≤ ε ≤ 1`, every monotone arithmetic circuit computing `F_{n,m} + ε * f` has
size at least `ε / (6γ)`. -/
theorem discrepancy_sensitivity_add {n m : ℕ} (hn : 2 < n) (hm : 0 < m)
    {f : MvPolynomial (Fin n × Fin m) ℝ}
    (hf_sm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ f)
    (hf_zo : IsZeroOnePoly f) (Δ : PMF (Fin n → Fin m)) {ε : ℝ}
    (hγ : bestPartitionDiscrepancy Δ f < 1 / 12)
    (hε_lo : 6 * bestPartitionDiscrepancy Δ f / (1 - 12 * bestPartitionDiscrepancy Δ f) ≤ ε)
    (hε_hi : ε ≤ 1)
    (c : MonotoneCircuit n m)
    (hc : monotoneCircuitPoly c = fullSetMultilinear n m + MvPolynomial.C ε * f) :
    ε / (6 * bestPartitionDiscrepancy Δ f) ≤ (c.size : ℝ) := by
  set γ := bestPartitionDiscrepancy Δ f
  have hγ_pos : 0 < γ := bestPartitionDiscrepancy_pos (by omega) hm Δ f
  have hε_lo' : 6 * γ / (1 - 3 * γ) ≤ ε := by
    refine le_trans ?_ hε_lo
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hgen := discrepancy_sensitivity_add_general hn hm hf_sm hf_zo Δ (by linarith) hε_lo' c hc
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hε_lo'
  refine le_trans ?_ hgen
  exact div_le_div_of_nonneg_left hε_pos.le (by positivity) (by nlinarith)

end CslibFrontier.Circuit.Arithmetic.Monotone
