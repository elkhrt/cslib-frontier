module

public import CslibFrontier.Foundations.BooleanAnalysis.SliceBasis
public import CslibFrontier.Foundations.BooleanAnalysis.SliceFourier

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Slice Influence, Laplacian Eigendecomposition, and Shadow-Influence Inequality

This module formalizes pairwise transposition influence and total influence for real-valued
functions on constant-weight Boolean slices, proves that Filmus's basis functions are
eigenfunctions of the slice Laplacian with exact eigenvalue `d (n + 1 - d) / n`, establishes
Filmus's spectral influence formula and Parseval identity, and proves the O'Donnell–Wimmer
shadow-influence inequality.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.swapBits`, `sliceSwap`, `sliceSwapEquiv`:
  coordinate transpositions on bitstrings and slices.
* `CslibFrontier.Foundations.BooleanAnalysis.pairInfluence`, `sliceTotalInfluence`:
  pairwise transposition influence `I_{ij}[f]` and total influence `I[f]` on a slice.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceLaplacian`: the slice Laplacian operator
  `(L f)(x) = (1 / n) ∑_{i < j} (f(x) - f(x^{(i, j)}))`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.sliceLaplacian_chiBasis`,
  `sliceLaplacian_chiBasisDual`: exact Laplacian eigenfunction equations for `χ_B` and `χ_{B̄}`.
* `CslibFrontier.Foundations.BooleanAnalysis.filmus_slice_influence_formula`,
  `filmus_slice_parseval`: spectral formula `I[f] = (1 / n) ∑ d (n + 1 - d) W^d(f)` and Parseval.
* `CslibFrontier.Foundations.BooleanAnalysis.odonnell_wimmer_shadow_influence`: shadow
  density bound relating `μ(∂⁺ A)` and `μ(∂⁻ A)` to total influence on a slice.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Pairwise transposition influence and the slice Laplacian -/

/-- Swap coordinates `i` and `j` of a bitstring `x`. -/
def swapBits {n : ℕ} (i j : Fin n) (x : BitString n) : BitString n :=
  x ∘ Equiv.swap i j

/-- Swapping two coordinates preserves Hamming weight. -/
theorem weight_swapBits {n : ℕ} (i j : Fin n) (x : BitString n) :
    weight (swapBits i j x) = weight x :=
  weight_comp_equiv x (Equiv.swap i j)

/-- Swap coordinates `i` and `j` on `Slice n r`. -/
def sliceSwap {n r : ℕ} (i j : Fin n) (x : Slice n r) : Slice n r :=
  ⟨swapBits i j x.1, by rw [weight_swapBits, x.2]⟩

/-- Coordinate swap is an involution on `Slice n r`. -/
def sliceSwapEquiv {n r : ℕ} (i j : Fin n) : Slice n r ≃ Slice n r where
  toFun := sliceSwap i j
  invFun := sliceSwap i j
  left_inv x := by ext k; simp [sliceSwap, swapBits]
  right_inv x := by ext k; simp [sliceSwap, swapBits]

/-- Influence `I_{ij}[f] = 2 Pr_{x ∈ Slice n r}[f(x^{(i,j)}) ≠ f(x)]`. -/
noncomputable def pairInfluence {n r : ℕ} (f : Slice n r → ℝ) (i j : Fin n) : ℝ := by
  classical
  exact 2 * ((Finset.univ.filter fun x : Slice n r => f (sliceSwap i j x) ≠ f x).card : ℝ) /
    (n.choose r : ℝ)

/-- Total influence `I[f] = (1 / n) ∑_{1 ≤ i < j ≤ n} I_{ij}[f]`. -/
noncomputable def sliceTotalInfluence {n r : ℕ} (f : Slice n r → ℝ) : ℝ :=
  (∑ p ∈ (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    pairInfluence f p.1 p.2) / (n : ℝ)

theorem pairInfluence_nonneg {n r : ℕ} (f : Slice n r → ℝ) (i j : Fin n) :
    0 ≤ pairInfluence f i j := by
  unfold pairInfluence
  positivity

theorem sliceTotalInfluence_nonneg {n r : ℕ} (f : Slice n r → ℝ) :
    0 ≤ sliceTotalInfluence f := by
  unfold sliceTotalInfluence
  exact div_nonneg (Finset.sum_nonneg fun p _ => pairInfluence_nonneg f p.1 p.2) (Nat.cast_nonneg _)

/-- On slice `r = 0`, every function is constant, so total influence is `0`. -/
theorem sliceTotalInfluence_eq_zero_of_zero {n : ℕ} (f : Slice n 0 → ℝ) :
    sliceTotalInfluence f = 0 := by
  classical
  unfold sliceTotalInfluence
  rw [Finset.sum_eq_zero, zero_div]
  intro p _
  unfold pairInfluence
  have hemp : (Finset.univ.filter fun x : Slice n 0 => f (sliceSwap p.1 p.2 x) ≠ f x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    push Not
    congr 1
    ext k
    have h0 : ∀ j : Fin n, x.1 j = false := by
      intro j
      by_contra h
      have hj : x.1 j = true := by cases hxj : x.1 j <;> simp_all
      have : 1 ≤ weight x.1 := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      rw [x.2] at this
      omega
    simp [sliceSwap, swapBits, h0]
  simp [hemp]

/-- Negating a function leaves its slice total influence unchanged. -/
theorem sliceTotalInfluence_neg {n r : ℕ} (f : Slice n r → ℝ) :
    sliceTotalInfluence (fun x => -f x) = sliceTotalInfluence f := by
  classical
  unfold sliceTotalInfluence pairInfluence
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfilt : (Finset.univ.filter fun x : Slice n r => -f (sliceSwap p.1 p.2 x) ≠ -f x) =
      Finset.univ.filter fun x : Slice n r => f (sliceSwap p.1 p.2 x) ≠ f x := by
    ext x
    simp
  simp only [hfilt]

/-- Union bound for slice total influence of a product of `k` functions (`eq:sec3_1`). -/
theorem sliceTotalInfluence_prod_le {n r k : ℕ} (h : Fin k → Slice n r → ℝ) :
    sliceTotalInfluence (fun x => ∏ i : Fin k, h i x) ≤
      ∑ i : Fin k, sliceTotalInfluence (h i) := by
  unfold sliceTotalInfluence
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  unfold pairInfluence
  rw [← Finset.sum_div, ← Finset.mul_sum]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ?_
  have hsub : (Finset.univ.filter fun x : Slice n r =>
      (∏ i : Fin k, h i (sliceSwap p.1 p.2 x)) ≠ ∏ i : Fin k, h i x) ⊆
      Finset.univ.biUnion fun i : Fin k =>
        Finset.univ.filter fun x : Slice n r => h i (sliceSwap p.1 p.2 x) ≠ h i x := by
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists,
      not_not] at hnot
    exact hne (Finset.prod_congr rfl fun i _ => hnot i)
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The slice Laplacian `(L f)(x) = (1 / n) ∑_{i < j} (f(x) - f(x^{(i, j)}))`. -/
noncomputable def sliceLaplacian {n r : ℕ} (f : Slice n r → ℝ) (x : Slice n r) : ℝ :=
  (∑ p ∈ (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    (f x - f (sliceSwap p.1 p.2 x))) / (n : ℝ)

/-- For `{±1}`-valued functions `f : Slice n r → ℝ`, `I[f] = ⟨f, L f⟩`. -/
theorem sliceTotalInfluence_eq_inner_laplacian {n r : ℕ} (f : Slice n r → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    sliceTotalInfluence f = sliceInner f (sliceLaplacian f) := by
  classical
  have hpair (i j : Fin n) :
      pairInfluence f i j = sliceInner f (fun x => f x - f (sliceSwap i j x)) := by
    rw [pairInfluence, sliceInner_eq_sum_div]
    congr 1
    have hsq : ∑ x : Slice n r, f (sliceSwap i j x) * f (sliceSwap i j x) =
        ∑ x : Slice n r, f x * f x :=
      Fintype.sum_equiv (sliceSwapEquiv i j) _ _ (fun _ => rfl)
    have hdiff : ∑ x : Slice n r, (f x - f (sliceSwap i j x)) ^ 2 =
        2 * ∑ x : Slice n r, f x * (f x - f (sliceSwap i j x)) := by
      have h1 : ∑ x : Slice n r, (f x - f (sliceSwap i j x)) ^ 2 =
          ∑ x : Slice n r, f x * f x - 2 * ∑ x : Slice n r, f x * f (sliceSwap i j x) +
            ∑ x : Slice n r, f (sliceSwap i j x) * f (sliceSwap i j x) := by
        have hexp : ∀ x : Slice n r, (f x - f (sliceSwap i j x)) ^ 2 =
            f x * f x - 2 * (f x * f (sliceSwap i j x)) +
              f (sliceSwap i j x) * f (sliceSwap i j x) := fun x => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : ∑ x : Slice n r, f x * (f x - f (sliceSwap i j x)) =
          ∑ x : Slice n r, f x * f x - ∑ x : Slice n r, f x * f (sliceSwap i j x) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hcard : 4 * ((Finset.univ.filter fun x : Slice n r =>
        f (sliceSwap i j x) ≠ f x).card : ℝ) =
        ∑ x : Slice n r, (f x - f (sliceSwap i j x)) ^ 2 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases hf x with hx | hx <;> rcases hf (sliceSwap i j x) with hy | hy <;>
        simp [hx, hy] <;> norm_num
    linarith
  unfold sliceTotalInfluence
  simp_rw [hpair, sliceInner_eq_sum_div, sliceLaplacian]
  rw [← Finset.sum_div, div_right_comm]
  congr 1
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Eigenfunction theorem**: every elementary alternating product `χ_{A, B}` (for disjoint
`A, B : Fin d ↪ Fin n`) is an exact eigenfunction of the transposition sum
`∑_{i < j} (χ(x) - χ(x^{(i,j)}))` with eigenvalue `d (n + 1 - d)`. -/
private theorem sum_sub_swap_chiPair {n d : ℕ} (A B : Fin d ↪ Fin n)
    (hdisj : ∀ i j : Fin d, A i ≠ B j) (x : BitString n) :
    ∑ p ∈ (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      (chiPair A B x - chiPair A B (swapBits p.1 p.2 x)) =
    ((d : ℝ) * ((n + 1 : ℝ) - (d : ℝ))) * chiPair A B x := by
  let U2 : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  have hU2_eq : (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)) = U2 := rfl
  rw [hU2_eq]
  let P_lt := U2.filter (fun p => p.1 < p.2)
  let P_ne := U2.filter (fun p => p.1 ≠ p.2)
  have hdouble : ∑ p ∈ P_ne, (chiPair A B x - chiPair A B (swapBits p.1 p.2 x)) =
      2 * ∑ p ∈ P_lt, (chiPair A B x - chiPair A B (swapBits p.1 p.2 x)) := by
    let P_gt := U2.filter (fun p => p.2 < p.1)
    have hunion : P_ne = P_lt ∪ P_gt := by
      ext ⟨i, j⟩
      simp only [P_ne, P_lt, P_gt, U2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdj : Disjoint P_lt P_gt := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hgt : ∑ p ∈ P_gt, (chiPair A B x - chiPair A B (swapBits p.1 p.2 x)) =
        ∑ p ∈ P_lt, (chiPair A B x - chiPair A B (swapBits p.1 p.2 x)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          simp only [P_gt, P_lt, U2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ h => by rcases p₁; rcases p₂; simp_all)
        (fun p hp => ⟨(p.2, p.1), by
          simp only [P_gt, P_lt, U2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp ⊢
          exact hp, rfl⟩)
        (fun p _ => by
          simp only [swapBits, Equiv.swap_comm])
    rw [hunion, Finset.sum_union hdj, hgt, two_mul]
  suffices hne_sum :
      ∑ p ∈ P_ne, chiPair A B (swapBits p.1 p.2 x) =
        (((n : ℝ) * ((n : ℝ) - 1) - 2 * (d : ℝ) * ((n + 1 : ℝ) - (d : ℝ)))) * chiPair A B x by
    have hcard_ne : (P_ne.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h1 : P_ne.card = n * n - n := by
        have htot : P_ne.card + (U2.filter (fun p => ¬ p.1 ≠ p.2)).card = U2.card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1
          ext p
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        have hdiag : (U2.filter (fun p => ¬ p.1 ≠ p.2)).card = n := by
          have : U2.filter (fun p => ¬ p.1 ≠ p.2) =
            Finset.univ.image (fun i : Fin n => (i, i)) := by
            ext ⟨i, j⟩; simp [U2, eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          simp
        rw [hdiag, show U2.card = n * n by simp [U2]] at htot
        omega
      rw [h1]
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.cast_sub (by nlinarith : m + 1 ≤ (m + 1) * (m + 1))]
        push_cast; ring
    have htot : ∑ p ∈ P_ne, (chiPair A B x - chiPair A B (swapBits p.1 p.2 x)) =
        2 * ((d : ℝ) * ((n + 1 : ℝ) - (d : ℝ))) * chiPair A B x := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_ne, hne_sum]
      ring
    linarith
  let imgA : Finset (Fin n) := Finset.univ.image A
  let imgB : Finset (Fin n) := Finset.univ.image B
  let AB : Finset (Fin n) := imgA ∪ imgB
  let R : Finset (Fin n) := Finset.univ \ AB
  have hdjAB : Disjoint imgA imgB := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hu2
    exact hdisj i j hEq.symm
  have hcardAB : AB.card = 2 * d := by
    rw [Finset.card_union_of_disjoint hdjAB, Finset.card_image_of_injective _ A.injective,
      Finset.card_image_of_injective _ B.injective, Finset.card_univ, Fintype.card_fin]
    omega
  have h2d_le : 2 * d ≤ n := by
    calc 2 * d = AB.card := hcardAB.symm
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ AB
      _ = n := Fintype.card_fin n
  have hcardR : R.card = n - 2 * d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ AB), Finset.card_univ,
      Fintype.card_fin, hcardAB]
  let f : Fin n → Fin n → ℝ := fun u v => chiPair A B (swapBits u v x)
  have hf_eq : ∑ p ∈ P_ne, chiPair A B (swapBits p.1 p.2 x) =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩)
      (fun p hp => by
        simp only [P_ne, U2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩⟩)
      (fun p₁ _ p₂ _ h => by rcases p₁; rcases p₂; simp_all)
      (fun q hq => by
        have hne : q.2 ≠ q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne.symm⟩, rfl⟩)
      (fun _ _ => rfl)
  have hwith_diag : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
      (∑ u : Fin n, ∑ v : Fin n, f u v) - (n : ℝ) * chiPair A B x := by
    have hdiag : ∀ u : Fin n, f u u = chiPair A B x := fun u => by
      simp [f, swapBits]
    have hrow : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
        (∑ v : Fin n, f u v) - chiPair A B x := fun u => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag u]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hf_eq, hwith_diag]
  have hsplit_univ : ∀ g : Fin n → ℝ,
      ∑ u : Fin n, g u = (∑ u ∈ R, g u) + ∑ i : Fin d, (g (A i) + g (B i)) := by
    intro g
    have h1 := Finset.sum_sdiff (s₁ := AB) (s₂ := Finset.univ) (Finset.subset_univ AB) (f := g)
    change ∑ u ∈ R, g u + ∑ u ∈ AB, g u = ∑ u : Fin n, g u at h1
    rw [← h1]
    congr 1
    rw [Finset.sum_union hdjAB, Finset.sum_image (fun a _ b _ h => A.injective h),
      Finset.sum_image (fun a _ b _ h => B.injective h), Finset.sum_add_distrib]
  have hf_RR : ∀ u ∈ R, ∀ v ∈ R, f u v = chiPair A B x := by
    intro u hu v hv
    have huAB : u ∉ AB := (Finset.mem_sdiff.mp hu).2
    have hvAB : v ∉ AB := (Finset.mem_sdiff.mp hv).2
    dsimp only [f]
    rw [chiPair_eq_prod, chiPair_eq_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hAu : A k ≠ u := fun h =>
      huAB (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
    have hAv : A k ≠ v := fun h =>
      hvAB (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
    have hBu : B k ≠ u := fun h =>
      huAB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
    have hBv : B k ≠ v := fun h =>
      hvAB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
    simp [swapBits, Equiv.swap_apply_of_ne_of_ne hAu hAv, Equiv.swap_apply_of_ne_of_ne hBu hBv]
  have hf_Rpair : ∀ u ∈ R, ∀ k : Fin d, f u (A k) + f u (B k) = chiPair A B x := by
    intro u hu k
    have huAB : u ∉ AB := (Finset.mem_sdiff.mp hu).2
    have hrest : ∀ j : Fin d, j ≠ k →
        (bitVal ℝ (swapBits u (A k) x (A j)) - bitVal ℝ (swapBits u (A k) x (B j))) =
          (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) ∧
        (bitVal ℝ (swapBits u (B k) x (A j)) - bitVal ℝ (swapBits u (B k) x (B j))) =
          (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) := by
      intro j hjk
      have hAj_u : A j ≠ u := fun h =>
        huAB (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩))
      have hBj_u : B j ≠ u := fun h =>
        huAB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩))
      have hAj_Ak : A j ≠ A k := fun h => hjk (A.injective h)
      have hBj_Bk : B j ≠ B k := fun h => hjk (B.injective h)
      have hAj_Bk : A j ≠ B k := hdisj j k
      have hBj_Ak : B j ≠ A k := (hdisj k j).symm
      constructor <;> simp [swapBits, Equiv.swap_apply_of_ne_of_ne, hAj_u, hBj_u, hAj_Ak, hBj_Bk,
        hAj_Bk, hBj_Ak]
    have h1 : f u (A k) = (bitVal ℝ (x u) - bitVal ℝ (x (B k))) *
        ∏ j ∈ Finset.univ.erase k, (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) := by
      dsimp only [f]
      rw [chiPair_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hBk_u : B k ≠ u := fun h =>
        huAB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
      have hBk_Ak : B k ≠ A k := (hdisj k k).symm
      congr 1
      · simp [swapBits, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBk_u hBk_Ak]
      · exact Finset.prod_congr rfl fun j hj => (hrest j (Finset.mem_erase.mp hj).1).1
    have h2 : f u (B k) = (bitVal ℝ (x (A k)) - bitVal ℝ (x u)) *
        ∏ j ∈ Finset.univ.erase k, (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) := by
      dsimp only [f]
      rw [chiPair_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hAk_u : A k ≠ u := fun h =>
        huAB (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
      have hAk_Bk : A k ≠ B k := hdisj k k
      congr 1
      · simp [swapBits, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hAk_u hAk_Bk]
      · exact Finset.prod_congr rfl fun j hj => (hrest j (Finset.mem_erase.mp hj).1).2
    rw [h1, h2, ← add_mul]
    have hsum_k : (bitVal ℝ (x u) - bitVal ℝ (x (B k))) + (bitVal ℝ (x (A k)) - bitVal ℝ (x u)) =
        bitVal ℝ (x (A k)) - bitVal ℝ (x (B k)) := by ring
    rw [hsum_k, chiPair_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hf_same : ∀ k : Fin d,
      (f (A k) (A k) + f (A k) (B k)) + (f (B k) (A k) + f (B k) (B k)) = 0 := by
    intro k
    have hAA : f (A k) (A k) = chiPair A B x := by simp [f, swapBits]
    have hBB : f (B k) (B k) = chiPair A B x := by simp [f, swapBits]
    have hAB : f (A k) (B k) = -chiPair A B x := by
      dsimp only [f]
      rw [chiPair_eq_prod, chiPair_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hprod : ∏ j ∈ Finset.univ.erase k,
          (bitVal ℝ (swapBits (A k) (B k) x (A j)) - bitVal ℝ (swapBits (A k) (B k) x (B j))) =
          ∏ j ∈ Finset.univ.erase k, (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have h1 : A j ≠ A k := fun h => hjk (A.injective h)
        have h2 : A j ≠ B k := hdisj j k
        have h3 : B j ≠ A k := (hdisj k j).symm
        have h4 : B j ≠ B k := fun h => hjk (B.injective h)
        simp [swapBits, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      rw [hprod]
      have hk : bitVal ℝ (swapBits (A k) (B k) x (A k)) -
          bitVal ℝ (swapBits (A k) (B k) x (B k)) =
          -(bitVal ℝ (x (A k)) - bitVal ℝ (x (B k))) := by
        simp [swapBits]
      rw [hk, neg_mul]
    have hBA : f (B k) (A k) = -chiPair A B x := by
      simpa [f, swapBits, Equiv.swap_comm] using hAB
    linarith
  have hf_diff : ∀ k ℓ : Fin d, k ≠ ℓ →
      (f (A k) (A ℓ) + f (A k) (B ℓ)) + (f (B k) (A ℓ) + f (B k) (B ℓ)) = 2 * chiPair A B x := by
    intro k ℓ hkl
    let rest := (Finset.univ.erase k).erase ℓ
    have hk_in : k ∈ Finset.univ := Finset.mem_univ k
    have hl_in : ℓ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ ℓ⟩
    have hfactor : ∀ (u v : Fin n),
        (u = A k ∨ u = B k) → (v = A ℓ ∨ v = B ℓ) →
        f u v =
          (bitVal ℝ (swapBits u v x (A k)) - bitVal ℝ (swapBits u v x (B k))) *
          (bitVal ℝ (swapBits u v x (A ℓ)) - bitVal ℝ (swapBits u v x (B ℓ))) *
          ∏ j ∈ rest, (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) := by
      intro u v hu hv
      dsimp only [f]
      rw [chiPair_eq_prod, ← Finset.mul_prod_erase _ _ hk_in, ← Finset.mul_prod_erase _ _ hl_in,
        ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjl : j ≠ ℓ := (Finset.mem_erase.mp hj).1
      have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hAj_u : A j ≠ u := by
        rcases hu with rfl | rfl
        · exact fun h => hjk (A.injective h)
        · exact hdisj j k
      have hAj_v : A j ≠ v := by
        rcases hv with rfl | rfl
        · exact fun h => hjl (A.injective h)
        · exact hdisj j ℓ
      have hBj_u : B j ≠ u := by
        rcases hu with rfl | rfl
        · exact (hdisj k j).symm
        · exact fun h => hjk (B.injective h)
      have hBj_v : B j ≠ v := by
        rcases hv with rfl | rfl
        · exact (hdisj ℓ j).symm
        · exact fun h => hjl (B.injective h)
      simp [swapBits, Equiv.swap_apply_of_ne_of_ne hAj_u hAj_v,
        Equiv.swap_apply_of_ne_of_ne hBj_u hBj_v]
    have hAkAl : A k ≠ A ℓ := fun h => hkl (A.injective h)
    have hBkBl : B k ≠ B ℓ := fun h => hkl (B.injective h)
    have hAkBk : A k ≠ B k := hdisj k k
    have hAlBl : A ℓ ≠ B ℓ := hdisj ℓ ℓ
    have hAkBl : A k ≠ B ℓ := hdisj k ℓ
    have hBkAl : B k ≠ A ℓ := (hdisj ℓ k).symm
    rw [hfactor (A k) (A ℓ) (Or.inl rfl) (Or.inl rfl),
      hfactor (A k) (B ℓ) (Or.inl rfl) (Or.inr rfl),
      hfactor (B k) (A ℓ) (Or.inr rfl) (Or.inl rfl),
      hfactor (B k) (B ℓ) (Or.inr rfl) (Or.inr rfl)]
    simp only [swapBits, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hAkBk.symm hBkAl,
      Equiv.swap_apply_of_ne_of_ne hAkBl.symm hAlBl.symm,
      Equiv.swap_apply_of_ne_of_ne hAkBk.symm hBkBl,
      Equiv.swap_apply_of_ne_of_ne hAkAl.symm hAlBl,
      Equiv.swap_apply_of_ne_of_ne hAkBk hAkAl,
      Equiv.swap_apply_of_ne_of_ne hBkBl.symm hAlBl.symm,
      Equiv.swap_apply_of_ne_of_ne hAkBk hAkBl,
      Equiv.swap_apply_of_ne_of_ne hBkAl.symm hAlBl]
    have hchi_fac : chiPair A B x =
        (bitVal ℝ (x (A k)) - bitVal ℝ (x (B k))) *
        (bitVal ℝ (x (A ℓ)) - bitVal ℝ (x (B ℓ))) *
        ∏ j ∈ rest, (bitVal ℝ (x (A j)) - bitVal ℝ (x (B j))) := by
      rw [chiPair_eq_prod, ← Finset.mul_prod_erase _ _ hk_in, ← Finset.mul_prod_erase _ _ hl_in,
        ← mul_assoc]
    rw [hchi_fac]
    ring
  rw [hsplit_univ (fun u => ∑ v : Fin n, f u v)]
  have h1 : ∑ u ∈ R, ∑ v : Fin n, f u v =
      (((n - 2 * d : ℕ) : ℝ) * ((n - 2 * d : ℕ) : ℝ) + ((n - 2 * d : ℕ) : ℝ) * (d : ℝ)) *
        chiPair A B x := by
    have hrow (u : Fin n) (hu : u ∈ R) :
        ∑ v : Fin n, f u v = (((n - 2 * d : ℕ) : ℝ) + (d : ℝ)) * chiPair A B x := by
      rw [hsplit_univ (f u)]
      have hA : ∑ v ∈ R, f u v = ((n - 2 * d : ℕ) : ℝ) * chiPair A B x := by
        rw [Finset.sum_congr rfl fun v hv => hf_RR u hu v hv, Finset.sum_const, hcardR,
          nsmul_eq_mul]
      have hB : ∑ k : Fin d, (f u (A k) + f u (B k)) = (d : ℝ) * chiPair A B x := by
        rw [Finset.sum_congr rfl fun k _ => hf_Rpair u hu k, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hA, hB]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hcardR, nsmul_eq_mul]
    ring
  have h2 : ∑ k : Fin d, ((∑ v : Fin n, f (A k) v) + (∑ v : Fin n, f (B k) v)) =
      (((n - 2 * d : ℕ) : ℝ) * (d : ℝ) + 2 * (d : ℝ) * ((d : ℝ) - 1)) * chiPair A B x := by
    have hrow (k : Fin d) :
        (∑ v : Fin n, f (A k) v) + (∑ v : Fin n, f (B k) v) =
          (((n - 2 * d : ℕ) : ℝ) + 2 * ((d : ℝ) - 1)) * chiPair A B x := by
      rw [hsplit_univ (f (A k)), hsplit_univ (f (B k))]
      have hsym : ∀ u v, f u v = f v u := fun u v => by simp [f, swapBits, Equiv.swap_comm]
      have hR : (∑ v ∈ R, f (A k) v) + (∑ v ∈ R, f (B k) v) =
          ((n - 2 * d : ℕ) : ℝ) * chiPair A B x := by
        rw [← Finset.sum_add_distrib]
        have : ∀ v ∈ R, f (A k) v + f (B k) v = chiPair A B x := fun v hv => by
          rw [hsym (A k) v, hsym (B k) v]
          exact hf_Rpair v hv k
        rw [Finset.sum_congr rfl this, Finset.sum_const, hcardR, nsmul_eq_mul]
      have hAB : (∑ ℓ : Fin d, (f (A k) (A ℓ) + f (A k) (B ℓ))) +
          (∑ ℓ : Fin d, (f (B k) (A ℓ) + f (B k) (B ℓ))) =
          2 * ((d : ℝ) - 1) * chiPair A B x := by
        rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          hf_same k, zero_add]
        have hterm : ∀ ℓ ∈ Finset.univ.erase k,
            (f (A k) (A ℓ) + f (A k) (B ℓ)) + (f (B k) (A ℓ) + f (B k) (B ℓ)) =
              2 * chiPair A B x :=
          fun ℓ hℓ => hf_diff k ℓ (Finset.mem_erase.mp hℓ).1.symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos k)
        rw [Nat.cast_sub hd1]
        push_cast; ring
      linarith
    rw [Finset.sum_congr rfl fun k _ => hrow k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, h2, Nat.cast_sub h2d_le, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every Filmus basis function `χ_B` (degree `d`) is an eigenfunction of `sliceLaplacian` with
eigenvalue `d (n + 1 - d) / n`. -/
theorem sliceLaplacian_chiBasis {n r d : ℕ} (B : TopSet n d) (x : Slice n r) :
    sliceLaplacian (fun y : Slice n r => chiBasis B y.1) x =
      ((d : ℝ) * ((n + 1 : ℝ) - (d : ℝ)) / (n : ℝ)) * chiBasis B x.1 := by
  unfold sliceLaplacian
  simp_rw [chiBasis_eq_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hsw : ∀ (p : Fin n × Fin n), (sliceSwap p.1 p.2 x).1 = swapBits p.1 p.2 x.1 := fun _ => rfl
  simp_rw [hsw]
  have hterm : ∀ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1),
      ∑ p ∈ (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2),
        (chiPair A B.1 x.1 - chiPair A B.1 (swapBits p.1 p.2 x.1)) =
      ((d : ℝ) * ((n + 1 : ℝ) - (d : ℝ))) * chiPair A B.1 x.1 :=
    fun A hA => sum_sub_swap_chiPair A B.1 ((seqLt_iff A B.1).mp (Finset.mem_filter.mp hA).2).1 x.1
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_right_comm]

/-- Every dual Filmus basis function `χ_{B̄}` (degree `d`) is also an eigenfunction of
`sliceLaplacian` with eigenvalue `d (n + 1 - d) / n`. -/
theorem sliceLaplacian_chiBasisDual {n r d : ℕ} (B : TopSet n d) (x : Slice n r) :
    sliceLaplacian (fun y : Slice n r => chiBasisDual B y.1) x =
      ((d : ℝ) * ((n + 1 : ℝ) - (d : ℝ)) / (n : ℝ)) * chiBasisDual B x.1 := by
  have h1 : sliceLaplacian (fun y : Slice n r => chiBasisDual B y.1) x =
      (-1 : ℝ) ^ d * sliceLaplacian (fun y : Slice n r => chiBasis B y.1) x := by
    unfold sliceLaplacian
    simp_rw [chiBasisDual_eq_neg_one_pow_mul, ← mul_sub, ← Finset.mul_sum, mul_div_assoc]
  rw [h1, sliceLaplacian_chiBasis, chiBasisDual_eq_neg_one_pow_mul]
  ring

private theorem sliceLaplacian_sum {n r : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Slice n r → ℝ) (x : Slice n r) :
    sliceLaplacian (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, sliceLaplacian (g i) x := by
  unfold sliceLaplacian
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_div]

private theorem sliceLaplacian_smul {n r : ℕ} (c : ℝ) (g : Slice n r → ℝ) (x : Slice n r) :
    sliceLaplacian (fun y => c * g y) x = c * sliceLaplacian g x := by
  unfold sliceLaplacian
  simp_rw [← mul_sub, ← Finset.mul_sum, mul_div_assoc]

/-- **Filmus's Influence Formula**:
for `f : Slice n r → {±1}`,
`I[f] = ∑_{d ≤ min(r, n - r)} (d (n + 1 - d) / n) W^d(f)`. -/
theorem filmus_slice_influence_formula {n r : ℕ} (hr : r ≤ n) (f : Slice n r → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    sliceTotalInfluence f =
      ∑ d ∈ Finset.range (min r (n - r) + 1),
        ((d : ℝ) * ((n + 1 : ℝ) - (d : ℝ)) / (n : ℝ)) * sliceLevelWeight f d := by
  rw [sliceTotalInfluence_eq_inner_laplacian f hf]
  by_cases hhalf : 2 * r ≤ n
  · have hmin : min r (n - r) = r := Nat.min_eq_left (by omega)
    rw [hmin]
    have hexp : f = fun x =>
        ∑ d : Fin (r + 1), ∑ B : TopSet n d.1, youngFourierCoeff f B * chiBasis B x.1 :=
      funext (filmus_orthogonal_basis hhalf f).1
    have hlap_f : sliceLaplacian f = fun x =>
        ∑ d : Fin (r + 1), ∑ B : TopSet n d.1,
          (((d.1 : ℝ) * ((n + 1 : ℝ) - (d.1 : ℝ)) / (n : ℝ)) * youngFourierCoeff f B) *
            chiBasis B x.1 := by
      funext x
      conv_lhs => rw [hexp]
      rw [sliceLaplacian_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sliceLaplacian_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [sliceLaplacian_smul, sliceLaplacian_chiBasis]
      ring
    rw [hlap_f, sliceInner_comm, sliceInner_sum_left, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sliceInner_sum_left, sliceLevelWeight_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [sliceInner_smul_left, sliceInner_comm]
    have hpos := sliceNormSq_chiBasis_pos hr (Nat.lt_succ_iff.mp d.2) (by have := d.2; omega) B
    have hcf := youngFourierCoeff_of_le_half hhalf f B
    rw [hcf]
    field_simp [ne_of_gt hpos]
  · have hgt : n < 2 * r := not_le.mp hhalf
    have hmin : min r (n - r) = n - r := Nat.min_eq_right (by omega)
    rw [hmin]
    have hexp : f = fun x =>
        ∑ d : Fin (n - r + 1), ∑ B : TopSet n d.1, youngFourierCoeff f B * chiBasisDual B x.1 :=
      funext (filmus_dual_orthogonal_basis hgt hr f).1
    have hlap_f : sliceLaplacian f = fun x =>
        ∑ d : Fin (n - r + 1), ∑ B : TopSet n d.1,
          (((d.1 : ℝ) * ((n + 1 : ℝ) - (d.1 : ℝ)) / (n : ℝ)) * youngFourierCoeff f B) *
            chiBasisDual B x.1 := by
      funext x
      conv_lhs => rw [hexp]
      rw [sliceLaplacian_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sliceLaplacian_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [sliceLaplacian_smul, sliceLaplacian_chiBasisDual]
      ring
    rw [hlap_f, sliceInner_comm, sliceInner_sum_left, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sliceInner_sum_left, sliceLevelWeight_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [sliceInner_smul_left, sliceInner_comm]
    have hpos : 0 < sliceNormSq (fun x : Slice n r => chiBasis B x.1) :=
      sliceNormSq_chiBasis_pos hr (by have := d.2; omega) (Nat.lt_succ_iff.mp d.2) B
    have hcf := youngFourierCoeff_of_gt_half hgt f B
    rw [hcf, sliceNormSq_chiBasisDual]
    field_simp [ne_of_gt hpos]

/-- **Parseval's identity for `{±1}`-valued functions on a slice**:
`∑_{d ≤ min(r, n - r)} W^d(f) = ‖f‖₂² = 1`. -/
theorem filmus_slice_parseval {n r : ℕ} (hr : r ≤ n) (f : Slice n r → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ d ∈ Finset.range (min r (n - r) + 1), sliceLevelWeight f d = 1 := by
  rw [slice_parseval hr f, sliceNormSq_eq_inner, sliceInner_eq_sum_div]
  have hsq : ∀ x : Slice n r, f x * f x = 1 := fun x => by
    rcases hf x with h | h <;> simp [h]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr)))

/-! ### O'Donnell–Wimmer shadow-influence inequality -/

/-- For `y : Slice n r` and `x : Slice n (r + 1)`, `y.1 < x.1` iff `x` adds one `true` bit
to `y`. -/
private theorem slice_lt_succ_iff {n r : ℕ} (y : Slice n r) (x : Slice n (r + 1)) :
    y.1 < x.1 ↔ ∃ j : Fin n, x.1 j = true ∧ y.1 = Function.update x.1 j false := by
  constructor
  · intro hlt
    have hle := hlt.le
    have hsub : (Finset.univ.filter fun i : Fin n => y.1 i = true) ⊂
        (Finset.univ.filter fun i : Fin n => x.1 i = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact le_antisymm (Bool.le_true _) (hi ▸ hle i),
        fun hEq => by
          have hc := congrArg Finset.card hEq
          have hy := y.2; have hx := x.2
          unfold weight at hy hx
          omega⟩
    obtain ⟨j, hjx, hjy⟩ := Finset.exists_of_ssubset hsub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjx hjy
    refine ⟨j, hjx, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      cases hyi : y.1 i <;> simp_all
    · simp only [Function.update_of_ne hij]
      have hcard_diff : ((Finset.univ.filter fun k : Fin n => x.1 k = true).erase j) =
          (Finset.univ.filter fun k : Fin n => y.1 k = true) := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro k hk
          refine Finset.mem_erase.mpr
            ⟨fun hkj => hjy (hkj ▸ (Finset.mem_filter.mp hk).2), hsub.1 hk⟩
        · rw [Finset.card_erase_of_mem (s := Finset.univ.filter fun k : Fin n => x.1 k = true)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩)]
          have hy := y.2; have hx := x.2
          unfold weight at hy hx
          omega
      have hmem : i ∈ (Finset.univ.filter fun k : Fin n => x.1 k = true).erase j ↔
          i ∈ Finset.univ.filter fun k : Fin n => y.1 k = true := by rw [hcard_diff]
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hij,
        not_false_eq_true] at hmem
      exact Bool.eq_iff_iff.mpr hmem.symm
  · rintro ⟨j, hjx, hyx⟩
    refine lt_iff_le_and_ne.mpr ⟨fun i => ?_, fun hEq => ?_⟩
    · rw [hyx]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij]
    · have := congrFun hEq j
      rw [hyx, Function.update_self, hjx] at this
      exact Bool.false_ne_true this

/-- Upper-shadow half of the shadow-influence inequality: for `0 < r < n`,
`μ(∂⁺ A) ≥ μ(A) + (n / (4 r (n - r))) I[f]`. -/
private theorem odonnell_wimmer_upper {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let A : Finset (Slice n r) := by classical exact Finset.univ.filter fun x => f x = -1
    sliceDensity A + ((n : ℝ) / (4 * (r : ℝ) * ((n - r : ℕ) : ℝ))) * sliceTotalInfluence f ≤
      sliceDensity (upperShadow A) := by
  classical
  intro A
  let degA (x : Slice n (r + 1)) : ℕ := (A.filter fun y => y.1 < x.1).card
  let degB (x : Slice n (r + 1)) : ℕ := ((Finset.univ \ A).filter fun y => y.1 < x.1).card
  have hdeg_tot (x : Slice n (r + 1)) : degA x + degB x = r + 1 := by
    have hdisj : Disjoint (A.filter fun y => y.1 < x.1)
        ((Finset.univ \ A).filter fun y => y.1 < x.1) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    have hunion : (A.filter fun y => y.1 < x.1) ∪
        ((Finset.univ \ A).filter fun y => y.1 < x.1) =
        Finset.univ.filter fun y : Slice n r => y.1 < x.1 := by
      ext y; simp [and_comm]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbij : (Finset.univ.filter fun y : Slice n r => y.1 < x.1).card =
        (Finset.univ.filter fun j : Fin n => x.1 j = true).card := by
      refine Finset.card_bij (fun y hy => Classical.choose ((slice_lt_succ_iff y x).mp
          (Finset.mem_filter.mp hy).2))
        (fun y hy => by
          have h := Classical.choose_spec ((slice_lt_succ_iff y x).mp (Finset.mem_filter.mp hy).2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
        (fun y₁ hy₁ y₂ hy₂ hEq => by
          have h1 :=
            Classical.choose_spec ((slice_lt_succ_iff y₁ x).mp (Finset.mem_filter.mp hy₁).2)
          have h2 :=
            Classical.choose_spec ((slice_lt_succ_iff y₂ x).mp (Finset.mem_filter.mp hy₂).2)
          exact Subtype.ext (by rw [h1.2, h2.2, hEq]))
        (fun j hj => by
          have hjx : x.1 j = true := (Finset.mem_filter.mp hj).2
          have hwt : weight (Function.update x.1 j false) = r := by
            have := weight_update_false hjx
            rw [x.2] at this; omega
          let y : Slice n r := ⟨Function.update x.1 j false, hwt⟩
          have hyx : y.1 < x.1 := (slice_lt_succ_iff y x).mpr ⟨j, hjx, rfl⟩
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩, ?_⟩
          have hspec := Classical.choose_spec ((slice_lt_succ_iff y x).mp hyx)
          by_contra hne
          have h1 := congrFun hspec.2 j
          rw [Function.update_of_ne (Ne.symm hne)] at h1
          simp only [y, Function.update_self, hjx] at h1
          exact Bool.false_ne_true h1)
    rw [hbij]
    exact x.2
  have hsum_degA : ∑ x : Slice n (r + 1), degA x = (n - r) * A.card := by
    simp only [degA, Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow : ∀ y ∈ A, (∑ x : Slice n (r + 1), if y.1 < x.1 then 1 else 0) = n - r := by
      intro y _
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun x : Slice n (r + 1) => y.1 < x.1).card =
          (Finset.univ.filter fun j : Fin n => y.1 j = false).card := by
        refine Finset.card_bij
          (fun x hx => Classical.choose ((slice_lt_succ_iff y x).mp (Finset.mem_filter.mp hx).2))
          (fun x hx => by
            have h :=
              Classical.choose_spec ((slice_lt_succ_iff y x).mp (Finset.mem_filter.mp hx).2)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hyj := congrFun h.2
              (Classical.choose ((slice_lt_succ_iff y x).mp (Finset.mem_filter.mp hx).2))
            rw [Function.update_self] at hyj
            exact hyj)
          (fun x₁ hx₁ x₂ hx₂ hEq => by
            have h1 :=
              Classical.choose_spec ((slice_lt_succ_iff y x₁).mp (Finset.mem_filter.mp hx₁).2)
            have h2 :=
              Classical.choose_spec ((slice_lt_succ_iff y x₂).mp (Finset.mem_filter.mp hx₂).2)
            ext i
            by_cases hi :
                i = Classical.choose ((slice_lt_succ_iff y x₁).mp (Finset.mem_filter.mp hx₁).2)
            · subst hi
              rw [h1.1, hEq, h2.1]
            · have hi2 :
                  i ≠ Classical.choose ((slice_lt_succ_iff y x₂).mp (Finset.mem_filter.mp hx₂).2) :=
                hEq ▸ hi
              have hy1 := congrFun h1.2 i
              have hy2 := congrFun h2.2 i
              rw [Function.update_of_ne hi] at hy1
              rw [Function.update_of_ne hi2] at hy2
              exact hy1.symm.trans hy2)
          (fun j hj => by
            have hjy : y.1 j = false := (Finset.mem_filter.mp hj).2
            have hwt : weight (Function.update y.1 j true) = r + 1 := by
              rw [weight_update_true hjy, y.2]
            let x : Slice n (r + 1) := ⟨Function.update y.1 j true, hwt⟩
            have hyx : y.1 < x.1 := (slice_lt_succ_iff y x).mpr ⟨j, by simp [x], by
              funext i; by_cases hi : i = j <;> simp [x, hi, hjy]⟩
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩, ?_⟩
            have hspec := Classical.choose_spec ((slice_lt_succ_iff y x).mp hyx)
            by_contra hne
            have h1 := congrFun hspec.2 j
            rw [Function.update_of_ne (Ne.symm hne)] at h1
            simp only [x, Function.update_self, hjy] at h1
            exact Bool.false_ne_true h1)
      rw [hbij, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, y.2]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
  have hinf_eq : sliceTotalInfluence f =
      (4 : ℝ) * (∑ x : Slice n (r + 1), (degA x : ℝ) * (degB x : ℝ)) /
        ((n : ℝ) * (n.choose r : ℝ)) := by
    let B := Finset.univ \ A
    have hf_ne_iff (y z : Slice n r) : f z ≠ f y ↔ (y ∈ A ∧ z ∈ B) ∨ (y ∈ B ∧ z ∈ A) := by
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hf y with hy | hy <;> rcases hf z with hz | hz <;> simp [hy, hz]
      norm_num
    let E_AB : Finset (Slice n r × Slice n r) :=
      (A ×ˢ B).filter fun p => ∃ i j : Fin n, i < j ∧ p.2 = sliceSwap i j p.1
    have hsum_flips :
        (∑ p ∈ (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => p.1 < p.2),
          (Finset.univ.filter fun y : Slice n r => f (sliceSwap p.1 p.2 y) ≠ f y).card) =
        2 * E_AB.card := by
      have hsplit : ∀ p : Fin n × Fin n,
          (Finset.univ.filter fun y : Slice n r => f (sliceSwap p.1 p.2 y) ≠ f y).card =
          (A.filter fun y => sliceSwap p.1 p.2 y ∈ B).card +
          (B.filter fun y => sliceSwap p.1 p.2 y ∈ A).card := by
        intro p
        have hdisj : Disjoint (A.filter fun y => sliceSwap p.1 p.2 y ∈ B)
            (B.filter fun y => sliceSwap p.1 p.2 y ∈ A) :=
          Finset.disjoint_filter_filter Finset.disjoint_sdiff
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hf_ne_iff]
      have hsym_p : ∀ p : Fin n × Fin n,
          (B.filter fun y => sliceSwap p.1 p.2 y ∈ A).card =
          (A.filter fun y => sliceSwap p.1 p.2 y ∈ B).card := by
        intro p
        have hinv : ∀ u : Slice n r, sliceSwap p.1 p.2 (sliceSwap p.1 p.2 u) = u := fun u => by
          ext k; simp [sliceSwap, swapBits]
        refine Finset.card_bij (fun y _ => sliceSwap p.1 p.2 y)
          (fun y hy => by
            simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.2, by rw [hinv]; exact hy.1⟩)
          (fun y₁ _ y₂ _ h => (sliceSwapEquiv p.1 p.2).injective h)
          (fun z hz => by
            simp only [Finset.mem_filter] at hz
            refine ⟨sliceSwap p.1 p.2 z, Finset.mem_filter.mpr ⟨hz.2, by rw [hinv]; exact hz.1⟩,
              hinv z⟩)
      simp_rw [hsplit, hsym_p, ← two_mul, ← Finset.mul_sum]
      congr 1
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => (q.2, sliceSwap q.1.1 q.1.2 q.2))
        (fun q hq => by
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.2.1, hq.2.2⟩,
            q.1.1, q.1.2, hq.1.2, rfl⟩)
        (fun q₁ hq₁ q₂ hq₂ hEq => by
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hq₁ hq₂
          have hy : q₁.2 = q₂.2 := (Prod.mk.inj hEq).1
          have hswap : sliceSwap q₁.1.1 q₁.1.2 q₁.2 = sliceSwap q₂.1.1 q₂.1.2 q₂.2 :=
            (Prod.mk.inj hEq).2
          have hne_swap : sliceSwap q₁.1.1 q₁.1.2 q₁.2 ≠ q₁.2 := by
            intro h
            have h1 := hq₁.2.1
            have h2 := h ▸ hq₁.2.2
            exact (Finset.mem_sdiff.mp h2).2 h1
          have hdiff₁ : q₁.2.1 q₁.1.1 ≠ q₁.2.1 q₁.1.2 := by
            intro heq
            apply hne_swap
            ext k
            simp only [sliceSwap, swapBits, Function.comp_apply]
            by_cases hk1 : k = q₁.1.1
            · subst hk1; simp [heq]
            · by_cases hk2 : k = q₁.1.2
              · subst hk2; simp [heq]
              · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          have hset : ∀ (i j : Fin n) (u : BitString n), u i ≠ u j →
              ∀ k, swapBits i j u k ≠ u k ↔ k = i ∨ k = j := by
            intro i j u hij k
            simp only [swapBits, Function.comp_apply]
            by_cases hk1 : k = i
            · subst hk1; simp [hij.symm]
            · by_cases hk2 : k = j
              · subst hk2; simp [hij]
              · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hk1, hk2]
          have hdiff₂ : q₂.2.1 q₂.1.1 ≠ q₂.2.1 q₂.1.2 := by
            rw [← hy]
            intro heq
            apply hne_swap
            rw [hswap, ← hy]
            ext k
            simp only [sliceSwap, swapBits, Function.comp_apply]
            by_cases hk1 : k = q₂.1.1
            · subst hk1; simp [heq]
            · by_cases hk2 : k = q₂.1.2
              · subst hk2; simp [heq]
              · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          have hp1 : q₁.1.1 = q₂.1.1 ∨ q₁.1.1 = q₂.1.2 := by
            have h1 := (hset q₁.1.1 q₁.1.2 q₁.2.1 hdiff₁ q₁.1.1).mpr (Or.inl rfl)
            have hcongr : swapBits q₁.1.1 q₁.1.2 q₁.2.1 q₁.1.1 =
                swapBits q₂.1.1 q₂.1.2 q₂.2.1 q₁.1.1 :=
              congrFun (congrArg Subtype.val hswap) q₁.1.1
            rw [hcongr, ← hy] at h1
            exact (hset q₂.1.1 q₂.1.2 q₁.2.1 (hy ▸ hdiff₂) q₁.1.1).mp h1
          have hp2 : q₁.1.2 = q₂.1.1 ∨ q₁.1.2 = q₂.1.2 := by
            have h2 := (hset q₁.1.1 q₁.1.2 q₁.2.1 hdiff₁ q₁.1.2).mpr (Or.inr rfl)
            have hcongr : swapBits q₁.1.1 q₁.1.2 q₁.2.1 q₁.1.2 =
                swapBits q₂.1.1 q₂.1.2 q₂.2.1 q₁.1.2 :=
              congrFun (congrArg Subtype.val hswap) q₁.1.2
            rw [hcongr, ← hy] at h2
            exact (hset q₂.1.1 q₂.1.2 q₁.2.1 (hy ▸ hdiff₂) q₁.1.2).mp h2
          have hlt1 : q₁.1.1 < q₁.1.2 := hq₁.1.2
          have hlt2 : q₂.1.1 < q₂.1.2 := hq₂.1.2
          have hp : q₁.1 = q₂.1 := by
            rcases q₁ with ⟨⟨a₁, b₁⟩, y₁⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, y₂⟩
            rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
            · exact absurd (h ▸ hlt1) (lt_irrefl _)
            · subst h; rfl
            · exact absurd (lt_trans hlt1 (h ▸ hlt2)) (lt_irrefl _)
            · exact absurd (h ▸ hlt1) (lt_irrefl _)
          exact Sigma.ext hp (heq_of_eq hy))
        (fun e he => by
          obtain ⟨hprod, i, j, hij, hsw⟩ := Finset.mem_filter.mp he
          obtain ⟨hyA, hzB⟩ := Finset.mem_product.mp hprod
          exact ⟨⟨(i, j), e.1⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩,
             Finset.mem_filter.mpr ⟨hyA, hsw ▸ hzB⟩⟩,
            Prod.ext rfl hsw.symm⟩)
    have hE_eq : E_AB.card = ∑ x : Slice n (r + 1), degA x * degB x := by
      have hcard_sig :
          (Finset.univ.sigma fun x : Slice n (r + 1) =>
            (A.filter fun y => y.1 < x.1) ×ˢ (B.filter fun z => z.1 < x.1)).card =
          ∑ x : Slice n (r + 1), degA x * degB x := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun x _ => Finset.card_product _ _
      rw [← hcard_sig]
      symm
      refine Finset.card_bij (fun q _ => q.2)
        (fun q hq => by
          obtain ⟨_, hprod⟩ := Finset.mem_sigma.mp hq
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
          obtain ⟨hyA, hyx⟩ := Finset.mem_filter.mp h1
          obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp h2
          obtain ⟨j, hjx, hy_eq⟩ := (slice_lt_succ_iff q.2.1 q.1).mp hyx
          obtain ⟨i, hix, hz_eq⟩ := (slice_lt_succ_iff q.2.2 q.1).mp hzx
          have hij : i ≠ j := by
            intro h
            have heq : q.2.1 = q.2.2 := Subtype.ext (by rw [hy_eq, hz_eq, h])
            exact (Finset.mem_sdiff.mp hzB).2 (heq ▸ hyA)
          have hsw : ∀ u v : Fin n, (u = i ∧ v = j ∨ u = j ∧ v = i) →
              q.2.2 = sliceSwap u v q.2.1 := by
            intro u v huv
            ext k
            simp only [sliceSwap, swapBits, Function.comp_apply]
            rw [hy_eq, hz_eq]
            rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · subst hu; subst hv
              by_cases hk1 : k = u
              · subst hk1; simp
              · by_cases hk2 : k = v
                · subst hk2
                  simp [Function.update_of_ne hij, Function.update_of_ne hij.symm, hix, hjx]
                · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hk1, hk2]
            · subst hu; subst hv
              by_cases hk1 : k = u
              · subst hk1
                simp [Function.update_of_ne hij, Function.update_of_ne hij.symm, hix, hjx]
              · by_cases hk2 : k = v
                · subst hk2; simp
                · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hk1, hk2]
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyA, hzB⟩, ?_⟩
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact ⟨i, j, hlt, hsw i j (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨j, i, hgt, hsw j i (Or.inr ⟨rfl, rfl⟩)⟩)
        (fun q₁ hq₁ q₂ hq₂ hEq => by
          obtain ⟨_, hp₁⟩ := Finset.mem_sigma.mp hq₁
          obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
          obtain ⟨hyA₁, hyx₁⟩ := Finset.mem_filter.mp h1a
          obtain ⟨hzB₁, hzx₁⟩ := Finset.mem_filter.mp h1b
          obtain ⟨_, hp₂⟩ := Finset.mem_sigma.mp hq₂
          obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
          obtain ⟨hyA₂, hyx₂⟩ := Finset.mem_filter.mp h2a
          obtain ⟨hzB₂, hzx₂⟩ := Finset.mem_filter.mp h2b
          have hor : ∀ (x : Slice n (r + 1)) (y z : Slice n r),
              y ∈ A → z ∈ B → y.1 < x.1 → z.1 < x.1 →
              ∀ k, x.1 k = (y.1 k || z.1 k) := by
            intro x y z hyA hzB hyx hzx k
            obtain ⟨j, hjx, hy_eq⟩ := (slice_lt_succ_iff y x).mp hyx
            obtain ⟨i, hix, hz_eq⟩ := (slice_lt_succ_iff z x).mp hzx
            have hij : i ≠ j := fun h =>
              (Finset.mem_sdiff.mp hzB).2 ((Subtype.ext (by rw [hy_eq, hz_eq, h]) : y = z) ▸ hyA)
            rw [hy_eq, hz_eq]
            by_cases hk1 : k = i
            · subst hk1; simp [hix, hij]
            · by_cases hk2 : k = j
              · subst hk2; simp [hjx, hij.symm]
              · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
          have hx : q₁.1 = q₂.1 := by
            ext k
            rw [hor q₁.1 q₁.2.1 q₁.2.2 hyA₁ hzB₁ hyx₁ hzx₁ k,
              hor q₂.1 q₂.2.1 q₂.2.2 hyA₂ hzB₂ hyx₂ hzx₂ k, hEq]
          exact Sigma.ext hx (heq_of_eq hEq))
        (fun e he => by
          obtain ⟨hprod, i, j, hij, hsw⟩ := Finset.mem_filter.mp he
          obtain ⟨hyA, hzB⟩ := Finset.mem_product.mp hprod
          have hne : e.2 ≠ e.1 := fun h => (Finset.mem_sdiff.mp hzB).2 (h ▸ hyA)
          have hdiff : e.1.1 i ≠ e.1.1 j := by
            intro heq
            apply hne
            rw [hsw]
            ext k
            simp only [sliceSwap, swapBits, Function.comp_apply]
            by_cases hk1 : k = i
            · subst hk1; simp [heq]
            · by_cases hk2 : k = j
              · subst hk2; simp [heq]
              · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          have hlt_both : ∃ x : Slice n (r + 1), e.1.1 < x.1 ∧ e.2.1 < x.1 := by
            cases hi : e.1.1 i with
            | false =>
              have hj : e.1.1 j = true := by cases h : e.1.1 j <;> simp_all
              have hwt : weight (Function.update e.1.1 i true) = r + 1 := by
                rw [weight_update_true hi, e.1.2]
              refine ⟨⟨Function.update e.1.1 i true, hwt⟩, ?_, ?_⟩
              · exact (slice_lt_succ_iff e.1 _).mpr ⟨i, by simp, by
                  funext k; by_cases hk : k = i <;> simp [hk, hi]⟩
              · refine (slice_lt_succ_iff e.2 _).mpr ⟨j, by simp [ne_of_gt hij, hj], ?_⟩
                funext k
                rw [hsw]
                simp only [sliceSwap, swapBits, Function.comp_apply]
                by_cases hk1 : k = i
                · subst hk1; simp [ne_of_lt hij, hj]
                · by_cases hk2 : k = j
                  · subst hk2; simp [hi]
                  · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hk1, hk2]
            | true =>
              have hj : e.1.1 j = false := by cases h : e.1.1 j <;> simp_all
              have hwt : weight (Function.update e.1.1 j true) = r + 1 := by
                rw [weight_update_true hj, e.1.2]
              refine ⟨⟨Function.update e.1.1 j true, hwt⟩, ?_, ?_⟩
              · exact (slice_lt_succ_iff e.1 _).mpr ⟨j, by simp, by
                  funext k; by_cases hk : k = j <;> simp [hk, hj]⟩
              · refine (slice_lt_succ_iff e.2 _).mpr ⟨i, by simp [ne_of_lt hij, hi], ?_⟩
                funext k
                rw [hsw]
                simp only [sliceSwap, swapBits, Function.comp_apply]
                by_cases hk1 : k = i
                · subst hk1; simp [hj]
                · by_cases hk2 : k = j
                  · subst hk2; simp [ne_of_gt hij, hi]
                  · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hk1, hk2]
          obtain ⟨x, hx1, hx2⟩ := hlt_both
          exact ⟨⟨x, e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ x, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hyA, hx1⟩, Finset.mem_filter.mpr ⟨hzB, hx2⟩⟩⟩, rfl⟩)
    unfold sliceTotalInfluence pairInfluence
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
    rw [hsum_flips, hE_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    simp_rw [Nat.cast_mul]
    rw [div_div, mul_comm (n.choose r : ℝ) (n : ℝ)]
    ring
  have hch_rel : ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) := by
    have hnat : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) := Nat.choose_succ_right_eq n r
    have hcast : (n.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (n.choose r : ℝ) * ((n - r : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hch_r_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_r1_pos : (0 : ℝ) < (n.choose (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmu_A : sliceDensity A =
      (∑ x : Slice n (r + 1), (degA x : ℝ) / ((r + 1 : ℕ) : ℝ)) / (n.choose (r + 1) : ℝ) := by
    rw [sliceDensity_eq_card_div, ← Finset.sum_div, ← Nat.cast_sum, hsum_degA, Nat.cast_mul]
    field_simp
    calc (A.card : ℝ) * ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)
        = (A.card : ℝ) * (((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)) := by ring
      _ = (A.card : ℝ) * (((n - r : ℕ) : ℝ) * (n.choose r : ℝ)) := by rw [← hch_rel]
      _ = (A.card : ℝ) * (n.choose r : ℝ) * ((n - r : ℕ) : ℝ) := by ring
  have hmu_up : sliceDensity (upperShadow A) =
      (∑ x : Slice n (r + 1), if 0 < degA x then (1 : ℝ) else 0) / (n.choose (r + 1) : ℝ) := by
    rw [sliceDensity_eq_card_div]
    congr 1
    have hcard_eq : (upperShadow A).card =
        (Finset.univ.filter fun x : Slice n (r + 1) => 0 < degA x).card := by
      congr 1
      ext x
      simp only [mem_upperShadow, Finset.mem_filter, Finset.mem_univ, true_and, degA,
        Finset.card_pos, Finset.Nonempty]
    rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hinf_term :
      ((n : ℝ) / (4 * (r : ℝ) * ((n - r : ℕ) : ℝ))) * sliceTotalInfluence f =
      (∑ x : Slice n (r + 1),
        (degA x : ℝ) * (degB x : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) / (n.choose (r + 1) : ℝ) := by
    rw [hinf_eq, ← Finset.sum_div]
    field_simp
    calc (∑ x : Slice n (r + 1), (degA x : ℝ) * (degB x : ℝ)) *
            ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)
        = (∑ x : Slice n (r + 1), (degA x : ℝ) * (degB x : ℝ)) *
            (((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)) := by ring
      _ = (∑ x : Slice n (r + 1), (degA x : ℝ) * (degB x : ℝ)) *
            (((n - r : ℕ) : ℝ) * (n.choose r : ℝ)) := by rw [← hch_rel]
      _ = ((n - r : ℕ) : ℝ) *
            (∑ x : Slice n (r + 1), (degA x : ℝ) * (degB x : ℝ)) * (n.choose r : ℝ) := by ring
  rw [hmu_A, hmu_up, hinf_term, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hch_r1_pos)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have htot := hdeg_tot x
  by_cases ha0 : degA x = 0
  · simp [ha0]
  · have ha_pos : 0 < degA x := Nat.pos_of_ne_zero ha0
    simp only [ha_pos, ↓reduceIte]
    by_cases ha_top : degA x = r + 1
    · have hb0 : degB x = 0 := by omega
      rw [ha_top, hb0]
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
      exact le_of_eq (div_self (by positivity))
    · have ha_le : degA x ≤ r := by omega
      have hB_eq : (degB x : ℝ) = ((r + 1 : ℕ) : ℝ) - (degA x : ℝ) := by
        have hcast : (degA x : ℝ) + (degB x : ℝ) = ((r + 1 : ℕ) : ℝ) := by exact_mod_cast htot
        linarith
      have ha_le_r : (degA x : ℝ) ≤ (r : ℝ) := by exact_mod_cast ha_le
      have hB_nonneg : 0 ≤ (degB x : ℝ) := Nat.cast_nonneg _
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hstep : (degA x : ℝ) * (degB x : ℝ) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) ≤
          (degB x : ℝ) / ((r + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hr1_pos]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha_le_r hB_nonneg) (le_of_lt hr1_pos)
        linarith
      have hsum1 :
          (degA x : ℝ) / ((r + 1 : ℕ) : ℝ) + (degB x : ℝ) / ((r + 1 : ℕ) : ℝ) = 1 := by
        rw [← add_div, hB_eq, add_sub_cancel, div_self (ne_of_gt hr1_pos)]
      linarith

/-- **O'Donnell–Wimmer Shadow-Influence Inequality**:
for `0 < r < n`, `f : Slice n r → {±1}`, and `A = f⁻¹(-1)`,
`min {μ(∂⁺ A), μ(∂⁻ A)} ≥ μ(A) + (n / (4 r (n - r))) I[f] ≥ μ(A) + I[f] / n`. -/
theorem odonnell_wimmer_shadow_influence {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let A : Finset (Slice n r) := by classical exact Finset.univ.filter fun x => f x = -1
    sliceDensity A + (1 / (n : ℝ)) * sliceTotalInfluence f ≤
      sliceDensity A + ((n : ℝ) / (4 * (r : ℝ) * ((n - r : ℕ) : ℝ))) * sliceTotalInfluence f ∧
    sliceDensity A + ((n : ℝ) / (4 * (r : ℝ) * ((n - r : ℕ) : ℝ))) * sliceTotalInfluence f ≤
      min (sliceDensity (upperShadow A)) (sliceDensity (lowerShadow A)) := by
  classical
  intro A
  have hr : r ≤ n := le_of_lt hrn
  have hup := odonnell_wimmer_upper hr0 hrn f hf
  have hlow : sliceDensity A + ((n : ℝ) / (4 * (r : ℝ) * ((n - r : ℕ) : ℝ))) *
      sliceTotalInfluence f ≤ sliceDensity (lowerShadow A) := by
    let r' := n - r
    have hr'0 : 0 < r' := by omega
    have hr'n : r' < n := by omega
    let f' : Slice n r' → ℝ := fun y => f ((sliceComplEquiv hr).symm y)
    have hf' : ∀ y, f' y = 1 ∨ f' y = -1 := fun y => hf _
    have hup' := odonnell_wimmer_upper hr'0 hr'n f' hf'
    let A' : Finset (Slice n r') := Finset.univ.filter fun y => f' y = -1
    have hmuA : sliceDensity A' = sliceDensity A := by
      rw [sliceDensity_eq_card_div, sliceDensity_eq_card_div]
      rw [show n.choose r' = n.choose r from Nat.choose_symm hr]
      congr 1
      have hcard : A'.card = A.card := by
        refine Finset.card_bij (fun y _ => (sliceComplEquiv hr).symm y)
          (fun y hy => by
            simp only [A', A, f', Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy)
          (fun _ _ _ _ h => (sliceComplEquiv hr).symm.injective h)
          (fun x hx => ⟨sliceComplEquiv hr x, by
            simp only [A', A, f', Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply] at hx ⊢
            exact hx, (sliceComplEquiv hr).symm_apply_apply x⟩)
      exact_mod_cast hcard
    have hinf : sliceTotalInfluence f' = sliceTotalInfluence f := by
      unfold sliceTotalInfluence pairInfluence
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show n.choose r' = n.choose r from Nat.choose_symm hr]
      congr 2
      have hcard :
          (Finset.univ.filter fun y : Slice n r' => f' (sliceSwap p.1 p.2 y) ≠ f' y).card =
          (Finset.univ.filter fun x : Slice n r => f (sliceSwap p.1 p.2 x) ≠ f x).card := by
        refine Finset.card_bij (fun y _ => (sliceComplEquiv hr).symm y)
          (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f'] at hy ⊢
            have hcomm : (sliceComplEquiv hr).symm (sliceSwap p.1 p.2 y) =
                sliceSwap p.1 p.2 ((sliceComplEquiv hr).symm y) := by
              ext k
              simp only [sliceSwap, swapBits, Function.comp_apply, sliceComplEquiv_symm_val]
            rwa [← hcomm])
          (fun _ _ _ _ h => (sliceComplEquiv hr).symm.injective h)
          (fun x hx => by
            refine ⟨sliceComplEquiv hr x, ?_, (sliceComplEquiv hr).symm_apply_apply x⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f'] at hx ⊢
            have hcomm : (sliceComplEquiv hr).symm (sliceSwap p.1 p.2 (sliceComplEquiv hr x)) =
                sliceSwap p.1 p.2 x := by
              ext k
              simp only [sliceSwap, swapBits, Function.comp_apply, sliceComplEquiv_symm_val,
                sliceComplEquiv_apply, sliceCompl_val, Bool.not_not]
            rwa [hcomm, Equiv.symm_apply_apply])
      exact_mod_cast hcard
    have hmuLow : sliceDensity (upperShadow A') = sliceDensity (lowerShadow A) := by
      rw [sliceDensity_eq_card_div, sliceDensity_eq_card_div]
      have hsym : n.choose (r' + 1) = n.choose (r - 1) := by
        rw [← Nat.choose_symm (by omega : r' + 1 ≤ n)]
        congr 1; omega
      rw [hsym]
      congr 1
      have hcard : (upperShadow A').card = (lowerShadow A).card := by
        refine Finset.card_bij
          (fun z _ => ⟨fun i => !z.1 i, by rw [weight_not, Fintype.card_fin, z.2]; omega⟩)
          (fun z hz => by
            obtain ⟨y, hyA', hyz⟩ := mem_upperShadow.mp hz
            refine mem_lowerShadow.mpr ⟨(sliceComplEquiv hr).symm y, ?_, ?_⟩
            · simp only [A', A, f', Finset.mem_filter, Finset.mem_univ, true_and] at hyA' ⊢
              exact hyA'
            · refine lt_iff_le_and_ne.mpr ⟨fun i => ?_, fun hEq => hyz.ne (funext fun i => ?_)⟩
              · have hle := hyz.le i
                change (!z.1 i) ≤ ((sliceComplEquiv hr).symm y).1 i
                rw [sliceComplEquiv_symm_val hr y i]
                cases hyi : y.1 i <;> cases hzi : z.1 i <;> simp_all
              · have hi := congrFun hEq i
                change (!z.1 i) = ((sliceComplEquiv hr).symm y).1 i at hi
                rw [sliceComplEquiv_symm_val hr y i] at hi
                cases hyi : y.1 i <;> cases hzi : z.1 i <;> simp_all)
          (fun z₁ _ z₂ _ hEq => Subtype.ext (funext fun i => by
            have hi := congrFun (congrArg Subtype.val hEq) i
            change (!z₁.1 i) = (!z₂.1 i) at hi
            cases h1 : z₁.1 i <;> cases h2 : z₂.1 i <;> simp_all))
          (fun w hw => by
            obtain ⟨x, hxA, hwx⟩ := mem_lowerShadow.mp hw
            let z : Slice n (r' + 1) :=
              ⟨fun i => !w.1 i, by rw [weight_not, Fintype.card_fin, w.2]; omega⟩
            refine ⟨z, mem_upperShadow.mpr ⟨sliceComplEquiv hr x, ?_, ?_⟩,
              Subtype.ext (funext fun i => by simp [z])⟩
            · simp only [A', A, f', Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply] at hxA ⊢
              exact hxA
            · refine lt_iff_le_and_ne.mpr ⟨fun i => ?_, fun hEq => hwx.ne (funext fun i => ?_)⟩
              · have hle := hwx.le i
                change (sliceComplEquiv hr x).1 i ≤ z.1 i
                rw [sliceComplEquiv_apply, sliceCompl_val]
                dsimp only [z]
                cases hwi : w.1 i <;> cases hxi : x.1 i <;> simp_all
              · have hi := congrFun hEq i
                change (sliceComplEquiv hr x).1 i = z.1 i at hi
                rw [sliceComplEquiv_apply, sliceCompl_val] at hi
                dsimp only [z] at hi
                cases hwi : w.1 i <;> cases hxi : x.1 i <;> simp_all)
      exact_mod_cast hcard
    have hcoeff : (4 * (r' : ℝ) * ((n - r' : ℕ) : ℝ)) = 4 * (r : ℝ) * ((n - r : ℕ) : ℝ) := by
      have hnr' : n - r' = r := by omega
      rw [hnr']
      ring
    rw [← hmuA, ← hinf, ← hmuLow, ← hcoeff]
    exact hup'
  refine ⟨?_, le_min hup hlow⟩
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sliceTotalInfluence_nonneg f))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hn_pos (by positivity)]
  have hnr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr
  rw [hnr_cast]
  nlinarith [sq_nonneg ((n : ℝ) - 2 * (r : ℝ))]

end CslibFrontier.Foundations.BooleanAnalysis
