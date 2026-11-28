module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Integer Solutions of Integer Linear Systems

This module proves an explicit Cramer-bound existence theorem for small integer solutions to
linear equations `A *ᵥ x = b` over `ℤ`. Given any integer solution `x : n → ℤ` to `A *ᵥ x = b`
where all entries of `A` and `b` have absolute value at most `B`, selecting a maximal full-rank
square submatrix `M = A_{I, J}` and reducing non-basic coordinates modulo `|det M|` along integer
Cramer kernel vectors yields an integer solution `y : n → ℤ` satisfying
`|y j| ≤ (Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m` for all `j`.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.exists_int_mulVec_eq_small`: every solvable
  integer linear system `A *ᵥ x = b` with entries bounded by `B` admits a bounded integer solution.
-/

open scoped Nat Matrix

namespace CslibFrontier.Foundations.LinearAlgebra.Matrix

public section

/-- If an integer linear system `A *ᵥ x = b` has an integer solution `x : n → ℤ` and every entry of
`A` and `b` has absolute value at most `B`, then there exists an integer solution `y : n → ℤ` with
`A *ᵥ y = b` and `|y j| ≤ (Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m` for all
`j`. -/
public theorem exists_int_mulVec_eq_small {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    {x : n → ℤ} (hAx : A *ᵥ x = b) :
    ∃ y : n → ℤ, A *ᵥ y = b ∧
      ∀ j, |y j| ≤ ((Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m : ℕ) := by
  classical
  by_cases hB0 : B = 0
  · refine ⟨0, ?_, fun j => by rw [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _⟩
    have hA0 : A = 0 := by
      ext i j; exact abs_eq_zero.mp (le_antisymm (by simpa [hB0] using hA i j) (abs_nonneg _))
    funext i
    have hbi : b i = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hB0] using hb i) (abs_nonneg _))
    simp [hA0, hbi]
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB0
  let AQ : Matrix m n ℚ := A.map (Int.cast : ℤ → ℚ)
  let rowIndepSet : Finset (Finset m) :=
    Finset.univ.filter fun I => LinearIndepOn ℚ (fun i : m => AQ i) (I : Set m)
  have hrow_ne : rowIndepSet.Nonempty := ⟨∅, by simp [rowIndepSet]⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image rowIndepSet Finset.card hrow_ne
  have hI_ind : LinearIndepOn ℚ (fun i : m => AQ i) (I : Set m) :=
    (Finset.mem_filter.mp hI_mem).2
  have hI_span : ∀ i₀ : m, AQ i₀ ∈ Submodule.span ℚ ((fun i : m => AQ i) '' (I : Set m)) := by
    intro i₀
    by_cases hi₀ : i₀ ∈ I
    · exact Submodule.subset_span ⟨i₀, hi₀, rfl⟩
    · by_contra hnot
      have hind' : LinearIndepOn ℚ (fun i : m => AQ i) (↑(insert i₀ I) : Set m) := by
        rw [Finset.coe_insert]
        exact hI_ind.insert hnot
      have hcard_le := hI_max (insert i₀ I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩)
      rw [Finset.card_insert_of_notMem hi₀] at hcard_le
      omega
  let colI : n → (I → ℚ) := fun j i => AQ i.1 j
  let colIndepSet : Finset (Finset n) :=
    Finset.univ.filter fun J => LinearIndepOn ℚ colI (J : Set n)
  have hcol_ne : colIndepSet.Nonempty := ⟨∅, by simp [colIndepSet]⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image colIndepSet Finset.card hcol_ne
  have hJ_ind : LinearIndepOn ℚ colI (J : Set n) := (Finset.mem_filter.mp hJ_mem).2
  have hJ_span : ∀ j₀ : n, colI j₀ ∈ Submodule.span ℚ (colI '' (J : Set n)) := by
    intro j₀
    by_cases hj₀ : j₀ ∈ J
    · exact Submodule.subset_span ⟨j₀, hj₀, rfl⟩
    · by_contra hnot
      have hind' : LinearIndepOn ℚ colI (↑(insert j₀ J) : Set n) := by
        rw [Finset.coe_insert]
        exact hJ_ind.insert hnot
      have hcard_le := hJ_max (insert j₀ J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩)
      rw [Finset.card_insert_of_notMem hj₀] at hcard_le
      omega
  have hJ_le_I : J.card ≤ I.card := by
    have hli : LinearIndependent ℚ (fun j : J => colI j.1) := hJ_ind
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hle
    simpa using hle
  have hI_le_J : I.card ≤ J.card := by
    let L : (I → ℚ) →ₗ[ℚ] (J → ℚ) := {
      toFun := fun v j => ∑ i : I, v i * colI j.1 i
      map_add' := fun u v => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext j; simp [mul_assoc, Finset.mul_sum]
    }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have horth_all : ∀ k : n, (∑ i : I, v i * colI k i) = 0 := by
        intro k
        have hmem := hJ_span k
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨j, hj, rfl⟩
          exact congrFun hv ⟨j, hj⟩
        · simp
        · intro a b _ _ ha hb
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
        · intro c a _ ha
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ha, mul_zero]
      have hsum0 : (∑ i : I, v i • AQ i.1) = 0 := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact horth_all k
      have hli : LinearIndependent ℚ (fun i : I => AQ i.1) := hI_ind
      have hv0 := Fintype.linearIndependent_iff.mp hli v hsum0
      funext i
      exact hv0 i
    have hle := LinearMap.finrank_le_finrank_of_injective hLinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    simpa using hle
  have hIJ_card : Fintype.card I = Fintype.card J := by
    simp [le_antisymm hI_le_J hJ_le_I]
  let e : I ≃ J := Fintype.equivOfCardEq hIJ_card
  let M : Matrix I I ℤ := Matrix.of fun i₁ i₂ => A i₁.1 (e i₂).1
  let MQ : Matrix I I ℚ := M.map (Int.cast : ℤ → ℚ)
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    have hMQ0 : MQ.det = 0 := by
      have hcast : ((M.det : ℤ) : ℚ) = MQ.det := (Int.castRingHom ℚ).map_det M
      rw [← hcast, hdet0, Int.cast_zero]
    obtain ⟨w, hw_ne, hMQw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ0
    apply hw_ne
    have hsum0 : (∑ i₂ : I, w i₂ • colI (e i₂).1) = 0 := by
      funext i₁
      have hi := congrFun hMQw i₁
      simp only [MQ, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colI, AQ] at hi ⊢
      simpa [mul_comm] using hi
    have hli : LinearIndependent ℚ (fun i₂ : I => colI (e i₂).1) :=
      (hJ_ind : LinearIndependent ℚ (fun j : J => colI j.1)).comp e e.injective
    funext i₂
    exact Fintype.linearIndependent_iff.mp hli w hsum0 i₂
  let Dmax : ℕ := (Fintype.card I)! * B ^ Fintype.card I
  have hdet_le : ∀ (N : Matrix I I ℤ), (∀ i₁ i₂, |N i₁ i₂| ≤ B) → |N.det| ≤ (Dmax : ℤ) := by
    intro N hN
    simpa [Dmax] using Matrix.det_le (abv := AbsoluteValue.abs) hN
  have hM_entries : ∀ i₁ i₂ : I, |M i₁ i₂| ≤ B := fun i₁ i₂ => hA i₁.1 (e i₂).1
  have hΔ_le : |M.det| ≤ (Dmax : ℤ) := hdet_le M hM_entries
  have hcramer_le : ∀ (v : I → ℤ), (∀ i, |v i| ≤ B) → ∀ i₀ : I,
      |Matrix.cramer M v i₀| ≤ (Dmax : ℤ) := by
    intro v hv i₀
    rw [Matrix.cramer_apply]
    refine hdet_le _ fun i₁ i₂ => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hv i₁
    · exact hM_entries i₁ i₂
  let w (k : n) : n → ℤ := fun j =>
    if hj : j ∈ J then -Matrix.cramer M (fun i => A i.1 k) (e.symm ⟨j, hj⟩)
    else if j = k then M.det else 0
  have hAw : ∀ k : n, k ∉ J → A *ᵥ w k = 0 := by
    intro k hk
    have hAw_I : ∀ i : I, (A *ᵥ w k) i.1 = 0 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, w]
      have hJ_sum : (∑ j : n, A i.1 j *
            (if hj : j ∈ J then -Matrix.cramer M (fun i' => A i'.1 k) (e.symm ⟨j, hj⟩)
             else if j = k then M.det else 0)) =
          -(∑ i₂ : I, M i i₂ * Matrix.cramer M (fun i' => A i'.1 k) i₂) + A i.1 k * M.det := by
        have h1 : (∑ j : n, A i.1 j *
              (if hj : j ∈ J then -Matrix.cramer M (fun i' => A i'.1 k) (e.symm ⟨j, hj⟩)
               else if j = k then M.det else 0)) =
            (∑ j : J, A i.1 j.1 * (-Matrix.cramer M (fun i' => A i'.1 k) (e.symm j))) +
            A i.1 k * M.det := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
          congr 1
          · have hfilt : Finset.univ.filter (· ∈ J) = J := by ext j; simp
            rw [hfilt, ← Finset.sum_coe_sort J]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [j.2]
          · rw [Finset.sum_eq_single k]
            · simp [hk]
            · intro j hj hne
              have hjJ : j ∉ J := (Finset.mem_filter.mp hj).2
              simp [hjJ, hne]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hnot
        rw [h1]
        congr 1
        rw [← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply, mul_neg, Finset.sum_neg_distrib, M, Matrix.of_apply]
      rw [hJ_sum]
      have hcr := congrFun (Matrix.mulVec_cramer M (fun i' => A i'.1 k)) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcr
      rw [hcr]
      ring
    funext i₀
    apply Int.cast_injective (α := ℚ)
    have hcast : (((A *ᵥ w k) i₀ : ℤ) : ℚ) = dotProduct (AQ i₀) (fun j => (w k j : ℚ)) := by
      simp [Matrix.mulVec, dotProduct, AQ]
    rw [hcast, Pi.zero_apply, Int.cast_zero]
    have hmem := hI_span i₀
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, hi, rfl⟩
      have h0 : (((A *ᵥ w k) i : ℤ) : ℚ) = 0 := by rw [hAw_I ⟨i, hi⟩, Int.cast_zero]
      simpa [Matrix.mulVec, dotProduct, AQ] using h0
    · simp [dotProduct]
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro c a _ ha
      rw [smul_dotProduct, smul_eq_mul, ha, mul_zero]
  let q (k : n) : ℤ := if 0 < M.det then x k / M.det else -(x k / (-M.det))
  let nonBasic : Finset n := Finset.univ.filter (· ∉ J)
  let y : n → ℤ := x - ∑ k ∈ nonBasic, q k • w k
  have hAy : A *ᵥ y = b := by
    have hlin : A *ᵥ (∑ k ∈ nonBasic, q k • w k) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Matrix.mulVec_smul, hAw k (Finset.mem_filter.mp hk).2, smul_zero]
    rw [show y = x - ∑ k ∈ nonBasic, q k • w k from rfl, Matrix.mulVec_sub, hAx, hlin, sub_zero]
  have hy_nonBasic : ∀ k : n, k ∉ J → |y k| < |M.det| := by
    intro k hk
    have hk_mem : k ∈ nonBasic := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hsum_k : (∑ k' ∈ nonBasic, q k' • w k') k = q k * M.det := by
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [w, hk]
      · intro k' hk' hne
        simp [w, hk, Ne.symm hne]
      · intro hnot; exact absurd hk_mem hnot
    have hyk : y k = x k - q k * M.det := by
      rw [show y k = x k - (∑ k' ∈ nonBasic, q k' • w k') k from rfl, hsum_k]
    rw [hyk]
    rcases lt_or_gt_of_ne hM_det_ne with hneg | hpos
    · have hpos' : 0 < -M.det := neg_pos.mpr hneg
      have hq : q k = -(x k / (-M.det)) := ite_eq_right (by omega)
      rw [hq, abs_of_neg hneg]
      have hmod_eq : x k - -(x k / (-M.det)) * M.det = x k % (-M.det) := by
        have hdm := Int.mul_ediv_add_emod (x k) (-M.det)
        linarith
      rw [hmod_eq, abs_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos'))]
      exact Int.emod_lt_of_pos (x k) hpos'
    · have hq : q k = x k / M.det := ite_eq_left hpos
      rw [hq, abs_of_pos hpos]
      have hmod_eq : x k - (x k / M.det) * M.det = x k % M.det := by
        have hdm := Int.mul_ediv_add_emod (x k) M.det
        linarith
      rw [hmod_eq, abs_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]
      exact Int.emod_lt_of_pos (x k) hpos
  have hDmax_le : Dmax ≤ (Fintype.card m)! * B ^ Fintype.card m := by
    have hIm : Fintype.card I ≤ Fintype.card m := by simpa using Finset.card_le_univ I
    exact Nat.mul_le_mul (Nat.factorial_le hIm) (Nat.pow_le_pow_right hB1 hIm)
  refine ⟨y, hAy, fun j => ?_⟩
  by_cases hj : j ∈ J
  · let i₀ : I := e.symm ⟨j, hj⟩
    have hj_eq : (e i₀).1 = j := by simp [i₀]
    let rhs : I → ℤ := fun i => b i.1 - ∑ k ∈ nonBasic, A i.1 k * y k
    have hMy : M *ᵥ (fun i₂ : I => y (e i₂).1) = rhs := by
      funext i
      have hAi := congrFun hAy i.1
      simp only [Matrix.mulVec, dotProduct] at hAi ⊢
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)] at hAi
      have hJpart : (∑ j' ∈ Finset.univ.filter (· ∈ J), A i.1 j' * y j') =
          ∑ i₂ : I, M i i₂ * y (e i₂).1 := by
        have hfilt : Finset.univ.filter (· ∈ J) = J := by ext a; simp
        rw [hfilt, ← Finset.sum_coe_sort J, ← Equiv.sum_comp e]
        rfl
      rw [hJpart] at hAi
      dsimp only [rhs, nonBasic]
      linarith
    have hcramer_y : M.det * y j = Matrix.cramer M rhs i₀ := by
      have h1 : Matrix.cramer M rhs = M.det • (fun i₂ : I => y (e i₂).1) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, ← hMy, Matrix.mulVec_mulVec,
          Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 := congrFun h1 i₀
      simpa [hj_eq, Pi.smul_apply, smul_eq_mul] using h2.symm
    have hcr_rhs : Matrix.cramer M rhs i₀ =
        Matrix.cramer M (fun i => b i.1) i₀ -
        ∑ k ∈ nonBasic, y k * Matrix.cramer M (fun i => A i.1 k) i₀ := by
      have hrhs_eq : rhs = (fun i => b i.1) - ∑ k ∈ nonBasic, y k • (fun i => A i.1 k) := by
        funext i
        simp only [rhs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hrhs_eq, map_sub, map_sum]
      simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have habs_prod : |M.det| * |y j| ≤ |M.det| * ((Fintype.card n + 1) * (Dmax : ℤ)) := by
      have h1 : |M.det| * |y j| = |Matrix.cramer M rhs i₀| := by
        rw [← abs_mul, hcramer_y]
      rw [h1, hcr_rhs]
      have htri : |Matrix.cramer M (fun i => b i.1) i₀ -
            ∑ k ∈ nonBasic, y k * Matrix.cramer M (fun i => A i.1 k) i₀| ≤
          |Matrix.cramer M (fun i => b i.1) i₀| +
          ∑ k ∈ nonBasic, |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀| := by
        have hsub_abs : ∀ a b : ℤ, |a - b| ≤ |a| + |b| := fun a b => by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
        refine le_trans (hsub_abs _ _) (add_le_add_right ?_ _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun k _ => by rw [abs_mul]
      have hdet1 : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hM_det_ne
      have hb_le : |Matrix.cramer M (fun i => b i.1) i₀| ≤ |M.det| * (Dmax : ℤ) := by
        have hcb := hcramer_le (fun i => b i.1) (fun i => hb i.1) i₀
        have hD0 : (0 : ℤ) ≤ Dmax := Nat.cast_nonneg _
        nlinarith
      have hsum_le : (∑ k ∈ nonBasic, |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀|) ≤
          (Fintype.card n : ℤ) * (|M.det| * (Dmax : ℤ)) := by
        have hterm : ∀ k ∈ nonBasic,
            |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀| ≤ |M.det| * (Dmax : ℤ) := by
          intro k hk
          have hyk := le_of_lt (hy_nonBasic k (Finset.mem_filter.mp hk).2)
          have hck := hcramer_le (fun i => A i.1 k) (fun i => hA i.1 k) i₀
          exact mul_le_mul hyk hck (abs_nonneg _) (abs_nonneg _)
        calc (∑ k ∈ nonBasic, |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀|)
            ≤ ∑ _k ∈ nonBasic, (|M.det| * (Dmax : ℤ)) := Finset.sum_le_sum hterm
          _ = (nonBasic.card : ℤ) * (|M.det| * (Dmax : ℤ)) := by simp
          _ ≤ (Fintype.card n : ℤ) * (|M.det| * (Dmax : ℤ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
              exact_mod_cast Finset.card_le_univ nonBasic
      linarith
    have hdet_pos : (0 : ℤ) < |M.det| := abs_pos.mpr hM_det_ne
    have hy_le : |y j| ≤ (Fintype.card n + 1) * (Dmax : ℤ) :=
      le_of_mul_le_mul_left habs_prod hdet_pos
    refine le_trans hy_le ?_
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDmax_le) (by positivity)
  · have hlt := hy_nonBasic j hj
    have h1 : |y j| ≤ (Dmax : ℤ) := le_trans (le_of_lt hlt) hΔ_le
    refine le_trans h1 ?_
    have h2 : Dmax ≤ (Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m := by
      calc Dmax ≤ (Fintype.card m)! * B ^ Fintype.card m := hDmax_le
        _ = 1 * ((Fintype.card m)! * B ^ Fintype.card m) := (one_mul _).symm
        _ ≤ (Fintype.card n + 1) * ((Fintype.card m)! * B ^ Fintype.card m) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m := by ring
    exact_mod_cast h2

end

end CslibFrontier.Foundations.LinearAlgebra.Matrix
