module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carathéodory Support Bounds for Basic Solutions of Linear Systems

Establishes explicit support-cardinality bounds for nonnegative basic solutions of linear systems
`A *ᵥ x = b` over any linearly ordered field `K`, building on
`Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero`:

* `CslibFrontier.card_support_le_of_basic`: any basic solution `y` (carrying no nonzero kernel
  vector of `A` within its support) has at most `Fintype.card m` nonzero coordinates.
* `CslibFrontier.exists_basic_nonneg_mulVec_eq_card_le`: Carathéodory basic-solution theorem —
  every nonnegative solution of `A *ᵥ x = b` can be replaced by one supported in `supp(x)` with at
  most `Fintype.card m` nonzero coordinates.
* `CslibFrontier.exists_basic_nonneg_mulVec_eq_obj_ge`: objective-preserving Carathéodory theorem —
  when every nonzero kernel vector of `A` has a positive coordinate (e.g., bounded polytopes with
  simplex normalization), any nonnegative solution `x` can be replaced by a basic solution `y`
  supported in `supp(x)` satisfying `c ⬝ᵥ x ≤ c ⬝ᵥ y` and `|supp(y)| ≤ Fintype.card m`.
-/

namespace CslibFrontier

open Matrix

/-- A basic solution `y` of `A *ᵥ y = b` (whose support carries no nonzero kernel vector of `A`)
has at most `Fintype.card m` nonzero coordinates. -/
public theorem card_support_le_of_basic {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [DecidableEq K] {A : Matrix m n K} {y : n → K}
    (hymin : ∀ w : n → K, (∀ j, y j = 0 → w j = 0) → A *ᵥ w = 0 → w = 0) :
    (Finset.univ.filter fun j : n => y j ≠ 0).card ≤ Fintype.card m := by
  classical
  let S : Finset n := Finset.univ.filter fun j : n => y j ≠ 0
  let L : (S → K) →ₗ[K] (m → K) :=
    { toFun := fun v i => ∑ j : S, A i j.1 * v j
      map_add' := fun v₁ v₂ => by
        funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let w : n → K := fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0
    have hw_supp : ∀ j, y j = 0 → w j = 0 := fun j hj => by
      have hnot : j ∉ S := by simp [S, hj]
      simp [w, hnot]
    have hAw : A *ᵥ w = 0 := by
      funext i
      have hLi : L v i = 0 := congrFun hv i
      change (A *ᵥ w) i = 0
      rw [← hLi]
      simp only [Matrix.mulVec, dotProduct, L, LinearMap.coe_mk, AddHom.coe_mk, w]
      have h1 : ∑ j : n, A i j * (if hj : j ∈ S then v ⟨j, hj⟩ else 0) =
          ∑ j ∈ S.attach, A i j.1 * v j := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_attach S (fun j => A i j * (if hj : j ∈ S then v ⟨j, hj⟩ else 0))]
          refine Finset.sum_congr rfl fun j _ => by simp [j.2]
        · intro j _ hj; simp [hj]
      simpa using h1
    have hw0 : w = 0 := hymin w hw_supp hAw
    funext j
    have hj := congrFun hw0 j.1
    simpa [w, j.2] using hj
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hfin
  exact hfin

/-- Carathéodory basic-solution theorem: any nonnegative solution of `A *ᵥ x = b` can be replaced
by one supported inside `supp(x)` with at most `Fintype.card m` nonzero entries. -/
public theorem exists_basic_nonneg_mulVec_eq_card_le {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    {A : Matrix m n K} {b : m → K} {x : n → K} (hx : 0 ≤ x) (hAx : A *ᵥ x = b) :
    ∃ y : n → K, 0 ≤ y ∧ A *ᵥ y = b ∧ (∀ j, x j = 0 → y j = 0) ∧
      (Finset.univ.filter fun j : n => y j ≠ 0).card ≤ Fintype.card m := by
  obtain ⟨y, hy, hAy, hsub, hymin⟩ := Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hx hAx
  exact ⟨y, hy, hAy, hsub, card_support_le_of_basic hymin⟩

/-- Objective-preserving basic-solution theorem: if `0 ≤ x`, `A *ᵥ x = b`, and every nonzero
kernel vector of `A` has a positive coordinate, then there exists a basic solution `y` supported in
`supp(x)` with `c ⬝ᵥ x ≤ c ⬝ᵥ y` and `|supp(y)| ≤ Fintype.card m`. -/
public theorem exists_basic_nonneg_mulVec_eq_obj_ge {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hx : 0 ≤ x) (hAx : A *ᵥ x = b)
    (hker : ∀ w : n → K, A *ᵥ w = 0 → w ≠ 0 → ∃ j, 0 < w j) :
    ∃ y : n → K, 0 ≤ y ∧ A *ᵥ y = b ∧ (∀ j, x j = 0 → y j = 0) ∧ c ⬝ᵥ x ≤ c ⬝ᵥ y ∧
      (Finset.univ.filter fun j : n => y j ≠ 0).card ≤ Fintype.card m := by
  classical
  by_cases hmin : ∀ w : n → K, (∀ j, x j = 0 → w j = 0) → A *ᵥ w = 0 → w = 0
  · exact ⟨x, hx, hAx, fun _ h => h, le_rfl, card_support_le_of_basic hmin⟩
  push Not at hmin
  obtain ⟨w₀, hw₀s, hw₀A, hw₀⟩ := hmin
  obtain ⟨w, hws, hwA, hwc, j₀, hwj₀⟩ :
      ∃ w : n → K, (∀ j, x j = 0 → w j = 0) ∧ A *ᵥ w = 0 ∧ c ⬝ᵥ w ≤ 0 ∧ ∃ j₀, 0 < w j₀ := by
    rcases le_or_gt (c ⬝ᵥ w₀) 0 with hle | hgt
    · obtain ⟨j₀, hj₀⟩ := hker w₀ hw₀A hw₀
      exact ⟨w₀, hw₀s, hw₀A, hle, j₀, hj₀⟩
    · have hnegA : A *ᵥ (-w₀) = 0 := by simp [mulVec_neg, hw₀A]
      have hneg0 : -w₀ ≠ 0 := neg_ne_zero.mpr hw₀
      obtain ⟨j₀, hj₀⟩ := hker (-w₀) hnegA hneg0
      exact ⟨-w₀, fun j hj => neg_eq_zero.2 (hw₀s j hj), hnegA, by
        rw [dotProduct_neg]; linarith, j₀, hj₀⟩
  have hs : (Finset.univ.filter fun j : n => 0 < w j).Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj₀⟩⟩
  obtain ⟨j₁, hj₁s, hj₁⟩ := Finset.exists_min_image _ (fun j => x j / w j) hs
  have hwj₁ : 0 < w j₁ := (Finset.mem_filter.mp hj₁s).2
  set t := x j₁ / w j₁
  have ht : 0 ≤ t := div_nonneg (hx j₁) hwj₁.le
  set x' := x - t • w
  have hx' : 0 ≤ x' := by
    intro j
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
    rcases le_or_gt (w j) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h).trans (hx j)
    · exact (le_div_iff₀ h).1 (hj₁ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hAx' : A *ᵥ x' = b := by simp [x', mulVec_sub, mulVec_smul, hwA, hAx]
  have hsub : ∀ j, x j = 0 → x' j = 0 := fun j hj => by simp [x', hj, hws j hj]
  have hobj : c ⬝ᵥ x ≤ c ⬝ᵥ x' := by
    rw [show c ⬝ᵥ x' = c ⬝ᵥ x - t * (c ⬝ᵥ w) by
      simp only [x', dotProduct_sub, dotProduct_smul, smul_eq_mul]]
    nlinarith
  have hx'j₁ : x' j₁ = 0 := by simp [x', t, div_mul_cancel₀ _ hwj₁.ne']
  have hxj₁ : x j₁ ≠ 0 := fun h => hwj₁.ne' (hws j₁ h)
  have hlt : (Finset.univ.filter fun j : n => x' j ≠ 0).card <
      (Finset.univ.filter fun j : n => x j ≠ 0).card :=
    Finset.card_lt_card ⟨fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact mt (hsub j) hj,
      fun h => by
        have hmem := h (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hxj₁⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem hx'j₁⟩
  obtain ⟨y, hy, hAy, hxy, hcy, hcard⟩ := exists_basic_nonneg_mulVec_eq_obj_ge hx' hAx' hker
  exact ⟨y, hy, hAy, fun j hj => hxy j (hsub j hj), hobj.trans hcy, hcard⟩
termination_by (Finset.univ.filter fun j : n => x j ≠ 0).card

end CslibFrontier
