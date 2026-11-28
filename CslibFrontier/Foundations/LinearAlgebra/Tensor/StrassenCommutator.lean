module

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen's Commutator Rank Method and Border Rank Lower Bound for Matrix Multiplication

Formalizes Strassen's commutator-rank lower bound on exact tensor rank and the resulting
`(3/2) m^2` border rank lower bound for the `m × m` matrix multiplication tensor over fields of
characteristic zero.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.leftSlice`: contraction of an order-3 coordinate
  tensor along its first mode by a covector, producing a matrix slice.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.leftSlice_mm`: left slices of the matrix
  multiplication tensor `⟨m, m, m⟩` equal `Mᵀ ⊗ I_m`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.leftSlice_mm_mul`: anti-multiplicativity of left
  slices of `⟨m, m, m⟩`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.strassen_commutator_rank_bound`: for any field
  `K`, any tensor `T : Cslib.Tensor K X Y Y` of exact rank at most `r`, and any slices
  `S₀, S₁, S₂` with `det S₀ ≠ 0`, `rank (S₁ S₀⁻¹ S₂ - S₂ S₀⁻¹ S₁) + 2 |Y| ≤ 2 r`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.borderRank_mm_ge_three_halves_sq`: over any field
  of characteristic zero and for every `m ≥ 2`, any order-`h` degeneration of `⟨m, m, m⟩` from the
  unit tensor `⟨r⟩` satisfies `3 m^2 ≤ 2 r`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Tensor

open Matrix Polynomial
open scoped BigOperators

/-- Left slice of a coordinate order-3 tensor `T : Cslib.Tensor K X Y Z` contracted with a
covector `w : X → K` in the first mode, returning a `Y × Z` matrix. -/
def leftSlice {K X Y Z : Type*} [CommSemiring K] [Fintype X]
    (T : Cslib.Tensor K X Y Z) (w : X → K) : Matrix Y Z K :=
  Matrix.of fun y z ↦ ∑ x : X, w x * T x y z

/-- For the matrix multiplication tensor `⟨m, m, m⟩`, the left slice along an `m × m` matrix `M`
is `Mᵀ ⊗ I_m` (`((j, l), (i, l')) ↦ M i j * δ_{l, l'}`). -/
theorem leftSlice_mm {K : Type*} [CommSemiring K] (m : ℕ) (M : Matrix (Fin m) (Fin m) K) :
    leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) (fun p ↦ M p.1 p.2) =
      Matrix.of fun y z : Fin m × Fin m ↦ if y.2 = z.2 then M z.1 y.1 else 0 := by
  ext ⟨j, l⟩ ⟨i, l'⟩
  simp only [leftSlice, Matrix.of_apply, Cslib.Tensor.mm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hll : l = l' <;> simp [hll]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `leftSlice (mm m m m)` is anti-multiplicative:
`leftSlice M₁ * leftSlice M₂ = leftSlice (M₂ * M₁)`. -/
theorem leftSlice_mm_mul {K : Type*} [CommSemiring K] (m : ℕ)
    (M₁ M₂ : Matrix (Fin m) (Fin m) K) :
    leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) (fun p ↦ M₁ p.1 p.2) *
      leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) (fun p ↦ M₂ p.1 p.2) =
    leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) (fun p ↦ (M₂ * M₁) p.1 p.2) := by
  rw [leftSlice_mm, leftSlice_mm, leftSlice_mm]
  ext ⟨j, l⟩ ⟨i, l'⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hll : l = l'
  · subst hll
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp [mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hll, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : l = b
    · subst h1; simp [hll]
    · simp [h1]

/-- Strassen's commutator rank bound for exact tensor rank: over any field `K`, if
`T : Cslib.Tensor K X Y Y` has exact rank at most `r` and `S₀ = leftSlice T w₀` is nonsingular,
then for any covectors `w₁, w₂ : X → K`,
`rank (S₁ * S₀⁻¹ * S₂ - S₂ * S₀⁻¹ * S₁) + 2 * |Y| ≤ 2 * r`. -/
theorem strassen_commutator_rank_bound {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]
    [DecidableEq Y] {r : ℕ} {T : Cslib.Tensor K X Y Y} (hr : Cslib.Tensor.Rank r T)
    (w₀ w₁ w₂ : X → K) (hdet : (leftSlice T w₀).det ≠ 0) :
    (leftSlice T w₁ * (leftSlice T w₀)⁻¹ * leftSlice T w₂ -
      leftSlice T w₂ * (leftSlice T w₀)⁻¹ * leftSlice T w₁).rank + 2 * Fintype.card Y ≤ 2 * r := by
  classical
  rcases hr with ⟨α, β, γ, hT⟩
  let d : (X → K) → Fin r → K := fun w k ↦ ∑ x : X, w x * α k x
  have hslice : ∀ w : X → K, leftSlice T w = βᵀ * Matrix.diagonal (d w) * γᵀ := by
    intro w
    ext y z
    simp only [leftSlice, Matrix.of_apply, ← hT, Cslib.Tensor.restrict_unit, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, d, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    · intro k' _ hk'; simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  let I : Finset (Fin r) := Finset.univ.filter fun k ↦ d w₀ k ≠ 0
  let J : Finset (Fin r) := Finset.univ.filter fun k ↦ d w₀ k = 0
  have hIJ_card : I.card + J.card = r := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun k : Fin r ↦ d w₀ k ≠ 0)
    simpa [I, J, Fintype.card_fin] using h
  let B_I : Matrix Y I K := Matrix.of fun y k ↦ β k.1 y * d w₀ k.1
  let C_I : Matrix I Y K := Matrix.of fun k z ↦ γ z k.1
  let B_J : Matrix Y J K := Matrix.of fun y k ↦ β k.1 y
  let C_J : Matrix J Y K := Matrix.of fun k z ↦ γ z k.1
  let D1_I : Matrix I I K := Matrix.diagonal fun k ↦ d w₁ k.1 / d w₀ k.1
  let D2_I : Matrix I I K := Matrix.diagonal fun k ↦ d w₂ k.1 / d w₀ k.1
  let D1_J : Matrix J J K := Matrix.diagonal fun k ↦ d w₁ k.1
  let D2_J : Matrix J J K := Matrix.diagonal fun k ↦ d w₂ k.1
  have hS0 : leftSlice T w₀ = B_I * C_I := by
    rw [hslice w₀]
    ext y z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, B_I, C_I,
      Matrix.of_apply]
    rw [Finset.sum_coe_sort I (fun k ↦ β k y * d w₀ k * γ z k)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ d w₀ k ≠ 0)]
    have hrest : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ d w₀ k ≠ 0),
        (∑ x : Fin r, β x y * if x = k then d w₀ x else 0) * γ z k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : d w₀ k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hk0]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hSw : ∀ (w : X → K), leftSlice T w =
      B_I * Matrix.diagonal (fun k : I ↦ d w k.1 / d w₀ k.1) * C_I +
      B_J * Matrix.diagonal (fun k : J ↦ d w k.1) * C_J := by
    intro w
    rw [hslice w]
    ext y z
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      B_I, C_I, B_J, C_J, Matrix.of_apply]
    have hsimp_full :
        ∑ k : Fin r, (∑ x : Fin r, β x y * if x = k then d w x else 0) * γ z k =
        ∑ k : Fin r, β k y * d w k * γ z k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
    have hsimp_I :
        ∑ k : I, (∑ x : I, β x.1 y * d w₀ x.1 * if x = k then d w x.1 / d w₀ x.1 else 0) * γ z k.1 =
        ∑ k ∈ I, β k y * d w k * γ z k := by
      rw [← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_ne : d w₀ k.1 ≠ 0 := (Finset.mem_filter.mp k.2).2
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_div_cancel₀ _ hk_ne, mul_assoc]
    have hsimp_J :
        ∑ k : J, (∑ x : J, β x.1 y * if x = k then d w x.1 else 0) * γ z k.1 =
        ∑ k ∈ J, β k y * d w k * γ z k := by
      rw [← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hsimp_full, hsimp_I, hsimp_J]
    simpa [I, J] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin r ↦ d w₀ k ≠ 0) (fun k ↦ β k y * d w k * γ z k)).symm
  let S₀ := leftSlice T w₀
  let S₁ := leftSlice T w₁
  let S₂ := leftSlice T w₂
  let P_I : Matrix I I K := C_I * S₀⁻¹ * B_I
  have hS0_inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hdet)
  have hBI_P : B_I * (P_I - 1) = 0 := by
    calc B_I * (C_I * S₀⁻¹ * B_I - 1) = (B_I * C_I) * S₀⁻¹ * B_I - B_I := by
          simp [Matrix.mul_sub, Matrix.mul_assoc]
      _ = S₀ * S₀⁻¹ * B_I - B_I := by rw [← hS0]
      _ = 0 := by rw [hS0_inv, Matrix.one_mul, sub_self]
  have hBI_surj : Function.Surjective B_I.mulVecLin := by
    intro y
    refine ⟨(C_I * S₀⁻¹).mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hS0, hS0_inv,
      Matrix.one_mulVec]
  have hrank_PI : (P_I - 1).rank + Fintype.card Y ≤ I.card := by
    have hrange_le : LinearMap.range (P_I - 1).mulVecLin ≤ LinearMap.ker B_I.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hBI_P, Matrix.zero_mulVec]
    have hnull := LinearMap.finrank_range_add_finrank_ker B_I.mulVecLin
    rw [LinearMap.range_eq_top.mpr hBI_surj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe] at hnull
    have hle : Module.finrank K (LinearMap.range (P_I - 1).mulVecLin) ≤
        Module.finrank K (LinearMap.ker B_I.mulVecLin) := Submodule.finrank_mono hrange_le
    change Module.finrank K (LinearMap.range (P_I - 1).mulVecLin) + Fintype.card Y ≤ I.card
    omega
  have hdecomp :
      S₁ * S₀⁻¹ * S₂ - S₂ * S₀⁻¹ * S₁ =
      (B_I * D1_I * (P_I - 1) * D2_I * C_I + (-(B_I * D2_I * (P_I - 1) * D1_I * C_I))) +
      (B_J * (D1_J * C_J * S₀⁻¹ * S₂ - D2_J * C_J * S₀⁻¹ * S₁) +
       (B_I * D1_I * C_I * S₀⁻¹ * B_J * D2_J - B_I * D2_I * C_I * S₀⁻¹ * B_J * D1_J) * C_J) := by
    have hDcomm : D1_I * D2_I = D2_I * D1_I := by
      simp only [D1_I, D2_I, Matrix.diagonal_mul_diagonal]
      congr 1; funext k; ring
    have h1 : S₁ = B_I * D1_I * C_I + B_J * D1_J * C_J := hSw w₁
    have h2 : S₂ = B_I * D2_I * C_I + B_J * D2_J * C_J := hSw w₂
    have hII : B_I * D1_I * (P_I - 1) * D2_I * C_I + (-(B_I * D2_I * (P_I - 1) * D1_I * C_I)) =
        B_I * D1_I * C_I * S₀⁻¹ * (B_I * D2_I * C_I) -
        B_I * D2_I * C_I * S₀⁻¹ * (B_I * D1_I * C_I) := by
      simp only [P_I, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      have hmid : B_I * (D1_I * (D2_I * C_I)) = B_I * (D2_I * (D1_I * C_I)) := by
        rw [← Matrix.mul_assoc D1_I D2_I, hDcomm, Matrix.mul_assoc]
      rw [hmid]; abel
    rw [hII]
    conv_lhs => rw [h1, h2]
    simp only [h1, h2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  rw [hdecomp]
  have hrank_neg : ∀ M : Matrix Y Y K, (-M).rank = M.rank := fun M ↦ by
    have hneg : (-M).mulVecLin = -M.mulVecLin :=
      LinearMap.ext fun v ↦ by simp only [LinearMap.neg_apply, Matrix.mulVecLin_apply,
        Matrix.neg_mulVec]
    change Module.finrank K (LinearMap.range (-M).mulVecLin) = _
    rw [hneg, LinearMap.range_neg]; rfl
  have hrank_add : ∀ A B : Matrix Y Y K, (A + B).rank ≤ A.rank + B.rank := fun A B ↦ by
    have hadd : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
      LinearMap.ext fun v ↦ by simp only [LinearMap.add_apply, Matrix.mulVecLin_apply,
        Matrix.add_mulVec]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin)
      (LinearMap.range B.mulVecLin)
    have hmono := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
    change Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank K (LinearMap.range A.mulVecLin) +
        Module.finrank K (LinearMap.range B.mulVecLin)
    rw [hadd]; omega
  have hr1 : (B_I * D1_I * (P_I - 1) * D2_I * C_I).rank ≤ (P_I - 1).rank :=
    (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hr2 : (-(B_I * D2_I * (P_I - 1) * D1_I * C_I)).rank ≤ (P_I - 1).rank := by
    rw [hrank_neg]
    exact (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hBJ_rank : B_J.rank ≤ J.card := by
    calc B_J.rank = Module.finrank K (LinearMap.range B_J.mulVecLin) := rfl
      _ ≤ Module.finrank K (J → K) := LinearMap.finrank_range_le _
      _ = J.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hCJ_rank : C_J.rank ≤ J.card := by
    calc C_J.rank = Module.finrank K (LinearMap.range C_J.mulVecLin) := rfl
      _ ≤ Module.finrank K (J → K) := Submodule.finrank_le _
      _ = J.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hr3 : (B_J * (D1_J * C_J * S₀⁻¹ * S₂ - D2_J * C_J * S₀⁻¹ * S₁)).rank ≤ J.card :=
    (Matrix.rank_mul_le_left _ _).trans hBJ_rank
  have hr4 : ((B_I * D1_I * C_I * S₀⁻¹ * B_J * D2_J -
      B_I * D2_I * C_I * S₀⁻¹ * B_J * D1_J) * C_J).rank ≤ J.card :=
    (Matrix.rank_mul_le_right _ _).trans hCJ_rank
  have hadd1 := hrank_add
    (B_I * D1_I * (P_I - 1) * D2_I * C_I + -(B_I * D2_I * (P_I - 1) * D1_I * C_I))
    (B_J * (D1_J * C_J * S₀⁻¹ * S₂ - D2_J * C_J * S₀⁻¹ * S₁) +
      (B_I * D1_I * C_I * S₀⁻¹ * B_J * D2_J - B_I * D2_I * C_I * S₀⁻¹ * B_J * D1_J) * C_J)
  have hadd2 := hrank_add
    (B_I * D1_I * (P_I - 1) * D2_I * C_I) (-(B_I * D2_I * (P_I - 1) * D1_I * C_I))
  have hadd3 := hrank_add
    (B_J * (D1_J * C_J * S₀⁻¹ * S₂ - D2_J * C_J * S₀⁻¹ * S₁))
    ((B_I * D1_I * C_I * S₀⁻¹ * B_J * D2_J - B_I * D2_I * C_I * S₀⁻¹ * B_J * D1_J) * C_J)
  omega

/-- Over any field `K` of characteristic zero and for every `m ≥ 2`, every approximate bilinear
algorithm of order `h` and rank `r` for `⟨m, m, m⟩` satisfies `3 * m^2 ≤ 2 * r`. -/
theorem borderRank_mm_ge_three_halves_sq {K : Type*} [Field K] [CharZero K] {m h r : ℕ}
    (hm : 2 ≤ m)
    (hr : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r)) :
    3 * m * m ≤ 2 * r := by
  classical
  let M₁ : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i : Fin m ↦ (i.val : K)
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by
        ext; dsimp only
        by_cases hi : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + m - 1 = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have heq : i.val = m - 1 := by omega
          rw [show i.val + 1 = m by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega),
            heq]
      right_inv := fun i ↦ by
        ext; dsimp only
        by_cases hi : i.val = 0
        · have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hi, zero_add, h1, show m - 1 + 1 = m by omega, Nat.mod_self]
        · have h1 : (i.val - 1) % m = i.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, h1,
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] }
  let M₂ : Matrix (Fin m) (Fin m) K := Equiv.Perm.permMatrix K σ
  let commM : Matrix (Fin m) (Fin m) K := M₂ * M₁ - M₁ * M₂
  have hM2_apply : ∀ i j : Fin m, M₂ i j = if j = σ i then (1 : K) else 0 := fun i j ↦ by
    simp only [M₂, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, eq_comm]
  have hcomm_det : commM.det ≠ 0 := by
    have hmat : commM = Matrix.diagonal (fun i : Fin m ↦
        ((σ i).val : K) - (i.val : K)) * M₂ := by
      ext i j
      simp only [commM, M₁, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, hM2_apply]
      by_cases hij : j = σ i
      · subst hij; simp
      · simp [hij]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) ?_
    · rw [sub_ne_zero]
      have hne : σ i ≠ i := by
        intro heq
        have hval := congrArg Fin.val heq
        change (i.val + 1) % m = i.val at hval
        by_cases hi : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hi] at hval; omega
        · rw [show i.val + 1 = m by omega, Nat.mod_self] at hval; omega
      exact fun h ↦ hne (Fin.ext (Nat.cast_injective h))
    · rw [Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rcases hr with ⟨α, β, γ, E, hEq⟩
  have hunit_map :
      (Cslib.Tensor.unit r : Cslib.Tensor K (Fin r) (Fin r) (Fin r)).map Polynomial.C =
        (Cslib.Tensor.unit r : Cslib.Tensor (Polynomial K) (Fin r) (Fin r) (Fin r)) := by
    funext i j k
    simp only [Cslib.Tensor.map_apply, Cslib.Tensor.unit_apply]
    split_ifs <;> simp
  rw [hunit_map] at hEq
  let F := RatFunc K
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  let Xinv : F := (ι Polynomial.X)⁻¹
  have hXne : ι Polynomial.X ≠ 0 := by
    simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective (Polynomial K) F).ne Polynomial.X_ne_zero
  let T_poly : Cslib.Tensor (Polynomial K) (Fin m × Fin m) (Fin m × Fin m) (Fin m × Fin m) :=
    Cslib.Tensor.restrict α β γ (Cslib.Tensor.unit r)
  let T_F : Cslib.Tensor F (Fin m × Fin m) (Fin m × Fin m) (Fin m × Fin m) :=
    fun a b c ↦ Xinv ^ h * ι (T_poly a b c)
  have hTF_eq : ∀ a b c, T_F a b c =
      ι (Polynomial.C (Cslib.Tensor.mm m m m a b c) + Polynomial.X * E a b c) := by
    intro a b c
    have hpt : T_poly a b c =
        Polynomial.X ^ h * Polynomial.C (Cslib.Tensor.mm m m m a b c) +
          Polynomial.X ^ (h + 1) * E a b c := by
      have h1 := congrFun (congrFun (congrFun hEq a) b) c
      simpa [T_poly, Cslib.Tensor.map_apply] using h1
    change Xinv ^ h * ι (T_poly a b c) = _
    rw [hpt, pow_succ, mul_assoc, ← mul_add, map_mul, map_pow, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hXne, one_pow, one_mul]
  have hTF_rank : Cslib.Tensor.Rank r T_F := by
    refine ⟨α.map ι, β.map ι, (Xinv ^ h) • (γ.map ι), ?_⟩
    funext a b c
    rw [Cslib.Tensor.restrict_unit]
    simp only [T_F, T_poly, Cslib.Tensor.restrict_unit, map_sum, map_mul, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let w₀ : Fin m × Fin m → K := fun p ↦ (1 : Matrix (Fin m) (Fin m) K) p.1 p.2
  let w₁ : Fin m × Fin m → K := fun p ↦ M₁ p.1 p.2
  let w₂ : Fin m × Fin m → K := fun p ↦ M₂ p.1 p.2
  let S_P : (Fin m × Fin m → K) → Matrix (Fin m × Fin m) (Fin m × Fin m) (Polynomial K) := fun w ↦
    Matrix.of fun y z ↦ ∑ x : Fin m × Fin m,
      Polynomial.C (w x) * (Polynomial.C (Cslib.Tensor.mm m m m x y z) + Polynomial.X * E x y z)
  have hSF : ∀ w : Fin m × Fin m → K,
      leftSlice T_F (fun p ↦ ι (Polynomial.C (w p))) = (S_P w).map ι := fun w ↦ by
    ext y z
    simp only [leftSlice, S_P, Matrix.map_apply, Matrix.of_apply, hTF_eq, map_sum, map_mul]
  have hSP_eval0 : ∀ w : Fin m × Fin m → K,
      (S_P w).map (Polynomial.evalRingHom (0 : K)) =
        leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) w := fun w ↦ by
    ext y z
    simp only [S_P, leftSlice, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero]
  have hS0_eval0 : (S_P w₀).det.eval 0 = 1 := by
    change (Polynomial.evalRingHom (0 : K)) (S_P w₀).det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hSP_eval0 w₀]
    have h1 : leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) w₀ = 1 := by
      rw [show w₀ = fun p ↦ (1 : Matrix (Fin m) (Fin m) K) p.1 p.2 from rfl, leftSlice_mm]
      ext ⟨j, l⟩ ⟨i, l'⟩
      by_cases hll : l = l' <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hll, hij,
        Prod.mk.injEq, eq_comm]
    rw [h1, Matrix.det_one]
  have hS0_det_ne : (S_P w₀).det ≠ 0 := fun h ↦ by
    rw [h, Polynomial.eval_zero] at hS0_eval0; simp at hS0_eval0
  have hS0F_det_ne : (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p)))).det ≠ 0 := by
    rw [hSF w₀, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective (Polynomial K) F).ne hS0_det_ne
  have hbound := strassen_commutator_rank_bound hTF_rank
    (fun p ↦ ι (Polynomial.C (w₀ p))) (fun p ↦ ι (Polynomial.C (w₁ p)))
    (fun p ↦ ι (Polynomial.C (w₂ p))) hS0F_det_ne
  let C_P : Matrix (Fin m × Fin m) (Fin m × Fin m) (Polynomial K) :=
    S_P w₁ * (S_P w₀).adjugate * S_P w₂ - S_P w₂ * (S_P w₀).adjugate * S_P w₁
  have hCF_eq : C_P.map ι = ι (S_P w₀).det •
      (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p))) *
        (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) -
      leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) *
        (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p)))) := by
    rw [hSF w₀, hSF w₁, hSF w₂]
    have hadj : ((S_P w₀).map ι)⁻¹ = (ι (S_P w₀).det)⁻¹ • ((S_P w₀).adjugate.map ι) := by
      rw [Matrix.inv_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate,
        RingHom.mapMatrix_apply, Ring.inverse_eq_inv']
    rw [hadj]
    have hd_ne : ι (S_P w₀).det ≠ 0 := by
      simpa only [map_zero] using
        (FaithfulSMul.algebraMap_injective (Polynomial K) F).ne hS0_det_ne
    rw [← RingHom.mapMatrix_apply]
    simp only [C_P, map_sub, map_mul, RingHom.mapMatrix_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
  have hCP_eval0 : C_P.map (Polynomial.evalRingHom (0 : K)) =
      leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) (fun p ↦ commM p.1 p.2) := by
    have hadj0 : (S_P w₀).adjugate.map (Polynomial.evalRingHom (0 : K)) =
        ((S_P w₀).map (Polynomial.evalRingHom (0 : K))).adjugate := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
    rw [← RingHom.mapMatrix_apply]
    simp only [C_P, map_sub, map_mul, RingHom.mapMatrix_apply, hadj0, hSP_eval0]
    have h1 : leftSlice (Cslib.Tensor.mm m m m : Cslib.Tensor K _ _ _) w₀ = 1 := by
      rw [show w₀ = fun p ↦ (1 : Matrix (Fin m) (Fin m) K) p.1 p.2 from rfl, leftSlice_mm]
      ext ⟨j, l⟩ ⟨i, l'⟩
      by_cases hll : l = l' <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hll, hij,
        Prod.mk.injEq, eq_comm]
    rw [h1, Matrix.adjugate_one, Matrix.mul_one, Matrix.mul_one, leftSlice_mm_mul,
      leftSlice_mm_mul]
    rw [leftSlice_mm, leftSlice_mm, leftSlice_mm]
    ext ⟨j, l⟩ ⟨i, l'⟩
    by_cases hll : l = l' <;> simp [commM, hll]
  have hCP_det_eval0 : C_P.det.eval 0 ≠ 0 := by
    change (Polynomial.evalRingHom (0 : K)) C_P.det ≠ 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hCP_eval0, leftSlice_mm]
    have hkron : (Matrix.of fun y z : Fin m × Fin m ↦ if y.2 = z.2 then commM z.1 y.1 else 0) =
        Matrix.kroneckerMap (· * ·) commMᵀ (1 : Matrix (Fin m) (Fin m) K) := by
      ext ⟨j, l⟩ ⟨i, l'⟩
      by_cases hll : l = l' <;> simp [Matrix.kroneckerMap_apply, hll]
    rw [hkron, Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_one, one_pow, mul_one,
      Fintype.card_fin]
    exact pow_ne_zero m hcomm_det
  have hCP_det_ne : C_P.det ≠ 0 := fun h ↦ hCP_det_eval0 (by rw [h, Polynomial.eval_zero])
  have hCF_det_ne : (C_P.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective (Polynomial K) F).ne hCP_det_ne
  have hfull_rank : (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p))) *
      (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
      leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) -
    leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) *
      (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
      leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p)))).rank = m * m := by
    have hdet_comm : (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p))) *
        (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) -
      leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) *
        (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p)))).det ≠ 0 := by
      intro h0
      rw [hCF_eq, Matrix.det_smul, h0, mul_zero] at hCF_det_ne
      exact hCF_det_ne rfl
    have hsurj : Function.Surjective (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p))) *
        (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) -
      leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) *
        (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p)))).mulVecLin := by
      intro v
      refine ⟨(leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p))) *
          (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
          leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) -
        leftSlice T_F (fun p ↦ ι (Polynomial.C (w₂ p))) *
          (leftSlice T_F (fun p ↦ ι (Polynomial.C (w₀ p))))⁻¹ *
          leftSlice T_F (fun p ↦ ι (Polynomial.C (w₁ p))))⁻¹.mulVec v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_comm), Matrix.one_mulVec]
    change Module.finrank F (LinearMap.range _) = m * m
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin]
  rw [hfull_rank, Fintype.card_prod, Fintype.card_fin] at hbound
  nlinarith

end CslibFrontier.Foundations.LinearAlgebra.Tensor
