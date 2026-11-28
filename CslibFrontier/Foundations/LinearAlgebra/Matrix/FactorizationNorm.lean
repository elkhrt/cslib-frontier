module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Operator Norm and Dual Factorization Norm `γ₂*`

Defines the rectangular `ℓ² → ℓ²` operator norm `opNormRect` and the dual factorization norm
`gamma2Dual` on finite real matrices, proving Hahn–Banach minimax duality against diagonally scaled
operator norms and Kronecker-product submultiplicativity for both norms.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.opNormRect`: rectangular `ℓ² → ℓ²` operator norm.
* `CslibFrontier.Foundations.LinearAlgebra.gamma2Dual`: the dual factorization norm `γ₂*(M)`.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.opNormRect_kronecker_le`: Kronecker submultiplicativity
  of `opNormRect`.
* `CslibFrontier.Foundations.LinearAlgebra.gamma2Dual_le_opNormRect_scaled`: upper bound of `γ₂*`
  by any diagonally scaled rectangular operator norm.
* `CslibFrontier.Foundations.LinearAlgebra.exists_scaled_opNormRect_le_of_gamma2Dual_lt`:
  Hahn–Banach separation duality realizing `γ₂*` arbitrarily closely via positive diagonal scalings.
* `CslibFrontier.Foundations.LinearAlgebra.gamma2Dual_kronecker_le`: Kronecker submultiplicativity
  of `γ₂*`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra

open Finset

/-! ### 1. Rectangular Operator Norm and Kronecker Submultiplicativity -/

/-- Rectangular `ℓ² → ℓ²` operator norm of a finite real matrix `M : Matrix X Y ℝ`. -/
noncomputable def opNormRect {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (a : X → ℝ) (b : Y → ℝ),
    (∑ x, a x ^ 2 ≤ 1) ∧ (∑ y, b y ^ 2 ≤ 1) ∧ r = ∑ x, ∑ y, M x y * a x * b y}

private theorem opNormRect_bddAbove {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    BddAbove {r : ℝ | ∃ (a : X → ℝ) (b : Y → ℝ),
      (∑ x, a x ^ 2 ≤ 1) ∧ (∑ y, b y ^ 2 ≤ 1) ∧ r = ∑ x, ∑ y, M x y * a x * b y} := by
  refine ⟨∑ x, ∑ y, |M x y|, ?_⟩
  rintro r ⟨a, b, ha, hb, rfl⟩
  have ha1 (x : X) : |a x| ≤ 1 := by
    have h1 : a x ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans ha
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hb1 (y : Y) : |b y| ≤ 1 := by
    have h1 : b y ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans hb
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  calc M x y * a x * b y ≤ |M x y * a x * b y| := le_abs_self _
    _ = |M x y| * |a x| * |b y| := by rw [abs_mul, abs_mul]
    _ ≤ |M x y| * 1 * 1 := by
        gcongr
        · exact ha1 x
        · exact hb1 y
    _ = |M x y| := by ring

/-- `opNormRect M` is always nonnegative. -/
theorem opNormRect_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    0 ≤ opNormRect M := by
  refine le_csSup (opNormRect_bddAbove M) ⟨0, 0, by simp, by simp, by simp⟩

/-- Bilinear Cauchy–Schwarz bound for `opNormRect`. -/
theorem sum_mul_le_opNormRect {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ)
    (a : X → ℝ) (b : Y → ℝ) :
    ∑ x, ∑ y, M x y * a x * b y ≤
      opNormRect M * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ y, b y ^ 2) := by
  set na := Real.sqrt (∑ x, a x ^ 2)
  set nb := Real.sqrt (∑ y, b y ^ 2)
  by_cases hna : na = 0
  · have ha0 : ∀ x, a x = 0 := by
      have hsq : ∑ x, a x ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hna
      intro x
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq x
        (Finset.mem_univ x))
    simp [ha0, hna]
  · by_cases hnb : nb = 0
    · have hb0 : ∀ y, b y = 0 := by
        have hsq : ∑ y, b y ^ 2 = 0 :=
          (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hnb
        intro y
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq y
          (Finset.mem_univ y))
      simp [hb0, hnb]
    · have hna_pos : 0 < na := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hna)
      have hnb_pos : 0 < nb := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnb)
      have hunit : ∑ x, ∑ y, M x y * (a x / na) * (b y / nb) ≤ opNormRect M := by
        refine le_csSup (opNormRect_bddAbove M)
          ⟨fun x => a x / na, fun y => b y / nb, ?_, ?_, rfl⟩
        · simp only [div_pow, ← Finset.sum_div]
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact div_self_le_one _
        · simp only [div_pow, ← Finset.sum_div]
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact div_self_le_one _
      have hscale : ∑ x, ∑ y, M x y * a x * b y =
          (∑ x, ∑ y, M x y * (a x / na) * (b y / nb)) * na * nb := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by field_simp
      rw [hscale]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hunit hna_pos.le) hnb_pos.le

/-- `ℓ²`-norm bound for matrix-vector multiplication by `M`. -/
theorem sum_mulVec_sq_le_opNormRect_sq {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ)
    (b : Y → ℝ) :
    ∑ x, (∑ y, M x y * b y) ^ 2 ≤ opNormRect M ^ 2 * ∑ y, b y ^ 2 := by
  let a : X → ℝ := fun x => ∑ y, M x y * b y
  have h1 : ∑ x, a x ^ 2 = ∑ x, ∑ y, M x y * a x * b y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc a x ^ 2 = a x * (∑ y, M x y * b y) := by simp only [a, sq]
      _ = ∑ y, a x * (M x y * b y) := Finset.mul_sum _ _ _
      _ = ∑ y, M x y * a x * b y := Finset.sum_congr rfl fun y _ => by ring
  have hle := sum_mul_le_opNormRect M a b
  rw [← h1] at hle
  by_cases ha : Real.sqrt (∑ x, a x ^ 2) = 0
  · have h0 : ∑ x, a x ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp ha
    rw [h0]; positivity
  · have ha_pos : 0 < Real.sqrt (∑ x, a x ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha)
    have hsqrt : Real.sqrt (∑ x, a x ^ 2) ≤ opNormRect M * Real.sqrt (∑ y, b y ^ 2) := by
      have hmul : Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ x, a x ^ 2) ≤
          (opNormRect M * Real.sqrt (∑ y, b y ^ 2)) * Real.sqrt (∑ x, a x ^ 2) := by
        rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith
      exact le_of_mul_le_mul_right hmul ha_pos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

/-- Rectangular operator norm is submultiplicative under Kronecker products. -/
theorem opNormRect_kronecker_le {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype X₂] [Fintype Y₂] (A : Matrix X₁ Y₁ ℝ) (B : Matrix X₂ Y₂ ℝ) :
    opNormRect (Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) => A x.1 y.1 * B x.2 y.2) ≤
      opNormRect A * opNormRect B := by
  refine csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ ?_
  rintro r ⟨u, v, hu, hv, rfl⟩
  simp only [Matrix.of_apply]
  let z : Y₁ × X₂ → ℝ := fun p => ∑ y₂ : Y₂, B p.2 y₂ * v (p.1, y₂)
  have hz_norm : ∑ p : Y₁ × X₂, z p ^ 2 ≤ opNormRect B ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ y₁ : Y₁, ∑ x₂ : X₂, z (y₁, x₂) ^ 2
        ≤ ∑ y₁ : Y₁, opNormRect B ^ 2 * ∑ y₂ : Y₂, v (y₁, y₂) ^ 2 :=
          Finset.sum_le_sum fun y₁ _ => sum_mulVec_sq_le_opNormRect_sq B (fun y₂ => v (y₁, y₂))
      _ = opNormRect B ^ 2 * ∑ y₁ : Y₁, ∑ y₂ : Y₂, v (y₁, y₂) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ opNormRect B ^ 2 * 1 := by
          gcongr
          rwa [Fintype.sum_prod_type] at hv
      _ = opNormRect B ^ 2 := mul_one _
  have hrewrite :
      ∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (A x.1 y.1 * B x.2 y.2) * u x * v y =
        ∑ x₂ : X₂, ∑ x₁ : X₁, ∑ y₁ : Y₁, A x₁ y₁ * u (x₁, x₂) * z (y₁, x₂) := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ =>
      Finset.sum_congr rfl fun y₁ _ => ?_
    simp only [z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  rw [hrewrite]
  calc ∑ x₂ : X₂, ∑ x₁ : X₁, ∑ y₁ : Y₁, A x₁ y₁ * u (x₁, x₂) * z (y₁, x₂)
      ≤ ∑ x₂ : X₂, opNormRect A * Real.sqrt (∑ x₁ : X₁, u (x₁, x₂) ^ 2) *
          Real.sqrt (∑ y₁ : Y₁, z (y₁, x₂) ^ 2) :=
        Finset.sum_le_sum fun x₂ _ =>
          sum_mul_le_opNormRect A (fun x₁ => u (x₁, x₂)) (fun y₁ => z (y₁, x₂))
    _ = opNormRect A * ∑ x₂ : X₂, Real.sqrt (∑ x₁ : X₁, u (x₁, x₂) ^ 2) *
          Real.sqrt (∑ y₁ : Y₁, z (y₁, x₂) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by ring
    _ ≤ opNormRect A * (Real.sqrt (∑ x₂ : X₂, Real.sqrt (∑ x₁ : X₁, u (x₁, x₂) ^ 2) ^ 2) *
          Real.sqrt (∑ x₂ : X₂, Real.sqrt (∑ y₁ : Y₁, z (y₁, x₂) ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (opNormRect_nonneg A)
    _ ≤ opNormRect A * (1 * opNormRect B) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) zero_le_one) (opNormRect_nonneg A)
        · calc Real.sqrt (∑ x₂ : X₂, Real.sqrt (∑ x₁ : X₁, u (x₁, x₂) ^ 2) ^ 2)
              = Real.sqrt (∑ x₂ : X₂, ∑ x₁ : X₁, u (x₁, x₂) ^ 2) := by
                  congr 1; refine Finset.sum_congr rfl fun x₂ _ =>
                    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ ≤ Real.sqrt 1 := by
                  apply Real.sqrt_le_sqrt
                  rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p => u p ^ 2)]
                  exact hu
            _ = 1 := Real.sqrt_one
        · calc Real.sqrt (∑ x₂ : X₂, Real.sqrt (∑ y₁ : Y₁, z (y₁, x₂) ^ 2) ^ 2)
              = Real.sqrt (∑ x₂ : X₂, ∑ y₁ : Y₁, z (y₁, x₂) ^ 2) := by
                  congr 1; refine Finset.sum_congr rfl fun x₂ _ =>
                    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ ≤ Real.sqrt (opNormRect B ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p => z p ^ 2)]
                  exact hz_norm
            _ = opNormRect B := Real.sqrt_sq (opNormRect_nonneg B)
    _ = opNormRect A * opNormRect B := by ring

/-! ### 2. The Dual Factorization Norm `γ₂*` and Hahn–Banach Duality -/

/-- The dual factorization norm `γ₂*(M) = sup { ∑ M_{xy} ⟨u_x, v_y⟩ : ‖u_x‖, ‖v_y‖ ≤ 1 }`. -/
noncomputable def gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (d : ℕ) (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d)),
    (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧ r = ∑ x, ∑ y, M x y * inner ℝ (u x) (v y)}

private theorem gamma2Dual_bddAbove {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    BddAbove {r : ℝ | ∃ (d : ℕ) (u : X → EuclideanSpace ℝ (Fin d))
      (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧ r = ∑ x, ∑ y, M x y * inner ℝ (u x) (v y)} := by
  refine ⟨∑ x, ∑ y, |M x y|, ?_⟩
  rintro r ⟨d, u, v, hu, hv, rfl⟩
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  calc M x y * inner ℝ (u x) (v y) ≤ |M x y * inner ℝ (u x) (v y)| := le_abs_self _
    _ = |M x y| * |inner ℝ (u x) (v y)| := abs_mul _ _
    _ ≤ |M x y| * (‖u x‖ * ‖v y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |M x y| * (1 * 1) := by
        gcongr
        · exact hu x
        · exact hv y
    _ = |M x y| := by ring

/-- `gamma2Dual M` is always nonnegative. -/
theorem gamma2Dual_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    0 ≤ gamma2Dual M := by
  refine le_csSup (gamma2Dual_bddAbove M) ⟨0, 0, 0, fun _ => by simp, fun _ => by simp, by simp⟩

/-- Every unit-ball Hilbert inner-product bilinear form is bounded in magnitude by
`gamma2Dual M`. -/
theorem abs_sum_inner_le_gamma2Dual {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (M : Matrix X Y ℝ) (u : X → EuclideanSpace ℝ ι) (v : Y → EuclideanSpace ℝ ι)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    |∑ x, ∑ y, M x y * inner ℝ (u x) (v y)| ≤ gamma2Dual M := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let iso : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rw [abs_le]
  constructor
  · have hneg : -(∑ x, ∑ y, M x y * inner ℝ (u x) (v y)) =
        ∑ x, ∑ y, M x y * inner ℝ (iso (u x)) (-iso (v y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [inner_neg_right, iso.inner_map_map]; ring
    have hle : -(∑ x, ∑ y, M x y * inner ℝ (u x) (v y)) ≤ gamma2Dual M := by
      rw [hneg]
      exact le_csSup (gamma2Dual_bddAbove M)
        ⟨Fintype.card ι, fun x => iso (u x), fun y => -iso (v y),
          fun x => by simpa using hu x, fun y => by simpa using hv y, rfl⟩
    linarith
  · refine le_csSup (gamma2Dual_bddAbove M)
      ⟨Fintype.card ι, fun x => iso (u x), fun y => iso (v y),
        fun x => by simpa using hu x, fun y => by simpa using hv y, ?_⟩
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [iso.inner_map_map]

/-- Upper bound: for any strictly positive probability distributions `p, q`,
`γ₂*(M) ≤ opNormRect (D_p^{-1/2} M D_q^{-1/2})`. -/
theorem gamma2Dual_le_opNormRect_scaled {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1) :
    gamma2Dual M ≤
      opNormRect (Matrix.of fun x y => M x y / (Real.sqrt (p x) * Real.sqrt (q y))) := by
  let M' := Matrix.of fun x y => M x y / (Real.sqrt (p x) * Real.sqrt (q y))
  refine csSup_le ⟨0, 0, 0, 0, fun _ => by simp, fun _ => by simp, by simp⟩ ?_
  rintro r ⟨d, u, v, hu, hv, rfl⟩
  have hrewrite :
      ∑ x, ∑ y, M x y * inner ℝ (u x) (v y) =
        ∑ k : Fin d, ∑ x, ∑ y, M' x y *
          (Real.sqrt (p x) * (u x).ofLp k) * (Real.sqrt (q y) * (v y).ofLp k) := by
    trans ∑ x, ∑ y, ∑ k : Fin d, M' x y *
        (Real.sqrt (p x) * (u x).ofLp k) * (Real.sqrt (q y) * (v y).ofLp k)
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [M', Matrix.of_apply, star_trivial]
      have hpx : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.mpr (hp x)).ne'
      have hqy : Real.sqrt (q y) ≠ 0 := (Real.sqrt_pos.mpr (hq y)).ne'
      field_simp
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hrewrite]
  calc ∑ k : Fin d, ∑ x, ∑ y, M' x y *
          (Real.sqrt (p x) * (u x).ofLp k) * (Real.sqrt (q y) * (v y).ofLp k)
      ≤ ∑ k : Fin d, opNormRect M' *
          Real.sqrt (∑ x, (Real.sqrt (p x) * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y, (Real.sqrt (q y) * (v y).ofLp k) ^ 2) :=
        Finset.sum_le_sum fun k _ => sum_mul_le_opNormRect M' _ _
    _ = opNormRect M' * ∑ k : Fin d,
          Real.sqrt (∑ x, (Real.sqrt (p x) * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y, (Real.sqrt (q y) * (v y).ofLp k) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ opNormRect M' *
          (Real.sqrt (∑ k : Fin d, Real.sqrt (∑ x, (Real.sqrt (p x) * (u x).ofLp k) ^ 2) ^ 2) *
           Real.sqrt (∑ k : Fin d, Real.sqrt (∑ y, (Real.sqrt (q y) * (v y).ofLp k) ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (opNormRect_nonneg M')
    _ ≤ opNormRect M' * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) zero_le_one) (opNormRect_nonneg M')
        · calc Real.sqrt (∑ k : Fin d, Real.sqrt (∑ x, (Real.sqrt (p x) * (u x).ofLp k) ^ 2) ^ 2)
              = Real.sqrt (∑ x, p x * ‖u x‖ ^ 2) := by
                  congr 1
                  simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
                    Real.sq_sqrt (hp _).le]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x _ => by
                    rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
            _ ≤ Real.sqrt (∑ x, p x * 1) := by
                  apply Real.sqrt_le_sqrt
                  refine Finset.sum_le_sum fun x _ =>
                    mul_le_mul_of_nonneg_left (by nlinarith [hu x, norm_nonneg (u x)]) (hp x).le
            _ = 1 := by simp [hp1]
        · calc Real.sqrt (∑ k : Fin d, Real.sqrt (∑ y, (Real.sqrt (q y) * (v y).ofLp k) ^ 2) ^ 2)
              = Real.sqrt (∑ y, q y * ‖v y‖ ^ 2) := by
                  congr 1
                  simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
                    Real.sq_sqrt (hq _).le]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => by
                    rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
            _ ≤ Real.sqrt (∑ y, q y * 1) := by
                  apply Real.sqrt_le_sqrt
                  refine Finset.sum_le_sum fun y _ =>
                    mul_le_mul_of_nonneg_left (by nlinarith [hv y, norm_nonneg (v y)]) (hq y).le
            _ = 1 := by simp [hq1]
    _ = opNormRect M' := by ring

/-- Hahn–Banach duality for `γ₂*`: for any `t > γ₂*(M)` on nonempty finite sets `X, Y`, there
exist strictly positive probability distributions `p` on `X` and `q` on `Y` such that
`opNormRect (D_p^{-1/2} M D_q^{-1/2}) ≤ t`. -/
theorem exists_scaled_opNormRect_le_of_gamma2Dual_lt {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (M : Matrix X Y ℝ) {t : ℝ} (ht : gamma2Dual M < t) :
    ∃ (p : X → ℝ) (q : Y → ℝ), (∀ x, 0 < p x) ∧ (∀ y, 0 < q y) ∧
      (∑ x, p x = 1) ∧ (∑ y, q y = 1) ∧
      opNormRect (Matrix.of fun x y => M x y / (Real.sqrt (p x) * Real.sqrt (q y))) ≤ t := by
  classical
  have ht_pos : 0 < t := lt_of_le_of_lt (gamma2Dual_nonneg M) ht
  have hcardX_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X))
  have hcardY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Y))
  by_cases hM : M = 0
  · refine ⟨fun _ => (Fintype.card X : ℝ)⁻¹, fun _ => (Fintype.card Y : ℝ)⁻¹,
      fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos),
      fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos),
      by simp,
      by simp, ?_⟩
    have hzero : (Matrix.of fun x y => M x y /
        (Real.sqrt (Fintype.card X : ℝ)⁻¹ * Real.sqrt (Fintype.card Y : ℝ)⁻¹)) = 0 := by
      ext x y; simp [hM]
    rw [hzero]
    refine csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ ?_
    rintro r ⟨a, b, -, -, rfl⟩; simp [ht_pos.le]
  set t₀ := (gamma2Dual M + t) / 2 with ht₀_def
  have ht₀_gt : gamma2Dual M < t₀ := by rw [ht₀_def]; linarith
  have ht₀_lt : t₀ < t := by rw [ht₀_def]; linarith
  have ht₀_pos : 0 < t₀ := lt_of_le_of_lt (gamma2Dual_nonneg M) ht₀_gt
  let U : Set ((X → ℝ) × (Y → ℝ)) := {z | (∀ x, z.1 x < t₀⁻¹) ∧ (∀ y, z.2 y < t₀⁻¹)}
  let K : Set ((X → ℝ) × (Y → ℝ)) :=
    {z | ∃ (d : ℕ) (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ ^ 2 ≤ z.1 x) ∧ (∀ y, ‖v y‖ ^ 2 ≤ z.2 y) ∧
        1 ≤ ∑ x, ∑ y, M x y * inner ℝ (u x) (v y)}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {a : X → ℝ | ∀ x, a x < t₀⁻¹} := by
      have heq : {a : X → ℝ | ∀ x, a x < t₀⁻¹} = ⋂ x : X, {a : X → ℝ | a x < t₀⁻¹} := by
        ext a; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun x => isOpen_lt (continuous_apply x) continuous_const
    have h2 : IsOpen {b : Y → ℝ | ∀ y, b y < t₀⁻¹} := by
      have heq : {b : Y → ℝ | ∀ y, b y < t₀⁻¹} = ⋂ y : Y, {b : Y → ℝ | b y < t₀⁻¹} := by
        ext b; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun y => isOpen_lt (continuous_apply y) continuous_const
    exact h1.prod h2
  have hU_conv : Convex ℝ U := by
    rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ s₁ s₂ hs₁ hs₂ hsum
    dsimp only at ha₁ hb₁ ha₂ hb₂
    refine ⟨fun x => ?_, fun y => ?_⟩
    · change s₁ * a₁ x + s₂ * a₂ x < t₀⁻¹
      rcases eq_or_lt_of_le hs₁ with rfl | hs1pos
      · have hs2 : s₂ = 1 := by linarith
        rw [hs2]; linarith [ha₂ x]
      · have h1 := mul_lt_mul_of_pos_left (ha₁ x) hs1pos
        have h2 := mul_le_mul_of_nonneg_left (ha₂ x).le hs₂
        have h3 : s₁ * t₀⁻¹ + s₂ * t₀⁻¹ = t₀⁻¹ := by rw [← add_mul, hsum, one_mul]
        linarith
    · change s₁ * b₁ y + s₂ * b₂ y < t₀⁻¹
      rcases eq_or_lt_of_le hs₁ with rfl | hs1pos
      · have hs2 : s₂ = 1 := by linarith
        rw [hs2]; linarith [hb₂ y]
      · have h1 := mul_lt_mul_of_pos_left (hb₁ y) hs1pos
        have h2 := mul_le_mul_of_nonneg_left (hb₂ y).le hs₂
        have h3 : s₁ * t₀⁻¹ + s₂ * t₀⁻¹ = t₀⁻¹ := by rw [← add_mul, hsum, one_mul]
        linarith
  have hK_conv : Convex ℝ K := by
    rintro ⟨a₁, b₁⟩ ⟨d₁, u₁, v₁, hu₁, hv₁, hM₁⟩ ⟨a₂, b₂⟩ ⟨d₂, u₂, v₂, hu₂, hv₂, hM₂⟩
      s₁ s₂ hs₁ hs₂ hsum
    dsimp only at hu₁ hv₁ hu₂ hv₂
    let e : Fin d₁ ⊕ Fin d₂ ≃ Fin (d₁ + d₂) := finSumFinEquiv
    let u : X → EuclideanSpace ℝ (Fin (d₁ + d₂)) := fun x =>
      WithLp.toLp 2 fun k => match e.symm k with
        | .inl i => Real.sqrt s₁ * (u₁ x).ofLp i
        | .inr j => Real.sqrt s₂ * (u₂ x).ofLp j
    let v : Y → EuclideanSpace ℝ (Fin (d₁ + d₂)) := fun y =>
      WithLp.toLp 2 fun k => match e.symm k with
        | .inl i => Real.sqrt s₁ * (v₁ y).ofLp i
        | .inr j => Real.sqrt s₂ * (v₂ y).ofLp j
    refine ⟨d₁ + d₂, u, v, fun x => ?_, fun y => ?_, ?_⟩
    · rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp e]
      simp only [u, Equiv.symm_apply_apply, Fintype.sum_sum_type, mul_pow,
        Real.sq_sqrt hs₁, Real.sq_sqrt hs₂, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      change s₁ * ‖u₁ x‖ ^ 2 + s₂ * ‖u₂ x‖ ^ 2 ≤ s₁ * a₁ x + s₂ * a₂ x
      nlinarith [hu₁ x, hu₂ x]
    · rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp e]
      simp only [v, Equiv.symm_apply_apply, Fintype.sum_sum_type, mul_pow,
        Real.sq_sqrt hs₁, Real.sq_sqrt hs₂, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      change s₁ * ‖v₁ y‖ ^ 2 + s₂ * ‖v₂ y‖ ^ 2 ≤ s₁ * b₁ y + s₂ * b₂ y
      nlinarith [hv₁ y, hv₂ y]
    · have hin (x : X) (y : Y) :
          inner ℝ (u x) (v y) = s₁ * inner ℝ (u₁ x) (v₁ y) + s₂ * inner ℝ (u₂ x) (v₂ y) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial, ← Equiv.sum_comp e, u, v, Equiv.symm_apply_apply,
          Fintype.sum_sum_type]
        have h1 : ∑ i : Fin d₁, (Real.sqrt s₁ * (v₁ y).ofLp i) * (Real.sqrt s₁ * (u₁ x).ofLp i) =
            s₁ * inner ℝ (u₁ x) (v₁ y) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [star_trivial]
          calc (Real.sqrt s₁ * (v₁ y).ofLp i) * (Real.sqrt s₁ * (u₁ x).ofLp i)
              = (Real.sqrt s₁ * Real.sqrt s₁) * ((v₁ y).ofLp i * (u₁ x).ofLp i) := by ring
            _ = s₁ * ((v₁ y).ofLp i * (u₁ x).ofLp i) := by rw [Real.mul_self_sqrt hs₁]
        have h2 : ∑ j : Fin d₂, (Real.sqrt s₂ * (v₂ y).ofLp j) * (Real.sqrt s₂ * (u₂ x).ofLp j) =
            s₂ * inner ℝ (u₂ x) (v₂ y) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [star_trivial]
          calc (Real.sqrt s₂ * (v₂ y).ofLp j) * (Real.sqrt s₂ * (u₂ x).ofLp j)
              = (Real.sqrt s₂ * Real.sqrt s₂) * ((v₂ y).ofLp j * (u₂ x).ofLp j) := by ring
            _ = s₂ * ((v₂ y).ofLp j * (u₂ x).ofLp j) := by rw [Real.mul_self_sqrt hs₂]
        rw [h1, h2]
      simp_rw [hin, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (M _ _) s₁,
        mul_comm (M _ _) s₂, mul_assoc, ← Finset.mul_sum]
      nlinarith
  have hdisj : Disjoint U K := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨d, u, v, hu, hv, hM1⟩
    dsimp only at ha hb hu hv
    let u' : X → EuclideanSpace ℝ (Fin d) := fun x => Real.sqrt t₀ • u x
    let v' : Y → EuclideanSpace ℝ (Fin d) := fun y => Real.sqrt t₀ • v y
    have hu' (x : X) : ‖u' x‖ ≤ 1 := by
      have hsq : ‖u' x‖ ^ 2 ≤ 1 := by
        simp only [u', norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr ht₀_pos),
          mul_pow, Real.sq_sqrt ht₀_pos.le]
        have hle : ‖u x‖ ^ 2 ≤ t₀⁻¹ := (hu x).trans (ha x).le
        exact (mul_le_mul_of_nonneg_left hle ht₀_pos.le).trans_eq (mul_inv_cancel₀ ht₀_pos.ne')
      nlinarith [norm_nonneg (u' x)]
    have hv' (y : Y) : ‖v' y‖ ≤ 1 := by
      have hsq : ‖v' y‖ ^ 2 ≤ 1 := by
        simp only [v', norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr ht₀_pos),
          mul_pow, Real.sq_sqrt ht₀_pos.le]
        have hle : ‖v y‖ ^ 2 ≤ t₀⁻¹ := (hv y).trans (hb y).le
        exact (mul_le_mul_of_nonneg_left hle ht₀_pos.le).trans_eq (mul_inv_cancel₀ ht₀_pos.ne')
      nlinarith [norm_nonneg (v' y)]
    have hle_g2 : ∑ x, ∑ y, M x y * inner ℝ (u' x) (v' y) ≤ gamma2Dual M :=
      le_csSup (gamma2Dual_bddAbove M) ⟨d, u', v', hu', hv', rfl⟩
    have hval : ∑ x, ∑ y, M x y * inner ℝ (u' x) (v' y) =
        t₀ * ∑ x, ∑ y, M x y * inner ℝ (u x) (v y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [u', v', inner_smul_left, inner_smul_right, conj_trivial]
      calc M x y * (Real.sqrt t₀ * (Real.sqrt t₀ * inner ℝ (u x) (v y)))
          = (Real.sqrt t₀ * Real.sqrt t₀) * (M x y * inner ℝ (u x) (v y)) := by ring
        _ = t₀ * (M x y * inner ℝ (u x) (v y)) := by rw [Real.mul_self_sqrt ht₀_pos.le]
    rw [hval] at hle_g2
    nlinarith
  obtain ⟨f, c, hfU, hfK⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
  let p₀ : X → ℝ := fun x => f (Pi.single x 1, 0)
  let q₀ : Y → ℝ := fun y => f (0, Pi.single y 1)
  have hf_eq (a : X → ℝ) (b : Y → ℝ) : f (a, b) = ∑ x, p₀ x * a x + ∑ y, q₀ y * b y := by
    have hdecomp : (a, b) = (∑ x : X, a x • (Pi.single x 1, (0 : Y → ℝ))) +
        (∑ y : Y, b y • ((0 : X → ℝ), Pi.single y 1)) := by
      refine Prod.ext ?_ ?_
      · funext x
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · funext y
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hc_pos : 0 < c := by
    have h0U : ((0 : X → ℝ), (0 : Y → ℝ)) ∈ U :=
      ⟨fun _ => inv_pos.mpr ht₀_pos, fun _ => inv_pos.mpr ht₀_pos⟩
    have hlt := hfU _ h0U
    have h0 : f ((0 : X → ℝ), (0 : Y → ℝ)) = 0 := f.map_zero
    linarith
  have hp₀_nonneg (x : X) : 0 ≤ p₀ x := by
    by_contra hneg
    push Not at hneg
    let n : ℝ := (c + 1) / (-p₀ x)
    have hn_pos : 0 < n := div_pos (by linarith) (by linarith)
    let v_x : X → ℝ := Pi.single x (-n)
    have hmem : (v_x, (0 : Y → ℝ)) ∈ U := by
      refine ⟨fun x' => ?_, fun _ => inv_pos.mpr ht₀_pos⟩
      by_cases hx : x' = x
      · subst hx; simp only [v_x, Pi.single_eq_same]; linarith [inv_pos.mpr ht₀_pos]
      · simp only [v_x, Pi.single_eq_of_ne hx]; exact inv_pos.mpr ht₀_pos
    have hlt := hfU _ hmem
    rw [hf_eq] at hlt
    have hsum : ∑ x' : X, p₀ x' * v_x x' = p₀ x * (-n) := by
      rw [Finset.sum_eq_single x]
      · simp [v_x]
      · intro x' _ hne; simp [v_x, hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hval : p₀ x * (-n) = c + 1 := by
      simp only [n]; field_simp [hneg.ne]
    simp [hsum, hval] at hlt
    linarith
  have hq₀_nonneg (y : Y) : 0 ≤ q₀ y := by
    by_contra hneg
    push Not at hneg
    let n : ℝ := (c + 1) / (-q₀ y)
    have hn_pos : 0 < n := div_pos (by linarith) (by linarith)
    let w_y : Y → ℝ := Pi.single y (-n)
    have hmem : ((0 : X → ℝ), w_y) ∈ U := by
      refine ⟨fun _ => inv_pos.mpr ht₀_pos, fun y' => ?_⟩
      by_cases hy : y' = y
      · subst hy; simp only [w_y, Pi.single_eq_same]; linarith [inv_pos.mpr ht₀_pos]
      · simp only [w_y, Pi.single_eq_of_ne hy]; exact inv_pos.mpr ht₀_pos
    have hlt := hfU _ hmem
    rw [hf_eq] at hlt
    have hsum : ∑ y' : Y, q₀ y' * w_y y' = q₀ y * (-n) := by
      rw [Finset.sum_eq_single y]
      · simp [w_y]
      · intro y' _ hne; simp [w_y, hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hval : q₀ y * (-n) = c + 1 := by
      simp only [n]; field_simp [hneg.ne]
    simp [hsum, hval] at hlt
    linarith
  have hsum_le : ∑ x, p₀ x + ∑ y, q₀ y ≤ c * t₀ := by
    by_contra hgt
    push Not at hgt
    let S := ∑ x, p₀ x + ∑ y, q₀ y
    have hS_pos : 0 < S := lt_of_le_of_lt (by positivity) hgt
    have hgt' : c < S * t₀⁻¹ := (lt_mul_inv_iff₀ ht₀_pos).mpr hgt
    let δ : ℝ := (S * t₀⁻¹ - c) / (2 * S)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    have hmem : ((fun _ => t₀⁻¹ - δ), (fun _ => t₀⁻¹ - δ)) ∈ U :=
      ⟨fun _ => by linarith, fun _ => by linarith⟩
    have hlt := hfU _ hmem
    rw [hf_eq] at hlt
    have hval : ∑ x, p₀ x * (t₀⁻¹ - δ) + ∑ y, q₀ y * (t₀⁻¹ - δ) = S * t₀⁻¹ - S * δ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]; simp only [S]; ring
    rw [hval] at hlt
    have hSδ : S * δ = (S * t₀⁻¹ - c) / 2 := by
      simp only [δ]; field_simp [hS_pos.ne']
    linarith
  have hbilin (α : X → ℝ) (β : Y → ℝ) :
      c * (∑ x, ∑ y, M x y * α x * β y) ≤
        2 * Real.sqrt (∑ x, p₀ x * α x ^ 2) * Real.sqrt (∑ y, q₀ y * β y ^ 2) := by
    set R := ∑ x, ∑ y, M x y * α x * β y
    by_cases hR : R ≤ 0
    · have : c * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hR
      exact this.trans (by positivity)
    · push Not at hR
      set A := ∑ x, p₀ x * α x ^ 2
      set B := ∑ y, q₀ y * β y ^ 2
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg (hp₀_nonneg x) (sq_nonneg _)
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hq₀_nonneg y) (sq_nonneg _)
      have hray (s : ℝ) (hs : 0 < s) : c * R ≤ s * A + s⁻¹ * B := by
        let u : X → EuclideanSpace ℝ (Fin 1) := fun x =>
          WithLp.toLp 2 fun _ => Real.sqrt (s / R) * α x
        let v : Y → EuclideanSpace ℝ (Fin 1) := fun y =>
          WithLp.toLp 2 fun _ => Real.sqrt ((s * R)⁻¹) * β y
        have hmemK : ((fun x => s / R * α x ^ 2), (fun y => (s * R)⁻¹ * β y ^ 2)) ∈ K := by
          refine ⟨1, u, v, fun x => ?_, fun y => ?_, ?_⟩
          · rw [EuclideanSpace.real_norm_sq_eq]
            simp only [u, Fin.sum_univ_one, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ s / R),
              le_refl]
          · rw [EuclideanSpace.real_norm_sq_eq]
            simp only [v, Fin.sum_univ_one, mul_pow,
              Real.sq_sqrt (by positivity : 0 ≤ (s * R)⁻¹), le_refl]
          · have hprod : Real.sqrt (s / R) * Real.sqrt ((s * R)⁻¹) = R⁻¹ := by
              rw [← Real.sqrt_mul (by positivity)]
              have heq : s / R * (s * R)⁻¹ = (R⁻¹) ^ 2 := by field_simp [hs.ne', hR.ne']
              rw [heq, Real.sqrt_sq (inv_pos.mpr hR).le]
            have hsum : ∑ x, ∑ y, M x y * inner ℝ (u x) (v y) = 1 := by
              trans R⁻¹ * R
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
                simp only [Fin.sum_univ_one, star_trivial, u, v]
                calc M x y * (Real.sqrt ((s * R)⁻¹) * β y * (Real.sqrt (s / R) * α x))
                    = (Real.sqrt (s / R) * Real.sqrt ((s * R)⁻¹)) * (M x y * α x * β y) := by ring
                  _ = R⁻¹ * (M x y * α x * β y) := by rw [hprod]
              · exact inv_mul_cancel₀ hR.ne'
            linarith
        have hfc := hfK _ hmemK
        rw [hf_eq] at hfc
        have h1 : ∑ x, p₀ x * (s / R * α x ^ 2) = s / R * A := by
          change ∑ x, p₀ x * (s / R * α x ^ 2) = s / R * ∑ x, p₀ x * α x ^ 2
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : ∑ y, q₀ y * ((s * R)⁻¹ * β y ^ 2) = (s * R)⁻¹ * B := by
          change ∑ y, q₀ y * ((s * R)⁻¹ * β y ^ 2) = (s * R)⁻¹ * ∑ y, q₀ y * β y ^ 2
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, h2] at hfc
        have hmul := mul_le_mul_of_nonneg_right hfc hR.le
        have hlhs : (s / R * A + (s * R)⁻¹ * B) * R = s * A + s⁻¹ * B := by
          field_simp [hs.ne', hR.ne']
        linarith
      by_cases hA : A = 0
      · exfalso
        have hsmall := hray ((B + 1) / (c * R / 2)) (div_pos (by linarith) (by positivity))
        rw [hA, mul_zero, zero_add] at hsmall
        have hinv : ((B + 1) / (c * R / 2))⁻¹ * B = (c * R / 2) * (B / (B + 1)) := by
          field_simp [hc_pos.ne', hR.ne']
        rw [hinv] at hsmall
        have hlt1 : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith [mul_pos hc_pos hR]
      · by_cases hB : B = 0
        · exfalso
          have hsmall := hray ((c * R / 2) / (A + 1)) (div_pos (by positivity) (by linarith))
          rw [hB, mul_zero, add_zero] at hsmall
          have hlt1 : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have heq : (c * R / 2) / (A + 1) * A = (c * R / 2) * (A / (A + 1)) := by ring
          rw [heq] at hsmall
          nlinarith [mul_pos hc_pos hR]
        · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
          have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
          have hopt := hray (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hB_pos hA_pos))
          have hr1 : Real.sqrt (B / A) * A = Real.sqrt A * Real.sqrt B := by
            calc Real.sqrt (B / A) * A
                = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
                    rw [Real.sqrt_div hB0, Real.mul_self_sqrt hA0]
              _ = Real.sqrt A * Real.sqrt B := by
                    field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
          have hr2 : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt A * Real.sqrt B := by
            calc (Real.sqrt (B / A))⁻¹ * B
                = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
                    rw [Real.sqrt_div hB0, inv_div, Real.mul_self_sqrt hB0]
              _ = Real.sqrt A * Real.sqrt B := by
                    field_simp [(Real.sqrt_pos.mpr hB_pos).ne']
          linarith
  have ⟨x₀, y₀, hMxy⟩ : ∃ x₀ y₀, M x₀ y₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext hall)
  let α₀ : X → ℝ := Pi.single x₀ (if 0 < M x₀ y₀ then 1 else -1)
  let β₀ : Y → ℝ := Pi.single y₀ 1
  have hval_test : ∑ x, ∑ y, M x y * α₀ x * β₀ y = |M x₀ y₀| := by
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single y₀]
      · simp only [α₀, β₀, Pi.single_eq_same, mul_one]
        split_ifs with hpos
        · rw [mul_one, abs_of_pos hpos]
        · rw [mul_neg_one, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hMxy)]
      · intro y _ hne; simp [β₀, hne]
      · intro h; exact absurd (Finset.mem_univ y₀) h
    · intro x _ hne; simp [α₀, hne]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have hP_pos : 0 < ∑ x, p₀ x := by
    have htest := hbilin α₀ β₀
    rw [hval_test] at htest
    have hpos_lhs : 0 < c * |M x₀ y₀| := mul_pos hc_pos (abs_pos.mpr hMxy)
    have hle_P : ∑ x, p₀ x * α₀ x ^ 2 ≤ ∑ x, p₀ x := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x = x₀
      · subst hx; simp only [α₀, Pi.single_eq_same]; split_ifs <;> simp
      · simp [α₀, hx, hp₀_nonneg x]
    by_contra hP0
    have hP_eq : ∑ x, p₀ x = 0 :=
      le_antisymm (not_lt.mp hP0) (Finset.sum_nonneg fun x _ => hp₀_nonneg x)
    have h0 : ∑ x, p₀ x * α₀ x ^ 2 = 0 :=
      le_antisymm (hle_P.trans_eq hP_eq)
        (Finset.sum_nonneg fun x _ => mul_nonneg (hp₀_nonneg x) (sq_nonneg _))
    rw [h0, Real.sqrt_zero, mul_zero, zero_mul] at htest
    linarith
  have hQ_pos : 0 < ∑ y, q₀ y := by
    have htest := hbilin α₀ β₀
    rw [hval_test] at htest
    have hpos_lhs : 0 < c * |M x₀ y₀| := mul_pos hc_pos (abs_pos.mpr hMxy)
    have hle_Q : ∑ y, q₀ y * β₀ y ^ 2 ≤ ∑ y, q₀ y := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y = y₀
      · subst hy; simp [β₀]
      · simp [β₀, hy, hq₀_nonneg y]
    by_contra hQ0
    have hQ_eq : ∑ y, q₀ y = 0 :=
      le_antisymm (not_lt.mp hQ0) (Finset.sum_nonneg fun y _ => hq₀_nonneg y)
    have h0 : ∑ y, q₀ y * β₀ y ^ 2 = 0 :=
      le_antisymm (hle_Q.trans_eq hQ_eq)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hq₀_nonneg y) (sq_nonneg _))
    rw [h0, Real.sqrt_zero, mul_zero] at htest
    linarith
  set P := ∑ x, p₀ x with hP_def
  set Q := ∑ y, q₀ y with hQ_def
  set ε : ℝ := 1 - t₀ / t
  have hε0 : 0 < ε := by rw [sub_pos, div_lt_one ht_pos]; exact ht₀_lt
  have hε1 : 1 - ε = t₀ / t := by ring
  let p : X → ℝ := fun x => (1 - ε) * (p₀ x / P) + ε * (Fintype.card X : ℝ)⁻¹
  let q : Y → ℝ := fun y => (1 - ε) * (q₀ y / Q) + ε * (Fintype.card Y : ℝ)⁻¹
  have hp_pos (x : X) : 0 < p x := by
    have h1 : 0 ≤ (1 - ε) * (p₀ x / P) :=
      mul_nonneg (by rw [hε1]; positivity) (div_nonneg (hp₀_nonneg x) hP_pos.le)
    have h2 : 0 < ε * (Fintype.card X : ℝ)⁻¹ :=
      mul_pos hε0 (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    linarith
  have hq_pos (y : Y) : 0 < q y := by
    have h1 : 0 ≤ (1 - ε) * (q₀ y / Q) :=
      mul_nonneg (by rw [hε1]; positivity) (div_nonneg (hq₀_nonneg y) hQ_pos.le)
    have h2 : 0 < ε * (Fintype.card Y : ℝ)⁻¹ :=
      mul_pos hε0 (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    linarith
  have hp_sum : ∑ x, p x = 1 := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hP_def,
      div_self hP_pos.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcardX_ne]
    ring
  have hq_sum : ∑ y, q y = 1 := by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hQ_def,
      div_self hQ_pos.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcardY_ne]
    ring
  refine ⟨p, q, hp_pos, hq_pos, hp_sum, hq_sum, ?_⟩
  refine csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ ?_
  rintro r ⟨a, b, ha, hb, rfl⟩
  simp only [Matrix.of_apply]
  let α : X → ℝ := fun x => a x / Real.sqrt (p x)
  let β : Y → ℝ := fun y => b y / Real.sqrt (q y)
  have hrewrite :
      ∑ x, ∑ y, (M x y / (Real.sqrt (p x) * Real.sqrt (q y))) * a x * b y =
        ∑ x, ∑ y, M x y * α x * β y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [α, β]; ring
  rw [hrewrite]
  have hbd := hbilin α β
  have hα_bd : ∑ x, p₀ x * α x ^ 2 ≤ P / (1 - ε) := by
    have h1 : ∀ x, p₀ x * α x ^ 2 ≤ (P / (1 - ε)) * a x ^ 2 := by
      intro x
      have hp_ge : (1 - ε) * (p₀ x / P) ≤ p x := by
        have : 0 ≤ ε * (Fintype.card X : ℝ)⁻¹ := by positivity
        linarith
      simp only [α, div_pow, Real.sq_sqrt (hp_pos x).le]
      have hdiv : p₀ x / p x ≤ P / (1 - ε) := by
        rw [div_le_div_iff₀ (hp_pos x) (by rw [hε1]; positivity)]
        have := mul_le_mul_of_nonneg_left hp_ge hP_pos.le
        have hlhs : P * ((1 - ε) * (p₀ x / P)) = p₀ x * (1 - ε) := by field_simp [hP_pos.ne']
        linarith
      calc p₀ x * (a x ^ 2 / p x) = (p₀ x / p x) * a x ^ 2 := by ring
        _ ≤ (P / (1 - ε)) * a x ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc ∑ x, p₀ x * α x ^ 2 ≤ ∑ x, (P / (1 - ε)) * a x ^ 2 := Finset.sum_le_sum fun x _ => h1 x
      _ = (P / (1 - ε)) * ∑ x, a x ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (P / (1 - ε)) * 1 := mul_le_mul_of_nonneg_left ha (by rw [hε1]; positivity)
      _ = P / (1 - ε) := mul_one _
  have hβ_bd : ∑ y, q₀ y * β y ^ 2 ≤ Q / (1 - ε) := by
    have h1 : ∀ y, q₀ y * β y ^ 2 ≤ (Q / (1 - ε)) * b y ^ 2 := by
      intro y
      have hq_ge : (1 - ε) * (q₀ y / Q) ≤ q y := by
        have : 0 ≤ ε * (Fintype.card Y : ℝ)⁻¹ := by positivity
        linarith
      simp only [β, div_pow, Real.sq_sqrt (hq_pos y).le]
      have hdiv : q₀ y / q y ≤ Q / (1 - ε) := by
        rw [div_le_div_iff₀ (hq_pos y) (by rw [hε1]; positivity)]
        have := mul_le_mul_of_nonneg_left hq_ge hQ_pos.le
        have hlhs : Q * ((1 - ε) * (q₀ y / Q)) = q₀ y * (1 - ε) := by field_simp [hQ_pos.ne']
        linarith
      calc q₀ y * (b y ^ 2 / q y) = (q₀ y / q y) * b y ^ 2 := by ring
        _ ≤ (Q / (1 - ε)) * b y ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc ∑ y, q₀ y * β y ^ 2 ≤ ∑ y, (Q / (1 - ε)) * b y ^ 2 := Finset.sum_le_sum fun y _ => h1 y
      _ = (Q / (1 - ε)) * ∑ y, b y ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (Q / (1 - ε)) * 1 := mul_le_mul_of_nonneg_left hb (by rw [hε1]; positivity)
      _ = Q / (1 - ε) := mul_one _
  have hamgm : 2 * Real.sqrt (P / (1 - ε)) * Real.sqrt (Q / (1 - ε)) ≤ c * t := by
    have h1m : 0 < 1 - ε := by rw [hε1]; positivity
    have hsq_eq : 2 * Real.sqrt (P / (1 - ε)) * Real.sqrt (Q / (1 - ε)) =
        (2 * Real.sqrt P * Real.sqrt Q) / (1 - ε) := by
      rw [Real.sqrt_div hP_pos.le, Real.sqrt_div hQ_pos.le]
      have hsq : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε := Real.mul_self_sqrt h1m.le
      field_simp [(Real.sqrt_pos.mpr h1m).ne']
      nlinarith
    rw [hsq_eq, div_le_iff₀ h1m]
    have ham : 2 * Real.sqrt P * Real.sqrt Q ≤ P + Q := by
      nlinarith [sq_nonneg (Real.sqrt P - Real.sqrt Q), Real.sq_sqrt hP_pos.le,
        Real.sq_sqrt hQ_pos.le]
    have hct : c * t * (1 - ε) = c * t₀ := by rw [hε1]; field_simp [ht_pos.ne']
    linarith
  have hstep : c * (∑ x, ∑ y, M x y * α x * β y) ≤ c * t := by
    calc c * (∑ x, ∑ y, M x y * α x * β y)
        ≤ 2 * Real.sqrt (∑ x, p₀ x * α x ^ 2) * Real.sqrt (∑ y, q₀ y * β y ^ 2) := hbd
      _ ≤ 2 * Real.sqrt (P / (1 - ε)) * Real.sqrt (Q / (1 - ε)) := by gcongr
      _ ≤ c * t := hamgm
  exact le_of_mul_le_mul_left hstep hc_pos

/-- **Kronecker submultiplicativity of `γ₂*`**: `γ₂*(M₁ ⊗ M₂) ≤ γ₂*(M₁) * γ₂*(M₂)`. -/
theorem gamma2Dual_kronecker_le {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype X₂] [Fintype Y₂] (M₁ : Matrix X₁ Y₁ ℝ) (M₂ : Matrix X₂ Y₂ ℝ) :
    gamma2Dual (Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) => M₁ x.1 y.1 * M₂ x.2 y.2) ≤
      gamma2Dual M₁ * gamma2Dual M₂ := by
  let M12 : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ :=
    Matrix.of fun x y => M₁ x.1 y.1 * M₂ x.2 y.2
  change gamma2Dual M12 ≤ gamma2Dual M₁ * gamma2Dual M₂
  by_cases hne : Nonempty X₁ ∧ Nonempty Y₁ ∧ Nonempty X₂ ∧ Nonempty Y₂
  · rcases hne with ⟨_, _, _, _⟩
    have hgt (t₁ t₂ : ℝ) (ht₁ : gamma2Dual M₁ < t₁) (ht₂ : gamma2Dual M₂ < t₂) :
        gamma2Dual M12 ≤ t₁ * t₂ := by
      obtain ⟨p₁, q₁, hp₁, hq₁, hp₁s, hq₁s, hM₁⟩ :=
        exists_scaled_opNormRect_le_of_gamma2Dual_lt M₁ ht₁
      obtain ⟨p₂, q₂, hp₂, hq₂, hp₂s, hq₂s, hM₂⟩ :=
        exists_scaled_opNormRect_le_of_gamma2Dual_lt M₂ ht₂
      let p : X₁ × X₂ → ℝ := fun x => p₁ x.1 * p₂ x.2
      let q : Y₁ × Y₂ → ℝ := fun y => q₁ y.1 * q₂ y.2
      have hp : ∀ x, 0 < p x := fun x => mul_pos (hp₁ x.1) (hp₂ x.2)
      have hq : ∀ y, 0 < q y := fun y => mul_pos (hq₁ y.1) (hq₂ y.2)
      have hps : ∑ x, p x = 1 := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp₁s, hp₂s, mul_one]
      have hqs : ∑ y, q y = 1 := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hq₁s, hq₂s, mul_one]
      let A₁ : Matrix X₁ Y₁ ℝ := Matrix.of fun x y => M₁ x y / (Real.sqrt (p₁ x) * Real.sqrt (q₁ y))
      let A₂ : Matrix X₂ Y₂ ℝ := Matrix.of fun x y => M₂ x y / (Real.sqrt (p₂ x) * Real.sqrt (q₂ y))
      have hscaled_eq :
          (Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) =>
            M12 x y / (Real.sqrt (p x) * Real.sqrt (q y))) =
          Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) => A₁ x.1 y.1 * A₂ x.2 y.2 := by
        ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        simp only [M12, A₁, A₂, Matrix.of_apply, p, q, Real.sqrt_mul (hp₁ x₁).le,
          Real.sqrt_mul (hq₁ y₁).le]
        ring
      have h1 : gamma2Dual M12 ≤
          opNormRect (Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) =>
            M12 x y / (Real.sqrt (p x) * Real.sqrt (q y))) :=
        gamma2Dual_le_opNormRect_scaled M12 p q hp hq hps hqs
      rw [hscaled_eq] at h1
      have h2 := opNormRect_kronecker_le A₁ A₂
      have h3 : opNormRect A₁ * opNormRect A₂ ≤ t₁ * t₂ :=
        mul_le_mul hM₁ hM₂ (opNormRect_nonneg A₂)
          (lt_of_le_of_lt (gamma2Dual_nonneg M₁) ht₁).le
      exact h1.trans (h2.trans h3)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set a := gamma2Dual M₁
    set b := gamma2Dual M₂
    have ha0 : 0 ≤ a := gamma2Dual_nonneg M₁
    have hb0 : 0 ≤ b := gamma2Dual_nonneg M₂
    set ε := min 1 (δ / (a + b + 1))
    have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ δ / (a + b + 1) := min_le_right _ _
    have h1 := hgt (a + ε) (b + ε) (by linarith) (by linarith)
    have h2 : (a + ε) * (b + ε) ≤ a * b + δ := by
      have hmul : ε * (a + b + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp hε_le2
      nlinarith
    exact h1.trans h2
  · have hzero : gamma2Dual M12 = 0 := by
      refine le_antisymm ?_ (gamma2Dual_nonneg M12)
      refine csSup_le ⟨0, 0, 0, 0, fun _ => by simp, fun _ => by simp, by simp⟩ ?_
      rintro r ⟨d, u, v, -, -, rfl⟩
      by_cases hX1 : IsEmpty X₁
      · have : IsEmpty (X₁ × X₂) := isEmpty_prod.mpr (Or.inl hX1); simp
      by_cases hY1 : IsEmpty Y₁
      · have : IsEmpty (Y₁ × Y₂) := isEmpty_prod.mpr (Or.inl hY1); simp
      by_cases hX2 : IsEmpty X₂
      · have : IsEmpty (X₁ × X₂) := isEmpty_prod.mpr (Or.inr hX2); simp
      by_cases hY2 : IsEmpty Y₂
      · have : IsEmpty (Y₁ × Y₂) := isEmpty_prod.mpr (Or.inr hY2); simp
      exfalso
      exact hne ⟨not_isEmpty_iff.mp hX1, not_isEmpty_iff.mp hY1,
        not_isEmpty_iff.mp hX2, not_isEmpty_iff.mp hY2⟩
    rw [hzero]
    exact mul_nonneg (gamma2Dual_nonneg M₁) (gamma2Dual_nonneg M₂)

end CslibFrontier.Foundations.LinearAlgebra

end
