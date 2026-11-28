/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Sign

/-!
# Matrix `p → q` Operator Norms and Hypercontractive Productivization

Defines counting and expectation `p → q` operator norms for real matrices on finite index types,
together with Hölder dual vectors, transpose duality, exact multiplicativity under Kronecker
products in the hypercontractive regime `1 ≤ p ≤ q < ∞`, and a `q`-wise independent Rademacher
moment identity for even integer exponents.

## Main definitions

* `CslibFrontier.countingLpNorm`: counting `ℓ_p` norm `(∑ i, |x i| ^ p) ^ p⁻¹` on a finite type.
* `CslibFrontier.holderDual`: Hölder dual vector `i ↦ sgn(x i) * |x i| ^ (r - 1)`.
* `CslibFrontier.matrixPQNorm`: counting `p → q` operator norm `sup {‖A x‖_q | ‖x‖_p ≤ 1}`.
* `CslibFrontier.matrixPQExpNorm`: expectation `p → q` operator norm using `Cslib.lpNorm`.
* `CslibFrontier.signBool`: `{±1}` Rademacher sign of a Boolean value.

## Main results

* `CslibFrontier.countingLpNorm_holderDual`, `CslibFrontier.holderDual_maximizes_dotProduct`:
  norm scaling and dot-product optimality of the Hölder dual vector.
* `CslibFrontier.matrixPQNorm_mul_le`: submultiplicativity
  `‖A * B‖_{p → q} ≤ ‖A‖_{r → q} ‖B‖_{p → r}`.
* `CslibFrontier.matrixPQNorm_eq_sSup_bilinear`, `CslibFrontier.matrixPQNorm_transpose`:
  bilinear supremum characterization and transpose duality `‖A‖_{p → q} = ‖Aᵀ‖_{q* → p*}`.
* `CslibFrontier.matrixPQNorm_eq_card_mul_expNorm`: scaling bridge between counting and
  expectation operator norms.
* `CslibFrontier.matrixPQNorm_kronecker`, `CslibFrontier.matrixPQExpNorm_kronecker`:
  exact Kronecker multiplicativity `‖A ⊗ B‖_{p → q} = ‖A‖_{p → q} ‖B‖_{p → q}` for `1 ≤ p ≤ q`.
* `CslibFrontier.derandomized_operator_rpow`: `2k`-th power moment identity for a `2k`-wise
  independent Rademacher sign matrix.
* `CslibFrontier.exists_div_ge_expect_div`: finite probabilistic ratio inequality.
-/

public section

namespace CslibFrontier

open Finset Matrix
open scoped BigOperators Kronecker

/-! ### Counting `ℓ_p` Norms on Finite Types -/

section CountingLp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The counting `ℓ_p` norm `‖x‖_p = (∑ i, |x i| ^ p) ^ (1 / p)` on a finite type. -/
noncomputable def countingLpNorm (p : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, |x i| ^ p) ^ p⁻¹

/-- Sum of `p`-th powers of absolute values is nonnegative. -/
private theorem sum_abs_rpow_nonneg (p : ℝ) (x : ι → ℝ) : 0 ≤ ∑ i : ι, |x i| ^ p :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- The counting `ℓ_p` norm is nonnegative. -/
theorem countingLpNorm_nonneg (p : ℝ) (x : ι → ℝ) : 0 ≤ countingLpNorm p x :=
  Real.rpow_nonneg (sum_abs_rpow_nonneg p x) _

/-- The `p`-th power of the counting `ℓ_p` norm is the sum of `|x i| ^ p`. -/
theorem countingLpNorm_rpow {p : ℝ} (hp : p ≠ 0) (x : ι → ℝ) :
    countingLpNorm p x ^ p = ∑ i : ι, |x i| ^ p :=
  Real.rpow_inv_rpow (sum_abs_rpow_nonneg p x) hp

/-- The counting `ℓ_p` norm of the zero vector is `0` for `p ≠ 0`. -/
@[simp]
theorem countingLpNorm_zero {p : ℝ} (hp : p ≠ 0) :
    countingLpNorm p (0 : ι → ℝ) = 0 := by
  simp [countingLpNorm, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- The counting `ℓ_p` norm is invariant under negation. -/
@[simp]
theorem countingLpNorm_neg (p : ℝ) (x : ι → ℝ) :
    countingLpNorm p (-x) = countingLpNorm p x := by
  simp [countingLpNorm]

/-- The counting `ℓ_p` norm is absolutely homogeneous for `p ≠ 0`. -/
theorem countingLpNorm_smul {p : ℝ} (hp : p ≠ 0) (c : ℝ) (x : ι → ℝ) :
    countingLpNorm p (c • x) = |c| * countingLpNorm p x := by
  have h1 : ∑ i : ι, |c * x i| ^ p = |c| ^ p * ∑ i : ι, |x i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
  simp only [countingLpNorm, Pi.smul_apply, smul_eq_mul, h1]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) (sum_abs_rpow_nonneg p x),
    Real.rpow_rpow_inv (abs_nonneg c) hp]

/-- Each coordinate's absolute value is bounded by the counting `ℓ_p` norm for `0 < p`. -/
theorem abs_le_countingLpNorm {p : ℝ} (hp : 0 < p) (x : ι → ℝ) (i : ι) :
    |x i| ≤ countingLpNorm p x := by
  have hle : |x i| ^ p ≤ ∑ j : ι, |x j| ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p) (Finset.mem_univ i)
  calc |x i| = (|x i| ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (abs_nonneg (x i)) hp.ne').symm
    _ ≤ (∑ j : ι, |x j| ^ p) ^ p⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hle (inv_nonneg.2 hp.le)

/-- A vector has zero counting `ℓ_p` norm iff it is the zero vector (for `0 < p`). -/
theorem countingLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {x : ι → ℝ} :
    countingLpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle := abs_le_countingLpNorm hp x i
    rw [h] at hle
    exact abs_nonpos_iff.1 hle
  · rintro rfl
    exact countingLpNorm_zero hp.ne'

/-- Scaling identity linking counting `ℓ_p` norm and expectation `L^p` norm `Cslib.lpNorm`. -/
theorem countingLpNorm_eq_card_mul_lpNorm {p : ℝ} (hp : p ≠ 0) (x : ι → ℝ) :
    countingLpNorm p x = (Fintype.card ι : ℝ) ^ p⁻¹ * Cslib.lpNorm p x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [countingLpNorm, Cslib.lpNorm, Real.zero_rpow (inv_ne_zero hp)]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ i : ι, |x i| ^ p = (Fintype.card ι : ℝ) * 𝔼 i : ι, |x i| ^ p := by
    rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard.ne']
  rw [countingLpNorm, hsum, Real.mul_rpow hcard.le (Cslib.expect_abs_rpow_nonneg p x),
    Cslib.lpNorm]

/-- Triangle (Minkowski) inequality for counting `ℓ_p` norms when `1 ≤ p`. -/
theorem countingLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : ι → ℝ) :
    countingLpNorm p (x + y) ≤ countingLpNorm p x + countingLpNorm p y := by
  simpa only [countingLpNorm, Pi.add_apply, one_div] using
    Real.Lp_add_le (s := Finset.univ) (f := x) (g := y) hp

/-- Finite-sum triangle inequality for counting `ℓ_p` norms when `1 ≤ p`. -/
theorem countingLpNorm_sum_le {α : Type*} (s : Finset α) {p : ℝ} (hp : 1 ≤ p)
    (f : α → ι → ℝ) :
    countingLpNorm p (∑ a ∈ s, f a) ≤ ∑ a ∈ s, countingLpNorm p (f a) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  induction s using Finset.induction with
  | empty => simp [countingLpNorm_zero hp0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (countingLpNorm_add_le hp _ _).trans (by gcongr)

/-- Counting `ℓ_p` norm of a tensor/product vector `x ⊗ y`. -/
theorem countingLpNorm_mul_prod (p : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    countingLpNorm p (fun q : ι × κ ↦ x q.1 * y q.2) =
      countingLpNorm p x * countingLpNorm p y := by
  have hsum : ∑ q : ι × κ, |x q.1 * y q.2| ^ p =
      (∑ i : ι, |x i| ^ p) * (∑ j : κ, |y j| ^ p) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [countingLpNorm, hsum,
    Real.mul_rpow (sum_abs_rpow_nonneg p x) (sum_abs_rpow_nonneg p y)]
  rfl

/-- Hölder's inequality for dot products and counting `ℓ_p` norms. -/
theorem abs_dotProduct_le_countingLpNorm_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ countingLpNorm p x * countingLpNorm q y := by
  have h1 : |x ⬝ᵥ y| ≤ ∑ i : ι, |x i| * |y i| := by
    calc |∑ i : ι, x i * y i| ≤ ∑ i : ι, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, |x i| * |y i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
  have h2 := Real.inner_le_Lp_mul_Lq (s := Finset.univ) (f := fun i ↦ |x i|)
    (g := fun i ↦ |y i|) hpq
  simp only [abs_abs, one_div] at h2
  exact h1.trans h2

/-- The dot product is bounded by the product of conjugate counting `ℓ_p` norms. -/
theorem dotProduct_le_countingLpNorm_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ countingLpNorm p x * countingLpNorm q y :=
  (le_abs_self _).trans (abs_dotProduct_le_countingLpNorm_mul hpq x y)

/-- Counting `ℓ_p` norm of a nonnegative function needs no absolute values. -/
theorem countingLpNorm_of_nonneg (p : ℝ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    countingLpNorm p x = (∑ i : ι, x i ^ p) ^ p⁻¹ := by
  simp only [countingLpNorm, abs_of_nonneg (hx _)]

/-- Squared Euclidean norm identity `countingLpNorm 2 x ^ 2 = ∑ i, x i ^ 2`. -/
theorem countingLpNorm_two_sq (x : ι → ℝ) :
    countingLpNorm 2 x ^ 2 = ∑ i : ι, x i ^ 2 := by
  rw [← Real.rpow_two, countingLpNorm_rpow two_ne_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- Standard basis vectors have unit counting `ℓ_p` norm for every `p ≠ 0`. -/
theorem countingLpNorm_single_one [DecidableEq ι] {p : ℝ} (hp : p ≠ 0) (i₀ : ι) :
    countingLpNorm p (fun i ↦ if i = i₀ then (1 : ℝ) else 0) = 1 := by
  rw [countingLpNorm]
  have hsum : ∑ i : ι, |if i = i₀ then (1 : ℝ) else 0| ^ p = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi, Real.zero_rpow hp]
    · simp
  rw [hsum, Real.one_rpow]

end CountingLp

/-! ### Hölder Dual Vector -/

section HolderDual

variable {ι : Type*} [Fintype ι]

/-- The Hölder dual vector `i ↦ sgn(x i) * |x i| ^ (r - 1)`. -/
noncomputable def holderDual (r : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.sign (x i) * |x i| ^ (r - 1)

omit [Fintype ι] in
/-- Entrywise absolute value of `holderDual r x`. -/
theorem abs_holderDual_apply {r : ℝ} (hr : 1 < r) (x : ι → ℝ) (i : ι) :
    |holderDual r x i| = |x i| ^ (r - 1) := by
  simp only [holderDual, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
  · simp [Real.sign_of_neg hneg]
  · simp [hzero, Real.zero_rpow (sub_pos.2 hr).ne']
  · simp [Real.sign_of_pos hpos]

/-- For conjugate exponents `r` and `r*`, `‖holderDual r x‖_{r*} = ‖x‖_r ^ (r - 1)`. -/
theorem countingLpNorm_holderDual {r rStar : ℝ} (hrr : r.HolderConjugate rStar) (x : ι → ℝ) :
    countingLpNorm rStar (holderDual r x) = countingLpNorm r x ^ (r - 1) := by
  have hr : 1 < r := hrr.lt
  have hmul : (r - 1) * rStar = r := by
    have h1 := hrr.mul_eq_add
    have h2 : r * rStar - rStar = r := by linarith
    linarith
  have hsum : ∑ i : ι, |holderDual r x i| ^ rStar = ∑ i : ι, |x i| ^ r := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_holderDual_apply hr x i, ← Real.rpow_mul (abs_nonneg (x i)), hmul]
  rw [countingLpNorm, hsum, countingLpNorm, ← Real.rpow_mul (sum_abs_rpow_nonneg r x)]
  congr 1
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hrS0 : rStar ≠ 0 := (zero_lt_one.trans hrr.symm.lt).ne'
  field_simp
  linarith [hrr.mul_eq_add]

/-- The dot product of `holderDual r x` with `x` equals `‖x‖_r ^ r`. -/
theorem dotProduct_holderDual {r : ℝ} (hr : 1 < r) (x : ι → ℝ) :
    holderDual r x ⬝ᵥ x = countingLpNorm r x ^ r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  rw [countingLpNorm_rpow hr0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [holderDual]
  rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    calc (-1 : ℝ) * (-x i) ^ (r - 1) * x i
        = (-x i) ^ (r - 1) * (-x i) := by ring
      _ = (-x i) ^ (r - 1) * (-x i) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (-x i) ^ ((r - 1) + 1) := (Real.rpow_add (neg_pos.2 hneg) _ _).symm
      _ = (-x i) ^ r := by ring_nf
  · simp [hzero, Real.zero_rpow hr0]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
    calc (x i) ^ (r - 1) * x i
        = (x i) ^ (r - 1) * (x i) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (x i) ^ ((r - 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = (x i) ^ r := by ring_nf

/-- The normalized Hölder dual vector lies on the unit `ℓ_r` sphere and achieves
`⟨y*, x⟩ = ‖x‖_{r*}`, maximizing `⟨y, x⟩` over `‖y‖_r ≤ 1`. -/
theorem holderDual_maximizes_dotProduct {r rStar : ℝ} (hrr : r.HolderConjugate rStar)
    {x : ι → ℝ} (hx : x ≠ 0) :
    let yStar : ι → ℝ := (countingLpNorm rStar x ^ (rStar - 1))⁻¹ • holderDual rStar x
    countingLpNorm r yStar = 1 ∧
      yStar ⬝ᵥ x = countingLpNorm rStar x ∧
      ∀ y : ι → ℝ, countingLpNorm r y ≤ 1 → y ⬝ᵥ x ≤ yStar ⬝ᵥ x := by
  intro yStar
  have hr : 0 < r := zero_lt_one.trans hrr.lt
  have hrS : 0 < rStar := zero_lt_one.trans hrr.symm.lt
  have hnorm_pos : 0 < countingLpNorm rStar x :=
    lt_of_le_of_ne (countingLpNorm_nonneg rStar x)
      (Ne.symm fun h ↦ hx ((countingLpNorm_eq_zero_iff hrS).1 h))
  have hpow_pos : 0 < countingLpNorm rStar x ^ (rStar - 1) :=
    Real.rpow_pos_of_pos hnorm_pos _
  have hynorm : countingLpNorm r yStar = 1 := by
    rw [countingLpNorm_smul hr.ne', abs_of_pos (inv_pos.2 hpow_pos),
      countingLpNorm_holderDual hrr.symm, inv_mul_cancel₀ hpow_pos.ne']
  have hydot : yStar ⬝ᵥ x = countingLpNorm rStar x := by
    simp only [yStar, smul_dotProduct, smul_eq_mul, dotProduct_holderDual hrr.symm.lt]
    rw [← Real.rpow_neg hnorm_pos.le, ← Real.rpow_add hnorm_pos]
    have hexp : -(rStar - 1) + rStar = 1 := by ring
    rw [hexp, Real.rpow_one]
  refine ⟨hynorm, hydot, fun y hy ↦ ?_⟩
  rw [hydot]
  calc y ⬝ᵥ x ≤ countingLpNorm r y * countingLpNorm rStar x :=
        dotProduct_le_countingLpNorm_mul hrr y x
    _ ≤ 1 * countingLpNorm rStar x :=
        mul_le_mul_of_nonneg_right hy (countingLpNorm_nonneg _ _)
    _ = countingLpNorm rStar x := one_mul _

end HolderDual

/-! ### Matrix `p → q` Operator Norms -/

section MatrixPQNorm

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- The counting `p → q` operator norm `sup { ‖A x‖_q | ‖x‖_p ≤ 1 }`. -/
noncomputable def matrixPQNorm (p q : ℝ) (A : Matrix m n ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : n → ℝ, countingLpNorm p x ≤ 1 ∧ r = countingLpNorm q (A *ᵥ x) }

/-- The expectation `p → q` operator norm `sup { ‖A x‖_{L^q} | ‖x‖_{L^p} ≤ 1 }`. -/
noncomputable def matrixPQExpNorm (p q : ℝ) (A : Matrix m n ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : n → ℝ, Cslib.lpNorm p x ≤ 1 ∧ r = Cslib.lpNorm q (A *ᵥ x) }

private theorem matrixPQNorm_set_nonempty {p : ℝ} (hp : p ≠ 0) (q : ℝ) (A : Matrix m n ℝ) :
    { r : ℝ | ∃ x : n → ℝ, countingLpNorm p x ≤ 1 ∧ r = countingLpNorm q (A *ᵥ x) }.Nonempty :=
  ⟨countingLpNorm q (A *ᵥ 0), 0, by simp [countingLpNorm_zero hp], rfl⟩

private theorem matrixPQNorm_set_bddAbove {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Matrix m n ℝ) :
    BddAbove { r : ℝ | ∃ x : n → ℝ, countingLpNorm p x ≤ 1 ∧ r = countingLpNorm q (A *ᵥ x) } := by
  refine ⟨(∑ i : m, (∑ j : n, |A i j|) ^ q) ^ q⁻¹, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  refine Real.rpow_le_rpow (sum_abs_rpow_nonneg q _) ?_ (inv_nonneg.2 hq.le)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
  calc |(A *ᵥ x) i| = |∑ j : n, A i j * x j| := rfl
    _ ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |A i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : n, |A i j| * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((abs_le_countingLpNorm hp x j).trans hx) (abs_nonneg _)
    _ = ∑ j : n, |A i j| := by simp

/-- The `p → q` operator norm is nonnegative. -/
theorem matrixPQNorm_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (A : Matrix m n ℝ) :
    0 ≤ matrixPQNorm p q A :=
  le_trans (countingLpNorm_nonneg q (A *ᵥ 0))
    (le_csSup (matrixPQNorm_set_bddAbove hp hq A) ⟨0, by simp [countingLpNorm_zero hp.ne'], rfl⟩)

/-- Negation invariance of the `p → q` matrix operator norm. -/
theorem matrixPQNorm_neg (p q : ℝ) (A : Matrix m n ℝ) :
    matrixPQNorm p q (-A) = matrixPQNorm p q A := by
  simp only [matrixPQNorm, neg_mulVec, countingLpNorm_neg]

/-- Operator norm bound `‖A x‖_q ≤ ‖A‖_{p → q} ‖x‖_p` for every vector `x`. -/
theorem countingLpNorm_mulVec_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Matrix m n ℝ) (x : n → ℝ) :
    countingLpNorm q (A *ᵥ x) ≤ matrixPQNorm p q A * countingLpNorm p x := by
  by_cases hx : x = 0
  · subst hx
    simp [countingLpNorm_zero hp.ne', countingLpNorm_zero hq.ne']
  have hpos : 0 < countingLpNorm p x :=
    lt_of_le_of_ne (countingLpNorm_nonneg p x)
      (Ne.symm fun h ↦ hx ((countingLpNorm_eq_zero_iff hp).1 h))
  let y : n → ℝ := (countingLpNorm p x)⁻¹ • x
  have hy : countingLpNorm p y ≤ 1 := by
    rw [countingLpNorm_smul hp.ne', abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
  have hmem : countingLpNorm q (A *ᵥ y) ≤ matrixPQNorm p q A :=
    le_csSup (matrixPQNorm_set_bddAbove hp hq A) ⟨y, hy, rfl⟩
  have hAy : A *ᵥ y = (countingLpNorm p x)⁻¹ • (A *ᵥ x) := mulVec_smul A _ x
  rw [hAy, countingLpNorm_smul hq.ne', abs_of_pos (inv_pos.2 hpos),
    inv_mul_le_iff₀ hpos] at hmem
  simpa [mul_comm] using hmem

/-- Upper-bound characterization of the `p → q` operator norm. -/
theorem matrixPQNorm_le_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (A : Matrix m n ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    matrixPQNorm p q A ≤ C ↔ ∀ x : n → ℝ, countingLpNorm q (A *ᵥ x) ≤ C * countingLpNorm p x := by
  constructor
  · intro hA x
    exact (countingLpNorm_mulVec_le hp hq A x).trans
      (mul_le_mul_of_nonneg_right hA (countingLpNorm_nonneg p x))
  · intro h
    refine csSup_le (matrixPQNorm_set_nonempty hp.ne' q A) ?_
    rintro r ⟨x, hx, rfl⟩
    exact (h x).trans (by simpa using mul_le_mul_of_nonneg_left hx hC)

/-- Unit-sphere upper-bound criterion for `matrixPQNorm`. -/
theorem matrixPQNorm_le_of_forall {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (A : Matrix m n ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℝ, countingLpNorm p x = 1 → countingLpNorm q (A *ᵥ x) ≤ C) :
    matrixPQNorm p q A ≤ C := by
  rw [matrixPQNorm_le_iff hp hq A hC]
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [countingLpNorm_zero hp.ne', countingLpNorm_zero hq.ne']
  · have hpos : 0 < countingLpNorm p x :=
      lt_of_le_of_ne (countingLpNorm_nonneg p x)
        (Ne.symm fun h0 ↦ hx ((countingLpNorm_eq_zero_iff hp).1 h0))
    let y : n → ℝ := (countingLpNorm p x)⁻¹ • x
    have hy : countingLpNorm p y = 1 := by
      rw [countingLpNorm_smul hp.ne', abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
    have hAy : A *ᵥ y = (countingLpNorm p x)⁻¹ • (A *ᵥ x) := mulVec_smul A _ x
    have hle := h y hy
    rw [hAy, countingLpNorm_smul hq.ne', abs_of_pos (inv_pos.2 hpos),
      inv_mul_le_iff₀ hpos] at hle
    linarith

/-- Lower bound on `‖A‖_{p → q}` from any nonzero test vector `x`. -/
theorem div_le_matrixPQNorm {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (A : Matrix m n ℝ)
    {x : n → ℝ} (hx : x ≠ 0) :
    countingLpNorm q (A *ᵥ x) / countingLpNorm p x ≤ matrixPQNorm p q A := by
  have hpos : 0 < countingLpNorm p x :=
    lt_of_le_of_ne (countingLpNorm_nonneg p x)
      (Ne.symm fun h ↦ hx ((countingLpNorm_eq_zero_iff hp).1 h))
  exact (div_le_iff₀ hpos).2 (countingLpNorm_mulVec_le hp hq A x)

/-- Submultiplicativity `‖A * B‖_{p → q} ≤ ‖A‖_{r → q} ‖B‖_{p → r}`. -/
theorem matrixPQNorm_mul_le {p r q : ℝ} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    matrixPQNorm p q (A * B) ≤ matrixPQNorm r q A * matrixPQNorm p r B := by
  rw [matrixPQNorm_le_iff hp hq _
    (mul_nonneg (matrixPQNorm_nonneg hr hq A) (matrixPQNorm_nonneg hp hr B))]
  intro x
  rw [← mulVec_mulVec]
  calc countingLpNorm q (A *ᵥ (B *ᵥ x))
      ≤ matrixPQNorm r q A * countingLpNorm r (B *ᵥ x) := countingLpNorm_mulVec_le hr hq A _
    _ ≤ matrixPQNorm r q A * (matrixPQNorm p r B * countingLpNorm p x) :=
      mul_le_mul_of_nonneg_left (countingLpNorm_mulVec_le hp hr B x)
        (matrixPQNorm_nonneg hr hq A)
    _ = matrixPQNorm r q A * matrixPQNorm p r B * countingLpNorm p x := (mul_assoc _ _ _).symm

/-- Bilinear supremum characterization:
`‖A‖_{p → q} = sup { y ⬝ᵥ (A *ᵥ x) | ‖x‖_p ≤ 1, ‖y‖_{q*} ≤ 1 }`. -/
theorem matrixPQNorm_eq_sSup_bilinear {p q qStar : ℝ} (hp : 0 < p) (hqq : q.HolderConjugate qStar)
    (A : Matrix m n ℝ) :
    matrixPQNorm p q A =
      sSup { r : ℝ | ∃ (x : n → ℝ) (y : m → ℝ),
        countingLpNorm p x ≤ 1 ∧ countingLpNorm qStar y ≤ 1 ∧ r = y ⬝ᵥ (A *ᵥ x) } := by
  have hq : 0 < q := zero_lt_one.trans hqq.lt
  have hqS : 0 < qStar := zero_lt_one.trans hqq.symm.lt
  set S := { r : ℝ | ∃ (x : n → ℝ) (y : m → ℝ),
    countingLpNorm p x ≤ 1 ∧ countingLpNorm qStar y ≤ 1 ∧ r = y ⬝ᵥ (A *ᵥ x) }
  have hSne : S.Nonempty := ⟨0, 0, 0, by simp [countingLpNorm_zero hp.ne'],
    by simp [countingLpNorm_zero hqS.ne'], by simp⟩
  have hSbdd : BddAbove S := by
    refine ⟨matrixPQNorm p q A, ?_⟩
    rintro r ⟨x, y, hx, hy, rfl⟩
    calc y ⬝ᵥ (A *ᵥ x) ≤ countingLpNorm qStar y * countingLpNorm q (A *ᵥ x) :=
          dotProduct_le_countingLpNorm_mul hqq.symm y (A *ᵥ x)
      _ ≤ 1 * (matrixPQNorm p q A * 1) := by
          have hAx : countingLpNorm q (A *ᵥ x) ≤ matrixPQNorm p q A * 1 :=
            (countingLpNorm_mulVec_le hp hq A x).trans
              (mul_le_mul_of_nonneg_left hx (matrixPQNorm_nonneg hp hq A))
          exact mul_le_mul hy hAx (countingLpNorm_nonneg _ _) zero_le_one
      _ = matrixPQNorm p q A := by ring
  refine le_antisymm ?_ (csSup_le hSne fun r hr ↦ ?_)
  · refine csSup_le (matrixPQNorm_set_nonempty hp.ne' q A) ?_
    rintro r ⟨x, hx, rfl⟩
    by_cases hAx : A *ᵥ x = 0
    · rw [hAx, countingLpNorm_zero hq.ne']
      exact le_csSup hSbdd ⟨0, 0, by simp [countingLpNorm_zero hp.ne'],
        by simp [countingLpNorm_zero hqS.ne'], by simp⟩
    · obtain ⟨hy1, hydot, -⟩ := holderDual_maximizes_dotProduct hqq.symm hAx
      exact hydot ▸ le_csSup hSbdd ⟨x, _, hx, hy1.le, rfl⟩
  · rcases hr with ⟨x, y, hx, hy, rfl⟩
    calc y ⬝ᵥ (A *ᵥ x) ≤ countingLpNorm qStar y * countingLpNorm q (A *ᵥ x) :=
          dotProduct_le_countingLpNorm_mul hqq.symm y (A *ᵥ x)
      _ ≤ 1 * (matrixPQNorm p q A * 1) :=
          mul_le_mul hy ((countingLpNorm_mulVec_le hp hq A x).trans
            (mul_le_mul_of_nonneg_left hx (matrixPQNorm_nonneg hp hq A)))
            (countingLpNorm_nonneg _ _) zero_le_one
      _ = matrixPQNorm p q A := by ring

/-- Transpose duality `‖A‖_{p → q} = ‖Aᵀ‖_{q* → p*}` for conjugate exponents. -/
theorem matrixPQNorm_transpose {p pStar q qStar : ℝ}
    (hpp : p.HolderConjugate pStar) (hqq : q.HolderConjugate qStar) (A : Matrix m n ℝ) :
    matrixPQNorm p q A = matrixPQNorm qStar pStar Aᵀ := by
  have hp : 0 < p := zero_lt_one.trans hpp.lt
  have hqS : 0 < qStar := zero_lt_one.trans hqq.symm.lt
  rw [matrixPQNorm_eq_sSup_bilinear hp hqq A,
    matrixPQNorm_eq_sSup_bilinear hqS hpp.symm Aᵀ]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨y, x, hy, hx, ?_⟩
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
  · rintro ⟨y, x, hy, hx, rfl⟩
    refine ⟨x, y, hx, hy, ?_⟩
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, transpose_transpose]

private theorem sSup_image_mul_left_nonneg {c : ℝ} (hc : 0 < c) {S : Set ℝ}
    (hSne : S.Nonempty) (hSbdd : BddAbove S) :
    sSup ((fun t ↦ c * t) '' S) = c * sSup S := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hSne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hSbdd ht) hc.le
  · rw [← le_div_iff₀' hc]
    refine csSup_le hSne fun t ht ↦ ?_
    rw [le_div_iff₀' hc]
    exact le_csSup (by
      obtain ⟨M, hM⟩ := hSbdd
      exact ⟨c * M, by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc.le⟩)
      ⟨t, ht, rfl⟩

private theorem lpNorm_smul {α : Type*} [Fintype α] {r : ℝ} (hr : r ≠ 0) (c : ℝ) (v : α → ℝ) :
    Cslib.lpNorm r (c • v) = |c| * Cslib.lpNorm r v :=
  Cslib.lpNorm_const_mul hr c v

/-- Scaling relation between counting and expectation `p → q` norms:
`‖A‖_{p → q} = |m|^{1/q} |n|^{-1/p} ‖A‖_{p → q}^{exp}`. -/
theorem matrixPQNorm_eq_card_mul_expNorm [Nonempty m] [Nonempty n] {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (A : Matrix m n ℝ) :
    matrixPQNorm p q A =
      (Fintype.card m : ℝ) ^ q⁻¹ * (Fintype.card n : ℝ) ^ (-p⁻¹) * matrixPQExpNorm p q A := by
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hmp : (0 : ℝ) < (Fintype.card m : ℝ) ^ q⁻¹ := Real.rpow_pos_of_pos hm _
  have hnp : (0 : ℝ) < (Fintype.card n : ℝ) ^ p⁻¹ := Real.rpow_pos_of_pos hn _
  have hscale_pos : (0 : ℝ) < (Fintype.card m : ℝ) ^ q⁻¹ * (Fintype.card n : ℝ) ^ (-p⁻¹) :=
    mul_pos hmp (Real.rpow_pos_of_pos hn _)
  have hset :
      { r : ℝ | ∃ x : n → ℝ, countingLpNorm p x ≤ 1 ∧ r = countingLpNorm q (A *ᵥ x) } =
        (fun t ↦ (Fintype.card m : ℝ) ^ q⁻¹ * (Fintype.card n : ℝ) ^ (-p⁻¹) * t) ''
          { r : ℝ | ∃ x : n → ℝ, Cslib.lpNorm p x ≤ 1 ∧ r = Cslib.lpNorm q (A *ᵥ x) } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Cslib.lpNorm q (A *ᵥ ((Fintype.card n : ℝ) ^ p⁻¹ • x)),
        ⟨(Fintype.card n : ℝ) ^ p⁻¹ • x, ?_, rfl⟩, ?_⟩
      · rw [lpNorm_smul hp.ne', abs_of_pos hnp, ← countingLpNorm_eq_card_mul_lpNorm hp.ne']
        exact hx
      · rw [mulVec_smul, lpNorm_smul hq.ne', abs_of_pos hnp,
          countingLpNorm_eq_card_mul_lpNorm hq.ne']
        have hinv : (Fintype.card n : ℝ) ^ (-p⁻¹) * (Fintype.card n : ℝ) ^ p⁻¹ = 1 := by
          rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
        calc (Fintype.card m : ℝ) ^ q⁻¹ * (Fintype.card n : ℝ) ^ (-p⁻¹) *
              ((Fintype.card n : ℝ) ^ p⁻¹ * Cslib.lpNorm q (A *ᵥ x))
            = (Fintype.card m : ℝ) ^ q⁻¹ *
              ((Fintype.card n : ℝ) ^ (-p⁻¹) * (Fintype.card n : ℝ) ^ p⁻¹) *
              Cslib.lpNorm q (A *ᵥ x) := by ring
          _ = (Fintype.card m : ℝ) ^ q⁻¹ * Cslib.lpNorm q (A *ᵥ x) := by rw [hinv, mul_one]
    · rintro ⟨t, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨(Fintype.card n : ℝ) ^ (-p⁻¹) • y, ?_, ?_⟩
      · rw [countingLpNorm_eq_card_mul_lpNorm hp.ne', lpNorm_smul hp.ne',
          abs_of_pos (Real.rpow_pos_of_pos hn _), ← mul_assoc,
          ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, one_mul]
        exact hy
      · rw [mulVec_smul, countingLpNorm_eq_card_mul_lpNorm hq.ne', lpNorm_smul hq.ne',
          abs_of_pos (Real.rpow_pos_of_pos hn _), mul_assoc]
  have hEne :
      { r : ℝ | ∃ x : n → ℝ, Cslib.lpNorm p x ≤ 1 ∧ r = Cslib.lpNorm q (A *ᵥ x) }.Nonempty :=
    ⟨Cslib.lpNorm q (A *ᵥ 0), 0, by
      have hz : Cslib.lpNorm p (0 : n → ℝ) = 0 := by
        have h1 := countingLpNorm_eq_card_mul_lpNorm hp.ne' (0 : n → ℝ)
        rw [countingLpNorm_zero hp.ne'] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left hnp.ne'
      simp [hz], rfl⟩
  have hEbdd :
      BddAbove { r : ℝ | ∃ x : n → ℝ, Cslib.lpNorm p x ≤ 1 ∧ r = Cslib.lpNorm q (A *ᵥ x) } := by
    obtain ⟨M, hM⟩ := matrixPQNorm_set_bddAbove hp hq A
    refine ⟨((Fintype.card m : ℝ) ^ q⁻¹ * (Fintype.card n : ℝ) ^ (-p⁻¹))⁻¹ * M, ?_⟩
    rintro t ht
    have hmem : (Fintype.card m : ℝ) ^ q⁻¹ * (Fintype.card n : ℝ) ^ (-p⁻¹) * t ∈
        { r : ℝ | ∃ x : n → ℝ, countingLpNorm p x ≤ 1 ∧ r = countingLpNorm q (A *ᵥ x) } := by
      rw [hset]
      exact ⟨t, ht, rfl⟩
    have hle := hM hmem
    exact (le_inv_mul_iff₀ hscale_pos).2 hle
  rw [matrixPQNorm, matrixPQExpNorm, hset, sSup_image_mul_left_nonneg hscale_pos hEne hEbdd]

end MatrixPQNorm

/-! ### Kronecker Productivization in the Hypercontractive Regime -/

section Productivization

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

/-- For any `1 ≤ p ≤ q < ∞` and any matrices `A` and `B`,
`‖A ⊗ B‖_{p → q} ≤ ‖A‖_{p → q} ‖B‖_{p → q}`. -/
theorem matrixPQNorm_kronecker_le {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    matrixPQNorm p q (A ⊗ₖ B) ≤ matrixPQNorm p q A * matrixPQNorm p q B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hqp : 1 ≤ q / p := (one_le_div hp0).2 hpq
  have hqp0 : 0 < q / p := zero_lt_one.trans_le hqp
  have hA0 : 0 ≤ matrixPQNorm p q A := matrixPQNorm_nonneg hp0 hq0 A
  have hB0 : 0 ≤ matrixPQNorm p q B := matrixPQNorm_nonneg hp0 hq0 B
  rw [matrixPQNorm_le_iff hp0 hq0 _ (mul_nonneg hA0 hB0)]
  intro z
  let zk : n₁ → n₂ → ℝ := fun k l ↦ z (k, l)
  let zBar : m₂ → n₁ → ℝ := fun j k ↦ (B *ᵥ zk k) j
  have hmul : ∀ i j, ((A ⊗ₖ B) *ᵥ z) (i, j) = (A *ᵥ zBar j) i := by
    intro i j
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, zBar, zk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hstep1 : countingLpNorm q ((A ⊗ₖ B) *ᵥ z) ^ q ≤
      matrixPQNorm p q A ^ q * ∑ j : m₂, (∑ k : n₁, |zBar j k| ^ p) ^ (q / p) := by
    rw [countingLpNorm_rpow hq0.ne', Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hinner : ∑ i : m₁, |((A ⊗ₖ B) *ᵥ z) (i, j)| ^ q = countingLpNorm q (A *ᵥ zBar j) ^ q := by
      rw [countingLpNorm_rpow hq0.ne']
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hmul i j]
    rw [hinner]
    have hle := countingLpNorm_mulVec_le hp0 hq0 A (zBar j)
    calc countingLpNorm q (A *ᵥ zBar j) ^ q
        ≤ (matrixPQNorm p q A * countingLpNorm p (zBar j)) ^ q :=
          Real.rpow_le_rpow (countingLpNorm_nonneg _ _) hle hq0.le
      _ = matrixPQNorm p q A ^ q * countingLpNorm p (zBar j) ^ q :=
          Real.mul_rpow hA0 (countingLpNorm_nonneg _ _)
      _ = matrixPQNorm p q A ^ q * (∑ k : n₁, |zBar j k| ^ p) ^ (q / p) := by
          congr 1
          rw [countingLpNorm, ← Real.rpow_mul (sum_abs_rpow_nonneg p _), inv_mul_eq_div]
  let w : n₁ → m₂ → ℝ := fun k j ↦ |zBar j k| ^ p
  have hw_nonneg : ∀ k j, 0 ≤ w k j := fun k j ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsum_w : ∀ j, (∑ k : n₁, w k j) = (∑ k : n₁, w k) j := fun j ↦ by
    simp [Finset.sum_apply]
  have hmink : countingLpNorm (q / p) (∑ k : n₁, w k) ≤
      matrixPQNorm p q B ^ p * countingLpNorm p z ^ p := by
    calc countingLpNorm (q / p) (∑ k : n₁, w k)
        ≤ ∑ k : n₁, countingLpNorm (q / p) (w k) := countingLpNorm_sum_le Finset.univ hqp w
      _ = ∑ k : n₁, countingLpNorm q (B *ᵥ zk k) ^ p := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [countingLpNorm_of_nonneg (q / p) (hw_nonneg k), countingLpNorm,
            ← Real.rpow_mul (sum_abs_rpow_nonneg q _)]
          have hterm : ∀ j, w k j ^ (q / p) = |(B *ᵥ zk k) j| ^ q := fun j ↦ by
            simp only [w, zBar, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne']
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, inv_div, div_eq_inv_mul]
      _ ≤ ∑ k : n₁, (matrixPQNorm p q B * countingLpNorm p (zk k)) ^ p := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact Real.rpow_le_rpow (countingLpNorm_nonneg _ _)
            (countingLpNorm_mulVec_le hp0 hq0 B (zk k)) hp0.le
      _ = matrixPQNorm p q B ^ p * ∑ k : n₁, countingLpNorm p (zk k) ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦
            Real.mul_rpow hB0 (countingLpNorm_nonneg _ _)
      _ = matrixPQNorm p q B ^ p * countingLpNorm p z ^ p := by
          congr 1
          rw [countingLpNorm_rpow hp0.ne', Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ countingLpNorm_rpow hp0.ne' (zk k)
  have hstep2 : ∑ j : m₂, (∑ k : n₁, |zBar j k| ^ p) ^ (q / p) ≤
      matrixPQNorm p q B ^ q * countingLpNorm p z ^ q := by
    have hlhs : ∑ j : m₂, (∑ k : n₁, |zBar j k| ^ p) ^ (q / p) =
        countingLpNorm (q / p) (∑ k : n₁, w k) ^ (q / p) := by
      rw [countingLpNorm_rpow hqp0.ne']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hsum_w j, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hw_nonneg k j)]
    rw [hlhs]
    calc countingLpNorm (q / p) (∑ k : n₁, w k) ^ (q / p)
        ≤ (matrixPQNorm p q B ^ p * countingLpNorm p z ^ p) ^ (q / p) :=
          Real.rpow_le_rpow (countingLpNorm_nonneg _ _) hmink hqp0.le
      _ = (matrixPQNorm p q B ^ p) ^ (q / p) * (countingLpNorm p z ^ p) ^ (q / p) :=
          Real.mul_rpow (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg (countingLpNorm_nonneg _ _) _)
      _ = matrixPQNorm p q B ^ q * countingLpNorm p z ^ q := by
          rw [← Real.rpow_mul hB0, ← Real.rpow_mul (countingLpNorm_nonneg _ _),
            mul_div_cancel₀ _ hp0.ne']
  have hcomb : countingLpNorm q ((A ⊗ₖ B) *ᵥ z) ^ q ≤
      (matrixPQNorm p q A * matrixPQNorm p q B * countingLpNorm p z) ^ q := by
    calc countingLpNorm q ((A ⊗ₖ B) *ᵥ z) ^ q
        ≤ matrixPQNorm p q A ^ q * (matrixPQNorm p q B ^ q * countingLpNorm p z ^ q) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hA0 _))
      _ = (matrixPQNorm p q A * matrixPQNorm p q B * countingLpNorm p z) ^ q := by
          rw [Real.mul_rpow (mul_nonneg hA0 hB0) (countingLpNorm_nonneg _ _),
            Real.mul_rpow hA0 hB0, mul_assoc]
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (countingLpNorm_nonneg _ _) _) hcomb
    (inv_nonneg.2 hq0.le)
  rwa [Real.rpow_rpow_inv (countingLpNorm_nonneg _ _) hq0.ne',
    Real.rpow_rpow_inv (mul_nonneg (mul_nonneg hA0 hB0) (countingLpNorm_nonneg _ _)) hq0.ne']
    at hroot

/-- Reverse inequality `‖A‖_{p → q} ‖B‖_{p → q} ≤ ‖A ⊗ B‖_{p → q}` via product test vectors. -/
theorem matrixPQNorm_mul_le_kronecker {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    matrixPQNorm p q A * matrixPQNorm p q B ≤ matrixPQNorm p q (A ⊗ₖ B) := by
  have hA0 : 0 ≤ matrixPQNorm p q A := matrixPQNorm_nonneg hp hq A
  have hB0 : 0 ≤ matrixPQNorm p q B := matrixPQNorm_nonneg hp hq B
  have hAB0 : 0 ≤ matrixPQNorm p q (A ⊗ₖ B) := matrixPQNorm_nonneg hp hq (A ⊗ₖ B)
  by_cases hB : matrixPQNorm p q B = 0
  · simp [hB, hAB0]
  have hBpos : 0 < matrixPQNorm p q B := lt_of_le_of_ne hB0 (Ne.symm hB)
  rw [← le_div_iff₀ hBpos, matrixPQNorm_le_iff hp hq A (div_nonneg hAB0 hBpos.le)]
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [countingLpNorm_zero hp.ne', countingLpNorm_zero hq.ne']
  have hxpos : 0 < countingLpNorm p x :=
    lt_of_le_of_ne (countingLpNorm_nonneg p x)
      (Ne.symm fun h ↦ hx ((countingLpNorm_eq_zero_iff hp).1 h))
  rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
  by_cases hAx : A *ᵥ x = 0
  · rw [hAx, countingLpNorm_zero hq.ne', zero_mul]
    exact mul_nonneg hAB0 hxpos.le
  have hAxpos : 0 < countingLpNorm q (A *ᵥ x) :=
    lt_of_le_of_ne (countingLpNorm_nonneg q _)
      (Ne.symm fun h ↦ hAx ((countingLpNorm_eq_zero_iff hq).1 h))
  rw [mul_comm, ← le_div_iff₀ hAxpos,
    matrixPQNorm_le_iff hp hq B (div_nonneg (mul_nonneg hAB0 hxpos.le) hAxpos.le)]
  intro y
  rw [div_mul_eq_mul_div, le_div_iff₀ hAxpos, mul_comm (countingLpNorm q (B *ᵥ y))]
  calc countingLpNorm q (A *ᵥ x) * countingLpNorm q (B *ᵥ y)
      = countingLpNorm q (fun r : m₁ × m₂ ↦ (A *ᵥ x) r.1 * (B *ᵥ y) r.2) :=
        (countingLpNorm_mul_prod q _ _).symm
    _ = countingLpNorm q ((A ⊗ₖ B) *ᵥ fun s : n₁ × n₂ ↦ x s.1 * y s.2) := by
        rw [Matrix.kronecker_mulVec_mul]
    _ ≤ matrixPQNorm p q (A ⊗ₖ B) * countingLpNorm p (fun s : n₁ × n₂ ↦ x s.1 * y s.2) :=
        countingLpNorm_mulVec_le hp hq (A ⊗ₖ B) _
    _ = matrixPQNorm p q (A ⊗ₖ B) * (countingLpNorm p x * countingLpNorm p y) := by
        rw [countingLpNorm_mul_prod p]
    _ = matrixPQNorm p q (A ⊗ₖ B) * countingLpNorm p x * countingLpNorm p y :=
        (mul_assoc _ _ _).symm

/-- Exact multiplicativity of `p → q` operator norms under Kronecker product for `1 ≤ p ≤ q`. -/
theorem matrixPQNorm_kronecker {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    matrixPQNorm p q (A ⊗ₖ B) = matrixPQNorm p q A * matrixPQNorm p q B :=
  le_antisymm (matrixPQNorm_kronecker_le hp hpq A B)
    (matrixPQNorm_mul_le_kronecker (zero_lt_one.trans_le hp)
      ((zero_lt_one.trans_le hp).trans_le hpq) A B)

/-- Exact multiplicativity of expectation `p → q` norms under Kronecker product for `1 ≤ p ≤ q`. -/
theorem matrixPQExpNorm_kronecker [Nonempty m₁] [Nonempty n₁] [Nonempty m₂] [Nonempty n₂]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    matrixPQExpNorm p q (A ⊗ₖ B) = matrixPQExpNorm p q A * matrixPQExpNorm p q B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hm₁ : (0 : ℝ) < Fintype.card m₁ := Nat.cast_pos.2 Fintype.card_pos
  have hn₁ : (0 : ℝ) < Fintype.card n₁ := Nat.cast_pos.2 Fintype.card_pos
  have hm₂ : (0 : ℝ) < Fintype.card m₂ := Nat.cast_pos.2 Fintype.card_pos
  have hn₂ : (0 : ℝ) < Fintype.card n₂ := Nat.cast_pos.2 Fintype.card_pos
  have hEq := matrixPQNorm_kronecker hp hpq A B
  rw [matrixPQNorm_eq_card_mul_expNorm hp0 hq0 (A ⊗ₖ B),
    matrixPQNorm_eq_card_mul_expNorm hp0 hq0 A,
    matrixPQNorm_eq_card_mul_expNorm hp0 hq0 B] at hEq
  have hcm : (Fintype.card (m₁ × m₂) : ℝ) ^ q⁻¹ =
      (Fintype.card m₁ : ℝ) ^ q⁻¹ * (Fintype.card m₂ : ℝ) ^ q⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.mul_rpow hm₁.le hm₂.le]
  have hcn : (Fintype.card (n₁ × n₂) : ℝ) ^ (-p⁻¹) =
      (Fintype.card n₁ : ℝ) ^ (-p⁻¹) * (Fintype.card n₂ : ℝ) ^ (-p⁻¹) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.mul_rpow hn₁.le hn₂.le]
  rw [hcm, hcn] at hEq
  have hpos : (0 : ℝ) < (Fintype.card m₁ : ℝ) ^ q⁻¹ * (Fintype.card m₂ : ℝ) ^ q⁻¹ *
      ((Fintype.card n₁ : ℝ) ^ (-p⁻¹) * (Fintype.card n₂ : ℝ) ^ (-p⁻¹)) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hm₁ _) (Real.rpow_pos_of_pos hm₂ _))
      (mul_pos (Real.rpow_pos_of_pos hn₁ _) (Real.rpow_pos_of_pos hn₂ _))
  have hEq' :
      ((Fintype.card m₁ : ℝ) ^ q⁻¹ * (Fintype.card m₂ : ℝ) ^ q⁻¹ *
        ((Fintype.card n₁ : ℝ) ^ (-p⁻¹) * (Fintype.card n₂ : ℝ) ^ (-p⁻¹))) *
        matrixPQExpNorm p q (A ⊗ₖ B) =
      ((Fintype.card m₁ : ℝ) ^ q⁻¹ * (Fintype.card m₂ : ℝ) ^ q⁻¹ *
        ((Fintype.card n₁ : ℝ) ^ (-p⁻¹) * (Fintype.card n₂ : ℝ) ^ (-p⁻¹))) *
        (matrixPQExpNorm p q A * matrixPQExpNorm p q B) := by
    linarith
  exact mul_left_cancel₀ hpos.ne' hEq'

end Productivization

/-! ### `2k`-Wise Independent Rademacher Operator Moments -/

section DerandomizedOperator

/-- Rademacher sign `{±1}` associated with a Boolean bit. -/
def signBool (b : Bool) : ℝ := if b then 1 else -1

/-- `signBool true = 1`. -/
@[simp]
theorem signBool_true : signBool true = 1 := by simp [signBool]

/-- `signBool false = -1`. -/
@[simp]
theorem signBool_false : signBool false = -1 := by simp [signBool]

/-- `signBool b` is always `±1`, so `|signBool b| = 1`. -/
@[simp]
theorem abs_signBool (b : Bool) : |signBool b| = 1 := by
  cases b <;> simp [signBool]

/-- `signBool b ^ 2 = 1`. -/
@[simp]
theorem signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by
  cases b <;> simp [signBool]

/-- `signBool` has mean zero over `Bool`. -/
theorem expect_signBool : 𝔼 b : Bool, signBool b = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [signBool]

/-- If `h : ι → X → Bool` is a `2k`-wise independent hash family (`k > 0`), then the sign matrix
`B_{i, j} = signBool (h i j)` satisfies `‖B x‖_{2k}^{2k} = |ι| * 𝔼_{R ∈ {±1}^X}[⟨R, x⟩^{2k}]`. -/
theorem derandomized_operator_rpow {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
    {k : ℕ} (hk : 0 < k) {h : ι → X → Bool}
    (hh : Cslib.Probability.IsKWiseIndependentHash (2 * k) h) (x : X → ℝ) :
    countingLpNorm (2 * k : ℕ) (fun i ↦ ∑ j : X, signBool (h i j) * x j) ^ ((2 * k : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) *
        𝔼 R : (X → Bool), (∑ j : X, signBool (R j) * x j) ^ (2 * k) := by
  classical
  have hq0 : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hι : Nonempty ι := hh.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [countingLpNorm_rpow hq0]
  have habs : ∀ i : ι, |∑ j : X, signBool (h i j) * x j| ^ ((2 * k : ℕ) : ℝ) =
      (∑ j : X, signBool (h i j) * x j) ^ (2 * k) := fun i ↦ by
    rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  simp only [habs]
  have hsum_eq : ∑ i : ι, (∑ j : X, signBool (h i j) * x j) ^ (2 * k) =
      (Fintype.card ι : ℝ) * 𝔼 i : ι, (∑ j : X, signBool (h i j) * x j) ^ (2 * k) := by
    rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard.ne']
  rw [hsum_eq]
  congr 1
  have hexp (r : X → Bool) :
      (∑ j : X, signBool (r j) * x j) ^ (2 * k) =
        ∑ t : Fin (2 * k) → X, ∏ a : Fin (2 * k), (signBool (r (t a)) * x (t a)) := by
    rw [Finset.sum_pow']
    exact Fintype.sum_congr _ _ fun _ ↦ rfl
  simp only [hexp, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hprod (r : X → Bool) :
      ∏ a : Fin (2 * k), (signBool (r (t a)) * x (t a)) =
        (∏ a : Fin (2 * k), x (t a)) * ∏ a : Fin (2 * k), signBool (r (t a)) := by
    rw [Finset.prod_mul_distrib, mul_comm]
  simp only [hprod, ← Finset.mul_expect]
  congr 1
  let T : Finset X := Finset.univ.image t
  have hT : #T ≤ 2 * k := (Finset.card_image_le).trans (by simp)
  let F : (T → Bool) → ℝ :=
    fun y ↦ ∏ a : Fin (2 * k), signBool (y ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ a)⟩)
  have hL : 𝔼 i : ι, ∏ a : Fin (2 * k), signBool (h i (t a)) =
      𝔼 i : ι, F (T.restrict (h i)) := rfl
  have hR : 𝔼 R : (X → Bool), ∏ a : Fin (2 * k), signBool (R (t a)) =
      𝔼 R : (X → Bool), F (T.restrict R) := rfl
  have hfull : Cslib.Probability.IsKWiseIndependentHash (2 * k) (fun R : (X → Bool) ↦ R) := by
    refine ⟨fun {S} _ y ↦ ?_⟩
    have hcard_fib :
        #({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) * 2 ^ #S =
          2 ^ Fintype.card X := by
      have hfib : #({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) =
          Fintype.card ({x : X // x ∉ S} → Bool) := by
        refine Finset.card_bij (fun R _ ↦ fun z : {x : X // x ∉ S} ↦ R z.1)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro R₁ hR₁ R₂ hR₂ hagree
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR₁ hR₂
          funext x
          by_cases hx : x ∈ S
          · exact (congrFun hR₁ ⟨x, hx⟩).trans (congrFun hR₂ ⟨x, hx⟩).symm
          · exact congrFun hagree ⟨x, hx⟩
        · intro g _
          refine ⟨fun x ↦ if hx : x ∈ S then y ⟨x, hx⟩ else g ⟨x, hx⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            funext z
            simp [Finset.restrict, z.2]
          · funext z
            simp [z.2]
      rw [hfib, Fintype.card_fun, Fintype.card_bool, ← pow_add]
      congr 1
      have hc := Fintype.card_subtype_compl (p := fun x : X ↦ x ∈ S)
      have hc2 : Fintype.card {x : X // x ∈ S} = #S := Fintype.card_coe S
      have hle : #S ≤ Fintype.card X := Finset.card_le_univ S
      omega
    change (#({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) : ℚ≥0) /
        (Fintype.card (X → Bool) : ℚ≥0) = ((Fintype.card Bool : ℚ≥0) ^ #S)⁻¹
    rw [div_eq_mul_inv, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have hpos2 : (2 : ℚ≥0) ^ Fintype.card X ≠ 0 := by positivity
    have hposS : (2 : ℚ≥0) ^ #S ≠ 0 := by positivity
    have hqcast : ((#({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) : ℚ≥0) *
        (2 : ℚ≥0) ^ #S) = (2 : ℚ≥0) ^ Fintype.card X := by
      exact_mod_cast hcard_fib
    calc (#({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) : ℚ≥0) *
          ((2 : ℚ≥0) ^ Fintype.card X)⁻¹
        = (#({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) : ℚ≥0) *
          (((2 : ℚ≥0) ^ #S * ((2 : ℚ≥0) ^ #S)⁻¹) * ((2 : ℚ≥0) ^ Fintype.card X)⁻¹) := by
          rw [mul_inv_cancel₀ hposS, one_mul]
      _ = ((#({R : X → Bool | S.restrict R = y} : Finset (X → Bool)) : ℚ≥0) * (2 : ℚ≥0) ^ #S) *
          ((2 : ℚ≥0) ^ Fintype.card X)⁻¹ * ((2 : ℚ≥0) ^ #S)⁻¹ := by ring
      _ = ((2 : ℚ≥0) ^ #S)⁻¹ := by rw [hqcast, mul_inv_cancel₀ hpos2, one_mul]
  rw [hL, hR, hh.expect_restrict hT F, hfull.expect_restrict hT F]

/-- Finite probabilistic ratio inequality: for any finite nonempty `Ω`, `f₁ : Ω → ℝ`, and
strictly positive `f₂ : Ω → ℝ`, there exists `x : Ω` with `(𝔼 f₁) / (𝔼 f₂) ≤ f₁ x / f₂ x`. -/
theorem exists_div_ge_expect_div {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f₁ f₂ : Ω → ℝ) (hf₂ : ∀ x, 0 < f₂ x) :
    ∃ x : Ω, (𝔼 y, f₁ y) / (𝔼 y, f₂ y) ≤ f₁ x / f₂ x := by
  have hE₂ : 0 < 𝔼 y, f₂ y :=
    Finset.expect_pos (fun y _ ↦ hf₂ y) Finset.univ_nonempty
  let lam : ℝ := (𝔼 y, f₁ y) / (𝔼 y, f₂ y)
  have hzero : 𝔼 y, (f₁ y - lam * f₂ y) = 0 := by
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, div_mul_cancel₀ _ hE₂.ne', sub_self]
  by_contra h
  push Not at h
  have hlt : ∀ x, f₁ x - lam * f₂ x < 0 := fun x ↦ by
    have hx := (div_lt_iff₀ (hf₂ x)).1 (h x)
    linarith
  have hneg : 𝔼 y, (f₁ y - lam * f₂ y) < 0 := by
    have hpos : 0 < 𝔼 y, (-(f₁ y - lam * f₂ y)) :=
      Finset.expect_pos (fun y _ ↦ neg_pos.2 (hlt y)) Finset.univ_nonempty
    have hne : 𝔼 y, (-(f₁ y - lam * f₂ y)) = -(𝔼 y, (f₁ y - lam * f₂ y)) := by
      simp only [Fintype.expect_eq_sum_div_card, Finset.sum_neg_distrib, neg_div]
    rw [hne] at hpos
    linarith
  linarith

end DerandomizedOperator

end CslibFrontier
