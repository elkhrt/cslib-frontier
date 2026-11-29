module

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Boolean Polynomial Moment and Level-1 Bounds

This module provides Fourier-analytic and moment inequalities for low-degree real-valued
polynomials on the Boolean hypercube, including conditional-expectation junta projections,
hypercontractive fourth-moment and `(1, 2)`-moment bounds, equidistant Lagrange polynomial
derivative bounds, and a level-1 Fourier `ℓ_1` bound, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.juntaProj`: conditional expectation `f_{⊆ J}(x)`
  averaging all coordinates outside `J`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff_juntaProj`: `f̂_{⊆ J}(S) = f̂(S)` for
  `S ⊆ J` and `0` otherwise.
* `CslibFrontier.Foundations.BooleanAnalysis.cube_expect_sq_le_sq_expect_mul_expect_pow_four`:
  reverse Cauchy–Schwarz `(𝔼[Y^2])^3 ≤ (𝔼[Y])^2 · 𝔼[Y^4]` for nonnegative `Y`.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_pow_four_le_of_lowDegree`: hypercontractive
  4th-moment bound for degree-`D` Boolean functions.
* `CslibFrontier.Foundations.BooleanAnalysis.sqrt_expect_sq_le_of_lowDegree`: hypercontractive
  `(1, 2)`-moment bound for degree-`D` Boolean functions.
* `CslibFrontier.Foundations.BooleanAnalysis.sum_abs_fourierCoeff_singleton_le`: level-1 Fourier
  `ℓ_1` bound for bounded degree-`D` polynomials.
-/

public section

open scoped BigOperators
open Finset Cslib.BitString Polynomial

namespace CslibFrontier.Foundations.BooleanAnalysis

private lemma finset_inter_union_sdiff {ι : Type*} [DecidableEq ι] (S J : Finset ι) :
    (S ∩ J) ∪ (S \ J) = S := by
  ext i
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hi : i ∈ J <;> simp [hi]

/-! ### Conditional Expectation `f_{⊆ J}`  -/

/-- Conditional expectation `f_{⊆ J}(x) = 𝔼_r[f(r) | r_J = x_J]` averaging over coordinates
outside `J`. -/
noncomputable def juntaProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  𝔼 r : ι → Bool, f (fun i ↦ if i ∈ J then x i else r i)

lemma juntaProj_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    juntaProj J f x = 𝔼 r : ι → Bool, f (fun i ↦ if i ∈ J then x i else r i) := by
  rfl

lemma juntaProj_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ι → Bool) :
    0 ≤ juntaProj J f x :=
  Finset.expect_nonneg fun _ _ ↦ hf _

lemma juntaProj_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ≤ 1) (x : ι → Bool) :
    juntaProj J f x ≤ 1 := by
  calc juntaProj J f x ≤ 𝔼 _r : ι → Bool, (1 : ℝ) := Finset.expect_le_expect fun _ _ ↦ hf _
    _ = 1 := by simp

lemma abs_juntaProj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) {f : (ι → Bool) → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (x : ι → Bool) :
    |juntaProj J f x| ≤ M := by
  have h1 : -M ≤ juntaProj J f x := by
    calc -M = 𝔼 _r : ι → Bool, (-M) := by simp
      _ ≤ juntaProj J f x := Finset.expect_le_expect fun r _ ↦ (abs_le.mp (hf _)).1
  have h2 : juntaProj J f x ≤ M := by
    calc juntaProj J f x ≤ 𝔼 _r : ι → Bool, M :=
          Finset.expect_le_expect fun r _ ↦ (abs_le.mp (hf _)).2
      _ = M := by simp
  exact abs_le.mpr ⟨h1, h2⟩

lemma juntaProj_eq_of_eq_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (f : (ι → Bool) → ℝ) {x y : ι → Bool} (h : ∀ i ∈ J, x i = y i) :
    juntaProj J f x = juntaProj J f y := by
  refine Finset.expect_congr rfl fun r _ ↦ congrArg f (funext fun i ↦ ?_)
  split_ifs with hi
  · exact h i hi
  · rfl

lemma juntaProj_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J S : Finset ι) (x : ι → Bool) :
    juntaProj J (chi ℝ S) x = if S ⊆ J then chi ℝ S x else 0 := by
  unfold juntaProj
  have hsplit : ∀ r : ι → Bool,
      chi ℝ S (fun i ↦ if i ∈ J then x i else r i) =
        chi ℝ (S ∩ J) x * chi ℝ (S \ J) r := fun r ↦ by
    have hdisj : Disjoint (S ∩ J) (S \ J) := disjoint_inf_sdiff
    conv_lhs => rw [← finset_inter_union_sdiff S J]
    rw [chi_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_inter.mp hi).2]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_sdiff.mp hi).2]
  simp_rw [hsplit]
  rw [← Finset.mul_expect]
  have hexp : 𝔼 r : ι → Bool, chi ℝ (S \ J) r = if S \ J = ∅ then 1 else 0 := by
    have h := expect_chi_mul_chi (ι := ι) (S \ J) ∅
    simpa using h
  simp only [hexp, Finset.sdiff_eq_empty_iff_subset]
  split_ifs with hsub
  · rw [mul_one, Finset.inter_eq_left.mpr hsub]
  · simp

/-- Fourier expansion of `juntaProj J f`: keeps coefficients on `S ⊆ J` and zeroes the rest. -/
theorem fourierCoeff_juntaProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (juntaProj J f) S = if S ⊆ J then fourierCoeff f S else 0 := by
  have hfun : juntaProj J f =
      fun x ↦ ∑ T : Finset ι, (if T ⊆ J then fourierCoeff f T else 0) * chi ℝ T x := by
    funext x
    unfold juntaProj
    have h1 : ∀ r : ι → Bool,
        f (fun i ↦ if i ∈ J then x i else r i) =
          ∑ T : Finset ι, fourierCoeff f T * chi ℝ T (fun i ↦ if i ∈ J then x i else r i) :=
      fun r ↦ (sum_fourierCoeff_mul_chi f _).symm
    simp_rw [h1]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_expect]
    change fourierCoeff f T * juntaProj J (chi ℝ T) x = _
    rw [juntaProj_chi]
    split_ifs <;> ring
  rw [hfun, fourierCoeff_sum_mul_chi]

lemma expect_juntaProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (f : (ι → Bool) → ℝ) :
    𝔼 x : ι → Bool, juntaProj J f x = 𝔼 x : ι → Bool, f x := by
  have h1 : 𝔼 x : ι → Bool, juntaProj J f x = fourierCoeff (juntaProj J f) ∅ := by
    simp [fourierCoeff]
  have h2 : 𝔼 x : ι → Bool, f x = fourierCoeff f ∅ := by
    simp [fourierCoeff]
  rw [h1, h2, fourierCoeff_juntaProj]
  simp

/-! ### Elementary Moment Bounds (Reverse Cauchy–Schwarz & Bonami `(1, 2)`) -/

/-- Reverse Cauchy–Schwarz via two applications of standard Cauchy–Schwarz (zero `rpow`):
for any nonnegative function `Y : α → ℝ` on a fintype,
`(𝔼[Y^2])^3 ≤ (𝔼[Y])^2 · 𝔼[Y^4]`. -/
lemma cube_expect_sq_le_sq_expect_mul_expect_pow_four {α : Type*} [Fintype α]
    (Y : α → ℝ) (hY : ∀ a, 0 ≤ Y a) :
    (𝔼 a : α, Y a ^ 2) ^ 3 ≤ (𝔼 a : α, Y a) ^ 2 * 𝔼 a : α, Y a ^ 4 := by
  have hcs1 : (𝔼 a : α, Y a ^ 2) ^ 2 ≤ (𝔼 a : α, Y a) * (𝔼 a : α, Y a ^ 3) := by
    have h := Real.expect_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
      (fun a ↦ Real.sqrt (Y a)) (fun a ↦ Y a * Real.sqrt (Y a))
    have hmul : ∀ a : α, Real.sqrt (Y a) * (Y a * Real.sqrt (Y a)) = Y a ^ 2 := fun a ↦ by
      have hs : Real.sqrt (Y a) * Real.sqrt (Y a) = Y a := Real.mul_self_sqrt (hY a)
      nlinarith
    have hsq1 : ∀ a : α, Real.sqrt (Y a) ^ 2 = Y a := fun a ↦ Real.sq_sqrt (hY a)
    have hsq2 : ∀ a : α, (Y a * Real.sqrt (Y a)) ^ 2 = Y a ^ 3 := fun a ↦ by
      rw [mul_pow, Real.sq_sqrt (hY a)]; ring
    simp_rw [hmul, hsq1, hsq2] at h
    have hnn : 0 ≤ 𝔼 a : α, Y a ^ 2 := Finset.expect_nonneg fun a _ ↦ sq_nonneg _
    have hsq := mul_le_mul h h hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← sq, mul_mul_mul_comm, Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ hY a),
      Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 3)] at hsq
    exact hsq
  have hcs2 : (𝔼 a : α, Y a ^ 3) ^ 2 ≤ (𝔼 a : α, Y a ^ 2) * (𝔼 a : α, Y a ^ 4) := by
    have h := Real.expect_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
      (fun a ↦ Y a) (fun a ↦ Y a ^ 2)
    have hmul : ∀ a : α, Y a * Y a ^ 2 = Y a ^ 3 := fun a ↦ by ring
    have hsq2 : ∀ a : α, (Y a ^ 2) ^ 2 = Y a ^ 4 := fun a ↦ by ring
    simp_rw [hmul, hsq2] at h
    have hnn : 0 ≤ 𝔼 a : α, Y a ^ 3 := Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 3
    have hsq := mul_le_mul h h hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← sq, mul_mul_mul_comm,
      Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ sq_nonneg _),
      Real.mul_self_sqrt (Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 4)] at hsq
    exact hsq
  set E1 := 𝔼 a : α, Y a
  set E2 := 𝔼 a : α, Y a ^ 2
  set E3 := 𝔼 a : α, Y a ^ 3
  set E4 := 𝔼 a : α, Y a ^ 4
  have hE1 : 0 ≤ E1 := Finset.expect_nonneg fun a _ ↦ hY a
  have hE2 : 0 ≤ E2 := Finset.expect_nonneg fun a _ ↦ sq_nonneg _
  have hE3 : 0 ≤ E3 := Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 3
  have hE4 : 0 ≤ E4 := Finset.expect_nonneg fun a _ ↦ pow_nonneg (hY a) 4
  by_cases hE2_zero : E2 = 0
  · rw [hE2_zero, zero_pow (by norm_num)]; positivity
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hE2_zero)
    have h4 : E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = E1 ^ 2 * E3 ^ 2 := mul_pow _ _ _
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    nlinarith

/-- Hypercontractive 4th-moment bound for degree-`D` real functions on the Boolean cube:
`𝔼[q^4] ≤ 9^D · (𝔼[q^2])^2`. -/
theorem expect_pow_four_le_of_lowDegree {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    {q : (ι → Bool) → ℝ} (hq : q ∈ lowDegree ℝ ι D) :
    𝔼 x : ι → Bool, q x ^ 4 ≤ (9 : ℝ) ^ D * (𝔼 x : ι → Bool, q x ^ 2) ^ 2 := by
  let q' : (ι → Bool) → ℝ := noiseOp (Real.sqrt 3) q
  have hinv : noiseOp (Real.sqrt 3)⁻¹ q' = q := by
    dsimp only [q']
    rw [noiseOp_noiseOp, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    exact fourierCoeff_injective <| funext fun S ↦ by
      rw [fourierCoeff_noiseOp, one_pow, one_mul]
  have hbonami := expect_noiseOp_pow_four_le q'
  rw [hinv] at hbonami
  have h2 : 𝔼 x : ι → Bool, q' x ^ 2 ≤ (3 : ℝ) ^ D * 𝔼 x : ι → Bool, q x ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    by_cases hS : S.card ≤ D
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (sq_nonneg _)
    · rw [fourierCoeff_eq_zero_of_mem_lowDegree hq (Nat.lt_of_not_ge hS)]
      simp
  calc 𝔼 x : ι → Bool, q x ^ 4
      ≤ (𝔼 x : ι → Bool, q' x ^ 2) ^ 2 := hbonami
    _ ≤ ((3 : ℝ) ^ D * 𝔼 x : ι → Bool, q x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) h2 2
    _ = (9 : ℝ) ^ D * (𝔼 x : ι → Bool, q x ^ 2) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm D 2, pow_mul]; norm_num

/-- Hypercontractive `(1, 2)`-moment inequality for degree-`D` polynomials:
`√(𝔼[q^2]) ≤ 3^D · 𝔼[|q|]`. -/
theorem sqrt_expect_sq_le_of_lowDegree {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    {q : (ι → Bool) → ℝ} (hq : q ∈ lowDegree ℝ ι D) :
    Real.sqrt (𝔼 x : ι → Bool, q x ^ 2) ≤ (3 : ℝ) ^ D * 𝔼 x : ι → Bool, |q x| := by
  have hrev :=
    cube_expect_sq_le_sq_expect_mul_expect_pow_four (fun x ↦ |q x|) (fun x ↦ abs_nonneg _)
  have hsq_abs : (fun x ↦ |q x| ^ 2) = (fun x ↦ q x ^ 2) := funext fun x ↦ sq_abs (q x)
  have hpow4_abs : (fun x ↦ |q x| ^ 4) = (fun x ↦ q x ^ 4) := funext fun x ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hsq_abs, hpow4_abs] at hrev
  have h4 := expect_pow_four_le_of_lowDegree hq
  set E2 := 𝔼 x : ι → Bool, q x ^ 2
  set E1 := 𝔼 x : ι → Bool, |q x|
  have hE2 : 0 ≤ E2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hE1 : 0 ≤ E1 := Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  by_cases h0 : E2 = 0
  · rw [h0, Real.sqrt_zero]; positivity
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm h0)
    have hcube : E2 ^ 3 ≤ E1 ^ 2 * ((9 : ℝ) ^ D * E2 ^ 2) :=
      hrev.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    have hsq : E2 ≤ ((3 : ℝ) ^ D * E1) ^ 2 := by
      have h9 : (9 : ℝ) ^ D = ((3 : ℝ) ^ D) ^ 2 := by
        rw [← pow_mul, mul_comm D 2, pow_mul]; norm_num
      rw [mul_pow, ← h9]
      nlinarith [sq_pos_of_pos hE2_pos]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-! ### Level-1 Fourier `ℓ_1` Bound via Lagrange Interpolation -/

private lemma coeff_zero_and_one_prod_X_sub_C {ι : Type*}
    (s : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ s, |v i| ≤ 1) :
    |(∏ i ∈ s, (X - C (v i))).coeff 0| ≤ 1 ∧
    |(∏ i ∈ s, (X - C (v i))).coeff 1| ≤ (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    have hvs : ∀ i ∈ s, |v i| ≤ 1 := fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have hva : |v a| ≤ 1 := hv a (Finset.mem_insert_self a s)
    obtain ⟨h0, h1⟩ := ih hvs
    set Q : ℝ[X] := ∏ i ∈ s, (X - C (v i))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hc0 : ((X - C (v a)) * Q).coeff 0 = -(v a) * Q.coeff 0 := by
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]; ring
    have hc1 : ((X - C (v a)) * Q).coeff 1 = Q.coeff 0 - v a * Q.coeff 1 := by
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    constructor
    · rw [hc0, abs_mul, abs_neg]
      calc |v a| * |Q.coeff 0| ≤ 1 * 1 := mul_le_mul hva h0 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [hc1]
      calc |Q.coeff 0 - v a * Q.coeff 1|
          ≤ |Q.coeff 0| + |v a * Q.coeff 1| := abs_sub _ _
        _ = |Q.coeff 0| + |v a| * |Q.coeff 1| := by rw [abs_mul]
        _ ≤ 1 + 1 * (s.card : ℝ) := add_le_add h0 (mul_le_mul hva h1 (abs_nonneg _) zero_le_one)
        _ = (s.card : ℝ) + 1 := by ring

private lemma prod_abs_sub_fin_eq_factorial (D : ℕ) (m : Fin (D + 1)) :
    ∏ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase m, |((m : ℕ) : ℝ) - ((j : ℕ) : ℝ)| =
      (m.val.factorial : ℝ) * ((D - m.val).factorial : ℝ) := by
  let lo : Finset (Fin (D + 1)) := Finset.univ.filter fun j ↦ j.val < m.val
  let hi : Finset (Fin (D + 1)) := Finset.univ.filter fun j ↦ m.val < j.val
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  have hunion : lo ∪ hi = (Finset.univ : Finset (Fin (D + 1))).erase m := by
    ext j
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_erase, ne_eq, Fin.ext_iff]
    omega
  rw [← hunion, Finset.prod_union hdisj]
  have hfac : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, (k : ℝ) = (n.factorial : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]
  have hlo : ∏ j ∈ lo, |((m : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = (m.val.factorial : ℝ) := by
    have hbij : ∏ j ∈ lo, |((m : ℕ) : ℝ) - ((j : ℕ) : ℝ)| =
        ∏ k ∈ Finset.Icc 1 m.val, (k : ℝ) := by
      refine Finset.prod_nbij (fun j : Fin (D + 1) ↦ m.val - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Icc]; omega
      · intro a ha b hb hab
        simp only [lo, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        ext; dsimp only at hab; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨⟨m.val - k, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [lo, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Nat.cast_sub hj.le, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))]
    rw [hbij, hfac]
  have hhi : ∏ j ∈ hi, |((m : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = ((D - m.val).factorial : ℝ) := by
    have hbij : ∏ j ∈ hi, |((m : ℕ) : ℝ) - ((j : ℕ) : ℝ)| =
        ∏ k ∈ Finset.Icc 1 (D - m.val), (k : ℝ) := by
      refine Finset.prod_nbij (fun j : Fin (D + 1) ↦ j.val - m.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj' := j.isLt
        rw [Finset.mem_Icc]; omega
      · intro a ha b hb hab
        simp only [hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        ext; dsimp only at hab; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨⟨m.val + k, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [abs_sub_comm, Nat.cast_sub hj.le,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))]
    rw [hbij, hfac]
  rw [hlo, hhi]

/-- Univariate polynomial derivative bound at `0` via equidistant Lagrange interpolation:
if `P ∈ ℝ[X]` has `P.natDegree ≤ D` (`D ≥ 1`) and `|P.eval t| ≤ M` for all `t ∈ [-1, 1]`,
then `|P.coeff 1| ≤ M · D · 3^D`. -/
private lemma abs_poly_coeff_one_le {D : ℕ} (hD : 1 ≤ D) {M : ℝ} (hM : 0 ≤ M)
    (P : ℝ[X]) (hdeg : P.natDegree ≤ D) (hbdd : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → |P.eval t| ≤ M) :
    |P.coeff 1| ≤ M * (D : ℝ) * (3 : ℝ) ^ D := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let v : Fin (D + 1) → ℝ := fun m ↦ -1 + 2 * (m.val : ℝ) / (D : ℝ)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (D + 1))) := by
    intro a _ b _ hab
    simp only [v] at hab
    have h1 : (a.val : ℝ) = (b.val : ℝ) := by
      have h2 : 2 * (a.val : ℝ) / (D : ℝ) = 2 * (b.val : ℝ) / (D : ℝ) := by linarith
      have h3 := (div_left_inj₀ hD_pos.ne').mp h2
      linarith
    exact Fin.ext (Nat.cast_injective h1)
  have hv_mem : ∀ m : Fin (D + 1), -1 ≤ v m ∧ v m ≤ 1 := fun m ↦ by
    simp only [v]
    have hm : (m.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    constructor
    · have : 0 ≤ 2 * (m.val : ℝ) / (D : ℝ) := by positivity
      linarith
    · have : 2 * (m.val : ℝ) / (D : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hD_pos]; linarith
      linarith
  have hP_deg_lt : P.degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
  have hinterp := Lagrange.eq_interpolate hv_inj hP_deg_lt
  have hcoeff : P.coeff 1 =
      ∑ m : Fin (D + 1), P.eval (v m) * (Lagrange.basis Finset.univ v m).coeff 1 := by
    conv_lhs => rw [hinterp, Lagrange.interpolate_apply]
    change Polynomial.lcoeff ℝ 1 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by simp [Polynomial.lcoeff_apply, coeff_C_mul]
  have hbasis_coeff : ∀ m : Fin (D + 1),
      |(Lagrange.basis Finset.univ v m).coeff 1| ≤
        (D : ℝ) * ((D : ℝ) / 2) ^ D * ((D.choose m.val : ℝ) / (D.factorial : ℝ)) := fun m ↦ by
    have hfact : Lagrange.basis Finset.univ v m =
        C ((∏ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase m, (v m - v j))⁻¹) *
          ∏ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase m, (X - C (v j)) := by
      unfold Lagrange.basis Lagrange.basisDivisor
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]
    rw [hfact, coeff_C_mul, abs_mul, abs_inv, Finset.abs_prod]
    have hnum : |(∏ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase m, (X - C (v j))).coeff 1| ≤
        (D : ℝ) := by
      have hcard : ((Finset.univ : Finset (Fin (D + 1))).erase m).card = D := by
        simp [Finset.card_erase_of_mem]
      have h := (coeff_zero_and_one_prod_X_sub_C
        ((Finset.univ : Finset (Fin (D + 1))).erase m) v fun j _ ↦
        abs_le.mpr (hv_mem j)).2
      rwa [hcard] at h
    have hden : ∏ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase m, |v m - v j| =
        (2 / (D : ℝ)) ^ D * ((m.val.factorial : ℝ) * ((D - m.val).factorial : ℝ)) := by
      have hsub : ∀ j : Fin (D + 1),
          |v m - v j| = (2 / (D : ℝ)) * |(m.val : ℝ) - (j.val : ℝ)| := fun j ↦ by
        have heq : v m - v j = (2 / (D : ℝ)) * ((m.val : ℝ) - (j.val : ℝ)) := by
          simp only [v]; ring
        rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (D : ℝ))]
      simp_rw [hsub]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, prod_abs_sub_fin_eq_factorial]
    rw [hden]
    have hchoose : (D.choose m.val : ℝ) *
        ((m.val.factorial : ℝ) * ((D - m.val).factorial : ℝ)) = (D.factorial : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ m.isLt)
    have hfac_pos : (0 : ℝ) < (m.val.factorial : ℝ) * ((D - m.val).factorial : ℝ) := by positivity
    have hDfac_pos : (0 : ℝ) < (D.factorial : ℝ) := by positivity
    have hinv_eq : ((2 / (D : ℝ)) ^ D *
          ((m.val.factorial : ℝ) * ((D - m.val).factorial : ℝ)))⁻¹ =
        ((D : ℝ) / 2) ^ D * ((D.choose m.val : ℝ) / (D.factorial : ℝ)) := by
      rw [mul_inv, ← inv_pow, inv_div]
      congr 1
      rw [eq_div_iff hDfac_pos.ne', ← hchoose]
      field_simp [hfac_pos.ne']
    rw [hinv_eq]
    calc ((D : ℝ) / 2) ^ D * ((D.choose m.val : ℝ) / (D.factorial : ℝ)) *
          |(∏ j ∈ (Finset.univ : Finset (Fin (D + 1))).erase m, (X - C (v j))).coeff 1|
        ≤ ((D : ℝ) / 2) ^ D * ((D.choose m.val : ℝ) / (D.factorial : ℝ)) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = (D : ℝ) * ((D : ℝ) / 2) ^ D * ((D.choose m.val : ℝ) / (D.factorial : ℝ)) := by ring
  have hsum_choose : ∑ m : Fin (D + 1), (D.choose m.val : ℝ) = (2 : ℝ) ^ D := by
    have hnat : ∑ m : Fin (D + 1), D.choose m.val = 2 ^ D := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ D.choose k) (D + 1)]
      exact Nat.sum_range_choose D
    exact_mod_cast hnat
  have hpow_fac : (D : ℝ) ^ D / (D.factorial : ℝ) ≤ (3 : ℝ) ^ D := by
    have h1 : (D : ℝ) ^ D / (D.factorial : ℝ) ≤ Real.exp (D : ℝ) :=
      Real.pow_div_factorial_le_exp (D : ℝ) (Nat.cast_nonneg D) D
    have h2 : Real.exp (D : ℝ) = (Real.exp 1) ^ D := by
      rw [← Real.exp_nat_mul, mul_one]
    have h3 : (Real.exp 1) ^ D ≤ (3 : ℝ) ^ D :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) D
    exact h1.trans (h2.le.trans h3)
  calc |P.coeff 1|
      = |∑ m : Fin (D + 1), P.eval (v m) * (Lagrange.basis Finset.univ v m).coeff 1| := by
        rw [hcoeff]
    _ ≤ ∑ m : Fin (D + 1), |P.eval (v m) * (Lagrange.basis Finset.univ v m).coeff 1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin (D + 1), |P.eval (v m)| * |(Lagrange.basis Finset.univ v m).coeff 1| := by
        refine Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
    _ ≤ ∑ m : Fin (D + 1),
          M * ((D : ℝ) * ((D : ℝ) / 2) ^ D * ((D.choose m.val : ℝ) / (D.factorial : ℝ))) :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul (hbdd (v m) (hv_mem m).1 (hv_mem m).2) (hbasis_coeff m)
            (abs_nonneg _) hM
    _ = M * (D : ℝ) * ((D : ℝ) / 2) ^ D / (D.factorial : ℝ) *
          ∑ m : Fin (D + 1), (D.choose m.val : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = M * (D : ℝ) * ((D : ℝ) ^ D / (D.factorial : ℝ)) := by
        rw [hsum_choose, div_pow]
        field_simp
    _ ≤ M * (D : ℝ) * (3 : ℝ) ^ D := by
        gcongr

/-- **Level-1 Fourier `ℓ_1` bound for bounded low-degree polynomials**:
if `H : (ι → Bool) → ℝ` has degree `≤ D` (`D ≥ 1`) and `∀ z, |H z| ≤ M`, then
`∑_j |Ĥ({j})| ≤ M · D · 3^D`. -/
theorem sum_abs_fourierCoeff_singleton_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 1 ≤ D) {M : ℝ} (hM : 0 ≤ M)
    {H : (ι → Bool) → ℝ} (hdeg : H ∈ lowDegree ℝ ι D) (hbdd : ∀ z, |H z| ≤ M) :
    ∑ j : ι, |fourierCoeff H {j}| ≤ M * (D : ℝ) * (3 : ℝ) ^ D := by
  let s : ι → Bool := fun j ↦ decide (fourierCoeff H {j} < 0)
  let P : ℝ[X] := ∑ S : Finset ι, C (fourierCoeff H S * chi ℝ S s) * X ^ S.card
  have hP_eval : ∀ t : ℝ, P.eval t = noiseOp t H s := fun t ↦ by
    rw [noiseOp_eq_sum]
    change Polynomial.evalRingHom t P = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hP_deg : P.natDegree ≤ D := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hS : S.card ≤ D
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le S.card).trans hS)
    · rw [fourierCoeff_eq_zero_of_mem_lowDegree hdeg (Nat.lt_of_not_ge hS)]
      simp
  have hP_bdd : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → |P.eval t| ≤ M := fun t ht1 ht2 ↦ by
    rw [hP_eval t]
    have hlow : -M ≤ noiseOp t H s := by
      have hconst : noiseOp t (fun _ ↦ -M) s = -M := noiseOp_const t (-M) s
      rw [← hconst]
      unfold noiseOp
      exact bernoulliAverage_mono (by linarith) (by linarith) fun z ↦ (abs_le.mp (hbdd _)).1
    have hhi : noiseOp t H s ≤ M := by
      have hconst : noiseOp t (fun _ ↦ M) s = M := noiseOp_const t M s
      rw [← hconst]
      unfold noiseOp
      exact bernoulliAverage_mono (by linarith) (by linarith) fun z ↦ (abs_le.mp (hbdd _)).2
    exact abs_le.mpr ⟨hlow, hhi⟩
  have hP_coeff1 : P.coeff 1 = ∑ j : ι, |fourierCoeff H {j}| := by
    have hsum_c : P.coeff 1 =
        ∑ S : Finset ι, fourierCoeff H S * chi ℝ S s * (if 1 = S.card then (1 : ℝ) else 0) := by
      change Polynomial.lcoeff ℝ 1 P = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    rw [hsum_c]
    have hfilt : ∑ S : Finset ι,
          fourierCoeff H S * chi ℝ S s * (if 1 = S.card then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = 1),
          fourierCoeff H S * chi ℝ S s := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases h1 : S.card = 1
      · simp [h1]
      · simp [h1, Ne.symm h1]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun j : ι ↦ ({j} : Finset ι)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro a _ b _ hab; exact Finset.singleton_injective hab
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.card_eq_one] at hS
      obtain ⟨j, rfl⟩ := hS
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
    · intro j _
      simp only [chi, Finset.prod_singleton, s]
      by_cases hj : fourierCoeff H {j} < 0
      · simp [hj, abs_of_neg hj]
      · push Not at hj
        simp [not_lt.mpr hj, abs_of_nonneg hj]
  have hbound := abs_poly_coeff_one_le hD hM P hP_deg hP_bdd
  rw [hP_coeff1, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hbound
  exact hbound

end CslibFrontier.Foundations.BooleanAnalysis
