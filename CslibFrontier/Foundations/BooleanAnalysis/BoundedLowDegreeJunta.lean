module

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
public import CslibFrontier.Foundations.BooleanAnalysis.Bonami
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Junta Approximation for Bounded Low-Degree Boolean Functions

This module formalizes the Dinur–Friedgut–Kindler–O'Donnell junta approximation theorem for
bounded real-valued low-degree functions on the Boolean cube `{0, 1}^n`:

* `CslibFrontier.BitString.sum_abs_derivative_le_two_mul_sq`: pointwise `ℓ₁`-gradient bound
  `∑_i |D_i f(x)| ≤ 2 d²` for every degree-`d` function `f : (Fin n → Bool) → [-1, 1]`, proved
  via univariate multilinear slice polynomials and the Markov Brothers' inequality.
* `CslibFrontier.BitString.sqrt_expect_sq_le_three_pow_mul_expect_abs`: reverse Hölder inequality
  `‖g‖₂ ≤ 3^d ‖g‖₁` for degree-`d` real functions via the Bonami `(2, 4)` hypercontractivity bound.
* `CslibFrontier.BitString.exists_junta_l2_approx_of_lowDegree`: every degree-`d` function
  `f : (Fin n → Bool) → [-1, 1]` admits a degree-`d` `k`-junta `L²`-approximation within `ε > 0`
  with `k ≤ ⌊81^(d + 1) / ε²⌋₊`.
-/

public section

namespace CslibFrontier.BitString

open Finset Cslib Cslib.BitString
open scoped BigOperators

private noncomputable def slicePoly {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℕ)
    (x : Fin n → Bool) (A : Finset (Fin n)) : Polynomial ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
    Polynomial.C (fourierCoeff f S * chi ℝ S x) * Polynomial.X ^ (S ∩ A).card

private theorem natDegree_slicePoly_le {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℕ)
    (x : Fin n → Bool) (A : Finset (Fin n)) :
    (slicePoly f d x A).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS => ?_
  have hSd : S.card ≤ d := (mem_filter.mp hS).2
  calc (Polynomial.C (fourierCoeff f S * chi ℝ S x) * Polynomial.X ^ (S ∩ A).card).natDegree
      ≤ (Polynomial.C (fourierCoeff f S * chi ℝ S x)).natDegree +
          (Polynomial.X ^ (S ∩ A).card : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (S ∩ A).card := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0
    _ ≤ S.card := by simp [Finset.card_le_card Finset.inter_subset_left]
    _ ≤ d := hSd

private theorem abs_eval_slicePoly_le_one {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin n) d) (hb : ∀ y, |f y| ≤ 1)
    (x : Fin n → Bool) (A : Finset (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(slicePoly f d x A).eval t| ≤ 1 := by
  let wt : Fin n → Bool → ℝ := fun i b =>
    if i ∈ A then (if b = x i then (1 + t) / 2 else (1 - t) / 2)
    else (if b = x i then 1 else 0)
  have hwt_nonneg (i : Fin n) (b : Bool) : 0 ≤ wt i b := by
    dsimp only [wt]
    split_ifs <;> linarith [ht.1, ht.2]
  have hwt_sum (i : Fin n) : ∑ b : Bool, wt i b = 1 := by
    rw [Fintype.sum_bool]
    dsimp only [wt]
    by_cases hiA : i ∈ A <;> cases x i <;> simp [hiA] <;> ring
  have hwt_chi (i : Fin n) (S : Finset (Fin n)) :
      ∑ b : Bool, wt i b * (if i ∈ S then (-1 : ℝ) ^ b.toNat else 1) =
        (if i ∈ S ∩ A then t else 1) * (if i ∈ S then (-1 : ℝ) ^ (x i).toNat else 1) := by
    rw [Fintype.sum_bool]
    dsimp only [wt]
    by_cases hiA : i ∈ A <;> by_cases hiS : i ∈ S <;> cases x i <;>
      simp [hiA, hiS] <;> ring
  have hprod_sum (S : Finset (Fin n)) :
      ∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) * chi ℝ S y =
        t ^ (S ∩ A).card * chi ℝ S x := by
    have hchi_eq (y : Fin n → Bool) :
        chi ℝ S y = ∏ i : Fin n, if i ∈ S then (-1 : ℝ) ^ (y i).toNat else 1 := by
      rw [chi, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hchi_eq, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => wt i b * if i ∈ S then (-1 : ℝ) ^ b.toNat else 1)]
    simp_rw [hwt_chi, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have heval_eq : (slicePoly f d x A).eval t =
      ∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) * f y := by
    have hf_exp (y : Fin n → Bool) :
        f y = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
          fourierCoeff f S * chi ℝ S y := by
      rw [← sum_fourierCoeff_mul_chi f y]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_).symm
      have hgt : d < S.card := by
        simp only [mem_filter, mem_univ, true_and, not_le] at hS; exact hS
      rw [mem_lowDegree_iff_fourierCoeff_eq_zero.mp hf S hgt, zero_mul]
    simp_rw [hf_exp, mul_sum]
    rw [sum_comm]
    rw [slicePoly, ← Polynomial.coe_evalRingHom, map_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hpull : ∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) * (fourierCoeff f S * chi ℝ S y) =
        fourierCoeff f S * ∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) * chi ℝ S y := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
    rw [hpull, hprod_sum S]
    ring
  rw [heval_eq]
  have hsum_one : ∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hwt_sum i
  calc |∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) * f y|
      ≤ ∑ y : Fin n → Bool, |(∏ i : Fin n, wt i (y i)) * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Fin n → Bool, (∏ i : Fin n, wt i (y i)) * 1 := by
        refine sum_le_sum fun y _ => ?_
        have hw0 : 0 ≤ ∏ i : Fin n, wt i (y i) := Finset.prod_nonneg fun i _ => hwt_nonneg i (y i)
        rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_left (hb y) hw0
    _ = 1 := by simp [hsum_one]

private theorem eval_derivative_slicePoly_one {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin n) d) (x : Fin n → Bool) (A : Finset (Fin n)) :
    (Polynomial.derivative (slicePoly f d x A)).eval 1 =
      ∑ i ∈ A, (-1 : ℝ) ^ (x i).toNat * derivative i f x := by
  rw [slicePoly, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hterm (S : Finset (Fin n)) :
      (Polynomial.derivative (Polynomial.C (fourierCoeff f S * chi ℝ S x) *
        Polynomial.X ^ (S ∩ A).card)).eval 1 =
      ∑ i ∈ A, if i ∈ S then fourierCoeff f S * chi ℝ S x else 0 := by
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    have hcard : ((S ∩ A).card : ℝ) = ∑ i ∈ A, if i ∈ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.inter_comm]
      rfl
    rw [hcard, mul_sum]
    refine sum_congr rfl fun i _ => by split_ifs <;> ring
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_eq_sum, mul_sum]
  have hchi_erase (S : Finset (Fin n)) (hiS : i ∈ S) :
      chi ℝ S x = (-1 : ℝ) ^ (x i).toNat * chi ℝ (S.erase i) x := by
    rw [chi, chi, ← Finset.mul_prod_erase S _ hiS]
  have h1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d),
      (if i ∈ S then fourierCoeff f S * chi ℝ S x else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
        fourierCoeff f S * chi ℝ S x := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_subset (fun S hS => by
      simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact hS.2) fun S hS hnot => ?_
    simp only [mem_filter, mem_univ, true_and] at hS hnot
    have hgt : d < S.card := not_le.mp fun hle => hnot ⟨hle, hS⟩
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero.mp hf S hgt, zero_mul]
  rw [h1]
  refine sum_congr rfl fun S hS => ?_
  rw [hchi_erase S (mem_filter.mp hS).2]
  ring

/-- Pointwise `ℓ₁`-gradient bound via Markov Brothers' inequality:
every degree-`d` function `f : (Fin n → Bool) → [-1, 1]` satisfies
`∑_i |D_i f(x)| ≤ 2 d²` at every point `x`. -/
theorem sum_abs_derivative_le_two_mul_sq {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin n) d) (hb : ∀ y, |f y| ≤ 1) (x : Fin n → Bool) :
    ∑ i : Fin n, |derivative i f x| ≤ 2 * (d : ℝ) ^ 2 := by
  let A₁ : Finset (Fin n) := Finset.univ.filter fun i =>
    0 ≤ (-1 : ℝ) ^ (x i).toNat * derivative i f x
  let A₂ : Finset (Fin n) := A₁ᶜ
  have h1 := Polynomial.abs_eval_derivative_le_sq_mul (natDegree_slicePoly_le f d x A₁)
    (fun y hy => abs_eval_slicePoly_le_one hf hb x A₁ hy) (x := 1) ⟨by norm_num, le_rfl⟩
  have h2 := Polynomial.abs_eval_derivative_le_sq_mul (natDegree_slicePoly_le f d x A₂)
    (fun y hy => abs_eval_slicePoly_le_one hf hb x A₂ hy) (x := 1) ⟨by norm_num, le_rfl⟩
  rw [eval_derivative_slicePoly_one hf x A₁, mul_one] at h1
  rw [eval_derivative_slicePoly_one hf x A₂, mul_one] at h2
  have hs1 : ∑ i ∈ A₁, |derivative i f x| =
      ∑ i ∈ A₁, (-1 : ℝ) ^ (x i).toNat * derivative i f x := by
    refine sum_congr rfl fun i hi => ?_
    have hnn : 0 ≤ (-1 : ℝ) ^ (x i).toNat * derivative i f x := (mem_filter.mp hi).2
    have habs : |(-1 : ℝ) ^ (x i).toNat * derivative i f x| = |derivative i f x| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, abs_of_nonneg hnn]
  have hs2 : ∑ i ∈ A₂, |derivative i f x| =
      -(∑ i ∈ A₂, (-1 : ℝ) ^ (x i).toNat * derivative i f x) := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hlt : (-1 : ℝ) ^ (x i).toNat * derivative i f x < 0 := by
      have : i ∉ A₁ := Finset.mem_compl.mp hi
      simpa [A₁] using this
    have habs : |(-1 : ℝ) ^ (x i).toNat * derivative i f x| = |derivative i f x| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, abs_of_neg hlt]
  have hsplit : ∑ i : Fin n, |derivative i f x| =
      (∑ i ∈ A₁, |derivative i f x|) + (∑ i ∈ A₂, |derivative i f x|) :=
    (Finset.sum_add_sum_compl A₁ _).symm
  rw [hsplit, hs1, hs2]
  linarith [(le_abs_self _).trans h1, (neg_le_abs _).trans h2]

/-- Reverse Hölder inequality via Bonami `(2, 4)` hypercontractivity:
for any degree-`d` real function `g` on the Boolean cube, `‖g‖₂ ≤ 3^d ‖g‖₁`. -/
theorem sqrt_expect_sq_le_three_pow_mul_expect_abs {n d : ℕ} {g : (Fin n → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ (Fin n) d) :
    Real.sqrt (𝔼 x, g x ^ 2) ≤ (3 : ℝ) ^ d * 𝔼 x, |g x| := by
  have hbon : 𝔼 x, g x ^ 4 ≤ (9 : ℝ) ^ d * (𝔼 x, g x ^ 2) ^ 2 :=
    Cslib.BitString.expect_pow_four_le hg
  have hcs1 : (𝔼 x, g x ^ 2) ^ 2 ≤ (𝔼 x, |g x|) * (𝔼 x, |g x| ^ 3) := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt |g x|) (fun x => |g x| * Real.sqrt |g x|)
    have hlhs : ∀ x, Real.sqrt |g x| * (|g x| * Real.sqrt |g x|) = g x ^ 2 := fun x => by
      calc Real.sqrt |g x| * (|g x| * Real.sqrt |g x|)
          = |g x| * (Real.sqrt |g x| * Real.sqrt |g x|) := by ring
        _ = |g x| * |g x| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
        _ = g x ^ 2 := by rw [← sq, sq_abs]
    have hr1 : ∀ x, Real.sqrt |g x| ^ 2 = |g x| := fun x => Real.sq_sqrt (abs_nonneg _)
    have hr2 : ∀ x, (|g x| * Real.sqrt |g x|) ^ 2 = |g x| ^ 3 := fun x => by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    simpa only [hlhs, hr1, hr2] using h
  have hcs2 : (𝔼 x, |g x| ^ 3) ^ 2 ≤ (𝔼 x, g x ^ 2) * (𝔼 x, g x ^ 4) := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => |g x|) (fun x => g x ^ 2)
    have hlhs : ∀ x, |g x| * g x ^ 2 = |g x| ^ 3 := fun x => by rw [← sq_abs (g x)]; ring
    have hr1 : ∀ x, |g x| ^ 2 = g x ^ 2 := fun x => sq_abs (g x)
    have hr2 : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x => by ring
    simpa only [hlhs, hr1, hr2] using h
  have hE2_nonneg : 0 ≤ 𝔼 x, g x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hE1_nonneg : 0 ≤ 𝔼 x, |g x| := expect_nonneg fun _ _ => abs_nonneg _
  rcases hE2_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]; positivity
  have h4 : (𝔼 x, g x ^ 2) ^ 4 ≤ (9 : ℝ) ^ d * (𝔼 x, |g x|) ^ 2 * (𝔼 x, g x ^ 2) ^ 3 := by
    have hsq1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    rw [← pow_mul, mul_pow] at hsq1
    have h3 : (𝔼 x, |g x|) ^ 2 * (𝔼 x, |g x| ^ 3) ^ 2 ≤
        (𝔼 x, |g x|) ^ 2 * ((𝔼 x, g x ^ 2) * ((9 : ℝ) ^ d * (𝔼 x, g x ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (hcs2.trans (mul_le_mul_of_nonneg_left hbon hE2_nonneg)) (sq_nonneg _)
    calc (𝔼 x, g x ^ 2) ^ 4 ≤ (𝔼 x, |g x|) ^ 2 * (𝔼 x, |g x| ^ 3) ^ 2 := hsq1
      _ ≤ (𝔼 x, |g x|) ^ 2 * ((𝔼 x, g x ^ 2) * ((9 : ℝ) ^ d * (𝔼 x, g x ^ 2) ^ 2)) := h3
      _ = (9 : ℝ) ^ d * (𝔼 x, |g x|) ^ 2 * (𝔼 x, g x ^ 2) ^ 3 := by ring
  have hE2_le : 𝔼 x, g x ^ 2 ≤ ((3 : ℝ) ^ d * 𝔼 x, |g x|) ^ 2 := by
    have hpow3 : 0 < (𝔼 x, g x ^ 2) ^ 3 := pow_pos hpos 3
    have hdiv : (𝔼 x, g x ^ 2) * (𝔼 x, g x ^ 2) ^ 3 ≤
        ((3 : ℝ) ^ d * 𝔼 x, |g x|) ^ 2 * (𝔼 x, g x ^ 2) ^ 3 := by
      have h9 : ((3 : ℝ) ^ d) ^ 2 = (9 : ℝ) ^ d := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, h9]
      simpa only [pow_succ'] using h4
    exact le_of_mul_le_mul_right hdiv hpow3
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hE2_le⟩

/-- Dinur–Friedgut–Kindler–O'Donnell junta approximation theorem:
every degree-`d` real function `f : (Fin n → Bool) → [-1, 1]` admits a degree-`d` function `g`
depending only on a coordinate subset `J` of size `≤ ⌊81^(d + 1) / ε²⌋₊` such that
`‖f - g‖₂ ≤ ε`. -/
theorem exists_junta_l2_approx_of_lowDegree {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin n) d) (hb : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : (Fin n → Bool) → ℝ) (J : Finset (Fin n)),
      g ∈ lowDegree ℝ (Fin n) d ∧
      J.card ≤ ⌊(81 : ℝ) ^ (d + 1) / ε ^ 2⌋₊ ∧
      (∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y) ∧
      lpNorm 2 (fun x => f x - g x) ≤ ε := by
  have hderiv_deg (i : Fin n) : derivative i f ∈ lowDegree ℝ (Fin n) d := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero] at hf ⊢
    intro S hS
    rw [fourierCoeff_derivative]
    split_ifs with hi
    · rfl
    · exact hf (insert i S) (by rw [card_insert_of_notMem hi]; omega)
  set B : ℝ := 2 * (d : ℝ) ^ 2 * (3 : ℝ) ^ d
  have hB_nonneg : 0 ≤ B := by positivity
  have hsum_sqrt : ∑ i : Fin n, Real.sqrt (influence i f) ≤ B := by
    calc ∑ i : Fin n, Real.sqrt (influence i f)
        ≤ ∑ i : Fin n, (3 : ℝ) ^ d * 𝔼 x, |derivative i f x| :=
          sum_le_sum fun i _ => sqrt_expect_sq_le_three_pow_mul_expect_abs (hderiv_deg i)
      _ = (3 : ℝ) ^ d * 𝔼 x, ∑ i : Fin n, |derivative i f x| := by
          rw [← mul_sum, ← Finset.expect_sum_comm]
      _ ≤ (3 : ℝ) ^ d * 𝔼 _x : Fin n → Bool, (2 * (d : ℝ) ^ 2) := by
          gcongr
          exact sum_abs_derivative_le_two_mul_sq hf hb _
      _ = B := by rw [Fintype.expect_const]; ring
  set t : ℝ := ε ^ 2 / (B + 1)
  have ht_pos : 0 < t := by positivity
  set J : Finset (Fin n) := Finset.univ.filter fun i => t ≤ Real.sqrt (influence i f)
  have hJ_card_R : (J.card : ℝ) ≤ (81 : ℝ) ^ (d + 1) / ε ^ 2 := by
    have hmarkov : (J.card : ℝ) * t ≤ B := by
      calc (J.card : ℝ) * t = ∑ _i ∈ J, t := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ J, Real.sqrt (influence i f) := sum_le_sum fun i hi => (mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, Real.sqrt (influence i f) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => Real.sqrt_nonneg _
        _ ≤ B := hsum_sqrt
    have hJ_le : (J.card : ℝ) ≤ B * (B + 1) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have : (J.card : ℝ) * (ε ^ 2 / (B + 1)) ≤ B := hmarkov
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at this
      linarith
    have hd_bound : 2 * (d : ℝ) ^ 2 ≤ (3 : ℝ) ^ (d + 1) := by
      have hnat : ∀ m : ℕ, 2 * m ^ 2 ≤ 3 ^ (m + 1) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          cases m with
          | zero => norm_num
          | succ m' =>
            cases m' with
            | zero => norm_num
            | succ m'' =>
              have h1 : 3 ^ (m'' + 4) = 3 * 3 ^ (m'' + 3) := by ring
              have hL : 2 * (m'' + 3) ^ 2 = 2 * m'' ^ 2 + 12 * m'' + 18 := by ring
              have hR : 3 * (2 * (m'' + 2) ^ 2) = 6 * m'' ^ 2 + 24 * m'' + 24 := by ring
              have hstep : 2 * (m'' + 3) ^ 2 ≤ 3 * (2 * (m'' + 2) ^ 2) := by omega
              exact hstep.trans (by rw [h1]; exact Nat.mul_le_mul_left 3 ih)
      exact_mod_cast hnat d
    have hB_le : B + 1 ≤ (9 : ℝ) ^ (d + 1) := by
      have h1 : B ≤ (3 : ℝ) ^ (d + 1) * (3 : ℝ) ^ d := by
        dsimp only [B]
        exact mul_le_mul_of_nonneg_right hd_bound (by positivity)
      have h2 : (3 : ℝ) ^ (d + 1) * (3 : ℝ) ^ d = (3 : ℝ) * (9 : ℝ) ^ d := by
        have h9 : (9 : ℝ) ^ d = (3 : ℝ) ^ d * (3 : ℝ) ^ d := by
          rw [← mul_pow]; norm_num
        rw [pow_succ, h9]; ring
      have h3 : (1 : ℝ) ≤ (9 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h4 : (9 : ℝ) ^ (d + 1) = 9 * (9 : ℝ) ^ d := by ring
      linarith
    have hBB : B * (B + 1) ≤ (81 : ℝ) ^ (d + 1) := by
      have h81 : (81 : ℝ) ^ (d + 1) = (9 : ℝ) ^ (d + 1) * (9 : ℝ) ^ (d + 1) := by
        rw [← mul_pow]; norm_num
      rw [h81]
      exact mul_le_mul (by linarith) hB_le (by positivity) (by positivity)
    exact hJ_le.trans (div_le_div_of_nonneg_right hBB (sq_nonneg ε))
  let g : (Fin n → Bool) → ℝ := fun x =>
    ∑ S ∈ J.powerset, fourierCoeff f S * chi ℝ S x
  have hg_coeff (S : Finset (Fin n)) :
      fourierCoeff g S = if S ⊆ J then fourierCoeff f S else 0 := by
    have hg_univ : g = fun x =>
        ∑ S : Finset (Fin n), (if S ⊆ J then fourierCoeff f S else 0) * chi ℝ S x := by
      funext x
      simp only [g, ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp [Finset.mem_powerset]
    rw [hg_univ, fourierCoeff_sum_mul_chi]
  have hg_deg : g ∈ lowDegree ℝ (Fin n) d := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero] at hf ⊢
    intro S hS
    rw [hg_coeff]
    split_ifs
    · exact hf S hS
    · rfl
  have hg_dep : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y := by
    intro x y hxy
    refine sum_congr rfl fun S hS => ?_
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (Finset.mem_powerset.mp hS hi)]
  have hdiff_coeff (S : Finset (Fin n)) :
      fourierCoeff (fun x => f x - g x) S = if S ⊆ J then 0 else fourierCoeff f S := by
    rw [fourierCoeff_sub, hg_coeff]
    split_ifs <;> ring
  have hl2 : lpNorm 2 (fun x => f x - g x) ≤ ε := by
    rw [lpNorm_two, Real.sqrt_le_iff]
    refine ⟨hε.le, ?_⟩
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    simp_rw [hdiff_coeff]
    calc ∑ S : Finset (Fin n), (if S ⊆ J then (0 : ℝ) else fourierCoeff f S) ^ 2
        = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
            fourierCoeff f S ^ 2 := by
            rw [Finset.sum_filter]
            refine sum_congr rfl fun S _ => by split_ifs <;> simp
      _ ≤ ∑ i ∈ Jᶜ, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
            fourierCoeff f S ^ 2 := by
            have hswap : ∑ i ∈ Jᶜ, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
                fourierCoeff f S ^ 2 =
                ∑ S : Finset (Fin n),
                  ((S \ J).card : ℝ) * fourierCoeff f S ^ 2 := by
              have hinner (i : Fin n) :
                  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
                    fourierCoeff f S ^ 2 =
                  ∑ S : Finset (Fin n), if i ∈ S then fourierCoeff f S ^ 2 else 0 := by
                rw [Finset.sum_filter]
              simp_rw [hinner]
              rw [sum_comm]
              refine sum_congr rfl fun S _ => ?_
              have hcard : ((S \ J).card : ℝ) = ∑ i ∈ Jᶜ, if i ∈ S then (1 : ℝ) else 0 := by
                rw [Finset.sum_boole]
                congr 1; congr 1
                ext i; simp [Finset.mem_sdiff, Finset.mem_compl, and_comm]
              rw [hcard, sum_mul]
              refine sum_congr rfl fun i _ => by split_ifs <;> ring
            rw [hswap, Finset.sum_filter]
            refine sum_le_sum fun S _ => ?_
            by_cases hsub : S ⊆ J
            · simp only [hsub, not_true_eq_false, ↓reduceIte]
              positivity
            · simp only [hsub, not_false_eq_true, ↓reduceIte]
              have hne : (S \ J).Nonempty := Finset.sdiff_nonempty.mpr hsub
              have h1 : (1 : ℝ) ≤ (S \ J).card := by exact_mod_cast hne.card_pos
              nlinarith [sq_nonneg (fourierCoeff f S)]
      _ = ∑ i ∈ Jᶜ, influence i f :=
          sum_congr rfl fun i _ => (influence_eq_sum_fourierCoeff_sq i f).symm
      _ ≤ ∑ i ∈ Jᶜ, t * Real.sqrt (influence i f) := by
          refine sum_le_sum fun i hi => ?_
          have hlt : Real.sqrt (influence i f) < t := by
            have : i ∉ J := Finset.mem_compl.mp hi
            simpa [J] using this
          have hsq : influence i f = Real.sqrt (influence i f) * Real.sqrt (influence i f) :=
            (Real.mul_self_sqrt (influence_nonneg i f)).symm
          conv_lhs => rw [hsq]
          exact mul_le_mul_of_nonneg_right hlt.le (Real.sqrt_nonneg _)
      _ = t * ∑ i ∈ Jᶜ, Real.sqrt (influence i f) := (mul_sum ..).symm
      _ ≤ t * B := mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Real.sqrt_nonneg _).trans
            hsum_sqrt) ht_pos.le
      _ ≤ ε ^ 2 := by
          dsimp only [t]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg ε]
  exact ⟨g, J, hg_deg, Nat.le_floor hJ_card_R, hg_dep, hl2⟩

end CslibFrontier.BitString
