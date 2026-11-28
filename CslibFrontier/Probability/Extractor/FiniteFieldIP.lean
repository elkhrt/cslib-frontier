module

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.Extractor.TwoSource
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Field Inner Product Two-Source Extractor

This module defines the multi-bit inner product over `BinaryField m` (the finite field of order
`2 ^ m`), proves via additive character orthogonality and Parseval's identity that it is a strong
two-source extractor with error `2 ^ ((r * m + m - k₁ - k₂) / 2) / 2`, and determines the exact
fiber size `(2 ^ m) ^ (r - 1)` for every nonzero right-hand vector.

## Main definitions

* `CslibFrontier.Probability.ffInnerProduct`: inner product `∑ j : Fin r, x j * y j` on
  `Fin r → BinaryField m`.

## Main results

* `CslibFrontier.Probability.isStrongTwoSourceExtractor_ffInnerProduct`: strong two-source
  extraction with error `2 ^ ((r * m + m - k₁ - k₂) / 2) / 2`.
* `CslibFrontier.Probability.isTwoSourceExtractor_ffInnerProduct`: non-strong two-source
  extraction with error `2 ^ ((r * m + m - k₁ - k₂) / 2)`.
* `CslibFrontier.Probability.card_fiber_ffInnerProduct_eq`: exact fiber cardinality
  `(2 ^ m) ^ (r - 1)` for any nonzero vector.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Polynomial

section FiniteFieldIP

/-- Inner product of two vectors over `BinaryField m`. -/
@[expose] noncomputable def ffInnerProduct {m r : ℕ} (x y : Fin r → BinaryField m) :
    BinaryField m :=
  ∑ j : Fin r, x j * y j

private noncomputable def firstBit {m : ℕ} (hm : m ≠ 0) (z : BinaryField m) : Bool :=
  BinaryField.equivBits hm z ⟨0, Nat.pos_of_ne_zero hm⟩

private theorem firstBit_zero {m : ℕ} (hm : m ≠ 0) : firstBit hm 0 = false := by
  simp only [firstBit, map_zero, Pi.zero_apply]
  rfl

private theorem firstBit_add {m : ℕ} (hm : m ≠ 0) (x y : BinaryField m) :
    firstBit hm (x + y) = (firstBit hm x + firstBit hm y) := by
  simp [firstBit, map_add]

private theorem firstBit_one {m : ℕ} (hm : m ≠ 0) : firstBit hm 1 = true := by
  have hone : (1 : BinaryField m) = AdjoinRoot.mk (leastIrreducible m) (1 : (ZMod 2)[X]) :=
    (map_one (AdjoinRoot.mk (leastIrreducible m))).symm
  have hdeg : (1 : (ZMod 2)[X]).degree < m := by
    rw [Polynomial.degree_one]
    exact_mod_cast Nat.pos_of_ne_zero hm
  rw [firstBit, hone, BinaryField.equivBits_mk hm hdeg ⟨0, Nat.pos_of_ne_zero hm⟩]
  simp [bitEquiv]

private theorem signVal_firstBit_add {m : ℕ} (hm : m ≠ 0) (x y : BinaryField m) :
    signVal (firstBit hm (x + y)) = signVal (firstBit hm x) * signVal (firstBit hm y) := by
  rw [firstBit_add]
  have h : ∀ b₁ b₂ : Bool, signVal (b₁ + b₂) = signVal b₁ * signVal b₂ := by
    rintro (_ | _) (_ | _) <;>
      norm_num [signVal, show (false + false : Bool) = false from rfl,
        show (false + true : Bool) = true from rfl,
        show (true + false : Bool) = true from rfl,
        show (true + true : Bool) = false from rfl]
  exact h _ _

private theorem sum_signVal_firstBit_mul {m : ℕ} (hm : m ≠ 0) (a : BinaryField m) :
    ∑ z : BinaryField m, signVal (firstBit hm (a * z)) =
      if a = 0 then (2 ^ m : ℝ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, firstBit_zero, signVal_false, sum_const, card_univ, nsmul_eq_mul,
      mul_one, ↓reduceIte, BinaryField.card hm, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [ha, ↓reduceIte]
    have hshift : ∑ z : BinaryField m, signVal (firstBit hm (a * z)) =
        ∑ z : BinaryField m, signVal (firstBit hm (a * (z + a⁻¹))) :=
      (Equiv.sum_comp (Equiv.addRight a⁻¹) (fun z => signVal (firstBit hm (a * z)))).symm
    have hneg : ∑ z : BinaryField m, signVal (firstBit hm (a * (z + a⁻¹))) =
        -(∑ z : BinaryField m, signVal (firstBit hm (a * z))) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_add, mul_inv_cancel₀ ha, signVal_firstBit_add hm, firstBit_one hm, signVal_true,
        mul_neg_one]
    linarith

private theorem sum_sq_char_transform {m : ℕ} (hm : m ≠ 0) (g : BinaryField m → ℝ) :
    ∑ a : BinaryField m, (∑ z : BinaryField m, g z * signVal (firstBit hm (a * z))) ^ 2 =
      (2 ^ m : ℝ) * ∑ z : BinaryField m, g z ^ 2 := by
  have hexpand : ∀ a : BinaryField m,
      (∑ z : BinaryField m, g z * signVal (firstBit hm (a * z))) ^ 2 =
      ∑ z₁ : BinaryField m, ∑ z₂ : BinaryField m,
        g z₁ * g z₂ * signVal (firstBit hm (a * (z₁ + z₂))) := fun a => by
    rw [sq, Finset.sum_mul]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z₂ _ => ?_
    rw [mul_add, signVal_firstBit_add hm]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc ∑ z₁ : BinaryField m, ∑ a : BinaryField m, ∑ z₂ : BinaryField m,
        g z₁ * g z₂ * signVal (firstBit hm (a * (z₁ + z₂)))
      = ∑ z₁ : BinaryField m, ∑ z₂ : BinaryField m,
          g z₁ * g z₂ * ∑ a : BinaryField m, signVal (firstBit hm ((z₁ + z₂) * a)) := by
        refine sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z₂ _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => by rw [mul_comm a (z₁ + z₂)]
    _ = ∑ z₁ : BinaryField m, ∑ z₂ : BinaryField m,
          g z₁ * g z₂ * (if z₁ + z₂ = 0 then (2 ^ m : ℝ) else 0) := by
        simp_rw [sum_signVal_firstBit_mul hm]
    _ = (2 ^ m : ℝ) * ∑ z : BinaryField m, g z ^ 2 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun z₁ _ => ?_
        have hchar2 (z₂ : BinaryField m) : z₁ + z₂ = 0 ↔ z₂ = z₁ := by
          have hadd : z₁ + z₁ = 0 := CharTwo.add_self_eq_zero z₁
          constructor
          · intro h
            have := congrArg (z₁ + ·) h
            simpa [← add_assoc, hadd] using this
          · rintro rfl; exact hadd
        simp_rw [hchar2]
        rw [Finset.sum_eq_single z₁]
        · simp [sq]; ring
        · intro z₂ _ hne; simp [hne]
        · intro h; exact absurd (mem_univ z₁) h

private theorem sum_signVal_ffInnerProduct {m r : ℕ} (hm : m ≠ 0) {a : BinaryField m} (ha : a ≠ 0)
    (v : Fin r → BinaryField m) :
    ∑ y : Fin r → BinaryField m, signVal (firstBit hm (a * ffInnerProduct v y)) =
      if v = 0 then ((2 ^ m : ℝ) ^ r) else 0 := by
  have hprod : ∀ y : Fin r → BinaryField m,
      signVal (firstBit hm (a * ffInnerProduct v y)) =
      ∏ j : Fin r, signVal (firstBit hm ((a * v j) * y j)) := fun y => by
    rw [ffInnerProduct, Finset.mul_sum]
    have hsum : ∀ s : Finset (Fin r),
        signVal (firstBit hm (∑ j ∈ s, a * (v j * y j))) =
        ∏ j ∈ s, signVal (firstBit hm ((a * v j) * y j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [firstBit_zero, signVal_false]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, signVal_firstBit_add hm, ih, mul_assoc]
    exact hsum univ
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin r) (yj : BinaryField m) =>
    signVal (firstBit hm ((a * v j) * yj)))]
  simp_rw [sum_signVal_firstBit_mul hm]
  by_cases hv : v = 0
  · subst hv
    simp [Finset.prod_const]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ j : Fin r, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (mem_univ j₀) ?_
    simp only [mul_ne_zero ha hj₀, ↓reduceIte]

private theorem sum_sq_bias_ffInnerProduct {m r : ℕ} (hm : m ≠ 0) {a : BinaryField m} (ha : a ≠ 0)
    (p : PMF (Fin r → BinaryField m)) :
    ∑ y : Fin r → BinaryField m,
      (∑ x : Fin r → BinaryField m, (p x).toReal *
        signVal (firstBit hm (a * ffInnerProduct x y))) ^ 2 =
      (2 ^ m : ℝ) ^ r * ∑ x : Fin r → BinaryField m, (p x).toReal ^ 2 := by
  have hexpand : ∀ y : Fin r → BinaryField m,
      (∑ x, (p x).toReal * signVal (firstBit hm (a * ffInnerProduct x y))) ^ 2 =
      ∑ x₁, ∑ x₂, (p x₁).toReal * (p x₂).toReal *
        signVal (firstBit hm (a * ffInnerProduct (x₁ + x₂) y)) := fun y => by
    rw [sq, Finset.sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x₂ _ => ?_
    have hadd : ffInnerProduct (x₁ + x₂) y = ffInnerProduct x₁ y + ffInnerProduct x₂ y := by
      simp only [ffInnerProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, mul_add, signVal_firstBit_add hm]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc ∑ x₁, ∑ y, ∑ x₂, (p x₁).toReal * (p x₂).toReal *
        signVal (firstBit hm (a * ffInnerProduct (x₁ + x₂) y))
      = ∑ x₁, ∑ x₂, (p x₁).toReal * (p x₂).toReal *
          ∑ y, signVal (firstBit hm (a * ffInnerProduct (x₁ + x₂) y)) := by
        refine sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x₂ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x₁, ∑ x₂, (p x₁).toReal * (p x₂).toReal *
          (if x₁ + x₂ = 0 then (2 ^ m : ℝ) ^ r else 0) := by
        simp_rw [sum_signVal_ffInnerProduct hm ha]
    _ = (2 ^ m : ℝ) ^ r * ∑ x, (p x).toReal ^ 2 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x₁ _ => ?_
        have hchar2 (x₂ : Fin r → BinaryField m) : x₁ + x₂ = 0 ↔ x₂ = x₁ := by
          have hadd : x₁ + x₁ = 0 := funext fun j => CharTwo.add_self_eq_zero (x₁ j)
          constructor
          · intro h
            have := congrArg (x₁ + ·) h
            simpa [← add_assoc, hadd] using this
          · rintro rfl; exact hadd
        simp_rw [hchar2]
        rw [Finset.sum_eq_single x₁]
        · simp [sq]; ring
        · intro x₂ _ hne; simp [hne]
        · intro h; exact absurd (mem_univ x₁) h

private theorem dist_uniform_binaryField_sq_le {m : ℕ} (hm : m ≠ 0) (P : PMF (BinaryField m)) :
    dist P (PMF.uniformOfFintype (BinaryField m)) ^ 2 ≤
      (∑ a ∈ univ.erase (0 : BinaryField m),
        (∑ z : BinaryField m, (P z).toReal * signVal (firstBit hm (a * z))) ^ 2) / 4 := by
  have hcard : (Fintype.card (BinaryField m) : ℝ) = (2 ^ m : ℝ) := by
    rw [BinaryField.card hm]; norm_cast
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  let g : BinaryField m → ℝ := fun z => (P z).toReal - (2 ^ m : ℝ)⁻¹
  have hg_sum : ∑ z : BinaryField m, g z = 0 := by
    simp only [g, sum_sub_distrib, sum_toReal P, sum_const, card_univ, nsmul_eq_mul, hcard,
      mul_inv_cancel₀ h2m_pos.ne', sub_self]
  have hcs : (∑ z : BinaryField m, |g z|) ^ 2 ≤ (2 ^ m : ℝ) * ∑ z : BinaryField m, g z ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (BinaryField m))
      (fun _ => (1 : ℝ)) (fun z => |g z|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard, sq_abs] at h
    exact h
  have hdist : dist P (PMF.uniformOfFintype (BinaryField m)) = (∑ z, |g z|) / 2 := by
    rw [dist_eq]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    simp [g, PMF.uniformOfFintype_apply, hcard]
  have hparseval := sum_sq_char_transform hm g
  have hzero_term : (∑ z : BinaryField m, g z * signVal (firstBit hm (0 * z))) ^ 2 = 0 := by
    simp [firstBit_zero, signVal_false, hg_sum]
  have ha_eq : ∀ a ∈ univ.erase (0 : BinaryField m),
      ∑ z : BinaryField m, g z * signVal (firstBit hm (a * z)) =
      ∑ z : BinaryField m, (P z).toReal * signVal (firstBit hm (a * z)) := fun a ha => by
    have hane : a ≠ 0 := (mem_erase.mp ha).1
    simp only [g, sub_mul, sum_sub_distrib, ← mul_sum, sum_signVal_firstBit_mul hm, hane,
      ↓reduceIte, mul_zero, sub_zero]
  have hpars_erase : (2 ^ m : ℝ) * ∑ z : BinaryField m, g z ^ 2 =
      ∑ a ∈ univ.erase (0 : BinaryField m),
        (∑ z : BinaryField m, (P z).toReal * signVal (firstBit hm (a * z))) ^ 2 := by
    rw [← hparseval, ← Finset.add_sum_erase univ _ (mem_univ (0 : BinaryField m)),
      hzero_term, zero_add]
    exact sum_congr rfl fun a ha => by rw [ha_eq a ha]
  rw [hdist, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact div_le_div_of_nonneg_right (hcs.trans_eq hpars_erase) (by norm_num)

/-- **Strong multi-bit finite-field inner product two-source extractor**: the inner product over
`(BinaryField m)^r` (`m ≠ 0`) is a strong `(k₁, k₂, 2 ^ ((r * m + m - k₁ - k₂) / 2) / 2)`-two-source
extractor. -/
theorem isStrongTwoSourceExtractor_ffInnerProduct {m r : ℕ} (hm : m ≠ 0) (k₁ k₂ : ℝ) :
    IsStrongTwoSourceExtractor (ffInnerProduct (m := m) (r := r)) k₁ k₂
      ((2 : ℝ) ^ (((r * m + m : ℕ) - k₁ - k₂) / 2) / 2) := by
  intro p q hp hq
  have hpair (y : Fin r → BinaryField m) :
      (p.map fun x => (y, ffInnerProduct x y)) = (p.map (ffInnerProduct · y)).map (y, ·) :=
    (PMF.map_comp _ _ _).symm
  simp only [hpair, dist_bind_pair]
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsum_p : ∑ x, (p x).toReal ^ 2 ≤ (2 : ℝ) ^ (-k₁) := by
    rw [← collisionProbability_eq_sum]
    exact (collisionProbability_le_rpow_neg_minEntropy p).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hp))
  have hsum_q : ∑ y, (q y).toReal ^ 2 ≤ (2 : ℝ) ^ (-k₂) := by
    rw [← collisionProbability_eq_sum]
    exact (collisionProbability_le_rpow_neg_minEntropy q).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hq))
  have hcard_erase : ((univ.erase (0 : BinaryField m)).card : ℝ) ≤ (2 ^ m : ℝ) := by
    have hle : (univ.erase (0 : BinaryField m)).card ≤ Fintype.card (BinaryField m) :=
      Finset.card_le_univ _
    exact (Nat.cast_le.mpr hle).trans_eq (by rw [BinaryField.card hm]; norm_cast)
  refine (pow_le_pow_iff_left₀ (sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg
    dist_nonneg) (by positivity) two_ne_zero).mp ?_
  calc (∑ y, (q y).toReal * dist (p.map (ffInnerProduct · y))
        (PMF.uniformOfFintype (BinaryField m))) ^ 2
      ≤ (∑ y, (q y).toReal ^ 2) *
          ∑ y, dist (p.map (ffInnerProduct · y)) (PMF.uniformOfFintype (BinaryField m)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ y, (q y).toReal ^ 2) *
          ∑ y, (∑ a ∈ univ.erase (0 : BinaryField m),
            (∑ x, (p x).toReal * signVal (firstBit hm (a * ffInnerProduct x y))) ^ 2) / 4 := by
        gcongr with y
        have h := dist_uniform_binaryField_sq_le hm (p.map (ffInnerProduct · y))
        refine h.trans_eq ?_
        congr 1
        refine sum_congr rfl fun a _ => ?_
        congr 1
        exact sum_map_mul p (ffInnerProduct · y) (fun z => signVal (firstBit hm (a * z)))
    _ = (∑ y, (q y).toReal ^ 2) *
          ((∑ a ∈ univ.erase (0 : BinaryField m),
            ∑ y, (∑ x, (p x).toReal *
              signVal (firstBit hm (a * ffInnerProduct x y))) ^ 2) / 4) := by
        rw [← sum_div, Finset.sum_comm]
    _ = (∑ y, (q y).toReal ^ 2) *
          ((((univ.erase (0 : BinaryField m)).card : ℝ) *
            ((2 ^ m : ℝ) ^ r * ∑ x, (p x).toReal ^ 2)) / 4) := by
        congr 2
        have hsum_eq : ∑ a ∈ univ.erase (0 : BinaryField m),
            ∑ y, (∑ x, (p x).toReal * signVal (firstBit hm (a * ffInnerProduct x y))) ^ 2 =
            ∑ _a ∈ univ.erase (0 : BinaryField m),
              ((2 ^ m : ℝ) ^ r * ∑ x, (p x).toReal ^ 2) :=
          sum_congr rfl fun a ha => sum_sq_bias_ffInnerProduct hm (mem_erase.mp ha).1 p
        rw [hsum_eq, sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (-k₂) * (((2 ^ m : ℝ) * ((2 ^ m : ℝ) ^ r * (2 : ℝ) ^ (-k₁))) / 4) := by
        gcongr
    _ = ((2 : ℝ) ^ (((r * m + m : ℕ) - k₁ - k₂) / 2) / 2) ^ 2 := by
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul, mul_comm m r,
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast (2 : ℝ) (r * m),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
        have h1 : (2 : ℝ) ^ (-k₂) * ((2 : ℝ) ^ (m : ℝ) *
            ((2 : ℝ) ^ ((r * m : ℕ) : ℝ) * (2 : ℝ) ^ (-k₁))) =
            (2 : ℝ) ^ ((((r * m + m : ℕ) : ℝ) - k₁ - k₂) / 2 * 2) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1
          push_cast
          ring
        rw [← mul_div_assoc, h1]
        norm_num

/-- Non-strong multi-bit finite-field inner product two-source extractor bound. -/
theorem isTwoSourceExtractor_ffInnerProduct {m r : ℕ} (hm : m ≠ 0) (k₁ k₂ : ℝ) :
    IsTwoSourceExtractor (ffInnerProduct (m := m) (r := r)) k₁ k₂
      ((2 : ℝ) ^ (((r * m + m : ℕ) - k₁ - k₂) / 2)) :=
  (isStrongTwoSourceExtractor_ffInnerProduct hm k₁ k₂).isTwoSourceExtractor.mono le_rfl le_rfl
    (half_le_self (by positivity))

/-- **Fiber cardinality of `ffInnerProduct`**: for any vector `v : Fin r → BinaryField m` with
a nonzero coordinate `v j₀ ≠ 0`, and any output `z : BinaryField m`, the set of vectors `u`
satisfying `ffInnerProduct u v = z` has exact cardinality `(2 ^ m) ^ (r - 1)`. -/
theorem card_fiber_ffInnerProduct_eq {m r : ℕ} (hm : m ≠ 0)
    (v : Fin r → BinaryField m) {j₀ : Fin r} (hj₀ : v j₀ ≠ 0) (z : BinaryField m) :
    (univ.filter fun u : Fin r → BinaryField m => ffInnerProduct u v = z).card =
      (2 ^ m) ^ (r - 1) := by
  let restrict : (Fin r → BinaryField m) → ({j : Fin r // j ≠ j₀} → BinaryField m) :=
    fun u j => u j.1
  have hbij : (univ.filter fun u : Fin r → BinaryField m => ffInnerProduct u v = z).card =
      Fintype.card ({j : Fin r // j ≠ j₀} → BinaryField m) := by
    refine Finset.card_bij (fun u _ => restrict u) (fun _ _ => mem_univ _) ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ hres
      have h1 : ffInnerProduct u₁ v = z := (mem_filter.mp hu₁).2
      have h2 : ffInnerProduct u₂ v = z := (mem_filter.mp hu₂).2
      funext j
      by_cases hj : j = j₀
      · rw [hj]
        have hsum_eq : ∑ k ∈ univ.erase j₀, u₁ k * v k = ∑ k ∈ univ.erase j₀, u₂ k * v k :=
          sum_congr rfl fun k hk => by
            have hk' : k ≠ j₀ := (mem_erase.mp hk).1
            exact congrArg (· * v k) (congrFun hres ⟨k, hk'⟩)
        have hsplit1 := Finset.add_sum_erase univ (fun k => u₁ k * v k) (mem_univ j₀)
        have hsplit2 := Finset.add_sum_erase univ (fun k => u₂ k * v k) (mem_univ j₀)
        have hmul_eq : u₁ j₀ * v j₀ = u₂ j₀ * v j₀ := by
          have : u₁ j₀ * v j₀ + ∑ k ∈ univ.erase j₀, u₁ k * v k =
              u₂ j₀ * v j₀ + ∑ k ∈ univ.erase j₀, u₂ k * v k := by
            rw [hsplit1, hsplit2]
            exact h1.trans h2.symm
          rw [hsum_eq] at this
          exact add_right_cancel this
        exact mul_right_cancel₀ hj₀ hmul_eq
      · exact congrFun hres ⟨j, hj⟩
    · intro w _
      let u : Fin r → BinaryField m := fun j =>
        if h : j = j₀ then
          (z - ∑ k : {k : Fin r // k ≠ j₀}, w k * v k.1) * (v j₀)⁻¹
        else w ⟨j, h⟩
      refine ⟨u, mem_filter.mpr ⟨mem_univ u, ?_⟩, ?_⟩
      · rw [ffInnerProduct, ← Finset.add_sum_erase univ (fun k => u k * v k) (mem_univ j₀)]
        have hu0 : u j₀ * v j₀ = z - ∑ k : {k : Fin r // k ≠ j₀}, w k * v k.1 := by
          simp only [u, ↓reduceDIte, mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
        have hrest : ∑ k ∈ univ.erase j₀, u k * v k =
            ∑ k : {k : Fin r // k ≠ j₀}, w k * v k.1 := by
          symm
          refine Finset.sum_nbij (fun k : {k : Fin r // k ≠ j₀} => k.1)
            (fun k _ => mem_erase.mpr ⟨k.2, mem_univ k.1⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun k hk => ⟨⟨k, (mem_erase.mp hk).1⟩, mem_univ _, rfl⟩)
            (fun k _ => by simp only [u, k.2, ↓reduceDIte])
        rw [hu0, hrest, sub_add_cancel]
      · funext ⟨j, hj⟩
        simp only [restrict, u, hj, ↓reduceDIte]
  rw [hbij, Fintype.card_fun, BinaryField.card hm, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique]

end FiniteFieldIP

end CslibFrontier.Probability
