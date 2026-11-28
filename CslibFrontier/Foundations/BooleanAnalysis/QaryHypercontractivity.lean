module

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.OneAddRpow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Analysis and Hypercontractivity on `ZMod q` Cubes

This module develops finite Fourier analysis, the `q`-ary noise operator `T_ρ`, `(p, 2)`
hypercontractivity, and level-`h` Fourier `L²` tail bounds for complex-valued functions on finite
product groups `ι → ZMod q` (`q ≥ 2`).

Single-coordinate hypercontractivity is proved via second-derivative convexity of `t ↦ t^p` on
`[0, q]` for `1 < p < 2`, and lifted to product domains `Fin n → ZMod q` by Minkowski
tensorization. As an application, bounded functions supported on a subset `B ⊆ (Fin n → ZMod q)` of
density at least `q^{-b}` satisfy an explicit level-`h` Fourier `L²` tail inequality for
`1 ≤ h ≤ 4 b`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.zmodChar`, `qChar`: additive characters on `ZMod q`
  and `ι → ZMod q`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff`, `hammingWeight`, `conv`: Fourier
  coefficients, Hamming weight, and group convolution on `ι → ZMod q`.
* `CslibFrontier.Foundations.BooleanAnalysis.expLpNorm`, `noiseOp`, `noiseOpReal`: normalized
  expectation `Lᵖ` norm and `q`-ary noise operator.
* `CslibFrontier.Foundations.BooleanAnalysis.qaryHyperConst`: explicit `q`-dependent constant
  `8 e^{1/4} q log q` for the level-`h` Fourier tail bound.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.fourier_inversion`, `parseval`, `parseval_indicator`:
  Fourier inversion and Parseval's identity over `ι → ZMod q`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff_conv`, `fourierCoeff_mul`: convolution
  and pointwise-product Fourier identities.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff_noiseOp`, `expLpNorm_two_noiseOp_sq`:
  spectral diagonalization of `T_ρ` by Hamming weight.
* `CslibFrontier.Foundations.BooleanAnalysis.qary_hypercontractivity`: `(p, 2)` hypercontractivity
  `‖T_ρ f‖_{L²} ≤ ‖f‖_{Lᵖ}` for `q ≥ 2`, `1 < p < 2`, and
  `0 ≤ ρ ≤ √(p - 1) · q^{(p - 2) / 2}`.
* `CslibFrontier.Foundations.BooleanAnalysis.qary_level_fourier_tail`: level-`h` Fourier `L²`
  energy bound for bounded functions of density at least `q^{-b}`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset
open scoped BigOperators

section FourierChars

variable {ι : Type*} [Fintype ι]

/-- Single-coordinate additive character `ω^{a · b} ∈ ℂ` on `ZMod q`. -/
@[expose] noncomputable def zmodChar (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ((AddChar.zmod q a b : Circle) : ℂ)

lemma zmodChar_zero_left (q : ℕ) [NeZero q] (b : ZMod q) : zmodChar q 0 b = 1 := by
  simp [zmodChar, AddChar.zmod_zero]

lemma zmodChar_zero_right (q : ℕ) [NeZero q] (a : ZMod q) : zmodChar q a 0 = 1 := by
  simp [zmodChar]

lemma zmodChar_add_left (q : ℕ) [NeZero q] (a₁ a₂ b : ZMod q) :
    zmodChar q (a₁ + a₂) b = zmodChar q a₁ b * zmodChar q a₂ b := by
  simp [zmodChar, AddChar.zmod_add]

lemma zmodChar_add_right (q : ℕ) [NeZero q] (a b₁ b₂ : ZMod q) :
    zmodChar q a (b₁ + b₂) = zmodChar q a b₁ * zmodChar q a b₂ := by
  simp [zmodChar, AddChar.map_add_eq_mul]

lemma norm_zmodChar (q : ℕ) [NeZero q] (a b : ZMod q) : ‖zmodChar q a b‖ = 1 := by
  simp [zmodChar]

private lemma circle_coe_inv_eq_star (z : Circle) : ((z⁻¹ : Circle) : ℂ) = star (z : ℂ) := by
  have h1 : (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have h2 : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hne : (z : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma zmodChar_neg_left (q : ℕ) [NeZero q] (a b : ZMod q) :
    zmodChar q (-a) b = star (zmodChar q a b) := by
  have hmul : AddChar.zmod q (-a) b * AddChar.zmod q a b = 1 := by
    have := congrArg (fun χ : AddChar (ZMod q) Circle => χ b) (AddChar.zmod_add (-a) a)
    rw [neg_add_cancel, AddChar.zmod_zero] at this
    simpa using this.symm
  have hinv : AddChar.zmod q (-a) b = (AddChar.zmod q a b)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [zmodChar, hinv, circle_coe_inv_eq_star, zmodChar]

lemma zmodChar_neg_right (q : ℕ) [NeZero q] (a b : ZMod q) :
    zmodChar q a (-b) = star (zmodChar q a b) := by
  have hmul : AddChar.zmod q a (-b) * AddChar.zmod q a b = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hinv : AddChar.zmod q a (-b) = (AddChar.zmod q a b)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [zmodChar, hinv, circle_coe_inv_eq_star, zmodChar]

lemma zmodChar_comm (q : ℕ) [NeZero q] (a b : ZMod q) : zmodChar q a b = zmodChar q b a := by
  simp only [zmodChar]
  congr 1
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast, mul_comm (x : ℝ) (y : ℝ)]

lemma sum_zmodChar_right (q : ℕ) [NeZero q] (a : ZMod q) :
    ∑ b : ZMod q, zmodChar q a b = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [zmodChar_zero_left]
  · simp only [ha, ↓reduceIte]
    have hne_char : AddChar.zmod q a ≠ 1 := by
      intro h
      have h0 : AddChar.zmod q a = AddChar.zmod q 0 := by simpa [AddChar.zmod_zero] using h
      exact ha (AddChar.zmod_injective h0)
    have hex : ∃ c : ZMod q, zmodChar q a c ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne_char
      ext c
      simpa [zmodChar] using hall c
    obtain ⟨c, hc⟩ := hex
    have hshift : zmodChar q a c * ∑ b : ZMod q, zmodChar q a b = ∑ b : ZMod q, zmodChar q a b := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft c) _ _ fun b => ?_
      simp [zmodChar_add_right]
    have hmul0 : (zmodChar q a c - 1) * ∑ b : ZMod q, zmodChar q a b = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hc)

/-- Product additive character `ω^{uᵀ x}` on `ι → ZMod q`. -/
@[expose] noncomputable def qChar (q : ℕ) [NeZero q] (u x : ι → ZMod q) : ℂ :=
  ∏ i : ι, zmodChar q (u i) (x i)

lemma qChar_zero_left (q : ℕ) [NeZero q] (x : ι → ZMod q) : qChar q 0 x = 1 := by
  simp [qChar, zmodChar_zero_left]

lemma qChar_zero_right (q : ℕ) [NeZero q] (u : ι → ZMod q) : qChar q u 0 = 1 := by
  simp [qChar, zmodChar_zero_right]

lemma qChar_add_left (q : ℕ) [NeZero q] (u v x : ι → ZMod q) :
    qChar q (u + v) x = qChar q u x * qChar q v x := by
  simp only [qChar, Pi.add_apply, zmodChar_add_left, Finset.prod_mul_distrib]

lemma qChar_add_right (q : ℕ) [NeZero q] (u x y : ι → ZMod q) :
    qChar q u (x + y) = qChar q u x * qChar q u y := by
  simp only [qChar, Pi.add_apply, zmodChar_add_right, Finset.prod_mul_distrib]

lemma qChar_neg_left (q : ℕ) [NeZero q] (u x : ι → ZMod q) :
    qChar q (-u) x = star (qChar q u x) := by
  simp only [qChar, Pi.neg_apply, star_prod, zmodChar_neg_left]

lemma qChar_neg_right (q : ℕ) [NeZero q] (u x : ι → ZMod q) :
    qChar q u (-x) = star (qChar q u x) := by
  simp only [qChar, Pi.neg_apply, star_prod, zmodChar_neg_right]

lemma norm_qChar (q : ℕ) [NeZero q] (u x : ι → ZMod q) : ‖qChar q u x‖ = 1 := by
  simp only [qChar, norm_prod, norm_zmodChar, Finset.prod_const_one]

lemma qChar_comm (q : ℕ) [NeZero q] (u x : ι → ZMod q) : qChar q u x = qChar q x u := by
  simp only [qChar]
  exact Finset.prod_congr rfl fun i _ => zmodChar_comm q (u i) (x i)

end FourierChars

section FourierTransform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_qChar_right (q : ℕ) [NeZero q] (u : ι → ZMod q) :
    ∑ x : ι → ZMod q, qChar q u x = if u = 0 then (q ^ Fintype.card ι : ℂ) else 0 := by
  have hprod : ∑ x : ι → ZMod q, qChar q u x =
      ∏ i : ι, ∑ a : ZMod q, zmodChar q (u i) a := by
    simpa [qChar] using (Fintype.prod_sum (fun i (a : ZMod q) => zmodChar q (u i) a)).symm
  rw [hprod]
  simp_rw [sum_zmodChar_right]
  by_cases hu : u = 0
  · subst hu
    simp
  · simp only [hu, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    simp only [Pi.zero_apply] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sum_qChar_left (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    ∑ u : ι → ZMod q, qChar q u x = if x = 0 then (q ^ Fintype.card ι : ℂ) else 0 := by
  simp_rw [qChar_comm q _ x]
  exact sum_qChar_right q x

/-- Normalized Fourier coefficient `f̂(u) = q^{-|ι|} ∑_a f(a) \overline{ω^{uᵀ a}}` on
`ι → ZMod q`. -/
@[expose] noncomputable def fourierCoeff {q : ℕ} [NeZero q] (f : (ι → ZMod q) → ℂ)
    (u : ι → ZMod q) : ℂ :=
  ((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ a : ι → ZMod q, f a * star (qChar q u a)

/-- Hamming weight `‖u‖₀ = |{i | u i ≠ 0}|`. -/
@[expose] def hammingWeight {q : ℕ} (u : ι → ZMod q) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ 0).card

/-- Fourier inversion formula `f(a) = ∑_u f̂(u) ω^{uᵀ a}` on `ι → ZMod q`. -/
theorem fourier_inversion {q : ℕ} [NeZero q] (f : (ι → ZMod q) → ℂ) (a : ι → ZMod q) :
    f a = ∑ u : ι → ZMod q, fourierCoeff f u * qChar q u a := by
  have hq : ((q : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp only [fourierCoeff, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ι → ZMod q,
      ∑ u : ι → ZMod q, f x * (star (qChar q u x) * qChar q u a) =
        f x * if a - x = 0 then (q ^ Fintype.card ι : ℂ) else 0 := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    have heq : ∀ u : ι → ZMod q, star (qChar q u x) * qChar q u a = qChar q u (a - x) := by
      intro u
      rw [← qChar_neg_right, mul_comm, ← qChar_add_right, sub_eq_add_neg]
    simp_rw [heq]
    exact sum_qChar_left q (a - x)
  simp_rw [hinner]
  rw [Finset.sum_eq_single a]
  · simp only [sub_self, ↓reduceIte]
    field_simp [hq]
  · intro x _ hxa
    have : a - x ≠ 0 := sub_ne_zero.mpr hxa.symm
    simp [this]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Parseval's identity on `ι → ZMod q`. -/
theorem parseval {q : ℕ} [NeZero q] (f : (ι → ZMod q) → ℂ) :
    ∑ a : ι → ZMod q, ‖f a‖ ^ 2 =
      (q : ℝ) ^ Fintype.card ι * ∑ u : ι → ZMod q, ‖fourierCoeff f u‖ ^ 2 := by
  have hq : ((q : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hC : (∑ a : ι → ZMod q, (f a * star (f a))) =
      ((q : ℂ) ^ Fintype.card ι) *
        ∑ u : ι → ZMod q, (fourierCoeff f u * star (fourierCoeff f u)) := by
    have h1 : ∀ u : ι → ZMod q,
        fourierCoeff f u * star (fourierCoeff f u) =
          (((q : ℂ) ^ Fintype.card ι)⁻¹ * ((q : ℂ) ^ Fintype.card ι)⁻¹) *
            ∑ a : ι → ZMod q, ∑ b : ι → ZMod q,
              f a * star (f b) * qChar q u (b - a) := by
      intro u
      simp only [fourierCoeff, star_mul, star_inv₀, star_pow, Complex.star_def,
        Complex.conj_natCast, star_sum]
      calc (((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ a, f a * (starRingEnd ℂ) (qChar q u a)) *
            ((∑ b, (starRingEnd ℂ) ((starRingEnd ℂ) (qChar q u b)) * (starRingEnd ℂ) (f b)) *
              ((q : ℂ) ^ Fintype.card ι)⁻¹)
          = (((q : ℂ) ^ Fintype.card ι)⁻¹ * ((q : ℂ) ^ Fintype.card ι)⁻¹) *
              ((∑ a, f a * (starRingEnd ℂ) (qChar q u a)) *
               (∑ b, qChar q u b * (starRingEnd ℂ) (f b))) := by
            simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
            ring
        _ = (((q : ℂ) ^ Fintype.card ι)⁻¹ * ((q : ℂ) ^ Fintype.card ι)⁻¹) *
              ∑ a, ∑ b, (f a * (starRingEnd ℂ) (qChar q u a)) *
                (qChar q u b * (starRingEnd ℂ) (f b)) := by
            rw [Finset.sum_mul_sum]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hchar : (starRingEnd ℂ) (qChar q u a) * qChar q u b = qChar q u (b - a) := by
              change star (qChar q u a) * qChar q u b = qChar q u (b - a)
              rw [← qChar_neg_right, mul_comm, ← qChar_add_right, sub_eq_add_neg]
            rw [← hchar]
            ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        ∑ a : ι → ZMod q, ∑ u : ι → ZMod q, ∑ b : ι → ZMod q,
          f a * star (f b) * qChar q u (b - a) =
        ∑ a : ι → ZMod q, ∑ b : ι → ZMod q,
          f a * star (f b) * ∑ u : ι → ZMod q, qChar q u (b - a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hcoll : ∀ a : ι → ZMod q,
        ∑ b : ι → ZMod q, f a * star (f b) * ∑ u : ι → ZMod q, qChar q u (b - a) =
          f a * star (f a) * ((q : ℂ) ^ Fintype.card ι) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp only [sub_self, sum_qChar_left, ↓reduceIte]
      · intro b _ hba
        rw [sum_qChar_left]
        have : b - a ≠ 0 := sub_ne_zero.mpr hba
        simp [this]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    simp_rw [hcoll, ← Finset.sum_mul]
    field_simp [hq]
  have hreal := congrArg Complex.re hC
  have hnorm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpowC : ((q : ℂ) ^ Fintype.card ι) = (((q : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpowC] at hreal
  simp only [Complex.re_sum, hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hreal
  exact hreal

/-- Parseval identity for the indicator function of `B ⊆ (ι → ZMod q)`. -/
theorem parseval_indicator {q : ℕ} [NeZero q] (B : Finset (ι → ZMod q)) :
    ∑ u : ι → ZMod q,
        ‖fourierCoeff (fun x => if x ∈ B then (1 : ℂ) else 0) u‖ ^ 2 =
      (B.card : ℝ) / (q : ℝ) ^ Fintype.card ι := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have hp := parseval (q := q) (fun x : ι → ZMod q => if x ∈ B then (1 : ℂ) else 0)
  have hlhs : ∑ a : ι → ZMod q, ‖if a ∈ B then (1 : ℂ) else 0‖ ^ 2 = (B.card : ℝ) := by
    have : ∀ a : ι → ZMod q, ‖if a ∈ B then (1 : ℂ) else 0‖ ^ 2 = if a ∈ B then (1 : ℝ) else 0 := by
      intro a; split_ifs <;> simp
    simp_rw [this]
    simp
  rw [hlhs] at hp
  exact (eq_div_iff hqpos.ne').mpr (by linarith)

/-- Group convolution `(f ⋆ g)(a) = ∑_v f(v) g(a - v)` on `ι → ZMod q`. -/
@[expose] def conv {q : ℕ} [NeZero q] (f g : (ι → ZMod q) → ℂ) (a : ι → ZMod q) : ℂ :=
  ∑ v : ι → ZMod q, f v * g (a - v)

/-- Convolution theorem on `ι → ZMod q`: `(f ⋆ g)^(u) = q^{|ι|} · f̂(u) · ĝ(u)`. -/
theorem fourierCoeff_conv {q : ℕ} [NeZero q] (f g : (ι → ZMod q) → ℂ) (u : ι → ZMod q) :
    fourierCoeff (conv f g) u =
      ((q : ℂ) ^ Fintype.card ι) * fourierCoeff f u * fourierCoeff g u := by
  have hq : ((q : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  simp only [fourierCoeff, conv]
  have h1 : ∑ a : ι → ZMod q, (∑ v : ι → ZMod q, f v * g (a - v)) * star (qChar q u a) =
      (∑ v : ι → ZMod q, f v * star (qChar q u v)) *
        (∑ b : ι → ZMod q, g b * star (qChar q u b)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight v) _ _ fun a => ?_
    simp only [Equiv.subRight_apply]
    have hchar : star (qChar q u a) = star (qChar q u v) * star (qChar q u (a - v)) := by
      rw [← star_mul, mul_comm (qChar q u (a - v)), ← qChar_add_right, add_sub_cancel]
    rw [hchar]
    ring
  rw [h1]
  field_simp [hq]

/-- Fourier transform of a pointwise product equals the convolution of Fourier transforms. -/
theorem fourierCoeff_mul {q : ℕ} [NeZero q] (f g : (ι → ZMod q) → ℂ) (u : ι → ZMod q) :
    fourierCoeff (fun a => f a * g a) u =
      ∑ u' : ι → ZMod q, fourierCoeff f u' * fourierCoeff g (u - u') := by
  simp only [fourierCoeff]
  have h1 : ∀ a : ι → ZMod q,
      f a * g a * star (qChar q u a) =
        ∑ u' : ι → ZMod q, fourierCoeff f u' * (g a * star (qChar q (u - u') a)) := by
    intro a
    conv_lhs => rw [fourier_inversion f a]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have hchar : qChar q u' a * star (qChar q u a) = star (qChar q (u - u') a) := by
      rw [← qChar_neg_left, ← qChar_neg_left, ← qChar_add_left, neg_sub, sub_eq_add_neg, add_comm]
    calc fourierCoeff f u' * qChar q u' a * g a * star (qChar q u a)
        = fourierCoeff f u' * g a * (qChar q u' a * star (qChar q u a)) := by ring
      _ = fourierCoeff f u' * (g a * star (qChar q (u - u') a)) := by rw [hchar]; ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [← Finset.mul_sum]
  simp only [fourierCoeff]
  ring

/-- Fourier coefficient of a character-modulated function `x ↦ f x · ω^{vᵀ x}`. -/
lemma fourierCoeff_mul_qChar {q : ℕ} [NeZero q] (f : (ι → ZMod q) → ℂ)
    (v u : ι → ZMod q) :
    fourierCoeff (fun x => f x * qChar q v x) u = fourierCoeff f (u - v) := by
  simp only [fourierCoeff]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hchar : qChar q v a * star (qChar q u a) = star (qChar q (u - v) a) := by
    rw [← qChar_neg_left, ← qChar_neg_left, ← qChar_add_left, neg_sub, sub_eq_add_neg, add_comm]
  rw [mul_assoc, hchar]

/-- Expectation `Lᵖ` norm `(q^{-|ι|} ∑_x ‖f x‖^p)^{1/p}` on `ι → ZMod q`. -/
@[expose] noncomputable def expLpNorm {q : ℕ} [NeZero q] (p : ℝ) (f : (ι → ZMod q) → ℂ) : ℝ :=
  (((q : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod q, ‖f x‖ ^ p) ^ p⁻¹

/-- Spectral form of the `q`-ary noise operator `T_ρ f(x) = ∑_u f̂(u) ρ^{‖u‖₀} ω^{uᵀ x}`. -/
@[expose] noncomputable def noiseOp {q : ℕ} [NeZero q] (ρ : ℝ) (f : (ι → ZMod q) → ℂ)
    (x : ι → ZMod q) : ℂ :=
  ∑ u : ι → ZMod q, fourierCoeff f u * (ρ ^ hammingWeight u : ℂ) * qChar q u x

/-- Real-valued stochastic kernel form of the `q`-ary noise operator on `ι → ZMod q`. -/
@[expose] noncomputable def noiseOpReal {q : ℕ} [NeZero q] (ρ : ℝ) (f : (ι → ZMod q) → ℝ)
    (x : ι → ZMod q) : ℝ :=
  ∑ y : ι → ZMod q,
    (∏ i : ι, ((1 - ρ) / (q : ℝ) + if y i = x i then ρ else 0)) * f y

/-- Fourier coefficients of `T_ρ f` are `ρ^{‖u‖₀} f̂(u)`. -/
theorem fourierCoeff_noiseOp {q : ℕ} [NeZero q] (ρ : ℝ) (f : (ι → ZMod q) → ℂ)
    (u : ι → ZMod q) :
    fourierCoeff (noiseOp ρ f) u = fourierCoeff f u * (ρ ^ hammingWeight u : ℂ) := by
  have hq : ((q : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1 : ∑ a : ι → ZMod q, noiseOp ρ f a * star (qChar q u a) =
      ∑ w : ι → ZMod q, fourierCoeff f w * (ρ ^ hammingWeight w : ℂ) *
        ∑ a : ι → ZMod q, qChar q (w - u) a := by
    simp only [noiseOp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hchar : qChar q w a * star (qChar q u a) = qChar q (w - u) a := by
      rw [← qChar_neg_left, ← qChar_add_left, sub_eq_add_neg]
    rw [mul_assoc, hchar]
  rw [fourierCoeff, h1, Finset.sum_eq_single u]
  · simp only [sub_self, sum_qChar_right, ↓reduceIte]
    field_simp [hq]
  · intro w _ hwu
    rw [sum_qChar_right]
    have hne : w - u ≠ 0 := sub_ne_zero.mpr hwu
    simp [hne]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

/-- Expectation `L²` norm squared of `T_ρ f` equals `∑_u ρ^{2‖u‖₀} |f̂(u)|²`. -/
theorem expLpNorm_two_noiseOp_sq {q : ℕ} [NeZero q] (ρ : ℝ) (f : (ι → ZMod q) → ℂ) :
    expLpNorm 2 (noiseOp ρ f) ^ 2 =
      ∑ u : ι → ZMod q, ρ ^ (2 * hammingWeight u) * ‖fourierCoeff f u‖ ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have hnonneg : 0 ≤ ((q : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod q, ‖noiseOp ρ f x‖ ^ (2 : ℝ) :=
    mul_nonneg (inv_nonneg.mpr hqpos.le) (Finset.sum_nonneg fun _ _ => by positivity)
  rw [expLpNorm, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  have hp := parseval (q := q) (noiseOp ρ f)
  rw [hp, inv_mul_cancel_left₀ hqpos.ne']
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [fourierCoeff_noiseOp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← pow_mul, mul_comm (hammingWeight u) 2, pow_mul, sq_abs, ← pow_mul, mul_comm]

end FourierTransform

section Hypercontractivity

/-- Kernel representation of `noiseOp` on `ι → ZMod q`. -/
private lemma noiseOp_eq_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (ρ : ℝ) (f : (ι → ZMod q) → ℂ) (x : ι → ZMod q) :
    noiseOp ρ f x =
      ∑ y : ι → ZMod q,
        ((∏ i : ι, ((1 - ρ) / (q : ℝ) + if y i = x i then ρ else 0) : ℝ) : ℂ) * f y := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [noiseOp, fourierCoeff]
  have h1 : ∀ u : ι → ZMod q,
      (((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, f y * star (qChar q u y)) *
        (ρ ^ hammingWeight u : ℂ) * qChar q u x =
      ∑ y : ι → ZMod q, f y * (((q : ℂ) ^ Fintype.card ι)⁻¹ *
        ((ρ ^ hammingWeight u : ℂ) * qChar q u (x - y))) := by
    intro u
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hchar : star (qChar q u y) * qChar q u x = qChar q u (x - y) := by
      rw [← qChar_neg_right, mul_comm, ← qChar_add_right, sub_eq_add_neg]
    calc ((q : ℂ) ^ Fintype.card ι)⁻¹ * (f y * star (qChar q u y)) *
          (ρ ^ hammingWeight u : ℂ) * qChar q u x
        = f y * (((q : ℂ) ^ Fintype.card ι)⁻¹ * ((ρ ^ hammingWeight u : ℂ) *
            (star (qChar q u y) * qChar q u x))) := by ring
      _ = _ := by rw [hchar]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, mul_comm (f y)]
  congr 1
  rw [← Finset.mul_sum]
  have hprod :
      ∑ u : ι → ZMod q, (ρ ^ hammingWeight u : ℂ) * qChar q u (x - y) =
        ∏ i : ι, ∑ a : ZMod q,
          (if a = 0 then (1 : ℂ) else (ρ : ℂ)) * zmodChar q a (x i - y i) := by
    have hterm : ∀ u : ι → ZMod q,
        (ρ ^ hammingWeight u : ℂ) * qChar q u (x - y) =
          ∏ i : ι, (if u i = 0 then (1 : ℂ) else (ρ : ℂ)) *
            zmodChar q (u i) (x i - y i) := by
      intro u
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [hammingWeight, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun i (a : ZMod q) =>
      (if a = 0 then (1 : ℂ) else (ρ : ℂ)) * zmodChar q a (x i - y i)).symm
  rw [hprod]
  have hcoord : ∀ i : ι,
      ∑ a : ZMod q, (if a = 0 then (1 : ℂ) else (ρ : ℂ)) * zmodChar q a (x i - y i) =
        (1 - (ρ : ℂ)) + (ρ : ℂ) * (if y i = x i then (q : ℂ) else 0) := by
    intro i
    have hsplit : ∀ a : ZMod q,
        (if a = 0 then (1 : ℂ) else (ρ : ℂ)) * zmodChar q a (x i - y i) =
        (if a = 0 then (1 - (ρ : ℂ)) else 0) + (ρ : ℂ) * zmodChar q a (x i - y i) := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [zmodChar_zero_left]
      · simp [ha]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 2
    have hcomm : ∑ a : ZMod q, zmodChar q a (x i - y i) =
        ∑ a : ZMod q, zmodChar q (x i - y i) a :=
      Finset.sum_congr rfl fun a _ => zmodChar_comm q a (x i - y i)
    rw [hcomm, sum_zmodChar_right]
    by_cases hxy : y i = x i
    · simp [hxy]
    · simp [hxy, sub_ne_zero.mpr (Ne.symm hxy)]
  simp_rw [hcoord]
  have hpow_prod : ((q : ℂ) ^ Fintype.card ι)⁻¹ = ∏ _ : ι, ((q : ℂ))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
  rw [hpow_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  split_ifs with hxy
  · field_simp [hq]
  · field_simp [hq]; simp

/-- Pointwise dominance `‖T_ρ f(x)‖ ≤ T_ρ(|f|)(x)` for `0 ≤ ρ ≤ 1`. -/
private lemma norm_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → ZMod q) → ℂ) (x : ι → ZMod q) :
    ‖noiseOp ρ f x‖ ≤ noiseOpReal ρ (fun y => ‖f y‖) x := by
  rw [noiseOp_eq_kernel, noiseOpReal]
  calc ‖∑ y : ι → ZMod q,
        ((∏ i : ι, ((1 - ρ) / (q : ℝ) + if y i = x i then ρ else 0) : ℝ) : ℂ) * f y‖
      ≤ ∑ y : ι → ZMod q,
          ‖((∏ i : ι, ((1 - ρ) / (q : ℝ) + if y i = x i then ρ else 0) : ℝ) : ℂ) * f y‖ :=
        norm_sum_le _ _
    _ = ∑ y : ι → ZMod q,
          (∏ i : ι, ((1 - ρ) / (q : ℝ) + if y i = x i then ρ else 0)) * ‖f y‖ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
        refine Finset.prod_nonneg fun i _ => ?_
        have h1 : 0 ≤ (1 - ρ) / (q : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg q)
        split_ifs <;> linarith

/-- Elementary pointwise lower bound on `x^p` for `1 < p < 2` and `x ∈ [0, q]`. -/
private lemma rpow_ge_quad_on_Icc {p q x : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq : 1 ≤ q) (hx0 : 0 ≤ x) (hxq : x ≤ q) :
    1 + p * (x - 1) + p * (p - 1) / 2 * q ^ (p - 2) * (x - 1) ^ 2 ≤ x ^ p := by
  let c : ℝ := p * (p - 1) / 2 * q ^ (p - 2)
  let φ : ℝ → ℝ := fun t => t ^ p - (1 + p * (t - 1) + c * (t - 1) ^ 2)
  let φ' : ℝ → ℝ := fun t => p * t ^ (p - 1) - p - 2 * c * (t - 1)
  have hφ'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) q,
      HasDerivAt φ' (p * (p - 1) * t ^ (p - 2) - 2 * c) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ => p * s ^ (p - 1) - p) (p * (p - 1) * t ^ (p - 2)) t := by
      have hpow := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.1.ne')
      convert (hpow.const_mul p).sub_const p using 1
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    have hd2 : HasDerivAt (fun s : ℝ => 2 * c * (s - 1)) (2 * c) t := by
      simpa using ((hasDerivAt_id' t).sub_const (1 : ℝ)).const_mul (2 * c)
    exact hd1.sub hd2
  have hφ'_mono : MonotoneOn φ' (Set.Icc 0 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q) ?_ ?_ ?_
    · exact ((continuousOn_const.mul (Real.continuous_rpow_const (by linarith)).continuousOn).sub
        continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ'_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ'_deriv t ht).deriv]
      have hpow_le : q ^ (p - 2) ≤ t ^ (p - 2) :=
        Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le (by linarith)
      have h2c : 2 * c = p * (p - 1) * q ^ (p - 2) := by simp [c]; ring
      rw [h2c]
      have : 0 ≤ p * (p - 1) := by nlinarith
      nlinarith
  have hφ'_one : φ' 1 = 0 := by simp [φ']
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) q, HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')
    have h2 : HasDerivAt (fun s : ℝ => 1 + p * (s - 1) + c * (s - 1) ^ 2)
        (p + 2 * c * (t - 1)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + p * (s - 1)) p t := by
        simpa using (((hasDerivAt_id' t).sub_const (1 : ℝ)).const_mul p).const_add 1
      have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id' t).sub_const (1 : ℝ)
      have hp2 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t := by
        convert hsub.pow 2 using 1
        ring
      have hb : HasDerivAt (fun s : ℝ => c * (s - 1) ^ 2) (2 * c * (t - 1)) t := by
        convert hp2.const_mul c using 1
        ring
      exact ha.add hb
    convert h1.sub h2 using 1
    simp only [φ']; ring
  have hφ_cont : ContinuousOn φ (Set.Icc 0 q) := by
    exact (Real.continuous_rpow_const (by linarith)).continuousOn.sub
      ((continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hφ_one : φ 1 = 0 := by simp [φ]
  have hφ_nonneg : 0 ≤ φ x := by
    rcases le_total x 1 with hx1 | h1x
    · have hanti : AntitoneOn φ (Set.Icc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (hφ_cont.mono (Set.Icc_subset_Icc_right hq)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact (hφ_deriv t ⟨ht.1, ht.2.trans_le hq⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hφ_deriv t ⟨ht.1, ht.2.trans_le hq⟩).deriv]
          have hle := hφ'_mono ⟨ht.1.le, ht.2.le.trans hq⟩ ⟨zero_le_one, hq⟩ ht.2.le
          linarith
      have := hanti ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
      linarith
    · have hmono : MonotoneOn φ (Set.Icc 1 q) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 q)
          (hφ_cont.mono (Set.Icc_subset_Icc_left zero_le_one)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact (hφ_deriv t ⟨zero_lt_one.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hφ_deriv t ⟨zero_lt_one.trans ht.1, ht.2⟩).deriv]
          have hle := hφ'_mono ⟨zero_le_one, hq⟩ ⟨zero_le_one.trans ht.1.le, ht.2.le⟩ ht.1.le
          linarith
      have := hmono ⟨le_rfl, hq⟩ ⟨h1x, hxq⟩ h1x
      linarith
  simp only [φ, c] at hφ_nonneg
  linarith

/-- Single-coordinate `q`-ary `(p, 2)`-hypercontractivity for nonnegative functions. -/
private lemma noiseOpReal_one_coord_hyper {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ Real.sqrt (p - 1) * (q : ℝ) ^ ((p - 2) / 2))
    (f : ZMod q → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (((q : ℝ)⁻¹ * ∑ x : ZMod q,
        ((1 - ρ) * ((q : ℝ)⁻¹ * ∑ y : ZMod q, f y) + ρ * f x) ^ 2) ^ (1 / 2 : ℝ)) ≤
      ((q : ℝ)⁻¹ * ∑ x : ZMod q, f x ^ p) ^ p⁻¹ := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hp0 : 0 < p := by linarith
  set μ : ℝ := (q : ℝ)⁻¹ * ∑ y : ZMod q, f y
  have hμ0 : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr hqpos.le) (Finset.sum_nonneg fun a _ => hf a)
  have hlhs_expand :
      (q : ℝ)⁻¹ * ∑ x : ZMod q, ((1 - ρ) * μ + ρ * f x) ^ 2 =
        μ ^ 2 + ρ ^ 2 * ((q : ℝ)⁻¹ * ∑ x : ZMod q, (f x - μ) ^ 2) := by
    have hsum_f : ∑ x : ZMod q, f x = (q : ℝ) * μ := by
      simp [μ, mul_inv_cancel_left₀ hqpos.ne']
    have hsum_dev : ∑ x : ZMod q, (f x - μ) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_f, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, sub_self]
    have hexp1 : ∀ x : ZMod q, ((1 - ρ) * μ + ρ * f x) ^ 2 =
        μ ^ 2 + 2 * ρ * μ * (f x - μ) + ρ ^ 2 * (f x - μ) ^ 2 := by
      intro x; ring
    simp_rw [hexp1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dev, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hqpos.ne']
  rw [hlhs_expand]
  rcases hμ0.eq_or_lt with hμ_zero | hμ_pos
  · have hf0 : ∀ x : ZMod q, f x = 0 := by
      have hsum0 : ∑ y : ZMod q, f y = 0 := by
        have : (q : ℝ)⁻¹ * ∑ y : ZMod q, f y = 0 := hμ_zero.symm
        exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hqpos.ne')
      exact fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hf a)).mp hsum0 x (Finset.mem_univ x)
    simp [← hμ_zero, hf0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have hρ2 : ρ ^ 2 ≤ (p - 1) * (q : ℝ) ^ (p - 2) := by
      calc ρ ^ 2
          ≤ (Real.sqrt (p - 1) * (q : ℝ) ^ ((p - 2) / 2)) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
        _ = Real.sqrt (p - 1) ^ 2 * ((q : ℝ) ^ ((p - 2) / 2)) ^ 2 := mul_pow _ _ 2
        _ = (p - 1) * (q : ℝ) ^ (p - 2) := by
            rw [Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
            norm_num
    set var_norm : ℝ := (q : ℝ)⁻¹ * ∑ x : ZMod q, (f x / μ - 1) ^ 2
    have hvar0 : 0 ≤ var_norm := mul_nonneg (inv_nonneg.mpr hqpos.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hquad_sum :
        1 + p / 2 * (ρ ^ 2 * var_norm) ≤ (q : ℝ)⁻¹ * ∑ x : ZMod q, (f x / μ) ^ p := by
      have hterm : ∀ x : ZMod q,
          1 + p * (f x / μ - 1) + p * (p - 1) / 2 * (q : ℝ) ^ (p - 2) * (f x / μ - 1) ^ 2 ≤
            (f x / μ) ^ p := by
        intro x
        have hfx0 : 0 ≤ f x / μ := div_nonneg (hf x) hμ_pos.le
        have hfxq : f x / μ ≤ q := by
          rw [div_le_iff₀ hμ_pos]
          have hle : f x ≤ ∑ y : ZMod q, f y :=
            Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)
          have hqμ : (q : ℝ) * μ = ∑ y : ZMod q, f y := by
            simp [μ, mul_inv_cancel_left₀ hqpos.ne']
          linarith
        exact rpow_ge_quad_on_Icc hp1 hp2 hq1 hfx0 hfxq
      have havg : (q : ℝ)⁻¹ * ∑ x : ZMod q,
          (1 + p * (f x / μ - 1) + p * (p - 1) / 2 * (q : ℝ) ^ (p - 2) * (f x / μ - 1) ^ 2) ≤
          (q : ℝ)⁻¹ * ∑ x : ZMod q, (f x / μ) ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) (inv_nonneg.mpr hqpos.le)
      have hsum_dev : ∑ x : ZMod q, (f x / μ - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
        have hsum_f : ∑ x : ZMod q, f x = (q : ℝ) * μ := by
          simp [μ, mul_inv_cancel_left₀ hqpos.ne']
        rw [hsum_f, mul_div_cancel_right₀ _ hμ_pos.ne', sub_self]
      have hsimp :
          (q : ℝ)⁻¹ * ∑ x : ZMod q,
            (1 + p * (f x / μ - 1) + p * (p - 1) / 2 * (q : ℝ) ^ (p - 2) * (f x / μ - 1) ^ 2) =
          1 + p * (p - 1) / 2 * (q : ℝ) ^ (p - 2) * var_norm := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dev, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        simp only [var_norm]
        field_simp [hqpos.ne']
      rw [hsimp] at havg
      have hcmp : p / 2 * (ρ ^ 2 * var_norm) ≤ p * (p - 1) / 2 * (q : ℝ) ^ (p - 2) * var_norm := by
        have : p / 2 * (ρ ^ 2 * var_norm) = (p / 2 * var_norm) * ρ ^ 2 := by ring
        have h2 : p * (p - 1) / 2 * (q : ℝ) ^ (p - 2) * var_norm =
            (p / 2 * var_norm) * ((p - 1) * (q : ℝ) ^ (p - 2)) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
      linarith
    have hbern : (1 + ρ ^ 2 * var_norm) ^ (p / 2) ≤ 1 + p / 2 * (ρ ^ 2 * var_norm) := by
      have h0 : 0 ≤ ρ ^ 2 * var_norm := mul_nonneg (sq_nonneg ρ) hvar0
      simpa [mul_comm] using rpow_one_add_le_one_add_mul_self (s := ρ ^ 2 * var_norm)
        (by linarith) (p := p / 2) (by linarith) (by linarith)
    have hmain : (1 + ρ ^ 2 * var_norm) ^ (p / 2) ≤ (q : ℝ)⁻¹ * ∑ x : ZMod q, (f x / μ) ^ p :=
      hbern.trans hquad_sum
    have hpow := Real.rpow_le_rpow (by positivity) hmain (inv_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ρ ^ 2 * var_norm),
      show p / 2 * p⁻¹ = 1 / 2 by field_simp [hp0.ne']] at hpow
    have hscale_lhs :
        (μ ^ 2 + ρ ^ 2 * ((q : ℝ)⁻¹ * ∑ x : ZMod q, (f x - μ) ^ 2)) ^ (1 / 2 : ℝ) =
          μ * (1 + ρ ^ 2 * var_norm) ^ (1 / 2 : ℝ) := by
      have heq : μ ^ 2 + ρ ^ 2 * ((q : ℝ)⁻¹ * ∑ x : ZMod q, (f x - μ) ^ 2) =
          μ ^ 2 * (1 + ρ ^ 2 * var_norm) := by
        simp only [var_norm]
        have hdiv : ∀ x : ZMod q, (f x / μ - 1) ^ 2 = (f x - μ) ^ 2 / μ ^ 2 := by
          intro x; field_simp [hμ_pos.ne']
        simp_rw [hdiv, ← Finset.sum_div]
        field_simp [hμ_pos.ne']
      rw [heq, Real.mul_rpow (sq_nonneg μ) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hμ_pos.le]
      norm_num
    have hscale_rhs :
        ((q : ℝ)⁻¹ * ∑ x : ZMod q, f x ^ p) ^ p⁻¹ =
          μ * ((q : ℝ)⁻¹ * ∑ x : ZMod q, (f x / μ) ^ p) ^ p⁻¹ := by
      have heq : (q : ℝ)⁻¹ * ∑ x : ZMod q, f x ^ p =
          μ ^ p * ((q : ℝ)⁻¹ * ∑ x : ZMod q, (f x / μ) ^ p) := by
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Real.div_rpow (hf x) hμ_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hμ_pos p).ne']
      rw [heq, Real.mul_rpow (Real.rpow_nonneg hμ_pos.le p) (by
        exact mul_nonneg (inv_nonneg.mpr hqpos.le)
          (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (div_nonneg (hf x) hμ_pos.le) p)),
        ← Real.rpow_mul hμ_pos.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    rw [hscale_lhs, hscale_rhs]
    exact mul_le_mul_of_nonneg_left hpow hμ_pos.le

/-- Finite Minkowski inequality for nonnegative sums over a `Finset`. -/
private lemma lp_sum_le_of_nonneg {α β : Type*} [Fintype α]
    {r : ℝ} (hr : 1 ≤ r) (s : Finset β) (g : α → β → ℝ) (hg : ∀ a b, 0 ≤ g a b) :
    (∑ a : α, (∑ b ∈ s, g a b) ^ r) ^ r⁻¹ ≤ ∑ b ∈ s, (∑ a : α, g a b ^ r) ^ r⁻¹ := by
  classical
  have hr0 : 0 < r := by linarith
  induction s using Finset.induction with
  | empty =>
    simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
  | insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    have hadd := Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset α))
      (f := fun a => g a b₀) (g := fun a => ∑ b ∈ s, g a b) hr
      (fun a _ => hg a b₀) (fun a _ => Finset.sum_nonneg fun b _ => hg a b)
    simp only [one_div] at hadd
    exact hadd.trans (by gcongr)

/-- Minkowski inequality for finite averages. -/
private lemma minkowski_finset_avg {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {r : ℝ} (hr : 1 ≤ r) (g : α → β → ℝ) (hg : ∀ a b, 0 ≤ g a b) :
    ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g a b) ^ r) ^ r⁻¹ ≤
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a b ^ r) ^ r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hmink : (∑ a : α, (∑ b : β, g a b) ^ r) ^ r⁻¹ ≤
      ∑ b : β, (∑ a : α, g a b ^ r) ^ r⁻¹ :=
    lp_sum_le_of_nonneg hr Finset.univ g hg
  have hsum_nn : 0 ≤ ∑ a : α, (∑ b : β, g a b) ^ r :=
    Finset.sum_nonneg fun a _ => Real.rpow_nonneg (Finset.sum_nonneg fun b _ => hg a b) r
  have hβr_nn : 0 ≤ ((Fintype.card β : ℝ)⁻¹) ^ r := Real.rpow_nonneg (inv_nonneg.mpr hβ.le) r
  calc ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g a b) ^ r) ^ r⁻¹
      = ((Fintype.card α : ℝ)⁻¹) ^ r⁻¹ * ((Fintype.card β : ℝ)⁻¹ *
          (∑ a : α, (∑ b : β, g a b) ^ r) ^ r⁻¹) := by
        have hfactor : ∀ a : α,
            ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g a b) ^ r =
              ((Fintype.card β : ℝ)⁻¹) ^ r * (∑ b : β, g a b) ^ r := fun a =>
          Real.mul_rpow (inv_nonneg.mpr hβ.le) (Finset.sum_nonneg fun b _ => hg a b)
        simp_rw [hfactor, ← Finset.mul_sum]
        rw [Real.mul_rpow (inv_nonneg.mpr hα.le) (mul_nonneg hβr_nn hsum_nn),
          Real.mul_rpow hβr_nn hsum_nn,
          ← Real.rpow_mul (inv_nonneg.mpr hβ.le), mul_inv_cancel₀ hr0.ne', Real.rpow_one]
    _ ≤ ((Fintype.card α : ℝ)⁻¹) ^ r⁻¹ * ((Fintype.card β : ℝ)⁻¹ *
          ∑ b : β, (∑ a : α, g a b ^ r) ^ r⁻¹) := by
        gcongr
    _ = (Fintype.card β : ℝ)⁻¹ * ∑ b : β, ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a b ^ r) ^ r⁻¹ := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Real.mul_rpow (inv_nonneg.mpr hα.le)
          (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hg a b) r)]

/-- Tensorization of `q`-ary `(p, 2)`-hypercontractivity for nonnegative functions on
`Fin n → ZMod q`. -/
private lemma noiseOpReal_fin_hyper {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ Real.sqrt (p - 1) * (q : ℝ) ^ ((p - 2) / 2)) :
    ∀ n : ℕ, ∀ f : (Fin n → ZMod q) → ℝ, (∀ x, 0 ≤ f x) →
      (((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, noiseOpReal ρ f x ^ 2) ^ (1 / 2 : ℝ) ≤
        (((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, f x ^ p) ^ p⁻¹ := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hρ1 : ρ ≤ 1 := by
    have h1 : Real.sqrt (p - 1) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have h2 : (q : ℝ) ^ ((p - 2) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)
    nlinarith [Real.sqrt_nonneg (p - 1), Real.rpow_nonneg hqpos.le ((p - 2) / 2)]
  have hp0 : 0 < p := by linarith
  intro n
  induction n with
  | zero =>
    intro f hf
    have h0 : ∀ x : Fin 0 → ZMod q, noiseOpReal ρ f x = f x := by
      intro x
      simp only [noiseOpReal, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg f (Subsingleton.elim _ _)
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique]
    rw [h0, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hf _), ← Real.rpow_mul (hf _)]
    norm_num [hp0.ne']
  | succ n ih =>
    intro f hf
    let e0 : ZMod q × (Fin n → ZMod q) ≃ (Fin (n + 1) → ZMod q) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ZMod q)
    let G : ZMod q → (Fin n → ZMod q) → ℝ := fun a x' =>
      noiseOpReal ρ (fun y' => f (Fin.cons a y')) x'
    have hG_nonneg : ∀ a x', 0 ≤ G a x' := by
      intro a x'
      refine Finset.sum_nonneg fun y' _ => mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (hf _)
      have : 0 ≤ (1 - ρ) / (q : ℝ) := div_nonneg (by linarith) hqpos.le
      split_ifs <;> linarith
    have hsplit : ∀ a x',
        noiseOpReal ρ f (Fin.cons a x') =
          (1 - ρ) * ((q : ℝ)⁻¹ * ∑ b : ZMod q, G b x') + ρ * G a x' := by
      intro a x'
      rw [noiseOpReal]
      have hsum_e := Fintype.sum_equiv e0.symm
        (fun y => (∏ i : Fin (n + 1), ((1 - ρ) / (q : ℝ) +
          if y i = (Fin.cons a x' : Fin (n + 1) → ZMod q) i then ρ else 0)) * f y)
        (fun z : ZMod q × (Fin n → ZMod q) =>
          ((1 - ρ) / (q : ℝ) + if z.1 = a then ρ else 0) *
          ((∏ i : Fin n, ((1 - ρ) / (q : ℝ) + if z.2 i = x' i then ρ else 0)) *
            f (Fin.cons z.1 z.2)))
        (fun y => by
          have hy : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
          change (∏ i : Fin (n + 1), ((1 - ρ) / (q : ℝ) +
              if y i = (Fin.cons a x' : Fin (n + 1) → ZMod q) i then ρ else 0)) * f y =
            ((1 - ρ) / (q : ℝ) + if y 0 = a then ρ else 0) *
            ((∏ i : Fin n, ((1 - ρ) / (q : ℝ) + if Fin.tail y i = x' i then ρ else 0)) *
              f (Fin.cons (y 0) (Fin.tail y)))
          rw [Fin.prod_univ_succ, hy, mul_assoc]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
          rfl)
      rw [hsum_e, Fintype.sum_prod_type]
      have hpull : ∀ b : ZMod q,
          ∑ z₂ : Fin n → ZMod q,
            ((1 - ρ) / (q : ℝ) + if b = a then ρ else 0) *
              ((∏ i : Fin n, ((1 - ρ) / (q : ℝ) + if z₂ i = x' i then ρ else 0)) *
                f (Fin.cons b z₂)) =
          ((1 - ρ) / (q : ℝ) + if b = a then ρ else 0) * G b x' :=
        fun b => (Finset.mul_sum _ _ _).symm
      simp_rw [hpull]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ b : ZMod q, (1 - ρ) / (q : ℝ) * G b x' =
          (1 - ρ) * ((q : ℝ)⁻¹ * ∑ b : ZMod q, G b x') := by
        rw [← Finset.mul_sum]; ring
      have h2 : ∑ b : ZMod q, (if b = a then ρ else 0) * G b x' = ρ * G a x' := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [h1, h2]
    have hL2_split :
        ((q : ℝ) ^ (n + 1))⁻¹ * ∑ x : Fin (n + 1) → ZMod q, noiseOpReal ρ f x ^ 2 =
          ((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q,
            ((q : ℝ)⁻¹ * ∑ a : ZMod q,
              ((1 - ρ) * ((q : ℝ)⁻¹ * ∑ b : ZMod q, G b x') + ρ * G a x') ^ 2) := by
      have hsum_e := Fintype.sum_equiv e0.symm
        (fun x => noiseOpReal ρ f x ^ 2)
        (fun z : ZMod q × (Fin n → ZMod q) => noiseOpReal ρ f (Fin.cons z.1 z.2) ^ 2)
        (fun x => by
          change noiseOpReal ρ f x ^ 2 = noiseOpReal ρ f (Fin.cons (x 0) (Fin.tail x)) ^ 2
          rw [Fin.cons_self_tail])
      rw [hsum_e, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hsplit]
      rw [pow_succ, mul_inv, mul_assoc, Finset.mul_sum]
    have hLp_split :
        ((q : ℝ) ^ (n + 1))⁻¹ * ∑ x : Fin (n + 1) → ZMod q, f x ^ p =
          (q : ℝ)⁻¹ * ∑ a : ZMod q,
            (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q, f (Fin.cons a x') ^ p) := by
      have hsum_e := Fintype.sum_equiv e0.symm
        (fun x => f x ^ p)
        (fun z : ZMod q × (Fin n → ZMod q) => f (Fin.cons z.1 z.2) ^ p)
        (fun x => by
          change f x ^ p = f (Fin.cons (x 0) (Fin.tail x)) ^ p
          rw [Fin.cons_self_tail])
      rw [hsum_e, Fintype.sum_prod_type, pow_succ, mul_inv, mul_comm ((q : ℝ) ^ n)⁻¹, mul_assoc,
        Finset.mul_sum]
    rw [hL2_split, hLp_split]
    have hstep1 :
        (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q,
          ((q : ℝ)⁻¹ * ∑ a : ZMod q,
            ((1 - ρ) * ((q : ℝ)⁻¹ * ∑ b : ZMod q, G b x') + ρ * G a x') ^ 2)) ^ (1 / 2 : ℝ) ≤
        (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q,
          ((q : ℝ)⁻¹ * ∑ a : ZMod q, G a x' ^ p) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ => ?_) (by positivity)
      have hone := noiseOpReal_one_coord_hyper hq hp1 hp2 hρ0 hρ (fun a => G a x')
        (fun a => hG_nonneg a x')
      have hsq := pow_le_pow_left₀ (by positivity) hone 2
      have hGsum_nn : 0 ≤ (q : ℝ)⁻¹ * ∑ a : ZMod q, G a x' ^ p :=
        mul_nonneg (inv_nonneg.mpr hqpos.le)
          (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hG_nonneg a x') p)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul hGsum_nn] at hsq
      simpa only [Nat.cast_ofNat, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
        inv_mul_eq_div] using hsq
    have hstep2 :
        (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q,
          ((q : ℝ)⁻¹ * ∑ a : ZMod q, G a x' ^ p) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
        ((q : ℝ)⁻¹ * ∑ a : ZMod q,
          (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q, G a x' ^ 2) ^ (p / 2)) ^ p⁻¹ := by
      have hr : 1 ≤ 2 / p := (one_le_div hp0).mpr hp2.le
      have hmink := minkowski_finset_avg (α := Fin n → ZMod q) (β := ZMod q) hr
        (fun x' a => G a x' ^ p) (fun x' a => Real.rpow_nonneg (hG_nonneg a x') p)
      have hcardα : (Fintype.card (Fin n → ZMod q) : ℝ) = (q : ℝ) ^ n := by
        simp [ZMod.card]
      have hcardβ : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by simp [ZMod.card]
      rw [hcardα, hcardβ] at hmink
      have hrpow_inv : (2 / p)⁻¹ = p / 2 := by field_simp [hp0.ne']
      rw [hrpow_inv] at hmink
      have hpow_p : ∀ x' a, (G a x' ^ p) ^ (2 / p) = G a x' ^ 2 := by
        intro x' a
        rw [← Real.rpow_mul (hG_nonneg a x'), mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
      simp_rw [hpow_p] at hmink
      have hnn_lhs : 0 ≤ ((q : ℝ) ^ n)⁻¹ *
          ∑ x' : Fin n → ZMod q, ((q : ℝ)⁻¹ * ∑ a : ZMod q, G a x' ^ p) ^ (2 / p) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x' _ =>
          Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hqpos.le)
            (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hG_nonneg a x') p)) _)
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hnn_lhs _) hmink (inv_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul hnn_lhs, show p / 2 * p⁻¹ = 1 / 2 by field_simp [hp0.ne']] at hfinal
      exact hfinal
    have hstep3 :
        ((q : ℝ)⁻¹ * ∑ a : ZMod q,
          (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q, G a x' ^ 2) ^ (p / 2)) ^ p⁻¹ ≤
        ((q : ℝ)⁻¹ * ∑ a : ZMod q,
          (((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q, f (Fin.cons a x') ^ p)) ^ p⁻¹ := by
      refine Real.rpow_le_rpow (by positivity) ?_ (inv_nonneg.mpr hp0.le)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (inv_nonneg.mpr hqpos.le)
      have hih := ih (fun y' => f (Fin.cons a y')) (fun y' => hf _)
      have hnn_r : 0 ≤ ((q : ℝ) ^ n)⁻¹ * ∑ x' : Fin n → ZMod q, f (Fin.cons a x') ^ p :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hf _) p)
      have hp_pow := Real.rpow_le_rpow (by positivity) hih hp0.le
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hnn_r,
        inv_mul_cancel₀ hp0.ne', Real.rpow_one, show (1 / 2 : ℝ) * p = p / 2 by ring] at hp_pow
      exact hp_pow
    exact (hstep1.trans hstep2).trans hstep3

/-- `q`-ary `(p, 2)`-hypercontractivity: for every `q ≥ 2`, `1 < p < 2`,
`0 ≤ ρ ≤ √(p - 1) · q^{(p - 2) / 2}`, and `f : (Fin n → ZMod q) → ℂ`,
`‖T_ρ f‖_{L²} ≤ ‖f‖_{Lᵖ}` under normalized expectation norms. -/
theorem qary_hypercontractivity {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ Real.sqrt (p - 1) * (q : ℝ) ^ ((p - 2) / 2))
    (f : (Fin n → ZMod q) → ℂ) :
    expLpNorm 2 (noiseOp ρ f) ≤ expLpNorm p f := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hρ1 : ρ ≤ 1 := by
    have h1 : Real.sqrt (p - 1) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have h2 : (q : ℝ) ^ ((p - 2) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)
    nlinarith [Real.sqrt_nonneg (p - 1), Real.rpow_nonneg hqpos.le ((p - 2) / 2)]
  have hdom : expLpNorm 2 (noiseOp ρ f) ≤
      (((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q,
        noiseOpReal ρ (fun y => ‖f y‖) x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [expLpNorm, Fintype.card_fin]
    have h1 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [h1]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_noiseOp_le hρ0 hρ1 f x) 2
  refine hdom.trans ?_
  have hreal := noiseOpReal_fin_hyper hq hp1 hp2 hρ0 hρ n (fun y => ‖f y‖) (fun _ => norm_nonneg _)
  simpa only [expLpNorm, Fintype.card_fin] using hreal

/-- Explicit `q`-dependent constant `8 e^{1/4} q log q` for the level-`h` Fourier tail bound. -/
@[expose] noncomputable def qaryHyperConst (q : ℕ) : ℝ :=
  8 * Real.exp (1 / 4) * (q : ℝ) * Real.log q

/-- Level-`h` Fourier `L²` tail inequality on `Fin n → ZMod q`: for every `q ≥ 2`, bounded
`f : (Fin n → ZMod q) → ℂ` with `‖f x‖ ≤ 1` and support `B` of size `|B| ≥ q^n · q^{-b}`
(`b > 0`), every frequency shift `v`, and every `1 ≤ h ≤ 4 b`,
`(q^{2n} / |B|²) ∑_{‖u+v‖₀ = h} |f̂(u)|² ≤ (qaryHyperConst q · b / h)^h`. -/
theorem qary_level_fourier_tail {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    (f : (Fin n → ZMod q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {b : ℝ} (hb : 0 < b)
    (hB : (q : ℝ) ^ n * (q : ℝ) ^ (-b) ≤
      ((Finset.univ.filter fun x => f x ≠ 0).card : ℝ))
    (v : Fin n → ZMod q) {h : ℕ} (hh1 : 1 ≤ h) (hh4 : (h : ℝ) ≤ 4 * b) :
    let B := Finset.univ.filter fun x => f x ≠ 0
    ((q : ℝ) ^ (2 * n) / (B.card : ℝ) ^ 2) *
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod q => hammingWeight (u + v) = h),
        ‖fourierCoeff f u‖ ^ 2 ≤
      (qaryHyperConst q * b / (h : ℝ)) ^ h := by
  intro B
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq_ge : (1 / 2 : ℝ) < Real.log q := hlog2.trans_le (Real.log_le_log (by norm_num) hq2)
  have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  let g : (Fin n → ZMod q) → ℂ := fun x => f x * qChar q v x
  have hg_norm : ∀ x, ‖g x‖ = ‖f x‖ := by
    intro x; simp [g, norm_qChar]
  have hsum_eq :
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod q => hammingWeight (u + v) = h),
          ‖fourierCoeff f u‖ ^ 2 =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => hammingWeight w = h),
          ‖fourierCoeff g w‖ ^ 2 := by
    refine Finset.sum_bij (fun u _ => u + v) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
    · intro u₁ _ u₂ _ h12; exact add_right_cancel h12
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨w - v, by simp [hw], by simp⟩
    · intro u _
      have hhat := fourierCoeff_mul_qChar f v (u + v)
      simp only [add_sub_cancel_right] at hhat
      rw [hhat]
  rw [hsum_eq]
  set p : ℝ := 1 + (h : ℝ) / (8 * b * Real.log q)
  have hp_sub : p - 1 = (h : ℝ) / (8 * b * Real.log q) := by simp [p]
  have hp1 : 1 < p := by
    have : 0 < (h : ℝ) / (8 * b * Real.log q) := by positivity
    linarith
  have hp2 : p < 2 := by
    have hden : (h : ℝ) < 8 * b * Real.log q := by nlinarith
    have : (h : ℝ) / (8 * b * Real.log q) < 1 := (div_lt_one (by positivity)).mpr hden
    linarith
  set ρ : ℝ := Real.sqrt (p - 1) * (q : ℝ) ^ ((p - 2) / 2)
  have hρpos : 0 < ρ := by
    have : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hρ2 : ρ ^ 2 = (p - 1) * (q : ℝ) ^ (p - 2) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    norm_num
  have hhyp := qary_hypercontractivity hq hp1 hp2 hρpos.le le_rfl g
  have hhyp_sq : expLpNorm 2 (noiseOp ρ g) ^ 2 ≤ expLpNorm p g ^ 2 :=
    pow_le_pow_left₀ (by rw [expLpNorm]; positivity) hhyp 2
  rw [expLpNorm_two_noiseOp_sq] at hhyp_sq
  have hLp_le : expLpNorm p g ^ 2 ≤ ((B.card : ℝ) / (q : ℝ) ^ n) ^ (2 / p) := by
    have hsum_le : ∑ x : Fin n → ZMod q, ‖g x‖ ^ p ≤ (B.card : ℝ) := by
      have hterm : ∀ x : Fin n → ZMod q, ‖g x‖ ^ p ≤ if x ∈ B then (1 : ℝ) else 0 := by
        intro x
        rw [hg_norm x]
        by_cases hx : f x = 0
        · have hxB : x ∉ B := by simp [B, hx]
          simp [hxB, hx, Real.zero_rpow (by linarith : p ≠ 0)]
        · have hxB : x ∈ B := by simp [B, hx]
          simp only [hxB, ↓reduceIte]
          exact Real.rpow_le_one (norm_nonneg _) (hf x) (by linarith)
      exact (Finset.sum_le_sum fun x _ => hterm x).trans_eq (by simp)
    rw [expLpNorm, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h2p : p⁻¹ * (2 : ℕ) = 2 / p := by ring
    rw [h2p, div_eq_inv_mul (B.card : ℝ)]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((q : ℝ) ^ n)⁻¹))
      (by positivity)
  have hlevel :
      ρ ^ (2 * h) * ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => hammingWeight w = h),
          ‖fourierCoeff g w‖ ^ 2 ≤
        ((B.card : ℝ) / (q : ℝ) ^ n) ^ (2 / p) := by
    calc ρ ^ (2 * h) * ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => hammingWeight w = h),
            ‖fourierCoeff g w‖ ^ 2
        = ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => hammingWeight w = h),
            ρ ^ (2 * hammingWeight w) * ‖fourierCoeff g w‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rw [hw]
      _ ≤ ∑ w : Fin n → ZMod q, ρ ^ (2 * hammingWeight w) * ‖fourierCoeff g w‖ ^ 2 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun w => by positivity
      _ ≤ ((B.card : ℝ) / (q : ℝ) ^ n) ^ (2 / p) := hhyp_sq.trans hLp_le
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hratio_pos : 0 < (q : ℝ) ^ n / (B.card : ℝ) := div_pos hqn_pos hBpos
  have hstep1 :
      ((q : ℝ) ^ (2 * n) / (B.card : ℝ) ^ 2) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q => hammingWeight w = h),
          ‖fourierCoeff g w‖ ^ 2 ≤
      (ρ ^ (2 * h))⁻¹ * ((q : ℝ) ^ n / (B.card : ℝ)) ^ (2 - 2 / p) := by
    have hdiv := (le_div_iff₀' (pow_pos hρpos (2 * h))).mpr hlevel
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (by positivity : 0 ≤ (q : ℝ) ^ (2 * n) / (B.card : ℝ) ^ 2)
    refine hmul.trans_eq ?_
    have hsq : (q : ℝ) ^ (2 * n) / (B.card : ℝ) ^ 2 = ((q : ℝ) ^ n / (B.card : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, div_pow, ← pow_mul, mul_comm]
    have hinv_rat : ((B.card : ℝ) / (q : ℝ) ^ n) ^ (2 / p) =
        ((q : ℝ) ^ n / (B.card : ℝ)) ^ (-(2 / p)) := by
      rw [← inv_div ((q : ℝ) ^ n) (B.card : ℝ), Real.inv_rpow hratio_pos.le,
        Real.rpow_neg hratio_pos.le]
    calc (q : ℝ) ^ (2 * n) / (B.card : ℝ) ^ 2 *
            (((B.card : ℝ) / (q : ℝ) ^ n) ^ (2 / p) / ρ ^ (2 * h))
        = (ρ ^ (2 * h))⁻¹ * (((q : ℝ) ^ n / (B.card : ℝ)) ^ (2 : ℝ) *
            ((q : ℝ) ^ n / (B.card : ℝ)) ^ (-(2 / p))) := by
            rw [← hsq, ← hinv_rat]; ring
      _ = (ρ ^ (2 * h))⁻¹ * ((q : ℝ) ^ n / (B.card : ℝ)) ^ (2 - 2 / p) := by
            rw [← Real.rpow_add hratio_pos, sub_eq_add_neg]
  have hqb_le : (q : ℝ) ^ n / (B.card : ℝ) ≤ (q : ℝ) ^ b := by
    rw [div_le_iff₀ hBpos]
    have hmul := mul_le_mul_of_nonneg_left hB (Real.rpow_pos_of_pos hqpos b).le
    rw [← mul_assoc, mul_comm ((q : ℝ) ^ b), mul_assoc, ← Real.rpow_add hqpos, add_neg_cancel,
      Real.rpow_zero, mul_one] at hmul
    linarith
  have h2sub : 0 ≤ 2 - 2 / p := by
    have : 2 / p ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hstep2 :
      (ρ ^ (2 * h))⁻¹ * ((q : ℝ) ^ n / (B.card : ℝ)) ^ (2 - 2 / p) ≤
        (ρ ^ (2 * h))⁻¹ * (q : ℝ) ^ ((2 - 2 / p) * b) := by
    gcongr
    calc ((q : ℝ) ^ n / (B.card : ℝ)) ^ (2 - 2 / p)
        ≤ ((q : ℝ) ^ b) ^ (2 - 2 / p) := Real.rpow_le_rpow hratio_pos.le hqb_le h2sub
      _ = (q : ℝ) ^ ((2 - 2 / p) * b) := by rw [← Real.rpow_mul hqpos.le, mul_comm]
  refine (hstep1.trans hstep2).trans ?_
  have hρ_inv : (ρ ^ (2 * h))⁻¹ ≤ ((q : ℝ) / (p - 1)) ^ h := by
    have hbase : ((q : ℝ) ^ (p - 2))⁻¹ ≤ (q : ℝ) := by
      rw [← Real.rpow_neg hqpos.le, neg_sub]
      calc (q : ℝ) ^ (2 - p) ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
        _ = q := Real.rpow_one _
    calc (ρ ^ (2 * h))⁻¹
        = ((p - 1) ^ h * ((q : ℝ) ^ (p - 2)) ^ h)⁻¹ := by rw [pow_mul, hρ2, mul_pow]
      _ = (((q : ℝ) ^ (p - 2))⁻¹) ^ h * ((p - 1) ^ h)⁻¹ := by rw [mul_inv, inv_pow, mul_comm]
      _ ≤ (q : ℝ) ^ h * ((p - 1) ^ h)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase h) (by positivity)
      _ = ((q : ℝ) / (p - 1)) ^ h := by rw [div_pow, div_eq_mul_inv]
  have hqb_exp : (q : ℝ) ^ ((2 - 2 / p) * b) ≤ (Real.exp (1 / 4)) ^ h := by
    have hexp_le : (2 - 2 / p) * b ≤ 2 * (p - 1) * b := by
      have h1 : 2 - 2 / p = 2 * (p - 1) / p := by field_simp [(by linarith : p ≠ 0)]
      rw [h1]
      have h2 : 2 * (p - 1) / p ≤ 2 * (p - 1) := div_le_self (by linarith) hp1.le
      nlinarith
    have hlog_eq : 2 * (p - 1) * b * Real.log q = (h : ℝ) / 4 := by
      rw [hp_sub]
      field_simp [hb.ne', hlogq.ne']
      ring
    rw [Real.rpow_def_of_pos hqpos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have : Real.log q * ((2 - 2 / p) * b) ≤ Real.log q * (2 * (p - 1) * b) :=
      mul_le_mul_of_nonneg_left hexp_le hlogq.le
    linarith
  calc (ρ ^ (2 * h))⁻¹ * (q : ℝ) ^ ((2 - 2 / p) * b)
      ≤ ((q : ℝ) / (p - 1)) ^ h * (Real.exp (1 / 4)) ^ h :=
        mul_le_mul hρ_inv hqb_exp (by positivity) (by positivity)
    _ = ((q : ℝ) / (p - 1) * Real.exp (1 / 4)) ^ h := (mul_pow _ _ h).symm
    _ = (qaryHyperConst q * b / (h : ℝ)) ^ h := by
        congr 1
        rw [hp_sub, qaryHyperConst]
        field_simp [hb.ne', hlogq.ne', hhpos.ne']

end Hypercontractivity

end CslibFrontier.Foundations.BooleanAnalysis
