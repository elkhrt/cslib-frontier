/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Rat.Cast.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Rational Polynomial-Time Arithmetic, Dyadic Truncation, and Sparse Evaluation

Provides verified multi-tape Turing-machine polynomial-time primitives over `GaussRat := ℚ × ℚ`:

* Arithmetic (`gaussRatAdd`, `gaussRatSub`, `gaussRatMul`, `gaussRatNormSq`), embedding into `ℂ`,
  and `@[fun_prop]` `ComputableInPolyTime` certificates.
* Dyadic truncation (`roundRat`, `roundGaussRat`) preventing intermediate expression swell during
  iterated arithmetic, with explicit bit-length bounds and additive error bounds.
* Rational list summation (`ratListSum_polyTime`) in polynomial time.
* Truncated binary-exponent powering (`approxGaussPow`) and sparse univariate polynomial
  evaluation (`approxSparseEval`) with additive error `≤ 2^(-L)` and polynomial bit-length bounds
  under unary exponent-growth hypotheses.
* Total `Decoder` instances `intBinDecoder`, `ratDecoder`, and `gaussRatDecoder`.
-/

public section

namespace CslibFrontier.GaussRatApprox

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Gaussian Rationals `ℚ[i]` -/

/-- Gaussian rational number `a + b * i` represented as `(a, b) : ℚ × ℚ`. -/
abbrev GaussRat := ℚ × ℚ

/-- Binary encoding of Gaussian rationals. -/
@[expose] def encGaussRat : GaussRat ↪ List Bool :=
  encPair encRat encRat

/-- Embed a Gaussian rational into `ℂ`. -/
@[expose] noncomputable def gaussRatToComplex (z : GaussRat) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- Addition on `GaussRat`. -/
@[expose] def gaussRatAdd (x y : GaussRat) : GaussRat :=
  (x.1 + y.1, x.2 + y.2)

/-- Subtraction on `GaussRat`. -/
@[expose] def gaussRatSub (x y : GaussRat) : GaussRat :=
  (x.1 - y.1, x.2 - y.2)

/-- Negation on `GaussRat`. -/
@[expose] def gaussRatNeg (x : GaussRat) : GaussRat :=
  (-x.1, -x.2)

/-- Complex conjugation on `GaussRat`. -/
@[expose] def gaussRatConj (x : GaussRat) : GaussRat :=
  (x.1, -x.2)

/-- Multiplication on `GaussRat`. -/
@[expose] def gaussRatMul (x y : GaussRat) : GaussRat :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Squared Euclidean norm on `GaussRat` as an exact rational number. -/
@[expose] def gaussRatNormSq (x : GaussRat) : ℚ :=
  x.1 * x.1 + x.2 * x.2

@[simp] theorem gaussRatToComplex_zero : gaussRatToComplex (0, 0) = 0 := by
  simp [gaussRatToComplex]

@[simp] theorem gaussRatToComplex_one : gaussRatToComplex (1, 0) = 1 := by
  simp [gaussRatToComplex]

@[simp] theorem gaussRatToComplex_add (x y : GaussRat) :
    gaussRatToComplex (gaussRatAdd x y) = gaussRatToComplex x + gaussRatToComplex y := by
  simp only [gaussRatToComplex, gaussRatAdd, Rat.cast_add]
  ring

@[simp] theorem gaussRatToComplex_sub (x y : GaussRat) :
    gaussRatToComplex (gaussRatSub x y) = gaussRatToComplex x - gaussRatToComplex y := by
  simp only [gaussRatToComplex, gaussRatSub, Rat.cast_sub]
  ring

@[simp] theorem gaussRatToComplex_neg (x : GaussRat) :
    gaussRatToComplex (gaussRatNeg x) = -gaussRatToComplex x := by
  simp only [gaussRatToComplex, gaussRatNeg, Rat.cast_neg]
  ring

@[simp] theorem gaussRatToComplex_conj (x : GaussRat) :
    gaussRatToComplex (gaussRatConj x) = star (gaussRatToComplex x) := by
  simp only [gaussRatToComplex, gaussRatConj, Rat.cast_neg, star_add, star_mul,
    Complex.star_def, Complex.conj_I, map_ratCast]
  ring

@[simp] theorem gaussRatToComplex_mul (x y : GaussRat) :
    gaussRatToComplex (gaussRatMul x y) = gaussRatToComplex x * gaussRatToComplex y := by
  simp only [gaussRatToComplex, gaussRatMul, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem gaussRatToComplex_normSq (x : GaussRat) :
    ((gaussRatNormSq x : ℚ) : ℝ) = ‖gaussRatToComplex x‖ ^ 2 := by
  have hre : (gaussRatToComplex x).re = (x.1 : ℝ) := by simp [gaussRatToComplex]
  have him : (gaussRatToComplex x).im = (x.2 : ℝ) := by simp [gaussRatToComplex]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  simp only [gaussRatNormSq, Rat.cast_add, Rat.cast_mul]

theorem abs_re_le_norm_gaussRat (x : GaussRat) :
    |(x.1 : ℝ)| ≤ ‖gaussRatToComplex x‖ := by
  have hre : (gaussRatToComplex x).re = (x.1 : ℝ) := by simp [gaussRatToComplex]
  simpa [hre] using Complex.abs_re_le_norm (gaussRatToComplex x)

theorem abs_im_le_norm_gaussRat (x : GaussRat) :
    |(x.2 : ℝ)| ≤ ‖gaussRatToComplex x‖ := by
  have him : (gaussRatToComplex x).im = (x.2 : ℝ) := by simp [gaussRatToComplex]
  simpa [him] using Complex.abs_im_le_norm (gaussRatToComplex x)

theorem norm_gaussRatToComplex_le (x : GaussRat) :
    ‖gaussRatToComplex x‖ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
  dsimp only [gaussRatToComplex]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one,
    show (x.1 : ℂ) = (((x.1 : ℝ) : ℂ)) by norm_cast,
    show (x.2 : ℂ) = (((x.2 : ℝ) : ℂ)) by norm_cast,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem gaussRatNormSq_nonneg (x : GaussRat) : 0 ≤ gaussRatNormSq x := by
  dsimp only [gaussRatNormSq]
  nlinarith

theorem gaussRatNormSq_pos_iff (x : GaussRat) : 0 < gaussRatNormSq x ↔ x ≠ (0, 0) := by
  constructor
  · intro h h0
    subst h0
    simp [gaussRatNormSq] at h
  · intro h
    refine lt_of_le_of_ne (gaussRatNormSq_nonneg x) (fun heq => h ?_)
    have hsq : x.1 * x.1 + x.2 * x.2 = 0 := heq.symm
    have h1 : x.1 * x.1 = 0 := by nlinarith
    have h2 : x.2 * x.2 = 0 := by nlinarith
    ext <;> simp [mul_self_eq_zero.mp h1, mul_self_eq_zero.mp h2]

/-! ### Polynomial-Time Certificates for `GaussRat` -/

@[fun_prop]
theorem gaussRatAdd_polyTime {α : Type} {input : α ↪ List Bool} {f g : α → GaussRat}
    (hf : ComputableInPolyTime f input encGaussRat)
    (hg : ComputableInPolyTime g input encGaussRat) :
    ComputableInPolyTime (fun a => gaussRatAdd (f a) (g a)) input encGaussRat := by
  unfold gaussRatAdd
  fun_prop

@[fun_prop]
theorem gaussRatSub_polyTime {α : Type} {input : α ↪ List Bool} {f g : α → GaussRat}
    (hf : ComputableInPolyTime f input encGaussRat)
    (hg : ComputableInPolyTime g input encGaussRat) :
    ComputableInPolyTime (fun a => gaussRatSub (f a) (g a)) input encGaussRat := by
  unfold gaussRatSub
  fun_prop

@[fun_prop]
theorem gaussRatNeg_polyTime {α : Type} {input : α ↪ List Bool} {f : α → GaussRat}
    (hf : ComputableInPolyTime f input encGaussRat) :
    ComputableInPolyTime (fun a => gaussRatNeg (f a)) input encGaussRat := by
  unfold gaussRatNeg
  fun_prop

@[fun_prop]
theorem gaussRatConj_polyTime {α : Type} {input : α ↪ List Bool} {f : α → GaussRat}
    (hf : ComputableInPolyTime f input encGaussRat) :
    ComputableInPolyTime (fun a => gaussRatConj (f a)) input encGaussRat := by
  unfold gaussRatConj
  fun_prop

@[fun_prop]
theorem gaussRatMul_polyTime {α : Type} {input : α ↪ List Bool} {f g : α → GaussRat}
    (hf : ComputableInPolyTime f input encGaussRat)
    (hg : ComputableInPolyTime g input encGaussRat) :
    ComputableInPolyTime (fun a => gaussRatMul (f a) (g a)) input encGaussRat := by
  unfold gaussRatMul
  fun_prop

@[fun_prop]
theorem gaussRatNormSq_polyTime {α : Type} {input : α ↪ List Bool} {f : α → GaussRat}
    (hf : ComputableInPolyTime f input encGaussRat) :
    ComputableInPolyTime (fun a => gaussRatNormSq (f a)) input encRat := by
  unfold gaussRatNormSq
  fun_prop

/-! ### Dyadic Truncation `roundRat` and `roundGaussRat` -/

/-- Round a rational `q` down to precision `2^(-B)` as `floor(q * 2^B) / 2^B`. -/
@[expose] def roundRat (q : ℚ) (B : ℕ) : ℚ :=
  ((q * ((2 ^ B : ℕ) : ℚ)).floor : ℚ) / ((2 ^ B : ℕ) : ℚ)

/-- Componentwise dyadic truncation on `GaussRat`. -/
@[expose] def roundGaussRat (z : GaussRat) (B : ℕ) : GaussRat :=
  (roundRat z.1 B, roundRat z.2 B)

@[fun_prop]
theorem roundRat_polyTime {α : Type} {input : α ↪ List Bool} {q : α → ℚ} {B : α → ℕ}
    (hq : ComputableInPolyTime q input encRat)
    (hB : ComputableInPolyTime B input encUnary) :
    ComputableInPolyTime (fun a => roundRat (q a) (B a)) input encRat := by
  unfold roundRat
  fun_prop

@[fun_prop]
theorem roundGaussRat_polyTime {α : Type} {input : α ↪ List Bool} {z : α → GaussRat} {B : α → ℕ}
    (hz : ComputableInPolyTime z input encGaussRat)
    (hB : ComputableInPolyTime B input encUnary) :
    ComputableInPolyTime (fun a => roundGaussRat (z a) (B a)) input encGaussRat := by
  unfold roundGaussRat
  fun_prop

theorem roundRat_sub_bounds (q : ℚ) (B : ℕ) :
    0 ≤ (q : ℝ) - ((roundRat q B : ℚ) : ℝ) ∧
      (q : ℝ) - ((roundRat q B : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hfloor := Int.floor_le ((q : ℝ) * (2 : ℝ) ^ B)
  have hlt := Int.lt_floor_add_one ((q : ℝ) * (2 : ℝ) ^ B)
  have hfl_eq : (q * ((2 ^ B : ℕ) : ℚ)).floor = Int.floor ((q : ℝ) * (2 : ℝ) ^ B) := by
    rw [eq_comm]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · exact_mod_cast show ((q * ((2 ^ B : ℕ) : ℚ)).floor : ℚ) ≤ q * ((2 ^ B : ℕ) : ℚ) from
        Rat.floor_le _
    · have hrat := Rat.lt_floor_add_one (q * ((2 ^ B : ℕ) : ℚ))
      push_cast at hrat
      exact_mod_cast hrat
  have hr : ((roundRat q B : ℚ) : ℝ) =
      (Int.floor ((q : ℝ) * (2 : ℝ) ^ B) : ℝ) / (2 : ℝ) ^ B := by
    simp only [roundRat, hfl_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    push_cast
    rfl
  rw [hr]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hpow_pos]
    exact hfloor
  · rw [zpow_neg, zpow_natCast, sub_le_iff_le_add, add_comm, inv_eq_one_div, ← add_div,
      le_div_iff₀ hpow_pos]
    exact hlt.le

theorem abs_sub_roundRat_le (q : ℚ) (B : ℕ) :
    |((roundRat q B : ℚ) : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  have ⟨h1, h2⟩ := roundRat_sub_bounds q B
  rw [abs_sub_comm, abs_of_nonneg h1]
  exact h2

private theorem floor_natAbs_mul_two_pow_le (q : ℚ) (B M : ℕ) (hq : |(q : ℝ)| ≤ (M : ℝ)) :
    (q * ((2 ^ B : ℕ) : ℚ)).floor.natAbs ≤ M * 2 ^ B := by
  obtain ⟨h1, h2⟩ := abs_le.mp hq
  have hpow_pos : (0 : ℚ) < ((2 ^ B : ℕ) : ℚ) := by positivity
  have h1' : -(M : ℚ) ≤ q := by exact_mod_cast h1
  have h2' : q ≤ (M : ℚ) := by exact_mod_cast h2
  have hmul1 : ((-(M * 2 ^ B : ℕ) : ℤ) : ℚ) ≤ q * ((2 ^ B : ℕ) : ℚ) := by
    have heq : ((-(M * 2 ^ B : ℕ) : ℤ) : ℚ) = -(M : ℚ) * ((2 ^ B : ℕ) : ℚ) := by
      push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h1' hpow_pos.le
  have hmul2 : q * ((2 ^ B : ℕ) : ℚ) ≤ ((M * 2 ^ B : ℕ) : ℚ) := by
    have heq : ((M * 2 ^ B : ℕ) : ℚ) = (M : ℚ) * ((2 ^ B : ℕ) : ℚ) := by push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2' hpow_pos.le
  have hf1 : -(M * 2 ^ B : ℕ) ≤ (q * ((2 ^ B : ℕ) : ℚ)).floor := Int.le_floor.mpr hmul1
  have hf2 : (q * ((2 ^ B : ℕ) : ℚ)).floor ≤ (M * 2 ^ B : ℕ) :=
    Int.floor_le_iff.mpr (lt_of_le_of_lt hmul2 (by exact_mod_cast Nat.lt_succ_self (M * 2 ^ B)))
  omega

theorem abs_roundRat_le_nat (q : ℚ) (B M : ℕ) (hq : |(q : ℝ)| ≤ (M : ℝ)) :
    |((roundRat q B : ℚ) : ℝ)| ≤ (M : ℝ) := by
  have habs := floor_natAbs_mul_two_pow_le q B M hq
  have hpow_pos : (0 : ℚ) < ((2 ^ B : ℕ) : ℚ) := by positivity
  have hfl : |((q * ((2 ^ B : ℕ) : ℚ)).floor : ℚ)| ≤ ((M * 2 ^ B : ℕ) : ℚ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast (by omega : -((M * 2 ^ B : ℕ) : ℤ) ≤ (q * ((2 ^ B : ℕ) : ℚ)).floor),
      by exact_mod_cast (by omega : (q * ((2 ^ B : ℕ) : ℚ)).floor ≤ ((M * 2 ^ B : ℕ) : ℤ))⟩
  have hr : |roundRat q B| ≤ (M : ℚ) := by
    dsimp only [roundRat]
    rw [abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
    calc |((q * ((2 ^ B : ℕ) : ℚ)).floor : ℚ)| ≤ ((M * 2 ^ B : ℕ) : ℚ) := hfl
      _ = (M : ℚ) * ((2 ^ B : ℕ) : ℚ) := by push_cast; ring
  exact_mod_cast hr

theorem length_encRoundRat_le (q : ℚ) (B M : ℕ) (hq : |(q : ℝ)| ≤ (M : ℝ)) :
    (encRat (roundRat q B)).length ≤ 2 * (M.size + B) + B + 6 := by
  have habs_fl := floor_natAbs_mul_two_pow_le q B M hq
  have hdivInt : roundRat q B =
      Rat.divInt (q * ((2 ^ B : ℕ) : ℚ)).floor ((2 ^ B : ℕ) : ℤ) := by
    rw [roundRat, Rat.divInt_eq_div]
    norm_cast
  have hb_ne : ((2 ^ B : ℕ) : ℤ) ≠ 0 := by positivity
  have hnum : (roundRat q B).num.natAbs ≤ M * 2 ^ B := by
    rw [hdivInt]
    exact (Rat.natAbs_num_divInt_le _ _ hb_ne).trans habs_fl
  have hden : (roundRat q B).den ≤ 2 ^ B := by
    rw [hdivInt]
    exact (Rat.den_divInt_le _ _ hb_ne).trans (by simp)
  have hlen := length_encRat_le (roundRat q B) hnum hden
  have hs1 : (M * 2 ^ B).size ≤ M.size + (2 ^ B).size := Nat.size_mul_le M (2 ^ B)
  have hs2 : (2 ^ B).size = B + 1 := Nat.size_pow
  omega

theorem norm_roundGaussRat_sub_le (z : GaussRat) (B : ℕ) :
    ‖gaussRatToComplex (roundGaussRat z B) - gaussRatToComplex z‖ ≤
      2 * (2 : ℝ) ^ (-(B : ℤ)) := by
  rw [← gaussRatToComplex_sub]
  refine (norm_gaussRatToComplex_le _).trans ?_
  dsimp only [gaussRatSub, roundGaussRat]
  push_cast
  have h1 := abs_sub_roundRat_le z.1 B
  have h2 := abs_sub_roundRat_le z.2 B
  linarith

theorem length_encRoundGaussRat_le (z : GaussRat) (B M : ℕ)
    (hz : ‖gaussRatToComplex z‖ ≤ (M : ℝ)) :
    (encGaussRat (roundGaussRat z B)).length ≤ 6 * (M.size + B) + 3 * B + 20 := by
  have h1 := length_encRoundRat_le z.1 B M ((abs_re_le_norm_gaussRat z).trans hz)
  have h2 := length_encRoundRat_le z.2 B M ((abs_im_le_norm_gaussRat z).trans hz)
  simp only [encGaussRat, length_encPair, roundGaussRat]
  omega

theorem length_encGaussRat_le (z : GaussRat) {M : ℕ}
    (h1 : z.1.num.natAbs ≤ M) (h2 : z.1.den ≤ M)
    (h3 : z.2.num.natAbs ≤ M) (h4 : z.2.den ≤ M) :
    (encGaussRat z).length ≤ 9 * M.size + 11 := by
  have ha := length_encRat_le z.1 h1 h2
  have hb := length_encRat_le z.2 h3 h4
  simp only [encGaussRat, length_encPair]
  omega

/-! ### Rational List Sums in Polynomial Time -/

/-- Sum a list of rational numbers in polynomial time. -/
theorem ratListSum_polyTime :
    ComputableInPolyTime (List.sum : List ℚ → ℚ) (encList encRat) encRat := by
  have heq : (List.sum : List ℚ → ℚ) = List.foldl (· + ·) 0 := by
    ext xs
    exact List.sum_eq_foldl
  rw [heq]
  have hstep :
      ComputableInPolyTime (fun p : ℚ × ℚ => p.1 + p.2) (encPair encRat encRat) encRat :=
    rat_add
  let inv (l : List ℚ) (pref : List ℚ) (acc : ℚ) : Prop :=
    acc.num.natAbs ≤ 2 ^ (pref.length * ((encList encRat l).length + 1) + 1) ∧
    acc.den ≤ 2 ^ (pref.length * ((encList encRat l).length + 1) + 1)
  have hfold := foldl_spec (encIn := encList encRat) (encA := encRat) (encB := encRat)
    (encL := encList encRat) (list := id) (init := fun _ => (0 : ℚ)) (step := (· + ·))
    id' (const 0) hstep inv
    (fun l => by simp [inv])
    (fun l pref acc x hpref hinv => by
      dsimp only [inv] at hinv ⊢
      have hx : x ∈ l := hpref.subset (by simp)
      have hx_len : (encRat x).length ≤ (encList encRat l).length :=
        length_le_encList_of_mem encRat hx
      have hx_num : x.num.natAbs < 2 ^ (encList encRat l).length :=
        (natAbs_num_lt_two_pow_length_encRat x).trans_le
          (Nat.pow_le_pow_right (by omega) hx_len)
      have hx_den : x.den < 2 ^ (encList encRat l).length :=
        (den_lt_two_pow_length_encRat x).trans_le
          (Nat.pow_le_pow_right (by omega) hx_len)
      have hden_pos : (acc + x).den ≤ acc.den * x.den := Rat.den_add_le acc x
      have hnum_le : (acc + x).num.natAbs ≤ acc.num.natAbs * x.den + x.num.natAbs * acc.den :=
        Rat.natAbs_num_add_le acc x
      have hexp : (pref ++ [x]).length * ((encList encRat l).length + 1) + 1 =
          (pref.length * ((encList encRat l).length + 1) + 1) +
            ((encList encRat l).length + 1) := by
        simp; ring
      rw [hexp, pow_add]
      constructor
      · have hm1 : acc.num.natAbs * x.den ≤
            2 ^ (pref.length * ((encList encRat l).length + 1) + 1) *
              2 ^ (encList encRat l).length :=
          Nat.mul_le_mul hinv.1 hx_den.le
        have hm2 : x.num.natAbs * acc.den ≤
            2 ^ (encList encRat l).length *
              2 ^ (pref.length * ((encList encRat l).length + 1) + 1) :=
          Nat.mul_le_mul hx_num.le hinv.2
        calc (acc + x).num.natAbs ≤ acc.num.natAbs * x.den + x.num.natAbs * acc.den := hnum_le
          _ ≤ 2 * (2 ^ (pref.length * ((encList encRat l).length + 1) + 1) *
              2 ^ (encList encRat l).length) := by linarith
          _ = 2 ^ (pref.length * ((encList encRat l).length + 1) + 1) *
              2 ^ ((encList encRat l).length + 1) := by rw [pow_succ]; ring
      · calc (acc + x).den ≤ acc.den * x.den := hden_pos
          _ ≤ 2 ^ (pref.length * ((encList encRat l).length + 1) + 1) *
              2 ^ ((encList encRat l).length + 1) :=
            Nat.mul_le_mul hinv.2 (hx_den.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
    (size := fun l => 3 * ((encList encRat l).length * ((encList encRat l).length + 1) + 2) + 10)
    (by
      have hlen : PolyBounded (fun x : List ℚ => (encList encRat x).length)
          (fun l : List ℚ => (encList encRat l).length) :=
        (id' (encIn := encList encRat)).polyBounded_length
      exact (PolyBounded.const 3 |>.mul
        ((hlen.mul (hlen.add (PolyBounded.const 1))).add (PolyBounded.const 2))).add
        (PolyBounded.const 10))
    (fun l pref acc hpref hinv => by
      have hplen : pref.length ≤ l.length := hpref.length_le
      have hllen : l.length ≤ (encList encRat l).length := length_le_length_encList encRat l
      have he : pref.length * ((encList encRat l).length + 1) + 1 ≤
          (encList encRat l).length * ((encList encRat l).length + 1) + 1 := by
        have := Nat.mul_le_mul_right ((encList encRat l).length + 1) (hplen.trans hllen)
        omega
      have hsz : (2 ^ (pref.length * ((encList encRat l).length + 1) + 1)).size ≤
          (encList encRat l).length * ((encList encRat l).length + 1) + 2 := by
        rw [Nat.size_pow]; omega
      have hrat := length_encRat_le acc hinv.1 hinv.2
      omega)
  exact hfold.1

@[fun_prop]
theorem ratListSum_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => (f a).sum) input encRat :=
  ratListSum_polyTime.comp hf

/-! ### Truncated Square-and-Multiply and Sparse Polynomial Evaluation -/

/-- One LSB-first binary exponentiation step with dyadic truncation to precision `2^(-B)`. -/
@[expose] def gaussPowStep (B : ℕ) (st : GaussRat × GaussRat) (b : Bool) : GaussRat × GaussRat :=
  (roundGaussRat (gaussRatMul st.1 st.1) B,
   if b then roundGaussRat (gaussRatMul st.2 st.1) B else st.2)

/-- Truncated binary-exponent power `x^d` evaluated over `d.bits` with dyadic precision `2^(-B)`. -/
@[expose] def approxGaussPow (x : GaussRat) (d B : ℕ) : GaussRat :=
  (d.bits.foldl (gaussPowStep B) (x, (1, 0))).2

/-- Truncated sparse polynomial evaluation `∑ (c, e) ∈ terms, c * x^e` at precision `2^(-B)`. -/
@[expose] def approxSparseEval (terms : List (GaussRat × ℕ)) (x : GaussRat) (B : ℕ) : GaussRat :=
  terms.foldl
    (fun acc t =>
      roundGaussRat (gaussRatAdd acc
        (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B)) B)
    (0, 0)

@[fun_prop]
theorem gaussPowStep_polyTime :
    ComputableInPolyTime (fun p : (ℕ × (GaussRat × GaussRat)) × Bool =>
      gaussPowStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair encGaussRat encGaussRat)) encBool)
      (encPair encGaussRat encGaussRat) := by
  unfold gaussPowStep
  fun_prop

private lemma ofBits_take_succ (l : List Bool) {i : ℕ} (hi : i < l.length) :
    ofBits (l.take (i + 1)) = ofBits (l.take i) + if l[i] then 2 ^ i else 0 := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨b, l⟩
    · simp at hi
    · cases b <;> simp [ofBits]
  | succ i ih =>
    rcases l with _ | ⟨b, l⟩
    · simp at hi
    · simp only [List.length_cons] at hi
      have htail := ih l (by omega)
      simp only [List.take_succ_cons, ofBits, List.foldr_cons, Nat.bit_val, List.getElem_cons_succ]
      rw [show (l.take (i + 1)).foldr Nat.bit 0 = ofBits (l.take (i + 1)) from rfl,
        show (l.take i).foldr Nat.bit 0 = ofBits (l.take i) from rfl, htail]
      by_cases hli : l[i] = true <;> simp [hli, pow_succ] ; ring

private lemma ofBits_take_le (l : List Bool) (i : ℕ) : ofBits (l.take i) ≤ ofBits l := by
  induction i generalizing l with
  | zero => simp [ofBits]
  | succ i ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [ofBits]
    · simp only [List.take_succ_cons, ofBits, List.foldr_cons, Nat.bit_val]
      have hsub := ih l
      change 2 * ofBits (l.take i) + b.toNat ≤ 2 * ofBits l + b.toNat
      omega

private lemma two_pow_lt_of_lt_size {d i : ℕ} (hi : i < d.bits.length) : 2 ^ i ≤ d := by
  rw [Nat.size_eq_bits_len] at hi
  exact Nat.not_lt.mp fun hlt => absurd (Nat.size_le.mpr hlt) (by omega)

/-- Power approximation and intermediate norm invariant along all bits of `approxGaussPow`. -/
theorem approxGaussPow_spec (x : GaussRat) (d B : ℕ)
    (hB : (3 : ℝ) ^ d.bits.length * (2 * (2 : ℝ) ^ (-(B : ℤ))) ≤ 1) :
    let z := gaussRatToComplex x
    let R := max 1 ‖z‖
    let δ := 2 * (2 : ℝ) ^ (-(B : ℤ))
    (∀ i ≤ d.bits.length,
      let st := (d.bits.take i).foldl (gaussPowStep B) (x, (1, 0))
      ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ ≤ ((3 : ℝ) ^ i - 1) * δ * R ^ (2 ^ i) ∧
      ‖gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))‖ ≤
        ((3 : ℝ) ^ i - 1) * δ * R ^ (ofBits (d.bits.take i))) ∧
    ‖gaussRatToComplex (approxGaussPow x d B) - z ^ d‖ ≤
      ((3 : ℝ) ^ d.bits.length - 1) * δ * R ^ d := by
  intro z R δ
  have hR1 : 1 ≤ R := le_max_left 1 ‖z‖
  have hzR : ‖z‖ ≤ R := le_max_right 1 ‖z‖
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hinv : ∀ i ≤ d.bits.length,
      let st := (d.bits.take i).foldl (gaussPowStep B) (x, (1, 0))
      ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ ≤ ((3 : ℝ) ^ i - 1) * δ * R ^ (2 ^ i) ∧
      ‖gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))‖ ≤
        ((3 : ℝ) ^ i - 1) * δ * R ^ (ofBits (d.bits.take i)) := by
    intro i hi
    induction i with
    | zero =>
      dsimp only [z]
      simp [ofBits]
    | succ i ih =>
      have hi' : i < d.bits.length := by omega
      obtain ⟨h1, h2⟩ := ih hi'.le
      set st := (d.bits.take i).foldl (gaussPowStep B) (x, (1, 0))
      set η := ((3 : ℝ) ^ i - 1) * δ
      have hη0 : 0 ≤ η := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hδ
      have hη1 : η ≤ 1 := by
        have h3pow : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ d.bits.length :=
          pow_le_pow_right₀ (by norm_num) hi'.le
        nlinarith [hB]
      have hA_ge1 : 1 ≤ R ^ (2 ^ i) := one_le_pow₀ hR1
      have hQ_ge1 : 1 ≤ R ^ (ofBits (d.bits.take i)) := one_le_pow₀ hR1
      have hzpow1 : ‖z ^ (2 ^ i)‖ ≤ R ^ (2 ^ i) := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hzR _
      have hzpow2 : ‖z ^ (ofBits (d.bits.take i))‖ ≤ R ^ (ofBits (d.bits.take i)) := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hzR _
      have hstep_η : 3 * η + δ ≤ ((3 : ℝ) ^ (i + 1) - 1) * δ := by
        dsimp only [η]
        rw [pow_succ']
        linarith
      rw [ofBits_take_succ d.bits hi', List.take_succ_eq_append_getElem hi',
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · dsimp only [gaussPowStep]
        have hround := norm_roundGaussRat_sub_le (gaussRatMul st.1 st.1) B
        have herr : ‖gaussRatToComplex (gaussRatMul st.1 st.1) - z ^ (2 ^ (i + 1))‖ ≤
            (η ^ 2 + 2 * η) * R ^ (2 ^ (i + 1)) := by
          rw [gaussRatToComplex_mul]
          have hid : gaussRatToComplex st.1 * gaussRatToComplex st.1 - z ^ (2 ^ (i + 1)) =
              (gaussRatToComplex st.1 - z ^ (2 ^ i)) * (gaussRatToComplex st.1 - z ^ (2 ^ i)) +
              2 * z ^ (2 ^ i) * (gaussRatToComplex st.1 - z ^ (2 ^ i)) := by
            rw [show (2 ^ (i + 1) : ℕ) = 2 ^ i + 2 ^ i by ring, pow_add]
            ring
          rw [hid]
          calc ‖(gaussRatToComplex st.1 - z ^ (2 ^ i)) * (gaussRatToComplex st.1 - z ^ (2 ^ i)) +
                2 * z ^ (2 ^ i) * (gaussRatToComplex st.1 - z ^ (2 ^ i))‖
              ≤ ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ * ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ +
                2 * ‖z ^ (2 ^ i)‖ * ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ := by
                refine (norm_add_le _ _).trans ?_
                simp only [norm_mul, Complex.norm_ofNat]
                gcongr
            _ ≤ (η * R ^ (2 ^ i)) * (η * R ^ (2 ^ i)) +
                2 * R ^ (2 ^ i) * (η * R ^ (2 ^ i)) := by gcongr
            _ = (η ^ 2 + 2 * η) * R ^ (2 ^ (i + 1)) := by
                rw [show (2 ^ (i + 1) : ℕ) = 2 ^ i + 2 ^ i by ring, pow_add]; ring
        have hRnext : 1 ≤ R ^ (2 ^ (i + 1)) := one_le_pow₀ hR1
        calc ‖gaussRatToComplex (roundGaussRat (gaussRatMul st.1 st.1) B) - z ^ (2 ^ (i + 1))‖
            ≤ ‖gaussRatToComplex (roundGaussRat (gaussRatMul st.1 st.1) B) -
                gaussRatToComplex (gaussRatMul st.1 st.1)‖ +
              ‖gaussRatToComplex (gaussRatMul st.1 st.1) - z ^ (2 ^ (i + 1))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ + (η ^ 2 + 2 * η) * R ^ (2 ^ (i + 1)) := by gcongr
          _ ≤ δ * R ^ (2 ^ (i + 1)) + (3 * η) * R ^ (2 ^ (i + 1)) := by
              have hsq : η ^ 2 ≤ η := by nlinarith
              nlinarith [hRnext]
          _ = (3 * η + δ) * R ^ (2 ^ (i + 1)) := by ring
          _ ≤ ((3 : ℝ) ^ (i + 1) - 1) * δ * R ^ (2 ^ (i + 1)) := by gcongr
      · dsimp only [gaussPowStep]
        cases hbit : d.bits[i]
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have htri : ((3 : ℝ) ^ i - 1) * δ ≤ ((3 : ℝ) ^ (i + 1) - 1) * δ := by
            have h3pow : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (i + 1) := by
              rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) i]
            gcongr
          calc ‖gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))‖
              ≤ ((3 : ℝ) ^ i - 1) * δ * R ^ (ofBits (d.bits.take i)) := h2
            _ ≤ ((3 : ℝ) ^ (i + 1) - 1) * δ * R ^ (ofBits (d.bits.take i)) := by gcongr
        · simp only [↓reduceIte]
          have hround := norm_roundGaussRat_sub_le (gaussRatMul st.2 st.1) B
          have hid : gaussRatToComplex st.2 * gaussRatToComplex st.1 -
              z ^ (ofBits (d.bits.take i) + 2 ^ i) =
              (gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))) *
                (gaussRatToComplex st.1 - z ^ (2 ^ i)) +
              (gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))) * z ^ (2 ^ i) +
              z ^ (ofBits (d.bits.take i)) * (gaussRatToComplex st.1 - z ^ (2 ^ i)) := by
            rw [pow_add]; ring
          have herr : ‖gaussRatToComplex (gaussRatMul st.2 st.1) -
              z ^ (ofBits (d.bits.take i) + 2 ^ i)‖ ≤
              (η ^ 2 + 2 * η) * R ^ (ofBits (d.bits.take i) + 2 ^ i) := by
            rw [gaussRatToComplex_mul, hid]
            calc ‖(gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))) *
                    (gaussRatToComplex st.1 - z ^ (2 ^ i)) +
                  (gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))) * z ^ (2 ^ i) +
                  z ^ (ofBits (d.bits.take i)) * (gaussRatToComplex st.1 - z ^ (2 ^ i))‖
                ≤ ‖gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))‖ *
                    ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ +
                  ‖gaussRatToComplex st.2 - z ^ (ofBits (d.bits.take i))‖ * ‖z ^ (2 ^ i)‖ +
                  ‖z ^ (ofBits (d.bits.take i))‖ * ‖gaussRatToComplex st.1 - z ^ (2 ^ i)‖ := by
                  refine (norm_add_le _ _).trans ?_
                  refine add_le_add ((norm_add_le _ _).trans ?_) ?_
                  · exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
                  · exact norm_mul_le _ _
              _ ≤ (η * R ^ (ofBits (d.bits.take i))) * (η * R ^ (2 ^ i)) +
                  (η * R ^ (ofBits (d.bits.take i))) * R ^ (2 ^ i) +
                  R ^ (ofBits (d.bits.take i)) * (η * R ^ (2 ^ i)) := by gcongr
              _ = (η ^ 2 + 2 * η) * R ^ (ofBits (d.bits.take i) + 2 ^ i) := by
                  rw [pow_add]; ring
          have hRnext : 1 ≤ R ^ (ofBits (d.bits.take i) + 2 ^ i) := one_le_pow₀ hR1
          calc ‖gaussRatToComplex (roundGaussRat (gaussRatMul st.2 st.1) B) -
                  z ^ (ofBits (d.bits.take i) + 2 ^ i)‖
              ≤ ‖gaussRatToComplex (roundGaussRat (gaussRatMul st.2 st.1) B) -
                  gaussRatToComplex (gaussRatMul st.2 st.1)‖ +
                ‖gaussRatToComplex (gaussRatMul st.2 st.1) -
                  z ^ (ofBits (d.bits.take i) + 2 ^ i)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ δ + (η ^ 2 + 2 * η) * R ^ (ofBits (d.bits.take i) + 2 ^ i) := by gcongr
            _ ≤ δ * R ^ (ofBits (d.bits.take i) + 2 ^ i) +
                (3 * η) * R ^ (ofBits (d.bits.take i) + 2 ^ i) := by
                have hsq : η ^ 2 ≤ η := by nlinarith
                nlinarith [hRnext]
            _ = (3 * η + δ) * R ^ (ofBits (d.bits.take i) + 2 ^ i) := by ring
            _ ≤ ((3 : ℝ) ^ (i + 1) - 1) * δ * R ^ (ofBits (d.bits.take i) + 2 ^ i) := by gcongr
  refine ⟨hinv, ?_⟩
  have hlast := (hinv d.bits.length le_rfl).2
  rw [List.take_length] at hlast
  have hbits_eq : ofBits d.bits = d := Nat.foldr_bit_bits d
  rw [hbits_eq] at hlast
  exact hlast

/-- Sparse univariate polynomial evaluation achieves additive error `≤ 2^(-L)` when truncated at
precision `B := L + W + 2 * d.size + C.size + terms.length + 6`. -/
theorem approxSparseEval_spec (terms : List (GaussRat × ℕ)) (x : GaussRat) (d C W L : ℕ)
    (hdeg : ∀ t ∈ terms, t.2 ≤ d)
    (hcoeff : ∀ t ∈ terms, ‖gaussRatToComplex t.1‖ ≤ (C : ℝ))
    (hW : (max 1 ‖gaussRatToComplex x‖) ^ d ≤ (2 : ℝ) ^ W) :
    let B := L + W + 2 * d.size + C.size + terms.length + 6
    ‖gaussRatToComplex (approxSparseEval terms x B) -
      (terms.map fun t => gaussRatToComplex t.1 * (gaussRatToComplex x) ^ t.2).sum‖ ≤
      (2 : ℝ) ^ (-(L : ℤ)) := by
  intro B
  set z := gaussRatToComplex x
  set R := max 1 ‖z‖
  have hR1 : 1 ≤ R := le_max_left 1 ‖z‖
  have hB_pow : ∀ e ≤ d, (3 : ℝ) ^ e.bits.length * (2 * (2 : ℝ) ^ (-(B : ℤ))) ≤ 1 := by
    intro e he
    have he_len : e.bits.length ≤ d.size := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_le_size he
    have h34 : (3 : ℝ) ^ e.bits.length ≤ (2 : ℝ) ^ (2 * d.size) := by
      calc (3 : ℝ) ^ e.bits.length ≤ (4 : ℝ) ^ e.bits.length := by
            gcongr; norm_num
        _ = (2 : ℝ) ^ (2 * e.bits.length) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ (2 * d.size) := by
            gcongr; norm_num
    have hinv : (2 : ℝ) ^ (2 * d.size + 1) * (2 : ℝ) ^ (-(B : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (3 : ℝ) ^ e.bits.length * (2 * (2 : ℝ) ^ (-(B : ℤ)))
        ≤ (2 : ℝ) ^ (2 * d.size) * (2 * (2 : ℝ) ^ (-(B : ℤ))) := by gcongr
      _ = (2 : ℝ) ^ (2 * d.size + 1) * (2 : ℝ) ^ (-(B : ℤ)) := by rw [pow_succ]; ring
      _ ≤ 1 := hinv
  have hterm_err : ∀ t ∈ terms,
      ‖gaussRatToComplex (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B) -
        gaussRatToComplex t.1 * z ^ t.2‖ ≤
        ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 2) * (2 : ℝ) ^ (-(B : ℤ)) := by
    intro t ht
    have hpow := (approxGaussPow_spec x t.2 B (hB_pow t.2 (hdeg t ht))).2
    have hbits : t.2.bits.length ≤ d.size := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_le_size (hdeg t ht)
    have hRe : R ^ t.2 ≤ (2 : ℝ) ^ W :=
      (pow_le_pow_right₀ hR1 (hdeg t ht)).trans hW
    have hC_lt : (C : ℝ) < (2 : ℝ) ^ C.size := by
      exact_mod_cast Nat.lt_size_self C
    have h3_le : (3 : ℝ) ^ t.2.bits.length ≤ (2 : ℝ) ^ (2 * d.size) := by
      calc (3 : ℝ) ^ t.2.bits.length ≤ (4 : ℝ) ^ t.2.bits.length := by gcongr; norm_num
        _ = (2 : ℝ) ^ (2 * t.2.bits.length) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ (2 * d.size) := by gcongr; norm_num
    have hpow_b : ‖gaussRatToComplex (approxGaussPow x t.2 B) - z ^ t.2‖ ≤
        (2 : ℝ) ^ (2 * d.size + W + 1) * (2 : ℝ) ^ (-(B : ℤ)) := by
      have hsub1 : ((3 : ℝ) ^ t.2.bits.length - 1) ≤ (2 : ℝ) ^ (2 * d.size) := by linarith
      calc ‖gaussRatToComplex (approxGaussPow x t.2 B) - z ^ t.2‖
          ≤ ((3 : ℝ) ^ t.2.bits.length - 1) * (2 * (2 : ℝ) ^ (-(B : ℤ))) * R ^ t.2 := hpow
        _ ≤ (2 : ℝ) ^ (2 * d.size) * (2 * (2 : ℝ) ^ (-(B : ℤ))) * (2 : ℝ) ^ W := by
            gcongr
        _ = (2 : ℝ) ^ (2 * d.size + W + 1) * (2 : ℝ) ^ (-(B : ℤ)) := by
            rw [pow_add, pow_add, pow_one]; ring
    have hr := norm_roundGaussRat_sub_le (gaussRatMul t.1 (approxGaussPow x t.2 B)) B
    have hmul : ‖gaussRatToComplex (gaussRatMul t.1 (approxGaussPow x t.2 B)) -
        gaussRatToComplex t.1 * z ^ t.2‖ ≤
        (2 : ℝ) ^ (2 * d.size + C.size + W + 2) * (2 : ℝ) ^ (-(B : ℤ)) := by
      rw [gaussRatToComplex_mul, ← mul_sub]
      calc ‖gaussRatToComplex t.1 * (gaussRatToComplex (approxGaussPow x t.2 B) - z ^ t.2)‖
          = ‖gaussRatToComplex t.1‖ * ‖gaussRatToComplex (approxGaussPow x t.2 B) - z ^ t.2‖ :=
            norm_mul _ _
        _ ≤ (C : ℝ) * ((2 : ℝ) ^ (2 * d.size + W + 1) * (2 : ℝ) ^ (-(B : ℤ))) := by
            gcongr
            exact hcoeff t ht
        _ ≤ (2 : ℝ) ^ C.size * ((2 : ℝ) ^ (2 * d.size + W + 1) * (2 : ℝ) ^ (-(B : ℤ))) := by
            gcongr
        _ = (2 : ℝ) ^ (C.size + (2 * d.size + W + 1)) * (2 : ℝ) ^ (-(B : ℤ)) := by
            rw [pow_add]; ring
        _ ≤ (2 : ℝ) ^ (2 * d.size + C.size + W + 2) * (2 : ℝ) ^ (-(B : ℤ)) := by
            have hpow_le : (2 : ℝ) ^ (C.size + (2 * d.size + W + 1)) ≤
                (2 : ℝ) ^ (2 * d.size + C.size + W + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            gcongr
    calc ‖gaussRatToComplex (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B) -
            gaussRatToComplex t.1 * z ^ t.2‖
        ≤ ‖gaussRatToComplex (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B) -
            gaussRatToComplex (gaussRatMul t.1 (approxGaussPow x t.2 B))‖ +
          ‖gaussRatToComplex (gaussRatMul t.1 (approxGaussPow x t.2 B)) -
            gaussRatToComplex t.1 * z ^ t.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (2 : ℝ) ^ (-(B : ℤ)) +
            (2 : ℝ) ^ (2 * d.size + C.size + W + 2) * (2 : ℝ) ^ (-(B : ℤ)) :=
          add_le_add hr hmul
      _ = ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 2) * (2 : ℝ) ^ (-(B : ℤ)) := by ring
  have hfold_err : ∀ pref : List (GaussRat × ℕ), pref <+: terms →
      ‖gaussRatToComplex (pref.foldl
        (fun acc t => roundGaussRat (gaussRatAdd acc
          (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B)) B) (0, 0)) -
        (pref.map fun t => gaussRatToComplex t.1 * z ^ t.2).sum‖ ≤
        (pref.length : ℝ) * ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4) *
          (2 : ℝ) ^ (-(B : ℤ)) := by
    intro pref hpref
    induction pref using List.reverseRecOn with
    | nil => simp
    | append_singleton pref t ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_singleton, List.length_append,
          List.length_singleton]
      have hih := ih ((List.prefix_append _ _).trans hpref)
      have ht_mem : t ∈ terms := hpref.subset (by simp)
      have ht := hterm_err t ht_mem
      set acc := pref.foldl
        (fun acc u => roundGaussRat (gaussRatAdd acc
          (roundGaussRat (gaussRatMul u.1 (approxGaussPow x u.2 B)) B)) B) (0, 0)
      set rhs := (pref.map fun u => gaussRatToComplex u.1 * z ^ u.2).sum
      set termApprox := roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B
      have hr := norm_roundGaussRat_sub_le (gaussRatAdd acc termApprox) B
      have hdiff : ‖gaussRatToComplex (gaussRatAdd acc termApprox) -
          (rhs + gaussRatToComplex t.1 * z ^ t.2)‖ ≤
          ‖gaussRatToComplex acc - rhs‖ +
            ‖gaussRatToComplex termApprox - gaussRatToComplex t.1 * z ^ t.2‖ := by
        rw [gaussRatToComplex_add]
        calc ‖(gaussRatToComplex acc + gaussRatToComplex termApprox) -
              (rhs + gaussRatToComplex t.1 * z ^ t.2)‖
            = ‖(gaussRatToComplex acc - rhs) +
                (gaussRatToComplex termApprox - gaussRatToComplex t.1 * z ^ t.2)‖ := by
              congr 1; ring
          _ ≤ _ := norm_add_le _ _
      calc ‖gaussRatToComplex (roundGaussRat (gaussRatAdd acc termApprox) B) -
              (rhs + gaussRatToComplex t.1 * z ^ t.2)‖
          ≤ ‖gaussRatToComplex (roundGaussRat (gaussRatAdd acc termApprox) B) -
              gaussRatToComplex (gaussRatAdd acc termApprox)‖ +
            ‖gaussRatToComplex (gaussRatAdd acc termApprox) -
              (rhs + gaussRatToComplex t.1 * z ^ t.2)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * (2 : ℝ) ^ (-(B : ℤ)) + (‖gaussRatToComplex acc - rhs‖ +
              ‖gaussRatToComplex termApprox - gaussRatToComplex t.1 * z ^ t.2‖) := by gcongr
        _ ≤ 2 * (2 : ℝ) ^ (-(B : ℤ)) +
              ((pref.length : ℝ) * ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4) *
                (2 : ℝ) ^ (-(B : ℤ)) +
              ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 2) * (2 : ℝ) ^ (-(B : ℤ))) := by gcongr
        _ = ((pref.length + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4) *
              (2 : ℝ) ^ (-(B : ℤ)) := by
            push_cast; ring
  have hmain := hfold_err terms (List.prefix_refl terms)
  refine hmain.trans ?_
  have h4 : (terms.length : ℝ) * ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4) ≤
      (2 : ℝ) ^ (terms.length + (2 * d.size + C.size + W + 5)) := by
    have hlt1 : (terms.length : ℝ) ≤ (2 : ℝ) ^ terms.length := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have hlt2 : (2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4 ≤
        (2 : ℝ) ^ (2 * d.size + C.size + W + 5) := by
      have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d.size + C.size + W + 2) :=
        one_le_pow₀ (by norm_num)
      have h8 : (2 : ℝ) ^ (2 * d.size + C.size + W + 5) =
          (2 : ℝ) ^ (2 * d.size + C.size + W + 2) * 8 := by
        rw [show 2 * d.size + C.size + W + 5 = (2 * d.size + C.size + W + 2) + 3 by omega,
          pow_add]
        norm_num
      linarith
    calc (terms.length : ℝ) * ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4)
        ≤ (2 : ℝ) ^ terms.length * (2 : ℝ) ^ (2 * d.size + C.size + W + 5) := by
          gcongr
      _ = (2 : ℝ) ^ (terms.length + (2 * d.size + C.size + W + 5)) :=
          (pow_add (2 : ℝ) terms.length (2 * d.size + C.size + W + 5)).symm
  calc (terms.length : ℝ) * ((2 : ℝ) ^ (2 * d.size + C.size + W + 2) + 4) * (2 : ℝ) ^ (-(B : ℤ))
      ≤ (2 : ℝ) ^ (terms.length + (2 * d.size + C.size + W + 5)) * (2 : ℝ) ^ (-(B : ℤ)) := by
        gcongr
    _ ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
          mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

section PolyTimeSparse

attribute [local irreducible] encGaussRat encRat encUnary encNat encIntBin

/-- Polynomial-time certificate for `approxGaussPow` under a unary exponent-growth bound
`max(1, ‖x‖)^d ≤ 2^W`. -/
theorem approxGaussPow_polyTime {α : Type} {input : α ↪ List Bool}
    {x : α → GaussRat} {d B W : α → ℕ}
    (hx : ComputableInPolyTime x input encGaussRat)
    (hd : ComputableInPolyTime d input encNat)
    (hB : ComputableInPolyTime B input encUnary)
    (hW : PolyBounded (fun a => (input a).length) W)
    (hgrowth : ∀ a, (max 1 ‖gaussRatToComplex (x a)‖) ^ (d a) ≤ (2 : ℝ) ^ (W a))
    (hprec : ∀ a, (3 : ℝ) ^ (d a).bits.length * (2 * (2 : ℝ) ^ (-(B a : ℤ))) ≤ 1) :
    ComputableInPolyTime (fun a => approxGaussPow (x a) (d a) (B a)) input encGaussRat := by
  have hfold := foldlWith
    (encIn := input) (encA := encBool) (encB := encPair encGaussRat encGaussRat)
    (encL := encBits) (encP := encUnary)
    (par := B) (list := fun a => (d a).bits)
    (init := fun a => (x a, ((1 : ℚ), (0 : ℚ))))
    (step := gaussPowStep)
    hB (natBits.comp hd) (hx.prod (const ((1, 0) : GaussRat))) gaussPowStep_polyTime
    (B := fun a => 2 * (encGaussRat (x a)).length + 36 * W a + 27 * B a + 150)
    (by
      have hxb := hx.polyBounded_length
      have hBb := hB.polyBounded
      exact (((PolyBounded.const 2 |>.mul hxb).add (PolyBounded.const 36 |>.mul hW)).add
        (PolyBounded.const 27 |>.mul hBb)).add (PolyBounded.const 150))
    (fun a i hi => by
      rcases i with _ | j
      · simp only [List.take_zero, List.foldl_nil]
        rw [length_encPair]
        dsimp only
        have hlen1 : (encGaussRat ((1 : ℚ), (0 : ℚ))).length ≤ 20 := by
          have := length_encGaussRat_le ((1 : ℚ), (0 : ℚ)) (M := 1) (by simp) (by simp)
            (by simp) (by simp)
          have hs : (1 : ℕ).size = 1 := by decide
          omega
        omega
      · have hj : j < (d a).bits.length := by omega
        set R := max 1 ‖gaussRatToComplex (x a)‖
        have hR1 : 1 ≤ R := le_max_left 1 ‖gaussRatToComplex (x a)‖
        have hzR : ‖gaussRatToComplex (x a)‖ ≤ R := le_max_right 1 ‖gaussRatToComplex (x a)‖
        have hspec_all := (approxGaussPow_spec (x a) (d a) (B a) (hprec a)).1
        have hnorms : ∀ m < (d a).bits.length,
            let st_m :=
              ((d a).bits.take m).foldl (gaussPowStep (B a)) (x a, ((1 : ℚ), (0 : ℚ)))
            ‖gaussRatToComplex st_m.1‖ ≤ 2 * (2 : ℝ) ^ (W a) ∧
            ‖gaussRatToComplex st_m.2‖ ≤ 2 * (2 : ℝ) ^ (W a) := by
          intro m hm
          have hspec := hspec_all m hm.le
          have hη : ((3 : ℝ) ^ m - 1) * (2 * (2 : ℝ) ^ (-(B a : ℤ))) ≤ 1 := by
            have h3p : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (d a).bits.length :=
              pow_le_pow_right₀ (by norm_num) hm.le
            have hδ : 0 ≤ 2 * (2 : ℝ) ^ (-(B a : ℤ)) := by positivity
            have := hprec a
            nlinarith
          have hR_pow1 : R ^ (2 ^ m) ≤ (2 : ℝ) ^ (W a) :=
            (pow_le_pow_right₀ hR1 (two_pow_lt_of_lt_size hm)).trans (hgrowth a)
          have hof : ofBits ((d a).bits.take m) ≤ d a :=
            (ofBits_take_le (d a).bits m).trans (Nat.foldr_bit_bits (d a)).le
          have hR_pow2 : R ^ (ofBits ((d a).bits.take m)) ≤ (2 : ℝ) ^ (W a) :=
            (pow_le_pow_right₀ hR1 hof).trans (hgrowth a)
          constructor
          · have hz : ‖gaussRatToComplex (x a) ^ (2 ^ m)‖ ≤ R ^ (2 ^ m) := by
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzR _
            have htri : ∀ u v : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v‖ := fun u v => by
              calc ‖u‖ = ‖(u - v) + v‖ := by ring_nf
                _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
            calc ‖gaussRatToComplex (((d a).bits.take m).foldl (gaussPowStep (B a))
                    (x a, ((1 : ℚ), (0 : ℚ)))).1‖
                ≤ ‖gaussRatToComplex (((d a).bits.take m).foldl (gaussPowStep (B a))
                    (x a, ((1 : ℚ), (0 : ℚ)))).1 -
                    gaussRatToComplex (x a) ^ (2 ^ m)‖ +
                  ‖gaussRatToComplex (x a) ^ (2 ^ m)‖ := htri _ _
              _ ≤ ((3 : ℝ) ^ m - 1) * (2 * (2 : ℝ) ^ (-(B a : ℤ))) * R ^ (2 ^ m) +
                  R ^ (2 ^ m) := by gcongr; exact hspec.1
              _ ≤ 1 * (2 : ℝ) ^ (W a) + (2 : ℝ) ^ (W a) := by gcongr
              _ = 2 * (2 : ℝ) ^ (W a) := by ring
          · have hz : ‖gaussRatToComplex (x a) ^ (ofBits ((d a).bits.take m))‖ ≤
                R ^ (ofBits ((d a).bits.take m)) := by
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzR _
            have htri : ∀ u v : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v‖ := fun u v => by
              calc ‖u‖ = ‖(u - v) + v‖ := by ring_nf
                _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
            calc ‖gaussRatToComplex (((d a).bits.take m).foldl (gaussPowStep (B a))
                    (x a, ((1 : ℚ), (0 : ℚ)))).2‖
                ≤ ‖gaussRatToComplex (((d a).bits.take m).foldl (gaussPowStep (B a))
                    (x a, ((1 : ℚ), (0 : ℚ)))).2 -
                    gaussRatToComplex (x a) ^ (ofBits ((d a).bits.take m))‖ +
                  ‖gaussRatToComplex (x a) ^ (ofBits ((d a).bits.take m))‖ := htri _ _
              _ ≤ ((3 : ℝ) ^ m - 1) * (2 * (2 : ℝ) ^ (-(B a : ℤ))) *
                    R ^ (ofBits ((d a).bits.take m)) +
                  R ^ (ofBits ((d a).bits.take m)) := by gcongr; exact hspec.2
              _ ≤ 1 * (2 : ℝ) ^ (W a) + (2 : ℝ) ^ (W a) := by gcongr
              _ = 2 * (2 : ℝ) ^ (W a) := by ring
        let M := 2 ^ (2 * W a + 2)
        have hM_sz : M.size = 2 * W a + 3 := Nat.size_pow
        have hlen_mul : ∀ m < (d a).bits.length,
            let st_m :=
              ((d a).bits.take m).foldl (gaussPowStep (B a)) (x a, ((1 : ℚ), (0 : ℚ)))
            (encGaussRat (roundGaussRat (gaussRatMul st_m.1 st_m.1) (B a))).length ≤
              12 * W a + 9 * B a + 38 ∧
            (encGaussRat (roundGaussRat (gaussRatMul st_m.2 st_m.1) (B a))).length ≤
              12 * W a + 9 * B a + 38 := by
          intro m hm
          obtain ⟨h1, h2⟩ := hnorms m hm
          set st_m :=
            ((d a).bits.take m).foldl (gaussPowStep (B a)) (x a, ((1 : ℚ), (0 : ℚ)))
          have hM_eq : (M : ℝ) = 4 * (2 : ℝ) ^ (W a) * (2 : ℝ) ^ (W a) := by
            dsimp [M]; push_cast
            rw [show 2 * W a + 2 = W a + W a + 2 by omega, pow_add, pow_add]
            norm_num; ring
          have hmul1 : ‖gaussRatToComplex (gaussRatMul st_m.1 st_m.1)‖ ≤ (M : ℝ) := by
            rw [gaussRatToComplex_mul, norm_mul, hM_eq]
            nlinarith [norm_nonneg (gaussRatToComplex st_m.1)]
          have hmul2 : ‖gaussRatToComplex (gaussRatMul st_m.2 st_m.1)‖ ≤ (M : ℝ) := by
            rw [gaussRatToComplex_mul, norm_mul, hM_eq]
            nlinarith [norm_nonneg (gaussRatToComplex st_m.1),
              norm_nonneg (gaussRatToComplex st_m.2)]
          have hL1 := length_encRoundGaussRat_le (gaussRatMul st_m.1 st_m.1) (B a) M hmul1
          have hL2 := length_encRoundGaussRat_le (gaussRatMul st_m.2 st_m.1) (B a) M hmul2
          rw [hM_sz] at hL1 hL2
          exact ⟨by omega, by omega⟩
        have hlen_snd : ∀ k ≤ (d a).bits.length,
            (encGaussRat (((d a).bits.take k).foldl (gaussPowStep (B a))
              (x a, ((1 : ℚ), (0 : ℚ)))).2).length ≤ 12 * W a + 9 * B a + 38 := by
          intro k hk
          induction k with
          | zero =>
            simp only [List.take_zero, List.foldl_nil]
            have := length_encGaussRat_le ((1 : ℚ), (0 : ℚ)) (M := 1) (by simp) (by simp)
              (by simp) (by simp)
            rw [Nat.size_one] at this
            omega
          | succ m ih_m =>
            have hm : m < (d a).bits.length := by omega
            rw [List.take_succ_eq_append_getElem hm, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            dsimp only [gaussPowStep]
            cases (d a).bits[m]
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih_m hm.le
            · simp only [↓reduceIte]
              exact (hlen_mul m hm).2
        rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 := (hlen_mul j hj).1
        have h2 : (encGaussRat (gaussPowStep (B a)
            (((d a).bits.take j).foldl (gaussPowStep (B a)) (x a, ((1 : ℚ), (0 : ℚ))))
            (d a).bits[j]).2).length ≤ 12 * W a + 9 * B a + 38 := by
          have := hlen_snd (j + 1) hi
          rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons,
            List.foldl_nil] at this
          exact this
        dsimp only [gaussPowStep] at h1 h2 ⊢
        rw [length_encPair]
        dsimp only
        omega)
  exact (ComputableInPolyTime.snd encGaussRat encGaussRat).comp hfold

attribute [local irreducible] encBits encList approxGaussPow roundGaussRat

private theorem approxSparseEval_powSafe_polyTime {α : Type} {input : α ↪ List Bool}
    {terms : α → List (GaussRat × ℕ)} {x : α → GaussRat} {B W dMax : α → ℕ}
    (hterms : ComputableInPolyTime terms input (encList (encPair encGaussRat encNat)))
    (hx : ComputableInPolyTime x input encGaussRat)
    (hB : ComputableInPolyTime B input encUnary)
    (hdMax : ComputableInPolyTime dMax input encNat)
    (hW : PolyBounded (fun a => (input a).length) W)
    (hdMax_exists : ∀ a, dMax a = 0 ∨ ∃ t ∈ terms a, t.2 = dMax a)
    (hgrowth : ∀ a, ∀ t ∈ terms a,
      (max 1 ‖gaussRatToComplex (x a)‖) ^ t.2 ≤ (2 : ℝ) ^ (W a))
    (hprec : ∀ a, ∀ t ∈ terms a,
      (3 : ℝ) ^ t.2.bits.length * (2 * (2 : ℝ) ^ (-(B a : ℤ))) ≤ 1)
    {eSafe : α → GaussRat × ℕ → ℕ} {BSafe : α → ℕ}
    (heSafe_eq : ∀ a t, eSafe a t =
      if (terms a).isEmpty then 0 else if decide (dMax a < t.2) then 0 else t.2)
    (hBSafe_eq : ∀ a, BSafe a = if (terms a).isEmpty then 1 else B a) :
    ComputableInPolyTime
      (fun p : α × (GaussRat × ℕ) => approxGaussPow (x p.1) (eSafe p.1 p.2) (BSafe p.1))
      (encPair input (encPair encGaussRat encNat)) encGaussRat := by
  have heSafe : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => eSafe p.1 p.2)
      (encPair input (encPair encGaussRat encNat)) encNat := by
    have hne : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => (terms p.1).isEmpty)
        (encPair input (encPair encGaussRat encNat)) encBool :=
      (listIsEmpty' (encPair encGaussRat encNat)).comp (hterms.comp (fst _ _))
    have hlt : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => decide (dMax p.1 < p.2.2))
        (encPair input (encPair encGaussRat encNat)) encBool :=
      binary_lt' (hdMax.comp (fst _ _)) ((snd encGaussRat encNat).comp (snd _ _))
    have he1 : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => p.2.2)
        (encPair input (encPair encGaussRat encNat)) encNat :=
      (snd encGaussRat encNat).comp (snd _ _)
    rw [show (fun p : α × (GaussRat × ℕ) => eSafe p.1 p.2) =
        fun p => if (terms p.1).isEmpty then 0 else if decide (dMax p.1 < p.2.2) then 0 else p.2.2
        from funext fun p => heSafe_eq p.1 p.2]
    exact hne.ite (const 0) (hlt.ite (const 0) he1)
  have hBSafe : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => BSafe p.1)
      (encPair input (encPair encGaussRat encNat)) encUnary := by
    have hne : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => (terms p.1).isEmpty)
        (encPair input (encPair encGaussRat encNat)) encBool :=
      (listIsEmpty' (encPair encGaussRat encNat)).comp (hterms.comp (fst _ _))
    rw [show (fun p : α × (GaussRat × ℕ) => BSafe p.1) =
        fun p => if (terms p.1).isEmpty then 1 else B p.1
        from funext fun p => hBSafe_eq p.1]
    exact hne.ite (const 1) (hB.comp (fst _ _))
  have hB_pos : ∀ a, terms a ≠ [] → 1 ≤ B a := by
    intro a hne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil (terms a) hne
    have hp := hprec a t ht
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ t.2.bits.length := one_le_pow₀ (by norm_num)
    have hδ : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B a : ℤ)) := by positivity
    have h2 : 2 * (2 : ℝ) ^ (-(B a : ℤ)) ≤ 1 := by nlinarith
    by_contra h0
    have hb0 : B a = 0 := by omega
    rw [hb0] at h2
    norm_num at h2
  have heSafe_bounds : ∀ p : α × (GaussRat × ℕ),
      (∀ t ∈ terms p.1, (max 1 ‖gaussRatToComplex (x p.1)‖) ^ t.2 ≤ (2 : ℝ) ^ (W p.1)) →
      (∀ t ∈ terms p.1, (3 : ℝ) ^ t.2.bits.length * (2 * (2 : ℝ) ^ (-(B p.1 : ℤ))) ≤ 1) →
      1 ≤ B p.1 →
      let e := if p.2.2 ≤ dMax p.1 then p.2.2 else 0
      (max 1 ‖gaussRatToComplex (x p.1)‖) ^ e ≤ (2 : ℝ) ^ (W p.1) ∧
      (3 : ℝ) ^ e.bits.length * (2 * (2 : ℝ) ^ (-(B p.1 : ℤ))) ≤ 1 := by
    intro p hgr hpr hBp
    dsimp only
    split_ifs with hle
    · rcases hdMax_exists p.1 with h0 | ⟨t₀, ht₀, ht₀_eq⟩
      · have he0 : p.2.2 = 0 := by omega
        rw [he0, pow_zero]
        constructor
        · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        · simp only [Nat.zero_bits, List.length_nil, pow_zero, one_mul]
          rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
          simpa using pow_le_pow_right₀ (m := 1) (n := B p.1) (by norm_num : (1 : ℝ) ≤ 2) hBp
      · have hR1 : 1 ≤ max 1 ‖gaussRatToComplex (x p.1)‖ := le_max_left _ _
        have hbits : p.2.2.bits.length ≤ t₀.2.bits.length := by
          rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact Nat.size_le_size (hle.trans ht₀_eq.symm.le)
        constructor
        · exact (pow_le_pow_right₀ hR1 (hle.trans ht₀_eq.symm.le)).trans (hgr t₀ ht₀)
        · calc (3 : ℝ) ^ p.2.2.bits.length * (2 * (2 : ℝ) ^ (-(B p.1 : ℤ)))
              ≤ (3 : ℝ) ^ t₀.2.bits.length * (2 * (2 : ℝ) ^ (-(B p.1 : ℤ))) := by
                gcongr; norm_num
            _ ≤ 1 := hpr t₀ ht₀
    · simp only [pow_zero, Nat.zero_bits, List.length_nil, one_mul]
      constructor
      · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
        simpa using pow_le_pow_right₀ (m := 1) (n := B p.1) (by norm_num : (1 : ℝ) ≤ 2) hBp
  have hW' : PolyBounded (fun p : α × (GaussRat × ℕ) =>
      (encPair input (encPair encGaussRat encNat) p).length) (fun p => W p.1) := by
    obtain ⟨cPoly, dPoly, hPoly⟩ := hW.exists_le
    refine PolyBounded.of_forall_le cPoly dPoly fun p => (hPoly p.1).trans ?_
    have hlen := length_le_encPair_left input (encPair encGaussRat encNat) p
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine approxGaussPow_polyTime (hx.comp (fst _ _)) heSafe hBSafe hW'
    (fun p => by
      rw [heSafe_eq p.1 p.2]
      split_ifs with hem hlt
      · rw [pow_zero]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · rw [pow_zero]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · have hem' : terms p.1 ≠ [] := by simpa [List.isEmpty_iff] using hem
        have hb := heSafe_bounds p (hgrowth p.1) (hprec p.1) (hB_pos p.1 hem')
        have hle : p.2.2 ≤ dMax p.1 := by simpa using hlt
        simpa [hle] using hb.1)
    (fun p => by
      rw [heSafe_eq p.1 p.2, hBSafe_eq p.1]
      split_ifs with hem hlt
      · simp
      · simp only [Nat.zero_bits, List.length_nil, pow_zero, one_mul]
        have hem' : terms p.1 ≠ [] := by simpa [List.isEmpty_iff] using hem
        rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
        simpa using pow_le_pow_right₀ (m := 1) (n := B p.1) (by norm_num : (1 : ℝ) ≤ 2)
          (hB_pos p.1 hem')
      · have hem' : terms p.1 ≠ [] := by simpa [List.isEmpty_iff] using hem
        have hb := heSafe_bounds p (hgrowth p.1) (hprec p.1) (hB_pos p.1 hem')
        have hle : p.2.2 ≤ dMax p.1 := by simpa using hlt
        simpa [hle] using hb.2)

private theorem approxSparseEval_termsMap_polyTime {α : Type} {input : α ↪ List Bool}
    {terms : α → List (GaussRat × ℕ)} {x : α → GaussRat} {B W : α → ℕ}
    (hterms : ComputableInPolyTime terms input (encList (encPair encGaussRat encNat)))
    (hx : ComputableInPolyTime x input encGaussRat)
    (hB : ComputableInPolyTime B input encUnary)
    (hW : PolyBounded (fun a => (input a).length) W)
    (hgrowth : ∀ a, ∀ t ∈ terms a,
      (max 1 ‖gaussRatToComplex (x a)‖) ^ t.2 ≤ (2 : ℝ) ^ (W a))
    (hprec : ∀ a, ∀ t ∈ terms a,
      (3 : ℝ) ^ t.2.bits.length * (2 * (2 : ℝ) ^ (-(B a : ℤ))) ≤ 1) :
    ComputableInPolyTime
      (fun a => (terms a).map fun t =>
        roundGaussRat (gaussRatMul t.1 (approxGaussPow (x a) t.2 (B a))) (B a))
      input (encList encGaussRat) := by
  let dMax (a : α) : ℕ := ((terms a).map Prod.snd).foldl max 0
  have hdMax_mem : ∀ a, ∀ t ∈ terms a, t.2 ≤ dMax a := by
    intro a t ht
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧
        ∀ y ∈ l, y ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons h tl ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc h)
        refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact (le_max_right _ _).trans h1
        · exact h2 y hmem
    exact (hfold ((terms a).map Prod.snd) 0).2 t.2 (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hdMax_exists : ∀ a, dMax a = 0 ∨ ∃ t ∈ terms a, t.2 = dMax a := by
    intro a
    have hfold : ∀ (l : List ℕ) (acc : ℕ), l.foldl max acc = acc ∨
        ∃ y ∈ l, y = l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; left; rfl
      | cons h tl ih =>
        intro acc
        rcases ih (max acc h) with h_eq | ⟨y, hy, hy_eq⟩
        · rcases max_choice acc h with hm | hm
          · left; rw [List.foldl_cons, h_eq, hm]
          · right; refine ⟨h, List.mem_cons_self, by rw [List.foldl_cons, h_eq, hm]⟩
        · right; exact ⟨y, List.mem_cons_of_mem _ hy, hy_eq⟩
    rcases hfold ((terms a).map Prod.snd) 0 with h0 | ⟨y, hy, hy_eq⟩
    · left; exact h0
    · rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      right; exact ⟨t, ht, hy_eq⟩
  have hexps_poly : ComputableInPolyTime (fun a => (terms a).map Prod.snd) input (encList encNat) :=
    (ComputableInPolyTime.snd encGaussRat encNat).map.comp hterms
  have hdMax_poly : ComputableInPolyTime dMax input encNat := by
    have hstepMax : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
        (encPair encNat encNat) encNat := by
      have hcmp : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
          (encPair encNat encNat) encBool :=
        binary_lt
      have heq : (fun p : ℕ × ℕ => max p.1 p.2) =
          fun p => if decide (p.1 < p.2) then p.2 else p.1 := by
        funext p; rw [max_def]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      rw [heq]
      exact hcmp.ite (snd encNat encNat) (fst encNat encNat)
    refine (foldl_spec (encIn := input) (encA := encNat) (encB := encNat)
      (encL := encList encNat) (list := fun a => (terms a).map Prod.snd)
      (init := fun _ => 0) (step := max) hexps_poly (const 0) hstepMax
      (fun a _pref acc => acc = 0 ∨ acc ∈ (terms a).map Prod.snd)
      (fun _ => Or.inl rfl)
      (fun a _pref acc v hv hinv => by
        rcases max_choice acc v with hm | hm
        · rw [hm]; exact hinv
        · rw [hm]; exact Or.inr (hv.subset (by simp)))
      (size := fun a => (encList encNat ((terms a).map Prod.snd)).length + 10)
      (hexps_poly.polyBounded_length.add (PolyBounded.const 10))
      (fun a _pref acc _ hinv => by
        rcases hinv with rfl | hmem
        · simp
        · have := length_le_encList_of_mem encNat hmem; omega)).1
  let eSafe (a : α) (t : GaussRat × ℕ) : ℕ :=
    if (terms a).isEmpty then 0 else if decide (dMax a < t.2) then 0 else t.2
  let BSafe (a : α) : ℕ :=
    if (terms a).isEmpty then 1 else B a
  have hBSafe_poly : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => BSafe p.1)
      (encPair input (encPair encGaussRat encNat)) encUnary := by
    have hne : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => (terms p.1).isEmpty)
        (encPair input (encPair encGaussRat encNat)) encBool :=
      (listIsEmpty' (encPair encGaussRat encNat)).comp (hterms.comp (fst _ _))
    exact hne.ite (const 1) (hB.comp (fst _ _))
  have hpowSafe := approxSparseEval_powSafe_polyTime hterms hx hB hdMax_poly hW
    hdMax_exists hgrowth hprec (eSafe := eSafe) (BSafe := BSafe)
    (fun _ _ => rfl) (fun _ => rfl)
  have ht1 : ComputableInPolyTime (fun p : α × (GaussRat × ℕ) => p.2.1)
      (encPair input (encPair encGaussRat encNat)) encGaussRat :=
    (fst encGaussRat encNat).comp (snd _ _)
  have hstepMap : ComputableInPolyTime
      (fun p : α × (GaussRat × ℕ) =>
        roundGaussRat (gaussRatMul p.2.1 (approxGaussPow (x p.1) (eSafe p.1 p.2) (BSafe p.1)))
          (BSafe p.1))
      (encPair input (encPair encGaussRat encNat)) encGaussRat :=
    roundGaussRat_polyTime (gaussRatMul_polyTime ht1 hpowSafe) hBSafe_poly
  refine (mapWithInput (encB := encGaussRat)
    (f := fun a t =>
      roundGaussRat (gaussRatMul t.1 (approxGaussPow (x a) (eSafe a t) (BSafe a))) (BSafe a))
    hterms hstepMap).of_enc_eq fun a => ?_
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hne : terms a ≠ [] := List.ne_nil_of_mem ht
  have hle : ¬ dMax a < t.2 := Nat.not_lt.mpr (hdMax_mem a t ht)
  have he_eq : eSafe a t = t.2 := by simp [eSafe, hne, hle]
  have hB_eq : BSafe a = B a := by simp [BSafe, hne]
  rw [he_eq, hB_eq]

private theorem approxSparseEval_fold_len_le
    (terms : List (GaussRat × ℕ)) (x : GaussRat) (B W C : ℕ)
    (hcoeff : ∀ t ∈ terms, ‖gaussRatToComplex t.1‖ ≤ (2 : ℝ) ^ C)
    (hgrowth : ∀ t ∈ terms, (max 1 ‖gaussRatToComplex x‖) ^ t.2 ≤ (2 : ℝ) ^ W)
    (hprec : ∀ t ∈ terms, (3 : ℝ) ^ t.2.bits.length * (2 * (2 : ℝ) ^ (-(B : ℤ))) ≤ 1) :
    let mapped := terms.map fun t =>
      roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B
    ∀ i ≤ mapped.length,
      (encGaussRat ((mapped.take i).foldl
        (fun acc u => roundGaussRat (gaussRatAdd acc u) B) ((0 : ℚ), (0 : ℚ)))).length ≤
        6 * (terms.length.size + C + W + 5 + B) + 3 * B + 30 := by
  intro mapped i hi
  have htri : ∀ u v : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v‖ := fun u v => by
    calc ‖u‖ = ‖(u - v) + v‖ := by ring_nf
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
  have hB_pos : terms ≠ [] → 1 ≤ B := by
    intro hne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil terms hne
    have hp := hprec t ht
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ t.2.bits.length := one_le_pow₀ (by norm_num)
    have hδ : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B : ℤ)) := by positivity
    have h2 : 2 * (2 : ℝ) ^ (-(B : ℤ)) ≤ 1 := by nlinarith
    by_contra h0
    have hb0 : B = 0 := by omega
    rw [hb0] at h2
    norm_num at h2
  have hterm_norm : ∀ t ∈ terms,
      ‖gaussRatToComplex
        (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B)‖ ≤
        (2 : ℝ) ^ (C + W + 2) := by
    intro t ht
    have hne : terms ≠ [] := List.ne_nil_of_mem ht
    have hBp := hB_pos hne
    have hpow := (approxGaussPow_spec x t.2 B (hprec t ht)).2
    have hη : ((3 : ℝ) ^ t.2.bits.length - 1) * (2 * (2 : ℝ) ^ (-(B : ℤ))) ≤ 1 := by
      have := hprec t ht
      have := show (0 : ℝ) ≤ (2 : ℝ) ^ (-(B : ℤ)) by positivity
      linarith
    have hpow_le : ‖gaussRatToComplex (approxGaussPow x t.2 B)‖ ≤ 2 * (2 : ℝ) ^ W := by
      have hzR : ‖gaussRatToComplex x‖ ≤ max 1 ‖gaussRatToComplex x‖ := le_max_right _ _
      have hzpow : ‖gaussRatToComplex x ^ t.2‖ ≤ (2 : ℝ) ^ W := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hzR t.2).trans (hgrowth t ht)
      calc ‖gaussRatToComplex (approxGaussPow x t.2 B)‖
          ≤ ‖gaussRatToComplex (approxGaussPow x t.2 B) - gaussRatToComplex x ^ t.2‖ +
              ‖gaussRatToComplex x ^ t.2‖ := htri _ _
        _ ≤ ((3 : ℝ) ^ t.2.bits.length - 1) * (2 * (2 : ℝ) ^ (-(B : ℤ))) *
              (max 1 ‖gaussRatToComplex x‖) ^ t.2 + (2 : ℝ) ^ W := by gcongr
        _ ≤ 1 * (2 : ℝ) ^ W + (2 : ℝ) ^ W := by gcongr; exact hgrowth t ht
        _ = 2 * (2 : ℝ) ^ W := by ring
    have hr := norm_roundGaussRat_sub_le (gaussRatMul t.1 (approxGaussPow x t.2 B)) B
    have hδ : 2 * (2 : ℝ) ^ (-(B : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
      simpa using pow_le_pow_right₀ (m := 1) (n := B) (by norm_num : (1 : ℝ) ≤ 2) hBp
    have hmul : ‖gaussRatToComplex (gaussRatMul t.1 (approxGaussPow x t.2 B))‖ ≤
        (2 : ℝ) ^ C * (2 * (2 : ℝ) ^ W) := by
      rw [gaussRatToComplex_mul, norm_mul]
      exact mul_le_mul (hcoeff t ht) hpow_le (norm_nonneg _) (by positivity)
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (C + W + 1) := one_le_pow₀ (by norm_num)
    calc ‖gaussRatToComplex (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B)‖
        ≤ ‖gaussRatToComplex (roundGaussRat (gaussRatMul t.1 (approxGaussPow x t.2 B)) B) -
            gaussRatToComplex (gaussRatMul t.1 (approxGaussPow x t.2 B))‖ +
          ‖gaussRatToComplex (gaussRatMul t.1 (approxGaussPow x t.2 B))‖ := htri _ _
      _ ≤ 1 + (2 : ℝ) ^ C * (2 * (2 : ℝ) ^ W) := add_le_add (hr.trans hδ) hmul
      _ ≤ (2 : ℝ) ^ (C + W + 2) := by
          rw [show C + W + 2 = (C + W + 1) + 1 by omega, pow_succ]
          have : (2 : ℝ) ^ C * (2 * (2 : ℝ) ^ W) = (2 : ℝ) ^ (C + W + 1) := by
            rw [pow_add, pow_add, pow_one]; ring
          linarith
  have hacc_norm : ∀ k ≤ mapped.length,
      ‖gaussRatToComplex ((mapped.take k).foldl
        (fun acc u => roundGaussRat (gaussRatAdd acc u) B) ((0 : ℚ), (0 : ℚ)))‖ ≤
        (k : ℝ) * ((2 : ℝ) ^ (C + W + 2) + 2) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih_m =>
      have hm : m < mapped.length := by omega
      rw [List.take_succ_eq_append_getElem hm, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have hih := ih_m hm.le
      have hmem : mapped[m] ∈ mapped := List.getElem_mem hm
      obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hmem
      have htn := ht_eq ▸ hterm_norm t ht
      have hne : terms ≠ [] := List.ne_nil_of_mem ht
      have hδ : 2 * (2 : ℝ) ^ (-(B : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
        simpa using pow_le_pow_right₀ (m := 1) (n := B) (by norm_num : (1 : ℝ) ≤ 2) (hB_pos hne)
      set acc_m := (mapped.take m).foldl
        (fun acc u => roundGaussRat (gaussRatAdd acc u) B) ((0 : ℚ), (0 : ℚ))
      have hr := norm_roundGaussRat_sub_le (gaussRatAdd acc_m mapped[m]) B
      calc ‖gaussRatToComplex (roundGaussRat (gaussRatAdd acc_m mapped[m]) B)‖
          ≤ ‖gaussRatToComplex (roundGaussRat (gaussRatAdd acc_m mapped[m]) B) -
              gaussRatToComplex (gaussRatAdd acc_m mapped[m])‖ +
            ‖gaussRatToComplex (gaussRatAdd acc_m mapped[m])‖ := htri _ _
        _ ≤ 1 + (‖gaussRatToComplex acc_m‖ + ‖gaussRatToComplex mapped[m]‖) := by
            refine add_le_add (hr.trans hδ) ?_
            rw [gaussRatToComplex_add]
            exact norm_add_le _ _
        _ ≤ 1 + ((m : ℝ) * ((2 : ℝ) ^ (C + W + 2) + 2) + (2 : ℝ) ^ (C + W + 2)) := by gcongr
        _ ≤ ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (C + W + 2) + 2) := by
            push_cast; linarith
  rcases i with _ | m
  · simp only [List.take_zero, List.foldl_nil]
    have := length_encGaussRat_le ((0 : ℚ), (0 : ℚ)) (M := 1) (by simp) (by simp)
      (by simp) (by simp)
    rw [Nat.size_one] at this
    omega
  · have hm : m < mapped.length := by omega
    rw [List.take_succ_eq_append_getElem hm, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmem : mapped[m] ∈ mapped := List.getElem_mem hm
    obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hmem
    have htn := ht_eq ▸ hterm_norm t ht
    set acc_m := (mapped.take m).foldl
      (fun acc u => roundGaussRat (gaussRatAdd acc u) B) ((0 : ℚ), (0 : ℚ))
    have hacc := hacc_norm m hm.le
    let M := 2 ^ (terms.length.size + C + W + 4)
    have hM_sz : M.size = terms.length.size + C + W + 5 := Nat.size_pow
    have hm_lt : (m : ℝ) + 1 ≤ (2 : ℝ) ^ terms.length.size := by
      have hm1 : m + 1 ≤ terms.length := by simpa [mapped] using hm
      have hlt := hm1.trans_lt (Nat.lt_size_self terms.length)
      exact_mod_cast hlt.le
    have hadd_norm : ‖gaussRatToComplex (gaussRatAdd acc_m mapped[m])‖ ≤ (M : ℝ) := by
      rw [gaussRatToComplex_add]
      have h2le : (2 : ℝ) ^ (C + W + 2) + 2 ≤ (2 : ℝ) ^ (C + W + 4) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C + W + 2) := one_le_pow₀ (by norm_num)
        calc (2 : ℝ) ^ (C + W + 2) + 2
            ≤ (2 : ℝ) ^ (C + W + 2) + 3 * (2 : ℝ) ^ (C + W + 2) := by linarith
          _ = (2 : ℝ) ^ (C + W + 2) * (2 : ℝ) ^ 2 := by ring
          _ = (2 : ℝ) ^ (C + W + 4) := by rw [← pow_add]
      have hM_eq : (M : ℝ) = (2 : ℝ) ^ terms.length.size * (2 : ℝ) ^ (C + W + 4) := by
        dsimp [M]; push_cast; rw [← pow_add]; ring_nf
      calc ‖gaussRatToComplex acc_m + gaussRatToComplex mapped[m]‖
          ≤ ‖gaussRatToComplex acc_m‖ + ‖gaussRatToComplex mapped[m]‖ := norm_add_le _ _
        _ ≤ (m : ℝ) * ((2 : ℝ) ^ (C + W + 2) + 2) + (2 : ℝ) ^ (C + W + 2) :=
            add_le_add hacc htn
        _ ≤ ((m : ℝ) + 1) * ((2 : ℝ) ^ (C + W + 2) + 2) := by linarith
        _ ≤ (2 : ℝ) ^ terms.length.size * (2 : ℝ) ^ (C + W + 4) := by gcongr
        _ = (M : ℝ) := hM_eq.symm
    have hlen := length_encRoundGaussRat_le (gaussRatAdd acc_m mapped[m]) B M hadd_norm
    rw [hM_sz] at hlen
    omega

/-- Polynomial-time sparse univariate evaluation `approxSparseEval` under unary growth bounds on
all `(coeff, exp)` terms. -/
theorem approxSparseEval_polyTime {α : Type} {input : α ↪ List Bool}
    {terms : α → List (GaussRat × ℕ)} {x : α → GaussRat} {B W C : α → ℕ}
    (hterms : ComputableInPolyTime terms input (encList (encPair encGaussRat encNat)))
    (hx : ComputableInPolyTime x input encGaussRat)
    (hB : ComputableInPolyTime B input encUnary)
    (hW : PolyBounded (fun a => (input a).length) W)
    (hC : PolyBounded (fun a => (input a).length) C)
    (hcoeff : ∀ a, ∀ t ∈ terms a, ‖gaussRatToComplex t.1‖ ≤ (2 : ℝ) ^ (C a))
    (hgrowth : ∀ a, ∀ t ∈ terms a,
      (max 1 ‖gaussRatToComplex (x a)‖) ^ t.2 ≤ (2 : ℝ) ^ (W a))
    (hprec : ∀ a, ∀ t ∈ terms a,
      (3 : ℝ) ^ t.2.bits.length * (2 * (2 : ℝ) ^ (-(B a : ℤ))) ≤ 1) :
    ComputableInPolyTime (fun a => approxSparseEval (terms a) (x a) (B a)) input encGaussRat := by
  have htermMap := approxSparseEval_termsMap_polyTime hterms hx hB hW hgrowth hprec
  have hstepFold : ComputableInPolyTime
      (fun p : (ℕ × GaussRat) × GaussRat => roundGaussRat (gaussRatAdd p.1.2 p.2) p.1.1)
      (encPair (encPair encUnary encGaussRat) encGaussRat) encGaussRat :=
    roundGaussRat_polyTime
      (gaussRatAdd_polyTime ((snd encUnary encGaussRat).comp (fst _ _)) (snd _ _))
      ((fst encUnary encGaussRat).comp (fst _ _))
  have hfold := foldlWith
    (encIn := input) (encA := encGaussRat) (encB := encGaussRat)
    (encL := encList encGaussRat) (encP := encUnary)
    (par := B)
    (list := fun a => (terms a).map fun t =>
      roundGaussRat (gaussRatMul t.1 (approxGaussPow (x a) t.2 (B a))) (B a))
    (init := fun _ => ((0 : ℚ), (0 : ℚ)))
    (step := fun prec acc u => roundGaussRat (gaussRatAdd acc u) prec)
    hB htermMap (const (0, 0)) hstepFold
    (B := fun a => 6 * ((terms a).length.size + C a + W a + 5 + B a) + 3 * B a + 30)
    (by
      have hlen_pb : PolyBounded (fun a => (input a).length) fun a => (terms a).length.size := by
        obtain ⟨cL, dL, hL⟩ := hterms.polyBounded_length.exists_le
        refine PolyBounded.of_forall_le cL dL fun a => ?_
        have h1 := Nat.size_le.mpr (by
          calc (terms a).length ≤ (encList (encPair encGaussRat encNat) (terms a)).length :=
              length_le_length_encList _ _
            _ < 2 ^ (encList (encPair encGaussRat encNat) (terms a)).length :=
              Nat.lt_two_pow_self)
        exact h1.trans (hL a)
      have hBb := hB.polyBounded
      have h1 := (((hlen_pb.add hC).add hW).add (PolyBounded.const 5)).add hBb
      exact (((PolyBounded.const 6).mul h1).add ((PolyBounded.const 3).mul hBb)).add
        (PolyBounded.const 30))
    (fun a i hi => approxSparseEval_fold_len_le (terms a) (x a) (B a) (W a) (C a)
      (hcoeff a) (hgrowth a) (hprec a) i hi)
  refine hfold.of_enc_eq fun a => ?_
  dsimp only [approxSparseEval]
  rw [List.foldl_map]

end PolyTimeSparse

/-! ### Total Decoders for Integers, Rationals, and Gaussian Rationals -/

/-- Total polynomial-time decoder for `encIntBin`. -/
abbrev intBinDecoder : Decoder encIntBin := Decoder.intBin

/-- Total polynomial-time decoder for `encRat`. -/
def ratDecoder : Decoder encRat where
  decode w :=
    let p := (Decoder.pair intBinDecoder Decoder.nat).decode w
    Rat.divInt p.1 (p.2 : ℤ)
  decode_enc q := by
    change Rat.divInt ((Decoder.pair intBinDecoder Decoder.nat).decode (encRatData (q.num,
      q.den))).1
      (((Decoder.pair intBinDecoder Decoder.nat).decode (encRatData (q.num, q.den))).2 : ℤ) = q
    rw [(Decoder.pair intBinDecoder Decoder.nat).decode_enc,
      Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den q]
  computable := by
    have hdec := (Decoder.pair intBinDecoder Decoder.nat).computableInPolyTime
    have hf : ComputableInPolyTime
        (fun w : List Bool =>
          Rat.divInt ((Decoder.pair intBinDecoder Decoder.nat).decode w).1
            (((Decoder.pair intBinDecoder Decoder.nat).decode w).2 : ℤ))
        encBits encRat :=
      rat_divInt' (hdec.fst') (intBin_natCast.comp (hdec.snd'))
    exact hf.exists_degree

/-- Total polynomial-time decoder for `encGaussRat`. -/
def gaussRatDecoder : Decoder encGaussRat :=
  Decoder.pair ratDecoder ratDecoder

end CslibFrontier.GaussRatApprox
