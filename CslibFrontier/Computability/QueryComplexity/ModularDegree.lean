/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Polynomial Degree of Boolean Functions

This module develops the theory of the polynomial degree of a Boolean function
`f : BitString n → Bool` over modular rings `ZMod m`, extending the real polynomial degree
formalized in `CslibFrontier.Computability.QueryComplexity.Degree`.

Over any commutative ring `R`, a Boolean function has a unique multilinear polynomial
representation whose coefficients are given by the subset Möbius transform on the Boolean
hypercube (`mobiusCoeff`). Reading the output bits in `ZMod m` defines the modular degree
`modDegree m f`.

## Main definitions

* `modDegree m f`: the total degree of `f` as a multilinear polynomial over `ZMod m`.
* `intDegree f`: the exact total degree of `f` over `ℤ` (equal to the real degree).
* `mobiusCoeff R f S`: the `S`-indexed Möbius coefficient of `f` over a commutative ring `R`.
* `extendRestriction`, `restrictFun`: restriction of a Boolean function to a subset of free
  coordinates under a fixed assignment outside the subset.
* `IsSymmetric`, `univariate`, `fwdDiff`, `mahlerCoeffZ`, `mahlerCoeff`: univariate forward
  differences and Mahler coefficients for symmetric Boolean functions.
* `IsPeriodicOn`: finite-prefix periodicity of Boolean sequences on `{0, …, n}`.

## Main results

* `intDegree_eq_degree`: exact integer degree equals real polynomial degree.
* `modDegree_le_iff_mobiusCoeff`: `modDegree m f ≤ D` iff all Möbius coefficients of size
  exceeding `D` vanish in `ZMod m`.
* `modDegree_le_intDegree`: reducing modulo `m` cannot increase polynomial degree.
* `modDegree_le_of_dvd`: if `d ∣ m`, then `modDegree d f ≤ modDegree m f`.
* `modDegree_mul_of_coprime`: Chinese Remainder Theorem decomposition
  `modDegree (m₁ * m₂) f = max (modDegree m₁ f) (modDegree m₂ f)` for coprime `m₁, m₂`.
* `modDegree_restrictFun_le`: fixing a subset of input variables cannot increase modular degree.
* `modDegree_le_iff_mahlerCoeff`: for symmetric Boolean functions, modular degree is the largest
  index `ℓ ≤ n` with nonzero `ℓ`-th Mahler coefficient over `ZMod m`.
* `fine_wilf_periodicity`: any Boolean sequence on `{0, …, n}` that is both `a`-periodic and
  `b`-periodic with `gcd(a, b) = 1` and `n ≥ a + b - 2` is constant on `{0, …, n}`.
-/

open Cslib Cslib.BitString Finset Polynomial

public section

namespace CslibFrontier.Computability.QueryComplexity

/-! ### Modular polynomial degree and Möbius characterization -/

/-- Exact integer polynomial degree of a Boolean function. -/
noncomputable def intDegree {n : ℕ} (f : BooleanFunction n) : ℕ :=
  BitString.totalDegree (fun x => bitVal ℤ (f x))

/-- Modular polynomial degree of a Boolean function over `ZMod m`. -/
noncomputable def modDegree (m : ℕ) {n : ℕ} (f : BooleanFunction n) : ℕ :=
  BitString.totalDegree (fun x => bitVal (ZMod m) (f x))

/-- The subset Möbius coefficient of a Boolean function `f` over a commutative ring `R`. -/
@[expose] def mobiusCoeff (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) : R :=
  subsetMobius (fun T => bitVal R (f (fun i => decide (i ∈ T)))) S

lemma mobiusCoeff_intCast (R : Type*) [CommRing R] {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) :
    ((mobiusCoeff ℤ f S : ℤ) : R) = mobiusCoeff R f S := by
  have h := map_subsetMobius (Int.castAddHom R)
    (fun T : Finset (Fin n) => bitVal ℤ (f (fun i => decide (i ∈ T)))) S
  simpa [mobiusCoeff, bitVal, apply_ite] using h

lemma totalDegree_le_iff_mobiusCoeff {R : Type*} [CommRing R] {n : ℕ}
    (f : BooleanFunction n) (D : ℕ) :
    BitString.totalDegree (fun x => bitVal R (f x)) ≤ D ↔
      ∀ S : Finset (Fin n), D < #S → mobiusCoeff R f S = 0 :=
  BitString.totalDegree_le_iff_mem_lowDegree.trans mem_lowDegree_iff_subsetMobius_eq_zero

/-- `modDegree m f ≤ D` iff every subset Möbius coefficient of size `> D` vanishes in `ZMod m`. -/
theorem modDegree_le_iff_mobiusCoeff {m n : ℕ} (f : BooleanFunction n) (D : ℕ) :
    modDegree m f ≤ D ↔ ∀ S : Finset (Fin n), D < #S → mobiusCoeff (ZMod m) f S = 0 :=
  totalDegree_le_iff_mobiusCoeff f D

lemma modDegree_le_length (m : ℕ) {n : ℕ} (f : BooleanFunction n) :
    modDegree m f ≤ n :=
  (BitString.totalDegree_le_card _).trans_eq (Fintype.card_fin n)

/-- The exact integer polynomial degree coincides with the real polynomial degree. -/
theorem intDegree_eq_degree {n : ℕ} (f : BooleanFunction n) :
    intDegree f = Cslib.QueryComplexity.degree f := by
  refine le_antisymm ?_ ?_
  · rw [intDegree, totalDegree_le_iff_mobiusCoeff]
    intro S hS
    have hR : mobiusCoeff ℝ f S = 0 :=
      (totalDegree_le_iff_mobiusCoeff (R := ℝ) f _).mp le_rfl S hS
    rw [← mobiusCoeff_intCast ℝ f S] at hR
    exact_mod_cast hR
  · change BitString.totalDegree (fun x => bitVal ℝ (f x)) ≤ intDegree f
    rw [totalDegree_le_iff_mobiusCoeff]
    intro S hS
    rw [← mobiusCoeff_intCast ℝ f S,
      (totalDegree_le_iff_mobiusCoeff (R := ℤ) f _).mp le_rfl S hS]
    simp

/-- Modular degree never exceeds exact integer degree. -/
theorem modDegree_le_intDegree (m : ℕ) {n : ℕ} (f : BooleanFunction n) :
    modDegree m f ≤ intDegree f := by
  rw [modDegree_le_iff_mobiusCoeff]
  intro S hS
  rw [← mobiusCoeff_intCast (ZMod m) f S,
    (totalDegree_le_iff_mobiusCoeff (R := ℤ) f _).mp le_rfl S hS, Int.cast_zero]

/-! ### Divisibility monotonicity and Chinese Remainder Theorem decomposition -/

/-- If `d ∣ m`, then `modDegree d f ≤ modDegree m f`. -/
theorem modDegree_le_of_dvd {d m n : ℕ} (hdm : d ∣ m) (f : BooleanFunction n) :
    modDegree d f ≤ modDegree m f := by
  rw [modDegree_le_iff_mobiusCoeff]
  intro S hS
  have hm : mobiusCoeff (ZMod m) f S = 0 := (modDegree_le_iff_mobiusCoeff f _).mp le_rfl S hS
  rw [← mobiusCoeff_intCast (ZMod m) f S] at hm
  rw [← mobiusCoeff_intCast (ZMod d) f S]
  have hcast := congrArg (ZMod.castHom hdm (ZMod d)) hm
  simpa using hcast

/-- Chinese Remainder Theorem decomposition for modular polynomial degree:
for coprime `m` and `m'`, `modDegree (m * m') f = max (modDegree m f) (modDegree m' f)`. -/
theorem modDegree_mul_of_coprime {m m' n : ℕ} (hcop : Nat.Coprime m m')
    (f : BooleanFunction n) :
    modDegree (m * m') f = max (modDegree m f) (modDegree m' f) := by
  refine le_antisymm ?_ (max_le (modDegree_le_of_dvd (dvd_mul_right m m') f)
    (modDegree_le_of_dvd (dvd_mul_left m' m) f))
  rw [modDegree_le_iff_mobiusCoeff]
  intro S hS
  have hm : mobiusCoeff (ZMod m) f S = 0 :=
    (modDegree_le_iff_mobiusCoeff f _).mp le_rfl S (lt_of_le_of_lt (le_max_left _ _) hS)
  have hm' : mobiusCoeff (ZMod m') f S = 0 :=
    (modDegree_le_iff_mobiusCoeff f _).mp le_rfl S (lt_of_le_of_lt (le_max_right _ _) hS)
  rw [← mobiusCoeff_intCast (ZMod m) f S, ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  rw [← mobiusCoeff_intCast (ZMod m') f S, ZMod.intCast_zmod_eq_zero_iff_dvd] at hm'
  rw [← mobiusCoeff_intCast (ZMod (m * m')) f S, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcopZ : IsCoprime (m : ℤ) (m' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  simpa only [Nat.cast_mul] using hcopZ.mul_dvd hm hm'

/-! ### Restrictions and degree monotonicity -/

/-- Extending a bit string on the free coordinates `S` using a fixed assignment `σ` outside `S`. -/
@[expose] def extendRestriction {n : ℕ} (S : Finset (Fin n)) (σ : {i : Fin n // i ∉ S} → Bool)
    (y : BitString S.card) : BitString n :=
  fun i =>
    if hi : i ∈ S then
      y ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else
      σ ⟨i, hi⟩

/-- Restricting a Boolean function `f` to free coordinates `S` by fixing coordinates outside `S`
according to `σ`. -/
@[expose] def restrictFun {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (σ : {i : Fin n // i ∉ S} → Bool) : BooleanFunction S.card :=
  fun y => f (extendRestriction S σ y)

/-- Fixing a subset of input coordinates cannot increase modular polynomial degree. -/
theorem modDegree_restrictFun_le (m : ℕ) {n : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) (σ : {i : Fin n // i ∉ S} → Bool) :
    modDegree m (restrictFun f S σ) ≤ modDegree m f := by
  change BitString.totalDegree (fun y => bitVal (ZMod m) (f (extendRestriction S σ y))) ≤
    modDegree m f
  rw [BitString.totalDegree_le_iff_mem_lowDegree]
  refine comp_mem_lowDegree (R := ZMod m) (φ := extendRestriction S σ) (fun i => ?_)
    (mem_lowDegree_totalDegree (fun x => bitVal (ZMod m) (f x)))
  unfold extendRestriction
  split_ifs with hi
  · exact bitVal_mem_lowDegree ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  · exact const_mem_lowDegree 1 (bitVal (ZMod m) (σ ⟨i, hi⟩))

/-! ### Symmetric Boolean functions and Mahler coefficients -/

/-- A Boolean function is symmetric if its output depends only on the Hamming weight of its
input. -/
@[expose] def IsSymmetric {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ x y : BitString n, weight x = weight y → f x = f y

/-- The canonical bit string of Hamming weight `min t n` (first `t` coordinates set to `true`). -/
@[expose] def canonBitString (n t : ℕ) : BitString n :=
  fun i => decide (i.val < t)

lemma weight_canonBitString {n t : ℕ} (ht : t ≤ n) : weight (canonBitString n t) = t := by
  unfold weight canonBitString
  rw [← Finset.card_range t]
  refine Finset.card_nbij (fun i : Fin n => i.val)
    (fun i hi => Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp hi).2))
    (fun a _ b _ hab => Fin.ext hab)
    (fun k hk => ?_)
  have hkt : k < t := Finset.mem_range.mp hk
  exact ⟨⟨k, lt_of_lt_of_le hkt ht⟩, by simp [hkt], rfl⟩

/-- Univariate representation `t ↦ f (canonBitString n t)` of a Boolean function. -/
@[expose] def univariate {n : ℕ} (f : BooleanFunction n) (t : ℕ) : Bool :=
  f (canonBitString n t)

lemma IsSymmetric.apply_eq_univariate {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) (x : BitString n) : f x = univariate f (weight x) :=
  hf x (canonBitString n (weight x)) (weight_canonBitString (weight_le_length x)).symm

/-- Forward difference operator `(Δ F)(a) = F(a + 1) - F(a)`. -/
@[expose] def fwdDiff (F : ℕ → ℤ) (a : ℕ) : ℤ :=
  F (a + 1) - F a

private def fwdDiffLin : Module.End ℤ (ℕ → ℤ) where
  toFun := fwdDiff
  map_add' F G := by funext a; simp [fwdDiff]; ring
  map_smul' c F := by funext a; simp [fwdDiff]; ring

private noncomputable def polyOp (P : ℤ[X]) : Module.End ℤ (ℕ → ℤ) :=
  Polynomial.aeval fwdDiffLin P

private lemma polyOp_one (F : ℕ → ℤ) : polyOp 1 F = F := by
  simp [polyOp]

private lemma polyOp_X (F : ℕ → ℤ) : polyOp X F = fwdDiff F := by
  simp [polyOp, fwdDiffLin]

private lemma polyOp_C (c : ℤ) (F : ℕ → ℤ) (a : ℕ) : polyOp (C c) F a = c * F a := by
  simp [polyOp]

private lemma polyOp_add (P Q : ℤ[X]) (F : ℕ → ℤ) : polyOp (P + Q) F = polyOp P F + polyOp Q F := by
  simp [polyOp]

private lemma polyOp_mul (P Q : ℤ[X]) (F : ℕ → ℤ) : polyOp (P * Q) F = polyOp P (polyOp Q F) := by
  simp [polyOp]

private lemma polyOp_X_pow (k : ℕ) (F : ℕ → ℤ) : polyOp (X ^ k) F = fwdDiff^[k] F := by
  induction k with
  | zero => simp [polyOp]
  | succ k ih =>
    rw [pow_succ', polyOp_mul, polyOp_X, ih, Function.iterate_succ_apply']

private lemma polyOp_one_add_X (F : ℕ → ℤ) (a : ℕ) : polyOp (1 + X) F a = F (a + 1) := by
  simp [polyOp_add, polyOp_one, polyOp_X, fwdDiff]

private lemma polyOp_one_add_X_pow (m : ℕ) (F : ℕ → ℤ) (a : ℕ) :
    polyOp ((1 + X) ^ m) F a = F (a + m) := by
  induction m generalizing a with
  | zero => simp [polyOp]
  | succ m ih =>
    rw [pow_succ', polyOp_mul, polyOp_one_add_X, ih]
    congr 1; omega

private lemma polyOp_sum {ι : Type*} (s : Finset ι) (P : ι → ℤ[X]) (F : ℕ → ℤ) (a : ℕ) :
    polyOp (∑ i ∈ s, P i) F a = ∑ i ∈ s, polyOp (P i) F a := by
  simp [polyOp, map_sum, LinearMap.sum_apply, Finset.sum_apply]

/-- Iterated forward difference expanded as an alternating binomial sum. -/
theorem fwdDiff_iter_eq_sum (k : ℕ) (F : ℕ → ℤ) (a : ℕ) :
    fwdDiff^[k] F a =
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * F (a + i) := by
  have hpoly : (X : ℤ[X]) ^ k =
      ∑ i ∈ range (k + 1), C ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) * (1 + X) ^ i := by
    have h1 : (X : ℤ[X]) = (1 + X) + (-1) := by ring
    conv_lhs => rw [h1, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [← polyOp_X_pow, hpoly, polyOp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyOp_mul, polyOp_C, polyOp_one_add_X_pow]

/-- Zero-padded univariate integer values of a Boolean function on `n` bits. -/
@[expose] def paddedUnivariate {n : ℕ} (f : BooleanFunction n) (t : ℕ) : ℤ :=
  if t ≤ n then bitVal ℤ (univariate f t) else 0

/-- The `j`-th integer Mahler coefficient of `f` (zero-padded above `n`). -/
@[expose] def mahlerCoeffZ {n : ℕ} (f : BooleanFunction n) (j : ℕ) : ℤ :=
  fwdDiff^[j] (paddedUnivariate f) 0

/-- The `j`-th Mahler coefficient of `f` over `ZMod m`. -/
@[expose] def mahlerCoeff (m : ℕ) {n : ℕ} (f : BooleanFunction n) (j : ℕ) : ZMod m :=
  (mahlerCoeffZ f j : ZMod m)

lemma mobiusCoeff_eq_mahlerCoeffZ {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    (S : Finset (Fin n)) :
    mobiusCoeff ℤ f S = mahlerCoeffZ f #S := by
  classical
  unfold mobiusCoeff subsetMobius mahlerCoeffZ
  rw [fwdDiff_iter_eq_sum]
  have hcardS : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hpart :
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) •
          bitVal ℤ (f fun i => decide (i ∈ T)) =
      ∑ i ∈ range (#S + 1),
        ∑ T ∈ S.powerset.filter (fun T => #T = i),
          (-1 : ℤ) ^ (#S - #T) * bitVal ℤ (f fun i => decide (i ∈ T)) := by
    simp_rw [zsmul_eq_mul]
    exact (Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (#S + 1))
      (fun T hT => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))) _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiS : i ≤ #S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hin : i ≤ n := hiS.trans hcardS
  have hfilt : S.powerset.filter (fun T => #T = i) = S.powersetCard i := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∀ T ∈ S.powersetCard i,
      (-1 : ℤ) ^ (#S - #T) * bitVal ℤ (f fun j => decide (j ∈ T)) =
        (-1 : ℤ) ^ (#S - i) * bitVal ℤ (univariate f i) := by
    intro T hT
    have hTi : #T = i := (Finset.mem_powersetCard.mp hT).2
    have hwt : weight (fun j : Fin n => decide (j ∈ T)) = i := by
      rw [weight]
      have heq : ({j : Fin n | decide (j ∈ T) = true} : Finset (Fin n)) = T := by
        ext j; simp
      rw [heq, hTi]
    rw [hTi, hf.apply_eq_univariate, hwt]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    zero_add]
  simp only [paddedUnivariate, hin, ↓reduceIte]
  ring

/-- For a symmetric Boolean function `f` on `n` bits, `modDegree m f ≤ D` if and only if
`mahlerCoeff m f ℓ = 0` for all `D < ℓ ≤ n`. -/
theorem modDegree_le_iff_mahlerCoeff (m : ℕ) {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) (D : ℕ) :
    modDegree m f ≤ D ↔ ∀ ℓ, D < ℓ → ℓ ≤ n → mahlerCoeff m f ℓ = 0 := by
  have hmob : ∀ S : Finset (Fin n), mobiusCoeff (ZMod m) f S = mahlerCoeff m f #S := fun S => by
    rw [← mobiusCoeff_intCast (ZMod m) f S, mobiusCoeff_eq_mahlerCoeffZ hf S, mahlerCoeff]
  rw [modDegree_le_iff_mobiusCoeff]
  constructor
  · intro h ℓ hD hℓn
    obtain ⟨S, -, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hℓn)
    have h0 := h S (hSc ▸ hD)
    rwa [hmob S, hSc] at h0
  · intro h S hS
    rw [hmob S]
    exact h #S hS ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))

/-! ### Fine–Wilf Periodicity Lemma on finite Boolean prefixes -/

/-- A Boolean sequence `g : ℕ → Bool` is `ℓ`-periodic on `{0, …, n}` if `g a = g b` whenever
`a, b ≤ n` and `ℓ ∣ (a - b)`. -/
@[expose] def IsPeriodicOn (n : ℕ) (g : ℕ → Bool) (ℓ : ℕ) : Prop :=
  ∀ a b, a ≤ n → b ≤ n → (ℓ : ℤ) ∣ (a : ℤ) - (b : ℤ) → g a = g b

lemma isPeriodicOn_iff_add (n d : ℕ) (hd : 1 ≤ d) (g : ℕ → Bool) :
    IsPeriodicOn n g d ↔ ∀ x, x + d ≤ n → g (x + d) = g x := by
  constructor
  · intro hp x hx
    exact hp (x + d) x hx (by omega) ⟨1, by push_cast; ring⟩
  · intro hstep a b ha hb hdvd
    have hind : ∀ k x, x + k * d ≤ n → g (x + k * d) = g x := by
      intro k
      induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        have h1 : x + (k + 1) * d = (x + k * d) + d := by ring
        rw [h1, hstep (x + k * d) (by omega), ih x (by omega)]
    rcases le_total a b with hab | hba
    · obtain ⟨c, hc⟩ := hdvd
      have hc0 : 0 ≤ -c := by
        have : (a : ℤ) - (b : ℤ) ≤ 0 := by omega
        nlinarith
      set k := (-c).toNat
      have hk_eq : (k : ℤ) = -c := by omega
      have hba_eq : b = a + k * d := by
        have : (b : ℤ) = (a : ℤ) + (k : ℤ) * (d : ℤ) := by nlinarith
        exact_mod_cast this
      rw [hba_eq, hind k a (by omega)]
    · obtain ⟨c, hc⟩ := hdvd
      have hc0 : 0 ≤ c := by
        have : 0 ≤ (a : ℤ) - (b : ℤ) := by omega
        nlinarith
      set k := c.toNat
      have hk_eq : (k : ℤ) = c := by omega
      have hab_eq : a = b + k * d := by
        have : (a : ℤ) = (b : ℤ) + (k : ℤ) * (d : ℤ) := by nlinarith
        exact_mod_cast this
      rw [hab_eq, hind k b (by omega)]

/-- Fine–Wilf Periodicity Lemma: any Boolean sequence `g` on `{0, …, n}` that is both `a`-periodic
and `b`-periodic with `gcd(a, b) = 1`, `a, b ≥ 1`, and `n ≥ a + b - 2` is constant on
`{0, …, n}`. -/
theorem fine_wilf_periodicity :
    ∀ {a b n : ℕ} {g : ℕ → Bool}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b - 2 ≤ n →
      IsPeriodicOn n g a → IsPeriodicOn n g b →
      ∀ x ≤ n, ∀ y ≤ n, g x = g y := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    intro n g ha hb hcop hn hpa hpb
    suffices hle : ∀ a' b' n' (g' : ℕ → Bool), a' + b' = s → a' ≤ b' → 1 ≤ a' → 1 ≤ b' →
        Nat.Coprime a' b' → a' + b' - 2 ≤ n' →
        IsPeriodicOn n' g' a' → IsPeriodicOn n' g' b' →
        ∀ x ≤ n', ∀ y ≤ n', g' x = g' y by
      rcases le_total a b with hab | hba
      · exact hle a b n g hsum hab ha hb hcop (by omega) hpa hpb
      · exact hle b a n g (by omega) hba hb ha hcop.symm (by omega) hpb hpa
    clear hsum hn hpa hpb hcop ha hb a b n g
    intro a b n g hsum hab ha hb hcop hn hpa hpb
    by_cases ha1 : a = 1
    · subst ha1
      intro x hx y hy
      exact hpa x y hx hy (by simp)
    · have hlt : a < b := by
        rcases lt_or_eq_of_le hab with h | rfl
        · exact h
        · exfalso; exact ha1 (by simpa [Nat.Coprime] using hcop)
      set b' := b - a
      have hb' : 1 ≤ b' := by omega
      have hcop' : Nat.Coprime a b' := by
        have h := (Nat.coprime_self_add_right (m := a) (n := b')).mp
        rw [Nat.add_sub_cancel' (le_of_lt hlt)] at h
        exact h hcop
      have hpa' : IsPeriodicOn (n - a) g a := fun x y hx hy hdvd =>
        hpa x y (by omega) (by omega) hdvd
      have hpb' : IsPeriodicOn (n - a) g b' := by
        rw [isPeriodicOn_iff_add (n - a) b' hb']
        intro x hx
        have hxb : x + b ≤ n := by omega
        have hxa : x + b' + a = x + b := by omega
        have h1 := (isPeriodicOn_iff_add n a ha g).mp hpa (x + b') (by omega)
        have h2 := (isPeriodicOn_iff_add n b hb g).mp hpb x hxb
        rw [hxa] at h1
        exact h1.symm.trans h2
      have hconst_small : ∀ x ≤ n - a, ∀ y ≤ n - a, g x = g y :=
        ih (a + b') (by omega) rfl ha hb' hcop' (by omega) hpa' hpb'
      have h0 : ∀ x ≤ n, g x = g 0 := by
        intro x hx
        have hmod_lt : x % a < a := Nat.mod_lt x (by omega)
        have hmod_le : x % a ≤ n - a := by omega
        have h1 : g x = g (x % a) := by
          refine hpa x (x % a) hx (by omega) ?_
          have hdm : a * (x / a) + x % a = x := Nat.div_add_mod x a
          refine ⟨(x / a : ℕ), ?_⟩
          omega
        exact h1.trans (hconst_small (x % a) hmod_le 0 (Nat.zero_le _))
      intro x hx y hy
      exact (h0 x hx).trans (h0 y hy).symm

end CslibFrontier.Computability.QueryComplexity
