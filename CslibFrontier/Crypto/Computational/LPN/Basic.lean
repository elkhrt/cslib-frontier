/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Distributional.Search
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Search Learning Parity with Noise (LPN) and Sparse Variants

This module defines binary and finite-field Bernoulli noise distributions together with their
$k$-fold additive convolution laws, the distributional Search-LPN problem and its exact-weight and
approximately sparse variants over finite fields (using `DistributionalSearchProblem`),
and the horizontal block-combining reduction relating $k$ independent LPN instances to a single
$(kn)$-dimensional LPN instance under convolved noise.

## Main definitions

* `Cslib.Crypto.LPN.bernoulliZMod2`, `Cslib.Crypto.LPN.theta`: binary Bernoulli noise over `ZMod 2`
  and its $k$-fold XOR convolution parameter $\theta_k(\eta) = \frac{1 - (1 - 2\eta)^k}{2}$.
* `Cslib.Crypto.LPN.bernoulliField`, `Cslib.Crypto.LPN.phi`: generalized Bernoulli noise over a
  finite field `F` and its $k$-fold additive convolution parameter
  $\phi_k(\eta) = 1 - (1 - \eta)^k$.
* `Cslib.Crypto.LPN.lpnMatrixPMF`, `Cslib.Crypto.LPN.lpnSampleDist`, `Cslib.Crypto.LPN.lpnProblem`:
  generic Search-LPN distributional search problem parameterized by row and error laws.
* `Cslib.Crypto.LPN.exactWeightRowDist`, `Cslib.Crypto.LPN.approxSparseRowDistBinary`,
  `Cslib.Crypto.LPN.approxSparseRowDistField`: exact-weight and approximately sparse row laws.
* `Cslib.Crypto.LPN.lpnBinary`, `Cslib.Crypto.LPN.lpnField`,
  `Cslib.Crypto.LPN.lpnBinaryExactSparse`, `Cslib.Crypto.LPN.lpnBinaryApproxSparse`,
  `Cslib.Crypto.LPN.lpnFieldExactSparse`, `Cslib.Crypto.LPN.lpnFieldApproxSparse`: the six
  standard dense and sparse Search-LPN problems.
* `Cslib.Crypto.LPN.combineMatrices`, `Cslib.Crypto.LPN.combineSecrets`,
  `Cslib.Crypto.LPN.lpnProductProblem`, `Cslib.Crypto.LPN.lpnProductSolver`: horizontal
  block-combining reduction for $k$-fold independent Search-LPN.

## Main results

* `Cslib.Crypto.LPN.sum_bernoulliZMod2_eq`: exact $k$-fold XOR convolution law of `bernoulliZMod2`.
* `Cslib.Crypto.LPN.sum_bernoulliField_eq`: exact $k$-fold sum convolution law of `bernoulliField`.
* `Cslib.Crypto.LPN.lpnField_zmod2_eq_lpnBinary`,
  `Cslib.Crypto.LPN.lpnFieldApproxSparse_zmod2_eq_lpnBinaryApproxSparse`: specialization of
  finite-field LPN to `ZMod 2`.
* `Cslib.Crypto.LPN.lpnProduct_experiment_eq`: exact experiment equivalence between a solver for
  $(kn)$-dimensional LPN with convolved noise and the induced solver for $k$-fold product LPN.
-/

public section

namespace Cslib.Crypto.LPN

open Matrix Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF


/-! ### : Binary and General $q$-ary Bernoulli Distributions -/

/-- Binary Bernoulli distribution $\mathrm{Ber}(\eta)$ on `ZMod 2`:
returns `1` with probability `η` and `0` with probability `1 - η`. -/
noncomputable def bernoulliZMod2 (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ if x = 1 then ENNReal.ofReal η else ENNReal.ofReal (1 - η))
    (by
      change ∑ x : Fin 2,
          (if (x : ZMod 2) = 1 then ENNReal.ofReal η else ENNReal.ofReal (1 - η)) = 1
      rw [Fin.sum_univ_two]
      have h01 : ((0 : Fin 2) : ZMod 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one])

/-- Mass of `bernoulliZMod2` at `1`. -/
@[simp]
theorem bernoulliZMod2_apply_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    bernoulliZMod2 η h0 h1 1 = ENNReal.ofReal η := by
  simp [bernoulliZMod2]

/-- Mass of `bernoulliZMod2` at `0`. -/
@[simp]
theorem bernoulliZMod2_apply_zero {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    bernoulliZMod2 η h0 h1 0 = ENNReal.ofReal (1 - η) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [bernoulliZMod2, h01]

/-- Real mass of `bernoulliZMod2` at `1`. -/
theorem bernoulliZMod2_toReal_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (bernoulliZMod2 η h0 h1 1).toReal = η := by
  rw [bernoulliZMod2_apply_one, ENNReal.toReal_ofReal h0]

/-- Real mass of `bernoulliZMod2` at `0`. -/
theorem bernoulliZMod2_toReal_zero {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (bernoulliZMod2 η h0 h1 0).toReal = 1 - η := by
  rw [bernoulliZMod2_apply_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

/-- Noise rate of the XOR of $k$ independent $\mathrm{Ber}(\eta)$ variables:
$\theta_k(\eta) = \frac{1 - (1 - 2\eta)^k}{2}$. -/
@[expose] noncomputable def theta (k : ℕ) (η : ℝ) : ℝ :=
  (1 - (1 - 2 * η) ^ k) / 2

/-- For $\eta \in [0, 1]$, $\theta_k(\eta)$ lies in $[0, 1]$. -/
theorem theta_mem_Icc (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    theta k η ∈ Set.Icc 0 1 := by
  have habs : |1 - 2 * η| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : |(1 - 2 * η) ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) habs
  rcases abs_le.mp hpow with ⟨hl, hu⟩
  exact ⟨by dsimp [theta]; linarith, by dsimp [theta]; linarith⟩

/-- One-step recurrence for `theta`. -/
theorem theta_succ (k : ℕ) (η : ℝ) :
    theta (k + 1) η = theta k η * (1 - η) + (1 - theta k η) * η := by
  dsimp [theta]
  ring

/-- Upper bound $\theta_k(\eta) \le k \eta$ for $\eta \in [0, 1/2]$. -/
theorem theta_le_mul (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    theta k η ≤ k * η := by
  induction k with
  | zero => simp [theta]
  | succ k ih =>
    have hθ0 : 0 ≤ theta k η := (theta_mem_Icc k h0 (by linarith)).1
    rw [theta_succ]
    push_cast
    nlinarith

private theorem bernoulliZMod2_add_bernoulliZMod2 {η₁ η₂ : ℝ}
    (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1) :
    ((bernoulliZMod2 η₁ h₁0 h₁1).bind fun x ↦
      (bernoulliZMod2 η₂ h₂0 h₂1).map fun y ↦ x + y) =
      bernoulliZMod2 (η₁ * (1 - η₂) + (1 - η₁) * η₂)
        (by nlinarith) (by nlinarith) := by
  ext z
  have hsum : (bernoulliZMod2 η₁ h₁0 h₁1).bind
      (fun x ↦ (bernoulliZMod2 η₂ h₂0 h₂1).map fun y ↦ x + y) z =
      ∑ x : ZMod 2, bernoulliZMod2 η₁ h₁0 h₁1 x * bernoulliZMod2 η₂ h₂0 h₂1 (z - x) := by
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (z - x)]
    · simp
    · intro y _ hy
      have hne : ¬(z = x + y) := fun hzx ↦ hy (eq_sub_of_add_eq' hzx.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hsum2 :
      (∑ x : ZMod 2, bernoulliZMod2 η₁ h₁0 h₁1 x * bernoulliZMod2 η₂ h₂0 h₂1 (z - x)) =
      bernoulliZMod2 η₁ h₁0 h₁1 0 * bernoulliZMod2 η₂ h₂0 h₂1 (z - 0) +
      bernoulliZMod2 η₁ h₁0 h₁1 1 * bernoulliZMod2 η₂ h₂0 h₂1 (z - 1) := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  rw [hsum2]
  have h1m : 1 - (η₁ * (1 - η₂) + (1 - η₁) * η₂) = (1 - η₁) * (1 - η₂) + η₁ * η₂ := by ring
  have hz : z = 0 ∨ z = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z
  rcases hz with rfl | rfl
  · have h01 : (0 : ZMod 2) - 1 = 1 := by decide
    simp only [sub_zero, h01, bernoulliZMod2_apply_zero, bernoulliZMod2_apply_one, h1m]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h₁0,
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  · simp only [sub_zero, sub_self, bernoulliZMod2_apply_zero, bernoulliZMod2_apply_one]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h₁0,
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), add_comm]

/-- The sum (XOR) of $k$ independent $\mathrm{Ber}(\eta)$ random variables over $\mathbb{F}_2$
follows $\mathrm{Ber}(\theta_k(\eta))$. -/
theorem sum_bernoulliZMod2_eq (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) k).map (fun x ↦ ∑ i, x i) =
      bernoulliZMod2 (theta k η) (theta_mem_Icc k h0 h1).1 (theta_mem_Icc k h0 h1).2 := by
  induction k with
  | zero =>
    ext z
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.elim0 : Fin 0 → ZMod 2)
      (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h0_eq : theta 0 η = 0 := by simp [theta]
    have hz : z = 0 ∨ z = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z
    rcases hz with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceIte,
        h0_eq, Cslib.Probability.PMF.iid, PMF.pure_apply, bernoulliZMod2_apply_zero, sub_zero,
        ENNReal.ofReal_one]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [Finset.univ_eq_empty, Finset.sum_empty, h10, ↓reduceIte,
        h0_eq, bernoulliZMod2_apply_one, ENNReal.ofReal_zero]
  | succ k ih =>
    have hsplit :
        (Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) (k + 1)).map (fun x ↦ ∑ i, x i) =
          ((Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) k).map (fun x ↦ ∑ i, x i)).bind
            fun s ↦ (bernoulliZMod2 η h0 h1).map fun y ↦ s + y := by
      have hiid : Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) (k + 1) =
          (Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) k).bind fun v ↦
            (bernoulliZMod2 η h0 h1).map fun y ↦ Fin.snoc v y := by
        ext x
        rw [Cslib.Probability.PMF.iid_apply, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (Fin.init x)]
        · rw [Cslib.Probability.PMF.iid_apply, PMF.map_apply, tsum_fintype,
            Finset.sum_eq_single (x (Fin.last k))]
          · simp [Fin.snoc_init_self, Fin.prod_univ_castSucc, Fin.init]
          · intro y _ hy
            have hne : ¬(x = Fin.snoc (Fin.init x) y) := fun hEq ↦ by
              have hlast := congrArg (fun f ↦ f (Fin.last k)) hEq
              simp only [Fin.snoc_last] at hlast
              exact hy hlast.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv
          have hzero : (bernoulliZMod2 η h0 h1).map (fun y ↦ Fin.snoc v y) x = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hne : ¬(x = Fin.snoc v y) := fun hEq ↦ by
              apply hv
              funext i
              have hi := congrArg (fun f ↦ f i.castSucc) hEq
              simpa [Fin.init] using hi.symm
            simp [hne]
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hiid, PMF.map_bind, PMF.bind_map]
      congr 1
      funext v
      rw [PMF.map_comp]
      congr 1
      funext y
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsplit, ih, bernoulliZMod2_add_bernoulliZMod2]
    congr 1
    exact (theta_succ k η).symm

/-- The general $q$-ary Bernoulli distribution $\mathrm{Ber}_q(\eta)$ on any
finite type `F` with `0 : F`: puts mass `(1 - η) + η / q` on `0` and `η / q` on each nonzero
element of `F`. -/
noncomputable def bernoulliField (F : Type*) [Fintype F] [Zero F]
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : PMF F := by
  classical
  exact PMF.ofFintype
    (fun x : F ↦ if x = 0 then ENNReal.ofReal ((1 - η) + η / Fintype.card F)
      else ENNReal.ofReal (η / Fintype.card F))
    (by
      have hcard_one : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
      have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr hcard_one
      have hsum :
          (∑ x : F, if x = 0 then ENNReal.ofReal ((1 - η) + η / Fintype.card F)
            else ENNReal.ofReal (η / Fintype.card F)) =
          ENNReal.ofReal ((1 - η) + η / Fintype.card F) +
            ∑ x ∈ Finset.univ.erase (0 : F), ENNReal.ofReal (η / Fintype.card F) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [Finset.ne_of_mem_erase hx]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
        Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
        rw [Nat.cast_sub hcard_one, Nat.cast_one]
      rw [hcast]
      have heq : (1 - η) + η / (Fintype.card F : ℝ) +
          ((Fintype.card F : ℝ) - 1) * (η / (Fintype.card F : ℝ)) = 1 := by
        field_simp [hcard_pos.ne']
        ring
      rw [heq, ENNReal.ofReal_one])

/-- Exact pointwise mass of `bernoulliField`. -/
theorem bernoulliField_apply {F : Type*} [Fintype F] [Zero F] [DecidableEq F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : F) :
    bernoulliField F η h0 h1 x =
      if x = 0 then ENNReal.ofReal ((1 - η) + η / Fintype.card F)
      else ENNReal.ofReal (η / Fintype.card F) := by
  classical
  simp only [bernoulliField, PMF.ofFintype_apply]
  by_cases hx : x = 0 <;> simp [hx]

/-- Real pointwise mass of `bernoulliField` at `0`. -/
@[simp]
theorem bernoulliField_toReal_zero {F : Type*} [Fintype F] [Zero F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (bernoulliField F η h0 h1 0).toReal = (1 - η) + η / Fintype.card F := by
  classical
  rw [bernoulliField_apply]
  simp only [↓reduceIte, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - η) + η / Fintype.card F)]

/-- Real pointwise mass of `bernoulliField` at any nonzero `x : F`. -/
theorem bernoulliField_toReal_ne_zero {F : Type*} [Fintype F] [Zero F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {x : F} (hx : x ≠ 0) :
    (bernoulliField F η h0 h1 x).toReal = η / Fintype.card F := by
  classical
  rw [bernoulliField_apply]
  simp only [hx, ↓reduceIte, ENNReal.toReal_ofReal (by positivity : 0 ≤ η / Fintype.card F)]

/-- Probability that a $\mathrm{Ber}_q(\eta)$ sample is nonzero equals $(1 - 1/q)\eta$. -/
theorem bernoulliField_prob_ne_zero {F : Type*} [Fintype F] [Zero F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((bernoulliField F η h0 h1).toOuterMeasure {x | x ≠ 0}).toReal =
      (1 - 1 / (Fintype.card F : ℝ)) * η := by
  have hcomp : ({x : F | x ≠ 0} : Set F)ᶜ = {0} := by
    ext x; simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (bernoulliField F η h0 h1) {x : F | x ≠ 0}
  rw [hcomp, PMF.toOuterMeasure_apply_singleton, bernoulliField_toReal_zero] at hadd
  linarith [show (1 - 1 / (Fintype.card F : ℝ)) * η = η - η / Fintype.card F by ring]

/-- Equivalence of binary $\mathrm{Ber}(\eta)$ and $\mathrm{Ber}_2(2\eta)$ for
$\eta \in [0, 1/2]$. -/
theorem bernoulliField_zmod2_eq_bernoulliZMod2 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    bernoulliField (ZMod 2) (2 * η) (by linarith) (by linarith) =
      bernoulliZMod2 η h0 (by linarith) := by
  ext x
  rw [bernoulliField_apply]
  fin_cases x
  · change (if (0 : ZMod 2) = 0 then
        ENNReal.ofReal ((1 - 2 * η) + 2 * η / (Fintype.card (ZMod 2) : ℝ))
      else ENNReal.ofReal (2 * η / (Fintype.card (ZMod 2) : ℝ))) =
      bernoulliZMod2 η h0 (by linarith) 0
    simp only [↓reduceIte, ZMod.card, Nat.cast_ofNat, bernoulliZMod2_apply_zero]
    congr 1; ring
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    change (if (1 : ZMod 2) = 0 then
        ENNReal.ofReal ((1 - 2 * η) + 2 * η / (Fintype.card (ZMod 2) : ℝ))
      else ENNReal.ofReal (2 * η / (Fintype.card (ZMod 2) : ℝ))) =
      bernoulliZMod2 η h0 (by linarith) 1
    simp only [hne, ↓reduceIte, ZMod.card, Nat.cast_ofNat, bernoulliZMod2_apply_one]
    congr 1; ring

/-- Noise rate of the sum of $k$ independent $\mathrm{Ber}_q(\eta)$ variables:
$\phi_k(\eta) = 1 - (1 - \eta)^k$. -/
@[expose] noncomputable def phi (k : ℕ) (η : ℝ) : ℝ :=
  1 - (1 - η) ^ k

/-- For $\eta \in [0, 1]$, $\phi_k(\eta) \in [0, 1]$. -/
theorem phi_mem_Icc (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    phi k η ∈ Set.Icc 0 1 := by
  have hpow0 : 0 ≤ (1 - η) ^ k := pow_nonneg (by linarith) k
  have hpow1 : (1 - η) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact ⟨by dsimp [phi]; linarith, by dsimp [phi]; linarith⟩

/-- One-step recurrence for `phi`. -/
theorem phi_succ (k : ℕ) (η : ℝ) :
    phi (k + 1) η = phi k η + (1 - phi k η) * η := by
  dsimp [phi]
  ring

/-- Upper bound $\phi_k(\eta) \le k \eta$ for $\eta \in [0, 1]$. -/
theorem phi_le_mul (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    phi k η ≤ k * η := by
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    have hφ0 : 0 ≤ phi k η := (phi_mem_Icc k h0 h1).1
    rw [phi_succ]
    push_cast
    nlinarith

/-- Convolution of two general Bernoulli distributions on a finite additive group. -/
private theorem bernoulliField_add_bernoulliField {F : Type*} [AddGroup F] [Fintype F]
    {η₁ η₂ : ℝ} (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1) :
    ((bernoulliField F η₁ h₁0 h₁1).bind fun x ↦
      (bernoulliField F η₂ h₂0 h₂1).map fun y ↦ x + y) =
      bernoulliField F (η₁ + (1 - η₁) * η₂) (by nlinarith) (by nlinarith) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  ext z
  rw [PMF.bind_apply, tsum_fintype]
  have hinner : ∀ x : F,
      ((bernoulliField F η₂ h₂0 h₂1).map fun y ↦ x + y) z =
        bernoulliField F η₂ h₂0 h₂1 (-x + z) := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (-x + z)]
    · simp
    · intro y _ hy
      have hne : ¬(z = x + y) := fun hEq ↦ hy (by rw [hEq, neg_add_cancel_left])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  -- Split the mass of `bernoulliField F η₁` as `(1 - η₁) δ_0 + (η₁ / q) * 1`
  have hsplit : ∀ x : F,
      bernoulliField F η₁ h₁0 h₁1 x * bernoulliField F η₂ h₂0 h₂1 (-x + z) =
        (if x = 0 then ENNReal.ofReal (1 - η₁) * bernoulliField F η₂ h₂0 h₂1 z else 0) +
        ENNReal.ofReal (η₁ / Fintype.card F) * bernoulliField F η₂ h₂0 h₂1 (-x + z) := fun x ↦ by
    rw [bernoulliField_apply]
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte, neg_zero, zero_add]
      rw [ENNReal.ofReal_add (sub_nonneg.mpr h₁1) (by positivity), add_mul]
    · simp [hx]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hfirst :
      (∑ x : F, if x = 0 then ENNReal.ofReal (1 - η₁) * bernoulliField F η₂ h₂0 h₂1 z else 0) =
        ENNReal.ofReal (1 - η₁) * bernoulliField F η₂ h₂0 h₂1 z := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsecond :
      (∑ x : F, ENNReal.ofReal (η₁ / Fintype.card F) * bernoulliField F η₂ h₂0 h₂1 (-x + z)) =
        ENNReal.ofReal (η₁ / Fintype.card F) := by
    rw [← Finset.mul_sum]
    have hbij : (∑ x : F, bernoulliField F η₂ h₂0 h₂1 (-x + z)) =
        ∑ y : F, bernoulliField F η₂ h₂0 h₂1 y := by
      refine Fintype.sum_equiv ((Equiv.neg F).trans (Equiv.addRight z)) _ _ fun x ↦ rfl
    have hsum1 : ∑ y : F, bernoulliField F η₂ h₂0 h₂1 y = 1 := by
      simpa [tsum_fintype] using (bernoulliField F η₂ h₂0 h₂1).tsum_coe
    rw [hbij, hsum1, mul_one]
  rw [hfirst, hsecond, bernoulliField_apply, bernoulliField_apply]
  by_cases hz : z = 0
  · simp only [hz, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h₁1),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hcard_pos.ne']
    ring
  · simp only [hz, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h₁1),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hcard_pos.ne']
    ring

/-- The sum of $k$ independent $\mathrm{Ber}_q(\eta)$ random variables over any finite additive
group `F` follows $\mathrm{Ber}_q(\phi_k(\eta))$. -/
theorem sum_bernoulliField_eq {F : Type*} [AddCommGroup F] [Fintype F]
    (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) k).map (fun x ↦ ∑ i, x i) =
      bernoulliField F (phi k η) (phi_mem_Icc k h0 h1).1 (phi_mem_Icc k h0 h1).2 := by
  classical
  induction k with
  | zero =>
    ext z
    rw [PMF.map_apply, tsum_fintype, bernoulliField_apply]
    have h0_eq : phi 0 η = 0 := by simp [phi]
    have hdef : (default : Fin 0 → F) = Fin.elim0 := Subsingleton.elim _ _
    by_cases hz : z = 0
    · subst hz
      simp [h0_eq, hdef, Cslib.Probability.PMF.iid]
    · simp [hz, h0_eq]
  | succ k ih =>
    have hsplit :
        (Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) (k + 1)).map (fun x ↦ ∑ i, x i) =
          ((Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) k).map (fun x ↦ ∑ i, x i)).bind
            fun s ↦ (bernoulliField F η h0 h1).map fun y ↦ s + y := by
      have hiid : Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) (k + 1) =
          (Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) k).bind fun v ↦
            (bernoulliField F η h0 h1).map fun y ↦ Fin.snoc v y := by
        ext x
        rw [Cslib.Probability.PMF.iid_apply, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (Fin.init x)]
        · rw [Cslib.Probability.PMF.iid_apply, PMF.map_apply, tsum_fintype,
            Finset.sum_eq_single (x (Fin.last k))]
          · simp [Fin.snoc_init_self, Fin.prod_univ_castSucc, Fin.init]
          · intro y _ hy
            have hne : ¬(x = Fin.snoc (Fin.init x) y) := fun hEq ↦ by
              have hlast := congrArg (fun f ↦ f (Fin.last k)) hEq
              simp only [Fin.snoc_last] at hlast
              exact hy hlast.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv
          have hzero : (bernoulliField F η h0 h1).map (fun y ↦ Fin.snoc v y) x = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hne : ¬(x = Fin.snoc v y) := fun hEq ↦ by
              apply hv
              funext i
              have hi := congrArg (fun f ↦ f i.castSucc) hEq
              simpa [Fin.init] using hi.symm
            simp [hne]
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hiid, PMF.map_bind, PMF.bind_map]
      congr 1
      funext v
      rw [PMF.map_comp]
      congr 1
      funext y
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsplit, ih, bernoulliField_add_bernoulliField]
    congr 1
    exact (phi_succ k η).symm

/-- Scaling a $\mathrm{Ber}_q(\eta)$ random variable by a nonzero element of a finite field leaves
its distribution invariant. -/
theorem bernoulliField_map_mul_left {F : Type*} [Field F] [Fintype F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {c : F} (hc : c ≠ 0) :
    (bernoulliField F η h0 h1).map (fun x ↦ c * x) = bernoulliField F η h0 h1 := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (c⁻¹ * y)]
  · rw [mul_inv_cancel_left₀ hc y]
    simp only [↓reduceIte]
    rw [bernoulliField_apply, bernoulliField_apply]
    have hiff : c⁻¹ * y = 0 ↔ y = 0 := by simp [hc]
    simp [hiff]
  · intro x _ hx
    have hne : ¬(y = c * x) := fun hEq ↦ hx (by rw [hEq, inv_mul_cancel_left₀ hc])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### : LPN Distributions and Distributional Search Problems -/

/-- Distribution on `m × n` matrices over `F` obtained by sampling `m` independent rows from
`rowDist`. -/
noncomputable def lpnMatrixPMF {F : Type} {n : ℕ}
    (rowDist : PMF (Fin n → F)) (m : ℕ) : PMF (Matrix (Fin m) (Fin n) F) :=
  (PMF.iid rowDist m).map Matrix.of

/-- Pointwise mass of `lpnMatrixPMF`. -/
theorem lpnMatrixPMF_apply {F : Type} [Finite F] {n : ℕ}
    (rowDist : PMF (Fin n → F)) (m : ℕ) (A : Matrix (Fin m) (Fin n) F) :
    lpnMatrixPMF rowDist m A = ∏ i : Fin m, rowDist (A i) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [lpnMatrixPMF, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i ↦ A i)]
  · split_ifs with h
    · exact PMF.iid_apply rowDist (fun i ↦ A i)
    · exact absurd rfl h
  · intro f _ hf
    have hne : ¬(A = Matrix.of f) := fun h ↦ hf (by rw [h]; rfl)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- When `rowDist` is uniform over `Fin n → F`, `lpnMatrixPMF rowDist m` assigns uniform mass
`(|F|^(m * n))⁻¹` to every `m × n` matrix. -/
theorem lpnMatrixPMF_uniform_apply {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) F) :
    lpnMatrixPMF (PMF.uniformOfFintype (Fin n → F)) m A =
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ≥0∞)⁻¹ := by
  rw [lpnMatrixPMF_apply]
  simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Matrix (Fin m) (Fin n) F) = Fintype.card (Fin n → F) ^ m := by
    change Fintype.card (Fin m → Fin n → F) = Fintype.card (Fin n → F) ^ m
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow]

/-- Joint distribution of `(A, s, e)` for an LPN instance with row distribution `rowDist`,
uniform secret `s : Fin n → F`, and i.i.d. error coordinates `e ~ errDist^m`. -/
noncomputable def lpnSampleDist {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    PMF (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
  (lpnMatrixPMF rowDist m).bind fun A ↦
    (PMF.uniformOfFintype (Fin n → F)).bind fun s ↦
      (PMF.iid errDist m).map fun e ↦ (A, s, e)

/-- Pointwise mass of `lpnSampleDist`. -/
theorem lpnSampleDist_apply {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (A : Matrix (Fin m) (Fin n) F) (s : Fin n → F) (e : Fin m → F) :
    lpnSampleDist m n rowDist errDist (A, s, e) =
      lpnMatrixPMF rowDist m A * PMF.uniformOfFintype (Fin n → F) s *
        PMF.iid errDist m e := by
  classical
  rw [lpnSampleDist, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single A]
  · rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single e]
      · simp [mul_assoc]
      · intro e' _ he'
        have hne : ¬((A, s, e) = (A, s, e')) := fun h ↦
          he' (by injection h with _ h2; injection h2 with _ heq; exact heq.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hs'
      have hzero : ((PMF.iid errDist m).map fun e' ↦ (A, s', e')) (A, s, e) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        have hne : ¬((A, s, e) = (A, s', e')) := fun h ↦
          hs' (by injection h with _ h2; injection h2 with hs_eq; exact hs_eq.symm)
        simp [hne]
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro A' _ hA'
    have hzero : ((PMF.uniformOfFintype (Fin n → F)).bind fun s' ↦
        (PMF.iid errDist m).map fun e' ↦ (A', s', e')) (A, s, e) = 0 := by
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hzero2 : ((PMF.iid errDist m).map fun e' ↦ (A', s', e')) (A, s, e) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        have hne : ¬((A, s, e) = (A', s', e')) := fun h ↦
          hA' (by injection h with hA_eq; exact hA_eq.symm)
        simp [hne]
      simp [hzero2]
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal distribution of the observable LPN pair `(A, A *ᵥ s + e)`. -/
noncomputable def lpnInputDist {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    PMF (Matrix (Fin m) (Fin n) F × (Fin m → F)) :=
  (lpnSampleDist m n rowDist errDist).map fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2)

/-- Characterization of `lpnInputDist` as the pushforward of `lpnSampleDist`. -/
theorem lpnInputDist_eq {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    lpnInputDist m n rowDist errDist =
      (lpnSampleDist m n rowDist errDist).map fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2) := by
  rfl

/-- General Search-LPN distributional search problem: sample
`(A, s, e) ~ lpnSampleDist m n rowDist errDist`, observe `(A, A *ᵥ s + e)`, and accept `s' = s`. -/
@[expose] noncomputable def lpnProblem {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) where
  distribution := lpnSampleDist m n rowDist errDist
  observe := fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2)
  accepts := fun t s' ↦ s' = t.2.1



/-- The finite set $X_{q, n, \sigma}$ of vectors in `Fin n → F` of exact Hamming weight `σ`. -/
noncomputable def exactWeightFinset (F : Type) [Fintype F] [Zero F] (n σ : ℕ) :
    Finset (Fin n → F) := by
  classical
  exact Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v = σ

/-- `exactWeightFinset F n σ` is nonempty whenever `σ ≤ n` and `2 ≤ Fintype.card F`. -/
theorem exactWeightFinset_nonempty {F : Type} [Fintype F] [Zero F]
    {n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) :
    (exactWeightFinset F n σ).Nonempty := by
  classical
  have h1 : 1 < Fintype.card F := by omega
  obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card h1 (0 : F)
  refine ⟨fun i : Fin n ↦ if (i : ℕ) < σ then c else 0, ?_⟩
  simp only [exactWeightFinset, Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (if (i : ℕ) < σ then c else 0) ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < σ := by
    ext i
    by_cases hi : (i : ℕ) < σ <;> simp [hi, hc]
  rw [hfilt]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < σ).card = (Finset.range σ).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro k hk
      have hk_lt : k < σ := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk_lt hσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Membership characterization for `exactWeightFinset`. -/
theorem mem_exactWeightFinset {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ : ℕ} {v : Fin n → F} :
    v ∈ exactWeightFinset F n σ ↔ hammingNorm v = σ := by
  classical
  simp only [exactWeightFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  convert Iff.rfl

/-- Uniform distribution on vectors in `Fin n → F` of exact Hamming weight `σ`. -/
noncomputable def exactWeightRowDist (F : Type) [Fintype F] [Zero F]
    (n σ : ℕ) (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) : PMF (Fin n → F) :=
  PMF.uniformOfFinset (exactWeightFinset F n σ) (exactWeightFinset_nonempty hσ hq)

/-- Pointwise mass of `exactWeightRowDist`. -/
theorem exactWeightRowDist_apply {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) (v : Fin n → F) :
    exactWeightRowDist F n σ hσ hq v =
      if hammingNorm v = σ then ((exactWeightFinset F n σ).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [exactWeightRowDist, PMF.uniformOfFinset_apply]
  by_cases hv : hammingNorm v = σ
  · have hm : v ∈ exactWeightFinset F n σ := mem_exactWeightFinset.mpr hv
    simp [hv, hm]
  · have hm : v ∉ exactWeightFinset F n σ := fun h ↦ hv (mem_exactWeightFinset.mp h)
    simp [hv, hm]

/-- Row distribution $(\mathrm{Ber}(\sigma / n))^n$ for binary approximate-sparse LPN. -/
@[expose] noncomputable def approxSparseRowDistBinary (n σ : ℕ) (hn : 0 < n) (hσ : σ ≤ n) :
    PMF (Fin n → ZMod 2) :=
  PMF.iid
    (bernoulliZMod2 ((σ : ℝ) / n) (by positivity)
      ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hσ))) n

/-- Row distribution $(\mathrm{Ber}_q(q\sigma / ((q - 1) n)))^n$ for $q$-ary approximate-sparse
LPN. -/
@[expose] noncomputable def approxSparseRowDistField (F : Type) [Fintype F] [Zero F]
    (n σ : ℕ) (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) : PMF (Fin n → F) :=
  PMF.iid
    (bernoulliField F
      ((Fintype.card F : ℝ) * (σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)))
      (by
        have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
        have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
        positivity)
      (by
        have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
        have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_one (mul_pos hsub hn0)]
        have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hσ)) n

/-- Binary dense Search-$\mathrm{LPN}_{\eta, n, m}$. -/
@[expose] noncomputable def lpnBinary (m n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2))
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) (Fin n → ZMod 2) :=
  lpnProblem m n (PMF.uniformOfFintype (Fin n → ZMod 2)) (bernoulliZMod2 η h0 h1)

/-- General $q$-ary dense Search-$\mathrm{LPN}_{q, \eta, n, m}$. -/
@[expose] noncomputable def lpnField (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) :=
  lpnProblem m n (PMF.uniformOfFintype (Fin n → F)) (bernoulliField F η h0 h1)

/-- Binary exact-sparse Search-$\mathrm{LPN}_{\eta, n, m}^{= \sigma}$. -/
@[expose] noncomputable def lpnBinaryExactSparse (m n σ : ℕ) (η : ℝ)
    (hσ : σ ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2))
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) (Fin n → ZMod 2) :=
  lpnProblem m n (exactWeightRowDist (ZMod 2) n σ hσ (by decide)) (bernoulliZMod2 η h0 h1)

/-- Binary approximate-sparse Search-$\mathrm{LPN}_{\eta, n, m}^{\approx \sigma}$. -/
@[expose] noncomputable def lpnBinaryApproxSparse (m n σ : ℕ) (η : ℝ)
    (hn : 0 < n) (hσ : σ ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2))
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) (Fin n → ZMod 2) :=
  lpnProblem m n (approxSparseRowDistBinary n σ hn hσ) (bernoulliZMod2 η h0 h1)

/-- General $q$-ary exact-sparse Search-$\mathrm{LPN}_{q, \eta, n, m}^{= \sigma}$. -/
@[expose] noncomputable def lpnFieldExactSparse (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m n σ : ℕ) (η : ℝ) (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) :=
  lpnProblem m n (exactWeightRowDist F n σ hσ hq) (bernoulliField F η h0 h1)

/-- General $q$-ary approximate-sparse Search-$\mathrm{LPN}_{q, \eta, n, m}^{\approx \sigma}$. -/
@[expose] noncomputable def lpnFieldApproxSparse (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m n σ : ℕ) (η : ℝ) (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) :=
  lpnProblem m n (approxSparseRowDistField F n σ hq hn hσ) (bernoulliField F η h0 h1)

/-- Over $\mathbb{F}_2$, $\mathrm{LPN}_{2, 2\eta, n, m}$ coincides with $\mathrm{LPN}_{\eta, n, m}$
for $\eta \in [0, 1/2]$. -/
theorem lpnField_zmod2_eq_lpnBinary (m n : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    lpnField (ZMod 2) m n (2 * η) (by linarith) (by linarith) =
      lpnBinary m n η h0 (by linarith) := by
  simp only [lpnField, lpnBinary, bernoulliField_zmod2_eq_bernoulliZMod2 h0 h1]

/-- Over $\mathbb{F}_2$, $\mathrm{LPN}_{2, 2\eta, n, m}^{\approx \sigma}$ coincides with
$\mathrm{LPN}_{\eta, n, m}^{\approx \sigma}$ for $\eta \in [0, 1/2]$ and $2\sigma \le n$. -/
theorem lpnFieldApproxSparse_zmod2_eq_lpnBinaryApproxSparse (m n σ : ℕ) {η : ℝ}
    (hn : 0 < n) (h2σ : 2 * σ ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    lpnFieldApproxSparse (ZMod 2) m n σ (2 * η) (by decide) hn
        (by simpa [ZMod.card] using h2σ) (by linarith) (by linarith) =
      lpnBinaryApproxSparse m n σ η hn (by omega) h0 (by linarith) := by
  have hrow : approxSparseRowDistField (ZMod 2) n σ (by decide) hn
      (by simpa [ZMod.card] using h2σ) = approxSparseRowDistBinary n σ hn (by omega) := by
    simp only [approxSparseRowDistField, approxSparseRowDistBinary]
    congr 1
    have hα : ((Fintype.card (ZMod 2) : ℝ) * (σ : ℝ) /
        (((Fintype.card (ZMod 2) : ℝ) - 1) * (n : ℝ))) = 2 * ((σ : ℝ) / n) := by
      simp only [ZMod.card, Nat.cast_ofNat]
      ring
    have hσ_le : (σ : ℝ) / n ≤ 1 / 2 := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
      have h2σ' : (2 : ℝ) * σ ≤ n := by exact_mod_cast h2σ
      linarith
    convert bernoulliField_zmod2_eq_bernoulliZMod2 (by positivity : 0 ≤ (σ : ℝ) / n) hσ_le
  simp only [lpnFieldApproxSparse, lpnBinaryApproxSparse, hrow,
    bernoulliField_zmod2_eq_bernoulliZMod2 h0 h1]


open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Combining $k$ Independent LPN Instances -/

/-- Horizontally concatenate `k` matrices of size `m × n` into an `m × (k * n)` matrix via
`finProdFinEquiv`. -/
@[expose] def combineMatrices {F : Type} {m n k : ℕ}
    (As : Fin k → Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin (k * n)) F :=
  Matrix.of fun i c ↦ As (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2

/-- Inverse of `combineMatrices`: split an `m × (k * n)` matrix into `k` blocks of size `m × n`. -/
@[expose] def splitMatrices {F : Type} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin (k * n)) F) : Fin k → Matrix (Fin m) (Fin n) F :=
  fun j ↦ Matrix.of fun i t ↦ A i (finProdFinEquiv (j, t))

/-- Concatenate `k` secret vectors in `Fin n → F` into a single vector in `Fin (k * n) → F`. -/
@[expose] def combineSecrets {F : Type} {n k : ℕ}
    (ss : Fin k → Fin n → F) : Fin (k * n) → F :=
  fun c ↦ ss (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

/-- Split a secret vector in `Fin (k * n) → F` into `k` blocks of length `n`. -/
@[expose] def splitSecret {F : Type} {n k : ℕ}
    (s : Fin (k * n) → F) : Fin k → Fin n → F :=
  fun j t ↦ s (finProdFinEquiv (j, t))

/-- Combine `k` observable LPN instances `(A_j, b_j)` into `(combineMatrices A, ∑ j, b_j)`. -/
@[expose] def combineInstances {F : Type} [AddCommMonoid F] {m n k : ℕ}
    (xs : Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) :
    Matrix (Fin m) (Fin (k * n)) F × (Fin m → F) :=
  (combineMatrices (fun j ↦ (xs j).1), ∑ j : Fin k, (xs j).2)

/-- Splitting a combined secret recovers the original `k`-tuple of secrets. -/
@[simp]
theorem splitSecret_combineSecrets {F : Type} {n k : ℕ} (ss : Fin k → Fin n → F) :
    splitSecret (combineSecrets ss) = ss := by
  funext j t
  simp only [splitSecret, combineSecrets, Equiv.symm_apply_apply]

/-- Combining a split secret recovers the original `(k * n)`-dimensional secret. -/
@[simp]
theorem combineSecrets_splitSecret {F : Type} {n k : ℕ} (s : Fin (k * n) → F) :
    combineSecrets (splitSecret s) = s := by
  funext c
  simp only [splitSecret, combineSecrets, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Splitting a combined matrix recovers the original `k`-tuple of matrices. -/
@[simp]
theorem splitMatrices_combineMatrices {F : Type} {m n k : ℕ}
    (As : Fin k → Matrix (Fin m) (Fin n) F) :
    splitMatrices (combineMatrices As) = As := by
  funext j
  ext i t
  simp only [splitMatrices, combineMatrices, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Combining a split matrix recovers the original `m × (k * n)` matrix. -/
@[simp]
theorem combineMatrices_splitMatrices {F : Type} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin (k * n)) F) :
    combineMatrices (splitMatrices A) = A := by
  ext i c
  simp only [splitMatrices, combineMatrices, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Block matrix-vector product identity:
`(combineMatrices As) *ᵥ (combineSecrets ss) = ∑ j, As j *ᵥ ss j`. -/
theorem combineMatrices_mulVec_combineSecrets {F : Type} [CommSemiring F] {m n k : ℕ}
    (As : Fin k → Matrix (Fin m) (Fin n) F) (ss : Fin k → Fin n → F) :
    combineMatrices As *ᵥ combineSecrets ss = ∑ j : Fin k, As j *ᵥ ss j := by
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  have h1 :
      (∑ c : Fin (k * n),
        combineMatrices As i c * combineSecrets ss c) =
      ∑ p : Fin k × Fin n, As p.1 i p.2 * ss p.1 p.2 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun c ↦ by
      simp [combineMatrices, combineSecrets]
  rw [h1, Fintype.sum_prod_type]
  rfl

/-- The $k$-fold independent product Search-LPN problem $(\mathrm{Search\text{-}LPN})^k$. -/
@[expose] noncomputable def lpnProductProblem {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    DistributionalSearchProblem
      (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F))
      (Fin k → Fin n → F) where
  distribution := PMF.iid (lpnSampleDist m n rowDist errDist) k
  observe := fun ts j ↦ ((ts j).1, (ts j).1 *ᵥ (ts j).2.1 + (ts j).2.2)
  accepts := fun ts ss' ↦ ss' = fun j ↦ (ts j).2.1

/-- The 1-query reduction transforming a solver `alg` for a single $(kn)$-dimensional LPN instance
into a solver for the $k$-fold product LPN problem. -/
@[expose] noncomputable def lpnProductSolver {F : Type} [CommRing F] {m n k : ℕ}
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F)) :
    (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin k → Fin n → F) :=
  fun xs ↦ (alg (combineInstances xs)).map splitSecret

/-- Pushforward of `k` i.i.d. LPN states under block concatenation and error summation. -/
private theorem lpnSampleDist_iid_combine {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) (coordDist : PMF F) (errDist errSumDist : PMF F)
    (herr : (PMF.iid errDist k).map (fun x ↦ ∑ j, x j) = errSumDist) :
    (PMF.iid (lpnSampleDist m n (PMF.iid coordDist n) errDist) k).map
        (fun ts ↦ (combineMatrices (fun j ↦ (ts j).1), combineSecrets (fun j ↦ (ts j).2.1),
          ∑ j : Fin k, (ts j).2.2)) =
      lpnSampleDist m (k * n) (PMF.iid coordDist (k * n)) errSumDist := by
  classical
  ext ⟨A₀, s₀, e₀⟩
  rw [PMF.map_apply, tsum_fintype, lpnSampleDist_apply]
  let As₀ : Fin k → Matrix (Fin m) (Fin n) F := splitMatrices A₀
  let ss₀ : Fin k → Fin n → F := splitSecret s₀
  -- Re-index states by `(As, ss, es)` via the tuple equivalence
  let stateEquiv :
      (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) ≃
        (Fin k → Matrix (Fin m) (Fin n) F) × (Fin k → Fin n → F) × (Fin k → Fin m → F) :=
    { toFun := fun ts ↦ (fun j ↦ (ts j).1, fun j ↦ (ts j).2.1, fun j ↦ (ts j).2.2)
      invFun := fun t j ↦ (t.1 j, t.2.1 j, t.2.2 j)
      left_inv := fun ts ↦ by funext j; rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum_eq :
      (∑ ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
        if (A₀, s₀, e₀) = (combineMatrices (fun j ↦ (ts j).1),
            combineSecrets (fun j ↦ (ts j).2.1), ∑ j, (ts j).2.2) then
          PMF.iid (lpnSampleDist m n (PMF.iid coordDist n) errDist) k ts
        else 0) =
      ∑ As : Fin k → Matrix (Fin m) (Fin n) F, ∑ ss : Fin k → Fin n → F, ∑ es : Fin k → Fin m → F,
        if (A₀, s₀, e₀) = (combineMatrices As, combineSecrets ss, ∑ j, es j) then
          (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (As j)) *
          (∏ j, PMF.uniformOfFintype (Fin n → F) (ss j)) *
          (∏ j, PMF.iid errDist m (es j))
        else 0 := by
    rw [Fintype.sum_equiv stateEquiv
        (fun ts ↦ if (A₀, s₀, e₀) = (combineMatrices (fun j ↦ (ts j).1),
            combineSecrets (fun j ↦ (ts j).2.1), ∑ j, (ts j).2.2) then
          PMF.iid (lpnSampleDist m n (PMF.iid coordDist n) errDist) k ts else 0)
        (fun t ↦ if (A₀, s₀, e₀) = (combineMatrices t.1, combineSecrets t.2.1, ∑ j, t.2.2 j) then
          (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (t.1 j)) *
          (∏ j, PMF.uniformOfFintype (Fin n → F) (t.2.1 j)) *
          (∏ j, PMF.iid errDist m (t.2.2 j)) else 0)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun As _ ↦ ?_
      rw [Fintype.sum_prod_type]
    · intro ts
      dsimp only [stateEquiv, Equiv.coe_fn_mk]
      split_ifs with h
      · rw [PMF.iid_apply]
        have hst : ∀ j : Fin k,
            lpnSampleDist m n (PMF.iid coordDist n) errDist (ts j) =
              lpnMatrixPMF (PMF.iid coordDist n) m (ts j).1 *
                PMF.uniformOfFintype (Fin n → F) (ts j).2.1 *
                PMF.iid errDist m (ts j).2.2 := fun j ↦
          lpnSampleDist_apply m n (PMF.iid coordDist n) errDist (ts j).1 (ts j).2.1 (ts j).2.2
        simp_rw [hst, Finset.prod_mul_distrib]
      · rfl
  trans (∑ As : Fin k → Matrix (Fin m) (Fin n) F, ∑ ss : Fin k → Fin n → F,
      ∑ es : Fin k → Fin m → F,
        if (A₀, s₀, e₀) = (combineMatrices As, combineSecrets ss, ∑ j, es j) then
          (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (As j)) *
          (∏ j, PMF.uniformOfFintype (Fin n → F) (ss j)) *
          (∏ j, PMF.iid errDist m (es j))
        else 0)
  · refine (Finset.sum_congr rfl fun ts _ ↦ ?_).trans hsum_eq
    split_ifs <;> rfl
  rw [Finset.sum_eq_single As₀]
  · rw [Finset.sum_eq_single ss₀]
    · have hA_eq : ∏ j : Fin k, lpnMatrixPMF (PMF.iid coordDist n) m (As₀ j) =
          lpnMatrixPMF (PMF.iid coordDist (k * n)) m A₀ := by
        simp_rw [lpnMatrixPMF_apply, PMF.iid_apply]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Fintype.prod_prod_type']
        refine (Fintype.prod_equiv finProdFinEquiv.symm _ _ fun c ↦ ?_).symm
        simp only [As₀, splitMatrices, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      have hs_eq : ∏ j : Fin k, PMF.uniformOfFintype (Fin n → F) (ss₀ j) =
          PMF.uniformOfFintype (Fin (k * n) → F) s₀ := by
        simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow, ← pow_mul, mul_comm]
      have he_eq :
          (∑ es : Fin k → Fin m → F,
            if (A₀, s₀, e₀) = (combineMatrices As₀, combineSecrets ss₀, ∑ j, es j) then
              (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (As₀ j)) *
              (∏ j, PMF.uniformOfFintype (Fin n → F) (ss₀ j)) *
              (∏ j, PMF.iid errDist m (es j))
            else 0) =
          lpnMatrixPMF (PMF.iid coordDist (k * n)) m A₀ *
            PMF.uniformOfFintype (Fin (k * n) → F) s₀ *
            ∑ es : Fin k → Fin m → F,
              if e₀ = ∑ j, es j then ∏ j, PMF.iid errDist m (es j) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun es _ ↦ ?_
        have hcond : ((A₀, s₀, e₀) = (combineMatrices As₀, combineSecrets ss₀, ∑ j, es j)) ↔
            e₀ = ∑ j, es j := by
          simp [As₀, ss₀]
        split_ifs with h1 h2 h3
        · rw [hA_eq, hs_eq]
        · exact absurd (hcond.mp h1) h2
        · exact absurd (hcond.mpr h3) h1
        · simp
      rw [he_eq]
      congr 1
      -- Factor the error sum over the `m` independent coordinates
      let transposeEquiv : (Fin k → Fin m → F) ≃ (Fin m → Fin k → F) :=
        { toFun := fun es i j ↦ es j i
          invFun := fun cols j i ↦ cols i j
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv transposeEquiv _
          (fun cols : Fin m → Fin k → F ↦
            if e₀ = fun i ↦ ∑ j, cols i j then ∏ i : Fin m, ∏ j : Fin k, errDist (cols i j)
            else 0)]
      · trans (∑ cols : Fin m → Fin k → F,
            ∏ i : Fin m, if e₀ i = ∑ j, cols i j then ∏ j : Fin k, errDist (cols i j) else 0)
        · refine Finset.sum_congr rfl fun cols _ ↦ ?_
          split_ifs with h
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hi : e₀ i = ∑ j, cols i j := congrFun h i
            simp [hi]
          · have hex : ∃ i : Fin m, e₀ i ≠ ∑ j, cols i j := by
              by_contra hall; push Not at hall; exact h (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i₀)
              (ite_eq_right_iff.mpr fun h' ↦ absurd h' hi₀)
        rw [← Fintype.prod_sum (fun (i : Fin m) (col : Fin k → F) ↦
              if e₀ i = ∑ j, col j then ∏ j, errDist (col j) else 0),
          PMF.iid_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi := congrArg (fun p : PMF F ↦ p (e₀ i)) herr
        rw [PMF.map_apply, tsum_fintype] at hi
        refine (Finset.sum_congr rfl fun col _ ↦ ?_).trans hi
        split_ifs with h
        · rw [PMF.iid_apply]
        · rfl
      · intro es
        have hsum_f : (∑ j : Fin k, es j) = fun i ↦ ∑ j, transposeEquiv es i j := by
          funext i; rw [Finset.sum_apply]; rfl
        have hprod_f : (∏ j : Fin k, PMF.iid errDist m (es j)) =
            ∏ i : Fin m, ∏ j : Fin k, errDist (transposeEquiv es i j) := by
          simp_rw [PMF.iid_apply]
          exact Finset.prod_comm
        rw [hsum_f, hprod_f]
    · intro ss _ hss
      refine Finset.sum_eq_zero fun es _ ↦ ?_
      have hne : ¬((A₀, s₀, e₀) = (combineMatrices As₀, combineSecrets ss, ∑ j, es j)) := by
        intro h
        apply hss
        have hs : s₀ = combineSecrets ss := by injection h with _ h2; injection h2
        calc ss = splitSecret (combineSecrets ss) := (splitSecret_combineSecrets ss).symm
          _ = ss₀ := by rw [← hs]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro As _ hAs
    refine Finset.sum_eq_zero fun ss _ ↦ Finset.sum_eq_zero fun es _ ↦ ?_
    have hne : ¬((A₀, s₀, e₀) = (combineMatrices As, combineSecrets ss, ∑ j, es j)) := by
      intro h
      apply hAs
      have hA : A₀ = combineMatrices As := by injection h
      calc As = splitMatrices (combineMatrices As) := (splitMatrices_combineMatrices As).symm
        _ = As₀ := by rw [← hA]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unified $k$-fold LPN product reduction: any solver `alg` for a single $(kn)$-dimensional LPN
instance with coordinate distribution `coordDist` and convolved error distribution `errSumDist`
yields a 1-query solver `lpnProductSolver alg` for the $k$-fold product LPN problem with the
**exact same** success probability. -/
theorem lpnProduct_experiment_eq {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) (coordDist errDist errSumDist : PMF F)
    (herr : (PMF.iid errDist k).map (fun x ↦ ∑ j, x j) = errSumDist)
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F)) :
    (lpnProductProblem m n k (PMF.iid coordDist n) errDist).experiment (lpnProductSolver alg) =
      (lpnProblem m (k * n) (PMF.iid coordDist (k * n)) errSumDist).experiment alg := by
  classical
  have hexp :
      (lpnProductProblem m n k (PMF.iid coordDist n) errDist).experiment (lpnProductSolver alg) =
      (lpnProblem m (k * n) (PMF.iid coordDist (k * n)) errSumDist).experiment alg := by
    let combineState :
        (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) →
          Matrix (Fin m) (Fin (k * n)) F × (Fin (k * n) → F) × (Fin m → F) :=
      fun ts ↦ (combineMatrices (fun j ↦ (ts j).1), combineSecrets (fun j ↦ (ts j).2.1),
        ∑ j : Fin k, (ts j).2.2)
    have hlaw := lpnSampleDist_iid_combine m n k coordDist errDist errSumDist herr
    rw [DistributionalSearchProblem.experiment, DistributionalSearchProblem.experiment]
    dsimp only [lpnProductProblem, lpnProblem, lpnProductSolver]
    rw [← hlaw, PMF.bind_map]
    congr 1
    funext ts
    rw [PMF.map_comp]
    have hobs :
        combineInstances (fun j ↦ ((ts j).1, (ts j).1 *ᵥ (ts j).2.1 + (ts j).2.2)) =
        ((combineState ts).1,
          (combineState ts).1 *ᵥ (combineState ts).2.1 + (combineState ts).2.2) := by
      dsimp only [combineInstances, combineState]
      congr 1
      rw [Finset.sum_add_distrib, combineMatrices_mulVec_combineSecrets]
    rw [hobs]
    congr 1
    funext s'
    have hiff : splitSecret s' = (fun j ↦ (ts j).2.1) ↔ s' = (combineState ts).2.1 := by
      constructor
      · intro h
        calc s' = combineSecrets (splitSecret s') := (combineSecrets_splitSecret s').symm
          _ = combineSecrets (fun j ↦ (ts j).2.1) := by rw [h]
      · intro h
        rw [h]
        dsimp only [combineState]
        exact splitSecret_combineSecrets _
    exact decide_eq_decide.mpr hiff
  exact hexp


end Cslib.Crypto.LPN
