module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Spectral Norm, Linear Isomorphism Distance, and Sign Approximation on the Boolean Cube

This module develops the Fourier `ℓ₁` (spectral) norm and uniform `α`-approximate spectral norm
for real-valued and Boolean functions on `BitString n`, together with linear and affine group
actions of `GL_n(𝔽₂)` on the Boolean cube and probabilistic sparse sign-sum approximation.

## Main definitions

- `CslibFrontier.Foundations.BooleanAnalysis.spectralNorm`: the Fourier `ℓ₁` norm
  `∑_S |f̂(S)|` of a function `f : BitString n → ℝ`.
- `CslibFrontier.Foundations.BooleanAnalysis.IsApprox`: uniform `α`-approximation
  `∀ x, |f x - p x| ≤ α`.
- `CslibFrontier.Foundations.BooleanAnalysis.approxSpectralNorm`: the `α`-approximate spectral
  norm `inf {‖p‖₁ : IsApprox α f p}`.
- `CslibFrontier.Foundations.BooleanAnalysis.fracHammingDist`: normalized Hamming distance
  between Boolean functions.
- `CslibFrontier.Foundations.BooleanAnalysis.linearAct`, `dualAct`, `linearTransform`,
  `linearDist`: action of `GL_n(𝔽₂)` on `BitString n`, induced dual permutation on characters,
  and linear isomorphism distance.
- `CslibFrontier.Foundations.BooleanAnalysis.affineTransform`, `affineDist`: action of the
  affine general linear group `GL_n(𝔽₂) ⋉ 𝔽₂ⁿ` and affine isomorphism distance.
- `CslibFrontier.Foundations.BooleanAnalysis.havivRegevSampleCount`: explicit sample budget
  `O(‖p‖₁² / ε² · log(2/δ))` for sparse character approximation.

## Main results

- `exists_isApprox_spectralNorm_eq`: attainment of `approxSpectralNorm` by a compact-set minimizer.
- `fourierCoeff_linearTransform`, `spectralNorm_linearTransform`,
  `approxSpectralNorm_linearTransform`: spectral invariance under `GL_n(𝔽₂)`.
- `linearDist_triangle`, `affineDist_triangle`: triangle inequalities for linear and affine
  isomorphism distances.
- `havivRegev_multiset_approx`, `bs_approx_spectral`: probabilistic Hoeffding proof that every
  Boolean function with `α`-approximate spectral norm `t` is `δ`-close in fractional Hamming
  distance to the sign of a signed sum of `O(t² / (1 - α)² · log(1/δ))` parity characters.
- `exists_gl_compress_characters`: linear compression mapping the span of `m` parity characters
  into the first `min m n` coordinate positions via an invertible binary matrix.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Cslib.Probability Finset Matrix
open scoped BigOperators ENNReal

/-! ### Spectral norm and approximate spectral norm -/

/-- The spectral norm (Fourier `ℓ₁` norm) `∑_S |f̂(S)|` of a real function on `BitString n`. -/
noncomputable def spectralNorm {n : ℕ} (f : BitString n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), |fourierCoeff f S|

/-- Expansion of `spectralNorm` as the sum of absolute Fourier coefficients. -/
theorem spectralNorm_eq_sum {n : ℕ} (f : BitString n → ℝ) :
    spectralNorm f = ∑ S : Finset (Fin n), |fourierCoeff f S| := by rfl

/-- The spectral norm is nonnegative. -/
theorem spectralNorm_nonneg {n : ℕ} (f : BitString n → ℝ) : 0 ≤ spectralNorm f :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every pointwise value is bounded in magnitude by the spectral norm. -/
theorem abs_le_spectralNorm {n : ℕ} (f : BitString n → ℝ) (x : BitString n) :
    |f x| ≤ spectralNorm f :=
  abs_le_sum_abs_fourierCoeff f x

/-- Every `±1`-valued Boolean function has spectral norm at least `1`. -/
theorem one_le_spectralNorm_bool {n : ℕ} (f : BooleanFunction n) :
    1 ≤ spectralNorm (fun x ↦ signVal (f x)) :=
  one_le_sum_abs_fourierCoeff_signVal f

/-- The zero function has spectral norm `0`. -/
@[simp] theorem spectralNorm_zero (n : ℕ) : spectralNorm (0 : BitString n → ℝ) = 0 := by
  simp [spectralNorm, fourierCoeff]

/-- Spectral norm of a constant function is its absolute value. -/
theorem spectralNorm_const {n : ℕ} (c : ℝ) : spectralNorm (fun _ : BitString n ↦ c) = |c| := by
  simp [spectralNorm, fourierCoeff_const, apply_ite abs]

/-- Spectral norm of a single parity character is `1`. -/
theorem spectralNorm_chi {n : ℕ} (S : Finset (Fin n)) : spectralNorm (chi ℝ S) = 1 := by
  simp [spectralNorm, fourierCoeff_chi, apply_ite abs]

/-- Triangle inequality for the spectral norm. -/
theorem spectralNorm_add_le {n : ℕ} (f g : BitString n → ℝ) :
    spectralNorm (fun x ↦ f x + g x) ≤ spectralNorm f + spectralNorm g := by
  rw [spectralNorm, spectralNorm, spectralNorm, ← sum_add_distrib]
  refine sum_le_sum fun S _ ↦ ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- Scaling law for the spectral norm. -/
theorem spectralNorm_const_mul {n : ℕ} (c : ℝ) (f : BitString n → ℝ) :
    spectralNorm (fun x ↦ c * f x) = |c| * spectralNorm f := by
  rw [spectralNorm, spectralNorm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_const_mul, abs_mul]

/-- Spectral norm of a finite linear combination. -/
theorem spectralNorm_sum_mul_le {n : ℕ} {α : Type*} [Fintype α]
    (c : α → ℝ) (f : α → BitString n → ℝ) :
    spectralNorm (fun x ↦ ∑ i, c i * f i x) ≤ ∑ i, |c i| * spectralNorm (f i) := by
  simp only [spectralNorm, fourierCoeff_sum_mul]
  calc ∑ S : Finset (Fin n), |∑ i, c i * fourierCoeff (f i) S|
      ≤ ∑ S : Finset (Fin n), ∑ i, |c i| * |fourierCoeff (f i) S| :=
        sum_le_sum fun S _ ↦ (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |c i| * ∑ S : Finset (Fin n), |fourierCoeff (f i) S| := by
        rw [sum_comm]
        simp only [mul_sum]

/-- Helper: a finite sum of continuous real-valued functions is continuous. -/
private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (g i) := hg i (mem_insert_self i s)
    have h2 : Continuous (fun a ↦ ∑ j ∈ s, g j a) :=
      ih fun j hj ↦ hg j (mem_insert_of_mem hj)
    have heq : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a :=
      funext fun a ↦ sum_insert hi
    rw [heq]
    exact h1.add h2

/-- Continuity of `spectralNorm` on the finite-dimensional space `BitString n → ℝ`. -/
@[fun_prop]
theorem continuous_spectralNorm (n : ℕ) : Continuous (spectralNorm (n := n)) := by
  unfold spectralNorm
  refine continuous_finset_sum_real _ _ fun S _ ↦ Continuous.abs ?_
  have h : (fun f : BitString n → ℝ ↦ fourierCoeff f S) =
      fun f ↦ (∑ x : BitString n, f x * chi ℝ S x) / (2 : ℝ) ^ n := by
    funext f
    simpa [Fintype.card_fin] using fourierCoeff_eq_sum f S
  rw [h]
  refine Continuous.div_const ?_ _
  exact continuous_finset_sum_real _ _ fun x _ ↦ (continuous_apply x).mul continuous_const

/-- Uniform `α`-approximation: `p` approximates `f` within `α` in `L∞` norm. -/
def IsApprox {n : ℕ} (α : ℝ) (f p : BitString n → ℝ) : Prop :=
  ∀ x : BitString n, |f x - p x| ≤ α

/-- Characterization of `IsApprox`. -/
theorem isApprox_iff {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} :
    IsApprox α f p ↔ ∀ x : BitString n, |f x - p x| ≤ α := by rfl

/-- Pointwise bound from `IsApprox`. -/
theorem IsApprox.apply {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} (h : IsApprox α f p)
    (x : BitString n) : |f x - p x| ≤ α := h x

/-- Every function `α`-approximates itself for `0 ≤ α`. -/
theorem isApprox_self {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) : IsApprox α f f := by
  intro x
  simpa using hα

/-- Monotonicity of `IsApprox` in the error parameter `α`. -/
theorem IsApprox.mono {n : ℕ} {α β : ℝ} {f p : BitString n → ℝ}
    (h : IsApprox α f p) (hαβ : α ≤ β) : IsApprox β f p :=
  fun x ↦ (h x).trans hαβ

/-- Symmetry of `IsApprox`. -/
theorem IsApprox.symm {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} (h : IsApprox α f p) :
    IsApprox α p f :=
  fun x ↦ by simpa [abs_sub_comm] using h x

/-- The `α`-approximate spectral norm `inf {‖p‖₁ : IsApprox α f p}`. -/
noncomputable def approxSpectralNorm {n : ℕ} (α : ℝ) (f : BitString n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : BitString n → ℝ, IsApprox α f p ∧ spectralNorm p = r}

/-- The infimum defining `approxSpectralNorm α f` is attained whenever `0 ≤ α`. -/
theorem exists_isApprox_spectralNorm_eq {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) :
    ∃ p : BitString n → ℝ, IsApprox α f p ∧ spectralNorm p = approxSpectralNorm α f := by
  let K : Set (BitString n → ℝ) := Set.pi Set.univ fun x ↦ Set.Icc (f x - α) (f x + α)
  have hK_eq : K = {p : BitString n → ℝ | IsApprox α f p} := by
    ext p
    simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Set.mem_ofPred_eq, IsApprox,
      abs_sub_le_iff]
    refine forall_congr' fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨f, by rw [hK_eq]; exact isApprox_self hα f⟩
  obtain ⟨p, hpK, hpmin⟩ :=
    hK_compact.exists_isMinOn hK_nonempty (continuous_spectralNorm n).continuousOn
  have hp : IsApprox α f p := by simpa [hK_eq] using hpK
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨spectralNorm p, p, hp, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    exact hpmin (by simpa [hK_eq] using hq)
  · exact csInf_le ⟨0, by rintro r ⟨q, -, rfl⟩; exact spectralNorm_nonneg q⟩ ⟨p, hp, rfl⟩

/-- Any `α`-approximating function gives an upper bound on `approxSpectralNorm α f`. -/
theorem approxSpectralNorm_le {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} (hp : IsApprox α f p) :
    approxSpectralNorm α f ≤ spectralNorm p :=
  csInf_le ⟨0, by rintro r ⟨q, -, rfl⟩; exact spectralNorm_nonneg q⟩ ⟨p, hp, rfl⟩

/-- For `0 ≤ α`, `approxSpectralNorm α f ≤ spectralNorm f`. -/
theorem approxSpectralNorm_le_spectralNorm {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) :
    approxSpectralNorm α f ≤ spectralNorm f :=
  approxSpectralNorm_le (isApprox_self hα f)

/-- For `0 ≤ α`, `approxSpectralNorm α f` is nonnegative. -/
theorem approxSpectralNorm_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) :
    0 ≤ approxSpectralNorm α f := by
  obtain ⟨p, -, hp⟩ := exists_isApprox_spectralNorm_eq hα f
  exact hp ▸ spectralNorm_nonneg p

/-- Increasing the error tolerance `α` cannot increase `approxSpectralNorm`. -/
theorem approxSpectralNorm_anti {n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (f : BitString n → ℝ) : approxSpectralNorm β f ≤ approxSpectralNorm α f := by
  obtain ⟨p, hp, hpeq⟩ := exists_isApprox_spectralNorm_eq hα f
  exact (approxSpectralNorm_le (hp.mono hαβ)).trans_eq hpeq

/-- Every `±1`-valued Boolean function satisfies `1 - α ≤ approxSpectralNorm α f` for `0 ≤ α`. -/
theorem one_sub_le_approxSpectralNorm_bool {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BooleanFunction n) :
    1 - α ≤ approxSpectralNorm α (fun x ↦ signVal (f x)) := by
  obtain ⟨p, hp, hpeq⟩ := exists_isApprox_spectralNorm_eq hα (fun x ↦ signVal (f x))
  rw [← hpeq]
  have x0 : BitString n := fun _ ↦ false
  have h1 : |signVal (f x0) - p x0| ≤ α := hp x0
  have h2 : |signVal (f x0)| - |p x0| ≤ |signVal (f x0) - p x0| := abs_sub_abs_le_abs_sub _ _
  have h3 : |signVal (f x0)| = 1 := abs_signVal (f x0)
  have h4 : |p x0| ≤ spectralNorm p := abs_le_spectralNorm p x0
  linarith

/-! ### Fractional Hamming distance -/

/-- The fractional Hamming distance `|{x : f x ≠ g x}| / 2^n` between Boolean functions. -/
noncomputable def fracHammingDist {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  (hammingDist f g : ℝ) / (2 : ℝ) ^ n

/-- Expansion of `fracHammingDist` in terms of `hammingDist`. -/
theorem fracHammingDist_eq {n : ℕ} (f g : BooleanFunction n) :
    fracHammingDist f g = (hammingDist f g : ℝ) / (2 : ℝ) ^ n := by rfl

/-- Fractional Hamming distance is nonnegative. -/
theorem fracHammingDist_nonneg {n : ℕ} (f g : BooleanFunction n) : 0 ≤ fracHammingDist f g := by
  unfold fracHammingDist
  positivity

/-- Fractional Hamming distance is at most `1`. -/
theorem fracHammingDist_le_one {n : ℕ} (f g : BooleanFunction n) : fracHammingDist f g ≤ 1 := by
  unfold fracHammingDist
  rw [div_le_one (by positivity)]
  have hle : hammingDist f g ≤ Fintype.card (BitString n) := card_le_univ _
  have hcard : Fintype.card (BitString n) = 2 ^ n := by simp
  exact_mod_cast hcard ▸ hle

/-- Fractional Hamming distance is symmetric. -/
theorem fracHammingDist_comm {n : ℕ} (f g : BooleanFunction n) :
    fracHammingDist f g = fracHammingDist g f := by
  simp [fracHammingDist, hammingDist_comm]

/-- Fractional Hamming distance from a function to itself is `0`. -/
@[simp] theorem fracHammingDist_self {n : ℕ} (f : BooleanFunction n) :
    fracHammingDist f f = 0 := by
  simp [fracHammingDist]

/-- Triangle inequality for fractional Hamming distance. -/
theorem fracHammingDist_triangle {n : ℕ} (f g h : BooleanFunction n) :
    fracHammingDist f h ≤ fracHammingDist f g + fracHammingDist g h := by
  unfold fracHammingDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hammingDist_triangle f g h

/-- Plancherel correlation equals `1 - 2 · fracHammingDist f g`. -/
theorem sum_fourierCoeff_mul_eq_one_sub_two_mul_fracHammingDist {n : ℕ}
    (f g : BooleanFunction n) :
    ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (f x)) S * fourierCoeff (fun x ↦ signVal (g x)) S =
      1 - 2 * fracHammingDist f g := by
  rw [← expect_mul_eq_sum_fourierCoeff_mul, expect_signVal_mul_signVal, fracHammingDist,
    Fintype.card_fin, mul_div_assoc]

/-! ### Linear and affine actions of `GL_n(𝔽₂)` on `BitString n` -/

/-- Bijection between subsets `Finset (Fin n)` and binary vectors `Fin n → ZMod 2`. -/
def setToVec (n : ℕ) : Finset (Fin n) ≃ (Fin n → ZMod 2) where
  toFun S i := if i ∈ S then 1 else 0
  invFun v := Finset.univ.filter fun i ↦ v i = 1
  left_inv S := by ext i; simp
  right_inv v := by
    funext i
    have hv : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hv (v i) with h | h <;> simp [h]

/-- Coordinate evaluation of `setToVec`. -/
@[simp] theorem setToVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    setToVec n S i = if i ∈ S then 1 else 0 := by rfl

/-- Membership in `(setToVec n).symm v`. -/
@[simp] theorem mem_setToVec_symm {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    i ∈ (setToVec n).symm v ↔ v i = 1 := by
  simp [setToVec]

/-- `setToVec` sends symmetric difference to addition in `𝔽₂ⁿ`. -/
theorem setToVec_symmDiff {n : ℕ} (S T : Finset (Fin n)) :
    setToVec n (symmDiff S T) = setToVec n S + setToVec n T := by
  funext i
  simp only [setToVec_apply, Pi.add_apply, mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp only [hS, hT, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false,
      or_self, or_false, or_true, add_zero, zero_add]
  decide

/-- `setToVec` sends the empty set to `0`. -/
@[simp] theorem setToVec_empty (n : ℕ) : setToVec n ∅ = 0 := by
  funext i
  simp

/-- Helper: `(-1 : ℝ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val` in `ZMod 2`. -/
private theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv2 : (1 + 1 : ZMod 2).val = 0 := rfl
  have hdec : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hdec a with rfl | rfl <;> rcases hdec b with rfl | rfl <;>
    simp [hv0, hv1, hv2]

/-- Helper: `(-1 : ℝ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1) ^ (f i).val` in `ZMod 2`. -/
private theorem neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℝ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, neg_one_pow_zmod2_add, ih]

/-- Parity character expressed via the `𝔽₂`-dot product. -/
theorem chi_eq_neg_one_pow_dotProduct {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    chi ℝ S x = (-1 : ℝ) ^ (setToVec n S ⬝ᵥ toZModSpace (Fin n) x).val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rw [chi_eq_prod_univ, dotProduct, neg_one_pow_zmod2_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, setToVec_apply, one_mul, toZModSpace_apply]
    cases x i <;> simp [hv0, hv1]
  · simp [hi, hv0]

/-- Action of an invertible matrix `M ∈ GL_n(𝔽₂)` on `BitString n`. -/
def linearAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x : BitString n) : BitString n :=
  (toZModSpace (Fin n)).symm (M.val.mulVec (toZModSpace (Fin n) x))

/-- Compatibility of `linearAct` with `toZModSpace`. -/
theorem toZModSpace_linearAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x : BitString n) :
    toZModSpace (Fin n) (linearAct M x) = M.val.mulVec (toZModSpace (Fin n) x) :=
  (toZModSpace (Fin n)).apply_symm_apply _

/-- The identity matrix acts trivially. -/
@[simp] theorem linearAct_one {n : ℕ} (x : BitString n) :
    linearAct (1 : GL (Fin n) (ZMod 2)) x = x := by
  simp only [linearAct, Units.val_one, one_mulVec]
  exact (toZModSpace (Fin n)).symm_apply_apply x

/-- `linearAct` is a left group action. -/
theorem linearAct_mul {n : ℕ} (M N : GL (Fin n) (ZMod 2)) (x : BitString n) :
    linearAct (M * N) x = linearAct M (linearAct N x) := by
  simp only [linearAct, Units.val_mul, (toZModSpace (Fin n)).apply_symm_apply, mulVec_mulVec]

/-- `linearAct` preserves bitwise XOR addition. -/
theorem linearAct_add {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x y : BitString n) :
    linearAct M (x + y) = linearAct M x + linearAct M y := by
  simp only [linearAct, map_add, mulVec_add]

/-- `linearAct` fixes `0`. -/
@[simp] theorem linearAct_zero {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    linearAct M 0 = 0 := by
  simp only [linearAct, map_zero, mulVec_zero]

/-- `linearAct M` as a permutation of `BitString n`. -/
def linearActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) : Equiv.Perm (BitString n) where
  toFun := linearAct M
  invFun := linearAct M⁻¹
  left_inv x := by rw [← linearAct_mul, inv_mul_cancel, linearAct_one]
  right_inv x := by rw [← linearAct_mul, mul_inv_cancel, linearAct_one]

/-- Coercion of `linearActEquiv`. -/
@[simp] theorem coe_linearActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ⇑(linearActEquiv M) = linearAct M := by rfl

/-- Dual action of `M ∈ GL_n(𝔽₂)` on character sets `S ↦ Mᵀ S`. -/
def dualAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) : Finset (Fin n) :=
  (setToVec n).symm (M.val.transpose.mulVec (setToVec n S))

/-- Compatibility of `dualAct` with `setToVec`. -/
theorem setToVec_dualAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    setToVec n (dualAct M S) = M.val.transpose.mulVec (setToVec n S) :=
  (setToVec n).apply_symm_apply _

/-- The identity matrix acts trivially on character sets. -/
@[simp] theorem dualAct_one {n : ℕ} (S : Finset (Fin n)) :
    dualAct (1 : GL (Fin n) (ZMod 2)) S = S := by
  simp [dualAct]

/-- `dualAct` is contravariant: `dualAct (M * N) S = dualAct N (dualAct M S)`. -/
theorem dualAct_mul {n : ℕ} (M N : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    dualAct (M * N) S = dualAct N (dualAct M S) := by
  simp only [dualAct, Units.val_mul, transpose_mul, (setToVec n).apply_symm_apply, mulVec_mulVec]

/-- `dualAct M` as a permutation of `Finset (Fin n)`. -/
def dualActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) : Equiv.Perm (Finset (Fin n)) where
  toFun := dualAct M
  invFun := dualAct M⁻¹
  left_inv S := by rw [← dualAct_mul, mul_inv_cancel, dualAct_one]
  right_inv S := by rw [← dualAct_mul, inv_mul_cancel, dualAct_one]

/-- Coercion of `dualActEquiv`. -/
@[simp] theorem coe_dualActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ⇑(dualActEquiv M) = dualAct M := by rfl

/-- Character transformation under `GL_n(𝔽₂)`: `χ_S(Mx) = χ_{Mᵀ S}(x)`. -/
theorem chi_linearAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) (x : BitString n) :
    chi ℝ S (linearAct M x) = chi ℝ (dualAct M S) x := by
  rw [chi_eq_neg_one_pow_dotProduct, chi_eq_neg_one_pow_dotProduct, toZModSpace_linearAct,
    setToVec_dualAct, mulVec_transpose, dotProduct_mulVec]

/-- Precomposition of a function on `BitString n` by an invertible linear map `M ∈ GL_n(𝔽₂)`. -/
def linearTransform {n : ℕ} {α : Type*} (f : BitString n → α) (M : GL (Fin n) (ZMod 2)) :
    BitString n → α :=
  fun x ↦ f (linearAct M x)

/-- Pointwise evaluation of `linearTransform`. -/
@[simp] theorem linearTransform_apply {n : ℕ} {α : Type*} (f : BitString n → α)
    (M : GL (Fin n) (ZMod 2)) (x : BitString n) :
    linearTransform f M x = f (linearAct M x) := by rfl

/-- Identity transformation leaves `f` unchanged. -/
@[simp] theorem linearTransform_one {n : ℕ} {α : Type*} (f : BitString n → α) :
    linearTransform f 1 = f := by
  funext x; simp

/-- Composition of linear transformations: `(f ∘ M) ∘ N = f ∘ (MN)`. -/
theorem linearTransform_linearTransform {n : ℕ} {α : Type*} (f : BitString n → α)
    (M N : GL (Fin n) (ZMod 2)) :
    linearTransform (linearTransform f M) N = linearTransform f (M * N) := by
  funext x; simp [linearAct_mul]

/-- Fourier coefficients of `f ∘ M` are a permutation of those of `f`. -/
theorem fourierCoeff_linearTransform {n : ℕ} (f : BitString n → ℝ)
    (M : GL (Fin n) (ZMod 2)) (T : Finset (Fin n)) :
    fourierCoeff (linearTransform f M) T = fourierCoeff f (dualAct M⁻¹ T) := by
  unfold fourierCoeff
  refine Fintype.expect_equiv (linearActEquiv M) _ _ fun x ↦ ?_
  simp only [coe_linearActEquiv, linearTransform_apply]
  congr 1
  rw [chi_linearAct, ← dualAct_mul, inv_mul_cancel, dualAct_one]

/-- Spectral norm is invariant under `GL_n(𝔽₂)`. -/
theorem spectralNorm_linearTransform {n : ℕ} (f : BitString n → ℝ) (M : GL (Fin n) (ZMod 2)) :
    spectralNorm (linearTransform f M) = spectralNorm f := by
  unfold spectralNorm
  simp only [fourierCoeff_linearTransform]
  exact Fintype.sum_equiv (dualActEquiv M⁻¹) _ _ fun _ ↦ rfl

/-- Approximate spectral norm is invariant under `GL_n(𝔽₂)`. -/
theorem approxSpectralNorm_linearTransform {n : ℕ} (α : ℝ) (f : BitString n → ℝ)
    (M : GL (Fin n) (ZMod 2)) :
    approxSpectralNorm α (linearTransform f M) = approxSpectralNorm α f := by
  unfold approxSpectralNorm
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨linearTransform p M⁻¹, ?_, spectralNorm_linearTransform p M⁻¹⟩
    intro x
    simpa [linearTransform_apply, ← linearAct_mul] using hp (linearAct M⁻¹ x)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨linearTransform p M, fun x ↦ hp (linearAct M x), spectralNorm_linearTransform p M⟩

/-- Fractional Hamming distance is invariant under simultaneous `GL_n(𝔽₂)` transformation. -/
theorem fracHammingDist_linearTransform_both {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) :
    fracHammingDist (linearTransform f M) (linearTransform g M) = fracHammingDist f g := by
  unfold fracHammingDist
  congr 1
  norm_cast
  unfold hammingDist
  refine Finset.card_bij (fun x _ ↦ linearAct M x) ?_ ?_ ?_
  · intro x hx; simpa only [mem_filter, mem_univ, true_and, linearTransform_apply] using hx
  · intro x₁ _ x₂ _ h; exact (linearActEquiv M).injective h
  · intro y hy
    refine ⟨linearAct M⁻¹ y, ?_, by simp [← linearAct_mul]⟩
    simpa only [mem_filter, mem_univ, true_and, linearTransform_apply, ← linearAct_mul,
      mul_inv_cancel, linearAct_one] using hy

/-- Linear isomorphism distance `min_{M ∈ GL_n(𝔽₂)} δ(f ∘ M, g)`. -/
noncomputable def linearDist {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun M : GL (Fin n) (ZMod 2) ↦
    fracHammingDist (linearTransform f M) g

/-- Linear distance is at most `δ(f ∘ M, g)` for every `M ∈ GL_n(𝔽₂)`. -/
theorem linearDist_le {n : ℕ} (f g : BooleanFunction n) (M : GL (Fin n) (ZMod 2)) :
    linearDist f g ≤ fracHammingDist (linearTransform f M) g :=
  Finset.inf'_le _ (mem_univ M)

/-- The minimum defining `linearDist` is attained. -/
theorem exists_linearDist_eq {n : ℕ} (f g : BooleanFunction n) :
    ∃ M : GL (Fin n) (ZMod 2), linearDist f g = fracHammingDist (linearTransform f M) g := by
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun M : GL (Fin n) (ZMod 2) ↦ fracHammingDist (linearTransform f M) g)
  exact ⟨M, hM⟩

/-- Linear distance is symmetric. -/
theorem linearDist_comm {n : ℕ} (f g : BooleanFunction n) : linearDist f g = linearDist g f := by
  have hle (u v : BooleanFunction n) : linearDist u v ≤ linearDist v u := by
    obtain ⟨M, hM⟩ := exists_linearDist_eq v u
    rw [hM]
    calc linearDist u v ≤ fracHammingDist (linearTransform u M⁻¹) v := linearDist_le u v M⁻¹
      _ = fracHammingDist (linearTransform (linearTransform u M⁻¹) M) (linearTransform v M) :=
          (fracHammingDist_linearTransform_both _ _ M).symm
      _ = fracHammingDist u (linearTransform v M) := by
          rw [linearTransform_linearTransform, inv_mul_cancel, linearTransform_one]
      _ = fracHammingDist (linearTransform v M) u := fracHammingDist_comm _ _
  exact le_antisymm (hle f g) (hle g f)

/-- Triangle inequality for linear isomorphism distance. -/
theorem linearDist_triangle {n : ℕ} (f g h : BooleanFunction n) :
    linearDist f h ≤ linearDist f g + linearDist g h := by
  obtain ⟨M₁, hM₁⟩ := exists_linearDist_eq f g
  obtain ⟨M₂, hM₂⟩ := exists_linearDist_eq h g
  rw [hM₁, linearDist_comm g h, hM₂]
  have h1 : fracHammingDist (linearTransform f (M₁ * M₂⁻¹)) h =
      fracHammingDist (linearTransform f M₁) (linearTransform h M₂) := by
    rw [← fracHammingDist_linearTransform_both (linearTransform f (M₁ * M₂⁻¹)) h M₂,
      linearTransform_linearTransform, mul_assoc, inv_mul_cancel, mul_one]
  calc linearDist f h
      ≤ fracHammingDist (linearTransform f (M₁ * M₂⁻¹)) h := linearDist_le f h (M₁ * M₂⁻¹)
    _ = fracHammingDist (linearTransform f M₁) (linearTransform h M₂) := h1
    _ ≤ fracHammingDist (linearTransform f M₁) g + fracHammingDist g (linearTransform h M₂) :=
        fracHammingDist_triangle _ _ _
    _ = fracHammingDist (linearTransform f M₁) g + fracHammingDist (linearTransform h M₂) g := by
        rw [fracHammingDist_comm g]

/-- Affine transformation `x ↦ f (Mx + a)` for `M ∈ GL_n(𝔽₂)` and `a ∈ 𝔽₂ⁿ`. -/
def affineTransform {n : ℕ} {α : Type*} (f : BitString n → α) (M : GL (Fin n) (ZMod 2))
    (a : BitString n) : BitString n → α :=
  fun x ↦ f (linearAct M x + a)

/-- Pointwise evaluation of `affineTransform`. -/
@[simp] theorem affineTransform_apply {n : ℕ} {α : Type*} (f : BitString n → α)
    (M : GL (Fin n) (ZMod 2)) (a x : BitString n) :
    affineTransform f M a x = f (linearAct M x + a) := by rfl

/-- Fourier coefficients of an affine transformation. -/
theorem fourierCoeff_affineTransform {n : ℕ} (f : BitString n → ℝ)
    (A : GL (Fin n) (ZMod 2)) (a : BitString n) (T : Finset (Fin n)) :
    fourierCoeff (affineTransform f A a) T =
      chi ℝ (dualAct A⁻¹ T) a * fourierCoeff f (dualAct A⁻¹ T) := by
  have heq : affineTransform f A a = linearTransform (fun x ↦ f (x + a)) A := rfl
  rw [heq, fourierCoeff_linearTransform]
  exact fourierCoeff_comp_add f a (dualAct A⁻¹ T)

/-- Affine isomorphism distance `min_{M, a} δ(f ∘ (M, a), g)`. -/
noncomputable def affineDist {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : GL (Fin n) (ZMod 2) × BitString n ↦
    fracHammingDist (affineTransform f p.1 p.2) g

/-- Triangle inequality for affine isomorphism distance. -/
theorem affineDist_triangle {n : ℕ} (f g h : BooleanFunction n) :
    affineDist f h ≤ affineDist f g + affineDist g h := by
  have hexists (u v : BooleanFunction n) :
      ∃ M a, affineDist u v = fracHammingDist (affineTransform u M a) v := by
    obtain ⟨⟨M, a⟩, -, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : GL (Fin n) (ZMod 2) × BitString n ↦ fracHammingDist (affineTransform u p.1 p.2) v)
    exact ⟨M, a, heq⟩
  have hboth (u v : BooleanFunction n) (M : GL (Fin n) (ZMod 2)) (a : BitString n) :
      fracHammingDist (affineTransform u M a) (affineTransform v M a) = fracHammingDist u v := by
    have heq1 : affineTransform u M a = linearTransform (fun x ↦ u (x + a)) M := rfl
    have heq2 : affineTransform v M a = linearTransform (fun x ↦ v (x + a)) M := rfl
    rw [heq1, heq2, fracHammingDist_linearTransform_both]
    unfold fracHammingDist; congr 1; norm_cast; unfold hammingDist
    refine Finset.card_bij (fun x _ ↦ x + a)
      (fun _ hx ↦ by simpa only [mem_filter, mem_univ, true_and] using hx)
      (fun _ _ _ _ heq ↦ add_right_cancel heq)
      (fun y hy ↦ ⟨y + a, by simpa only [mem_filter, mem_univ, true_and,
        BitString.add_cancel_right] using hy, by simp⟩)
  have hcomm (u v : BooleanFunction n) : affineDist u v = affineDist v u := by
    have hle (x y : BooleanFunction n) : affineDist x y ≤ affineDist y x := by
      obtain ⟨M, a, hxy⟩ := hexists y x
      rw [hxy]
      have hinv : affineTransform (affineTransform x M⁻¹ (linearAct M⁻¹ a)) M a = x := by
        funext z; simp [affineTransform_apply, linearAct_add, ← linearAct_mul]
      calc affineDist x y
          ≤ fracHammingDist (affineTransform x M⁻¹ (linearAct M⁻¹ a)) y :=
            Finset.inf'_le _ (mem_univ (M⁻¹, linearAct M⁻¹ a))
        _ = fracHammingDist (affineTransform (affineTransform x M⁻¹ (linearAct M⁻¹ a)) M a)
              (affineTransform y M a) := (hboth _ _ M a).symm
        _ = fracHammingDist (affineTransform y M a) x := by rw [hinv, fracHammingDist_comm]
    exact le_antisymm (hle u v) (hle v u)
  obtain ⟨M₁, a₁, h₁⟩ := hexists f g
  obtain ⟨M₂, a₂, h₂⟩ := hexists h g
  rw [h₁, hcomm g h, h₂]
  set M := M₁ * M₂⁻¹
  set a := linearAct M a₂ + a₁
  have hcomp : affineTransform (affineTransform f M a) M₂ a₂ = affineTransform f M₁ a₁ := by
    funext x
    simp only [affineTransform_apply, linearAct_add, ← linearAct_mul]
    have hM : M * M₂ = M₁ := by simp [M, mul_assoc]
    have ha : linearAct M a₂ + a = a₁ := by
      simp only [a, ← add_assoc, BitString.add_self, zero_add]
    rw [hM, add_assoc, ha]
  calc affineDist f h
      ≤ fracHammingDist (affineTransform f M a) h := Finset.inf'_le _ (mem_univ (M, a))
    _ = fracHammingDist (affineTransform (affineTransform f M a) M₂ a₂)
          (affineTransform h M₂ a₂) := (hboth _ _ M₂ a₂).symm
    _ = fracHammingDist (affineTransform f M₁ a₁) (affineTransform h M₂ a₂) := by rw [hcomp]
    _ ≤ fracHammingDist (affineTransform f M₁ a₁) g +
          fracHammingDist g (affineTransform h M₂ a₂) := fracHammingDist_triangle _ _ _
    _ = fracHammingDist (affineTransform f M₁ a₁) g +
          fracHammingDist (affineTransform h M₂ a₂) g := by rw [fracHammingDist_comm g]

/-! ### Sparse signed character-sum approximation and linear compression -/

/-- Explicit sample count `max 1 (⌈2 · normL1² / ε² · log(2 / δ)⌉ + 1)` for sparse character
approximation. -/
noncomputable def havivRegevSampleCount (normL1 ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) + 1)

/-- Sample count is always positive. -/
theorem havivRegevSampleCount_pos (normL1 ε δ : ℝ) :
    0 < havivRegevSampleCount normL1 ε δ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Sample count strictly exceeds `2 · normL1² / ε² · log (2 / δ)`. -/
theorem havivRegevSampleCount_gt (normL1 ε δ : ℝ) :
    2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ) < (havivRegevSampleCount normL1 ε δ : ℝ) := by
  have h1 : (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) + 1 : ℕ) ≤
      havivRegevSampleCount normL1 ε δ := le_max_right _ _
  have h2 : 2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤
      (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) : ℝ) + 1 ≤
      (havivRegevSampleCount normL1 ε δ : ℝ) := by exact_mod_cast h1
  linarith

/-- General-`m` multiset sparse character approximation: for any `m > 2 ‖p‖₁² / ε² · log(2/δ)`,
there exist `m` characters and signs whose scaled sum approximates `p` within `ε` on all but
strictly fewer than a `δ` fraction of inputs. -/
theorem havivRegev_multiset_approx_of_gt {n m : ℕ} (p : BitString n → ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hm_pos : 0 < m)
    (hm_gt : 2 * spectralNorm p ^ 2 / ε ^ 2 * Real.log (2 / δ) < (m : ℝ)) :
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      (#{x : BitString n | ε ≤ |p x - (spectralNorm p / (m : ℝ)) *
          ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|} : ℝ) / (2 : ℝ) ^ n < δ := by
  classical
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  rcases eq_or_lt_of_le (spectralNorm_nonneg p) with hzero | hnorm_pos
  · refine ⟨fun _ ↦ ∅, fun _ ↦ false, ?_⟩
    have hp0 : ∀ x : BitString n, p x = 0 := fun x ↦ by
      have h := abs_le_spectralNorm p x
      rw [← hzero] at h
      exact abs_nonpos_iff.mp h
    have hempty : ({x : BitString n | ε ≤ |p x - (spectralNorm p / (m : ℝ)) *
        ∑ j : Fin m, signVal false * chi ℝ ∅ x|} : Finset (BitString n)) = ∅ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, hp0, ← hzero, zero_div, zero_mul, sub_zero,
        abs_zero, notMem_empty, iff_false, not_le]
      exact hε
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    exact hδ
  · set L := spectralNorm p with hL_def
    have hsum_prob : ∑ T : Finset (Fin n), ENNReal.ofReal (|fourierCoeff p T| / L) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← sum_div,
        ← spectralNorm_eq_sum p, ← hL_def, div_self hnorm_pos.ne', ENNReal.ofReal_one]
    let μ : PMF (Finset (Fin n)) :=
      PMF.ofFintype (fun T ↦ ENNReal.ofReal (|fourierCoeff p T| / L)) hsum_prob
    let sgn : Finset (Fin n) → Bool := fun T ↦ decide (fourierCoeff p T < 0)
    have hsgn_mul (T : Finset (Fin n)) :
        signVal (sgn T) * |fourierCoeff p T| = fourierCoeff p T := by
      dsimp only [sgn]
      by_cases hneg : fourierCoeff p T < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    let P : PMF (Fin m → Finset (Fin n)) := PMF.pi fun _ : Fin m ↦ μ
    let bad (ω : Fin m → Finset (Fin n)) (x : BitString n) : Prop :=
      ε ≤ |p x - (L / (m : ℝ)) * ∑ j : Fin m, signVal (sgn (ω j)) * chi ℝ (ω j) x|
    have hpoint_lt (x : BitString n) : (P.toOuterMeasure {ω | bad ω x}).toReal < δ := by
      let sx : Finset (Fin n) → ℝ := fun T ↦ signVal (sgn T) * chi ℝ T x
      have hsx_le (T : Finset (Fin n)) : |sx T| ≤ 1 := by simp [sx]
      have hmean : ∑ T : Finset (Fin n), (μ T).toReal * sx T = p x / L := by
        have hterm (T : Finset (Fin n)) :
            (μ T).toReal * sx T = fourierCoeff p T * chi ℝ T x / L := by
          simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _)
            hnorm_pos.le), sx]
          calc |fourierCoeff p T| / L * (signVal (sgn T) * chi ℝ T x)
              = (signVal (sgn T) * |fourierCoeff p T|) * chi ℝ T x / L := by ring
            _ = fourierCoeff p T * chi ℝ T x / L := by rw [hsgn_mul]
        simp_rw [hterm, ← sum_div, sum_fourierCoeff_mul_chi]
      have hevent : {ω : Fin m → Finset (Fin n) | bad ω x} =
          {ω | ε / L ≤ |(∑ j : Fin m, sx (ω j)) / (m : ℝ) -
            ∑ T : Finset (Fin n), (μ T).toReal * sx T|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, bad, hmean, sx]
        have hdiff : p x - (L / (m : ℝ)) * ∑ j : Fin m, signVal (sgn (ω j)) * chi ℝ (ω j) x =
            -(L * ((∑ j : Fin m, signVal (sgn (ω j)) * chi ℝ (ω j) x) / (m : ℝ) - p x / L)) := by
          field_simp [hnorm_pos.ne', hm_posR.ne']; ring
        rw [hdiff, abs_neg, abs_mul, abs_of_pos hnorm_pos]
        exact (div_le_iff₀' hnorm_pos).symm
      have hhoeff := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) μ sx hsx_le
        (div_nonneg hε.le hnorm_pos.le)
      rw [← hevent] at hhoeff
      have hreal : (P.toOuterMeasure {ω | bad ω x}).toReal ≤
          2 * Real.exp (-((m : ℝ) * (ε / L) ^ 2) / 2) :=
        (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top P _) (by positivity)).mp hhoeff
      refine lt_of_le_of_lt hreal ?_
      have hexp_lt : -((m : ℝ) * (ε / L) ^ 2) / 2 < -Real.log (2 / δ) := by
        have hpos : 0 < (ε / L) ^ 2 / 2 := by positivity
        have hmul := mul_lt_mul_of_pos_right hm_gt hpos
        have hlhs : 2 * L ^ 2 / ε ^ 2 * Real.log (2 / δ) * ((ε / L) ^ 2 / 2) =
            Real.log (2 / δ) := by field_simp [hε.ne', hnorm_pos.ne']
        have hrhs : (m : ℝ) * ((ε / L) ^ 2 / 2) = (m : ℝ) * (ε / L) ^ 2 / 2 := by ring
        linarith
      calc 2 * Real.exp (-((m : ℝ) * (ε / L) ^ 2) / 2)
          < 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
        _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ := by field_simp [hδ.ne']
    let badFrac (ω : Fin m → Finset (Fin n)) : ℝ :=
      (#{x : BitString n | bad ω x} : ℝ) / (2 : ℝ) ^ n
    have havg : ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω < δ := by
      have hcard : (#(univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
        simp only [card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      have hswap : ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω =
          𝔼 x : BitString n, (P.toOuterMeasure {ω | bad ω x}).toReal := by
        rw [expect_eq_sum_div_card, hcard]
        dsimp only [badFrac]
        simp_rw [← mul_div_assoc]
        rw [← sum_div]
        congr 1
        simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum,
          mul_ite, mul_one, mul_zero]
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [PMF.toOuterMeasure_apply_toReal]
        rfl
      rw [hswap, expect_eq_sum_div_card, hcard]
      have hsum_lt : ∑ x : BitString n, (P.toOuterMeasure {ω | bad ω x}).toReal <
          ∑ _x : BitString n, δ :=
        sum_lt_sum_of_nonempty univ_nonempty fun x _ ↦ hpoint_lt x
      rw [div_lt_iff₀ (by positivity)]
      simpa [sum_const, nsmul_eq_mul, hcard, mul_comm] using hsum_lt
    have hexists : ∃ ω : Fin m → Finset (Fin n), badFrac ω < δ := by
      by_contra hno
      push Not at hno
      have hge : δ ≤ ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω := by
        calc δ = (∑ ω : Fin m → Finset (Fin n), (P ω).toReal) * δ := by
              rw [PMF.sum_toReal, one_mul]
          _ = ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * δ := sum_mul ..
          _ ≤ ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω :=
              sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hno ω) ENNReal.toReal_nonneg
      linarith
    obtain ⟨ω, hω⟩ := hexists
    exact ⟨ω, fun j ↦ sgn (ω j), hω⟩

/-- Multiset sparse character approximation with `havivRegevSampleCount`. -/
theorem havivRegev_multiset_approx {n : ℕ} (p : BitString n → ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    let m := havivRegevSampleCount (spectralNorm p) ε δ
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      (#{x : BitString n | ε ≤ |p x - (spectralNorm p / (m : ℝ)) *
          ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|} : ℝ) / (2 : ℝ) ^ n < δ :=
  havivRegev_multiset_approx_of_gt p hδ hε (havivRegevSampleCount_pos _ _ _)
    (havivRegevSampleCount_gt _ _ _)

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`. -/
private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h3 : 1 / 2 * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h2
  rwa [Real.log_exp] at this

/-- Explicit upper bound `havivRegevSampleCount t (1 - α) δ ≤ 8 · (t² / (1 - α)² · log(1/δ))`. -/
theorem havivRegevSampleCount_le_eight_mul {t α δ : ℝ} (hα1 : α < 1) (ht : 1 - α ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (havivRegevSampleCount t (1 - α) δ : ℝ) ≤
      8 * (t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ)) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := half_le_log_two.trans hlog2_le
  have hlog_2div : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog_2div_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hratio_ge : (1 : ℝ) ≤ t ^ 2 / (1 - α) ^ 2 := by
    rw [one_le_div (by positivity)]; nlinarith
  have hprod_ge : (1 / 2 : ℝ) ≤ t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ) := by nlinarith
  have hval_le : 2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) ≤
      4 * (t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ)) := by
    have h1 : 2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) =
        2 * (t ^ 2 / (1 - α) ^ 2) * Real.log (2 / δ) := by ring
    rw [h1]; nlinarith
  unfold havivRegevSampleCount
  push_cast
  rw [max_le_iff]
  refine ⟨by linarith, ?_⟩
  have hceil : (Nat.ceil (2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ)) : ℝ) <
      2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- Approximate spectral norm sign-sum approximation for any upper bound `T ≥ ‖f‖_{1,α}`. -/
theorem bs_approx_spectral_of_le {n : ℕ} (f : BooleanFunction n) {α δ T : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hT : approxSpectralNorm α (fun x ↦ signVal (f x)) ≤ T) :
    let m := havivRegevSampleCount T (1 - α) δ
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      fracHammingDist f (signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x) ≤ δ := by
  dsimp only
  set t := approxSpectralNorm α (fun x ↦ signVal (f x)) with ht_def
  set m := havivRegevSampleCount T (1 - α) δ with hm_def
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have ht_ge : 1 - α ≤ t := one_sub_le_approxSpectralNorm_bool hα0 f
  have ht_pos : 0 < t := lt_of_lt_of_le h1a ht_ge
  have hm_pos : 0 < m := havivRegevSampleCount_pos _ _ _
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨p, hp_approx, hp_norm⟩ := exists_isApprox_spectralNorm_eq hα0 (fun x ↦ signVal (f x))
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hm_gt : 2 * spectralNorm p ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) < (m : ℝ) := by
    have hsq : spectralNorm p ^ 2 ≤ T ^ 2 := by rw [hp_norm]; nlinarith
    have hle : 2 * spectralNorm p ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) ≤
        2 * T ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) := by gcongr
    exact lt_of_le_of_lt hle (havivRegevSampleCount_gt T (1 - α) δ)
  obtain ⟨S, a, hbad⟩ := havivRegev_multiset_approx_of_gt p hδ0 h1a hm_pos hm_gt
  refine ⟨S, a, ?_⟩
  set F : BooleanFunction n := signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x
  have hsub : (univ.filter fun x : BitString n ↦ f x ≠ F x) ⊆
      univ.filter fun x : BitString n ↦
        1 - α ≤ |p x - (spectralNorm p / (m : ℝ)) *
          ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x| := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_contra hlt
    push Not at hlt
    have htri : |signVal (f x) - (t / (m : ℝ)) *
        ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x| < 1 := by
      have h1 : |signVal (f x) - p x| ≤ α := hp_approx.apply x
      rw [hp_norm] at hlt
      calc |signVal (f x) - (t / (m : ℝ)) * ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|
          = |(signVal (f x) - p x) +
              (p x - (t / (m : ℝ)) * ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x)| := by ring_nf
        _ ≤ |signVal (f x) - p x| +
              |p x - (t / (m : ℝ)) * ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x| := abs_add_le _ _
        _ < α + (1 - α) := by linarith
        _ = 1 := by ring
    set sumVal : ℝ := ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x
    have hscale_pos : 0 < t / (m : ℝ) := div_pos ht_pos hm_posR
    apply hx
    cases hfx : f x
    · rw [hfx, signVal_false] at htri
      have hpos : 0 < (t / (m : ℝ)) * sumVal := by linarith [(abs_lt.mp htri).2]
      have hspos : 0 < sumVal := pos_of_mul_pos_right hpos hscale_pos.le
      simp only [F, signRound_apply]
      exact (decide_eq_false_iff_not.mpr (not_lt.mpr hspos.le)).symm
    · rw [hfx, signVal_true] at htri
      have hneg : (t / (m : ℝ)) * sumVal < 0 := by linarith [(abs_lt.mp htri).1]
      have hsneg : sumVal < 0 := neg_of_mul_neg_right hneg hscale_pos.le
      simp only [F, signRound_apply]
      exact (decide_eq_true_iff.mpr hsneg).symm
  have hle_frac : fracHammingDist f F ≤
      (#{x : BitString n | 1 - α ≤ |p x - (spectralNorm p / (m : ℝ)) *
        ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|} : ℝ) / (2 : ℝ) ^ n := by
    rw [fracHammingDist_eq]
    unfold hammingDist
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_le_card hsub
  exact hle_frac.trans hbad.le

/-- Every Boolean function `f` with `α`-approximate spectral norm `t` is `δ`-close in fractional
Hamming distance to the sign of a signed sum of at most `8 · t² / (1 - α)² · log(1/δ)` parity
characters. -/
theorem bs_approx_spectral {n : ℕ} (f : BooleanFunction n) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let t := approxSpectralNorm α (fun x ↦ signVal (f x))
    let m := havivRegevSampleCount t (1 - α) δ
    (m : ℝ) ≤ 8 * (t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ)) ∧
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      fracHammingDist f (signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x) ≤ δ :=
  ⟨havivRegevSampleCount_le_eight_mul hα1 (one_sub_le_approxSpectralNorm_bool hα0 f) hδ0 hδ1,
    bs_approx_spectral_of_le f hα0 hα1 hδ0 hδ1 le_rfl⟩

/-- Linear compression of `m` parity characters into the first `min m n` coordinate positions via
an invertible matrix `M ∈ GL_n(𝔽₂)`. -/
theorem exists_gl_compress_characters {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    ∃ M : GL (Fin n) (ZMod 2),
      ∀ (j : Fin m) (i : Fin n), min m n ≤ i.val → i ∉ dualAct M (S j) := by
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun j : Fin m ↦ setToVec n (S j))
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  set r := Module.finrank (ZMod 2) V with hr_def
  set s := Module.finrank (ZMod 2) W with hs_def
  have hrs : r + s = n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hVW
  have hr_le_m : r ≤ m := by
    have h := finrank_span_le_card (R := ZMod 2) (Set.range fun j : Fin m ↦ setToVec n (S j))
    have hto : (Set.range fun j : Fin m ↦ setToVec n (S j)).toFinset =
        Finset.univ.image (fun j : Fin m ↦ setToVec n (S j)) := by ext v; simp
    have hcard : #(Set.range fun j : Fin m ↦ setToVec n (S j)).toFinset ≤ m := by
      rw [hto]; exact (Finset.card_image_le).trans_eq (by simp)
    exact h.trans hcard
  have hr_le_min : r ≤ min m n := le_min hr_le_m (by omega)
  let bV := Module.finBasis (ZMod 2) V
  let bW := Module.finBasis (ZMod 2) W
  let eVW : (V × W) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := Submodule.prodEquivOfIsCompl V W hVW
  let L1 : (Fin n → ZMod 2) ≃ₗ[ZMod 2] ((Fin r → ZMod 2) × (Fin s → ZMod 2)) :=
    eVW.symm.trans (bV.equivFun.prodCongr bW.equivFun)
  let L2 : ((Fin r → ZMod 2) × (Fin s → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun p i ↦ if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
      invFun := fun z ↦ (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨r + j.val, by omega⟩)
      left_inv := fun ⟨u, w⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (r + i.val < r) := by omega
          simp [hnot]
      right_inv := fun z ↦ by
        funext i
        by_cases h : i.val < r
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by change r + (i.val - r) = i.val; omega)
      map_add' := fun p q ↦ by funext i; by_cases h : i.val < r <;> simp [h]
      map_smul' := fun c p ↦ by funext i; by_cases h : i.val < r <;> simp [h] }
  let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := L1.trans L2
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' L.toLinearMap
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' L.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  let M : GL (Fin n) (ZMod 2) :=
    ⟨A.transpose, B.transpose,
      by rw [← transpose_mul, hBA, transpose_one],
      by rw [← transpose_mul, hAB, transpose_one]⟩
  refine ⟨M, fun j i hi hmem ↦ ?_⟩
  have hvec_one : setToVec n (dualAct M (S j)) i = 1 := by simp [hmem]
  have hmul : M.val.transpose.mulVec (setToVec n (S j)) = L (setToVec n (S j)) := by
    change A.transpose.transpose *ᵥ setToVec n (S j) = L (setToVec n (S j))
    rw [transpose_transpose]
    exact LinearMap.toMatrix'_mulVec L.toLinearMap (setToVec n (S j))
  have hv_mem : setToVec n (S j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have heVW_snd : (eVW.symm (setToVec n (S j))).2 = 0 :=
    (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero V W hVW).mpr hv_mem
  have hL1_snd : (L1 (setToVec n (S j))).2 = 0 := by simp [L1, heVW_snd]
  have hnot_lt : ¬ (i.val < r) := by omega
  have hLi : L (setToVec n (S j)) i = 0 := by simp [L, L2, hnot_lt, hL1_snd]
  rw [setToVec_dualAct, hmul, hLi] at hvec_one
  exact zero_ne_one hvec_one

end CslibFrontier.Foundations.BooleanAnalysis
