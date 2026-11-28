module

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging Samplers, Matrix Samplers, and Sampler Composition

An averaging sampler estimates the uniform expectation of any bounded test function on bitstrings
using a deterministic map from a short random seed to a tuple of samples. Strong averaging samplers
simultaneously estimate averages of coordinate-dependent sequences of test functions, and matrix
samplers extend averaging samplers to complex matrix-valued functions under the spectral (L2
operator) norm.

This module defines averaging samplers, strong averaging samplers, spectral-norm matrix samplers,
and general normed-space samplers, and proves their core structural composition theorems, Hermitian
dilation reduction, entrywise spectral-norm reduction, and the reduction from strong averaging
samplers to strong seeded randomness extractors.

## Main definitions

* `CslibFrontier.Probability.Sampler.IsAveragingSampler`: `(δ, ε)` averaging sampler on bitstrings.
* `CslibFrontier.Probability.Sampler.IsStrongAveragingSampler`: strong `(δ, ε)` averaging sampler
  for sequences of `[0, 1]`-valued test functions.
* `CslibFrontier.Probability.Sampler.IsMatrixSampler`: `d`-dimensional spectral-norm `(δ, ε)`
  matrix sampler on `ℂ^{d × d}`.
* `CslibFrontier.Probability.Sampler.IsNormedClassSampler`,
  `CslibFrontier.Probability.Sampler.IsNormedSampler`: samplers for general real normed vector
  spaces.
* `CslibFrontier.Probability.Sampler.strongCompose`,
  `CslibFrontier.Probability.Sampler.seedCompose`: sub-sampling and seed-sampling composition
  operators.
* `CslibFrontier.Probability.Sampler.hermitianDilation`: `2 d × 2 d` Hermitian block dilation of a
  complex `d × d` matrix.
* `CslibFrontier.Probability.Sampler.extractorOfSampler`: seeded extractor induced by a
  power-of-two-sample sampler.

## Main results

* `CslibFrontier.Probability.Sampler.strong_composition`: composing an averaging sampler with a
  strong averaging sampler yields a strong averaging sampler with additive parameters.
* `CslibFrontier.Probability.Sampler.sampler_concatenation`: sub-sampling composition of averaging
  samplers.
* `CslibFrontier.Probability.Sampler.matrix_composition`: sub-sampling composition of matrix
  samplers.
* `CslibFrontier.Probability.Sampler.seed_matrix_composition`: seed-sampling composition of an
  outer matrix sampler with an inner averaging sampler.
* `CslibFrontier.Probability.Sampler.norm_bound_complex`,
  `CslibFrontier.Probability.Sampler.sampler_implies_matrix_sampler`: entrywise spectral-norm
  bounds and reduction from averaging samplers to matrix samplers.
* `CslibFrontier.Probability.Sampler.norm_hermitianDilation`,
  `CslibFrontier.Probability.Sampler.hermitian_implies_general`: spectral-norm preservation of
  Hermitian dilation and reduction of general matrix samplers to Hermitian ones.
* `CslibFrontier.Probability.Sampler.sampler_implies_extractor`: strong averaging samplers with
  `2 ^ d` samples yield strong seeded randomness extractors.
-/

public section

namespace CslibFrontier.Probability.Sampler

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Uniform Probability and Empirical Averages -/

/-- The probability of an event `S` under the uniform distribution on `n`-bit strings. -/
@[expose] noncomputable def uniformProb {n : ℕ} (S : Set (BitString n)) : ℝ :=
  ((PMF.uniformOfFintype (BitString n)).toOuterMeasure S).toReal

/-- The uniform probability of an event equals its cardinality divided by `2 ^ n`. -/
theorem uniformProb_eq_card_div {n : ℕ} (S : Set (BitString n)) [DecidablePred (· ∈ S)] :
    uniformProb S = (#(univ.filter fun x : BitString n => x ∈ S) : ℝ) / (2 : ℝ) ^ n := by
  unfold uniformProb
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    rw [BitString.card]; push_cast; rfl
  rw [hcard]

/-- Uniform probability is nonnegative. -/
theorem uniformProb_nonneg {n : ℕ} (S : Set (BitString n)) : 0 ≤ uniformProb S :=
  ENNReal.toReal_nonneg

/-- Uniform probability is at most `1`. -/
theorem uniformProb_le_one {n : ℕ} (S : Set (BitString n)) : uniformProb S ≤ 1 := by
  unfold uniformProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one _ S)

/-- Complement law for uniform probability. -/
theorem uniformProb_add_compl {n : ℕ} (S : Set (BitString n)) :
    uniformProb S + uniformProb Sᶜ = 1 :=
  toOuterMeasure_toReal_add_compl _ S

/-- `1 - δ ≤ uniformProb S` is equivalent to `uniformProb Sᶜ ≤ δ`. -/
theorem one_sub_le_uniformProb_iff {n : ℕ} {S : Set (BitString n)} {δ : ℝ} :
    1 - δ ≤ uniformProb S ↔ uniformProb Sᶜ ≤ δ := by
  have h := uniformProb_add_compl S
  constructor <;> intro h' <;> linarith

/-- Monotonicity of uniform probability. -/
theorem uniformProb_mono {n : ℕ} {S T : Set (BitString n)} (h : S ⊆ T) :
    uniformProb S ≤ uniformProb T := by
  unfold uniformProb
  exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono h)

/-- Union bound for uniform probability. -/
theorem uniformProb_union_le {n : ℕ} (S T : Set (BitString n)) :
    uniformProb (S ∪ T) ≤ uniformProb S + uniformProb T := by
  unfold uniformProb
  exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le S T)
    (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)

/-- Finite union bound for uniform probability. -/
theorem uniformProb_biUnion_le {n : ℕ} {ι : Type*} (I : Finset ι)
    (S : ι → Set (BitString n)) :
    uniformProb (⋃ i ∈ I, S i) ≤ ∑ i ∈ I, uniformProb (S i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp [uniformProb]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (uniformProb_union_le _ _).trans (by linarith)

/-- Uniform probability of an event on concatenated bitstrings averaged over the first prefix. -/
theorem uniformProb_append_eq_avg {n₁ n₂ : ℕ} (S : Set (BitString (n₁ + n₂))) :
    uniformProb S =
      (∑ x₁ : BitString n₁, uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ S}) /
        (2 : ℝ) ^ n₁ := by
  classical
  let e : BitString n₁ × BitString n₂ ≃ BitString (n₁ + n₂) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fstBits x, sndBits x)
      left_inv := fun p => Prod.ext (fstBits_append p.1 p.2) (sndBits_append p.1 p.2)
      right_inv := fun x => append_fstBits_sndBits x }
  rw [uniformProb_eq_card_div]
  simp_rw [uniformProb_eq_card_div]
  rw [← Finset.sum_div, div_div, ← pow_add, add_comm n₂ n₁]
  congr 1
  norm_cast
  have hbij :
      #(univ.filter fun x : BitString (n₁ + n₂) => x ∈ S) =
        #(univ.filter fun p : BitString n₁ × BitString n₂ => e p ∈ S) := by
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simpa using hx
    · intro x₁ _ x₂ _ h
      exact e.symm.injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨e p, by simp [hp], e.symm_apply_apply p⟩
  rw [hbij]
  have hbiu :
      (univ.filter fun p : BitString n₁ × BitString n₂ => e p ∈ S) =
        (univ : Finset (BitString n₁)).biUnion fun x₁ =>
          (univ.filter fun x₂ : BitString n₂ => Fin.append x₁ x₂ ∈ S).image (x₁, ·) := by
    ext ⟨x₁, x₂⟩
    simp [e]
  rw [hbiu, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    congr 1
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_image, mem_filter, mem_univ, true_and] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, h⟩ := hp₂
    exact hab (congrArg Prod.fst h).symm

/-- Empirical average of a real-valued sequence indexed by `Fin t`. -/
@[expose] noncomputable def avgReal {t : ℕ} (g : Fin t → ℝ) : ℝ :=
  (∑ i : Fin t, g i) / (t : ℝ)

/-- Uniform expectation of a real-valued function on `BitString m`. -/
@[expose] noncomputable def expectUniform {m : ℕ} (f : BitString m → ℝ) : ℝ :=
  (∑ x : BitString m, f x) / (2 : ℝ) ^ m

/-- Empirical average of a vector-valued sequence indexed by `Fin t`. -/
@[expose] noncomputable def avgVec {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {t : ℕ} (g : Fin t → V) : V :=
  ((t : ℝ)⁻¹) • ∑ i : Fin t, g i

/-- Uniform expectation of a vector-valued function on `BitString m`. -/
@[expose] noncomputable def expectUniformVec {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {m : ℕ} (f : BitString m → V) : V :=
  (((2 : ℝ) ^ m)⁻¹) • ∑ x : BitString m, f x

/-- Empirical average of a matrix-valued sequence indexed by `Fin t`. -/
@[expose] noncomputable def avgMatrix {t d : ℕ}
    (A : Fin t → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((t : ℝ)⁻¹) • ∑ i : Fin t, A i

/-- Uniform expectation of a matrix-valued function on `BitString m`. -/
@[expose] noncomputable def expectUniformMatrix {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (((2 : ℝ) ^ m)⁻¹) • ∑ x : BitString m, f x

/-- `avgReal` of a constant function equals that constant when `t ≠ 0`. -/
theorem avgReal_const {t : ℕ} (ht : t ≠ 0) (c : ℝ) :
    avgReal (fun _ : Fin t => c) = c := by
  unfold avgReal
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  simp [ht']

/-- `avgReal` splits across subtraction. -/
theorem avgReal_sub {t : ℕ} (f g : Fin t → ℝ) :
    avgReal (fun i => f i - g i) = avgReal f - avgReal g := by
  simp [avgReal, Finset.sum_sub_distrib, sub_div]

/-- Norm of `avgMatrix` is bounded by `1` if every summand has norm at most `1`. -/
theorem norm_avgMatrix_le_one {t d : ℕ} (ht : t ≠ 0)
    {A : Fin t → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, ‖A i‖ ≤ 1) :
    ‖avgMatrix A‖ ≤ 1 := by
  unfold avgMatrix
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  calc (t : ℝ)⁻¹ * ‖∑ i : Fin t, A i‖
      ≤ (t : ℝ)⁻¹ * ∑ i : Fin t, ‖A i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht'.le)
    _ ≤ (t : ℝ)⁻¹ * ∑ _i : Fin t, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hA i) (inv_nonneg.mpr ht'.le)
    _ = 1 := by simp [ht'.ne']

/-- Norm of `expectUniformMatrix` is bounded by `1` if every value has norm at most `1`. -/
theorem norm_expectUniformMatrix_le_one {m d : ℕ}
    {f : BitString m → Matrix (Fin d) (Fin d) ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖expectUniformMatrix f‖ ≤ 1 := by
  unfold expectUniformMatrix
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc ((2 : ℝ) ^ m)⁻¹ * ‖∑ x : BitString m, f x‖
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ x : BitString m, ‖f x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _x : BitString m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hf x) (inv_nonneg.mpr hpos.le)
    _ = 1 := by simp [hpos.ne']

/-! ### Sampler Definitions -/

/-- A `(δ, ε)` averaging sampler for domain `BitString m` with `t` samples using `n` random
bits. -/
@[expose] def IsAveragingSampler {n m t : ℕ}
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f : BitString m → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    1 - δ ≤ uniformProb {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε}

/-- A strong `(δ, ε)` averaging sampler for domain `BitString m` with `t` samples using `n` random
bits: the concentration guarantee holds for every sequence of `t` test functions into `[0, 1]`. -/
@[expose] def IsStrongAveragingSampler {n m t : ℕ}
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f : Fin t → BitString m → ℝ, (∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) →
    1 - δ ≤ uniformProb {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε}

/-- Every strong averaging sampler is an averaging sampler. -/
theorem IsStrongAveragingSampler.isAveragingSampler {n m t : ℕ} (ht : t ≠ 0)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ}
    (h : IsStrongAveragingSampler samp δ ε) :
    IsAveragingSampler samp δ ε := by
  intro f hf
  have hs := h (fun _ => f) (fun _ x => hf x)
  refine hs.trans_eq (congrArg uniformProb ?_)
  ext x
  simp [avgReal_sub, avgReal_const ht]

/-- Monotonicity of averaging samplers in `δ` and `ε`. -/
theorem IsAveragingSampler.mono {n m t : ℕ} {samp : BitString n → Fin t → BitString m}
    {δ δ' ε ε' : ℝ} (h : IsAveragingSampler samp δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsAveragingSampler samp δ' ε' := by
  intro f hf
  calc 1 - δ' ≤ 1 - δ := by linarith
    _ ≤ uniformProb {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε} := h f hf
    _ ≤ uniformProb {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε'} :=
        uniformProb_mono fun x hx => le_trans hx hε

/-- Monotonicity of strong averaging samplers in `δ` and `ε`. -/
theorem IsStrongAveragingSampler.mono {n m t : ℕ} {samp : BitString n → Fin t → BitString m}
    {δ δ' ε ε' : ℝ} (h : IsStrongAveragingSampler samp δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsStrongAveragingSampler samp δ' ε' := by
  intro f hf
  calc 1 - δ' ≤ 1 - δ := by linarith
    _ ≤ uniformProb {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε} :=
        h f hf
    _ ≤ uniformProb {x | |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε'} :=
        uniformProb_mono fun x hx => le_trans hx hε

/-- A `d`-dimensional `(δ, ε)` matrix sampler for domain `BitString m` with `t` samples using `n`
random bits, measured in the spectral (L2 operator) norm on `ℂ^{d × d}`. -/
@[expose] def IsMatrixSampler {n m t : ℕ} (d : ℕ)
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f : BitString m → Matrix (Fin d) (Fin d) ℂ, (∀ x, ‖f x‖ ≤ 1) →
    1 - δ ≤ uniformProb {x | ‖avgMatrix (fun i => f (samp x i)) - expectUniformMatrix f‖ ≤ ε}

/-- Monotonicity of matrix samplers in `δ` and `ε`. -/
theorem IsMatrixSampler.mono {n m t d : ℕ} {samp : BitString n → Fin t → BitString m}
    {δ δ' ε ε' : ℝ} (h : IsMatrixSampler d samp δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsMatrixSampler d samp δ' ε' := by
  intro f hf
  calc 1 - δ' ≤ 1 - δ := by linarith
    _ ≤ uniformProb {x | ‖avgMatrix (fun i => f (samp x i)) - expectUniformMatrix f‖ ≤ ε} :=
        h f hf
    _ ≤ uniformProb {x | ‖avgMatrix (fun i => f (samp x i)) - expectUniformMatrix f‖ ≤ ε'} :=
        uniformProb_mono fun x hx => le_trans hx hε

/-- A `(V, F)`-sampler for a normed real vector space `V` and a function class
`F ⊆ {f : BitString m → V}`. -/
@[expose] def IsNormedClassSampler {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {n m t : ℕ} (F : Set (BitString m → V))
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  ∀ f ∈ F,
    1 - δ ≤ uniformProb {x | ‖avgVec (fun i => f (samp x i)) - expectUniformVec f‖ ≤ ε}

/-- A `V`-sampler for a normed real vector space `V` on the unit-ball function class. -/
@[expose] def IsNormedSampler {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {n m t : ℕ} (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) : Prop :=
  IsNormedClassSampler {f : BitString m → V | ∀ x, ‖f x‖ ≤ 1} samp δ ε

/-- A `d`-dimensional matrix sampler coincides with a unit-ball sampler on `ℂ^{d × d}` under the
spectral norm. -/
theorem isMatrixSampler_iff_isNormedSampler {n m t d : ℕ}
    (samp : BitString n → Fin t → BitString m) (δ ε : ℝ) :
    IsMatrixSampler d samp δ ε ↔
      IsNormedSampler (V := Matrix (Fin d) (Fin d) ℂ) samp δ ε :=
  Iff.rfl

/-! ### Constructive Operators -/

/-- Sub-sampling composition of an outer sampler (with `2 ^ d₁` samples) and an inner sampler on
index domain `BitString d₁`. -/
@[expose] def strongCompose {n₁ n₂ d₁ m t₂ : ℕ}
    (sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m)
    (sampIn : BitString n₂ → Fin t₂ → BitString d₁) :
    BitString (n₁ + n₂) → Fin t₂ → BitString m :=
  fun x i => sampOut (fstBits x) (BitString.equivFin d₁ (sampIn (sndBits x) i))

/-- Seed-sampling composition of an outer sampler (using `n₁` random bits) and an inner sampler
outputting seeds in `BitString n₁`. -/
@[expose] def seedCompose {n₁ n₂ m t₁ t₂ : ℕ}
    (sampOut : BitString n₁ → Fin t₁ → BitString m)
    (sampIn : BitString n₂ → Fin t₂ → BitString n₁) :
    BitString n₂ → Fin (t₂ * t₁) → BitString m :=
  fun x idx =>
    let p := finProdFinEquiv.symm idx
    sampOut (sampIn x p.1) p.2

/-- Viewing a `2 ^ d`-sample sampler as a seeded extractor
`BitString n → BitString d → BitString m`. -/
@[expose] def extractorOfSampler {n m d : ℕ}
    (samp : BitString n → Fin (2 ^ d) → BitString m) :
    BitString n → BitString d → BitString m :=
  fun x s => samp x (BitString.equivFin d s)

/-- The `2 d × 2 d` Hermitian block dilation `[[0, A], [Aᴴ, 0]]` of a complex `d × d` matrix. -/
@[expose] def hermitianDilation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A Aᴴ 0)

/-- The Hermitian dilation of any complex matrix is Hermitian. -/
theorem hermitianDilation_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (hermitianDilation A).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianDilation, Matrix.conjTranspose_reindex]
  congr 1
  rw [Matrix.fromBlocks_conjTranspose]
  simp

/-- Hermitian dilation is additive. -/
theorem hermitianDilation_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (A + B) = hermitianDilation A + hermitianDilation B := by
  ext i j
  simp only [hermitianDilation, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_add]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Hermitian dilation is subtractive. -/
theorem hermitianDilation_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (A - B) = hermitianDilation A - hermitianDilation B := by
  ext i j
  simp only [hermitianDilation, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_sub]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Hermitian dilation commutes with real scalar multiplication. -/
theorem hermitianDilation_smul_real {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (c • A) = c • hermitianDilation A := by
  ext i j
  simp only [hermitianDilation, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_smul, star_trivial]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Hermitian dilation commutes with finite sums. -/
theorem hermitianDilation_sum {d : ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (∑ i ∈ I, A i) = ∑ i ∈ I, hermitianDilation (A i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [hermitianDilation]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianDilation_add, ih]

/-- Hermitian dilation commutes with `avgMatrix`. -/
theorem hermitianDilation_avgMatrix {t d : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (avgMatrix A) = avgMatrix (fun i => hermitianDilation (A i)) := by
  rw [avgMatrix, avgMatrix, hermitianDilation_smul_real, hermitianDilation_sum]

/-- Hermitian dilation commutes with `expectUniformMatrix`. -/
theorem hermitianDilation_expectUniformMatrix {m d : ℕ}
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation (expectUniformMatrix f) =
      expectUniformMatrix (fun x => hermitianDilation (f x)) := by
  rw [expectUniformMatrix, expectUniformMatrix, hermitianDilation_smul_real, hermitianDilation_sum]

/-- The square of `hermitianDilation A` is block-diagonal with blocks `A * Aᴴ` and `Aᴴ * A`. -/
theorem hermitianDilation_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hermitianDilation A * hermitianDilation A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A)) := by
  ext i j
  simp only [hermitianDilation, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [Matrix.mul_apply]

/-! ### Sampler Composition Theorems -/

/-- Composing an outer `(δ, ε)` averaging sampler (with `2 ^ d₁` samples) and an inner strong
`(δ', ε')` averaging sampler (on domain `BitString d₁`) yields a strong `(δ + δ', ε + ε')`
averaging sampler with `t₂` samples and `n₁ + n₂` random bits. -/
theorem strong_composition {n₁ n₂ d₁ m t₂ : ℕ} (ht₂ : t₂ ≠ 0)
    {sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString d₁} {δ ε δ' ε' : ℝ}
    (hout : IsAveragingSampler sampOut δ ε)
    (hin : IsStrongAveragingSampler sampIn δ' ε') :
    IsStrongAveragingSampler (strongCompose sampOut sampIn) (δ + δ') (ε + ε') := by
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  let fAvg : BitString m → ℝ := fun z => avgReal (fun i => f i z)
  have hfAvg : ∀ z, 0 ≤ fAvg z ∧ fAvg z ≤ 1 := by
    intro z
    have ht₂pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₂)
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hf i z).1) ht₂pos.le
    · dsimp only [fAvg]
      rw [avgReal, div_le_one ht₂pos]
      calc ∑ i : Fin t₂, f i z ≤ ∑ _i : Fin t₂, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hf i z).2
        _ = (t₂ : ℝ) := by simp
  have houter := one_sub_le_uniformProb_iff.mp (hout fAvg hfAvg)
  let badOut : Set (BitString n₁) :=
    {x₁ | ε < |avgReal (fun j => fAvg (sampOut x₁ j)) - expectUniform fAvg|}
  have hbadOut : uniformProb badOut ≤ δ := by
    refine le_trans (uniformProb_mono fun x₁ hx₁ => ?_) houter
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx₁ ⊢
    exact hx₁
  let E : Set (BitString (n₁ + n₂)) :=
    {x | ε + ε' < |avgReal (fun i =>
      f i (strongCompose sampOut sampIn x i) - expectUniform (f i))|}
  have hcompl_eq :
      {x : BitString (n₁ + n₂) |
        |avgReal (fun i => f i (strongCompose sampOut sampIn x i) - expectUniform (f i))| ≤
          ε + ε'}ᶜ = E := by
    ext x
    simp [E]
  rw [hcompl_eq, uniformProb_append_eq_avg]
  have hinner (x₁ : BitString n₁) :
      uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ E} ≤
        if x₁ ∈ badOut then 1 else δ' := by
    split_ifs with hx₁
    · exact uniformProb_le_one _
    · have hx₁_good : |avgReal (fun j => fAvg (sampOut x₁ j)) - expectUniform fAvg| ≤ ε := by
        simpa [badOut] using hx₁
      let g : Fin t₂ → BitString d₁ → ℝ := fun i y => f i (sampOut x₁ (BitString.equivFin d₁ y))
      have hg : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1 := fun i y => hf i _
      have hin_g := one_sub_le_uniformProb_iff.mp (hin g hg)
      have havg_eq :
          avgReal (fun j => fAvg (sampOut x₁ j)) =
            avgReal (fun i => expectUniform (g i)) := by
        simp only [avgReal, fAvg, expectUniform, g]
        rw [← Finset.sum_div, Finset.sum_comm]
        push_cast
        rw [div_div, mul_comm ((t₂ : ℝ)) ((2 : ℝ) ^ d₁), ← div_div, ← Finset.sum_div]
        have hinner (i : Fin t₂) :
            ∑ x : Fin (2 ^ d₁), f i (sampOut x₁ x) =
              ∑ y : BitString d₁, f i (sampOut x₁ (BitString.equivFin d₁ y)) :=
          (Equiv.sum_comp (BitString.equivFin d₁) (fun j => f i (sampOut x₁ j))).symm
        simp_rw [hinner]
      have hexp_eq :
          expectUniform fAvg = avgReal (fun i => expectUniform (f i)) := by
        simp only [expectUniform, fAvg, avgReal]
        rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm ((t₂ : ℝ)) ((2 : ℝ) ^ m),
          ← div_div, ← Finset.sum_div]
      refine le_trans (uniformProb_mono fun x₂ hx₂ => ?_) hin_g
      simp only [Set.mem_ofPred_eq, E, strongCompose, fstBits_append, sndBits_append,
        Set.mem_compl_iff, not_le] at hx₂ ⊢
      have htri :
          |avgReal (fun i => f i (sampOut x₁ (BitString.equivFin d₁ (sampIn x₂ i))) -
              expectUniform (f i))| ≤
            |avgReal (fun i => g i (sampIn x₂ i) - expectUniform (g i))| +
              |avgReal (fun j => fAvg (sampOut x₁ j)) - expectUniform fAvg| := by
        rw [havg_eq, hexp_eq]
        have hdecomp :
            avgReal (fun i => f i (sampOut x₁ (BitString.equivFin d₁ (sampIn x₂ i))) -
                expectUniform (f i)) =
              avgReal (fun i => g i (sampIn x₂ i) - expectUniform (g i)) +
                (avgReal (fun i => expectUniform (g i)) -
                  avgReal (fun i => expectUniform (f i))) := by
          simp only [avgReal, g, Finset.sum_sub_distrib, sub_div]
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      linarith
  calc (∑ x₁ : BitString n₁, uniformProb {x₂ | Fin.append x₁ x₂ ∈ E}) / (2 : ℝ) ^ n₁
      ≤ (∑ x₁ : BitString n₁, (if x₁ ∈ badOut then (1 : ℝ) else δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁
        exact hinner x₁
    _ ≤ (∑ x₁ : BitString n₁, ((if x₁ ∈ badOut then (1 : ℝ) else 0) + δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁
        split_ifs
        · have hδ' : 0 ≤ δ' := by
            have := hin (fun _ _ => 0) (fun _ _ => ⟨le_rfl, zero_le_one⟩)
            have hle := uniformProb_le_one
              {x : BitString n₂ | |avgReal (fun _ : Fin t₂ => (0 : ℝ) -
                expectUniform (fun _ : BitString d₁ => 0))| ≤ ε'}
            linarith
          linarith
        · linarith
    _ = uniformProb badOut + δ' := by
        classical
        rw [Finset.sum_add_distrib, add_div, uniformProb_eq_card_div]
        have h1 :
            (∑ x₁ : BitString n₁, if x₁ ∈ badOut then (1 : ℝ) else 0) =
              (#(univ.filter fun x₁ : BitString n₁ => x₁ ∈ badOut) : ℝ) := by
          simp [Finset.sum_boole]
        have h2 : (∑ _x₁ : BitString n₁, δ') / (2 : ℝ) ^ n₁ = δ' := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ ≤ δ + δ' := by linarith

/-- Sub-sampling composition of two averaging samplers adds their failure probabilities and error
tolerances. -/
theorem sampler_concatenation {n₁ n₂ d₁ m t₂ : ℕ}
    {sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString d₁} {δ ε δ' ε' : ℝ}
    (hout : IsAveragingSampler sampOut δ ε)
    (hin : IsAveragingSampler sampIn δ' ε') :
    IsAveragingSampler (strongCompose sampOut sampIn) (δ + δ') (ε + ε') := by
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  have houter := one_sub_le_uniformProb_iff.mp (hout f hf)
  let badOut : Set (BitString n₁) :=
    {x₁ | ε < |avgReal (fun j => f (sampOut x₁ j)) - expectUniform f|}
  have hbadOut : uniformProb badOut ≤ δ := by
    refine le_trans (uniformProb_mono fun x₁ hx₁ => ?_) houter
    simpa [badOut] using hx₁
  let E : Set (BitString (n₁ + n₂)) :=
    {x | ε + ε' < |avgReal (fun i => f (strongCompose sampOut sampIn x i)) - expectUniform f|}
  have hcompl_eq :
      {x : BitString (n₁ + n₂) |
        |avgReal (fun i => f (strongCompose sampOut sampIn x i)) - expectUniform f| ≤
          ε + ε'}ᶜ = E := by
    ext x
    simp [E]
  rw [hcompl_eq, uniformProb_append_eq_avg]
  have hinner (x₁ : BitString n₁) :
      uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ E} ≤
        if x₁ ∈ badOut then 1 else δ' := by
    split_ifs with hx₁
    · exact uniformProb_le_one _
    · have hx₁_good : |avgReal (fun j => f (sampOut x₁ j)) - expectUniform f| ≤ ε := by
        simpa [badOut] using hx₁
      let g : BitString d₁ → ℝ := fun y => f (sampOut x₁ (BitString.equivFin d₁ y))
      have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf _
      have hin_g := one_sub_le_uniformProb_iff.mp (hin g hg)
      have hexp_g : expectUniform g = avgReal (fun j => f (sampOut x₁ j)) := by
        simp only [expectUniform, avgReal, g]
        congr 1
        · exact Equiv.sum_comp (BitString.equivFin d₁) (fun j => f (sampOut x₁ j))
        · push_cast; rfl
      refine le_trans (uniformProb_mono fun x₂ hx₂ => ?_) hin_g
      simp only [Set.mem_ofPred_eq, E, strongCompose, fstBits_append, sndBits_append,
        Set.mem_compl_iff, not_le] at hx₂ ⊢
      have htri :
          |avgReal (fun i => g (sampIn x₂ i)) - expectUniform f| ≤
            |avgReal (fun i => g (sampIn x₂ i)) - expectUniform g| +
              |expectUniform g - expectUniform f| := by
        have : avgReal (fun i => g (sampIn x₂ i)) - expectUniform f =
            (avgReal (fun i => g (sampIn x₂ i)) - expectUniform g) +
              (expectUniform g - expectUniform f) := by ring
        rw [this]
        exact abs_add_le _ _
      rw [← hexp_g] at hx₁_good
      linarith
  have hδ' : 0 ≤ δ' := by
    have h0 := hin (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
    have hle := uniformProb_le_one
      {x : BitString n₂ | |avgReal (fun _ : Fin t₂ => (0 : ℝ)) -
        expectUniform (fun _ : BitString d₁ => 0)| ≤ ε'}
    linarith
  calc (∑ x₁ : BitString n₁, uniformProb {x₂ | Fin.append x₁ x₂ ∈ E}) / (2 : ℝ) ^ n₁
      ≤ (∑ x₁ : BitString n₁, (if x₁ ∈ badOut then (1 : ℝ) else δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; exact hinner x₁
    _ ≤ (∑ x₁ : BitString n₁, ((if x₁ ∈ badOut then (1 : ℝ) else 0) + δ')) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; split_ifs <;> linarith
    _ = uniformProb badOut + δ' := by
        classical
        rw [Finset.sum_add_distrib, add_div, uniformProb_eq_card_div]
        have h1 :
            (∑ x₁ : BitString n₁, if x₁ ∈ badOut then (1 : ℝ) else 0) =
              (#(univ.filter fun x₁ : BitString n₁ => x₁ ∈ badOut) : ℝ) := by
          simp [Finset.sum_boole]
        have h2 : (∑ _x₁ : BitString n₁, δ') / (2 : ℝ) ^ n₁ = δ' := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ ≤ δ + δ' := by linarith

/-- Sub-sampling composition of two `d`-dimensional matrix samplers adds their failure
probabilities and spectral-norm error tolerances. -/
theorem matrix_composition {n₁ n₂ d₁ m t₂ d : ℕ}
    {sampOut : BitString n₁ → Fin (2 ^ d₁) → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString d₁} {δ₁ ε₁ δ₂ ε₂ : ℝ}
    (hout : IsMatrixSampler d sampOut δ₁ ε₁)
    (hin : IsMatrixSampler d sampIn δ₂ ε₂) :
    IsMatrixSampler d (strongCompose sampOut sampIn) (δ₁ + δ₂) (ε₁ + ε₂) := by
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  have houter := one_sub_le_uniformProb_iff.mp (hout f hf)
  let badOut : Set (BitString n₁) :=
    {x₁ | ε₁ < ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖}
  have hbadOut : uniformProb badOut ≤ δ₁ := by
    refine le_trans (uniformProb_mono fun x₁ hx₁ => ?_) houter
    simpa [badOut] using hx₁
  let E : Set (BitString (n₁ + n₂)) :=
    {x | ε₁ + ε₂ <
      ‖avgMatrix (fun i => f (strongCompose sampOut sampIn x i)) - expectUniformMatrix f‖}
  have hcompl_eq :
      {x : BitString (n₁ + n₂) |
        ‖avgMatrix (fun i => f (strongCompose sampOut sampIn x i)) - expectUniformMatrix f‖ ≤
          ε₁ + ε₂}ᶜ = E := by
    ext x
    simp [E]
  rw [hcompl_eq, uniformProb_append_eq_avg]
  have hinner (x₁ : BitString n₁) :
      uniformProb {x₂ : BitString n₂ | Fin.append x₁ x₂ ∈ E} ≤
        if x₁ ∈ badOut then 1 else δ₂ := by
    split_ifs with hx₁
    · exact uniformProb_le_one _
    · have hx₁_good : ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖ ≤ ε₁ := by
        simpa [badOut] using hx₁
      let g : BitString d₁ → Matrix (Fin d) (Fin d) ℂ :=
        fun y => f (sampOut x₁ (BitString.equivFin d₁ y))
      have hg : ∀ y, ‖g y‖ ≤ 1 := fun y => hf _
      have hin_g := one_sub_le_uniformProb_iff.mp (hin g hg)
      have hexp_g : expectUniformMatrix g = avgMatrix (fun j => f (sampOut x₁ j)) := by
        simp only [expectUniformMatrix, avgMatrix, g]
        congr 1
        · push_cast; rfl
        · exact Equiv.sum_comp (BitString.equivFin d₁) (fun j => f (sampOut x₁ j))
      refine le_trans (uniformProb_mono fun x₂ hx₂ => ?_) hin_g
      simp only [Set.mem_ofPred_eq, E, strongCompose, fstBits_append, sndBits_append,
        Set.mem_compl_iff, not_le] at hx₂ ⊢
      have htri :
          ‖avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix f‖ ≤
            ‖avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix g‖ +
              ‖expectUniformMatrix g - expectUniformMatrix f‖ := by
        have : avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix f =
            (avgMatrix (fun i => g (sampIn x₂ i)) - expectUniformMatrix g) +
              (expectUniformMatrix g - expectUniformMatrix f) := by abel
        rw [this]
        exact norm_add_le _ _
      rw [← hexp_g] at hx₁_good
      linarith
  have hδ₂ : 0 ≤ δ₂ := by
    have h0 := hin (fun _ => 0) (fun _ => by simp)
    have hle := uniformProb_le_one
      {x : BitString n₂ |
        ‖avgMatrix (fun _ : Fin t₂ => (0 : Matrix (Fin d) (Fin d) ℂ)) -
          expectUniformMatrix (fun _ : BitString d₁ => (0 : Matrix (Fin d) (Fin d) ℂ))‖ ≤ ε₂}
    linarith
  calc (∑ x₁ : BitString n₁, uniformProb {x₂ | Fin.append x₁ x₂ ∈ E}) / (2 : ℝ) ^ n₁
      ≤ (∑ x₁ : BitString n₁, (if x₁ ∈ badOut then (1 : ℝ) else δ₂)) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; exact hinner x₁
    _ ≤ (∑ x₁ : BitString n₁, ((if x₁ ∈ badOut then (1 : ℝ) else 0) + δ₂)) / (2 : ℝ) ^ n₁ := by
        gcongr with x₁; split_ifs <;> linarith
    _ = uniformProb badOut + δ₂ := by
        classical
        rw [Finset.sum_add_distrib, add_div, uniformProb_eq_card_div]
        have h1 :
            (∑ x₁ : BitString n₁, if x₁ ∈ badOut then (1 : ℝ) else 0) =
              (#(univ.filter fun x₁ : BitString n₁ => x₁ ∈ badOut) : ℝ) := by
          simp [Finset.sum_boole]
        have h2 : (∑ _x₁ : BitString n₁, δ₂) / (2 : ℝ) ^ n₁ = δ₂ := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast
          have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ ≤ δ₁ + δ₂ := by linarith

/-- Seed-sampling composition of an outer `d`-dimensional `(δ₁, ε₁)` matrix sampler with an inner
`(δ₂, ε₂)` averaging sampler outputting seeds for the outer sampler yields a `d`-dimensional
`(δ₂, 2 * δ₁ + 2 * ε₂ + ε₁)` matrix sampler with `t₂ * t₁` samples. -/
theorem seed_matrix_composition {n₁ n₂ m t₁ t₂ d : ℕ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    {sampOut : BitString n₁ → Fin t₁ → BitString m}
    {sampIn : BitString n₂ → Fin t₂ → BitString n₁} {δ₁ ε₁ δ₂ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁)
    (hout : IsMatrixSampler d sampOut δ₁ ε₁)
    (hin : IsAveragingSampler sampIn δ₂ ε₂) :
    IsMatrixSampler d (seedCompose sampOut sampIn) δ₂ (2 * δ₁ + 2 * ε₂ + ε₁) := by
  classical
  intro f hf
  let hfInd : BitString n₁ → ℝ := fun x₁ =>
    if ε₁ < ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖ then 1 else 0
  have hInd_range : ∀ x₁, 0 ≤ hfInd x₁ ∧ hfInd x₁ ≤ 1 := fun x₁ => by
    dsimp only [hfInd]; split_ifs <;> norm_num
  have hInd_exp : expectUniform hfInd ≤ δ₁ := by
    have h1 := one_sub_le_uniformProb_iff.mp (hout f hf)
    have h2 :
        expectUniform hfInd =
          uniformProb {x₁ | ‖avgMatrix (fun j => f (sampOut x₁ j)) -
            expectUniformMatrix f‖ ≤ ε₁}ᶜ := by
      rw [expectUniform, uniformProb_eq_card_div]
      congr 1
      simp only [hfInd, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.sum_boole]
    rw [h2]
    exact h1
  have hpoint (x₁ : BitString n₁) :
      ‖avgMatrix (fun j => f (sampOut x₁ j)) - expectUniformMatrix f‖ ≤
        2 * hfInd x₁ + ε₁ := by
    dsimp only [hfInd]
    split_ifs with hbad
    · have h1 := norm_avgMatrix_le_one ht₁ (fun j => hf (sampOut x₁ j))
      have h2 := norm_expectUniformMatrix_le_one hf
      have h3 := norm_sub_le (avgMatrix (fun j => f (sampOut x₁ j))) (expectUniformMatrix f)
      linarith
    · push Not at hbad
      linarith
  have hin_h := hin hfInd hInd_range
  refine hin_h.trans (uniformProb_mono fun x₂ hx₂ => ?_)
  simp only [Set.mem_ofPred_eq] at hx₂ ⊢
  have havg_h : avgReal (fun i => hfInd (sampIn x₂ i)) ≤ δ₁ + ε₂ := by
    have hle := (abs_le.mp hx₂).2
    linarith
  have ht₁pos : (0 : ℝ) < t₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₁)
  have ht₂pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₂)
  have hrew :
      avgMatrix (fun idx : Fin (t₂ * t₁) => f (seedCompose sampOut sampIn x₂ idx)) -
          expectUniformMatrix f =
        ((t₂ : ℝ)⁻¹) • ∑ i : Fin t₂,
          (avgMatrix (fun j => f (sampOut (sampIn x₂ i) j)) - expectUniformMatrix f) := by
    unfold avgMatrix seedCompose
    have hsum :
        ∑ idx : Fin (t₂ * t₁), f (sampOut (sampIn x₂ (finProdFinEquiv.symm idx).1)
            (finProdFinEquiv.symm idx).2) =
          ∑ i : Fin t₂, ∑ j : Fin t₁, f (sampOut (sampIn x₂ i) j) := by
      rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin t₂ × Fin t₁ => f (sampOut (sampIn x₂ p.1) p.2))
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Finset.smul_sum, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ht₂pos.ne', one_smul]
    congr 1
    push_cast
    rw [mul_inv]
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₂pos.le)]
  calc (t₂ : ℝ)⁻¹ * ‖∑ i : Fin t₂,
          (avgMatrix (fun j => f (sampOut (sampIn x₂ i) j)) - expectUniformMatrix f)‖
      ≤ (t₂ : ℝ)⁻¹ * ∑ i : Fin t₂,
          ‖avgMatrix (fun j => f (sampOut (sampIn x₂ i) j)) - expectUniformMatrix f‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht₂pos.le)
    _ ≤ (t₂ : ℝ)⁻¹ * ∑ i : Fin t₂, (2 * hfInd (sampIn x₂ i) + ε₁) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpoint _)
          (inv_nonneg.mpr ht₂pos.le)
    _ = 2 * avgReal (fun i => hfInd (sampIn x₂ i)) + ε₁ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, avgReal]
        field_simp [ht₂pos.ne']
    _ ≤ 2 * (δ₁ + ε₂) + ε₁ := by linarith
    _ = 2 * δ₁ + 2 * ε₂ + ε₁ := by ring

/-! ### Spectral Norm Bounds, Hermitian Dilation, and Reductions -/

/-- Every entry of a complex matrix has modulus bounded by its spectral norm. -/
theorem norm_entry_le_l2_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖A i j‖ ≤ ‖A‖ := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have he_j : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  have hmul : ‖L (EuclideanSpace.single j (1 : ℂ))‖ ≤ ‖A‖ := by
    have h := ContinuousLinearMap.le_opNorm L (EuclideanSpace.single j (1 : ℂ))
    rwa [he_j, mul_one, ← Matrix.l2_opNorm_def] at h
  have hcoord : ‖A i j‖ ≤ ‖L (EuclideanSpace.single j (1 : ℂ))‖ := by
    have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j (1 : ℂ))) i
    have hval : (L (EuclideanSpace.single j (1 : ℂ))).ofLp i = A i j := by
      change (A *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i = A i j
      simp [Matrix.mulVec, dotProduct]
    rwa [hval] at h1
  exact hcoord.trans hmul

/-- Entrywise bounds on the spectral norm of a complex `d × d` matrix:
`max_{i, j} ‖A i j‖ ≤ ‖A‖ ≤ d * r` whenever every entry satisfies `‖A i j‖ ≤ r`. -/
theorem norm_bound_complex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {r : ℝ}
    (hr_ge : ∀ i j, ‖A i j‖ ≤ r) (hr_nonneg : 0 ≤ r) :
    (∀ i j, ‖A i j‖ ≤ ‖A‖) ∧ ‖A‖ ≤ (d : ℝ) * r := by
  refine ⟨fun i j => norm_entry_le_l2_opNorm A i j, ?_⟩
  rw [Matrix.l2_opNorm_def]
  let L := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A
  refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg (Nat.cast_nonneg d) hr_nonneg)
    fun v => ?_
  have hv_sq : ∑ j : Fin d, ‖v.ofLp j‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hcoord (i : Fin d) :
      ‖(L v).ofLp i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖(L v).ofLp i‖ ≤ r * ∑ j : Fin d, ‖v.ofLp j‖ := by
      calc ‖(L v).ofLp i‖ = ‖∑ j : Fin d, A i j * v.ofLp j‖ := rfl
        _ ≤ ∑ j : Fin d, ‖A i j * v.ofLp j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, r * ‖v.ofLp j‖ := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hr_ge i j) (norm_nonneg _)
        _ = r * ∑ j : Fin d, ‖v.ofLp j‖ := by rw [← Finset.mul_sum]
    have hcs : (∑ j : Fin d, ‖v.ofLp j‖) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, ‖v.ofLp j‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
        (fun _ => (1 : ℝ)) (fun j => ‖v.ofLp j‖)
      simpa using h
    calc ‖(L v).ofLp i‖ ^ 2
        ≤ (r * ∑ j : Fin d, ‖v.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = r ^ 2 * (∑ j : Fin d, ‖v.ofLp j‖) ^ 2 := by ring
      _ ≤ r ^ 2 * ((d : ℝ) * ∑ j : Fin d, ‖v.ofLp j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg r)
      _ = (d : ℝ) * r ^ 2 * ‖v‖ ^ 2 := by rw [hv_sq]; ring
  have hsum_sq : ‖L v‖ ^ 2 ≤ ((d : ℝ) * r * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ i : Fin d, ‖(L v).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, ((d : ℝ) * r ^ 2 * ‖v‖ ^ 2) := Finset.sum_le_sum fun i _ => hcoord i
      _ = ((d : ℝ) * r * ‖v‖) ^ 2 := by simp; ring
  have hnonneg : 0 ≤ (d : ℝ) * r * ‖v‖ := by positivity
  nlinarith [norm_nonneg (L v)]

/-- Any `(δ, ε)` averaging sampler is a `d`-dimensional `(2 * d ^ 2 * δ, 2 * √2 * d * ε)`
matrix sampler by entrywise union bound over real and imaginary parts. -/
theorem sampler_implies_matrix_sampler {n m t : ℕ} (ht : t ≠ 0) (d : ℕ)
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : IsAveragingSampler samp δ ε) :
    IsMatrixSampler d samp (2 * (d : ℝ) ^ 2 * δ) (2 * Real.sqrt 2 * (d : ℝ) * ε) := by
  classical
  intro f hf
  rw [one_sub_le_uniformProb_iff]
  let reF : Fin d → Fin d → BitString m → ℝ := fun i j z => ((f z i j).re + 1) / 2
  let imF : Fin d → Fin d → BitString m → ℝ := fun i j z => ((f z i j).im + 1) / 2
  have hentry (i j : Fin d) (z : BitString m) : ‖f z i j‖ ≤ 1 :=
    (norm_entry_le_l2_opNorm (f z) i j).trans (hf z)
  have hre_range (i j : Fin d) (z : BitString m) : 0 ≤ reF i j z ∧ reF i j z ≤ 1 := by
    have h1 := (Complex.abs_re_le_norm (f z i j)).trans (hentry i j z)
    rw [abs_le] at h1
    dsimp only [reF]
    constructor <;> linarith
  have him_range (i j : Fin d) (z : BitString m) : 0 ≤ imF i j z ∧ imF i j z ≤ 1 := by
    have h1 := (Complex.abs_im_le_norm (f z i j)).trans (hentry i j z)
    rw [abs_le] at h1
    dsimp only [imF]
    constructor <;> linarith
  let badRe : Fin d × Fin d → Set (BitString n) := fun p =>
    {x | ε < |avgReal (fun k => reF p.1 p.2 (samp x k)) - expectUniform (reF p.1 p.2)|}
  let badIm : Fin d × Fin d → Set (BitString n) := fun p =>
    {x | ε < |avgReal (fun k => imF p.1 p.2 (samp x k)) - expectUniform (imF p.1 p.2)|}
  have hbadRe (p : Fin d × Fin d) : uniformProb (badRe p) ≤ δ := by
    refine le_trans (uniformProb_mono fun x hx => ?_)
      (one_sub_le_uniformProb_iff.mp (h (reF p.1 p.2) (hre_range p.1 p.2)))
    simpa [badRe] using hx
  have hbadIm (p : Fin d × Fin d) : uniformProb (badIm p) ≤ δ := by
    refine le_trans (uniformProb_mono fun x hx => ?_)
      (one_sub_le_uniformProb_iff.mp (h (imF p.1 p.2) (him_range p.1 p.2)))
    simpa [badIm] using hx
  have hsub :
      {x : BitString n |
        ‖avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f‖ ≤
          2 * Real.sqrt 2 * (d : ℝ) * ε}ᶜ ⊆
        (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badRe p) ∪
          (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badIm p) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, mem_univ, exists_prop, true_and, not_or, not_exists,
      badRe, badIm, Set.mem_ofPred_eq, not_lt] at hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    have hentry_err (i j : Fin d) :
        ‖(avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j‖ ≤
          2 * Real.sqrt 2 * ε := by
      have hre_id :
          ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).re =
            2 * (avgReal (fun k => reF i j (samp x k)) - expectUniform (reF i j)) := by
        simp only [avgMatrix, expectUniformMatrix, avgReal, expectUniform, reF,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.sub_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum]
        have hsum1 :
            ∑ k : Fin t, ((f (samp x k) i j).re + 1) / 2 =
              ((∑ k : Fin t, (f (samp x k) i j).re) + (t : ℝ)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hsum2 :
            ∑ z : BitString m, ((f z i j).re + 1) / 2 =
              ((∑ z : BitString m, (f z i j).re) + (2 : ℝ) ^ m) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            BitString.card, nsmul_eq_mul, mul_one]; push_cast; rfl
        rw [hsum1, hsum2]
        have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [ht', h2m]; ring
      have him_id :
          ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).im =
            2 * (avgReal (fun k => imF i j (samp x k)) - expectUniform (imF i j)) := by
        simp only [avgMatrix, expectUniformMatrix, avgReal, expectUniform, imF,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.sub_im,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.im_sum]
        have hsum1 :
            ∑ k : Fin t, ((f (samp x k) i j).im + 1) / 2 =
              ((∑ k : Fin t, (f (samp x k) i j).im) + (t : ℝ)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hsum2 :
            ∑ z : BitString m, ((f z i j).im + 1) / 2 =
              ((∑ z : BitString m, (f z i j).im) + (2 : ℝ) ^ m) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            BitString.card, nsmul_eq_mul, mul_one]; push_cast; rfl
        rw [hsum1, hsum2]
        have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [ht', h2m]; ring
      have hre_bd : |((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).re| ≤
          2 * ε := by
        rw [hre_id, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hnot.1 (i, j)) zero_le_two
      have him_bd : |((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).im| ≤
          2 * ε := by
        rw [him_id, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hnot.2 (i, j)) zero_le_two
      have hsq :
          ‖(avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j‖ ^ 2 ≤
            (2 * Real.sqrt 2 * ε) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_sq : ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).re ^ 2 ≤
            (2 * ε) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hre_bd 2
        have him_sq : ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j).im ^ 2 ≤
            (2 * ε) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) him_bd 2
        have hsq2 : (2 * Real.sqrt 2 * ε) ^ 2 = 2 * (2 * ε) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
        rw [hsq2]; nlinarith
      have hbound_nn : 0 ≤ 2 * Real.sqrt 2 * ε := by positivity
      nlinarith [norm_nonneg ((avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f) i j),
        hbound_nn]
    have hspec := (norm_bound_complex (avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f)
      hentry_err (by positivity)).2
    linarith
  calc uniformProb {x | ‖avgMatrix (fun k => f (samp x k)) - expectUniformMatrix f‖ ≤
          2 * Real.sqrt 2 * (d : ℝ) * ε}ᶜ
      ≤ uniformProb ((⋃ p ∈ (univ : Finset (Fin d × Fin d)), badRe p) ∪
          (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badIm p)) := uniformProb_mono hsub
    _ ≤ uniformProb (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badRe p) +
          uniformProb (⋃ p ∈ (univ : Finset (Fin d × Fin d)), badIm p) :=
        uniformProb_union_le _ _
    _ ≤ (∑ p : Fin d × Fin d, uniformProb (badRe p)) +
          (∑ p : Fin d × Fin d, uniformProb (badIm p)) :=
        add_le_add (uniformProb_biUnion_le _ _) (uniformProb_biUnion_le _ _)
    _ ≤ (∑ _p : Fin d × Fin d, δ) + (∑ _p : Fin d × Fin d, δ) :=
        add_le_add (Finset.sum_le_sum fun p _ => hbadRe p) (Finset.sum_le_sum fun p _ => hbadIm p)
    _ = 2 * (d : ℝ) ^ 2 * δ := by
        simp [Fintype.card_prod, Fintype.card_fin]; ring

/-- The spectral norm of the `2 d × 2 d` Hermitian dilation `[[0, A], [Aᴴ, 0]]` equals `‖A‖`. -/
theorem norm_hermitianDilation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖hermitianDilation A‖ = ‖A‖ := by
  have hsq : ‖hermitianDilation A‖ ^ 2 = ‖A‖ ^ 2 := by
    have hcs := Matrix.l2_opNorm_conjTranspose_mul_self (hermitianDilation A)
    have hherm : (hermitianDilation A)ᴴ = hermitianDilation A :=
      hermitianDilation_isHermitian A
    rw [hherm, hermitianDilation_sq] at hcs
    have hA : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    have hA' : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
      have := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
      rw [this, sq]
    rw [← sq] at hcs
    rw [← hcs]
    let B : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A))
    let LB := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) B
    let L1 := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) (A * Aᴴ)
    let L2 := (Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) (Aᴴ * A)
    apply le_antisymm
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound LB (sq_nonneg ‖A‖) fun v => ?_
      let v₁ : EuclideanSpace ℂ (Fin d) :=
        WithLp.toLp 2 fun i => v.ofLp (finSumFinEquiv (Sum.inl i))
      let v₂ : EuclideanSpace ℂ (Fin d) :=
        WithLp.toLp 2 fun i => v.ofLp (finSumFinEquiv (Sum.inr i))
      have hv_split : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hBv_split : ‖LB v‖ ^ 2 = ‖L1 v₁‖ ^ 2 + ‖L2 v₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inl i)) k * v.ofLp k =
            ∑ j : Fin d, (A * Aᴴ) i j * v₁.ofLp j
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [B, v₁, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, add_zero]
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inr i)) k * v.ofLp k =
            ∑ j : Fin d, (Aᴴ * A) i j * v₂.ofLp j
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [B, v₂, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, zero_add]
      have h1 : ‖L1 v₁‖ ≤ ‖A‖ ^ 2 * ‖v₁‖ := by
        have h := ContinuousLinearMap.le_opNorm L1 v₁
        rwa [← Matrix.l2_opNorm_def, hA'] at h
      have h2 : ‖L2 v₂‖ ≤ ‖A‖ ^ 2 * ‖v₂‖ := by
        have h := ContinuousLinearMap.le_opNorm L2 v₂
        rwa [← Matrix.l2_opNorm_def, hA] at h
      have hsq_le : ‖LB v‖ ^ 2 ≤ (‖A‖ ^ 2 * ‖v‖) ^ 2 := by
        rw [hBv_split, mul_pow, hv_split, mul_add]
        have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rw [mul_pow] at h1' h2'
        linarith
      have hnonneg : 0 ≤ ‖A‖ ^ 2 * ‖v‖ := by positivity
      nlinarith [norm_nonneg (LB v), hnonneg]
    · rw [← hA, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound L2 (norm_nonneg _) fun v₂ => ?_
      let v : EuclideanSpace ℂ (Fin (d + d)) :=
        WithLp.toLp 2 fun k => match finSumFinEquiv.symm k with
          | Sum.inl _ => 0
          | Sum.inr i => v₂.ofLp i
      have hv_norm : ‖v‖ = ‖v₂‖ := by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [v, Equiv.symm_apply_apply, norm_zero, zero_pow two_ne_zero,
          Finset.sum_const_zero, zero_add]
      have hBv_norm : ‖LB v‖ = ‖L2 v₂‖ := by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        have hzero :
            ∑ i : Fin d, ‖(LB v).ofLp (finSumFinEquiv (Sum.inl i))‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hval : (LB v).ofLp (finSumFinEquiv (Sum.inl i)) = 0 := by
            change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inl i)) k * v.ofLp k = 0
            rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
            simp only [B, v, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
              mul_zero, Finset.sum_const_zero, add_zero]
          rw [hval]; simp
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        change ∑ k : Fin (d + d), B (finSumFinEquiv (Sum.inr i)) k * v.ofLp k =
          ∑ j : Fin d, (Aᴴ * A) i j * v₂.ofLp j
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [B, v, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add]
      rw [← hBv_norm, ← hv_norm]
      exact ContinuousLinearMap.le_opNorm LB v
  nlinarith [norm_nonneg (hermitianDilation A), norm_nonneg A]

/-- If `samp` satisfies the `2 d`-dimensional `(δ, ε)` matrix-sampler property on all Hermitian
functions with spectral norm at most `1`, then `samp` is a `d`-dimensional `(δ, ε)` matrix sampler
on all complex matrix-valued functions with spectral norm at most `1`. -/
theorem hermitian_implies_general {n m t d : ℕ}
    {samp : BitString n → Fin t → BitString m} {δ ε : ℝ}
    (h : ∀ g : BitString m → Matrix (Fin (d + d)) (Fin (d + d)) ℂ,
      (∀ x, (g x).IsHermitian ∧ ‖g x‖ ≤ 1) →
      1 - δ ≤ uniformProb {x | ‖avgMatrix (fun i => g (samp x i)) - expectUniformMatrix g‖ ≤ ε}) :
    IsMatrixSampler d samp δ ε := by
  intro f hf
  let g : BitString m → Matrix (Fin (d + d)) (Fin (d + d)) ℂ := fun z => hermitianDilation (f z)
  have hg : ∀ z, (g z).IsHermitian ∧ ‖g z‖ ≤ 1 := fun z =>
    ⟨hermitianDilation_isHermitian (f z), by rw [norm_hermitianDilation]; exact hf z⟩
  have hres := h g hg
  refine hres.trans_eq (congrArg uniformProb ?_)
  ext x
  simp only [Set.mem_ofPred_eq, g, ← hermitianDilation_avgMatrix,
    ← hermitianDilation_expectUniformMatrix, ← hermitianDilation_sub, norm_hermitianDilation]

/-! ### Strong Averaging Samplers Imply Strong Seeded Extractors -/

/-- Any strong `(δ, ε)` averaging sampler `samp : BitString n → Fin (2 ^ d) → BitString m`
(`δ > 0, ε > 0`) induces a strong `(n - log₂(1 / δ) + log₂(1 / ε), 2 ε)` seeded randomness
extractor `extractorOfSampler samp : BitString n → BitString d → BitString m`. -/
theorem sampler_implies_extractor {n m d : ℕ}
    {samp : BitString n → Fin (2 ^ d) → BitString m} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hsamp : IsStrongAveragingSampler samp δ ε) :
    IsStrongExtractor (extractorOfSampler samp)
      ((n : ℝ) - Real.logb 2 (1 / δ) + Real.logb 2 (1 / ε)) (2 * ε) := by
  classical
  intro source hmin
  set k : ℝ := (n : ℝ) - Real.logb 2 (1 / δ) + Real.logb 2 (1 / ε)
  have hsrc_le (x : BitString n) : (source x).toReal ≤ (ε / δ) / (2 : ℝ) ^ n := by
    have h1 := (le_minEntropy_iff source).mp hmin x
    refine h1.trans_eq ?_
    have hneg : -k = Real.logb 2 (1 / δ) - Real.logb 2 (1 / ε) - (n : ℝ) := by
      dsimp only [k]; ring
    rw [hneg, Real.rpow_sub zero_lt_two, Real.rpow_sub zero_lt_two,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    field_simp [hδ.ne', hε.ne']
  let p : PMF (BitString d × BitString m) :=
    source.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s =>
      (s, extractorOfSampler samp x s)
  let q : PMF (BitString d × BitString m) := PMF.uniformOfFintype (BitString d × BitString m)
  rw [dist_eq_sum_filter_lt p q]
  let T : Finset (BitString d × BitString m) :=
    univ.filter fun a => (q a).toReal < (p a).toReal
  let f : Fin (2 ^ d) → BitString m → ℝ :=
    fun i y => if ((BitString.equivFin d).symm i, y) ∈ T then 1 else 0
  have hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1 := fun i y => by
    dsimp only [f]; split_ifs <;> norm_num
  have hp_apply (s : BitString d) (y : BitString m) :
      (p (s, y)).toReal =
        ∑ x : BitString n, (source x).toReal *
          (((2 : ℝ) ^ d)⁻¹ * if extractorOfSampler samp x s = y then 1 else 0) := by
    dsimp only [p]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
    · simp only [Prod.mk.injEq, true_and, PMF.uniformOfFintype_apply]
      by_cases hxy : extractorOfSampler samp x s = y
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]
    · intro s' _ hs'
      have hne : (s, y) ≠ (s', extractorOfSampler samp x s') :=
        fun h => hs' (congrArg Prod.fst h).symm
      simp [hne]
    · intro hs; exact absurd (mem_univ s) hs
  have hsum_p :
      ∑ a ∈ T, (p a).toReal =
        ∑ x : BitString n, (source x).toReal * avgReal (fun i => f i (samp x i)) := by
    rw [Finset.sum_filter]
    have hrew :
        ∑ a : BitString d × BitString m,
            (if (q a).toReal < (p a).toReal then (p a).toReal else 0) =
          ∑ s : BitString d, ∑ y : BitString m, ∑ x : BitString n,
            (source x).toReal * (((2 : ℝ) ^ d)⁻¹ *
              (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hmem : (s, y) ∈ T
      · have hlt : (q (s, y)).toReal < (p (s, y)).toReal := (mem_filter.mp hmem).2
        split_ifs
        rw [hp_apply]; simp only [hmem, true_and]
      · have hlt : ¬ (q (s, y)).toReal < (p (s, y)).toReal := by simpa [T] using hmem
        simp [hlt, hmem]
    rw [hrew]
    trans ∑ x : BitString n, ∑ s : BitString d, ∑ y : BitString m,
        (source x).toReal * (((2 : ℝ) ^ d)⁻¹ *
          (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0))
    · trans ∑ s : BitString d, ∑ x : BitString n, ∑ y : BitString m,
          (source x).toReal * (((2 : ℝ) ^ d)⁻¹ *
            (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [← Finset.mul_sum]
      rw [avgReal, div_eq_inv_mul]
      push_cast
      congr 2
      have hinner (s : BitString d) :
          ∑ y : BitString m,
              (if (s, y) ∈ T ∧ extractorOfSampler samp x s = y then (1 : ℝ) else 0) =
            if (s, extractorOfSampler samp x s) ∈ T then 1 else 0 := by
        rw [Finset.sum_eq_single (extractorOfSampler samp x s)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hinner]
      rw [← Equiv.sum_comp (BitString.equivFin d).symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, extractorOfSampler]
  have hsum_q :
      ∑ a ∈ T, (q a).toReal = avgReal (fun i => expectUniform (f i)) := by
    have hq_val (a : BitString d × BitString m) :
        (q a).toReal = ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
      simp [q, PMF.uniformOfFintype_apply, Fintype.card_prod]; ring
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hrew :
        ∑ s : BitString d, ∑ y : BitString m,
            (if (q (s, y)).toReal < (p (s, y)).toReal then (q (s, y)).toReal else 0) =
          ∑ s : BitString d, ((2 : ℝ) ^ d)⁻¹ *
            ((∑ y : BitString m, if (s, y) ∈ T then (1 : ℝ) else 0) / (2 : ℝ) ^ m) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hmem : (s, y) ∈ T
      · have hlt : (q (s, y)).toReal < (p (s, y)).toReal := (mem_filter.mp hmem).2
        split_ifs
        simp [hq_val]
      · have hlt : ¬ (q (s, y)).toReal < (p (s, y)).toReal := by simpa [T] using hmem
        simp [hlt, hmem]
    rw [hrew, ← Finset.mul_sum, avgReal, div_eq_inv_mul]
    push_cast
    congr 1
    rw [← Equiv.sum_comp (BitString.equivFin d).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hdist_eq :
      ∑ a ∈ T, ((p a).toReal - (q a).toReal) =
        ∑ x : BitString n, (source x).toReal *
          avgReal (fun i => f i (samp x i) - expectUniform (f i)) := by
    rw [Finset.sum_sub_distrib, hsum_p, hsum_q]
    have hq_wt : avgReal (fun i => expectUniform (f i)) =
        ∑ x : BitString n, (source x).toReal * avgReal (fun i => expectUniform (f i)) := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [hq_wt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, avgReal_sub]
  rw [hdist_eq]
  let bad : Finset (BitString n) :=
    univ.filter fun x => ε < |avgReal (fun i => f i (samp x i) - expectUniform (f i))|
  have hbad_card : (#bad : ℝ) ≤ δ * (2 : ℝ) ^ n := by
    have h1 := one_sub_le_uniformProb_iff.mp (hsamp f hf)
    have h2 :
        uniformProb {x : BitString n |
            |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε}ᶜ =
          (#bad : ℝ) / (2 : ℝ) ^ n := by
      rw [uniformProb_eq_card_div]
      congr 3
      ext x; simp [bad]
    rw [h2, div_le_iff₀ (by positivity)] at h1
    exact h1
  rw [← Finset.sum_filter_add_sum_filter_not univ
    (fun x : BitString n => ε < |avgReal (fun i => f i (samp x i) - expectUniform (f i))|)]
  have hbad_sum :
      ∑ x ∈ bad, (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤
        ε := by
    have h1 : ∀ x ∈ bad,
        (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤
          (ε / δ) / (2 : ℝ) ^ n := fun x _ => by
      have havg_le : avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤ 1 := by
        unfold avgReal
        rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ))]
        calc ∑ i : Fin (2 ^ d), (f i (samp x i) - expectUniform (f i))
            ≤ ∑ _i : Fin (2 ^ d), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have hfi := hf i (samp x i)
              have hexp : 0 ≤ expectUniform (f i) :=
                div_nonneg (Finset.sum_nonneg fun z _ => (hf i z).1) (by positivity)
              linarith
          _ = ((2 ^ d : ℕ) : ℝ) := by simp
      calc (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i))
          ≤ (source x).toReal * 1 := mul_le_mul_of_nonneg_left havg_le ENNReal.toReal_nonneg
        _ = (source x).toReal := mul_one _
        _ ≤ (ε / δ) / (2 : ℝ) ^ n := hsrc_le x
    calc ∑ x ∈ bad, (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i))
        ≤ ∑ _x ∈ bad, ((ε / δ) / (2 : ℝ) ^ n) := Finset.sum_le_sum h1
      _ = (#bad : ℝ) * ((ε / δ) / (2 : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ * (2 : ℝ) ^ n) * ((ε / δ) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = ε := by field_simp [hδ.ne', show (2 : ℝ) ^ n ≠ 0 by positivity]
  have hgood_sum :
      ∑ x ∈ univ.filter (fun x : BitString n =>
          ¬ ε < |avgReal (fun i => f i (samp x i) - expectUniform (f i))|),
          (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i)) ≤
        ε := by
    calc ∑ x ∈ univ.filter (fun x : BitString n =>
            ¬ ε < |avgReal (fun i => f i (samp x i) - expectUniform (f i))|),
            (source x).toReal * avgReal (fun i => f i (samp x i) - expectUniform (f i))
        ≤ ∑ x ∈ univ.filter (fun x : BitString n =>
            ¬ ε < |avgReal (fun i => f i (samp x i) - expectUniform (f i))|),
            (source x).toReal * ε := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hle : |avgReal (fun i => f i (samp x i) - expectUniform (f i))| ≤ ε :=
            not_lt.mp (mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left ((abs_le.mp hle).2) ENNReal.toReal_nonneg
      _ ≤ ∑ x : BitString n, (source x).toReal * ε :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg hε.le
      _ = ε := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  linarith

end CslibFrontier.Probability.Sampler
