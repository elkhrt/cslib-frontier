/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Separating Polytopes and Linear Separation Complexity

This module defines partial Boolean functions, separating and monotone separating polytopes,
Hamming and monotone witness slack matrices, and the linear and monotone linear separation
complexity measures (`sep₁`, `sep`, `msep₁`, `msep`) expressed via nonnegative matrix rank
`Matrix.nonnegRank`, together with algebraic nonnegative-rank bounds and embedding monotonicity
lemmas.
-/

public section

namespace CslibFrontier.Computability.Circuit.Monotone

open Matrix

section NonnegRankHelpers

variable {m n : Type*}

/-- Rank-1 nonnegative matrices have nonnegative rank at most `1`. -/
theorem nonnegRank_of_rank_one (u : m → ℝ) (v : n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    (Matrix.of fun i j => u i * v j).nonnegRank ≤ 1 := by
  change (Matrix.of fun i j => u i * v j).nonnegRank ≤ ((1 : ℕ) : ℕ∞)
  rw [Matrix.nonnegRank_le_iff]
  refine ⟨Matrix.of fun i (_ : Fin 1) => u i, Matrix.of fun (_ : Fin 1) j => v j,
    fun i _ => hu i, fun _ j => hv j, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

/-- Nonnegative scalar multiples do not increase nonnegative rank. -/
theorem nonnegRank_smul_le {c : ℝ} (hc : 0 ≤ c) (M : Matrix m n ℝ) :
    (c • M).nonnegRank ≤ M.nonnegRank := by
  rw [Matrix.le_nonnegRank_iff]
  intro r ⟨T, U, hT, hU, hTU⟩
  rw [Matrix.nonnegRank_le_iff]
  refine ⟨c • T, U, fun i k => mul_nonneg hc (hT i k), hU, ?_⟩
  rw [Matrix.smul_mul, hTU]

/-- Subadditivity of nonnegative rank. -/
theorem nonnegRank_add_le (A B : Matrix m n ℝ) :
    (A + B).nonnegRank ≤ A.nonnegRank + B.nonnegRank := by
  cases hA : A.nonnegRank with
  | top => simp
  | coe rA =>
    cases hB : B.nonnegRank with
    | top => simp
    | coe rB =>
      obtain ⟨T₁, U₁, hT₁, hU₁, hTU₁⟩ := Matrix.nonnegRank_le_iff.mp hA.le
      obtain ⟨T₂, U₂, hT₂, hU₂, hTU₂⟩ := Matrix.nonnegRank_le_iff.mp hB.le
      have hfac : (A + B).HasNonnegFactorization (Fin rA ⊕ Fin rB) := by
        refine ⟨Matrix.of fun i k => Sum.elim (T₁ i) (T₂ i) k,
          Matrix.of fun k j => Sum.elim (fun a => U₁ a j) (fun b => U₂ b j) k,
          fun i k => by cases k with | inl a => exact hT₁ i a | inr b => exact hT₂ i b,
          fun k j => by cases k with | inl a => exact hU₁ a j | inr b => exact hU₂ b j, ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr]
        rw [← Matrix.mul_apply, ← Matrix.mul_apply, hTU₁, hTU₂]
      calc (A + B).nonnegRank
          ≤ Fintype.card (Fin rA ⊕ Fin rB) := hfac.nonnegRank_le
        _ = (rA : ℕ∞) + (rB : ℕ∞) := by simp [Fintype.card_sum]

/-- Subadditivity of nonnegative rank over finite sums. -/
theorem nonnegRank_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix m n ℝ) :
    (∑ k ∈ s, M k).nonnegRank ≤ ∑ k ∈ s, (M k).nonnegRank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nonnegRank_add_le _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity of nonnegative rank under Hadamard (entrywise) product. -/
theorem nonnegRank_hadamard_le (A B : Matrix m n ℝ) :
    (Matrix.of fun i j => A i j * B i j).nonnegRank ≤ A.nonnegRank * B.nonnegRank := by
  cases hA : A.nonnegRank with
  | top =>
    cases hB : B.nonnegRank with
    | top => simp
    | coe rB =>
      by_cases hr : rB = 0
      · subst hr
        have hB0 : B = 0 := Matrix.nonnegRank_eq_zero_iff.mp hB
        have h0 : (Matrix.of fun i j => A i j * B i j) = 0 := by ext i j; simp [hB0]
        rw [h0, Matrix.nonnegRank_zero]
        exact bot_le
      · have hr' : (rB : ℕ∞) ≠ 0 := by exact_mod_cast hr
        rw [ENat.top_mul hr']
        exact le_top
  | coe rA =>
    cases hB : B.nonnegRank with
    | top =>
      by_cases hr : rA = 0
      · subst hr
        have hA0 : A = 0 := Matrix.nonnegRank_eq_zero_iff.mp hA
        have h0 : (Matrix.of fun i j => A i j * B i j) = 0 := by ext i j; simp [hA0]
        rw [h0, Matrix.nonnegRank_zero]
        exact bot_le
      · have hr' : (rA : ℕ∞) ≠ 0 := by exact_mod_cast hr
        rw [ENat.mul_top hr']
        exact le_top
    | coe rB =>
      obtain ⟨T₁, U₁, hT₁, hU₁, hTU₁⟩ := Matrix.nonnegRank_le_iff.mp hA.le
      obtain ⟨T₂, U₂, hT₂, hU₂, hTU₂⟩ := Matrix.nonnegRank_le_iff.mp hB.le
      have hfac : (Matrix.of fun i j => A i j * B i j).HasNonnegFactorization
          (Fin rA × Fin rB) := by
        refine ⟨Matrix.of fun i k => T₁ i k.1 * T₂ i k.2,
          Matrix.of fun k j => U₁ k.1 j * U₂ k.2 j,
          fun i k => mul_nonneg (hT₁ i k.1) (hT₂ i k.2),
          fun k j => mul_nonneg (hU₁ k.1 j) (hU₂ k.2 j), ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [← hTU₁, ← hTU₂, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      calc (Matrix.of fun i j => A i j * B i j).nonnegRank
          ≤ Fintype.card (Fin rA × Fin rB) := hfac.nonnegRank_le
        _ = (rA : ℕ∞) * (rB : ℕ∞) := by simp [Fintype.card_prod]

end NonnegRankHelpers

/-- A partial Boolean function `f : {0, 1}^ι → {0, 1, *}` represented via `Option Bool`. -/
abbrev PartialBoolFun (ι : Type*) : Type _ := (ι → Bool) → Option Bool

namespace PartialBoolFun

variable {ι : Type*}

/-- The set `f⁻¹(1)` of `1`-inputs of a partial Boolean function. -/
abbrev ones (f : PartialBoolFun ι) : Type _ := {x : ι → Bool // f x = some true}

/-- The set `f⁻¹(0)` of `0`-inputs of a partial Boolean function. -/
abbrev zeros (f : PartialBoolFun ι) : Type _ := {y : ι → Bool // f y = some false}

/-- A total Boolean function `g` extends a partial Boolean function `f`. -/
def Extends (g : (ι → Bool) → Bool) (f : PartialBoolFun ι) : Prop :=
  ∀ x b, f x = some b → g x = b

/-- A partial Boolean function is monotone if it admits a total monotone Boolean extension. -/
def IsMonotone (f : PartialBoolFun ι) : Prop :=
  ∃ g : (ι → Bool) → Bool, Monotone g ∧ Extends g f

/-- Convert a total Boolean function to a partial Boolean function. -/
@[expose] def ofTotal (f : (ι → Bool) → Bool) : PartialBoolFun ι :=
  fun x => some (f x)

/-- Embed `{0, 1}^ι` into `ℝ^ι`. -/
@[expose] def toRealVec (x : ι → Bool) : ι → ℝ :=
  fun i => if x i then 1 else 0

/-- The upward monotone closure `{y ∈ ℝ^ι | ∃ x ∈ P, x ≤ y}` of a set `P ⊆ ℝ^ι`. -/
def monotoneClosure (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∃ x ∈ P, ∀ i, x i ≤ y i}

/-- `P ⊆ ℝ^ι` is a separating polytope for `f` if `conv(f⁻¹(1)) ⊆ P` and `P ∩ f⁻¹(0) = ∅`. -/
def IsSeparatingPolytope (f : PartialBoolFun ι) (P : Set (ι → ℝ)) : Prop :=
  convexHull ℝ (toRealVec '' {x | f x = some true}) ⊆ P ∧
    Disjoint P (toRealVec '' {y | f y = some false})

/-- `P ⊆ ℝ^ι` is a monotone separating polytope for `f` if its monotone closure separates `f`. -/
def IsMonotoneSeparatingPolytope (f : PartialBoolFun ι) (P : Set (ι → ℝ)) : Prop :=
  IsSeparatingPolytope f (monotoneClosure P)

end PartialBoolFun

/-- The all-ones matrix over `ℝ`. -/
@[expose] def allOnesMatrix (m n : Type*) : Matrix m n ℝ :=
  Matrix.of fun _ _ => 1

/-- The Hamming distance matrix between `1`-inputs and `0`-inputs of `f`. -/
@[expose] def hammingMatrix {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) :
    Matrix f.ones f.zeros ℝ :=
  Matrix.of fun x y => ∑ i : ι, if x.1 i ≠ y.1 i then 1 else 0

/-- The monotone witness matrix counting coordinates `i` with `x i = true` and `y i = false`. -/
@[expose] def monoSlackMatrix {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) :
    Matrix f.ones f.zeros ℝ :=
  Matrix.of fun x y => ∑ i : ι, if x.1 i = true ∧ y.1 i = false then 1 else 0

/-- Unit-margin linear separation complexity `rank⁺(S_f - 𝟙)`. -/
noncomputable def sep₁ {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) : ℕ∞ :=
  (hammingMatrix f - allOnesMatrix f.ones f.zeros).nonnegRank

/-- Linear separation complexity `min_{ε > 0} rank⁺(S_f - ε · 𝟙)`. -/
noncomputable def sep {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) : ℕ∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), (hammingMatrix f - ε • allOnesMatrix f.ones f.zeros).nonnegRank

/-- Unit-margin monotone linear separation complexity `rank⁺(S_f⁺ - 𝟙)`. -/
noncomputable def msep₁ {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) : ℕ∞ :=
  (monoSlackMatrix f - allOnesMatrix f.ones f.zeros).nonnegRank

/-- Monotone linear separation complexity `min_{ε > 0} rank⁺(S_f⁺ - ε · 𝟙)`. -/
noncomputable def msep {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) : ℕ∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), (monoSlackMatrix f - ε • allOnesMatrix f.ones f.zeros).nonnegRank

theorem sep_le_sep₁ {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) :
    sep f ≤ sep₁ f := by
  unfold sep sep₁
  refine iInf₂_le (1 : ℝ) zero_lt_one |>.trans_eq ?_
  simp

theorem msep_le_msep₁ {ι : Type*} [Fintype ι] (f : PartialBoolFun ι) :
    msep f ≤ msep₁ f := by
  unfold msep msep₁
  refine iInf₂_le (1 : ℝ) zero_lt_one |>.trans_eq ?_
  simp

/-- Any matrix realized as a pullback of `S_f⁺ - 𝟙` along maps `μ : α → f⁻¹(1)` and
`ρ : β → f⁻¹(0)` has nonnegative rank at most `msep₁ f`. -/
theorem nonnegRank_le_msep₁_of_embed {ι α β : Type*} [Fintype ι] (f : PartialBoolFun ι)
    (μ : α → f.ones) (ρ : β → f.zeros) (A : Matrix α β ℝ)
    (hA : ∀ a b, A a b = (monoSlackMatrix f - allOnesMatrix f.ones f.zeros) (μ a) (ρ b)) :
    A.nonnegRank ≤ msep₁ f := by
  unfold msep₁
  rw [Matrix.le_nonnegRank_iff]
  intro r ⟨T, U, hT, hU, hTU⟩
  rw [Matrix.nonnegRank_le_iff]
  let T' : Matrix α (Fin r) ℝ := Matrix.of fun a k => T (μ a) k
  let U' : Matrix (Fin r) β ℝ := Matrix.of fun k b => U k (ρ b)
  refine ⟨T', U', fun a k => hT (μ a) k, fun k b => hU k (ρ b), ?_⟩
  ext a b
  have h1 := congrFun (congrFun hTU (μ a)) (ρ b)
  rw [Matrix.mul_apply] at h1 ⊢
  simpa [T', U', hA a b] using h1

/-- Embedding monotonicity of `msep₁`: if `f⁻¹(1)` and `f⁻¹(0)` embed into `g⁻¹(1)` and `g⁻¹(0)`
preserving the monotone slack matrix entrywise, then `msep₁ f ≤ msep₁ g`. -/
theorem msep₁_le_msep₁_of_embed {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : PartialBoolFun ι₁) (g : PartialBoolFun ι₂)
    (μ : f.ones → g.ones) (ρ : f.zeros → g.zeros)
    (h : ∀ x y, monoSlackMatrix f x y = monoSlackMatrix g (μ x) (ρ y)) :
    msep₁ f ≤ msep₁ g := by
  unfold msep₁
  exact nonnegRank_le_msep₁_of_embed g μ ρ (monoSlackMatrix f - allOnesMatrix f.ones f.zeros)
    fun x y => by simp [allOnesMatrix, h x y]

end CslibFrontier.Computability.Circuit.Monotone
