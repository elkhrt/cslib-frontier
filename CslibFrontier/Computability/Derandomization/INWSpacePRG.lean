/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Crypto.Primitives.PRG.Nisan
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
public import CslibFrontier.Foundations.Combinatorics.Expander.Family
public import CslibFrontier.Foundations.Combinatorics.Expander.Loops
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impagliazzo-Nisan-Wigderson recursive expander PRG for read-once branching programs

This module formalizes the recursive Impagliazzo-Nisan-Wigderson (INW) pseudorandom generator for
layered read-once width-`w` branching programs (`Cslib.BranchingPrograms.ReadOnceProgram`),
establishing inductive fooling-error bounds and unconditional `O(log² n)` bit-string seed length.

## Mathematical overview

1. **Transition-matrix semantics of layered read-once branching programs**:
   A transition function `δ : ℕ → S → X → S` on a finite state space `S` of width `w = |S|`
   induces deterministic layer transition matrices `stepMatrix (δ t) a : Matrix S S ℝ` and
   ordered word-product matrices `wordMatrixAt δ t m w`. Under uniformly random inputs, the
   expected transition matrix `uniformMatrix δ t m` factors as the ordered matrix product of the
   averaged layer matrices `layerMatrix δ (t + i)` (`uniformMatrix_eq_prod`,
   `uniformMatrix_add`). Every such matrix is row-stochastic (`IsRowStochastic`), and the
   max-row-`ℓ₁` operator norm `rowL1Norm` is submultiplicative (`rowL1Norm_mul_le`), contracted by
   row-stochastic matrices, and controls acceptance-probability discrepancies up to a factor `1 / 2`
   (`abs_dens_eval_sub_le_half_rowL1Norm`).

2. **Spectral expander mixing and operator-norm contraction for regular graphs**:
   For a `D`-regular multigraph `G : Cslib.RotationMap V D` with spectral expansion `λ(G)`, the
   `t`-step walk operator contracts Euclidean distance to the constant average by `λ(G) ^ t`
   (`norm_walk_pow_sub_const_le`). For any two families of row-stochastic matrices
   `A, B : V → Matrix S S ℝ`, the expander-derandomized matrix product
   `expanderMatrixProd G A B = 𝔼 x, 𝔼 i, A x * B (G.neighbor x i)` approximates the independent
   product `(𝔼 x, A x) * (𝔼 y, B y)` in `rowL1Norm` within `λ(G) * √|S|`
   (`rowL1Norm_expanderMatrixProd_sub_mul_le`). Padding a regular expander with self-loops to a
   power-of-two degree and taking `r`-step walk powers produces a bit-labeled expander of spectral
   expansion at most `((1 + λ(G)) / 2) ^ r` (`spectralExpansion_bitPowerExpander_le`).

3. **Recursive INW pseudorandom generator and inductive error bounds**:
   Given a hierarchy of regular multigraphs `E k : Cslib.RotationMap (INWSeed X D k) (D k)` on
   recursive seeds `INWSeed X D 0 = X` and `INWSeed X D (k + 1) = INWSeed X D k × D k`, the INW
   output map `inwOutput E k : INWSeed X D k → Fin (2 ^ k) → X` splits each seed `(s, i)` into
   two recursive halves evaluated at `s` and `(E k).neighbor s i`. By induction on `k`, the
   resulting generator transition matrix differs from `uniformMatrix δ t (2 ^ k)` in `rowL1Norm`
   by at most `inwErrorSum (fun j => (E j).spectralExpansion) k * √|S|`
   (`rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le`), yielding fooling error
   `(2 ^ k - 1) * μ * √w / 2` against every width-`w` read-once branching program
   (`abs_dens_eval_inwOutput_sub_le`, `secure_inwGenerator`).

4. **Bit-string INW generator and `O(log² n)` seed length**:
   Instantiating the recursion with any constant-degree expander family
   `F : Cslib.RotationMap.ExpanderFamily D μ` (`0 ≤ μ < 1`) produces a bit-string generator
   `inwBitGeneratorOfLen` for every output length `n`, fooling all width-`w` read-once branching
   programs with error at most `ε` using `O(log n * (log n + log w + log (1 / ε)))` seed bits
   (`secure_inwBitGeneratorOfLen_of_pos`). Instantiating with `Cslib.RotationMap.expanderFamily`
   (and also with the explicit `Cslib.RotationMap.arithmeticExpanderFamily`) yields unconditional
   `O(log² n)` seed length for polynomial width and inverse-polynomial error
   (`exists_inwBitGenerator_logSq_seed`), which is strictly expanding for sufficiently large `n`
   (`exists_expanding_inwBitGenerator_logSq_seed`).

5. **Concrete witnesses**:
   The module concludes with concrete non-vacuity checks: the width-`2` parity read-once branching
   program (`parityROBP`), the zero-expansion complete-with-loops graph (`completeBoolGraph`)
   giving exact matrix-product equality, and the unit-expansion flip involution (`flipBoolGraph`).

## Main definitions

* `Cslib.Computability.Derandomization.INW.IsRowStochastic`: row-stochastic real matrices.
* `Cslib.Computability.Derandomization.INW.rowL1Norm`: the max-row-`ℓ₁` (`∞ → ∞`) matrix norm.
* `Cslib.Computability.Derandomization.INW.stepMatrix`,
  `Cslib.Computability.Derandomization.INW.wordMatrixAt`,
  `Cslib.Computability.Derandomization.INW.layerMatrix`,
  `Cslib.Computability.Derandomization.INW.uniformMatrix`,
  `Cslib.Computability.Derandomization.INW.genMatrix`: transition-matrix semantics of layered
  read-once branching programs.
* `Cslib.Computability.Derandomization.INW.expanderMatrixProd`: expander-derandomized matrix
  product along a regular multigraph.
* `Cslib.Computability.Derandomization.INW.bitPadExpander`,
  `Cslib.Computability.Derandomization.INW.bitPowerExpander`: self-loop padding and walk powering
  to bit-string edge labels.
* `Cslib.Computability.Derandomization.INW.INWSeed`,
  `Cslib.Computability.Derandomization.INW.inwOutput`,
  `Cslib.Computability.Derandomization.INW.inwGenerator`: the recursive INW generator.
* `Cslib.Computability.Derandomization.INW.inwBitGenerator`,
  `Cslib.Computability.Derandomization.INW.inwBitGeneratorOfLen`: bit-string INW generators for
  power-of-two and arbitrary output lengths.

## Main results

* `Cslib.Computability.Derandomization.INW.uniformMatrix_eq_prod`: the uniform transition matrix
  of a layered read-once program is the ordered product of its layer transition matrices.
* `Cslib.Computability.Derandomization.INW.norm_walk_pow_sub_const_le`: operator-norm contraction
  of regular-graph walks on centered functions.
* `Cslib.Computability.Derandomization.INW.rowL1Norm_expanderMatrixProd_sub_mul_le`: spectral
  mixing bound `λ(G) * √|S|` for expander-derandomized products of row-stochastic matrices.
* `Cslib.Computability.Derandomization.INW.rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le`:
  inductive matrix-norm error bound for the recursive INW generator.
* `Cslib.Computability.Derandomization.INW.abs_dens_eval_inwOutput_sub_le`,
  `Cslib.Computability.Derandomization.INW.secure_inwGenerator`: fooling read-once branching
  programs of arbitrary width.
* `Cslib.Computability.Derandomization.INW.exists_inwBitGenerator_logSq_seed`,
  `Cslib.Computability.Derandomization.INW.exists_expanding_inwBitGenerator_logSq_seed`:
  unconditional `O(log² n)` bit-string seed length for polynomial-width read-once branching
  programs.
-/

public section

namespace Cslib.Computability.Derandomization.INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-! ### : Row-stochastic matrices, row-`ℓ₁` norm, and ROBP transition matrices -/

section MatrixNorm

/-- Entrywise evaluation of the uniform average of a family of matrices. -/
theorem expect_matrix_apply {S Ω : Type*} [Fintype Ω] (A : Ω → Matrix S S ℝ) (u v : S) :
    (𝔼 ω, A ω) u v = 𝔼 ω, A ω u v := by
  simp only [Finset.expect, Matrix.smul_apply, Matrix.sum_apply]

variable {S : Type*} [Fintype S]

/-- A real square matrix is *row-stochastic* when every entry is nonnegative and every row sums
to `1`. -/
@[expose] def IsRowStochastic (M : Matrix S S ℝ) : Prop :=
  (∀ u v, 0 ≤ M u v) ∧ ∀ u, ∑ v, M u v = 1

/-- The identity matrix is row-stochastic. -/
theorem isRowStochastic_one [DecidableEq S] : IsRowStochastic (1 : Matrix S S ℝ) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · by_cases h : u = v <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

/-- The product of two row-stochastic matrices is row-stochastic. -/
theorem IsRowStochastic.mul {M N : Matrix S S ℝ} (hM : IsRowStochastic M)
    (hN : IsRowStochastic N) : IsRowStochastic (M * N) := by
  refine ⟨fun u v => sum_nonneg fun m _ => mul_nonneg (hM.1 u m) (hN.1 m v), fun u => ?_⟩
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  calc ∑ m, ∑ v, M u m * N m v
      = ∑ m, M u m * ∑ v, N m v := sum_congr rfl fun m _ => (mul_sum ..).symm
    _ = ∑ m, M u m * 1 := sum_congr rfl fun m _ => by rw [hN.2 m]
    _ = 1 := by simp only [mul_one, hM.2 u]

/-- The ordered product of a list of row-stochastic matrices is row-stochastic. -/
theorem isRowStochastic_listProd [DecidableEq S] {l : List (Matrix S S ℝ)}
    (hl : ∀ M ∈ l, IsRowStochastic M) : IsRowStochastic l.prod := by
  induction l with
  | nil => exact isRowStochastic_one
  | cons M l ih =>
    rw [List.prod_cons]
    exact (hl M List.mem_cons_self).mul (ih fun N hN => hl N (List.mem_cons_of_mem M hN))

/-- Left multiplication distributes over uniform averages of matrices. -/
theorem matrix_mul_expect {Ω : Type*} [Fintype Ω] (M : Matrix S S ℝ) (A : Ω → Matrix S S ℝ) :
    M * (𝔼 ω, A ω) = 𝔼 ω, M * A ω := by
  ext u v
  simp only [Matrix.mul_apply, expect_matrix_apply, mul_expect, expect_sum_comm]

/-- Right multiplication distributes over uniform averages of matrices. -/
theorem expect_matrix_mul {Ω : Type*} [Fintype Ω] (A : Ω → Matrix S S ℝ) (N : Matrix S S ℝ) :
    (𝔼 ω, A ω) * N = 𝔼 ω, A ω * N := by
  ext u v
  simp only [Matrix.mul_apply, expect_matrix_apply, expect_mul, expect_sum_comm]

/-- Applying an averaged matrix to a vector averages the matrix-vector products. -/
theorem expect_matrix_mulVec {Ω : Type*} [Fintype Ω] (A : Ω → Matrix S S ℝ) (v : S → ℝ) (u : S) :
    (𝔼 ω, A ω).mulVec v u = 𝔼 ω, (A ω).mulVec v u := by
  simp only [Matrix.mulVec, dotProduct, expect_matrix_apply, expect_mul, expect_sum_comm]

/-- A uniform average of row-stochastic matrices over a nonempty finite index type is
row-stochastic. -/
theorem isRowStochastic_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω] {A : Ω → Matrix S S ℝ}
    (hA : ∀ ω, IsRowStochastic (A ω)) : IsRowStochastic (𝔼 ω, A ω) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [expect_matrix_apply]
    exact expect_nonneg fun ω _ => (hA ω).1 u v
  · simp only [expect_matrix_apply, ← expect_sum_comm]
    calc 𝔼 ω, ∑ v, A ω u v = 𝔼 _ω : Ω, (1 : ℝ) := expect_congr rfl fun ω _ => (hA ω).2 u
      _ = 1 := Fintype.expect_const 1

/-- Every entry of a row-stochastic matrix is at most `1`. -/
theorem IsRowStochastic.le_one {M : Matrix S S ℝ} (hM : IsRowStochastic M) (u v : S) :
    M u v ≤ 1 := by
  rw [← hM.2 u]
  exact single_le_sum (f := fun w => M u w) (fun w _ => hM.1 u w) (mem_univ v)

/-- The **max-row-`ℓ₁` operator norm** (`∞ → ∞` norm) of a real square matrix:
`max_u ∑_v |M u v|` (and `0` on an empty state space). -/
noncomputable def rowL1Norm (M : Matrix S S ℝ) : ℝ :=
  if h : (univ : Finset S).Nonempty then
    univ.sup' h fun u => ∑ v, |M u v|
  else 0

/-- The row-`ℓ₁` norm is nonnegative. -/
theorem rowL1Norm_nonneg (M : Matrix S S ℝ) : 0 ≤ rowL1Norm M := by
  unfold rowL1Norm
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact le_trans (sum_nonneg fun _ _ => abs_nonneg _)
      (le_sup' (f := fun u => ∑ v, |M u v|) hu)
  · exact le_rfl

/-- Every row's `ℓ₁` sum is bounded by `rowL1Norm M`. -/
theorem sum_abs_le_rowL1Norm (M : Matrix S S ℝ) (u : S) : ∑ v, |M u v| ≤ rowL1Norm M := by
  unfold rowL1Norm
  have hu : (univ : Finset S).Nonempty := ⟨u, mem_univ u⟩
  rw [dite_eq_left hu]
  exact le_sup' (f := fun u => ∑ v, |M u v|) (mem_univ u)

/-- For `c ≥ 0`, `rowL1Norm M ≤ c` holds iff every row has `ℓ₁` sum at most `c`. -/
theorem rowL1Norm_le_iff {M : Matrix S S ℝ} {c : ℝ} (hc : 0 ≤ c) :
    rowL1Norm M ≤ c ↔ ∀ u, ∑ v, |M u v| ≤ c := by
  refine ⟨fun h u => (sum_abs_le_rowL1Norm M u).trans h, fun h => ?_⟩
  unfold rowL1Norm
  split_ifs with hne
  · exact sup'_le hne _ fun u _ => h u
  · exact hc

/-- The zero matrix has row-`ℓ₁` norm `0`. -/
@[simp] theorem rowL1Norm_zero : rowL1Norm (0 : Matrix S S ℝ) = 0 :=
  le_antisymm ((rowL1Norm_le_iff le_rfl).2 fun _ => by simp) (rowL1Norm_nonneg _)

/-- Negating a matrix preserves its row-`ℓ₁` norm. -/
@[simp] theorem rowL1Norm_neg (M : Matrix S S ℝ) : rowL1Norm (-M) = rowL1Norm M := by
  refine le_antisymm ?_ ?_
  · exact (rowL1Norm_le_iff (rowL1Norm_nonneg M)).2 fun u => by
      simpa only [Matrix.neg_apply, abs_neg] using sum_abs_le_rowL1Norm M u
  · exact (rowL1Norm_le_iff (rowL1Norm_nonneg (-M))).2 fun u => by
      simpa only [Matrix.neg_apply, abs_neg] using sum_abs_le_rowL1Norm (-M) u

/-- Triangle inequality for `rowL1Norm`. -/
theorem rowL1Norm_add_le (M N : Matrix S S ℝ) :
    rowL1Norm (M + N) ≤ rowL1Norm M + rowL1Norm N := by
  refine (rowL1Norm_le_iff (add_nonneg (rowL1Norm_nonneg M) (rowL1Norm_nonneg N))).2 fun u => ?_
  calc ∑ v, |(M + N) u v|
      ≤ ∑ v, (|M u v| + |N u v|) :=
        sum_le_sum fun v _ => abs_add_le (M u v) (N u v)
    _ = (∑ v, |M u v|) + ∑ v, |N u v| := sum_add_distrib
    _ ≤ rowL1Norm M + rowL1Norm N :=
        add_le_add (sum_abs_le_rowL1Norm M u) (sum_abs_le_rowL1Norm N u)

/-- **Submultiplicativity of `rowL1Norm`**: `rowL1Norm (M * N) ≤ rowL1Norm M * rowL1Norm N`. -/
theorem rowL1Norm_mul_le (M N : Matrix S S ℝ) :
    rowL1Norm (M * N) ≤ rowL1Norm M * rowL1Norm N := by
  refine (rowL1Norm_le_iff (mul_nonneg (rowL1Norm_nonneg M) (rowL1Norm_nonneg N))).2 fun u => ?_
  calc ∑ w, |(M * N) u w|
      ≤ ∑ w, ∑ v, |M u v * N v w| :=
        sum_le_sum fun w _ => abs_sum_le_sum_abs _ _
    _ = ∑ v, ∑ w, |M u v| * |N v w| := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => abs_mul _ _
    _ = ∑ v, |M u v| * ∑ w, |N v w| := sum_congr rfl fun v _ => (mul_sum ..).symm
    _ ≤ ∑ v, |M u v| * rowL1Norm N :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_abs_le_rowL1Norm N v) (abs_nonneg _)
    _ = (∑ v, |M u v|) * rowL1Norm N := (sum_mul ..).symm
    _ ≤ rowL1Norm M * rowL1Norm N :=
        mul_le_mul_of_nonneg_right (sum_abs_le_rowL1Norm M u) (rowL1Norm_nonneg N)

/-- Every row-stochastic matrix has `rowL1Norm ≤ 1`. -/
theorem IsRowStochastic.rowL1Norm_le_one {M : Matrix S S ℝ} (hM : IsRowStochastic M) :
    rowL1Norm M ≤ 1 := by
  refine (rowL1Norm_le_iff zero_le_one).2 fun u => le_of_eq ?_
  calc ∑ v, |M u v| = ∑ v, M u v := sum_congr rfl fun v _ => abs_of_nonneg (hM.1 u v)
    _ = 1 := hM.2 u

/-- Left multiplication by a row-stochastic matrix does not increase `rowL1Norm`. -/
theorem rowL1Norm_mul_le_of_isRowStochastic_left {M : Matrix S S ℝ} (hM : IsRowStochastic M)
    (N : Matrix S S ℝ) : rowL1Norm (M * N) ≤ rowL1Norm N :=
  (rowL1Norm_mul_le M N).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM.rowL1Norm_le_one (rowL1Norm_nonneg N)

/-- Right multiplication by a row-stochastic matrix does not increase `rowL1Norm`. -/
theorem rowL1Norm_mul_le_of_isRowStochastic_right (M : Matrix S S ℝ) {N : Matrix S S ℝ}
    (hN : IsRowStochastic N) : rowL1Norm (M * N) ≤ rowL1Norm M :=
  (rowL1Norm_mul_le M N).trans <| by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hN.rowL1Norm_le_one (rowL1Norm_nonneg M)

/-- Operator bound: `rowL1Norm M` bounds `|(M.mulVec v) u|` for every vector `v` with
`‖v‖_∞ ≤ 1`. -/
theorem abs_mulVec_le_rowL1Norm (M : Matrix S S ℝ) {v : S → ℝ} (hv : ∀ t, |v t| ≤ 1) (u : S) :
    |M.mulVec v u| ≤ rowL1Norm M := by
  calc |M.mulVec v u| = |∑ t, M u t * v t| := rfl
    _ ≤ ∑ t, |M u t * v t| := abs_sum_le_sum_abs _ _
    _ = ∑ t, |M u t| * |v t| := sum_congr rfl fun t _ => abs_mul _ _
    _ ≤ ∑ t, |M u t| * 1 :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hv t) (abs_nonneg _)
    _ = ∑ t, |M u t| := by simp only [mul_one]
    _ ≤ rowL1Norm M := sum_abs_le_rowL1Norm M u

/-- Duality characterization of `rowL1Norm`: if `|(M.mulVec v) u| ≤ c` for every `u` and every
vector `v` with entries in `[-1, 1]`, then `rowL1Norm M ≤ c`. -/
theorem rowL1Norm_le_of_forall_abs_mulVec_le {M : Matrix S S ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (u : S) (v : S → ℝ), (∀ t, |v t| ≤ 1) → |M.mulVec v u| ≤ c) :
    rowL1Norm M ≤ c := by
  refine (rowL1Norm_le_iff hc).2 fun u => ?_
  let v : S → ℝ := fun t => if 0 ≤ M u t then 1 else -1
  have hv : ∀ t, |v t| ≤ 1 := fun t => by
    dsimp only [v]
    split_ifs <;> norm_num
  have hsum : M.mulVec v u = ∑ t, |M u t| := by
    simp only [Matrix.mulVec, dotProduct, v]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [mul_one, abs_of_nonneg ht]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge ht)]
  have hnn : 0 ≤ M.mulVec v u := hsum ▸ sum_nonneg fun _ _ => abs_nonneg _
  rw [← hsum, ← abs_of_nonneg hnn]
  exact h u v hv

/-- Half the row-`ℓ₁` distance between two row-stochastic matrices bounds the difference of any
row's total mass on a Boolean acceptance set. -/
theorem abs_sum_accept_sub_le_half_rowL1Norm {M N : Matrix S S ℝ} (hM : IsRowStochastic M)
    (hN : IsRowStochastic N) (s₀ : S) (F : S → Bool) :
    |∑ v, M s₀ v * (if F v = true then 1 else 0) -
        ∑ v, N s₀ v * (if F v = true then 1 else 0)| ≤ rowL1Norm (M - N) / 2 := by
  let d : S → ℝ := fun v => M s₀ v - N s₀ v
  have hd0 : ∑ v, d v = 0 := by
    simp only [d, sum_sub_distrib, hM.2 s₀, hN.2 s₀, sub_self]
  have hsplit := sum_filter_add_sum_filter_not univ (fun v => F v = true) d
  have habs := sum_filter_add_sum_filter_not univ (fun v => F v = true) (fun v => |d v|)
  have h₁ := abs_sum_le_sum_abs d (univ.filter fun v => F v = true)
  have h₂ := abs_sum_le_sum_abs d (univ.filter fun v => ¬F v = true)
  have hneg : ∑ v ∈ univ.filter (fun v => ¬F v = true), d v =
      -∑ v ∈ univ.filter (fun v => F v = true), d v := by linarith
  rw [hneg, abs_neg] at h₂
  have hrow : ∑ v, |d v| ≤ rowL1Norm (M - N) := by
    simpa only [d, Matrix.sub_apply] using sum_abs_le_rowL1Norm (M - N) s₀
  have hrew : ∑ v, M s₀ v * (if F v = true then 1 else 0) -
        ∑ v, N s₀ v * (if F v = true then 1 else 0) =
      ∑ v ∈ univ.filter (fun v => F v = true), d v := by
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp [d]
  rw [hrew]
  linarith

end MatrixNorm

section ROBPMatrices

/-- The deterministic transition matrix of a single layer `step : S → X → S` on reading letter
`a : X`: entry `(u, v)` is `1` if `step u a = v` and `0` otherwise. -/
@[expose] def stepMatrix {S X : Type*} [DecidableEq S] (step : S → X → S) (a : X) :
    Matrix S S ℝ :=
  Matrix.of fun u v => if step u a = v then 1 else 0

@[simp] theorem stepMatrix_apply {S X : Type*} [DecidableEq S] (step : S → X → S) (a : X)
    (u v : S) : stepMatrix step a u v = if step u a = v then 1 else 0 :=
  rfl

variable {S X : Type*} [Fintype S] [DecidableEq S]

/-- Every deterministic layer transition matrix is row-stochastic. -/
theorem isRowStochastic_stepMatrix (step : S → X → S) (a : X) :
    IsRowStochastic (stepMatrix step a) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · simp only [stepMatrix_apply]
    split_ifs <;> norm_num
  · simp only [stepMatrix_apply, sum_ite_eq, mem_univ, ite_true]

/-- Multiplying on the left by `stepMatrix step a` shifts the row index by `step · a`. -/
theorem stepMatrix_mul_apply (step : S → X → S) (a : X) (M : Matrix S S ℝ) (u v : S) :
    (stepMatrix step a * M) u v = M (step u a) v := by
  simp only [Matrix.mul_apply, stepMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

/-- The transition matrix of a time-dependent branching program `δ` starting at time `t` on a word
`w : Fin m → X`: the ordered matrix product of the `m` single-step transition matrices. -/
@[expose] def wordMatrixAt (δ : ℕ → S → X → S) (t : ℕ) (m : ℕ) (w : Fin m → X) : Matrix S S ℝ :=
  (List.ofFn fun i : Fin m => stepMatrix (δ (t + i)) (w i)).prod

@[simp] theorem wordMatrixAt_zero (δ : ℕ → S → X → S) (t : ℕ) (w : Fin 0 → X) :
    wordMatrixAt δ t 0 w = 1 :=
  rfl

/-- Unfolding `wordMatrixAt` at its first letter. -/
theorem wordMatrixAt_succ (δ : ℕ → S → X → S) (t m : ℕ) (w : Fin (m + 1) → X) :
    wordMatrixAt δ t (m + 1) w =
      stepMatrix (δ t) (w 0) * wordMatrixAt δ (t + 1) m (Fin.tail w) := by
  unfold wordMatrixAt
  rw [List.ofFn_succ, List.prod_cons, Fin.val_zero, Nat.add_zero]
  congr 1
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun i => ?_))
  simp only [Fin.val_succ, Fin.tail, Nat.add_assoc, Nat.add_comm 1]

/-- Reindexing the length of a word preserves `wordMatrixAt`. -/
theorem wordMatrixAt_cast (δ : ℕ → S → X → S) (t : ℕ) {m m' : ℕ} (h : m = m')
    (w : Fin m' → X) :
    wordMatrixAt δ t m (fun j => w (j.cast h)) = wordMatrixAt δ t m' w := by
  subst h
  rfl

/-- Concatenating words multiplies their transition matrices in order. -/
theorem wordMatrixAt_append (δ : ℕ → S → X → S) (t a b : ℕ)
    (w₁ : Fin a → X) (w₂ : Fin b → X) :
    wordMatrixAt δ t (a + b) (Fin.append w₁ w₂) =
      wordMatrixAt δ t a w₁ * wordMatrixAt δ (t + a) b w₂ := by
  unfold wordMatrixAt
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 1
  refine List.ofFn_inj.2 (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Fin.val_castAdd]
  · simp only [Fin.append_right, Fin.val_natAdd, Nat.add_assoc]

/-- **Transition-matrix execution**: entry `(u, v)` of `wordMatrixAt δ t m w` is the indicator of
reaching state `v` from state `u` by folding `δ` over `w` from time `t`. -/
theorem wordMatrixAt_apply (δ : ℕ → S → X → S) (t m : ℕ) (w : Fin m → X) (u v : S) :
    wordMatrixAt δ t m w u v = if (List.ofFn w).foldlIdx δ u t = v then 1 else 0 := by
  induction m generalizing t u with
  | zero =>
    simp only [wordMatrixAt_zero, Matrix.one_apply, List.ofFn_zero, List.foldlIdx_nil]
  | succ m ih =>
    rw [wordMatrixAt_succ, stepMatrix_mul_apply, ih, List.ofFn_succ, List.foldlIdx_cons]
    rfl

/-- Every word transition matrix is row-stochastic. -/
theorem isRowStochastic_wordMatrixAt (δ : ℕ → S → X → S) (t m : ℕ) (w : Fin m → X) :
    IsRowStochastic (wordMatrixAt δ t m w) :=
  isRowStochastic_listProd fun _ hM => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hM
    exact isRowStochastic_stepMatrix _ _

/-- The transition matrix induced by a generator `G : Seed → Fin m → X` on a uniform seed. -/
noncomputable def genMatrix (δ : ℕ → S → X → S) (t m : ℕ) {Seed : Type*} [Fintype Seed]
    (G : Seed → Fin m → X) : Matrix S S ℝ :=
  𝔼 z : Seed, wordMatrixAt δ t m (G z)

/-- Every generator transition matrix over a nonempty seed space is row-stochastic. -/
theorem isRowStochastic_genMatrix (δ : ℕ → S → X → S) (t m : ℕ) {Seed : Type*}
    [Fintype Seed] [Nonempty Seed] (G : Seed → Fin m → X) :
    IsRowStochastic (genMatrix δ t m G) :=
  isRowStochastic_expect fun z => isRowStochastic_wordMatrixAt δ t m (G z)

/-- The word transition matrix of a `ReadOnceProgram`. -/
@[expose] def robpWordMatrix {L : ℕ} (P : ReadOnceProgram L S X) (x : Fin L → X) : Matrix S S ℝ :=
  wordMatrixAt P.stepAt 0 L x

/-- At the start state, `robpWordMatrix P x` is the indicator of `P.finalState x`. -/
theorem robpWordMatrix_apply_start {L : ℕ} (P : ReadOnceProgram L S X) (x : Fin L → X) (v : S) :
    robpWordMatrix P x P.start v = if P.finalState x = v then 1 else 0 := by
  rw [robpWordMatrix, wordMatrixAt_apply, ← P.finalState_eq]

/-- Pairing `robpWordMatrix P x` at `P.start` with the acceptance indicator evaluates `P.eval x`.
-/
private theorem sum_robpWordMatrix_accept {L : ℕ} (P : ReadOnceProgram L S X) (x : Fin L → X) :
    ∑ v, robpWordMatrix P x P.start v * (if P.accept v = true then 1 else 0) =
      if P.eval x = true then 1 else 0 := by
  simp only [robpWordMatrix_apply_start, ReadOnceProgram.eval]
  rw [Finset.sum_eq_single (P.finalState x)]
  · by_cases h : P.accept (P.finalState x) = true <;> simp [h]
  · intro v _ hv
    simp [Ne.symm hv]
  · intro h
    exact absurd (mem_univ _) h

/-- The acceptance probability of a `ReadOnceProgram` on a generator `G` is the
`(P.start, accept)` pairing of `genMatrix P.stepAt 0 L G`. -/
theorem dens_eval_gen_eq_genMatrix {L : ℕ} {Seed : Type*} [Fintype Seed]
    (P : ReadOnceProgram L S X) (G : Seed → Fin L → X) :
    (dens {z : Seed | P.eval (G z) = true} : ℝ) =
      ∑ v, genMatrix P.stepAt 0 L G P.start v * (if P.accept v = true then 1 else 0) := by
  rw [← Fintype.expect_boole]
  calc 𝔼 z : Seed, (if P.eval (G z) = true then (1 : ℝ) else 0)
      = 𝔼 z : Seed, ∑ v, robpWordMatrix P (G z) P.start v *
          (if P.accept v = true then 1 else 0) :=
        expect_congr rfl fun z _ => (sum_robpWordMatrix_accept P (G z)).symm
    _ = ∑ v, (𝔼 z : Seed, robpWordMatrix P (G z) P.start v) *
          (if P.accept v = true then 1 else 0) := by
        rw [expect_sum_comm]
        exact sum_congr rfl fun v _ => (expect_mul ..).symm
    _ = ∑ v, genMatrix P.stepAt 0 L G P.start v * (if P.accept v = true then 1 else 0) := by
        simp only [genMatrix, robpWordMatrix, expect_matrix_apply]

variable [Fintype X]

/-- The averaged transition matrix of layer `t` over a uniformly random letter of `X`. -/
noncomputable def layerMatrix (δ : ℕ → S → X → S) (t : ℕ) : Matrix S S ℝ :=
  𝔼 a : X, stepMatrix (δ t) a

/-- The transition matrix of reading `m` independent uniformly random letters from time `t`. -/
noncomputable def uniformMatrix (δ : ℕ → S → X → S) (t m : ℕ) : Matrix S S ℝ :=
  𝔼 w : Fin m → X, wordMatrixAt δ t m w

/-- **Product-of-layers theorem**: the uniform transition matrix over `m` independent random
letters equals the ordered matrix product of the `m` layer transition matrices. -/
theorem uniformMatrix_eq_prod (δ : ℕ → S → X → S) (t m : ℕ) :
    uniformMatrix δ t m = (List.ofFn fun i : Fin m => layerMatrix δ (t + i)).prod := by
  induction m generalizing t with
  | zero =>
    unfold uniformMatrix
    rw [List.ofFn_zero, List.prod_nil]
    ext u v
    rw [expect_matrix_apply, Fintype.expect_unique]
    simp only [wordMatrixAt_zero]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Nat.add_zero]
    have hshift : (List.ofFn fun i : Fin m => layerMatrix δ (t + (i.succ : ℕ))).prod =
        uniformMatrix δ (t + 1) m := by
      rw [ih (t + 1)]
      congr 1
      refine List.ofFn_inj.2 (funext fun i => ?_)
      simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
    rw [hshift]
    unfold uniformMatrix
    rw [Fin.expect_univ_cons]
    calc 𝔼 a : X, 𝔼 w : Fin m → X, wordMatrixAt δ t (m + 1) (Fin.cons a w)
        = 𝔼 a : X, 𝔼 w : Fin m → X, stepMatrix (δ t) a * wordMatrixAt δ (t + 1) m w := by
          refine expect_congr rfl fun a _ => expect_congr rfl fun w _ => ?_
          rw [wordMatrixAt_succ, Fin.cons_zero, Fin.tail_cons]
      _ = 𝔼 a : X, stepMatrix (δ t) a * (𝔼 w : Fin m → X, wordMatrixAt δ (t + 1) m w) :=
          expect_congr rfl fun a _ => (matrix_mul_expect _ _).symm
      _ = layerMatrix δ t * (𝔼 w : Fin m → X, wordMatrixAt δ (t + 1) m w) :=
          (expect_matrix_mul _ _).symm

/-- **Chapman-Kolmogorov factorization**: `uniformMatrix` splits across adjacent time blocks. -/
theorem uniformMatrix_add (δ : ℕ → S → X → S) (t a b : ℕ) :
    uniformMatrix δ t (a + b) = uniformMatrix δ t a * uniformMatrix δ (t + a) b := by
  rw [uniformMatrix_eq_prod, uniformMatrix_eq_prod, uniformMatrix_eq_prod, ← List.prod_append,
    ← List.ofFn_fin_append]
  congr 1
  refine List.ofFn_inj.2 (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Fin.val_castAdd]
  · simp only [Fin.append_right, Fin.val_natAdd, Nat.add_assoc]

/-- Every uniform transition matrix over a nonempty alphabet is row-stochastic. -/
theorem isRowStochastic_uniformMatrix [Nonempty X] (δ : ℕ → S → X → S) (t m : ℕ) :
    IsRowStochastic (uniformMatrix δ t m) :=
  isRowStochastic_expect fun w => isRowStochastic_wordMatrixAt δ t m w

/-- The `i`-th averaged layer transition matrix of a `ReadOnceProgram`. -/
@[expose] noncomputable def robpLayerMatrix {L : ℕ} (P : ReadOnceProgram L S X) (i : Fin L) :
    Matrix S S ℝ :=
  layerMatrix P.stepAt i

/-- The uniform transition matrix of a `ReadOnceProgram`. -/
@[expose] noncomputable def robpUniformMatrix {L : ℕ} (P : ReadOnceProgram L S X) : Matrix S S ℝ :=
  uniformMatrix P.stepAt 0 L

/-- The uniform transition matrix of a `ReadOnceProgram` is the ordered product of its layer
transition matrices. -/
theorem robpUniformMatrix_eq_prod {L : ℕ} (P : ReadOnceProgram L S X) :
    robpUniformMatrix P = (List.ofFn (robpLayerMatrix P)).prod := by
  unfold robpUniformMatrix robpLayerMatrix
  simpa only [Nat.zero_add] using uniformMatrix_eq_prod P.stepAt 0 L

/-- The uniform acceptance probability of a `ReadOnceProgram` is the `(P.start, accept)` pairing
of its uniform transition matrix. -/
theorem dens_eval_eq_robpUniformMatrix {L : ℕ} (P : ReadOnceProgram L S X) :
    (dens {x : Fin L → X | P.eval x = true} : ℝ) =
      ∑ v, robpUniformMatrix P P.start v * (if P.accept v = true then 1 else 0) := by
  rw [← Fintype.expect_boole]
  calc 𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)
      = 𝔼 x : Fin L → X, ∑ v, robpWordMatrix P x P.start v *
          (if P.accept v = true then 1 else 0) :=
        expect_congr rfl fun x _ => (sum_robpWordMatrix_accept P x).symm
    _ = ∑ v, (𝔼 x : Fin L → X, robpWordMatrix P x P.start v) *
          (if P.accept v = true then 1 else 0) := by
        rw [expect_sum_comm]
        exact sum_congr rfl fun v _ => (expect_mul ..).symm
    _ = ∑ v, robpUniformMatrix P P.start v * (if P.accept v = true then 1 else 0) := by
        simp only [robpUniformMatrix, uniformMatrix, robpWordMatrix, expect_matrix_apply]

/-- **Fooling error from transition-matrix approximation**: the acceptance-probability error of a
generator `G` on a `ReadOnceProgram` is at most half the `rowL1Norm` distance between its
transition matrix and the uniform transition matrix. -/
theorem abs_dens_eval_sub_le_half_rowL1Norm [Nonempty X] {L : ℕ} {Seed : Type*} [Fintype Seed]
    [Nonempty Seed] (P : ReadOnceProgram L S X) (G : Seed → Fin L → X) :
    |(dens {z : Seed | P.eval (G z) = true} : ℝ) - dens {x : Fin L → X | P.eval x = true}| ≤
      rowL1Norm (genMatrix P.stepAt 0 L G - robpUniformMatrix P) / 2 := by
  rw [dens_eval_gen_eq_genMatrix, dens_eval_eq_robpUniformMatrix]
  exact abs_sum_accept_sub_le_half_rowL1Norm (isRowStochastic_genMatrix P.stepAt 0 L G)
    (isRowStochastic_uniformMatrix P.stepAt 0 L) P.start P.accept

end ROBPMatrices

/-! ### : Spectral expander contraction, matrix mixing, and bit-labeled expanders -/

section ExpanderMixing

variable {V D : Type*} [Fintype V] [Fintype D]

/-- **Operator-norm contraction for regular-graph walks**: a `t`-step random walk on a regular
multigraph `G` contracts the Euclidean distance of any function `f : V → ℝ` to its constant mean
by at most `λ(G) ^ t`. -/
theorem norm_walk_pow_sub_const_le [Nonempty D] (G : RotationMap V D) (t : ℕ) (f : V → ℝ) :
    ‖(WithLp.toLp 2 (fun v => (G.walk ^ t) f v - 𝔼 w, f w) : EuclideanSpace ℝ V)‖ ≤
      G.spectralExpansion ^ t *
        ‖(WithLp.toLp 2 (fun v => f v - 𝔼 w, f w) : EuclideanSpace ℝ V)‖ := by
  have hsq := G.expect_walk_pow_sub_expect_sq_le t f
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rw [card_mul_expect_sq, ← mul_assoc, mul_comm (Fintype.card V : ℝ), mul_assoc,
    card_mul_expect_sq] at hmul
  have hpow : G.spectralExpansion ^ (2 * t) *
      ‖(WithLp.toLp 2 (fun v => f v - 𝔼 w, f w) : EuclideanSpace ℝ V)‖ ^ 2 =
      (G.spectralExpansion ^ t *
        ‖(WithLp.toLp 2 (fun v => f v - 𝔼 w, f w) : EuclideanSpace ℝ V)‖) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm t 2]
  rw [hpow] at hmul
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg G.spectralExpansion_nonneg t) (norm_nonneg _)) two_ne_zero).1 hmul

/-- **Bilinear expander mixing for real functions**: on a regular multigraph `G`, the correlation
along a random edge differs from the product of expectations by at most
`λ(G) * √(𝔼 f²) * √(𝔼 g²)`. -/
theorem abs_expect_mul_walk_sub_expect_mul_expect_le [Nonempty D] (G : RotationMap V D)
    (f g : V → ℝ) :
    |𝔼 v, f v * G.walk g v - (𝔼 v, f v) * 𝔼 v, g v| ≤
      G.spectralExpansion * √(𝔼 v, f v ^ 2) * √(𝔼 v, g v ^ 2) := by
  have h := G.sq_expect_mul_walk_pow_sub_le 1 f g
  rw [pow_one, mul_one] at h
  have hf_var : 0 ≤ 𝔼 v, f v ^ 2 - (𝔼 v, f v) ^ 2 :=
    sub_nonneg.2 (Finset.sq_expect_le_expect_sq univ f)
  have hg_var : 0 ≤ 𝔼 v, g v ^ 2 - (𝔼 v, g v) ^ 2 :=
    sub_nonneg.2 (Finset.sq_expect_le_expect_sq univ g)
  have hf_le : 𝔼 v, f v ^ 2 - (𝔼 v, f v) ^ 2 ≤ 𝔼 v, f v ^ 2 :=
    sub_le_self _ (sq_nonneg _)
  have hg_le : 𝔼 v, g v ^ 2 - (𝔼 v, g v) ^ 2 ≤ 𝔼 v, g v ^ 2 :=
    sub_le_self _ (sq_nonneg _)
  have hlam : 0 ≤ G.spectralExpansion := G.spectralExpansion_nonneg
  have hf2 : 0 ≤ 𝔼 v, f v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hg2 : 0 ≤ 𝔼 v, g v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (𝔼 v, f v * G.walk g v - (𝔼 v, f v) * 𝔼 v, g v) ^ 2
      ≤ G.spectralExpansion ^ 2 * (𝔼 v, f v ^ 2 - (𝔼 v, f v) ^ 2) *
          (𝔼 v, g v ^ 2 - (𝔼 v, g v) ^ 2) := h
    _ ≤ G.spectralExpansion ^ 2 * (𝔼 v, f v ^ 2) * (𝔼 v, g v ^ 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le (sq_nonneg _)) hg_le hg_var
          (mul_nonneg (sq_nonneg _) hf2)
    _ = (G.spectralExpansion * √(𝔼 v, f v ^ 2) * √(𝔼 v, g v ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hf2, Real.sq_sqrt hg2]

/-- The **expander-derandomized matrix product** of two matrix families `A, B : V → Matrix S S ℝ`
along the edges of a `D`-regular multigraph `G`: average `A x * B (G.neighbor x i)` over a uniform
vertex `x` and a uniform edge label `i`. -/
noncomputable def expanderMatrixProd {S : Type*} [Fintype S] (G : RotationMap V D)
    (A B : V → Matrix S S ℝ) : Matrix S S ℝ :=
  𝔼 x : V, 𝔼 i : D, A x * B (G.neighbor x i)

/-- The expander-derandomized product of two families of row-stochastic matrices is row-stochastic.
-/
theorem isRowStochastic_expanderMatrixProd {S : Type*} [Fintype S] [Nonempty V] [Nonempty D]
    (G : RotationMap V D) {A B : V → Matrix S S ℝ}
    (hA : ∀ x, IsRowStochastic (A x)) (hB : ∀ y, IsRowStochastic (B y)) :
    IsRowStochastic (expanderMatrixProd G A B) :=
  isRowStochastic_expect fun x => isRowStochastic_expect fun i => (hA x).mul (hB (G.neighbor x i))

/-- **Spectral mixing bound for expander-derandomized products of row-stochastic matrices**:
for any regular multigraph `G` and any families `A, B : V → Matrix S S ℝ` of row-stochastic
matrices, `expanderMatrixProd G A B` approximates `(𝔼 x, A x) * (𝔼 y, B y)` in `rowL1Norm` within
`λ(G) * √|S|`. -/
theorem rowL1Norm_expanderMatrixProd_sub_mul_le {S : Type*} [Fintype S] [Nonempty D]
    (G : RotationMap V D) {A B : V → Matrix S S ℝ}
    (hA : ∀ x, IsRowStochastic (A x)) (hB : ∀ y, IsRowStochastic (B y)) :
    rowL1Norm (expanderMatrixProd G A B - (𝔼 x, A x) * (𝔼 y, B y)) ≤
      G.spectralExpansion * √(Fintype.card S) := by
  refine rowL1Norm_le_of_forall_abs_mulVec_le (mul_nonneg G.spectralExpansion_nonneg
    (Real.sqrt_nonneg _)) fun u v hv => ?_
  let φ : S → V → ℝ := fun m x => A x u m
  let ψ : S → V → ℝ := fun m y => (B y).mulVec v m
  have hmulVec :
      (expanderMatrixProd G A B - (𝔼 x, A x) * (𝔼 y, B y)).mulVec v u =
        ∑ m : S, (𝔼 x, φ m x * G.walk (ψ m) x - (𝔼 x, φ m x) * 𝔼 y, ψ m y) := by
    have h1 : (expanderMatrixProd G A B).mulVec v u =
        ∑ m : S, 𝔼 x, φ m x * G.walk (ψ m) x := by
      simp only [expanderMatrixProd, expect_matrix_mulVec]
      calc 𝔼 x : V, 𝔼 i : D, (A x * B (G.neighbor x i)).mulVec v u
          = 𝔼 x : V, 𝔼 i : D, (A x).mulVec ((B (G.neighbor x i)).mulVec v) u :=
            expect_congr rfl fun x _ => expect_congr rfl fun i _ => by rw [← Matrix.mulVec_mulVec]
        _ = 𝔼 x : V, 𝔼 i : D, ∑ m : S, φ m x * ψ m (G.neighbor x i) :=
            expect_congr rfl fun x _ => expect_congr rfl fun i _ => rfl
        _ = 𝔼 x : V, ∑ m : S, 𝔼 i : D, φ m x * ψ m (G.neighbor x i) :=
            expect_congr rfl fun x _ => expect_sum_comm ..
        _ = ∑ m : S, 𝔼 x : V, 𝔼 i : D, φ m x * ψ m (G.neighbor x i) := expect_sum_comm ..
        _ = ∑ m : S, 𝔼 x : V, φ m x * G.walk (ψ m) x := by
            refine sum_congr rfl fun m _ => expect_congr rfl fun x _ => ?_
            rw [← mul_expect, G.walk_apply]
    have h2 : ((𝔼 x, A x) * (𝔼 y, B y)).mulVec v u =
        ∑ m : S, (𝔼 x, φ m x) * 𝔼 y, ψ m y := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun m _ => ?_
      rw [expect_matrix_apply, expect_matrix_mulVec]
    rw [Matrix.sub_mulVec, Pi.sub_apply, h1, h2, ← sum_sub_distrib]
  have hφ_sum : ∑ m : S, 𝔼 x : V, φ m x ^ 2 ≤ 1 := by
    rw [← expect_sum_comm]
    rcases isEmpty_or_nonempty V with hV | hV
    · simp [Finset.univ_eq_empty]
    · calc 𝔼 x : V, ∑ m : S, φ m x ^ 2
          ≤ 𝔼 x : V, ∑ m : S, φ m x := by
            refine expect_le_expect fun x _ => sum_le_sum fun m _ => ?_
            have h0 : 0 ≤ φ m x := (hA x).1 u m
            have h1 : φ m x ≤ 1 := (hA x).le_one u m
            nlinarith
        _ = 𝔼 _x : V, (1 : ℝ) := expect_congr rfl fun x _ => (hA x).2 u
        _ = 1 := Fintype.expect_const 1
  have hψ_sum : ∑ m : S, 𝔼 y : V, ψ m y ^ 2 ≤ Fintype.card S := by
    have hterm (m : S) : 𝔼 y : V, ψ m y ^ 2 ≤ 1 := by
      rcases isEmpty_or_nonempty V with hV | hV
      · simp [Finset.univ_eq_empty]
      · refine (expect_le_expect fun y _ => ?_).trans_eq (Fintype.expect_const 1)
        have hle : |ψ m y| ≤ 1 :=
          (abs_mulVec_le_rowL1Norm (B y) hv m).trans (hB y).rowL1Norm_le_one
        have hsq : |ψ m y| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        simpa only [sq_abs, one_pow] using hsq
    calc ∑ m : S, 𝔼 y : V, ψ m y ^ 2
        ≤ ∑ _m : S, (1 : ℝ) := sum_le_sum fun m _ => hterm m
      _ = Fintype.card S := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [hmulVec]
  calc |∑ m : S, (𝔼 x, φ m x * G.walk (ψ m) x - (𝔼 x, φ m x) * 𝔼 y, ψ m y)|
      ≤ ∑ m : S, |𝔼 x, φ m x * G.walk (ψ m) x - (𝔼 x, φ m x) * 𝔼 y, ψ m y| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : S, G.spectralExpansion * √(𝔼 x, φ m x ^ 2) * √(𝔼 y, ψ m y ^ 2) :=
        sum_le_sum fun m _ => abs_expect_mul_walk_sub_expect_mul_expect_le G (φ m) (ψ m)
    _ = G.spectralExpansion * ∑ m : S, √(𝔼 x, φ m x ^ 2) * √(𝔼 y, ψ m y ^ 2) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => mul_assoc ..
    _ ≤ G.spectralExpansion *
          (√(∑ m : S, 𝔼 x, φ m x ^ 2) * √(∑ m : S, 𝔼 y, ψ m y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ G.spectralExpansion_nonneg
        exact Real.sum_sqrt_mul_sqrt_le univ (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
          (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
    _ ≤ G.spectralExpansion * (√1 * √(Fintype.card S)) := by
        refine mul_le_mul_of_nonneg_left ?_ G.spectralExpansion_nonneg
        exact mul_le_mul (Real.sqrt_le_sqrt hφ_sum) (Real.sqrt_le_sqrt hψ_sum)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = G.spectralExpansion * √(Fintype.card S) := by rw [Real.sqrt_one, one_mul]

/-- Pad a `D`-regular multigraph with self-loops to a `2 ^ ⌈log₂ |D|⌉`-regular multigraph labeled
by bit strings `BitString (Nat.clog 2 (Fintype.card D))`. -/
noncomputable def bitPadExpander (G : RotationMap V D) :
    RotationMap V (BitString (Nat.clog 2 (Fintype.card D))) :=
  let b := Nat.clog 2 (Fintype.card D)
  have hle : Fintype.card D ≤ 2 ^ b := Nat.le_pow_clog Nat.one_lt_two _
  let e : D ⊕ Fin (2 ^ b - Fintype.card D) ≃ BitString b :=
    Fintype.equivOfCardEq <| by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.add_sub_of_le hle]
  (G.addLoops (Fin (2 ^ b - Fintype.card D))).relabel e

/-- Self-loop padding to the next power of two loses at most half of the spectral gap:
`λ(bitPadExpander G) ≤ (1 + λ(G)) / 2`. -/
theorem spectralExpansion_bitPadExpander_le [Nonempty D] (G : RotationMap V D) :
    (bitPadExpander G).spectralExpansion ≤ (1 + G.spectralExpansion) / 2 := by
  set b := Nat.clog 2 (Fintype.card D)
  have hle : Fintype.card D ≤ 2 ^ b := Nat.le_pow_clog Nat.one_lt_two _
  have h2d : 2 ^ b ≤ 2 * Fintype.card D := Nat.pow_clog_le_mul Nat.one_lt_two Fintype.card_ne_zero
  unfold bitPadExpander
  dsimp only
  rw [spectralExpansion_relabel]
  refine (G.spectralExpansion_addLoops_le (E := Fin (2 ^ b - Fintype.card D))).trans ?_
  rw [Fintype.card_fin]
  have hden : (Fintype.card D : ℝ) + ((2 ^ b - Fintype.card D : ℕ) : ℝ) = (2 ^ b : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hle
  rw [hden]
  have hpos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hsub : ((2 ^ b - Fintype.card D : ℕ) : ℝ) = (2 ^ b : ℝ) - (Fintype.card D : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsub, div_le_div_iff₀ hpos two_pos]
  have h2d' : (2 ^ b : ℝ) ≤ 2 * (Fintype.card D : ℝ) := by exact_mod_cast h2d
  have hlam1 : G.spectralExpansion ≤ 1 := G.spectralExpansion_le_one
  nlinarith

/-- The `r`-step walk power of `bitPadExpander G`, relabeled to bit strings of length
`r * ⌈log₂ |D|⌉`. -/
noncomputable def bitPowerExpander (G : RotationMap V D) (r : ℕ) :
    RotationMap V (BitString (r * Nat.clog 2 (Fintype.card D))) :=
  ((bitPadExpander G).pow r).relabel blocksEquiv.symm

/-- Spectral expansion of the `r`-step bit-labeled expander power. -/
theorem spectralExpansion_bitPowerExpander_le [Nonempty D] (G : RotationMap V D) (r : ℕ) :
    (bitPowerExpander G r).spectralExpansion ≤ ((1 + G.spectralExpansion) / 2) ^ r := by
  unfold bitPowerExpander
  rw [spectralExpansion_relabel]
  exact ((bitPadExpander G).spectralExpansion_pow_le r).trans
    (pow_le_pow_left₀ (bitPadExpander G).spectralExpansion_nonneg
      (spectralExpansion_bitPadExpander_le G) r)

/-- Elementary exponential decay: if `0 ≤ μ < 1`, `γ = (1 - μ) / 2`, and `c = ⌈2 / (1 - μ)⌉₊`,
then `((1 + μ) / 2) ^ (c * m) ≤ (2 ^ m : ℝ)⁻¹` for every `m : ℕ`. -/
theorem half_one_add_pow_le_inv_two_pow {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (m : ℕ) :
    ((1 + μ) / 2) ^ (Nat.ceil (2 / (1 - μ)) * m) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  set γ : ℝ := (1 - μ) / 2
  set c : ℕ := Nat.ceil (2 / (1 - μ))
  have hγpos : 0 < γ := by dsimp only [γ]; linarith
  have h1m : (1 + μ) / 2 = 1 - γ := by dsimp only [γ]; ring
  have h1m_nn : 0 ≤ 1 - γ := by dsimp only [γ]; linarith
  have hstep : 1 - γ ≤ (1 + γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hc : (1 : ℝ) ≤ c * γ := by
    have hceil : 2 / (1 - μ) ≤ c := Nat.le_ceil _
    have hpos : 0 < 1 - μ := sub_pos.2 hμ₁
    have hmul := mul_le_mul_of_nonneg_right hceil hγpos.le
    refine le_trans ?_ hmul
    dsimp only [γ]
    field_simp
    rfl
  have hbase : (1 - γ) ^ c ≤ (2 : ℝ)⁻¹ := by
    calc (1 - γ) ^ c ≤ (1 + γ)⁻¹ ^ c := pow_le_pow_left₀ h1m_nn hstep c
      _ = ((1 + γ) ^ c)⁻¹ := by rw [inv_pow]
      _ ≤ (1 + c * γ)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          exact one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ γ) c
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos (by linarith)
  rw [h1m, pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (pow_nonneg h1m_nn c) hbase m

end ExpanderMixing

/-! ### : The recursive INW generator and inductive fooling-error bounds -/

section INWGenerator

universe u

/-- Recursive seed type of depth `k` for the Impagliazzo-Nisan-Wigderson generator with base
alphabet `X` and level edge-label types `D j`. -/
@[expose] def INWSeed (X : Type u) (D : ℕ → Type u) : ℕ → Type u
  | 0 => X
  | k + 1 => INWSeed X D k × D k

instance instFintypeINWSeed {X : Type u} {D : ℕ → Type u} [Fintype X] [∀ k, Fintype (D k)] :
    ∀ k, Fintype (INWSeed X D k)
  | 0 => inferInstanceAs (Fintype X)
  | k + 1 => @instFintypeProd _ _ (instFintypeINWSeed k) inferInstance

instance instNonemptyINWSeed {X : Type u} {D : ℕ → Type u} [Nonempty X] [∀ k, Nonempty (D k)] :
    ∀ k, Nonempty (INWSeed X D k)
  | 0 => inferInstanceAs (Nonempty X)
  | k + 1 => @instNonemptyProd _ _ (instNonemptyINWSeed k) inferInstance

/-- Exact cardinality of the depth-`k` INW seed space. -/
theorem card_inwSeed {X : Type u} {D : ℕ → Type u} [Fintype X] [∀ k, Fintype (D k)] (k : ℕ) :
    Fintype.card (INWSeed X D k) = Fintype.card X * ∏ j : Fin k, Fintype.card (D j) := by
  induction k with
  | zero =>
    change Fintype.card X = Fintype.card X * ∏ j : Fin 0, Fintype.card (D j)
    simp
  | succ k ih =>
    change Fintype.card (INWSeed X D k × D k) = _
    rw [Fintype.card_prod, ih, Fin.prod_univ_castSucc, mul_assoc]
    rfl

/-- Exact cardinality of the depth-`k` INW seed space for a uniform edge-label type `E`. -/
theorem card_inwSeed_const {X E : Type u} [Fintype X] [Fintype E] (k : ℕ) :
    Fintype.card (INWSeed X (fun _ => E) k) = Fintype.card X * Fintype.card E ^ k := by
  rw [card_inwSeed]
  simp only [prod_const, card_univ, Fintype.card_fin]

/-- The recursive **Impagliazzo-Nisan-Wigderson output function**: at depth `0`, output a single
letter; at depth `k + 1`, concatenate the depth-`k` outputs on `s` and `(E k).neighbor s i`. -/
@[expose] def inwOutput {X : Type u} {D : ℕ → Type u}
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) :
    (k : ℕ) → INWSeed X D k → Fin (2 ^ k) → X
  | 0, x => fun _ => x
  | k + 1, (s, i) => fun j =>
      Fin.append (inwOutput E k s) (inwOutput E k ((E k).neighbor s i))
        (j.cast (by rw [pow_succ, mul_two]))

@[simp] theorem inwOutput_zero {X : Type u} {D : ℕ → Type u}
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (x : X) (j : Fin (2 ^ 0)) :
    inwOutput E 0 x j = x :=
  rfl

/-- The depth-`k` INW generator packaged as a `Cslib.Crypto.PRG.Generator`. -/
@[expose] def inwGenerator {X : Type u} {D : ℕ → Type u}
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (k : ℕ) :
    Generator (INWSeed X D k) (Fin (2 ^ k) → X) :=
  ⟨inwOutput E k⟩

@[simp] theorem inwGenerator_apply {X : Type u} {D : ℕ → Type u}
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (k : ℕ) (z : INWSeed X D k) :
    inwGenerator E k z = inwOutput E k z :=
  rfl

/-- The inductive error recurrence `ε₀ = 0`, `ε_{k+1} = 2 ε_k + λ_k` accumulated by the INW
recursion over spectral expansions `lam 0, …, lam (k - 1)`. -/
@[expose] def inwErrorSum (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * inwErrorSum lam k + lam k

@[simp] theorem inwErrorSum_zero (lam : ℕ → ℝ) : inwErrorSum lam 0 = 0 := rfl

@[simp] theorem inwErrorSum_succ (lam : ℕ → ℝ) (k : ℕ) :
    inwErrorSum lam (k + 1) = 2 * inwErrorSum lam k + lam k := rfl

/-- Closed form of `inwErrorSum` for a constant spectral bound `c`: `(2 ^ k - 1) * c`. -/
theorem inwErrorSum_const (c : ℝ) (k : ℕ) :
    inwErrorSum (fun _ => c) k = (2 ^ k - 1) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [inwErrorSum_succ, ih, pow_succ]
    ring

/-- Monotonicity of `inwErrorSum` under a uniform levelwise upper bound `c`. -/
theorem inwErrorSum_le_of_le {lam : ℕ → ℝ} {k : ℕ} {c : ℝ} (h : ∀ j < k, lam j ≤ c) :
    inwErrorSum lam k ≤ (2 ^ k - 1) * c := by
  rw [← inwErrorSum_const]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [inwErrorSum_succ]
    have hk := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hlast := h k (Nat.lt_succ_self k)
    linarith

/-- At depth `0`, the INW transition matrix coincides with the single-step uniform matrix. -/
private theorem genMatrix_inwOutput_zero {X : Type u} {D : ℕ → Type u} {S : Type*}
    [Fintype X] [∀ k, Fintype (D k)] [Fintype S] [DecidableEq S]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (δ : ℕ → S → X → S) (t : ℕ) :
    genMatrix δ t (2 ^ 0) (inwOutput E 0) = uniformMatrix δ t (2 ^ 0) := by
  let e : X ≃ (Fin (2 ^ 0) → X) :=
    { toFun := fun x _ => x
      invFun := fun w => w ⟨0, Nat.one_pos⟩
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun j => congrArg w (Fin.ext (Nat.lt_one_iff.1 j.2).symm) }
  exact Fintype.expect_equiv e _ _ fun _ => rfl

/-- At depth `k + 1`, the INW transition matrix is the expander-derandomized matrix product of
the two depth-`k` half-run matrix families along `E k`. -/
private theorem genMatrix_inwOutput_succ {X : Type u} {D : ℕ → Type u} {S : Type*}
    [Fintype X] [∀ k, Fintype (D k)] [Fintype S] [DecidableEq S]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (δ : ℕ → S → X → S) (t k : ℕ) :
    genMatrix δ t (2 ^ (k + 1)) (inwOutput E (k + 1)) =
      expanderMatrixProd (E k)
        (fun s => wordMatrixAt δ t (2 ^ k) (inwOutput E k s))
        (fun s => wordMatrixAt δ (t + 2 ^ k) (2 ^ k) (inwOutput E k s)) := by
  unfold genMatrix expanderMatrixProd
  change 𝔼 p : INWSeed X D k × D k, wordMatrixAt δ t (2 ^ (k + 1)) (inwOutput E (k + 1) p) = _
  rw [Fintype.expect_prod_type]
  refine expect_congr rfl fun s _ => expect_congr rfl fun i _ => ?_
  change wordMatrixAt δ t (2 ^ (k + 1))
      (fun j => Fin.append (inwOutput E k s) (inwOutput E k ((E k).neighbor s i))
        (j.cast (by rw [pow_succ, mul_two]))) = _
  rw [wordMatrixAt_cast, wordMatrixAt_append]

/-- **Inductive INW transition-matrix error bound**: for every depth `k` and start time `t`, the
transition matrix of `inwOutput E k` differs from `uniformMatrix δ t (2 ^ k)` in `rowL1Norm` by
at most `inwErrorSum (fun j => (E j).spectralExpansion) k * √|S|`. -/
theorem rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le {X : Type u} {D : ℕ → Type u}
    {S : Type*} [Fintype X] [Nonempty X] [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)]
    [Fintype S] [DecidableEq S]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (δ : ℕ → S → X → S) (k t : ℕ) :
    rowL1Norm (genMatrix δ t (2 ^ k) (inwOutput E k) - uniformMatrix δ t (2 ^ k)) ≤
      inwErrorSum (fun j => (E j).spectralExpansion) k * √(Fintype.card S) := by
  induction k generalizing t with
  | zero =>
    rw [genMatrix_inwOutput_zero, sub_self, rowL1Norm_zero, inwErrorSum_zero, zero_mul]
  | succ k ih =>
    let A : INWSeed X D k → Matrix S S ℝ := fun s => wordMatrixAt δ t (2 ^ k) (inwOutput E k s)
    let B : INWSeed X D k → Matrix S S ℝ :=
      fun s => wordMatrixAt δ (t + 2 ^ k) (2 ^ k) (inwOutput E k s)
    let G₁ : Matrix S S ℝ := genMatrix δ t (2 ^ k) (inwOutput E k)
    let G₂ : Matrix S S ℝ := genMatrix δ (t + 2 ^ k) (2 ^ k) (inwOutput E k)
    let U₁ : Matrix S S ℝ := uniformMatrix δ t (2 ^ k)
    let U₂ : Matrix S S ℝ := uniformMatrix δ (t + 2 ^ k) (2 ^ k)
    have hsplit :
        genMatrix δ t (2 ^ (k + 1)) (inwOutput E (k + 1)) - uniformMatrix δ t (2 ^ (k + 1)) =
          (expanderMatrixProd (E k) A B - G₁ * G₂) + ((G₁ - U₁) * G₂ + U₁ * (G₂ - U₂)) := by
      have hU : uniformMatrix δ t (2 ^ (k + 1)) = U₁ * U₂ := by
        rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ, mul_two]]
        exact uniformMatrix_add δ t (2 ^ k) (2 ^ k)
      rw [genMatrix_inwOutput_succ, hU, sub_mul, mul_sub]
      abel
    have hmix : rowL1Norm (expanderMatrixProd (E k) A B - G₁ * G₂) ≤
        (E k).spectralExpansion * √(Fintype.card S) :=
      rowL1Norm_expanderMatrixProd_sub_mul_le (E k)
        (fun s => isRowStochastic_wordMatrixAt δ t (2 ^ k) (inwOutput E k s))
        (fun s => isRowStochastic_wordMatrixAt δ (t + 2 ^ k) (2 ^ k) (inwOutput E k s))
    have hleft : rowL1Norm ((G₁ - U₁) * G₂) ≤
        inwErrorSum (fun j => (E j).spectralExpansion) k * √(Fintype.card S) :=
      (rowL1Norm_mul_le_of_isRowStochastic_right (G₁ - U₁)
        (isRowStochastic_genMatrix δ (t + 2 ^ k) (2 ^ k) (inwOutput E k))).trans (ih t)
    have hright : rowL1Norm (U₁ * (G₂ - U₂)) ≤
        inwErrorSum (fun j => (E j).spectralExpansion) k * √(Fintype.card S) :=
      (rowL1Norm_mul_le_of_isRowStochastic_left
        (isRowStochastic_uniformMatrix δ t (2 ^ k)) (G₂ - U₂)).trans (ih (t + 2 ^ k))
    rw [hsplit]
    calc rowL1Norm ((expanderMatrixProd (E k) A B - G₁ * G₂) +
            ((G₁ - U₁) * G₂ + U₁ * (G₂ - U₂)))
        ≤ rowL1Norm (expanderMatrixProd (E k) A B - G₁ * G₂) +
            rowL1Norm ((G₁ - U₁) * G₂ + U₁ * (G₂ - U₂)) := rowL1Norm_add_le _ _
      _ ≤ rowL1Norm (expanderMatrixProd (E k) A B - G₁ * G₂) +
            (rowL1Norm ((G₁ - U₁) * G₂) + rowL1Norm (U₁ * (G₂ - U₂))) :=
          add_le_add le_rfl (rowL1Norm_add_le _ _)
      _ ≤ (E k).spectralExpansion * √(Fintype.card S) +
            (inwErrorSum (fun j => (E j).spectralExpansion) k * √(Fintype.card S) +
              inwErrorSum (fun j => (E j).spectralExpansion) k * √(Fintype.card S)) :=
          add_le_add hmix (add_le_add hleft hright)
      _ = inwErrorSum (fun j => (E j).spectralExpansion) (k + 1) * √(Fintype.card S) := by
          rw [inwErrorSum_succ]
          ring

/-- Uniform-spectral-bound corollary of `rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le`. -/
theorem rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le_of_le {X : Type u} {D : ℕ → Type u}
    {S : Type*} [Fintype X] [Nonempty X] [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)]
    [Fintype S] [DecidableEq S]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) {k : ℕ} {μ : ℝ}
    (hE : ∀ j < k, (E j).spectralExpansion ≤ μ) (δ : ℕ → S → X → S) (t : ℕ) :
    rowL1Norm (genMatrix δ t (2 ^ k) (inwOutput E k) - uniformMatrix δ t (2 ^ k)) ≤
      (2 ^ k - 1) * μ * √(Fintype.card S) :=
  (rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le E δ k t).trans <|
    mul_le_mul_of_nonneg_right (inwErrorSum_le_of_le hE) (Real.sqrt_nonneg _)

/-- **The INW generator fools read-once branching programs**: for every
`ReadOnceProgram (2 ^ k) S X`, the acceptance probability under `inwOutput E k` differs from the
uniform acceptance probability by at most
`inwErrorSum (fun j => (E j).spectralExpansion) k * √|S| / 2`. -/
theorem abs_dens_eval_inwOutput_sub_le {X : Type u} {D : ℕ → Type u} {S : Type*}
    [Fintype X] [Nonempty X] [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)] [Fintype S]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) (k : ℕ)
    (P : ReadOnceProgram (2 ^ k) S X) :
    |(dens {z : INWSeed X D k | P.eval (inwOutput E k z) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      inwErrorSum (fun j => (E j).spectralExpansion) k * √(Fintype.card S) / 2 := by
  classical
  exact (abs_dens_eval_sub_le_half_rowL1Norm P (inwOutput E k)).trans <|
    div_le_div_of_nonneg_right
      (rowL1Norm_genMatrix_inwOutput_sub_uniformMatrix_le E P.stepAt k 0) two_pos.le

/-- **Uniform-expansion fooling bound for read-once branching programs**. -/
theorem abs_dens_eval_inwOutput_sub_le_of_le {X : Type u} {D : ℕ → Type u} {S : Type*}
    [Fintype X] [Nonempty X] [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)] [Fintype S]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) {k : ℕ} {μ : ℝ}
    (hE : ∀ j < k, (E j).spectralExpansion ≤ μ) (P : ReadOnceProgram (2 ^ k) S X) :
    |(dens {z : INWSeed X D k | P.eval (inwOutput E k z) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      (2 ^ k - 1) * μ * √(Fintype.card S) / 2 :=
  (abs_dens_eval_inwOutput_sub_le E k P).trans <|
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inwErrorSum_le_of_le hE) (Real.sqrt_nonneg _)) two_pos.le

/-- **Security of the recursive INW generator** in `Cslib.Crypto.PRG.Generator.Secure` against
`Cslib.Crypto.PRG.IsReadOnceTest w`. -/
theorem secure_inwGenerator {X : Type u} {D : ℕ → Type u}
    [Fintype X] [Nonempty X] [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)]
    (E : (k : ℕ) → RotationMap (INWSeed X D k) (D k)) {k : ℕ} {μ : ℝ≥0}
    (hE : ∀ j < k, (E j).spectralExpansion ≤ (μ : ℝ)) (w : ℕ) :
    (inwGenerator E k).Secure (IsReadOnceTest w)
      ((2 ^ k - 1) * μ * NNReal.sqrt w / 2) := by
  rintro _ ⟨P, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have h := abs_dens_eval_inwOutput_sub_le_of_le E hE P
  rw [Fintype.card_fin] at h
  have hk : (1 : ℝ≥0) ≤ 2 ^ k := one_le_pow₀ one_le_two
  simp only [inwGenerator_apply, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hk,
    NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, Real.coe_sqrt, NNReal.coe_natCast]
  exact h

end INWGenerator

/-! ### : Bit-string INW generator, truncation, and `O(log² n)` seed length -/

section BitStringINW

/-- Splitting a bit string of length `a + b` into a prefix of length `a` and a suffix of length `b`.
-/
@[expose] def bitSplitEquiv (a b : ℕ) : BitString (a + b) ≃ BitString a × BitString b where
  toFun x := (fun i => x (i.castAdd b), fun j => x (j.natAdd a))
  invFun p := Fin.append p.1 p.2
  left_inv x := funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  right_inv p := Prod.ext (funext fun i => by simp only [Fin.append_left])
    (funext fun j => by simp only [Fin.append_right])

/-- Explicit equivalence between bit-string seeds of length `1 + k * b` and depth-`k` INW seeds
over `Bool` with `b`-bit edge labels. -/
@[expose] def inwBitSeedEquiv (b : ℕ) :
    (k : ℕ) → BitString (1 + k * b) ≃ INWSeed Bool (fun _ => BitString b) k
  | 0 =>
    (Equiv.arrowCongr (finCongr (by omega : 1 + 0 * b = 1)) (Equiv.refl Bool)).trans
      (Equiv.funUnique (Fin 1) Bool)
  | k + 1 =>
    have hlen : 1 + (k + 1) * b = (1 + k * b) + b := by ring
    ((Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)).trans
      (bitSplitEquiv (1 + k * b) b)).trans
      ((inwBitSeedEquiv b k).prodCongr (Equiv.refl (BitString b)))

/-- Reindexing the seed space of a generator along an equivalence preserves `Secure`. -/
private theorem secure_reseed {Seed₁ Seed₂ Output : Type*} [Fintype Seed₁] [Nonempty Seed₁]
    [Fintype Seed₂] [Nonempty Seed₂] [Fintype Output] [Nonempty Output]
    (G : Generator Seed₂ Output) (e : Seed₁ ≃ Seed₂) {Admissible : Adversary Output → Prop}
    {ε : ℝ≥0} (hG : G.Secure Admissible ε) :
    (⟨fun z => G (e z)⟩ : Generator Seed₁ Output).Secure Admissible ε := by
  intro A hA
  have hdist : (⟨fun z => G (e z)⟩ : Generator Seed₁ Output).outputDist = G.outputDist := by
    change (Cslib.Probability.PMF.uniformOfFintype Seed₁).map (G ∘ e) =
      (Cslib.Probability.PMF.uniformOfFintype Seed₂).map G
    rw [← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  have hreal : ((⟨fun z => G (e z)⟩ : Generator Seed₁ Output).realExperiment A true).toReal =
      (G.realExperiment A true).toReal := by
    simp only [Generator.realExperiment, hdist]
  rw [Generator.advantage, hreal]
  exact hG A hA

/-- Extend a read-once branching program of length `n` to length `m` by padding with identity
transitions beyond step `n`. -/
@[expose] def extendReadOnceProgram {n : ℕ} {S X : Type*} (P : ReadOnceProgram n S X) (m : ℕ) :
    ReadOnceProgram m S X where
  start := P.start
  step i s a := P.stepAt i.val s a
  accept := P.accept

private theorem foldlIdx_stepAt_eq_of_ge {n : ℕ} {S X : Type*} (P : ReadOnceProgram n S X)
    (l : List X) (s : S) {t : ℕ} (ht : n ≤ t) :
    l.foldlIdx P.stepAt s t = s := by
  induction l generalizing t s with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlIdx_cons, ReadOnceProgram.stepAt, dite_eq_right (not_lt.2 ht)]
    exact ih s (Nat.le_succ_of_le ht)

/-- Extending a `ReadOnceProgram` with identity transitions leaves its evaluation unchanged on
the prefix of length `n`. -/
theorem eval_extendReadOnceProgram {n m : ℕ} {S X : Type*} (P : ReadOnceProgram n S X)
    (hn : n ≤ m) (y : Fin m → X) :
    (extendReadOnceProgram P m).eval y = P.eval (fun i : Fin n => y (i.castLE hn)) := by
  have hstepAt : (extendReadOnceProgram P m).stepAt = P.stepAt := by
    funext t s a
    unfold ReadOnceProgram.stepAt extendReadOnceProgram
    by_cases htm : t < m
    · rw [dite_eq_left htm]
      rfl
    · rw [dite_eq_right htm, dite_eq_right (fun htn => htm (lt_of_lt_of_le htn hn))]
  have hprefix : List.ofFn y =
      List.ofFn (fun i : Fin n => y (i.castLE hn)) ++
        List.ofFn (fun j : Fin (m - n) => y ⟨n + j.val, by omega⟩) := by
    refine List.ext_getElem (by simp; omega) fun idx h₁ h₂ => ?_
    rw [List.getElem_ofFn, List.getElem_append]
    simp only [List.length_ofFn]
    split_ifs with hlt
    · rw [List.getElem_ofFn]
      rfl
    · rw [List.getElem_ofFn]
      congr 1
      ext
      dsimp only
      omega
  rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq, hstepAt, hprefix,
    List.foldlIdx_append, List.length_ofFn, Nat.zero_add, foldlIdx_stepAt_eq_of_ge P _ _ le_rfl,
    ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
  rfl

/-- Truncating the output of a generator from length `m` to any length `n ≤ m`. -/
@[expose] def truncateGenerator {Seed X : Type*} {n m : ℕ} (G : Generator Seed (Fin m → X))
    (hn : n ≤ m) : Generator Seed (Fin n → X) :=
  ⟨fun z i => G z (i.castLE hn)⟩

/-- Truncating a generator that fools `IsReadOnceTest w` preserves the exact same security bound.
-/
theorem secure_truncateGenerator {Seed X : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype X] [Nonempty X] {n m : ℕ} (G : Generator Seed (Fin m → X)) (hn : n ≤ m)
    {w : ℕ} {ε : ℝ≥0} (hG : G.Secure (IsReadOnceTest w) ε) :
    (truncateGenerator G hn).Secure (IsReadOnceTest w) ε := by
  rintro _ ⟨P, rfl⟩
  have hP := hG (fun y => PMF.pure ((extendReadOnceProgram P m).eval y))
    ⟨extendReadOnceProgram P m, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure] at hP ⊢
  have hreal : (dens {z : Seed | P.eval (truncateGenerator G hn z) = true} : ℝ) =
      dens {z : Seed | (extendReadOnceProgram P m).eval (G z) = true} := by
    rw [← Fintype.expect_boole, ← Fintype.expect_boole]
    exact expect_congr rfl fun z _ => by
      simp only [truncateGenerator, Generator.coe_mk, eval_extendReadOnceProgram P hn]
      by_cases h : (P.eval fun i => G z (Fin.castLE hn i)) = true <;> simp [h]
  have hideal : (dens {x : Fin n → X | P.eval x = true} : ℝ) =
      dens {y : Fin m → X | (extendReadOnceProgram P m).eval y = true} := by
    simp only [← Fintype.expect_boole, eval_extendReadOnceProgram P hn]
    let e : (Fin n → X) × (Fin (m - n) → X) ≃ (Fin m → X) :=
      { toFun := fun p j =>
          if h : j.val < n then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - n, by omega⟩
        invFun := fun y =>
          (fun i => y (i.castLE hn), fun j => y ⟨n + j.val, by omega⟩)
        left_inv := fun p => Prod.ext
          (funext fun i => by simp only [Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta])
          (funext fun j => by
            have hnot : ¬(n + j.val < n) := by omega
            simp only [hnot, dite_false, Nat.add_sub_cancel_left, Fin.eta])
        right_inv := fun y => funext fun j => by
          by_cases h : j.val < n
          · simp only [h, dite_true]
            rfl
          · simp only [h, dite_false]
            congr 1
            ext
            dsimp only
            omega }
    have hcomp :
        𝔼 y : Fin m → X,
            (if P.eval (fun i : Fin n => y (i.castLE hn)) = true then (1 : ℝ) else 0) =
          𝔼 p : (Fin n → X) × (Fin (m - n) → X),
            (if P.eval p.1 = true then (1 : ℝ) else 0) := by
      refine (Fintype.expect_equiv e
        (fun p => if P.eval p.1 = true then (1 : ℝ) else 0)
        (fun y => if P.eval (fun i : Fin n => y (i.castLE hn)) = true then (1 : ℝ) else 0)
        fun p => ?_).symm
      congr 1
      have harg : (fun i : Fin n => e p (i.castLE hn)) = p.1 :=
        funext fun i => by
          change (if h : (i.castLE hn).val < n then p.1 ⟨(i.castLE hn).val, h⟩ else
            p.2 ⟨(i.castLE hn).val - n, by omega⟩) = p.1 i
          simp only [Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta]
      rw [harg]
    rw [hcomp,
      Fintype.expect_comp_fst (fun x : Fin n → X => if P.eval x = true then (1 : ℝ) else 0)]
  rw [hreal, hideal]
  exact hP

/-- The level-`j` bit-labeled expander built from an `ExpanderFamily D μ` by padding to
`⌈log₂ |D|⌉` bits and taking the `r`-th walk power. -/
noncomputable def levelBitExpander {D : Type} [Fintype D] {μ : ℝ}
    (F : ExpanderFamily.{0} D μ) (r : ℕ) (j : ℕ) :
    RotationMap (INWSeed Bool (fun _ => BitString (r * Nat.clog 2 (Fintype.card D))) j)
      (BitString (r * Nat.clog 2 (Fintype.card D))) :=
  bitPowerExpander
    (F.graph (INWSeed Bool (fun _ => BitString (r * Nat.clog 2 (Fintype.card D))) j)) r

/-- Every level expander built from `F : ExpanderFamily D μ` has spectral expansion at most
`((1 + μ) / 2) ^ r`. -/
theorem spectralExpansion_levelBitExpander_le {D : Type} [Fintype D] [Nonempty D] {μ : ℝ}
    (F : ExpanderFamily.{0} D μ) (r j : ℕ) :
    (levelBitExpander F r j).spectralExpansion ≤ ((1 + μ) / 2) ^ r := by
  let V := INWSeed Bool (fun _ => BitString (r * Nat.clog 2 (Fintype.card D))) j
  have h1 := spectralExpansion_bitPowerExpander_le (F.graph V) r
  have h2 := F.spectralExpansion_graph_le V
  refine h1.trans (pow_le_pow_left₀ ?_ ?_ r)
  · linarith [(F.graph V).spectralExpansion_nonneg]
  · linarith

/-- **The bit-string INW pseudorandom generator** for output length `2 ^ k`, built from any
expander family `F : ExpanderFamily D μ` with walk power `r`. Its seed length is
`1 + k * (r * Nat.clog 2 (Fintype.card D))` bits. -/
noncomputable def inwBitGenerator {D : Type} [Fintype D] {μ : ℝ}
    (F : ExpanderFamily.{0} D μ) (r k : ℕ) :
    Generator (BitString (1 + k * (r * Nat.clog 2 (Fintype.card D)))) (BitString (2 ^ k)) :=
  ⟨fun z => inwOutput (levelBitExpander F r) k
    (inwBitSeedEquiv (r * Nat.clog 2 (Fintype.card D)) k z)⟩

/-- **Security of the bit-string INW generator** for output length `2 ^ k` against width-`w`
read-once branching programs. -/
theorem secure_inwBitGenerator {D : Type} [Fintype D] [Nonempty D] {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (F : ExpanderFamily.{0} D μ) (r k w : ℕ) :
    (inwBitGenerator F r k).Secure (IsReadOnceTest w)
      ((2 ^ k - 1) * Real.toNNReal (((1 + μ) / 2) ^ r) * NNReal.sqrt w / 2) := by
  refine secure_reseed (inwGenerator (levelBitExpander F r) k)
    (inwBitSeedEquiv (r * Nat.clog 2 (Fintype.card D)) k) ?_
  refine secure_inwGenerator (levelBitExpander F r) (μ := Real.toNNReal (((1 + μ) / 2) ^ r))
    (fun j _ => ?_) w
  rw [Real.coe_toNNReal _ (by positivity)]
  exact spectralExpansion_levelBitExpander_le F r j

/-- **The bit-string INW pseudorandom generator for arbitrary output length `n`**, obtained by
truncating `inwBitGenerator F r (Nat.clog 2 n)` to its first `n` bits. -/
noncomputable def inwBitGeneratorOfLen {D : Type} [Fintype D] {μ : ℝ}
    (F : ExpanderFamily.{0} D μ) (r n : ℕ) :
    Generator (BitString (1 + Nat.clog 2 n * (r * Nat.clog 2 (Fintype.card D)))) (BitString n) :=
  truncateGenerator (inwBitGenerator F r (Nat.clog 2 n)) (Nat.le_pow_clog Nat.one_lt_two n)

/-- **Security of the bit-string INW generator for arbitrary output length `n`**. -/
theorem secure_inwBitGeneratorOfLen {D : Type} [Fintype D] [Nonempty D] {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (F : ExpanderFamily.{0} D μ) (r n w : ℕ) :
    (inwBitGeneratorOfLen F r n).Secure (IsReadOnceTest w)
      ((2 ^ Nat.clog 2 n - 1) * Real.toNNReal (((1 + μ) / 2) ^ r) * NNReal.sqrt w / 2) :=
  secure_truncateGenerator (inwBitGenerator F r (Nat.clog 2 n))
    (Nat.le_pow_clog Nat.one_lt_two n) (secure_inwBitGenerator hμ₀ F r (Nat.clog 2 n) w)

/-- **Parameterized security of `inwBitGeneratorOfLen`**: choosing walk power
`r = ⌈2 / (1 - μ)⌉₊ * (Nat.clog 2 n + a + d)` fools every width-`w` read-once branching program
with `w ≤ 2 ^ a` up to error `2 ^ (-d)`. -/
theorem secure_inwBitGeneratorOfLen_of_le {D : Type} [Fintype D] [Nonempty D] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (F : ExpanderFamily.{0} D μ) (n a d w : ℕ) (hw : w ≤ 2 ^ a) :
    (inwBitGeneratorOfLen F (Nat.ceil (2 / (1 - μ)) * (Nat.clog 2 n + a + d)) n).Secure
      (IsReadOnceTest w) (2 ^ d)⁻¹ := by
  set k := Nat.clog 2 n
  set r := Nat.ceil (2 / (1 - μ)) * (k + a + d)
  intro A hA
  refine (secure_inwBitGeneratorOfLen hμ₀ F r n w A hA).trans ?_
  have hpow : ((1 + μ) / 2) ^ r ≤ ((2 : ℝ) ^ (k + a + d))⁻¹ :=
    half_one_add_pow_le_inv_two_pow hμ₀ hμ₁ (k + a + d)
  have hsqrt : √(w : ℝ) ≤ (2 : ℝ) ^ a := by
    have hw' : (w : ℝ) ≤ ((2 : ℝ) ^ a) ^ 2 := by
      have h1 : (w : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast hw
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ one_le_two
      nlinarith
    exact (Real.sqrt_le_sqrt hw').trans_eq (Real.sqrt_sq (by positivity))
  have hk1 : (1 : ℝ≥0) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hcast :
      (((2 ^ k - 1 : ℝ≥0) * Real.toNNReal (((1 + μ) / 2) ^ r) * NNReal.sqrt w / 2 : ℝ≥0) : ℝ) =
        ((2 : ℝ) ^ k - 1) * ((1 + μ) / 2) ^ r * √(w : ℝ) / 2 := by
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hk1, NNReal.coe_pow,
      NNReal.coe_ofNat, NNReal.coe_one, Real.coe_toNNReal _ (by positivity : 0 ≤ ((1 + μ) / 2) ^ r),
      Real.coe_sqrt, NNReal.coe_natCast]
  rw [hcast]
  have h2k_sub : (2 : ℝ) ^ k - 1 ≤ 2 ^ k := by linarith
  have h2k_nn : (0 : ℝ) ≤ 2 ^ k - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    linarith
  have hrhs : (((2 ^ d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = ((2 : ℝ) ^ d)⁻¹ := by
    simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hrhs]
  calc ((2 : ℝ) ^ k - 1) * ((1 + μ) / 2) ^ r * √(w : ℝ) / 2
      ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + a + d))⁻¹ * (2 : ℝ) ^ a / 2 := by
        refine div_le_div_of_nonneg_right ?_ two_pos.le
        exact mul_le_mul (mul_le_mul h2k_sub hpow (by positivity) (by positivity)) hsqrt
          (Real.sqrt_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ d)⁻¹ / 2 := by
        rw [pow_add, pow_add]
        field_simp
    _ ≤ ((2 : ℝ) ^ d)⁻¹ := half_le_self (by positivity)

/-- **Logarithmic-squared seed length from any constant-degree expander family**:
for any `F : ExpanderFamily D μ` (`0 ≤ μ < 1`), length `n`, width `w`, and target error `ε > 0`,
`inwBitGeneratorOfLen` achieves error at most `ε` with seed length
`1 + Nat.clog 2 n * (⌈2 / (1 - μ)⌉₊ * (Nat.clog 2 n + Nat.clog 2 w + Nat.clog 2 ⌈ε⁻¹⌉₊) *
Nat.clog 2 |D|)`. -/
theorem secure_inwBitGeneratorOfLen_of_pos {D : Type} [Fintype D] [Nonempty D] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (F : ExpanderFamily.{0} D μ) (n w : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    (inwBitGeneratorOfLen F
        (Nat.ceil (2 / (1 - μ)) * (Nat.clog 2 n + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊)) n).Secure
      (IsReadOnceTest w) ε := by
  intro A hA
  refine (secure_inwBitGeneratorOfLen_of_le hμ₀ hμ₁ F n (Nat.clog 2 w)
    (Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊) w (Nat.le_pow_clog Nat.one_lt_two w) A hA).trans ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hceil : (ε : ℝ)⁻¹ ≤ (2 : ℝ) ^ Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two ⌈(ε : ℝ)⁻¹⌉₊)
  have hinv : ((2 : ℝ) ^ Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊)⁻¹ ≤ (ε : ℝ) := by
    rw [inv_le_comm₀ (by positivity) hε_pos]
    exact hceil
  simpa only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] using hinv

/-- `⌈log₂ |Fin 120|⌉ = 7`. -/
private theorem clog_two_card_fin_120 : Nat.clog 2 (Fintype.card (Fin 120)) = 7 := by
  rw [Fintype.card_fin]
  exact le_antisymm
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).2 (by norm_num))
    (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by norm_num)))

/-- **Concrete bit-string INW generator** instantiated with `Cslib.RotationMap.expanderFamily`
(degree `120`, `7`-bit padded edge labels). -/
noncomputable def concreteINWBitGenerator (r n : ℕ) :
    Generator (BitString (1 + Nat.clog 2 n * (r * 7))) (BitString n) :=
  let e : BitString (1 + Nat.clog 2 n * (r * 7)) ≃
      BitString (1 + Nat.clog 2 n * (r * Nat.clog 2 (Fintype.card (Fin 120)))) :=
    Equiv.arrowCongr (finCongr (by rw [clog_two_card_fin_120])) (Equiv.refl Bool)
  ⟨fun z => inwBitGeneratorOfLen expanderFamily r n (e z)⟩

/-- Security of `concreteINWBitGenerator` for arbitrary output length `n` and width `w ≤ 2 ^ a`. -/
theorem secure_concreteINWBitGenerator_of_le (n a d w : ℕ) (hw : w ≤ 2 ^ a) :
    (concreteINWBitGenerator (720000 * (Nat.clog 2 n + a + d)) n).Secure
      (IsReadOnceTest w) (2 ^ d)⁻¹ := by
  have hceil : Nat.ceil (2 / (1 - (1 - 1 / 360000 : ℝ))) = 720000 := by
    rw [show (2 : ℝ) / (1 - (1 - 1 / 360000)) = (720000 : ℕ) by norm_num, Nat.ceil_natCast]
  refine secure_reseed (inwBitGeneratorOfLen expanderFamily _ n)
    (Equiv.arrowCongr (finCongr (by rw [clog_two_card_fin_120])) (Equiv.refl Bool)) ?_
  rw [← hceil]
  exact secure_inwBitGeneratorOfLen_of_le (by norm_num) (by norm_num) expanderFamily n a d w hw

/-- **Explicit arithmetic bit-string INW generator** instantiated with
`Cslib.RotationMap.arithmeticExpanderFamily` (contracted lazy zig-zag tower over `ZMod 257`). -/
noncomputable def arithmeticINWBitGenerator (r n : ℕ) :
    Generator
      (BitString (1 + Nat.clog 2 n * (r * Nat.clog 2 (Fintype.card
        (AffinePlaneFamilyLabel (ZMod 257) 257)))))
      (BitString n) :=
  inwBitGeneratorOfLen arithmeticExpanderFamily r n

/-- Security of `arithmeticINWBitGenerator` for arbitrary output length `n` and width `w ≤ 2 ^ a`.
-/
theorem secure_arithmeticINWBitGenerator_of_le (n a d w : ℕ) (hw : w ≤ 2 ^ a) :
    (arithmeticINWBitGenerator
        (Nat.ceil (2 / (1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)))) * (Nat.clog 2 n + a + d)) n).Secure
      (IsReadOnceTest w) (2 ^ d)⁻¹ :=
  secure_inwBitGeneratorOfLen_of_le (by norm_num) (by norm_num) arithmeticExpanderFamily n a d w hw

/-- **Unconditional `O(log n * (log n + log w + log (1 / ε)))` and `O(log² n)` seed-length
theorem for read-once branching programs**: there is an absolute constant `C` such that:
1. For every length `n`, width `w`, and error `ε > 0`, there is a bit-string PRG of seed length
   `s ≤ 1 + C * Nat.clog 2 n * (Nat.clog 2 n + Nat.clog 2 w + Nat.clog 2 ⌈ε⁻¹⌉₊)` fooling every
   width-`w` read-once branching program of length `n` within error `ε`.
2. In particular, for every `n ≥ 2`, polynomial width `w ≤ n ^ p`, and inverse-polynomial error
   `(n ^ q : ℝ)⁻¹ ≤ ε`, the seed length is `O((log n)²)`: at most
   `(C + 1) * (1 + p + q) * (Nat.clog 2 n) ^ 2`. -/
theorem exists_inwBitGenerator_logSq_seed :
    ∃ C : ℕ, 0 < C ∧
      (∀ (n w : ℕ) (ε : ℝ≥0), 0 < ε →
        ∃ (s : ℕ) (G : Generator (BitString s) (BitString n)),
          s ≤ 1 + C * Nat.clog 2 n * (Nat.clog 2 n + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊) ∧
          G.Secure (IsReadOnceTest w) ε) ∧
      (∀ (n w p q : ℕ) (ε : ℝ≥0), 2 ≤ n → w ≤ n ^ p → ((n : ℝ) ^ q)⁻¹ ≤ (ε : ℝ) →
        ∃ (s : ℕ) (G : Generator (BitString s) (BitString n)),
          s ≤ (C + 1) * (1 + p + q) * (Nat.clog 2 n) ^ 2 ∧
          G.Secure (IsReadOnceTest w) ε) := by
  let μ : ℝ := 1 - 1 / 360000
  have hμ₀ : 0 ≤ μ := by dsimp only [μ]; norm_num
  have hμ₁ : μ < 1 := by dsimp only [μ]; norm_num
  let c : ℕ := Nat.ceil (2 / (1 - μ))
  let b : ℕ := Nat.clog 2 (Fintype.card (Fin 120))
  have hb : b = 7 := clog_two_card_fin_120
  have hCpos : 0 < c * b := by
    have hc : 0 < c := Nat.ceil_pos.2 (by dsimp only [μ]; norm_num)
    exact Nat.mul_pos hc (by omega)
  refine ⟨c * b, hCpos, ?_, ?_⟩
  · intro n w ε hε
    let r := c * (Nat.clog 2 n + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊)
    refine ⟨1 + Nat.clog 2 n * (r * b), inwBitGeneratorOfLen expanderFamily r n, ?_, ?_⟩
    · have heq : 1 + Nat.clog 2 n * (r * b) =
          1 + c * b * Nat.clog 2 n * (Nat.clog 2 n + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊) := by
        dsimp only [r]
        ring
      exact le_of_eq heq
    · exact secure_inwBitGeneratorOfLen_of_pos hμ₀ hμ₁ expanderFamily n w hε
  · intro n w p q ε hn hw hε
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hε_pos : 0 < ε := by
      rw [← NNReal.coe_pos]
      exact lt_of_lt_of_le (by positivity) hε
    set k := Nat.clog 2 n
    have hk1 : 1 ≤ k := Nat.clog_pos Nat.one_lt_two hn
    have hnk : n ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two n
    have hw_log : Nat.clog 2 w ≤ p * k := by
      refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 ?_
      calc w ≤ n ^ p := hw
        _ ≤ (2 ^ k) ^ p := Nat.pow_le_pow_left hnk p
        _ = 2 ^ (p * k) := by rw [← pow_mul, Nat.mul_comm]
    have hε_log : Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊ ≤ q * k := by
      refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 ?_
      have hceil_le : ⌈(ε : ℝ)⁻¹⌉₊ ≤ n ^ q := by
        refine Nat.ceil_le.2 ?_
        rw [inv_le_comm₀ (NNReal.coe_pos.2 hε_pos) (by positivity)]
        exact_mod_cast hε
      calc ⌈(ε : ℝ)⁻¹⌉₊ ≤ n ^ q := hceil_le
        _ ≤ (2 ^ k) ^ q := Nat.pow_le_pow_left hnk q
        _ = 2 ^ (q * k) := by rw [← pow_mul, Nat.mul_comm]
    let r := c * (k + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊)
    refine ⟨1 + k * (r * b), inwBitGeneratorOfLen expanderFamily r n, ?_,
      secure_inwBitGeneratorOfLen_of_pos hμ₀ hμ₁ expanderFamily n w hε_pos⟩
    have hsum : k + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊ ≤ (1 + p + q) * k := by
      have : (1 + p + q) * k = k + p * k + q * k := by ring
      omega
    have hk2 : 1 ≤ (1 + p + q) * k ^ 2 :=
      Nat.mul_pos (by omega) (pow_pos hk1 2)
    calc 1 + k * (r * b)
        = 1 + (c * b) * (k * (k + Nat.clog 2 w + Nat.clog 2 ⌈(ε : ℝ)⁻¹⌉₊)) := by
          dsimp only [r]
          ring
      _ ≤ 1 + (c * b) * (k * ((1 + p + q) * k)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)) 1
      _ = 1 + (c * b) * (1 + p + q) * k ^ 2 := by ring
      _ ≤ (1 + p + q) * k ^ 2 + (c * b) * (1 + p + q) * k ^ 2 := Nat.add_le_add_right hk2 _
      _ = (c * b + 1) * (1 + p + q) * k ^ 2 := by ring

/-- Cubic growth is strictly dominated by `2 ^ k` from `k = 10` onward. -/
private theorem cube_lt_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hsq : k ^ 2 * 10 ≤ k ^ 3 := by
        rw [show k ^ 3 = k ^ 2 * k by ring]
        exact Nat.mul_le_mul_left _ hk
      nlinarith
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih Nat.two_pos
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

/-- **Strict expansion for sufficiently large `n`**: for every polynomial-width exponent `p` and
inverse-polynomial error exponent `q`, there is a threshold `N₀` beyond which the `O(log² n)`-seed
INW generator is strictly expanding (`Generator.IsExpanding`), i.e., `s < n`. -/
theorem exists_expanding_inwBitGenerator_logSq_seed (p q : ℕ) :
    ∃ C N₀ : ℕ, 0 < C ∧
      ∀ (n w : ℕ) (ε : ℝ≥0), N₀ ≤ n → w ≤ n ^ p → ((n : ℝ) ^ q)⁻¹ ≤ (ε : ℝ) →
        ∃ (s : ℕ) (G : Generator (BitString s) (BitString n)),
          s ≤ C * (Nat.clog 2 n) ^ 2 ∧ G.IsExpanding ∧ G.Secure (IsReadOnceTest w) ε := by
  obtain ⟨C₀, _, _, hpoly⟩ := exists_inwBitGenerator_logSq_seed
  let C := (C₀ + 1) * (1 + p + q)
  have hCpos : 0 < C := Nat.mul_pos (Nat.succ_pos _) (by omega)
  let K := max 10 (4 * C + 1)
  refine ⟨C, 2 ^ K + 1, hCpos, fun n w ε hn hw hε => ?_⟩
  have hn2 : 2 ≤ n := by
    have : 2 ^ 10 ≤ 2 ^ K := Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)
    omega
  obtain ⟨s, G, hs, hsec⟩ := hpoly n w p q ε hn2 hw hε
  refine ⟨s, G, hs, ?_, hsec⟩
  set k := Nat.clog 2 n
  have hKlt : K < k := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega)
  have hk10 : 10 ≤ k - 1 := by
    have : 10 ≤ K := le_max_left _ _
    omega
  have h4C : 4 * C ≤ k - 1 := by
    have : 4 * C + 1 ≤ K := le_max_right _ _
    omega
  have hk2 : k ≤ 2 * (k - 1) := by omega
  have hsn : s < n := by
    calc s ≤ C * k ^ 2 := hs
      _ ≤ C * (2 * (k - 1)) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hk2 2)
      _ = (4 * C) * (k - 1) ^ 2 := by ring
      _ ≤ (k - 1) * (k - 1) ^ 2 := Nat.mul_le_mul_right _ h4C
      _ = (k - 1) ^ 3 := by ring
      _ < 2 ^ (k - 1) := cube_lt_two_pow hk10
      _ < n := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  change Fintype.card (BitString s) < Fintype.card (BitString n)
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_lt_pow_right Nat.one_lt_two hsn

end BitStringINW

/-! ### : Concrete non-vacuity examples and boundary witnesses -/

section ConcreteExamples

/-- The width-`2` **parity read-once branching program** of length `L` over `Bool`: it starts in
state `0 : Fin 2`, flips state on each `true` bit, and accepts state `1`. -/
@[expose] def parityROBP (L : ℕ) : ReadOnceProgram L (Fin 2) Bool where
  start := 0
  step _ s b := if b then 1 - s else s
  accept s := decide (s = 1)

/-- Every layer transition matrix of `parityROBP L` has all four entries equal to `1 / 2`. -/
theorem robpLayerMatrix_parityROBP (L : ℕ) (i : Fin L) (u v : Fin 2) :
    robpLayerMatrix (parityROBP L) i u v = 1 / 2 := by
  simp only [robpLayerMatrix, layerMatrix, expect_matrix_apply, Fintype.expect_bool,
    stepMatrix_apply, ReadOnceProgram.stepAt, parityROBP, Fin.is_lt, dite_true]
  fin_cases u <;> fin_cases v <;> norm_num

/-- For every length `L ≥ 1`, the uniform transition matrix of `parityROBP L` has all entries
equal to `1 / 2`. -/
theorem robpUniformMatrix_parityROBP {L : ℕ} (hL : 1 ≤ L) (u v : Fin 2) :
    robpUniformMatrix (parityROBP L) u v = 1 / 2 := by
  rw [robpUniformMatrix_eq_prod]
  have hprod : ∀ m : ℕ, 1 ≤ m →
      ((List.ofFn fun _ : Fin m => (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ))).prod) u v =
        1 / 2 := by
    intro m hm
    induction m, hm using Nat.le_induction generalizing u with
    | base =>
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rfl
    | succ m hm ih =>
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ih 0, ih 1]
      norm_num [Matrix.of_apply]
  have heq : (List.ofFn (robpLayerMatrix (parityROBP L))) =
      List.ofFn fun _ : Fin L => (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ)) := by
    refine List.ofFn_inj.2 (funext fun i => ?_)
    ext a b
    exact robpLayerMatrix_parityROBP L i a b
  rw [heq]
  exact hprod L hL

/-- On every length `L ≥ 1`, `parityROBP L` accepts exactly half of all uniform bit strings. -/
theorem dens_eval_parityROBP {L : ℕ} (hL : 1 ≤ L) :
    (dens {x : BitString L | (parityROBP L).eval x = true} : ℝ) = 1 / 2 := by
  rw [dens_eval_eq_robpUniformMatrix, Fin.sum_univ_two]
  rw [robpUniformMatrix_parityROBP hL, robpUniformMatrix_parityROBP hL]
  simp [parityROBP]

/-- **End-to-end concrete witness**: `concreteINWBitGenerator` fools `parityROBP n` within
`2 ^ (-d)` of its exact uniform acceptance probability `1 / 2` for every length `n ≥ 1`. -/
theorem abs_dens_eval_concreteINWBitGenerator_parityROBP_sub_half_le {n : ℕ} (hn : 1 ≤ n)
    (d : ℕ) :
    |(dens {z | (parityROBP n).eval
          (concreteINWBitGenerator (720000 * (Nat.clog 2 n + 1 + d)) n z) = true} : ℝ) -
        1 / 2| ≤ ((2 : ℝ) ^ d)⁻¹ := by
  have hsec := secure_concreteINWBitGenerator_of_le n 1 d 2 (by norm_num)
    (fun x => PMF.pure ((parityROBP n).eval x)) ⟨parityROBP n, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure, dens_eval_parityROBP hn] at hsec
  simpa only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] using hsec

/-- The `2`-regular complete-with-loops multigraph on `Bool`: edge `b` from `v` leads to `b`
with return label `v`. -/
@[expose] def completeBoolGraph : RotationMap Bool Bool where
  rot p := (p.2, p.1)
  rot_involutive _ := rfl

/-- The complete-with-loops multigraph on `Bool` has spectral expansion `0`. -/
theorem spectralExpansion_completeBoolGraph : completeBoolGraph.spectralExpansion = 0 := by
  refine le_antisymm (spectralExpansion_le le_rfl fun f hf => ?_)
    completeBoolGraph.spectralExpansion_nonneg
  have hwalk (v : Bool) : completeBoolGraph.walk f v = 0 := by
    rw [RotationMap.walk_apply]
    exact hf
  simp [hwalk]

/-- When `λ(G) = 0`, as for `completeBoolGraph`, the expander-derandomized matrix product equals
the exact independent product of averaged matrices. -/
theorem expanderMatrixProd_completeBoolGraph {S : Type*} [Fintype S]
    {A B : Bool → Matrix S S ℝ} (hA : ∀ x, IsRowStochastic (A x))
    (hB : ∀ y, IsRowStochastic (B y)) :
    expanderMatrixProd completeBoolGraph A B = (𝔼 x, A x) * (𝔼 y, B y) := by
  have h0 : rowL1Norm (expanderMatrixProd completeBoolGraph A B - (𝔼 x, A x) * (𝔼 y, B y)) ≤ 0 := by
    simpa only [spectralExpansion_completeBoolGraph, zero_mul] using
      rowL1Norm_expanderMatrixProd_sub_mul_le completeBoolGraph hA hB
  ext u v
  have hrow := (rowL1Norm_le_iff le_rfl).1 h0 u
  have habs : |(expanderMatrixProd completeBoolGraph A B - (𝔼 x, A x) * (𝔼 y, B y)) u v| ≤ 0 :=
    (single_le_sum (f := fun w => |(expanderMatrixProd completeBoolGraph A B -
      (𝔼 x, A x) * (𝔼 y, B y)) u w|) (fun _ _ => abs_nonneg _) (mem_univ v)).trans hrow
  exact sub_eq_zero.1 (abs_nonpos_iff.1 habs)

/-- The `1`-regular bit-flip involution graph on `Bool` (a non-expander boundary witness). -/
@[expose] def flipBoolGraph : RotationMap Bool Unit :=
  RotationMap.ofInvolutive (!·) Bool.not_not

/-- The `1`-regular flip graph on `Bool` has spectral expansion `1`, illustrating the boundary
`λ(G) = 1` where mixing does not contract. -/
theorem spectralExpansion_flipBoolGraph : flipBoolGraph.spectralExpansion = 1 := by
  refine le_antisymm flipBoolGraph.spectralExpansion_le_one ?_
  let f : Bool → ℝ := fun b => if b then 1 else -1
  have hf : 𝔼 v, f v = 0 := by
    rw [Fintype.expect_bool]
    norm_num [f]
  have hwalk : ∀ v, flipBoolGraph.walk f v = -f v := by
    intro v
    rw [RotationMap.walk_apply, Fintype.expect_unique]
    cases v <;> norm_num [flipBoolGraph, RotationMap.neighbor, RotationMap.ofInvolutive, f]
  have hle := flipBoolGraph.expect_walk_sq_le_spectralExpansion_sq_mul hf
  have hpos : 𝔼 v, f v ^ 2 = 1 := by
    rw [Fintype.expect_bool]
    norm_num [f]
  have hwalk_sq : 𝔼 v, flipBoolGraph.walk f v ^ 2 = 1 := by
    simp only [hwalk, neg_sq]
    exact hpos
  rw [hwalk_sq, hpos, mul_one] at hle
  nlinarith [flipBoolGraph.spectralExpansion_nonneg]

end ConcreteExamples

end Cslib.Computability.Derandomization.INW
