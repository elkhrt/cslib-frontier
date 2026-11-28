/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Monotone and General Span Programs, Linear Secret Sharing, and Rectangle Rank Bounds

This module develops the algebraic and complexity-theoretic theory of monotone and general span
programs over arbitrary fields `K`, together with their equivalence to linear secret-sharing
schemes, linear-size simulation of monotone and De Morgan formulas, and combinatorial-rectangle
matrix-rank characterizations and lower bounds.

## Main definitions

* `Cslib.Circuits.SpanLiteral`: positive and negative literal labels on a variable type `ι`.
* `Cslib.Circuits.SpanProgram`: a general span program over a field `K` with `rows` literal-labeled
  matrix rows in `K^{cols}` and a target vector `target : Fin cols → K`.
* `Cslib.Circuits.SpanProgram.Accepts`, `Cslib.Circuits.SpanProgram.Computes`,
  `Cslib.Circuits.SpanProgram.IsMonotone`: acceptance semantics, Boolean computation, and
  monotonicity.
* `Cslib.Circuits.MonotoneSpanProgram.size`: total row count `∑ i, P.rowDim i` of a party-indexed
  monotone span program.
* `Cslib.Circuits.MonotoneSpanProgram.toSpanProgram`,
  `Cslib.Circuits.SpanProgram.toMonotoneSpanProgram`: size-preserving translations between
  party-indexed monotone span programs and literal-labeled monotone span programs.
* `Cslib.Circuits.LinearSharing`: a linear secret-sharing map over a field `K` together with its
  access-structure realization predicate `LinearSharing.Realizes`.
* `Cslib.Circuits.MonotoneSpanProgram.falseProgram`, `MonotoneSpanProgram.single`,
  `MonotoneSpanProgram.or`, `MonotoneSpanProgram.and`, `MonotoneSpanProgram.threshold`:
  closure operations and Vandermonde threshold monotone span programs.
* `Cslib.Circuits.SpanProgram.restrictRect`: entrywise restriction of a matrix to a combinatorial
  rectangle predicate.

## Main results

* `Cslib.Circuits.SpanProgram.accepts_iff_exists_vecMul`,
  `Cslib.Circuits.SpanProgram.not_accepts_iff_exists_nullVector`: row-weight and dual right-kernel
  characterizations of acceptance over any field.
* `Cslib.Circuits.SpanProgram.canonicalize`: every span program with nonzero target has an
  equivalent span program of the same size and row labels with canonical target `e₁`.
* `Cslib.Circuits.linearAccessScheme_iff_monotoneSpanProgram_finite`,
  `Cslib.Circuits.exists_linearSharing_iff_exists_monotoneSpanProgram`: exact size-preserving
  equivalence between linear secret-sharing schemes and monotone span programs over finite and
  arbitrary fields (requiring no linearity assumption on the reconstruction algorithm).
* `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_iff_not_authorized_empty`: a
  finite access structure is recognized by a monotone span program iff `∅` is unauthorized.
* `Cslib.Circuits.Monotone.exists_monotoneSpanProgram_of_formula`,
  `Cslib.Circuits.Monotone.exists_spanProgram_of_formula`,
  `Cslib.Circuits.Boolean.exists_spanProgram_of_formula`: linear-size simulation of monotone
  formulas by monotone span programs and of De Morgan formulas by general span programs, with size
  at most the formula's leaf size.
* `Cslib.Circuits.SpanProgram.exists_spanProgram_iff_exists_rect_decomp`,
  `Cslib.Circuits.SpanProgram.exists_monotoneSpanProgram_iff_exists_rect_decomp`: exact
  characterization of general and monotone span program size via rank sums of decompositions of the
  all-ones matrix supported on literal or monotone combinatorial rectangles.
* `Cslib.Circuits.SpanProgram.rank_le_sum_rank_restrict_mul_count`,
  `Cslib.Circuits.SpanProgram.rank_le_rows_mul_max_rect_rank`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_size_mul_max_rect_rank`: Hadamard
  combinatorial-rectangle matrix-rank lower bounds on span program size.
* `Cslib.Circuits.SpanProgram.exists_cutMatrix_rank_le`: separating-subset cut-matrix rank bound.
* `Cslib.Circuits.SpanProgram.card_essential_le_rows`,
  `Cslib.Circuits.MonotoneSpanProgram.card_essential_le_size`: essential-variable size bounds.
* `Cslib.Circuits.majority3_monotoneSpanProgram_size_eq_three`,
  `Cslib.Circuits.majority3_monotoneSpanProgram_size_zmod2_ge_five`,
  `Cslib.Circuits.majority3_monotoneSpanProgram_size_zmod2_exists_five`: exact size `3` of 3-bit
  majority over fields of characteristic different from `2` (proved via the rectangle rank bound)
  and exact size `5` over `ZMod 2`, exhibiting a strict field separation.
-/

public section

open scoped Matrix
open Finset

namespace Cslib.Circuits

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability Cslib.Probability.PMF
open Cslib.Communication

/-! ### General span programs with literal-labeled rows -/

/-- A literal label on variable type `ι`: positive `pos i` (active when `x i = true`) or negative
`neg i` (active when `x i = false`). -/
inductive SpanLiteral (ι : Type*) where
  /-- Positive literal `x_i`, satisfied when `x i = true`. -/
  | pos (i : ι)
  /-- Negative literal `¬x_i`, satisfied when `x i = false`. -/
  | neg (i : ι)
  deriving DecidableEq

namespace SpanLiteral

variable {ι : Type*}

/-- Evaluate a literal on an assignment `x : ι → Bool`. -/
@[expose] def eval (x : ι → Bool) : SpanLiteral ι → Bool
  | pos i => x i
  | neg i => !x i

/-- Whether a literal is positive. -/
@[expose] def isPos : SpanLiteral ι → Bool
  | pos _ => true
  | neg _ => false

/-- Underlying variable index of a literal. -/
@[expose] def var : SpanLiteral ι → ι
  | pos i => i
  | neg i => i

/-- Negate a literal, exchanging positive and negative polarity. -/
@[expose] def negate : SpanLiteral ι → SpanLiteral ι
  | pos i => neg i
  | neg i => pos i

@[simp] theorem eval_pos (x : ι → Bool) (i : ι) : (pos i).eval x = x i := rfl

@[simp] theorem eval_neg (x : ι → Bool) (i : ι) : (neg i).eval x = !x i := rfl

@[simp] theorem isPos_pos (i : ι) : (pos i).isPos = true := rfl

@[simp] theorem isPos_neg (i : ι) : (neg i).isPos = false := rfl

@[simp] theorem eval_negate (x : ι → Bool) (ℓ : SpanLiteral ι) :
    ℓ.negate.eval x = !ℓ.eval x := by
  cases ℓ <;> simp [negate]

@[simp] theorem negate_negate (ℓ : SpanLiteral ι) : ℓ.negate.negate = ℓ := by
  cases ℓ <;> rfl

/-- Equivalence between `SpanLiteral ι` and `ι ⊕ ι`. -/
@[expose] def equivSum : SpanLiteral ι ≃ ι ⊕ ι where
  toFun
    | pos i => Sum.inl i
    | neg i => Sum.inr i
  invFun
    | Sum.inl i => pos i
    | Sum.inr i => neg i
  left_inv ℓ := by cases ℓ <;> rfl
  right_inv s := by cases s <;> rfl

instance [Fintype ι] : Fintype (SpanLiteral ι) :=
  Fintype.ofEquiv (ι ⊕ ι) equivSum.symm

/-- A literal with `isPos = true` is `pos ℓ.var`. -/
theorem eq_pos_of_isPos {ℓ : SpanLiteral ι} (h : ℓ.isPos = true) : ℓ = pos ℓ.var := by
  cases ℓ with
  | pos i => rfl
  | neg i => simp at h

end SpanLiteral

/-- A general span program over a field `K` on variable type `ι`: a matrix of `rows` rows and
`cols` columns, a literal labeling `label : Fin rows → SpanLiteral ι`, and a target row vector
`target : Fin cols → K`. The size of the span program is `rows`. -/
structure SpanProgram (K ι : Type*) where
  /-- Number of labeled rows (the size of the span program). -/
  rows : ℕ
  /-- Ambient vector-space dimension (number of columns). -/
  cols : ℕ
  /-- Matrix whose rows are vectors in `K^{cols}`. -/
  matrix : Matrix (Fin rows) (Fin cols) K
  /-- Literal label assigned to each row. -/
  label : Fin rows → SpanLiteral ι
  /-- Target row vector in `K^{cols}`. -/
  target : Fin cols → K

namespace SpanProgram

section Semantics

variable {K ι : Type*} [Field K]

/-- The `K`-linear span of all rows whose literal label evaluates to `true` on `x`. -/
def rowSpan (P : SpanProgram K ι) (x : ι → Bool) : Submodule K (Fin P.cols → K) :=
  Submodule.span K
    (Set.range fun r : {r : Fin P.rows // (P.label r).eval x = true} => P.matrix r.1)

/-- A span program `P` accepts `x` iff `P.target` lies in the span of the rows active on `x`. -/
def Accepts (P : SpanProgram K ι) (x : ι → Bool) : Prop :=
  P.target ∈ P.rowSpan x

/-- A span program `P` computes a Boolean function `f` iff it accepts exactly the `true` inputs of
`f`. -/
@[expose] def Computes (P : SpanProgram K ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, P.Accepts x ↔ f x = true

/-- A span program is monotone iff every row is labeled by a positive literal. -/
@[expose] def IsMonotone (P : SpanProgram K ι) : Prop :=
  ∀ r : Fin P.rows, (P.label r).isPos = true

/-- Acceptance of a monotone span program is monotone in the Boolean input. -/
theorem IsMonotone.accepts_mono {P : SpanProgram K ι} (hmono : P.IsMonotone) :
    Monotone P.Accepts := by
  intro x y hxy hx
  refine Submodule.span_mono ?_ hx
  rintro v ⟨⟨r, hr⟩, rfl⟩
  have hpos := SpanLiteral.eq_pos_of_isPos (hmono r)
  have hry : (P.label r).eval y = true := by
    rw [hpos, SpanLiteral.eval_pos] at hr ⊢
    exact Bool.eq_true_of_true_le (hr ▸ hxy (P.label r).var)
  exact ⟨⟨r, hry⟩, rfl⟩

/-- If a span program rejects some input `x`, then its target vector is nonzero. -/
theorem target_ne_zero_of_not_accepts {P : SpanProgram K ι} {x : ι → Bool}
    (hx : ¬ P.Accepts x) : P.target ≠ 0 := by
  intro h0
  exact hx (by rw [Accepts, h0]; exact Submodule.zero_mem _)

/-- Row-weight characterization: `P` accepts `x` iff there exists a weight vector
`w : Fin P.rows → K` vanishing on inactive rows such that `w ᵥ* P.matrix = P.target`. -/
theorem accepts_iff_exists_vecMul (P : SpanProgram K ι) (x : ι → Bool) :
    P.Accepts x ↔
      ∃ w : Fin P.rows → K,
        (∀ r, (P.label r).eval x = false → w r = 0) ∧ w ᵥ* P.matrix = P.target := by
  rw [Accepts, rowSpan, Submodule.mem_span_range_iff_exists_fun]
  let s : Finset (Fin P.rows) := Finset.univ.filter fun r => (P.label r).eval x = true
  have hs : ∀ r : Fin P.rows, r ∈ s ↔ (P.label r).eval x = true := by
    intro r; simp [s]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun r => if h : (P.label r).eval x = true then c ⟨r, h⟩ else 0, ?_, ?_⟩
    · intro r hr
      simp [hr]
    · ext j
      have hcj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcj
      rw [← hcj]
      change ∑ r : Fin P.rows,
          (if h : (P.label r).eval x = true then c ⟨r, h⟩ else 0) * P.matrix r j =
        ∑ r : {r : Fin P.rows // (P.label r).eval x = true}, c r * P.matrix r.1 j
      have hsub :
          ∑ r : {r : Fin P.rows // (P.label r).eval x = true}, c r * P.matrix r.1 j =
            ∑ r ∈ s, (if h : (P.label r).eval x = true then c ⟨r, h⟩ else 0) * P.matrix r j := by
        rw [Finset.sum_subtype s hs (fun r =>
          (if h : (P.label r).eval x = true then c ⟨r, h⟩ else 0) * P.matrix r j)]
        refine Finset.sum_congr rfl fun r _ => by simp [r.2]
      rw [hsub]
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun r _ hr => ?_
      have hnr : (P.label r).eval x ≠ true := mt (hs r).mpr hr
      simp [hnr]
  · rintro ⟨w, hw0, hwm⟩
    refine ⟨fun r => w r.1, ?_⟩
    ext j
    have hwmj := congrFun hwm j
    rw [← hwmj]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ r : {r : Fin P.rows // (P.label r).eval x = true}, w r.1 * P.matrix r.1 j =
      ∑ r : Fin P.rows, w r * P.matrix r j
    rw [← Finset.sum_subtype s hs (fun r => w r * P.matrix r j)]
    refine Finset.sum_subset (Finset.subset_univ s) fun r _ hr => ?_
    have hf : (P.label r).eval x = false := by
      cases h : (P.label r).eval x
      · rfl
      · exact absurd ((hs r).mpr h) hr
    simp [hw0 r hf]

/-- Sufficient certificate of rejection: a right-kernel vector `v` with `P.target ⬝ᵥ v = 1`
vanishing on all active rows of `x` witnesses `¬ P.Accepts x`. -/
theorem not_accepts_of_exists_nullVector (P : SpanProgram K ι) {x : ι → Bool}
    (v : Fin P.cols → K) (hv_target : P.target ⬝ᵥ v = 1)
    (hv_null : ∀ r, (P.label r).eval x = true → (P.matrix *ᵥ v) r = 0) :
    ¬ P.Accepts x := by
  intro hx
  obtain ⟨w, hw0, hwm⟩ := (P.accepts_iff_exists_vecMul x).mp hx
  have hzero : P.target ⬝ᵥ v = 0 := by
    rw [← hwm, ← Matrix.dotProduct_mulVec]
    refine Finset.sum_eq_zero fun r _ => ?_
    cases hr : (P.label r).eval x
    · rw [hw0 r hr, zero_mul]
    · rw [hv_null r hr, mul_zero]
  exact one_ne_zero (hv_target.symm.trans hzero)

/-- Dual characterization of rejection: `P` rejects `x` iff there exists a column vector `v` with
`P.target ⬝ᵥ v = 1` orthogonal to every row active on `x`. -/
theorem exists_nullVector_of_not_accepts (P : SpanProgram K ι) {x : ι → Bool}
    (hx : ¬ P.Accepts x) :
    ∃ v : Fin P.cols → K, P.target ⬝ᵥ v = 1 ∧
      ∀ r, (P.label r).eval x = true → (P.matrix *ᵥ v) r = 0 := by
  obtain ⟨φ, hφ_target, hφ_span⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hx (inferInstance : Module.Projective K _)
  let v : Fin P.cols → K := fun j => φ (Pi.single j 1) / φ P.target
  have hdot (u : Fin P.cols → K) : u ⬝ᵥ v = φ u / φ P.target := by
    have hu : φ u = ∑ j : Fin P.cols, u j * φ (Pi.single j 1) := by
      conv_lhs => rw [pi_eq_sum_univ' u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    simp only [dotProduct, v, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hu]
  refine ⟨v, ?_, fun r hr => ?_⟩
  · rw [hdot, div_self hφ_target]
  · have hφ_row : φ (P.matrix r) = 0 := by
      rw [← Submodule.mem_bot K, ← hφ_span]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
    change P.matrix r ⬝ᵥ v = 0
    rw [hdot, hφ_row, zero_div]

/-- Exact dual characterization of rejection. -/
theorem not_accepts_iff_exists_nullVector (P : SpanProgram K ι) (x : ι → Bool) :
    ¬ P.Accepts x ↔
      ∃ v : Fin P.cols → K, P.target ⬝ᵥ v = 1 ∧
        ∀ r, (P.label r).eval x = true → (P.matrix *ᵥ v) r = 0 :=
  ⟨P.exists_nullVector_of_not_accepts, fun ⟨v, hv1, hv0⟩ =>
    P.not_accepts_of_exists_nullVector v hv1 hv0⟩

end Semantics

/-! ### Canonicalizing a nonzero target vector to `e₁` -/

section Canonicalize

variable {K ι : Type*} [Field K]

/-- Explicit invertible matrix sending a vector `t : Fin (d + 1) → K` with `t 0 ≠ 0` to
`e₁ = Pi.single 0 1` under right multiplication. -/
@[expose] def targetElimMatrix {d : ℕ} (t : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun j k =>
    if j = 0 then
      if k = 0 then (t 0)⁻¹ else -(t k / t 0)
    else if j = k then 1 else 0

/-- Explicit inverse of `targetElimMatrix t`, whose top row is `t`. -/
private def targetElimMatrixInv {d : ℕ} (t : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun j k => if j = 0 then t k else if j = k then 1 else 0

private theorem targetElimMatrixInv_mul {d : ℕ} {t : Fin (d + 1) → K} (ht0 : t 0 ≠ 0) :
    targetElimMatrixInv t * targetElimMatrix t = 1 := by
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j' => ?_) j
  · refine Fin.cases ?_ (fun k' => ?_) k
    · simp [targetElimMatrixInv, targetElimMatrix, mul_inv_cancel₀ ht0]
    · simp only [targetElimMatrixInv, targetElimMatrix, Matrix.of_apply, ↓reduceIte,
        Fin.succ_ne_zero, Matrix.one_apply, (Fin.succ_ne_zero k').symm]
      have hsum :
          ∑ x : Fin d, t x.succ * (if x.succ = k'.succ then (1 : K) else 0) = t k'.succ := by
        rw [Finset.sum_eq_single k']
        · simp
        · intro b _ hb
          have hne : b.succ ≠ k'.succ := fun h => hb (Fin.succ_injective _ h)
          simp [hne]
        · intro hk'
          exact absurd (Finset.mem_univ k') hk'
      rw [hsum, mul_neg, mul_div_cancel₀ _ ht0, neg_add_cancel]
  · simp only [targetElimMatrixInv, targetElimMatrix, Matrix.of_apply, Fin.succ_ne_zero,
      ↓reduceIte, zero_mul, zero_add]
    rw [Finset.sum_eq_single j']
    · simp [Matrix.one_apply]
    · intro b _ hb
      have hne : j'.succ ≠ b.succ := fun h => hb (Fin.succ_injective _ h).symm
      simp [hne]
    · intro hj'
      exact absurd (Finset.mem_univ j') hj'

private theorem mul_targetElimMatrixInv {d : ℕ} {t : Fin (d + 1) → K} (ht0 : t 0 ≠ 0) :
    targetElimMatrix t * targetElimMatrixInv t = 1 := by
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j' => ?_) j
  · refine Fin.cases ?_ (fun k' => ?_) k
    · simp [targetElimMatrixInv, targetElimMatrix, inv_mul_cancel₀ ht0]
    · simp only [targetElimMatrixInv, targetElimMatrix, Matrix.of_apply, ↓reduceIte,
        Fin.succ_ne_zero, Matrix.one_apply, (Fin.succ_ne_zero k').symm]
      have hsum :
          ∑ x : Fin d, -(t x.succ / t 0) * (if x.succ = k'.succ then (1 : K) else 0) =
            -(t k'.succ / t 0) := by
        rw [Finset.sum_eq_single k']
        · simp
        · intro b _ hb
          have hne : b.succ ≠ k'.succ := fun h => hb (Fin.succ_injective _ h)
          simp [hne]
        · intro hk'
          exact absurd (Finset.mem_univ k') hk'
      rw [hsum, div_eq_inv_mul, add_neg_cancel]
  · simp only [targetElimMatrixInv, targetElimMatrix, Matrix.of_apply, Fin.succ_ne_zero,
      ↓reduceIte, zero_mul, zero_add]
    rw [Finset.sum_eq_single j']
    · simp [Matrix.one_apply]
    · intro b _ hb
      have hne : j'.succ ≠ b.succ := fun h => hb (Fin.succ_injective _ h).symm
      simp [hne]
    · intro hj'
      exact absurd (Finset.mem_univ j') hj'

private theorem vecMul_targetElimMatrix {d : ℕ} {t : Fin (d + 1) → K} (ht0 : t 0 ≠ 0) :
    t ᵥ* targetElimMatrix t = Pi.single 0 1 := by
  ext k
  have h0 : (targetElimMatrixInv t * targetElimMatrix t) 0 k =
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) 0 k :=
    congrFun (congrFun (targetElimMatrixInv_mul ht0) 0) k
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, targetElimMatrixInv,
    Matrix.one_apply, Pi.single_apply, eq_comm] using h0

/-- Canonicalize a span program with nonzero target to an equivalent span program of the same row
count and literal labels whose target is `e₁ = Pi.single 0 1`. -/
@[expose] noncomputable def canonicalize (P : SpanProgram K ι) (ht : P.target ≠ 0) :
    SpanProgram K ι :=
  let hne : ∃ j : Fin P.cols, P.target j ≠ 0 := Function.ne_iff.mp ht
  let j₀ : Fin P.cols := Classical.choose hne
  let hpos : 0 < P.cols := Fin.pos j₀
  let e : Fin P.cols ≃ Fin (P.cols - 1 + 1) := finCongr (Nat.sub_add_cancel hpos).symm
  let σ : Equiv.Perm (Fin (P.cols - 1 + 1)) := Equiv.swap 0 (e j₀)
  let t' : Fin (P.cols - 1 + 1) → K := fun c => P.target (e.symm (σ c))
  { rows := P.rows
    cols := P.cols - 1 + 1
    matrix := (Matrix.of fun r c => P.matrix r (e.symm (σ c))) * targetElimMatrix t'
    label := P.label
    target := Pi.single 0 1 }

@[simp] theorem canonicalize_rows (P : SpanProgram K ι) (ht : P.target ≠ 0) :
    (P.canonicalize ht).rows = P.rows := rfl

@[simp] theorem canonicalize_cols (P : SpanProgram K ι) (ht : P.target ≠ 0) :
    (P.canonicalize ht).cols = P.cols - 1 + 1 := rfl

@[simp] theorem canonicalize_label (P : SpanProgram K ι) (ht : P.target ≠ 0) :
    (P.canonicalize ht).label = P.label := rfl

@[simp] theorem canonicalize_target (P : SpanProgram K ι) (ht : P.target ≠ 0) :
    (P.canonicalize ht).target = (Pi.single 0 (1 : K) : Fin (P.cols - 1 + 1) → K) := rfl

/-- Canonicalizing a nonzero target preserves acceptance on every input. -/
theorem accepts_canonicalize (P : SpanProgram K ι) (ht : P.target ≠ 0) (x : ι → Bool) :
    (P.canonicalize ht).Accepts x ↔ P.Accepts x := by
  let hne : ∃ j : Fin P.cols, P.target j ≠ 0 := Function.ne_iff.mp ht
  let j₀ : Fin P.cols := Classical.choose hne
  have hj₀ : P.target j₀ ≠ 0 := Classical.choose_spec hne
  let hpos : 0 < P.cols := Fin.pos j₀
  let e : Fin P.cols ≃ Fin (P.cols - 1 + 1) := finCongr (Nat.sub_add_cancel hpos).symm
  let σ : Equiv.Perm (Fin (P.cols - 1 + 1)) := Equiv.swap 0 (e j₀)
  let perm : Fin (P.cols - 1 + 1) ≃ Fin P.cols := σ.trans e.symm
  let t' : Fin (P.cols - 1 + 1) → K := fun c => P.target (perm c)
  have ht0 : t' 0 ≠ 0 := by
    change P.target (e.symm (σ 0)) ≠ 0
    simp [σ, hj₀]
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  dsimp only [canonicalize]
  let A : Matrix (Fin P.rows) (Fin (P.cols - 1 + 1)) K :=
    Matrix.of fun r c => P.matrix r (perm c)
  refine ⟨fun ⟨w, hw0, hwm⟩ => ⟨w, hw0, ?_⟩, fun ⟨w, hw0, hwm⟩ => ⟨w, hw0, ?_⟩⟩
  · have hwm' : w ᵥ* (A * targetElimMatrix t') = Pi.single 0 1 := hwm
    have h1 : w ᵥ* A = t' := by
      have hmul := congrArg (· ᵥ* targetElimMatrixInv t') hwm'
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        mul_targetElimMatrixInv ht0, Matrix.vecMul_one, Matrix.single_one_vecMul] at hmul
      exact hmul
    ext j
    have h2 := congrFun h1 (perm.symm j)
    simpa [A, t', Matrix.vecMul, dotProduct] using h2
  · change w ᵥ* (A * targetElimMatrix t') = Pi.single 0 1
    rw [← Matrix.vecMul_vecMul]
    have h1 : w ᵥ* A = t' := by
      ext c
      have h2 := congrFun hwm (perm c)
      simpa [A, t', Matrix.vecMul, dotProduct] using h2
    rw [h1, vecMul_targetElimMatrix ht0]

end Canonicalize

end SpanProgram

/-! ### Bridge between `MonotoneSpanProgram` and `SpanProgram` -/

namespace MonotoneSpanProgram

section SizeAndBridge

variable {K Party : Type*} [Field K]

/-- Total number of rows (size) of a party-indexed monotone span program. -/
@[expose] def size [Fintype Party] (P : MonotoneSpanProgram K Party) : ℕ :=
  ∑ i : Party, P.rowDim i

/-- The support coalition `{i | x i = true}` of a Boolean assignment `x : Party → Bool`. -/
@[expose] def bitSupport [Fintype Party] (x : Party → Bool) : Finset Party :=
  Finset.univ.filter fun i => x i = true

@[simp] theorem mem_bitSupport [Fintype Party] (x : Party → Bool) (i : Party) :
    i ∈ bitSupport x ↔ x i = true := by
  simp [bitSupport]

/-- Convert a `MonotoneSpanProgram K Party` into a literal-labeled monotone `SpanProgram K Party`
of the same size. -/
@[expose] noncomputable def toSpanProgram [Fintype Party] (P : MonotoneSpanProgram K Party) :
    SpanProgram K Party :=
  let e : ((i : Party) × Fin (P.rowDim i)) ≃ Fin P.size :=
    (Fintype.equivFin _).trans (finCongr (by simp [size, Fintype.card_sigma]))
  { rows := P.size
    cols := P.tailDim + 1
    matrix := Matrix.of fun r c => P.matrix (e.symm r).1 (e.symm r).2 c
    label := fun r => SpanLiteral.pos (e.symm r).1
    target := P.target }

@[simp] theorem toSpanProgram_rows [Fintype Party] (P : MonotoneSpanProgram K Party) :
    P.toSpanProgram.rows = P.size := rfl

theorem toSpanProgram_isMonotone [Fintype Party] (P : MonotoneSpanProgram K Party) :
    P.toSpanProgram.IsMonotone := fun _ => rfl

/-- `P.toSpanProgram` accepts `x` iff `P` accepts the support coalition `bitSupport x`. -/
theorem accepts_toSpanProgram [Fintype Party] (P : MonotoneSpanProgram K Party)
    (x : Party → Bool) :
    P.toSpanProgram.Accepts x ↔ P.Accepts (bitSupport x) := by
  classical
  let e : ((i : Party) × Fin (P.rowDim i)) ≃ Fin P.size :=
    (Fintype.equivFin _).trans (finCongr (by simp [size, Fintype.card_sigma]))
  rw [SpanProgram.accepts_iff_exists_vecMul, P.accepts_iff_exists_vecMul]
  dsimp only [toSpanProgram]
  constructor
  · rintro ⟨w, hw0, hwm⟩
    refine ⟨fun i r => w (e ⟨i.1, r⟩), ?_⟩
    ext c
    have hwc := congrFun hwm c
    rw [← hwc]
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
    change (∑ i : bitSupport x, ∑ r : Fin (P.rowDim i.1), w (e ⟨i.1, r⟩) * P.matrix i.1 r c) =
      ∑ r : Fin P.size, w r * P.matrix (e.symm r).1 (e.symm r).2 c
    rw [← e.sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_coe_sort (bitSupport x)
      (fun i => ∑ r : Fin (P.rowDim i), w (e ⟨i, r⟩) * P.matrix i r c)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans ?_
    · simp only [mem_bitSupport, Bool.not_eq_true] at hi
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : w (e ⟨i, r⟩) = 0 := hw0 (e ⟨i, r⟩) (by
        change x (e.symm (e ⟨i, r⟩)).1 = false
        simp [hi])
      simp [h0]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rw [e.symm_apply_apply]
  · rintro ⟨w, hw⟩
    refine ⟨fun r => if h : (e.symm r).1 ∈ bitSupport x then w ⟨(e.symm r).1, h⟩ (e.symm r).2
      else 0, ?_, ?_⟩
    · intro r hr
      change x (e.symm r).1 = false at hr
      have hx : (e.symm r).1 ∉ bitSupport x := by simp [hr]
      simp [hx]
    · ext c
      have hwc := congrFun hw c
      rw [← hwc]
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
      change (∑ r : Fin P.size,
          (if h : (e.symm r).1 ∈ bitSupport x then w ⟨(e.symm r).1, h⟩ (e.symm r).2 else 0) *
            P.matrix (e.symm r).1 (e.symm r).2 c) =
        ∑ i : bitSupport x, ∑ r : Fin (P.rowDim i.1), w i r * P.matrix i.1 r c
      rw [← e.sum_comp, Fintype.sum_sigma]
      have h1 :
          (∑ i : Party, ∑ r : Fin (P.rowDim i),
              (if h : (e.symm (e ⟨i, r⟩)).1 ∈ bitSupport x then
                w ⟨(e.symm (e ⟨i, r⟩)).1, h⟩ (e.symm (e ⟨i, r⟩)).2 else 0) *
                P.matrix (e.symm (e ⟨i, r⟩)).1 (e.symm (e ⟨i, r⟩)).2 c) =
            ∑ i : Party, ∑ r : Fin (P.rowDim i),
              (if h : i ∈ bitSupport x then w ⟨i, h⟩ r else 0) * P.matrix i r c := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
        rw [e.symm_apply_apply]
      rw [h1]
      symm
      have hL :
          (∑ i : bitSupport x, ∑ r : Fin (P.rowDim i.1), w i r * P.matrix i.1 r c) =
            ∑ i ∈ bitSupport x, ∑ r : Fin (P.rowDim i),
              (if h : i ∈ bitSupport x then w ⟨i, h⟩ r else 0) * P.matrix i r c := by
        rw [← Finset.sum_coe_sort (bitSupport x)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by simp [i.2]
      rw [hL]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      refine Finset.sum_eq_zero fun r _ => by simp [hi]

end SizeAndBridge

end MonotoneSpanProgram

namespace SpanProgram

section ToMonotone

variable {K ι : Type*} [Field K]

/-- Convert a literal-labeled monotone span program with nonzero target into a party-indexed
`MonotoneSpanProgram K ι` of the exact same size. -/
@[expose] noncomputable def toMonotoneSpanProgram [DecidableEq ι] (P : SpanProgram K ι)
    (_hmono : P.IsMonotone) (ht : P.target ≠ 0) : MonotoneSpanProgram K ι :=
  let Q := P.canonicalize ht
  let rowsOf (i : ι) : Finset (Fin P.rows) := Finset.univ.filter fun r => P.label r = .pos i
  { tailDim := P.cols - 1
    rowDim := fun i => (rowsOf i).card
    matrix := fun i => Matrix.of fun r c =>
      Q.matrix ((rowsOf i).equivFin.symm r).1 c }

/-- `toMonotoneSpanProgram` preserves the total row count. -/
theorem size_toMonotoneSpanProgram [Fintype ι] [DecidableEq ι] (P : SpanProgram K ι)
    (hmono : P.IsMonotone) (ht : P.target ≠ 0) :
    (P.toMonotoneSpanProgram hmono ht).size = P.rows := by
  dsimp only [MonotoneSpanProgram.size, toMonotoneSpanProgram]
  have hpart :
      ∑ i : ι, (Finset.univ.filter fun r : Fin P.rows => P.label r = .pos i).card =
        (Finset.univ : Finset (Fin P.rows)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨(P.label r).var, SpanLiteral.eq_pos_of_isPos (hmono r)⟩
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hri hrj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hri hrj
      exact hij (SpanLiteral.pos.inj (hri.symm.trans hrj))
  simpa using hpart

/-- `toMonotoneSpanProgram` accepts `bitSupport x` iff `P` accepts `x`. -/
theorem accepts_toMonotoneSpanProgram [Fintype ι] [DecidableEq ι] (P : SpanProgram K ι)
    (hmono : P.IsMonotone) (ht : P.target ≠ 0) (x : ι → Bool) :
    (P.toMonotoneSpanProgram hmono ht).Accepts (MonotoneSpanProgram.bitSupport x) ↔
      P.Accepts x := by
  rw [← P.accepts_canonicalize ht x]
  let Q := P.canonicalize ht
  let rowsOf (i : ι) : Finset (Fin P.rows) := Finset.univ.filter fun r => P.label r = .pos i
  have hbi : (Finset.univ : Finset (Fin P.rows)) = Finset.univ.biUnion rowsOf := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, rowsOf, Finset.mem_filter, true_iff]
    exact ⟨(P.label r).var, SpanLiteral.eq_pos_of_isPos (hmono r)⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) rowsOf := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hri hrj
    exact hij (SpanLiteral.pos.inj (hri.symm.trans hrj))
  let Mq : Fin P.rows → Fin (P.cols - 1 + 1) → K := fun r c => Q.matrix r c
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul, Q.accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    let w' : (i : MonotoneSpanProgram.bitSupport x) → Fin (rowsOf i.1).card → K := w
    have hmem (r : Fin P.rows) : r ∈ rowsOf (P.label r).var :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, SpanLiteral.eq_pos_of_isPos (hmono r)⟩
    refine ⟨fun r => if h : (P.label r).var ∈ MonotoneSpanProgram.bitSupport x then
      w' ⟨(P.label r).var, h⟩ ((rowsOf (P.label r).var).equivFin ⟨r, hmem r⟩)
      else 0, ?_, ?_⟩
    · intro r hr
      have hpos := SpanLiteral.eq_pos_of_isPos (hmono r)
      change (P.label r).eval x = false at hr
      rw [hpos, SpanLiteral.eval_pos] at hr
      have hx : (P.label r).var ∉ MonotoneSpanProgram.bitSupport x := by simp [hr]
      simp [hx]
    · ext c
      let c0 : Fin (P.cols - 1 + 1) := c
      let c' : Fin ((P.toMonotoneSpanProgram hmono ht).tailDim + 1) := c
      have hwc :
          (∑ i : MonotoneSpanProgram.bitSupport x,
              ∑ k : Fin (rowsOf i.1).card, w' i k * Mq ((rowsOf i.1).equivFin.symm k).1 c0) =
            (P.canonicalize ht).target c := by
        have h := congrFun hw c'
        rw [Finset.sum_apply] at h
        exact h
      rw [← hwc]
      change (∑ r : Fin P.rows,
          (if h : (P.label r).var ∈ MonotoneSpanProgram.bitSupport x then
            w' ⟨(P.label r).var, h⟩ ((rowsOf (P.label r).var).equivFin ⟨r, hmem r⟩)
            else 0) * Mq r c0) =
        ∑ i : MonotoneSpanProgram.bitSupport x,
          ∑ k : Fin (rowsOf i.1).card, w' i k * Mq ((rowsOf i.1).equivFin.symm k).1 c0
      conv_lhs => rw [hbi, Finset.sum_biUnion (fun i _ j _ hij => hdisj trivial trivial hij)]
      have hR :
          (∑ i : MonotoneSpanProgram.bitSupport x,
              ∑ k : Fin (rowsOf i.1).card, w' i k * Mq ((rowsOf i.1).equivFin.symm k).1 c0) =
            ∑ i ∈ MonotoneSpanProgram.bitSupport x,
              ∑ r ∈ rowsOf i,
                (if h : (P.label r).var ∈ MonotoneSpanProgram.bitSupport x then
                  w' ⟨(P.label r).var, h⟩ ((rowsOf (P.label r).var).equivFin ⟨r, hmem r⟩)
                  else 0) * Mq r c0 := by
        rw [← Finset.sum_coe_sort (MonotoneSpanProgram.bitSupport x)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort (rowsOf i.1),
          ← Equiv.sum_comp (rowsOf i.1).equivFin.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        let r : rowsOf i.1 := (rowsOf i.1).equivFin.symm k
        have hr : P.label r.1 = .pos i.1 := (Finset.mem_filter.mp r.2).2
        have hvar : (P.label r.1).var = i.1 := by rw [hr]; rfl
        have hval : ∀ (j : ι) (_hj : j = i.1) (hm : r.1 ∈ rowsOf j),
            (if h : j ∈ MonotoneSpanProgram.bitSupport x then
              w' ⟨j, h⟩ ((rowsOf j).equivFin ⟨r.1, hm⟩) else 0) =
              w' i ((rowsOf i.1).equivFin r) := by
          rintro _ rfl hm
          simp [i.2]
        rw [hval _ hvar (hmem r.1)]
        simp [r]
      rw [hR]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hvar : (P.label r).var = i := by rw [hr]; rfl
      simp [hvar, hi]
  · rintro ⟨w, hw0, hwm⟩
    let w' : Fin P.rows → K := w
    refine ⟨fun i k => w' ((rowsOf i.1).equivFin.symm k).1, ?_⟩
    ext c
    let c' : Fin (P.cols - 1 + 1) := c
    have hwc : ∑ r : Fin P.rows, w' r * Mq r c' =
        (P.toMonotoneSpanProgram hmono ht).target c := congrFun hwm c'
    rw [Finset.sum_apply, ← hwc]
    change (∑ i : MonotoneSpanProgram.bitSupport x,
        ∑ k : Fin (rowsOf i.1).card,
          w' ((rowsOf i.1).equivFin.symm k).1 * Mq ((rowsOf i.1).equivFin.symm k).1 c') =
      ∑ r : Fin P.rows, w' r * Mq r c'
    conv_rhs => rw [hbi, Finset.sum_biUnion (fun i _ j _ hij => hdisj trivial trivial hij)]
    rw [Finset.sum_coe_sort (MonotoneSpanProgram.bitSupport x)
      (fun i => ∑ k : Fin (rowsOf i).card,
        w' ((rowsOf i).equivFin.symm k).1 * Mq ((rowsOf i).equivFin.symm k).1 c')]
    have hinner :
        (∑ i ∈ MonotoneSpanProgram.bitSupport x,
            ∑ k : Fin (rowsOf i).card,
              w' ((rowsOf i).equivFin.symm k).1 * Mq ((rowsOf i).equivFin.symm k).1 c') =
          ∑ i ∈ MonotoneSpanProgram.bitSupport x, ∑ r ∈ rowsOf i, w' r * Mq r c' := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Equiv.sum_comp (rowsOf i).equivFin.symm (fun r : rowsOf i => w' r.1 * Mq r.1 c'),
        Finset.sum_coe_sort (rowsOf i) (fun r => w' r * Mq r c')]
    rw [hinner]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [MonotoneSpanProgram.mem_bitSupport, Bool.not_eq_true] at hi
    have hev : (Q.label r).eval x = false := by
      change (P.label r).eval x = false
      rw [hr]; exact hi
    have hw0' : w' r = 0 := hw0 r hev
    rw [hw0', zero_mul]

end ToMonotone

end SpanProgram

/-! ### Equivalence between monotone span programs and linear secret sharing -/

/-- A linear secret-sharing map over a field `K` on parties `Party`: given a secret in `K` and
randomness in `K^{randDim}`, each party `i` receives a `K`-linear function of `(secret, r)` of
dimension `shareDim i`. -/
structure LinearSharing (K Party : Type*) [Field K] where
  /-- Number of random field elements sampled by the dealer. -/
  randDim : ℕ
  /-- Number of field elements received by each party. -/
  shareDim : Party → ℕ
  /-- Linear sharing map for each party `i`. -/
  share : (i : Party) → (K × (Fin randDim → K)) →ₗ[K] (Fin (shareDim i) → K)

namespace LinearSharing

variable {K Party : Type*} [Field K]

/-- Total share dimension across all parties. -/
@[expose] def totalShareDim [Fintype Party] (L : LinearSharing K Party) : ℕ :=
  ∑ i : Party, L.shareDim i

/-- Extract the canonical `MonotoneSpanProgram K Party` representing the linear sharing map `L`. -/
@[expose] def toMonotoneSpanProgram (L : LinearSharing K Party) :
    MonotoneSpanProgram K Party where
  tailDim := L.randDim
  rowDim := L.shareDim
  matrix i := Matrix.of fun r j =>
    Fin.cases (L.share i (1, 0) r) (fun k => L.share i (0, Pi.single k 1) r) j

/-- The extracted monotone span program has the exact same total row count as `L.totalShareDim`. -/
@[simp] theorem size_toMonotoneSpanProgram [Fintype Party] (L : LinearSharing K Party) :
    L.toMonotoneSpanProgram.size = L.totalShareDim := rfl

/-- Evaluating `linearShare` on `L.toMonotoneSpanProgram` recovers `L.share` identically. -/
theorem linearShare_toMonotoneSpanProgram (L : LinearSharing K Party)
    (k : Fin L.randDim → K) (secret : K) (i : Party) :
    linearShare L.toMonotoneSpanProgram k secret i = L.share i (secret, k) := by
  ext r
  dsimp only [toMonotoneSpanProgram] at r
  have hdecomp :
      (secret, k) = secret • ((1 : K), (0 : Fin L.randDim → K)) +
        ∑ j : Fin L.randDim, k j • ((0 : K), Pi.single j (1 : K)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hlin :
      L.share i (secret, k) r =
        secret * L.share i (1, 0) r +
          ∑ j : Fin L.randDim, k j * L.share i (0, Pi.single j 1) r := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_sum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_smul]
  rw [hlin]
  change ∑ j : Fin (L.randDim + 1),
      Fin.cases (L.share i (1, 0) r) (fun m => L.share i (0, Pi.single m 1) r) j *
        Fin.cons (α := fun _ => K) secret k j = _
  rw [Fin.sum_univ_succ]
  simp [mul_comm]

/-- Algebraic realization of an access structure `A` by a linear sharing map `L` over any field
`K`: authorized coalitions have a deterministic (not necessarily linear) reconstruction map, and
for unauthorized coalitions every view achievable for one secret is achievable for any other. -/
@[expose] def Realizes (L : LinearSharing K Party) (A : AccessStructure Party) : Prop :=
  (∀ s : Finset Party, A.authorized s →
    ∃ rec : ((i : s) → Fin (L.shareDim i.1) → K) → K,
      ∀ secret r, rec (fun i => L.share i.1 (secret, r)) = secret) ∧
  (∀ s : Finset Party, ¬ A.authorized s →
    ∀ secret₀ secret₁ r₀, ∃ r₁, ∀ i ∈ s, L.share i (secret₁, r₁) = L.share i (secret₀, r₀))

/-- A linear sharing map `L` realizes `A` iff its extracted monotone span program recognizes `A`. -/
theorem realizes_iff_accessStructure_eq (L : LinearSharing K Party) (A : AccessStructure Party) :
    L.Realizes A ↔ L.toMonotoneSpanProgram.accessStructure = A := by
  constructor
  · rintro ⟨hcorr, hpriv⟩
    ext s
    change L.toMonotoneSpanProgram.Accepts s ↔ A.authorized s
    constructor
    · intro hacc
      by_contra hnot
      obtain ⟨r₁, hr₁⟩ := hpriv s hnot 0 1 0
      obtain ⟨w, hw⟩ := (L.toMonotoneSpanProgram.accepts_iff_exists_vecMul s).mp hacc
      have h0 := sum_dotProduct_linearShare_eq_secret L.toMonotoneSpanProgram 0 0 w hw
      have h1 := sum_dotProduct_linearShare_eq_secret L.toMonotoneSpanProgram r₁ 1 w hw
      have heq :
          ∑ i : s, dotProduct (w i) (linearShare L.toMonotoneSpanProgram r₁ 1 i.1) =
            ∑ i : s, dotProduct (w i) (linearShare L.toMonotoneSpanProgram 0 0 i.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hli : linearShare L.toMonotoneSpanProgram r₁ 1 i.1 =
            linearShare L.toMonotoneSpanProgram 0 0 i.1 :=
          (L.linearShare_toMonotoneSpanProgram r₁ 1 i.1).trans
            ((hr₁ i.1 i.2).trans (L.linearShare_toMonotoneSpanProgram 0 0 i.1).symm)
        rw [hli]
      exact zero_ne_one (h0.symm.trans (heq.symm.trans h1))
    · intro hauth
      by_contra hnot
      obtain ⟨v, hv0, hv_null⟩ := L.toMonotoneSpanProgram.exists_nullVector_of_not_accepts hnot
      obtain ⟨rec, hrec⟩ := hcorr s hauth
      let r₁ : Fin L.toMonotoneSpanProgram.tailDim → K := Fin.tail v
      have hv_eq : Fin.cons (α := fun _ => K) (1 : K) r₁ = v := by
        ext j
        refine Fin.cases ?_ (fun k => rfl) j
        exact hv0.symm
      have hsame :
          (fun i : s => L.share i.1 (1, r₁)) = (fun i : s => L.share i.1 (0, 0)) := by
        funext i
        rw [← L.linearShare_toMonotoneSpanProgram r₁ 1 i.1,
          ← L.linearShare_toMonotoneSpanProgram 0 0 i.1]
        have h1eq : linearShare L.toMonotoneSpanProgram r₁ 1 i.1 =
            L.toMonotoneSpanProgram.matrix i.1 *ᵥ v := by
          change L.toMonotoneSpanProgram.matrix i.1 *ᵥ Fin.cons (α := fun _ => K) (1 : K) r₁ = _
          rw [hv_eq]
        have h0eq : linearShare L.toMonotoneSpanProgram 0 0 i.1 = 0 := by
          change L.toMonotoneSpanProgram.matrix i.1 *ᵥ
            Fin.cons (α := fun _ => K) (0 : K) (0 : Fin L.toMonotoneSpanProgram.tailDim → K) = 0
          have hzero :
              Fin.cons (α := fun _ => K) (0 : K) (0 : Fin L.toMonotoneSpanProgram.tailDim → K) =
                0 := by
            ext j
            refine Fin.cases rfl (fun _ => rfl) j
          rw [hzero, Matrix.mulVec_zero]
        exact h1eq.trans ((hv_null i.1 i.2).trans h0eq.symm)
      have h0 := hrec 0 0
      have h1 := hrec 1 r₁
      rw [hsame, h0] at h1
      exact zero_ne_one h1
  · intro hA
    rw [← hA]
    refine ⟨fun s hs => ?_, fun s hs secret₀ secret₁ r₀ => ?_⟩
    · refine ⟨linearReconstruct L.toMonotoneSpanProgram s, fun secret r => ?_⟩
      have hview : (fun i : s => L.share i.1 (secret, r)) =
          (fun i : s => linearShare L.toMonotoneSpanProgram r secret i.1) := by
        funext i
        exact (L.linearShare_toMonotoneSpanProgram r secret i.1).symm
      rw [hview]
      exact linearReconstruct_linearShare L.toMonotoneSpanProgram r secret hs
    · obtain ⟨v, hv0, hv_null⟩ := L.toMonotoneSpanProgram.exists_nullVector_of_not_accepts hs
      let r₁ : Fin L.randDim → K := fun k => r₀ k + (secret₁ - secret₀) * v k.succ
      let r₀' : Fin L.toMonotoneSpanProgram.tailDim → K := r₀
      let r₁' : Fin L.toMonotoneSpanProgram.tailDim → K := r₁
      refine ⟨r₁, fun i hi => ?_⟩
      rw [← L.linearShare_toMonotoneSpanProgram r₁ secret₁ i,
        ← L.linearShare_toMonotoneSpanProgram r₀ secret₀ i]
      have hcons :
          Fin.cons (α := fun _ => K) secret₁ r₁' =
            Fin.cons (α := fun _ => K) secret₀ r₀' + (secret₁ - secret₀) • v := by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, mul_one,
            add_sub_cancel]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.cons_succ, Fin.cons_succ]
          rfl
      change L.toMonotoneSpanProgram.matrix i *ᵥ Fin.cons (α := fun _ => K) secret₁ r₁' =
        L.toMonotoneSpanProgram.matrix i *ᵥ Fin.cons (α := fun _ => K) secret₀ r₀'
      rw [hcons, Matrix.mulVec_add, Matrix.mulVec_smul, hv_null i hi, smul_zero, add_zero]

/-- Build the linear sharing map of a `MonotoneSpanProgram`. -/
@[expose] def ofMonotoneSpanProgram (P : MonotoneSpanProgram K Party) :
    LinearSharing K Party where
  randDim := P.tailDim
  shareDim := P.rowDim
  share i :=
    { toFun := fun p => linearShare P p.2 p.1 i
      map_add' := fun p q => linearShare_add P p.2 q.2 p.1 q.1 i
      map_smul' := fun c p => linearShare_smul P c p.2 p.1 i }

@[simp] theorem toMonotoneSpanProgram_ofMonotoneSpanProgram (P : MonotoneSpanProgram K Party) :
    (ofMonotoneSpanProgram P).toMonotoneSpanProgram = P := by
  cases P with
  | mk tailDim rowDim matrix =>
    dsimp only [ofMonotoneSpanProgram, toMonotoneSpanProgram]
    congr 1
    funext i
    ext r j
    change Fin.cases (linearShare ⟨tailDim, rowDim, matrix⟩ 0 1 i r)
        (fun k => linearShare ⟨tailDim, rowDim, matrix⟩ (Pi.single k 1) 0 i r) j =
      matrix i r j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cases_zero, linearShare, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_one, mul_zero, Finset.sum_const_zero,
        add_zero]
    · simp only [Fin.cases_succ, linearShare, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro hk
        exact absurd (Finset.mem_univ k) hk

end LinearSharing

/-- **Algebraic LSSS–MSP equivalence (over any field `K`):** an access structure `A` has a linear
secret-sharing scheme of total share dimension `m` iff `A` is recognized by a monotone span program
of size `m`. -/
theorem exists_linearSharing_iff_exists_monotoneSpanProgram {K Party : Type*} [Field K]
    [Fintype Party] (A : AccessStructure Party) (m : ℕ) :
    (∃ L : LinearSharing K Party, L.Realizes A ∧ L.totalShareDim = m) ↔
      (∃ P : MonotoneSpanProgram K Party, P.accessStructure = A ∧ P.size = m) := by
  constructor
  · rintro ⟨L, hL, hm⟩
    exact ⟨L.toMonotoneSpanProgram, (L.realizes_iff_accessStructure_eq A).mp hL, hm⟩
  · rintro ⟨P, hP, hm⟩
    refine ⟨LinearSharing.ofMonotoneSpanProgram P, ?_, hm⟩
    rw [LinearSharing.realizes_iff_accessStructure_eq,
      LinearSharing.toMonotoneSpanProgram_ofMonotoneSpanProgram]
    exact hP

/-- **Distributional LSSS–MSP equivalence (over any finite field `K`):** an access structure `A` is
realized by an `AccessScheme` with uniform randomness, a `K`-linear sharing map, and total share
dimension `m` iff `A` is recognized by a `MonotoneSpanProgram` of size `m`. No linearity assumption
is required on the scheme's reconstruction function. -/
theorem linearAccessScheme_iff_monotoneSpanProgram_finite {K Party : Type*} [Field K] [Fintype K]
    [Fintype Party] (A : AccessStructure Party) (m : ℕ) :
    (∃ (randDim : ℕ) (shareDim : Party → ℕ)
      (S : AccessScheme K (Fin randDim → K) Party (fun i => Fin (shareDim i) → K)),
      S.access = A ∧
      uniformOfFintype (Fin randDim → K) ∈ S.sources ∧
      (∀ i, IsLinearMap K (fun p : K × (Fin randDim → K) => S.share p.2 p.1 i)) ∧
      ∑ i : Party, shareDim i = m) ↔
    (∃ P : MonotoneSpanProgram K Party, P.accessStructure = A ∧ P.size = m) := by
  constructor
  · rintro ⟨randDim, shareDim, S, hAcc, hUnif, hLin, hm⟩
    let L : LinearSharing K Party :=
      { randDim := randDim
        shareDim := shareDim
        share := fun i => (hLin i).mk' _ }
    refine ⟨L.toMonotoneSpanProgram, ?_, hm⟩
    rw [← L.realizes_iff_accessStructure_eq]
    refine ⟨fun s hs => ?_, fun s hs secret₀ secret₁ r₀ => ?_⟩
    · refine ⟨S.reconstruct s, fun secret r => ?_⟩
      exact S.correct r secret s (hAcc.symm ▸ hs)
    · have hind := S.view_indist _ hUnif s (hAcc.symm ▸ hs) secret₀ secret₁
      let v₀ : (i : s) → Fin (shareDim i.1) → K := fun i => S.share r₀ secret₀ i.1
      have hsupp₀ : v₀ ∈ (AccessStructure.viewDistOf (uniformOfFintype (Fin randDim → K))
          S.share s secret₀).support := by
        rw [AccessStructure.viewDistOf, PMF.mem_support_map_iff]
        exact ⟨r₀, by simp [uniformOfFintype_apply], rfl⟩
      rw [hind, AccessStructure.viewDistOf, PMF.mem_support_map_iff] at hsupp₀
      obtain ⟨r₁, _, hr₁⟩ := hsupp₀
      refine ⟨r₁, fun i hi => ?_⟩
      exact congrFun hr₁ ⟨i, hi⟩
  · rintro ⟨P, hP, hm⟩
    refine ⟨P.tailDim, P.rowDim, linearUniformAccessScheme P, hP, Set.mem_singleton _,
      fun i => ⟨fun p q => linearShare_add P p.2 q.2 p.1 q.1 i,
        fun c p => linearShare_smul P c p.2 p.1 i⟩, hm⟩

/-! ### Algebra of monotone span programs and Vandermonde threshold programs -/

namespace MonotoneSpanProgram

section Algebra

variable {K Party : Type*} [Field K]

/-- The zero-row monotone span program accepting no coalition. -/
@[expose] def falseProgram : MonotoneSpanProgram K Party where
  tailDim := 0
  rowDim := fun _ => 0
  matrix := fun _ => 0

@[simp] theorem size_falseProgram [Fintype Party] :
    (falseProgram : MonotoneSpanProgram K Party).size = 0 := by
  simp [size, falseProgram]

theorem not_accepts_falseProgram (s : Finset Party) :
    ¬ (falseProgram : MonotoneSpanProgram K Party).Accepts s := by
  refine (falseProgram : MonotoneSpanProgram K Party).not_accepts_of_exists_nullVector
    (Pi.single 0 1) (by simp) fun i _ => ?_
  ext r
  exact Fin.elim0 r

/-- Single-variable monotone span program accepting `s` iff `i ∈ s`, of size `1`. -/
@[expose] def single [DecidableEq Party] (i : Party) : MonotoneSpanProgram K Party where
  tailDim := 0
  rowDim := fun j => if j = i then 1 else 0
  matrix := fun _ => Matrix.of fun _ _ => 1

@[simp] theorem size_single [Fintype Party] [DecidableEq Party] (i : Party) :
    (single (K := K) i).size = 1 := by
  simp [size, single]

theorem accepts_single [DecidableEq Party] (i : Party) (s : Finset Party) :
    (single (K := K) i).Accepts s ↔ i ∈ s := by
  constructor
  · intro hacc
    by_contra hi
    refine (single (K := K) i).not_accepts_of_exists_nullVector (Pi.single 0 1) (by simp)
      (fun j hj => ?_) hacc
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    ext r
    have hr0 : (single (K := K) i).rowDim j = 0 := by simp [single, hne]
    exact Fin.elim0 (hr0 ▸ r)
  · intro hi
    rw [accepts_iff_exists_vecMul]
    refine ⟨fun j _ => if j.1 = i then 1 else 0, ?_⟩
    ext c
    fin_cases c
    simp only [Finset.sum_apply, target]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : s)]
    · change (∑ _r : Fin (if i = i then 1 else 0), (if i = i then (1 : K) else 0) * 1) = 1
      simp
    · intro j _ hj
      have hne : j.1 ≠ i := fun h => hj (Subtype.ext h)
      simp [single, hne, Matrix.vecMul, dotProduct]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨i, hi⟩ : s)) hmem

/-- Disjunction of two monotone span programs: `P.or Q` shares column `0` and separates auxiliary
columns, accepting `s` iff `P.Accepts s ∨ Q.Accepts s` with size `P.size + Q.size`. -/
@[expose] def or (P Q : MonotoneSpanProgram K Party) : MonotoneSpanProgram K Party where
  tailDim := P.tailDim + Q.tailDim
  rowDim := fun i => P.rowDim i + Q.rowDim i
  matrix := fun i => Matrix.of fun r c =>
    Fin.addCases
      (fun rP => Fin.cases (P.matrix i rP 0)
        (fun cTail => Fin.addCases (fun cP => P.matrix i rP cP.succ) (fun _ => 0) cTail) c)
      (fun rQ => Fin.cases (Q.matrix i rQ 0)
        (fun cTail => Fin.addCases (fun _ => 0) (fun cQ => Q.matrix i rQ cQ.succ) cTail) c)
      r

@[simp] theorem size_or [Fintype Party] (P Q : MonotoneSpanProgram K Party) :
    (P.or Q).size = P.size + Q.size := by
  simp [size, or, Finset.sum_add_distrib]

/-- Disjunction of monotone span programs computes the union of their accepted coalitions. -/
theorem accepts_or (P Q : MonotoneSpanProgram K Party) (s : Finset Party) :
    (P.or Q).Accepts s ↔ P.Accepts s ∨ Q.Accepts s := by
  let mat (i : Party) (r : Fin (P.rowDim i + Q.rowDim i))
      (c : Fin (P.tailDim + Q.tailDim + 1)) : K := (P.or Q).matrix i r c
  have hmatL0 (i : Party) (rP : Fin (P.rowDim i)) :
      mat i (Fin.castAdd (Q.rowDim i) rP) 0 = P.matrix i rP 0 := by
    simp [mat, or]
  have hmatR0 (i : Party) (rQ : Fin (Q.rowDim i)) :
      mat i (Fin.natAdd (P.rowDim i) rQ) 0 = Q.matrix i rQ 0 := by
    simp [mat, or]
  have hmatLP (i : Party) (rP : Fin (P.rowDim i)) (cP' : Fin P.tailDim) :
      mat i (Fin.castAdd (Q.rowDim i) rP) (Fin.castAdd Q.tailDim cP').succ =
        P.matrix i rP cP'.succ := by
    simp [mat, or]
  have hmatRP (i : Party) (rQ : Fin (Q.rowDim i)) (cP' : Fin P.tailDim) :
      mat i (Fin.natAdd (P.rowDim i) rQ) (Fin.castAdd Q.tailDim cP').succ = 0 := by
    simp [mat, or]
  have hmatLQ (i : Party) (rP : Fin (P.rowDim i)) (cQ' : Fin Q.tailDim) :
      mat i (Fin.castAdd (Q.rowDim i) rP) (Fin.natAdd P.tailDim cQ').succ = 0 := by
    simp [mat, or]
  have hmatRQ (i : Party) (rQ : Fin (Q.rowDim i)) (cQ' : Fin Q.tailDim) :
      mat i (Fin.natAdd (P.rowDim i) rQ) (Fin.natAdd P.tailDim cQ').succ =
        Q.matrix i rQ cQ'.succ := by
    simp [mat, or]
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    let w' : (i : s) → Fin (P.rowDim i.1 + Q.rowDim i.1) → K := w
    have hsum (c : Fin (P.tailDim + Q.tailDim + 1)) :
        (∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1), w' i r * mat i.1 r c) =
          (Pi.single 0 (1 : K) : Fin (P.tailDim + Q.tailDim + 1) → K) c := by
      let c0 : Fin ((P.or Q).tailDim + 1) := c
      have h := congrFun hw c0
      rw [Finset.sum_apply] at h
      exact h
    let wP : (i : s) → Fin (P.rowDim i.1) → K := fun i r => w' i (Fin.castAdd (Q.rowDim i.1) r)
    let wQ : (i : s) → Fin (Q.rowDim i.1) → K := fun i r => w' i (Fin.natAdd (P.rowDim i.1) r)
    have h0 :
        (∑ i : s, wP i ᵥ* P.matrix i.1) 0 + (∑ i : s, wQ i ᵥ* Q.matrix i.1) 0 = 1 := by
      have hw0 := hsum 0
      rw [Pi.single_eq_same] at hw0
      rw [← hw0]
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [hmatL0, hmatR0, wP, wQ]
    have hPtail (cP' : Fin P.tailDim) : (∑ i : s, wP i ᵥ* P.matrix i.1) cP'.succ = 0 := by
      have hwc := hsum (Fin.castAdd Q.tailDim cP').succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at hwc
      rw [← hwc]
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [hmatLP, hmatRP, mul_zero, Finset.sum_const_zero, add_zero, wP]
    have hQtail (cQ' : Fin Q.tailDim) : (∑ i : s, wQ i ᵥ* Q.matrix i.1) cQ'.succ = 0 := by
      have hwc := hsum (Fin.natAdd P.tailDim cQ').succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at hwc
      rw [← hwc]
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [hmatLQ, hmatRQ, mul_zero, Finset.sum_const_zero, zero_add, wQ]
    set cP : K := (∑ i : s, wP i ᵥ* P.matrix i.1) 0 with hcP_def
    by_cases hcP : cP = 0
    · right
      have hcQ : (∑ i : s, wQ i ᵥ* Q.matrix i.1) 0 = 1 := by simpa [hcP] using h0
      refine ⟨wQ, ?_⟩
      ext c
      refine Fin.cases ?_ (fun cQ' => ?_) c
      · simpa [target] using hcQ
      · simpa [target, Pi.single_eq_of_ne (Fin.succ_ne_zero cQ')] using hQtail cQ'
    · left
      refine ⟨fun i => cP⁻¹ • wP i, ?_⟩
      ext c
      simp only [Matrix.smul_vecMul, ← Finset.smul_sum, Pi.smul_apply, smul_eq_mul]
      refine Fin.cases ?_ (fun cP' => ?_) c
      · rw [← hcP_def, inv_mul_cancel₀ hcP, target_zero]
      · rw [hPtail cP', mul_zero, target, Pi.single_eq_of_ne (Fin.succ_ne_zero cP')]
  · rintro (⟨wP, hwP⟩ | ⟨wQ, hwQ⟩)
    · refine ⟨fun i => Fin.addCases (wP i) (fun _ => 0), ?_⟩
      suffices h : ∀ c : Fin (P.tailDim + Q.tailDim + 1),
          (∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
              Fin.addCases (wP i) (fun _ => 0) r * mat i.1 r c) =
            (Pi.single 0 (1 : K) : Fin (P.tailDim + Q.tailDim + 1) → K) c by
        ext c
        rw [Finset.sum_apply]
        exact h c
      intro c
      refine Fin.cases ?_ (fun cTail => ?_) c
      · have h0 : (∑ i : s, ∑ r : Fin (P.rowDim i.1), wP i r * P.matrix i.1 r 0) = 1 := by
          simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target] using congrFun hwP 0
        rw [Pi.single_eq_same, ← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, hmatL0, zero_mul, Finset.sum_const_zero,
          add_zero]
      · refine Fin.addCases (fun cP' => ?_) (fun cQ' => ?_) cTail
        · have hP : (∑ i : s, ∑ r : Fin (P.rowDim i.1), wP i r * P.matrix i.1 r cP'.succ) = 0 := by
            simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using congrFun hwP cP'.succ
          conv_rhs => rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), ← hP]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hmatLP, zero_mul, Finset.sum_const_zero,
            add_zero]
        · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hmatLQ, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    · refine ⟨fun i => Fin.addCases (fun _ => 0) (wQ i), ?_⟩
      suffices h : ∀ c : Fin (P.tailDim + Q.tailDim + 1),
          (∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
              Fin.addCases (fun _ => 0) (wQ i) r * mat i.1 r c) =
            (Pi.single 0 (1 : K) : Fin (P.tailDim + Q.tailDim + 1) → K) c by
        ext c
        rw [Finset.sum_apply]
        exact h c
      intro c
      refine Fin.cases ?_ (fun cTail => ?_) c
      · have h0 : (∑ i : s, ∑ r : Fin (Q.rowDim i.1), wQ i r * Q.matrix i.1 r 0) = 1 := by
          simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target] using congrFun hwQ 0
        rw [Pi.single_eq_same, ← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, hmatR0, zero_mul, Finset.sum_const_zero,
          zero_add]
      · refine Fin.addCases (fun cP' => ?_) (fun cQ' => ?_) cTail
        · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hmatRP, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
        · have hQ : (∑ i : s, ∑ r : Fin (Q.rowDim i.1), wQ i r * Q.matrix i.1 r cQ'.succ) = 0 := by
            simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using congrFun hwQ cQ'.succ
          conv_rhs => rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), ← hQ]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hmatRQ, zero_mul, Finset.sum_const_zero,
            zero_add]

/-- Conjunction of two monotone span programs: introduces one splitting column so `e₁` is spanned
iff both `P` and `Q` span their targets, with size `P.size + Q.size`. -/
@[expose] def and (P Q : MonotoneSpanProgram K Party) : MonotoneSpanProgram K Party where
  tailDim := P.tailDim + Q.tailDim + 1
  rowDim := fun i => P.rowDim i + Q.rowDim i
  matrix := fun i => Matrix.of fun r c =>
    Fin.addCases
      (fun rP => Fin.cases (P.matrix i rP 0)
        (fun c1 => Fin.cases (P.matrix i rP 0)
          (fun cTail => Fin.addCases (fun cP => P.matrix i rP cP.succ) (fun _ => 0) cTail) c1) c)
      (fun rQ => Fin.cases 0
        (fun c1 => Fin.cases (-Q.matrix i rQ 0)
          (fun cTail => Fin.addCases (fun _ => 0) (fun cQ => Q.matrix i rQ cQ.succ) cTail) c1) c)
      r

@[simp] theorem size_and [Fintype Party] (P Q : MonotoneSpanProgram K Party) :
    (P.and Q).size = P.size + Q.size := by
  simp [size, and, Finset.sum_add_distrib]

/-- Conjunction of monotone span programs computes the intersection of their accepted coalitions. -/
theorem accepts_and (P Q : MonotoneSpanProgram K Party) (s : Finset Party) :
    (P.and Q).Accepts s ↔ P.Accepts s ∧ Q.Accepts s := by
  let mat (i : Party) (r : Fin (P.rowDim i + Q.rowDim i))
      (c : Fin (P.tailDim + Q.tailDim + 1 + 1)) : K := (P.and Q).matrix i r c
  have hmatL0 (i : Party) (rP : Fin (P.rowDim i)) :
      mat i (Fin.castAdd (Q.rowDim i) rP) 0 = P.matrix i rP 0 := by
    simp [mat, and]
  have hmatR0 (i : Party) (rQ : Fin (Q.rowDim i)) :
      mat i (Fin.natAdd (P.rowDim i) rQ) 0 = 0 := by
    simp [mat, and]
  have hmatL1 (i : Party) (rP : Fin (P.rowDim i)) :
      mat i (Fin.castAdd (Q.rowDim i) rP) (Fin.succ (0 : Fin (P.tailDim + Q.tailDim + 1))) =
        P.matrix i rP 0 := by
    simp only [mat, and, Matrix.of_apply, Fin.addCases_left, Fin.cases_succ, Fin.cases_zero]
  have hmatR1 (i : Party) (rQ : Fin (Q.rowDim i)) :
      mat i (Fin.natAdd (P.rowDim i) rQ) (Fin.succ (0 : Fin (P.tailDim + Q.tailDim + 1))) =
        -Q.matrix i rQ 0 := by
    simp only [mat, and, Matrix.of_apply, Fin.addCases_right, Fin.cases_succ, Fin.cases_zero]
  have hmatLP (i : Party) (rP : Fin (P.rowDim i)) (cP : Fin P.tailDim) :
      mat i (Fin.castAdd (Q.rowDim i) rP) (Fin.castAdd Q.tailDim cP).succ.succ =
        P.matrix i rP cP.succ := by
    simp only [mat, and, Matrix.of_apply, Fin.addCases_left, Fin.cases_succ]
  have hmatRP (i : Party) (rQ : Fin (Q.rowDim i)) (cP : Fin P.tailDim) :
      mat i (Fin.natAdd (P.rowDim i) rQ) (Fin.castAdd Q.tailDim cP).succ.succ = 0 := by
    simp only [mat, and, Matrix.of_apply, Fin.addCases_right, Fin.cases_succ, Fin.addCases_left]
  have hmatLQ (i : Party) (rP : Fin (P.rowDim i)) (cQ : Fin Q.tailDim) :
      mat i (Fin.castAdd (Q.rowDim i) rP) (Fin.natAdd P.tailDim cQ).succ.succ = 0 := by
    simp only [mat, and, Matrix.of_apply, Fin.addCases_left, Fin.cases_succ, Fin.addCases_right]
  have hmatRQ (i : Party) (rQ : Fin (Q.rowDim i)) (cQ : Fin Q.tailDim) :
      mat i (Fin.natAdd (P.rowDim i) rQ) (Fin.natAdd P.tailDim cQ).succ.succ =
        Q.matrix i rQ cQ.succ := by
    simp only [mat, and, Matrix.of_apply, Fin.addCases_right, Fin.cases_succ]
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    let w' : (i : s) → Fin (P.rowDim i.1 + Q.rowDim i.1) → K := w
    have hsum (c : Fin (P.tailDim + Q.tailDim + 1 + 1)) :
        (∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1), w' i r * mat i.1 r c) =
          (Pi.single 0 (1 : K) : Fin (P.tailDim + Q.tailDim + 1 + 1) → K) c := by
      let c0 : Fin ((P.and Q).tailDim + 1) := c
      have h := congrFun hw c0
      rw [Finset.sum_apply] at h
      exact h
    let wP : (i : s) → Fin (P.rowDim i.1) → K := fun i r => w' i (Fin.castAdd (Q.rowDim i.1) r)
    let wQ : (i : s) → Fin (Q.rowDim i.1) → K := fun i r => w' i (Fin.natAdd (P.rowDim i.1) r)
    have hP0 : (∑ i : s, wP i ᵥ* P.matrix i.1) 0 = 1 := by
      have h0 := hsum 0
      rw [Pi.single_eq_same] at h0
      rw [← h0]
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [hmatL0, hmatR0, mul_zero, Finset.sum_const_zero, add_zero, wP]
    have hsplit : (∑ i : s, wP i ᵥ* P.matrix i.1) 0 - (∑ i : s, wQ i ᵥ* Q.matrix i.1) 0 = 0 := by
      have h1 := hsum (Fin.succ (0 : Fin (P.tailDim + Q.tailDim + 1)))
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at h1
      rw [← h1]
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [hmatL1, hmatR1, mul_neg, Finset.sum_neg_distrib, wP, wQ]
    have hQ0 : (∑ i : s, wQ i ᵥ* Q.matrix i.1) 0 = 1 := by
      rw [hP0, sub_eq_zero] at hsplit
      exact hsplit.symm
    refine ⟨⟨wP, ?_⟩, ⟨wQ, ?_⟩⟩
    · ext c
      refine Fin.cases ?_ (fun cP => ?_) c
      · simpa [target] using hP0
      · have h := hsum (Fin.castAdd Q.tailDim cP).succ.succ
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at h
        rw [target, Pi.single_eq_of_ne (Fin.succ_ne_zero _), ← h]
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_add]
        simp only [hmatLP, hmatRP, mul_zero, Finset.sum_const_zero, add_zero, wP]
    · ext c
      refine Fin.cases ?_ (fun cQ => ?_) c
      · simpa [target] using hQ0
      · have h := hsum (Fin.natAdd P.tailDim cQ).succ.succ
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at h
        rw [target, Pi.single_eq_of_ne (Fin.succ_ne_zero _), ← h]
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_add]
        simp only [hmatLQ, hmatRQ, mul_zero, Finset.sum_const_zero, zero_add, wQ]
  · rintro ⟨⟨wP, hwP⟩, ⟨wQ, hwQ⟩⟩
    refine ⟨fun i => Fin.addCases (wP i) (wQ i), ?_⟩
    suffices h : ∀ c : Fin (P.tailDim + Q.tailDim + 1 + 1),
        (∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
            Fin.addCases (wP i) (wQ i) r * mat i.1 r c) =
          (Pi.single 0 (1 : K) : Fin (P.tailDim + Q.tailDim + 1 + 1) → K) c by
      ext c
      rw [Finset.sum_apply]
      exact h c
    intro c
    refine Fin.cases ?_ (fun c1 => ?_) c
    · have h0 : (∑ i : s, ∑ r : Fin (P.rowDim i.1), wP i r * P.matrix i.1 r 0) = 1 := by
        simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target] using congrFun hwP 0
      rw [Pi.single_eq_same, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, hmatL0, hmatR0, mul_zero,
        Finset.sum_const_zero, add_zero]
    · refine Fin.cases ?_ (fun cTail => ?_) c1
      · have hP0 : (∑ i : s, ∑ r : Fin (P.rowDim i.1), wP i r * P.matrix i.1 r 0) = 1 := by
          simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target] using congrFun hwP 0
        have hQ0 : (∑ i : s, ∑ r : Fin (Q.rowDim i.1), wQ i r * Q.matrix i.1 r 0) = 1 := by
          simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target] using congrFun hwQ 0
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
        calc
          ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
              Fin.addCases (wP i) (wQ i) r *
                mat i.1 r (Fin.succ (0 : Fin (P.tailDim + Q.tailDim + 1)))
            = (∑ i : s, ∑ r : Fin (P.rowDim i.1), wP i r * P.matrix i.1 r 0) +
                -(∑ i : s, ∑ r : Fin (Q.rowDim i.1), wQ i r * Q.matrix i.1 r 0) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.sum_univ_add]
              simp only [Fin.addCases_left, Fin.addCases_right, hmatL1, hmatR1, mul_neg,
                Finset.sum_neg_distrib]
          _ = 1 + -1 := by rw [hP0, hQ0]
          _ = 0 := add_neg_cancel 1
      · refine Fin.addCases (fun cP => ?_) (fun cQ => ?_) cTail
        · have h : (∑ i : s, ∑ r : Fin (P.rowDim i.1), wP i r * P.matrix i.1 r cP.succ) = 0 := by
            simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using congrFun hwP cP.succ
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), ← h]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hmatLP, hmatRP, mul_zero,
            Finset.sum_const_zero, add_zero]
        · have h : (∑ i : s, ∑ r : Fin (Q.rowDim i.1), wQ i r * Q.matrix i.1 r cQ.succ) = 0 := by
            simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using congrFun hwQ cQ.succ
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), ← h]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hmatLQ, hmatRQ, mul_zero,
            Finset.sum_const_zero, zero_add]

@[simp] theorem accessStructure_or (P Q : MonotoneSpanProgram K Party) :
    (P.or Q).accessStructure = P.accessStructure.union Q.accessStructure := by
  ext s
  exact P.accepts_or Q s

@[simp] theorem accessStructure_and (P Q : MonotoneSpanProgram K Party) :
    (P.and Q).accessStructure = P.accessStructure.inter Q.accessStructure := by
  ext s
  exact P.accepts_and Q s

/-- Vandermonde threshold monotone span program of exact size `|Party|` recognizing the
`t`-out-of-`|Party|` threshold access structure (`t ≥ 1`), given injective nonzero evaluation
points `α : Party → K`. -/
@[expose] def threshold (t : ℕ) (α : Party → K) : MonotoneSpanProgram K Party where
  tailDim := t - 1
  rowDim := fun _ => 1
  matrix := fun i => Matrix.of fun _ j => (α i) ^ (j : ℕ)

@[simp] theorem size_threshold [Fintype Party] (t : ℕ) (α : Party → K) :
    (threshold t α).size = Fintype.card Party := by
  simp [size, threshold]

/-- The Vandermonde threshold monotone span program accepts a coalition `s` iff `t ≤ s.card`. -/
theorem accepts_threshold {t : ℕ} (ht : 1 ≤ t) {α : Party → K}
    (hinj : Function.Injective α) (hne : ∀ i, α i ≠ 0) (s : Finset Party) :
    (threshold t α).Accepts s ↔ t ≤ s.card := by
  classical
  have ht' : t - 1 + 1 = t := Nat.sub_add_cancel ht
  constructor
  · intro hacc
    by_contra hlt
    push Not at hlt
    let p : Polynomial K := ∏ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)
    have hdeg_term (i : Party) :
        (1 - Polynomial.C (α i)⁻¹ * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    have hdeg : p.natDegree < t := by
      have h1 : p.natDegree ≤ ∑ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le s _
      have h2 : ∑ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X).natDegree ≤ ∑ _i ∈ s, 1 :=
        Finset.sum_le_sum fun i _ => hdeg_term i
      have h3 : ∑ _i ∈ s, 1 = s.card := by simp
      omega
    let v : Fin (t - 1 + 1) → K := fun j => p.coeff (j : ℕ)
    have hv0 : v 0 = 1 := by
      change p.coeff 0 = 1
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun i _ => by simp
    refine (threshold t α).not_accepts_of_exists_nullVector v hv0 (fun i hi => ?_) hacc
    ext r
    change ∑ j : Fin (t - 1 + 1), (α i) ^ (j : ℕ) * p.coeff (j : ℕ) = 0
    have hsum :
        ∑ j : Fin (t - 1 + 1), (α i) ^ (j : ℕ) * p.coeff (j : ℕ) = p.eval (α i) := by
      rw [Polynomial.eval_eq_sum_range' (n := t - 1 + 1) (by omega), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum, Polynomial.eval_prod]
    refine Finset.prod_eq_zero hi ?_
    simp [inv_mul_cancel₀ (hne i)]
  · intro hcard
    obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hcard
    let e : Fin (t - 1 + 1) ≃ u := (finCongr ht').trans (u.equivFin.trans (finCongr hucard)).symm
    let V : Matrix (Fin (t - 1 + 1)) (Fin (t - 1 + 1)) K := Matrix.vandermonde fun k => α (e k).1
    have hdet : IsUnit V.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      exact e.injective (Subtype.ext (hinj hab))
    obtain ⟨wV, hwV⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mpr
      ⟨V⁻¹, Matrix.nonsing_inv_mul V hdet⟩ (threshold t α).target
    rw [accepts_iff_exists_vecMul]
    refine ⟨fun i _ => if h : i.1 ∈ u then wV (e.symm ⟨i.1, h⟩) else 0, ?_⟩
    ext c
    let c' : Fin (t - 1 + 1) := c
    have hwc : ∑ k : Fin (t - 1 + 1), wV k * V k c' = (threshold t α).target c := congrFun hwV c'
    rw [← hwc]
    trans ∑ i : s, (if h : i.1 ∈ u then wV (e.symm ⟨i.1, h⟩) else 0) * (α i.1) ^ (c' : ℕ)
    · simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ _r : Fin 1,
          (if h : i.1 ∈ u then wV (e.symm ⟨i.1, h⟩) else 0) * (α i.1) ^ (c' : ℕ) = _
      exact Fin.sum_univ_one _
    rw [Finset.sum_coe_sort s (fun i =>
      (if h : i ∈ u then wV (e.symm ⟨i, h⟩) else 0) * (α i) ^ (c' : ℕ))]
    have h1 :
        ∑ i ∈ s, (if h : i ∈ u then wV (e.symm ⟨i, h⟩) else 0) * (α i) ^ (c' : ℕ) =
          ∑ i ∈ u, (if h : i ∈ u then wV (e.symm ⟨i, h⟩) else 0) * (α i) ^ (c' : ℕ) := by
      symm
      refine Finset.sum_subset hus fun i _ hi => by simp [hi]
    rw [h1, ← Finset.sum_coe_sort u, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [V, Matrix.vandermonde_apply]

/-- The Vandermonde threshold monotone span program recognizes `AccessStructure.threshold`. -/
theorem accessStructure_threshold {t : ℕ} (ht : 1 ≤ t) {α : Party → K}
    (hinj : Function.Injective α) (hne : ∀ i, α i ≠ 0) :
    (threshold t α).accessStructure = AccessStructure.threshold Party t := by
  ext s
  exact accepts_threshold ht hinj hne s

end Algebra

end MonotoneSpanProgram

/-! ### Closure operations on general span programs -/

namespace SpanProgram

section Operations

variable {K ι : Type*} [Field K]

/-- Zero-row span program accepting every input (`target = 0`). -/
@[expose] def trueProgram : SpanProgram K ι where
  rows := 0
  cols := 0
  matrix := 0
  label := Fin.elim0
  target := Fin.elim0

/-- Zero-row span program accepting no input (`target = ![1]`). -/
@[expose] def falseProgram : SpanProgram K ι where
  rows := 0
  cols := 1
  matrix := 0
  label := Fin.elim0
  target := ![1]

/-- One-row span program accepting `x` iff literal `ℓ` evaluates to `true` on `x`. -/
@[expose] def ofLiteral (ℓ : SpanLiteral ι) : SpanProgram K ι where
  rows := 1
  cols := 1
  matrix := Matrix.of fun _ _ => 1
  label := fun _ => ℓ
  target := ![1]

theorem accepts_trueProgram (x : ι → Bool) : (trueProgram : SpanProgram K ι).Accepts x := by
  rw [Accepts]
  have h0 : (trueProgram : SpanProgram K ι).target = 0 := by
    ext c
    exact Fin.elim0 c
  rw [h0]
  exact Submodule.zero_mem _

theorem not_accepts_falseProgram (x : ι → Bool) :
    ¬ (falseProgram : SpanProgram K ι).Accepts x := by
  refine (falseProgram : SpanProgram K ι).not_accepts_of_exists_nullVector ![1]
    (by
      change (∑ _ : Fin 1, (1 : K) * 1) = 1
      exact (Fin.sum_univ_one _).trans (mul_one 1))
    (fun r => Fin.elim0 r)

theorem accepts_ofLiteral (ℓ : SpanLiteral ι) (x : ι → Bool) :
    (ofLiteral (K := K) ℓ).Accepts x ↔ ℓ.eval x = true := by
  rw [accepts_iff_exists_vecMul]
  dsimp only [ofLiteral]
  constructor
  · rintro ⟨w, hw0, hwm⟩
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    have h0 := congrFun hwm 0
    change (∑ r : Fin 1, w r * 1) = 1 at h0
    rw [Fin.sum_univ_one, mul_one, hw0 0 hne] at h0
    exact zero_ne_one h0
  · intro hx
    refine ⟨![1], fun r hr => absurd (hx.symm.trans hr) (by decide), ?_⟩
    ext c
    fin_cases c
    change (∑ r : Fin 1, (![1] : Fin 1 → K) r * 1) = 1
    simp

/-- Direct-sum conjunction of two general span programs: accepts `x` iff both accept `x`, with
`rows = P.rows + Q.rows`. -/
@[expose] def and (P Q : SpanProgram K ι) : SpanProgram K ι where
  rows := P.rows + Q.rows
  cols := P.cols + Q.cols
  matrix := Matrix.of fun r c =>
    Fin.addCases
      (fun rP => Fin.addCases (fun cP => P.matrix rP cP) (fun _ => 0) c)
      (fun rQ => Fin.addCases (fun _ => 0) (fun cQ => Q.matrix rQ cQ) c)
      r
  label := Fin.append P.label Q.label
  target := Fin.append P.target Q.target

@[simp] theorem rows_and (P Q : SpanProgram K ι) : (P.and Q).rows = P.rows + Q.rows := rfl

theorem isMonotone_and {P Q : SpanProgram K ι} (hP : P.IsMonotone) (hQ : Q.IsMonotone) :
    (P.and Q).IsMonotone := by
  intro r
  refine Fin.addCases (fun rP => ?_) (fun rQ => ?_) r
  · simpa [and] using hP rP
  · simpa [and] using hQ rQ

theorem accepts_and (P Q : SpanProgram K ι) (x : ι → Bool) :
    (P.and Q).Accepts x ↔ P.Accepts x ∧ Q.Accepts x := by
  let mat (r : Fin (P.rows + Q.rows)) (c : Fin (P.cols + Q.cols)) : K := (P.and Q).matrix r c
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw0, hwm⟩
    let w' : Fin (P.rows + Q.rows) → K := w
    have hsum (c : Fin (P.cols + Q.cols)) :
        ∑ r : Fin (P.rows + Q.rows), w' r * mat r c = Fin.append P.target Q.target c :=
      congrFun hwm c
    refine ⟨⟨fun r => w' (Fin.castAdd Q.rows r),
        fun r hr => hw0 (Fin.castAdd Q.rows r) (by simpa [and] using hr), ?_⟩,
      ⟨fun r => w' (Fin.natAdd P.rows r),
        fun r hr => hw0 (Fin.natAdd P.rows r) (by simpa [and] using hr), ?_⟩⟩
    · ext c
      have hc := hsum (Fin.castAdd Q.cols c)
      rw [Fin.append_left, Fin.sum_univ_add] at hc
      simpa [mat, and, Matrix.vecMul, dotProduct] using hc
    · ext c
      have hc := hsum (Fin.natAdd P.cols c)
      rw [Fin.append_right, Fin.sum_univ_add] at hc
      simpa [mat, and, Matrix.vecMul, dotProduct] using hc
  · rintro ⟨⟨wP, hwP0, hwPm⟩, ⟨wQ, hwQ0, hwQm⟩⟩
    refine ⟨Fin.append wP wQ, ?_, ?_⟩
    · intro r
      refine Fin.addCases (fun rP hr => ?_) (fun rQ hr => ?_) r
      · rw [Fin.append_left]
        exact hwP0 rP (by simpa [and, Fin.append_left] using hr)
      · rw [Fin.append_right]
        exact hwQ0 rQ (by simpa [and, Fin.append_right] using hr)
    · ext c
      change (∑ r : Fin (P.rows + Q.rows), Fin.append wP wQ r * mat r c) =
        Fin.append P.target Q.target c
      rw [Fin.sum_univ_add]
      refine Fin.addCases (fun cP => ?_) (fun cQ => ?_) c
      · have hc := congrFun hwPm cP
        simpa [mat, and, Matrix.vecMul, dotProduct] using hc
      · have hc := congrFun hwQm cQ
        simpa [mat, and, Matrix.vecMul, dotProduct] using hc

/-- Auxiliary disjunction of two canonicalized span programs (both having `cols = d + 1` and
target `e₁`), sharing column `0`. -/
private def orCanonical (P Q : SpanProgram K ι) {dP dQ : ℕ}
    (hP : P.cols = dP + 1) (hQ : Q.cols = dQ + 1) : SpanProgram K ι where
  rows := P.rows + Q.rows
  cols := dP + dQ + 1
  matrix := Matrix.of fun r c =>
    Fin.addCases
      (fun rP => Fin.cases (P.matrix rP (Fin.cast hP.symm 0))
        (fun cTail => Fin.addCases
          (fun cP => P.matrix rP (Fin.cast hP.symm cP.succ)) (fun _ => 0) cTail) c)
      (fun rQ => Fin.cases (Q.matrix rQ (Fin.cast hQ.symm 0))
        (fun cTail => Fin.addCases
          (fun _ => 0) (fun cQ => Q.matrix rQ (Fin.cast hQ.symm cQ.succ)) cTail) c)
      r
  label := Fin.append P.label Q.label
  target := Pi.single 0 1

private theorem accepts_orCanonical (P Q : SpanProgram K ι) {dP dQ : ℕ}
    (hP : P.cols = dP + 1) (hQ : Q.cols = dQ + 1)
    (htP : P.target = fun c => (Pi.single 0 (1 : K) : Fin (dP + 1) → K) (Fin.cast hP c))
    (htQ : Q.target = fun c => (Pi.single 0 (1 : K) : Fin (dQ + 1) → K) (Fin.cast hQ c))
    (x : ι → Bool) :
    (orCanonical P Q hP hQ).Accepts x ↔ P.Accepts x ∨ Q.Accepts x := by
  let mat (r : Fin (P.rows + Q.rows)) (c : Fin (dP + dQ + 1)) : K :=
    (orCanonical P Q hP hQ).matrix r c
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  dsimp only [orCanonical]
  constructor
  · rintro ⟨w, hw0, hwm⟩
    let w' : Fin (P.rows + Q.rows) → K := w
    have hsum (c : Fin (dP + dQ + 1)) :
        ∑ r : Fin (P.rows + Q.rows), w' r * mat r c =
          (Pi.single 0 (1 : K) : Fin (dP + dQ + 1) → K) c :=
      congrFun hwm c
    let wP : Fin P.rows → K := fun r => w' (Fin.castAdd Q.rows r)
    let wQ : Fin Q.rows → K := fun r => w' (Fin.natAdd P.rows r)
    have hwP0 : ∀ r, (P.label r).eval x = false → wP r = 0 :=
      fun r hr => hw0 (Fin.castAdd Q.rows r) (by simpa [Fin.append_left] using hr)
    have hwQ0 : ∀ r, (Q.label r).eval x = false → wQ r = 0 :=
      fun r hr => hw0 (Fin.natAdd P.rows r) (by simpa [Fin.append_right] using hr)
    let cP : K := (wP ᵥ* P.matrix) (Fin.cast hP.symm 0)
    let cQ : K := (wQ ᵥ* Q.matrix) (Fin.cast hQ.symm 0)
    have h0 : cP + cQ = 1 := by
      have hw0' := hsum 0
      rw [Pi.single_eq_same, Fin.sum_univ_add] at hw0'
      simpa [mat, orCanonical, cP, cQ, wP, wQ, Matrix.vecMul, dotProduct] using hw0'
    have hPtail (j : Fin dP) : (wP ᵥ* P.matrix) (Fin.cast hP.symm j.succ) = 0 := by
      have hwc := hsum (Fin.castAdd dQ j).succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), Fin.sum_univ_add] at hwc
      simpa [mat, orCanonical, wP, Matrix.vecMul, dotProduct] using hwc
    have hQtail (j : Fin dQ) : (wQ ᵥ* Q.matrix) (Fin.cast hQ.symm j.succ) = 0 := by
      have hwc := hsum (Fin.natAdd dP j).succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), Fin.sum_univ_add] at hwc
      simpa [mat, orCanonical, wQ, Matrix.vecMul, dotProduct] using hwc
    by_cases hcP : cP = 0
    · right
      have hcQ : cQ = 1 := by simpa [hcP] using h0
      refine ⟨wQ, hwQ0, ?_⟩
      ext c
      rw [htQ]
      generalize hk : Fin.cast hQ c = k
      have hc' : c = Fin.cast hQ.symm k := by simp [← hk]
      subst hc'
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [cQ] using hcQ
      · simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hQtail j
    · left
      refine ⟨cP⁻¹ • wP, fun r hr => by simp [hwP0 r hr], ?_⟩
      ext c
      rw [htP, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      generalize hk : Fin.cast hP c = k
      have hc' : c = Fin.cast hP.symm k := by simp [← hk]
      subst hc'
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [cP, inv_mul_cancel₀ hcP]
      · simp [hPtail j]
  · rintro (⟨wP, hwP0, hwPm⟩ | ⟨wQ, hwQ0, hwQm⟩)
    · refine ⟨Fin.append wP 0, ?_, ?_⟩
      · intro r
        refine Fin.addCases (fun rP hr => ?_) (fun _ _ => ?_) r
        · rw [Fin.append_left]
          exact hwP0 rP (by simpa [Fin.append_left] using hr)
        · rw [Fin.append_right]
          rfl
      · ext c
        change (∑ r : Fin (P.rows + Q.rows), Fin.append wP 0 r * mat r c) =
          (Pi.single 0 (1 : K) : Fin (dP + dQ + 1) → K) c
        rw [Fin.sum_univ_add]
        refine Fin.cases ?_ (fun cTail => ?_) c
        · have h := congrFun hwPm (Fin.cast hP.symm 0)
          rw [htP] at h
          simpa [mat, orCanonical, Matrix.vecMul, dotProduct] using h
        · refine Fin.addCases (fun cP => ?_) (fun cQ => ?_) cTail
          · have h := congrFun hwPm (Fin.cast hP.symm cP.succ)
            rw [htP] at h
            simpa [mat, orCanonical, Matrix.vecMul, dotProduct,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using h
          · simp [mat, orCanonical]
    · refine ⟨Fin.append 0 wQ, ?_, ?_⟩
      · intro r
        refine Fin.addCases (fun _ _ => ?_) (fun rQ hr => ?_) r
        · rw [Fin.append_left]
          rfl
        · rw [Fin.append_right]
          exact hwQ0 rQ (by simpa [Fin.append_right] using hr)
      · ext c
        change (∑ r : Fin (P.rows + Q.rows), Fin.append 0 wQ r * mat r c) =
          (Pi.single 0 (1 : K) : Fin (dP + dQ + 1) → K) c
        rw [Fin.sum_univ_add]
        refine Fin.cases ?_ (fun cTail => ?_) c
        · have h := congrFun hwQm (Fin.cast hQ.symm 0)
          rw [htQ] at h
          simpa [mat, orCanonical, Matrix.vecMul, dotProduct] using h
        · refine Fin.addCases (fun cP => ?_) (fun cQ => ?_) cTail
          · simp [mat, orCanonical]
          · have h := congrFun hwQm (Fin.cast hQ.symm cQ.succ)
            rw [htQ] at h
            simpa [mat, orCanonical, Matrix.vecMul, dotProduct,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using h

/-- Disjunction of two general span programs: accepts `x` iff `P.Accepts x ∨ Q.Accepts x`, with
`rows ≤ P.rows + Q.rows` and preserving monotonicity. -/
noncomputable def or (P Q : SpanProgram K ι) : SpanProgram K ι :=
  open Classical in
  if htP : P.target = 0 then trueProgram
  else if htQ : Q.target = 0 then trueProgram
  else orCanonical (P.canonicalize htP) (Q.canonicalize htQ) rfl rfl

theorem rows_or_le (P Q : SpanProgram K ι) : (P.or Q).rows ≤ P.rows + Q.rows := by
  classical
  unfold or
  split_ifs <;> simp [trueProgram, orCanonical]

theorem isMonotone_or {P Q : SpanProgram K ι} (hP : P.IsMonotone) (hQ : Q.IsMonotone) :
    (P.or Q).IsMonotone := by
  classical
  unfold or
  split_ifs
  · intro r; exact Fin.elim0 r
  · intro r; exact Fin.elim0 r
  · intro r
    let r' : Fin (P.rows + Q.rows) := r
    change (Fin.append P.label Q.label r').isPos = true
    refine Fin.addCases (fun rP => ?_) (fun rQ => ?_) r'
    · rw [Fin.append_left]
      exact hP rP
    · rw [Fin.append_right]
      exact hQ rQ

theorem accepts_or (P Q : SpanProgram K ι) (x : ι → Bool) :
    (P.or Q).Accepts x ↔ P.Accepts x ∨ Q.Accepts x := by
  classical
  unfold or
  split_ifs with htP htQ
  · have hP : P.Accepts x := by rw [Accepts, htP]; exact Submodule.zero_mem _
    exact ⟨fun _ => Or.inl hP, fun _ => accepts_trueProgram x⟩
  · have hQ : Q.Accepts x := by rw [Accepts, htQ]; exact Submodule.zero_mem _
    exact ⟨fun _ => Or.inr hQ, fun _ => accepts_trueProgram x⟩
  · rw [accepts_orCanonical _ _ rfl rfl (by simp) (by simp),
      P.accepts_canonicalize htP, Q.accepts_canonicalize htQ]

end Operations

end SpanProgram

/-! ### Linear-size simulation of monotone and De Morgan formulas -/

namespace Monotone

section FormulaSimulation

variable {K : Type*} [Field K] {n : ℕ}

/-- Compile a monotone formula into either `none` (when the formula is identically `true`) or
`some P` with `P : MonotoneSpanProgram K (Fin n)` of size at most `F.leafSize`. -/
private def compileMonotone (K : Type*) [Field K] :
    Formula signature n → Option (MonotoneSpanProgram K (Fin n))
  | .input i => some (MonotoneSpanProgram.single i)
  | .gate op args =>
    match op, args with
    | .const false, _ => some MonotoneSpanProgram.falseProgram
    | .const true, _ => none
    | .and, args =>
      match compileMonotone K (args 0), compileMonotone K (args 1) with
      | none, r => r
      | l, none => l
      | some P, some Q => some (P.and Q)
    | .or, args =>
      match compileMonotone K (args 0), compileMonotone K (args 1) with
      | none, _ => none
      | _, none => none
      | some P, some Q => some (P.or Q)

private theorem compileMonotone_spec (F : Formula signature n) :
    match compileMonotone K F with
    | none => ∀ x : BitString n, F.eval interpretation x = true
    | some P =>
        (∀ x : BitString n, P.Accepts (MonotoneSpanProgram.bitSupport x) ↔
          F.eval interpretation x = true) ∧ P.size ≤ F.leafSize := by
  induction F with
  | input i =>
    refine ⟨fun x => ?_, by simp [MonotoneSpanProgram.size_single]⟩
    simp [MonotoneSpanProgram.accepts_single]
  | gate op args ih =>
    cases op with
    | const b =>
      cases b
      · refine ⟨fun x => ?_, by simp⟩
        simp [MonotoneSpanProgram.not_accepts_falseProgram]
      · intro x
        rfl
    | and =>
      have h0 := ih 0
      have h1 := ih 1
      have hleaf :
          (Formula.gate (σ := signature) Op.and args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        rw [Formula.leafSize_gate]
        exact Fin.sum_univ_two _
      simp only [compileMonotone]
      cases hc0 : compileMonotone K (args 0) <;> rw [hc0] at h0 <;>
        cases hc1 : compileMonotone K (args 1) <;> rw [hc1] at h1
      · intro x
        simp [h0 x, h1 x]
      · refine ⟨fun x => by simp [h0 x, h1.1 x], ?_⟩
        omega
      · refine ⟨fun x => by simp [h0.1 x, h1 x], ?_⟩
        omega
      · refine ⟨fun x => ?_, ?_⟩
        · simp [MonotoneSpanProgram.accepts_and, h0.1 x, h1.1 x]
        · rw [MonotoneSpanProgram.size_and, hleaf]
          omega
    | or =>
      have h0 := ih 0
      have h1 := ih 1
      have hleaf :
          (Formula.gate (σ := signature) Op.or args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        rw [Formula.leafSize_gate]
        exact Fin.sum_univ_two _
      simp only [compileMonotone]
      cases hc0 : compileMonotone K (args 0) <;> rw [hc0] at h0 <;>
        cases hc1 : compileMonotone K (args 1) <;> rw [hc1] at h1
      · intro x; simp [h0 x]
      · intro x; simp [h0 x]
      · intro x; simp [h1 x]
      · refine ⟨fun x => ?_, ?_⟩
        · simp [MonotoneSpanProgram.accepts_or, h0.1 x, h1.1 x]
        · rw [MonotoneSpanProgram.size_or, hleaf]
          omega

/-- **Linear-size simulation of monotone formulas by party-indexed monotone span programs:**
every monotone formula `F` that evaluates to `false` on the all-zeros input is computed by a
`MonotoneSpanProgram K (Fin n)` of size at most `F.leafSize`. -/
theorem exists_monotoneSpanProgram_of_formula (K : Type*) [Field K] (F : Formula signature n)
    (h0 : F.eval interpretation (fun _ => false) = false) :
    ∃ P : MonotoneSpanProgram K (Fin n),
      (∀ x : BitString n,
        P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ F.eval interpretation x = true) ∧
      P.size ≤ F.leafSize := by
  have hspec := compileMonotone_spec (K := K) F
  cases hc : compileMonotone K F with
  | none =>
    rw [hc] at hspec
    exact absurd ((hspec (fun _ => false)).symm.trans h0) (by decide)
  | some P =>
    rw [hc] at hspec
    exact ⟨P, hspec⟩

/-- **Linear-size simulation of monotone formulas by literal-labeled monotone span programs:**
every monotone formula `F` (including constant `true`) is computed by a monotone `SpanProgram K
(Fin n)` with at most `F.leafSize` rows. -/
theorem exists_spanProgram_of_formula (K : Type*) [Field K] (F : Formula signature n) :
    ∃ P : SpanProgram K (Fin n),
      P.IsMonotone ∧ P.Computes (F.eval interpretation) ∧ P.rows ≤ F.leafSize := by
  have hspec := compileMonotone_spec (K := K) F
  cases hc : compileMonotone K F with
  | none =>
    rw [hc] at hspec
    refine ⟨SpanProgram.trueProgram, fun r => Fin.elim0 r, fun x => ?_, Nat.zero_le _⟩
    simp [SpanProgram.accepts_trueProgram, hspec x]
  | some P =>
    rw [hc] at hspec
    refine ⟨P.toSpanProgram, P.toSpanProgram_isMonotone, fun x => ?_, hspec.2⟩
    rw [P.accepts_toSpanProgram, hspec.1 x]

end FormulaSimulation

end Monotone

namespace Boolean

section FormulaSimulation

variable {K : Type*} [Field K] {n : ℕ}

/-- Compile a De Morgan formula (with polarity `negated`) into a general `SpanProgram K (Fin n)`
of size at most `F.leafSize`. -/
private noncomputable def compileDeMorgan (K : Type*) [Field K] :
    Formula signature n → Bool → SpanProgram K (Fin n)
  | .input i, false => SpanProgram.ofLiteral (.pos i)
  | .input i, true => SpanProgram.ofLiteral (.neg i)
  | .gate op args, neg =>
    match op, args with
    | .const b, _ =>
      if b ^^ neg then SpanProgram.trueProgram else SpanProgram.falseProgram
    | .not, args => compileDeMorgan K (args 0) (!neg)
    | .and, args =>
      if neg then (compileDeMorgan K (args 0) true).or (compileDeMorgan K (args 1) true)
      else (compileDeMorgan K (args 0) false).and (compileDeMorgan K (args 1) false)
    | .or, args =>
      if neg then (compileDeMorgan K (args 0) true).and (compileDeMorgan K (args 1) true)
      else (compileDeMorgan K (args 0) false).or (compileDeMorgan K (args 1) false)

private theorem compileDeMorgan_spec (F : Formula signature n) (neg : Bool) :
    (∀ x : BitString n,
      (compileDeMorgan K F neg).Accepts x ↔ (F.eval interpretation x ^^ neg) = true) ∧
    (compileDeMorgan K F neg).rows ≤ F.leafSize := by
  induction F generalizing neg with
  | input i =>
    cases neg
    · refine ⟨fun x => ?_, le_rfl⟩
      simp [compileDeMorgan, SpanProgram.accepts_ofLiteral]
    · refine ⟨fun x => ?_, le_rfl⟩
      simp [compileDeMorgan, SpanProgram.accepts_ofLiteral]
  | gate op args ih =>
    cases op with
    | const b =>
      cases b <;> cases neg
      · exact ⟨fun x => by simp [compileDeMorgan, interpretation,
            SpanProgram.not_accepts_falseProgram], Nat.zero_le _⟩
      · exact ⟨fun x => by simp [compileDeMorgan, interpretation,
            SpanProgram.accepts_trueProgram], Nat.zero_le _⟩
      · exact ⟨fun x => by simp [compileDeMorgan, interpretation,
            SpanProgram.accepts_trueProgram], Nat.zero_le _⟩
      · exact ⟨fun x => by simp [compileDeMorgan, interpretation,
            SpanProgram.not_accepts_falseProgram], Nat.zero_le _⟩
    | not =>
      have h0 := ih 0 (!neg)
      have hleaf :
          (Formula.gate (σ := signature) Op.not args).leafSize = (args 0).leafSize := by
        rw [Formula.leafSize_gate]
        exact Fin.sum_univ_one _
      refine ⟨fun x => ?_, hleaf ▸ h0.2⟩
      simp only [compileDeMorgan, h0.1 x, Formula.eval_gate, interpretation]
      cases (args 0).eval interpretation x <;> cases neg <;> simp
    | and =>
      have h0 := ih 0 neg
      have h1 := ih 1 neg
      have hleaf :
          (Formula.gate (σ := signature) Op.and args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        rw [Formula.leafSize_gate]
        exact Fin.sum_univ_two _
      cases neg
      · refine ⟨fun x => ?_, ?_⟩
        · simp [compileDeMorgan, interpretation, SpanProgram.accepts_and, h0.1 x, h1.1 x]
        · simp only [compileDeMorgan, Bool.false_eq_true, ↓reduceIte, SpanProgram.rows_and, hleaf]
          exact Nat.add_le_add h0.2 h1.2
      · refine ⟨fun x => ?_, ?_⟩
        · simp only [compileDeMorgan, ↓reduceIte, SpanProgram.accepts_or, h0.1 x, h1.1 x,
            Formula.eval_gate, interpretation]
          cases (args 0).eval interpretation x <;> cases (args 1).eval interpretation x <;> simp
        · simp only [compileDeMorgan, ↓reduceIte, hleaf]
          exact (SpanProgram.rows_or_le _ _).trans (Nat.add_le_add h0.2 h1.2)
    | or =>
      have h0 := ih 0 neg
      have h1 := ih 1 neg
      have hleaf :
          (Formula.gate (σ := signature) Op.or args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        rw [Formula.leafSize_gate]
        exact Fin.sum_univ_two _
      cases neg
      · refine ⟨fun x => ?_, ?_⟩
        · simp [compileDeMorgan, interpretation, SpanProgram.accepts_or, h0.1 x, h1.1 x]
        · simp only [compileDeMorgan, Bool.false_eq_true, ↓reduceIte, hleaf]
          exact (SpanProgram.rows_or_le _ _).trans (Nat.add_le_add h0.2 h1.2)
      · refine ⟨fun x => ?_, ?_⟩
        · simp only [compileDeMorgan, ↓reduceIte, SpanProgram.accepts_and, h0.1 x, h1.1 x,
            Formula.eval_gate, interpretation]
          cases (args 0).eval interpretation x <;> cases (args 1).eval interpretation x <;> simp
        · simp only [compileDeMorgan, ↓reduceIte, SpanProgram.rows_and, hleaf]
          exact Nat.add_le_add h0.2 h1.2

/-- **Linear-size simulation of De Morgan formulas by general span programs:** every De Morgan
formula `F` is computed by a `SpanProgram K (Fin n)` with at most `F.leafSize` rows. -/
theorem exists_spanProgram_of_formula (K : Type*) [Field K] (F : Formula signature n) :
    ∃ P : SpanProgram K (Fin n), P.Computes (F.eval interpretation) ∧ P.rows ≤ F.leafSize := by
  have h := compileDeMorgan_spec (K := K) F false
  refine ⟨compileDeMorgan K F false, fun x => ?_, h.2⟩
  simpa using h.1 x

end FormulaSimulation

end Boolean

namespace MonotoneSpanProgram

/-- **Realizability of finite access structures:** a monotone access structure on a finite party
type is recognized by a monotone span program over `K` (and hence by a linear secret-sharing
scheme) iff the empty coalition is unauthorized. -/
theorem exists_monotoneSpanProgram_iff_not_authorized_empty (K : Type*) [Field K]
    {Party : Type*} [Finite Party] (A : AccessStructure Party) :
    (∃ P : MonotoneSpanProgram K Party, P.accessStructure = A) ↔ ¬ A.authorized ∅ := by
  have := Fintype.ofFinite Party
  classical
  constructor
  · rintro ⟨P, rfl⟩
    exact P.not_accepts_empty
  · intro hempty
    let e : Party ≃ Fin (Fintype.card Party) := Fintype.equivFin Party
    let f : BooleanFunction (Fintype.card Party) :=
      fun x => decide (A.authorized (Finset.univ.filter fun i : Party => x (e i) = true))
    have hf : Monotone f := by
      intro x y hxy
      simp only [f, Bool.le_iff_imp, decide_eq_true_eq]
      intro hx
      refine A.mono ?_ hx
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Bool.eq_true_of_true_le (hi ▸ hxy (e i))
    obtain ⟨F, hF⟩ := Monotone.exists_computes_of_monotone hf
    have h0 : F.eval Monotone.interpretation (fun _ => false) = false := by
      rw [hF]
      simp [f, hempty]
    obtain ⟨P0, hP0, _⟩ := Monotone.exists_monotoneSpanProgram_of_formula K F h0
    let P : MonotoneSpanProgram K Party :=
      { tailDim := P0.tailDim
        rowDim := fun i => P0.rowDim (e i)
        matrix := fun i => P0.matrix (e i) }
    refine ⟨P, ?_⟩
    ext s
    let x : BitString (Fintype.card Party) := fun k => decide (e.symm k ∈ s)
    have hsupp : MonotoneSpanProgram.bitSupport x = s.map e.toEmbedding := by
      ext k
      simp [x]
    have hfx : f x = decide (A.authorized s) := by
      have hset : (Finset.univ.filter fun i : Party => x (e i) = true) = s := by
        ext i; simp [x]
      simp [f, hset]
    have hacc : P.Accepts s ↔ P0.Accepts (s.map e.toEmbedding) := by
      rw [P.accepts_iff_exists_vecMul, P0.accepts_iff_exists_vecMul]
      let eSub : s ≃ s.map e.toEmbedding :=
        { toFun := fun i => ⟨e i.1, Finset.mem_map_of_mem e.toEmbedding i.2⟩
          invFun := fun j => ⟨e.symm j.1, by
            obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp j.2
            simpa [← hij] using hi⟩
          left_inv := fun i => Subtype.ext (e.symm_apply_apply i.1)
          right_inv := fun j => Subtype.ext (e.apply_symm_apply j.1) }
      have htar : P.target = P0.target := rfl
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨fun j r => w (eSub.symm j) (Fin.cast (by simp [P, eSub]) r), ?_⟩
        rw [← htar, ← hw, ← eSub.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        have heq : eSub.symm (eSub i) = i := eSub.symm_apply_apply i
        ext c
        change (∑ r : Fin (P0.rowDim (e i.1)),
            w (eSub.symm (eSub i)) (Fin.cast (by simp [P, eSub]) r) * P0.matrix (e i.1) r c) =
          ∑ r : Fin (P.rowDim i.1), w i r * P.matrix i.1 r c
        refine Finset.sum_congr rfl fun r _ => ?_
        have hw_eq : ∀ (j : s) (_hj : j = i) (hdim : P0.rowDim (e i.1) = P.rowDim j.1),
            w j (Fin.cast hdim r) = w i r := by
          rintro _ rfl hdim
          rfl
        rw [hw_eq _ heq]
      · rintro ⟨w, hw⟩
        refine ⟨fun i r => w (eSub i) r, ?_⟩
        rw [htar, ← hw, ← eSub.sum_comp]
        rfl
    change P.Accepts s ↔ A.authorized s
    rw [hacc, ← hsupp, hP0 x, hF x, hfx, decide_eq_true_eq]

end MonotoneSpanProgram

/-! ### Combinatorial-rectangle matrix decompositions and rank lower bounds -/

section MatrixRankHelpers

variable {K U V : Type*} [Field K]

/-- Subadditivity of matrix rank over finite sums. -/
private theorem rank_sum_le {ι : Type*} [Fintype V] (s : Finset ι) (M : ι → Matrix U V K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Entrywise (Hadamard) product of two matrices. -/
@[expose] def hadamard (A B : Matrix U V K) : Matrix U V K :=
  Matrix.of fun u v => A u v * B u v

/-- **Hadamard rank submultiplicativity:** the rank of the entrywise product of two matrices over
a field is at most the product of their ranks. -/
theorem rank_hadamard_le [Fintype V] (A B : Matrix U V K) :
    (hadamard A B).rank ≤ A.rank * B.rank := by
  classical
  obtain ⟨C₁, D₁, hA⟩ := Matrix.exists_eq_mul_rank A
  obtain ⟨C₂, D₂, hB⟩ := Matrix.exists_eq_mul_rank B
  let C : Matrix U (Fin A.rank × Fin B.rank) K := Matrix.of fun u p => C₁ u p.1 * C₂ u p.2
  let D : Matrix (Fin A.rank × Fin B.rank) V K := Matrix.of fun p v => D₁ p.1 v * D₂ p.2 v
  have hCD : hadamard A B = C * D := by
    ext u v
    have huA := congrFun (congrFun hA u) v
    have huB := congrFun (congrFun hB u) v
    simp only [hadamard, Matrix.of_apply, Matrix.mul_apply, C, D, huA, huB]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hCD]
  exact (Matrix.rank_mul_le_left C D).trans ((Matrix.rank_le_card_width C).trans_eq (by simp))

/-- A matrix with `r` columns and rank at least `r` has injective `mulVec`. -/
private theorem mulVec_injective_of_le_rank {r : ℕ} (C : Matrix U (Fin r) K)
    (hC : r ≤ C.rank) : Function.Injective C.mulVec := by
  have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  have hcard : Module.finrank K (Fin r → K) = r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker : Module.finrank K (LinearMap.ker C.mulVecLin) = 0 := by
    change C.rank + Module.finrank K (LinearMap.ker C.mulVecLin) = Module.finrank K (Fin r → K)
      at hrn
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)

end MatrixRankHelpers

namespace SpanProgram

section RectangleRank

variable {K ι U V : Type*} [Field K]

/-- Entrywise restriction of a matrix `C : Matrix U V K` to pairs satisfying predicate `R`. -/
@[expose] noncomputable def restrictRect (R : U → V → Prop) (C : Matrix U V K) :
    Matrix U V K :=
  open Classical in
  Matrix.of fun a b => if R a b then C a b else 0

/-- **Combinatorial-rectangle matrix decomposition:** every span program `P` accepting `u : U → _`
and rejecting `v : V → _` induces a family of matrices `M : SpanLiteral ι → Matrix U V K` supported
on the literal combinatorial rectangles `{(a, b) | ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false}`,
summing to the all-ones matrix on `U × V`, with `(M ℓ).rank` at most the number of rows of `P`
labeled by `ℓ`. -/
theorem exists_rectangle_matrix_decomp [Fintype ι] [DecidableEq ι] [Fintype V]
    (P : SpanProgram K ι) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (u a)) (hv : ∀ b, ¬ P.Accepts (v b)) :
    ∃ M : SpanLiteral ι → Matrix U V K,
      (∀ ℓ a b, M ℓ a b ≠ 0 → ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) ∧
      (∑ ℓ : SpanLiteral ι, M ℓ = Matrix.of fun _ _ => 1) ∧
      (∀ ℓ : SpanLiteral ι, (M ℓ).rank ≤ #{r : Fin P.rows | P.label r = ℓ}) := by
  classical
  choose w hw0 hwm using fun a => (P.accepts_iff_exists_vecMul (u a)).mp (hu a)
  choose z hz1 hz0 using fun b => P.exists_nullVector_of_not_accepts (hv b)
  let M : SpanLiteral ι → Matrix U V K := fun ℓ =>
    Matrix.of fun a b => ∑ r with P.label r = ℓ, w a r * (P.matrix *ᵥ z b) r
  refine ⟨M, ?_, ?_, ?_⟩
  · intro ℓ a b hne
    by_contra hnot
    apply hne
    change ∑ r with P.label r = ℓ, w a r * (P.matrix *ᵥ z b) r = 0
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_cases hua : ℓ.eval (u a) = true
    · have hvb : ℓ.eval (v b) = true := by
        cases h : ℓ.eval (v b)
        · exact absurd ⟨hua, h⟩ hnot
        · rfl
      rw [hz0 b r (hr.symm ▸ hvb), mul_zero]
    · simp only [Bool.not_eq_true] at hua
      rw [hw0 a r (hr.symm ▸ hua), zero_mul]
  · ext a b
    simp only [Matrix.sum_apply, M, Matrix.of_apply]
    have hsum :
        ∑ ℓ : SpanLiteral ι, ∑ r with P.label r = ℓ, w a r * (P.matrix *ᵥ z b) r =
          ∑ r : Fin P.rows, w a r * (P.matrix *ᵥ z b) r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := P.label) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hsum]
    calc
      ∑ r : Fin P.rows, w a r * (P.matrix *ᵥ z b) r
        = w a ⬝ᵥ (P.matrix *ᵥ z b) := rfl
      _ = (w a ᵥ* P.matrix) ⬝ᵥ z b := Matrix.dotProduct_mulVec _ _ _
      _ = P.target ⬝ᵥ z b := by rw [hwm a]
      _ = 1 := hz1 b
  · intro ℓ
    let S := Finset.univ.filter fun r : Fin P.rows => P.label r = ℓ
    let A : Matrix U S K := Matrix.of fun a r => w a r.1
    let B : Matrix S V K := Matrix.of fun r b => (P.matrix *ᵥ z b) r.1
    have hAB : M ℓ = A * B := by
      ext a b
      simp only [M, A, B, Matrix.mul_apply, Matrix.of_apply]
      exact (Finset.sum_coe_sort S fun r => w a r * (P.matrix *ᵥ z b) r).symm
    rw [hAB]
    exact (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans_eq
      (Fintype.card_coe S))

/-- Monotone combinatorial-rectangle matrix decomposition for a monotone span program: matrices are
indexed by variables `i : ι` and supported on the monotone rectangles `ExceedsAt (u a) (v b) i`. -/
theorem IsMonotone.exists_rectangle_matrix_decomp [Fintype ι] [DecidableEq ι] [Fintype V]
    {P : SpanProgram K ι} (hmono : P.IsMonotone) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (u a)) (hv : ∀ b, ¬ P.Accepts (v b)) :
    ∃ M : ι → Matrix U V K,
      (∀ i a b, M i a b ≠ 0 → ExceedsAt (u a) (v b) i) ∧
      (∑ i : ι, M i = Matrix.of fun _ _ => 1) ∧
      (∀ i : ι, (M i).rank ≤ #{r : Fin P.rows | P.label r = .pos i}) := by
  obtain ⟨M', hsupp, hsum, hrank⟩ := P.exists_rectangle_matrix_decomp u v hu hv
  have hneg (i : ι) : M' (.neg i) = 0 := by
    have hcard : #{r : Fin P.rows | P.label r = .neg i} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hlab
      have := hmono r
      rw [hlab] at this
      simp at this
    exact Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hcard ▸ hrank (.neg i)))
  refine ⟨fun i => M' (.pos i), fun i a b h => hsupp (.pos i) a b h, ?_, fun i => hrank (.pos i)⟩
  rw [← hsum]
  have heq : ∑ ℓ : SpanLiteral ι, M' ℓ = (∑ i : ι, M' (.pos i)) + (∑ i : ι, M' (.neg i)) := by
    rw [← SpanLiteral.equivSum.symm.sum_comp, Fintype.sum_sum_type]
    rfl
  rw [heq]
  simp [hneg]

/-- **Exact rectangle-rank characterization of general span program size:** a Boolean function `f`
on a finite variable set `ι` is computed by a span program over `K` with at most `m` rows iff the
all-ones matrix on `f⁻¹(1) × f⁻¹(0)` decomposes as `∑ ℓ, M ℓ` with each `M ℓ` supported on the
literal combinatorial rectangle `{(x, y) | ℓ.eval x = true ∧ ℓ.eval y = false}` and
`∑ ℓ, (M ℓ).rank ≤ m`. -/
theorem exists_spanProgram_iff_exists_rect_decomp [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (m : ℕ) :
    (∃ P : SpanProgram K ι, P.Computes f ∧ P.rows ≤ m) ↔
      ∃ M : SpanLiteral ι → Matrix {x // f x = true} {y // f y = false} K,
        (∀ ℓ x y, M ℓ x y ≠ 0 → ℓ.eval x.1 = true ∧ ℓ.eval y.1 = false) ∧
        (∑ ℓ : SpanLiteral ι, M ℓ = Matrix.of fun _ _ => 1) ∧
        (∑ ℓ : SpanLiteral ι, (M ℓ).rank ≤ m) := by
  classical
  constructor
  · rintro ⟨P, hP, hrows⟩
    obtain ⟨M, hsupp, hsum, hrank⟩ := P.exists_rectangle_matrix_decomp
      (fun x : {x // f x = true} => x.1) (fun y : {y // f y = false} => y.1)
      (fun x => (hP x.1).mpr x.2) (fun y h => by have := (hP y.1).mp h; simp [y.2] at this)
    refine ⟨M, hsupp, hsum, ?_⟩
    calc
      ∑ ℓ : SpanLiteral ι, (M ℓ).rank
        ≤ ∑ ℓ : SpanLiteral ι, #{r : Fin P.rows | P.label r = ℓ} :=
          Finset.sum_le_sum fun ℓ _ => hrank ℓ
      _ = P.rows := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := P.label) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _), Finset.card_fin]
      _ ≤ m := hrows
  · rintro ⟨M, hsupp, hsum, hrank⟩
    choose A B hAB using fun ℓ => Matrix.exists_eq_mul_rank (M ℓ)
    have hBzero (ℓ : SpanLiteral ι) (y : {y // f y = false}) (hy : ℓ.eval y.1 = true)
        (k : Fin (M ℓ).rank) : B ℓ k y = 0 := by
      have hArank : (M ℓ).rank ≤ (A ℓ).rank := by
        have hmul := Matrix.rank_mul_le_left (A ℓ) (B ℓ)
        exact (congrArg Matrix.rank (hAB ℓ)).trans_le hmul
      have hinj := mulVec_injective_of_le_rank (A ℓ) hArank
      have hmul : (A ℓ) *ᵥ (fun k => B ℓ k y) = (A ℓ) *ᵥ 0 := by
        rw [Matrix.mulVec_zero]
        ext x
        have hMx : M ℓ x y = 0 := by
          by_contra hne
          have := (hsupp ℓ x y hne).2
          rw [hy] at this
          exact Bool.noConfusion this
        simpa [hAB ℓ, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hMx
      exact congrFun (hinj hmul) k
    let Idx := (ℓ : SpanLiteral ι) × Fin (M ℓ).rank
    let eRow : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let eCol : {y // f y = false} ≃ Fin (Fintype.card {y // f y = false}) := Fintype.equivFin _
    let P : SpanProgram K ι :=
      { rows := Fintype.card Idx
        cols := Fintype.card {y // f y = false}
        matrix := Matrix.of fun r c => B (eRow.symm r).1 (eRow.symm r).2 (eCol.symm c)
        label := fun r => (eRow.symm r).1
        target := fun _ => 1 }
    refine ⟨P, fun x => ?_, ?_⟩
    · cases hfx : f x
      · simp only [Bool.false_eq_true, iff_false]
        let y : {y // f y = false} := ⟨x, hfx⟩
        refine P.not_accepts_of_exists_nullVector
          (Pi.single (eCol y) (1 : K) : Fin P.cols → K) ?_ ?_
        · simp [P, dotProduct, Pi.single_apply]
        · intro r hr
          change ∑ c : Fin P.cols,
              P.matrix r c * (Pi.single (eCol y) (1 : K) : Fin P.cols → K) c = 0
          rw [Finset.sum_eq_single (eCol y)]
          · simp [P, hBzero (eRow.symm r).1 y hr (eRow.symm r).2]
          · intro c _ hc
            simp [Pi.single_eq_of_ne hc]
          · intro hc
            exact absurd (Finset.mem_univ (eCol y)) hc
      · simp only [iff_true]
        let x' : {x // f x = true} := ⟨x, hfx⟩
        rw [P.accepts_iff_exists_vecMul]
        refine ⟨fun r => if (eRow.symm r).1.eval x = true then
            A (eRow.symm r).1 x' (eRow.symm r).2 else 0, ?_, ?_⟩
        · intro r hr
          simp only [P] at hr
          simp [hr]
        · ext c
          let y := eCol.symm c
          let term : Idx → K := fun p =>
            (if p.1.eval x = true then A p.1 x' p.2 else 0) * B p.1 p.2 y
          have hsum_idx : (∑ r : Fin P.rows, term (eRow.symm r)) =
              ∑ ℓ : SpanLiteral ι, ∑ k : Fin (M ℓ).rank, term ⟨ℓ, k⟩ := by
            rw [← eRow.sum_comp]
            simp only [Equiv.symm_apply_apply]
            exact Fintype.sum_sigma _
          change (∑ r : Fin P.rows, term (eRow.symm r)) = 1
          rw [hsum_idx]
          have hterm (ℓ : SpanLiteral ι) :
              ∑ k : Fin (M ℓ).rank, term ⟨ℓ, k⟩ = M ℓ x' y := by
            by_cases hℓ : ℓ.eval x = true
            · simp only [term, hℓ, ↓reduceIte]
              simpa [Matrix.mul_apply] using (congrFun (congrFun (hAB ℓ) x') y).symm
            · have hzero : ∑ k : Fin (M ℓ).rank, term ⟨ℓ, k⟩ = 0 :=
                Finset.sum_eq_zero fun k _ => by simp [term, hℓ]
              rw [hzero]
              symm
              by_contra hne
              exact hℓ (hsupp ℓ x' y hne).1
          simp_rw [hterm]
          simpa [Matrix.sum_apply] using congrFun (congrFun hsum x') y
    · change Fintype.card Idx ≤ m
      simpa [Idx, Fintype.card_sigma] using hrank

/-- **Exact rectangle-rank characterization of monotone span program size:** a Boolean function `f`
on a finite variable set `ι` is computed by a monotone span program over `K` with at most `m` rows
iff the all-ones matrix on `f⁻¹(1) × f⁻¹(0)` decomposes as `∑ i, M i` with each `M i` supported on
the monotone combinatorial rectangle `ExceedsAt x y i` and `∑ i, (M i).rank ≤ m`. -/
theorem exists_monotoneSpanProgram_iff_exists_rect_decomp [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (m : ℕ) :
    (∃ P : SpanProgram K ι, P.IsMonotone ∧ P.Computes f ∧ P.rows ≤ m) ↔
      ∃ M : ι → Matrix {x // f x = true} {y // f y = false} K,
        (∀ i x y, M i x y ≠ 0 → ExceedsAt x.1 y.1 i) ∧
        (∑ i : ι, M i = Matrix.of fun _ _ => 1) ∧
        (∑ i : ι, (M i).rank ≤ m) := by
  classical
  constructor
  · rintro ⟨P, hmono, hP, hrows⟩
    obtain ⟨M, hsupp, hsum, hrank⟩ := hmono.exists_rectangle_matrix_decomp
      (fun x : {x // f x = true} => x.1) (fun y : {y // f y = false} => y.1)
      (fun x => (hP x.1).mpr x.2) (fun y h => by have := (hP y.1).mp h; simp [y.2] at this)
    refine ⟨M, hsupp, hsum, ?_⟩
    have hcount : ∑ i : ι, #{r : Fin P.rows | P.label r = .pos i} = P.rows := by
      have hcard :
          P.rows = ∑ i : ι, #{r : Fin P.rows | (P.label r).var = i} :=
        (Finset.card_fin P.rows).symm.trans
          (Finset.card_eq_sum_card_fiberwise (f := fun r => (P.label r).var) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _))
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hcard.symm
      congr 1
      ext r
      have hpos := SpanLiteral.eq_pos_of_isPos (hmono r)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [h]; rfl
      · intro h; rw [hpos, h]
    calc
      ∑ i : ι, (M i).rank ≤ ∑ i : ι, #{r : Fin P.rows | P.label r = .pos i} :=
        Finset.sum_le_sum fun i _ => hrank i
      _ = P.rows := hcount
      _ ≤ m := hrows
  · rintro ⟨M, hsupp, hsum, hrank⟩
    choose A B hAB using fun i => Matrix.exists_eq_mul_rank (M i)
    have hBzero (i : ι) (y : {y // f y = false}) (hy : y.1 i = true)
        (k : Fin (M i).rank) : B i k y = 0 := by
      have hArank : (M i).rank ≤ (A i).rank := by
        have hmul := Matrix.rank_mul_le_left (A i) (B i)
        exact (congrArg Matrix.rank (hAB i)).trans_le hmul
      have hinj := mulVec_injective_of_le_rank (A i) hArank
      have hmul : (A i) *ᵥ (fun k => B i k y) = (A i) *ᵥ 0 := by
        rw [Matrix.mulVec_zero]
        ext x
        have hMx : M i x y = 0 := by
          by_contra hne
          have := (hsupp i x y hne).2
          rw [hy] at this
          exact Bool.noConfusion this
        simpa [hAB i, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hMx
      exact congrFun (hinj hmul) k
    let Idx := (i : ι) × Fin (M i).rank
    let eRow : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let eCol : {y // f y = false} ≃ Fin (Fintype.card {y // f y = false}) := Fintype.equivFin _
    let P : SpanProgram K ι :=
      { rows := Fintype.card Idx
        cols := Fintype.card {y // f y = false}
        matrix := Matrix.of fun r c => B (eRow.symm r).1 (eRow.symm r).2 (eCol.symm c)
        label := fun r => SpanLiteral.pos (eRow.symm r).1
        target := fun _ => 1 }
    refine ⟨P, fun _ => rfl, fun x => ?_, ?_⟩
    · cases hfx : f x
      · simp only [Bool.false_eq_true, iff_false]
        let y : {y // f y = false} := ⟨x, hfx⟩
        refine P.not_accepts_of_exists_nullVector
          (Pi.single (eCol y) (1 : K) : Fin P.cols → K) ?_ ?_
        · simp [P, dotProduct, Pi.single_apply]
        · intro r hr
          change ∑ c : Fin P.cols,
              P.matrix r c * (Pi.single (eCol y) (1 : K) : Fin P.cols → K) c = 0
          rw [Finset.sum_eq_single (eCol y)]
          · simp [P, hBzero (eRow.symm r).1 y hr (eRow.symm r).2]
          · intro c _ hc
            simp [Pi.single_eq_of_ne hc]
          · intro hc
            exact absurd (Finset.mem_univ (eCol y)) hc
      · simp only [iff_true]
        let x' : {x // f x = true} := ⟨x, hfx⟩
        rw [P.accepts_iff_exists_vecMul]
        refine ⟨fun r => if x (eRow.symm r).1 = true then
            A (eRow.symm r).1 x' (eRow.symm r).2 else 0, ?_, ?_⟩
        · intro r hr
          simp only [P, SpanLiteral.eval_pos] at hr
          simp [hr]
        · ext c
          let y := eCol.symm c
          let term : Idx → K := fun p =>
            (if x p.1 = true then A p.1 x' p.2 else 0) * B p.1 p.2 y
          have hsum_idx : (∑ r : Fin P.rows, term (eRow.symm r)) =
              ∑ i : ι, ∑ k : Fin (M i).rank, term ⟨i, k⟩ := by
            rw [← eRow.sum_comp]
            simp only [Equiv.symm_apply_apply]
            exact Fintype.sum_sigma _
          change (∑ r : Fin P.rows, term (eRow.symm r)) = 1
          rw [hsum_idx]
          have hterm (i : ι) :
              ∑ k : Fin (M i).rank, term ⟨i, k⟩ = M i x' y := by
            by_cases hi : x i = true
            · simp only [term, hi, ↓reduceIte]
              simpa [Matrix.mul_apply] using (congrFun (congrFun (hAB i) x') y).symm
            · have hzero : ∑ k : Fin (M i).rank, term ⟨i, k⟩ = 0 :=
                Finset.sum_eq_zero fun k _ => by simp [term, hi]
              rw [hzero]
              symm
              by_contra hne
              exact hi (hsupp i x' y hne).1
          simp_rw [hterm]
          simpa [Matrix.sum_apply] using congrFun (congrFun hsum x') y
    · change Fintype.card Idx ≤ m
      simpa [Idx, Fintype.card_sigma] using hrank

/-- **Weighted combinatorial-rectangle matrix-rank lower bound:** for any matrix `C : Matrix U V K`
on accepted inputs `u` and rejected inputs `v`, `C.rank` is bounded by the sum over literals `ℓ` of
the rank of `C` restricted to `ℓ`'s combinatorial rectangle times the number of rows labeled `ℓ`. -/
theorem rank_le_sum_rank_restrict_mul_count [Fintype ι] [DecidableEq ι] [Fintype V]
    (P : SpanProgram K ι) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (u a)) (hv : ∀ b, ¬ P.Accepts (v b)) (C : Matrix U V K) :
    C.rank ≤
      ∑ ℓ : SpanLiteral ι,
        (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C).rank *
          #{r : Fin P.rows | P.label r = ℓ} := by
  obtain ⟨M, hsupp, hsum, hrank⟩ := P.exists_rectangle_matrix_decomp u v hu hv
  have hC : C = ∑ ℓ : SpanLiteral ι,
      hadamard (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C) (M ℓ) := by
    ext a b
    have h1 := congrFun (congrFun hsum a) b
    simp only [Matrix.sum_apply, Matrix.of_apply] at h1
    have hterm (ℓ : SpanLiteral ι) :
        restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C a b * M ℓ a b =
          C a b * M ℓ a b := by
      unfold restrictRect
      by_cases h : ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false
      · simp [h]
      · have h0 : M ℓ a b = 0 := by
          by_contra hne
          exact h (hsupp ℓ a b hne)
        simp [h0]
    simp only [Matrix.sum_apply, hadamard, Matrix.of_apply]
    calc
      C a b = C a b * 1 := (mul_one _).symm
      _ = C a b * ∑ ℓ : SpanLiteral ι, M ℓ a b := by rw [← h1]
      _ = ∑ ℓ : SpanLiteral ι, C a b * M ℓ a b := Finset.mul_sum _ _ _
      _ = ∑ ℓ : SpanLiteral ι,
            restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C a b *
              M ℓ a b :=
          Finset.sum_congr rfl fun ℓ _ => (hterm ℓ).symm
  calc
    C.rank
      = (∑ ℓ : SpanLiteral ι,
          hadamard (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C)
            (M ℓ)).rank := congrArg Matrix.rank hC
    _ ≤ ∑ ℓ : SpanLiteral ι,
          (hadamard (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C)
            (M ℓ)).rank := rank_sum_le _ _
    _ ≤ ∑ ℓ : SpanLiteral ι,
          (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C).rank *
            (M ℓ).rank := Finset.sum_le_sum fun ℓ _ => rank_hadamard_le _ _
    _ ≤ ∑ ℓ : SpanLiteral ι,
          (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C).rank *
            #{r : Fin P.rows | P.label r = ℓ} :=
        Finset.sum_le_sum fun ℓ _ => Nat.mul_le_mul_left _ (hrank ℓ)

/-- **Uniform combinatorial-rectangle matrix-rank lower bound:** if every literal rectangle
restriction of `C : Matrix U V K` has rank at most `ρ`, then `C.rank ≤ ρ * P.rows`. -/
theorem rank_le_rows_mul_max_rect_rank [Finite ι] [Fintype V]
    (P : SpanProgram K ι) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (u a)) (hv : ∀ b, ¬ P.Accepts (v b)) (C : Matrix U V K) {ρ : ℕ}
    (hρ : ∀ ℓ : SpanLiteral ι,
      (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C).rank ≤ ρ) :
    C.rank ≤ ρ * P.rows := by
  have := Fintype.ofFinite ι
  classical
  calc
    C.rank
      ≤ ∑ ℓ : SpanLiteral ι,
          (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C).rank *
            #{r : Fin P.rows | P.label r = ℓ} :=
        P.rank_le_sum_rank_restrict_mul_count u v hu hv C
    _ ≤ ∑ ℓ : SpanLiteral ι, ρ * #{r : Fin P.rows | P.label r = ℓ} :=
        Finset.sum_le_sum fun ℓ _ => Nat.mul_le_mul_right _ (hρ ℓ)
    _ = ρ * ∑ ℓ : SpanLiteral ι, #{r : Fin P.rows | P.label r = ℓ} :=
        (Finset.mul_sum _ _ _).symm
    _ = ρ * P.rows := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := P.label) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _), Finset.card_fin]

/-- **Monotone combinatorial-rectangle matrix-rank lower bound:** for a monotone span program `P`,
if every variable's monotone rectangle restriction `ExceedsAt (u a) (v b) i` of `C` has rank at
most `ρ`, then `C.rank ≤ ρ * P.rows`. -/
theorem IsMonotone.rank_le_rows_mul_max_rect_rank [Finite ι] [Fintype V]
    {P : SpanProgram K ι} (hmono : P.IsMonotone) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (u a)) (hv : ∀ b, ¬ P.Accepts (v b)) (C : Matrix U V K) {ρ : ℕ}
    (hρ : ∀ i : ι, (restrictRect (fun a b => ExceedsAt (u a) (v b) i) C).rank ≤ ρ) :
    C.rank ≤ ρ * P.rows := by
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι
  have hneg (i : ι) : #{r : Fin P.rows | P.label r = .neg i} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hlab
    have := hmono r
    rw [hlab] at this
    simp at this
  have hcount : ∑ i : ι, #{r : Fin P.rows | P.label r = .pos i} = P.rows := by
    have hall :
        ∑ ℓ : SpanLiteral ι, #{r : Fin P.rows | P.label r = ℓ} = P.rows := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := P.label) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_fin]
    have hsplit :
        ∑ ℓ : SpanLiteral ι, #{r : Fin P.rows | P.label r = ℓ} =
          (∑ i : ι, #{r : Fin P.rows | P.label r = .pos i}) +
            (∑ i : ι, #{r : Fin P.rows | P.label r = .neg i}) := by
      rw [← SpanLiteral.equivSum.symm.sum_comp, Fintype.sum_sum_type]
      rfl
    have hpos :
        (∑ i : ι, #{r : Fin P.rows | P.label r = .pos i}) =
          ∑ ℓ : SpanLiteral ι, #{r : Fin P.rows | P.label r = ℓ} := by
      rw [hsplit]
      simp [hneg]
    exact hpos.trans hall
  calc
    C.rank
      ≤ ∑ ℓ : SpanLiteral ι,
          (restrictRect (fun a b => ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false) C).rank *
            #{r : Fin P.rows | P.label r = ℓ} :=
        P.rank_le_sum_rank_restrict_mul_count u v hu hv C
    _ = ∑ i : ι,
          (restrictRect (fun a b => ExceedsAt (u a) (v b) i) C).rank *
            #{r : Fin P.rows | P.label r = .pos i} := by
        rw [← SpanLiteral.equivSum.symm.sum_comp, Fintype.sum_sum_type]
        have hzero :
            ∑ a₂ : ι,
              (restrictRect (fun a b =>
                (SpanLiteral.equivSum.symm (.inr a₂)).eval (u a) = true ∧
                  (SpanLiteral.equivSum.symm (.inr a₂)).eval (v b) = false) C).rank *
                #{r : Fin P.rows | P.label r = SpanLiteral.equivSum.symm (.inr a₂)} = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          change _ * #{r : Fin P.rows | P.label r = .neg i} = 0
          rw [hneg i, mul_zero]
        rw [hzero, add_zero]
        rfl
    _ ≤ ∑ i : ι, ρ * #{r : Fin P.rows | P.label r = .pos i} :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hρ i)
    _ = ρ * ∑ i : ι, #{r : Fin P.rows | P.label r = .pos i} :=
        (Finset.mul_sum _ _ _).symm
    _ = ρ * P.rows := by rw [hcount]

/-- **Separating-subset cut-matrix rank bound:** for any subset of literals `T`, there exists a
matrix `M_T : Matrix U V K` of rank at most `#{r | P.label r ∈ T} ≤ P.rows` taking value `1` on
every pair `(a, b)` whose separating literals all lie in `T` and value `0` on every pair with no
separating literal in `T`. -/
theorem exists_cutMatrix_rank_le [Finite ι] [DecidableEq ι] [Fintype V]
    (P : SpanProgram K ι) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (u a)) (hv : ∀ b, ¬ P.Accepts (v b)) (T : Finset (SpanLiteral ι)) :
    ∃ M_T : Matrix U V K,
      (∀ a b, (∀ ℓ : SpanLiteral ι, ℓ.eval (u a) = true → ℓ.eval (v b) = false → ℓ ∈ T) →
        M_T a b = 1) ∧
      (∀ a b, (∀ ℓ ∈ T, ¬ (ℓ.eval (u a) = true ∧ ℓ.eval (v b) = false)) → M_T a b = 0) ∧
      M_T.rank ≤ #{r : Fin P.rows | P.label r ∈ T} := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hsupp, hsum, hrank⟩ := P.exists_rectangle_matrix_decomp u v hu hv
  refine ⟨∑ ℓ ∈ T, M ℓ, ?_, ?_, ?_⟩
  · intro a b hall
    have h1 := congrFun (congrFun hsum a) b
    simp only [Matrix.sum_apply, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ T) ?_
    intro ℓ _ hℓT
    by_contra hne
    have hsep := hsupp ℓ a b hne
    exact hℓT (hall ℓ hsep.1 hsep.2)
  · intro a b hnone
    simp only [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun ℓ hℓT => ?_
    by_contra hne
    exact hnone ℓ hℓT (hsupp ℓ a b hne)
  · calc
      (∑ ℓ ∈ T, M ℓ).rank ≤ ∑ ℓ ∈ T, (M ℓ).rank := rank_sum_le T M
      _ ≤ ∑ ℓ ∈ T, #{r : Fin P.rows | P.label r = ℓ} :=
          Finset.sum_le_sum fun ℓ _ => hrank ℓ
      _ = #{r : Fin P.rows | P.label r ∈ T} := by
          symm
          rw [Finset.card_eq_sum_card_fiberwise (f := P.label)
            (s := Finset.univ.filter fun r : Fin P.rows => P.label r ∈ T) (t := T)]
          · refine Finset.sum_congr rfl fun ℓ hℓT => ?_
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro h
            exact h ▸ hℓT
          · intro r hr
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact hr

/-- **Essential-variable lower bound:** every variable on which `P.Accepts` depends must label at
least one row of `P`, so `P.rows` is at least the number of essential variables. -/
theorem card_essential_le_rows [DecidableEq ι] (P : SpanProgram K ι) (S : Finset ι)
    (hS : ∀ i ∈ S, ∃ x : ι → Bool,
      P.Accepts x ∧ ¬ P.Accepts (Function.update x i (!x i))) :
    S.card ≤ P.rows := by
  have hex : ∀ i ∈ S, ∃ r : Fin P.rows, (P.label r).var = i := by
    intro i hi
    obtain ⟨x, hx, hnx⟩ := hS i hi
    by_contra hno
    push Not at hno
    apply hnx
    refine Submodule.span_mono ?_ hx
    rintro v ⟨⟨r, hr⟩, rfl⟩
    have hne : (P.label r).var ≠ i := hno r
    have hev : (P.label r).eval (Function.update x i (!x i)) = true := by
      cases hl : P.label r with
      | pos j =>
        have hji : j ≠ i := by simpa [hl, SpanLiteral.var] using hne
        simpa [hl, Function.update_of_ne hji] using hr
      | neg j =>
        have hji : j ≠ i := by simpa [hl, SpanLiteral.var] using hne
        simpa [hl, Function.update_of_ne hji] using hr
    exact ⟨⟨r, hev⟩, rfl⟩
  have hsub : S ⊆ Finset.univ.image (fun r : Fin P.rows => (P.label r).var) := by
    intro i hi
    obtain ⟨r, hr⟩ := hex i hi
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin P.rows))

end RectangleRank

end SpanProgram

namespace MonotoneSpanProgram

section RankLowerBounds

variable {K ι U V : Type*} [Field K]

/-- **Combinatorial-rectangle matrix-rank lower bound for party-indexed monotone span programs:**
if `P` accepts all `bitSupport (u a)` and rejects all `bitSupport (v b)`, and every variable
rectangle restriction `ExceedsAt (u a) (v b) i` of `C` has rank at most `ρ`, then
`C.rank ≤ ρ * P.size`. -/
theorem rank_le_size_mul_max_rect_rank [Fintype ι] [Fintype V]
    (P : MonotoneSpanProgram K ι) (u : U → (ι → Bool)) (v : V → (ι → Bool))
    (hu : ∀ a, P.Accepts (bitSupport (u a))) (hv : ∀ b, ¬ P.Accepts (bitSupport (v b)))
    (C : Matrix U V K) {ρ : ℕ}
    (hρ : ∀ i : ι, (SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) i) C).rank ≤ ρ) :
    C.rank ≤ ρ * P.size := by
  simpa only [P.toSpanProgram_rows] using
    P.toSpanProgram_isMonotone.rank_le_rows_mul_max_rect_rank u v
      (fun a => (P.accepts_toSpanProgram (u a)).mpr (hu a))
      (fun b h => hv b ((P.accepts_toSpanProgram (v b)).mp h)) C hρ

/-- If party `i` is essential to `P`, then `1 ≤ P.rowDim i`. -/
theorem one_le_rowDim_of_essential [DecidableEq ι] (P : MonotoneSpanProgram K ι) {i : ι}
    {s : Finset ι} (hs : P.Accepts (insert i s)) (hns : ¬ P.Accepts s) :
    1 ≤ P.rowDim i := by
  by_contra hlt
  have h0 : P.rowDim i = 0 := by omega
  obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul (insert i s)).mp hs
  apply hns
  rw [P.accepts_iff_exists_vecMul]
  refine ⟨fun j => w ⟨j.1, Finset.mem_insert_of_mem j.2⟩, ?_⟩
  rw [← hw]
  ext c
  simp only [Finset.sum_apply]
  have hL :
      (∑ j : s, (w ⟨j.1, Finset.mem_insert_of_mem j.2⟩ ᵥ* P.matrix j.1) c) =
        ∑ j ∈ s, if h : j ∈ insert i s then (w ⟨j, h⟩ ᵥ* P.matrix j) c else 0 := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => by simp [Finset.mem_insert_of_mem j.2]
  have hR :
      (∑ j : ↥(insert i s), (w j ᵥ* P.matrix j.1) c) =
        ∑ j ∈ insert i s, if h : j ∈ insert i s then (w ⟨j, h⟩ ᵥ* P.matrix j) c else 0 := by
    rw [← Finset.sum_coe_sort (insert i s)]
    refine Finset.sum_congr rfl fun j _ => by simp [j.2]
  rw [hL, hR]
  refine Finset.sum_subset (Finset.subset_insert i s) fun j hj hjns => ?_
  rcases Finset.mem_insert.mp hj with rfl | hjs
  · simp only [Finset.mem_insert_self, ↓reduceDIte, Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun r _ => Fin.elim0 (h0 ▸ r)
  · exact absurd hjs hjns

/-- Essential-variable size lower bound for `MonotoneSpanProgram`. -/
theorem card_essential_le_size [Fintype ι] [DecidableEq ι] (P : MonotoneSpanProgram K ι)
    (S : Finset ι)
    (hS : ∀ i ∈ S, ∃ s : Finset ι, P.Accepts (insert i s) ∧ ¬ P.Accepts s) :
    S.card ≤ P.size := by
  calc
    S.card = ∑ _i ∈ S, 1 := by simp
    _ ≤ ∑ i ∈ S, P.rowDim i := Finset.sum_le_sum fun i hi => by
        obtain ⟨s, hs, hns⟩ := hS i hi
        exact P.one_le_rowDim_of_essential hs hns
    _ ≤ ∑ i : ι, P.rowDim i := Finset.sum_le_sum_of_subset (Finset.subset_univ S)

end RankLowerBounds

end MonotoneSpanProgram

/-! ### Concrete non-vacuity examples, exact rank bounds, and field separation -/

section Examples

/-- Exact lower bound for `n`-bit conjunction (`threshold n n`): every monotone span program
computing it has size at least `n`. -/
theorem threshold_and_size_ge {K : Type*} [Field K] {n : ℕ}
    (P : MonotoneSpanProgram K (Fin n))
    (hP : ∀ x : BitString n,
      P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.threshold n n x = true) :
    n ≤ P.size := by
  have hess : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∃ s : Finset (Fin n), P.Accepts (insert i s) ∧ ¬ P.Accepts s := by
    intro i _
    refine ⟨Finset.univ.erase i, ?_, ?_⟩
    · have huniv : insert i (Finset.univ.erase i) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ i)
      rw [huniv]
      have hsupp : MonotoneSpanProgram.bitSupport (fun _ : Fin n => true) = Finset.univ := by
        ext j; simp
      rw [← hsupp, hP, Cslib.threshold_self]
      simp
    · let x : BitString n := fun j => decide (j ≠ i)
      have hsupp : MonotoneSpanProgram.bitSupport x = Finset.univ.erase i := by
        ext j; simp [x]
      rw [← hsupp, hP, Cslib.threshold_self]
      simp [x]
  simpa using P.card_essential_le_size Finset.univ hess

/-- Explicit size-3 monotone span program for 3-bit majority over any field with `2 ≠ 0`. -/
@[expose] def majority3Program (K : Type*) [Field K] : MonotoneSpanProgram K (Fin 3) where
  tailDim := 1
  rowDim := fun _ => 1
  matrix
    | 0 => !![1, 1]
    | 1 => !![1, -1]
    | 2 => !![0, 1]

@[simp] theorem size_majority3Program (K : Type*) [Field K] :
    (majority3Program K).size = 3 := by
  simp [MonotoneSpanProgram.size, majority3Program]

/-- Over any field with `2 ≠ 0`, `majority3Program K` computes `Cslib.majority 3`. -/
theorem majority3Program_computes {K : Type*} [Field K] [NeZero (2 : K)] (x : BitString 3) :
    (majority3Program K).Accepts (MonotoneSpanProgram.bitSupport x) ↔
      Cslib.majority 3 x = true := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [Cslib.majority_eq_true_iff]
  change (majority3Program K).Accepts (MonotoneSpanProgram.bitSupport x) ↔
    2 ≤ (MonotoneSpanProgram.bitSupport x).card
  set s := MonotoneSpanProgram.bitSupport x
  constructor
  · intro hacc
    by_contra hlt
    have hle : s.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨a, ha⟩
    have ha_acc : (majority3Program K).Accepts {a} := (majority3Program K).accepts_mono ha hacc
    fin_cases a
    · refine (majority3Program K).not_accepts_of_exists_nullVector ![1, -1] rfl (fun i hi => ?_)
        ha_acc
      rw [Finset.mem_singleton.mp hi]
      ext r; fin_cases r
      change ∑ j : Fin 2, (![1, 1] : Fin 2 → K) j * ![1, -1] j = 0
      rw [Fin.sum_univ_two]
      simp
    · refine (majority3Program K).not_accepts_of_exists_nullVector ![1, 1] rfl (fun i hi => ?_)
        ha_acc
      rw [Finset.mem_singleton.mp hi]
      ext r; fin_cases r
      change ∑ j : Fin 2, (![1, -1] : Fin 2 → K) j * ![1, 1] j = 0
      rw [Fin.sum_univ_two]
      simp
    · refine (majority3Program K).not_accepts_of_exists_nullVector ![1, 0] rfl (fun i hi => ?_)
        ha_acc
      rw [Finset.mem_singleton.mp hi]
      ext r; fin_cases r
      change ∑ j : Fin 2, (![0, 1] : Fin 2 → K) j * ![1, 0] j = 0
      rw [Fin.sum_univ_two]
      simp
  · intro hcard
    have hpair : ({0, 1} : Finset (Fin 3)) ⊆ s ∨ ({0, 2} : Finset (Fin 3)) ⊆ s ∨
        ({1, 2} : Finset (Fin 3)) ⊆ s := by
      have hall : ∀ t : Finset (Fin 3), 2 ≤ t.card →
          ({0, 1} : Finset (Fin 3)) ⊆ t ∨ ({0, 2} : Finset (Fin 3)) ⊆ t ∨
            ({1, 2} : Finset (Fin 3)) ⊆ t := by
        decide
      exact hall s hcard
    rcases hpair with h | h | h
    · refine (majority3Program K).accepts_mono h ?_
      rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
      refine ⟨fun _ _ => (2 : K)⁻¹, ?_⟩
      ext c
      simp only [Finset.sum_apply, MonotoneSpanProgram.target]
      rw [Finset.sum_coe_sort ({0, 1} : Finset (Fin 3))
        (fun i => ((fun _ => (2 : K)⁻¹) ᵥ* (majority3Program K).matrix i) c),
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      fin_cases c
      · change (∑ _ : Fin 1, (2 : K)⁻¹ * 1) + (∑ _ : Fin 1, (2 : K)⁻¹ * 1) = 1
        simp only [Fin.sum_univ_one, mul_one]
        field_simp
        ring
      · change (∑ _ : Fin 1, (2 : K)⁻¹ * 1) + (∑ _ : Fin 1, (2 : K)⁻¹ * (-1)) = 0
        simp
    · refine (majority3Program K).accepts_mono h ?_
      rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
      refine ⟨fun i _ => if i.1 = 0 then 1 else -1, ?_⟩
      ext c
      simp only [Finset.sum_apply, MonotoneSpanProgram.target]
      rw [Finset.sum_coe_sort ({0, 2} : Finset (Fin 3))
        (fun i => ((fun _ => if i = 0 then (1 : K) else -1) ᵥ* (majority3Program K).matrix i) c),
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      fin_cases c
      · change (∑ _ : Fin 1, (1 : K) * 1) + (∑ _ : Fin 1, (-1 : K) * 0) = 1
        simp
      · change (∑ _ : Fin 1, (1 : K) * 1) + (∑ _ : Fin 1, (-1 : K) * 1) = 0
        simp
    · refine (majority3Program K).accepts_mono h ?_
      rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
      refine ⟨fun _ _ => 1, ?_⟩
      ext c
      simp only [Finset.sum_apply, MonotoneSpanProgram.target]
      rw [Finset.sum_coe_sort ({1, 2} : Finset (Fin 3))
        (fun i => ((fun _ => (1 : K)) ᵥ* (majority3Program K).matrix i) c),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      fin_cases c
      · change (∑ _ : Fin 1, (1 : K) * 1) + (∑ _ : Fin 1, (1 : K) * 0) = 1
        simp
      · change (∑ _ : Fin 1, (1 : K) * (-1)) + (∑ _ : Fin 1, (1 : K) * 1) = 0
        simp

/-- **Combinatorial-rectangle rank lower bound on `majority 3`:** over any field with `2 ≠ 0`,
applying `MonotoneSpanProgram.rank_le_size_mul_max_rect_rank` to the full-rank matrix
`!![1, 1, 1; 1, 1, -1; 1, -1, 1]` on weight-2 vs weight-1 inputs (whose restriction to every
variable rectangle has rank `1`) proves `3 ≤ P.size`. -/
theorem majority3_monotoneSpanProgram_size_ge_three {K : Type*} [Field K] [NeZero (2 : K)]
    (P : MonotoneSpanProgram K (Fin 3))
    (hP : ∀ x : BitString 3,
      P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.majority 3 x = true) :
    3 ≤ P.size := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  let u : Fin 3 → BitString 3 := fun a i => decide (i ≠ a)
  let v : Fin 3 → BitString 3 := fun b i => decide (i = b)
  let C : Matrix (Fin 3) (Fin 3) K := !![1, 1, 1; 1, 1, -1; 1, -1, 1]
  have hu (a : Fin 3) : P.Accepts (MonotoneSpanProgram.bitSupport (u a)) := by
    rw [hP]
    fin_cases a <;> decide
  have hv (b : Fin 3) : ¬ P.Accepts (MonotoneSpanProgram.bitSupport (v b)) := by
    rw [hP]
    fin_cases b <;> decide
  have hCrank : C.rank = 3 := by
    have hdet : C.det ≠ 0 := by
      have hd : C.det = -4 := by
        simp [C, Matrix.det_fin_three]
        ring
      rw [hd]
      have h4 : (4 : K) = 2 * 2 := by norm_num
      rw [neg_ne_zero, h4]
      exact mul_ne_zero h2 h2
    have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det C).mpr hunit)
    have hker : LinearMap.ker C.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hker0 : Module.finrank K (LinearMap.ker C.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr hker
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [hker0, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    exact hrn
  have hrect (i : Fin 3) :
      (SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) i) C).rank ≤ 1 := by
    fin_cases i
    · change (SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) 0) C).rank ≤ 1
      have hfac :
          SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) 0) C =
            Matrix.vecMulVec ![0, 1, -1] ![0, 1, -1] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [SpanProgram.restrictRect, ExceedsAt, u, v, C, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    · change (SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) 1) C).rank ≤ 1
      have hfac :
          SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) 1) C =
            Matrix.vecMulVec ![1, 0, 1] ![1, 0, 1] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [SpanProgram.restrictRect, ExceedsAt, u, v, C, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    · change (SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) 2) C).rank ≤ 1
      have hfac :
          SpanProgram.restrictRect (fun a b => ExceedsAt (u a) (v b) 2) C =
            Matrix.vecMulVec ![1, 1, 0] ![1, 1, 0] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [SpanProgram.restrictRect, ExceedsAt, u, v, C, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
  have hbound := P.rank_le_size_mul_max_rect_rank u v hu hv C hrect
  rw [hCrank, one_mul] at hbound
  exact hbound

/-- **Exact monotone span program size of `majority 3` over fields with `2 ≠ 0`:** size `3` is
attained and optimal. -/
theorem majority3_monotoneSpanProgram_size_eq_three (K : Type*) [Field K] [NeZero (2 : K)] :
    (∃ P : MonotoneSpanProgram K (Fin 3),
      (∀ x : BitString 3,
        P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.majority 3 x = true) ∧
      P.size = 3) ∧
    (∀ P : MonotoneSpanProgram K (Fin 3),
      (∀ x : BitString 3,
        P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.majority 3 x = true) →
      3 ≤ P.size) :=
  ⟨⟨majority3Program K, majority3Program_computes, size_majority3Program K⟩,
    majority3_monotoneSpanProgram_size_ge_three⟩

/-- **Field separation lower bound over `ZMod 2`:** every monotone span program over `ZMod 2`
computing `majority 3` has size at least `5` (strictly larger than the size `3` achievable over
fields with `2 ≠ 0`). -/
theorem majority3_monotoneSpanProgram_size_zmod2_ge_five
    (P : MonotoneSpanProgram (ZMod 2) (Fin 3))
    (hP : ∀ x : BitString 3,
      P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.majority 3 x = true) :
    5 ≤ P.size := by
  have hz2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
  have hcoeff : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hacc_pair (i j : Fin 3) (hij : i ≠ j) : P.Accepts {i, j} := by
    let x : BitString 3 := fun k => decide (k = i ∨ k = j)
    have hsupp : MonotoneSpanProgram.bitSupport x = {i, j} := by
      ext k; simp [x]
    rw [← hsupp, hP]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hnot_single (i : Fin 3) : ¬ P.Accepts {i} := by
    let x : BitString 3 := fun k => decide (k = i)
    have hsupp : MonotoneSpanProgram.bitSupport x = {i} := by
      ext k; simp [x]
    rw [← hsupp, hP]
    fin_cases i <;> decide
  have hpos (i : Fin 3) : 1 ≤ P.rowDim i := by
    have hj : ∃ j : Fin 3, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hji⟩ := hj
    have hins : insert i ({j} : Finset (Fin 3)) = {i, j} := rfl
    exact P.one_le_rowDim_of_essential (hins ▸ hacc_pair i j hji.symm) (hnot_single j)
  have hsum_pair_sub {i j : Fin 3} (hij : i ≠ j)
      (f : (t : ({i, j} : Finset (Fin 3))) → Fin (P.tailDim + 1) → ZMod 2)
      (k : Fin (P.tailDim + 1)) :
      (∑ t : ({i, j} : Finset (Fin 3)), f t) k =
        f ⟨i, by simp⟩ k + f ⟨j, by simp⟩ k := by
    simp only [Finset.sum_apply]
    have hcoe :
        (∑ t : ({i, j} : Finset (Fin 3)), f t k) =
          ∑ t ∈ ({i, j} : Finset (Fin 3)),
            if h : t ∈ ({i, j} : Finset (Fin 3)) then f ⟨t, h⟩ k else 0 := by
      rw [← Finset.sum_coe_sort ({i, j} : Finset (Fin 3))]
      refine Finset.sum_congr rfl fun t _ => by simp [t.2]
    rw [hcoe, Finset.sum_pair hij]
    simp
  have hvecMul_one {i : Fin 3} (hi1 : P.rowDim i = 1) (v : Fin (P.rowDim i) → ZMod 2) :
      v ᵥ* P.matrix i = v ⟨0, hi1 ▸ Nat.zero_lt_one⟩ • P.matrix i ⟨0, hi1 ▸ Nat.zero_lt_one⟩ := by
    ext k
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, hi1 ▸ Nat.zero_lt_one⟩]
    · intro r _ hr
      exact absurd (Fin.ext (by omega)) hr
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hnot_two_ones (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ¬ (P.rowDim b = 1 ∧ P.rowDim c = 1) := by
    rintro ⟨hb1, hc1⟩
    let rb : Fin (P.rowDim b) := ⟨0, hb1 ▸ Nat.zero_lt_one⟩
    let rc : Fin (P.rowDim c) := ⟨0, hc1 ▸ Nat.zero_lt_one⟩
    let ub : Fin (P.tailDim + 1) → ZMod 2 := P.matrix b rb
    let uc : Fin (P.tailDim + 1) → ZMod 2 := P.matrix c rc
    obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul {b, c}).mp (hacc_pair b c hbc)
    have hsum_bc : w ⟨b, by simp⟩ rb • ub + w ⟨c, by simp⟩ rc • uc = P.target := by
      rw [← hw]
      ext k
      rw [hsum_pair_sub hbc (fun t => w t ᵥ* P.matrix t.1) k,
        hvecMul_one hb1 (w ⟨b, by simp⟩), hvecMul_one hc1 (w ⟨c, by simp⟩)]
      rfl
    have hsingle_ne (x : Fin 3) (hx1 : P.rowDim x = 1) :
        P.matrix x ⟨0, hx1 ▸ Nat.zero_lt_one⟩ ≠ P.target := fun h => hnot_single x <| by
      rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
      refine ⟨fun _ _ => 1, ?_⟩
      ext k
      simp only [Finset.sum_apply, Finset.univ_unique, Finset.sum_singleton]
      have hv := congrFun (hvecMul_one hx1 (fun _ => 1)) k
      simpa [hv] using congrFun h k
    have hub_uc : ub + uc = P.target := by
      rcases hcoeff (w ⟨b, by simp⟩ rb) with hb0 | hb1' <;>
        rcases hcoeff (w ⟨c, by simp⟩ rc) with hc0 | hc1'
      · simp only [hb0, hc0, zero_smul, add_zero] at hsum_bc
        exact absurd hsum_bc.symm P.target_ne_zero
      · simp only [hb0, hc1', zero_smul, one_smul, zero_add] at hsum_bc
        exact absurd hsum_bc (hsingle_ne c hc1)
      · simp only [hb1', hc0, one_smul, zero_smul, add_zero] at hsum_bc
        exact absurd hsum_bc (hsingle_ne b hb1)
      · simpa [hb1', hc1'] using hsum_bc
    have hsingle_acc (v : Fin (P.rowDim a) → ZMod 2) (hv : v ᵥ* P.matrix a = P.target) :
        P.Accepts {a} := by
      rw [P.accepts_iff_exists_vecMul]
      refine ⟨fun t => (Finset.mem_singleton.mp t.2).symm ▸ v, ?_⟩
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact hv
    have hmem_add (x : Fin 3) (hax : a ≠ x) (hx1 : P.rowDim x = 1) :
        ∃ va : Fin (P.rowDim a) → ZMod 2,
          va ᵥ* P.matrix a = P.target + P.matrix x ⟨0, hx1 ▸ Nat.zero_lt_one⟩ := by
      let rx : Fin (P.rowDim x) := ⟨0, hx1 ▸ Nat.zero_lt_one⟩
      obtain ⟨wx, hwx⟩ := (P.accepts_iff_exists_vecMul {a, x}).mp (hacc_pair a x hax)
      let va : Fin (P.rowDim a) → ZMod 2 := wx ⟨a, by simp⟩
      have hwx_eq : va ᵥ* P.matrix a + wx ⟨x, by simp⟩ rx • P.matrix x rx = P.target := by
        rw [← hwx]
        ext k
        rw [hsum_pair_sub hax (fun t => wx t ᵥ* P.matrix t.1) k,
          hvecMul_one hx1 (wx ⟨x, by simp⟩)]
        rfl
      rcases hcoeff (wx ⟨x, by simp⟩ rx) with hx0 | hx1'
      · simp only [hx0, zero_smul, add_zero] at hwx_eq
        exact absurd (hsingle_acc va hwx_eq) (hnot_single a)
      · rw [hx1', one_smul] at hwx_eq
        refine ⟨va, ?_⟩
        ext k
        have hk := congrFun hwx_eq k
        change (va ᵥ* P.matrix a) k + P.matrix x rx k = P.target k at hk
        change (va ᵥ* P.matrix a) k = P.target k + P.matrix x rx k
        rw [← hk, add_assoc, hz2_add_self, add_zero]
    obtain ⟨vb, hvb⟩ := hmem_add b hab hb1
    obtain ⟨vc, hvc⟩ := hmem_add c hac hc1
    have ht_eq : (vb + vc) ᵥ* P.matrix a = P.target := by
      rw [Matrix.add_vecMul, hvb, hvc]
      ext k
      have hk := congrFun hub_uc k
      change ub k + uc k = P.target k at hk
      rw [← hk]
      change (P.target k + ub k) + (P.target k + uc k) = ub k + uc k
      calc
        (P.target k + ub k) + (P.target k + uc k)
          = (P.target k + P.target k) + (ub k + uc k) := by ring
        _ = 0 + (ub k + uc k) := by rw [hz2_add_self]
        _ = ub k + uc k := zero_add _
    exact hnot_single a (hsingle_acc (vb + vc) ht_eq)
  have h01 := hnot_two_ones 2 0 1 (by decide) (by decide) (by decide)
  have h02 := hnot_two_ones 1 0 2 (by decide) (by decide) (by decide)
  have h12 := hnot_two_ones 0 1 2 (by decide) (by decide) (by decide)
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hp2 := hpos 2
  change ∑ i : Fin 3, P.rowDim i ≥ 5
  rw [Fin.sum_univ_three]
  omega

/-- Over `ZMod 2`, `majority 3` is computed by a monotone span program of size `5`, obtained from
the monotone formula `(x₀ ∧ x₁) ∨ (x₂ ∧ (x₀ ∨ x₁))` via linear-size formula simulation. -/
theorem majority3_monotoneSpanProgram_size_zmod2_exists_five :
    ∃ P : MonotoneSpanProgram (ZMod 2) (Fin 3),
      (∀ x : BitString 3,
        P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.majority 3 x = true) ∧
      P.size = 5 := by
  let F : Formula Monotone.signature 3 :=
    Monotone.or (Monotone.and (.input 0) (.input 1))
      (Monotone.and (.input 2) (Monotone.or (.input 0) (.input 1)))
  have hF (x : BitString 3) : F.eval Monotone.interpretation x = Cslib.majority 3 x := by
    have hx : x = ![x 0, x 1, x 2] := by
      ext i; fin_cases i <;> rfl
    rw [hx]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have h0 : F.eval Monotone.interpretation (fun _ => false) = false := by
    rw [hF]; decide
  obtain ⟨P, hP, hsize⟩ := Monotone.exists_monotoneSpanProgram_of_formula (ZMod 2) F h0
  have hP' : ∀ x : BitString 3,
      P.Accepts (MonotoneSpanProgram.bitSupport x) ↔ Cslib.majority 3 x = true := fun x => by
    rw [hP x, hF x]
  have hge : 5 ≤ P.size := majority3_monotoneSpanProgram_size_zmod2_ge_five P hP'
  have hleaf : F.leafSize = 5 := by decide
  exact ⟨P, hP', le_antisymm (hsize.trans_eq hleaf) hge⟩

end Examples

end Cslib.Circuits
