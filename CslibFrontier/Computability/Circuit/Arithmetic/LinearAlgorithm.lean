/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Linear Algorithms, Associated Multigraphs, and Additive Complexity

Formalizes linear straight-line algorithms computing sets of linear forms over a field `F`, their
additive complexity, their associated directed acyclic multigraphs, and normalization.

## Main Definitions

* `LinearOp`: a single linear combination step `uᵢ ← α • uⱼ + β • uₖ` with nonzero coefficients.
* `LinearAlgorithm`: a finite sequence of linear operations in `n` indeterminates.
* `LinearAlgorithm.evalVar`: the linear form `Fin n → F` evaluated at each vertex.
* `LinearAlgorithm.ComputesForm`, `LinearAlgorithm.ComputesMatrix`: computation of linear forms
  up to scalar multiplication.
* `LinearAlgorithm.IsNormalized`: normalized linear algorithms whose left coefficients equal `1`.
* `additiveComplexity`: minimal number of linear operations needed to compute a matrix of forms.
* `LinearAlgorithm.Edge`, `LinearAlgorithm.GraphPath`, `LinearAlgorithm.pathWeight`: the
  associated labelled directed acyclic multigraph and path-weight semantics.
* `LinearAlgorithm.normalize`: converts any linear algorithm into an equivalent normalized one
  of the same length.

## Main Results

* `LinearAlgorithm.evalVar_eq_sum_pathWeight`: expresses each node's linear form as a sum of
  weighted paths from the indeterminates.
* `LinearAlgorithm.card_properEdges_eq_length`: counts proper edges in normalized algorithms.
* `LinearAlgorithm.exists_normalized_computesMatrix`: normalization preserves length and
  computed linear forms.
* `additiveComplexity_le`: every `m × n` matrix (`0 < n`) has additive complexity at most
  `m * (n - 1)`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

/-- A single step `u_i ← α • u_j + β • u_k` at index `i` of a linear algorithm over `F`
in `n` indeterminates, where `α, β ≠ 0` and inputs come from `Fin n ⊕ Fin i`. -/
@[ext]
structure LinearOp (F : Type*) [Zero F] (n i : ℕ) where
  /-- Left input operand (`Fin n ⊕ Fin i`). -/
  left : Fin n ⊕ Fin i
  /-- Right input operand (`Fin n ⊕ Fin i`). -/
  right : Fin n ⊕ Fin i
  /-- Nonzero scalar multiplier for the left operand. -/
  coeffLeft : F
  /-- Nonzero scalar multiplier for the right operand. -/
  coeffRight : F
  coeffLeft_ne_zero : coeffLeft ≠ 0
  coeffRight_ne_zero : coeffRight ≠ 0

/-- A linear algorithm over `F` in `n` indeterminates consists of a sequence of `length`
linear operations `u_i ← α_i u_{j_i} + β_i u_{k_i}` (`i = 0, ..., length - 1`). -/
structure LinearAlgorithm (F : Type*) [Zero F] (n : ℕ) where
  /-- Number of linear combination operations in the algorithm. -/
  length : ℕ
  /-- Sequence of linear operations indexed by step `i : Fin length`. -/
  ops : (i : Fin length) → LinearOp F n i.1

namespace LinearAlgorithm

variable {F : Type*} [Field F] {n : ℕ}

/-- Extensionality for `LinearAlgorithm` when lengths match. -/
theorem ext' {A₁ A₂ : LinearAlgorithm F n} (hlen : A₁.length = A₂.length)
    (hops : ∀ (i : ℕ) (h₁ : i < A₁.length) (h₂ : i < A₂.length),
      A₁.ops ⟨i, h₁⟩ = A₂.ops ⟨i, h₂⟩) : A₁ = A₂ := by
  rcases A₁ with ⟨C₁, ops₁⟩
  rcases A₂ with ⟨C₂, ops₂⟩
  subst hlen
  congr 1
  funext i
  exact hops i.1 i.2 i.2

/-- Complexity of a linear algorithm as its number of linear operations. -/
@[simp]
def complexity (A : LinearAlgorithm F n) : ℕ :=
  A.length

/-- Helper embedding `Fin n ⊕ Fin i → Fin n ⊕ Fin C` for `i ≤ C`. -/
@[expose]
def liftSum {n i C : ℕ} (hi : i ≤ C) : Fin n ⊕ Fin i → Fin n ⊕ Fin C
  | .inl t => .inl t
  | .inr j => .inr ⟨j.1, lt_of_lt_of_le j.2 hi⟩

@[simp]
theorem liftSum_inl {n i C : ℕ} (hi : i ≤ C) (t : Fin n) :
    liftSum (n := n) hi (.inl t) = .inl t := rfl

@[simp]
theorem liftSum_inr {n i C : ℕ} (hi : i ≤ C) (j : Fin i) :
    liftSum (n := n) hi (.inr j) = .inr ⟨j.1, lt_of_lt_of_le j.2 hi⟩ := rfl

private def evalStepAux (A : LinearAlgorithm F n) (i : ℕ) : Fin n → F :=
  if hi : i < A.length then
    let op := A.ops ⟨i, hi⟩
    let evalInput : Fin n ⊕ Fin i → (Fin n → F)
      | .inl t => Pi.single t 1
      | .inr r => evalStepAux A r.1
    op.coeffLeft • evalInput op.left + op.coeffRight • evalInput op.right
  else
    0
termination_by i
decreasing_by
  exact r.2

private theorem evalStepAux_of_lt (A : LinearAlgorithm F n) {i : ℕ} (hi : i < A.length) :
    evalStepAux A i =
      let op := A.ops ⟨i, hi⟩
      let evalInput : Fin n ⊕ Fin i → (Fin n → F)
        | .inl t => Pi.single t 1
        | .inr r => evalStepAux A r.1
      op.coeffLeft • evalInput op.left + op.coeffRight • evalInput op.right := by
  conv_lhs => unfold evalStepAux
  simp [hi]

/-- The linear form `Fin n → F` associated with vertex `u : Fin n ⊕ Fin A.length`
(either an indeterminate `x_t` or an algorithm variable `u_i`). -/
def evalVar (A : LinearAlgorithm F n) : Fin n ⊕ Fin A.length → (Fin n → F)
  | .inl t => Pi.single t 1
  | .inr i => evalStepAux A i.1

@[simp]
theorem evalVar_inl (A : LinearAlgorithm F n) (t : Fin n) :
    A.evalVar (.inl t) = Pi.single t 1 := by
  unfold evalVar
  rfl

theorem evalVar_inr (A : LinearAlgorithm F n) (i : Fin A.length) :
    A.evalVar (.inr i) =
      (A.ops i).coeffLeft • A.evalVar (liftSum i.2.le (A.ops i).left) +
        (A.ops i).coeffRight • A.evalVar (liftSum i.2.le (A.ops i).right) := by
  change evalStepAux A i.1 = _
  rw [evalStepAux_of_lt A i.2]
  dsimp only
  congr 2
  · cases h : (A.ops ⟨i.1, i.2⟩).left <;> rfl
  · cases h : (A.ops ⟨i.1, i.2⟩).right <;> rfl

/-- A linear algorithm `A` computes a linear form `v : Fin n → F` if there exists a vertex `u`
and a scaling constant `γ : F` such that `v = γ • A.evalVar u`. -/
def ComputesForm (A : LinearAlgorithm F n) (v : Fin n → F) : Prop :=
  ∃ (u : Fin n ⊕ Fin A.length) (γ : F), v = γ • A.evalVar u

theorem computesForm_iff (A : LinearAlgorithm F n) (v : Fin n → F) :
    A.ComputesForm v ↔ ∃ (u : Fin n ⊕ Fin A.length) (γ : F), v = γ • A.evalVar u :=
  Iff.rfl

/-- A linear algorithm `A` computes the set of linear forms given by the rows of `Δ`. -/
def ComputesMatrix (A : LinearAlgorithm F n) {m : ℕ} (Δ : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ s : Fin m, A.ComputesForm (Δ s)

theorem computesMatrix_iff (A : LinearAlgorithm F n) {m : ℕ} (Δ : Matrix (Fin m) (Fin n) F) :
    A.ComputesMatrix Δ ↔ ∀ s : Fin m, A.ComputesForm (Δ s) :=
  Iff.rfl

/-- A linear algorithm is normalized if in every operation the left coefficient `α_i` is `1`. -/
def IsNormalized (A : LinearAlgorithm F n) : Prop :=
  ∀ i : Fin A.length, (A.ops i).coeffLeft = 1

theorem isNormalized_iff (A : LinearAlgorithm F n) :
    A.IsNormalized ↔ ∀ i : Fin A.length, (A.ops i).coeffLeft = 1 :=
  Iff.rfl

/-- An edge in the associated labelled multigraph of `A : LinearAlgorithm F n`. -/
@[ext]
structure Edge (A : LinearAlgorithm F n) where
  /-- Step index of the operation whose target is this edge's destination. -/
  step : Fin A.length
  /-- `true` for the right operand edge, `false` for the left operand edge. -/
  isRight : Bool

instance (A : LinearAlgorithm F n) : DecidableEq (Edge A) := fun e₁ e₂ =>
  decidable_of_iff (e₁.step = e₂.step ∧ e₁.isRight = e₂.isRight)
    ⟨fun ⟨h₁, h₂⟩ => Edge.ext h₁ h₂, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance (A : LinearAlgorithm F n) : Fintype (Edge A) :=
  Fintype.ofEquiv (Fin A.length × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.step, e.isRight)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Source vertex of an edge in the associated multigraph. -/
@[expose]
def edgeSrc (A : LinearAlgorithm F n) (e : Edge A) : Fin n ⊕ Fin A.length :=
  if e.isRight then
    liftSum e.step.2.le (A.ops e.step).right
  else
    liftSum e.step.2.le (A.ops e.step).left

/-- Target vertex of an edge in the associated multigraph. -/
@[expose]
def edgeDst {A : LinearAlgorithm F n} (e : Edge A) : Fin n ⊕ Fin A.length :=
  .inr e.step

/-- Edge label `λ(e)` in the associated multigraph. -/
@[expose]
def edgeLabel (A : LinearAlgorithm F n) (e : Edge A) : F :=
  if e.isRight then (A.ops e.step).coeffRight else (A.ops e.step).coeffLeft

@[simp]
theorem edgeLabel_false (A : LinearAlgorithm F n) (i : Fin A.length) :
    A.edgeLabel ⟨i, false⟩ = (A.ops i).coeffLeft := rfl

@[simp]
theorem edgeLabel_true (A : LinearAlgorithm F n) (i : Fin A.length) :
    A.edgeLabel ⟨i, true⟩ = (A.ops i).coeffRight := rfl

/-- An edge is proper when it corresponds to the second (right) operand. -/
def Edge.IsProper {A : LinearAlgorithm F n} (e : Edge A) : Prop :=
  e.isRight = true

instance (A : LinearAlgorithm F n) : DecidablePred (Edge.IsProper (A := A)) :=
  fun e => inferInstanceAs (Decidable (e.isRight = true))

/-- The complexity of a normalized linear algorithm equals the number of proper edges of its
associated multigraph. -/
theorem card_properEdges_eq_length (A : LinearAlgorithm F n) (_hA : A.IsNormalized) :
    Fintype.card { e : Edge A // e.IsProper } = A.length := by
  rw [← Fintype.card_fin A.length]
  exact Fintype.card_congr
    { toFun := fun ⟨e, _⟩ => e.step
      invFun := fun i => ⟨⟨i, true⟩, rfl⟩
      left_inv := fun ⟨⟨s, r⟩, hr⟩ => by
        simp only [Edge.IsProper] at hr
        subst hr
        rfl
      right_inv := fun _ => rfl }

/-- Directed paths of edges in the associated multigraph of `A` from `u` to `v`. -/
inductive GraphPath (A : LinearAlgorithm F n) :
    (Fin n ⊕ Fin A.length) → (Fin n ⊕ Fin A.length) → Type where
  | nil (u : Fin n ⊕ Fin A.length) : GraphPath A u u
  | snoc {u v : Fin n ⊕ Fin A.length} (p : GraphPath A u v) (e : Edge A)
      (h : A.edgeSrc e = v) : GraphPath A u (.inr e.step)

/-- Weight of a directed path: `w(nil) = 1` and `w(π, e) = w(π) * λ(e)`. -/
def pathWeight (A : LinearAlgorithm F n) :
    ∀ {u v : Fin n ⊕ Fin A.length}, GraphPath A u v → F
  | _, _, .nil _ => 1
  | _, _, .snoc p e _ => A.pathWeight p * A.edgeLabel e

@[simp]
theorem pathWeight_nil (A : LinearAlgorithm F n) (u : Fin n ⊕ Fin A.length) :
    A.pathWeight (.nil u) = 1 :=
  pathWeight.eq_1 A u

@[simp]
theorem pathWeight_snoc (A : LinearAlgorithm F n) {u v : Fin n ⊕ Fin A.length}
    (p : GraphPath A u v) (e : Edge A) (h : A.edgeSrc e = v) :
    A.pathWeight (.snoc p e h) = A.pathWeight p * A.edgeLabel e := by
  rw [pathWeight]

theorem edgeSrc_lt {A : LinearAlgorithm F n} {e : Edge A} {j : Fin A.length}
    (h : A.edgeSrc e = .inr j) : j.1 < e.step.1 := by
  rcases e with ⟨i, b⟩
  cases b <;> simp only [edgeSrc, Bool.false_eq_true, ↓reduceIte] at h
  · cases hl : (A.ops i).left with
    | inl t => simp [hl] at h
    | inr r =>
      simp [hl] at h
      have : j = ⟨r.1, lt_of_lt_of_le r.2 i.2.le⟩ := h.symm
      simp [this]
  · cases hr : (A.ops i).right with
    | inl t => simp [hr] at h
    | inr r =>
      simp [hr] at h
      have : j = ⟨r.1, lt_of_lt_of_le r.2 i.2.le⟩ := h.symm
      simp [this]

/-- Equivalence characterizing paths ending at an indeterminate `.inl t`. -/
def pathInlEquiv (A : LinearAlgorithm F n) (u : Fin n ⊕ Fin A.length) (t : Fin n) :
    GraphPath A u (.inl t) ≃ PLift (u = .inl t) where
  toFun p := by
    cases p with
    | nil => exact .up rfl
  invFun h := h.down ▸ .nil u
  left_inv p := by
    cases p with
    | nil => rfl
  right_inv h := by
    rcases h with ⟨rfl⟩
    rfl

/-- Equivalence characterizing paths ending at an algorithm variable `.inr i`. -/
def pathInrEquiv (A : LinearAlgorithm F n) (u : Fin n ⊕ Fin A.length) (i : Fin A.length) :
    GraphPath A u (.inr i) ≃
      PLift (u = .inr i) ⊕ (Σ b : Bool, GraphPath A u (A.edgeSrc ⟨i, b⟩)) where
  toFun p := by
    cases p with
    | nil => exact .inl (.up rfl)
    | snoc q e h =>
      rcases e with ⟨_, b⟩
      exact .inr ⟨b, h ▸ q⟩
  invFun
    | .inl (.up h) => h ▸ .nil u
    | .inr ⟨b, p⟩ => .snoc p ⟨i, b⟩ rfl
  left_inv p := by
    cases p with
    | nil => rfl
    | snoc p e h =>
      rcases e with ⟨j, b⟩
      subst h
      rfl
  right_inv x := by
    rcases x with ⟨h⟩ | ⟨b, p⟩
    · rcases h with ⟨rfl⟩
      rfl
    · rfl

/-- Well-founded construction of the `Fintype` instance on paths ending at `.inr ⟨k, hk⟩`. -/
noncomputable def fintypePathAux (A : LinearAlgorithm F n) (u : Fin n ⊕ Fin A.length) :
    (k : ℕ) → (hk : k < A.length) → Fintype (GraphPath A u (.inr ⟨k, hk⟩))
  | k, hk => by
    classical
    let : ∀ b : Bool, Fintype (GraphPath A u (A.edgeSrc ⟨⟨k, hk⟩, b⟩)) := fun b => by
      cases hsrc : A.edgeSrc ⟨⟨k, hk⟩, b⟩ with
      | inl t => exact Fintype.ofEquiv _ (pathInlEquiv A u t).symm
      | inr j =>
        have hj : j.1 < k := edgeSrc_lt hsrc
        exact fintypePathAux A u j.1 j.2
    exact Fintype.ofEquiv _ (pathInrEquiv A u ⟨k, hk⟩).symm
termination_by k => k

noncomputable instance (A : LinearAlgorithm F n) (u v : Fin n ⊕ Fin A.length) :
    Fintype (GraphPath A u v) :=
  match v with
  | .inl t =>
    let : Decidable (u = .inl t) := Classical.propDecidable _
    Fintype.ofEquiv _ (pathInlEquiv A u t).symm
  | .inr i => fintypePathAux A u i.1 i.2

private def pathInrSplitEquiv (A : LinearAlgorithm F n) (t : Fin n) (i : Fin A.length) :
    GraphPath A (.inl t) (.inr i) ≃
      GraphPath A (.inl t) (A.edgeSrc ⟨i, false⟩) ⊕
        GraphPath A (.inl t) (A.edgeSrc ⟨i, true⟩) where
  toFun p :=
    match p with
    | .snoc q ⟨_, false⟩ h => .inl (h ▸ q)
    | .snoc q ⟨_, true⟩ h => .inr (h ▸ q)
  invFun
    | .inl q => .snoc q ⟨i, false⟩ rfl
    | .inr q => .snoc q ⟨i, true⟩ rfl
  left_inv p := by
    cases p with
    | snoc q e h =>
      rcases e with ⟨j, b⟩
      subst h
      cases b <;> rfl
  right_inv x := by
    cases x <;> rfl

private theorem sum_pathWeight_split (A : LinearAlgorithm F n) (t : Fin n) (i : Fin A.length) :
    ∑ π : GraphPath A (.inl t) (.inr i), A.pathWeight π =
      (A.ops i).coeffLeft *
        (∑ π : GraphPath A (.inl t) (A.edgeSrc ⟨i, false⟩), A.pathWeight π) +
      (A.ops i).coeffRight *
        (∑ π : GraphPath A (.inl t) (A.edgeSrc ⟨i, true⟩), A.pathWeight π) := by
  rw [Fintype.sum_equiv (pathInrSplitEquiv A t i) _ (fun
    | .inl q => A.pathWeight (.snoc q ⟨i, false⟩ rfl)
    | .inr q => A.pathWeight (.snoc q ⟨i, true⟩ rfl)) (fun p => by
      cases p with
      | snoc q f h =>
        rcases f with ⟨j, b⟩
        subst h
        cases b <;> rfl)]
  simp only [Fintype.sum_sum_type, pathWeight_snoc, edgeLabel_false, edgeLabel_true]
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ (A.ops i).coeffLeft,
    mul_comm _ (A.ops i).coeffRight]

private theorem evalVar_eq_sum_pathWeight_aux (A : LinearAlgorithm F n) (t : Fin n) :
    ∀ (k : ℕ) (hk : k < A.length),
      A.evalVar (.inr ⟨k, hk⟩) t = ∑ π : GraphPath A (.inl t) (.inr ⟨k, hk⟩), A.pathWeight π
  | k, hk => by
    classical
    let i : Fin A.length := ⟨k, hk⟩
    rw [sum_pathWeight_split A t i]
    have eval_step :
        A.evalVar (.inr i) t =
          (A.ops i).coeffLeft * A.evalVar (A.edgeSrc ⟨i, false⟩) t +
          (A.ops i).coeffRight * A.evalVar (A.edgeSrc ⟨i, true⟩) t := by
      rw [evalVar_inr]
      simp [edgeSrc]
    rw [eval_step]
    have ih_side : ∀ b : Bool,
        A.evalVar (A.edgeSrc ⟨i, b⟩) t =
          ∑ π : GraphPath A (.inl t) (A.edgeSrc ⟨i, b⟩), A.pathWeight π := fun b => by
      cases hsrc : A.edgeSrc ⟨i, b⟩ with
      | inl t' =>
        rw [evalVar_inl]
        have e : GraphPath A (.inl t) (.inl t') ≃ PLift (t = t') :=
          (pathInlEquiv A (.inl t) t').trans
            { toFun := fun ⟨h⟩ => ⟨by simpa using h⟩
              invFun := fun ⟨h⟩ => ⟨by simp [h]⟩
              left_inv := fun ⟨h⟩ => rfl
              right_inv := fun ⟨h⟩ => rfl }
        rw [Fintype.sum_equiv e _ (fun _ => (1 : F)) (fun p => by cases p; simp)]
        by_cases htt : t = t'
        · subst htt
          simp
        · simp [htt]
      | inr j =>
        exact evalVar_eq_sum_pathWeight_aux A t j.1 j.2
    rw [ih_side false, ih_side true]
termination_by k => k
decreasing_by
  exact edgeSrc_lt hsrc

/-- Expresses the `t`-th coefficient of `A.evalVar (.inr i)` as the sum of weights of all directed
paths from indeterminate `t` to algorithm node `i`. -/
theorem evalVar_eq_sum_pathWeight (A : LinearAlgorithm F n) (i : Fin A.length) (t : Fin n) :
    A.evalVar (.inr i) t = ∑ π : GraphPath A (.inl t) (.inr i), A.pathWeight π :=
  evalVar_eq_sum_pathWeight_aux A t i.1 i.2

private def normScaleAux (A : LinearAlgorithm F n) (i : ℕ) : F :=
  if hi : i < A.length then
    let op := A.ops ⟨i, hi⟩
    let sLeft : F := match op.left with
      | .inl _ => 1
      | .inr r => normScaleAux A r.1
    op.coeffLeft * sLeft
  else
    1
termination_by i
decreasing_by
  exact r.2

private theorem normScaleAux_of_lt (A : LinearAlgorithm F n) {i : ℕ} (hi : i < A.length) :
    normScaleAux A i =
      (A.ops ⟨i, hi⟩).coeffLeft *
        match (A.ops ⟨i, hi⟩).left with
        | .inl _ => 1
        | .inr r => normScaleAux A r.1 := by
  conv_lhs => unfold normScaleAux
  simp [hi]

private theorem normScaleAux_ne_zero (A : LinearAlgorithm F n) (i : ℕ) :
    normScaleAux A i ≠ 0 := by
  by_cases hi : i < A.length
  · rw [normScaleAux_of_lt A hi]
    refine mul_ne_zero (A.ops ⟨i, hi⟩).coeffLeft_ne_zero ?_
    cases h : (A.ops ⟨i, hi⟩).left with
    | inl _ => exact one_ne_zero
    | inr r => exact normScaleAux_ne_zero A r.1
  · unfold normScaleAux
    simp [hi]
termination_by i
decreasing_by
  exact r.2

/-- Vertex scaling constants used to convert any linear algorithm to normal form. -/
def normScale (A : LinearAlgorithm F n) : Fin n ⊕ Fin A.length → F
  | .inl _ => 1
  | .inr i => normScaleAux A i.1

theorem normScale_ne_zero (A : LinearAlgorithm F n) (u : Fin n ⊕ Fin A.length) :
    A.normScale u ≠ 0 := by
  cases u with
  | inl _ => exact one_ne_zero
  | inr i => exact normScaleAux_ne_zero A i.1

/-- The normalized linear algorithm associated with `A`. -/
def normalize (A : LinearAlgorithm F n) : LinearAlgorithm F n where
  length := A.length
  ops i :=
    let op := A.ops i
    let γLeft := A.normScale (liftSum i.2.le op.left)
    let γRight := A.normScale (liftSum i.2.le op.right)
    { left := op.left
      right := op.right
      coeffLeft := 1
      coeffRight := (op.coeffRight * γRight) / (op.coeffLeft * γLeft)
      coeffLeft_ne_zero := one_ne_zero
      coeffRight_ne_zero := div_ne_zero
        (mul_ne_zero op.coeffRight_ne_zero (A.normScale_ne_zero _))
        (mul_ne_zero op.coeffLeft_ne_zero (A.normScale_ne_zero _)) }

theorem normalize_length (A : LinearAlgorithm F n) : A.normalize.length = A.length := by
  unfold normalize; rfl

theorem normalize_isNormalized (A : LinearAlgorithm F n) : A.normalize.IsNormalized := by
  rw [isNormalized_iff]
  intro i
  unfold normalize
  rfl

private theorem normalize_ops (A : LinearAlgorithm F n) (k : ℕ) (hk : k < A.length)
    (hk' : k < A.normalize.length) :
    A.normalize.ops ⟨k, hk'⟩ =
      let op := A.ops ⟨k, hk⟩
      let γLeft := A.normScale (liftSum hk.le op.left)
      let γRight := A.normScale (liftSum hk.le op.right)
      { left := op.left
        right := op.right
        coeffLeft := 1
        coeffRight := (op.coeffRight * γRight) / (op.coeffLeft * γLeft)
        coeffLeft_ne_zero := one_ne_zero
        coeffRight_ne_zero := div_ne_zero
          (mul_ne_zero op.coeffRight_ne_zero (A.normScale_ne_zero _))
          (mul_ne_zero op.coeffLeft_ne_zero (A.normScale_ne_zero _)) } := by
  unfold normalize
  rfl

private theorem evalVar_eq_normScale_smul_aux (A : LinearAlgorithm F n) :
    ∀ (k : ℕ) (hk : k < A.length),
      A.evalVar (.inr ⟨k, hk⟩) =
        A.normScale (.inr ⟨k, hk⟩) •
          A.normalize.evalVar (.inr ⟨k, lt_of_lt_of_le hk A.normalize_length.ge⟩)
  | k, hk => by
    let i : Fin A.length := ⟨k, hk⟩
    have hk' : k < A.normalize.length := lt_of_lt_of_le hk A.normalize_length.ge
    have ih_side : ∀ (v : Fin n ⊕ Fin k),
        A.evalVar (liftSum hk.le v) =
          A.normScale (liftSum hk.le v) •
            A.normalize.evalVar (liftSum hk'.le v) := fun v => by
      cases v with
      | inl t =>
        simp only [liftSum_inl, evalVar_inl]
        have h1 : A.normScale (.inl t) = (1 : F) := by unfold normScale; rfl
        rw [h1, one_smul]
      | inr r => exact evalVar_eq_normScale_smul_aux A r.1 (lt_trans r.2 hk)
    have hγi : A.normScale (.inr i) =
        (A.ops i).coeffLeft * A.normScale (liftSum hk.le (A.ops i).left) := by
      change normScaleAux A k = _
      rw [normScaleAux_of_lt A hk]
      congr 1
      cases h : (A.ops i).left <;> rfl
    rw [evalVar_inr, evalVar_inr]
    change (A.ops i).coeffLeft • A.evalVar (liftSum hk.le (A.ops i).left) +
        (A.ops i).coeffRight • A.evalVar (liftSum hk.le (A.ops i).right) =
      A.normScale (.inr i) •
        ((A.normalize.ops ⟨k, hk'⟩).coeffLeft •
            A.normalize.evalVar (liftSum hk'.le (A.normalize.ops ⟨k, hk'⟩).left) +
          (A.normalize.ops ⟨k, hk'⟩).coeffRight •
            A.normalize.evalVar (liftSum hk'.le (A.normalize.ops ⟨k, hk'⟩).right))
    rw [normalize_ops A k hk hk']
    dsimp only
    rw [ih_side (A.ops i).left, ih_side (A.ops i).right, hγi]
    have hden : (A.ops ⟨k, hk⟩).coeffLeft * A.normScale (liftSum hk.le (A.ops ⟨k, hk⟩).left) ≠ 0 :=
      mul_ne_zero (A.ops ⟨k, hk⟩).coeffLeft_ne_zero (A.normScale_ne_zero _)
    dsimp only [i]
    simp only [smul_add, smul_smul, mul_one]
    congr 2
    rw [mul_div_cancel₀ _ hden]
termination_by k => k
decreasing_by
  exact r.2

theorem evalVar_eq_normScale_smul (A : LinearAlgorithm F n) (u : Fin n ⊕ Fin A.length) :
    A.evalVar u = A.normScale u • A.normalize.evalVar (liftSum A.normalize_length.ge u) := by
  cases u with
  | inl t =>
    simp only [liftSum_inl, evalVar_inl]
    have h1 : A.normScale (.inl t) = (1 : F) := by unfold normScale; rfl
    rw [h1, one_smul]
  | inr i => exact evalVar_eq_normScale_smul_aux A i.1 i.2

/-- Every linear algorithm admits an equivalent normalized linear algorithm of the same length
computing the same set of linear forms. -/
theorem exists_normalized_computesMatrix (A : LinearAlgorithm F n) {m : ℕ}
    {Δ : Matrix (Fin m) (Fin n) F} (hA : A.ComputesMatrix Δ) :
    ∃ A' : LinearAlgorithm F n,
      A'.IsNormalized ∧ A'.length = A.length ∧ A'.ComputesMatrix Δ := by
  refine ⟨A.normalize, A.normalize_isNormalized, A.normalize_length,
    (computesMatrix_iff _ _).mpr fun s => ?_⟩
  rcases (computesForm_iff A (Δ s)).mp ((computesMatrix_iff A Δ).mp hA s) with ⟨u, γ, hu⟩
  refine (computesForm_iff A.normalize (Δ s)).mpr
    ⟨liftSum A.normalize_length.ge u, γ * A.normScale u, ?_⟩
  rw [hu, A.evalVar_eq_normScale_smul u, smul_smul]

/-- Append a single operation at the end of a linear algorithm. -/
@[expose]
def snocOp (A : LinearAlgorithm F n) (op : LinearOp F n A.length) : LinearAlgorithm F n where
  length := A.length + 1
  ops i :=
    if hi : i.1 < A.length then
      A.ops ⟨i.1, hi⟩
    else
      have hEq : i.1 = A.length := by omega
      { left := liftSum hEq.ge op.left
        right := liftSum hEq.ge op.right
        coeffLeft := op.coeffLeft
        coeffRight := op.coeffRight
        coeffLeft_ne_zero := op.coeffLeft_ne_zero
        coeffRight_ne_zero := op.coeffRight_ne_zero }

private theorem evalVar_snocOp_lt (A : LinearAlgorithm F n) (op : LinearOp F n A.length) :
    ∀ (k : ℕ) (hk : k < A.length),
      (A.snocOp op).evalVar (.inr ⟨k, Nat.lt_succ_of_lt hk⟩) = A.evalVar (.inr ⟨k, hk⟩)
  | k, hk => by
    rw [evalVar_inr, evalVar_inr]
    have hops : (A.snocOp op).ops ⟨k, Nat.lt_succ_of_lt hk⟩ = A.ops ⟨k, hk⟩ := by
      simp [snocOp, hk]
    rw [hops]
    have hl : ∀ v : Fin n ⊕ Fin k,
        (A.snocOp op).evalVar (liftSum (Nat.lt_succ_of_lt hk).le v) =
          A.evalVar (liftSum hk.le v) := fun v => by
      cases v with
      | inl t => dsimp only [liftSum]; rw [evalVar_inl, evalVar_inl]
      | inr r => exact evalVar_snocOp_lt A op r.1 (lt_trans r.2 hk)
    rw [hl, hl]
termination_by k => k
decreasing_by
  exact r.2

theorem evalVar_snocOp_lift (A : LinearAlgorithm F n) (op : LinearOp F n A.length)
    (u : Fin n ⊕ Fin A.length) :
    (A.snocOp op).evalVar (liftSum (Nat.le_succ _) u) = A.evalVar u := by
  cases u with
  | inl t => dsimp only [liftSum]; rw [evalVar_inl, evalVar_inl]
  | inr i => exact evalVar_snocOp_lt A op i.1 i.2

theorem evalVar_snocOp_last (A : LinearAlgorithm F n) (op : LinearOp F n A.length) :
    (A.snocOp op).evalVar (.inr ⟨A.length, Nat.lt_succ_self _⟩) =
      op.coeffLeft • A.evalVar op.left + op.coeffRight • A.evalVar op.right := by
  rw [evalVar_inr]
  have hops : (A.snocOp op).ops ⟨A.length, Nat.lt_succ_self _⟩ =
      { left := liftSum le_rfl op.left
        right := liftSum le_rfl op.right
        coeffLeft := op.coeffLeft
        coeffRight := op.coeffRight
        coeffLeft_ne_zero := op.coeffLeft_ne_zero
        coeffRight_ne_zero := op.coeffRight_ne_zero } := by
    simp [snocOp]
  rw [hops]
  dsimp only
  have hl : ∀ v : Fin n ⊕ Fin A.length,
      (A.snocOp op).evalVar (liftSum (Nat.lt_succ_self A.length).le (liftSum le_rfl v)) =
        A.evalVar v := fun v => by
    convert evalVar_snocOp_lift A op v using 2
    cases v <;> rfl
  rw [hl, hl]

/-- Shift a vertex `Fin n ⊕ Fin k` by `offset` on the algorithm-variable summand. -/
@[expose]
def shiftSum {n offset k m : ℕ} (hm : offset + k ≤ m) : Fin n ⊕ Fin k → Fin n ⊕ Fin m
  | .inl t => .inl t
  | .inr j => .inr ⟨offset + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 offset) hm⟩

@[simp]
theorem shiftSum_inl {n offset k m : ℕ} (hm : offset + k ≤ m) (t : Fin n) :
    shiftSum (n := n) hm (.inl t) = .inl t := rfl

@[simp]
theorem shiftSum_inr {n offset k m : ℕ} (hm : offset + k ≤ m) (j : Fin k) :
    shiftSum (n := n) hm (.inr j) =
      .inr ⟨offset + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 offset) hm⟩ := rfl

/-- Sequential composition (disjoint union) of two linear algorithms. -/
@[expose]
def append (A₁ A₂ : LinearAlgorithm F n) : LinearAlgorithm F n where
  length := A₁.length + A₂.length
  ops i :=
    if hi : i.1 < A₁.length then
      A₁.ops ⟨i.1, hi⟩
    else
      have hsub : i.1 - A₁.length < A₂.length := by omega
      let op := A₂.ops ⟨i.1 - A₁.length, hsub⟩
      have hle : A₁.length + (i.1 - A₁.length) ≤ i.1 := by omega
      { left := shiftSum hle op.left
        right := shiftSum hle op.right
        coeffLeft := op.coeffLeft
        coeffRight := op.coeffRight
        coeffLeft_ne_zero := op.coeffLeft_ne_zero
        coeffRight_ne_zero := op.coeffRight_ne_zero }

private theorem evalVar_append_left (A₁ A₂ : LinearAlgorithm F n) :
    ∀ (k : ℕ) (hk : k < A₁.length),
      (A₁.append A₂).evalVar (.inr ⟨k, lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩) =
        A₁.evalVar (.inr ⟨k, hk⟩)
  | k, hk => by
    rw [evalVar_inr, evalVar_inr]
    have hops : (A₁.append A₂).ops ⟨k, lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩ =
        A₁.ops ⟨k, hk⟩ := by
      simp [append, hk]
    rw [hops]
    have hl : ∀ v : Fin n ⊕ Fin k,
        (A₁.append A₂).evalVar (liftSum (lt_of_lt_of_le hk (Nat.le_add_right _ _)).le v) =
          A₁.evalVar (liftSum hk.le v) := fun v => by
      cases v with
      | inl t => dsimp only [liftSum]; rw [evalVar_inl, evalVar_inl]
      | inr r => exact evalVar_append_left A₁ A₂ r.1 (lt_trans r.2 hk)
    rw [hl, hl]
termination_by k => k
decreasing_by
  exact r.2

theorem computesForm_append_left (A₁ A₂ : LinearAlgorithm F n) {v : Fin n → F}
    (hv : A₁.ComputesForm v) : (A₁.append A₂).ComputesForm v := by
  rcases (computesForm_iff A₁ v).mp hv with ⟨u, γ, rfl⟩
  refine (computesForm_iff (A₁.append A₂) _).mpr ⟨liftSum (Nat.le_add_right _ _) u, γ, ?_⟩
  congr 1
  cases u with
  | inl t => dsimp only [liftSum]; rw [evalVar_inl, evalVar_inl]
  | inr i => exact (evalVar_append_left A₁ A₂ i.1 i.2).symm

private theorem append_right_op_eq (A₁ A₂ : LinearAlgorithm F n)
    (i : Fin (A₁.append A₂).length) (k : ℕ) (hk : k < A₂.length) (hi : i.1 = A₁.length + k)
    (hle_out : A₁.length + k ≤ (A₁.append A₂).length) :
    ((A₁.append A₂).ops i).coeffLeft = (A₂.ops ⟨k, hk⟩).coeffLeft ∧
      ((A₁.append A₂).ops i).coeffRight = (A₂.ops ⟨k, hk⟩).coeffRight ∧
      liftSum i.2.le ((A₁.append A₂).ops i).left =
        shiftSum hle_out (A₂.ops ⟨k, hk⟩).left ∧
      liftSum i.2.le ((A₁.append A₂).ops i).right =
        shiftSum hle_out (A₂.ops ⟨k, hk⟩).right := by
  have hnot : ¬ (i.1 < A₁.length) := by omega
  have hsub : i.1 - A₁.length < A₂.length := by omega
  have hops_sub : i.1 - A₁.length = k := by omega
  have hgen : ∀ (j : ℕ) (hj : j < A₂.length) (hjk : j = k) (hle : A₁.length + j ≤ i.1),
      (A₂.ops ⟨j, hj⟩).coeffLeft = (A₂.ops ⟨k, hk⟩).coeffLeft ∧
        (A₂.ops ⟨j, hj⟩).coeffRight = (A₂.ops ⟨k, hk⟩).coeffRight ∧
        liftSum i.2.le (shiftSum hle (A₂.ops ⟨j, hj⟩).left) =
          shiftSum hle_out (A₂.ops ⟨k, hk⟩).left ∧
        liftSum i.2.le (shiftSum hle (A₂.ops ⟨j, hj⟩).right) =
          shiftSum hle_out (A₂.ops ⟨k, hk⟩).right := by
    intro j hj hjk hle
    subst hjk
    refine ⟨rfl, rfl, ?_, ?_⟩
    · cases (A₂.ops ⟨j, hj⟩).left <;> rfl
    · cases (A₂.ops ⟨j, hj⟩).right <;> rfl
  have hres := hgen (i.1 - A₁.length) hsub hops_sub (by omega)
  simp only [append, hnot, ↓reduceDIte]
  exact hres

private theorem evalVar_append_right (A₁ A₂ : LinearAlgorithm F n) :
    ∀ (k : ℕ) (hk : k < A₂.length),
      (A₁.append A₂).evalVar (.inr ⟨A₁.length + k, Nat.add_lt_add_left hk A₁.length⟩) =
        A₂.evalVar (.inr ⟨k, hk⟩)
  | k, hk => by
    let i : Fin (A₁.append A₂).length := ⟨A₁.length + k, Nat.add_lt_add_left hk A₁.length⟩
    have hle_out : A₁.length + k ≤ (A₁.append A₂).length :=
      Nat.add_le_add_left hk.le A₁.length
    change (A₁.append A₂).evalVar (.inr i) = A₂.evalVar (.inr ⟨k, hk⟩)
    rw [evalVar_inr (A₁.append A₂) i, evalVar_inr A₂ ⟨k, hk⟩]
    obtain ⟨hcoeffL, hcoeffR, hleft, hright⟩ :=
      append_right_op_eq A₁ A₂ i k hk rfl hle_out
    rw [hleft, hright, hcoeffL, hcoeffR]
    have hl : ∀ v : Fin n ⊕ Fin k,
        (A₁.append A₂).evalVar (shiftSum hle_out v) =
          A₂.evalVar (liftSum hk.le v) := fun v => by
      cases v with
      | inl t => rw [shiftSum_inl, liftSum_inl, evalVar_inl, evalVar_inl]
      | inr r => exact evalVar_append_right A₁ A₂ r.1 (lt_trans r.2 hk)
    rw [hl, hl]
termination_by k => k
decreasing_by
  exact r.2

theorem computesForm_append_right (A₁ A₂ : LinearAlgorithm F n) {v : Fin n → F}
    (hv : A₂.ComputesForm v) : (A₁.append A₂).ComputesForm v := by
  rcases (computesForm_iff A₂ v).mp hv with ⟨u, γ, rfl⟩
  have hlen : A₁.length + A₂.length ≤ (A₁.append A₂).length := le_rfl
  refine (computesForm_iff (A₁.append A₂) _).mpr ⟨shiftSum hlen u, γ, ?_⟩
  congr 1
  cases u with
  | inl t => rw [shiftSum_inl, evalVar_inl, evalVar_inl]
  | inr i => exact (evalVar_append_right A₁ A₂ i.1 i.2).symm

private noncomputable def buildSumAlgGeTwo (v : Fin n → F) :
    (L : List (Fin n)) → 2 ≤ L.length → (∀ t ∈ L, v t ≠ 0) →
      { A : LinearAlgorithm F n //
        A.length ≤ L.length - 1 ∧
        ∃ u, A.evalVar u = (L.map fun t => v t • Pi.single t 1).sum }
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | [t, s], _, hL =>
    let op : LinearOp F n 0 :=
      { left := .inl t
        right := .inl s
        coeffLeft := v t
        coeffRight := v s
        coeffLeft_ne_zero := hL t (by simp)
        coeffRight_ne_zero := hL s (by simp) }
    let A0 : LinearAlgorithm F n := ⟨0, fun i => Fin.elim0 i⟩
    ⟨A0.snocOp op, le_rfl, .inr ⟨0, Nat.lt_succ_self _⟩, by
      rw [evalVar_snocOp_last, evalVar_inl, evalVar_inl]
      simp only [op, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]⟩
  | t :: s :: r :: rest, _, hL =>
    let ih := buildSumAlgGeTwo v (s :: r :: rest) (by simp) (fun x hx => hL x (by simp [hx]))
    let A' := ih.1
    let u' := ih.2.2.choose
    let hu' := ih.2.2.choose_spec
    let op : LinearOp F n A'.length :=
      { left := .inl t
        right := u'
        coeffLeft := v t
        coeffRight := 1
        coeffLeft_ne_zero := hL t (by simp)
        coeffRight_ne_zero := one_ne_zero }
    ⟨A'.snocOp op, by
      have hlen : A'.length ≤ (s :: r :: rest).length - 1 := ih.2.1
      change A'.length + 1 ≤ (t :: s :: r :: rest).length - 1
      simp only [List.length_cons] at hlen ⊢
      omega,
      .inr ⟨A'.length, Nat.lt_succ_self _⟩, by
        rw [evalVar_snocOp_last, evalVar_inl]
        simp only [op, one_smul, List.map_cons, List.sum_cons]
        change A'.evalVar u' = _ at hu'
        rw [hu']
        simp [List.map_cons, List.sum_cons]⟩

/-- Every linear form `v : Fin n → F` (`0 < n`) can be computed by a linear algorithm of length
at most `n - 1`. -/
theorem exists_computesForm_le (hn : 0 < n) (v : Fin n → F) :
    ∃ A : LinearAlgorithm F n, A.length ≤ n - 1 ∧ A.ComputesForm v := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun t => v t ≠ 0)
  let L := S.toList
  have hv_sum : v = (L.map fun t => v t • Pi.single t 1).sum := by
    ext j
    have hsum : (L.map fun t => v t • Pi.single t (1 : F)).sum j =
        ∑ t ∈ S, (v t • Pi.single t (1 : F)) j := by
      have hlist : (L.map fun t => v t • Pi.single t (1 : F)).sum =
          ∑ t ∈ S, v t • Pi.single t (1 : F) := by
        simp [L]
      rw [hlist, Finset.sum_apply]
    rw [hsum]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnj; exact absurd hj hnj
    · have hvj : v j = 0 := by simpa [S] using hj
      rw [hvj, Finset.sum_eq_zero]
      intro b hb
      split_ifs with hjb
      · subst hjb; exact absurd hb hj
      · rfl
  have hL : ∀ t ∈ L, v t ≠ 0 := by
    intro t ht
    have hmem : t ∈ S := Finset.mem_toList.mp ht
    exact (Finset.mem_filter.mp hmem).2
  have hlen : L.length ≤ n := by
    simpa [L] using S.card_le_univ
  by_cases h2 : 2 ≤ L.length
  · obtain ⟨A, hAlen, u, hu⟩ := buildSumAlgGeTwo v L h2 hL
    refine ⟨A, le_trans hAlen (Nat.sub_le_sub_right hlen 1), ?_⟩
    exact (computesForm_iff A v).mpr ⟨u, 1, by rw [one_smul, hu, ← hv_sum]⟩
  · refine ⟨⟨0, fun i => Fin.elim0 i⟩, Nat.zero_le _, ?_⟩
    have h1 : L.length ≤ 1 := by omega
    cases hL_eq : L with
    | nil =>
      refine (computesForm_iff _ v).mpr ⟨.inl ⟨0, hn⟩, 0, ?_⟩
      rw [hv_sum, hL_eq]
      simp
    | cons t rest =>
      have hrest : rest = [] := by
        rw [hL_eq, List.length_cons] at h1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      refine (computesForm_iff _ v).mpr ⟨.inl t, v t, ?_⟩
      conv_lhs => rw [hv_sum, hL_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [evalVar_inl]

/-- Every `m × n` matrix over `F` (`0 < n`) can be computed by a linear algorithm of length
at most `m * (n - 1)`. -/
theorem exists_computesMatrix_le (hn : 0 < n) {m : ℕ} (Δ : Matrix (Fin m) (Fin n) F) :
    ∃ A : LinearAlgorithm F n, A.length ≤ m * (n - 1) ∧ A.ComputesMatrix Δ := by
  induction m with
  | zero =>
    refine ⟨⟨0, fun i => Fin.elim0 i⟩, Nat.zero_le _,
      (computesMatrix_iff _ _).mpr fun s => Fin.elim0 s⟩
  | succ m ih =>
    let Δ' : Matrix (Fin m) (Fin n) F := fun s => Δ s.castSucc
    obtain ⟨A₁, hA₁len, hA₁comp⟩ := ih Δ'
    obtain ⟨A₂, hA₂len, hA₂comp⟩ := exists_computesForm_le hn (Δ (Fin.last m))
    refine ⟨A₁.append A₂, ?_, (computesMatrix_iff _ _).mpr fun s => ?_⟩
    · change A₁.length + A₂.length ≤ (m + 1) * (n - 1)
      rw [Nat.succ_mul]
      exact Nat.add_le_add hA₁len hA₂len
    · refine Fin.lastCases ?_ (fun s' => ?_) s
      · exact computesForm_append_right A₁ A₂ hA₂comp
      · exact computesForm_append_left A₁ A₂ ((computesMatrix_iff A₁ Δ').mp hA₁comp s')

end LinearAlgorithm

/-- The additive complexity of a matrix of linear forms is the minimal length of a linear
algorithm computing all rows of `Δ`. -/
noncomputable def additiveComplexity {F : Type*} [Field F] {m n : ℕ}
    (Δ : Matrix (Fin m) (Fin n) F) : ℕ :=
  sInf { C : ℕ | ∃ A : LinearAlgorithm F n, A.length = C ∧ A.ComputesMatrix Δ }

theorem additiveComplexity_def {F : Type*} [Field F] {m n : ℕ}
    (Δ : Matrix (Fin m) (Fin n) F) :
    additiveComplexity Δ =
      sInf { C : ℕ | ∃ A : LinearAlgorithm F n, A.length = C ∧ A.ComputesMatrix Δ } := by
  unfold additiveComplexity
  rfl

/-- Every `m × n` matrix of linear forms (`0 < n`) has additive complexity at most `m * (n - 1)`. -/
theorem additiveComplexity_le {F : Type*} [Field F] {m n : ℕ} (hn : 0 < n)
    (Δ : Matrix (Fin m) (Fin n) F) :
    additiveComplexity Δ ≤ m * (n - 1) := by
  obtain ⟨A, hlen, hcomp⟩ := LinearAlgorithm.exists_computesMatrix_le hn Δ
  rw [additiveComplexity_def]
  exact le_trans (Nat.sInf_le ⟨A, rfl, hcomp⟩) hlen

/-- If `0 < n`, every `m × n` matrix of linear forms admits an optimal linear algorithm achieving
`additiveComplexity Δ`. -/
theorem exists_optimal {F : Type*} [Field F] {m n : ℕ} (hn : 0 < n)
    (Δ : Matrix (Fin m) (Fin n) F) :
    ∃ A : LinearAlgorithm F n, A.ComputesMatrix Δ ∧ A.length = additiveComplexity Δ := by
  have hne : { C : ℕ | ∃ A : LinearAlgorithm F n, A.length = C ∧ A.ComputesMatrix Δ }.Nonempty := by
    obtain ⟨A, _, hcomp⟩ := LinearAlgorithm.exists_computesMatrix_le hn Δ
    exact ⟨A.length, A, rfl, hcomp⟩
  obtain ⟨A, hlen, hcomp⟩ := Nat.sInf_mem hne
  rw [← additiveComplexity_def] at hlen
  exact ⟨A, hcomp, hlen⟩

end CslibFrontier.Computability.Circuit.Arithmetic
