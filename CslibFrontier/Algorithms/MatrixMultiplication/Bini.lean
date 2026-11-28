module

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bini's Approximate Bilinear Algorithm and Matrix Multiplication Exponent Bound

Formalizes characteristic-free conversion from order-`h` tensor degenerations to exact tensor rank
(`R(T) ≤ C(h + 2, 2) * r`), Bini's approximate bilinear algorithms for partial `2 × 2` matrix
multiplication (`5` products) and `⟨2, 2, 3⟩` matrix multiplication (`10` products), the general
exponent bound `ω ≤ 3 log_{kmn} r` from border rank, and the resulting upper bound `ω ≤ 2.78` over
every field.

## Main definitions

* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.modXSqTensor`: the `2 × 2 × 2` tensor for
  multiplication of linear polynomials modulo `X^2`.
* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.partialMMTensor`: the partial `2 × 2` matrix
  multiplication tensor computing three of the four output entries.

## Main results

* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.rank_three_modXSqTensor`,
  `not_rank_two_modXSqTensor`, `isDegen_one_modXSqTensor`: exact rank `3` versus order-`1` border
  rank at most `2` for linear polynomial multiplication modulo `X^2`.
* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.bini_isDegen_partialMM`: order-`1`
  approximation of `partialMMTensor` with `5` products over any commutative ring.
* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.bini_isDegen_mm_223`: order-`1`
  approximation of `⟨2, 2, 3⟩` with `10` products over any commutative ring.
* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.rank_choose_mul_of_isDegen`: over any
  commutative ring, an order-`h` degeneration from `unit r` implies exact rank at most
  `(h + 2).choose 2 * r`.
* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.omega_le_three_mul_log_of_isDegen`:
  asymptotic matrix multiplication exponent bound `ω ≤ 3 log_{kmn} r` from any degeneration
  `IsDegen h ⟨k, m, n⟩ ⟨r⟩`.
* `CslibFrontier.Algorithms.MatrixMultiplication.Bini.omega_le_278`: `ω ≤ 2.78` over every field.
-/

public section

namespace CslibFrontier.Algorithms.MatrixMultiplication.Bini

open Cslib.Tensor Cslib.Circuits.Arithmetic.MatrixMultiplication Polynomial
open scoped BigOperators

section ModXSq

/-- The `2 × 2 × 2` tensor for multiplication of degree-1 polynomials modulo `X^2`:
`z_0 = a_0 b_0`, `z_1 = a_1 b_0 + a_0 b_1`. -/
def modXSqTensor (R : Type*) [Zero R] [One R] :
    Cslib.Tensor R (Fin 2) (Fin 2) (Fin 2) :=
  fun a b c =>
    match a.val, b.val, c.val with
    | 0, 0, 0 => 1
    | 0, 1, 1 => 1
    | 1, 0, 1 => 1
    | _, _, _ => 0

/-- `modXSqTensor R` has exact rank at most `3` over any commutative ring `R`. -/
theorem rank_three_modXSqTensor (R : Type*) [CommRing R] :
    Cslib.Tensor.Rank 3 (modXSqTensor R) := by
  let α : Matrix (Fin 3) (Fin 2) R := Matrix.of fun k a =>
    match k.val, a.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | _, _ => 0
  let β : Matrix (Fin 3) (Fin 2) R := Matrix.of fun k b =>
    match k.val, b.val with
    | 0, 0 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0
  let γ : Matrix (Fin 2) (Fin 3) R := Matrix.of fun c k =>
    match c.val, k.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | _, _ => 0
  refine ⟨α, β, γ, ?_⟩
  ext a b c
  rw [Cslib.Tensor.restrict_unit]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_three, α, β, γ, modXSqTensor]

/-- Over any field `F`, `modXSqTensor F` cannot have exact tensor rank at most `2`. -/
theorem not_rank_two_modXSqTensor (F : Type*) [Field F] :
    ¬ Cslib.Tensor.Rank 2 (modXSqTensor F) := by
  rintro ⟨α, β, γ, hT⟩
  have heq : ∀ a b c : Fin 2,
      α 0 a * β 0 b * γ c 0 + α 1 a * β 1 b * γ c 1 = modXSqTensor F a b c := by
    intro a b c
    have hpt := congrFun (congrFun (congrFun hT a) b) c
    rw [Cslib.Tensor.restrict_unit, Fin.sum_univ_two] at hpt
    exact hpt
  have h101 := heq 1 0 1
  have h011 := heq 0 1 1
  have h110 := heq 1 1 0
  have h111 := heq 1 1 1
  have h000 := heq 0 0 0
  have h100 := heq 1 0 0
  have h010 := heq 0 1 0
  simp only [modXSqTensor] at h101 h011 h110 h111 h000 h100 h010
  by_cases ha0 : α 0 1 = 0
  · rw [ha0, zero_mul, zero_mul, zero_add] at h101 h111 h100 h110
    have h1a : α 1 1 ≠ 0 := fun h => by simp [h] at h101
    have h1b0 : β 1 0 ≠ 0 := fun h => by simp [h] at h101
    have h1g1 : γ 1 1 ≠ 0 := fun h => by simp [h] at h101
    have h1b1 : β 1 1 = 0 := by
      rcases mul_eq_zero.mp h111 with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' h1a
        · exact h''
      · exact absurd h' h1g1
    have h1g0 : γ 0 1 = 0 := by
      rcases mul_eq_zero.mp h100 with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' h1a
        · exact absurd h'' h1b0
      · exact h'
    rw [h1b1, mul_zero, zero_mul, add_zero] at h010 h011
    rw [h1g0, mul_zero, add_zero] at h000
    have h0a0 : α 0 0 ≠ 0 := fun h => by simp [h] at h011
    have h0b1 : β 0 1 ≠ 0 := fun h => by simp [h] at h011
    have h0g0 : γ 0 0 ≠ 0 := fun h => by simp [h] at h000
    rcases mul_eq_zero.mp h010 with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h0a0 h''
      · exact h0b1 h''
    · exact h0g0 h'
  · by_cases ha1 : α 1 1 = 0
    · rw [ha1, zero_mul, zero_mul, add_zero] at h101 h111 h100 h110
      have h0b0 : β 0 0 ≠ 0 := fun h => by simp [h] at h101
      have h0g1 : γ 1 0 ≠ 0 := fun h => by simp [h] at h101
      have h0b1 : β 0 1 = 0 := by
        rcases mul_eq_zero.mp h111 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' ha0
          · exact h''
        · exact absurd h' h0g1
      have h0g0 : γ 0 0 = 0 := by
        rcases mul_eq_zero.mp h100 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' ha0
          · exact absurd h'' h0b0
        · exact h'
      rw [h0b1, mul_zero, zero_mul, zero_add] at h010 h011
      rw [h0g0, mul_zero, zero_add] at h000
      have h1a0 : α 1 0 ≠ 0 := fun h => by simp [h] at h011
      have h1b1 : β 1 1 ≠ 0 := fun h => by simp [h] at h011
      have h1g0 : γ 0 1 ≠ 0 := fun h => by simp [h] at h000
      rcases mul_eq_zero.mp h010 with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact h1a0 h''
        · exact h1b1 h''
      · exact h1g0 h'
    · by_cases hb0 : β 0 1 = 0
      · rw [hb0, mul_zero, zero_mul, zero_add] at h111 h011 h010
        have h1b1 : β 1 1 ≠ 0 := fun h => by simp [h] at h011
        have h1g1 : γ 1 1 ≠ 0 := fun h => by simp [h] at h011
        have h1a1 : α 1 1 = 0 := by
          rcases mul_eq_zero.mp h111 with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · exact h''
            · exact absurd h'' h1b1
          · exact absurd h' h1g1
        exact ha1 h1a1
      · by_cases hb1 : β 1 1 = 0
        · rw [hb1, mul_zero, zero_mul, add_zero] at h111 h011
          have h0g1 : γ 1 0 ≠ 0 := fun h => by simp [h] at h011
          have : α 0 1 = 0 := by
            rcases mul_eq_zero.mp h111 with h' | h'
            · rcases mul_eq_zero.mp h' with h'' | h''
              · exact h''
              · exact absurd h'' hb0
            · exact absurd h' h0g1
          exact ha0 this
        · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 0 := by
            have hmul : (α 0 1 * β 0 1) * (α 1 1 * β 1 1) * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) =
                (α 0 1 * β 0 1 * γ 0 0 + α 1 1 * β 1 1 * γ 0 1) * (α 1 1 * β 1 1 * γ 1 1) -
                (α 0 1 * β 0 1 * γ 1 0 + α 1 1 * β 1 1 * γ 1 1) * (α 1 1 * β 1 1 * γ 0 1) := by
              ring
            rw [h110, h111] at hmul
            simp only [zero_mul, sub_self] at hmul
            have hnz : (α 0 1 * β 0 1) * (α 1 1 * β 1 1) ≠ 0 :=
              mul_ne_zero (mul_ne_zero ha0 hb0) (mul_ne_zero ha1 hb1)
            exact (mul_eq_zero.mp hmul).resolve_left hnz
          have hzero0 : (1 : F) * γ 0 0 = 0 := by
            have : (α 0 1 * β 0 0 * γ 1 0 + α 1 1 * β 1 0 * γ 1 1) * γ 0 0 -
                (α 0 1 * β 0 0 * γ 0 0 + α 1 1 * β 1 0 * γ 0 1) * γ 1 0 =
                α 1 1 * β 1 0 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by ring
            rw [h101, h100, hdet, mul_zero, zero_mul, sub_zero] at this
            exact this
          have hzero1 : (1 : F) * γ 0 1 = 0 := by
            have : (α 0 1 * β 0 0 * γ 1 0 + α 1 1 * β 1 0 * γ 1 1) * γ 0 1 -
                (α 0 1 * β 0 0 * γ 0 0 + α 1 1 * β 1 0 * γ 0 1) * γ 1 1 =
                -(α 0 1 * β 0 0 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0)) := by ring
            rw [h101, h100, hdet, mul_zero, neg_zero, zero_mul, sub_zero] at this
            exact this
          rw [one_mul] at hzero0 hzero1
          rw [hzero0, hzero1] at h000
          simp at h000

/-- `modXSqTensor R` admits an order-`1` approximate bilinear algorithm using `2` multiplications
over every commutative ring `R`. -/
theorem isDegen_one_modXSqTensor (R : Type*) [CommRing R] :
    Cslib.Tensor.IsDegen 1 (modXSqTensor R) (Cslib.Tensor.unit 2) := by
  let α : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun k a =>
    match k.val, a.val with
    | 0, 0 => 1
    | 0, 1 => Polynomial.X
    | 1, 0 => 1
    | _, _ => 0
  let β : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun k b =>
    match k.val, b.val with
    | 0, 0 => 1
    | 0, 1 => Polynomial.X
    | 1, 0 => 1
    | _, _ => 0
  let γ : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun c k =>
    match c.val, k.val with
    | 0, 1 => Polynomial.X
    | 1, 0 => 1
    | 1, 1 => -1
    | _, _ => 0
  let E : Cslib.Tensor R[X] (Fin 2) (Fin 2) (Fin 2) := fun a b c =>
    if a = 1 ∧ b = 1 ∧ c = 1 then 1 else 0
  refine ⟨α, β, γ, E, ?_⟩
  have hunit : ((Cslib.Tensor.unit 2 : Cslib.Tensor R _ _ _).map Polynomial.C) =
      Cslib.Tensor.unit 2 := by
    funext i j k; simp [Cslib.Tensor.unit_apply]
  rw [hunit]
  funext a b c
  rw [Cslib.Tensor.restrict_unit]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_two, α, β, γ, E, modXSqTensor, sq]

end ModXSq

section BiniApprox

variable {R : Type*} [CommRing R]

/-- Partial `2 × 2` matrix multiplication tensor computing `(z_{00}, z_{01}, z_{10})`. -/
def partialMMTensor (R : Type*) [Zero R] [One R] :
    Cslib.Tensor R (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 3) :=
  fun a b c =>
    match c.val with
    | 0 => Cslib.Tensor.mm 2 2 2 a b (0, 0)
    | 1 => Cslib.Tensor.mm 2 2 2 a b (0, 1)
    | 2 => Cslib.Tensor.mm 2 2 2 a b (1, 0)
    | _ => 0

private noncomputable def biniAlpha : Matrix (Fin 5) (Fin 2 × Fin 2) R[X] :=
  Matrix.of fun k a =>
    match k.val, a.1.val, a.2.val with
    | 0, 0, 1 => 1 | 0, 1, 1 => Polynomial.X
    | 1, 0, 0 => 1
    | 2, 0, 1 => 1
    | 3, 0, 0 => 1 | 3, 0, 1 => 1 | 3, 1, 0 => Polynomial.X
    | 4, 0, 1 => 1 | 4, 1, 0 => Polynomial.X
    | _, _, _ => 0

private noncomputable def biniBeta : Matrix (Fin 5) (Fin 2 × Fin 2) R[X] :=
  Matrix.of fun k b =>
    match k.val, b.1.val, b.2.val with
    | 0, 1, 0 => 1
    | 1, 0, 0 => 1 | 1, 0, 1 => Polynomial.X
    | 2, 0, 0 => 1 | 2, 1, 0 => 1 | 2, 1, 1 => Polynomial.X
    | 3, 0, 0 => 1
    | 4, 0, 0 => 1 | 4, 1, 1 => Polynomial.X
    | _, _, _ => 0

private noncomputable def biniGamma : Matrix (Fin 3) (Fin 5) R[X] :=
  Matrix.of fun c k =>
    match c.val, k.val with
    | 0, 0 => Polynomial.X | 0, 1 => Polynomial.X
    | 1, 1 => 1 | 1, 3 => -1 | 1, 4 => 1
    | 2, 0 => 1 | 2, 2 => -1 | 2, 4 => 1
    | _, _ => 0

private noncomputable def biniError : Cslib.Tensor R[X] (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 3) :=
  fun a b c =>
    match c.val, a.1.val, a.2.val, b.1.val, b.2.val with
    | 0, 1, 1, 1, 0 => 1
    | 0, 0, 0, 0, 1 => 1
    | 1, 1, 0, 1, 1 => 1
    | 2, 1, 0, 1, 1 => 1
    | _, _, _, _, _ => 0

private theorem bini_partialMM_c0 (a₁ a₂ b₁ b₂ : Fin 2) :
    (∑ k : Fin 5, biniAlpha (R := R) k (a₁, a₂) * biniBeta k (b₁, b₂) * biniGamma 0 k) =
      Polynomial.X * Polynomial.C (partialMMTensor R (a₁, a₂) (b₁, b₂) 0) +
        Polynomial.X ^ 2 * biniError (a₁, a₂) (b₁, b₂) 0 := by
  rw [Fin.sum_univ_five]
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [biniAlpha, biniBeta, biniGamma, biniError, partialMMTensor, Matrix.of_apply,
      Cslib.Tensor.mm_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, Fin.isValue,
      Fin.mk_zero, Fin.mk_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
    ring

private theorem bini_partialMM_c1 (a₁ a₂ b₁ b₂ : Fin 2) :
    (∑ k : Fin 5, biniAlpha (R := R) k (a₁, a₂) * biniBeta k (b₁, b₂) * biniGamma 1 k) =
      Polynomial.X * Polynomial.C (partialMMTensor R (a₁, a₂) (b₁, b₂) 1) +
        Polynomial.X ^ 2 * biniError (a₁, a₂) (b₁, b₂) 1 := by
  rw [Fin.sum_univ_five]
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [biniAlpha, biniBeta, biniGamma, biniError, partialMMTensor, Matrix.of_apply,
      Cslib.Tensor.mm_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, Fin.isValue,
      Fin.mk_zero, Fin.mk_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
    ring

private theorem bini_partialMM_c2 (a₁ a₂ b₁ b₂ : Fin 2) :
    (∑ k : Fin 5, biniAlpha (R := R) k (a₁, a₂) * biniBeta k (b₁, b₂) * biniGamma 2 k) =
      Polynomial.X * Polynomial.C (partialMMTensor R (a₁, a₂) (b₁, b₂) 2) +
        Polynomial.X ^ 2 * biniError (a₁, a₂) (b₁, b₂) 2 := by
  rw [Fin.sum_univ_five]
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [biniAlpha, biniBeta, biniGamma, biniError, partialMMTensor, Matrix.of_apply,
      Cslib.Tensor.mm_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, Fin.isValue,
      Fin.mk_zero, Fin.mk_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
    ring

/-- Bini–Capovani–Lotti–Romani order-`1` approximation of `partialMMTensor` with `5` products. -/
theorem bini_isDegen_partialMM :
    Cslib.Tensor.IsDegen 1 (partialMMTensor R) (Cslib.Tensor.unit 5) := by
  refine ⟨biniAlpha, biniBeta, biniGamma, biniError, ?_⟩
  have hunit : ((Cslib.Tensor.unit 5 : Cslib.Tensor R _ _ _).map Polynomial.C) =
      Cslib.Tensor.unit 5 := by
    funext i j k; simp [Cslib.Tensor.unit_apply]
  rw [hunit]
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ c
  rw [Cslib.Tensor.restrict_unit]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, pow_one]
  fin_cases c
  · exact bini_partialMM_c0 a₁ a₂ b₁ b₂
  · exact bini_partialMM_c1 a₁ a₂ b₁ b₂
  · exact bini_partialMM_c2 a₁ a₂ b₁ b₂

/-- `⟨2, 2, 3⟩` is a restriction of the direct sum of two copies of `partialMMTensor`. -/
theorem isRestriction_mm_223_dsum_partialMM :
    Cslib.Tensor.IsRestriction (Cslib.Tensor.mm 2 2 3 : Cslib.Tensor R _ _ _)
      (Cslib.Tensor.dsum (fun _ : Fin 2 => partialMMTensor R)) := by
  let α : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) R :=
    Matrix.of fun ⟨copy, p⟩ a =>
      if copy = 0 then (if p = a then 1 else 0)
      else (if p = (⟨1 - a.1.val, by omega⟩, a.2) then 1 else 0)
  let β : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × Fin 3) R :=
    Matrix.of fun ⟨copy, q⟩ b =>
      if copy = 0 then (if q.1 = b.1 ∧ q.2.val = b.2.val then 1 else 0)
      else (if q.1 = b.1 ∧ ((q.2.val = 0 ∧ b.2.val = 2) ∨ (q.2.val = 1 ∧ b.2.val = 1))
        then 1 else 0)
  let γ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) R :=
    Matrix.of fun c ⟨copy, k⟩ =>
      match copy.val, k.val, c.1.val, c.2.val with
      | 0, 0, 0, 0 => 1
      | 0, 1, 0, 1 => 1
      | 0, 2, 1, 0 => 1
      | 1, 0, 1, 2 => 1
      | 1, 1, 1, 1 => 1
      | 1, 2, 0, 2 => 1
      | _, _, _, _ => 0
  have hcopy_eq : ∀ (a : Fin 2 × Fin 2) (b : Fin 2 × Fin 3) (copy : Fin 2) (k : Fin 3),
      (∑ x' : Fin 2 × Fin 2, ∑ y' : Fin 2 × Fin 2,
        α (copy, x') a * β (copy, y') b * partialMMTensor R x' y' k) =
      match copy.val, k.val with
      | 0, 0 => if a.1 = 0 ∧ a.2 = b.1 ∧ b.2 = 0 then 1 else 0
      | 0, 1 => if a.1 = 0 ∧ a.2 = b.1 ∧ b.2 = 1 then 1 else 0
      | 0, 2 => if a.1 = 1 ∧ a.2 = b.1 ∧ b.2 = 0 then 1 else 0
      | 1, 0 => if a.1 = 1 ∧ a.2 = b.1 ∧ b.2 = 2 then 1 else 0
      | 1, 1 => if a.1 = 1 ∧ a.2 = b.1 ∧ b.2 = 1 then 1 else 0
      | 1, 2 => if a.1 = 0 ∧ a.2 = b.1 ∧ b.2 = 2 then 1 else 0
      | _, _ => 0 := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ copy k
    let x0 : Fin 2 × Fin 2 := if copy = 0 then (a₁, a₂) else (⟨1 - a₁.val, by omega⟩, a₂)
    rw [Finset.sum_eq_single x0]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, α, β, partialMMTensor,
        Matrix.of_apply, Cslib.Tensor.mm_apply, x0]
      fin_cases copy <;> fin_cases k <;> fin_cases a₁ <;> fin_cases a₂ <;>
        fin_cases b₁ <;> fin_cases b₂ <;> simp
    · intro x' _ hx'
      have hα0 : α (copy, x') (a₁, a₂) = 0 := by
        simp only [α, Matrix.of_apply]
        split_ifs with h0 h1 h2
        · exfalso; exact hx' (by simpa [x0, h0] using h1)
        · rfl
        · exfalso; exact hx' (by simpa [x0, h0] using h2)
        · rfl
      simp [hα0]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨α, β, γ, ?_⟩
  funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [Cslib.Tensor.restrict, Cslib.Tensor.dsum_apply]
  have hcollapse :
      (∑ x : Fin 2 × (Fin 2 × Fin 2), ∑ y : Fin 2 × (Fin 2 × Fin 2), ∑ z : Fin 2 × Fin 3,
        α x (a₁, a₂) * β y (b₁, b₂) * γ (c₁, c₂) z *
          if x.1 = y.1 ∧ y.1 = z.1 then partialMMTensor R x.2 y.2 z.2 else 0) =
      ∑ copy : Fin 2, ∑ k : Fin 3, γ (c₁, c₂) (copy, k) *
        (∑ x2 : Fin 2 × Fin 2, ∑ y2 : Fin 2 × Fin 2,
          α (copy, x2) (a₁, a₂) * β (copy, y2) (b₁, b₂) * partialMMTensor R x2 y2 k) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun copy _ => ?_
    trans (∑ x2 : Fin 2 × Fin 2, ∑ y2 : Fin 2 × Fin 2, ∑ k : Fin 3,
      α (copy, x2) (a₁, a₂) * β (copy, y2) (b₁, b₂) * γ (c₁, c₂) (copy, k) *
        partialMMTensor R x2 y2 k)
    · refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single copy]
      · refine Finset.sum_congr rfl fun y2 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single copy]
        · simp
        · intro z1 _ hz1; refine Finset.sum_eq_zero fun k _ => ?_; simp [hz1.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y1 _ hy1
        refine Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun z _ => ?_
        simp [hy1.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · trans (∑ x2 : Fin 2 × Fin 2, ∑ k : Fin 3, ∑ y2 : Fin 2 × Fin 2,
        α (copy, x2) (a₁, a₂) * β (copy, y2) (b₁, b₂) * γ (c₁, c₂) (copy, k) *
          partialMMTensor R x2 y2 k)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => by ring
  rw [hcollapse]
  simp_rw [hcopy_eq]
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_three, γ, Cslib.Tensor.mm_apply]

/-- Bini's order-`1` approximation of `⟨2, 2, 3⟩` with `10` products over any commutative ring. -/
theorem bini_isDegen_mm_223 :
    Cslib.Tensor.IsDegen 1 (Cslib.Tensor.mm 2 2 3 : Cslib.Tensor R _ _ _)
      (Cslib.Tensor.unit 10) := by
  have hd : Cslib.Tensor.IsDegen 1
      (Cslib.Tensor.dsum (fun _ : Fin 2 => partialMMTensor R))
      (Cslib.Tensor.dsum (fun _ : Fin 2 => (Cslib.Tensor.unit 5 : Cslib.Tensor R _ _ _))) :=
    Cslib.Tensor.IsDegen.dsum fun _ => bini_isDegen_partialMM
  have h1 := isRestriction_mm_223_dsum_partialMM.trans_isDegen hd
  rw [Cslib.Tensor.dsum_unit] at h1
  exact h1.of_reindex_source

end BiniApprox

section DegenerationToRank

private def tripleSumFinset (h : ℕ) : Finset (Fin (h + 1) × Fin (h + 1) × Fin (h + 1)) :=
  Finset.univ.filter fun t => t.1.val + t.2.1.val + t.2.2.val = h

private theorem card_tripleSumFinset (h : ℕ) : (tripleSumFinset h).card = (h + 2).choose 2 := by
  let S : Finset (Fin (h + 1) × Fin (h + 1)) := Finset.univ.filter fun p => p.1.val + p.2.val ≤ h
  have hbij : (tripleSumFinset h).card = S.card := by
    refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
    · intro t ht
      simp only [tripleSumFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [tripleSumFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have h1 : t₁.1 = t₂.1 := (Prod.mk.inj hEq).1
      have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj hEq).2
      have h1v := congrArg Fin.val h1
      have h2v := congrArg Fin.val h2
      have h3 : t₁.2.2 = t₂.2.2 := Fin.ext (by omega)
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.1, p.2, ⟨h - (p.1.val + p.2.val), by omega⟩), ?_, rfl⟩
      simp only [tripleSumFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij]
  have hS : S.card = ∑ a ∈ Finset.range (h + 1), (h + 1 - a) := by
    have hprod : S = (Finset.univ : Finset (Fin (h + 1))).biUnion fun a =>
        ((Finset.univ : Finset (Fin (h + 1))).filter fun b => a.val + b.val ≤ h).map
          ⟨fun b => (a, b), fun _ _ hEq => by simpa using hEq⟩ := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun hle => ⟨a, b, hle, rfl⟩, fun ⟨_, _, hle, hEq⟩ => by cases hEq; exact hle⟩
    rw [hprod, Finset.card_biUnion]
    · simp only [Finset.card_map]
      have hinner : ∀ a : Fin (h + 1),
          ((Finset.univ : Finset (Fin (h + 1))).filter fun b => a.val + b.val ≤ h).card =
            h + 1 - a.val := by
        intro a
        have heq : (Finset.univ.filter fun b : Fin (h + 1) => a.val + b.val ≤ h).card =
            (Finset.range (h + 1 - a.val)).card := by
          refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact Finset.mem_range.mpr (by omega)
          · intro b₁ _ b₂ _ he; exact Fin.ext he
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
        rw [heq, Finset.card_range]
      simp_rw [hinner]
      rw [← Fin.sum_univ_eq_sum_range (fun a => h + 1 - a) (h + 1)]
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (congrArg Prod.fst hEq).symm
  rw [hS]
  clear S hbij hS
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range (h + 1), (h + 1 + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (h + 1), (h + 1 - k) := by
      refine Finset.sum_congr rfl fun k _ => by omega
    rw [hshift, ih, Nat.sub_zero]
    rw [Nat.choose_succ_succ (h + 2) 1, Nat.choose_one_right]
    ring

/-- Characteristic-free conversion from approximate to exact tensor rank: over every commutative
ring `K`, an order-`h` degeneration from `unit r` yields exact rank at most `(h + 2).choose 2 * r`.
-/
theorem rank_choose_mul_of_isDegen {K X Y Z : Type*} [CommRing K] {h r : ℕ}
    {T : Cslib.Tensor K X Y Z}
    (hT : Cslib.Tensor.IsDegen h T (Cslib.Tensor.unit r)) :
    Cslib.Tensor.Rank ((h + 2).choose 2 * r) T := by
  classical
  obtain ⟨α, β, γ, E, hE⟩ := hT
  have hunit : ((Cslib.Tensor.unit r : Cslib.Tensor K _ _ _).map Polynomial.C) =
      Cslib.Tensor.unit r := by
    ext i j k; simp [Cslib.Tensor.unit_apply]
  rw [hunit] at hE
  let idx := (tripleSumFinset h) ×ˢ (Finset.univ : Finset (Fin r))
  have hcard : idx.card = (h + 2).choose 2 * r := by
    rw [Finset.card_product, card_tripleSumFinset, Finset.card_univ, Fintype.card_fin]
  let e : idx ≃ Fin ((h + 2).choose 2 * r) := Fintype.equivFinOfCardEq (by simpa using hcard)
  refine ⟨Matrix.of fun ν x => (α (e.symm ν).1.2 x).coeff (e.symm ν).1.1.1.val,
    Matrix.of fun ν y => (β (e.symm ν).1.2 y).coeff (e.symm ν).1.1.2.1.val,
    Matrix.of fun z ν => (γ z (e.symm ν).1.2).coeff (e.symm ν).1.1.2.2.val, ?_⟩
  funext x y z
  rw [Cslib.Tensor.restrict_unit]
  simp only [Matrix.of_apply]
  have hpt := congrArg (fun p : K[X] => p.coeff h) (congrFun (congrFun (congrFun hE x) y) z)
  rw [Cslib.Tensor.restrict_unit] at hpt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', le_refl, Nat.not_succ_le_self,
    ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_zero, add_zero] at hpt
  rw [← hpt, Polynomial.finsetSum_coeff]
  refine (Fintype.sum_equiv e.symm _ (fun p : idx =>
    (α p.1.2 x).coeff p.1.1.1.val * (β p.1.2 y).coeff p.1.1.2.1.val *
      (γ z p.1.2).coeff p.1.1.2.2.val) fun _ => rfl).trans ?_
  rw [Finset.univ_eq_attach, Finset.sum_attach idx (fun p =>
    (α p.2 x).coeff p.1.1.val * (β p.2 y).coeff p.1.2.1.val * (γ z p.2).coeff p.1.2.2.val)]
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  dsimp only
  rw [Polynomial.coeff_mul]
  have hexp : ∑ p ∈ Finset.antidiagonal h, ((α ρ x * β ρ y).coeff p.1) * (γ z ρ).coeff p.2 =
      ∑ p ∈ Finset.antidiagonal h, ∑ q ∈ Finset.antidiagonal p.1,
        (α ρ x).coeff q.1 * (β ρ y).coeff q.2 * (γ z ρ).coeff p.2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.coeff_mul, Finset.sum_mul]
  have hsig := Finset.sum_sigma' (Finset.antidiagonal h)
    (fun p => Finset.antidiagonal p.1)
    (fun p q => (α ρ x).coeff q.1 * (β ρ y).coeff q.2 * (γ z ρ).coeff p.2)
  rw [hexp, hsig]
  refine Finset.sum_bij (fun t _ => ⟨(t.1.val + t.2.1.val, t.2.2.val), (t.1.val, t.2.1.val)⟩)
    ?_ ?_ ?_ ?_
  · intro t ht
    simp only [tripleSumFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [Finset.mem_sigma, Finset.mem_antidiagonal, ht]
  · intro t₁ _ t₂ _ hEq
    have hf := congrArg Sigma.fst hEq
    have hs := congrArg Sigma.snd hEq
    have h1 : t₁.1 = t₂.1 := Fin.ext (congrArg Prod.fst hs)
    have h2 : t₁.2.1 = t₂.2.1 := Fin.ext (congrArg Prod.snd hs)
    have h3 : t₁.2.2 = t₂.2.2 := Fin.ext (congrArg Prod.snd hf)
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨(⟨s.2.1, by omega⟩, ⟨s.2.2, by omega⟩, ⟨s.1.2, by omega⟩), ?_, ?_⟩
    · simp only [tripleSumFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · refine Sigma.ext ?_ (heq_of_eq rfl)
      exact Prod.ext hs2 rfl
  · intro _ _; rfl

/-- Symmetrizing an order-`h` degeneration of `⟨k, m, n⟩` yields an order-`(3 * h)` degeneration of
`⟨k * m * n, k * m * n, k * m * n⟩` of rank `r ^ 3`. -/
theorem isDegen_mm_cube_of_isDegen {K : Type*} [CommRing K] {k m n h r : ℕ}
    (hd : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm k m n : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r)) :
    Cslib.Tensor.IsDegen (3 * h)
      (Cslib.Tensor.mm (k * m * n) (k * m * n) (k * m * n) : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit (r ^ 3)) := by
  have hu12 : Cslib.Tensor.swap12 (Cslib.Tensor.unit r : Cslib.Tensor K _ _ _) =
      Cslib.Tensor.unit r := funext fun _ => funext fun _ => funext fun _ => by
        simp only [Cslib.Tensor.swap12, Cslib.Tensor.unit_apply]
        split_ifs <;> simp_all
  have hu13 : Cslib.Tensor.swap13 (Cslib.Tensor.unit r : Cslib.Tensor K _ _ _) =
      Cslib.Tensor.unit r := funext fun _ => funext fun _ => funext fun _ => by
        simp only [Cslib.Tensor.swap13, Cslib.Tensor.unit_apply]
        split_ifs <;> simp_all
  have h12 : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm n m k : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r) := by
    have := hd.swap12
    rw [Cslib.Tensor.swap12_mm, hu12] at this
    exact this.of_reindex_target
  have h1 : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm n k m : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r) := by
    have := h12.swap13
    rw [Cslib.Tensor.swap13_mm, hu13] at this
    exact this.of_reindex_target
  have h13 : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm k n m : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r) := by
    have := hd.swap13
    rw [Cslib.Tensor.swap13_mm, hu13] at this
    exact this.of_reindex_target
  have h2 : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm m n k : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r) := by
    have := h13.swap12
    rw [Cslib.Tensor.swap12_mm, hu12] at this
    exact this.of_reindex_target
  have h12' := hd.tprod h1
  rw [Cslib.Tensor.tprod_mm_mm, Cslib.Tensor.tprod_unit_unit] at h12'
  have h12'' := h12'.of_reindex_target.of_reindex_source
  have h123 := h12''.tprod h2
  rw [Cslib.Tensor.tprod_mm_mm, Cslib.Tensor.tprod_unit_unit] at h123
  have hcube := h123.of_reindex_target.of_reindex_source
  have hk : k * n * m = k * m * n := by ring
  have hm : m * k * n = k * m * n := by ring
  have hn : n * m * k = k * m * n := by ring
  have hr3 : r * r * r = r ^ 3 := by ring
  have hh3 : h + h + h = 3 * h := by ring
  rw [hr3, hh3] at hcube
  exact (Cslib.Tensor.isRestriction_mm_of_eq hk.symm hm.symm hn.symm).trans_isDegen hcube

private theorem sq_le_rank_mm {K : Type*} [Field K] {N r : ℕ}
    (hr : Cslib.Tensor.Rank r (Cslib.Tensor.mm N N N : Cslib.Tensor K _ _ _)) :
    N * N ≤ r := by
  classical
  rcases hr with ⟨α, β, γ, hT⟩
  let w : Fin N × Fin N → K := fun p ↦ if p.1 = p.2 then 1 else 0
  let B : Matrix (Fin N × Fin N) (Fin r) K := Matrix.of fun y k ↦
    β k y * ∑ x : Fin N × Fin N, w x * α k x
  let C : Matrix (Fin r) (Fin N × Fin N) K := Matrix.of fun k z ↦ γ z k
  have hBC : B * C = 1 := by
    ext ⟨j, l⟩ ⟨i, l'⟩
    simp only [Matrix.mul_apply, B, C, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    have hsum : ∑ k : Fin r, (β k (j, l) * ∑ x : Fin N × Fin N, w x * α k x) * γ (i, l') k =
        ∑ x : Fin N × Fin N, w x *
          (∑ k : Fin r, α k x * β k (j, l) * γ (i, l') k) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    have hpt : ∀ x, ∑ k : Fin r, α k x * β k (j, l) * γ (i, l') k =
        Cslib.Tensor.mm N N N x (j, l) (i, l') := fun x ↦ by
      have h1 := congrFun (congrFun (congrFun hT x) (j, l)) (i, l')
      rw [Cslib.Tensor.restrict_unit] at h1
      exact h1
    simp_rw [hpt, Cslib.Tensor.mm_apply, w]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · by_cases hij : i = j <;> by_cases hll : l = l'
        · subst hij; subst hll; simp
        · subst hij; simp [hll]
        · subst hll; simp [hij, Ne.symm hij]
        · simp [hij, hll]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsurj : Function.Surjective B.mulVecLin := fun v ↦
    ⟨C.mulVec v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]⟩
  have hle : Module.finrank K (Fin N × Fin N → K) ≤ Module.finrank K (Fin r → K) := by
    rw [← finrank_top (R := K) (M := Fin N × Fin N → K), ← LinearMap.range_eq_top.mpr hsurj]
    exact LinearMap.finrank_range_le B.mulVecLin
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hle

private theorem omega_le_log_of_square_rank {K : Type*} [Field K] {N r : ℕ}
    (hN : 2 ≤ N) (hr : Cslib.Tensor.Rank r (Cslib.Tensor.mm N N N : Cslib.Tensor K _ _ _)) :
    omega K ≤ Real.log r / Real.log N := by
  have hN2_le : N * N ≤ r := sq_le_rank_mm hr
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN1
  have hr_pos : (0 : ℝ) < r := by
    have : 0 < r := lt_of_lt_of_le (by nlinarith) hN2_le
    exact_mod_cast this
  have h2_le : 2 ≤ Real.log r / Real.log N := by
    rw [le_div_iff₀ hlogN_pos]
    have hlog_le : Real.log ((N : ℝ) ^ (2 : ℕ)) ≤ Real.log (r : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      have : ((N * N : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN2_le
      simpa [sq] using this
    rw [Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set τ : ℝ := Real.log r / Real.log N + ε
  have h2τ : 2 < τ := by dsimp only [τ]; linarith
  have hr_pow : (r : ℝ) ≤ (N : ℝ) ^ τ := by
    have hEq : (r : ℝ) = (N : ℝ) ^ (Real.log r / Real.log N) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < N)]
      have hcancel : Real.log N * (Real.log r / Real.log N) = Real.log (r : ℝ) := by
        field_simp
      rw [hcancel, Real.exp_log hr_pos]
    rw [hEq]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by dsimp only [τ]; linarith)
  exact omega_le_of_admissibleExponent (admissibleExponent_of_rank hN hr hr_pow h2τ)

/-- Over any field `K`, an order-`h` degeneration of `⟨k, m, n⟩` from `⟨r⟩` with `k * m * n ≥ 2`
implies `ω ≤ 3 * log r / log (k * m * n)`. -/
theorem omega_le_three_mul_log_of_isDegen {K : Type*} [Field K] {k m n h r : ℕ}
    (hN : 2 ≤ k * m * n)
    (hd : Cslib.Tensor.IsDegen h (Cslib.Tensor.mm k m n : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.unit r)) :
    omega K ≤ 3 * Real.log r / Real.log (k * m * n) := by
  set N : ℕ := k * m * n
  have hcube := isDegen_mm_cube_of_isDegen hd
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN1
  have hr_pos : 0 < r := by
    have hrank1 := rank_choose_mul_of_isDegen hcube
    have hsq := sq_le_rank_mm hrank1
    by_contra hr0
    push Not at hr0
    have : r = 0 := Nat.eq_zero_of_le_zero hr0
    subst this
    have hsq0 : N * N = 0 := by simpa [N] using hsq
    nlinarith
  have hr_real_pos : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hbound : ∀ s : ℕ, 1 ≤ s →
      omega K ≤
        3 * Real.log r / Real.log N +
          Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) / ((s : ℝ) * Real.log N) := by
    intro s hs
    have hpow_degen : Cslib.Tensor.IsDegen (s * (3 * h))
        (Cslib.Tensor.tpow s (Cslib.Tensor.mm N N N : Cslib.Tensor K _ _ _))
        (Cslib.Tensor.tpow s (Cslib.Tensor.unit (r ^ 3))) := hcube.tpow s
    have hunit_pow : Cslib.Tensor.IsRestriction
        (Cslib.Tensor.tpow s (Cslib.Tensor.unit (r ^ 3) : Cslib.Tensor K _ _ _))
        (Cslib.Tensor.unit ((r ^ 3) ^ s)) :=
      Cslib.Tensor.Rank.tpow (Cslib.Tensor.IsRestriction.refl _) s
    have hmm_pow : Cslib.Tensor.IsDegen (3 * h * s)
        (Cslib.Tensor.mm (N ^ s) (N ^ s) (N ^ s) : Cslib.Tensor K _ _ _)
        (Cslib.Tensor.unit ((r ^ 3) ^ s)) := by
      have h1 := (Cslib.Tensor.isRestriction_mm_pow_tpow N s).trans_isDegen
        (hpow_degen.trans_isRestriction hunit_pow)
      simpa [mul_comm s (3 * h)] using h1
    have hrank := rank_choose_mul_of_isDegen hmm_pow
    have hNs2 : 2 ≤ N ^ s := by
      calc 2 ≤ N := hN
        _ = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ s := Nat.pow_le_pow_right (by omega) hs
    have hom := omega_le_log_of_square_rank hNs2 hrank
    have hch_pos : (0 : ℝ) < (((3 * h * s + 2).choose 2 : ℕ) : ℝ) := by
      have : 0 < (3 * h * s + 2).choose 2 := Nat.choose_pos (by omega)
      exact_mod_cast this
    have hnum : Real.log ((((3 * h * s + 2).choose 2 * (r ^ 3) ^ s : ℕ) : ℝ)) =
        Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) + 3 * (s : ℝ) * Real.log r := by
      push_cast
      rw [Real.log_mul hch_pos.ne' (by positivity), Real.log_pow, Real.log_pow]
      ring
    have hden : Real.log ((N ^ s : ℕ) : ℝ) = (s : ℝ) * Real.log N := by
      push_cast; rw [Real.log_pow]
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    calc omega K
        ≤ Real.log ((((3 * h * s + 2).choose 2 * (r ^ 3) ^ s : ℕ) : ℝ)) /
            Real.log ((N ^ s : ℕ) : ℝ) := hom
      _ = (Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) + 3 * (s : ℝ) * Real.log r) /
            ((s : ℝ) * Real.log N) := by rw [hnum, hden]
      _ = 3 * Real.log r / Real.log N +
            Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) / ((s : ℝ) * Real.log N) := by
            field_simp [hlogN_pos.ne', hs_pos.ne']
            ring
  have hcastN : (k * m * n : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  rw [hcastN]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let A : ℝ := 3 * (h : ℝ) + 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let s : ℕ := max 1 (⌈(4 * Real.sqrt A / (ε * Real.log N)) ^ 2⌉₊ + 1)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hchoose_le : (((3 * h * s + 2).choose 2 : ℕ) : ℝ) ≤ (A * (s : ℝ)) ^ 2 := by
    have hnat : (3 * h * s + 2).choose 2 ≤ (3 * h * s + 2) ^ 2 := by
      have h1 := Nat.choose_two_right (3 * h * s + 2)
      rw [h1, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have h2 : (3 * (h : ℝ) * (s : ℝ) + 2) ≤ A * (s : ℝ) := by
      dsimp only [A]
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      nlinarith
    calc (((3 * h * s + 2).choose 2 : ℕ) : ℝ)
        ≤ (((3 * h * s + 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (3 * (h : ℝ) * (s : ℝ) + 2) ^ 2 := by push_cast; ring
      _ ≤ (A * (s : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hlog_le : Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt A * Real.sqrt s := by
    have hch_pos : (0 : ℝ) < (((3 * h * s + 2).choose 2 : ℕ) : ℝ) := by
      have : 0 < (3 * h * s + 2).choose 2 := Nat.choose_pos (by omega)
      exact_mod_cast this
    have hlog1 : Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) ≤
        Real.log ((A * (s : ℝ)) ^ 2) := Real.log_le_log hch_pos hchoose_le
    have hlog2 : Real.log ((A * (s : ℝ)) ^ 2) = 4 * Real.log (Real.sqrt (A * (s : ℝ))) := by
      rw [Real.log_pow, Real.log_sqrt (by positivity)]
      ring
    have hlog3 : Real.log (Real.sqrt (A * (s : ℝ))) ≤ Real.sqrt (A * (s : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < A * s))]
    calc Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ)
        ≤ 4 * Real.sqrt (A * (s : ℝ)) := by linarith
      _ = 4 * Real.sqrt A * Real.sqrt s := by rw [Real.sqrt_mul hA_pos.le]; ring
  have hsqrt_gt : 4 * Real.sqrt A / (ε * Real.log N) ≤ Real.sqrt s := by
    have hsq_le : (4 * Real.sqrt A / (ε * Real.log N)) ^ 2 ≤ (s : ℝ) := by
      have hceil : (4 * Real.sqrt A / (ε * Real.log N)) ^ 2 ≤
          ((⌈(4 * Real.sqrt A / (ε * Real.log N)) ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (Nat.le_ceil _).trans (by linarith)
      exact hceil.trans (by exact_mod_cast le_max_right 1 _)
    have hpos : 0 ≤ 4 * Real.sqrt A / (ε * Real.log N) := by positivity
    calc 4 * Real.sqrt A / (ε * Real.log N)
        = Real.sqrt ((4 * Real.sqrt A / (ε * Real.log N)) ^ 2) := (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hsq_le
  have herr_le : Real.log (((3 * h * s + 2).choose 2 : ℕ) : ℝ) / ((s : ℝ) * Real.log N) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * Real.sqrt A ≤ ε * Real.log N * Real.sqrt s := by
      rwa [div_le_iff₀ (by positivity), mul_comm (Real.sqrt s)] at hsqrt_gt
    have h2 : 4 * Real.sqrt A * Real.sqrt s ≤ ε * Real.log N * (Real.sqrt s * Real.sqrt s) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg s)
      linarith
    rw [Real.mul_self_sqrt hs_pos.le] at h2
    linarith
  exact (hbound s hs1).trans (by linarith)

/-- Bini's matrix multiplication exponent bound: over every field `K`, `ω ≤ 2.78`. -/
theorem omega_le_278 {K : Type*} [Field K] :
    omega K ≤ (278 : ℝ) / 100 := by
  have hom := omega_le_three_mul_log_of_isDegen (K := K) (by norm_num) bini_isDegen_mm_223
  push_cast at hom
  have hlog12_pos : 0 < Real.log ((2 : ℝ) * 2 * 3) := Real.log_pos (by norm_num)
  refine hom.trans ?_
  rw [div_le_iff₀ hlog12_pos]
  have hint : ((10 : ℝ) ^ (150 : ℕ)) ≤ ((12 : ℝ) ^ (139 : ℕ)) := by norm_num
  have hlog := Real.log_le_log (by positivity) hint
  rw [Real.log_pow, Real.log_pow] at hlog
  have h12 : (2 : ℝ) * 2 * 3 = 12 := by norm_num
  rw [h12]
  push_cast at hlog
  linarith

end DegenerationToRank

end CslibFrontier.Algorithms.MatrixMultiplication.Bini
