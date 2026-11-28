/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Span Programs for De Morgan Formulas

Constructs balanced real span programs for non-constant De Morgan formulas over `ℝ` with positive
and negative witness squared-norm bounds at most `√L(f)`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CslibFrontier.Circuits.Boolean.RealSpanProgram`: real span program over `n` Boolean variables
  with
  target vector `e₀ ∈ ℝ^{tailDim + 1}` and literal-labeled row vectors.
- `CslibFrontier.Circuits.Boolean.RealSpanProgram.rowAvailable`: indicator for availability of a row
  on an input `x : BitString n`.
- `CslibFrontier.Circuits.Boolean.RealSpanProgram.HasWitnessBounds`: positive and negative witness
  squared-norm bounds for a real span program computing a Boolean function `f`.

## Main results

- `CslibFrontier.Circuits.Boolean.RealSpanProgram.exists_const_or_balanced_realSpanProgram`: every
  Boolean function `f : BitString n → Bool` is either constant or computed by a real span program
  with positive and negative witness squared-norm bounds `√(formulaSize f)`.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### 1. Constant-Free Negation Normal Form -/

section ConstFreeNNF

private inductive ConstFreeNNF (n : ℕ) : Type
  | lit (i : Fin n) (neg : Bool)
  | and (l r : ConstFreeNNF n)
  | or (l r : ConstFreeNNF n)

private def ConstFreeNNF.eval {n : ℕ} : ConstFreeNNF n → BitString n → Bool
  | .lit i neg, x => x i ^^ neg
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

private def ConstFreeNNF.leafSize {n : ℕ} : ConstFreeNNF n → ℕ
  | .lit _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

private theorem ConstFreeNNF.leafSize_pos {n : ℕ} : ∀ T : ConstFreeNNF n, 0 < T.leafSize
  | .lit _ _ => Nat.zero_lt_one
  | .and l _ => Nat.add_pos_left l.leafSize_pos _
  | .or l _ => Nat.add_pos_left l.leafSize_pos _

private def sumEval {n : ℕ} : Bool ⊕ ConstFreeNNF n → BitString n → Bool
  | Sum.inl c, _ => c
  | Sum.inr T, x => T.eval x

private def sumSize {n : ℕ} : Bool ⊕ ConstFreeNNF n → ℕ
  | Sum.inl _ => 0
  | Sum.inr T => T.leafSize

private def mkAndSum {n : ℕ} : Bool ⊕ ConstFreeNNF n → Bool ⊕ ConstFreeNNF n → Bool ⊕ ConstFreeNNF n
  | Sum.inl false, _ => Sum.inl false
  | _, Sum.inl false => Sum.inl false
  | Sum.inl true, r => r
  | l, Sum.inl true => l
  | Sum.inr l, Sum.inr r => Sum.inr (.and l r)

private def mkOrSum {n : ℕ} : Bool ⊕ ConstFreeNNF n → Bool ⊕ ConstFreeNNF n → Bool ⊕ ConstFreeNNF n
  | Sum.inl true, _ => Sum.inl true
  | _, Sum.inl true => Sum.inl true
  | Sum.inl false, r => r
  | l, Sum.inl false => l
  | Sum.inr l, Sum.inr r => Sum.inr (.or l r)

private theorem sumEval_mkAndSum {n : ℕ} (a b : Bool ⊕ ConstFreeNNF n) (x : BitString n) :
    sumEval (mkAndSum a b) x = (sumEval a x && sumEval b x) := by
  cases a with
  | inl ca => cases ca <;> cases b with
    | inl cb => cases cb <;> rfl
    | inr rb => simp [mkAndSum, sumEval]
  | inr la => cases b with
    | inl cb => cases cb <;> simp [mkAndSum, sumEval]
    | inr rb => rfl

private theorem sumEval_mkOrSum {n : ℕ} (a b : Bool ⊕ ConstFreeNNF n) (x : BitString n) :
    sumEval (mkOrSum a b) x = (sumEval a x || sumEval b x) := by
  cases a with
  | inl ca => cases ca <;> cases b with
    | inl cb => cases cb <;> rfl
    | inr rb => simp [mkOrSum, sumEval]
  | inr la => cases b with
    | inl cb => cases cb <;> simp [mkOrSum, sumEval]
    | inr rb => rfl

private theorem sumSize_mkAndSum_le {n : ℕ} (a b : Bool ⊕ ConstFreeNNF n) :
    sumSize (mkAndSum a b) ≤ sumSize a + sumSize b := by
  cases a with
  | inl ca => cases ca <;> cases b with
    | inl cb => cases cb <;> simp [mkAndSum, sumSize]
    | inr rb => simp [mkAndSum, sumSize]
  | inr la => cases b with
    | inl cb => cases cb <;> simp [mkAndSum, sumSize]
    | inr rb => simp [mkAndSum, sumSize, ConstFreeNNF.leafSize]

private theorem sumSize_mkOrSum_le {n : ℕ} (a b : Bool ⊕ ConstFreeNNF n) :
    sumSize (mkOrSum a b) ≤ sumSize a + sumSize b := by
  cases a with
  | inl ca => cases ca <;> cases b with
    | inl cb => cases cb <;> simp [mkOrSum, sumSize]
    | inr rb => simp [mkOrSum, sumSize]
  | inr la => cases b with
    | inl cb => cases cb <;> simp [mkOrSum, sumSize]
    | inr rb => simp [mkOrSum, sumSize, ConstFreeNNF.leafSize]

private def ConstFreeNNF.ofFormula {n : ℕ} : Formula signature n → Bool → Bool ⊕ ConstFreeNNF n
  | .input i, b => Sum.inr (.lit i b)
  | .gate (.const c) _, b => Sum.inl (c ^^ b)
  | .gate .not args, b => ConstFreeNNF.ofFormula (args 0) (!b)
  | .gate .and args, false =>
    mkAndSum (ConstFreeNNF.ofFormula (args 0) false) (ConstFreeNNF.ofFormula (args 1) false)
  | .gate .and args, true =>
    mkOrSum (ConstFreeNNF.ofFormula (args 0) true) (ConstFreeNNF.ofFormula (args 1) true)
  | .gate .or args, false =>
    mkOrSum (ConstFreeNNF.ofFormula (args 0) false) (ConstFreeNNF.ofFormula (args 1) false)
  | .gate .or args, true =>
    mkAndSum (ConstFreeNNF.ofFormula (args 0) true) (ConstFreeNNF.ofFormula (args 1) true)

private theorem sumEval_ofFormula {n : ℕ} (F : Formula signature n) (b : Bool) (x : BitString n) :
    sumEval (ConstFreeNNF.ofFormula F b) x = (F.eval interpretation x ^^ b) := by
  induction F generalizing b with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const c =>
      have hgate : Formula.gate (σ := signature) (Op.const c) args = Formula.const c := by
        congr 1; funext i; exact Fin.elim0 i
      change (c ^^ b) =
        ((Formula.gate (σ := signature) (Op.const c) args).eval interpretation x ^^ b)
      rw [hgate, Formula.eval_const]
    | not =>
      simp only [ConstFreeNNF.ofFormula]
      rw [ih 0 (!b), Formula.gate_not_eq, Formula.eval_not]
      cases (args 0).eval interpretation x <;> cases b <;> rfl
    | and =>
      cases b
      · simp only [ConstFreeNNF.ofFormula, sumEval_mkAndSum, ih 0 false, ih 1 false,
          Bool.xor_false]
        rw [Formula.gate_and_eq, Formula.eval_and]
      · simp only [ConstFreeNNF.ofFormula, sumEval_mkOrSum, ih 0 true, ih 1 true]
        rw [Formula.gate_and_eq, Formula.eval_and]
        cases (args 0).eval interpretation x <;> cases (args 1).eval interpretation x <;> rfl
    | or =>
      cases b
      · simp only [ConstFreeNNF.ofFormula, sumEval_mkOrSum, ih 0 false, ih 1 false,
          Bool.xor_false]
        rw [Formula.gate_or_eq, Formula.eval_or]
      · simp only [ConstFreeNNF.ofFormula, sumEval_mkAndSum, ih 0 true, ih 1 true]
        rw [Formula.gate_or_eq, Formula.eval_or]
        cases (args 0).eval interpretation x <;> cases (args 1).eval interpretation x <;> rfl

private theorem sumSize_ofFormula_le {n : ℕ} (F : Formula signature n) (b : Bool) :
    sumSize (ConstFreeNNF.ofFormula F b) ≤ F.leafSize := by
  induction F generalizing b with
  | input i => simp [ConstFreeNNF.ofFormula, sumSize, ConstFreeNNF.leafSize, Formula.leafSize_input]
  | gate op args ih =>
    cases op with
    | const c => simp [ConstFreeNNF.ofFormula, sumSize]
    | not =>
      rw [Formula.leafSize_gate, Fin.sum_univ_one]
      exact ih 0 (!b)
    | and =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      cases b
      · exact le_trans (sumSize_mkAndSum_le _ _) (Nat.add_le_add (ih 0 false) (ih 1 false))
      · exact le_trans (sumSize_mkOrSum_le _ _) (Nat.add_le_add (ih 0 true) (ih 1 true))
    | or =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      cases b
      · exact le_trans (sumSize_mkOrSum_le _ _) (Nat.add_le_add (ih 0 false) (ih 1 false))
      · exact le_trans (sumSize_mkAndSum_le _ _) (Nat.add_le_add (ih 0 true) (ih 1 true))

private theorem exists_const_or_constFreeNNF {n : ℕ} (f : BooleanFunction n) :
    (∃ c : Bool, ∀ x, f x = c) ∨
      ∃ T : ConstFreeNNF n, (∀ x, T.eval x = f x) ∧ T.leafSize ≤ formulaSize f := by
  rcases exists_computes_leafSize_eq f with ⟨F, hFcomp, hFleaf⟩
  cases h : ConstFreeNNF.ofFormula F false with
  | inl c =>
    left
    refine ⟨c, fun x ↦ ?_⟩
    have hv := sumEval_ofFormula F false x
    rw [h, hFcomp x, Bool.xor_false] at hv
    exact hv.symm
  | inr T =>
    right
    refine ⟨T, fun x ↦ ?_, ?_⟩
    · have hv := sumEval_ofFormula F false x
      rw [h, hFcomp x, Bool.xor_false] at hv
      exact hv
    · have hs := sumSize_ofFormula_le F false
      rw [h, hFleaf] at hs
      exact hs

end ConstFreeNNF

/-! ### 2. Real Span Programs for De Morgan Formulas -/

/-- A real span program over `n` Boolean inputs with target vector `e₀ ∈ ℝ^{tailDim + 1}` and
`rowCount` row vectors, each labeled by a literal `x_{litVar j} = litPol j`. -/
structure RealSpanProgram (n : ℕ) where
  /-- Dimension of the orthogonal complement of the target coordinate `0`. -/
  tailDim : ℕ
  /-- Number of literal-labeled row vectors. -/
  rowCount : ℕ
  /-- Input coordinate associated with each row. -/
  litVar : Fin rowCount → Fin n
  /-- Boolean polarity required to make each row available. -/
  litPol : Fin rowCount → Bool
  /-- Row vectors in `ℝ^{tailDim + 1}`. -/
  vec : Fin rowCount → Fin (tailDim + 1) → ℝ

namespace RealSpanProgram

/-- Whether row `j` is available on input `x`. -/
@[expose] def rowAvailable {n : ℕ} (P : RealSpanProgram n) (j : Fin P.rowCount)
    (x : BitString n) : Bool :=
  x (P.litVar j) == P.litPol j

/-- A row with polarity `true` is available exactly when its variable evaluates to `true`. -/
@[simp]
theorem rowAvailable_of_litPol_true {n : ℕ} (P : RealSpanProgram n) {j : Fin P.rowCount}
    (h : P.litPol j = true) (x : BitString n) :
    P.rowAvailable j x = x (P.litVar j) := by
  simp [rowAvailable, h]

/-- A row labeled with polarity `false` is available when its variable evaluates to `false`. -/
@[simp]
theorem rowAvailable_of_litPol_false {n : ℕ} (P : RealSpanProgram n) {j : Fin P.rowCount}
    (h : P.litPol j = false) (x : BitString n) :
    P.rowAvailable j x = !x (P.litVar j) := by
  simp [rowAvailable, h]

/-- Positive and negative witness squared-norm bounds for a real span program computing `f`. -/
@[expose] def HasWitnessBounds {n : ℕ} (P : RealSpanProgram n) (f : BooleanFunction n)
    (wPos wNeg : ℝ) : Prop :=
  0 < wPos ∧ 0 < wNeg ∧
  (∀ x : BitString n, f x = true →
    ∃ w : Fin P.rowCount → ℝ,
      (∀ j, P.rowAvailable j x = false → w j = 0) ∧
      (∀ a : Fin (P.tailDim + 1),
        ∑ j : Fin P.rowCount, w j * P.vec j a = if a.1 = 0 then 1 else 0) ∧
      ∑ j : Fin P.rowCount, w j ^ 2 ≤ wPos) ∧
  (∀ x : BitString n, f x = false →
    ∃ y : Fin (P.tailDim + 1) → ℝ,
      y 0 = 1 ∧
      (∀ j, P.rowAvailable j x = true → ∑ a : Fin (P.tailDim + 1), y a * P.vec j a = 0) ∧
      ∑ j : Fin P.rowCount, (∑ a : Fin (P.tailDim + 1), y a * P.vec j a) ^ 2 ≤ wNeg)

private def scale {n : ℕ} (P : RealSpanProgram n) (α : ℝ) : RealSpanProgram n where
  tailDim := P.tailDim
  rowCount := P.rowCount
  litVar := P.litVar
  litPol := P.litPol
  vec := fun j a => α * P.vec j a

private theorem hasWitnessBounds_scale {n : ℕ} {P : RealSpanProgram n} {f : BooleanFunction n}
    {wPos wNeg α : ℝ} (hP : P.HasWitnessBounds f wPos wNeg) (hα : 0 < α) :
    (P.scale α).HasWitnessBounds f (wPos / α ^ 2) (α ^ 2 * wNeg) := by
  rcases hP with ⟨hwP, hwN, hpos, hneg⟩
  refine ⟨div_pos hwP (sq_pos_of_pos hα), mul_pos (sq_pos_of_pos hα) hwN, ?_, ?_⟩
  · intro x hx
    rcases hpos x hx with ⟨w, hsupp, hsum, hnorm⟩
    refine ⟨fun j => w j / α, fun j hj => by dsimp only; rw [hsupp j hj, zero_div], fun a => ?_, ?_⟩
    · simp only [scale]
      have hterm : ∀ j : Fin P.rowCount, w j / α * (α * P.vec j a) = w j * P.vec j a := fun j => by
        field_simp [hα.ne']
      simp_rw [hterm]
      exact hsum a
    · calc ∑ j : Fin P.rowCount, (w j / α) ^ 2
          = ∑ j : Fin P.rowCount, (α ^ 2)⁻¹ * w j ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [div_pow, div_eq_inv_mul]
        _ = (α ^ 2)⁻¹ * ∑ j : Fin P.rowCount, w j ^ 2 := by rw [← Finset.mul_sum]
        _ = (∑ j : Fin P.rowCount, w j ^ 2) / α ^ 2 := by rw [div_eq_inv_mul]
        _ ≤ wPos / α ^ 2 := div_le_div_of_nonneg_right hnorm (sq_nonneg α)
  · intro x hx
    rcases hneg x hx with ⟨y, hy0, horth, hnorm⟩
    refine ⟨y, hy0, fun j hj => ?_, ?_⟩
    · change ∑ a : Fin (P.tailDim + 1), y a * (α * P.vec j a) = 0
      have h1 : ∑ a : Fin (P.tailDim + 1), y a * (α * P.vec j a) =
          α * ∑ a : Fin (P.tailDim + 1), y a * P.vec j a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, horth j hj, mul_zero]
    · change ∑ j : Fin P.rowCount,
          (∑ a : Fin (P.tailDim + 1), y a * (α * P.vec j a)) ^ 2 ≤ α ^ 2 * wNeg
      have h1 : ∀ j : Fin P.rowCount,
          (∑ a : Fin (P.tailDim + 1), y a * (α * P.vec j a)) ^ 2 =
            α ^ 2 * (∑ a : Fin (P.tailDim + 1), y a * P.vec j a) ^ 2 := fun j => by
        have : ∑ a : Fin (P.tailDim + 1), y a * (α * P.vec j a) =
            α * ∑ a : Fin (P.tailDim + 1), y a * P.vec j a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [this, mul_pow]
      simp_rw [h1, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg α)

private def ofLit {n : ℕ} (i : Fin n) (neg : Bool) : RealSpanProgram n where
  tailDim := 0
  rowCount := 1
  litVar := fun _ => i
  litPol := fun _ => !neg
  vec := fun _ _ => 1

private theorem hasWitnessBounds_ofLit {n : ℕ} (i : Fin n) (neg : Bool) :
    (ofLit i neg).HasWitnessBounds (fun x => x i ^^ neg) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, ?_, ?_⟩
  · intro x hx
    refine ⟨fun _ => 1, fun j hj => ?_, fun a => ?_, by
      change ∑ _j : Fin 1, (1 : ℝ) ^ 2 ≤ 1; simp⟩
    · exfalso
      simp only [ofLit, rowAvailable] at hj
      cases hxi : x i <;> cases neg <;> simp_all
    · fin_cases a
      change ∑ _j : Fin 1, (1 : ℝ) * 1 = 1
      simp
  · intro x hx
    refine ⟨fun _ => 1, rfl, fun j hj => ?_, by
      change ∑ _j : Fin 1, (∑ _a : Fin 1, (1 : ℝ) * 1) ^ 2 ≤ 1; simp⟩
    · exfalso
      simp only [ofLit, rowAvailable] at hj
      cases hxi : x i <;> cases neg <;> simp_all

private def mkOr {n : ℕ} (P₁ P₂ : RealSpanProgram n) : RealSpanProgram n where
  tailDim := P₁.tailDim + P₂.tailDim
  rowCount := P₁.rowCount + P₂.rowCount
  litVar := Fin.addCases P₁.litVar P₂.litVar
  litPol := Fin.addCases P₁.litPol P₂.litPol
  vec := Fin.addCases
    (fun j => Fin.cons (P₁.vec j 0) (Fin.addCases (fun k => P₁.vec j k.succ) (fun _ => 0)))
    (fun j => Fin.cons (P₂.vec j 0) (Fin.addCases (fun _ => 0) (fun k => P₂.vec j k.succ)))

private theorem hasWitnessBounds_mkOr {n : ℕ} {P₁ P₂ : RealSpanProgram n}
    {f₁ f₂ : BooleanFunction n} {wN₁ wN₂ : ℝ}
    (h₁ : P₁.HasWitnessBounds f₁ 1 wN₁) (h₂ : P₂.HasWitnessBounds f₂ 1 wN₂) :
    (mkOr P₁ P₂).HasWitnessBounds (fun x => f₁ x || f₂ x) 1 (wN₁ + wN₂) := by
  rcases h₁ with ⟨_, hwN₁, hpos₁, hneg₁⟩
  rcases h₂ with ⟨_, hwN₂, hpos₂, hneg₂⟩
  refine ⟨zero_lt_one, add_pos hwN₁ hwN₂, ?_, ?_⟩
  · intro x hx
    rcases Bool.or_eq_true_iff.mp hx with h1 | h2
    · rcases hpos₁ x h1 with ⟨w₁, hsupp₁, hsum₁, hnorm₁⟩
      let w : Fin (P₁.rowCount + P₂.rowCount) → ℝ := Fin.addCases w₁ (fun _ => 0)
      refine ⟨w, ?_, ?_, ?_⟩
      · intro j hj
        refine Fin.addCases (motive := fun j : Fin (P₁.rowCount + P₂.rowCount) =>
            (mkOr P₁ P₂).rowAvailable j x = false → w j = 0)
          (fun j₁ hj₁ => by
            simp only [w, Fin.addCases_left]
            exact hsupp₁ j₁ (by simpa [mkOr, rowAvailable] using hj₁))
          (fun j₂ _ => by simp [w]) j hj
      · intro a
        change ∑ j : Fin (P₁.rowCount + P₂.rowCount), w j * (mkOr P₁ P₂).vec j a =
          if a.1 = 0 then 1 else 0
        rw [Fin.sum_univ_add]
        have hzero : ∑ j₂ : Fin P₂.rowCount,
            w (Fin.natAdd P₁.rowCount j₂) *
              (mkOr P₁ P₂).vec (Fin.natAdd P₁.rowCount j₂) a = 0 := by
          simp [w]
        rw [hzero, add_zero]
        refine Fin.cases ?_ (fun t => ?_) a
        · simp only [w, mkOr, Fin.addCases_left, Fin.val_zero, ↓reduceIte]
          have h1 := hsum₁ 0
          simp only [Fin.val_zero, ↓reduceIte] at h1
          exact h1
        · refine Fin.addCases (motive := fun t : Fin (P₁.tailDim + P₂.tailDim) =>
              ∑ j₁ : Fin P₁.rowCount, w (Fin.castAdd P₂.rowCount j₁) *
                (mkOr P₁ P₂).vec (Fin.castAdd P₂.rowCount j₁) t.succ =
              if t.succ.1 = 0 then 1 else 0)
            (fun k => by
              have hk := hsum₁ k.succ
              simpa [w, mkOr] using hk)
            (fun k => by simp [w, mkOr]) t
      · change ∑ j : Fin (P₁.rowCount + P₂.rowCount), w j ^ 2 ≤ 1
        rw [Fin.sum_univ_add]
        simp [w, hnorm₁]
    · rcases hpos₂ x h2 with ⟨w₂, hsupp₂, hsum₂, hnorm₂⟩
      let w : Fin (P₁.rowCount + P₂.rowCount) → ℝ := Fin.addCases (fun _ => 0) w₂
      refine ⟨w, ?_, ?_, ?_⟩
      · intro j hj
        refine Fin.addCases (motive := fun j : Fin (P₁.rowCount + P₂.rowCount) =>
            (mkOr P₁ P₂).rowAvailable j x = false → w j = 0)
          (fun j₁ _ => by simp [w])
          (fun j₂ hj₂ => by
            simp only [w, Fin.addCases_right]
            exact hsupp₂ j₂ (by simpa [mkOr, rowAvailable] using hj₂)) j hj
      · intro a
        change ∑ j : Fin (P₁.rowCount + P₂.rowCount), w j * (mkOr P₁ P₂).vec j a =
          if a.1 = 0 then 1 else 0
        rw [Fin.sum_univ_add]
        have hzero : ∑ j₁ : Fin P₁.rowCount,
            w (Fin.castAdd P₂.rowCount j₁) *
              (mkOr P₁ P₂).vec (Fin.castAdd P₂.rowCount j₁) a = 0 := by
          simp [w]
        rw [hzero, zero_add]
        refine Fin.cases ?_ (fun t => ?_) a
        · simp only [w, mkOr, Fin.addCases_right, Fin.val_zero, ↓reduceIte]
          have h2 := hsum₂ 0
          simp only [Fin.val_zero, ↓reduceIte] at h2
          exact h2
        · refine Fin.addCases (motive := fun t : Fin (P₁.tailDim + P₂.tailDim) =>
              ∑ j₂ : Fin P₂.rowCount, w (Fin.natAdd P₁.rowCount j₂) *
                (mkOr P₁ P₂).vec (Fin.natAdd P₁.rowCount j₂) t.succ =
              if t.succ.1 = 0 then 1 else 0)
            (fun k => by simp [w, mkOr])
            (fun k => by
              have hk := hsum₂ k.succ
              simpa [w, mkOr] using hk) t
      · change ∑ j : Fin (P₁.rowCount + P₂.rowCount), w j ^ 2 ≤ 1
        rw [Fin.sum_univ_add]
        simp [w, hnorm₂]
  · intro x hx
    have hf1 : f₁ x = false := by cases h1 : f₁ x <;> simp_all
    have hf2 : f₂ x = false := by cases h2 : f₂ x <;> simp_all
    rcases hneg₁ x hf1 with ⟨y₁, hy₁0, horth₁, hnorm₁⟩
    rcases hneg₂ x hf2 with ⟨y₂, hy₂0, horth₂, hnorm₂⟩
    let y : Fin (P₁.tailDim + P₂.tailDim + 1) → ℝ :=
      Fin.cons 1 (Fin.addCases (fun k => y₁ k.succ) (fun k => y₂ k.succ))
    have hdot₁ : ∀ j₁ : Fin P₁.rowCount,
        ∑ a : Fin (P₁.tailDim + P₂.tailDim + 1),
          y a * (mkOr P₁ P₂).vec (Fin.castAdd P₂.rowCount j₁) a =
        ∑ a : Fin (P₁.tailDim + 1), y₁ a * P₁.vec j₁ a := by
      intro j₁
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
      simp [y, mkOr, hy₁0]
    have hdot₂ : ∀ j₂ : Fin P₂.rowCount,
        ∑ a : Fin (P₁.tailDim + P₂.tailDim + 1),
          y a * (mkOr P₁ P₂).vec (Fin.natAdd P₁.rowCount j₂) a =
        ∑ a : Fin (P₂.tailDim + 1), y₂ a * P₂.vec j₂ a := by
      intro j₂
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
      simp [y, mkOr, hy₂0]
    refine ⟨y, rfl, ?_, ?_⟩
    · intro j hj
      refine Fin.addCases (motive := fun j : Fin (P₁.rowCount + P₂.rowCount) =>
          (mkOr P₁ P₂).rowAvailable j x = true →
            ∑ a : Fin (P₁.tailDim + P₂.tailDim + 1), y a * (mkOr P₁ P₂).vec j a = 0)
        (fun j₁ hj₁ => by
          rw [hdot₁ j₁]
          exact horth₁ j₁ (by simpa [mkOr, rowAvailable] using hj₁))
        (fun j₂ hj₂ => by
          rw [hdot₂ j₂]
          exact horth₂ j₂ (by simpa [mkOr, rowAvailable] using hj₂)) j hj
    · change ∑ j : Fin (P₁.rowCount + P₂.rowCount),
          (∑ a : Fin (P₁.tailDim + P₂.tailDim + 1), y a * (mkOr P₁ P₂).vec j a) ^ 2 ≤ wN₁ + wN₂
      rw [Fin.sum_univ_add]
      simp_rw [hdot₁, hdot₂]
      exact add_le_add hnorm₁ hnorm₂

private def mkAnd {n : ℕ} (P₁ P₂ : RealSpanProgram n) : RealSpanProgram n where
  tailDim := (P₁.tailDim + P₂.tailDim) + 1
  rowCount := P₁.rowCount + P₂.rowCount
  litVar := Fin.addCases P₁.litVar P₂.litVar
  litPol := Fin.addCases P₁.litPol P₂.litPol
  vec := Fin.addCases
    (fun j => Fin.cons (P₁.vec j 0)
      (Fin.cons (-P₁.vec j 0) (Fin.addCases (fun k => P₁.vec j k.succ) (fun _ => 0))))
    (fun j => Fin.cons 0
      (Fin.cons (P₂.vec j 0) (Fin.addCases (fun _ => 0) (fun k => P₂.vec j k.succ))))

private theorem hasWitnessBounds_mkAnd {n : ℕ} {P₁ P₂ : RealSpanProgram n}
    {f₁ f₂ : BooleanFunction n} {wP₁ wP₂ : ℝ}
    (h₁ : P₁.HasWitnessBounds f₁ wP₁ 1) (h₂ : P₂.HasWitnessBounds f₂ wP₂ 1) :
    (mkAnd P₁ P₂).HasWitnessBounds (fun x => f₁ x && f₂ x) (wP₁ + wP₂) 1 := by
  rcases h₁ with ⟨hwP₁, _, hpos₁, hneg₁⟩
  rcases h₂ with ⟨hwP₂, _, hpos₂, hneg₂⟩
  refine ⟨add_pos hwP₁ hwP₂, zero_lt_one, ?_, ?_⟩
  · intro x hx
    have hf1 : f₁ x = true := by cases h1 : f₁ x <;> simp_all
    have hf2 : f₂ x = true := by cases h2 : f₂ x <;> simp_all
    rcases hpos₁ x hf1 with ⟨w₁, hsupp₁, hsum₁, hnorm₁⟩
    rcases hpos₂ x hf2 with ⟨w₂, hsupp₂, hsum₂, hnorm₂⟩
    let w : Fin (P₁.rowCount + P₂.rowCount) → ℝ := Fin.addCases w₁ w₂
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j hj
      refine Fin.addCases (motive := fun j : Fin (P₁.rowCount + P₂.rowCount) =>
          (mkAnd P₁ P₂).rowAvailable j x = false → w j = 0)
        (fun j₁ hj₁ => by
          simp only [w, Fin.addCases_left]
          exact hsupp₁ j₁ (by simpa [mkAnd, rowAvailable] using hj₁))
        (fun j₂ hj₂ => by
          simp only [w, Fin.addCases_right]
          exact hsupp₂ j₂ (by simpa [mkAnd, rowAvailable] using hj₂)) j hj
    · intro a
      change ∑ j : Fin (P₁.rowCount + P₂.rowCount), w j * (mkAnd P₁ P₂).vec j a =
        if a.1 = 0 then 1 else 0
      rw [Fin.sum_univ_add]
      refine Fin.cases ?_ (fun b => ?_) a
      · simp only [w, mkAnd, Fin.addCases_left, Fin.addCases_right, Fin.val_zero, ↓reduceIte]
        have h1 := hsum₁ 0
        simp only [Fin.val_zero, ↓reduceIte] at h1
        have h2 : ∑ i : Fin P₂.rowCount, w₂ i * (0 : ℝ) = 0 := by simp
        change ∑ i : Fin P₁.rowCount, w₁ i * P₁.vec i 0 +
            ∑ i : Fin P₂.rowCount, w₂ i * (0 : ℝ) = 1
        rw [h1, h2, add_zero]
      · refine Fin.cases ?_ (fun t => ?_) b
        · have h1 := hsum₁ 0
          have h2 := hsum₂ 0
          simp only [Fin.val_zero, ↓reduceIte] at h1 h2
          simp only [w, mkAnd, Fin.addCases_left, Fin.addCases_right, Fin.cons_succ, Fin.cons_zero,
            mul_neg, Finset.sum_neg_distrib, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
          linarith
        · refine Fin.addCases (motive := fun t : Fin (P₁.tailDim + P₂.tailDim) =>
              ∑ j₁ : Fin P₁.rowCount, w (Fin.castAdd P₂.rowCount j₁) *
                (mkAnd P₁ P₂).vec (Fin.castAdd P₂.rowCount j₁) t.succ.succ +
              ∑ j₂ : Fin P₂.rowCount, w (Fin.natAdd P₁.rowCount j₂) *
                (mkAnd P₁ P₂).vec (Fin.natAdd P₁.rowCount j₂) t.succ.succ =
              if t.succ.succ.1 = 0 then 1 else 0)
            (fun k => by
              have h1 := hsum₁ k.succ
              simpa [w, mkAnd] using h1)
            (fun k => by
              have h2 := hsum₂ k.succ
              simpa [w, mkAnd] using h2) t
    · change ∑ j : Fin (P₁.rowCount + P₂.rowCount), w j ^ 2 ≤ wP₁ + wP₂
      rw [Fin.sum_univ_add]
      simp only [w, Fin.addCases_left, Fin.addCases_right]
      exact add_le_add hnorm₁ hnorm₂
  · intro x hx
    have hcases : f₁ x = false ∨ f₂ x = false := by
      cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
    rcases hcases with hf1 | hf2
    · rcases hneg₁ x hf1 with ⟨y₁, hy₁0, horth₁, hnorm₁⟩
      let y : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1) → ℝ :=
        Fin.cons 1 (Fin.cons 0 (Fin.addCases (fun k => y₁ k.succ) (fun _ => 0)))
      have hdot₁ : ∀ j₁ : Fin P₁.rowCount,
          ∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1),
            y a * (mkAnd P₁ P₂).vec (Fin.castAdd P₂.rowCount j₁) a =
          ∑ a : Fin (P₁.tailDim + 1), y₁ a * P₁.vec j₁ a := by
        intro j₁
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
        simp [y, mkAnd, hy₁0]
      have hdot₂ : ∀ j₂ : Fin P₂.rowCount,
          ∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1),
            y a * (mkAnd P₁ P₂).vec (Fin.natAdd P₁.rowCount j₂) a = 0 := by
        intro j₂
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
        simp [y, mkAnd]
      refine ⟨y, rfl, ?_, ?_⟩
      · intro j hj
        refine Fin.addCases (motive := fun j : Fin (P₁.rowCount + P₂.rowCount) =>
            (mkAnd P₁ P₂).rowAvailable j x = true →
              ∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1), y a * (mkAnd P₁ P₂).vec j a = 0)
          (fun j₁ hj₁ => by
            rw [hdot₁ j₁]
            exact horth₁ j₁ (by simpa [mkAnd, rowAvailable] using hj₁))
          (fun j₂ _ => hdot₂ j₂) j hj
      · change ∑ j : Fin (P₁.rowCount + P₂.rowCount),
            (∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1), y a * (mkAnd P₁ P₂).vec j a) ^ 2 ≤ 1
        rw [Fin.sum_univ_add]
        simp_rw [hdot₁, hdot₂]
        simpa using hnorm₁
    · rcases hneg₂ x hf2 with ⟨y₂, hy₂0, horth₂, hnorm₂⟩
      let y : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1) → ℝ :=
        Fin.cons 1 (Fin.cons 1 (Fin.addCases (fun _ => 0) (fun k => y₂ k.succ)))
      have hdot₁ : ∀ j₁ : Fin P₁.rowCount,
          ∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1),
            y a * (mkAnd P₁ P₂).vec (Fin.castAdd P₂.rowCount j₁) a = 0 := by
        intro j₁
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
        simp [y, mkAnd]
      have hdot₂ : ∀ j₂ : Fin P₂.rowCount,
          ∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1),
            y a * (mkAnd P₁ P₂).vec (Fin.natAdd P₁.rowCount j₂) a =
          ∑ a : Fin (P₂.tailDim + 1), y₂ a * P₂.vec j₂ a := by
        intro j₂
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
        simp [y, mkAnd, hy₂0]
      refine ⟨y, rfl, ?_, ?_⟩
      · intro j hj
        refine Fin.addCases (motive := fun j : Fin (P₁.rowCount + P₂.rowCount) =>
            (mkAnd P₁ P₂).rowAvailable j x = true →
              ∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1), y a * (mkAnd P₁ P₂).vec j a = 0)
          (fun j₁ _ => hdot₁ j₁)
          (fun j₂ hj₂ => by
            rw [hdot₂ j₂]
            exact horth₂ j₂ (by simpa [mkAnd, rowAvailable] using hj₂)) j hj
      · change ∑ j : Fin (P₁.rowCount + P₂.rowCount),
            (∑ a : Fin ((P₁.tailDim + P₂.tailDim) + 1 + 1), y a * (mkAnd P₁ P₂).vec j a) ^ 2 ≤ 1
        rw [Fin.sum_univ_add]
        simp_rw [hdot₁, hdot₂]
        simpa using hnorm₂

private theorem exists_realSpanProgram_prod_le {n : ℕ} (T : ConstFreeNNF n) :
    ∃ (P : RealSpanProgram n) (wPos wNeg : ℝ),
      P.HasWitnessBounds T.eval wPos wNeg ∧ wPos * wNeg ≤ (T.leafSize : ℝ) := by
  induction T with
  | lit i neg =>
    exact ⟨ofLit i neg, 1, 1, hasWitnessBounds_ofLit i neg, by simp [ConstFreeNNF.leafSize]⟩
  | or l r ihl ihr =>
    rcases ihl with ⟨P₁, wP₁, wN₁, h₁, hle₁⟩
    rcases ihr with ⟨P₂, wP₂, wN₂, h₂, hle₂⟩
    have hwP₁ : 0 < wP₁ := h₁.1
    have hwP₂ : 0 < wP₂ := h₂.1
    have h1' := hasWitnessBounds_scale h₁ (Real.sqrt_pos.mpr hwP₁)
    have h2' := hasWitnessBounds_scale h₂ (Real.sqrt_pos.mpr hwP₂)
    rw [Real.sq_sqrt hwP₁.le, div_self hwP₁.ne'] at h1'
    rw [Real.sq_sqrt hwP₂.le, div_self hwP₂.ne'] at h2'
    refine ⟨mkOr (P₁.scale (Real.sqrt wP₁)) (P₂.scale (Real.sqrt wP₂)), 1,
      wP₁ * wN₁ + wP₂ * wN₂, hasWitnessBounds_mkOr h1' h2', ?_⟩
    simp only [one_mul, ConstFreeNNF.leafSize, Nat.cast_add]
    linarith
  | and l r ihl ihr =>
    rcases ihl with ⟨P₁, wP₁, wN₁, h₁, hle₁⟩
    rcases ihr with ⟨P₂, wP₂, wN₂, h₂, hle₂⟩
    have hwN₁ : 0 < wN₁ := h₁.2.1
    have hwN₂ : 0 < wN₂ := h₂.2.1
    have hα₁ : 0 < (Real.sqrt wN₁)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hwN₁)
    have hα₂ : 0 < (Real.sqrt wN₂)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hwN₂)
    have h1' := hasWitnessBounds_scale h₁ hα₁
    have h2' := hasWitnessBounds_scale h₂ hα₂
    rw [inv_pow, Real.sq_sqrt hwN₁.le, div_inv_eq_mul, inv_mul_cancel₀ hwN₁.ne'] at h1'
    rw [inv_pow, Real.sq_sqrt hwN₂.le, div_inv_eq_mul, inv_mul_cancel₀ hwN₂.ne'] at h2'
    refine ⟨mkAnd (P₁.scale (Real.sqrt wN₁)⁻¹) (P₂.scale (Real.sqrt wN₂)⁻¹),
      wP₁ * wN₁ + wP₂ * wN₂, 1, hasWitnessBounds_mkAnd h1' h2', ?_⟩
    simp only [mul_one, ConstFreeNNF.leafSize, Nat.cast_add]
    linarith

private theorem exists_balanced_realSpanProgram_of_nnf {n : ℕ} (T : ConstFreeNNF n) :
    ∃ P : RealSpanProgram n,
      P.HasWitnessBounds T.eval (Real.sqrt T.leafSize) (Real.sqrt T.leafSize) := by
  rcases exists_realSpanProgram_prod_le T with ⟨P, wPos, wNeg, hP, hprod⟩
  have hwP : 0 < wPos := hP.1
  have hwN : 0 < wNeg := hP.2.1
  let α : ℝ := Real.sqrt (Real.sqrt (wPos / wNeg))
  have hα : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hwP hwN))
  have hα2 : α ^ 2 = Real.sqrt (wPos / wNeg) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hscaled := hasWitnessBounds_scale hP hα
  have hsq : Real.sqrt (wPos * wNeg) ≤ Real.sqrt T.leafSize := Real.sqrt_le_sqrt hprod
  have hwPos_eq : wPos / α ^ 2 = Real.sqrt (wPos * wNeg) := by
    rw [hα2, Real.sqrt_div hwP.le, div_div_eq_mul_div,
      Real.sqrt_mul hwP.le, mul_div_assoc]
    have hsqP : Real.sqrt wPos * Real.sqrt wPos = wPos := Real.mul_self_sqrt hwP.le
    have hne : Real.sqrt wPos ≠ 0 := (Real.sqrt_pos.mpr hwP).ne'
    field_simp [hne]
    nlinarith [hsqP]
  have hwNeg_eq : α ^ 2 * wNeg = Real.sqrt (wPos * wNeg) := by
    rw [hα2, Real.sqrt_div hwP.le, Real.sqrt_mul hwP.le]
    have hsqN : Real.sqrt wNeg * Real.sqrt wNeg = wNeg := Real.mul_self_sqrt hwN.le
    have hne : Real.sqrt wNeg ≠ 0 := (Real.sqrt_pos.mpr hwN).ne'
    field_simp [hne]
    nlinarith [hsqN]
  rcases hscaled with ⟨_, _, hpos, hneg⟩
  have hLpos : 0 < Real.sqrt T.leafSize := Real.sqrt_pos.mpr (Nat.cast_pos.mpr T.leafSize_pos)
  refine ⟨P.scale α, hLpos, hLpos, ?_, ?_⟩
  · intro x hx
    rcases hpos x hx with ⟨w, hs, ha, hn⟩
    exact ⟨w, hs, ha, le_trans hn (by rw [hwPos_eq]; exact hsq)⟩
  · intro x hx
    rcases hneg x hx with ⟨y, hy0, ho, hn⟩
    exact ⟨y, hy0, ho, le_trans hn (by rw [hwNeg_eq]; exact hsq)⟩

/-- Every Boolean function `f : BitString n → Bool` is either constant or computed by a real span
program with positive and negative witness squared-norm bounds at most `√(formulaSize f)` (with
`1 ≤ formulaSize f`). -/
theorem exists_const_or_balanced_realSpanProgram {n : ℕ} (f : BooleanFunction n) :
    (∃ c : Bool, ∀ x, f x = c) ∨
      (1 ≤ formulaSize f ∧ ∃ P : RealSpanProgram n,
        P.HasWitnessBounds f (Real.sqrt (formulaSize f)) (Real.sqrt (formulaSize f))) := by
  rcases exists_const_or_constFreeNNF f with hconst | ⟨T, hTeval, hTsz⟩
  · exact Or.inl hconst
  · right
    have hL1 : 1 ≤ formulaSize f := le_trans T.leafSize_pos hTsz
    rcases exists_balanced_realSpanProgram_of_nnf T with ⟨P, hP⟩
    have hf : T.eval = f := funext hTeval
    rw [hf] at hP
    have hrt : Real.sqrt T.leafSize ≤ Real.sqrt (formulaSize f) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hTsz)
    have hLpos : 0 < Real.sqrt (formulaSize f) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rcases hP with ⟨_, _, hpos, hneg⟩
    refine ⟨hL1, P, hLpos, hLpos, ?_, ?_⟩
    · intro x hx
      rcases hpos x hx with ⟨w, hs, ha, hn⟩
      exact ⟨w, hs, ha, le_trans hn hrt⟩
    · intro x hx
      rcases hneg x hx with ⟨y, hy0, ho, hn⟩
      exact ⟨y, hy0, ho, le_trans hn hrt⟩

end RealSpanProgram

end CslibFrontier.Circuits.Boolean
