module

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination

/-!
# Formal Degree and Peeling Reduction for Arithmetic Formulas

Formal degree and subformula peeling decomposition for algebraic formulas over the arithmetic
basis (`Cslib.Circuits.arithSignature`).

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.formulaPoly`: the multivariate polynomial in
  `MvPolynomial (Fin n) F` computed by an arithmetic formula.
* `CslibFrontier.Computability.Circuit.Arithmetic.formalDegree`: syntactic formal degree of an
  arithmetic formula (1 on input leaves, 0 on constant leaves, `max` on additions, `+` on
  multiplications).
* `CslibFrontier.Computability.Circuit.Arithmetic.mapFormula`: maps constant leaves along a ring
  homomorphism or scalar function.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.formalDegree_le_leafSize`: the formal degree is
  bounded above by the non-constant leaf size.
* `CslibFrontier.Computability.Circuit.Arithmetic.totalDegree_formulaPoly_le_formalDegree`: the
  total degree of the computed polynomial is bounded above by the formal degree.
* `CslibFrontier.Computability.Circuit.Arithmetic.card_filter_pderiv_ne_zero_le_leafSize`: the
  number of variables with nonzero partial derivative in `formulaPoly Φ` is at most `Φ.leafSize`.
* `CslibFrontier.Computability.Circuit.Arithmetic.formula_vertex_pick`: for any `1 ≤ t` at most
  the formal degree of `Φ`, there is a subformula `Ψ` of formal degree in `[t, 2t - 1]` yielding
  a linear decomposition `formulaPoly Φ = h * formulaPoly Ψ + f` with constant substitutions
  computed in leaf size at most `Φ.leafSize - Ψ.leafSize`.
* `CslibFrontier.Computability.Circuit.Arithmetic.formal_degree_reduce`: for any `d' ≥ 3`, every
  arithmetic formula `Φ` decomposes as a formula `Φ'` of formal degree `< d'` plus a sum of `k`
  products of constant-free polynomials with `k * d' ≤ 3 * Φ.leafSize`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Cslib.Circuits

variable {F : Type*} {n : ℕ}

/-- The formal polynomial in `MvPolynomial (Fin n) F` computed by an arithmetic formula
`Φ : Formula (arithSignature F) n`. -/
@[expose] noncomputable def formulaPoly [CommSemiring F]
    (Φ : Formula (arithSignature F) n) : MvPolynomial (Fin n) F :=
  Φ.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X

/-- The formal degree of an arithmetic formula: variable leaves have formal degree `1`, constant
leaves have formal degree `0`, sums take `max`, and products add. -/
@[expose] def formalDegree : Formula (arithSignature F) n → ℕ
  | .input _ => 1
  | .gate .add args => max (formalDegree (args 0)) (formalDegree (args 1))
  | .gate .mul args => formalDegree (args 0) + formalDegree (args 1)
  | .gate (.const _) _ => 0

/-- Polynomial computed by an input leaf. -/
@[simp] theorem formulaPoly_input [CommSemiring F] (i : Fin n) :
    formulaPoly (.input i : Formula (arithSignature F) n) = X i :=
  rfl

/-- Polynomial computed by a constant gate. -/
@[simp] theorem formulaPoly_const [CommSemiring F] (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    formulaPoly (.gate (.const c) args) = C c :=
  rfl

/-- Polynomial computed by an addition gate. -/
@[simp] theorem formulaPoly_add [CommSemiring F]
    (args : Fin 2 → Formula (arithSignature F) n) :
    formulaPoly (.gate .add args) = formulaPoly (args 0) + formulaPoly (args 1) :=
  rfl

/-- Polynomial computed by a multiplication gate. -/
@[simp] theorem formulaPoly_mul [CommSemiring F]
    (args : Fin 2 → Formula (arithSignature F) n) :
    formulaPoly (.gate .mul args) = formulaPoly (args 0) * formulaPoly (args 1) :=
  rfl

/-- Formal degree of an input leaf. -/
@[simp] theorem formalDegree_input (i : Fin n) :
    formalDegree (.input i : Formula (arithSignature F) n) = 1 :=
  rfl

/-- Formal degree of a constant gate. -/
@[simp] theorem formalDegree_const (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    formalDegree (.gate (.const c) args) = 0 :=
  rfl

/-- Formal degree of an addition gate. -/
@[simp] theorem formalDegree_add (args : Fin 2 → Formula (arithSignature F) n) :
    formalDegree (.gate .add args) = max (formalDegree (args 0)) (formalDegree (args 1)) :=
  rfl

/-- Formal degree of a multiplication gate. -/
@[simp] theorem formalDegree_mul (args : Fin 2 → Formula (arithSignature F) n) :
    formalDegree (.gate .mul args) = formalDegree (args 0) + formalDegree (args 1) :=
  rfl

/-- Constant arithmetic formula node for `c : F`. -/
@[expose] def formulaConst (c : F) : Formula (arithSignature F) n :=
  .gate (.const c) Fin.elim0

/-- Addition of two arithmetic formulas. -/
@[expose] def formulaAdd (Φ₁ Φ₂ : Formula (arithSignature F) n) : Formula (arithSignature F) n :=
  .gate .add ![Φ₁, Φ₂]

/-- Multiplication of two arithmetic formulas. -/
@[expose] def formulaMul (Φ₁ Φ₂ : Formula (arithSignature F) n) : Formula (arithSignature F) n :=
  .gate .mul ![Φ₁, Φ₂]

/-- Polynomial computed by `formulaConst`. -/
@[simp] theorem formulaPoly_formulaConst [CommSemiring F] (c : F) :
    formulaPoly (formulaConst (n := n) c) = C c :=
  rfl

/-- Polynomial computed by `formulaAdd`. -/
@[simp] theorem formulaPoly_formulaAdd [CommSemiring F]
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    formulaPoly (formulaAdd Φ₁ Φ₂) = formulaPoly Φ₁ + formulaPoly Φ₂ :=
  rfl

/-- Polynomial computed by `formulaMul`. -/
@[simp] theorem formulaPoly_formulaMul [CommSemiring F]
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    formulaPoly (formulaMul Φ₁ Φ₂) = formulaPoly Φ₁ * formulaPoly Φ₂ :=
  rfl

/-- Formal degree of `formulaConst`. -/
@[simp] theorem formalDegree_formulaConst (c : F) :
    formalDegree (formulaConst (n := n) c) = 0 :=
  rfl

/-- Formal degree of `formulaAdd`. -/
@[simp] theorem formalDegree_formulaAdd (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    formalDegree (formulaAdd Φ₁ Φ₂) = max (formalDegree Φ₁) (formalDegree Φ₂) :=
  rfl

/-- Formal degree of `formulaMul`. -/
@[simp] theorem formalDegree_formulaMul (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    formalDegree (formulaMul Φ₁ Φ₂) = formalDegree Φ₁ + formalDegree Φ₂ :=
  rfl

/-- Leaf size of `formulaConst`. -/
@[simp] theorem leafSize_formulaConst (c : F) :
    (formulaConst (n := n) c).leafSize = 0 := by
  simp [formulaConst]

/-- Leaf size of `formulaAdd`. -/
@[simp] theorem leafSize_formulaAdd (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (formulaAdd Φ₁ Φ₂).leafSize = Φ₁.leafSize + Φ₂.leafSize := by
  simp [formulaAdd, Fin.sum_univ_two]

/-- Leaf size of `formulaMul`. -/
@[simp] theorem leafSize_formulaMul (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (formulaMul Φ₁ Φ₂).leafSize = Φ₁.leafSize + Φ₂.leafSize := by
  simp [formulaMul, Fin.sum_univ_two]

/-- The formal degree of an arithmetic formula is at most its non-constant leaf size. -/
theorem formalDegree_le_leafSize (Φ : Formula (arithSignature F) n) :
    formalDegree Φ ≤ Φ.leafSize := by
  induction Φ with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | add =>
      simp only [formalDegree_add, Formula.leafSize_gate, Fin.sum_univ_two]
      exact max_le ((ih 0).trans (Nat.le_add_right _ _)) ((ih 1).trans (Nat.le_add_left _ _))
    | mul =>
      simp only [formalDegree_mul, Formula.leafSize_gate, Fin.sum_univ_two]
      exact Nat.add_le_add (ih 0) (ih 1)
    | const c => simp

/-- The total degree of the polynomial computed by an arithmetic formula is bounded above by its
formal degree. -/
theorem totalDegree_formulaPoly_le_formalDegree [CommSemiring F]
    (Φ : Formula (arithSignature F) n) :
    (formulaPoly Φ).totalDegree ≤ formalDegree Φ := by
  induction Φ with
  | input i =>
    simpa [formulaPoly_input, formalDegree_input] using (isHomogeneous_X F i).totalDegree_le
  | gate op args ih =>
    cases op with
    | add =>
      rw [formulaPoly_add, formalDegree_add]
      exact (totalDegree_add _ _).trans (max_le_max (ih 0) (ih 1))
    | mul =>
      rw [formulaPoly_mul, formalDegree_mul]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (ih 0) (ih 1))
    | const c => simp [formulaPoly_const, formalDegree_const]

/-- Map the constants of an arithmetic formula along a function `φ : F → K`. -/
def mapFormula {K : Type*} (φ : F → K) :
    Formula (arithSignature F) n → Formula (arithSignature K) n
  | .input i => .input i
  | .gate .add args => .gate .add fun j ↦ mapFormula φ (args j)
  | .gate .mul args => .gate .mul fun j ↦ mapFormula φ (args j)
  | .gate (.const c) _ => .gate (.const (φ c)) Fin.elim0

/-- Mapping constants preserves non-constant leaf size. -/
@[simp] theorem leafSize_mapFormula {K : Type*} (φ : F → K)
    (Φ : Formula (arithSignature F) n) :
    (mapFormula φ Φ).leafSize = Φ.leafSize := by
  induction Φ with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | add => simp [mapFormula, Fin.sum_univ_two, ih 0, ih 1]
    | mul => simp [mapFormula, Fin.sum_univ_two, ih 0, ih 1]
    | const c => simp [mapFormula]

/-- Mapping constants preserves formal degree. -/
@[simp] theorem formalDegree_mapFormula {K : Type*} (φ : F → K)
    (Φ : Formula (arithSignature F) n) :
    formalDegree (mapFormula φ Φ) = formalDegree Φ := by
  induction Φ with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | add => simp [mapFormula, ih 0, ih 1]
    | mul => simp [mapFormula, ih 0, ih 1]
    | const c => simp [mapFormula]

/-- Mapping constants commutes with polynomial evaluation along a ring homomorphism. -/
theorem formulaPoly_mapFormula {K : Type*} [CommSemiring F] [CommSemiring K] (φ : F →+* K)
    (Φ : Formula (arithSignature F) n) :
    formulaPoly (mapFormula φ Φ) = MvPolynomial.map φ (formulaPoly Φ) := by
  induction Φ with
  | input i => simp [mapFormula]
  | gate op args ih =>
    cases op with
    | add => simp [mapFormula, ih 0, ih 1]
    | mul => simp [mapFormula, ih 0, ih 1]
    | const c => simp [mapFormula]

private def formulaVars : Formula (arithSignature F) n → Finset (Fin n)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun j ↦ formulaVars (args j)

/-- Every variable appearing in `formulaPoly Φ` occurs as an input leaf of `Φ`, so the number of
variables with nonzero partial derivative is at most `Φ.leafSize`. -/
theorem card_filter_pderiv_ne_zero_le_leafSize [CommSemiring F]
    (Φ : Formula (arithSignature F) n)
    [DecidablePred fun i : Fin n ↦ pderiv i (formulaPoly Φ) ≠ 0] :
    (Finset.univ.filter fun i : Fin n ↦ pderiv i (formulaPoly Φ) ≠ 0).card ≤ Φ.leafSize := by
  have hcard_vars : ∀ Ψ : Formula (arithSignature F) n, (formulaVars Ψ).card ≤ Ψ.leafSize := by
    intro Ψ
    induction Ψ with
    | input i => simp [formulaVars]
    | gate op args ih =>
      simp only [formulaVars, Formula.leafSize_gate]
      exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ ↦ ih j)
  have hpderiv_zero : ∀ (Ψ : Formula (arithSignature F) n) (i : Fin n),
      i ∉ formulaVars Ψ → pderiv i (formulaPoly Ψ) = 0 := by
    intro Ψ
    induction Ψ with
    | input j =>
      intro i hi
      simp only [formulaVars, Finset.mem_singleton] at hi
      simp [pderiv_X, Ne.symm hi]
    | gate op args ih =>
      intro i hi
      cases op with
      | add =>
        have h0 : i ∉ formulaVars (args 0) := fun h ↦
          hi (Finset.mem_biUnion.mpr ⟨(0 : Fin 2), Finset.mem_univ _, h⟩)
        have h1 : i ∉ formulaVars (args 1) := fun h ↦
          hi (Finset.mem_biUnion.mpr ⟨(1 : Fin 2), Finset.mem_univ _, h⟩)
        simp [formulaPoly_add, ih 0 i h0, ih 1 i h1]
      | mul =>
        have h0 : i ∉ formulaVars (args 0) := fun h ↦
          hi (Finset.mem_biUnion.mpr ⟨(0 : Fin 2), Finset.mem_univ _, h⟩)
        have h1 : i ∉ formulaVars (args 1) := fun h ↦
          hi (Finset.mem_biUnion.mpr ⟨(1 : Fin 2), Finset.mem_univ _, h⟩)
        simp [formulaPoly_mul, ih 0 i h0, ih 1 i h1]
      | const c => simp [formulaPoly_const]
  refine (Finset.card_le_card ?_).trans (hcard_vars Φ)
  intro i hi
  by_contra hni
  exact (Finset.mem_filter.mp hi).2 (hpderiv_zero Φ i hni)

/-- Subformula peeling: for every arithmetic formula `Φ` and every `t` with
`1 ≤ t ≤ formalDegree Φ`, there exist a subformula `Ψ` with `t ≤ formalDegree Ψ ≤ 2t - 1` and
`Ψ.leafSize ≤ Φ.leafSize`, and polynomials `h, f` such that `formulaPoly Φ = h * formulaPoly Ψ + f`
and for every `γ : F`, `h * C γ + f` is computed by a formula of leaf size at most
`Φ.leafSize - Ψ.leafSize`. -/
theorem formula_vertex_pick [CommRing F]
    (Φ : Formula (arithSignature F) n) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ formalDegree Φ) :
    ∃ (Ψ : Formula (arithSignature F) n) (h f : MvPolynomial (Fin n) F),
      t ≤ formalDegree Ψ ∧ formalDegree Ψ ≤ 2 * t - 1 ∧
      Ψ.leafSize ≤ Φ.leafSize ∧
      formulaPoly Φ = h * formulaPoly Ψ + f ∧
      ∀ γ : F, ∃ Φγ : Formula (arithSignature F) n,
        formulaPoly Φγ = h * C γ + f ∧ Φγ.leafSize ≤ Φ.leafSize - Ψ.leafSize := by
  induction Φ with
  | input i =>
    refine ⟨.input i, 1, 0, htd, by simp; omega, le_rfl, by simp, fun γ ↦ ?_⟩
    exact ⟨formulaConst γ, by simp, by simp⟩
  | gate op args ih =>
    by_cases hle : formalDegree (.gate op args) ≤ 2 * t - 1
    · refine ⟨.gate op args, 1, 0, htd, hle, le_rfl, by simp, fun γ ↦ ?_⟩
      exact ⟨formulaConst γ, by simp, by simp⟩
    · have hgt : 2 * t - 1 < formalDegree (.gate op args) := not_le.mp hle
      cases op with
      | const c =>
        simp only [formalDegree_const] at htd
        omega
      | add =>
        simp only [formalDegree_add] at hgt htd
        have hleaf : (Formula.gate (σ := arithSignature F) ArithOp.add args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
          simp [Fin.sum_univ_two]
        rcases le_total (formalDegree (args 0)) (formalDegree (args 1)) with hcmp | hcmp
        · have ht1' : t ≤ formalDegree (args 1) := by
            rwa [max_eq_right hcmp] at htd
          obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 1 ht1'
          refine ⟨Ψ, h, formulaPoly (args 0) + f, hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_left _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_add, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaAdd (args 0) Φγ, ?_, ?_⟩
            · rw [formulaPoly_formulaAdd, hΦγ_poly]; ring
            · rw [leafSize_formulaAdd, hleaf]; omega
        · have ht0' : t ≤ formalDegree (args 0) := by
            rwa [max_eq_left hcmp] at htd
          obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 0 ht0'
          refine ⟨Ψ, h, f + formulaPoly (args 1), hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_right _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_add, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaAdd Φγ (args 1), ?_, ?_⟩
            · rw [formulaPoly_formulaAdd, hΦγ_poly]; ring
            · rw [leafSize_formulaAdd, hleaf]; omega
      | mul =>
        simp only [formalDegree_mul] at hgt htd
        have hleaf : (Formula.gate (σ := arithSignature F) ArithOp.mul args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
          simp [Fin.sum_univ_two]
        by_cases h0 : t ≤ formalDegree (args 0)
        · obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 0 h0
          refine ⟨Ψ, h * formulaPoly (args 1), f * formulaPoly (args 1), hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_right _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_mul, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaMul Φγ (args 1), ?_, ?_⟩
            · rw [formulaPoly_formulaMul, hΦγ_poly]; ring
            · rw [leafSize_formulaMul, hleaf]; omega
        · have h1 : t ≤ formalDegree (args 1) := by omega
          obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 1 h1
          refine ⟨Ψ, formulaPoly (args 0) * h, formulaPoly (args 0) * f, hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_left _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_mul, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaMul (args 0) Φγ, ?_, ?_⟩
            · rw [formulaPoly_formulaMul, hΦγ_poly]; ring
            · rw [leafSize_formulaMul, hleaf]; omega

/-- Formal-degree reduction: for every arithmetic formula `Φ` and every `d' ≥ 3`, there exist a
formula `Φ'` of formal degree strictly less than `d'`, an integer `k`, and constant-free
polynomials `f₁,…,fₖ, g₁,…,gₖ` such that `formulaPoly Φ = formulaPoly Φ' + ∑ i, fᵢ * gᵢ` and
`k * d' ≤ 3 * Φ.leafSize`. -/
theorem formal_degree_reduce [CommRing F]
    (Φ : Formula (arithSignature F) n) {d' : ℕ} (hd' : 3 ≤ d') :
    ∃ (k : ℕ) (Φ' : Formula (arithSignature F) n) (fᵢ gᵢ : Fin k → MvPolynomial (Fin n) F),
      formulaPoly Φ = formulaPoly Φ' + ∑ i : Fin k, fᵢ i * gᵢ i ∧
      formalDegree Φ' < d' ∧
      (∀ i, constantCoeff (fᵢ i) = 0 ∧ constantCoeff (gᵢ i) = 0) ∧
      k * d' ≤ 3 * Φ.leafSize := by
  suffices ∀ (s : ℕ) (Φ : Formula (arithSignature F) n), Φ.leafSize ≤ s →
      ∃ (k : ℕ) (Φ' : Formula (arithSignature F) n) (fᵢ gᵢ : Fin k → MvPolynomial (Fin n) F),
        formulaPoly Φ = formulaPoly Φ' + ∑ i : Fin k, fᵢ i * gᵢ i ∧
        formalDegree Φ' < d' ∧
        (∀ i, constantCoeff (fᵢ i) = 0 ∧ constantCoeff (gᵢ i) = 0) ∧
        k * d' ≤ 3 * Φ.leafSize by
    exact this Φ.leafSize Φ le_rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro Φ hΦs
    by_cases hlt : formalDegree Φ < d'
    · exact ⟨0, Φ, Fin.elim0, Fin.elim0, by simp, hlt, fun i ↦ i.elim0, by simp⟩
    · have hge : d' ≤ formalDegree Φ := not_lt.mp hlt
      let t := (d' + 2) / 3
      have ht1 : 1 ≤ t := by omega
      have h3t : d' ≤ 3 * t := by omega
      have h2t : 2 * t - 1 < d' := by omega
      have htd : t ≤ formalDegree Φ := by omega
      obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := formula_vertex_pick Φ ht1 htd
      have hΨ_leaf_ge : t ≤ Ψ.leafSize := hΨ1.trans (formalDegree_le_leafSize Ψ)
      have hΨ_pos : 0 < Ψ.leafSize := by omega
      let α : F := constantCoeff h
      let β : F := constantCoeff (formulaPoly Ψ)
      let h' : MvPolynomial (Fin n) F := h - C α
      let g' : MvPolynomial (Fin n) F := formulaPoly Ψ - C β
      have hh'0 : constantCoeff h' = 0 := by simp [h', α]
      have hg'0 : constantCoeff g' = 0 := by simp [g', β]
      obtain ⟨Φβ, hΦβ_poly, hΦβ_sz⟩ := hsub β
      have hΦβ_lt : Φβ.leafSize < s := by omega
      obtain ⟨k, Φ', fᵢ, gᵢ, hΦ'_poly, hΦ'_deg, hcf, hk⟩ := ih Φβ.leafSize hΦβ_lt Φβ le_rfl
      let Φα : Formula (arithSignature F) n :=
        formulaMul (formulaConst α) (formulaAdd Ψ (formulaConst (-β)))
      let Φ'' : Formula (arithSignature F) n := formulaAdd Φα Φ'
      refine ⟨k + 1, Φ'', Fin.snoc fᵢ h', Fin.snoc gᵢ g', ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, formulaPoly_formulaAdd,
          formulaPoly_formulaMul, formulaPoly_formulaConst, Φ'', Φα]
        have hsum : formulaPoly Φ' + ∑ i : Fin k, fᵢ i * gᵢ i = h * C β + f :=
          hΦ'_poly.symm.trans hΦβ_poly
        rw [hpoly]
        simp only [h', g', map_neg]
        linear_combination -hsum
      · simp only [Φ'', Φα, formalDegree_formulaAdd, formalDegree_formulaMul,
          formalDegree_formulaConst, zero_add, Nat.max_zero]
        exact max_lt (lt_of_le_of_lt hΨ2 h2t) hΦ'_deg
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [hh'0, hg'0]
        · intro j
          simpa using hcf j
      · have h3Ψ : d' ≤ 3 * Ψ.leafSize := h3t.trans (Nat.mul_le_mul_left 3 hΨ_leaf_ge)
        calc (k + 1) * d' = k * d' + d' := by ring
          _ ≤ 3 * Φβ.leafSize + 3 * Ψ.leafSize := Nat.add_le_add hk h3Ψ
          _ ≤ 3 * (Φ.leafSize - Ψ.leafSize) + 3 * Ψ.leafSize :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 3 hΦβ_sz) _
          _ = 3 * Φ.leafSize := by omega

end CslibFrontier.Computability.Circuit.Arithmetic
