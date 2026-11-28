module

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Formula
public import Cslib.Foundations.Data.Nat.PolynomialBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Formula Complexity Classes `VF` and `VNC1` and Depth Reduction

This module defines the algebraic formula complexity classes `VF` (p-families computed by
polynomial-size arithmetic formulas) and `VNC1` (p-families computed by polynomial-size,
logarithmic-depth arithmetic formulas) over any commutative semiring, establishes the inclusions
`VNC1 K ⊆ VF K ⊆ VP K ⊆ VNP K`, and proves Brent's formula depth reduction theorem yielding the
class equality `VF K = VNC1 K`.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.formulaPoly`: the formal multivariate polynomial computed by
  an arithmetic formula.
* `CslibFrontier.Circuits.Arithmetic.VF`: the class of p-families computable by polynomial-size
  arithmetic formulas.
* `CslibFrontier.Circuits.Arithmetic.VNC1`: the class of p-families computable by polynomial-size,
  logarithmic-depth arithmetic formulas.
* `CslibFrontier.Circuits.Arithmetic.arithWeight`: binary-tree leaf weight of an arithmetic
  formula.

## Main results

* `CslibFrontier.Circuits.Arithmetic.formulaPoly_toCircuit`: compiling an arithmetic formula to a
  circuit preserves its formal polynomial.
* `CslibFrontier.Circuits.Arithmetic.VNC1_subset_VF`, `VF_subset_VP`, `VF_subset_VNP`: standard
  complexity class inclusions.
* `CslibFrontier.Circuits.Arithmetic.exists_balanced_formula`: every arithmetic formula of weight
  `W` is equivalent to one of depth at most `8 * log₂(W + 1) + 9` and weight at most
  `45 * (W + 1) ^ 7`.
* `CslibFrontier.Circuits.Arithmetic.VF_eq_VNC1`: `VF K = VNC1 K` over any commutative semiring
  `K`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

/-- The formal polynomial in `MvPolynomial (Fin n) K` computed by an arithmetic formula. -/
noncomputable def formulaPoly {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) : MvPolynomial (Fin n) K :=
  F.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X

/-- Compiling an arithmetic formula into a circuit preserves the computed formal polynomial. -/
theorem formulaPoly_toCircuit {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    F.toCircuit.polynomial 0 = formulaPoly F := by
  rw [Circuit.polynomial, Formula.eval_toCircuit, formulaPoly]

/-- The class `VF` of p-families computed by polynomial-size arithmetic formulas. -/
def VF (K : Type*) [CommSemiring K] : Set (PolynomialFamily K) :=
  { f | f.IsPFamily ∧ ∃ F : ∀ n, Formula (arithSignature K) (f.vars n),
    PolynomiallyBounded (fun n => (F n).size) ∧ ∀ n, formulaPoly (F n) = f.poly n }

/-- The class `VNC1` of p-families computed by polynomial-size, logarithmic-depth arithmetic
formulas. -/
def VNC1 (K : Type*) [CommSemiring K] : Set (PolynomialFamily K) :=
  { f | f.IsPFamily ∧ ∃ F : ∀ n, Formula (arithSignature K) (f.vars n),
    PolynomiallyBounded (fun n => (F n).size) ∧
    (∃ C : ℕ, ∀ n, (F n).depth ≤ C * (Nat.log 2 (n + 2) + 1)) ∧
    ∀ n, formulaPoly (F n) = f.poly n }

/-- Every family in `VNC1` belongs to `VF`. -/
theorem VNC1_subset_VF (K : Type*) [CommSemiring K] : VNC1 K ⊆ VF K := by
  rintro f ⟨hf, F, hsz, _, hpoly⟩
  exact ⟨hf, F, hsz, hpoly⟩

/-- Every family in `VF` belongs to `VP`. -/
theorem VF_subset_VP (K : Type*) [CommSemiring K] : VF K ⊆ VP K := by
  rintro f ⟨hf, F, hsz, hpoly⟩
  refine ⟨hf, fun n => (F n).toCircuit, ?_, fun n => (formulaPoly_toCircuit (F n)).trans (hpoly n)⟩
  simpa only [Formula.size_toCircuit] using hsz

/-- Every family in `VF` belongs to `VNP`. -/
theorem VF_subset_VNP (K : Type*) [CommSemiring K] : VF K ⊆ VNP K :=
  (VF_subset_VP K).trans VP_subset_VNP

/-- Binary-tree weight of an arithmetic formula, counting input leaves and constant leaves as `1`
and binary gates as the sum of their two children's weights. -/
def arithWeight {K : Type*} {n : ℕ} : Formula (arithSignature K) n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 1
  | .gate .add args => arithWeight (args 0) + arithWeight (args 1)
  | .gate .mul args => arithWeight (args 0) + arithWeight (args 1)

/-- Every arithmetic formula has positive leaf weight. -/
theorem one_le_arithWeight {K : Type*} {n : ℕ} (F : Formula (arithSignature K) n) :
    1 ≤ arithWeight F := by
  induction F with
  | input _ => simp [arithWeight]
  | gate op args ih =>
    cases op with
    | const c => simp [arithWeight]
    | add => have := ih 0; simp [arithWeight]; omega
    | mul => have := ih 0; simp [arithWeight]; omega

/-- Leaf weight is bounded above by formula size plus one. -/
theorem arithWeight_le_size_add_one {K : Type*} {n : ℕ} (F : Formula (arithSignature K) n) :
    arithWeight F ≤ F.size + 1 := by
  induction F with
  | input _ => simp [arithWeight]
  | gate op args ih =>
    cases op with
    | const c => simp [arithWeight]
    | add =>
      have h0 := ih 0; have h1 := ih 1
      simp only [arithWeight, Formula.size_gate, Fin.sum_univ_two]
      omega
    | mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [arithWeight, Formula.size_gate, Fin.sum_univ_two]
      omega

private theorem size_add_one_le_two_mul_arithWeight {K : Type*} {n : ℕ}
    (F : Formula (arithSignature K) n) :
    F.size + 1 ≤ 2 * arithWeight F := by
  induction F with
  | input _ => simp [arithWeight]
  | gate op args ih =>
    cases op with
    | const c => simp [arithWeight]
    | add =>
      have h0 := ih 0; have h1 := ih 1
      simp only [arithWeight, Formula.size_gate, Fin.sum_univ_two]
      omega
    | mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [arithWeight, Formula.size_gate, Fin.sum_univ_two]
      omega

/-- Formula size is at most twice the leaf weight. -/
theorem size_le_two_mul_arithWeight {K : Type*} {n : ℕ} (F : Formula (arithSignature K) n) :
    F.size ≤ 2 * arithWeight F := by
  have := size_add_one_le_two_mul_arithWeight F; omega

/-- Formula depth is at most its leaf weight. -/
theorem depth_le_arithWeight {K : Type*} {n : ℕ} (F : Formula (arithSignature K) n) :
    F.depth ≤ arithWeight F := by
  induction F with
  | input _ => simp [arithWeight]
  | gate op args ih =>
    cases op with
    | const c => simp [arithWeight]
    | add =>
      have h0 := ih 0; have h1 := ih 1
      have hw0 := one_le_arithWeight (args 0); have hw1 := one_le_arithWeight (args 1)
      have hsup : (Finset.univ.sup fun j : Fin 2 => (args j).depth) =
          max (args 0).depth (args 1).depth := by simp [Fin.univ_succ]
      simp only [arithWeight, Formula.depth_gate, hsup]
      omega
    | mul =>
      have h0 := ih 0; have h1 := ih 1
      have hw0 := one_le_arithWeight (args 0); have hw1 := one_le_arithWeight (args 1)
      have hsup : (Finset.univ.sup fun j : Fin 2 => (args j).depth) =
          max (args 0).depth (args 1).depth := by simp [Fin.univ_succ]
      simp only [arithWeight, Formula.depth_gate, hsup]
      omega

private def fAdd {K : Type*} {n : ℕ} (F G : Formula (arithSignature K) n) :
    Formula (arithSignature K) n :=
  Formula.gate .add ![F, G]

private def fMul {K : Type*} {n : ℕ} (F G : Formula (arithSignature K) n) :
    Formula (arithSignature K) n :=
  Formula.gate .mul ![F, G]

private def fConst {K : Type*} {n : ℕ} (c : K) : Formula (arithSignature K) n :=
  Formula.gate (.const c) Fin.elim0

private theorem formulaPoly_fAdd {K : Type*} [CommSemiring K] {n : ℕ}
    (F G : Formula (arithSignature K) n) :
    formulaPoly (fAdd F G) = formulaPoly F + formulaPoly G := by
  simp [formulaPoly, fAdd, arithInterpretationWith]

private theorem formulaPoly_fMul {K : Type*} [CommSemiring K] {n : ℕ}
    (F G : Formula (arithSignature K) n) :
    formulaPoly (fMul F G) = formulaPoly F * formulaPoly G := by
  simp [formulaPoly, fMul, arithInterpretationWith]

private theorem formulaPoly_fConst {K : Type*} [CommSemiring K] {n : ℕ} (c : K) :
    formulaPoly (fConst c : Formula (arithSignature K) n) = MvPolynomial.C c := by
  simp [formulaPoly, fConst, arithInterpretationWith]

private theorem arithWeight_fAdd {K : Type*} {n : ℕ} (F G : Formula (arithSignature K) n) :
    arithWeight (fAdd F G) = arithWeight F + arithWeight G := rfl

private theorem arithWeight_fMul {K : Type*} {n : ℕ} (F G : Formula (arithSignature K) n) :
    arithWeight (fMul F G) = arithWeight F + arithWeight G := rfl

private theorem depth_fAdd {K : Type*} {n : ℕ} (F G : Formula (arithSignature K) n) :
    (fAdd F G).depth = max F.depth G.depth + 1 := by
  simp [fAdd, Fin.univ_succ]

private theorem depth_fMul {K : Type*} {n : ℕ} (F G : Formula (arithSignature K) n) :
    (fMul F G).depth = max F.depth G.depth + 1 := by
  simp [fMul, Fin.univ_succ]

private theorem exists_brent_split {K : Type*} [CommSemiring K] {n : ℕ} :
    ∀ (F : Formula (arithSignature K) n) (t : ℕ), 1 ≤ t → t < arithWeight F →
      ∃ U A B : Formula (arithSignature K) n,
        formulaPoly F = formulaPoly A * formulaPoly U + formulaPoly B ∧
        t < 2 * arithWeight U ∧
        arithWeight U ≤ t ∧
        arithWeight A + arithWeight U ≤ arithWeight F + 1 ∧
        arithWeight B + arithWeight U ≤ arithWeight F + 1 := by
  intro F
  induction F with
  | input i =>
    intro t ht hlt; simp [arithWeight] at hlt; omega
  | gate op args ih =>
    intro t ht hlt
    cases op with
    | const c => simp [arithWeight] at hlt; omega
    | add =>
      have hW : arithWeight (Formula.gate ArithOp.add args) =
          arithWeight (args 0) + arithWeight (args 1) := rfl
      rw [hW] at hlt ⊢
      have hP : formulaPoly (Formula.gate ArithOp.add args) =
          formulaPoly (args 0) + formulaPoly (args 1) := by
        simp [formulaPoly, arithInterpretationWith]
      by_cases hL : t < arithWeight (args 0)
      · obtain ⟨U, A, B, hpol, h2U, hUt, hA, hB⟩ := ih 0 t ht hL
        refine ⟨U, A, fAdd B (args 1), ?_, h2U, hUt, ?_, ?_⟩
        · rw [hP, hpol, formulaPoly_fAdd]; ring
        · have := one_le_arithWeight (args 1); omega
        · rw [arithWeight_fAdd]; omega
      · by_cases hR : t < arithWeight (args 1)
        · obtain ⟨U, A, B, hpol, h2U, hUt, hA, hB⟩ := ih 1 t ht hR
          refine ⟨U, A, fAdd (args 0) B, ?_, h2U, hUt, ?_, ?_⟩
          · rw [hP, hpol, formulaPoly_fAdd]; ring
          · have := one_le_arithWeight (args 0); omega
          · rw [arithWeight_fAdd]; omega
        · rcases le_total (arithWeight (args 1)) (arithWeight (args 0)) with hRL | hLR
          · refine ⟨args 0, fConst 1, args 1, ?_, by omega, by omega, ?_, ?_⟩
            · rw [hP, formulaPoly_fConst, map_one, one_mul]
            · have := one_le_arithWeight (args 1); simp only [arithWeight, fConst]; omega
            · omega
          · refine ⟨args 1, fConst 1, args 0, ?_, by omega, by omega, ?_, ?_⟩
            · rw [hP, formulaPoly_fConst, map_one, one_mul, add_comm]
            · have := one_le_arithWeight (args 0); simp only [arithWeight, fConst]; omega
            · omega
    | mul =>
      have hW : arithWeight (Formula.gate ArithOp.mul args) =
          arithWeight (args 0) + arithWeight (args 1) := rfl
      rw [hW] at hlt ⊢
      have hP : formulaPoly (Formula.gate ArithOp.mul args) =
          formulaPoly (args 0) * formulaPoly (args 1) := by
        simp [formulaPoly, arithInterpretationWith]
      by_cases hL : t < arithWeight (args 0)
      · obtain ⟨U, A, B, hpol, h2U, hUt, hA, hB⟩ := ih 0 t ht hL
        refine ⟨U, fMul A (args 1), fMul B (args 1), ?_, h2U, hUt, ?_, ?_⟩
        · rw [hP, hpol, formulaPoly_fMul, formulaPoly_fMul]; ring
        · rw [arithWeight_fMul]; omega
        · rw [arithWeight_fMul]; omega
      · by_cases hR : t < arithWeight (args 1)
        · obtain ⟨U, A, B, hpol, h2U, hUt, hA, hB⟩ := ih 1 t ht hR
          refine ⟨U, fMul (args 0) A, fMul (args 0) B, ?_, h2U, hUt, ?_, ?_⟩
          · rw [hP, hpol, formulaPoly_fMul, formulaPoly_fMul]; ring
          · rw [arithWeight_fMul]; omega
          · rw [arithWeight_fMul]; omega
        · rcases le_total (arithWeight (args 1)) (arithWeight (args 0)) with hRL | hLR
          · refine ⟨args 0, args 1, fConst 0, ?_, by omega, by omega, ?_, ?_⟩
            · rw [hP, formulaPoly_fConst, map_zero, add_zero, mul_comm]
            · omega
            · have := one_le_arithWeight (args 1); simp only [arithWeight, fConst]; omega
          · refine ⟨args 1, args 0, fConst 0, ?_, by omega, by omega, ?_, ?_⟩
            · rw [hP, formulaPoly_fConst, map_zero, add_zero]
            · omega
            · have := one_le_arithWeight (args 0); simp only [arithWeight, fConst]; omega

private theorem brent_balance_aux {K : Type*} [CommSemiring K] {n : ℕ} :
    ∀ (k : ℕ) (F : Formula (arithSignature K) n),
      3 ^ k * arithWeight F ≤ 5 * 4 ^ k →
      ∃ G : Formula (arithSignature K) n,
        formulaPoly G = formulaPoly F ∧ G.depth ≤ 2 * k + 5 ∧ arithWeight G ≤ 5 * 3 ^ k := by
  intro k
  induction k with
  | zero =>
    intro F hF
    simp only [pow_zero, one_mul, mul_one] at hF
    exact ⟨F, rfl, (depth_le_arithWeight F).trans hF, by simpa using hF⟩
  | succ k ih =>
    intro F hF
    by_cases h5 : arithWeight F ≤ 5
    · refine ⟨F, rfl, (depth_le_arithWeight F).trans (by omega), ?_⟩
      have h1 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      calc arithWeight F ≤ 5 := h5
        _ = 5 * 1 := (mul_one 5).symm
        _ ≤ 5 * 3 ^ (k + 1) := Nat.mul_le_mul_left 5 h1
    · have hW6 : 6 ≤ arithWeight F := by omega
      let t := 2 * arithWeight F / 3
      have ht1 : 1 ≤ t := by omega
      have htlt : t < arithWeight F := by omega
      obtain ⟨U, A, B, hpol, h2U, hUt, hA, hB⟩ := exists_brent_split F t ht1 htlt
      have h34_U : 4 * arithWeight U ≤ 3 * arithWeight F := by omega
      have h34_A : 4 * arithWeight A ≤ 3 * arithWeight F := by omega
      have h34_B : 4 * arithWeight B ≤ 3 * arithWeight F := by omega
      have hstep : ∀ X : Formula (arithSignature K) n,
          4 * arithWeight X ≤ 3 * arithWeight F → 3 ^ k * arithWeight X ≤ 5 * 4 ^ k := by
        intro X hX
        have hmul : 4 * (3 ^ k * arithWeight X) ≤ 4 * (5 * 4 ^ k) := by
          calc 4 * (3 ^ k * arithWeight X) = 3 ^ k * (4 * arithWeight X) := by ring
            _ ≤ 3 ^ k * (3 * arithWeight F) := Nat.mul_le_mul_left _ hX
            _ = 3 ^ (k + 1) * arithWeight F := by rw [pow_succ]; ring
            _ ≤ 5 * 4 ^ (k + 1) := hF
            _ = 4 * (5 * 4 ^ k) := by rw [pow_succ]; ring
        omega
      obtain ⟨U', hUpol, hUdep, hUw⟩ := ih U (hstep U h34_U)
      obtain ⟨A', hApol, hAdep, hAw⟩ := ih A (hstep A h34_A)
      obtain ⟨B', hBpol, hBdep, hBw⟩ := ih B (hstep B h34_B)
      refine ⟨fAdd (fMul A' U') B', ?_, ?_, ?_⟩
      · rw [formulaPoly_fAdd, formulaPoly_fMul, hApol, hUpol, hBpol, hpol]
      · rw [depth_fAdd, depth_fMul]; omega
      · rw [arithWeight_fAdd, arithWeight_fMul, pow_succ]; omega

/-- Brent's formula depth reduction: every arithmetic formula `F` of leaf weight `W` is equivalent
to a formula `G` of depth at most `8 * log₂(W + 1) + 9` and leaf weight at most
`45 * (W + 1) ^ 7`. -/
theorem exists_balanced_formula {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    ∃ G : Formula (arithSignature K) n,
      formulaPoly G = formulaPoly F ∧
      G.depth ≤ 8 * Nat.log 2 (arithWeight F + 1) + 9 ∧
      arithWeight G ≤ 45 * (arithWeight F + 1) ^ 7 := by
  let m := Nat.log 2 (arithWeight F + 1)
  let k := 4 * m + 2
  have hpow : 3 ^ k * arithWeight F ≤ 5 * 4 ^ k := by
    have h2 : arithWeight F + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have h43 : 2 * 3 ^ 4 ≤ 4 ^ 4 := by decide
    have hind : ∀ j : ℕ, 2 ^ j * 3 ^ (4 * j) ≤ 4 ^ (4 * j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        calc 2 ^ (j + 1) * 3 ^ (4 * (j + 1))
            = (2 ^ j * 3 ^ (4 * j)) * (2 * 3 ^ 4) := by rw [pow_succ, mul_add, pow_add]; ring
          _ ≤ 4 ^ (4 * j) * 4 ^ 4 := Nat.mul_le_mul ihj h43
          _ = 4 ^ (4 * (j + 1)) := by rw [mul_add, pow_add]
    have hstep1 : 3 ^ (4 * m + 2) * arithWeight F ≤ 2 ^ (m + 1) * 3 ^ (4 * m + 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have h43_2 : 2 * 3 ^ 2 ≤ 5 * 4 ^ 2 := by decide
    calc 3 ^ k * arithWeight F ≤ 2 ^ (m + 1) * 3 ^ (4 * m + 2) := hstep1
      _ = (2 ^ m * 3 ^ (4 * m)) * (2 * 3 ^ 2) := by rw [pow_succ, pow_add]; ring
      _ ≤ 4 ^ (4 * m) * (5 * 4 ^ 2) := Nat.mul_le_mul (hind m) h43_2
      _ = 5 * 4 ^ k := by rw [show k = 4 * m + 2 from rfl, pow_add]; ring
  obtain ⟨G, hpol, hdep, hw⟩ := brent_balance_aux k F hpow
  refine ⟨G, hpol, ?_, ?_⟩
  · omega
  · have h2le : 2 ^ m ≤ arithWeight F + 1 := Nat.pow_log_le_self 2 (by omega)
    have h37 : 3 ^ (4 * m) ≤ (2 ^ m) ^ 7 := by
      calc 3 ^ (4 * m) = (3 ^ 4) ^ m := by rw [pow_mul]
        _ ≤ (2 ^ 7) ^ m := Nat.pow_le_pow_left (by decide : 3 ^ 4 ≤ 2 ^ 7) m
        _ = (2 ^ m) ^ 7 := by rw [← pow_mul, mul_comm, pow_mul]
    calc arithWeight G ≤ 5 * 3 ^ (4 * m + 2) := hw
      _ = 45 * 3 ^ (4 * m) := by rw [pow_add]; ring
      _ ≤ 45 * (2 ^ m) ^ 7 := Nat.mul_le_mul_left 45 h37
      _ ≤ 45 * (arithWeight F + 1) ^ 7 := Nat.mul_le_mul_left 45 (Nat.pow_le_pow_left h2le 7)

/-- Polynomial-size arithmetic formulas compute the exact same class of p-families as
polynomial-size, logarithmic-depth arithmetic formulas: `VF K = VNC1 K`. -/
theorem VF_eq_VNC1 (K : Type*) [CommSemiring K] : VF K = VNC1 K := by
  refine Set.Subset.antisymm ?_ (VNC1_subset_VF K)
  rintro f ⟨hf, F, hsz, hpoly⟩
  obtain ⟨c, d, hbound⟩ := polynomiallyBounded_iff_le.mp hsz
  choose G hGpoly hGdep hGw using fun n => exists_balanced_formula (F n)
  refine ⟨hf, G, ?_, ?_, fun n => (hGpoly n).trans (hpoly n)⟩
  · refine polynomiallyBounded_iff_le.mpr ⟨90 * (c + 3) ^ 7, 7 * d, fun n => ?_⟩
    have hwF : arithWeight (F n) + 1 ≤ (c + 3) * (n + 1) ^ d := by
      have h1 := arithWeight_le_size_add_one (F n)
      have h2 := hbound n
      have h3 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc (G n).size ≤ 2 * arithWeight (G n) := size_le_two_mul_arithWeight (G n)
      _ ≤ 2 * (45 * (arithWeight (F n) + 1) ^ 7) := Nat.mul_le_mul_left 2 (hGw n)
      _ = 90 * (arithWeight (F n) + 1) ^ 7 := by ring
      _ ≤ 90 * ((c + 3) * (n + 1) ^ d) ^ 7 :=
          Nat.mul_le_mul_left 90 (Nat.pow_le_pow_left hwF 7)
      _ = 90 * (c + 3) ^ 7 * (n + 1) ^ (7 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 7]; ring
  · let C := 8 * (Nat.log 2 (c + 3) + 1 + 2 * d) + 9
    refine ⟨C, fun n => ?_⟩
    have hwF : arithWeight (F n) + 1 ≤ (c + 3) * (n + 2) ^ d := by
      have h1 := arithWeight_le_size_add_one (F n)
      have h2 := hbound n
      have h3 : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      have h4 : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hpow2 : (c + 3) * (n + 2) ^ d <
        2 ^ (Nat.log 2 (c + 3) + 1 + d * (Nat.log 2 (n + 2) + 1)) := by
      have h1 : c + 3 < 2 ^ (Nat.log 2 (c + 3) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have h2 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have h3 : (n + 2) ^ d ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left h2.le d
      rw [← pow_mul, mul_comm (Nat.log 2 (n + 2) + 1) d] at h3
      rw [pow_add]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
        (Nat.mul_le_mul_left _ h3)
    have hlog_le : Nat.log 2 (arithWeight (F n) + 1) ≤
        Nat.log 2 (c + 3) + 1 + d * (Nat.log 2 (n + 2) + 1) := by
      have hlt : arithWeight (F n) + 1 <
          2 ^ (Nat.log 2 (c + 3) + 1 + d * (Nat.log 2 (n + 2) + 1)) :=
        lt_of_le_of_lt hwF hpow2
      exact le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
    have hdep := hGdep n
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) + 1 := by omega
    dsimp only [C]
    nlinarith

end CslibFrontier.Circuits.Arithmetic
