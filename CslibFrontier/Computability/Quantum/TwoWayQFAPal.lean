module

public import CslibFrontier.Computability.Quantum.TwoWayQFALoop
public import CslibFrontier.Computability.Quantum.TwoWayQFACoin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ambainis–Watrous 2QCFA for Palindromes (`M_PAL`)

This module constructs an explicit algebraic-amplitude two-way quantum finite automaton
recognizing the binary palindrome language `PAL = {w : List Bool | w = w.reverse}` with
negative one-sided bounded error `ε` in expected time `2^{O(n)}`,
proved entirely under standard Lean axioms.

## Main definitions

* `CslibFrontier.Computability.PAL`: the language of binary palindromes over `Bool`.

## Main results

* `CslibFrontier.Computability.exists_twoWayQFA_pal`: for every `0 < ε < 1 / 2`, there exists a
  2-qubit algebraic-amplitude 2QCFA recognizing `PAL` with negative one-sided error `ε` and
  expected running time `≤ C * 2^{10 * w.length}` on every input `w`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix

/-- The binary palindrome language `PAL = {w : List Bool | w = w.reverse}`. -/
@[expose] def PAL : Set (List Bool) := {w | w = w.reverse}

/-! ### Binary encoding and 2-qubit algebraic Kraus operators -/

/-- Injective base-2 encoding of binary words using digits `{1, 2}`:
reading left-to-right computes `x ↦ 2 * x + digit b`. -/
private def palEncFwd : List Bool → ℕ :=
  List.foldl (fun x b => 2 * x + if b then 2 else 1) 0

private theorem palEncFwd_append (u v : List Bool) :
    palEncFwd (u ++ v) =
      List.foldl (fun x b => 2 * x + if b then 2 else 1) (palEncFwd u) v := by
  simp [palEncFwd, List.foldl_append]

private theorem palEncFwd_injective_of_length_eq :
    ∀ {u v : List Bool}, u.length = v.length → palEncFwd u = palEncFwd v → u = v := by
  intro u v hlen heq
  -- Induct on `u.reverse` and `v.reverse` (since `palEncFwd (w ++ [b]) = 2 * palEncFwd w + digit
  -- b`)!
  suffices ∀ {u' v' : List Bool}, u'.length = v'.length →
      palEncFwd u'.reverse = palEncFwd v'.reverse → u' = v' by
    have := this (u' := u.reverse) (v' := v.reverse) (by simpa using hlen) (by simpa using heq)
    exact List.reverse_injective this
  intro u' v'
  induction u' generalizing v' with
  | nil =>
    intro hl _
    cases v' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a u' ih =>
    intro hl h
    cases v' with
    | nil => simp at hl
    | cons b v' =>
      simp only [List.reverse_cons, palEncFwd_append, List.foldl_cons, List.foldl_nil] at h
      have hlen' : u'.length = v'.length := by simp at hl; omega
      have hdigit : (if a then 2 else 1) = (if b then 2 else 1) ∧
          palEncFwd u'.reverse = palEncFwd v'.reverse := by
        cases a <;> cases b <;> simp at h ⊢ <;> omega
      have hab : a = b := by cases a <;> cases b <;> simp_all
      rw [hab, ih hlen' hdigit.2]

private theorem palEncFwd_eq_reverse_iff (w : List Bool) :
    palEncFwd w = palEncFwd w.reverse ↔ w = w.reverse :=
  ⟨fun h => palEncFwd_injective_of_length_eq (by simp) h, fun h => by rw [← h]⟩

private theorem isAlgebraic_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q

private theorem isAlgebraic_ofNat (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using isAlgebraic_rat (n : ℚ)

private theorem isAlgebraic_sqrt_nat (n : ℕ) : IsAlgebraic ℚ (Real.sqrt n : ℂ) := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (n : ℚ)
  have hp : p ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval ((n : ℚ) + 1)) h0
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero] at hev
    nlinarith
  refine ⟨p, hp, ?_⟩
  have hsq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  simp [p, hsq]

private theorem isAlgebraic_div_complex {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Basis index equivalence `QubitBasis 2 ≃ Fin 4`. -/
private def qb2Equiv : QubitBasis 2 ≃ Fin 4 where
  toFun b := ⟨(if b 0 then 2 else 0) + (if b 1 then 1 else 0), by
    cases b 0 <;> cases b 1 <;> decide⟩
  invFun i j := match i.val, j.val with
    | 0, _ => false
    | 1, 0 => false
    | 1, _ => true
    | 2, 0 => true
    | 2, _ => false
    | _, _ => true
  left_inv b := by
    funext j; fin_cases j <;> cases h0 : b 0 <;> cases h1 : b 1 <;> simp [h0, h1]
  right_inv i := by
    fin_cases i <;> decide

private def qb2 (i : Fin 4) : QubitBasis 2 := qb2Equiv.symm i

private theorem qb2_zero : qb2 0 = fun _ => false := by
  funext j; fin_cases j <;> rfl

/-- Construct a `QubitBasis 2 × QubitBasis 2` matrix from a `Fin 4 × Fin 4` matrix. -/
private def mat4 (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
  Matrix.of fun x y => M (qb2Equiv x) (qb2Equiv y)

private theorem mat4_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    mat4 A * mat4 B = mat4 (A * B) := by
  ext x y
  simp only [mat4, Matrix.mul_apply, Matrix.of_apply]
  exact (Fintype.sum_equiv qb2Equiv _ _ fun _ => rfl)

private theorem mat4_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (mat4 A)ᴴ = mat4 Aᴴ := by
  ext x y; rfl

private theorem mat4_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    mat4 A + mat4 B = mat4 (A + B) := by
  ext x y; rfl

private theorem mat4_one : mat4 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext x y
  simp only [mat4, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · simp [h, qb2Equiv.injective.ne h]

/-- Forward-scan matrix `(1/4) P_b` on `Fin 4` for digit `b ∈ {1, 2}`:
maps `(u, x, y, z) ↦ (1/4) * (u, 2*x + b*u, y, z)`. -/
private noncomputable def palFwdMat (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d : ℂ := if b then 2 else 1
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => (1 : ℂ) / 4
    | 1, 0 => d / 4
    | 1, 1 => (2 : ℂ) / 4
    | 2, 2 => (1 : ℂ) / 4
    | 3, 3 => (1 : ℂ) / 4
    | _, _ => 0

/-- Cholesky complement `(1/4) R_b` of `palFwdMat b` satisfying
`(palFwdMat b)ᴴ * palFwdMat b + (palFwdComp b)ᴴ * palFwdComp b = 1`. -/
private noncomputable def palFwdComp (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d : ℂ := if b then 2 else 1
  let r : ℕ := if b then 11 else 14
  let s : ℕ := if b then 116 else 164
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => (Real.sqrt r : ℂ) / 4
    | 0, 1 => (-2 * d) / (4 * (Real.sqrt r : ℂ))
    | 1, 1 => (Real.sqrt s : ℂ) / (4 * (Real.sqrt r : ℂ))
    | 2, 2 => (Real.sqrt 15 : ℂ) / 4
    | 3, 3 => (Real.sqrt 15 : ℂ) / 4
    | _, _ => 0

/-- Backward-scan matrix `(1/4) Q_b` on `Fin 4`:
maps `(u, x, y, z) ↦ (1/4) * (u, x, 2*y + b*u, z)`. -/
private noncomputable def palBwdMat (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d : ℂ := if b then 2 else 1
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => (1 : ℂ) / 4
    | 1, 1 => (1 : ℂ) / 4
    | 2, 0 => d / 4
    | 2, 2 => (2 : ℂ) / 4
    | 3, 3 => (1 : ℂ) / 4
    | _, _ => 0

/-- Cholesky complement `(1/4) R'_b` of `palBwdMat b`. -/
private noncomputable def palBwdComp (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d : ℂ := if b then 2 else 1
  let r : ℕ := if b then 11 else 14
  let s : ℕ := if b then 116 else 164
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => (Real.sqrt r : ℂ) / 4
    | 0, 2 => (-2 * d) / (4 * (Real.sqrt r : ℂ))
    | 1, 1 => (Real.sqrt 15 : ℂ) / 4
    | 2, 2 => (Real.sqrt s : ℂ) / (4 * (Real.sqrt r : ℂ))
    | 3, 3 => (Real.sqrt 15 : ℂ) / 4
    | _, _ => 0

private theorem palFwd_complete (b : Bool) :
    (palFwdMat b)ᴴ * palFwdMat b + (palFwdComp b)ᴴ * palFwdComp b = 1 := by
  have h11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]; norm_num
  have h14 : (Real.sqrt 14 : ℂ) ^ 2 = 14 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]; norm_num
  have h15 : (Real.sqrt 15 : ℂ) ^ 2 = 15 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]; norm_num
  have h116 : (Real.sqrt 116 : ℂ) ^ 2 = 116 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 116)]; norm_num
  have h164 : (Real.sqrt 164 : ℂ) ^ 2 = 164 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 164)]; norm_num
  have hne11 : (Real.sqrt 11 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at h11; norm_num at h11
  have hne14 : (Real.sqrt 14 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at h14; norm_num at h14
  have hstar : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      palFwdMat, palFwdComp, Matrix.of_apply, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      Fin.val_two, hv3, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, mul_zero,
      add_zero, zero_add, star_div₀, star_mul', star_neg, star_ofNat, hstar] <;>
    first
    | (norm_num; done)
    | (linear_combination (1 / 16 : ℂ) * h15)
    | (field_simp [hne11, hne14]
       ring_nf; norm_num [h11, h14, h15, h116, h164])

private theorem palBwd_complete (b : Bool) :
    (palBwdMat b)ᴴ * palBwdMat b + (palBwdComp b)ᴴ * palBwdComp b = 1 := by
  have h11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]; norm_num
  have h14 : (Real.sqrt 14 : ℂ) ^ 2 = 14 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]; norm_num
  have h15 : (Real.sqrt 15 : ℂ) ^ 2 = 15 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]; norm_num
  have h116 : (Real.sqrt 116 : ℂ) ^ 2 = 116 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 116)]; norm_num
  have h164 : (Real.sqrt 164 : ℂ) ^ 2 = 164 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 164)]; norm_num
  have hne11 : (Real.sqrt 11 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at h11; norm_num at h11
  have hne14 : (Real.sqrt 14 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at h14; norm_num at h14
  have hstar : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      palBwdMat, palBwdComp, Matrix.of_apply, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      Fin.val_two, hv3, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, mul_zero,
      add_zero, zero_add, star_div₀, star_mul', star_neg, star_ofNat, hstar] <;>
    first
    | (norm_num; done)
    | (linear_combination (1 / 16 : ℂ) * h15)
    | (field_simp [hne11, hne14]
       ring_nf; norm_num [h11, h14, h15, h116, h164])

/-- Final comparison Kraus matrices `K_rej` (row `(0, 1/√2, -1/√2, 0)`) and `K_cont`. -/
private noncomputable def palRejMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 1, 1 => (Real.sqrt 2 : ℂ)⁻¹
    | 1, 2 => -(Real.sqrt 2 : ℂ)⁻¹
    | _, _ => 0

private noncomputable def palContMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => (Real.sqrt 2 : ℂ)⁻¹
    | 1, 2 => (Real.sqrt 2 : ℂ)⁻¹
    | 3, 3 => 1
    | _, _ => 0

private theorem palFinal_complete :
    palRejMatᴴ * palRejMat + palContMatᴴ * palContMat = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at h2; norm_num at h2
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      palRejMat, palContMat, Matrix.of_apply, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.isValue, ↓reduceIte, hstar, mul_zero, add_zero, zero_add] <;>
    (try norm_num) <;>
    (field_simp [hne2]
     first | (ring; done) | (ring_nf; simp only [h2]))

private theorem isAlgebraic_palFwdMat (b : Bool) (x y : QubitBasis 2) :
    IsAlgebraic ℚ (mat4 (palFwdMat b) x y) := by
  simp only [mat4, Matrix.of_apply, palFwdMat]
  generalize qb2Equiv x = i; generalize qb2Equiv y = j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;>
    first
    | exact isAlgebraic_zero
    | exact isAlgebraic_div_complex isAlgebraic_one (isAlgebraic_ofNat 4)
    | exact isAlgebraic_div_complex (isAlgebraic_ofNat 2) (isAlgebraic_ofNat 4)

private theorem isAlgebraic_palFwdComp (b : Bool) (x y : QubitBasis 2) :
    IsAlgebraic ℚ (mat4 (palFwdComp b) x y) := by
  simp only [mat4, Matrix.of_apply, palFwdComp]
  generalize qb2Equiv x = i; generalize qb2Equiv y = j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;>
    first
    | exact isAlgebraic_zero
    | exact isAlgebraic_div_complex (isAlgebraic_sqrt_nat _) (isAlgebraic_ofNat 4)
    | exact isAlgebraic_div_complex ((isAlgebraic_ofNat 2).neg.mul (isAlgebraic_ofNat 2))
        ((isAlgebraic_ofNat 4).mul (isAlgebraic_sqrt_nat _))
    | exact isAlgebraic_div_complex ((isAlgebraic_ofNat 2).neg.mul isAlgebraic_one)
        ((isAlgebraic_ofNat 4).mul (isAlgebraic_sqrt_nat _))
    | exact isAlgebraic_div_complex (isAlgebraic_sqrt_nat _)
        ((isAlgebraic_ofNat 4).mul (isAlgebraic_sqrt_nat _))

private theorem isAlgebraic_palBwdMat (b : Bool) (x y : QubitBasis 2) :
    IsAlgebraic ℚ (mat4 (palBwdMat b) x y) := by
  simp only [mat4, Matrix.of_apply, palBwdMat]
  generalize qb2Equiv x = i; generalize qb2Equiv y = j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;>
    first
    | exact isAlgebraic_zero
    | exact isAlgebraic_div_complex isAlgebraic_one (isAlgebraic_ofNat 4)
    | exact isAlgebraic_div_complex (isAlgebraic_ofNat 2) (isAlgebraic_ofNat 4)

private theorem isAlgebraic_palBwdComp (b : Bool) (x y : QubitBasis 2) :
    IsAlgebraic ℚ (mat4 (palBwdComp b) x y) := by
  simp only [mat4, Matrix.of_apply, palBwdComp]
  generalize qb2Equiv x = i; generalize qb2Equiv y = j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;>
    first
    | exact isAlgebraic_zero
    | exact isAlgebraic_div_complex (isAlgebraic_sqrt_nat _) (isAlgebraic_ofNat 4)
    | exact isAlgebraic_div_complex ((isAlgebraic_ofNat 2).neg.mul (isAlgebraic_ofNat 2))
        ((isAlgebraic_ofNat 4).mul (isAlgebraic_sqrt_nat _))
    | exact isAlgebraic_div_complex ((isAlgebraic_ofNat 2).neg.mul isAlgebraic_one)
        ((isAlgebraic_ofNat 4).mul (isAlgebraic_sqrt_nat _))
    | exact isAlgebraic_div_complex (isAlgebraic_sqrt_nat _)
        ((isAlgebraic_ofNat 4).mul (isAlgebraic_sqrt_nat _))

private theorem isAlgebraic_palRejMat (x y : QubitBasis 2) :
    IsAlgebraic ℚ (mat4 palRejMat x y) := by
  simp only [mat4, Matrix.of_apply, palRejMat]
  generalize qb2Equiv x = i; generalize qb2Equiv y = j
  fin_cases i <;> fin_cases j <;>
    first
    | exact isAlgebraic_zero
    | exact (isAlgebraic_sqrt_nat 2).inv
    | exact ((isAlgebraic_sqrt_nat 2).inv).neg

private theorem isAlgebraic_palContMat (x y : QubitBasis 2) :
    IsAlgebraic ℚ (mat4 palContMat x y) := by
  simp only [mat4, Matrix.of_apply, palContMat]
  generalize qb2Equiv x = i; generalize qb2Equiv y = j
  fin_cases i <;> fin_cases j <;>
    first | exact isAlgebraic_zero | exact isAlgebraic_one | exact (isAlgebraic_sqrt_nat 2).inv

private noncomputable def palFwdOp (b : Bool) : SelectiveQuantumOp 2 Bool where
  numKraus := 1
  kraus τ _ := if τ then mat4 (palFwdMat b) else mat4 (palFwdComp b)
  algebraic τ _ x y := by
    cases τ with
    | false => exact isAlgebraic_palFwdComp b x y
    | true => exact isAlgebraic_palFwdMat b x y
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, mat4_conjTranspose, mat4_mul, mat4_add, palFwd_complete,
        mat4_one]

private noncomputable def palBwdOp (b : Bool) : SelectiveQuantumOp 2 Bool where
  numKraus := 1
  kraus τ _ := if τ then mat4 (palBwdMat b) else mat4 (palBwdComp b)
  algebraic τ _ x y := by
    cases τ with
    | false => exact isAlgebraic_palBwdComp b x y
    | true => exact isAlgebraic_palBwdMat b x y
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, mat4_conjTranspose, mat4_mul, mat4_add, palBwd_complete,
        mat4_one]

private noncomputable def palFinalOp : SelectiveQuantumOp 2 Bool where
  numKraus := 1
  kraus τ _ := if τ then mat4 palContMat else mat4 palRejMat
  algebraic τ _ x y := by
    cases τ with
    | false => exact isAlgebraic_palRejMat x y
    | true => exact isAlgebraic_palContMat x y
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, mat4_conjTranspose, mat4_mul, mat4_add]
    rw [add_comm, palFinal_complete, mat4_one]

/-! ### Construction of `M_pal_check`, `M_pal_exit`, and `M_PAL` -/

/-- States of `M_pal_check`: `start`, `fwd`, `bwd`, `qAcc`, `qRej`. -/
private inductive PalCheckState : Type
  | start | fwd | bwd | acc | rej
  deriving DecidableEq

private def PalCheckState.equivFin : PalCheckState ≃ Fin 5 where
  toFun | .start => 0 | .fwd => 1 | .bwd => 2 | .acc => 3 | .rej => 4
  invFun | 0 => .start | 1 => .fwd | 2 => .bwd | 3 => .acc | _ => .rej
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype PalCheckState := Fintype.ofEquiv _ PalCheckState.equivFin.symm

/-- Single quantum forward/backward palindrome scan:
- On `w ∈ PAL`, rejects with probability `0` (accepts with probability `1`).
- On `w ∉ PAL`, rejects with probability `≥ (1/2) * 16^{-2 * w.length}`.
- Always halts within `2 * w.length + 3` steps. -/
private noncomputable def palCheckQFA : TwoWayQFA PalCheckState Bool Bool 2 where
  hk := by omega
  deltaQ q σ :=
    match q, σ with
    | .fwd, .sym b => palFwdOp b
    | .bwd, .sym b => palBwdOp b
    | .bwd, .leftEnd => palFinalOp
    | _, _ => SelectiveQuantumOp.idOp true
  deltaC q σ τ :=
    match q, σ with
    | .start, _ => (.fwd, .right)
    | .fwd, .sym _ => if τ then (.fwd, .right) else (.acc, .stay)
    | .fwd, .rightEnd => (.bwd, .left)
    | .fwd, .leftEnd => (.acc, .stay)
    | .bwd, .sym _ => if τ then (.bwd, .left) else (.acc, .stay)
    | .bwd, .leftEnd => if τ then (.acc, .stay) else (.rej, .stay)
    | .bwd, .rightEnd => (.acc, .stay)
    | .acc, _ => (.acc, .stay)
    | .rej, _ => (.rej, .stay)
  q0 := .start
  tau0 := true
  qAcc := .acc
  qRej := .rej
  hAccNeRej := by decide

/-- Pure-state vector outer product `|v⟩⟨v|` on `Fin 4` lifted to `QubitBasis 2`. -/
private def vecDensity (v : Fin 4 → ℂ) : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
  mat4 (Matrix.of fun i j => v i * star (v j))

private theorem vecDensity_conj (A : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    mat4 A * vecDensity v * (mat4 A)ᴴ = vecDensity (A *ᵥ v) := by
  rw [mat4_conjTranspose, vecDensity, mat4_mul, mat4_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul]; ring

private theorem pal_kraus_one {op₁ op₂ : SelectiveQuantumOp 2 Bool} (h : op₁ = op₂)
    (h1 : op₂.numKraus = 1) (τ : Bool) (ρ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) :
    (∑ idx : Fin op₁.numKraus, op₁.kraus τ idx * ρ * (op₁.kraus τ idx)ᴴ) =
      op₂.kraus τ ⟨0, by omega⟩ * ρ * (op₂.kraus τ ⟨0, by omega⟩)ᴴ := by
  subst h
  have heq : (Finset.univ : Finset (Fin op₁.numKraus)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
  rw [heq, Finset.sum_singleton]

private theorem trace_vecDensity (v : Fin 4 → ℂ) :
    (vecDensity v).trace = ∑ i : Fin 4, v i * star (v i) := by
  simp only [Matrix.trace, Matrix.diag_apply, vecDensity, mat4, Matrix.of_apply]
  exact Fintype.sum_equiv qb2Equiv _ _ fun _ => rfl

private theorem palFwd_vec (b : Bool) (u x y : ℂ) :
    palFwdMat b *ᵥ ![u, x, y, 0] =
      ![u / 4, (2 * x + (if b then 2 else 1) * u) / 4, y / 4, 0] := by
  ext i; cases b <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, palFwdMat, Fin.sum_univ_four] <;> ring

private theorem palBwd_vec (b : Bool) (u x y : ℂ) :
    palBwdMat b *ᵥ ![u, x, y, 0] =
      ![u / 4, x / 4, (2 * y + (if b then 2 else 1) * u) / 4, 0] := by
  ext i; cases b <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, palBwdMat, Fin.sum_univ_four] <;> ring

private theorem palCheckQFA_props (w : List Bool) :
    palCheckQFA.expectedTime w ≤ ENNReal.ofReal ((2 * w.length + 3 : ℕ) : ℝ) ∧
    palCheckQFA.rejectProb w =
      ((1 : ℝ) / 2) * ((1 : ℝ) / 16) ^ (2 * w.length) *
        (((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ)) ^ 2) := by
  -- Compute the exact trajectory of `palCheckQFA` on `w`!
  -- At `t = 0`: `(.start, 0)` with `zeroDensity 2 = vecDensity ![1, 0, 0, 0]`.
  -- At `t = 1 + j` (`0 ≤ j ≤ w.length`): `(.fwd, j + 1)` has `vecDensity (scale * ![1, palEncFwd
  -- (w.take j), 0, 0])`.
  -- At `t = w.length + 2 + j` (`0 ≤ j ≤ w.length`): `(.bwd, w.length - j)` has
  --   `vecDensity (scale * ![1, palEncFwd w, palEncFwd (w.reverse.take j), 0])`.
  -- At `t = 2 * w.length + 3`: `(.rej, 0)` receives `palRejMat` applied to the final vector,
  --   with exact trace `(1/2) * (1/16)^(2*w.length) * (palEncFwd w - palEncFwd w.reverse)^2`,
  --   and all non-halting states are `0`!
  have hzero_vec : zeroDensity 2 = vecDensity ![1, 0, 0, 0] := by
    ext x y
    simp only [zeroDensity, vecDensity, mat4, Matrix.of_apply]
    have hiff : ∀ b : QubitBasis 2, b = (fun _ => false) ↔ qb2Equiv b = 0 := fun b => by
      constructor
      · intro h; subst h; rfl
      · intro h; exact qb2Equiv.injective (by simpa [qb2Equiv] using h)
    simp only [hiff]
    generalize qb2Equiv x = i; generalize qb2Equiv y = j
    fin_cases i <;> fin_cases j <;> simp
  -- Exact forward invariant for `j ≤ w.length`:
  have hfwd : ∀ j : ℕ, (hj : j ≤ w.length) →
      palCheckQFA.ensembleAt w (j + 1) (.fwd, ⟨j + 1, by omega⟩) =
        vecDensity ![(1 / 4 : ℂ) ^ j, ((1 / 4 : ℂ) ^ j) * (palEncFwd (w.take j) : ℂ), 0, 0] ∧
      (∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
        c ≠ (.fwd, ⟨j + 1, by omega⟩) → palCheckQFA.ensembleAt w (j + 1) c = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : palCheckQFA.ensembleAt w 1 = fun c =>
          if c = (.fwd, ⟨1, by omega⟩) then vecDensity ![1, 0, 0, 0] else 0 := by
        funext c
        simp only [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
        have hinit0 : (if c.1 = palCheckQFA.qAcc ∨ c.1 = palCheckQFA.qRej then
            palCheckQFA.initEnsemble w.length c else 0) = 0 := by
          split_ifs with h
          · simp only [TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, palCheckQFA]
            have hne : c ≠ (.start, ⟨0, by omega⟩) := fun heq => by
              rcases h with h | h <;> rw [heq] at h <;> cases h
            simp only [hne, ↓reduceIte]
          · rfl
        rw [hinit0, zero_add, Finset.sum_eq_single (.start, ⟨0, by omega⟩)]
        · have hdQ : palCheckQFA.deltaQ .start (inputTapeAt w ⟨0, by omega⟩) =
              SelectiveQuantumOp.idOp true := by rw [inputTapeAt_zero]; rfl
          have hnh0 : ¬ (PalCheckState.start = palCheckQFA.qAcc ∨
              PalCheckState.start = palCheckQFA.qRej) := by decide
          simp only [hnh0, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · have hmv : HeadDir.right.moveFinClamp (⟨0, by omega⟩ : Fin (w.length + 2)) =
                ⟨1, by omega⟩ := by
              apply Fin.ext
              simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 + 1 < w.length + 2 by omega]
            have hnc : palCheckQFA.nextCfg w (.start, ⟨0, by omega⟩) true =
                (.fwd, ⟨1, by omega⟩) := by
              simp only [TwoWayQFA.nextCfg, palCheckQFA, hmv]
            rw [pal_kraus_one hdQ rfl, hnc]
            simp only [SelectiveQuantumOp.idOp, ↓reduceIte, Matrix.one_mul,
              Matrix.conjTranspose_one, Matrix.mul_one, TwoWayQFA.initEnsemble, TwoWayQFA.initCfg,
              palCheckQFA, hzero_vec]
            simp only [eq_comm]
          · intro τ _ hτ
            rw [pal_kraus_one hdQ rfl]
            simp only [SelectiveQuantumOp.idOp, hτ, Bool.false_eq_true, ↓reduceIte,
              Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, ite_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          split_ifs
          · rfl
          · have h0 : palCheckQFA.initEnsemble w.length x = 0 := by
              simp only [TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, palCheckQFA, hx, ↓reduceIte]
            rw [h0]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨by rw [h0]; simp [palEncFwd], fun c _ _ hc => by
        rw [h0]
        have hc' : c ≠ (.fwd, (1 : Fin (w.length + 2))) := hc
        simp [hc']⟩
    | succ j ih =>
      intro hj
      obtain ⟨ih_val, ih_zero⟩ := ih (by omega)
      have hj_lt : j < w.length := by omega
      have hsym : inputTapeAt w ⟨j + 1, by omega⟩ = .sym (w.get ⟨j, hj_lt⟩) :=
        inputTapeAt_succ w ⟨j, hj_lt⟩
      have htake : w.take (j + 1) = w.take j ++ [w.get ⟨j, hj_lt⟩] := by
        rw [List.get_eq_getElem]; exact List.take_succ_eq_append_getElem hj_lt
      have hstep : ∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
          palCheckQFA.ensembleAt w (j + 2) c =
            if c = (.fwd, ⟨j + 2, by omega⟩) then
              vecDensity ![(1 / 4 : ℂ) ^ (j + 1),
                ((1 / 4 : ℂ) ^ (j + 1)) * (palEncFwd (w.take (j + 1)) : ℂ), 0, 0]
            else 0 := by
        intro c hna hnr
        unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
        have hnh : ¬ (c.1 = palCheckQFA.qAcc ∨ c.1 = palCheckQFA.qRej) := by
          simp [palCheckQFA, hna, hnr]
        simp only [hnh, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (.fwd, ⟨j + 1, by omega⟩)]
        · have hdQ : palCheckQFA.deltaQ .fwd (inputTapeAt w ⟨j + 1, by omega⟩) =
              palFwdOp (w.get ⟨j, hj_lt⟩) := by rw [hsym]; rfl
          have hnh0 : ¬ (PalCheckState.fwd = palCheckQFA.qAcc ∨
              PalCheckState.fwd = palCheckQFA.qRej) := by decide
          simp only [hnh0, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · have hmv : HeadDir.right.moveFinClamp (⟨j + 1, by omega⟩ : Fin (w.length + 2)) =
                ⟨j + 2, by omega⟩ := by
              apply Fin.ext
              simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show j + 1 + 1 < w.length + 2 by omega]
            have hnc : palCheckQFA.nextCfg w (.fwd, ⟨j + 1, by omega⟩) true =
                (.fwd, ⟨j + 2, by omega⟩) := by
              simp only [TwoWayQFA.nextCfg, palCheckQFA, hsym, ↓reduceIte, hmv]
            simp only [pal_kraus_one hdQ rfl, hnc, palFwdOp, ↓reduceIte, ih_val, vecDensity_conj,
              palFwd_vec]
            by_cases hc : c = (.fwd, ⟨j + 2, by omega⟩)
            · simp only [hc, ↓reduceIte]
              congr 1; ext idx
              fin_cases idx
              · simp [pow_succ, div_eq_mul_inv]
              · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, htake,
                  palEncFwd_append, List.foldl_cons, List.foldl_nil, Nat.cast_add, Nat.cast_mul,
                  Nat.cast_ofNat, pow_succ]
                cases w.get ⟨j, hj_lt⟩ <;> simp [div_eq_mul_inv] <;> ring
              · simp
              · simp
            · simp [hc, Ne.symm hc]
          · intro τ _ hτ
            have hne : palCheckQFA.nextCfg w (.fwd, ⟨j + 1, by omega⟩) τ ≠ c := by
              intro h; have h1 := congrArg Prod.fst h
              simp [TwoWayQFA.nextCfg, palCheckQFA, hsym, hτ] at h1
              exact hna h1.symm
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          by_cases hxh : x.1 = .acc ∨ x.1 = .rej
          · simp [palCheckQFA, hxh]
          · push Not at hxh; simp [ih_zero x hxh.1 hxh.2 hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨by rw [hstep _ (by intro h; cases h) (by intro h; cases h)]; simp,
        fun c hna hnr hc => by rw [hstep c hna hnr]; simp [hc]⟩
  -- Exact backward invariant for `j ≤ w.length`:
  have hbwd : ∀ j : ℕ, (hj : j ≤ w.length) →
      palCheckQFA.ensembleAt w (w.length + 2 + j) (.bwd, ⟨w.length - j, by omega⟩) =
        vecDensity ![(1 / 4 : ℂ) ^ (w.length + j),
          ((1 / 4 : ℂ) ^ (w.length + j)) * (palEncFwd w : ℂ),
          ((1 / 4 : ℂ) ^ (w.length + j)) * (palEncFwd (w.reverse.take j) : ℂ), 0] ∧
      (∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
        c ≠ (.bwd, ⟨w.length - j, by omega⟩) →
        palCheckQFA.ensembleAt w (w.length + 2 + j) c = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨hf_val, hf_zero⟩ := hfwd w.length le_rfl
      have hstep : ∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
          palCheckQFA.ensembleAt w (w.length + 2) c =
            if c = (.bwd, ⟨w.length, by omega⟩) then
              vecDensity ![(1 / 4 : ℂ) ^ w.length,
                ((1 / 4 : ℂ) ^ w.length) * (palEncFwd w : ℂ), 0, 0]
            else 0 := by
        intro c hna hnr
        unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
        have hnh : ¬ (c.1 = palCheckQFA.qAcc ∨ c.1 = palCheckQFA.qRej) := by
          simp [palCheckQFA, hna, hnr]
        simp only [hnh, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (.fwd, ⟨w.length + 1, by omega⟩)]
        · have hdQ : palCheckQFA.deltaQ .fwd (inputTapeAt w ⟨w.length + 1, by omega⟩) =
              SelectiveQuantumOp.idOp true := by rw [inputTapeAt_last]; rfl
          have hnh0 : ¬ (PalCheckState.fwd = palCheckQFA.qAcc ∨
              PalCheckState.fwd = palCheckQFA.qRej) := by decide
          simp only [hnh0, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · have hmv : HeadDir.left.moveFinClamp (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) =
                ⟨w.length, by omega⟩ := by
              apply Fin.ext; simp [HeadDir.moveFinClamp, HeadDir.moveFin?]
            have hnc : palCheckQFA.nextCfg w (.fwd, ⟨w.length + 1, by omega⟩) true =
                (.bwd, ⟨w.length, by omega⟩) := by
              simp only [TwoWayQFA.nextCfg, palCheckQFA, inputTapeAt_last, hmv]
            simp only [pal_kraus_one hdQ rfl, hnc, SelectiveQuantumOp.idOp, ↓reduceIte,
              Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, hf_val, List.take_length]
            by_cases hc : c = (.bwd, ⟨w.length, by omega⟩)
            · simp [hc]
            · simp [hc, Ne.symm hc]
          · intro τ _ hτ
            rw [pal_kraus_one hdQ rfl]
            simp only [SelectiveQuantumOp.idOp, hτ, Bool.false_eq_true, ↓reduceIte,
              Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, ite_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          by_cases hxh : x.1 = .acc ∨ x.1 = .rej
          · have hxh' : x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej := hxh
            simp only [hxh', ↓reduceIte]
          · push Not at hxh
            have hxh' : ¬ (x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej) := by
              simp [palCheckQFA, hxh.1, hxh.2]
            simp only [hxh', ↓reduceIte]
            rw [hf_zero x hxh.1 hxh.2 hx]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨by
          rw [hstep _ (by intro h; cases h) (by intro h; cases h)]
          simp [palEncFwd],
        fun c hna hnr hc => by
          rw [hstep c hna hnr]
          have hc' : c ≠ (.bwd, ⟨w.length, by omega⟩) := by simpa using hc
          simp [hc']⟩
    | succ j ih =>
      intro hj
      obtain ⟨ih_val, ih_zero⟩ := ih (by omega)
      have hj_lt : j < w.length := by omega
      have hpos_ge : 1 ≤ w.length - j := by omega
      have hsym : inputTapeAt w ⟨w.length - j, by omega⟩ =
        .sym (w.reverse.get ⟨j, by simpa using hj_lt⟩) := by
        have hidx : w.length - j = (w.length - 1 - j) + 1 := by omega
        have hlt' : w.length - 1 - j < w.length := by omega
        have h1 := inputTapeAt_succ w ⟨w.length - 1 - j, hlt'⟩
        have h2 : (⟨(w.length - 1 - j) + 1, by omega⟩ : Fin (w.length + 2)) =
          ⟨w.length - j, by omega⟩ :=
          Fin.ext hidx.symm
        rw [← h2, h1]
        congr 1
        simp [List.getElem_reverse]
      have htake : w.reverse.take (j + 1) =
        w.reverse.take j ++ [w.reverse.get ⟨j, by simpa using hj_lt⟩] := by
        rw [List.get_eq_getElem]
        exact List.take_succ_eq_append_getElem (l := w.reverse) (by simpa using hj_lt)
      have hstep : ∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
          palCheckQFA.ensembleAt w (w.length + 2 + (j + 1)) c =
            if c = (.bwd, ⟨w.length - (j + 1), by omega⟩) then
              vecDensity ![(1 / 4 : ℂ) ^ (w.length + (j + 1)),
                ((1 / 4 : ℂ) ^ (w.length + (j + 1))) * (palEncFwd w : ℂ),
                ((1 / 4 : ℂ) ^ (w.length + (j + 1))) * (palEncFwd (w.reverse.take (j + 1)) : ℂ), 0]
            else 0 := by
        intro c hna hnr
        have heq_t : w.length + 2 + (j + 1) = (w.length + 2 + j) + 1 := by omega
        rw [heq_t]
        unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
        have hnh : ¬ (c.1 = palCheckQFA.qAcc ∨ c.1 = palCheckQFA.qRej) := by
          simp [palCheckQFA, hna, hnr]
        simp only [hnh, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (.bwd, ⟨w.length - j, by omega⟩)]
        · have hdQ : palCheckQFA.deltaQ .bwd (inputTapeAt w ⟨w.length - j, by omega⟩) =
              palBwdOp (w.reverse.get ⟨j, by simpa using hj_lt⟩) := by rw [hsym]; rfl
          have hnh0 : ¬ (PalCheckState.bwd = palCheckQFA.qAcc ∨
              PalCheckState.bwd = palCheckQFA.qRej) := by decide
          simp only [hnh0, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · have hmv : HeadDir.left.moveFinClamp (⟨w.length - j, by omega⟩ : Fin (w.length + 2)) =
                ⟨w.length - (j + 1), by omega⟩ := by
              apply Fin.ext
              simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 < w.length - j by omega]
              omega
            have hnc : palCheckQFA.nextCfg w (.bwd, ⟨w.length - j, by omega⟩) true =
                (.bwd, ⟨w.length - (j + 1), by omega⟩) := by
              simp only [TwoWayQFA.nextCfg, palCheckQFA, hsym, ↓reduceIte, hmv]
            simp only [pal_kraus_one hdQ rfl, hnc, palBwdOp, ↓reduceIte, ih_val, vecDensity_conj,
              palBwd_vec]
            by_cases hc : c = (.bwd, ⟨w.length - (j + 1), by omega⟩)
            · simp only [hc, ↓reduceIte]
              congr 1; ext idx
              fin_cases idx
              · simp [← add_assoc, pow_succ, div_eq_mul_inv]
              · simp [← add_assoc, pow_succ, div_eq_mul_inv]; ring
              · simp only [Fin.reduceFinMk, Matrix.cons_val_two, htake, palEncFwd_append,
                  List.foldl_cons, List.foldl_nil, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
                  ← add_assoc, pow_succ]
                cases w.reverse.get ⟨j, by simpa using hj_lt⟩ <;> simp [div_eq_mul_inv] <;> ring
              · simp
            · simp [hc, Ne.symm hc]
          · intro τ _ hτ
            have hne : palCheckQFA.nextCfg w (.bwd, ⟨w.length - j, by omega⟩) τ ≠ c := by
              intro h; have h1 := congrArg Prod.fst h
              simp [TwoWayQFA.nextCfg, palCheckQFA, hsym, hτ] at h1
              exact hna h1.symm
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          by_cases hxh : x.1 = .acc ∨ x.1 = .rej
          · simp [palCheckQFA, hxh]
          · push Not at hxh; simp [ih_zero x hxh.1 hxh.2 hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨by rw [hstep _ (by intro h; cases h) (by intro h; cases h)]; simp,
        fun c hna hnr hc => by rw [hstep c hna hnr]; simp [hc]⟩
  -- Step `2 * w.length + 3`: final measurement on `▷`!
  obtain ⟨hb_val, hb_zero⟩ := hbwd w.length le_rfl
  have hfinal_nh : ∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
      palCheckQFA.ensembleAt w (2 * w.length + 3) c = 0 := by
    intro c hna hnr
    have heq_t : 2 * w.length + 3 = (w.length + 2 + w.length) + 1 := by omega
    rw [heq_t]
    unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
    have hnh : ¬ (c.1 = palCheckQFA.qAcc ∨ c.1 = palCheckQFA.qRej) := by
      simp [palCheckQFA, hna, hnr]
    simp only [hnh, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (.bwd, ⟨0, by omega⟩)]
    · have hnh0 : ¬ (PalCheckState.bwd = palCheckQFA.qAcc ∨
          PalCheckState.bwd = palCheckQFA.qRej) := by decide
      simp only [hnh0, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have hne : palCheckQFA.nextCfg w (.bwd, ⟨0, by omega⟩) τ ≠ c := by
        intro h; have h1 := congrArg Prod.fst h
        simp only [TwoWayQFA.nextCfg, palCheckQFA, inputTapeAt_zero] at h1
        cases τ <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 <;>
          exact absurd h1.symm (by assumption)
      simp only [hne, ↓reduceIte]
    · intro x _ hx
      by_cases hxh : x.1 = .acc ∨ x.1 = .rej
      · simp [palCheckQFA, hxh]
      · push Not at hxh
        have hx' : x ≠ (.bwd, ⟨w.length - w.length, by omega⟩) := by simpa using hx
        simp [hb_zero x hxh.1 hxh.2 hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnh_zero : ∀ t, 2 * w.length + 3 ≤ t → palCheckQFA.nonHaltProbAt w t = 0 := by
    intro t ht
    have h0 : ∀ c : TwoWayQFACfg PalCheckState w.length, c.1 ≠ .acc → c.1 ≠ .rej →
        palCheckQFA.ensembleAt w t c = 0 := by
      induction t, ht using Nat.le_induction with
      | base => exact hfinal_nh
      | succ t _ iht =>
        intro c hna hnr
        unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
        have hnh : ¬ (c.1 = palCheckQFA.qAcc ∨ c.1 = palCheckQFA.qRej) := by
          simp [palCheckQFA, hna, hnr]
        simp only [hnh, ↓reduceIte, zero_add]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxh : x.1 = .acc ∨ x.1 = .rej
        · simp [palCheckQFA, hxh]
        · push Not at hxh; simp [iht x hxh.1 hxh.2]
    unfold TwoWayQFA.nonHaltProbAt
    exact Finset.sum_eq_zero fun c hc => by
      have hm := (Finset.mem_filter.mp hc).2
      rw [h0 c hm.1 hm.2, Matrix.trace_zero, Complex.zero_re]
  -- Compute `rejectProbAt` for all `t < 2 * w.length + 3` (`0`) and `t = 2 * w.length + 3`!
  have hrej_before : ∀ t < 2 * w.length + 3, ∀ pos, palCheckQFA.ensembleAt w t (.rej, pos) = 0 := by
    intro t ht
    induction t with
    | zero =>
      intro pos
      simp [TwoWayQFA.ensembleAt, TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, palCheckQFA]
    | succ t ih =>
      intro pos
      unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
      rw [ih (by omega) pos]
      have hh0 : PalCheckState.rej = palCheckQFA.qAcc ∨ PalCheckState.rej = palCheckQFA.qRej := by
        decide
      simp only [hh0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxh : x.1 = .acc ∨ x.1 = .rej
      · have hxh' : x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej := hxh
        simp only [hxh', ↓reduceIte]
      · push Not at hxh
        have hxh' : ¬ (x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej) := by
          simp [palCheckQFA, hxh.1, hxh.2]
        simp only [hxh', ↓reduceIte]
        -- If `t = 0`, `x = (.start, 0)` doesn't go to `.rej`.
        -- If `1 ≤ t ≤ w.length + 1`, `x` is `.fwd` (doesn't go to `.rej`).
        -- If `w.length + 2 ≤ t < 2 * w.length + 2`, `x = (.bwd, pos')` with `pos' ≥ 1` (doesn't go
        -- to `.rej`).
        by_cases ht0 : t = 0
        · subst ht0
          by_cases hx0 : x = (.start, ⟨0, by omega⟩)
          · subst hx0
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : palCheckQFA.nextCfg w (.start, ⟨0, by omega⟩) τ ≠ (.rej, pos) := by
              intro h; cases (congrArg Prod.fst h)
            simp only [hne, ↓reduceIte]
          · simp only [TwoWayQFA.ensembleAt, TwoWayQFA.initEnsemble, TwoWayQFA.initCfg,
              palCheckQFA, hx0, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul,
              Finset.sum_const_zero, ite_self]
        · by_cases htf : t ≤ w.length + 1
          · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
            by_cases hxj : x = (.fwd, ⟨j + 1, by omega⟩)
            · subst hxj
              refine Finset.sum_eq_zero fun τ _ => ?_
              have hne : palCheckQFA.nextCfg w (.fwd, ⟨j + 1, by omega⟩) τ ≠ (.rej, pos) := by
                intro h; have h1 := congrArg Prod.fst h
                simp only [TwoWayQFA.nextCfg, palCheckQFA] at h1
                cases hσ : inputTapeAt w ⟨j + 1, by omega⟩
                · rw [hσ] at h1; cases h1
                · rw [hσ] at h1; split_ifs at h1
                · rw [hσ] at h1; cases h1
              simp only [hne, ↓reduceIte]
            · rw [(hfwd j (by omega)).2 x hxh.1 hxh.2 hxj]; simp
          · obtain ⟨j, rfl⟩ : ∃ j, t = w.length + 2 + j := ⟨t - (w.length + 2), by omega⟩
            have hj_lt : j < w.length := by omega
            by_cases hxj : x = (.bwd, ⟨w.length - j, by omega⟩)
            · subst hxj
              have hpos_ne : inputTapeAt w ⟨w.length - j, by omega⟩ ≠ .leftEnd := by
                unfold inputTapeAt; have hne0 : w.length - j ≠ 0 := by omega
                simp only [hne0, ↓reduceDIte]; split_ifs <;> simp
              refine Finset.sum_eq_zero fun τ _ => ?_
              have hne : palCheckQFA.nextCfg w (.bwd, ⟨w.length - j, by omega⟩) τ ≠
                  (.rej, pos) := by
                intro h; have h1 := congrArg Prod.fst h
                simp only [TwoWayQFA.nextCfg, palCheckQFA] at h1
                cases hσ : inputTapeAt w ⟨w.length - j, by omega⟩
                · exact hpos_ne hσ
                · rw [hσ] at h1; split_ifs at h1
                · rw [hσ] at h1; cases h1
              simp only [hne, ↓reduceIte]
            · rw [(hbwd j (by omega)).2 x hxh.1 hxh.2 hxj]; simp
  have hrej_at : palCheckQFA.rejectProbAt w (2 * w.length + 3) =
      ((1 : ℝ) / 2) * ((1 : ℝ) / 16) ^ (2 * w.length) *
        (((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ)) ^ 2) := by
    have heq_t : 2 * w.length + 3 = (w.length + 2 + w.length) + 1 := by omega
    unfold TwoWayQFA.rejectProbAt
    have hfilt : ∀ f : TwoWayQFACfg PalCheckState w.length → ℝ,
        ∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg PalCheckState w.length => c.1 = palCheckQFA.qRej), f c =
          ∑ pos : Fin (w.length + 2), f (.rej, pos) := by
      intro f
      let g : Fin (w.length + 2) → TwoWayQFACfg PalCheckState w.length := fun pos => (.rej, pos)
      have hset : Finset.univ.filter
          (fun c : TwoWayQFACfg PalCheckState w.length => c.1 = palCheckQFA.qRej) =
          Finset.univ.image g := by
        apply Finset.ext; intro c
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, g, palCheckQFA]
        exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    rw [hfilt, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (w.length + 2))]
    · rw [heq_t]
      unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
      rw [show palCheckQFA.ensembleAt w (w.length + 2 + w.length) (.rej, ⟨0, by omega⟩) = 0 from
        hrej_before _ (by omega) _]
      have hh0 : PalCheckState.rej = palCheckQFA.qAcc ∨ PalCheckState.rej = palCheckQFA.qRej := by
        decide
      simp only [hh0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (.bwd, ⟨0, by omega⟩)]
      · have hdQ : palCheckQFA.deltaQ .bwd (inputTapeAt w ⟨0, by omega⟩) = palFinalOp := by
          rw [inputTapeAt_zero]; rfl
        have hnh0 : ¬ (PalCheckState.bwd = palCheckQFA.qAcc ∨
            PalCheckState.bwd = palCheckQFA.qRej) := by decide
        simp only [hnh0, ↓reduceIte]
        rw [Finset.sum_eq_single false]
        · have hnc : palCheckQFA.nextCfg w (.bwd, ⟨0, by omega⟩) false =
              (.rej, ⟨0, by omega⟩) := by
            simp only [TwoWayQFA.nextCfg, palCheckQFA, inputTapeAt_zero, Bool.false_eq_true,
              ↓reduceIte, HeadDir.moveFinClamp, HeadDir.moveFin?, Option.getD_some]
          simp only [pal_kraus_one hdQ rfl, hnc, ↓reduceIte, palFinalOp, Bool.false_eq_true]
          have hb0 : palCheckQFA.ensembleAt w (w.length + 2 + w.length) (.bwd, ⟨0, by omega⟩) =
              vecDensity ![(1 / 4 : ℂ) ^ (2 * w.length),
                ((1 / 4 : ℂ) ^ (2 * w.length)) * (palEncFwd w : ℂ),
                ((1 / 4 : ℂ) ^ (2 * w.length)) * (palEncFwd w.reverse : ℂ), 0] := by
            have h := hb_val
            have hrev : w.reverse.take w.length = w.reverse := by
              rw [← List.length_reverse]; exact List.take_length
            simp only [Nat.sub_self, hrev, show w.length + w.length = 2 * w.length by omega] at h
            exact h
          rw [hb0, vecDensity_conj, trace_vecDensity]
          have hmv : palRejMat *ᵥ ![(1 / 4 : ℂ) ^ (2 * w.length),
              ((1 / 4 : ℂ) ^ (2 * w.length)) * (palEncFwd w : ℂ),
              ((1 / 4 : ℂ) ^ (2 * w.length)) * (palEncFwd w.reverse : ℂ), 0] =
              ![0, (Real.sqrt 2 : ℂ)⁻¹ * ((1 / 4 : ℂ) ^ (2 * w.length)) *
                ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ)), 0, 0] := by
            ext idx
            fin_cases idx
            · simp [Matrix.mulVec, dotProduct, palRejMat]
            · simp [Matrix.mulVec, dotProduct, palRejMat, Fin.sum_univ_four]; ring
            · simp [Matrix.mulVec, dotProduct, palRejMat]
            · simp [Matrix.mulVec, dotProduct, palRejMat]
          have h20 : (![0, (Real.sqrt 2 : ℂ)⁻¹ * ((1 / 4 : ℂ) ^ (2 * w.length)) *
              ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ)), 0, 0] : Fin 4 → ℂ) 2 = 0 := rfl
          have h30 : (![0, (Real.sqrt 2 : ℂ)⁻¹ * ((1 / 4 : ℂ) ^ (2 * w.length)) *
              ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ)), 0, 0] : Fin 4 → ℂ) 3 = 0 := rfl
          rw [hmv, Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h20, h30, zero_mul, zero_add,
            add_zero]
          have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
            rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv,
              ← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have hpow16 : ((1 / 4 : ℂ) ^ (2 * w.length)) * star ((1 / 4 : ℂ) ^ (2 * w.length)) =
              ((1 / 16 : ℂ) ^ (2 * w.length)) := by
            rw [star_pow, ← mul_pow]; norm_num
          have hdiff : ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ)) *
              star ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ)) =
              ((((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ)) ^ 2 : ℝ) : ℂ) := by
            have h1 : (palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ) =
                (((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [h1, Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
          have hprod : ((Real.sqrt 2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ (2 * w.length) *
              ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ))) *
              star ((Real.sqrt 2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ (2 * w.length) *
                ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ))) =
              (((1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (2 * w.length) *
                ((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ)) ^ 2 : ℝ) : ℂ) := by
            simp only [star_mul]
            calc
              _ = ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
                  ((1 / 4 : ℂ) ^ (2 * w.length) * star ((1 / 4 : ℂ) ^ (2 * w.length))) *
                  (((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ)) *
                    star ((palEncFwd w : ℂ) - (palEncFwd w.reverse : ℂ))) := by ring
              _ = (1 / 2 : ℂ) * ((1 / 16 : ℂ) ^ (2 * w.length)) *
                  ((((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ)) ^ 2 : ℝ) : ℂ) := by
                rw [hsq2, hpow16, hdiff]
              _ = _ := by push_cast; ring
          rw [hprod, Complex.ofReal_re]
        · intro τ _ hτ
          have hne : palCheckQFA.nextCfg w (.bwd, ⟨0, by omega⟩) τ ≠ (.rej, ⟨0, by omega⟩) := by
            have ht : τ = true := by cases τ <;> simp_all
            subst ht; intro h; cases (congrArg Prod.fst h)
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        by_cases hxh : x.1 = .acc ∨ x.1 = .rej
        · have hxh' : x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej := hxh
          simp only [hxh', ↓reduceIte]
        · push Not at hxh
          have hx' : x ≠ (.bwd, ⟨w.length - w.length, by omega⟩) := by simpa using hx
          have hxh' : ¬ (x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej) := by
            simp [palCheckQFA, hxh.1, hxh.2]
          simp only [hxh', ↓reduceIte]
          rw [hb_zero x hxh.1 hxh.2 hx']; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro pos _ hpos
      rw [heq_t]
      unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
      rw [show palCheckQFA.ensembleAt w (w.length + 2 + w.length) (.rej, pos) = 0 from
        hrej_before _ (by omega) _]
      have hh0 : PalCheckState.rej = palCheckQFA.qAcc ∨ PalCheckState.rej = palCheckQFA.qRej := by
        decide
      simp only [hh0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (.bwd, ⟨0, by omega⟩)]
      · have hnh0 : ¬ (PalCheckState.bwd = palCheckQFA.qAcc ∨
            PalCheckState.bwd = palCheckQFA.qRej) := by decide
        simp only [hnh0, ↓reduceIte]
        have hzero : ∀ τ : Bool, palCheckQFA.nextCfg w (.bwd, ⟨0, by omega⟩) τ ≠ (.rej, pos) := by
          intro τ h; have h2 := congrArg Prod.snd h
          simp only [TwoWayQFA.nextCfg, palCheckQFA, inputTapeAt_zero] at h2
          cases τ
          · simp only [Bool.false_eq_true, ↓reduceIte, HeadDir.moveFinClamp, HeadDir.moveFin?,
              Option.getD_some] at h2; exact hpos h2.symm
          · simp only [↓reduceIte, HeadDir.moveFinClamp, HeadDir.moveFin?,
              Option.getD_some] at h2; exact hpos h2.symm
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero, Matrix.trace_zero, Complex.zero_re]
      · intro x _ hx
        by_cases hxh : x.1 = .acc ∨ x.1 = .rej
        · have hxh' : x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej := hxh
          simp only [hxh', ↓reduceIte]
        · push Not at hxh
          have hx' : x ≠ (.bwd, ⟨w.length - w.length, by omega⟩) := by simpa using hx
          have hxh' : ¬ (x.1 = palCheckQFA.qAcc ∨ x.1 = palCheckQFA.qRej) := by
            simp [palCheckQFA, hxh.1, hxh.2]
          simp only [hxh', ↓reduceIte]
          rw [hb_zero x hxh.1 hxh.2 hx']; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Conclude both expected time and exact `rejectProb`!
  have hexp : palCheckQFA.expectedTime w ≤ ENNReal.ofReal ((2 * w.length + 3 : ℕ) : ℝ) := by
    unfold TwoWayQFA.expectedTime
    rw [tsum_eq_sum (s := Finset.range (2 * w.length + 3))]
    · calc
        ∑ t ∈ Finset.range (2 * w.length + 3), ENNReal.ofReal (palCheckQFA.nonHaltProbAt w t)
            ≤ ∑ _t ∈ Finset.range (2 * w.length + 3), (1 : ℝ≥0∞) := Finset.sum_le_sum fun t _ =>
              ENNReal.ofReal_le_one.mpr (by
                have h := palCheckQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
                have ha := palCheckQFA.acceptProbAt_nonneg w t
                have hr := palCheckQFA.rejectProbAt_nonneg w t; linarith)
        _ = ENNReal.ofReal ((2 * w.length + 3 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
    · intro t ht; simp [hnh_zero t (not_lt.mp (by simpa [Finset.mem_range] using ht))]
  have hrej_const : ∀ t, 2 * w.length + 3 ≤ t →
      palCheckQFA.rejectProbAt w t = palCheckQFA.rejectProbAt w (2 * w.length + 3) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t hle iht =>
      have h1 := palCheckQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
      have h2 := palCheckQFA.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w (t + 1)
      have ha := palCheckQFA.acceptProbAt_mono w (Nat.le_succ t)
      have hr := palCheckQFA.rejectProbAt_mono w (Nat.le_succ t)
      rw [hnh_zero t hle] at h1
      rw [hnh_zero (t + 1) (by omega)] at h2
      linarith
  refine ⟨hexp, ?_⟩
  rw [← hrej_at]
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    by_cases ht : t ≤ 2 * w.length + 3
    · exact palCheckQFA.rejectProbAt_mono w ht
    · rw [hrej_const t (by omega)]
  · exact le_ciSup ⟨1, Set.forall_mem_range.mpr (palCheckQFA.rejectProbAt_le_one w)⟩ (2 * w.length +
    3)

/-- **Ambainis–Watrous Theorem**: for every `0 < ε < 1 / 2`, there exists a 2-qubit
algebraic-amplitude 2QCFA recognizing `PAL` with negative one-sided bounded error `ε` and
expected running time `≤ C * 2^{10 * w.length}` on every input `w`.
-/
theorem exists_twoWayQFA_pal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (Q T : Type) (_ : Fintype Q) (_ : Fintype T) (_ : DecidableEq Q) (_ : DecidableEq T)
      (k : ℕ) (M : TwoWayQFA Q Bool T k) (C : ℝ),
      0 < C ∧
      (∀ w ∈ PAL, M.acceptProb w = 1) ∧
      (∀ w ∉ PAL, M.acceptProb w ≤ ε) ∧
      (∀ w : List Bool, M.expectedTime w ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (10 * w.length))) := by
  -- Choose `k_eps : ℕ` such that `2 / 2^{k_eps} ≤ ε`.
  obtain ⟨k_eps, hk_eps⟩ : ∃ k_eps : ℕ, (2 : ℝ) * ((1 / 2 : ℝ) ^ k_eps) ≤ ε := by
    have htend : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0)
      := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
        1 / 2) (by norm_num)).const_mul 2
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε0)).exists
    exact ⟨k, le_of_lt hk⟩
  let M_exit := coinExitQFA (Γ := Bool) 8 k_eps
  let M := palCheckQFA.repeatUntilExit M_exit
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, _, M,
    (2 : ℝ) ^ k_eps * (10 * (k_eps : ℝ) + 40), by positivity, ?_, ?_, ?_⟩
  · -- `w ∈ PAL`
    intro w hw
    obtain ⟨hct, hcr⟩ := palCheckQFA_props w
    obtain ⟨hea, het⟩ := coinExitQFA_props (Γ := Bool) 8 k_eps (by omega) w
    have hcr0 : palCheckQFA.rejectProb w = 0 := by
      rw [hcr, (palEncFwd_eq_reverse_iff w).mpr hw]; ring
    have hca1 : palCheckQFA.acceptProb w = 1 := by
      have h1 := palCheckQFA.acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top w
        (ne_of_lt (lt_of_le_of_lt hct ENNReal.ofReal_lt_top))
      linarith
    have her : M_exit.rejectProb w = 1 - ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) := by
      have h1 := M_exit.acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top w
        (ne_of_lt (lt_of_le_of_lt het ENNReal.ofReal_lt_top))
      linarith
    have hq_pos : (0 : ℝ) < ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) := by positivity
    have hlt : palCheckQFA.acceptProb w * M_exit.rejectProb w < 1 := by rw [hca1, her]; linarith
    rw [palCheckQFA.repeatUntilExit_acceptProb M_exit w hlt, hca1, hea, her]
    field_simp [hq_pos.ne']
    ring
  · -- `w ∉ PAL`
    intro w hw
    obtain ⟨hct, hcr⟩ := palCheckQFA_props w
    obtain ⟨hea, het⟩ := coinExitQFA_props (Γ := Bool) 8 k_eps (by omega) w
    have hne : palEncFwd w ≠ palEncFwd w.reverse := mt (palEncFwd_eq_reverse_iff w).mp hw
    have hdiff_ge : (1 : ℝ) ≤ ((palEncFwd w : ℝ) - (palEncFwd w.reverse : ℝ)) ^ 2 := by
      have hne_z : ((palEncFwd w : ℤ) - (palEncFwd w.reverse : ℤ)) ≠ 0 := by
        intro h; exact hne (by exact_mod_cast sub_eq_zero.mp h)
      have hsq_z : (1 : ℤ) ≤ ((palEncFwd w : ℤ) - (palEncFwd w.reverse : ℤ)) ^ 2 := by
        rcases lt_or_gt_of_ne hne_z with h | h <;> nlinarith
      exact_mod_cast hsq_z
    have hpow_eq : ((1 : ℝ) / 16) ^ (2 * w.length) = ((1 : ℝ) / 2) ^ (8 * w.length) := by
      have h16 : ((1 : ℝ) / 16) = ((1 : ℝ) / 2) ^ 4 := by norm_num
      rw [h16, ← pow_mul, show 4 * (2 * w.length) = 8 * w.length by ring]
    have hrej_ge : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (8 * w.length)) ≤ palCheckQFA.rejectProb w := by
      rw [hcr, hpow_eq]
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (8 * w.length)) by positivity]
    have hca_le : palCheckQFA.acceptProb w ≤ 1 - palCheckQFA.rejectProb w := by
      have h1 := palCheckQFA.acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top w
        (ne_of_lt (lt_of_le_of_lt hct ENNReal.ofReal_lt_top))
      linarith
    have her : M_exit.rejectProb w = 1 - ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) := by
      have h1 := M_exit.acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top w
        (ne_of_lt (lt_of_le_of_lt het ENNReal.ofReal_lt_top))
      linarith
    have hdenom_ge : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (8 * w.length)) ≤
        1 - palCheckQFA.acceptProb w * M_exit.rejectProb w := by
      have hq0 : 0 ≤ ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) := by positivity
      have hca0 : 0 ≤ palCheckQFA.acceptProb w := palCheckQFA.acceptProb_nonneg w
      have hre1 : M_exit.rejectProb w ≤ 1 := M_exit.rejectProb_le_one w
      have h1 : palCheckQFA.acceptProb w * M_exit.rejectProb w ≤ palCheckQFA.acceptProb w :=
        mul_le_of_le_one_right hca0 hre1
      linarith
    have hlt : palCheckQFA.acceptProb w * M_exit.rejectProb w < 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (8 * w.length)) := by positivity
      linarith
    rw [palCheckQFA.repeatUntilExit_acceptProb M_exit w hlt, hea]
    have hnum_le : palCheckQFA.acceptProb w * ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) ≤
        ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) :=
      mul_le_of_le_one_left (by positivity) (palCheckQFA.acceptProb_le_one w)
    have hpos_d : (0 : ℝ) < (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (8 * w.length)) := by positivity
    calc
      palCheckQFA.acceptProb w * ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) /
          (1 - palCheckQFA.acceptProb w * M_exit.rejectProb w)
          ≤ ((1 / 2 : ℝ) ^ (8 * w.length +
            k_eps)) / ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (8 * w.length))) :=
        div_le_div₀ (by positivity) hnum_le hpos_d hdenom_ge
      _ = 2 * ((1 / 2 : ℝ) ^ k_eps) := by
        rw [pow_add]; field_simp [show ((1 / 2 : ℝ) ^ (8 * w.length)) ≠ 0 by positivity]
      _ ≤ ε := hk_eps
  · -- Expected running time `≤ C * 2^{10 * w.length}` for ALL `w`!
    intro w
    obtain ⟨hct, hcr⟩ := palCheckQFA_props w
    obtain ⟨hea, het⟩ := coinExitQFA_props (Γ := Bool) 8 k_eps (by omega) w
    have her : M_exit.rejectProb w = 1 - ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) := by
      have h1 := M_exit.acceptProb_add_rejectProb_eq_one_of_expectedTime_ne_top w
        (ne_of_lt (lt_of_le_of_lt het ENNReal.ofReal_lt_top))
      linarith
    have hq_pos : (0 : ℝ) < ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) := by positivity
    have hdenom_ge : ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) ≤
        1 - palCheckQFA.acceptProb w * M_exit.rejectProb w := by
      have h1 : palCheckQFA.acceptProb w * M_exit.rejectProb w ≤ M_exit.rejectProb w :=
        mul_le_of_le_one_left (M_exit.rejectProb_nonneg w) (palCheckQFA.acceptProb_le_one w)
      linarith
    have hlt : palCheckQFA.acceptProb w * M_exit.rejectProb w < 1 := by linarith
    refine (palCheckQFA.repeatUntilExit_expectedTime_le M_exit w hlt).trans ?_
    have hinv_le : 1 / (1 - palCheckQFA.acceptProb w * M_exit.rejectProb w) ≤
        (2 : ℝ) ^ (8 * w.length + k_eps) := by
      have h1 := one_div_le_one_div_of_le hq_pos hdenom_ge
      have h2 : 1 / ((1 / 2 : ℝ) ^ (8 * w.length + k_eps)) = (2 : ℝ) ^ (8 * w.length + k_eps) := by
        rw [one_div, ← inv_pow]; norm_num
      linarith
    have hround_le :
        palCheckQFA.expectedTime w +
          ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * palCheckQFA.acceptProb w) +
          ENNReal.ofReal (palCheckQFA.acceptProb w) *
            (M_exit.expectedTime w + ENNReal.ofReal (((w.length +
              3 : ℕ) : ℝ) * M_exit.rejectProb w)) ≤
        ENNReal.ofReal ((12 * w.length + k_eps + 11 : ℕ) : ℝ) := by
      have hpa : palCheckQFA.acceptProb w ≤ 1 := palCheckQFA.acceptProb_le_one w
      have hpr : M_exit.rejectProb w ≤ 1 := M_exit.rejectProb_le_one w
      have h1 : ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * palCheckQFA.acceptProb w) ≤
          ENNReal.ofReal ((w.length + 3 : ℕ) : ℝ) :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hpa)
      have h2 : ENNReal.ofReal (palCheckQFA.acceptProb w) *
          (M_exit.expectedTime w + ENNReal.ofReal (((w.length +
            3 : ℕ) : ℝ) * M_exit.rejectProb w)) ≤
          1 * (ENNReal.ofReal ((8 * w.length + k_eps + 2 : ℕ) : ℝ) + ENNReal.ofReal ((w.length +
            3 : ℕ) : ℝ)) :=
        mul_le_mul' (ENNReal.ofReal_le_one.mpr hpa)
          (add_le_add het (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hpr)))
      calc
        _ ≤ ENNReal.ofReal ((2 * w.length + 3 : ℕ) : ℝ) + ENNReal.ofReal ((w.length + 3 : ℕ) : ℝ) +
            (ENNReal.ofReal ((8 * w.length + k_eps + 2 : ℕ) : ℝ) + ENNReal.ofReal ((w.length +
              3 : ℕ) : ℝ)) :=
          add_le_add (add_le_add hct h1) (by simpa using h2)
        _ = ENNReal.ofReal ((12 * w.length + k_eps + 11 : ℕ) : ℝ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; push_cast; ring
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv_le) hround_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Show `2^(8n + k_eps) * (12n + k_eps + 11) ≤ 2^k_eps * (10 k_eps + 40) * 2^(10n)` using `n + 1
    -- ≤ 2^n ≤ 4^n`!
    have hlin : ((12 * w.length + k_eps + 11 : ℕ) : ℝ) ≤
      (10 * (k_eps : ℝ) + 40) * (2 : ℝ) ^ (2 * w.length) := by
      have hpow2 : (w.length : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * w.length) := by
        have h1 : (w.length + 1 : ℕ) ≤ 2 ^ w.length := Nat.succ_le_of_lt Nat.lt_two_pow_self
        have h2 : (2 : ℕ) ^ w.length ≤ 2 ^ (2 * w.length) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h1.trans h2
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * w.length) := one_le_pow₀ (by norm_num)
      push_cast
      nlinarith
    rw [pow_add, mul_comm ((2 : ℝ) ^ (8 * w.length)) ((2 : ℝ) ^ k_eps)]
    calc
      (2 : ℝ) ^ k_eps * (2 : ℝ) ^ (8 * w.length) * ((12 * w.length + k_eps + 11 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ k_eps * (2 : ℝ) ^ (8 * w.length) * ((10 * (k_eps : ℝ) +
            40) * (2 : ℝ) ^ (2 * w.length)) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (2 : ℝ) ^ k_eps * (10 * (k_eps : ℝ) + 40) * (2 : ℝ) ^ (10 * w.length) := by
        rw [show (10 * w.length : ℕ) = 8 * w.length + 2 * w.length by ring, pow_add]; ring

end CslibFrontier.Computability
