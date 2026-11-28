module

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Pauli strings, the swap operator, and computational-basis projectors

This module provides the orthonormal Hermitian `n`-qubit Pauli basis `pauliHerm`, its trace
orthogonality and matrix expansion, the swap-operator Pauli identity
`∑_{a,b} P_{a,b} ⊗ P_{a,b} = 2^n SWAP`, and the computational-basis projector identities in
terms of `Z`-type Pauli strings.

## Main definitions

* `CslibFrontier.Foundations.Quantum.overlapWeight`: number of coordinates where `a i && b i =
  true`.
* `CslibFrontier.Foundations.Quantum.pauliHerm`: Hermitian Pauli string `i^{|a ∩ b|} X^a Z^b`.
* `CslibFrontier.Foundations.Quantum.sympInner`: symplectic inner product `a · b' ⊕ b · a'`.
* `CslibFrontier.Foundations.Quantum.swapMatrix`: swap operator `SWAP |x, y⟩ = |y, x⟩`.

## Main results

* `CslibFrontier.Foundations.Quantum.pauliHerm_isHermitian`, `pauliHerm_mul_self`,
  `trace_pauliHerm_mul`, `pauliHerm_expansion`: orthonormal Hermitian Pauli basis.
* `CslibFrontier.Foundations.Quantum.sum_pauliHerm_kronecker`:
  `∑ a, ∑ b, pauliHerm a b ⊗ₖ pauliHerm a b = 2^n • swapMatrix`.
* `CslibFrontier.Foundations.Quantum.pureState_ket_eq_sum_pauliZPow`,
  `sum_pureState_ket_kronecker`: computational-basis projector expansions in `Z`-type Paulis.
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Bit-string parity and Hermitian Pauli strings -/

/-- The number of coordinates where both `a` and `b` are `true`. -/
def overlapWeight {ι : Type*} [Fintype ι] (a b : ι → Bool) : ℕ :=
  (univ.filter fun i ↦ a i && b i).card

/-- Card formula for `overlapWeight`. -/
theorem overlapWeight_eq {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    overlapWeight a b = (univ.filter fun i ↦ a i && b i).card := by
  unfold overlapWeight; rfl

private theorem sum_signVal_dotProduct_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → Bool) :
    (∑ x : ι → Bool, (signVal (u ⬝ᵥ x) : ℂ)) =
      if u = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  have hs := sum_signVal_dotProduct_mul_signVal_dotProduct u 0
  have hzero : ∀ x : ι → Bool, signVal ((0 : ι → Bool) ⬝ᵥ x) = 1 := fun x ↦ by
    rw [zero_dotProduct]; rfl
  simp_rw [hzero, mul_one] at hs
  have hcast : (∑ x : ι → Bool, (signVal (u ⬝ᵥ x) : ℂ)) =
      ((∑ x : ι → Bool, signVal (u ⬝ᵥ x) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hs]
  split_ifs <;> simp

private theorem parity_overlapWeight_eq_dotProduct {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    ((-1 : ℂ) ^ overlapWeight a b) = (signVal (a ⬝ᵥ b) : ℂ) := by
  classical
  have h : ∀ s : Finset ι,
      ((-1 : ℂ) ^ (s.filter fun i ↦ a i && b i).card) =
        (signVal (∑ i ∈ s, a i * b i) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      simp [h0]
    | insert x s hx ih =>
      rw [Finset.filter_insert, Finset.sum_insert hx]
      have hmul : a x * b x = (a x && b x) := rfl
      have hadd : (a x && b x) + ∑ i ∈ s, a i * b i =
          ((a x && b x) ^^ ∑ i ∈ s, a i * b i) := rfl
      rw [hmul, hadd]
      push_cast [signVal_xor]
      rw [← ih]
      cases hax : a x <;> cases hbx : b x <;> simp [hx, pow_succ, mul_comm]
  simpa [overlapWeight, dotProduct] using h univ

/-- The Hermitian Pauli string `i^{|a ∩ b|} X^a Z^b` on `ι` qubits. -/
noncomputable def pauliHerm {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  (Complex.I ^ overlapWeight a b) • pauliString a b

/-- The symplectic inner product `a · b' ⊕ b · a'` of two Pauli labels. -/
def sympInner {ι : Type*} [Fintype ι] (a b a' b' : ι → Bool) : Bool :=
  (a ⬝ᵥ b') ^^ (b ⬝ᵥ a')

/-- Formula for `sympInner`. -/
theorem sympInner_eq {ι : Type*} [Fintype ι] (a b a' b' : ι → Bool) :
    sympInner a b a' b' = ((a ⬝ᵥ b') ^^ (b ⬝ᵥ a')) := by
  unfold sympInner; rfl

/-- Entrywise formula for `pauliHerm a b`. -/
theorem pauliHerm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (a b y z : ι → Bool) :
    pauliHerm a b y z =
      if z = y + a then Complex.I ^ overlapWeight a b * (signVal (b ⬝ᵥ z) : ℂ) else 0 := by
  simp only [pauliHerm, Matrix.smul_apply, pauliString_apply, smul_eq_mul, mul_ite, mul_zero]

/-- The `(0, 0)` Hermitian Pauli string is the identity matrix. -/
theorem pauliHerm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    pauliHerm (0 : ι → Bool) 0 = 1 := by
  simp only [pauliHerm, overlapWeight, pauliString, pauliXPow_zero, pauliZPow_zero, Matrix.mul_one]
  have h : (univ.filter fun i : ι ↦ (0 : ι → Bool) i && (0 : ι → Bool) i) = ∅ := by
    ext i; simp
  rw [h, card_empty, pow_zero, one_smul]

/-- The `(0, b)` Hermitian Pauli string is `Z^b`. -/
@[simp] theorem pauliHerm_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Bool) :
    pauliHerm (0 : ι → Bool) b = pauliZPow b := by
  simp only [pauliHerm, overlapWeight, pauliString, pauliXPow_zero, Matrix.one_mul]
  have h : (univ.filter fun i : ι ↦ (0 : ι → Bool) i && b i) = ∅ := by
    ext i; simp
  rw [h, card_empty, pow_zero, one_smul]

/-- The `(a, 0)` Hermitian Pauli string is `X^a`. -/
@[simp] theorem pauliHerm_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Bool) :
    pauliHerm a (0 : ι → Bool) = pauliXPow a := by
  simp only [pauliHerm, overlapWeight, pauliString, pauliZPow_zero, Matrix.mul_one]
  have h : (univ.filter fun i : ι ↦ a i && (0 : ι → Bool) i) = ∅ := by
    ext i; simp
  rw [h, card_empty, pow_zero, one_smul]

/-- Every `pauliHerm a b` is Hermitian. -/
theorem pauliHerm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    (pauliHerm a b).IsHermitian := by
  rw [IsHermitian, pauliHerm, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliZPow_isHermitian b).eq, (pauliXPow_isHermitian a).eq, pauliZPow_mul_pauliXPow,
    smul_smul, Complex.star_def, map_pow, Complex.conj_I, neg_eq_neg_one_mul, mul_pow,
    parity_overlapWeight_eq_dotProduct]
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  rw [mul_assoc, mul_comm (Complex.I ^ overlapWeight a b), ← mul_assoc, hsq, one_mul]

/-- Product of two `pauliString`s `X^a Z^b` and `X^{a'} Z^{b'}`. -/
private theorem pauliString_mul_pauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b a' b' : ι → Bool) :
    pauliString a b * pauliString a' b' =
      (signVal (b ⬝ᵥ a') : ℂ) • pauliString (a + a') (b + b') := by
  calc
    pauliString a b * pauliString a' b'
      = pauliXPow a * (pauliZPow b * pauliXPow a') * pauliZPow b' := by
        simp only [pauliString, Matrix.mul_assoc]
    _ = pauliXPow a * ((signVal (a' ⬝ᵥ b) : ℂ) • (pauliXPow a' * pauliZPow b)) * pauliZPow b' := by
        rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (b ⬝ᵥ a') : ℂ) •
          ((pauliXPow a * pauliXPow a') * (pauliZPow b * pauliZPow b')) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, dotProduct_comm a' b]
        simp only [Matrix.mul_assoc]
    _ = (signVal (b ⬝ᵥ a') : ℂ) • pauliString (a + a') (b + b') := by
        rw [pauliXPow_mul, pauliZPow_mul]; rfl

/-- Every `pauliHerm a b` squares to the identity matrix. -/
theorem pauliHerm_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    pauliHerm a b * pauliHerm a b = 1 := by
  rw [pauliHerm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString_mul_pauliString,
    smul_smul, Cslib.BitString.add_self, Cslib.BitString.add_self, pauliString, pauliXPow_zero,
    pauliZPow_zero, Matrix.mul_one, dotProduct_comm]
  have hI : Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a b =
      (-1 : ℂ) ^ overlapWeight a b := by
    rw [← mul_pow, Complex.I_mul_I]
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  rw [hI, parity_overlapWeight_eq_dotProduct, hsq, one_smul]

/-- Every `pauliHerm a b` is unitary. -/
theorem pauliHerm_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    pauliHerm a b ∈ unitaryGroup (ι → Bool) ℂ :=
  (pauliHerm_isHermitian a b).mem_unitaryGroup_of_mul_self (pauliHerm_mul_self a b)

/-- Commutation relation for Hermitian Pauli strings via the symplectic inner product. -/
theorem pauliHerm_commute_law {ι : Type*} [Fintype ι] [DecidableEq ι] (a b a' b' : ι → Bool) :
    pauliHerm a b * pauliHerm a' b' =
      (signVal (sympInner a b a' b') : ℂ) • (pauliHerm a' b' * pauliHerm a b) := by
  have h1 := pauliString_mul_pauliString a b a' b'
  have h2 := pauliString_mul_pauliString a' b' a b
  rw [add_comm a' a, add_comm b' b, dotProduct_comm b' a] at h2
  simp only [pauliHerm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, h2, sympInner]
  push_cast [signVal_xor]
  have hsq : (signVal (a ⬝ᵥ b') : ℂ) * (signVal (a ⬝ᵥ b') : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b')
  congr 1
  linear_combination (Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a' b' *
    (signVal (b ⬝ᵥ a') : ℂ)) * hsq.symm

/-- Product of two Hermitian Pauli strings is a unit scalar multiple of
`pauliHerm (a + a') (b + b')`. -/
theorem pauliHerm_mul_eq_phase {ι : Type*} [Fintype ι] [DecidableEq ι] (a b a' b' : ι → Bool) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pauliHerm a b * pauliHerm a' b' = c • pauliHerm (a + a') (b + b') := by
  let w := Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a' b' *
    (signVal (b ⬝ᵥ a') : ℂ) * (-Complex.I) ^ overlapWeight (a + a') (b + b')
  refine ⟨w, ?_, ?_⟩
  · simp [w]
  · simp only [pauliHerm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliString_mul_pauliString, w]
    congr 1
    have hinv : (-Complex.I) ^ overlapWeight (a + a') (b + b') *
        Complex.I ^ overlapWeight (a + a') (b + b') = 1 := by
      rw [← mul_pow]; simp
    linear_combination (Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a' b' *
      (signVal (b ⬝ᵥ a') : ℂ)) * hinv.symm

/-- Trace of a Hermitian Pauli string. -/
theorem trace_pauliHerm {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    (pauliHerm a b).trace = if a = 0 ∧ b = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    rw [pauliHerm_zero_left]
    by_cases hb : b = 0
    · subst hb; simp [pauliZPow_zero]
    · simp only [true_and, hb, ↓reduceIte]
      rw [Matrix.trace]
      have hdiag : ∀ x : ι → Bool, pauliZPow b x x = (signVal (b ⬝ᵥ x) : ℂ) := fun x ↦ by
        simp [pauliZPow_apply]
      simp only [Matrix.diag_apply, hdiag, sum_signVal_dotProduct_zero, hb, ↓reduceIte]
  · simp only [ha, false_and, ↓reduceIte]
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [Matrix.diag_apply, pauliHerm_apply]
    have hne : x ≠ x + a := by
      intro h
      apply ha
      have h' := congrArg (x + ·) h
      rw [← add_assoc, Cslib.BitString.add_self, zero_add] at h'
      exact h'.symm
    simp [hne]

/-- Trace orthogonality of Hermitian Pauli strings. -/
theorem trace_pauliHerm_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b a' b' : ι → Bool) :
    (pauliHerm a b * pauliHerm a' b').trace =
      if a = a' ∧ b = b' then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩
    simp [pauliHerm_mul_self]
  · obtain ⟨c, _, hc⟩ := pauliHerm_mul_eq_phase a b a' b'
    rw [hc, trace_smul, trace_pauliHerm]
    have hne : ¬ (a + a' = 0 ∧ b + b' = 0) := by
      rintro ⟨ha, hb⟩
      apply h
      refine ⟨?_, ?_⟩
      · have h' := congrArg (· + a') ha
        rw [add_assoc, Cslib.BitString.add_self, add_zero, zero_add] at h'
        exact h'
      · have h' := congrArg (· + b') hb
        rw [add_assoc, Cslib.BitString.add_self, add_zero, zero_add] at h'
        exact h'
    simp [h, hne]

/-- Expanding any matrix on `ι` qubits in the Hermitian Pauli basis. -/
theorem pauliHerm_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℂ) :
    M = ((2 ^ Fintype.card ι : ℂ)⁻¹) •
      ∑ a : ι → Bool, ∑ b : ι → Bool, (pauliHerm a b * M).trace • pauliHerm a b := by
  ext y z
  have h1 : ∀ a b : ι → Bool,
      ((pauliHerm a b * M).trace • pauliHerm a b) y z =
        if z = y + a then
          ∑ w : ι → Bool, (signVal (b ⬝ᵥ (w + z)) : ℂ) * M (w + a) w
        else 0 := by
    intro a b
    rw [Matrix.smul_apply, smul_eq_mul, pauliHerm_apply]
    split_ifs with hz
    · subst hz
      rw [Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply,
        Finset.sum_eq_single (w + a) (fun u _ hu ↦ by simp [pauliHerm_apply, hu]) (by simp),
        pauliHerm_apply]
      simp only [↓reduceIte]
      have hI : Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a b =
          (signVal (a ⬝ᵥ b) : ℂ) := by
        rw [← mul_pow, Complex.I_mul_I, parity_overlapWeight_eq_dotProduct]
      have hsign : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (b ⬝ᵥ (w + a)) : ℂ) *
          (signVal (b ⬝ᵥ (y + a)) : ℂ) = (signVal (b ⬝ᵥ (w + (y + a))) : ℂ) := by
        have e1 : b ⬝ᵥ (w + a) = (b ⬝ᵥ w ^^ a ⬝ᵥ b) := by
          rw [dotProduct_add, dotProduct_comm b a]; rfl
        have e2 : b ⬝ᵥ (y + a) = (b ⬝ᵥ y ^^ a ⬝ᵥ b) := by
          rw [dotProduct_add, dotProduct_comm b a]; rfl
        have e3 : b ⬝ᵥ (w + (y + a)) = ((b ⬝ᵥ w ^^ b ⬝ᵥ y) ^^ a ⬝ᵥ b) := by
          rw [dotProduct_add, dotProduct_add, dotProduct_comm b a]
          cases (b ⬝ᵥ w) <;> cases (b ⬝ᵥ y) <;> cases (a ⬝ᵥ b) <;> rfl
        rw [e1, e2, e3]
        push_cast [signVal_xor]
        have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
          exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
        linear_combination
          ((signVal (b ⬝ᵥ w) : ℂ) * (signVal (b ⬝ᵥ y) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ)) * hsq
      calc
        Complex.I ^ overlapWeight a b * (signVal (b ⬝ᵥ (w + a)) : ℂ) * M (w + a) w *
            (Complex.I ^ overlapWeight a b * (signVal (b ⬝ᵥ (y + a)) : ℂ))
          = ((Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a b) *
              (signVal (b ⬝ᵥ (w + a)) : ℂ) * (signVal (b ⬝ᵥ (y + a)) : ℂ)) * M (w + a) w := by
            ring
        _ = (signVal (b ⬝ᵥ (w + (y + a))) : ℂ) * M (w + a) w := by rw [hI, hsign]
    · simp
  simp only [Matrix.smul_apply, Matrix.sum_apply, h1, smul_eq_mul]
  rw [Finset.sum_eq_single (y + z)]
  · have hyz : z = y + (y + z) := by rw [← add_assoc, Cslib.BitString.add_self, zero_add]
    have hif : ∀ b : ι → Bool,
        (if z = y + (y + z) then
          ∑ w : ι → Bool, (signVal (b ⬝ᵥ (w + z)) : ℂ) * M (w + (y + z)) w else 0) =
        ∑ w : ι → Bool, (signVal (b ⬝ᵥ (w + z)) : ℂ) * M (w + (y + z)) w :=
      fun _ ↦ ite_eq_left hyz
    simp_rw [hif]
    rw [Finset.sum_comm]
    have hinner : ∀ w : ι → Bool,
        (∑ b : ι → Bool, (signVal (b ⬝ᵥ (w + z)) : ℂ) * M (w + (y + z)) w) =
          if w = z then (2 ^ Fintype.card ι : ℂ) * M y z else 0 := by
      intro w
      rw [← Finset.sum_mul]
      have hcomm : (∑ b : ι → Bool, (signVal (b ⬝ᵥ (w + z)) : ℂ)) =
          ∑ b : ι → Bool, (signVal ((w + z) ⬝ᵥ b) : ℂ) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [dotProduct_comm]
      rw [hcomm, sum_signVal_dotProduct_zero (ι := ι)]
      have heq : (w + z = 0) ↔ (w = z) := by
        constructor
        · intro h0
          have h' := congrArg (· + z) h0
          rw [add_assoc, Cslib.BitString.add_self, add_zero, zero_add] at h'
          exact h'
        · rintro rfl; exact Cslib.BitString.add_self w
      simp only [heq]
      split_ifs with hwz
      · subst hwz
        have hadd : w + (y + w) = y := by
          rw [add_comm y w, ← add_assoc, Cslib.BitString.add_self, zero_add]
        rw [hadd]
      · simp
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hne : (2 ^ Fintype.card ι : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : z ≠ y + a := by
      intro hz
      apply ha
      have h' := congrArg (y + ·) hz
      rw [← add_assoc, Cslib.BitString.add_self, zero_add] at h'
      exact h'.symm
    simp [hne]
  · simp

/-- Uniqueness of Hermitian Pauli labels up to nonzero scalar multiples. -/
theorem pauliHerm_eq_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b a' b' : ι → Bool} {c : ℂ} (hc : c ≠ 0) :
    pauliHerm a b = c • pauliHerm a' b' → a = a' ∧ b = b' := by
  intro h
  have htr : (pauliHerm a b * pauliHerm a' b').trace = c * (2 ^ Fintype.card ι : ℂ) := by
    rw [h, Matrix.smul_mul, trace_smul, pauliHerm_mul_self, trace_one, smul_eq_mul,
      Fintype.card_pi]
    simp
  rw [trace_pauliHerm_mul] at htr
  by_contra hne
  rw [ite_eq_right_iff.mpr (fun hm ↦ (hne hm).elim)] at htr
  have h2 : (2 ^ Fintype.card ι : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hc h2 htr.symm

/-- If `pauliHerm a b` equals `(signVal s : ℂ) • pauliHerm a' b'`, then `s = false`, `a = a'`,
and `b = b'`. -/
theorem pauliHerm_eq_sign_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b a' b' : ι → Bool} {s : Bool}
    (h : pauliHerm a b = (signVal s : ℂ) • pauliHerm a' b') :
    s = false ∧ a = a' ∧ b = b' := by
  have hne : (signVal s : ℂ) ≠ 0 := by cases s <;> norm_num
  obtain ⟨rfl, rfl⟩ := pauliHerm_eq_smul_iff hne h
  refine ⟨?_, rfl, rfl⟩
  have htr : (pauliHerm a b * pauliHerm a b).trace =
      (signVal s : ℂ) * (pauliHerm a b * pauliHerm a b).trace := by
    calc
      (pauliHerm a b * pauliHerm a b).trace
        = (((signVal s : ℂ) • pauliHerm a b) * pauliHerm a b).trace := by rw [← h]
      _ = (signVal s : ℂ) * (pauliHerm a b * pauliHerm a b).trace := by
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [pauliHerm_mul_self, trace_one, Fintype.card_pi] at htr
  simp only [Fintype.card_bool, prod_const, card_univ, Nat.cast_pow, Nat.cast_ofNat] at htr
  have h2 : (2 ^ Fintype.card ι : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs1 : (signVal s : ℂ) = 1 := by
    have hmul : (1 : ℂ) * (2 ^ Fintype.card ι : ℂ) =
        (signVal s : ℂ) * (2 ^ Fintype.card ι : ℂ) := by
      simpa using htr
    exact (mul_right_cancel₀ h2 hmul).symm
  cases s with
  | false => rfl
  | true =>
    simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at hs1
    norm_num at hs1

/-! ### The swap operator and computational-basis projector expansions -/

/-- The swap matrix `SWAP |x, y⟩ = |y, x⟩` on `ι × ι`. -/
def swapMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Entrywise formula for `swapMatrix`. -/
theorem swapMatrix_apply {ι : Type*} [DecidableEq ι] (p q : ι × ι) :
    swapMatrix ι p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  unfold swapMatrix; rfl

/-- `swapMatrix` is Hermitian. -/
theorem swapMatrix_isHermitian (ι : Type*) [DecidableEq ι] : (swapMatrix ι).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjTranspose_apply, swapMatrix_apply]
  by_cases h : c = b ∧ d = a
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (a = d ∧ b = c) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

/-- `swapMatrix` squares to the identity. -/
theorem swapMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    swapMatrix ι * swapMatrix ι = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [swapMatrix_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · by_cases h : a = c ∧ b = d
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (b = d ∧ a = c) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
        simp [h, h']
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [Ne.symm hy]
  · simp

/-- `swapMatrix` commutes with `A ⊗ₖ A` for every matrix `A`. -/
theorem swapMatrix_mul_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    swapMatrix ι * (A ⊗ₖ A) = (A ⊗ₖ A) * swapMatrix ι := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, swapMatrix_apply, kroneckerMap_apply]
  have hlhs : ∑ x : ι, ∑ y : ι, (if a = y ∧ b = x then (1 : ℂ) else 0) * (A x c * A y d) =
      A b c * A a d := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
    · simp
  have hrhs : ∑ x : ι, ∑ y : ι, (A a x * A b y) * (if x = d ∧ y = c then (1 : ℂ) else 0) =
      A a d * A b c := by
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · simp
  rw [hlhs, hrhs, mul_comm]

/-- Trace of `swapMatrix` is the dimension `|ι|`. -/
theorem trace_swapMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (swapMatrix ι).trace = (Fintype.card ι : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hrow : ∀ x : ι, ∑ y : ι, swapMatrix ι (x, y) (x, y) = 1 := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp [swapMatrix_apply]
    · intro y _ hy; simp [swapMatrix_apply, Ne.symm hy]
    · simp
  simp only [Matrix.diag_apply, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Trace of `swapMatrix * (A ⊗ₖ B)` equals `(A * B).trace`. -/
theorem trace_swapMatrix_mul_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (swapMatrix ι * (A ⊗ₖ B)).trace = (A * B).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [swapMatrix_apply, kroneckerMap_apply]
    · intro y _ hy; simp [swapMatrix_apply, Ne.symm hy]
    · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ by simp [swapMatrix_apply, Ne.symm hx]
  · simp

/-- `∑_{a,b} pauliHerm a b ⊗ₖ pauliHerm a b = 2^n • swapMatrix`. -/
theorem sum_pauliHerm_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ a : ι → Bool, ∑ b : ι → Bool, pauliHerm a b ⊗ₖ pauliHerm a b =
      (2 ^ Fintype.card ι : ℂ) • swapMatrix (ι → Bool) := by
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, swapMatrix_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hterm : ∀ a b : ι → Bool,
      pauliHerm a b y₁ z₁ * pauliHerm a b y₂ z₂ =
        if z₁ = y₁ + a ∧ z₂ = y₂ + a then (signVal (b ⬝ᵥ (a + (z₁ + z₂))) : ℂ) else 0 := by
    intro a b
    rw [pauliHerm_apply, pauliHerm_apply]
    by_cases h : z₁ = y₁ + a ∧ z₂ = y₂ + a
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte]
      have hI : Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a b =
          (signVal (a ⬝ᵥ b) : ℂ) := by
        rw [← mul_pow, Complex.I_mul_I, parity_overlapWeight_eq_dotProduct]
      have he : b ⬝ᵥ (a + ((y₁ + a) + (y₂ + a))) =
          ((a ⬝ᵥ b ^^ b ⬝ᵥ (y₁ + a)) ^^ b ⬝ᵥ (y₂ + a)) := by
        rw [dotProduct_add, dotProduct_add, dotProduct_comm b a]
        cases (a ⬝ᵥ b) <;> cases (b ⬝ᵥ (y₁ + a)) <;> cases (b ⬝ᵥ (y₂ + a)) <;> rfl
      rw [he]
      push_cast [signVal_xor]
      calc
        Complex.I ^ overlapWeight a b * (signVal (b ⬝ᵥ (y₁ + a)) : ℂ) *
            (Complex.I ^ overlapWeight a b * (signVal (b ⬝ᵥ (y₂ + a)) : ℂ))
          = (Complex.I ^ overlapWeight a b * Complex.I ^ overlapWeight a b) *
              (signVal (b ⬝ᵥ (y₁ + a)) : ℂ) * (signVal (b ⬝ᵥ (y₂ + a)) : ℂ) := by ring
        _ = (signVal (a ⬝ᵥ b) : ℂ) * (signVal (b ⬝ᵥ (y₁ + a)) : ℂ) *
              (signVal (b ⬝ᵥ (y₂ + a)) : ℂ) := by rw [hI]
    · simp only [h, ↓reduceIte]
      by_cases h1 : z₁ = y₁ + a
      · have h2 : z₂ ≠ y₂ + a := fun h2 ↦ h ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  simp only [hterm]
  rw [Finset.sum_eq_single (y₁ + z₁)]
  · have h1 : z₁ = y₁ + (y₁ + z₁) := by rw [← add_assoc, Cslib.BitString.add_self, zero_add]
    by_cases h2 : z₂ = y₂ + (y₁ + z₁)
    · have hcond : z₁ = y₁ + (y₁ + z₁) ∧ z₂ = y₂ + (y₁ + z₁) := ⟨h1, h2⟩
      have hif : ∀ b : ι → Bool,
          (if z₁ = y₁ + (y₁ + z₁) ∧ z₂ = y₂ + (y₁ + z₁) then
            (signVal (b ⬝ᵥ ((y₁ + z₁) + (z₁ + z₂))) : ℂ) else 0) =
          (signVal (b ⬝ᵥ ((y₁ + z₁) + (z₁ + z₂))) : ℂ) :=
        fun _ ↦ ite_eq_left hcond
      simp_rw [hif]
      have harg : (y₁ + z₁) + (z₁ + z₂) = y₁ + z₂ := by
        rw [add_assoc, ← add_assoc z₁ z₁, Cslib.BitString.add_self, zero_add]
      rw [harg]
      have hcomm : (∑ b : ι → Bool, (signVal (b ⬝ᵥ (y₁ + z₂)) : ℂ)) =
          ∑ b : ι → Bool, (signVal ((y₁ + z₂) ⬝ᵥ b) : ℂ) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [dotProduct_comm]
      have heq : (y₁ + z₂ = 0) ↔ (y₁ = z₂) := by
        constructor
        · intro h0
          have h' := congrArg (· + z₂) h0
          rw [add_assoc, Cslib.BitString.add_self, add_zero, zero_add] at h'
          exact h'
        · rintro rfl; exact Cslib.BitString.add_self y₁
      rw [hcomm, sum_signVal_dotProduct_zero (ι := ι)]
      simp only [heq]
      by_cases hyz : y₁ = z₂
      · subst hyz
        have hy2 : y₂ = z₁ := by
          calc
            y₂ = y₂ + ((y₁ + z₁) + (y₁ + z₁)) := by rw [Cslib.BitString.add_self, add_zero]
            _ = (y₂ + (y₁ + z₁)) + (y₁ + z₁) := by rw [← add_assoc]
            _ = y₁ + (y₁ + z₁) := by rw [← h2]
            _ = z₁ := by rw [← add_assoc, Cslib.BitString.add_self, zero_add]
        simp [hy2]
      · simp [hyz]
    · have hcond : ¬ (z₁ = y₁ + (y₁ + z₁) ∧ z₂ = y₂ + (y₁ + z₁)) := fun h ↦ h2 h.2
      have hif : ∀ b : ι → Bool,
          (if z₁ = y₁ + (y₁ + z₁) ∧ z₂ = y₂ + (y₁ + z₁) then
            (signVal (b ⬝ᵥ ((y₁ + z₁) + (z₁ + z₂))) : ℂ) else 0) = 0 :=
        fun _ ↦ ite_eq_right hcond
      simp_rw [hif, Finset.sum_const_zero]
      have hne : ¬ (y₁ = z₂ ∧ y₂ = z₁) := by
        rintro ⟨h12, h21⟩
        apply h2
        rw [← h12, ← h21, add_comm y₁ y₂, ← add_assoc, Cslib.BitString.add_self, zero_add]
      simp [hne]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : z₁ ≠ y₁ + a := by
      intro hz
      apply ha
      have h' := congrArg (y₁ + ·) hz
      rw [← add_assoc, Cslib.BitString.add_self, zero_add] at h'
      exact h'.symm
    simp [hne]
  · simp

/-- Expansion of a computational basis projector `|x⟩⟨x|` in `Z`-type Paulis. -/
theorem pureState_ket_eq_sum_pauliZPow {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    pureState (ket x) =
      ((2 ^ Fintype.card ι : ℂ)⁻¹) • ∑ s : ι → Bool, (signVal (s ⬝ᵥ x) : ℂ) • pauliZPow s := by
  ext y z
  simp only [pureState_apply, ket_apply, Matrix.smul_apply, Matrix.sum_apply, pauliZPow_apply,
    smul_eq_mul, mul_ite, mul_zero]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte]
    have hprod : ∀ s : ι → Bool,
        (signVal (s ⬝ᵥ x) : ℂ) * (signVal (s ⬝ᵥ y) : ℂ) = (signVal ((x + y) ⬝ᵥ s) : ℂ) := by
      intro s
      have he : (x + y) ⬝ᵥ s = (s ⬝ᵥ x ^^ s ⬝ᵥ y) := by
        rw [add_dotProduct, dotProduct_comm x s, dotProduct_comm y s]; rfl
      rw [he]; push_cast [signVal_xor]; rfl
    simp_rw [hprod]
    rw [sum_signVal_dotProduct_zero (ι := ι)]
    have heq : (x + y = 0) ↔ (y = x) := by
      constructor
      · intro h0
        have h' := congrArg (· + y) h0
        rw [add_assoc, Cslib.BitString.add_self, add_zero, zero_add] at h'
        exact h'.symm
      · rintro rfl; exact Cslib.BitString.add_self y
    simp only [heq]
    have h2 : (2 ^ Fintype.card ι : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, star_one, mul_one]
      exact (inv_mul_cancel₀ h2).symm
    · simp [hyx]
  · simp only [hyz, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    by_cases hyx : y = x
    · subst hyx; simp [Ne.symm hyz]
    · simp [hyx]

/-- Identity `∑_x |x⟩⟨x| ⊗ |x⟩⟨x| = 2^{-|ι|} ∑_s Z(s) ⊗ Z(s)`. -/
theorem sum_pureState_ket_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ x : ι → Bool, pureState (ket x) ⊗ₖ pureState (ket x) =
      ((2 ^ Fintype.card ι : ℂ)⁻¹) • ∑ s : ι → Bool, pauliZPow s ⊗ₖ pauliZPow s := by
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, pureState_apply, ket_apply, Matrix.smul_apply,
    pauliZPow_apply, smul_eq_mul]
  by_cases h1 : y₁ = z₁
  · subst h1
    by_cases h2 : y₂ = z₂
    · subst h2
      simp only [↓reduceIte]
      have hlhs : (∑ x : ι → Bool,
          (if y₁ = x then (1 : ℂ) else 0) * star (if y₁ = x then (1 : ℂ) else 0) *
            ((if y₂ = x then (1 : ℂ) else 0) * star (if y₂ = x then (1 : ℂ) else 0))) =
          if y₁ = y₂ then 1 else 0 := by
        rw [Finset.sum_eq_single y₁]
        · by_cases h12 : y₁ = y₂
          · subst h12; simp
          · simp [h12, Ne.symm h12]
        · intro x _ hx; simp [Ne.symm hx]
        · simp
      have hprod : ∀ s : ι → Bool,
          (signVal (s ⬝ᵥ y₁) : ℂ) * (signVal (s ⬝ᵥ y₂) : ℂ) = (signVal ((y₁ + y₂) ⬝ᵥ s) : ℂ) := by
        intro s
        have he : (y₁ + y₂) ⬝ᵥ s = (s ⬝ᵥ y₁ ^^ s ⬝ᵥ y₂) := by
          rw [add_dotProduct, dotProduct_comm y₁ s, dotProduct_comm y₂ s]; rfl
        rw [he]; push_cast [signVal_xor]; rfl
      have heq : (y₁ + y₂ = 0) ↔ (y₁ = y₂) := by
        constructor
        · intro h0
          have h' := congrArg (· + y₂) h0
          rw [add_assoc, Cslib.BitString.add_self, add_zero, zero_add] at h'
          exact h'
        · rintro rfl; exact Cslib.BitString.add_self y₁
      rw [hlhs]
      simp_rw [hprod]
      rw [sum_signVal_dotProduct_zero (ι := ι)]
      simp only [heq]
      by_cases h12 : y₁ = y₂
      · simp [h12]
      · simp [h12]
    · simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hy2x : y₂ = x
      · subst hy2x; simp [Ne.symm h2]
      · simp [hy2x]
  · simp only [h1, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hy1x : y₁ = x
    · subst hy1x; simp [Ne.symm h1]
    · simp [hy1x]

end CslibFrontier.Foundations.Quantum
