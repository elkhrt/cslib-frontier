module

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Classical, Quantum, and Non-Signaling Random Access Codes

This module defines classical random access codes with shared randomness, quantum random access
codes (density-matrix encodings decoded by two-outcome POVMs), and causal Popescu–Rohrlich box
random access codes for evaluating Boolean functions on injective index tuples of an `n`-bit
string.

## Main definitions

- `CslibFrontier.Quantum.RACProbSpace`: finite probability spaces with real-valued expectation.
- `CslibFrontier.Quantum.IsClassicalRACSR`: `n ↦ m` classical random access codes with shared
  randomness achieving worst-case recovery probability at least `p`.
- `CslibFrontier.Quantum.IsQuantumRACPR`: `n ↦ m` quantum random access codes (density-matrix
  encodings and two-outcome POVM decoders) achieving worst-case recovery probability at least `p`.
- `CslibFrontier.Quantum.PRBoxProtocol`, `CslibFrontier.Quantum.IsPRBoxFuncRAC`: causal `N`-box
  Popescu–Rohrlich protocols and one-way `n ↦ m` function random access codes.
- `CslibFrontier.Quantum.blochObs`, `CslibFrontier.Quantum.blochDensity`: single-qubit
  Bloch-sphere observables and density matrices.

## Main results

- `CslibFrontier.Quantum.twoToOneQRAC`: explicit `2 ↦ 1` single-qubit quantum random access code
  achieving success probability `1 / 2 + 1 / (2 √2)`.
- `CslibFrontier.Quantum.threeToOneQRAC`: explicit `3 ↦ 1` single-qubit quantum random access code
  achieving success probability `1 / 2 + 1 / (2 √3)`.
- `CslibFrontier.Quantum.prBoxFuncRAC_exact`: exact `n ↦ 1` evaluation of any `k`-ary Boolean
  function with probability `1` using a causal pyramid of Popescu–Rohrlich boxes and one bit of
  classical communication.
-/

public section

open Finset BigOperators
open scoped Matrix MatrixOrder ComplexOrder

namespace CslibFrontier.Quantum

/-- Finite probability space with real-valued expectation. -/
structure RACProbSpace where
  /-- Finite sample space. -/
  Carrier : Type
  /-- Finiteness of the sample space. -/
  instFintype : Fintype Carrier
  /-- Probability mass function on `Carrier`. -/
  pmf : PMF Carrier

attribute [instance] RACProbSpace.instFintype

/-- Expectation of a real-valued random variable on `P : RACProbSpace`. -/
noncomputable def RACProbSpace.expect (P : RACProbSpace) (g : P.Carrier → ℝ) : ℝ :=
  ∑ r : P.Carrier, (P.pmf r).toReal * g r

/-- Deterministic one-point probability space on `Unit`. -/
@[expose] noncomputable def RACProbSpace.point : RACProbSpace where
  Carrier := Unit
  instFintype := inferInstance
  pmf := PMF.pure ()

theorem RACProbSpace.expect_point (g : Unit → ℝ) : RACProbSpace.point.expect g = g () := by
  unfold RACProbSpace.expect RACProbSpace.point
  simp [PMF.pure_apply]

/-- Uniform probability space on a nonempty finite type. -/
@[expose] noncomputable def RACProbSpace.uniform (α : Type) [Fintype α] [Nonempty α] :
    RACProbSpace where
  Carrier := α
  instFintype := inferInstance
  pmf := PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

theorem RACProbSpace.expect_uniform (α : Type) [Fintype α] [Nonempty α] (g : α → ℝ) :
    (RACProbSpace.uniform α).expect g = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a := by
  unfold RACProbSpace.expect RACProbSpace.uniform
  change ∑ a : α, ((Fintype.card α : ENNReal)⁻¹).toReal * g a = _
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]

/-- An `n ↦ m` classical random access code with shared randomness achieving worst-case
single-bit recovery probability at least `p`. -/
def IsClassicalRACSR (n m : ℕ) (p : ℝ) : Prop :=
  ∃ (P : RACProbSpace)
    (E : (Fin n → Bool) → P.Carrier → (Fin m → Bool))
    (D : Fin n → (Fin m → Bool) → P.Carrier → Bool),
    ∀ (i : Fin n) (x : Fin n → Bool),
      p ≤ P.expect fun r ↦ if D i (E x r) r = x i then (1 : ℝ) else 0

/-- An `n ↦ m` quantum random access code (mixed-state encoding, POVM decoding) achieving
worst-case single-bit recovery probability at least `p`. -/
def IsQuantumRACPR (n m : ℕ) (p : ℝ) : Prop :=
  ∃ (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
    (∀ x, Cslib.Quantum.IsDensityMatrix (ρ x)) ∧
    ∃ (M : Fin n → Cslib.Quantum.POVM Bool (Fin m → Bool)),
      ∀ (i : Fin n) (x : Fin n → Bool),
        p ≤ (M i).densityProb (ρ x) (x i)

/-- Single-qubit Pauli `X` matrix on `Fin 1 → Bool`. -/
private def pauliX : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun a b ↦ if a 0 ≠ b 0 then 1 else 0

/-- Single-qubit Pauli `Y` matrix on `Fin 1 → Bool`. -/
private def pauliY : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun a b ↦ if a 0 = b 0 then 0 else if a 0 = false then -Complex.I else Complex.I

/-- Single-qubit Pauli `Z` matrix on `Fin 1 → Bool`. -/
private def pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun a b ↦ if a 0 = b 0 then (Cslib.BitString.signVal (a 0) : ℂ) else 0

/-- Bloch observable `v₀ X + v₁ Y + v₂ Z` on one qubit (`Fin 1 → Bool`). -/
noncomputable def blochObs (v : Fin 3 → ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ

theorem blochObs_isHermitian (v : Fin 3 → ℝ) : (blochObs v).IsHermitian := by
  ext a b
  have ha : a = fun _ ↦ a 0 := funext fun j ↦ by rw [Subsingleton.elim j 0]
  have hb : b = fun _ ↦ b 0 := funext fun j ↦ by rw [Subsingleton.elim j 0]
  dsimp only [blochObs, pauliX, pauliY, pauliZ]
  cases ha0 : a 0 <;> cases hb0 : b 0 <;>
    simp [Matrix.conjTranspose_apply, Cslib.BitString.signVal, ha0, hb0]

theorem blochObs_mul_self (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    blochObs v * blochObs v = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ c : Fin 1 → Bool, f c = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun x _ ↦ x
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun j ↦ by rw [Subsingleton.elim j 0] }
    rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]; rfl
  rw [hsum]
  have hvc : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hv
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hab : (a = b) ↔ (a 0 = b 0) :=
    ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h⟩
  dsimp only [blochObs, pauliX, pauliY, pauliZ]
  cases ha0 : a 0 <;> cases hb0 : b 0
  · have hEq : a = b := hab.mpr (by rw [ha0, hb0])
    rw [hEq, Matrix.one_apply_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hb0,
      Cslib.BitString.signVal, smul_eq_mul]
    norm_num
    linear_combination hvc - (v 1 : ℂ) ^ 2 * hI
  · have hNe : a ≠ b := by
      intro h; have h0 := hab.mp h; rw [ha0, hb0] at h0; exact Bool.noConfusion h0
    rw [Matrix.one_apply_ne hNe]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, ha0, hb0,
      Cslib.BitString.signVal, smul_eq_mul]
    norm_num; ring
  · have hNe : a ≠ b := by
      intro h; have h0 := hab.mp h; rw [ha0, hb0] at h0; exact Bool.noConfusion h0
    rw [Matrix.one_apply_ne hNe]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, ha0, hb0,
      Cslib.BitString.signVal, smul_eq_mul]
    norm_num; ring
  · have hEq : a = b := hab.mpr (by rw [ha0, hb0])
    rw [hEq, Matrix.one_apply_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hb0,
      Cslib.BitString.signVal, smul_eq_mul]
    norm_num
    linear_combination hvc - (v 1 : ℂ) ^ 2 * hI

private lemma blochObs_trace (v : Fin 3 → ℝ) : (blochObs v).trace = 0 := by
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ c : Fin 1 → Bool, f c = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun x _ ↦ x
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun j ↦ by rw [Subsingleton.elim j 0] }
    rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]; rfl
  rw [Matrix.trace, hsum]
  simp [blochObs, pauliX, pauliY, pauliZ, Cslib.BitString.signVal]

private lemma trace_blochObs_mul (u v : Fin 3 → ℝ) :
    (blochObs u * blochObs v).trace = 2 * ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2 : ℝ) : ℂ) := by
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ c : Fin 1 → Bool, f c = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun x _ ↦ x
        invFun := fun g ↦ g 0
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun j ↦ by rw [Subsingleton.elim j 0] }
    rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]; rfl
  rw [Matrix.trace, hsum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hsum, blochObs, pauliX, pauliY, pauliZ,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Cslib.BitString.signVal, smul_eq_mul]
  norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -2 * (u 1 : ℂ) * (v 1 : ℂ) * hI

/-- Single-qubit Bloch density matrix `ρ(u) = (1 + u · σ) / 2`. -/
noncomputable def blochDensity (u : Fin 3 → ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (2⁻¹ : ℂ) • (1 + blochObs u)

theorem isDensityMatrix_blochDensity {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    Cslib.Quantum.IsDensityMatrix (blochDensity u) := by
  constructor
  · have hsq : (blochDensity u)ᴴ * blochDensity u = blochDensity u := by
      dsimp only [blochDensity]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        (blochObs_isHermitian u).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, blochObs_mul_self u hu]
      have h2 : (star (2⁻¹ : ℂ) * (2⁻¹ : ℂ)) = (4⁻¹ : ℂ) := by norm_num
      rw [h2]
      ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (blochDensity u)
  · dsimp only [blochDensity]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, blochObs_trace, add_zero]
    simp [Fintype.card_bool]

/-- Born probability for measuring Bloch density matrix `ρ(u)` with Bloch observable `v · σ`. -/
theorem blochDensity_prob_eq {u v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (b : Bool) :
    (Cslib.Quantum.POVM.ofObservable (blochObs v) (blochObs_isHermitian v)
      (blochObs_mul_self v hv)).densityProb (blochDensity u) b =
      1 / 2 + (Cslib.BitString.signVal b / 2) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
  dsimp only [Cslib.Quantum.POVM.densityProb]
  rw [Cslib.Quantum.POVM.ofObservable_effect]
  have heff : (bif b then (2⁻¹ : ℂ) • (1 - blochObs v) else (2⁻¹ : ℂ) • (1 + blochObs v)) =
      (2⁻¹ : ℂ) • (1 + (Cslib.BitString.signVal b : ℂ) • blochObs v) := by
    cases b <;> simp [Cslib.BitString.signVal, sub_eq_add_neg]
  rw [heff]
  dsimp only [blochDensity]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, blochObs_trace, zero_add,
    trace_blochObs_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin,
    smul_eq_mul]
  norm_num; ring

/-- Explicit `2 ↦ 1` single-qubit quantum random access code achieving worst-case recovery
probability `1 / 2 + 1 / (2 √2)`. -/
theorem twoToOneQRAC : IsQuantumRACPR 2 1 (1 / 2 + 1 / (2 * Real.sqrt 2)) := by
  let u : (Fin 2 → Bool) → Fin 3 → ℝ := fun x i ↦
    if i = 0 then Cslib.BitString.signVal (x 0) / Real.sqrt 2
    else if i = 1 then Cslib.BitString.signVal (x 1) / Real.sqrt 2
    else 0
  have hu : ∀ x, u x 0 ^ 2 + u x 1 ^ 2 + u x 2 ^ 2 = 1 := fun x ↦ by
    dsimp only [u]
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      div_pow, Real.sq_sqrt zero_le_two]
    rw [sq (Cslib.BitString.signVal (x 0)), sq (Cslib.BitString.signVal (x 1)),
      Cslib.BitString.signVal_mul_self, Cslib.BitString.signVal_mul_self]
    norm_num
  let v : Fin 2 → Fin 3 → ℝ := fun idx i ↦
    if idx = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
  have hv : ∀ idx, v idx 0 ^ 2 + v idx 1 ^ 2 + v idx 2 ^ 2 = 1 := fun idx ↦ by
    fin_cases idx <;> simp [v]
  refine ⟨fun x ↦ blochDensity (u x), fun x ↦ isDensityMatrix_blochDensity (hu x),
    fun idx ↦ Cslib.Quantum.POVM.ofObservable (blochObs (v idx)) (blochObs_isHermitian (v idx))
      (blochObs_mul_self (v idx) (hv idx)), fun idx x ↦ ?_⟩
  rw [blochDensity_prob_eq (hv idx)]
  fin_cases idx
  · change 1 / 2 + 1 / (2 * Real.sqrt 2) ≤
      1 / 2 + Cslib.BitString.signVal (x 0) / 2 *
        (u x 0 * v 0 0 + u x 1 * v 0 1 + u x 2 * v 0 2)
    simp only [u, v, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    rw [show Cslib.BitString.signVal (x 0) / 2 * (Cslib.BitString.signVal (x 0) / Real.sqrt 2) =
        (Cslib.BitString.signVal (x 0) * Cslib.BitString.signVal (x 0)) / (2 * Real.sqrt 2) by
      ring, Cslib.BitString.signVal_mul_self]
  · change 1 / 2 + 1 / (2 * Real.sqrt 2) ≤
      1 / 2 + Cslib.BitString.signVal (x 1) / 2 *
        (u x 0 * v 1 0 + u x 1 * v 1 1 + u x 2 * v 1 2)
    simp only [u, v, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero]
    rw [show Cslib.BitString.signVal (x 1) / 2 * (Cslib.BitString.signVal (x 1) / Real.sqrt 2) =
        (Cslib.BitString.signVal (x 1) * Cslib.BitString.signVal (x 1)) / (2 * Real.sqrt 2) by
      ring, Cslib.BitString.signVal_mul_self]

/-- Explicit `3 ↦ 1` single-qubit quantum random access code achieving worst-case recovery
probability `1 / 2 + 1 / (2 √3)`. -/
theorem threeToOneQRAC : IsQuantumRACPR 3 1 (1 / 2 + 1 / (2 * Real.sqrt 3)) := by
  let u : (Fin 3 → Bool) → Fin 3 → ℝ := fun x i ↦ Cslib.BitString.signVal (x i) / Real.sqrt 3
  have hu : ∀ x, u x 0 ^ 2 + u x 1 ^ 2 + u x 2 ^ 2 = 1 := fun x ↦ by
    dsimp only [u]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [sq (Cslib.BitString.signVal (x 0)), sq (Cslib.BitString.signVal (x 1)),
      sq (Cslib.BitString.signVal (x 2)), Cslib.BitString.signVal_mul_self,
      Cslib.BitString.signVal_mul_self, Cslib.BitString.signVal_mul_self]
    norm_num
  let v : Fin 3 → Fin 3 → ℝ := fun idx i ↦ if i = idx then 1 else 0
  have hv : ∀ idx, v idx 0 ^ 2 + v idx 1 ^ 2 + v idx 2 ^ 2 = 1 := fun idx ↦ by
    fin_cases idx <;> simp [v]
  refine ⟨fun x ↦ blochDensity (u x), fun x ↦ isDensityMatrix_blochDensity (hu x),
    fun idx ↦ Cslib.Quantum.POVM.ofObservable (blochObs (v idx)) (blochObs_isHermitian (v idx))
      (blochObs_mul_self (v idx) (hv idx)), fun idx x ↦ ?_⟩
  rw [blochDensity_prob_eq (hv idx)]
  fin_cases idx
  · change 1 / 2 + 1 / (2 * Real.sqrt 3) ≤
      1 / 2 + Cslib.BitString.signVal (x 0) / 2 *
        (u x 0 * v 0 0 + u x 1 * v 0 1 + u x 2 * v 0 2)
    simp only [u, v, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    rw [show Cslib.BitString.signVal (x 0) / 2 * (Cslib.BitString.signVal (x 0) / Real.sqrt 3) =
        (Cslib.BitString.signVal (x 0) * Cslib.BitString.signVal (x 0)) / (2 * Real.sqrt 3) by
      ring, Cslib.BitString.signVal_mul_self]
  · change 1 / 2 + 1 / (2 * Real.sqrt 3) ≤
      1 / 2 + Cslib.BitString.signVal (x 1) / 2 *
        (u x 0 * v 1 0 + u x 1 * v 1 1 + u x 2 * v 1 2)
    simp only [u, v, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      mul_one, mul_zero, zero_add, add_zero]
    rw [show Cslib.BitString.signVal (x 1) / 2 * (Cslib.BitString.signVal (x 1) / Real.sqrt 3) =
        (Cslib.BitString.signVal (x 1) * Cslib.BitString.signVal (x 1)) / (2 * Real.sqrt 3) by
      ring, Cslib.BitString.signVal_mul_self]
  · change 1 / 2 + 1 / (2 * Real.sqrt 3) ≤
      1 / 2 + Cslib.BitString.signVal (x 2) / 2 *
        (u x 0 * v 2 0 + u x 1 * v 2 1 + u x 2 * v 2 2)
    simp only [u, v, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
      mul_one, mul_zero, zero_add]
    rw [show Cslib.BitString.signVal (x 2) / 2 * (Cslib.BitString.signVal (x 2) / Real.sqrt 3) =
        (Cslib.BitString.signVal (x 2) * Cslib.BitString.signVal (x 2)) / (2 * Real.sqrt 3) by
      ring, Cslib.BitString.signVal_mul_self]

/-- Conditional joint probability of a single Popescu–Rohrlich box: `1 / 2` when `a ⊕ b = u ∧ v`
and `0` otherwise. -/
noncomputable def prBoxProb (u v a b : Bool) : ℝ :=
  if xor a b = (u && v) then (1 / 2 : ℝ) else 0

/-- Causal `N`-box Popescu–Rohrlich one-way communication protocol for evaluating a `k`-ary
Boolean function on injective `k`-tuples of indices from `Fin n`. -/
structure PRBoxProtocol (N n m k : ℕ) (R : Type) where
  /-- Alice's input to PR box `j`. -/
  aliceIn : Fin N → (Fin n → Bool) → R → (Fin N → Bool) → Bool
  /-- Strict causality of Alice's box inputs: box `j` depends only on outputs `i < j`. -/
  aliceCausal : ∀ (j : Fin N) (x : Fin n → Bool) (r : R) (a₁ a₂ : Fin N → Bool),
    (∀ i : Fin N, i < j → a₁ i = a₂ i) → aliceIn j x r a₁ = aliceIn j x r a₂
  /-- Alice's `m`-bit classical message sent to Bob. -/
  msg : (Fin n → Bool) → R → (Fin N → Bool) → (Fin m → Bool)
  /-- Bob's input to PR box `j`. -/
  bobIn : Fin N → (Fin k ↪ Fin n) → (Fin m → Bool) → R → (Fin N → Bool) → Bool
  /-- Strict causality of Bob's box inputs: box `j` depends only on outputs `i < j`. -/
  bobCausal : ∀ (j : Fin N) (S : Fin k ↪ Fin n) (c : Fin m → Bool) (r : R)
    (b₁ b₂ : Fin N → Bool),
    (∀ i : Fin N, i < j → b₁ i = b₂ i) → bobIn j S c r b₁ = bobIn j S c r b₂
  /-- Bob's decoded output bit. -/
  out : (Fin k ↪ Fin n) → (Fin m → Bool) → R → (Fin N → Bool) → Bool

/-- Joint transcript probability of box outcomes `(a, b) ∈ Bool^N × Bool^N`. -/
noncomputable def PRBoxProtocol.transcriptProb {N n m k : ℕ} {R : Type}
    (proto : PRBoxProtocol N n m k R) (x : Fin n → Bool) (S : Fin k ↪ Fin n) (r : R)
    (a b : Fin N → Bool) : ℝ :=
  ∏ j : Fin N, prBoxProb (proto.aliceIn j x r a)
    (proto.bobIn j S (proto.msg x r a) r b) (a j) (b j)

private lemma sum_prBoxProb_right (u v a : Bool) :
    ∑ b : Bool, prBoxProb u v a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases u <;> cases v <;> cases a <;> norm_num [prBoxProb]

private lemma sum_causal_bob_weights :
    ∀ (N : ℕ) (u : Fin N → Bool) (yIn : (j : Fin N) → (Fin N → Bool) → Bool)
      (_hcausal : ∀ (j : Fin N) (b₁ b₂ : Fin N → Bool),
        (∀ i : Fin N, i < j → b₁ i = b₂ i) → yIn j b₁ = yIn j b₂)
      (a : Fin N → Bool),
      ∑ b : Fin N → Bool, ∏ j : Fin N, prBoxProb (u j) (yIn j b) (a j) (b j) =
        (1 / 2 : ℝ) ^ N
  | 0, _, _, _, _ => by simp [Finset.univ_unique]
  | N + 1, u, yIn, hcausal, a => by
    let e : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun b ↦ (Fin.init b, b (Fin.last N))
        left_inv := fun ⟨b', bl⟩ ↦ by simp
        right_inv := fun b ↦ Fin.snoc_init_self b }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ b' : Fin N → Bool,
        ∑ bl : Bool, ∏ j : Fin (N + 1),
          prBoxProb (u j) (yIn j (e (b', bl))) (a j) (e (b', bl) j) =
        (1 / 2 : ℝ) * ∏ i : Fin N,
          prBoxProb (u i.castSucc) (yIn i.castSucc (Fin.snoc b' false))
            (a i.castSucc) (b' i) := by
      intro b'
      have hfactor : ∀ bl : Bool,
          (∏ j : Fin (N + 1), prBoxProb (u j) (yIn j (e (b', bl))) (a j) (e (b', bl) j)) =
            (∏ i : Fin N, prBoxProb (u i.castSucc)
              (yIn i.castSucc (Fin.snoc b' false)) (a i.castSucc) (b' i)) *
            prBoxProb (u (Fin.last N)) (yIn (Fin.last N) (Fin.snoc b' false))
              (a (Fin.last N)) bl := by
        intro bl
        change (∏ j : Fin (N + 1),
          prBoxProb (u j) (yIn j (Fin.snoc b' bl)) (a j)
            (Fin.snoc (α := fun _ ↦ Bool) b' bl j)) = _
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hc : yIn i.castSucc (Fin.snoc b' bl) = yIn i.castSucc (Fin.snoc b' false) :=
            hcausal i.castSucc _ _ fun k hk ↦ by
              have hk' : k.val < N := (Fin.lt_def.mp hk).trans i.isLt
              obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin N, k₀.castSucc = k := ⟨⟨k.val, hk'⟩, rfl⟩
              simp [Fin.snoc_castSucc]
          rw [hc, Fin.snoc_castSucc]
        · have hc : yIn (Fin.last N) (Fin.snoc b' bl) = yIn (Fin.last N) (Fin.snoc b' false) :=
            hcausal (Fin.last N) _ _ fun k hk ↦ by
              have hk' : k.val < N := Fin.lt_def.mp hk
              obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin N, k₀.castSucc = k := ⟨⟨k.val, hk'⟩, rfl⟩
              simp [Fin.snoc_castSucc]
          rw [hc, Fin.snoc_last]
      simp_rw [hfactor, ← Finset.mul_sum, sum_prBoxProb_right, mul_comm]
    simp_rw [hinner, ← Finset.mul_sum]
    have hih := sum_causal_bob_weights N (fun i ↦ u i.castSucc)
      (fun i b' ↦ yIn i.castSucc (Fin.snoc b' false))
      (fun i b₁ b₂ hlt ↦ hcausal i.castSucc _ _ fun k hk ↦ by
        have hk' : k.val < i.val := Fin.lt_def.mp hk
        obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin N, k₀.castSucc = k := ⟨⟨k.val, hk'.trans i.isLt⟩, rfl⟩
        simpa [Fin.snoc_castSucc] using hlt k₀ (Fin.lt_def.mpr hk'))
      (fun i ↦ a i.castSucc)
    rw [hih, pow_succ]; ring

/-- Total transcript probability of any causal Popescu–Rohrlich protocol sums to `1`. -/
theorem PRBoxProtocol.sum_transcriptProb {N n m k : ℕ} {R : Type}
    (proto : PRBoxProtocol N n m k R) (x : Fin n → Bool) (S : Fin k ↪ Fin n) (r : R) :
    ∑ a : Fin N → Bool, ∑ b : Fin N → Bool, proto.transcriptProb x S r a b = 1 := by
  have hinner : ∀ a : Fin N → Bool,
      ∑ b : Fin N → Bool, proto.transcriptProb x S r a b = (1 / 2 : ℝ) ^ N := fun a ↦
    sum_causal_bob_weights N (fun j ↦ proto.aliceIn j x r a)
      (fun j b ↦ proto.bobIn j S (proto.msg x r a) r b)
      (fun j b₁ b₂ hlt ↦ proto.bobCausal j S (proto.msg x r a) r b₁ b₂ hlt) a
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  exact mul_inv_cancel₀ (by positivity)

/-- An `n ↦ m` one-way Popescu–Rohrlich box random access code for a `k`-ary Boolean function `f`
achieving worst-case bias at least `ε`. -/
def IsPRBoxFuncRAC (n m k : ℕ) (f : (Fin k → Bool) → Bool) (ε : ℝ) : Prop :=
  ∃ (P : RACProbSpace) (N : ℕ) (proto : PRBoxProtocol N n m k P.Carrier),
    ∀ (S : Fin k ↪ Fin n) (x : Fin n → Bool),
      1 / 2 + ε / 2 ≤
        P.expect fun r ↦ ∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
          proto.transcriptProb x S r a b *
            if proto.out S (proto.msg x r a) r b = f (fun i ↦ x (S i)) then (1 : ℝ) else 0

private structure PyramidIndex (t : ℕ) where
  aliceIn : Fin (2 ^ t - 1) → ((Fin t → Bool) → Bool) → (Fin (2 ^ t - 1) → Bool) → Bool
  aliceCausal : ∀ (j : Fin (2 ^ t - 1)) (db : (Fin t → Bool) → Bool)
    (a₁ a₂ : Fin (2 ^ t - 1) → Bool),
    (∀ i : Fin (2 ^ t - 1), i < j → a₁ i = a₂ i) → aliceIn j db a₁ = aliceIn j db a₂
  msg : ((Fin t → Bool) → Bool) → (Fin (2 ^ t - 1) → Bool) → Bool
  bobIn : Fin (2 ^ t - 1) → (Fin t → Bool) → Bool
  out : (Fin t → Bool) → Bool → (Fin (2 ^ t - 1) → Bool) → Bool
  sound : ∀ (db : (Fin t → Bool) → Bool) (addr : Fin t → Bool)
    (a b : Fin (2 ^ t - 1) → Bool),
    (∀ j : Fin (2 ^ t - 1), xor (a j) (b j) = (aliceIn j db a && bobIn j addr)) →
    out addr (msg db a) b = db addr

private def buildPyramid : (t : ℕ) → PyramidIndex t
  | 0 =>
    { aliceIn := fun j ↦ Fin.elim0 j
      aliceCausal := fun j ↦ Fin.elim0 j
      msg := fun db _ ↦ db Fin.elim0
      bobIn := fun j ↦ Fin.elim0 j
      out := fun _ c _ ↦ c
      sound := fun db addr _ _ _ ↦ by
        congr 1; ext i; exact Fin.elim0 i }
  | t + 1 =>
    let sub := buildPyramid t
    let N := 2 ^ t - 1
    have hpow_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hNtot : 2 ^ (t + 1) - 1 = N + N + 1 := by
      dsimp only [N]; rw [pow_succ]; omega
    let leftSlice : (Fin (2 ^ (t + 1) - 1) → Bool) → (Fin N → Bool) :=
      fun v i ↦ v ⟨i.val, by omega⟩
    let rightSlice : (Fin (2 ^ (t + 1) - 1) → Bool) → (Fin N → Bool) :=
      fun v i ↦ v ⟨N + i.val, by omega⟩
    let db0 : ((Fin (t + 1) → Bool) → Bool) → (Fin t → Bool) → Bool :=
      fun db u ↦ db (Fin.cons false u)
    let db1 : ((Fin (t + 1) → Bool) → Bool) → (Fin t → Bool) → Bool :=
      fun db u ↦ db (Fin.cons true u)
    { aliceIn := fun j db a ↦
        if hL : j.val < N then sub.aliceIn ⟨j.val, hL⟩ (db0 db) (leftSlice a)
        else if hR : j.val < N + N then
          sub.aliceIn ⟨j.val - N, by omega⟩ (db1 db) (rightSlice a)
        else xor (sub.msg (db0 db) (leftSlice a)) (sub.msg (db1 db) (rightSlice a))
      aliceCausal := fun j db a₁ a₂ hlt ↦ by
        split_ifs with hL hR
        · refine sub.aliceCausal ⟨j.val, hL⟩ (db0 db) (leftSlice a₁) (leftSlice a₂) fun i hi ↦ ?_
          exact hlt ⟨i.val, by omega⟩ (Fin.lt_def.mpr hi)
        · refine sub.aliceCausal ⟨j.val - N, by omega⟩ (db1 db) (rightSlice a₁) (rightSlice a₂)
            fun i hi ↦ ?_
          have hi_lt : i.val < j.val - N := hi
          exact hlt ⟨N + i.val, by omega⟩ (Fin.lt_def.mpr (show N + i.val < j.val by omega))
        · have hj_eq : j.val = N + N := by omega
          have hL_eq : leftSlice a₁ = leftSlice a₂ := funext fun i ↦ by
            have hi := i.isLt
            exact hlt ⟨i.val, by omega⟩ (Fin.lt_def.mpr (show i.val < j.val by omega))
          have hR_eq : rightSlice a₁ = rightSlice a₂ := funext fun i ↦ by
            have hi := i.isLt
            exact hlt ⟨N + i.val, by omega⟩ (Fin.lt_def.mpr (show N + i.val < j.val by omega))
          rw [hL_eq, hR_eq]
      msg := fun db a ↦ xor (sub.msg (db0 db) (leftSlice a)) (a ⟨N + N, by omega⟩)
      bobIn := fun j addr ↦
        if hL : j.val < N then sub.bobIn ⟨j.val, hL⟩ (Fin.tail addr)
        else if hR : j.val < N + N then sub.bobIn ⟨j.val - N, by omega⟩ (Fin.tail addr)
        else addr 0
      out := fun addr c b ↦
        let y' := xor c (b ⟨N + N, by omega⟩)
        if addr 0 = false then sub.out (Fin.tail addr) y' (leftSlice b)
        else sub.out (Fin.tail addr) y' (rightSlice b)
      sound := fun db addr a b hpr ↦ by
        have hleft_pr : ∀ i : Fin N, xor (leftSlice a i) (leftSlice b i) =
            (sub.aliceIn i (db0 db) (leftSlice a) && sub.bobIn i (Fin.tail addr)) := fun i ↦ by
          have h := hpr ⟨i.val, by omega⟩
          simpa [leftSlice, i.isLt] using h
        have hright_pr : ∀ i : Fin N, xor (rightSlice a i) (rightSlice b i) =
            (sub.aliceIn i (db1 db) (rightSlice a) && sub.bobIn i (Fin.tail addr)) := fun i ↦ by
          have h := hpr ⟨N + i.val, by omega⟩
          have hnotL : ¬ (N + i.val < N) := by omega
          have hR : N + i.val < N + N := by omega
          have hsub : N + i.val - N = i.val := by omega
          simpa [rightSlice, hnotL, hR, hsub] using h
        have hroot_pr : xor (a ⟨N + N, by omega⟩) (b ⟨N + N, by omega⟩) =
            (xor (sub.msg (db0 db) (leftSlice a)) (sub.msg (db1 db) (rightSlice a)) && addr 0) := by
          have h := hpr ⟨N + N, by omega⟩
          have hnotL : ¬ (N + N < N) := by omega
          have hnotR : ¬ (N + N < N + N) := by omega
          simpa [hnotL, hnotR] using h
        have hmsg_rec : xor (xor (sub.msg (db0 db) (leftSlice a)) (a ⟨N + N, by omega⟩))
            (b ⟨N + N, by omega⟩) =
            if addr 0 = false then sub.msg (db0 db) (leftSlice a)
            else sub.msg (db1 db) (rightSlice a) := by
          rw [Bool.xor_assoc, hroot_pr]
          cases sub.msg (db0 db) (leftSlice a) <;> cases sub.msg (db1 db) (rightSlice a) <;>
            cases addr 0 <;> rfl
        have haddr_cons : Fin.cons (addr 0) (Fin.tail addr) = addr := Fin.cons_self_tail addr
        dsimp only []
        rw [hmsg_rec]
        cases h0 : addr 0
        · simp only [↓reduceIte]
          rw [sub.sound (db0 db) (Fin.tail addr) (leftSlice a) (leftSlice b) hleft_pr]
          dsimp only [db0]; rw [← h0, haddr_cons]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          rw [sub.sound (db1 db) (Fin.tail addr) (rightSlice a) (rightSlice b) hright_pr]
          dsimp only [db1]; rw [← h0, haddr_cons] }

/-- Any `k`-ary Boolean function on injective `k`-tuples of an `n`-bit string can be evaluated
with probability `1` (`ε = 1`) using a causal pyramid of Popescu–Rohrlich boxes and one bit of
classical communication. -/
theorem prBoxFuncRAC_exact (n k : ℕ) (f : (Fin k → Bool) → Bool) :
    IsPRBoxFuncRAC n 1 k f 1 := by
  classical
  set t : ℕ := Nat.clog 2 (Fintype.card (Fin k ↪ Fin n))
  have hcard : Fintype.card (Fin k ↪ Fin n) ≤ Fintype.card (Fin t → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog one_lt_two _
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let invEmb : (Fin t → Bool) → Option (Fin k ↪ Fin n) := fun u ↦
    if h : ∃ S : Fin k ↪ Fin n, emb S = u then some h.choose else none
  have hinv_eq : ∀ S : Fin k ↪ Fin n, invEmb (emb S) = some S := fun S ↦ by
    have hex : ∃ S' : Fin k ↪ Fin n, emb S' = emb S := ⟨S, rfl⟩
    dsimp only [invEmb]
    simp only [hex, ↓reduceDIte]
    congr 1
    exact emb.injective hex.choose_spec
  let dbOf : (Fin n → Bool) → (Fin t → Bool) → Bool := fun x u ↦
    match invEmb u with
    | some S => f (fun i ↦ x (S i))
    | none => false
  have hdb_eq : ∀ (x : Fin n → Bool) (S : Fin k ↪ Fin n),
      dbOf x (emb S) = f (fun i ↦ x (S i)) :=
    fun x S ↦ by dsimp only [dbOf]; rw [hinv_eq S]
  let pyr := buildPyramid t
  let proto : PRBoxProtocol (2 ^ t - 1) n 1 k Unit :=
    { aliceIn := fun j x _ a ↦ pyr.aliceIn j (dbOf x) a
      aliceCausal := fun j x _ a₁ a₂ hlt ↦ pyr.aliceCausal j (dbOf x) a₁ a₂ hlt
      msg := fun x _ a _ ↦ pyr.msg (dbOf x) a
      bobIn := fun j S _ _ _ ↦ pyr.bobIn j (emb S)
      bobCausal := fun _ _ _ _ _ _ _ ↦ rfl
      out := fun S c _ b ↦ pyr.out (emb S) (c 0) b }
  refine ⟨RACProbSpace.point, 2 ^ t - 1, proto, fun S x ↦ ?_⟩
  change (1 / 2 : ℝ) + 1 / 2 ≤ RACProbSpace.point.expect (fun _ : Unit ↦
    ∑ a : Fin (2 ^ t - 1) → Bool, ∑ b : Fin (2 ^ t - 1) → Bool,
      proto.transcriptProb x S () a b *
        if proto.out S (proto.msg x () a) () b = f (fun i ↦ x (S i)) then (1 : ℝ) else 0)
  rw [RACProbSpace.expect_point]
  have hterm : ∀ (a b : Fin (2 ^ t - 1) → Bool),
      proto.transcriptProb x S () a b *
        (if proto.out S (proto.msg x () a) () b = f (fun i ↦ x (S i)) then (1 : ℝ) else 0) =
      proto.transcriptProb x S () a b := by
    intro a b
    by_cases hvalid : ∀ j : Fin (2 ^ t - 1),
        xor (a j) (b j) = (pyr.aliceIn j (dbOf x) a && pyr.bobIn j (emb S))
    · have hout : proto.out S (proto.msg x () a) () b = f (fun i ↦ x (S i)) := by
        dsimp only [proto]
        rw [pyr.sound (dbOf x) (emb S) a b hvalid, hdb_eq x S]
      simp only [hout, ↓reduceIte, mul_one]
    · push Not at hvalid
      obtain ⟨j₀, hj₀⟩ := hvalid
      have hprob0 : proto.transcriptProb x S () a b = 0 := by
        dsimp only [PRBoxProtocol.transcriptProb, proto]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        dsimp only [prBoxProb]
        simp only [hj₀, ↓reduceIte]
      rw [hprob0, zero_mul]
  simp_rw [hterm]
  rw [proto.sum_transcriptProb x S ()]
  norm_num

end CslibFrontier.Quantum
