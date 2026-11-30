module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli Rotations, Two-Qubit Ising Gates, and Causal Lightcone Pruning

Defines single-qubit Pauli rotation and fractional-power gates (`R_z(θ)`, `R_x(θ)`, `Z^t`, `X^t`)
and the two-qubit Ising interaction gate `ZZ(γ) = exp(i γ (Z ⊗ Z))` on `Cslib.Quantum.Gate`,
proves Hadamard and CNOT conjugation identities (`H R_z(θ) H = R_x(θ)`, `H Z^t H = X^t`,
`CNOT (I ⊗ R_z(-2γ)) CNOT = ZZ(γ)`), diagonalizes `ZZ(γ)` into a 2-index symmetric phase tensor,
and develops causal backward lightcone pruning preserving expectation values of locally supported
quantum observables.

## Main definitions

* `Cslib.Quantum.rzMatrix`, `Cslib.Quantum.rxMatrix`, `Cslib.Quantum.zPowMatrix`,
  `Cslib.Quantum.xPowMatrix`, `Cslib.Quantum.zzMatrix`: single-qubit rotation/power matrices and the
  two-qubit `exp(i γ (Z ⊗ Z))` matrix.
* `Cslib.Quantum.rzGate`, `Cslib.Quantum.rxGate`, `Cslib.Quantum.zPowGate`,
  `Cslib.Quantum.xPowGate`, `Cslib.Quantum.zzGate`: unitary `Gate` objects for rotation, power,
  and `ZZ` gates.
* `Cslib.Quantum.wireEmb`, `Cslib.Quantum.twoWireEmb`, `Cslib.Quantum.placeOne`,
  `Cslib.Quantum.placeTwo`: 1- and 2-qubit gate placement combinators on `Fin n`.
* `Cslib.Quantum.expectation`, `Cslib.Quantum.SupportsOn`, `Cslib.Quantum.lightconeCircuit`:
  expectation values, local observable support, and backward causal lightcone pruning on
  `Circuit n`.

## Main results

* `Cslib.Quantum.hadamardMatrix_mul_pauliZ_mul_hadamardMatrix`: `H Z H = X`.
* `Cslib.Quantum.hadamardMatrix_conj_rzMatrix`, `Cslib.Quantum.hadamardMatrix_conj_zPowMatrix`:
  Hadamard conjugation converts `R_z(θ)` to `R_x(θ)` and `Z^t` to `X^t`.
* `Cslib.Quantum.cnotMatrix_conj_rz_neg_eq_zz`, `Cslib.Quantum.cnotMatrix_conj_zPow_eq`:
  CNOT conjugation expresses `ZZ(γ)` via `I ⊗ R_z(-2γ)` and `I ⊗ Z^{2γ}`.
* `Cslib.Quantum.zzMatrix_eq_diagonal`, `Cslib.Quantum.zzMatrix_fourIndex_eq`: diagonalization of
  `ZZ(γ)` and 4-index-to-2-index reduction.
* `Cslib.Quantum.expectation_lightconeCircuit_eq`: pruning placed gates outside the backward causal
  lightcone preserves quantum expectation values.
-/

public section

namespace Cslib.Quantum

open Matrix NormedSpace
open scoped Kronecker

/-! ### Matrix exponential unitarity and conjugation helpers -/

/-- For a Hermitian matrix `H` and real angle `θ`, `exp(i θ H)` is unitary. -/
theorem exp_imaginary_isHermitian_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  set A : Matrix ι ι ℂ := (Complex.I * (θ : ℂ)) • H
  have hA : Aᴴ = -A := by
    dsimp only [A]
    rw [conjTranspose_smul, hH.eq, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, ← neg_smul]
    congr 1
    ring
  have hexpH : (exp A)ᴴ = exp (-A) := by
    rw [← exp_conjTranspose, hA]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hexpH, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A))

/-- For a Hermitian matrix `H` and real angle `θ`, `exp(-i θ H)` is unitary. -/
theorem exp_neg_imaginary_isHermitian_mem_unitaryGroup {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (θ : ℝ) :
    exp ((-Complex.I * (θ : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  have h := exp_imaginary_isHermitian_mem_unitaryGroup H hH (-θ)
  convert h using 2
  simp [neg_mul]

/-- Conjugating a matrix exponential by an involution `U` (`U * U = 1`) moves conjugation inside
the exponent. -/
theorem exp_conj_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : U * U = 1) :
    U * exp A * U = exp (U * A * U) := by
  have hu : IsUnit U := ⟨⟨U, U, hU, hU⟩, rfl⟩
  have hinv : U⁻¹ = U := Matrix.inv_eq_right_inv hU
  have h := Matrix.exp_conj U A hu
  rw [hinv] at h
  exact h.symm

/-! ### Pauli rotation/power gates and two-qubit `ZZ` gate -/

/-- Single-qubit Z-rotation matrix `R_z(θ) = exp(-i (θ / 2) Z)`. -/
noncomputable def rzMatrix (θ : ℂ) : Matrix Bool Bool ℂ :=
  exp ((-Complex.I * (θ / 2)) • pauliZ)

/-- Single-qubit X-rotation matrix `R_x(θ) = exp(-i (θ / 2) X)`. -/
noncomputable def rxMatrix (θ : ℂ) : Matrix Bool Bool ℂ :=
  exp ((-Complex.I * (θ / 2)) • pauliX)

/-- Fractional Pauli-Z power matrix `Z^t = diag(1, exp(i π t))`. -/
noncomputable def zPowMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (Complex.I * Real.pi * t) else 1

/-- Fractional Pauli-X power matrix `X^t = H Z^t H`. -/
noncomputable def xPowMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Gate.hadamardMatrix * zPowMatrix t * Gate.hadamardMatrix

/-- Two-qubit `ZZ(γ)` gate matrix `exp(i γ (Z ⊗ Z))` on `Bool × Bool`. -/
noncomputable def zzMatrix (γ : ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  exp ((Complex.I * γ) • (pauliZ ⊗ₖ pauliZ))

theorem rzMatrix_mem_unitaryGroup (θ : ℝ) : rzMatrix θ ∈ unitaryGroup Bool ℂ := by
  simpa [rzMatrix, Complex.ofReal_div, Complex.ofReal_ofNat] using
    exp_neg_imaginary_isHermitian_mem_unitaryGroup pauliZ pauliZ_isHermitian (θ / 2)

theorem rxMatrix_mem_unitaryGroup (θ : ℝ) : rxMatrix θ ∈ unitaryGroup Bool ℂ := by
  simpa [rxMatrix, Complex.ofReal_div, Complex.ofReal_ofNat] using
    exp_neg_imaginary_isHermitian_mem_unitaryGroup pauliX pauliX_isHermitian (θ / 2)

theorem zPowMatrix_mem_unitaryGroup (t : ℝ) : zPowMatrix t ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [zPowMatrix, Matrix.mul_apply, star_eq_conjTranspose, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, ← Complex.exp_add]

theorem xPowMatrix_mem_unitaryGroup (t : ℝ) : xPowMatrix t ∈ unitaryGroup Bool ℂ := by
  let H : unitaryGroup Bool ℂ := ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩
  let Zt : unitaryGroup Bool ℂ := ⟨zPowMatrix t, zPowMatrix_mem_unitaryGroup t⟩
  exact (H * Zt * H).2

theorem pauliZ_kronecker_pauliZ_isHermitian :
    Matrix.IsHermitian (pauliZ ⊗ₖ pauliZ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [conjTranspose_apply, kroneckerMap_apply, pauliZ_apply]

theorem zzMatrix_mem_unitaryGroup (γ : ℝ) : zzMatrix γ ∈ unitaryGroup (Bool × Bool) ℂ :=
  exp_imaginary_isHermitian_mem_unitaryGroup
    (pauliZ ⊗ₖ pauliZ) pauliZ_kronecker_pauliZ_isHermitian γ

/-- Single-qubit Z-rotation gate `R_z(θ) : Gate 1`. -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨(rzMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rzMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit X-rotation gate `R_x(θ) : Gate 1`. -/
noncomputable def rxGate (θ : ℝ) : Gate 1 :=
  ⟨(rxMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rxMatrix_mem_unitaryGroup θ)⟩

/-- Fractional Z-power gate `Z^t : Gate 1`. -/
noncomputable def zPowGate (t : ℝ) : Gate 1 :=
  ⟨(zPowMatrix t).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (zPowMatrix_mem_unitaryGroup t)⟩

/-- Fractional X-power gate `X^t : Gate 1`. -/
noncomputable def xPowGate (t : ℝ) : Gate 1 :=
  ⟨(xPowMatrix t).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (xPowMatrix_mem_unitaryGroup t)⟩

/-- Two-qubit `ZZ(γ) : Gate 2` gate (`exp(i γ Z ⊗ Z)`). -/
noncomputable def zzGate (γ : ℝ) : Gate 2 :=
  ⟨(zzMatrix γ).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool),
    submatrix_equiv_mem_unitary.mpr (zzMatrix_mem_unitaryGroup γ)⟩

/-! ### Hadamard and CNOT conjugation identities -/

theorem hadamardMatrix_mul_self :
    Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
  have h := Gate.hadamardMatrix_mem_unitaryGroup.2
  rwa [star_eq_conjTranspose, ← star_eq_conjTranspose, Gate.star_hadamardMatrix] at h

/-- Hadamard conjugation maps Pauli-Z to Pauli-X: `H Z H = X`. -/
theorem hadamardMatrix_mul_pauliZ_mul_hadamardMatrix :
    Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix = pauliX := by
  have h2 : (((Real.sqrt 2 : ℂ) ^ 2)⁻¹ : ℂ) * 2 = 1 := by
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq]
    norm_num
  ext b c
  cases b <;> cases c <;>
    simp [Gate.hadamardMatrix, pauliZ_apply, pauliX_apply, Matrix.mul_apply] <;>
    ring_nf <;> simp [h2]

/-- Hadamard conjugation of any matrix exponential of `θ • pauliZ` gives `exp (θ • pauliX)`. -/
theorem hadamardMatrix_conj_exp_pauliZ (θ : ℂ) :
    Gate.hadamardMatrix * exp (θ • pauliZ) * Gate.hadamardMatrix = exp (θ • pauliX) := by
  rw [exp_conj_involutive _ _ hadamardMatrix_mul_self, Matrix.mul_smul, Matrix.smul_mul,
    hadamardMatrix_mul_pauliZ_mul_hadamardMatrix]

/-- Hadamard conjugation converts `R_z(θ)` to `R_x(θ)`: `H R_z(θ) H = R_x(θ)`. -/
theorem hadamardMatrix_conj_rzMatrix (θ : ℂ) :
    Gate.hadamardMatrix * rzMatrix θ * Gate.hadamardMatrix = rxMatrix θ :=
  hadamardMatrix_conj_exp_pauliZ (-Complex.I * (θ / 2))

/-- Hadamard conjugation converts `Z^t` to `X^t`: `H Z^t H = X^t`. -/
theorem hadamardMatrix_conj_zPowMatrix (t : ℝ) :
    Gate.hadamardMatrix * zPowMatrix t * Gate.hadamardMatrix = xPowMatrix t := by
  rw [xPowMatrix]

/-- Hadamard conjugation at `Gate 1` level: `H * rzGate θ * H = rxGate θ`. -/
theorem hadamard_conj_rzGate (θ : ℝ) :
    Gate.hadamard * rzGate θ * Gate.hadamard = rxGate θ := by
  apply Subtype.ext
  change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  simp only [Gate.hadamard, rzGate, rxGate, submatrix_mul_equiv]
  rw [hadamardMatrix_conj_rzMatrix]

/-- Hadamard conjugation at `Gate 1` level for power gates: `H * zPowGate t * H = xPowGate t`. -/
theorem hadamard_conj_zPowGate (t : ℝ) :
    Gate.hadamard * zPowGate t * Gate.hadamard = xPowGate t := by
  apply Subtype.ext
  change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (zPowGate t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (xPowGate t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  simp only [Gate.hadamard, zPowGate, xPowGate, submatrix_mul_equiv]
  rw [hadamardMatrix_conj_zPowMatrix]

/-- CNOT conjugation maps `I ⊗ Z` to `Z ⊗ Z`. -/
theorem cnotMatrix_conj_one_kronecker_pauliZ :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) * Gate.cnotMatrix =
      pauliZ ⊗ₖ pauliZ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Gate.cnotMatrix_apply,
      kroneckerMap_apply, pauliZ_apply]

/-- CNOT conjugation lifts to exponentials:
`CNOT (I ⊗ exp (θ Z)) CNOT = exp (θ (Z ⊗ Z))`. -/
theorem cnotMatrix_conj_exp_one_kronecker_pauliZ (θ : ℂ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ exp (θ • pauliZ)) * Gate.cnotMatrix =
      exp (θ • (pauliZ ⊗ₖ pauliZ)) := by
  have hcomm : Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ exp (θ • pauliZ)) *
      Gate.cnotMatrix =
      Gate.cnotMatrix * exp (θ • ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ)) * Gate.cnotMatrix := by
    have hdiag : (1 : Matrix Bool Bool ℂ) ⊗ₖ exp (θ • pauliZ) =
        exp (θ • ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ)) := by
      have hpz : θ • pauliZ = Matrix.diagonal fun b => θ * (if b then -1 else 1) := by
        ext b c
        cases b <;> cases c <;> simp [pauliZ_apply]
      have h1pz : θ • ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) =
          Matrix.diagonal fun p : Bool × Bool => θ * (if p.2 then -1 else 1) := by
        ext ⟨a, b⟩ ⟨c, d⟩
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [kroneckerMap_apply, pauliZ_apply]
      rw [hpz, h1pz, Matrix.exp_diagonal, Matrix.exp_diagonal]
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [kroneckerMap_apply]
    rw [hdiag]
  rw [hcomm, exp_conj_involutive _ _ Gate.cnotMatrix_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, cnotMatrix_conj_one_kronecker_pauliZ]

/-- CNOT conjugation of `I ⊗ R_z(-2γ)` yields `ZZ(γ) = exp(i γ Z ⊗ Z)`. -/
theorem cnotMatrix_conj_rz_neg_eq_zz (γ : ℂ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix (-2 * γ)) * Gate.cnotMatrix =
      zzMatrix γ := by
  have harg : -Complex.I * (-2 * γ / 2) = Complex.I * γ := by ring
  rw [rzMatrix, harg, zzMatrix]
  exact cnotMatrix_conj_exp_one_kronecker_pauliZ (Complex.I * γ)

/-- CNOT conjugation of `I ⊗ R_z(2γ)` yields `ZZ(-γ) = exp(-i γ Z ⊗ Z)`. -/
theorem cnotMatrix_conj_rz_eq_zz_neg (γ : ℂ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix (2 * γ)) * Gate.cnotMatrix =
      zzMatrix (-γ) := by
  have h := cnotMatrix_conj_rz_neg_eq_zz (-γ)
  have harg : -2 * (-γ) = 2 * γ := by ring
  rwa [harg] at h

/-- CNOT conjugation of `I ⊗ Z^{2γ}` equals `exp(i π γ) • ZZ(-π γ)`. -/
theorem cnotMatrix_conj_zPow_eq (γ : ℝ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ zPowMatrix (2 * γ)) * Gate.cnotMatrix =
      Complex.exp (Complex.I * Real.pi * γ) • zzMatrix (-(Real.pi * γ)) := by
  have hzz : zzMatrix (-(Real.pi * γ)) =
      Matrix.diagonal fun p : Bool × Bool =>
        if p.1 = p.2 then Complex.exp (-Complex.I * Real.pi * γ)
        else Complex.exp (Complex.I * Real.pi * γ) := by
    have hdiag : (Complex.I * (-(Real.pi * γ) : ℂ)) • (pauliZ ⊗ₖ pauliZ) =
        Matrix.diagonal fun p : Bool × Bool =>
          if p.1 = p.2 then -Complex.I * Real.pi * γ else Complex.I * Real.pi * γ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [kroneckerMap_apply, pauliZ_apply] <;> ring
    rw [zzMatrix, hdiag, Matrix.exp_diagonal]
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Complex.exp_eq_exp_ℂ]
  rw [hzz]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Gate.cnotMatrix_apply,
      kroneckerMap_apply, zPowMatrix, ← Complex.exp_add] <;>
    ring_nf

/-! ### Diagonal representation of `ZZ(γ)` -/

/-- `Z ⊗ Z = diag(1, -1, -1, 1)` on `Bool × Bool`. -/
theorem pauliZ_kronecker_pauliZ_eq_diagonal :
    (pauliZ ⊗ₖ pauliZ) = Matrix.diagonal fun p : Bool × Bool => if p.1 = p.2 then 1 else -1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [kroneckerMap_apply, pauliZ_apply]

/-- Diagonal form of `ZZ(γ)`: `exp(i γ Z ⊗ Z) = diag(e^{iγ}, e^{-iγ}, e^{-iγ}, e^{iγ})`. -/
theorem zzMatrix_eq_diagonal (γ : ℂ) :
    zzMatrix γ = Matrix.diagonal fun p : Bool × Bool =>
      if p.1 = p.2 then Complex.exp (Complex.I * γ) else Complex.exp (-Complex.I * γ) := by
  have hdiag : (Complex.I * γ) • (pauliZ ⊗ₖ pauliZ) =
      Matrix.diagonal fun p : Bool × Bool =>
        if p.1 = p.2 then Complex.I * γ else -Complex.I * γ := by
    rw [pauliZ_kronecker_pauliZ_eq_diagonal]
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  rw [zzMatrix, hdiag, Matrix.exp_diagonal]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Complex.exp_eq_exp_ℂ]

/-- Explicit diagonal entries of `zzMatrix γ`. -/
theorem zzMatrix_entries (γ : ℂ) :
    zzMatrix γ (false, false) (false, false) = Complex.exp (Complex.I * γ) ∧
    zzMatrix γ (false, true) (false, true) = Complex.exp (-Complex.I * γ) ∧
    zzMatrix γ (true, false) (true, false) = Complex.exp (-Complex.I * γ) ∧
    zzMatrix γ (true, true) (true, true) = Complex.exp (Complex.I * γ) := by
  simp [zzMatrix_eq_diagonal]

/-- The 2-index symmetric phase tensor `[[ρ, conj ρ], [conj ρ, ρ]]` with `ρ = exp(i γ)`. -/
noncomputable def zzReducedTensor (γ : ℝ) (a b : Bool) : ℂ :=
  if a = b then Complex.exp (Complex.I * γ) else star (Complex.exp (Complex.I * γ))

theorem zzReducedTensor_apply (γ : ℝ) (a b : Bool) :
    zzReducedTensor γ a b =
      if a = b then Complex.exp (Complex.I * γ) else Complex.exp (-Complex.I * γ) := by
  have hconj : star (Complex.exp (Complex.I * (γ : ℂ))) = Complex.exp (-Complex.I * (γ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp [zzReducedTensor, hconj]

/-- 4-index-to-2-index diagonal `ZZ` tensor factorization:
`(ZZ(γ))_{(i₀,i₁),(j₀,j₁)} = δ_{i₀ j₀} δ_{i₁ j₁} · zzReducedTensor γ i₀ i₁`. -/
theorem zzMatrix_fourIndex_eq (γ : ℝ) (i₀ i₁ j₀ j₁ : Bool) :
    zzMatrix γ (i₀, i₁) (j₀, j₁) =
      if i₀ = j₀ ∧ i₁ = j₁ then zzReducedTensor γ i₀ i₁ else 0 := by
  rw [zzMatrix_eq_diagonal, zzReducedTensor_apply]
  cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁ <;> simp

/-! ### Wire placement combinators and causal lightcone pruning -/

/-- Embedding of qubit `i : Fin n` as a `Fin 1 ↪ Fin n`. -/
abbrev wireEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Two-wire embedding `(i, j) : Fin 2 ↪ Fin n` for distinct qubits `i ≠ j`. -/
abbrev twoWireEmb {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then i else j, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Place a 1-qubit gate on qubit `i`. -/
abbrev placeOne {n : ℕ} (g : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, g, wireEmb i⟩

theorem placeOne_wires {n : ℕ} (g : Gate 1) (i : Fin n) (k : Fin 1) :
    (placeOne g i).wires k = i :=
  rfl

/-- Place a 2-qubit gate on distinct qubits `i, j`. -/
abbrev placeTwo {n : ℕ} (g : Gate 2) (i j : Fin n) (hij : i ≠ j) : PlacedGate n :=
  ⟨2, g, twoWireEmb i j hij⟩

/-- Quantum expectation value `⟨ψ | O | ψ⟩` of an operator `O` in state `ψ`. -/
noncomputable def expectation {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : Qubits n) : ℂ :=
  inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) O ψ)

private theorem expectation_unitaryEquiv {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    expectation O (unitaryEquiv U ψ) =
      expectation ((U : Matrix _ _ ℂ)ᴴ * O * (U : Matrix _ _ ℂ)) ψ := by
  dsimp [expectation]
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, unitaryEquiv_apply,
    RCLike.inner_apply, starRingEnd_apply]
  have hL : (∑ i : Fin n → Bool,
      ((O *ᵥ ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp)) i) *
        star (((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp) i)) =
      ∑ i : Fin n → Bool, ∑ l : Fin n → Bool, ∑ k : Fin n → Bool, ∑ m : Fin n → Bool,
        star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
          ψ.ofLp m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hR : (∑ l : Fin n → Bool,
      ((((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ ψ.ofLp) l) *
        star (ψ.ofLp l)) =
      ∑ l : Fin n → Bool, ∑ m : Fin n → Bool, ∑ k : Fin n → Bool, ∑ i : Fin n → Bool,
        star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
          ψ.ofLp m := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    (∑ i, ∑ k, ∑ m,
        star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
          ψ.ofLp m)
      = ∑ i, ∑ m, ∑ k,
          star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
            ψ.ofLp m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ k,
          star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
            ψ.ofLp m := Finset.sum_comm
    _ = ∑ m, ∑ k, ∑ i,
          star (ψ.ofLp l) * star ((U : Matrix _ _ ℂ) i l) * O i k * (U : Matrix _ _ ℂ) k m *
            ψ.ofLp m := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- Conjugation invariance of expectation when `U` commutes with observable `O`. -/
theorem expectation_conj_eq_of_commute {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hcomm : Commute (U : Matrix _ _ ℂ) O) (ψ : Qubits n) :
    expectation O (unitaryEquiv U ψ) = expectation O ψ := by
  rw [expectation_unitaryEquiv]
  have hU_mem : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have h : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈ unitaryGroup (Fin n → Bool) ℂ := U.2
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
    exact h
  have hUU : (U : Matrix _ _ ℂ)ᴴ * O * (U : Matrix _ _ ℂ) = O := by
    rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hU_mem, one_mul]
  rw [hUU]

/-- Predicate asserting that observable `O` acts nontrivially only on qubits in `S`, i.e., `O` is
diagonal off `S` and its matrix entries depend only on the coordinates in `S`. -/
def SupportsOn {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (∀ y x, (∃ j ∉ S, y j ≠ x j) → O y x = 0) ∧
  (∀ y₁ x₁ y₂ x₂,
    (∀ j ∈ S, y₁ j = y₂ j ∧ x₁ j = x₂ j) →
    (∀ j ∉ S, y₁ j = x₁ j ∧ y₂ j = x₂ j) →
    O y₁ x₁ = O y₂ x₂)

/-- A placed gate whose wires are disjoint from `S` commutes with any observable supported
on `S`. -/
theorem commute_placedGate_of_supportsOn {n : ℕ} {S : Finset (Fin n)}
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportsOn S O)
    (g : PlacedGate n) (hdisj : ∀ i, g.wires i ∉ S) :
    Commute (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) O := by
  ext y x
  simp only [Matrix.mul_apply]
  classical
  let zL : Fin n → Bool := fun j => if j ∈ S then y j else x j
  let wR : Fin n → Bool := fun j => if j ∈ S then x j else y j
  have hL : (∑ z, (g.matrix : Matrix _ _ ℂ) y z * O z x) =
      (g.matrix : Matrix _ _ ℂ) y zL * O zL x := by
    refine Finset.sum_eq_single zL (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ zL) h)
    by_cases hA : ∀ j, (¬∃ i, g.wires i = j) → y j = z j
    · have hneq : ∃ j ∉ S, z j ≠ x j := by
        by_contra hall
        push Not at hall
        apply hz
        funext j
        by_cases hj : j ∈ S
        · simp only [zL, hj, ↓reduceIte]
          exact (hA j fun ⟨i, hi⟩ => hdisj i (hi ▸ hj)).symm
        · simp only [zL, hj, ↓reduceIte]
          exact hall j hj
      rw [hO.1 z x hneq, mul_zero]
    · rw [PlacedGate.matrix_apply, ite_eq_right (fun h => absurd h hA), zero_mul]
  have hR : (∑ w, O y w * (g.matrix : Matrix _ _ ℂ) w x) =
      O y wR * (g.matrix : Matrix _ _ ℂ) wR x := by
    refine Finset.sum_eq_single wR (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ wR) h)
    by_cases hA : ∀ j, (¬∃ i, g.wires i = j) → w j = x j
    · have hneq : ∃ j ∉ S, y j ≠ w j := by
        by_contra hall
        push Not at hall
        apply hw
        funext j
        by_cases hj : j ∈ S
        · simp only [wR, hj, ↓reduceIte]
          exact hA j fun ⟨i, hi⟩ => hdisj i (hi ▸ hj)
        · simp only [wR, hj, ↓reduceIte]
          exact (hall j hj).symm
      rw [hO.1 y w hneq, zero_mul]
    · rw [PlacedGate.matrix_apply, ite_eq_right (fun h => absurd h hA), mul_zero]
  rw [hL, hR, mul_comm ((g.matrix : Matrix _ _ ℂ) y zL)]
  by_cases hoff : ∀ j, j ∉ S → (¬∃ i, g.wires i = j) → y j = x j
  · have hg1 : (g.matrix : Matrix _ _ ℂ) y zL = (g.matrix : Matrix _ _ ℂ) wR x := by
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hc1 : ∀ j, (¬∃ i, g.wires i = j) → y j = zL j := by
        intro j hj
        by_cases hjS : j ∈ S
        · simp [zL, hjS]
        · simp [zL, hjS, hoff j hjS hj]
      have hc2 : ∀ j, (¬∃ i, g.wires i = j) → wR j = x j := by
        intro j hj
        by_cases hjS : j ∈ S
        · simp [wR, hjS]
        · simp [wR, hjS, hoff j hjS hj]
      have hif1 :
          (if ∀ j, (¬∃ i, g.wires i = j) → y j = zL j then
              (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (zL ∘ g.wires) else 0) =
            (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (zL ∘ g.wires) := by
        simp only [eq_true hc1, ↓reduceIte]
      have hif2 :
          (if ∀ j, (¬∃ i, g.wires i = j) → wR j = x j then
              (g.gate : Matrix _ _ ℂ) (wR ∘ g.wires) (x ∘ g.wires) else 0) =
            (g.gate : Matrix _ _ ℂ) (wR ∘ g.wires) (x ∘ g.wires) := by
        simp only [eq_true hc2, ↓reduceIte]
      rw [hif1, hif2]
      have hcomp1 : zL ∘ g.wires = x ∘ g.wires := by
        funext i; simp [zL, hdisj i]
      have hcomp2 : wR ∘ g.wires = y ∘ g.wires := by
        funext i; simp [wR, hdisj i]
      rw [hcomp1, hcomp2]
    have hO1 : O zL x = O y wR := by
      refine hO.2 zL x y wR ?_ ?_
      · intro j hj; simp [zL, wR, hj]
      · intro j hj; simp [zL, wR, hj]
    rw [hg1, hO1]
  · push Not at hoff
    obtain ⟨j, hjS, hjW, hjne⟩ := hoff
    have hnot : ¬∃ i, g.wires i = j := fun ⟨i, hi⟩ => hjW i hi
    have hg1 : (g.matrix : Matrix _ _ ℂ) y zL = 0 := by
      rw [PlacedGate.matrix_apply, ite_eq_right]
      intro h; apply hjne
      have := h j hnot
      simpa [zL, hjS] using this
    have hg2 : (g.matrix : Matrix _ _ ℂ) wR x = 0 := by
      rw [PlacedGate.matrix_apply, ite_eq_right]
      intro h; apply hjne
      have := h j hnot
      simpa [wR, hjS] using this
    rw [hg1, hg2]
    simp

private theorem supportsOn_conj_placedGate {n : ℕ} {S : Finset (Fin n)}
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportsOn S O) (g : PlacedGate n) :
    SupportsOn (S ∪ Finset.univ.image g.wires)
      ((g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
        (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  classical
  set S' := S ∪ Finset.univ.image g.wires
  set G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  have hmem_G : ∀ {j}, j ∉ S' → ¬∃ i, g.wires i = j := by
    intro j hj ⟨i, hi⟩
    apply hj
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  constructor
  · intro y x ⟨j, hjS', hjne⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases huv : u j = v j
    · by_cases hvy : v j = x j
      · by_cases huy : u j = y j
        · exact absurd (huy.symm.trans (huv.trans hvy)) hjne
        · have hg0 : G u y = 0 := by
            dsimp only [G]
            rw [PlacedGate.matrix_apply, ite_eq_right]
            exact fun h => huy (h j (hmem_G hjS'))
          simp [conjTranspose_apply, hg0]
      · have hg0 : G v x = 0 := by
          dsimp only [G]
          rw [PlacedGate.matrix_apply, ite_eq_right]
          exact fun h => hvy (h j (hmem_G hjS'))
        simp [hg0]
    · have hO0 : O u v = 0 := hO.1 u v ⟨j, fun h => hjS' (Finset.mem_union_left _ h), huv⟩
      simp [hO0]
  · intro y₁ x₁ y₂ x₂ hS' hoff
    have hsum_eq (y x : Fin n → Bool) (hyx : ∀ j ∉ S', y j = x j) :
        (Gᴴ * O * G) y x =
          ∑ b : {j : Fin n // j ∈ S'} → Bool, ∑ a : {j : Fin n // j ∈ S'} → Bool,
            let mk : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
              fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y j
            star (G (mk a) y) * O (mk a) (mk b) * G (mk b) x := by
      let mk : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
        fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y j
      let e : ({j : Fin n // j ∈ S'} → Bool) ≃ {u : Fin n → Bool // ∀ j ∉ S', u j = y j} :=
        ⟨fun c => ⟨mk c, fun j hj => by simp [mk, hj]⟩,
         fun u c => u.1 c.1,
         fun c => by funext ⟨j, hj⟩; simp [mk, hj],
         fun u => Subtype.ext (by
           funext j
           by_cases hj : j ∈ S' <;> simp [mk, hj, u.2])⟩
      have hterm (v : Fin n → Bool) : (Gᴴ * O) y v * G v x =
          if ∀ j ∉ S', v j = y j then
            ∑ a : {j : Fin n // j ∈ S'} → Bool, star (G (mk a) y) * O (mk a) v * G v x
          else 0 := by
        split_ifs with hv
        · rw [Matrix.mul_apply, Finset.sum_mul]
          have hsub : (∑ u : Fin n → Bool, Gᴴ y u * O u v * G v x) =
              ∑ u : Fin n → Bool, if ∀ j ∉ S', u j = y j then
                star (G u y) * O u v * G v x else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs with hu
            · simp [conjTranspose_apply]
            · push Not at hu
              obtain ⟨j, hjS', hjne⟩ := hu
              have hg0 : G u y = 0 := by
                dsimp only [G]
                rw [PlacedGate.matrix_apply, ite_eq_right]
                exact fun h => hjne (h j (hmem_G hjS'))
              simp [conjTranspose_apply, hg0]
          rw [hsub, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
            show (Finset.univ : Finset (Fin n → Bool)).subtype (fun a => ∀ j ∉ S', a j = y j) =
              Finset.univ by ext; simp]
          exact Fintype.sum_equiv e.symm
            (fun u : {u : Fin n → Bool // ∀ j ∉ S', u j = y j} =>
              star (G u.1 y) * O u.1 v * G v x)
            (fun a : {j : Fin n // j ∈ S'} → Bool =>
              star (G (mk a) y) * O (mk a) v * G v x)
            (fun u => by
              have hu : (u : Fin n → Bool) = mk (e.symm u) :=
                (congrArg Subtype.val (e.apply_symm_apply u)).symm
              rw [← hu])
        · push Not at hv
          obtain ⟨j, hjS', hjne⟩ := hv
          have hvx : v j ≠ x j := fun h => hjne (h.trans (hyx j hjS').symm)
          have hg0 : G v x = 0 := by
            dsimp only [G]
            rw [PlacedGate.matrix_apply, ite_eq_right]
            exact fun h => hvx (h j (hmem_G hjS'))
          simp [hg0]
      rw [Matrix.mul_apply]
      have hv_sum : (∑ v : Fin n → Bool, (Gᴴ * O) y v * G v x) =
          ∑ v : Fin n → Bool, if ∀ j ∉ S', v j = y j then
            ∑ a : {j : Fin n // j ∈ S'} → Bool, star (G (mk a) y) * O (mk a) v * G v x
          else 0 := Finset.sum_congr rfl fun v _ => hterm v
      rw [hv_sum, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
        show (Finset.univ : Finset (Fin n → Bool)).subtype (fun a => ∀ j ∉ S', a j = y j) =
          Finset.univ by ext; simp]
      exact Fintype.sum_equiv e.symm
        (fun v : {v : Fin n → Bool // ∀ j ∉ S', v j = y j} =>
          ∑ a : {j : Fin n // j ∈ S'} → Bool, star (G (mk a) y) * O (mk a) v.1 * G v.1 x)
        (fun b : {j : Fin n // j ∈ S'} → Bool =>
          ∑ a : {j : Fin n // j ∈ S'} → Bool,
            star (G (mk a) y) * O (mk a) (mk b) * G (mk b) x)
        (fun v => by
          have hv' : (v : Fin n → Bool) = mk (e.symm v) :=
            (congrArg Subtype.val (e.apply_symm_apply v)).symm
          rw [← hv'])
    rw [hsum_eq y₁ x₁ (fun j hj => (hoff j hj).1), hsum_eq y₂ x₂ (fun j hj => (hoff j hj).2)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    let mk1 : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
      fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y₁ j
    let mk2 : ({j : Fin n // j ∈ S'} → Bool) → (Fin n → Bool) :=
      fun c j => if hj : j ∈ S' then c ⟨j, hj⟩ else y₂ j
    have hg_eq (c : {j : Fin n // j ∈ S'} → Bool) (z₁ z₂ : Fin n → Bool)
        (hzS' : ∀ j ∈ S', z₁ j = z₂ j) (hzoff₁ : ∀ j ∉ S', z₁ j = y₁ j)
        (hzoff₂ : ∀ j ∉ S', z₂ j = y₂ j) : G (mk1 c) z₁ = G (mk2 c) z₂ := by
      simp only [G]
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hiff : (∀ j, (¬∃ i, g.wires i = j) → mk1 c j = z₁ j) ↔
          (∀ j, (¬∃ i, g.wires i = j) → mk2 c j = z₂ j) := by
        constructor <;> intro h j hj
        · by_cases hjS' : j ∈ S'
          · simpa [mk1, mk2, hjS', hzS' j hjS'] using h j hj
          · simp [mk2, hjS', hzoff₂ j hjS']
        · by_cases hjS' : j ∈ S'
          · simpa [mk1, mk2, hjS', hzS' j hjS'] using h j hj
          · simp [mk1, hjS', hzoff₁ j hjS']
      have hcomp1 : mk1 c ∘ g.wires = mk2 c ∘ g.wires := by
        funext i
        have hiS' : g.wires i ∈ S' :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        simp [mk1, mk2, hiS']
      have hcomp2 : z₁ ∘ g.wires = z₂ ∘ g.wires := by
        funext i
        have hiS' : g.wires i ∈ S' :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        exact hzS' _ hiS'
      by_cases h1 : ∀ j, (¬∃ i, g.wires i = j) → mk1 c j = z₁ j
      · have h2 := hiff.mp h1
        simp only [eq_true h1, eq_true h2, ↓reduceIte, hcomp1, hcomp2]
      · have h2 : ¬∀ j, (¬∃ i, g.wires i = j) → mk2 c j = z₂ j :=
          fun h => h1 (hiff.mpr h)
        simp only [eq_false h1, eq_false h2, ↓reduceIte]
    have hGa := hg_eq a y₁ y₂ (fun j hj => (hS' j hj).1) (fun _ _ => rfl) (fun _ _ => rfl)
    have hGb := hg_eq b x₁ x₂ (fun j hj => (hS' j hj).2)
      (fun j hj => (hoff j hj).1.symm) (fun j hj => (hoff j hj).2.symm)
    have hOab : O (mk1 a) (mk1 b) = O (mk2 a) (mk2 b) := by
      by_cases hdiff : ∃ j, ∃ hj : j ∈ S', j ∉ S ∧ a ⟨j, hj⟩ ≠ b ⟨j, hj⟩
      · obtain ⟨j, hjS', hjS, hne⟩ := hdiff
        have h1 : O (mk1 a) (mk1 b) = 0 := hO.1 (mk1 a) (mk1 b) ⟨j, hjS, by simp [mk1, hjS', hne]⟩
        have h2 : O (mk2 a) (mk2 b) = 0 := hO.1 (mk2 a) (mk2 b) ⟨j, hjS, by simp [mk2, hjS', hne]⟩
        rw [h1, h2]
      · push Not at hdiff
        refine hO.2 (mk1 a) (mk1 b) (mk2 a) (mk2 b) ?_ ?_
        · intro j hj
          have hjS' : j ∈ S' := Finset.mem_union_left _ hj
          simp [mk1, mk2, hjS']
        · intro j hj
          by_cases hjS' : j ∈ S'
          · simp [mk1, mk2, hjS', hdiff j hjS' hj]
          · simp [mk1, mk2, hjS']
    change star (G (mk1 a) y₁) * O (mk1 a) (mk1 b) * G (mk1 b) x₁ =
      star (G (mk2 a) y₂) * O (mk2 a) (mk2 b) * G (mk2 b) x₂
    rw [hGa, hGb, hOab]

/-- Backward causal lightcone filter on a circuit `C : Circuit n`: a gate `g` is retained iff its
wires intersect the backward lightcone support of the remaining circuit starting from `S`. -/
def lightconeStep {n : ℕ} (S : Finset (Fin n)) : Circuit n → Circuit n × Finset (Fin n)
  | [] => ([], S)
  | g :: C =>
    let (C', S') := lightconeStep S C
    if ∃ i, g.wires i ∈ S' then
      (g :: C', S' ∪ Finset.univ.image g.wires)
    else
      (C', S')

/-- The causal lightcone subcircuit for observable support `S`. -/
def lightconeCircuit {n : ℕ} (S : Finset (Fin n)) (C : Circuit n) : Circuit n :=
  (lightconeStep S C).1

private theorem lightconeStep_spec {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : SupportsOn S O) (C : Circuit n) :
    let res := lightconeStep S C
    SupportsOn res.2 ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ)) ∧
      ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ) =
        (Circuit.matrix res.1 : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix res.1 : Matrix _ _ ℂ)) := by
  induction C with
  | nil =>
    simp [lightconeStep, Circuit.matrix_nil, hO]
  | cons g C ih =>
    obtain ⟨hsup, heq⟩ := ih
    dsimp only [lightconeStep]
    split_ifs with hhit
    · constructor
      · have hconj :
            ((Circuit.matrix (g :: C) : Matrix _ _ ℂ)ᴴ * O *
              (Circuit.matrix (g :: C) : Matrix _ _ ℂ)) =
            (g.matrix : Matrix _ _ ℂ)ᴴ *
              ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ)) *
              (g.matrix : Matrix _ _ ℂ) := by
          simp only [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
        rw [hconj]
        exact supportsOn_conj_placedGate hsup g
      · calc
          ((Circuit.matrix (g :: C) : Matrix _ _ ℂ)ᴴ * O *
              (Circuit.matrix (g :: C) : Matrix _ _ ℂ))
            = (g.matrix : Matrix _ _ ℂ)ᴴ *
                ((Circuit.matrix C : Matrix _ _ ℂ)ᴴ * O * (Circuit.matrix C : Matrix _ _ ℂ)) *
                (g.matrix : Matrix _ _ ℂ) := by
              simp only [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
          _ = (g.matrix : Matrix _ _ ℂ)ᴴ *
                ((Circuit.matrix (lightconeStep S C).1 : Matrix _ _ ℂ)ᴴ * O *
                  (Circuit.matrix (lightconeStep S C).1 : Matrix _ _ ℂ)) *
                (g.matrix : Matrix _ _ ℂ) := by
              rw [heq]
          _ = (Circuit.matrix (g :: (lightconeStep S C).1) : Matrix _ _ ℂ)ᴴ * O *
                (Circuit.matrix (g :: (lightconeStep S C).1) : Matrix _ _ ℂ) := by
              simp only [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
    · push Not at hhit
      have hcomm := commute_placedGate_of_supportsOn hsup g hhit
      have hU : (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
          (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
        have h : (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
            unitaryGroup (Fin n → Bool) ℂ := g.matrix.2
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
        exact h
      have hcancel :
          ((Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
            (Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
          (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
            (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        set G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
          (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        set U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
          (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        calc
          ((Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * O *
              (Circuit.matrix (g :: C) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
            = Gᴴ * (Uᴴ * O * U) * G := by
              simp only [G, U, Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul, mul_assoc]
          _ = Gᴴ * (G * (Uᴴ * O * U)) := by
              rw [mul_assoc Gᴴ (Uᴴ * O * U) G, ← hcomm.eq]
          _ = Uᴴ * O * U := by
              rw [← mul_assoc Gᴴ G (Uᴴ * O * U), hU, one_mul]
      exact ⟨hcancel ▸ hsup, hcancel.trans heq⟩

/-- Pruning gates outside the causal lightcone of an observable `O` supported on `S` preserves the
expectation value `⟨C ψ | O | C ψ⟩`. -/
theorem expectation_lightconeCircuit_eq {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : SupportsOn S O)
    (C : Circuit n) (ψ : Qubits n) :
    expectation O (C.eval ψ) = expectation O ((lightconeCircuit S C).eval ψ) := by
  have hspec := (lightconeStep_spec S O hO C).2
  rw [show C.eval ψ = unitaryEquiv (Circuit.matrix C) ψ from rfl,
    show (lightconeCircuit S C).eval ψ = unitaryEquiv (Circuit.matrix (lightconeCircuit S C)) ψ
      from rfl,
    expectation_unitaryEquiv, expectation_unitaryEquiv]
  dsimp [lightconeCircuit]
  rw [hspec]

/-- Pruning a singleton gate disjoint from `S` produces the empty circuit. -/
theorem lightconeCircuit_singleton_of_disjoint {n : ℕ} (S : Finset (Fin n)) (g : PlacedGate n)
    (h : ∀ i, g.wires i ∉ S) : lightconeCircuit S [g] = [] := by
  simp [lightconeCircuit, lightconeStep, h]

end Cslib.Quantum
