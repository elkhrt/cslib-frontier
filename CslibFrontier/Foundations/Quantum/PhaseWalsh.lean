/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor-power diagonal phase layers and Walsh–Hadamard transforms of Hamming exponentials

For a finite qubit index set `K` and a complex scalar `c : ℂ`, the **phase Walsh–Hadamard sum**
`Cslib.Quantum.phaseWalshSum c z = ∑ x : K → Bool, c ^ hammingNorm x * (-1)^{z ⬝ᵥ x}` is the
unnormalized Walsh–Hadamard transform of the Hamming-weight exponential `x ↦ c ^ hammingNorm x` on
the Boolean cube `K → Bool`.

Because both the Hamming weight and the binary inner product decompose additively across
coordinates, `phaseWalshSum c z` factors completely into a coordinatewise product
(`Cslib.Quantum.phaseWalshSum_eq_prod`) and evaluates in closed form as
`(1 + c) ^ (|K| - hammingNorm z) * (1 - c) ^ hammingNorm z`
(`Cslib.Quantum.phaseWalshSum_eq_pow_mul_pow`). For the Clifford phase gate `S = diag(1, i)`
(`c = Complex.I`), `|1 + i| = |1 - i| = √2`, so `x ↦ i ^ hammingNorm x` has a completely flat
Walsh–Hadamard spectrum: every coefficient has modulus `√(2 ^ |K|)`
(`Cslib.Quantum.norm_phaseWalshSum_I`), with explicit closed forms depending on the parity of `|K|`
(`Cslib.Quantum.phaseWalshSum_I_even`, `Cslib.Quantum.phaseWalshSum_I_odd`).

Lifting `diag(1, c)` to the `|K|`-qubit register gives the tensor-power diagonal phase layer
`Cslib.Quantum.phaseLayer` (an isometry whenever `‖c‖ = 1`), and conjugating it by the
Walsh–Hadamard transform `Cslib.Quantum.hadamardTransform` produces the isometry
`Cslib.Quantum.hadamardPhaseSandwich c hc = H^{⊗ K} D_c^{⊗ K} H^{⊗ K}`. Its transition amplitude
between basis states `|y⟩` and `|z⟩` depends only on `y + z` and equals
`2^{-|K|} * phaseWalshSum c (y + z)` (`Cslib.Quantum.hadamardPhaseSandwich_ket_apply`). When
`c = i`, every basis state `|y⟩` is mapped to a flat-magnitude superposition whose computational
basis measurement is uniform on `K → Bool`
(`Cslib.Quantum.measureProb_hadamardPhaseSandwich_I_ket_singleton`).

## Main definitions

* `Cslib.Quantum.phaseWalshSum`: unnormalized Walsh–Hadamard transform of `x ↦ c ^ hammingNorm x`.
* `Cslib.Quantum.phaseGateMatrix`: the single-qubit diagonal phase matrix `diag(1, c)`.
* `Cslib.Quantum.phaseLayerMatrix`: the `|K|`-qubit tensor-power phase matrix `diag(1, c)^{⊗ K}`.
* `Cslib.Quantum.phaseLayer`: the `|K|`-qubit diagonal phase layer as a linear isometry.
* `Cslib.Quantum.hadamardPhaseSandwich`: the conjugated isometry `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}`.

## Main results

* `Cslib.Quantum.phaseWalshSum_eq_prod`: coordinate factorization of `phaseWalshSum`.
* `Cslib.Quantum.phaseWalshSum_eq_pow_mul_pow`: closed form
  `(1 + c) ^ (|K| - w(z)) * (1 - c) ^ w(z)`.
* `Cslib.Quantum.phaseWalshSum_I_even`, `Cslib.Quantum.phaseWalshSum_I_odd`: parity closed forms
  for `c = Complex.I`.
* `Cslib.Quantum.norm_phaseWalshSum_I`: flat spectrum `‖phaseWalshSum i z‖ = √(2 ^ |K|)`.
* `Cslib.Quantum.phaseLayerMatrix_eq_tensorPower`,
  `Cslib.Quantum.phaseLayerMatrix_mem_unitaryGroup`: tensor-power form and unitarity.
* `Cslib.Quantum.hadamardPhaseSandwich_ket_apply`: exact transition amplitudes of
  `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}`.
* `Cslib.Quantum.measureProb_hadamardPhaseSandwich_I_ket_singleton`: uniform measurement
  probabilities of `H^{⊗ K} S^{⊗ K} H^{⊗ K} |y⟩`.
-/

@[expose] public section

namespace Cslib.Quantum

open Finset Matrix BitString

section Combinatorics

variable {K : Type*} [Fintype K]

/-! ### Coordinate factorizations on the Boolean cube -/

/-- The complex sign `(-1) ^ (∑ i ∈ s, f i)` factors as the product of coordinate signs. -/
theorem signVal_sum_eq_prod {α : Type*} (s : Finset α) (f : α → Bool) :
    ((signVal (∑ i ∈ s, f i) : ℝ) : ℂ) = ∏ i ∈ s, ((signVal (f i) : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    change ((signVal (f a ^^ ∑ i ∈ s, f i) : ℝ) : ℂ) = _
    rw [signVal_xor, Complex.ofReal_mul]

/-- The exponential `c ^ hammingNorm x` factors across coordinates as
`∏ i, if x i then c else 1`. -/
theorem pow_hammingNorm_eq_prod (c : ℂ) (x : K → Bool) :
    c ^ hammingNorm x = ∏ i : K, if x i then c else 1 := by
  have hfilter : (univ.filter fun i : K => x i = true) = univ.filter fun i : K => x i ≠ 0 := by
    ext i
    simp [Bool.zero_eq_false]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilter]
  rfl

/-- The binary inner-product character `(-1)^{z ⬝ᵥ x}` factors across coordinates. -/
theorem signVal_dotProduct_eq_prod (z x : K → Bool) :
    ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) =
      ∏ i : K, if x i then ((signVal (z i) : ℝ) : ℂ) else 1 := by
  rw [dotProduct, signVal_sum_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((signVal (z i && x i) : ℝ) : ℂ) = _
  cases x i <;> simp

/-- In `K → Bool`, `hammingNorm (y + z)` equals `hammingDist y z`. -/
theorem hammingNorm_add_eq_hammingDist (y z : K → Bool) :
    hammingNorm (y + z) = hammingDist y z := by
  simp only [hammingNorm, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Bool.zero_eq_false]
  change (y i ^^ z i) ≠ false ↔ y i ≠ z i
  cases y i <;> cases z i <;> decide

end Combinatorics

/-! ### Phase Walsh–Hadamard sums -/

section PhaseWalsh

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The unnormalized Walsh–Hadamard transform of the Hamming-weight exponential
`x ↦ c ^ hammingNorm x` on `K → Bool`. -/
noncomputable def phaseWalshSum (c : ℂ) (z : K → Bool) : ℂ :=
  ∑ x : K → Bool, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)

/-- **Coordinate factorization of `phaseWalshSum`**:
`∑ x, c ^ w(x) * (-1)^{z ⬝ᵥ x} = ∏ i, (1 + c * (-1)^{z i})`. -/
theorem phaseWalshSum_eq_prod (c : ℂ) (z : K → Bool) :
    phaseWalshSum c z = ∏ i : K, (1 + c * ((signVal (z i) : ℝ) : ℂ)) := by
  have hterm (x : K → Bool) :
      c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) =
        ∏ i : K, if x i then c * ((signVal (z i) : ℝ) : ℂ) else 1 := by
    rw [pow_hammingNorm_eq_prod, signVal_dotProduct_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp
  simp only [phaseWalshSum, hterm]
  have hdist := (Fintype.prod_sum fun (i : K) (b : Bool) =>
    if b then c * ((signVal (z i) : ℝ) : ℂ) else 1).symm
  rw [hdist]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- **Closed form of `phaseWalshSum`**:
`∑ x, c ^ w(x) * (-1)^{z ⬝ᵥ x} = (1 + c) ^ (|K| - w(z)) * (1 - c) ^ w(z)`. -/
theorem phaseWalshSum_eq_pow_mul_pow (c : ℂ) (z : K → Bool) :
    phaseWalshSum c z =
      (1 + c) ^ (Fintype.card K - hammingNorm z) * (1 - c) ^ hammingNorm z := by
  rw [phaseWalshSum_eq_prod]
  have hcoord (i : K) :
      1 + c * ((signVal (z i) : ℝ) : ℂ) = if z i = true then 1 - c else 1 + c := by
    cases z i <;> simp [sub_eq_add_neg]
  simp_rw [hcoord, Finset.prod_ite, Finset.prod_const]
  have htrue : (univ.filter fun i : K => z i = true).card = hammingNorm z := by
    simp only [hammingNorm]
    congr 1
    ext i
    simp [Bool.zero_eq_false]
  have hfalse :
      (univ.filter fun i : K => ¬z i = true).card = Fintype.card K - hammingNorm z := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
      (p := fun i => z i = true)
    rw [Finset.card_univ, htrue] at hsum
    omega
  rw [htrue, hfalse, mul_comm]

/-- Exact modulus of `phaseWalshSum c z`. -/
theorem norm_phaseWalshSum (c : ℂ) (z : K → Bool) :
    ‖phaseWalshSum c z‖ =
      ‖1 + c‖ ^ (Fintype.card K - hammingNorm z) * ‖1 - c‖ ^ hammingNorm z := by
  rw [phaseWalshSum_eq_pow_mul_pow, norm_mul, norm_pow, norm_pow]

/-- Exact closed form of `phaseWalshSum` for the Clifford phase `c = Complex.I`:
`∑ x, i ^ w(x) * (-1)^{z ⬝ᵥ x} = (-1) ^ w(z) * i ^ w(z) * (1 + i) ^ |K|`. -/
theorem phaseWalshSum_I_eq (z : K → Bool) :
    phaseWalshSum Complex.I z =
      (-1 : ℂ) ^ hammingNorm z * Complex.I ^ hammingNorm z *
        (1 + Complex.I) ^ Fintype.card K := by
  rw [phaseWalshSum_eq_pow_mul_pow]
  have h1mI : (1 : ℂ) - Complex.I = (-1 : ℂ) * Complex.I * (1 + Complex.I) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hle : hammingNorm z ≤ Fintype.card K := hammingNorm_le_card_fintype
  rw [h1mI, mul_pow, mul_pow]
  calc
    (1 + Complex.I) ^ (Fintype.card K - hammingNorm z) *
        ((-1 : ℂ) ^ hammingNorm z * Complex.I ^ hammingNorm z *
          (1 + Complex.I) ^ hammingNorm z)
        = (-1 : ℂ) ^ hammingNorm z * Complex.I ^ hammingNorm z *
            ((1 + Complex.I) ^ (Fintype.card K - hammingNorm z) *
              (1 + Complex.I) ^ hammingNorm z) := by ring
    _ = (-1 : ℂ) ^ hammingNorm z * Complex.I ^ hammingNorm z *
          (1 + Complex.I) ^ Fintype.card K := by
        rw [← pow_add, Nat.sub_add_cancel hle]

/-- **Even-dimension closed form** for `c = Complex.I`: when `|K| = 2 * m`,
`phaseWalshSum i z = (-1) ^ w(z) * i ^ (m + w(z)) * 2 ^ m`. -/
theorem phaseWalshSum_I_even {m : ℕ} (hcard : Fintype.card K = 2 * m) (z : K → Bool) :
    phaseWalshSum Complex.I z =
      (-1 : ℂ) ^ hammingNorm z * Complex.I ^ (m + hammingNorm z) * (2 : ℂ) ^ m := by
  rw [phaseWalshSum_I_eq, hcard, pow_mul]
  have hsq : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsq, mul_pow, pow_add]
  ring

/-- **Odd-dimension closed form** for `c = Complex.I`: when `|K| = 2 * m + 1`,
`phaseWalshSum i z = (-1) ^ w(z) * i ^ (m + w(z)) * 2 ^ m * (1 + i)`. -/
theorem phaseWalshSum_I_odd {m : ℕ} (hcard : Fintype.card K = 2 * m + 1) (z : K → Bool) :
    phaseWalshSum Complex.I z =
      (-1 : ℂ) ^ hammingNorm z * Complex.I ^ (m + hammingNorm z) * (2 : ℂ) ^ m *
        (1 + Complex.I) := by
  rw [phaseWalshSum_I_eq, hcard, pow_succ, pow_mul]
  have hsq : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsq, mul_pow, pow_add]
  ring

/-- **Flat Walsh–Hadamard spectrum of `x ↦ i ^ hammingNorm x`**: every Walsh–Hadamard coefficient
has constant modulus `√(2 ^ |K|)`. -/
theorem norm_phaseWalshSum_I (z : K → Bool) :
    ‖phaseWalshSum Complex.I z‖ = Real.sqrt ((2 : ℝ) ^ Fintype.card K) := by
  have h1pI : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have h1mI : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have hle : hammingNorm z ≤ Fintype.card K := hammingNorm_le_card_fintype
  have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [norm_phaseWalshSum, h1pI, h1mI, ← pow_add, Nat.sub_add_cancel hle, hsqrt_pow]

/-! ### Diagonal phase layers -/

/-- The single-qubit diagonal phase gate matrix `diag(1, c)`. For `c = Complex.I` this is the
Clifford phase gate `S = diag(1, i)`. -/
noncomputable def phaseGateMatrix (c : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then c else 1

@[simp] theorem phaseGateMatrix_apply (c : ℂ) (b₁ b₂ : Bool) :
    phaseGateMatrix c b₁ b₂ = if b₁ = b₂ then (if b₁ then c else 1) else 0 := by
  simp [phaseGateMatrix, Matrix.diagonal_apply]

/-- A single-qubit phase gate `diag(1, c)` is unitary whenever `‖c‖ = 1`. -/
theorem phaseGateMatrix_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) :
    phaseGateMatrix c ∈ unitaryGroup Bool ℂ := by
  have hmul : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseGateMatrix, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with b : 1
  cases b
  · simp
  · simpa [Complex.star_def] using hmul

/-- The `|K|`-qubit tensor-power diagonal phase matrix `diag(1, c)^{⊗ K}` acting as
`|x⟩ ↦ c ^ hammingNorm x |x⟩`. -/
noncomputable def phaseLayerMatrix (c : ℂ) : Matrix (K → Bool) (K → Bool) ℂ :=
  Matrix.diagonal fun x => c ^ hammingNorm x

omit [DecidableEq K] in
/-- The diagonal phase layer matrix is the tensor power `∏ i, phaseGateMatrix c (y i) (x i)`. -/
theorem phaseLayerMatrix_eq_tensorPower (c : ℂ) (y x : K → Bool) :
    phaseLayerMatrix c y x = ∏ i : K, phaseGateMatrix c (y i) (x i) := by
  by_cases hyx : y = x
  · subst hyx
    simp only [phaseLayerMatrix, Matrix.diagonal_apply_eq, phaseGateMatrix_apply, ↓reduceIte]
    exact pow_hammingNorm_eq_prod c y
  · rw [phaseLayerMatrix, Matrix.diagonal_apply_ne _ hyx]
    have hne : ∃ i : K, y i ≠ x i := Function.ne_iff.mp hyx
    rcases hne with ⟨i, hi⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [phaseGateMatrix_apply, hi]

/-- The `|K|`-qubit diagonal phase layer matrix is unitary whenever `‖c‖ = 1`. -/
theorem phaseLayerMatrix_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) :
    phaseLayerMatrix c ∈ unitaryGroup (K → Bool) ℂ := by
  have hmul : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseLayerMatrix, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with x : 1
  simp only [Pi.star_apply, star_pow, ← mul_pow, hmul, one_pow]

/-- The `|K|`-qubit diagonal phase layer `D_c^{⊗ K}` as a linear isometry on
`EuclideanSpace ℂ (K → Bool)`, multiplying `|x⟩` by `c ^ hammingNorm x`. -/
noncomputable def phaseLayer (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ (K → Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (K → Bool) where
  toFun ψ := WithLp.toLp 2 fun x => c ^ hammingNorm x * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' a ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_pow, hc, one_pow, one_mul]

@[simp] theorem phaseLayer_apply {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ (K → Bool)) (x : K → Bool) :
    (phaseLayer c hc ψ).ofLp x = c ^ hammingNorm x * ψ.ofLp x :=
  rfl

/-- **Action of the diagonal phase layer on computational basis states**:
`D_c^{⊗ K} |x⟩ = c ^ hammingNorm x |x⟩`. -/
theorem phaseLayer_ket {c : ℂ} (hc : ‖c‖ = 1) (x : K → Bool) :
    phaseLayer c hc (ket x) = c ^ hammingNorm x • ket x := by
  ext z
  simp only [phaseLayer_apply, ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hzx : z = x
  · subst hzx
    simp
  · simp [hzx]

/-! ### The conjugated operator `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` -/

/-- The conjugated operator `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` on `EuclideanSpace ℂ (K → Bool)`,
built from `Cslib.Quantum.hadamardTransform` and `Cslib.Quantum.phaseLayer`. -/
noncomputable def hadamardPhaseSandwich (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ (K → Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (K → Bool) :=
  let H := hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm
  H.comp ((phaseLayer c hc).comp H)

/-- **Exact matrix entries of `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}`**:
`⟨z | H^{⊗ K} D_c^{⊗ K} H^{⊗ K} | y⟩ = 2^{-|K|} * phaseWalshSum c (y + z)`. -/
theorem hadamardPhaseSandwich_ket_apply {c : ℂ} (hc : ‖c‖ = 1) (y z : K → Bool) :
    (hadamardPhaseSandwich c hc (ket y)).ofLp z =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ * phaseWalshSum c (y + z) := by
  have h2 : (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ Fintype.card K)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  change (hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm
    (phaseLayer c hc (hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm (ket y)))).ofLp z =
      _
  rw [hadamardTransform_apply]
  simp only [phaseLayer_apply, hadamardTransform_ket, Equiv.prodUnique_symm_apply,
    Equiv.symm_symm, Equiv.prodUnique_apply, ↓reduceIte]
  rw [phaseWalshSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsign : ((signVal (y ⬝ᵥ x) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) =
      ((signVal ((y + z) ⬝ᵥ x) : ℝ) : ℂ) := by
    rw [dotProduct_comm x z, add_dotProduct]
    change ((signVal (y ⬝ᵥ x) : ℝ) : ℂ) * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) =
      ((signVal (y ⬝ᵥ x ^^ z ⬝ᵥ x) : ℝ) : ℂ)
    rw [signVal_xor, Complex.ofReal_mul]
  calc
    (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
        (((signVal (x ⬝ᵥ z) : ℝ) : ℂ) *
          (c ^ hammingNorm x *
            ((((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
              ((signVal (y ⬝ᵥ x) : ℝ) : ℂ))))
        = ((((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ)) *
          (c ^ hammingNorm x *
            (((signVal (y ⬝ᵥ x) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ))) := by ring
    _ = ((2 : ℂ) ^ Fintype.card K)⁻¹ *
          (c ^ hammingNorm x * ((signVal ((y + z) ⬝ᵥ x) : ℝ) : ℂ)) := by
        rw [h2, hsign]

/-- Matrix entries of `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` in terms of Hamming distance:
`⟨z | H^{⊗ K} D_c^{⊗ K} H^{⊗ K} | y⟩ = 2^{-|K|} * (1 + c)^{|K| - d(y, z)} * (1 - c)^{d(y, z)}`. -/
theorem hadamardPhaseSandwich_ket_apply_hammingDist {c : ℂ} (hc : ‖c‖ = 1) (y z : K → Bool) :
    (hadamardPhaseSandwich c hc (ket y)).ofLp z =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ *
        ((1 + c) ^ (Fintype.card K - hammingDist y z) * (1 - c) ^ hammingDist y z) := by
  rw [hadamardPhaseSandwich_ket_apply, phaseWalshSum_eq_pow_mul_pow,
    hammingNorm_add_eq_hammingDist]

/-- Action of `H^{⊗ K} D_c^{⊗ K} H^{⊗ K}` on the all-zero state `|0⟩`:
`(H^{⊗ K} D_c^{⊗ K} H^{⊗ K} |0⟩)_z = 2^{-|K|} * phaseWalshSum c z`. -/
theorem hadamardPhaseSandwich_ket_zero {c : ℂ} (hc : ‖c‖ = 1) (z : K → Bool) :
    (hadamardPhaseSandwich c hc (ket 0)).ofLp z =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ * phaseWalshSum c z := by
  rw [hadamardPhaseSandwich_ket_apply, zero_add]

/-- **Flat transition magnitude of `H^{⊗ K} S^{⊗ K} H^{⊗ K}`**: every entry has modulus
`2^{-|K|/2}`. -/
theorem norm_hadamardPhaseSandwich_I_ket_apply (y z : K → Bool) :
    ‖(hadamardPhaseSandwich Complex.I Complex.norm_I (ket y)).ofLp z‖ =
      (Real.sqrt ((2 : ℝ) ^ Fintype.card K))⁻¹ := by
  rw [hadamardPhaseSandwich_ket_apply, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
    norm_phaseWalshSum_I]
  have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card K) := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ Fintype.card K) * Real.sqrt ((2 : ℝ) ^ Fintype.card K) =
      (2 : ℝ) ^ Fintype.card K :=
    Real.mul_self_sqrt (by positivity)
  nth_rw 1 [← hsq]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- **Uniform measurement distribution of `H^{⊗ K} S^{⊗ K} H^{⊗ K} |y⟩`**: measuring any basis
state after applying `H^{⊗ K} S^{⊗ K} H^{⊗ K}` yields every outcome `z : K → Bool` with
probability `2^{-|K|}`. -/
theorem measureProb_hadamardPhaseSandwich_I_ket_singleton (y z : K → Bool) :
    measureProb (hadamardPhaseSandwich Complex.I Complex.norm_I (ket y)) {z} =
      ((2 : ℝ) ^ Fintype.card K)⁻¹ := by
  rw [measureProb, Finset.sum_singleton, norm_hadamardPhaseSandwich_I_ket_apply, inv_pow,
    Real.sq_sqrt (by positivity)]

end PhaseWalsh

/-! ### Concrete witnesses on 3 and 4 qubits -/

/-- Concrete evaluation of `phaseWalshSum Complex.I` on `Fin 3 → Bool`. -/
theorem phaseWalshSum_I_fin3_examples :
    phaseWalshSum Complex.I (fun _ : Fin 3 => false) = -2 + 2 * Complex.I ∧
    phaseWalshSum Complex.I (![true, false, false] : Fin 3 → Bool) = 2 + 2 * Complex.I ∧
    phaseWalshSum Complex.I (![true, true, false] : Fin 3 → Bool) = 2 - 2 * Complex.I ∧
    phaseWalshSum Complex.I (fun _ : Fin 3 => true) = -2 - 2 * Complex.I := by
  have hcard : Fintype.card (Fin 3) = 2 * 1 + 1 := by simp
  have hw0 : hammingNorm (fun _ : Fin 3 => false) = 0 := by decide
  have hw1 : hammingNorm (![true, false, false] : Fin 3 → Bool) = 1 := by decide
  have hw2 : hammingNorm (![true, true, false] : Fin 3 → Bool) = 2 := by decide
  have hw3 : hammingNorm (fun _ : Fin 3 => true) = 3 := by decide
  have hI5 : Complex.I ^ 5 = Complex.I := by
    rw [pow_succ, Complex.I_pow_four, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phaseWalshSum_I_odd hcard, hw0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [phaseWalshSum_I_odd hcard, hw1]
    ring_nf
    rw [Complex.I_sq, Complex.I_pow_three]
    ring
  · rw [phaseWalshSum_I_odd hcard, hw2]
    ring_nf
    rw [Complex.I_pow_three, Complex.I_pow_four]
    ring
  · rw [phaseWalshSum_I_odd hcard, hw3]
    ring_nf
    rw [Complex.I_pow_four, hI5]
    ring

/-- Concrete evaluation of `phaseWalshSum Complex.I` on `Fin 4 → Bool`. -/
theorem phaseWalshSum_I_fin4_examples :
    phaseWalshSum Complex.I (fun _ : Fin 4 => false) = -4 ∧
    phaseWalshSum Complex.I (![true, false, false, false] : Fin 4 → Bool) = 4 * Complex.I ∧
    phaseWalshSum Complex.I (![true, true, false, false] : Fin 4 → Bool) = 4 ∧
    phaseWalshSum Complex.I (![true, true, true, false] : Fin 4 → Bool) = -4 * Complex.I ∧
    phaseWalshSum Complex.I (fun _ : Fin 4 => true) = -4 := by
  have hcard : Fintype.card (Fin 4) = 2 * 2 := by simp
  have hw0 : hammingNorm (fun _ : Fin 4 => false) = 0 := by decide
  have hw1 : hammingNorm (![true, false, false, false] : Fin 4 → Bool) = 1 := by decide
  have hw2 : hammingNorm (![true, true, false, false] : Fin 4 → Bool) = 2 := by decide
  have hw3 : hammingNorm (![true, true, true, false] : Fin 4 → Bool) = 3 := by decide
  have hw4 : hammingNorm (fun _ : Fin 4 => true) = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phaseWalshSum_I_even hcard, hw0]
    norm_num [Complex.I_sq]
  · rw [phaseWalshSum_I_even hcard, hw1]
    norm_num [Complex.I_pow_three]
    ring
  · rw [phaseWalshSum_I_even hcard, hw2]
    norm_num [Complex.I_pow_four]
  · rw [phaseWalshSum_I_even hcard, hw3]
    norm_num [pow_succ, Complex.I_pow_four]
    ring
  · rw [phaseWalshSum_I_even hcard, hw4]
    norm_num [pow_succ, Complex.I_pow_four]

end Cslib.Quantum
