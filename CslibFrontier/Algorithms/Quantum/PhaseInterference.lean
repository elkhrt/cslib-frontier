/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.PhaseWalsh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled-Hadamard phase-interference amplification for marked sets

Consider a `|K|`-qubit data register paired with a single-qubit oracle flag register, with basis
`(K → Bool) × Bool`. Given a marked set `M : Finset (K → Bool)` and a unit-modulus phase `c : ℂ`
(`‖c‖ = 1`), the **controlled-Hadamard phase-interference circuit** prepares the unit state
`Cslib.Quantum.phaseInterferenceState c hc M` from `|0, false⟩` in four unitary steps:

1. apply the Walsh–Hadamard transform `H^{⊗ K}` to the data register;
2. apply the diagonal phase layer `D_c^{⊗ K}` (`|x, b⟩ ↦ c ^ w(x) |x, b⟩`);
3. apply the reversible complement-marking oracle `Cslib.Quantum.markComplementOracle M`, which
   flips the flag qubit to `true` on unmarked strings `x ∉ M` and leaves marked strings in `false`;
4. apply the controlled Walsh–Hadamard transform `Cslib.Quantum.ctrlHadamardOnTrue`, which acts as
   `H^{⊗ K}` on the data register when the flag is `true` and as the identity when the flag is
   `false`.

On the `false` branch each marked string `z ∈ M` retains amplitude `2^{-|K|/2} c^{w(z)}`
(`Cslib.Quantum.phaseInterferenceState_apply_false`), while on the `true` branch the unmarked
strings interfere to produce amplitude `2^{-|K|} * filteredPhaseWalshSum c M z`
(`Cslib.Quantum.phaseInterferenceState_apply_true`). Tracing out the flag qubit, every marked
string `y ∈ M` is measured with probability `(2^{|K|} + ‖filteredPhaseWalshSum c M y‖²) / 4^{|K|}`
(`Cslib.Quantum.phaseInterferenceProb_of_mem`).

For the Clifford phase gate `c = Complex.I`, the unperturbed Walsh–Hadamard sum has flat modulus
`√(2^{|K|})` (`Cslib.Quantum.norm_phaseWalshSum_I`), while removing `M` perturbs it by at most
`|M|` (`Cslib.Quantum.norm_filteredPhaseWalshSum_sub_le`). Consequently, whenever
`|M| ≤ √(2^{|K|})`, every marked element `y ∈ M` is measured with probability at least
`(2^{|K|} + (√(2^{|K|}) - |M|)²) / 4^{|K|}` (`Cslib.Quantum.phaseInterferenceProb_I_lower_bound`),
strictly exceeding uniform random sampling `2^{-|K|}` whenever `|M| < √(2^{|K|})`
(`Cslib.Quantum.phaseInterferenceProb_I_gt_uniform`) and approaching twice the uniform probability
`2 / 2^{|K|}` (`Cslib.Quantum.two_pow_mul_phaseInterferenceProb_I_ge`).

When `M = {y, bitCompl y}` is a single bitwise-complement pair — the canonical structure of
complement-symmetric problems such as equal-weight subset partitioning
(`Cslib.Quantum.isComplementSymmetric_equalWeightSubsets`) — the pair contribution simplifies in
closed form (`Cslib.Quantum.complementPairSum_I_eq`), yielding exact even- and odd-dimension
amplitudes (`Cslib.Quantum.filteredPhaseWalshSum_complementPair_even`,
`Cslib.Quantum.filteredPhaseWalshSum_complementPair_odd`) and the lower bound
`(2^{|K|} + (√(2^{|K|}) - 2)²) / 4^{|K|}` for `|K| ≥ 2`
(`Cslib.Quantum.phaseInterferenceProb_complementPair_lower_bound`).

## Main definitions

* `Cslib.Quantum.phaseLayerOnFirst`: diagonal phase layer `D_c^{⊗ K} ⊗ I` on `(K → Bool) × Bool`.
* `Cslib.Quantum.markComplementOracle`: reversible oracle flipping the flag qubit off `M`.
* `Cslib.Quantum.ctrlHadamardOnTrue`: controlled Walsh–Hadamard transform on `flag = true`.
* `Cslib.Quantum.phaseInterferenceState`: final unit state of the interference circuit.
* `Cslib.Quantum.filteredPhaseWalshSum`: unnormalized `true`-branch Walsh–Hadamard sum over `Mᶜ`.
* `Cslib.Quantum.phaseInterferenceProb`: marginal measurement probability of a data string `y`.
* `Cslib.Quantum.bitCompl`, `Cslib.Quantum.IsComplementSymmetric`,
  `Cslib.Quantum.subsetWeight`, `Cslib.Quantum.equalWeightSubsets`: bitwise complement symmetry
  and weighted equal-sum partitions.

## Main results

* `Cslib.Quantum.norm_phaseInterferenceState`: the circuit output is a unit vector.
* `Cslib.Quantum.phaseInterferenceState_apply_false`,
  `Cslib.Quantum.phaseInterferenceState_apply_true`: exact branch amplitudes.
* `Cslib.Quantum.phaseInterferenceProb_of_mem`: exact probability for marked strings.
* `Cslib.Quantum.phaseInterferenceProb_I_lower_bound`,
  `Cslib.Quantum.phaseInterferenceProb_I_gt_uniform`,
  `Cslib.Quantum.two_pow_mul_phaseInterferenceProb_I_ge`: general amplification bounds.
* `Cslib.Quantum.complementPairSum_I_eq`,
  `Cslib.Quantum.filteredPhaseWalshSum_complementPair_even`,
  `Cslib.Quantum.filteredPhaseWalshSum_complementPair_odd`,
  `Cslib.Quantum.phaseInterferenceProb_complementPair_lower_bound`: exact complement-pair analysis.
* `Cslib.Quantum.isComplementSymmetric_equalWeightSubsets`: equal-weight partitions are
  complement-symmetric.
-/

@[expose] public section

namespace Cslib.Quantum

open Finset BitString

/-! ### Unitary building blocks on `(K → Bool) × Bool` -/

section Circuit

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The diagonal phase layer `D_c^{⊗ K} ⊗ I` acting on the data register of `(K → Bool) × Bool`. -/
noncomputable def phaseLayerOnFirst (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ ((K → Bool) × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ ((K → Bool) × Bool) where
  toFun ψ := WithLp.toLp 2 fun p => c ^ hammingNorm p.1 * ψ.ofLp p
  map_add' ψ φ := by
    ext p
    simp [mul_add]
  map_smul' a ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [norm_mul, norm_pow, hc, one_pow, one_mul]

@[simp] theorem phaseLayerOnFirst_apply {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ ((K → Bool) × Bool)) (p : (K → Bool) × Bool) :
    (phaseLayerOnFirst c hc ψ).ofLp p = c ^ hammingNorm p.1 * ψ.ofLp p :=
  rfl

/-- The reversible oracle `|x, b⟩ ↦ |x, b ^^ decide (x ∉ M)⟩` flipping the ancilla qubit precisely
on unmarked strings `x ∉ M`. -/
noncomputable def markComplementOracle (M : Finset (K → Bool)) :
    EuclideanSpace ℂ ((K → Bool) × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ ((K → Bool) × Bool) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.1, p.2 ^^ decide (p.1 ∉ M))
  map_add' ψ φ := by
    ext p
    rfl
  map_smul' a ψ := by
    ext p
    rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let swap : ((K → Bool) × Bool) ≃ ((K → Bool) × Bool) :=
      { toFun := fun p => (p.1, p.2 ^^ decide (p.1 ∉ M))
        invFun := fun p => (p.1, p.2 ^^ decide (p.1 ∉ M))
        left_inv := fun ⟨x, b⟩ => by simp
        right_inv := fun ⟨x, b⟩ => by simp }
    exact Fintype.sum_equiv swap (fun p => ‖ψ.ofLp (swap p)‖ ^ 2) (fun p => ‖ψ.ofLp p‖ ^ 2)
      fun _ => rfl

@[simp] theorem markComplementOracle_apply (M : Finset (K → Bool))
    (ψ : EuclideanSpace ℂ ((K → Bool) × Bool)) (x : K → Bool) (b : Bool) :
    (markComplementOracle M ψ).ofLp (x, b) = ψ.ofLp (x, b ^^ decide (x ∉ M)) :=
  rfl

/-- The controlled Walsh–Hadamard transform on `(K → Bool) × Bool`: applies `H^{⊗ K}` to the data
register when the flag qubit is `true` and acts as the identity when the flag qubit is `false`. -/
noncomputable def ctrlHadamardOnTrue :
    EuclideanSpace ℂ ((K → Bool) × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ ((K → Bool) × Bool) where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.2 then (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) ψ).ofLp p else ψ.ofLp p
  map_add' ψ φ := by
    ext ⟨z, b⟩
    cases b <;> simp [map_add]
  map_smul' a ψ := by
    ext ⟨z, b⟩
    cases b <;> simp [map_smul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    congr 1
    let φ : EuclideanSpace ℂ (K → Bool) := WithLp.toLp 2 fun x => ψ.ofLp (x, true)
    have hnorm := congrArg (· ^ 2)
      ((hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm).norm_map φ)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
    have hslice (x : K → Bool) :
        (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) ψ).ofLp (x, true) =
          (hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm φ).ofLp x := by
      simp only [hadamardTransform_apply, Equiv.refl_apply, Equiv.refl_symm,
        Equiv.prodUnique_symm_apply, Equiv.symm_symm, Equiv.prodUnique_apply, φ]
    simp_rw [hslice]
    exact hnorm

@[simp] theorem ctrlHadamardOnTrue_apply_false (ψ : EuclideanSpace ℂ ((K → Bool) × Bool))
    (z : K → Bool) :
    (ctrlHadamardOnTrue ψ).ofLp (z, false) = ψ.ofLp (z, false) :=
  rfl

@[simp] theorem ctrlHadamardOnTrue_apply_true (ψ : EuclideanSpace ℂ ((K → Bool) × Bool))
    (z : K → Bool) :
    (ctrlHadamardOnTrue ψ).ofLp (z, true) =
      (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) ψ).ofLp (z, true) :=
  rfl

/-! ### The phase-interference circuit state and exact amplitudes -/

/-- The unnormalized `true`-branch interference amplitude
`∑ x ∈ Mᶜ, c ^ hammingNorm x * (-1)^{z ⬝ᵥ x}`. -/
noncomputable def filteredPhaseWalshSum (c : ℂ) (M : Finset (K → Bool)) (z : K → Bool) : ℂ :=
  ∑ x ∈ Mᶜ, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)

/-- The final state of the controlled-Hadamard phase-interference circuit started in `|0, false⟩`:
`ctrlHadamardOnTrue ∘ markComplementOracle M ∘ (D_c^{⊗ K} ⊗ I) ∘ (H^{⊗ K} ⊗ I) |0, false⟩`. -/
noncomputable def phaseInterferenceState (c : ℂ) (hc : ‖c‖ = 1) (M : Finset (K → Bool)) :
    EuclideanSpace ℂ ((K → Bool) × Bool) :=
  ctrlHadamardOnTrue
    (markComplementOracle M
      (phaseLayerOnFirst c hc
        (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) (ket ((0 : K → Bool), false)))))

/-- **The phase-interference state is a unit vector.** -/
@[simp] theorem norm_phaseInterferenceState {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool)) :
    ‖phaseInterferenceState c hc M‖ = 1 := by
  simp only [phaseInterferenceState, LinearIsometry.norm_map, norm_ket]

/-- **Exact `false`-branch amplitudes**: marked strings `z ∈ M` carry amplitude
`2^{-|K|/2} * c ^ hammingNorm z`, and unmarked strings have amplitude `0`. -/
theorem phaseInterferenceState_apply_false {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (z : K → Bool) :
    (phaseInterferenceState c hc M).ofLp (z, false) =
      if z ∈ M then
        (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) * c ^ hammingNorm z
      else 0 := by
  simp only [phaseInterferenceState, ctrlHadamardOnTrue_apply_false, markComplementOracle_apply,
    phaseLayerOnFirst_apply, hadamardTransform_ket, Equiv.refl_apply, Bool.false_xor]
  by_cases hz : z ∈ M
  · simp only [hz, not_true_eq_false, decide_false, ↓reduceIte, zero_dotProduct,
      Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one]
    ring
  · simp [hz]

/-- **Exact `true`-branch amplitudes**: every string `z` carries amplitude
`2^{-|K|} * filteredPhaseWalshSum c M z`. -/
theorem phaseInterferenceState_apply_true {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (z : K → Bool) :
    (phaseInterferenceState c hc M).ofLp (z, true) =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ * filteredPhaseWalshSum c M z := by
  have h2 : (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ Fintype.card K)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [phaseInterferenceState, ctrlHadamardOnTrue_apply_true, hadamardTransform_apply]
  simp only [Equiv.refl_apply, Equiv.refl_symm, markComplementOracle_apply,
    phaseLayerOnFirst_apply, hadamardTransform_ket, Bool.true_xor]
  have hfilter : (univ.filter fun x : K → Bool => x ∉ M) = Mᶜ := by
    ext x
    simp
  rw [filteredPhaseWalshSum, ← hfilter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ M
  · simp [hx]
  · simp only [hx, not_false_eq_true, decide_true, Bool.not_true, ↓reduceIte, zero_dotProduct,
      Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one]
    rw [dotProduct_comm x z, ← h2]
    ring

/-- Decomposition of `filteredPhaseWalshSum` as the full `phaseWalshSum` minus the marked terms. -/
theorem filteredPhaseWalshSum_eq_sub (c : ℂ) (M : Finset (K → Bool)) (z : K → Bool) :
    filteredPhaseWalshSum c M z =
      phaseWalshSum c z - ∑ x ∈ M, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) := by
  have h := Finset.sum_add_sum_compl M
    (fun x : K → Bool => c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ))
  change (∑ x ∈ M, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)) +
      filteredPhaseWalshSum c M z = phaseWalshSum c z at h
  linear_combination h

/-- **Perturbation bound**: for any unit-modulus phase `c`, removing a marked set `M` perturbs the
phase Walsh–Hadamard sum by at most `|M|`. -/
theorem norm_filteredPhaseWalshSum_sub_le {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (z : K → Bool) :
    ‖filteredPhaseWalshSum c M z - phaseWalshSum c z‖ ≤ M.card := by
  rw [filteredPhaseWalshSum_eq_sub, sub_sub_cancel_left, norm_neg]
  calc
    ‖∑ x ∈ M, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)‖
        ≤ ∑ x ∈ M, ‖c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ _x ∈ M, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_pow, hc, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_signVal]
    _ = M.card := by simp

/-! ### Measurement probabilities and general amplification bounds -/

/-- The marginal probability of measuring data string `y : K → Bool` at the end of the
phase-interference circuit (summing over both outcomes of the flag qubit). -/
noncomputable def phaseInterferenceProb (c : ℂ) (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (y : K → Bool) : ℝ :=
  measureProb (phaseInterferenceState c hc M) {(y, false), (y, true)}

/-- **Exact measurement probability of a marked string `y ∈ M`**:
`P(y) = (2^{|K|} + ‖filteredPhaseWalshSum c M y‖²) / 4^{|K|}`. -/
theorem phaseInterferenceProb_of_mem {c : ℂ} (hc : ‖c‖ = 1) {M : Finset (K → Bool)}
    {y : K → Bool} (hy : y ∈ M) :
    phaseInterferenceProb c hc M y =
      ((2 : ℝ) ^ Fintype.card K + ‖filteredPhaseWalshSum c M y‖ ^ 2) /
        (4 : ℝ) ^ Fintype.card K := by
  have hne : ((y, false) : (K → Bool) × Bool) ≠ (y, true) := by simp
  rw [phaseInterferenceProb, measureProb, Finset.sum_pair hne,
    phaseInterferenceState_apply_false hc M y, phaseInterferenceState_apply_true hc M y,
    ite_eq_left hy]
  have h4 : (4 : ℝ) ^ Fintype.card K = (2 : ℝ) ^ Fintype.card K * (2 : ℝ) ^ Fintype.card K := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hfalse :
      ‖(((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) * c ^ hammingNorm y‖ ^ 2 =
        (2 : ℝ) ^ Fintype.card K / (4 : ℝ) ^ Fintype.card K := by
    rw [norm_mul, norm_pow, hc, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity), h4]
    have hpos : (2 : ℝ) ^ Fintype.card K ≠ 0 := by positivity
    field_simp
  have htrue :
      ‖((2 : ℂ) ^ Fintype.card K)⁻¹ * filteredPhaseWalshSum c M y‖ ^ 2 =
        ‖filteredPhaseWalshSum c M y‖ ^ 2 / (4 : ℝ) ^ Fintype.card K := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, inv_pow, h4, div_eq_inv_mul]
    ring
  rw [hfalse, htrue]
  ring

/-- **General amplification lower bound for the `S`-gate phase layer (`c = Complex.I`)**:
whenever `|M| ≤ √(2^{|K|})`, every marked string `y ∈ M` is measured with probability at least
`(2^{|K|} + (√(2^{|K|}) - |M|)²) / 4^{|K|}`. -/
theorem phaseInterferenceProb_I_lower_bound {M : Finset (K → Bool)} {y : K → Bool}
    (hy : y ∈ M) (hM : (M.card : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card K)) :
    ((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2) /
        (4 : ℝ) ^ Fintype.card K ≤
      phaseInterferenceProb Complex.I Complex.norm_I M y := by
  rw [phaseInterferenceProb_of_mem Complex.norm_I hy]
  have hsub := norm_filteredPhaseWalshSum_sub_le Complex.norm_I M y
  have hnorm := norm_phaseWalshSum_I y
  have htri :
      ‖phaseWalshSum Complex.I y‖ ≤
        ‖filteredPhaseWalshSum Complex.I M y‖ +
          ‖filteredPhaseWalshSum Complex.I M y - phaseWalshSum Complex.I y‖ := by
    calc
      ‖phaseWalshSum Complex.I y‖
          = ‖filteredPhaseWalshSum Complex.I M y -
              (filteredPhaseWalshSum Complex.I M y - phaseWalshSum Complex.I y)‖ := by ring_nf
      _ ≤ ‖filteredPhaseWalshSum Complex.I M y‖ +
            ‖filteredPhaseWalshSum Complex.I M y - phaseWalshSum Complex.I y‖ :=
          norm_sub_le _ _
  have hle : Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card ≤
      ‖filteredPhaseWalshSum Complex.I M y‖ := by
    linarith
  have hsq : (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2 ≤
      ‖filteredPhaseWalshSum Complex.I M y‖ ^ 2 := by
    nlinarith
  gcongr

/-- **Strict advantage over uniform random sampling**: whenever `|M| < √(2^{|K|})`, every marked
string `y ∈ M` is measured with probability strictly greater than `2^{-|K|}`. -/
theorem phaseInterferenceProb_I_gt_uniform {M : Finset (K → Bool)} {y : K → Bool}
    (hy : y ∈ M) (hM : (M.card : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card K)) :
    ((2 : ℝ) ^ Fintype.card K)⁻¹ < phaseInterferenceProb Complex.I Complex.norm_I M y := by
  have hlb := phaseInterferenceProb_I_lower_bound hy hM.le
  have hpos_diff : 0 < (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hM)
  have h4 : (4 : ℝ) ^ Fintype.card K = (2 : ℝ) ^ Fintype.card K * (2 : ℝ) ^ Fintype.card K := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hunif : ((2 : ℝ) ^ Fintype.card K)⁻¹ =
      (2 : ℝ) ^ Fintype.card K / (4 : ℝ) ^ Fintype.card K := by
    rw [h4]
    have hpos : (2 : ℝ) ^ Fintype.card K ≠ 0 := by positivity
    field_simp
  refine lt_of_lt_of_le ?_ hlb
  rw [hunif]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card K := by positivity
  exact div_lt_div_of_pos_right (by linarith) h4pos

/-- **Quantitative asymptotic doubling**: whenever `|M| ≤ √(2^{|K|})`, scaling by `2^{|K|}` gives
`2 - 2 |M| / √(2^{|K|}) ≤ 2^{|K|} * P(y)`, approaching `2` as `|M| / 2^{|K|/2} → 0`. -/
theorem two_pow_mul_phaseInterferenceProb_I_ge {M : Finset (K → Bool)} {y : K → Bool}
    (hy : y ∈ M) (hM : (M.card : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card K)) :
    2 - 2 * (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ Fintype.card K) ≤
      (2 : ℝ) ^ Fintype.card K * phaseInterferenceProb Complex.I Complex.norm_I M y := by
  have hlb := phaseInterferenceProb_I_lower_bound hy hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card K := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card K) := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ Fintype.card K) ^ 2 = (2 : ℝ) ^ Fintype.card K :=
    Real.sq_sqrt (by positivity)
  have h4 : (4 : ℝ) ^ Fintype.card K = (2 : ℝ) ^ Fintype.card K * (2 : ℝ) ^ Fintype.card K := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hcalc :
      (2 : ℝ) ^ Fintype.card K *
          (((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2) /
            (4 : ℝ) ^ Fintype.card K) =
        2 - 2 * (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ Fintype.card K) +
          (M.card : ℝ) ^ 2 / (2 : ℝ) ^ Fintype.card K := by
    rw [h4]
    have h2ne : (2 : ℝ) ^ Fintype.card K ≠ 0 := h2pos.ne'
    have hsne : Real.sqrt ((2 : ℝ) ^ Fintype.card K) ≠ 0 := hsqrt_pos.ne'
    field_simp
    nlinarith [hsq]
  have hnonneg : 0 ≤ (M.card : ℝ) ^ 2 / (2 : ℝ) ^ Fintype.card K := by positivity
  calc
    2 - 2 * (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ Fintype.card K)
        ≤ 2 - 2 * (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ Fintype.card K) +
            (M.card : ℝ) ^ 2 / (2 : ℝ) ^ Fintype.card K := by linarith
    _ = (2 : ℝ) ^ Fintype.card K *
          (((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2) /
            (4 : ℝ) ^ Fintype.card K) := hcalc.symm
    _ ≤ (2 : ℝ) ^ Fintype.card K * phaseInterferenceProb Complex.I Complex.norm_I M y :=
        mul_le_mul_of_nonneg_left hlb h2pos.le

end Circuit

/-! ### Bitwise complement pairs and exact closed-form amplitudes -/

section BitComplBasic

variable {K : Type*}

/-- Bitwise complement `x ↦ !x` on `K → Bool`. -/
def bitCompl (x : K → Bool) : K → Bool := fun i => !x i

@[simp] theorem bitCompl_apply (x : K → Bool) (i : K) : bitCompl x i = !x i :=
  rfl

/-- Bitwise complement is an involution. -/
@[simp] theorem bitCompl_bitCompl (x : K → Bool) : bitCompl (bitCompl x) = x := by
  funext i
  simp [bitCompl]

/-- On a nonempty register, every bit string is distinct from its bitwise complement. -/
theorem ne_bitCompl [Nonempty K] (y : K → Bool) : y ≠ bitCompl y := by
  obtain ⟨i⟩ := ‹Nonempty K›
  intro h
  have hi := congrFun h i
  cases hy : y i <;> simp [bitCompl, hy] at hi

end BitComplBasic

section BitComplFintype

variable {K : Type*} [Fintype K]

/-- The Hamming weight of `bitCompl y` is `|K| - hammingNorm y`. -/
theorem hammingNorm_bitCompl (y : K → Bool) :
    hammingNorm (bitCompl y) = Fintype.card K - hammingNorm y := by
  have h1 : (univ.filter fun i : K => bitCompl y i ≠ 0) =
      univ.filter fun i : K => ¬(y i ≠ 0) := by
    ext i
    cases y i <;> simp [bitCompl]
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
    (p := fun i => y i ≠ 0)
  rw [Finset.card_univ] at hsum
  simp only [hammingNorm, h1]
  omega

/-- The self inner product character satisfies `(-1)^{y ⬝ᵥ y} = (-1)^{hammingNorm y}`. -/
theorem signVal_dotProduct_self (y : K → Bool) :
    ((signVal (y ⬝ᵥ y) : ℝ) : ℂ) = (-1 : ℂ) ^ hammingNorm y := by
  rw [signVal_dotProduct_eq_prod]
  have hcoord (i : K) :
      (if y i then ((signVal (y i) : ℝ) : ℂ) else 1) = if y i then (-1 : ℂ) else 1 := by
    cases y i <;> simp
  simp_rw [hcoord]
  exact (pow_hammingNorm_eq_prod (-1 : ℂ) y).symm

/-- Every bit string is orthogonal to its bitwise complement: `y ⬝ᵥ bitCompl y = false`. -/
@[simp] theorem dotProduct_bitCompl_self (y : K → Bool) : y ⬝ᵥ bitCompl y = false := by
  rw [dotProduct]
  have hzero : ∀ i : K, y i * bitCompl y i = 0 := fun i => by
    change (y i && !y i) = false
    cases y i <;> rfl
  rw [Finset.sum_eq_zero fun i _ => hzero i]
  rfl

/-- **Exact complement-pair interference sum** for `c = Complex.I`:
`i^{w(y)} (-1)^{y ⬝ᵥ y} + i^{w(!y)} (-1)^{y ⬝ᵥ !y} = (-1)^{w(y)} i^{w(y)} (1 + i^{|K|})`. -/
theorem complementPairSum_I_eq (y : K → Bool) :
    Complex.I ^ hammingNorm y * ((signVal (y ⬝ᵥ y) : ℝ) : ℂ) +
        Complex.I ^ hammingNorm (bitCompl y) * ((signVal (y ⬝ᵥ bitCompl y) : ℝ) : ℂ) =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ hammingNorm y *
        (1 + Complex.I ^ Fintype.card K) := by
  rw [signVal_dotProduct_self, dotProduct_bitCompl_self, signVal_false, Complex.ofReal_one,
    mul_one, hammingNorm_bitCompl]
  have hle : hammingNorm y ≤ Fintype.card K := hammingNorm_le_card_fintype
  have hpow : Complex.I ^ (Fintype.card K - hammingNorm y) =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ (hammingNorm y + Fintype.card K) := by
    have heq : hammingNorm y + Fintype.card K =
        2 * hammingNorm y + (Fintype.card K - hammingNorm y) := by
      omega
    rw [heq, pow_add, pow_mul, Complex.I_sq, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hpow, pow_add]
  ring

end BitComplFintype

section ComplementPair

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Exact `filteredPhaseWalshSum` for a complement pair `{y, bitCompl y}` when `|K| = 2 * m`. -/
theorem filteredPhaseWalshSum_complementPair_even [Nonempty K] {m : ℕ}
    (hcard : Fintype.card K = 2 * m) (y : K → Bool) :
    filteredPhaseWalshSum Complex.I ({y, bitCompl y} : Finset (K → Bool)) y =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ hammingNorm y *
        (Complex.I ^ m * (2 : ℂ) ^ m - (1 + Complex.I ^ (2 * m))) := by
  rw [filteredPhaseWalshSum_eq_sub, Finset.sum_pair (ne_bitCompl y), complementPairSum_I_eq,
    phaseWalshSum_I_even hcard, hcard, pow_add]
  ring

/-- Exact `filteredPhaseWalshSum` for a complement pair `{y, bitCompl y}` when
`|K| = 2 * m + 1`. -/
theorem filteredPhaseWalshSum_complementPair_odd [Nonempty K] {m : ℕ}
    (hcard : Fintype.card K = 2 * m + 1) (y : K → Bool) :
    filteredPhaseWalshSum Complex.I ({y, bitCompl y} : Finset (K → Bool)) y =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ hammingNorm y *
        (Complex.I ^ m * (2 : ℂ) ^ m * (1 + Complex.I) - (1 + Complex.I ^ (2 * m + 1))) := by
  rw [filteredPhaseWalshSum_eq_sub, Finset.sum_pair (ne_bitCompl y), complementPairSum_I_eq,
    phaseWalshSum_I_odd hcard, hcard, pow_add]
  ring

/-- **Amplitude-doubling lower bound for a complement pair**: for `|K| ≥ 2`, measuring the
controlled-Hadamard `S`-layer interference state yields `y` with probability at least
`(2^{|K|} + (√(2^{|K|}) - 2)²) / 4^{|K|}`. -/
theorem phaseInterferenceProb_complementPair_lower_bound (hcard : 2 ≤ Fintype.card K)
    (y : K → Bool) :
    ((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - 2) ^ 2) /
        (4 : ℝ) ^ Fintype.card K ≤
      phaseInterferenceProb Complex.I Complex.norm_I ({y, bitCompl y} : Finset (K → Bool)) y := by
  have : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  have hpair_card : ({y, bitCompl y} : Finset (K → Bool)).card = 2 :=
    Finset.card_pair (ne_bitCompl y)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ Fintype.card K := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ Fintype.card K from Nat.pow_le_pow_right (by norm_num) hcard)
  have h2 : (2 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card K) := by
    nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlb := phaseInterferenceProb_I_lower_bound
    (M := ({y, bitCompl y} : Finset (K → Bool))) (y := y) (by simp)
    (by rw [hpair_card]; exact_mod_cast h2)
  rw [hpair_card] at hlb
  exact_mod_cast hlb

/-! ### Complement-symmetric sets and weighted equal-sum partitions -/

/-- A subset `M` of the Boolean cube `K → Bool` is **complement-symmetric** if it is closed under
bitwise complement. -/
def IsComplementSymmetric (M : Finset (K → Bool)) : Prop :=
  ∀ x : K → Bool, x ∈ M ↔ bitCompl x ∈ M

/-- The total weight of the subset of `K` indicated by `x : K → Bool` under weights
`w : K → ℕ`. -/
def subsetWeight (w : K → ℕ) (x : K → Bool) : ℕ :=
  ∑ i : K, if x i then w i else 0

/-- The set of equal-weight bipartitions of `(K, w)`: bit strings whose chosen subset and its
complement have equal total weight. -/
def equalWeightSubsets (w : K → ℕ) : Finset (K → Bool) :=
  univ.filter fun x => subsetWeight w x = subsetWeight w (bitCompl x)

/-- **Equal-weight bipartitions are complement-symmetric**: `x` is a balanced partition iff
`bitCompl x` is. -/
theorem isComplementSymmetric_equalWeightSubsets (w : K → ℕ) :
    IsComplementSymmetric (equalWeightSubsets w) := by
  intro x
  simp only [equalWeightSubsets, Finset.mem_filter, Finset.mem_univ, true_and, bitCompl_bitCompl,
    eq_comm]

end ComplementPair

/-! ### Concrete non-vacuity witness on 3 qubits -/

/-- Worked 3-qubit witness: for weights `w = ![1, 1, 2]` on `Fin 3`, the equal-weight partitions
form the complement pair `{y, bitCompl y}` with `y = ![true, true, false]`, the `true`-branch
interference amplitude is `3 - 3 * i`, and `y` is measured with probability `26 / 64` (exceeding
the uniform probability `1 / 8 = 8 / 64` by more than a factor of three). -/
theorem equalWeightSubsets_fin3_witness :
    let w : Fin 3 → ℕ := ![1, 1, 2]
    let y : Fin 3 → Bool := ![true, true, false]
    equalWeightSubsets w = {y, bitCompl y} ∧
    filteredPhaseWalshSum Complex.I (equalWeightSubsets w) y = 3 - 3 * Complex.I ∧
    phaseInterferenceProb Complex.I Complex.norm_I (equalWeightSubsets w) y = 26 / 64 := by
  intro w y
  have heq : equalWeightSubsets w = {y, bitCompl y} := by
    ext x
    have hx : x = ![x 0, x 1, x 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    generalize x 0 = b0
    generalize x 1 = b1
    generalize x 2 = b2
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hcard : Fintype.card (Fin 3) = 2 * 1 + 1 := by simp
  have hw : hammingNorm y = 2 := by decide
  have hI5 : Complex.I ^ 5 = Complex.I := by
    rw [pow_succ, Complex.I_pow_four, one_mul]
  have hamp : filteredPhaseWalshSum Complex.I (equalWeightSubsets w) y = 3 - 3 * Complex.I := by
    rw [heq, filteredPhaseWalshSum_complementPair_odd hcard y, hw]
    ring_nf
    rw [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, hI5]
    ring
  refine ⟨heq, hamp, ?_⟩
  have hy : y ∈ equalWeightSubsets w := by
    rw [heq]
    simp
  rw [phaseInterferenceProb_of_mem Complex.norm_I hy, hamp]
  have hnormsq : ‖(3 : ℂ) - 3 * Complex.I‖ ^ 2 = 18 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  rw [hnormsq, Fintype.card_fin]
  norm_num

end Cslib.Quantum
