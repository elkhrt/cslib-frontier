/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum $k$-SAT and Product-State Quantum $k$-SAT

Rank-one $k$-local quantum projectors, frustration-free local Hamiltonians, Quantum $k$-SAT, and
Product-State Quantum $k$-SAT on `Cslib.Quantum.Qubits n`.

An instance of Quantum $k$-SAT on $n$ qubits consists of a finite list of rank-one projectors
$\Pi_j = (|v_j\rangle\langle v_j|)_{S_j} \otimes I_{S_j^c}$, each acting nontrivially on an ordered
subset $S_j$ of $k$ distinct wires via `Cslib.Quantum.splitEquiv`. An instance is frustration-free
satisfiable when some unit $n$-qubit state lies in the simultaneous kernel of all projectors, and
product-state satisfiable when such a simultaneous kernel vector factors as a tensor product of $n$
single-qubit unit states.

## Main definitions

* `CslibFrontier.Quantum.SingleQubit`: single-qubit Hilbert space `EuclideanSpace ℂ Bool`.
* `CslibFrontier.Quantum.productState`: $n$-fold tensor product of single-qubit vectors in
  `Cslib.Quantum.Qubits n`.
* `CslibFrontier.Quantum.blochState`: Bloch-sphere parameterization of single-qubit states.
* `CslibFrontier.Quantum.RankOneProjector`: $k$-local rank-one projector acting on $k$ distinct
  wires of an $n$-qubit register.
* `CslibFrontier.Quantum.QuantumKSATInstance`: finite collection of $k$-local rank-one projectors,
  with associated frustration-free `hamiltonian`, `Satisfiable`, and `ProductSatisfiable`
  predicates.

## Main results

* `CslibFrontier.Quantum.norm_productState`: Euclidean norm multiplicativity across tensor factors.
* `CslibFrontier.Quantum.exists_phase_blochState`: completeness of Bloch-sphere coordinates on unit
  single-qubit states up to a global unit phase.
* `CslibFrontier.Quantum.RankOneProjector.isSymmetric_projector` and
  `CslibFrontier.Quantum.RankOneProjector.projector_idem`: Hermitian symmetry and idempotence of
  embedded $k$-local rank-one projectors.
* `CslibFrontier.Quantum.RankOneProjector.projector_productState_eq_zero_iff`: local amplitude
  characterization of projector annihilation on unit product states.
* `CslibFrontier.Quantum.QuantumKSATInstance.productSatisfiable_iff_exists_bloch`: equivalence
  between product-state satisfiability and existence of orthogonal Bloch-angle tuples.
* `CslibFrontier.Quantum.exists_satisfiable_not_productSatisfiable`: strict separation between
  frustration-free Quantum $2$-SAT satisfiability and Product-State Quantum $2$-SAT satisfiability
  on two qubits via the antisymmetric singlet state.
-/

public section

namespace CslibFrontier.Quantum

open Cslib.Quantum Finset
open scoped InnerProductSpace Real

/-- Single-qubit state space `ℂ²`, indexed by computational basis bits. -/
abbrev SingleQubit : Type := EuclideanSpace ℂ Bool

/-- Tensor product `⨂_{j=0}^{n-1} |ψ_j⟩` of `n` single-qubit vectors in `Qubits n`. -/
noncomputable def productState {n : ℕ} (ψ : Fin n → SingleQubit) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦ ∏ j : Fin n, (ψ j).ofLp (x j)

@[simp]
theorem productState_apply {n : ℕ} (ψ : Fin n → SingleQubit) (x : Fin n → Bool) :
    (productState ψ).ofLp x = ∏ j : Fin n, (ψ j).ofLp (x j) := by
  rfl

/-- Componentwise phase multiplication factors out of `productState`. -/
theorem productState_smul {n : ℕ} (u : Fin n → ℂ) (ψ : Fin n → SingleQubit) :
    productState (fun j ↦ u j • ψ j) = (∏ j : Fin n, u j) • productState ψ := by
  ext x
  simp only [productState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]

/-- Squared Euclidean norm of `productState ψ` equals the product of factor squared norms. -/
theorem norm_sq_productState {n : ℕ} (ψ : Fin n → SingleQubit) :
    ‖productState ψ‖ ^ 2 = ∏ j : Fin n, ‖ψ j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [productState_apply, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) ↦ ‖(ψ j).ofLp b‖ ^ 2)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (EuclideanSpace.norm_sq_eq (ψ j)).symm

/-- Euclidean norm of `productState ψ` equals `∏ j, ‖ψ j‖`. -/
theorem norm_productState {n : ℕ} (ψ : Fin n → SingleQubit) :
    ‖productState ψ‖ = ∏ j : Fin n, ‖ψ j‖ := by
  have hsq : ‖productState ψ‖ ^ 2 = (∏ j : Fin n, ‖ψ j‖) ^ 2 := by
    rw [norm_sq_productState, Finset.prod_pow]
  have hnn : 0 ≤ ∏ j : Fin n, ‖ψ j‖ := Finset.prod_nonneg fun j _ ↦ norm_nonneg (ψ j)
  exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Tensor product of unit single-qubit states has unit norm. -/
theorem norm_productState_of_unit {n : ℕ} {ψ : Fin n → SingleQubit}
    (hψ : ∀ j, ‖ψ j‖ = 1) : ‖productState ψ‖ = 1 := by
  rw [norm_productState]
  simp only [hψ, Finset.prod_const_one]

/-- Single-qubit state in Bloch coordinates `cos(θ / 2)|0⟩ + e^{iφ} sin(θ / 2)|1⟩`. -/
noncomputable def blochState (θ φ : ℝ) : SingleQubit :=
  (Real.cos (θ / 2) : ℂ) • ket false +
    (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) • ket true

@[simp]
theorem blochState_apply_false (θ φ : ℝ) :
    (blochState θ φ).ofLp false = (Real.cos (θ / 2) : ℂ) := by
  simp [blochState]

@[simp]
theorem blochState_apply_true (θ φ : ℝ) :
    (blochState θ φ).ofLp true = Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
  simp [blochState]

@[simp]
theorem norm_blochState (θ φ : ℝ) : ‖blochState θ φ‖ = 1 := by
  have hsq : ‖blochState θ φ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, blochState_apply_false, blochState_apply_true,
      norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, _root_.sq_abs, _root_.sq_abs, add_comm,
      Real.cos_sq_add_sin_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma exists_polar_angle_Ico (z : ℂ) :
    ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  by_cases hz : z = 0
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    simp [hz]
  · let α := Complex.arg z
    have hα : α ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
    have heq : (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    by_cases hnonneg : 0 ≤ α
    · refine ⟨α, ⟨hnonneg, by linarith [hα.2, Real.pi_pos]⟩, ?_⟩
      simpa [mul_comm] using heq.symm
    · push Not at hnonneg
      refine ⟨α + 2 * Real.pi, ⟨by linarith [hα.1], by linarith⟩, ?_⟩
      have hexp : Complex.exp (Complex.I * ((α + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp ((α : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          show Complex.I * ((α : ℂ) + 2 * ↑Real.pi) = (α : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I
            by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp, heq]

/-- Every unit single-qubit vector decomposes as `u • blochState θ φ` for a unit phase `‖u‖ = 1`
with `θ ∈ [0, π]` and `φ ∈ [0, 2π)`. -/
theorem exists_phase_blochState {ψ : SingleQubit} (hψ : ‖ψ‖ = 1) :
    ∃ (u : ℂ) (θ φ : ℝ),
      ‖u‖ = 1 ∧ θ ∈ Set.Icc 0 Real.pi ∧ φ ∈ Set.Ico 0 (2 * Real.pi) ∧
      ψ = u • blochState θ φ := by
  have hsum : ‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [Fintype.sum_bool, hψ, one_pow] at h
    linarith
  let r₀ := ‖ψ.ofLp false‖
  let r₁ := ‖ψ.ofLp true‖
  have hr₀_nn : 0 ≤ r₀ := norm_nonneg _
  have hr₁_nn : 0 ≤ r₁ := norm_nonneg _
  have hr₀_le : r₀ ≤ 1 := by nlinarith [sq_nonneg r₁]
  let θ := 2 * Real.arccos r₀
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity [Real.arccos_nonneg r₀], ?_⟩
    have := Real.arccos_le_pi_div_two.mpr hr₀_nn
    linarith
  have hcos : Real.cos (θ / 2) = r₀ := by
    rw [show θ / 2 = Real.arccos r₀ by ring]
    exact Real.cos_arccos (by linarith) hr₀_le
  have hsin : Real.sin (θ / 2) = r₁ := by
    rw [show θ / 2 = Real.arccos r₀ by ring, Real.sin_arccos]
    have h1 : 1 - r₀ ^ 2 = r₁ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hr₁_nn]
  obtain ⟨φ₀, _, hψ0⟩ := exists_polar_angle_Ico (ψ.ofLp false)
  let u := Complex.exp (Complex.I * (φ₀ : ℂ))
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal φ₀
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
  obtain ⟨φ, hφ_mem, hψ1⟩ := exists_polar_angle_Ico (u⁻¹ * ψ.ofLp true)
  have hnorm_u1 : ‖u⁻¹ * ψ.ofLp true‖ = r₁ := by
    rw [norm_mul, norm_inv, hu_norm, inv_one, one_mul]
  refine ⟨u, θ, φ, hu_norm, hθ_mem, hφ_mem, ?_⟩
  ext b
  cases b
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, blochState_apply_false, smul_eq_mul, hcos]
    simpa [u, r₀, mul_comm] using hψ0
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, blochState_apply_true, smul_eq_mul, hsin]
    calc
      ψ.ofLp true = u * (u⁻¹ * ψ.ofLp true) := by field_simp [hu_ne]
      _ = u * ((r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by rw [hψ1, hnorm_u1]
      _ = u * (Complex.exp (Complex.I * (φ : ℂ)) * (r₁ : ℂ)) := by ring

/-- Rank-one $k$-local projector `(|v⟩⟨v|)_S ⊗ I_{Sᶜ}` acting on $k$ distinct wires of
`Qubits n`. -/
@[ext]
structure RankOneProjector (n k : ℕ) where
  /-- Ordered support of $k$ distinct qubit indices in `Fin n`. -/
  support : Fin k ↪ Fin n
  /-- Unit vector `|v⟩ ∈ Qubits k` spanning the 1-dimensional projected subspace. -/
  vec : Qubits k
  /-- Unit-norm condition `‖vec‖ = 1`. -/
  norm_vec : ‖vec‖ = 1

namespace RankOneProjector

variable {n k : ℕ}

/-- Complement bit assignments outside `support`. -/
abbrev RestBits (s : Fin k ↪ Fin n) : Type := {j : Fin n // ¬∃ i, s i = j} → Bool

/-- Fiber slice of an $n$-qubit vector along fixed complement bits `r`. -/
noncomputable def sliceState (s : Fin k ↪ Fin n) (Ψ : Qubits n) (r : RestBits s) : Qubits k :=
  WithLp.toLp 2 fun y : Fin k → Bool ↦ Ψ.ofLp ((splitEquiv s).symm (y, r))

@[simp]
theorem sliceState_apply (s : Fin k ↪ Fin n) (Ψ : Qubits n) (r : RestBits s)
    (y : Fin k → Bool) :
    (sliceState s Ψ r).ofLp y = Ψ.ofLp ((splitEquiv s).symm (y, r)) := by
  rfl

private lemma sliceState_add (s : Fin k ↪ Fin n) (Ψ Φ : Qubits n) (r : RestBits s) :
    sliceState s (Ψ + Φ) r = sliceState s Ψ r + sliceState s Φ r := by
  ext y
  rfl

private lemma sliceState_smul (s : Fin k ↪ Fin n) (a : ℂ) (Ψ : Qubits n) (r : RestBits s) :
    sliceState s (a • Ψ) r = a • sliceState s Ψ r := by
  ext y
  rfl

/-- Underlying linear endomorphism of `(|v⟩⟨v|)_S ⊗ I_{Sᶜ}` on `Qubits n`. -/
noncomputable def projectorLinearMap (c : RankOneProjector n k) : Qubits n →ₗ[ℂ] Qubits n where
  toFun Ψ := WithLp.toLp 2 fun x : Fin n → Bool ↦
    ⟪c.vec, sliceState c.support Ψ (splitEquiv c.support x).2⟫_ℂ *
      c.vec.ofLp ((splitEquiv c.support x).1)
  map_add' Ψ Φ := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply, sliceState_add, inner_add_right, add_mul]
  map_smul' a Ψ := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, sliceState_smul, inner_smul_right, RingHom.id_apply,
      smul_eq_mul, mul_assoc]

/-- Bounded linear operator on `Qubits n` induced by `c`. -/
noncomputable def projector (c : RankOneProjector n k) : Qubits n →L[ℂ] Qubits n :=
  c.projectorLinearMap.toContinuousLinearMap

@[simp]
theorem projector_apply (c : RankOneProjector n k) (Ψ : Qubits n) (x : Fin n → Bool) :
    (c.projector Ψ).ofLp x =
      ⟪c.vec, sliceState c.support Ψ (splitEquiv c.support x).2⟫_ℂ *
        c.vec.ofLp (x ∘ c.support) := by
  rfl

private lemma sliceState_projector (c : RankOneProjector n k) (Ψ : Qubits n)
    (r : RestBits c.support) :
    sliceState c.support (c.projector Ψ) r =
      ⟪c.vec, sliceState c.support Ψ r⟫_ℂ • c.vec := by
  ext y
  have hfst : (splitEquiv c.support).symm (y, r) ∘ c.support = y := by
    change ((splitEquiv c.support ((splitEquiv c.support).symm (y, r))).1) = y
    rw [(splitEquiv c.support).apply_symm_apply]
  have hsnd : ((splitEquiv c.support ((splitEquiv c.support).symm (y, r))).2) = r := by
    rw [(splitEquiv c.support).apply_symm_apply]
  change (c.projector Ψ).ofLp ((splitEquiv c.support).symm (y, r)) = _
  rw [projector_apply, hsnd, hfst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Decomposition of `⟪Φ, c.projector Ψ⟫_ℂ` across complement bit assignments. -/
theorem inner_projector_right (c : RankOneProjector n k) (Φ Ψ : Qubits n) :
    ⟪Φ, c.projector Ψ⟫_ℂ =
      ∑ r : RestBits c.support,
        star ⟪c.vec, sliceState c.support Φ r⟫_ℂ * ⟪c.vec, sliceState c.support Ψ r⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [← (splitEquiv c.support).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : ∀ y : Fin k → Bool,
      (c.projector Ψ).ofLp ((splitEquiv c.support).symm (y, r)) =
        ⟪c.vec, sliceState c.support Ψ r⟫_ℂ * c.vec.ofLp y := fun y ↦ by
    have h := congrArg (fun w : Qubits k ↦ w.ofLp y) (sliceState_projector c Ψ r)
    simpa [smul_eq_mul] using h
  have hstar_inner : star ⟪c.vec, sliceState c.support Φ r⟫_ℂ =
      ∑ y : Fin k → Bool, c.vec.ofLp y * star (Φ.ofLp ((splitEquiv c.support).symm (y, r))) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum, star_mul',
      Pi.star_apply, star_star, sliceState_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hstar_inner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Pi.star_apply, hr y]
  ring

/-- Hermitian symmetry of `c.projector`. -/
theorem isSymmetric_projector (c : RankOneProjector n k) :
    (c.projector : Qubits n →ₗ[ℂ] Qubits n).IsSymmetric := by
  intro Φ Ψ
  change ⟪c.projector Φ, Ψ⟫_ℂ = ⟪Φ, c.projector Ψ⟫_ℂ
  rw [← inner_conj_symm (c.projector Φ) Ψ, inner_projector_right, inner_projector_right, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change star (star ⟪c.vec, sliceState c.support Ψ r⟫_ℂ * ⟪c.vec, sliceState c.support Φ r⟫_ℂ) = _
  simp only [star_mul', star_star, mul_comm]

/-- Idempotence `c.projector (c.projector Ψ) = c.projector Ψ`. -/
@[simp]
theorem projector_idem (c : RankOneProjector n k) (Ψ : Qubits n) :
    c.projector (c.projector Ψ) = c.projector Ψ := by
  have hv : ⟪c.vec, c.vec⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, c.norm_vec]
    norm_num
  ext x
  simp only [projector_apply, sliceState_projector, inner_smul_right, hv, mul_one]

/-- Squared norm `‖c.projector Ψ‖ ^ 2` equals `RCLike.re ⟪c.projector Ψ, Ψ⟫_ℂ`. -/
theorem norm_sq_projector (c : RankOneProjector n k) (Ψ : Qubits n) :
    ‖c.projector Ψ‖ ^ 2 = RCLike.re ⟪c.projector Ψ, Ψ⟫_ℂ := by
  have hidem : ⟪c.projector Ψ, c.projector Ψ⟫_ℂ = ⟪c.projector Ψ, Ψ⟫_ℂ := by
    calc
      ⟪c.projector Ψ, c.projector Ψ⟫_ℂ =
        ⟪(c.projector : Qubits n →ₗ[ℂ] Qubits n) (c.projector Ψ), Ψ⟫_ℂ :=
        (c.isSymmetric_projector (c.projector Ψ) Ψ).symm
      _ = ⟪c.projector Ψ, Ψ⟫_ℂ := by
        change ⟪c.projector (c.projector Ψ), Ψ⟫_ℂ = _
        rw [projector_idem]
  have h := congrArg RCLike.re hidem
  rwa [inner_self_eq_norm_sq] at h

/-- Fiber slice of a product state factors into its complement scalar and restricted product
state. -/
theorem sliceState_productState (s : Fin k ↪ Fin n) (ψ : Fin n → SingleQubit)
    (r : RestBits s) :
    sliceState s (productState ψ) r =
      (∏ j : {j : Fin n // ¬∃ i, s i = j}, (ψ j.1).ofLp (r j)) • productState (ψ ∘ s) := by
  ext y
  simp only [sliceState_apply, productState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply]
  let p : Fin n → Prop := fun j ↦ ∃ i, s i = j
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have h1 : (∏ j ∈ Finset.univ.filter p, (ψ j).ofLp ((splitEquiv s).symm (y, r) j)) =
      ∏ i : Fin k, (ψ (s i)).ofLp (y i) := by
    have hmap : Finset.univ.map s = Finset.univ.filter p := by
      ext j
      simp [p]
    rw [← hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [splitEquiv_symm_apply_wire]
  have h2 : (∏ j : {j : Fin n // ¬∃ i, s i = j}, (ψ j.1).ofLp (r j)) =
      ∏ j ∈ Finset.univ.filter (fun j ↦ ¬p j), (ψ j).ofLp ((splitEquiv s).symm (y, r) j) := by
    refine Finset.prod_bij (fun (j : {j : Fin n // ¬∃ i, s i = j}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    rw [splitEquiv_symm_apply_of_not s y r j.1 j.2]
  rw [h1, ← h2, mul_comm]

/-- Squared norm of `c.projector (productState ψ)` for unit factors `ψ`. -/
theorem norm_sq_projector_productState (c : RankOneProjector n k) {ψ : Fin n → SingleQubit}
    (hψ : ∀ j, ‖ψ j‖ = 1) :
    ‖c.projector (productState ψ)‖ ^ 2 = ‖⟪c.vec, productState (ψ ∘ c.support)⟫_ℂ‖ ^ 2 := by
  have hexp : RCLike.re ⟪c.projector (productState ψ), productState ψ⟫_ℂ =
      ∑ r : RestBits c.support, ‖⟪c.vec, sliceState c.support (productState ψ) r⟫_ℂ‖ ^ 2 := by
    have hsymm : ⟪c.projector (productState ψ), productState ψ⟫_ℂ =
        ⟪productState ψ, c.projector (productState ψ)⟫_ℂ :=
      c.isSymmetric_projector (productState ψ) (productState ψ)
    rw [hsymm, inner_projector_right, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change RCLike.re ((starRingEnd ℂ) ⟪c.vec, sliceState c.support (productState ψ) r⟫_ℂ *
      ⟪c.vec, sliceState c.support (productState ψ) r⟫_ℂ) = _
    rw [mul_comm, Complex.mul_conj']
    norm_cast
  rw [norm_sq_projector, hexp]
  simp_rw [sliceState_productState, inner_smul_right, norm_mul, mul_pow]
  rw [← Finset.sum_mul]
  have hrest : (∑ r : RestBits c.support,
      ‖∏ j : {j : Fin n // ¬∃ i, c.support i = j}, (ψ j.1).ofLp (r j)‖ ^ 2) = 1 := by
    simp_rw [norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum
      (fun (j : {j : Fin n // ¬∃ i, c.support i = j}) (b : Bool) ↦ ‖(ψ j.1).ofLp b‖ ^ 2)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [← EuclideanSpace.norm_sq_eq (ψ j.1), hψ j.1, one_pow]
  rw [hrest, one_mul]

/-- A unit product state lies in the kernel of `c.projector` iff its restricted factor product is
orthogonal to `c.vec`. -/
theorem projector_productState_eq_zero_iff (c : RankOneProjector n k) {ψ : Fin n → SingleQubit}
    (hψ : ∀ j, ‖ψ j‖ = 1) :
    c.projector (productState ψ) = 0 ↔ ⟪c.vec, productState (ψ ∘ c.support)⟫_ℂ = 0 := by
  have h := norm_sq_projector_productState c hψ
  constructor
  · intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  · intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

end RankOneProjector

/-- An instance of Quantum $k$-SAT on $n$ qubits. -/
@[ext]
structure QuantumKSATInstance (n k : ℕ) where
  /-- List of $k$-local rank-one projector constraints. -/
  projectors : List (RankOneProjector n k)

namespace QuantumKSATInstance

variable {n k : ℕ}

/-- Local Hamiltonian `∑_{c ∈ projectors} c.projector`. -/
noncomputable def hamiltonian (Q : QuantumKSATInstance n k) : Qubits n →L[ℂ] Qubits n :=
  (Q.projectors.map RankOneProjector.projector).sum

/-- Frustration-free satisfiability: existence of a unit $n$-qubit vector annihilated by all
projectors in `Q`. -/
def Satisfiable (Q : QuantumKSATInstance n k) : Prop :=
  ∃ Ψ : Qubits n, ‖Ψ‖ = 1 ∧ ∀ c ∈ Q.projectors, c.projector Ψ = 0

/-- Product-state satisfiability: existence of $n$ unit single-qubit states whose tensor product is
annihilated by all projectors in `Q`. -/
def ProductSatisfiable (Q : QuantumKSATInstance n k) : Prop :=
  ∃ ψ : Fin n → SingleQubit,
    (∀ j, ‖ψ j‖ = 1) ∧ ∀ c ∈ Q.projectors, c.projector (productState ψ) = 0

/-- Every product-satisfiable instance is frustration-free satisfiable. -/
theorem ProductSatisfiable.satisfiable {Q : QuantumKSATInstance n k}
    (h : Q.ProductSatisfiable) : Q.Satisfiable := by
  rcases h with ⟨ψ, hψ, hsat⟩
  exact ⟨productState ψ, norm_productState_of_unit hψ, hsat⟩

/-- Equivalence between `ProductSatisfiable` and existence of Bloch angles `θ_j ∈ [0, π]` and
`φ_j ∈ [0, 2π)` annihilating all local constraint amplitudes. -/
theorem productSatisfiable_iff_exists_bloch (Q : QuantumKSATInstance n k) :
    Q.ProductSatisfiable ↔
      ∃ θ φ : Fin n → ℝ,
        (∀ j, θ j ∈ Set.Icc 0 Real.pi ∧ φ j ∈ Set.Ico 0 (2 * Real.pi)) ∧
        ∀ c ∈ Q.projectors,
          ⟪c.vec, productState (fun i ↦ blochState (θ (c.support i)) (φ (c.support i)))⟫_ℂ = 0 := by
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    choose u θ φ hu hθ hφ hψ_eq using fun j ↦ exists_phase_blochState (hψ j)
    refine ⟨θ, φ, fun j ↦ ⟨hθ j, hφ j⟩, fun c hc ↦ ?_⟩
    have hzero : ⟪c.vec, productState (ψ ∘ c.support)⟫_ℂ = 0 :=
      (c.projector_productState_eq_zero_iff hψ).mp (hsat c hc)
    have hcomp : productState (ψ ∘ c.support) =
        (∏ i : Fin k, u (c.support i)) •
          productState (fun i ↦ blochState (θ (c.support i)) (φ (c.support i))) := by
      have hfun : (ψ ∘ c.support) =
          fun i ↦ u (c.support i) • blochState (θ (c.support i)) (φ (c.support i)) :=
        funext fun i ↦ hψ_eq (c.support i)
      rw [hfun, productState_smul]
    rw [hcomp, inner_smul_right] at hzero
    have hprod_ne : (∏ i : Fin k, u (c.support i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        norm_ne_zero_iff.mp ((hu (c.support i)).symm ▸ one_ne_zero)
    exact (mul_eq_zero.mp hzero).resolve_left hprod_ne
  · rintro ⟨θ, φ, _, hortho⟩
    refine ⟨fun j ↦ blochState (θ j) (φ j), fun j ↦ norm_blochState (θ j) (φ j), fun c hc ↦ ?_⟩
    exact (c.projector_productState_eq_zero_iff (fun j ↦ norm_blochState (θ j) (φ j))).mpr
      (hortho c hc)

end QuantumKSATInstance

/-- Strict separation on two qubits: there exists a Quantum $2$-SAT instance that is
frustration-free satisfiable (by an entangled singlet state) yet has no satisfying product state. -/
theorem exists_satisfiable_not_productSatisfiable :
    ∃ Q : QuantumKSATInstance 2 2, Q.Satisfiable ∧ ¬ Q.ProductSatisfiable := by
  let b00 : Fin 2 → Bool := ![false, false]
  let b01 : Fin 2 → Bool := ![false, true]
  let b10 : Fin 2 → Bool := ![true, false]
  let b11 : Fin 2 → Bool := ![true, true]
  have hb01_10 : b01 ≠ b10 := fun h ↦ by have := congrFun h 0; simp [b01, b10] at this
  have hb00_01 : b00 ≠ b01 := fun h ↦ by have := congrFun h 1; simp [b00, b01] at this
  have hb00_10 : b00 ≠ b10 := fun h ↦ by have := congrFun h 0; simp [b00, b10] at this
  have hb11_01 : b11 ≠ b01 := fun h ↦ by have := congrFun h 0; simp [b11, b01] at this
  have hb11_10 : b11 ≠ b10 := fun h ↦ by have := congrFun h 1; simp [b11, b10] at this
  let invSqrt2 : ℝ := (Real.sqrt 2)⁻¹
  let trip : Qubits 2 := (invSqrt2 : ℂ) • ket b01 + (invSqrt2 : ℂ) • ket b10
  let sing : Qubits 2 := (invSqrt2 : ℂ) • ket b01 - (invSqrt2 : ℂ) • ket b10
  have hnorm_ket (b : Fin 2 → Bool) : ‖ket b‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single b]
    · simp [ket_apply]
    · intro x _ hx; simp [ket_apply, hx]
    · intro h; exact False.elim (h (Finset.mem_univ b))
  have hnorm_trip : ‖trip‖ = 1 := by
    have hsq : ‖trip‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : ({b01, b10} : Finset (Fin 2 → Bool)) ⊆ Finset.univ := subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hb01_10]
        have ht01 : trip.ofLp b01 = (invSqrt2 : ℂ) := by simp [trip, ket_apply, hb01_10]
        have ht10 : trip.ofLp b10 = (invSqrt2 : ℂ) := by simp [trip, ket_apply, hb01_10.symm]
        rw [ht01, ht10, Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs]
        dsimp [invSqrt2]
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · intro x _ hx
        have hx1 : x ≠ b01 := fun h ↦ hx (by simp [h])
        have hx2 : x ≠ b10 := fun h ↦ hx (by simp [h])
        have htx : trip.ofLp x = 0 := by simp [trip, ket_apply, hx1, hx2]
        simp [htx]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnorm_sing : ‖sing‖ = 1 := by
    have hsq : ‖sing‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : ({b01, b10} : Finset (Fin 2 → Bool)) ⊆ Finset.univ := subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hb01_10]
        have hs01 : sing.ofLp b01 = (invSqrt2 : ℂ) := by simp [sing, ket_apply, hb01_10]
        have hs10 : sing.ofLp b10 = -(invSqrt2 : ℂ) := by simp [sing, ket_apply, hb01_10.symm]
        rw [hs01, hs10, norm_neg, Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs]
        dsimp [invSqrt2]
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · intro x _ hx
        have hx1 : x ≠ b01 := fun h ↦ hx (by simp [h])
        have hx2 : x ≠ b10 := fun h ↦ hx (by simp [h])
        have hsx : sing.ofLp x = 0 := by simp [sing, ket_apply, hx1, hx2]
        simp [hsx]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let c0 : RankOneProjector 2 2 := ⟨Function.Embedding.refl _, ket b00, hnorm_ket b00⟩
  let c1 : RankOneProjector 2 2 := ⟨Function.Embedding.refl _, ket b11, hnorm_ket b11⟩
  let c2 : RankOneProjector 2 2 := ⟨Function.Embedding.refl _, trip, hnorm_trip⟩
  refine ⟨⟨[c0, c1, c2]⟩, ⟨sing, hnorm_sing, ?_⟩, ?_⟩
  · intro c hc
    have hslice_id : ∀ r : RankOneProjector.RestBits (Function.Embedding.refl (Fin 2)),
        RankOneProjector.sliceState (Function.Embedding.refl (Fin 2)) sing r = sing := by
      intro r
      ext y
      simp only [RankOneProjector.sliceState_apply]
      have harg : (splitEquiv (Function.Embedding.refl (Fin 2))).symm (y, r) = y := by
        ext j
        simpa using splitEquiv_symm_apply_wire (Function.Embedding.refl (Fin 2)) y r j
      rw [harg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · ext x
      simp only [RankOneProjector.projector_apply, c0, hslice_id, WithLp.ofLp_zero, Pi.zero_apply]
      have h0 : ⟪ket b00, sing⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b00]
        · simp [sing, ket_apply, hb00_01, hb00_10]
        · intro y _ hy; simp [ket_apply, hy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [h0, zero_mul]
    · ext x
      simp only [RankOneProjector.projector_apply, c1, hslice_id, WithLp.ofLp_zero, Pi.zero_apply]
      have h0 : ⟪ket b11, sing⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b11]
        · simp [sing, ket_apply, hb11_01, hb11_10]
        · intro y _ hy; simp [ket_apply, hy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [h0, zero_mul]
    · ext x
      simp only [RankOneProjector.projector_apply, c2, hslice_id, WithLp.ofLp_zero, Pi.zero_apply]
      have h0 : ⟪trip, sing⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hsub : ({b01, b10} : Finset (Fin 2 → Bool)) ⊆ Finset.univ := subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hb01_10]
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
            Pi.smul_apply, Pi.sub_apply, Pi.star_apply, smul_eq_mul, ket_apply, hb01_10,
            hb01_10.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
            trip, sing]
          ring
        · intro y _ hy
          have hy1 : y ≠ b01 := fun h ↦ hy (by simp [h])
          have hy2 : y ≠ b10 := fun h ↦ hy (by simp [h])
          simp [trip, sing, ket_apply, hy1, hy2]
      rw [h0, zero_mul]
  · rintro ⟨ψ, hψ, hsat⟩
    have ho0 := (c0.projector_productState_eq_zero_iff hψ).mp (hsat c0 (by simp))
    have ho1 := (c1.projector_productState_eq_zero_iff hψ).mp (hsat c1 (by simp))
    have ho2 := (c2.projector_productState_eq_zero_iff hψ).mp (hsat c2 (by simp))
    have hp_comp : ψ ∘ Function.Embedding.refl (Fin 2) = ψ := rfl
    simp only [c0, c1, c2, hp_comp] at ho0 ho1 ho2
    have h00 : (ψ 0).ofLp false * (ψ 1).ofLp false = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b00] at ho0
      · simpa [b00, ket_apply, Fin.prod_univ_two] using ho0
      · intro y _ hy; simp [ket_apply, hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h11 : (ψ 0).ofLp true * (ψ 1).ofLp true = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b11] at ho1
      · simpa [b11, ket_apply, Fin.prod_univ_two] using ho1
      · intro y _ hy; simp [ket_apply, hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have htrip : (ψ 0).ofLp false * (ψ 1).ofLp true + (ψ 0).ofLp true * (ψ 1).ofLp false = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at ho2
      have hsub : ({b01, b10} : Finset (Fin 2 → Bool)) ⊆ Finset.univ := subset_univ _
      rw [← Finset.sum_subset hsub] at ho2
      · rw [Finset.sum_pair hb01_10] at ho2
        simp only [trip, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, ket_apply, hb01_10, hb01_10.symm, ↓reduceIte, mul_one,
          mul_zero, add_zero, zero_add, productState_apply, Fin.prod_univ_two, b01, b10,
          Matrix.cons_val_zero, Matrix.cons_val_one] at ho2
        have hinv_ne : star (invSqrt2 : ℂ) ≠ 0 := by
          dsimp [invSqrt2]
          exact star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity))
        rw [← add_mul] at ho2
        exact (mul_eq_zero.mp ho2).resolve_right hinv_ne
      · intro y _ hy
        have hy1 : y ≠ b01 := fun h ↦ hy (by simp [h])
        have hy2 : y ≠ b10 := fun h ↦ hy (by simp [h])
        have hty : trip.ofLp y = 0 := by simp [trip, ket_apply, hy1, hy2]
        simp [Pi.star_apply, hty]
    have hn0 : ‖(ψ 0).ofLp false‖ ^ 2 + ‖(ψ 0).ofLp true‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (ψ 0)
      rw [Fintype.sum_bool, hψ 0, one_pow] at h
      linarith
    have hn1 : ‖(ψ 1).ofLp false‖ ^ 2 + ‖(ψ 1).ofLp true‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (ψ 1)
      rw [Fintype.sum_bool, hψ 1, one_pow] at h
      linarith
    rcases mul_eq_zero.mp h00 with h0f | h1f
    · have h0t_ne : (ψ 0).ofLp true ≠ 0 := fun h0t ↦ by simp [h0f, h0t] at hn0
      have h1t : (ψ 1).ofLp true = 0 := (mul_eq_zero.mp h11).resolve_left h0t_ne
      have h1f_ne : (ψ 1).ofLp false ≠ 0 := fun h1f ↦ by simp [h1f, h1t] at hn1
      rw [h0f, zero_mul, zero_add] at htrip
      exact h0t_ne ((mul_eq_zero.mp htrip).resolve_right h1f_ne)
    · have h1t_ne : (ψ 1).ofLp true ≠ 0 := fun h1t ↦ by simp [h1f, h1t] at hn1
      have h0t : (ψ 0).ofLp true = 0 := (mul_eq_zero.mp h11).resolve_right h1t_ne
      have h0f_ne : (ψ 0).ofLp false ≠ 0 := fun h0f ↦ by simp [h0f, h0t] at hn0
      rw [h1f, mul_zero, add_zero] at htrip
      exact h0f_ne ((mul_eq_zero.mp htrip).resolve_right h1t_ne)

end CslibFrontier.Quantum
