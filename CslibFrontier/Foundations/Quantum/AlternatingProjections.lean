module

public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Projections and Moment Inequalities for Quantum States

Develops spectral moment identities and trace inequalities for alternating products of two
orthogonal projections `P, Q` on a finite-dimensional complex Hilbert space acting on a density
matrix `ρ`.

## Main definitions

- `CslibFrontier.Foundations.Quantum.IsOrthProj`: Hermitian idempotent projection matrices.
- `CslibFrontier.Foundations.Quantum.projSand`: the positive semidefinite sandwich `Q * P * Q`.
- `CslibFrontier.Foundations.Quantum.altMoment`: the `m`-th spectral moment `Tr((Q P Q)^m ρ)`.

## Main results

- `trace_alternating_odd`, `trace_alternating_even`, `trace_proj_alternating_even`: spectral
  moment identities relating alternating projection products to powers of `Q P Q`.
- `single_game_bound_1`: `Tr(P ρ) ≤ (Tr((P Q)^k ρ (Q P)^k))^{1 / (2k - 1)}`.
- `single_game_bound_2`: domination bound
  `Tr(P ρ_adv) ≤ 2 · (Tr((P Q)^S ρ_unif (Q P)^S))^{1 / (2S - 1)}`
  whenever `ρ_adv ≤ 2^S ρ_unif` in the Loewner order.
- `alternative_game_monotone`, `altMoment_rpow_le_ratio`: log-convexity and ratio monotonicity
  for alternating-projection moments.
- `two_outcome_pinching_le`: two-outcome quantum pinching inequality
  `Tr(E ρ) ≤ 2 Tr(E R ρ R) + 2 Tr(E (1 - R) ρ (1 - R))`.
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Matrix Finset
open scoped ComplexOrder

/-- Power-mean Jensen inequality for nonnegative weights and values:
`∑ i, c i * p i ≤ (∑ i, c i * p i ^ g) ^ (1 / g)` for `g > 0`. -/
private theorem jensen_power_le {D g : ℕ} (hg : 0 < g) {c p : Fin D → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) (hp_nonneg : ∀ i, 0 ≤ p i) :
    (∑ i, c i * p i) ≤ (∑ i, c i * p i ^ g) ^ ((1 : ℝ) / g) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ g) := convexOn_pow g
  have hj := hconv.map_sum_le (t := univ) (w := c) (p := p)
    (fun i _ ↦ hc_nonneg i) hc_sum (fun i _ ↦ hp_nonneg i)
  simp only [smul_eq_mul] at hj
  have hsum_nonneg : 0 ≤ ∑ i, c i * p i :=
    sum_nonneg fun i _ ↦ mul_nonneg (hc_nonneg i) (hp_nonneg i)
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  calc
    (∑ i, c i * p i) = ((∑ i, c i * p i) ^ g) ^ ((1 : ℝ) / g) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg, mul_one_div_cancel hg_pos.ne',
        Real.rpow_one]
    _ ≤ (∑ i, c i * p i ^ g) ^ ((1 : ℝ) / g) :=
      Real.rpow_le_rpow (pow_nonneg hsum_nonneg g) hj (by positivity)

variable {ι : Type*} [Fintype ι]

/-- An orthogonal projection matrix `P ∈ M_ι(ℂ)`: Hermitian (`Pᴴ = P`) and idempotent (`P² = P`). -/
structure IsOrthProj (P : Matrix ι ι ℂ) : Prop where
  /-- Hermitian property `Pᴴ = P`. -/
  isHermitian : P.IsHermitian
  /-- Idempotence `P * P = P`. -/
  mul_self : P * P = P

theorem IsOrthProj.compl [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) where
  isHermitian := isHermitian_one.sub hP.isHermitian
  mul_self := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP.mul_self]
      _ = 1 - P := by noncomm_ring

theorem IsOrthProj.posSemidef {P : Matrix ι ι ℂ} (hP : IsOrthProj P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P

/-- The positive semidefinite Hermitian contraction `Q P Q` associated with two orthogonal
projections `P, Q`. -/
def projSand (P Q : Matrix ι ι ℂ) : Matrix ι ι ℂ := Q * P * Q

theorem isHermitian_projSand {P Q : Matrix ι ι ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    (projSand P Q).IsHermitian := by
  rw [Matrix.IsHermitian, projSand, conjTranspose_mul, conjTranspose_mul,
    hQ.isHermitian.eq, hP.isHermitian.eq, Matrix.mul_assoc]

theorem posSemidef_projSand {P Q : Matrix ι ι ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    (projSand P Q).PosSemidef := by
  have h : projSand P Q = (P * Q)ᴴ * (P * Q) := by
    rw [conjTranspose_mul, hQ.isHermitian.eq, hP.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P Q, hP.mul_self, projSand, Matrix.mul_assoc]
  rw [h]
  exact posSemidef_conjTranspose_mul_self (P * Q)

theorem posSemidef_one_sub_projSand [DecidableEq ι] {P Q : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) : (1 - projSand P Q).PosSemidef := by
  have h : 1 - projSand P Q = (1 - Q) + Q * (1 - P) * Q := by
    rw [projSand]
    calc 1 - Q * P * Q = (1 - Q) + (Q - Q * P * Q) := by noncomm_ring
      _ = (1 - Q) + (Q * Q - Q * P * Q) := by rw [hQ.mul_self]
      _ = (1 - Q) + Q * (1 - P) * Q := by noncomm_ring
  rw [h]
  exact hQ.compl.posSemidef.add (posSemidef_projSand hP.compl hQ)

/-- Every eigenvalue of `Q P Q` lies in `[0, 1]`. -/
theorem projSand_eigenvalues_mem_Icc [DecidableEq ι] {P Q : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (i : ι) :
    (isHermitian_projSand hP hQ).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  set hA := isHermitian_projSand hP hQ
  set v := ⇑(hA.eigenvectorBasis i)
  have hv_norm : dotProduct (star v) v = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have h2 : inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), h1]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    exact h2
  have heig : hA.eigenvalues i = (dotProduct (star v) (projSand P Q *ᵥ v)).re := by
    simpa [v] using hA.eigenvalues_eq i
  have hge0 : 0 ≤ hA.eigenvalues i := by
    rw [heig]
    have hpsd := (posSemidef_projSand hP hQ).dotProduct_mulVec_nonneg v
    exact (Complex.nonneg_iff.mp hpsd).1
  have hle1 : hA.eigenvalues i ≤ 1 := by
    have hpsd := (posSemidef_one_sub_projSand hP hQ).dotProduct_mulVec_nonneg v
    have hre : 0 ≤ (dotProduct (star v) ((1 - projSand P Q) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp hpsd).1
    have hsub : dotProduct (star v) ((1 - projSand P Q) *ᵥ v) =
        dotProduct (star v) v - dotProduct (star v) (projSand P Q *ᵥ v) := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub]
    rw [hsub, hv_norm, Complex.sub_re, Complex.one_re, ← heig] at hre
    linarith
  exact ⟨hge0, hle1⟩

/-- The `m`-th spectral moment `Q_m = Re Tr((Q P Q)^m ρ)`. -/
noncomputable def altMoment [DecidableEq ι] (P Q ρ : Matrix ι ι ℂ) (m : ℕ) : ℝ :=
  ((projSand P Q) ^ m * ρ).trace.re

/-- Helper: powers of `projSand P Q` in its spectral eigenbasis. -/
private theorem projSand_pow_spectral [DecidableEq ι] {P Q : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (m : ℕ) :
    let hA := isHermitian_projSand hP hQ
    let U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
    (projSand P Q) ^ m = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ m) * Uᴴ := by
  intro hA U
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : projSand P Q = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  induction m with
  | zero =>
    simp only [pow_zero]
    rw [show diagonal (fun _ : ι ↦ (1 : ℂ)) = (1 : Matrix ι ι ℂ) from diagonal_one,
      Matrix.mul_one, hU_mul']
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => arg 2; rw [hspec]
    calc U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ k) * Uᴴ *
          (U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ)
        = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ k) * (Uᴴ * U) *
          diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ k) *
          diagonal (fun i ↦ (hA.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ (k + 1)) * Uᴴ := by
          rw [diagonal_mul_diagonal]
          simp only [← pow_succ]

/-- Spectral decomposition of `altMoment P Q ρ m` into `∑ i, w_i p_i^m` with `w_i ≥ 0` and
`p_i ∈ [0, 1]`. -/
theorem altMoment_eq_sum [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ : ρ.PosSemidef) (m : ℕ) :
    let hA := isHermitian_projSand hP hQ
    let w (i : ι) : ℝ :=
      (dotProduct (star ⇑(hA.eigenvectorBasis i)) (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = ρ.trace.re) ∧
      altMoment P Q ρ m = ∑ i, w i * (hA.eigenvalues i) ^ m := by
  intro hA w
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hpow := projSand_pow_spectral hP hQ m
  have hdiag : ∀ i : ι, (Uᴴ * ρ * U) i i =
      dotProduct (star ⇑(hA.eigenvectorBasis i)) (ρ *ᵥ ⇑(hA.eigenvectorBasis i)) := by
    intro i
    have hUcol : ∀ j, U j i = (hA.eigenvectorBasis i).ofLp j := fun _ ↦ rfl
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
      sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [hUcol a, hUcol b]
    ring
  have hw_sum : ∑ i, w i = ρ.trace.re := by
    have htr : (Uᴴ * ρ * U).trace = ρ.trace := by
      rw [trace_mul_cycle, hU_mul', one_mul]
    rw [← htr, trace, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, hdiag]
  refine ⟨hw_nonneg, hw_sum, ?_⟩
  rw [altMoment, hpow]
  have htr : (U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ m) * Uᴴ * ρ).trace =
      (diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ m) * (Uᴴ * ρ * U)).trace := by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [htr, trace, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, diagonal_mul, hdiag]
  have hreal : ((hA.eigenvalues i : ℂ) ^ m) = (((hA.eigenvalues i) ^ m : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

/-- Algebraic power identity for alternating products of two orthogonal projections:
`Q (Q P)^k (P Q)^k Q = (Q P Q)^{2k - 1}` for `k ≥ 1`. -/
theorem proj_alt_odd_pow [DecidableEq ι] {P Q : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) :
    ∀ k : ℕ, 1 ≤ k → Q * (Q * P) ^ k * (P * Q) ^ k * Q = (projSand P Q) ^ (2 * k - 1) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one, mul_one, projSand]
    have h21 : 2 - 1 = 1 := rfl
    rw [h21, pow_one]
    calc Q * (Q * P) * (P * Q) * Q
        = (Q * Q) * (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * P * Q := by rw [hQ.mul_self, hP.mul_self]
  | succ m ih =>
    have hstep1 : Q * (Q * P) ^ (m + 1 + 1) = projSand P Q * (Q * (Q * P) ^ (m + 1)) := by
      have hQpow : Q * (Q * P) ^ (m + 1) = (Q * P) ^ (m + 1) := by
        rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc Q Q P, hQ.mul_self]
      calc Q * (Q * P) ^ (m + 1 + 1)
          = Q * (Q * P * (Q * P) ^ (m + 1)) := by rw [pow_succ']
        _ = (Q * Q) * P * (Q * P) ^ (m + 1) := by simp only [Matrix.mul_assoc]
        _ = Q * P * (Q * P) ^ (m + 1) := by rw [hQ.mul_self]
        _ = Q * P * (Q * (Q * (Q * P) ^ (m + 1))) := by rw [hQpow, hQpow]
        _ = projSand P Q * (Q * (Q * P) ^ (m + 1)) := by simp only [projSand, Matrix.mul_assoc]
    have hstep2 : (P * Q) ^ (m + 1 + 1) * Q = ((P * Q) ^ (m + 1) * Q) * projSand P Q := by
      have hQpow : (P * Q) ^ (m + 1) * Q = (P * Q) ^ (m + 1) := by
        rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, hQ.mul_self]
      calc (P * Q) ^ (m + 1 + 1) * Q
          = (P * Q) ^ (m + 1) * (P * Q) * Q := by rw [pow_succ]
        _ = (P * Q) ^ (m + 1) * P * (Q * Q) := by simp only [Matrix.mul_assoc]
        _ = (P * Q) ^ (m + 1) * P * Q := by rw [hQ.mul_self]
        _ = ((P * Q) ^ (m + 1) * Q) * Q * P * Q := by rw [hQpow, hQpow]
        _ = ((P * Q) ^ (m + 1) * Q) * projSand P Q := by simp only [projSand, Matrix.mul_assoc]
    have hexp : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
    calc Q * (Q * P) ^ (m + 1 + 1) * (P * Q) ^ (m + 1 + 1) * Q
        = (Q * (Q * P) ^ (m + 1 + 1)) * ((P * Q) ^ (m + 1 + 1) * Q) := by
            simp only [Matrix.mul_assoc]
      _ = projSand P Q * (Q * (Q * P) ^ (m + 1) * (P * Q) ^ (m + 1) * Q) * projSand P Q := by
            rw [hstep1, hstep2]; simp only [Matrix.mul_assoc]
      _ = projSand P Q * (projSand P Q) ^ (2 * (m + 1) - 1) * projSand P Q := by
            rw [ih (Nat.succ_pos m)]
      _ = (projSand P Q) ^ ((2 * (m + 1) - 1) + 2) := by
            rw [pow_succ, pow_succ', Matrix.mul_assoc]
      _ = (projSand P Q) ^ (2 * (m + 1 + 1) - 1) := by rw [hexp]

/-- Algebraic power identity for even alternating products:
`Q (P Q)^m (Q P)^m Q = (Q P Q)^{2m}` for `m ≥ 1`. -/
theorem proj_alt_even_pow [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hQ : IsOrthProj Q) :
    ∀ m : ℕ, 1 ≤ m → Q * (P * Q) ^ m * (Q * P) ^ m * Q = (projSand P Q) ^ (2 * m) := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, mul_one, pow_two, projSand]
    calc Q * (P * Q) * (Q * P) * Q
        = Q * P * (Q * Q) * P * Q := by simp only [Matrix.mul_assoc]
      _ = Q * P * Q * P * Q := by rw [hQ.mul_self]
      _ = Q * P * (Q * Q) * P * Q := by rw [hQ.mul_self]
      _ = Q * P * Q * (Q * P * Q) := by simp only [Matrix.mul_assoc]
  | succ k ih =>
    have hL : Q * (P * Q) ^ (k + 1 + 1) = projSand P Q * (Q * (P * Q) ^ (k + 1)) := by
      rw [pow_succ']
      calc Q * (P * Q * (P * Q) ^ (k + 1))
          = Q * P * (Q * Q) * (P * Q) ^ (k + 1) := by
              rw [hQ.mul_self]; simp only [Matrix.mul_assoc]
        _ = projSand P Q * (Q * (P * Q) ^ (k + 1)) := by simp only [projSand, Matrix.mul_assoc]
    have hR : (Q * P) ^ (k + 1 + 1) * Q = ((Q * P) ^ (k + 1) * Q) * projSand P Q := by
      rw [pow_succ]
      calc (Q * P) ^ (k + 1) * (Q * P) * Q
          = (Q * P) ^ (k + 1) * (Q * Q) * P * Q := by
              rw [hQ.mul_self]; simp only [Matrix.mul_assoc]
        _ = ((Q * P) ^ (k + 1) * Q) * projSand P Q := by simp only [projSand, Matrix.mul_assoc]
    have hexp : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
    calc Q * (P * Q) ^ (k + 1 + 1) * (Q * P) ^ (k + 1 + 1) * Q
        = (Q * (P * Q) ^ (k + 1 + 1)) * ((Q * P) ^ (k + 1 + 1) * Q) := by
            simp only [Matrix.mul_assoc]
      _ = projSand P Q * (Q * (P * Q) ^ (k + 1) * (Q * P) ^ (k + 1) * Q) * projSand P Q := by
            rw [hL, hR]; simp only [Matrix.mul_assoc]
      _ = projSand P Q * (projSand P Q) ^ (2 * (k + 1)) * projSand P Q := by
            rw [ih (Nat.succ_pos k)]
      _ = (projSand P Q) ^ (2 * (k + 1) + 2) := by rw [pow_succ, pow_succ', Matrix.mul_assoc]
      _ = (projSand P Q) ^ (2 * (k + 1 + 1)) := by rw [hexp]

/-- Trace identity for `k` rounds of `(P Q)^k ρ (Q P)^k` when `Q ρ Q = ρ`. -/
theorem trace_alternating_odd [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hQρ : Q * ρ * Q = ρ) {k : ℕ} (hk : 1 ≤ k) :
    ((P * Q) ^ k * ρ * (Q * P) ^ k).trace.re = altMoment P Q ρ (2 * k - 1) := by
  rw [altMoment]
  congr 1
  calc ((P * Q) ^ k * ρ * (Q * P) ^ k).trace
      = ((Q * P) ^ k * (P * Q) ^ k * ρ).trace := by
          rw [trace_mul_cycle, Matrix.mul_assoc ((Q * P) ^ k)]
    _ = ((Q * P) ^ k * (P * Q) ^ k * (Q * ρ * Q)).trace := by rw [hQρ]
    _ = (((Q * P) ^ k * (P * Q) ^ k * Q * ρ) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * ((Q * P) ^ k * (P * Q) ^ k * Q * ρ)).trace := trace_mul_comm _ Q
    _ = (Q * (Q * P) ^ k * (P * Q) ^ k * Q * ρ).trace := by simp only [Matrix.mul_assoc]
    _ = ((projSand P Q) ^ (2 * k - 1) * ρ).trace := by rw [proj_alt_odd_pow hP hQ k hk]

/-- Trace identity for `m` rounds of `(Q P)^m ρ (P Q)^m` when `Q ρ Q = ρ`. -/
theorem trace_alternating_even [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ}
    (hQ : IsOrthProj Q) (hQρ : Q * ρ * Q = ρ) (m : ℕ) :
    ((Q * P) ^ m * ρ * (P * Q) ^ m).trace.re = altMoment P Q ρ (2 * m) := by
  rw [altMoment]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    calc ((Q * P) ^ (m + 1) * ρ * (P * Q) ^ (m + 1)).trace
        = ((P * Q) ^ (m + 1) * (Q * P) ^ (m + 1) * ρ).trace := by
            rw [trace_mul_cycle, Matrix.mul_assoc ((P * Q) ^ (m + 1))]
      _ = ((P * Q) ^ (m + 1) * (Q * P) ^ (m + 1) * (Q * ρ * Q)).trace := by rw [hQρ]
      _ = (((P * Q) ^ (m + 1) * (Q * P) ^ (m + 1) * Q * ρ) * Q).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Q * ((P * Q) ^ (m + 1) * (Q * P) ^ (m + 1) * Q * ρ)).trace := trace_mul_comm _ Q
      _ = (Q * (P * Q) ^ (m + 1) * (Q * P) ^ (m + 1) * Q * ρ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((projSand P Q) ^ (2 * (m + 1)) * ρ).trace := by
            rw [proj_alt_even_pow hQ (m + 1) (Nat.succ_pos m)]

/-- Trace identity for `P (Q P)^m ρ (P Q)^m P = (P Q)^{m+1} ρ (Q P)^{m+1}` when `Q ρ Q = ρ`. -/
theorem trace_proj_alternating_even [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hQρ : Q * ρ * Q = ρ) (m : ℕ) :
    (P * ((Q * P) ^ m * ρ * (P * Q) ^ m) * P).trace.re = altMoment P Q ρ (2 * m + 1) := by
  have hL : ∀ k : ℕ, P * (Q * P) ^ k * Q = (P * Q) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      calc P * ((Q * P) ^ j * (Q * P)) * Q
          = (P * (Q * P) ^ j * Q) * (P * Q) := by simp only [Matrix.mul_assoc]
        _ = (P * Q) ^ (j + 1) * (P * Q) := by rw [ih]
  have hR : ∀ k : ℕ, Q * (P * Q) ^ k * P = (Q * P) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      calc Q * ((P * Q) ^ j * (P * Q)) * P
          = (Q * (P * Q) ^ j * P) * (Q * P) := by simp only [Matrix.mul_assoc]
        _ = (Q * P) ^ (j + 1) * (Q * P) := by rw [ih]
  have h1 : P * ((Q * P) ^ m * ρ * (P * Q) ^ m) * P =
      (P * Q) ^ (m + 1) * ρ * (Q * P) ^ (m + 1) := by
    calc P * ((Q * P) ^ m * ρ * (P * Q) ^ m) * P
        = P * (Q * P) ^ m * (Q * ρ * Q) * (P * Q) ^ m * P := by
            rw [hQρ]; simp only [Matrix.mul_assoc]
      _ = (P * (Q * P) ^ m * Q) * ρ * (Q * (P * Q) ^ m * P) := by simp only [Matrix.mul_assoc]
      _ = (P * Q) ^ (m + 1) * ρ * (Q * P) ^ (m + 1) := by rw [hL m, hR m]
  rw [h1, trace_alternating_odd hP hQ hQρ (Nat.succ_pos m),
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

/-- **Alternating-projection lower bound**:
for any orthogonal projections `P, Q`, any density matrix `ρ` with `Q ρ Q = ρ`, and `k ≥ 1`,
`P^{(1)} ≤ (P^{(k)})^{1 / (2k - 1)}`. -/
theorem single_game_bound_1 [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hQρ : Q * ρ * Q = ρ) {k : ℕ}
    (hk : 1 ≤ k) :
    ((P * Q) * ρ * (Q * P)).trace.re ≤
      (((P * Q) ^ k * ρ * (Q * P) ^ k).trace.re) ^ ((1 : ℝ) / (2 * k - 1 : ℕ)) := by
  have h1 := trace_alternating_odd hP hQ hQρ (k := 1) le_rfl
  have hk' := trace_alternating_odd hP hQ hQρ hk
  simp only [pow_one] at h1
  rw [h1, hk']
  obtain ⟨hw, hw_sum, hm1⟩ := altMoment_eq_sum hP hQ hρ.posSemidef 1
  obtain ⟨_, _, hmk⟩ := altMoment_eq_sum hP hQ hρ.posSemidef (2 * k - 1)
  rw [hρ.trace_eq_one, Complex.one_re] at hw_sum
  rw [hm1, hmk]
  simp only [pow_one]
  set e := Fintype.equivFin ι
  have hg : 0 < 2 * k - 1 := by omega
  let hA := isHermitian_projSand hP hQ
  let c : Fin (Fintype.card ι) → ℝ := fun j ↦
    (dotProduct (star ⇑(hA.eigenvectorBasis (e.symm j)))
      (ρ *ᵥ ⇑(hA.eigenvectorBasis (e.symm j)))).re
  let p : Fin (Fintype.card ι) → ℝ := fun j ↦ hA.eigenvalues (e.symm j)
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ hw (e.symm j)
  have hc_sum : ∑ j, c j = 1 :=
    (Equiv.sum_comp e.symm (fun i ↦ (dotProduct (star ⇑(hA.eigenvectorBasis i))
      (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re)).trans hw_sum
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ (projSand_eigenvalues_mem_Icc hP hQ (e.symm j)).1
  have hj := jensen_power_le hg hc_nn hc_sum hp_nn
  have hL : ∑ j, c j * p j =
      ∑ i, (dotProduct (star ⇑(hA.eigenvectorBasis i))
        (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * hA.eigenvalues i :=
    Equiv.sum_comp e.symm (fun i ↦ (dotProduct (star ⇑(hA.eigenvectorBasis i))
      (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * hA.eigenvalues i)
  have hR : ∑ j, c j * p j ^ (2 * k - 1) =
      ∑ i, (dotProduct (star ⇑(hA.eigenvectorBasis i))
        (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * hA.eigenvalues i ^ (2 * k - 1) :=
    Equiv.sum_comp e.symm (fun i ↦ (dotProduct (star ⇑(hA.eigenvectorBasis i))
      (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * hA.eigenvalues i ^ (2 * k - 1))
  rw [hL, hR] at hj
  exact hj

/-- Monotonicity of `altMoment` under Loewner ordering of PSD states: if `0 ≤ c • σ - ρ`, then
`altMoment P Q ρ m ≤ c * altMoment P Q σ m`. -/
theorem altMoment_le_of_sub_posSemidef [DecidableEq ι] {P Q ρ σ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) {c : ℝ} (hdiff : ((c : ℂ) • σ - ρ).PosSemidef) (m : ℕ) :
    altMoment P Q ρ m ≤ c * altMoment P Q σ m := by
  have hAm : ((projSand P Q) ^ m).PosSemidef := by
    rw [projSand_pow_spectral hP hQ m]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hi : 0 ≤ (isHermitian_projSand hP hQ).eigenvalues i :=
      (projSand_eigenvalues_mem_Icc hP hQ i).1
    have hreal : ((isHermitian_projSand hP hQ).eigenvalues i : ℂ) ^ m =
        ((((isHermitian_projSand hP hQ).eigenvalues i) ^ m : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal]
    exact RCLike.ofReal_nonneg.mpr (pow_nonneg hi m)
  have htr_nn : 0 ≤ (((projSand P Q) ^ m) * ((c : ℂ) • σ - ρ)).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hAm hdiff
  have hre : 0 ≤ (((projSand P Q) ^ m) * ((c : ℂ) • σ - ρ)).trace.re :=
    (Complex.nonneg_iff.mp htr_nn).1
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact sub_nonneg.mp hre

/-- **Advice-dominated alternating-projection bound**: if `ρ_adv` is dominated by `2^S · ρ_unif` in
the `altMoment` of round `S ≥ 1` (as holds when replacing an `S`-qubit advice state by the
maximally mixed state), then `P^{(1)}_{adv} ≤ 2 · (P^{(S)}_{unif})^{1 / (2S - 1)}`. -/
theorem single_game_bound_2 [DecidableEq ι] {P Q ρ_adv ρ_unif : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ_adv : Cslib.Quantum.IsDensityMatrix ρ_adv)
    (hQ_adv : Q * ρ_adv * Q = ρ_adv) {S : ℕ} (hS : 1 ≤ S)
    (hdom : ((P * Q) ^ S * ρ_adv * (Q * P) ^ S).trace.re ≤
      (2 : ℝ) ^ S * ((P * Q) ^ S * ρ_unif * (Q * P) ^ S).trace.re) :
    ((P * Q) * ρ_adv * (Q * P)).trace.re ≤
      2 * (((P * Q) ^ S * ρ_unif * (Q * P) ^ S).trace.re) ^ ((1 : ℝ) / (2 * S - 1 : ℕ)) := by
  have hbound1 := single_game_bound_1 hP hQ hρ_adv hQ_adv hS
  have hnn_adv : 0 ≤ ((P * Q) ^ S * ρ_adv * (Q * P) ^ S).trace.re := by
    rw [trace_alternating_odd hP hQ hQ_adv hS]
    obtain ⟨hw, _, hsum⟩ := altMoment_eq_sum hP hQ hρ_adv.posSemidef (2 * S - 1)
    rw [hsum]
    exact sum_nonneg fun i _ ↦ mul_nonneg (hw i)
      (pow_nonneg (projSand_eigenvalues_mem_Icc hP hQ i).1 _)
  have hnn_unif : 0 ≤ ((P * Q) ^ S * ρ_unif * (Q * P) ^ S).trace.re := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    nlinarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (2 * S - 1 : ℕ) := by
    have : 0 < 2 * S - 1 := by omega
    positivity
  have h2pow : ((2 : ℝ) ^ S) ^ ((1 : ℝ) / (2 * S - 1 : ℕ)) ≤ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hle1 : (S : ℝ) * ((1 : ℝ) / (2 * S - 1 : ℕ)) ≤ 1 := by
      have hpos : (0 : ℝ) < (2 * S - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [mul_one_div, div_le_one hpos]
      exact_mod_cast (show S ≤ 2 * S - 1 by omega)
    calc (2 : ℝ) ^ ((S : ℝ) * ((1 : ℝ) / (2 * S - 1 : ℕ)))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
      _ = 2 := Real.rpow_one 2
  calc ((P * Q) * ρ_adv * (Q * P)).trace.re
      ≤ (((P * Q) ^ S * ρ_adv * (Q * P) ^ S).trace.re) ^ ((1 : ℝ) / (2 * S - 1 : ℕ)) := hbound1
    _ ≤ ((2 : ℝ) ^ S * ((P * Q) ^ S * ρ_unif * (Q * P) ^ S).trace.re) ^
          ((1 : ℝ) / (2 * S - 1 : ℕ)) :=
        Real.rpow_le_rpow hnn_adv hdom hexp_pos.le
    _ = ((2 : ℝ) ^ S) ^ ((1 : ℝ) / (2 * S - 1 : ℕ)) *
          (((P * Q) ^ S * ρ_unif * (Q * P) ^ S).trace.re) ^ ((1 : ℝ) / (2 * S - 1 : ℕ)) :=
        Real.mul_rpow (by positivity) hnn_unif
    _ ≤ 2 * (((P * Q) ^ S * ρ_unif * (Q * P) ^ S).trace.re) ^ ((1 : ℝ) / (2 * S - 1 : ℕ)) := by
        gcongr

/-- Log-convexity of spectral moments: `Q_m² ≤ Q_{m - 1} · Q_{m + 1}` for all `m ≥ 1`. -/
theorem altMoment_sq_le [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ : ρ.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    altMoment P Q ρ m ^ 2 ≤ altMoment P Q ρ (m - 1) * altMoment P Q ρ (m + 1) := by
  obtain ⟨hw, _, hsm⟩ := altMoment_eq_sum hP hQ hρ m
  obtain ⟨_, _, hsm1⟩ := altMoment_eq_sum hP hQ hρ (m - 1)
  obtain ⟨_, _, hsp1⟩ := altMoment_eq_sum hP hQ hρ (m + 1)
  rw [hsm, hsm1, hsp1]
  let hA := isHermitian_projSand hP hQ
  let a (i : ι) : ℝ := Real.sqrt (dotProduct (star ⇑(hA.eigenvectorBasis i))
    (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * Real.sqrt ((hA.eigenvalues i) ^ (m - 1))
  let b (i : ι) : ℝ := Real.sqrt (dotProduct (star ⇑(hA.eigenvectorBasis i))
    (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * Real.sqrt ((hA.eigenvalues i) ^ (m + 1))
  have hab : ∀ i : ι, a i * b i =
      (dotProduct (star ⇑(hA.eigenvectorBasis i))
        (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * (hA.eigenvalues i) ^ m := by
    intro i
    have hwi : 0 ≤ (dotProduct (star ⇑(hA.eigenvectorBasis i))
        (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re := hw i
    have hpi : 0 ≤ hA.eigenvalues i := (projSand_eigenvalues_mem_Icc hP hQ i).1
    calc a i * b i
        = (Real.sqrt _ * Real.sqrt _) *
            (Real.sqrt ((hA.eigenvalues i) ^ (m - 1)) *
              Real.sqrt ((hA.eigenvalues i) ^ (m + 1))) := by
            dsimp [a, b]; ring
      _ = (dotProduct (star ⇑(hA.eigenvectorBasis i))
            (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re *
            Real.sqrt ((hA.eigenvalues i) ^ (m - 1) * (hA.eigenvalues i) ^ (m + 1)) := by
            rw [Real.mul_self_sqrt hwi, Real.sqrt_mul (pow_nonneg hpi _)]
      _ = (dotProduct (star ⇑(hA.eigenvectorBasis i))
            (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * (hA.eigenvalues i) ^ m := by
            rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega, mul_comm 2 m, pow_mul,
              Real.sqrt_sq (pow_nonneg hpi m)]
  have ha2 : ∀ i, a i ^ 2 = (dotProduct (star ⇑(hA.eigenvectorBasis i))
      (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * (hA.eigenvalues i) ^ (m - 1) := fun i ↦ by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (hw i),
      Real.sq_sqrt (pow_nonneg (projSand_eigenvalues_mem_Icc hP hQ i).1 _)]
  have hb2 : ∀ i, b i ^ 2 = (dotProduct (star ⇑(hA.eigenvectorBasis i))
      (ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re * (hA.eigenvalues i) ^ (m + 1) := fun i ↦ by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hw i),
      Real.sq_sqrt (pow_nonneg (projSand_eigenvalues_mem_Icc hP hQ i).1 _)]
  simp_rw [← hab, ← ha2, ← hb2]
  exact sum_mul_sq_le_sq_mul_sq univ a b

/-- **Monotonicity of alternating-projection ratios**: for `k ≥ 2`,
`P^{(k)} / P^{(k - 1)} ≤ P^{(k + 1)} / P^{(k)}` (assuming nonzero denominators). -/
theorem alternative_game_monotone [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ : ρ.PosSemidef) (hQρ : Q * ρ * Q = ρ) {k : ℕ} (hk : 2 ≤ k)
    (hpos1 : 0 < ((P * Q) ^ (k - 1) * ρ * (Q * P) ^ (k - 1)).trace.re)
    (hpos2 : 0 < ((P * Q) ^ k * ρ * (Q * P) ^ k).trace.re) :
    ((P * Q) ^ k * ρ * (Q * P) ^ k).trace.re /
        ((P * Q) ^ (k - 1) * ρ * (Q * P) ^ (k - 1)).trace.re ≤
      ((P * Q) ^ (k + 1) * ρ * (Q * P) ^ (k + 1)).trace.re /
        ((P * Q) ^ k * ρ * (Q * P) ^ k).trace.re := by
  rw [trace_alternating_odd hP hQ hQρ (by omega : 1 ≤ k - 1)] at hpos1 ⊢
  rw [trace_alternating_odd hP hQ hQρ (by omega : 1 ≤ k)] at hpos2 ⊢
  rw [trace_alternating_odd hP hQ hQρ (by omega : 1 ≤ k + 1)]
  rw [div_le_div_iff₀ hpos1 hpos2]
  have h1 := altMoment_sq_le hP hQ hρ (m := 2 * k - 2) (by omega)
  have h2 := altMoment_sq_le hP hQ hρ (m := 2 * k - 1) (by omega)
  have h3 := altMoment_sq_le hP hQ hρ (m := 2 * k) (by omega)
  have heq1 : 2 * k - 2 - 1 = 2 * (k - 1) - 1 := by omega
  have heq2 : 2 * k - 2 + 1 = 2 * k - 1 := by omega
  have heq3 : 2 * k - 1 - 1 = 2 * k - 2 := by omega
  have heq4 : 2 * k - 1 + 1 = 2 * k := by omega
  have heq6 : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
  rw [heq1, heq2] at h1
  rw [heq3, heq4] at h2
  rw [heq6] at h3
  have hnn_m2 : 0 ≤ altMoment P Q ρ (2 * k - 2) := by
    obtain ⟨hw, _, hs⟩ := altMoment_eq_sum hP hQ hρ (2 * k - 2)
    rw [hs]; exact sum_nonneg fun i _ ↦ mul_nonneg (hw i)
      (pow_nonneg (projSand_eigenvalues_mem_Icc hP hQ i).1 _)
  have hnn_m0 : 0 ≤ altMoment P Q ρ (2 * k) := by
    obtain ⟨hw, _, hs⟩ := altMoment_eq_sum hP hQ hρ (2 * k)
    rw [hs]; exact sum_nonneg fun i _ ↦ mul_nonneg (hw i)
      (pow_nonneg (projSand_eigenvalues_mem_Icc hP hQ i).1 _)
  have hpos_m2 : 0 < altMoment P Q ρ (2 * k - 2) := by
    by_contra hle; push Not at hle
    have h0 : altMoment P Q ρ (2 * k - 2) = 0 := le_antisymm hle hnn_m2
    rw [h0, zero_mul] at h2
    nlinarith [sq_pos_of_pos hpos2]
  have hpos_m0 : 0 < altMoment P Q ρ (2 * k) := by
    by_contra hle; push Not at hle
    have h0 : altMoment P Q ρ (2 * k) = 0 := le_antisymm hle hnn_m0
    rw [h0, mul_zero] at h2
    nlinarith [sq_pos_of_pos hpos2]
  have hstepA : altMoment P Q ρ (2 * k - 1) ^ 4 ≤
      (altMoment P Q ρ (2 * k - 2) * altMoment P Q ρ (2 * k)) ^ 2 := by
    calc altMoment P Q ρ (2 * k - 1) ^ 4
        = (altMoment P Q ρ (2 * k - 1) ^ 2) ^ 2 := by ring
      _ ≤ (altMoment P Q ρ (2 * k - 2) * altMoment P Q ρ (2 * k)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h2 2
  have hstepB : (altMoment P Q ρ (2 * k - 2) * altMoment P Q ρ (2 * k)) ^ 2 ≤
      altMoment P Q ρ (2 * k - 1) ^ 2 *
        (altMoment P Q ρ (2 * (k + 1) - 1) * altMoment P Q ρ (2 * (k - 1) - 1)) := by
    have hmul13 := mul_le_mul h1 h3 (sq_nonneg _) (mul_nonneg hpos1.le hpos2.le)
    linarith [show (altMoment P Q ρ (2 * k - 2) * altMoment P Q ρ (2 * k)) ^ 2 =
        altMoment P Q ρ (2 * k - 2) ^ 2 * altMoment P Q ρ (2 * k) ^ 2 by ring,
      show altMoment P Q ρ (2 * (k - 1) - 1) * altMoment P Q ρ (2 * k - 1) *
          (altMoment P Q ρ (2 * k - 1) * altMoment P Q ρ (2 * (k + 1) - 1)) =
        altMoment P Q ρ (2 * k - 1) ^ 2 *
          (altMoment P Q ρ (2 * (k + 1) - 1) * altMoment P Q ρ (2 * (k - 1) - 1)) by ring]
  have hcomb : altMoment P Q ρ (2 * k - 1) ^ 2 *
      (altMoment P Q ρ (2 * k - 1) * altMoment P Q ρ (2 * k - 1)) ≤
      altMoment P Q ρ (2 * k - 1) ^ 2 *
      (altMoment P Q ρ (2 * (k + 1) - 1) * altMoment P Q ρ (2 * (k - 1) - 1)) := by
    have h4 : altMoment P Q ρ (2 * k - 1) ^ 2 *
        (altMoment P Q ρ (2 * k - 1) * altMoment P Q ρ (2 * k - 1)) =
        altMoment P Q ρ (2 * k - 1) ^ 4 := by ring
    rw [h4]
    exact hstepA.trans hstepB
  exact le_of_mul_le_mul_left hcomb (sq_pos_of_pos hpos2)

/-- **Step-4 telescoping ratio bound**: for any density matrix `ρ` (`Tr ρ = 1`) and `m ≥ 1`,
if `Q_{m - 1} > 0`, then `(Q_m)^{1 / m} ≤ Q_m / Q_{m - 1}`. -/
theorem altMoment_rpow_le_ratio [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ : Cslib.Quantum.IsDensityMatrix ρ) (m : ℕ) (hm : 1 ≤ m)
    (hpos : 0 < altMoment P Q ρ (m - 1)) :
    (altMoment P Q ρ m) ^ ((1 : ℝ) / m) ≤ altMoment P Q ρ m / altMoment P Q ρ (m - 1) := by
  have hQ0 : altMoment P Q ρ 0 = 1 := by
    rw [altMoment, pow_zero, Matrix.one_mul, hρ.trace_eq_one, Complex.one_re]
  have hnn : ∀ j, 0 ≤ altMoment P Q ρ j := fun j ↦ by
    obtain ⟨hw, _, hs⟩ := altMoment_eq_sum hP hQ hρ.posSemidef j
    rw [hs]; exact sum_nonneg fun i _ ↦ mul_nonneg (hw i)
      (pow_nonneg (projSand_eigenvalues_mem_Icc hP hQ i).1 _)
  have hkey : ∀ j : ℕ, altMoment P Q ρ j ^ (j + 1) ≤ altMoment P Q ρ (j + 1) ^ j := by
    intro j
    induction j with
    | zero => simp [hQ0]
    | succ k ih =>
      by_cases h0 : altMoment P Q ρ (k + 1) = 0
      · rw [h0, zero_pow (Nat.succ_ne_zero _)]
        exact pow_nonneg (hnn _) _
      have hposk : 0 < altMoment P Q ρ (k + 1) := lt_of_le_of_ne (hnn _) (Ne.symm h0)
      have hcs := altMoment_sq_le hP hQ hρ.posSemidef (m := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hcs
      have hpow1 : (altMoment P Q ρ (k + 1) ^ 2) ^ (k + 1) ≤
          (altMoment P Q ρ k * altMoment P Q ρ (k + 2)) ^ (k + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs (k + 1)
      rw [mul_pow, ← pow_mul] at hpow1
      have hpow2 : altMoment P Q ρ k ^ (k + 1) * altMoment P Q ρ (k + 2) ^ (k + 1) ≤
          altMoment P Q ρ (k + 1) ^ k * altMoment P Q ρ (k + 2) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right ih (pow_nonneg (hnn _) _)
      have hcomb : altMoment P Q ρ (k + 1) ^ k * altMoment P Q ρ (k + 1) ^ (k + 2) ≤
          altMoment P Q ρ (k + 1) ^ k * altMoment P Q ρ (k + 2) ^ (k + 1) := by
        calc altMoment P Q ρ (k + 1) ^ k * altMoment P Q ρ (k + 1) ^ (k + 2)
            = altMoment P Q ρ (k + 1) ^ (2 * (k + 1)) := by rw [← pow_add]; congr 1; omega
          _ ≤ altMoment P Q ρ (k + 1) ^ k * altMoment P Q ρ (k + 2) ^ (k + 1) :=
              hpow1.trans hpow2
      exact le_of_mul_le_mul_left hcomb (pow_pos hposk k)
  have hmain := hkey (m - 1)
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hm_eq] at hmain
  have hle_pow : altMoment P Q ρ m ≤ (altMoment P Q ρ m / altMoment P Q ρ (m - 1)) ^ m := by
    rw [div_pow, le_div_iff₀ (pow_pos hpos m)]
    calc altMoment P Q ρ m * altMoment P Q ρ (m - 1) ^ m
        ≤ altMoment P Q ρ m * altMoment P Q ρ m ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hmain (hnn m)
      _ = altMoment P Q ρ m ^ m := by rw [← pow_succ', hm_eq]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc (altMoment P Q ρ m) ^ ((1 : ℝ) / m)
      ≤ ((altMoment P Q ρ m / altMoment P Q ρ (m - 1)) ^ m) ^ ((1 : ℝ) / m) :=
        Real.rpow_le_rpow (hnn m) hle_pow (by positivity)
    _ = altMoment P Q ρ m / altMoment P Q ρ (m - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hnn m) hpos.le),
          mul_one_div_cancel hm_pos.ne', Real.rpow_one]

/-- **Monotonicity of spectral moments**: `Q_{m + 1} ≤ Q_m` since every eigenvalue `p_i ≤ 1`. -/
theorem altMoment_succ_le [DecidableEq ι] {P Q ρ : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hρ : ρ.PosSemidef) (m : ℕ) :
    altMoment P Q ρ (m + 1) ≤ altMoment P Q ρ m := by
  obtain ⟨hw, _, h1⟩ := altMoment_eq_sum hP hQ hρ (m + 1)
  obtain ⟨_, _, h0⟩ := altMoment_eq_sum hP hQ hρ m
  rw [h1, h0]
  refine sum_le_sum fun i _ ↦ ?_
  have hp := projSand_eigenvalues_mem_Icc hP hQ i
  have hpow : (isHermitian_projSand hP hQ).eigenvalues i ^ (m + 1) ≤
      (isHermitian_projSand hP hQ).eigenvalues i ^ m := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hp.1 m) hp.2
  exact mul_le_mul_of_nonneg_left hpow (hw i)

/-- **2-outcome quantum pinching inequality**: for any orthogonal projection `R` and positive
semidefinite matrices `E` and `ρ`,
`Re Tr(E ρ) ≤ 2 Re Tr(E (R ρ R)) + 2 Re Tr(E ((1 - R) ρ (1 - R)))`. -/
theorem two_outcome_pinching_le [DecidableEq ι] {R E ρ : Matrix ι ι ℂ} (hR : IsOrthProj R)
    (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    (E * ρ).trace.re ≤
      2 * (E * (R * ρ * R)).trace.re + 2 * (E * ((1 - R) * ρ * (1 - R))).trace.re := by
  have hdiff : (2 : Matrix ι ι ℂ) * (R * ρ * R) +
      (2 : Matrix ι ι ℂ) * ((1 - R) * ρ * (1 - R)) - ρ =
      ((2 : Matrix ι ι ℂ) * R - 1) * ρ * ((2 : Matrix ι ι ℂ) * R - 1)ᴴ := by
    have hHerm : ((2 : Matrix ι ι ℂ) * R - 1)ᴴ = (2 : Matrix ι ι ℂ) * R - 1 := by
      have h2 : (2 : Matrix ι ι ℂ)ᴴ = 2 := by
        rw [show (2 : Matrix ι ι ℂ) = 1 + 1 from one_add_one_eq_two.symm, conjTranspose_add,
          conjTranspose_one]
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hR.isHermitian.eq, h2]
      have hcomm : R * (2 : Matrix ι ι ℂ) = (2 : Matrix ι ι ℂ) * R := by
        rw [show (2 : Matrix ι ι ℂ) = 1 + 1 from one_add_one_eq_two.symm]; noncomm_ring
      rw [hcomm]
    rw [hHerm]
    noncomm_ring
  have hpsd : ((2 : Matrix ι ι ℂ) * (R * ρ * R) +
      (2 : Matrix ι ι ℂ) * ((1 - R) * ρ * (1 - R)) - ρ).PosSemidef := by
    rw [hdiff]
    exact hρ.mul_mul_conjTranspose_same _
  have htr : 0 ≤ (E * ((2 : Matrix ι ι ℂ) * (R * ρ * R) +
      (2 : Matrix ι ι ℂ) * ((1 - R) * ρ * (1 - R)) - ρ)).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hE hpsd
  have hre : 0 ≤ (E * ((2 : Matrix ι ι ℂ) * (R * ρ * R) +
      (2 : Matrix ι ι ℂ) * ((1 - R) * ρ * (1 - R)) - ρ)).trace.re :=
    (Complex.nonneg_iff.mp htr).1
  have hmul2 : ∀ X : Matrix ι ι ℂ, (2 : Matrix ι ι ℂ) * X = (2 : ℂ) • X := fun X ↦ by
    rw [show (2 : Matrix ι ι ℂ) = 1 + 1 from one_add_one_eq_two.symm, add_mul, one_mul, two_smul]
  rw [hmul2, hmul2, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    trace_sub, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    Complex.sub_re, Complex.add_re] at hre
  have h2re : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z ↦ by
    rw [Complex.mul_re]; norm_num
  rw [h2re, h2re] at hre
  linarith

end CslibFrontier.Foundations.Quantum
