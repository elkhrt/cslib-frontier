module

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Chebyshev

/-!
# Quantum Query Hybrid Method

This module formalizes the quantum query hybrid bounds for unitary oracle algorithms over finite
query registers and workspaces:

## Main definitions

* `CslibFrontier.Quantum.BBBV.runQueryAlg`: `T`-query unitary oracle algorithm evolution.
* `CslibFrontier.Quantum.BBBV.queryWeight`, `CslibFrontier.Quantum.BBBV.setQueryWeight`:
  per-input and cumulative query weights across `T` queries.
* `CslibFrontier.Quantum.BBBV.queryProj`: orthogonal projection onto a subset of query inputs.
* `CslibFrontier.Quantum.BBBV.xorOracle`: coherent classical XOR oracle unitary.

## Main results

* `CslibFrontier.Quantum.BBBV.traceDistance_pureState_le_norm_sub`: trace distance between pure
  states is bounded by Euclidean vector distance `‖φ - ψ‖`.
* `CslibFrontier.Quantum.BBBV.bbbv_lemma1_sharp`: POVM output statistical distance is bounded by
  Euclidean pure-state distance.
* `CslibFrontier.Quantum.BBBV.bbbv_lemma2`: replacing an oracle on inputs `S` with cumulative
  query weight at most `ε` shifts the final state after `T` queries by at most `2 * √(T * ε)`.
* `CslibFrontier.Quantum.BBBV.bbbv_dist_le`: combined POVM statistical-distance hybrid bound.
-/

public section

namespace CslibFrontier.Quantum.BBBV

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder MatrixOrder Cslib.Probability.PMF

/-! ### Pure-state measurement distance bound: nearby pure states yield nearby measurement
distributions -/

/-- The trace distance between two pure states of unit vectors `φ` and `ψ` is at most
`‖φ - ψ‖`. -/
theorem traceDistance_pureState_le_norm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState φ) (pureState ψ) ≤ ‖φ - ψ‖ := by
  have hfg := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hφ) (isDensityMatrix_pureState hψ)
 -- Compute `rootFidelity (pureState φ) (pureState ψ) = ‖⟪φ, ψ⟫_ℂ‖` via purification/direct bound.
 -- In fact, `traceDistance (pureState φ) (pureState ψ) ≤ ‖φ - ψ‖` follows directly from
 -- `‖φ - ψ‖² = 2 - 2 Re ⟪φ, ψ⟫ ≥ 1 - ‖⟪φ, ψ⟫‖²` once we show `rootFidelity ≥ ‖⟪φ, ψ⟫‖`.
  have hfid : ‖inner ℂ φ ψ‖ ≤ rootFidelity (pureState φ) (pureState ψ) := by
 -- `P = pureState φ` is an orthogonal projection so `CFC.sqrt P = P`.
    have hP_sq : pureState φ * pureState φ = pureState φ := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply]
      have hnorm : (∑ k : ι, star (φ.ofLp k) * φ.ofLp k) = 1 := by
        have h := EuclideanSpace.norm_sq_eq φ
        rw [hφ, one_pow] at h
        have hc : ((∑ k : ι, ‖φ.ofLp k‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h.symm
        rw [Complex.ofReal_sum] at hc
        convert hc using 1
        refine sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc ∑ k : ι, φ.ofLp i * star (φ.ofLp k) * (φ.ofLp k * star (φ.ofLp j))
          = φ.ofLp i * (∑ k : ι, star (φ.ofLp k) * φ.ofLp k) * star (φ.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun k _ => by ring
        _ = φ.ofLp i * star (φ.ofLp j) := by rw [hnorm, mul_one]
    have hQ_sq : pureState ψ * pureState ψ = pureState ψ := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply]
      have hnorm : (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) = 1 := by
        have h := EuclideanSpace.norm_sq_eq ψ
        rw [hψ, one_pow] at h
        have hc : ((∑ k : ι, ‖ψ.ofLp k‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h.symm
        rw [Complex.ofReal_sum] at hc
        convert hc using 1
        refine sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
          = ψ.ofLp i * (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun k _ => by ring
        _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hnorm, mul_one]
    have hsqrtP : CFC.sqrt (pureState φ) = pureState φ :=
      (CFC.sqrt_eq_iff (pureState φ) (pureState φ) (posSemidef_pureState φ).nonneg
        (posSemidef_pureState φ).nonneg).mpr hP_sq
    have hsqrtQ : CFC.sqrt (pureState ψ) = pureState ψ :=
      (CFC.sqrt_eq_iff (pureState ψ) (pureState ψ) (posSemidef_pureState ψ).nonneg
        (posSemidef_pureState ψ).nonneg).mpr hQ_sq
    have hgram : (pureState φ * pureState ψ)ᴴ * (pureState φ * pureState ψ) =
        ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) • pureState ψ := by
      rw [conjTranspose_mul, (posSemidef_pureState φ).isHermitian.eq,
        (posSemidef_pureState ψ).isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (pureState φ),
        hP_sq]
      ext i j
      simp only [Matrix.mul_apply, pureState_apply]
      have hinner : (∑ k : ι, star (ψ.ofLp k) * φ.ofLp k) = inner ℂ ψ φ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      have hinner2 : (∑ k : ι, star (φ.ofLp k) * ψ.ofLp k) = inner ℂ φ ψ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      calc ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) *
              (∑ l : ι, φ.ofLp k * star (φ.ofLp l) * (ψ.ofLp l * star (ψ.ofLp j)))
          = ∑ k : ι, (ψ.ofLp i * (star (ψ.ofLp k) * φ.ofLp k)) *
              ((∑ l : ι, star (φ.ofLp l) * ψ.ofLp l) * star (ψ.ofLp j)) := by
            refine sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine sum_congr rfl fun l _ => by ring
        _ = ψ.ofLp i * (∑ k : ι, star (ψ.ofLp k) * φ.ofLp k) *
              (∑ l : ι, star (φ.ofLp l) * ψ.ofLp l) * star (ψ.ofLp j) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            ring
        _ = (((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) • pureState ψ) i j := by
            rw [hinner, hinner2, Matrix.smul_apply, pureState_apply, smul_eq_mul]
            have hc : inner ℂ ψ φ * inner ℂ φ ψ = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
              rw [← inner_conj_symm ψ φ, Complex.conj_mul', Complex.ofReal_pow]
            calc ψ.ofLp i * inner ℂ ψ φ * inner ℂ φ ψ * star (ψ.ofLp j)
                = (inner ℂ ψ φ * inner ℂ φ ψ) * (ψ.ofLp i * star (ψ.ofLp j)) := by ring
              _ = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) * (ψ.ofLp i * star (ψ.ofLp j)) := by rw [hc]
    have hsqrt_gram : CFC.sqrt ((pureState φ * pureState ψ)ᴴ * (pureState φ * pureState ψ)) =
        (‖inner ℂ φ ψ‖ : ℂ) • pureState ψ := by
      rw [hgram]
      have h1 : ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) • pureState ψ =
          (‖inner ℂ φ ψ‖ ^ 2 : ℝ) • pureState ψ := by
        ext i j; simp [Complex.real_smul]
      have h2 : (‖inner ℂ φ ψ‖ : ℂ) • pureState ψ = (‖inner ℂ φ ψ‖ : ℝ) • pureState ψ := by
        ext i j; simp [Complex.real_smul]
      rw [h1, h2]
      refine (CFC.sqrt_eq_iff _ _ ?_ ?_).mpr ?_
      · exact Matrix.nonneg_iff_posSemidef.mpr ((posSemidef_pureState ψ).smul (sq_nonneg _))
      · exact Matrix.nonneg_iff_posSemidef.mpr ((posSemidef_pureState ψ).smul (norm_nonneg _))
      · rw [Matrix.smul_mul, Matrix.mul_smul, hQ_sq, smul_smul, ← sq]
    change ‖inner ℂ φ ψ‖ ≤ (CFC.sqrt (pureState φ) * CFC.sqrt (pureState ψ)).traceNorm
    rw [hsqrtP, hsqrtQ, Matrix.traceNorm, hsqrt_gram, trace_smul, smul_eq_mul, trace_pureState,
      hψ, one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  have h1 : 1 - rootFidelity (pureState φ) (pureState ψ) ^ 2 ≤ ‖φ - ψ‖ ^ 2 := by
    have hinner_le : (inner ℂ φ ψ).re ≤ ‖inner ℂ φ ψ‖ := Complex.re_le_norm _
    have hinner_le1 : ‖inner ℂ φ ψ‖ ≤ 1 := by
      calc ‖inner ℂ φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
        _ = 1 := by rw [hφ, hψ, mul_one]
    have hrf_nonneg : 0 ≤ rootFidelity (pureState φ) (pureState ψ) :=
      (norm_nonneg _).trans hfid
    have hsq_le : ‖inner ℂ φ ψ‖ ^ 2 ≤ rootFidelity (pureState φ) (pureState ψ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfid 2
    have hnorm_sub : ‖φ - ψ‖ ^ 2 = 2 - 2 * (inner ℂ φ ψ).re := by
      rw [norm_sub_sq (𝕜 := ℂ), hφ, hψ, one_pow]
      change 1 - 2 * (inner ℂ φ ψ).re + 1 = 2 - 2 * (inner ℂ φ ψ).re
      ring
    rw [hnorm_sub]
    nlinarith [sq_nonneg (1 - ‖inner ℂ φ ψ‖)]
  calc traceDistance (pureState φ) (pureState ψ)
      ≤ Real.sqrt (1 - rootFidelity (pureState φ) (pureState ψ) ^ 2) := hfg
    _ ≤ Real.sqrt (‖φ - ψ‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖φ - ψ‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Pure-state POVM distance bound**:
if `φ` and `ψ` are unit states with `‖φ - ψ‖ ≤ ε`, then performing any POVM measurement
yields outcome distributions with statistical distance at most `ε` (and hence at most `4 * ε`). -/
theorem bbbv_lemma1 {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (M : POVM A ι) {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    {ε : ℝ} (hdist : ‖φ - ψ‖ ≤ ε) :
    dist (M.measure φ hφ) (M.measure ψ hψ) ≤ 4 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hdist
  have hle : dist (M.measure φ hφ) (M.measure ψ hψ) ≤ ‖φ - ψ‖ := by
    rw [Cslib.Probability.PMF.dist_eq, ← POVM.measureDensity_pureState M φ hφ,
      ← POVM.measureDensity_pureState M ψ hψ]
    have hsum :
        (∑ a : A, |((M.measureDensity (pureState φ) (isDensityMatrix_pureState hφ)) a).toReal -
            ((M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) a).toReal|) / 2 =
        (1 / 2 : ℝ) * ∑ a : A, |M.densityProb (pureState φ) a - M.densityProb (pureState ψ) a| := by
      rw [div_eq_mul_inv, mul_comm, one_div]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [POVM.measureDensity_apply, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (M.densityProb_nonneg (posSemidef_pureState φ) a),
        ENNReal.toReal_ofReal (M.densityProb_nonneg (posSemidef_pureState ψ) a)]
    rw [hsum]
    exact (M.half_sum_abs_densityProb_sub_le_traceDistance (pureState φ) (pureState ψ)).trans
      (traceDistance_pureState_le_norm_sub hφ hψ)
  linarith

/-- Sharp pure-state POVM distance bound: the statistical distance is in fact at most `ε`. -/
theorem bbbv_lemma1_sharp {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (M : POVM A ι) {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    {ε : ℝ} (hdist : ‖φ - ψ‖ ≤ ε) :
    dist (M.measure φ hφ) (M.measure ψ hψ) ≤ ε := by
  rw [Cslib.Probability.PMF.dist_eq, ← POVM.measureDensity_pureState M φ hφ,
    ← POVM.measureDensity_pureState M ψ hψ]
  have hsum :
      (∑ a : A, |((M.measureDensity (pureState φ) (isDensityMatrix_pureState hφ)) a).toReal -
          ((M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) a).toReal|) / 2 =
      (1 / 2 : ℝ) * ∑ a : A, |M.densityProb (pureState φ) a - M.densityProb (pureState ψ) a| := by
    rw [div_eq_mul_inv, mul_comm, one_div]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [POVM.measureDensity_apply, POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (M.densityProb_nonneg (posSemidef_pureState φ) a),
      ENNReal.toReal_ofReal (M.densityProb_nonneg (posSemidef_pureState ψ) a)]
  rw [hsum]
  exact ((M.half_sum_abs_densityProb_sub_le_traceDistance (pureState φ) (pureState ψ)).trans
    (traceDistance_pureState_le_norm_sub hφ hψ)).trans hdist

/-! ### Quantum query hybrid bound: quantum query hybrid bound -/

/-- A `T`-query unitary quantum algorithm over query register `α` and workspace `W`,
alternating unitaries `U 0, ..., U T` with `T` oracle calls . -/
noncomputable def runQueryAlg {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) : ℕ → EuclideanSpace ℂ (α × W)
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (O (runQueryAlg U O ψ₀ t))

/-- Evaluation of `runQueryAlg` at step `0`. -/
@[simp] theorem runQueryAlg_zero {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) :
    runQueryAlg U O ψ₀ 0 = U 0 ψ₀ := by
  rfl

/-- Evaluation of `runQueryAlg` at step `t + 1`. -/
@[simp] theorem runQueryAlg_succ {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) (t : ℕ) :
    runQueryAlg U O ψ₀ (t + 1) = U (t + 1) (O (runQueryAlg U O ψ₀ t)) := by
  rfl

/-- Query algorithms preserve norms. -/
theorem norm_runQueryAlg {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) (t : ℕ) :
    ‖runQueryAlg U O ψ₀ t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => exact (U 0).norm_map ψ₀
  | succ t ih => rw [runQueryAlg, LinearIsometryEquiv.norm_map, O.norm_map, ih]

/-- Query magnitude `q_x(|φ⟩) = ∑_y |φ(x, y)|²` on query input `x`. -/
@[expose] noncomputable def queryWeight {α W : Type*} [Fintype W]
    (φ : EuclideanSpace ℂ (α × W)) (x : α) : ℝ :=
  ∑ y : W, ‖φ.ofLp (x, y)‖ ^ 2

/-- Sum formula for `queryWeight`. -/
theorem queryWeight_eq_sum {α W : Type*} [Fintype W]
    (φ : EuclideanSpace ℂ (α × W)) (x : α) :
    queryWeight φ x = ∑ y : W, ‖φ.ofLp (x, y)‖ ^ 2 :=
  rfl

/-- Query magnitude is nonnegative. -/
theorem queryWeight_nonneg {α W : Type*} [Fintype W]
    (φ : EuclideanSpace ℂ (α × W)) (x : α) : 0 ≤ queryWeight φ x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Sum of query magnitudes over all `x` equals `‖φ‖²`. -/
theorem sum_queryWeight {α W : Type*} [Fintype α] [Fintype W]
    (φ : EuclideanSpace ℂ (α × W)) :
    ∑ x : α, queryWeight φ x = ‖φ‖ ^ 2 := by
  simp only [queryWeight, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- Total query magnitude of `S` across `T` queries: `q_S = ∑_{t < T} ∑_{x ∈ S} q_x(|φ_t⟩)`. -/
@[expose] noncomputable def setQueryWeight {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) (T : ℕ) (S : Finset α) : ℝ :=
  ∑ t ∈ range T, ∑ x ∈ S, queryWeight (runQueryAlg U O ψ₀ t) x

/-- Sum formula for `setQueryWeight`. -/
theorem setQueryWeight_eq_sum {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) (T : ℕ) (S : Finset α) :
    setQueryWeight U O ψ₀ T S =
      ∑ t ∈ range T, ∑ x ∈ S, queryWeight (runQueryAlg U O ψ₀ t) x :=
  rfl

/-- Total query magnitude over all `x` across `T` queries equals `T * ‖ψ₀‖²`. -/
theorem setQueryWeight_univ {α W : Type*} [Fintype α] [Fintype W]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (ψ₀ : EuclideanSpace ℂ (α × W)) (T : ℕ) :
    setQueryWeight U O ψ₀ T univ = (T : ℝ) * ‖ψ₀‖ ^ 2 := by
  simp only [setQueryWeight, sum_queryWeight, norm_runQueryAlg, sum_const, card_range,
    nsmul_eq_mul]

/-- The projection of `φ` onto query inputs in `S`. -/
noncomputable def queryProj {α W : Type*} [DecidableEq α] (S : Finset α)
    (φ : EuclideanSpace ℂ (α × W)) : EuclideanSpace ℂ (α × W) :=
  WithLp.toLp 2 fun p => if p.1 ∈ S then φ.ofLp p else 0

/-- Coordinate evaluation of `queryProj S φ`. -/
@[simp] theorem queryProj_ofLp {α W : Type*} [DecidableEq α] (S : Finset α)
    (φ : EuclideanSpace ℂ (α × W)) (p : α × W) :
    (queryProj S φ).ofLp p = if p.1 ∈ S then φ.ofLp p else 0 := by
  rfl

/-- `‖queryProj S φ‖² = ∑_{x ∈ S} queryWeight φ x`. -/
theorem norm_sq_queryProj {α W : Type*} [Fintype α] [Fintype W] [DecidableEq α]
    (S : Finset α) (φ : EuclideanSpace ℂ (α × W)) :
    ‖queryProj S φ‖ ^ 2 = ∑ x ∈ S, queryWeight φ x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [queryProj, PiLp.toLp_apply, queryWeight]
  rw [← Finset.sum_subset (subset_univ S)]
  · refine sum_congr rfl fun x hx => ?_
    simp [hx]
  · intro x _ hx; simp [hx]

/-- **Quantum query hybrid bound**:
if two unitary oracles `O` and `O'` agree on all states supported outside `S` (i.e. `O` and `O'`
differ only on query inputs in `S`) and `q_S ≤ ε`, then the final states after `T` queries
satisfy `‖φ - ψ‖ ≤ 2 * √(T * ε)`. -/
theorem bbbv_lemma2 {α W : Type*} [Fintype α] [Fintype W] [DecidableEq α]
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O O' : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    {S : Finset α}
    (hagree : ∀ φ, O φ - O' φ = O (queryProj S φ) - O' (queryProj S φ))
    (ψ₀ : EuclideanSpace ℂ (α × W)) (T : ℕ) {ε : ℝ} (_hε : 0 ≤ ε)
    (hq : setQueryWeight U O ψ₀ T S ≤ ε) :
    ‖runQueryAlg U O ψ₀ T - runQueryAlg U O' ψ₀ T‖ ≤ 2 * Real.sqrt ((T : ℝ) * ε) := by
 -- Step 1: Hybrid telescope gives `‖φ_T - ψ_T‖ ≤ 2 * ∑_{t < T} ‖queryProj S φ_t‖`.
  have hstep : ∀ t,
      ‖runQueryAlg U O ψ₀ t - runQueryAlg U O' ψ₀ t‖ ≤
        2 * ∑ j ∈ range t, ‖queryProj S (runQueryAlg U O ψ₀ j)‖ := by
    intro t
    induction t with
    | zero => simp [runQueryAlg]
    | succ t ih =>
      set a := runQueryAlg U O ψ₀ t
      set b := runQueryAlg U O' ψ₀ t
      have hrw : runQueryAlg U O ψ₀ (t + 1) - runQueryAlg U O' ψ₀ (t + 1) =
          U (t + 1) (O a - O' b) := by
        simp [runQueryAlg, a, b]
      rw [hrw, LinearIsometryEquiv.norm_map, sum_range_succ, mul_add]
      have hdiff : ‖O a - O' a‖ ≤ 2 * ‖queryProj S a‖ := by
        rw [hagree a]
        calc ‖O (queryProj S a) - O' (queryProj S a)‖
            ≤ ‖O (queryProj S a)‖ + ‖O' (queryProj S a)‖ := norm_sub_le _ _
          _ = 2 * ‖queryProj S a‖ := by rw [O.norm_map, O'.norm_map]; ring
      calc ‖O a - O' b‖
          ≤ ‖O a - O' a‖ + ‖O' a - O' b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖O a - O' a‖ + ‖a - b‖ := by rw [← map_sub, O'.norm_map]
        _ ≤ 2 * ‖queryProj S a‖ + 2 * ∑ j ∈ range t, ‖queryProj S (runQueryAlg U O ψ₀ j)‖ := by
            linarith
        _ = _ := by ring
 -- Step 2: Cauchy-Schwarz on `∑_{t < T} ‖queryProj S φ_t‖`.
  have hcs := sq_sum_le_card_mul_sum_sq (s := range T)
    (f := fun j => ‖queryProj S (runQueryAlg U O ψ₀ j)‖)
  rw [card_range] at hcs
  have hsum_sq : ∑ j ∈ range T, ‖queryProj S (runQueryAlg U O ψ₀ j)‖ ^ 2 ≤ ε := by
    simpa only [norm_sq_queryProj, setQueryWeight] using hq
  have hsq : (∑ j ∈ range T, ‖queryProj S (runQueryAlg U O ψ₀ j)‖) ^ 2 ≤ (T : ℝ) * ε :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg T))
  have hsqrt : ∑ j ∈ range T, ‖queryProj S (runQueryAlg U O ψ₀ j)‖ ≤ Real.sqrt ((T : ℝ) * ε) :=
    Real.le_sqrt_of_sq_le hsq
  exact (hstep T).trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))

/-- Combined hybrid statistical-distance bound for quantum query algorithms:
`dist (M.measure φ) (M.measure ψ) ≤ 4 * √(T * ε)` (in fact `≤ 2 * √(T * ε)`). -/
theorem bbbv_dist_le {α W A : Type*} [Fintype α] [Fintype W] [DecidableEq α] [DecidableEq W]
    [Fintype A]
    (M : POVM A (α × W))
    (U : ℕ → EuclideanSpace ℂ (α × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    (O O' : EuclideanSpace ℂ (α × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (α × W))
    {S : Finset α}
    (hagree : ∀ φ, O φ - O' φ = O (queryProj S φ) - O' (queryProj S φ))
    {ψ₀ : EuclideanSpace ℂ (α × W)} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : setQueryWeight U O ψ₀ T S ≤ ε) :
    dist (M.measure (runQueryAlg U O ψ₀ T) (by rw [norm_runQueryAlg, hψ₀]))
         (M.measure (runQueryAlg U O' ψ₀ T) (by rw [norm_runQueryAlg, hψ₀])) ≤
      4 * Real.sqrt ((T : ℝ) * ε) := by
  have hnorm := bbbv_lemma2 U O O' hagree ψ₀ T hε hq
  have hsharp := bbbv_lemma1_sharp M
    (by rw [norm_runQueryAlg, hψ₀]) (by rw [norm_runQueryAlg, hψ₀]) hnorm
  have hnonneg : 0 ≤ Real.sqrt ((T : ℝ) * ε) := Real.sqrt_nonneg _
  linarith

/-- Classical XOR oracle unitary `|x, y⟩ ↦ |x, y ⊕ f x⟩` on `α × (Fin k → Bool)`. -/
noncomputable def xorOracle {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (f : α → Fin k → Bool) :
    EuclideanSpace ℂ (α × (Fin k → Bool)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × (Fin k → Bool)) :=
  unitaryEquiv
    ⟨Matrix.of fun p q =>
        if p.1 = q.1 ∧ p.2 = (fun i => q.2 i ^^ f q.1 i) then 1 else 0, by
      rw [mem_unitaryGroup_iff]
      ext p r
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      let q₀ : α × (Fin k → Bool) := (p.1, fun i => p.2 i ^^ f p.1 i)
      rw [sum_eq_single q₀]
      · simp only [q₀, true_and, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, ↓reduceIte,
          one_mul]
        by_cases hpr : p = r
        · subst hpr; simp
        · have hne : ¬ (r.1 = p.1 ∧ r.2 = p.2) := fun ⟨h1, h2⟩ =>
            hpr (Prod.ext h1.symm h2.symm)
          have hne' : ¬ (r.1 = p.1 ∧ r.2 = fun i => p.2 i) := hne
          simp [hpr, hne']
      · intro q _ hq
        have hbad : ¬ (p.1 = q.1 ∧ p.2 = fun i => q.2 i ^^ f q.1 i) := by
          rintro ⟨h1, h2⟩
          apply hq
          refine Prod.ext h1.symm ?_
          ext i
          dsimp [q₀]
          rw [h2, ← h1]
          simp
        simp [hbad]
      · intro h; exact absurd (mem_univ q₀) h⟩

/-- `xorOracle` maps `|x, y⟩` to `|x, y ⊕ f x⟩`. -/
theorem xorOracle_apply {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (f : α → Fin k → Bool) (ψ : EuclideanSpace ℂ (α × (Fin k → Bool)))
    (p : α × (Fin k → Bool)) :
    (xorOracle f ψ).ofLp p = ψ.ofLp (p.1, fun i => p.2 i ^^ f p.1 i) := by
  simp only [xorOracle, unitaryEquiv_apply, mulVec, dotProduct, Matrix.of_apply]
  let q₀ : α × (Fin k → Bool) := (p.1, fun i => p.2 i ^^ f p.1 i)
  rw [sum_eq_single q₀]
  · simp [q₀]
  · intro q _ hq
    have hbad : ¬ (p.1 = q.1 ∧ p.2 = fun i => q.2 i ^^ f q.1 i) := by
      rintro ⟨h1, h2⟩
      apply hq
      refine Prod.ext h1.symm ?_
      ext i
      dsimp [q₀]
      rw [h2, ← h1]
      simp
    simp [hbad]
  · intro h; exact absurd (mem_univ q₀) h

end CslibFrontier.Quantum.BBBV
