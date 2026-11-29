module

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order

/-!
# Spectral Threshold Projectors for Density Matrices

For a Hermitian matrix `H` on a finite-dimensional complex inner product space `ℂ^ι` and a real
threshold `t`, `CslibFrontier.Quantum.spectralProjGe` constructs the orthogonal spectral projector
onto the eigenspace of `H` with eigenvalues at least `t`.

## Main definitions

* `CslibFrontier.Quantum.spectralProjGe`: the spectral projector onto eigenvalues `≥ t` of a
  Hermitian matrix `H`.

## Main results

* `CslibFrontier.Quantum.isHermitian_spectralProjGe`,
  `CslibFrontier.Quantum.spectralProjGe_mul_self`,
  `CslibFrontier.Quantum.posSemidef_spectralProjGe`,
  `CslibFrontier.Quantum.posSemidef_one_sub_spectralProjGe`: basic projector and positive
  semidefiniteness properties of `spectralProjGe` and its orthogonal complement `1 - P`.
* `CslibFrontier.Quantum.re_trace_mul_nonneg_of_posSemidef`: `0 ≤ Re Tr(A B)` for positive
  semidefinite matrices `A, B`.
* `CslibFrontier.Quantum.re_trace_mul_conjTranspose_le_sqrt`: Frobenius Cauchy–Schwarz bound
  `Re Tr(A Bᴴ) ≤ √(Re Tr(A Aᴴ)) · √(Re Tr(B Bᴴ))`.
* `CslibFrontier.Quantum.spectralProjGe_trace_le`: operator Markov inequality
  `Re Tr(P_t σ) ≤ t⁻¹ Re Tr(H σ)` for PSD `H`, density matrix `σ`, and `t > 0`.
* `CslibFrontier.Quantum.one_sub_spectralProjGe_trace_le`: complementary spectral projector error
  bound `Re Tr((1 - P_t) τ) ≤ √t + √(1 - Re Tr(M τ))` when `0 ≤ M ≤ 1`, `M ≤ H`, and `τ` is a
  density matrix.
-/

public section

namespace CslibFrontier.Quantum

open Cslib.Quantum Matrix
open scoped ComplexOrder MatrixOrder

/-- Spectral projector onto eigenvalues `≥ t` of a Hermitian matrix `H`. -/
noncomputable def spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (Matrix.diagonal fun i : ι => if t ≤ hH.eigenvalues i then (1 : ℂ) else 0)

/-- `spectralProjGe` is Hermitian. -/
theorem isHermitian_spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (spectralProjGe hH t).IsHermitian := by
  unfold spectralProjGe
  rw [Unitary.conjStarAlgAut_apply]
  change ((hH.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
    ((hH.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ).IsHermitian
  have hdiag :
      (Matrix.diagonal fun i : ι =>
        if t ≤ hH.eigenvalues i then (1 : ℂ) else 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; by_cases hi : t ≤ hH.eigenvalues i <;> simp [hi]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]

/-- `spectralProjGe` is idempotent (`P * P = P`). -/
theorem spectralProjGe_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    spectralProjGe hH t * spectralProjGe hH t = spectralProjGe hH t := by
  unfold spectralProjGe
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; congr 1; funext i
  by_cases hi : t ≤ hH.eigenvalues i <;> simp [hi]

/-- `spectralProjGe` is positive semidefinite. -/
theorem posSemidef_spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (spectralProjGe hH t).PosSemidef := by
  have hsq : (spectralProjGe hH t)ᴴ * spectralProjGe hH t = spectralProjGe hH t := by
    rw [(isHermitian_spectralProjGe hH t).eq, spectralProjGe_mul_self]
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _

/-- `1 - spectralProjGe` is positive semidefinite. -/
theorem posSemidef_one_sub_spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (1 - spectralProjGe hH t).PosSemidef := by
  have hsq : (1 - spectralProjGe hH t)ᴴ * (1 - spectralProjGe hH t) =
      1 - spectralProjGe hH t := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (isHermitian_spectralProjGe hH t).eq,
      Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, spectralProjGe_mul_self]
    abel
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _

/-- The trace of the product of two positive semidefinite matrices has nonnegative real part. -/
theorem re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let S := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = (Sᴴ * A * S).trace := by
    rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hS.isHermitian.eq]
  rw [htr]
  exact (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same S).trace_nonneg).1

/-- Cauchy–Schwarz inequality for `Re Tr(A * Bᴴ)` on finite complex matrices. -/
theorem re_trace_mul_conjTranspose_le_sqrt {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    (A * Bᴴ).trace.re ≤
      Real.sqrt (A * Aᴴ).trace.re * Real.sqrt (B * Bᴴ).trace.re := by
  classical
  let a : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => A ij.1 ij.2
  let b : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => B ij.1 ij.2
  have hinner (X Y : Matrix ι ι ℂ) :
      inner ℂ (WithLp.toLp 2 fun ij : ι × ι => Y ij.1 ij.2)
        (WithLp.toLp 2 fun ij : ι × ι => X ij.1 ij.2) = (X * Yᴴ).trace := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  have hnorm (X : Matrix ι ι ℂ) :
      ‖(WithLp.toLp 2 fun ij : ι × ι => X ij.1 ij.2 : EuclideanSpace ℂ (ι × ι))‖ =
        Real.sqrt (X * Xᴴ).trace.re := by
    have h1 := @norm_sq_eq_re_inner ℂ (EuclideanSpace ℂ (ι × ι)) _ _ _
      (WithLp.toLp 2 fun ij : ι × ι => X ij.1 ij.2)
    rw [hinner X X] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), h1]; rfl
  have hcs := re_inner_le_norm (𝕜 := ℂ) b a
  change (inner ℂ b a).re ≤ ‖b‖ * ‖a‖ at hcs
  rw [hinner A B, hnorm B, hnorm A, mul_comm] at hcs
  exact hcs

/-- Markov-type operator bound: for positive semidefinite `H` and threshold `t > 0`,
`Re Tr(P_t σ) ≤ t⁻¹ Re Tr(H σ)` for every density matrix `σ`. -/
theorem spectralProjGe_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H σ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hσ : IsDensityMatrix σ)
    {t : ℝ} (ht : 0 < t) :
    (spectralProjGe hH.isHermitian t * σ).trace.re ≤ (1 / t) * (H * σ).trace.re := by
  have hsub_psd : (((1 / t : ℝ) : ℂ) • H - spectralProjGe hH.isHermitian t).PosSemidef := by
    let U := hH.isHermitian.eigenvectorUnitary
    have hdiag :
        (Matrix.diagonal fun i : ι =>
          (((1 / t) * hH.isHermitian.eigenvalues i -
            if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      rw [Complex.ofReal_re]
      have hev : 0 ≤ hH.isHermitian.eigenvalues i := hH.eigenvalues_nonneg i
      by_cases hle : t ≤ hH.isHermitian.eigenvalues i
      · simp only [hle, ↓reduceIte, sub_nonneg, one_div]
        rw [inv_mul_eq_div, one_le_div ht]
        exact hle
      · simp only [hle, ↓reduceIte, sub_zero]
        positivity
    have hconj :
        ((1 / t : ℝ) : ℂ) • H - spectralProjGe hH.isHermitian t =
          Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i : ι =>
            (((1 / t) * hH.isHermitian.eigenvalues i -
              if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)) := by
      unfold spectralProjGe
      conv_lhs => arg 1; arg 2; rw [hH.isHermitian.spectral_theorem]
      rw [← map_smul, ← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_mul]
        by_cases hle : t ≤ hH.isHermitian.eigenvalues i <;> simp [hle]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hconj, Unitary.conjStarAlgAut_apply]
    change ((U : Matrix ι ι ℂ) * _ * ((U : Matrix ι ι ℂ))ᴴ).PosSemidef
    have hUeq : (U : Matrix ι ι ℂ) * (Matrix.diagonal fun i : ι =>
        (((1 / t) * hH.isHermitian.eigenvalues i -
          if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)) *
        ((U : Matrix ι ι ℂ))ᴴ =
      (((U : Matrix ι ι ℂ))ᴴ)ᴴ * (Matrix.diagonal fun i : ι =>
        (((1 / t) * hH.isHermitian.eigenvalues i -
          if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)) *
        ((U : Matrix ι ι ℂ))ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hUeq]
    exact hdiag.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)ᴴ
  have hnn := re_trace_mul_nonneg_of_posSemidef hsub_psd hσ.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
  linarith

/-- Spectral projector error bound: if `0 ≤ M ≤ 1`, `M ≤ H`, and `P = spectralProjGe H t`
(`t > 0`), then for any density matrix `τ`,
`Re Tr((1 - P) τ) ≤ √t + √(1 - Re Tr(M τ))`. -/
theorem one_sub_spectralProjGe_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H M τ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) (hMH : (H - M).PosSemidef) (hτ : IsDensityMatrix τ)
    {t : ℝ} (ht : 0 < t) :
    ((1 - spectralProjGe hH.isHermitian t) * τ).trace.re ≤
      Real.sqrt t + Real.sqrt (1 - (M * τ).trace.re) := by
  set P := spectralProjGe hH.isHermitian t
  set Q := 1 - P
  have hP_sq : P * P = P := spectralProjGe_mul_self _ _
  have hQ_herm : Qᴴ = Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (isHermitian_spectralProjGe _ _).eq]
  have hQ_sq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hP_sq]; abel
  have hQHQ : ((t : ℂ) • Q - Q * H * Q).PosSemidef := by
    let U := hH.isHermitian.eigenvectorUnitary
    have hU : Unitary.conjStarAlgAut ℂ _ U 1 = (1 : Matrix ι ι ℂ) := map_one _
    have hQ_eq : Q = Unitary.conjStarAlgAut ℂ _ U
        (Matrix.diagonal fun i : ι =>
          if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ) else 1) := by
      dsimp only [Q, P, spectralProjGe]
      rw [← hU, ← map_sub]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; by_cases hle : t ≤ hH.isHermitian.eigenvalues i <;> simp [hle]
      · simp [hij]
    have hdiag :
        (Matrix.diagonal fun i : ι =>
          if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
          else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases hle : t ≤ hH.isHermitian.eigenvalues i
      · simp [hle]
      · simp only [hle, ↓reduceIte, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im,
          and_true]
        linarith
    have hconj :
        (t : ℂ) • Q - Q * H * Q = Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal fun i : ι =>
            if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
            else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      rw [hQ_eq]
      conv_lhs => arg 2; arg 1; arg 2; rw [hH.isHermitian.spectral_theorem]
      rw [← map_smul, ← map_mul, ← map_mul, ← map_sub]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          smul_eq_mul]
        by_cases hle : t ≤ hH.isHermitian.eigenvalues i
        · simp [hle]
        · simp [hle, Complex.ofReal_sub]
      · simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]
    rw [hconj, Unitary.conjStarAlgAut_apply]
    change ((U : Matrix ι ι ℂ) * _ * ((U : Matrix ι ι ℂ))ᴴ).PosSemidef
    have hUeq : (U : Matrix ι ι ℂ) * (Matrix.diagonal fun i : ι =>
        if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
        else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)) * ((U : Matrix ι ι ℂ))ᴴ =
      (((U : Matrix ι ι ℂ))ᴴ)ᴴ * (Matrix.diagonal fun i : ι =>
        if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
        else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)) * ((U : Matrix ι ι ℂ))ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hUeq]
    exact hdiag.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)ᴴ
  have hQMQ_le_t : (Q * M * Q * τ).trace.re ≤ t := by
    have h1 : (Q * (H - M) * Q).PosSemidef := by
      have := hMH.conjTranspose_mul_mul_same Q
      rwa [hQ_herm] at this
    have h2 : ((t : ℂ) • (1 : Matrix ι ι ℂ) - (t : ℂ) • Q).PosSemidef := by
      have : (t : ℂ) • (1 : Matrix ι ι ℂ) - (t : ℂ) • Q = (t : ℂ) • P := by
        simp [Q, smul_sub]
      rw [this]
      exact (posSemidef_spectralProjGe _ _).smul (Complex.nonneg_iff.mpr ⟨ht.le, rfl⟩)
    have hsum : ((t : ℂ) • (1 : Matrix ι ι ℂ) - Q * M * Q).PosSemidef := by
      have heq : (t : ℂ) • (1 : Matrix ι ι ℂ) - Q * M * Q =
          ((t : ℂ) • (1 : Matrix ι ι ℂ) - (t : ℂ) • Q) +
          ((t : ℂ) • Q - Q * H * Q) + Q * (H - M) * Q := by
        rw [Matrix.mul_sub Q H M, Matrix.sub_mul (Q * H) (Q * M) Q,
          sub_add_sub_cancel, sub_add_sub_cancel]
      rw [heq]
      exact (h2.add hQHQ).add h1
    have hnn := re_trace_mul_nonneg_of_posSemidef hsum hτ.posSemidef
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hτ.trace_eq_one, Complex.sub_re, smul_eq_mul, mul_one, Complex.ofReal_re] at hnn
    linarith
  have hsplit : (Q * τ).trace.re = (Q * M * τ).trace.re + (Q * (1 - M) * τ).trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add]
    simp
  let Rτ := CFC.sqrt τ
  let RM := CFC.sqrt M
  let R1M := CFC.sqrt (1 - M)
  have hRτ_h : Rτᴴ = Rτ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian.eq
  have hRM_h : RMᴴ = RM :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hR1M_h : R1Mᴴ = R1M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - M))).isHermitian.eq
  have hRτ2 : Rτ * Rτ = τ := CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg
  have hRM2 : RM * RM = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hR1M2 : R1M * R1M = 1 - M := CFC.sqrt_mul_sqrt_self (1 - M) hM1.nonneg
  have hterm1 : (Q * M * τ).trace.re ≤ Real.sqrt t := by
    let A := Rτ * Q * RM
    let B := Rτ * RM
    have hAB : (A * Bᴴ).trace = (Q * M * τ).trace := by
      dsimp only [A, B]
      rw [Matrix.conjTranspose_mul, hRM_h, hRτ_h, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc RM RM, hRM2, ← Matrix.mul_assoc Q M, Matrix.trace_mul_comm Rτ,
        Matrix.mul_assoc, hRτ2]
    have hAA : (A * Aᴴ).trace = (Q * M * Q * τ).trace := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRM_h, hQ_herm, hRτ_h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc RM RM, hRM2, Matrix.trace_mul_comm Rτ]
      simp only [Matrix.mul_assoc, hRτ2]
    have hBB : (B * Bᴴ).trace = (M * τ).trace := by
      dsimp only [B]
      rw [Matrix.conjTranspose_mul, hRM_h, hRτ_h, Matrix.mul_assoc, ← Matrix.mul_assoc RM RM,
        hRM2, Matrix.trace_mul_comm Rτ, Matrix.mul_assoc, hRτ2]
    have hM_le1 : (M * τ).trace.re ≤ 1 := by
      have hnn := re_trace_mul_nonneg_of_posSemidef hM1 hτ.posSemidef
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one, Complex.sub_re,
        Complex.one_re] at hnn
      linarith
    have hcs := re_trace_mul_conjTranspose_le_sqrt A B
    rw [hAB, hAA, hBB] at hcs
    calc (Q * M * τ).trace.re
        ≤ Real.sqrt (Q * M * Q * τ).trace.re * Real.sqrt (M * τ).trace.re := hcs
      _ ≤ Real.sqrt t * 1 := by
          refine mul_le_mul (Real.sqrt_le_sqrt hQMQ_le_t) (Real.sqrt_le_one.mpr hM_le1)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt t := mul_one _
  have hterm2 : (Q * (1 - M) * τ).trace.re ≤ Real.sqrt (1 - (M * τ).trace.re) := by
    let A := Rτ * Q * R1M
    let B := Rτ * R1M
    have hAB : (A * Bᴴ).trace = (Q * (1 - M) * τ).trace := by
      dsimp only [A, B]
      rw [Matrix.conjTranspose_mul, hR1M_h, hRτ_h, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc R1M R1M, hR1M2, ← Matrix.mul_assoc Q (1 - M),
        Matrix.trace_mul_comm Rτ, Matrix.mul_assoc, hRτ2]
    have hAA : (A * Aᴴ).trace = (Q * (1 - M) * Q * τ).trace := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR1M_h, hQ_herm, hRτ_h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R1M R1M, hR1M2, Matrix.trace_mul_comm Rτ]
      simp only [Matrix.mul_assoc, hRτ2]
    have hBB : (B * Bᴴ).trace.re = 1 - (M * τ).trace.re := by
      have h1 : (B * Bᴴ).trace = ((1 - M) * τ).trace := by
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, hR1M_h, hRτ_h, Matrix.mul_assoc,
          ← Matrix.mul_assoc R1M R1M, hR1M2, Matrix.trace_mul_comm Rτ, Matrix.mul_assoc, hRτ2]
      rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one, Complex.sub_re,
        Complex.one_re]
    have hQ1MQ_le1 : (Q * (1 - M) * Q * τ).trace.re ≤ 1 := by
      have hsub1 : (1 - Q * (1 - M) * Q).PosSemidef := by
        have heq : 1 - Q * (1 - M) * Q = P + Q * M * Q := by
          have h1 : Q * (1 - M) * Q = Q - Q * M * Q := by
            rw [Matrix.mul_sub Q 1 M, mul_one, Matrix.sub_mul Q (Q * M) Q, hQ_sq]
          rw [h1, sub_eq_iff_eq_add, add_assoc, add_sub_cancel, add_comm]
          exact (sub_add_cancel (1 : Matrix ι ι ℂ) P).symm
        rw [heq]
        have hQMQ : (Q * M * Q).PosSemidef := by
          have := hM.conjTranspose_mul_mul_same Q
          rwa [hQ_herm] at this
        exact (posSemidef_spectralProjGe _ _).add hQMQ
      have hnn := re_trace_mul_nonneg_of_posSemidef hsub1 hτ.posSemidef
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one, Complex.sub_re,
        Complex.one_re] at hnn
      linarith
    have hcs := re_trace_mul_conjTranspose_le_sqrt A B
    rw [hAB, hAA, hBB] at hcs
    calc (Q * (1 - M) * τ).trace.re
        ≤ Real.sqrt (Q * (1 - M) * Q * τ).trace.re * Real.sqrt (1 - (M * τ).trace.re) := hcs
      _ ≤ 1 * Real.sqrt (1 - (M * τ).trace.re) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hQ1MQ_le1) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - (M * τ).trace.re) := one_mul _
  linarith

end CslibFrontier.Quantum
