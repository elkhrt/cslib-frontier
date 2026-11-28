module
-- upstream: candidate

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Matrix Norms, Tensor Products, Partial Traces, and Orthonormal Hermitian Bases

This module provides finite-dimensional matrix analysis infrastructure for quantum information and
Fourier analysis on matrix algebras:

* Unnormalized Frobenius norm (`frobNormSq`, `frobNorm`), normalized Hilbert–Schmidt inner product
  `normHSInner`, normalized 2-norm `nnormTwo`, and normalized 4-norm fourth power
  `nnormFourPowFour`.
* Spectral functional calculus helpers (`cfc_eq_conj_diagonal`, `isHermitian_cfc`,
  `posSemidef_cfc`, `trace_cfc`, `posSemidef_exists_sqrt_mul`, `trace_mul_nonneg_of_posSemidef`).
* Multi-register tensor products `tensorProd` and single-register conditional expectations
  `condExpectAt`.
* Standard orthonormal bases `StdONB` of Hermitian `m × m` matrices (with `B_0 = 1`) and their
  explicit existence via generalized Gell-Mann matrices (`exists_stdONB`).

## Main definitions

* `CslibFrontier.Quantum.frobNormSq`, `frobNorm`, `normHSInner`, `nnormTwoSq`, `nnormTwo`,
  `nnormFourPowFour`
* `CslibFrontier.Quantum.tensorProd`, `condExpectAt`, `StdONB`

## Main results

* `CslibFrontier.Quantum.norm_normHSInner_le`, `nnormTwoSq_mul_le_sqrt_nnormFourPowFour`,
  `nnormTwoSq_sq_le_nnormFourPowFour`
* `CslibFrontier.Quantum.tensorProd_posSemidef`, `condExpectAt_posSemidef`
* `CslibFrontier.Quantum.exists_stdONB`
-/

public section

namespace CslibFrontier.Quantum

open Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Normalized Hilbert–Schmidt inner product and Schatten 2/4 norms -/

section Norms

variable {ι : Type*} [Fintype ι]

/-- Unnormalized Frobenius (Schatten 2-norm) squared `Tr(Aᴴ A)` as a real number. -/
@[expose] noncomputable def frobNormSq (A : Matrix ι ι ℂ) : ℝ :=
  (Aᴴ * A).trace.re

/-- Unnormalized Frobenius (Schatten 2) norm `√(Tr(Aᴴ A))`. -/
@[expose] noncomputable def frobNorm (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Normalized Hilbert–Schmidt inner product `⟨P, Q⟩ = (1 / |ι|) Tr(Pᴴ Q)`. -/
@[expose] noncomputable def normHSInner (P Q : Matrix ι ι ℂ) : ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) * (Pᴴ * Q).trace

/-- Squared normalized 2-norm `‖|M|‖₂² = (1 / |ι|) Tr(Mᴴ M)`. -/
@[expose] noncomputable def nnormTwoSq (M : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * frobNormSq M

/-- Normalized 2-norm `‖|M|‖₂ = √((1 / |ι|) Tr(Mᴴ M))`. -/
@[expose] noncomputable def nnormTwo (M : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (nnormTwoSq M)

/-- Fourth power of the normalized 4-norm `‖|M|‖₄⁴ = (1 / |ι|) Tr((Mᴴ M)²)`. -/
@[expose] noncomputable def nnormFourPowFour (M : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ((Mᴴ * M) * (Mᴴ * M)).trace.re

/-- Frobenius norm squared equals the sum of squared entry magnitudes. -/
theorem frobNormSq_eq_sum (A : Matrix ι ι ℂ) :
    frobNormSq A = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Frobenius norm squared is nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Frobenius norm squared vanishes iff the matrix is zero. -/
theorem frobNormSq_eq_zero_iff (A : Matrix ι ι ℂ) : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum]
  constructor
  · intro h
    ext i j
    have hi : ∑ k : ι, ‖A i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hj : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    simp

/-- Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Square of Frobenius norm is `frobNormSq`. -/
theorem frobNorm_sq (A : Matrix ι ι ℂ) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

/-- Squared normalized 2-norm is nonnegative. -/
theorem nnormTwoSq_nonneg (M : Matrix ι ι ℂ) : 0 ≤ nnormTwoSq M :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg M)

/-- Normalized 2-norm is nonnegative. -/
theorem nnormTwo_nonneg (M : Matrix ι ι ℂ) : 0 ≤ nnormTwo M :=
  Real.sqrt_nonneg _

/-- Square of normalized 2-norm is `nnormTwoSq`. -/
theorem nnormTwo_sq (M : Matrix ι ι ℂ) : nnormTwo M ^ 2 = nnormTwoSq M :=
  Real.sq_sqrt (nnormTwoSq_nonneg M)

/-- Normalized 2-norm squared equals the real part of the normalized self-inner product. -/
theorem nnormTwoSq_eq_re_normHSInner (M : Matrix ι ι ℂ) :
    nnormTwoSq M = (normHSInner M M).re := by
  unfold nnormTwoSq normHSInner frobNormSq
  have hcast : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]

/-- Frobenius norm squared of a Hermitian matrix equals the sum of squares of its eigenvalues. -/
theorem frobNormSq_eq_sum_eigenvalues [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    frobNormSq A = ∑ i : ι, hA.eigenvalues i ^ 2 := by
  unfold frobNormSq
  rw [hA.eq]
  have hspec := hA.spectral_theorem
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hA_eq : A = U * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hspec
  have hAA : A * A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr 2; congr 1; funext i
    simp [sq]
  rw [hAA, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Unnormalized Frobenius inner product Cauchy–Schwarz inequality. -/
theorem norm_trace_conjTranspose_mul_le (A B : Matrix ι ι ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have htr : (Aᴴ * B).trace = ∑ p : ι × ι, star (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htr]
  calc
    ‖∑ p : ι × ι, star (A p.1 p.2) * B p.1 p.2‖
        ≤ ∑ p : ι × ι, ‖star (A p.1 p.2) * B p.1 p.2‖ := norm_sum_le _ _
    _ = ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
        refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2) := by
        exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : ι × ι => ‖A p.1 p.2‖)
          (fun p : ι × ι => ‖B p.1 p.2‖)
    _ = frobNorm A * frobNorm B := by
        simp only [frobNorm, frobNormSq_eq_sum, Fintype.sum_prod_type]

/-- Triangle inequality for Frobenius norm: `frobNorm (A + B) ≤ frobNorm A + frobNorm B`. -/
theorem frobNorm_add_le (A B : Matrix ι ι ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : frobNormSq (A + B) =
        frobNormSq A + frobNormSq B + 2 * (Aᴴ * B).trace.re := by
      unfold frobNormSq
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
      have hconj : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [hconj]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [hexp, add_sq, frobNorm_sq, frobNorm_sq]
    have hcs : (Aᴴ * B).trace.re ≤ frobNorm A * frobNorm B :=
      (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le A B)
    linarith
  unfold frobNorm
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), hsq⟩

/-- Cauchy–Schwarz for Frobenius norm squared of a finite sum:
`frobNormSq (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, frobNormSq (f i)`. -/
theorem frobNormSq_sum_le {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    frobNormSq (∑ k ∈ s, f k) ≤ (s.card : ℝ) * ∑ k ∈ s, frobNormSq (f k) := by
  simp_rw [frobNormSq_eq_sum]
  rw [Finset.mul_sum]
  calc
    ∑ i : ι, ∑ j : ι, ‖(∑ k ∈ s, f k) i j‖ ^ 2
        ≤ ∑ i : ι, ∑ j : ι, (s.card : ℝ) * ∑ k ∈ s, ‖f k i j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.sum_apply]
          calc
            ‖∑ k ∈ s, f k i j‖ ^ 2
                ≤ (∑ k ∈ s, ‖f k i j‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (s.card : ℝ) * ∑ k ∈ s, ‖f k i j‖ ^ 2 := by
                  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ))
                    (fun k => ‖f k i j‖)
                  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
                  calc
                    (∑ k ∈ s, ‖f k i j‖) ^ 2
                        ≤ (Real.sqrt (s.card : ℝ) * Real.sqrt (∑ k ∈ s, ‖f k i j‖ ^ 2)) ^ 2 :=
                          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hcs 2
                    _ = Real.sqrt (s.card : ℝ) ^ 2 * Real.sqrt (∑ k ∈ s, ‖f k i j‖ ^ 2) ^ 2 :=
                          mul_pow _ _ 2
                    _ = (s.card : ℝ) * ∑ k ∈ s, ‖f k i j‖ ^ 2 := by
                          rw [Real.sq_sqrt (Nat.cast_nonneg _),
                            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ = ∑ k ∈ s, (s.card : ℝ) * ∑ i : ι, ∑ j : ι, ‖f k i j‖ ^ 2 := by
          have hswap1 :
              ∑ i : ι, ∑ j : ι, (s.card : ℝ) * ∑ k ∈ s, ‖f k i j‖ ^ 2 =
              ∑ i : ι, ∑ k ∈ s, (s.card : ℝ) * ∑ j : ι, ‖f k i j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
          rw [hswap1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]

/-- Normalized Hilbert–Schmidt Cauchy–Schwarz inequality. -/
theorem norm_normHSInner_le (A B : Matrix ι ι ℂ) :
    ‖normHSInner A B‖ ≤ nnormTwo A * nnormTwo B := by
  unfold normHSInner nnormTwo nnormTwoSq
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hmul :
      Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (frobNormSq A) *
        (Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (frobNormSq B)) =
      (Fintype.card ι : ℝ)⁻¹ * (frobNorm A * frobNorm B) := by
    have hsq : Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ)⁻¹ =
        (Fintype.card ι : ℝ)⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
    unfold frobNorm
    calc
      Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (frobNormSq A) *
          (Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (frobNormSq B))
          = (Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ)⁻¹) *
              (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) := by ring
      _ = (Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) := by
          rw [hsq]
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (norm_trace_conjTranspose_mul_le A B)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Unnormalized Frobenius norm squared of a product is bounded by the Schatten-4 norms:
`Tr((AB)ᴴ (AB)) ≤ √Tr((AᴴA)²) · √Tr((BᴴB)²)`. -/
theorem frobNormSq_mul_le_sqrt_trace_pow_four (A B : Matrix ι ι ℂ) :
    frobNormSq (A * B) ≤
      Real.sqrt (((Aᴴ * A) * (Aᴴ * A)).trace.re) *
        Real.sqrt (((Bᴴ * B) * (Bᴴ * B)).trace.re) := by
  have h1 : frobNormSq (A * B) = ((Aᴴ * A)ᴴ * (B * Bᴴ)).trace.re := by
    unfold frobNormSq
    have hHA : (Aᴴ * A)ᴴ = Aᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hHA, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Bᴴ,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Aᴴ * A)]
  have h2 : frobNormSq (B * Bᴴ) = ((Bᴴ * B) * (Bᴴ * B)).trace.re := by
    unfold frobNormSq
    have hHB : (B * Bᴴ)ᴴ = B * Bᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hHB, Matrix.mul_assoc B Bᴴ (B * Bᴴ), Matrix.trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [h1]
  calc
    ((Aᴴ * A)ᴴ * (B * Bᴴ)).trace.re
        ≤ ‖((Aᴴ * A)ᴴ * (B * Bᴴ)).trace‖ := Complex.re_le_norm _
    _ ≤ frobNorm (Aᴴ * A) * frobNorm (B * Bᴴ) := norm_trace_conjTranspose_mul_le _ _
    _ = Real.sqrt (((Aᴴ * A) * (Aᴴ * A)).trace.re) *
          Real.sqrt (((Bᴴ * B) * (Bᴴ * B)).trace.re) := by
        unfold frobNorm
        have hHA : (Aᴴ * A)ᴴ = Aᴴ * A := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [h2, frobNormSq, hHA]

/-- Fourth power of the normalized 4-norm is nonnegative. -/
theorem nnormFourPowFour_nonneg (M : Matrix ι ι ℂ) : 0 ≤ nnormFourPowFour M := by
  unfold nnormFourPowFour
  have hH : (Mᴴ * M)ᴴ = Mᴴ * M := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : ((Mᴴ * M) * (Mᴴ * M)).trace.re = frobNormSq (Mᴴ * M) := by
    unfold frobNormSq; rw [hH]
  rw [htr]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg _)

/-- Normalized 2-norm of a product bounded by normalized 4-norms:
`‖|A B|‖₂² ≤ √(‖|A|‖₄⁴) · √(‖|B|‖₄⁴)`. -/
theorem nnormTwoSq_mul_le_sqrt_nnormFourPowFour (A B : Matrix ι ι ℂ) :
    nnormTwoSq (A * B) ≤
      Real.sqrt (nnormFourPowFour A) * Real.sqrt (nnormFourPowFour B) := by
  unfold nnormTwoSq nnormFourPowFour
  rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsq : Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ)⁻¹ =
      (Fintype.card ι : ℝ)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    (Fintype.card ι : ℝ)⁻¹ * frobNormSq (A * B)
        ≤ (Fintype.card ι : ℝ)⁻¹ *
            (Real.sqrt (((Aᴴ * A) * (Aᴴ * A)).trace.re) *
              Real.sqrt (((Bᴴ * B) * (Bᴴ * B)).trace.re)) :=
          mul_le_mul_of_nonneg_left (frobNormSq_mul_le_sqrt_trace_pow_four A B)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ)⁻¹) *
          (Real.sqrt (((Aᴴ * A) * (Aᴴ * A)).trace.re) *
            Real.sqrt (((Bᴴ * B) * (Bᴴ * B)).trace.re)) := by
          rw [hsq]
    _ = (Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (((Aᴴ * A) * (Aᴴ * A)).trace.re)) *
          (Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (((Bᴴ * B) * (Bᴴ * B)).trace.re)) := by
          ring

/-- Monotonicity between normalized 2-norm and normalized 4-norm: `‖|M|‖₂⁴ ≤ ‖|M|‖₄⁴`. -/
theorem nnormTwoSq_sq_le_nnormFourPowFour (M : Matrix ι ι ℂ) :
    nnormTwoSq M ^ 2 ≤ nnormFourPowFour M := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [nnormTwoSq, nnormFourPowFour, h0]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
  have h1 : nnormTwoSq M = (normHSInner (1 : Matrix ι ι ℂ) (Mᴴ * M)).re := by
    unfold nnormTwoSq normHSInner frobNormSq
    have hcast : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Matrix.conjTranspose_one, Matrix.one_mul, hcast, Complex.re_ofReal_mul]
  have hcs := norm_normHSInner_le (1 : Matrix ι ι ℂ) (Mᴴ * M)
  have hone : nnormTwo (1 : Matrix ι ι ℂ) = 1 := by
    unfold nnormTwo nnormTwoSq frobNormSq
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
    simp [inv_mul_cancel₀ hcard.ne']
  have hMM : nnormTwoSq (Mᴴ * M) = nnormFourPowFour M := by
    unfold nnormTwoSq nnormFourPowFour frobNormSq
    have hH : (Mᴴ * M)ᴴ = Mᴴ * M := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hH]
  have hle : nnormTwoSq M ≤ Real.sqrt (nnormFourPowFour M) := by
    calc
      nnormTwoSq M = (normHSInner (1 : Matrix ι ι ℂ) (Mᴴ * M)).re := h1
      _ ≤ ‖normHSInner (1 : Matrix ι ι ℂ) (Mᴴ * M)‖ := Complex.re_le_norm _
      _ ≤ nnormTwo (1 : Matrix ι ι ℂ) * nnormTwo (Mᴴ * M) := hcs
      _ = Real.sqrt (nnormFourPowFour M) := by rw [hone, one_mul, nnormTwo, hMM]
  calc
    nnormTwoSq M ^ 2 ≤ Real.sqrt (nnormFourPowFour M) ^ 2 :=
      pow_le_pow_left₀ (nnormTwoSq_nonneg M) hle 2
    _ = nnormFourPowFour M := Real.sq_sqrt (nnormFourPowFour_nonneg M)

/-- Normalized 2-norm squared of a sum of orthogonal matrices is the sum of squared norms. -/
theorem nnormTwoSq_sum_of_orthogonal {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → normHSInner (f i) (f j) = 0) :
    nnormTwoSq (∑ i ∈ s, f i) = ∑ i ∈ s, nnormTwoSq (f i) := by
  rw [nnormTwoSq_eq_re_normHSInner]
  have hinner : normHSInner (∑ i ∈ s, f i) (∑ j ∈ s, f j) =
      ∑ i ∈ s, normHSInner (f i) (f i) := by
    unfold normHSInner
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      exact horth i hi j hj hji.symm
    · intro hi'; exact absurd hi hi'
  rw [hinner, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => (nnormTwoSq_eq_re_normHSInner (f i)).symm

/-- Frobenius norm squared is invariant under unitary conjugation. -/
theorem frobNormSq_conj_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobNormSq ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) = frobNormSq A := by
  unfold frobNormSq
  have hU1 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hprod :
      ((U : Matrix ι ι ℂ) * (Aᴴ * (U : Matrix ι ι ℂ)ᴴ)) *
        ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (Aᴴ * A) * (U : Matrix ι ι ℂ)ᴴ := by
    calc
      ((U : Matrix ι ι ℂ) * (Aᴴ * (U : Matrix ι ι ℂ)ᴴ)) *
          ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
          = (U : Matrix ι ι ℂ) * Aᴴ * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
              A * (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (Aᴴ * A) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]

/-- Frobenius norm squared of a difference of Hermitian matrices expands via trace. -/
theorem frobNormSq_sub_eq_of_isHermitian {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobNormSq (A - B) = frobNormSq A + frobNormSq B - 2 * (A * B).trace.re := by
  unfold frobNormSq
  rw [Matrix.conjTranspose_sub, hA.eq, hB.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  simp only [Complex.sub_re]
  ring

/-! ### Spectral Functional Calculus Helpers -/

/-- Spectral formula for `hM.cfc f`: `U * diagonal (f ∘ λ) * Uᴴ`. -/
theorem cfc_eq_conj_diagonal [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    hM.cfc f = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc]
  rfl

/-- `hM.cfc f` is always Hermitian. -/
theorem isHermitian_cfc [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (hM.cfc f).IsHermitian := by
  rw [cfc_eq_conj_diagonal, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 2; congr 1; funext i; simp

/-- `hM.cfc f` is positive semidefinite whenever `f` is nonnegative on eigenvalues. -/
theorem posSemidef_cfc [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hM.eigenvalues i)) : (hM.cfc f).PosSemidef := by
  rw [cfc_eq_conj_diagonal]
  have hdiag : (Matrix.diagonal fun i => (f (hM.eigenvalues i) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simp [hf i], by simp⟩
  exact hdiag.mul_mul_conjTranspose_same _

/-- Multiplication of spectral functions of the same Hermitian matrix. -/
theorem cfc_mul_cfc [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f g : ℝ → ℝ) :
    hM.cfc f * hM.cfc g = hM.cfc (fun x => f x * g x) := by
  rw [cfc_eq_conj_diagonal, cfc_eq_conj_diagonal, cfc_eq_conj_diagonal]
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  calc
    U * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (g (hM.eigenvalues i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (g (hM.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i => ((f (hM.eigenvalues i) * g (hM.eigenvalues i) : ℝ) : ℂ)) *
          Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i; simp [Complex.ofReal_mul]

/-- `hM.cfc id = M`. -/
theorem cfc_id [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    hM.cfc (fun x => x) = M := by
  rw [cfc_eq_conj_diagonal]
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
    Function.comp_def] using hM.spectral_theorem.symm

/-- `hM.cfc (fun _ => 1) = 1`. -/
theorem cfc_one [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    hM.cfc (fun _ => 1) = 1 := by
  rw [cfc_eq_conj_diagonal]
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hdiag : (Matrix.diagonal fun _ : ι => ((1 : ℝ) : ℂ)) = 1 := by simp
  rw [hdiag, Matrix.mul_one, hU]

/-- `Tr(hM.cfc f) = ∑_i f(λ_i)`. -/
theorem trace_cfc [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (hM.cfc f).trace = ∑ i : ι, (f (hM.eigenvalues i) : ℂ) := by
  rw [cfc_eq_conj_diagonal, Matrix.trace_mul_cycle]
  have hU : (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- Every positive semidefinite complex matrix factors as `Rᴴ * R` with `R` PSD. -/
theorem posSemidef_exists_sqrt_mul {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ∃ R : Matrix ι ι ℂ, R.PosSemidef ∧ Rᴴ * R = M := by
  classical
  refine ⟨hM.isHermitian.cfc Real.sqrt, posSemidef_cfc hM.isHermitian fun _ => Real.sqrt_nonneg _,
    ?_⟩
  rw [(isHermitian_cfc hM.isHermitian Real.sqrt).eq, cfc_mul_cfc]
  have heq : hM.isHermitian.cfc (fun x => Real.sqrt x * Real.sqrt x) =
      hM.isHermitian.cfc (fun x => x) := by
    rw [cfc_eq_conj_diagonal, cfc_eq_conj_diagonal]
    congr 2; congr 1; funext i
    rw [Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
  rw [heq, cfc_id]

/-- The trace of a product of two positive semidefinite matrices has nonnegative real part. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨R, _, hRR⟩ := posSemidef_exists_sqrt_mul hA
  rw [← hRR, Matrix.mul_assoc, Matrix.trace_mul_comm Rᴴ]
  have hRBR : (R * B * Rᴴ).PosSemidef := hB.mul_mul_conjTranspose_same R
  rw [hRBR.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using hRBR.eigenvalues_nonneg i

end Norms

/-! ### Multi-register tensor products -/

section TensorProd

/-- The `n`-fold tensor product of `m × m` complex matrices acting on `Fin n → Fin m`. -/
@[expose] def tensorProd {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, M i (x i) (y i)

@[simp]
theorem tensorProd_apply {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (x y : Fin n → Fin m) :
    tensorProd M x y = ∏ i : Fin n, M i (x i) (y i) :=
  rfl

/-- Tensor product of identities is the identity matrix. -/
theorem tensorProd_one (n m : ℕ) :
    tensorProd (fun _ : Fin n => (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [tensorProd]
  · rw [Matrix.one_apply_ne hxy, tensorProd_apply]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Conjugate transpose distributes over `tensorProd`. -/
theorem tensorProd_conjTranspose {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    (tensorProd M)ᴴ = tensorProd (fun i => (M i)ᴴ) := by
  ext x y
  simp [tensorProd, Matrix.conjTranspose_apply]

/-- Tensor product of Hermitian matrices is Hermitian. -/
theorem tensorProd_isHermitian {n m : ℕ} {M : Fin n → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i, (M i).IsHermitian) : (tensorProd M).IsHermitian := by
  rw [Matrix.IsHermitian, tensorProd_conjTranspose]
  congr 1; funext i; exact (hM i).eq

/-- Matrix multiplication distributes over `tensorProd`. -/
theorem tensorProd_mul {n m : ℕ} (M N : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    tensorProd M * tensorProd N = tensorProd (fun i => M i * N i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorProd_apply]
  symm
  calc
    ∏ i : Fin n, ∑ k : Fin m, M i (x i) k * N i k (y i)
        = ∑ z : Fin n → Fin m, ∏ i : Fin n, (M i (x i) (z i) * N i (z i) (y i)) :=
          Fintype.prod_sum (fun i k => M i (x i) k * N i k (y i))
    _ = ∑ z : Fin n → Fin m, (∏ i : Fin n, M i (x i) (z i)) *
          (∏ i : Fin n, N i (z i) (y i)) := by
          refine Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

/-- Trace distributes over `tensorProd`. -/
theorem tensorProd_trace {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    (tensorProd M).trace = ∏ i : Fin n, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProd_apply]
  symm
  exact Fintype.prod_sum (fun i k => M i k k)

/-- Normalized Hilbert–Schmidt inner product distributes over `tensorProd`. -/
theorem normHSInner_tensorProd {n m : ℕ} (M N : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    normHSInner (tensorProd M) (tensorProd N) = ∏ i : Fin n, normHSInner (M i) (N i) := by
  unfold normHSInner
  rw [tensorProd_conjTranspose, tensorProd_mul, tensorProd_trace, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, inv_pow]

/-- Scaling one factor scales the entire tensor product. -/
theorem tensorProd_update_smul {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (i : Fin n) (c : ℂ) :
    tensorProd (Function.update M i (c • M i)) = c • tensorProd M := by
  ext x y
  simp only [tensorProd_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => M j (x j) (y j)) (Finset.mem_univ i)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem tensorProd_posSemidef {n m : ℕ} {M : Fin n → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i, (M i).PosSemidef) : (tensorProd M).PosSemidef := by
  have hsqrt : ∀ i, ∃ R : Matrix (Fin m) (Fin m) ℂ, Rᴴ * R = M i := fun i =>
    let ⟨R, _, hR⟩ := posSemidef_exists_sqrt_mul (hM i)
    ⟨R, hR⟩
  choose R hR using hsqrt
  have hfact : (tensorProd R)ᴴ * tensorProd R = tensorProd M := by
    rw [tensorProd_conjTranspose, tensorProd_mul]
    congr 1; funext i; exact hR i
  rw [← hfact]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Partial trace of an `n`-register operator over register `i`, scaled by `1 / m` and tensored
back with `1_m` on register `i` (`1_m ⊗ (1/m) Tr_i(P)`). -/
@[expose] noncomputable def condExpectAt {n m : ℕ} (i : Fin n)
    (P : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  Matrix.of fun x y =>
    if x i = y i then
      ((m : ℂ)⁻¹) * ∑ k : Fin m, P (Function.update x i k) (Function.update y i k)
    else 0

/-- `condExpectAt i` acts on a tensor product by replacing register `i` with `((Tr M_i)/m) • 1`. -/
theorem condExpectAt_tensorProd {n m : ℕ} (i : Fin n)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    condExpectAt i (tensorProd M) =
      (((m : ℂ)⁻¹ * (M i).trace) • tensorProd (Function.update M i 1)) := by
  ext x y
  simp only [condExpectAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, tensorProd_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update M i 1 j (x j) (y j))
    (Finset.mem_univ i)]
  simp only [Function.update_self, Matrix.one_apply]
  split_ifs with hxy
  · rw [one_mul]
    have hsum : ∑ k : Fin m, ∏ j : Fin n,
          M j (Function.update x i k j) (Function.update y i k j) =
        (M i).trace * ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := by
      calc
        ∑ k : Fin m, ∏ j : Fin n, M j (Function.update x i k j) (Function.update y i k j)
            = ∑ k : Fin m, M i k k * ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                Function.update_self, Function.update_self]
              congr 1
              refine Finset.prod_congr rfl fun j hj => ?_
              have hji := Finset.ne_of_mem_erase hj
              rw [Function.update_of_ne hji, Function.update_of_ne hji]
        _ = (∑ k : Fin m, M i k k) * ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := by
              rw [Finset.sum_mul]
        _ = (M i).trace * ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := rfl
    rw [hsum, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · simp

/-- `condExpectAt i` is linear over sums. -/
theorem condExpectAt_sum {n m : ℕ} {κ : Type*} (i : Fin n) (s : Finset κ)
    (f : κ → Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    condExpectAt i (∑ a ∈ s, f a) = ∑ a ∈ s, condExpectAt i (f a) := by
  ext x y
  simp only [condExpectAt, Matrix.of_apply, Matrix.sum_apply]
  split_ifs with hxy
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp

/-- `condExpectAt i` commutes with scalar multiplication. -/
theorem condExpectAt_smul {n m : ℕ} (i : Fin n) (c : ℂ)
    (P : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    condExpectAt i (c • P) = c • condExpectAt i P := by
  ext x y
  simp only [condExpectAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hxy
  · rw [← Finset.mul_sum]; ring
  · ring

/-- `condExpectAt i` preserves positive semidefiniteness. -/
theorem condExpectAt_posSemidef {n m : ℕ} (i : Fin n)
    {P : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ} (hP : P.PosSemidef) :
    (condExpectAt i P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (condExpectAt i P).IsHermitian := by
    ext x y
    simp only [condExpectAt, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hxy : x i = y i
    · simp only [hxy, ↓reduceIte, star_mul', star_sum]
      have hm_star : star ((m : ℂ)⁻¹) = (m : ℂ)⁻¹ := by simp
      rw [hm_star]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hPe := congrFun (congrFun hP.isHermitian.eq
        (Function.update x i k)) (Function.update y i k)
      simpa [Matrix.conjTranspose_apply] using hPe
    · have hyx : y i ≠ x i := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte, star_zero]
  refine ⟨hH, fun v => ?_⟩
  have hquad : star v ⬝ᵥ (condExpectAt i P *ᵥ v) =
      ((m : ℂ)⁻¹) * ∑ a : Fin m, ∑ k : Fin m,
        let w : (Fin n → Fin m) → ℂ := fun z => if z i = k then v (Function.update z i a) else 0
        star w ⬝ᵥ (P *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, condExpectAt, Matrix.of_apply, Pi.star_apply]
    have hlhs : ∑ x : Fin n → Fin m, star (v x) *
          ∑ y : Fin n → Fin m,
            (if x i = y i then
              ((m : ℂ)⁻¹) * ∑ k : Fin m, P (Function.update x i k) (Function.update y i k)
            else 0) * v y =
        ((m : ℂ)⁻¹) * ∑ a : Fin m, ∑ k : Fin m,
          ∑ x : Fin n → Fin m, ∑ y : Fin n → Fin m,
            if x i = a ∧ y i = a then
              star (v x) * (P (Function.update x i k) (Function.update y i k) * v y)
            else 0 := by
      calc
        ∑ x : Fin n → Fin m, star (v x) *
            ∑ y : Fin n → Fin m,
              (if x i = y i then
                ((m : ℂ)⁻¹) * ∑ k : Fin m, P (Function.update x i k) (Function.update y i k)
              else 0) * v y
            = ∑ x, ∑ y, ∑ a : Fin m, ∑ k : Fin m,
                ((m : ℂ)⁻¹) *
                  if x i = a ∧ y i = a then
                    star (v x) * (P (Function.update x i k) (Function.update y i k) * v y)
                  else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              symm
              rw [Finset.sum_eq_single (x i)]
              · by_cases hxy : x i = y i
                · simp only [hxy, ↓reduceIte, and_self, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by ring
                · simp only [hxy, ↓reduceIte, zero_mul, mul_zero, true_and]
                  exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hxy]
              · intro a _ ha
                exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm ha]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ a : Fin m, ∑ k : Fin m, ∑ x, ∑ y,
              ((m : ℂ)⁻¹) *
                if x i = a ∧ y i = a then
                  star (v x) * (P (Function.update x i k) (Function.update y i k) * v y)
                else 0 := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext y
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
        _ = ((m : ℂ)⁻¹) * ∑ a : Fin m, ∑ k : Fin m,
              ∑ x : Fin n → Fin m, ∑ y : Fin n → Fin m,
                if x i = a ∧ y i = a then
                  star (v x) * (P (Function.update x i k) (Function.update y i k) * v y)
                else 0 := by
              simp only [Finset.mul_sum]
    rw [hlhs]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    let e : (Fin n → Fin m) ≃ (Fin n → Fin m) :=
      Equiv.piCongrRight fun j => if j = i then Equiv.swap a k else Equiv.refl (Fin m)
    have he_apply : ∀ z : Fin n → Fin m,
        e z = if z i = a then Function.update z i k
              else if z i = k then Function.update z i a else z := fun z => by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [e, Equiv.piCongrRight_apply]
        split_ifs with h1 h2
        · simp [h1]
        · simp [h2]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp only [e, Equiv.piCongrRight_apply]
        split_ifs <;> simp [hji]
    have hsum_w :
        ∑ x : Fin n → Fin m,
          star (if x i = k then v (Function.update x i a) else 0) *
          ∑ y : Fin n → Fin m,
            P x y * (if y i = k then v (Function.update y i a) else 0) =
        ∑ x : Fin n → Fin m, ∑ y : Fin n → Fin m,
          if x i = a ∧ y i = a then
            star (v x) * (P (Function.update x i k) (Function.update y i k) * v y)
          else 0 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [he_apply x, he_apply y]
      by_cases hxa : x i = a <;> by_cases hya : y i = a
      · have hux : Function.update x i a = x := by rw [← hxa, Function.update_eq_self]
        have huy : Function.update y i a = y := by rw [← hya, Function.update_eq_self]
        simp only [hxa, hya, ↓reduceIte, Function.update_self, Function.update_idem, and_self,
          hux, huy]
      · have hye : (if y i = k then Function.update y i a else y) i ≠ k := by
          split_ifs with hyk
          · simp only [Function.update_self]; exact fun h => hya (hyk.trans h.symm)
          · exact hyk
        simp [hxa, hya, hye]
      · have hxe : (if x i = k then Function.update x i a else x) i ≠ k := by
          split_ifs with hxk
          · simp only [Function.update_self]; exact fun h => hxa (hxk.trans h.symm)
          · exact hxk
        simp [hxa, hya, hxe]
      · have hxe : (if x i = k then Function.update x i a else x) i ≠ k := by
          split_ifs with hxk
          · simp only [Function.update_self]; exact fun h => hxa (hxk.trans h.symm)
          · exact hxk
        simp [hxa, hya, hxe]
    exact hsum_w.symm
  rw [hquad]
  have hcast : ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  have hnonneg : 0 ≤ (((m : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
  exact mul_nonneg hnonneg (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun k _ => hP.dotProduct_mulVec_nonneg _)

end TensorProd

/-! ### Standard Orthonormal Basis of `H_m` -/

section StdONB

/-- A **standard orthonormal basis** of `H_m`: an orthonormal basis of
`m × m` Hermitian matrices under the normalized Hilbert–Schmidt inner product
`⟨P, Q⟩ = (1 / m) Tr(Pᴴ Q)` with `B_0 = 1_m`. -/
@[ext]
structure StdONB (m : ℕ) where
  /-- The `m²` basis matrices indexed by `Fin (m * m)`. -/
  basis : Fin (m * m) → Matrix (Fin m) (Fin m) ℂ
  /-- Every basis matrix is Hermitian. -/
  hermitian : ∀ k, (basis k).IsHermitian
  /-- The `0`-th basis element is the identity matrix `1_m`. -/
  basis_zero : ∀ h : 0 < m * m, basis ⟨0, h⟩ = 1
  /-- Orthonormality under the normalized Hilbert–Schmidt inner product. -/
  orthonormal : ∀ j k, normHSInner (basis j) (basis k) = if j = k then 1 else 0

/-- The trace of every non-identity element in a standard orthonormal basis is zero. -/
theorem StdONB.trace_eq_zero {m : ℕ} (B : StdONB m) (hm : 0 < m)
    {k : Fin (m * m)} (hk : k.val ≠ 0) : (B.basis k).trace = 0 := by
  have h0 : 0 < m * m := Nat.mul_pos hm hm
  have hne : (⟨0, h0⟩ : Fin (m * m)) ≠ k := fun h => hk (congrArg Fin.val h).symm
  have horth := B.orthonormal ⟨0, h0⟩ k
  simp only [hne, ↓reduceIte, B.basis_zero h0] at horth
  unfold normHSInner at horth
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Fintype.card_fin] at horth
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hm0)

/-- The trace of the `0`-th basis element is `m`. -/
theorem StdONB.trace_zero {m : ℕ} (B : StdONB m) (h0 : 0 < m * m) :
    (B.basis ⟨0, h0⟩).trace = m := by
  rw [B.basis_zero h0, Matrix.trace_one, Fintype.card_fin]

/-- Matrix unit `E_{a, b}` with `1` at `(a, b)` and `0` elsewhere. -/
private def elemMat {m : ℕ} (a b : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private theorem elemMat_conjTranspose {m : ℕ} (a b : Fin m) :
    (elemMat a b)ᴴ = elemMat b a := by
  ext i j
  simp only [elemMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : i = b ∧ j = a
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(j = a ∧ i = b) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

private theorem trace_elemMat_mul_elemMat {m : ℕ} (a b c d : Fin m) :
    (elemMat a b * elemMat c d).trace = if b = c ∧ d = a then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, elemMat, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases hbc : b = c <;> by_cases hda : d = a
      · subst hbc; subst hda; simp
      · simp [hbc, hda, Ne.symm hda]
      · simp [hbc, hda]
      · simp [hbc, hda]
    · intro k _ hkb; simp [hkb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hia; exact Finset.sum_eq_zero fun k _ => by simp [hia]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem trace_diagonal_mul_elemMat {m : ℕ} (f : Fin m → ℂ) (a b : Fin m)
    (hab : a ≠ b) : (Matrix.diagonal f * elemMat a b).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, elemMat, Matrix.of_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i = k
  · subst hik
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]
  · simp [Matrix.diagonal_apply_ne _ hik]

/-- Diagonal traceless Gell-Mann vector for `0 < r < m`. -/
private noncomputable def gellMannDiagVec (m : ℕ) (r : ℕ) (t : Fin m) : ℂ :=
  let c : ℂ := ((Real.sqrt ((m : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) : ℝ) : ℂ)
  if t.val < r then c else if t.val = r then -(r : ℂ) * c else 0

/-- Explicit generalized Gell-Mann matrix indexed by `p : Fin m × Fin m`. -/
private noncomputable def gellMannMatrix (m : ℕ) (p : Fin m × Fin m) :
    Matrix (Fin m) (Fin m) ℂ :=
  if p.1 = p.2 then
    if p.1.val = 0 then 1 else Matrix.diagonal (gellMannDiagVec m p.1.val)
  else if p.1 < p.2 then
    ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) • (elemMat p.1 p.2 + elemMat p.2 p.1)
  else
    (Complex.I * ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ)) • (elemMat p.2 p.1 - elemMat p.1 p.2)

private theorem gellMannMatrix_isHermitian (m : ℕ) (p : Fin m × Fin m) :
    (gellMannMatrix m p).IsHermitian := by
  unfold gellMannMatrix
  split_ifs with h1 h2 h3
  · exact Matrix.isHermitian_one
  · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext t
    simp only [Pi.star_apply, gellMannDiagVec]
    split_ifs <;> simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      elemMat_conjTranspose, elemMat_conjTranspose, add_comm]
    simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      elemMat_conjTranspose, elemMat_conjTranspose]
    have hstar : star (Complex.I * ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ)) =
        -(Complex.I * ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ)) := by
      simp [Complex.conj_I]
    rw [hstar, neg_smul, ← smul_neg, neg_sub]

private theorem card_fin_lt {m : ℕ} (u : Fin m) :
    (Finset.univ.filter fun t : Fin m => t.val < u.val).card = u.val := by
  have hlt : Finset.univ.filter (fun t : Fin m => t.val < u.val) =
      Finset.image (fun j : Fin u.val => (⟨j.val, lt_trans j.2 u.2⟩ : Fin m)) Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ht => ⟨⟨t.val, ht⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [hlt, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h)),
    Finset.card_univ, Fintype.card_fin]

private theorem sum_gellMannDiagVec {m : ℕ} (u : Fin m) :
    ∑ t : Fin m, gellMannDiagVec m u.val t = 0 := by
  unfold gellMannDiagVec
  set c : ℂ := ((Real.sqrt ((m : ℝ) / ((u.val : ℝ) * ((u.val : ℝ) + 1))) : ℝ) : ℂ)
  have hterm : ∀ t : Fin m,
      (if t.val < u.val then c else if t.val = u.val then -(u.val : ℂ) * c else 0) =
      (if t.val < u.val then c else 0) + (if t.val = u.val then -(u.val : ℂ) * c else 0) := by
    intro t; split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [Finset.sum_const, card_fin_lt u, nsmul_eq_mul]
  have heq : Finset.univ.filter (fun t : Fin m => t.val = u.val) = {u} := by
    ext t; simp [Fin.ext_iff]
  rw [heq, Finset.sum_singleton]
  ring

private theorem sum_gellMannDiagVec_mul_of_lt {m : ℕ} {u v : Fin m} (huv : u.val < v.val) :
    ∑ t : Fin m, gellMannDiagVec m u.val t * gellMannDiagVec m v.val t = 0 := by
  unfold gellMannDiagVec
  set cu : ℂ := ((Real.sqrt ((m : ℝ) / ((u.val : ℝ) * ((u.val : ℝ) + 1))) : ℝ) : ℂ)
  set cv : ℂ := ((Real.sqrt ((m : ℝ) / ((v.val : ℝ) * ((v.val : ℝ) + 1))) : ℝ) : ℂ)
  have hterm : ∀ t : Fin m,
      (if t.val < u.val then cu else if t.val = u.val then -(u.val : ℂ) * cu else 0) *
      (if t.val < v.val then cv else if t.val = v.val then -(v.val : ℂ) * cv else 0) =
      (if t.val < u.val then cu * cv else 0) +
      (if t.val = u.val then -(u.val : ℂ) * (cu * cv) else 0) := by
    intro t; split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [Finset.sum_const, card_fin_lt u, nsmul_eq_mul]
  have heq : Finset.univ.filter (fun t : Fin m => t.val = u.val) = {u} := by
    ext t; simp [Fin.ext_iff]
  rw [heq, Finset.sum_singleton]
  ring

private theorem sum_gellMannDiagVec_mul_self {m : ℕ} (hm : 0 < m) {u : Fin m}
    (hu : u.val ≠ 0) :
    ∑ t : Fin m, gellMannDiagVec m u.val t * gellMannDiagVec m u.val t = m := by
  unfold gellMannDiagVec
  set r : ℕ := u.val
  set c : ℂ := ((Real.sqrt ((m : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) : ℝ) : ℂ)
  have hterm : ∀ t : Fin m,
      (if t.val < r then c else if t.val = r then -(r : ℂ) * c else 0) *
      (if t.val < r then c else if t.val = r then -(r : ℂ) * c else 0) =
      (if t.val < r then c * c else 0) +
      (if t.val = r then ((r : ℂ) * (r : ℂ)) * (c * c) else 0) := by
    intro t; split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [Finset.sum_const, card_fin_lt u, nsmul_eq_mul]
  have heq : Finset.univ.filter (fun t : Fin m => t.val = r) = {u} := by
    ext t; simp [Fin.ext_iff, r]
  rw [heq, Finset.sum_singleton]
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcc : c * c = (m : ℂ) / ((r : ℂ) * ((r : ℂ) + 1)) := by
    change ((Real.sqrt ((m : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) : ℝ) : ℂ) *
      ((Real.sqrt ((m : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hfact : (r : ℂ) * (c * c) + (r : ℂ) * (r : ℂ) * (c * c) =
      ((r : ℂ) * ((r : ℂ) + 1)) * (c * c) := by ring
  rw [hfact, hcc]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu
  have hr1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  field_simp [hr0, hr1]

private theorem gellMannMatrix_orthonormal (m : ℕ) (hm : 0 < m) (p q : Fin m × Fin m) :
    normHSInner (gellMannMatrix m p) (gellMannMatrix m q) = if p = q then 1 else 0 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsq2 : ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) =
      (m : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  unfold normHSInner
  rw [(gellMannMatrix_isHermitian m p).eq, Fintype.card_fin]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rcases eq_or_ne p1 p2 with rfl | hp <;> rcases eq_or_ne q1 q2 with rfl | hq
  · -- Both diagonal
    by_cases hp0 : p1.val = 0 <;> by_cases hq0 : q1.val = 0
    · have hpq : p1 = q1 := Fin.ext (by omega)
      subst hpq
      simp only [gellMannMatrix, hp0, ↓reduceIte, Matrix.one_mul, Matrix.trace_one,
        Fintype.card_fin, inv_mul_cancel₀ hmC]
    · have hpq : (p1, p1) ≠ (q1, q1) := fun h => hq0 (congrArg (fun z => z.1.val) h ▸ hp0)
      simp only [gellMannMatrix, hp0, hq0, hpq, ↓reduceIte, Matrix.one_mul, Matrix.trace_diagonal,
        sum_gellMannDiagVec, mul_zero]
    · have hpq : (p1, p1) ≠ (q1, q1) := fun h => hp0 (congrArg (fun z => z.1.val) h ▸ hq0)
      simp only [gellMannMatrix, hp0, hq0, hpq, ↓reduceIte, Matrix.mul_one, Matrix.trace_diagonal,
        sum_gellMannDiagVec, mul_zero]
    · simp only [gellMannMatrix, hp0, hq0, ↓reduceIte, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      rcases lt_trichotomy p1.val q1.val with hlt | heq | hgt
      · have hpq : (p1, p1) ≠ (q1, q1) := fun h => ne_of_lt hlt (congrArg (fun z => z.1.val) h)
        simp only [hpq, ↓reduceIte, sum_gellMannDiagVec_mul_of_lt hlt, mul_zero]
      · have hpq : p1 = q1 := Fin.ext heq
        subst hpq
        simp only [↓reduceIte, sum_gellMannDiagVec_mul_self hm hp0, inv_mul_cancel₀ hmC]
      · have hpq : (p1, p1) ≠ (q1, q1) := fun h => ne_of_gt hgt (congrArg (fun z => z.1.val) h)
        have hcomm : ∑ t : Fin m, gellMannDiagVec m p1.val t * gellMannDiagVec m q1.val t =
            ∑ t : Fin m, gellMannDiagVec m q1.val t * gellMannDiagVec m p1.val t :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hcomm]
        simp only [hpq, ↓reduceIte, sum_gellMannDiagVec_mul_of_lt hgt, mul_zero]
  · -- p diagonal, q off-diagonal
    have hpq : (p1, p1) ≠ (q1, q2) :=
      fun h => hq ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
    have htr : ∀ (f : Fin m → ℂ), (Matrix.diagonal f * gellMannMatrix m (q1, q2)).trace = 0 := by
      intro f
      unfold gellMannMatrix
      simp only [hq, ↓reduceIte]
      split_ifs
      · rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
          trace_diagonal_mul_elemMat f q1 q2 hq,
          trace_diagonal_mul_elemMat f q2 q1 (Ne.symm hq)]
        simp
      · rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
          trace_diagonal_mul_elemMat f q2 q1 (Ne.symm hq),
          trace_diagonal_mul_elemMat f q1 q2 hq]
        simp
    have hp_mat : gellMannMatrix m (p1, p1) =
        Matrix.diagonal (if p1.val = 0 then (fun _ => (1 : ℂ)) else gellMannDiagVec m p1.val) := by
      unfold gellMannMatrix
      simp only [↓reduceIte]
      split_ifs
      · exact Matrix.diagonal_one.symm
      · rfl
    rw [hp_mat, htr, mul_zero]
    simp [hpq]
  · -- p off-diagonal, q diagonal
    have hpq : (p1, p2) ≠ (q1, q1) :=
      fun h => hp ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    have htr : ∀ (f : Fin m → ℂ), (Matrix.diagonal f * gellMannMatrix m (p1, p2)).trace = 0 := by
      intro f
      unfold gellMannMatrix
      simp only [hp, ↓reduceIte]
      split_ifs
      · rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
          trace_diagonal_mul_elemMat f p1 p2 hp,
          trace_diagonal_mul_elemMat f p2 p1 (Ne.symm hp)]
        simp
      · rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
          trace_diagonal_mul_elemMat f p2 p1 (Ne.symm hp),
          trace_diagonal_mul_elemMat f p1 p2 hp]
        simp
    have hq_mat : gellMannMatrix m (q1, q1) =
        Matrix.diagonal (if q1.val = 0 then (fun _ => (1 : ℂ)) else gellMannDiagVec m q1.val) := by
      unfold gellMannMatrix
      simp only [↓reduceIte]
      split_ifs
      · exact Matrix.diagonal_one.symm
      · rfl
    rw [Matrix.trace_mul_comm, hq_mat, htr, mul_zero]
    simp [hpq]
  · -- Both off-diagonal
    by_cases hpl : p1 < p2 <;> by_cases hql : q1 < q2
    · -- Both symmetric
      simp only [gellMannMatrix, hp, hq, hpl, hql, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
        trace_elemMat_mul_elemMat]
      by_cases hpq : (p1, p2) = (q1, q2)
      · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        simp only [↓reduceIte, and_self, hp, Ne.symm hp, zero_add, add_zero]
        have h2 : ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) *
            (((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) * 1 + ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) * 1) =
            2 * (((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ)) := by
          ring
        rw [h2, hsq2]
        field_simp [hmC]
      · have h1 : ¬(p2 = q1 ∧ q2 = p1) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt hpl) (h1 ▸ h2 ▸ hql)
        have h2 : ¬(p2 = q2 ∧ q1 = p1) := fun ⟨h1, h2⟩ => hpq (Prod.ext h2.symm h1)
        have h3 : ¬(p1 = q1 ∧ q2 = p2) := fun ⟨h1, h2⟩ => hpq (Prod.ext h1 h2.symm)
        have h4 : ¬(p1 = q2 ∧ q1 = p2) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt hpl) (h1 ▸ h2 ▸ hql)
        simp [hpq, h1, h2, h3, h4]
    · -- p symmetric, q antisymmetric
      have hpq : (p1, p2) ≠ (q1, q2) := fun h => by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hql hpl
      simp only [gellMannMatrix, hp, hq, hpl, hql, hpq, ↓reduceIte, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.mul_sub,
        Matrix.trace_add, Matrix.trace_sub, trace_elemMat_mul_elemMat]
      have h1 : (p2 = q2 ∧ q1 = p1) ↔ (p1 = q1 ∧ q2 = p2) :=
        ⟨fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩⟩
      have h2 : (p2 = q1 ∧ q2 = p1) ↔ (p1 = q2 ∧ q1 = p2) :=
        ⟨fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩⟩
      simp only [h1, h2]
      ring
    · -- p antisymmetric, q symmetric
      have hpq : (p1, p2) ≠ (q1, q2) := fun h => by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hpl hql
      simp only [gellMannMatrix, hp, hq, hpl, hql, hpq, ↓reduceIte, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul, Matrix.mul_add,
        Matrix.trace_sub, Matrix.trace_add, trace_elemMat_mul_elemMat]
      have h1 : (p1 = q1 ∧ q2 = p2) ↔ (p2 = q2 ∧ q1 = p1) :=
        ⟨fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩⟩
      have h2 : (p1 = q2 ∧ q1 = p2) ↔ (p2 = q1 ∧ q2 = p1) :=
        ⟨fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a.symm⟩⟩
      simp only [h1, h2]
      ring
    · -- Both antisymmetric
      have hpgt : p2 < p1 := lt_of_le_of_ne (not_lt.mp hpl) (Ne.symm hp)
      have hqgt : q2 < q1 := lt_of_le_of_ne (not_lt.mp hql) (Ne.symm hq)
      simp only [gellMannMatrix, hp, hq, hpl, hql, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
        trace_elemMat_mul_elemMat]
      by_cases hpq : (p1, p2) = (q1, q2)
      · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        simp only [↓reduceIte, and_self, hp, Ne.symm hp, zero_sub, sub_zero]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        set r2 : ℂ := ((Real.sqrt ((m : ℝ) / 2) : ℝ) : ℂ)
        have hval : Complex.I * r2 * (Complex.I * r2 * -1 - Complex.I * r2 * 1) =
            2 * (r2 * r2) := by
          calc
            Complex.I * r2 * (Complex.I * r2 * -1 - Complex.I * r2 * 1)
                = -2 * (Complex.I * Complex.I) * (r2 * r2) := by ring
            _ = 2 * (r2 * r2) := by rw [hI]; ring
        rw [hval, hsq2]
        field_simp [hmC]
      · have h1 : ¬(p1 = q2 ∧ q1 = p2) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt hpgt) (h1 ▸ h2 ▸ hqgt)
        have h2 : ¬(p1 = q1 ∧ q2 = p2) := fun ⟨h1, h2⟩ => hpq (Prod.ext h1 h2.symm)
        have h3 : ¬(p2 = q2 ∧ q1 = p1) := fun ⟨h1, h2⟩ => hpq (Prod.ext h2.symm h1)
        have h4 : ¬(p2 = q1 ∧ q2 = p1) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt hpgt) (h1 ▸ h2 ▸ hqgt)
        simp [hpq, h1, h2, h3, h4]

/-- Existence of a standard orthonormal Hermitian matrix basis:
For every integer `m ≥ 1` (in particular `m ≥ 2`), there exists a standard orthonormal basis of
`H_m` under the normalized Hilbert–Schmidt inner product. -/
theorem exists_stdONB {m : ℕ} (hm : 1 ≤ m) : Nonempty (StdONB m) := by
  have hm_pos : 0 < m := hm
  let e : Fin (m * m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  refine ⟨⟨fun k => gellMannMatrix m (e k),
    fun k => gellMannMatrix_isHermitian m (e k), ?_, ?_⟩⟩
  · intro h0
    have he0 : e ⟨0, h0⟩ = (⟨0, hm_pos⟩, ⟨0, hm_pos⟩) := by
      apply finProdFinEquiv.injective
      simp [e, finProdFinEquiv]
    rw [he0]
    simp [gellMannMatrix]
  · intro j k
    rw [gellMannMatrix_orthonormal m hm_pos (e j) (e k)]
    simp [e.apply_eq_iff_eq]

end StdONB

end CslibFrontier.Quantum
