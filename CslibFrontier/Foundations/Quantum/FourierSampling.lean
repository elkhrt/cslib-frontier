module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.POVM

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Sampling and Bell-Pair Bipartite Fourier Sampling

This module formalizes Boolean Fourier sampling distributions and their exact finite-dimensional
quantum realizations using `Cslib.Quantum.POVM` and `Cslib.BitString.fourierCoeff`:

- `bitStringEquivFinset`: canonical equivalence between `BitString n` and `Finset (Fin n)`.
- `fourierSamplingDist`: the squared-Fourier-coefficient probability distribution on `BitString n`
  associated with a Boolean function `h : BitString n → Bool`.
- `phaseState`, `phaseUnitary`, and `hadamardUnitary`: `n`-qubit Boolean phase states, diagonal
  phase oracles, and `n`-qubit Walsh–Hadamard unitaries.
- `fourierSamplingPOVM` and `fourierSamplingPOVM_measure_phaseState`: exact one-way `n`-qubit
  realization of distributed Fourier sampling.
- `bipartiteFourierSamplingPOVM`, `bipartiteFourierSamplingPOVM_prob_maxEntangled`, and
  `bipartiteFourierSamplingPOVM_xor_dist`: exact zero-communication bipartite realization on `n`
  maximally entangled Bell pairs whose outcome XOR follows the distributed Fourier sampling law.
-/

public section

open scoped BigOperators ENNReal Kronecker
open Matrix Cslib Cslib.BitString Cslib.Quantum

namespace CslibFrontier.Quantum

/-! ### Bit-string to subset equivalence and Fourier sampling distributions -/

/-- Canonical equivalence between `n`-bit strings `BitString n` and subsets `Finset (Fin n)`. -/
@[expose] def bitStringEquivFinset (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun i => s i = true
  invFun S := fun i => decide (i ∈ S)
  left_inv s := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

/-- Membership characterization of `bitStringEquivFinset`. -/
@[simp]
theorem mem_bitStringEquivFinset {n : ℕ} (s : BitString n) (i : Fin n) :
    i ∈ bitStringEquivFinset n s ↔ s i = true := by
  simp [bitStringEquivFinset]

/-- The all-false bit string corresponds to the empty subset. -/
@[simp]
theorem bitStringEquivFinset_zero (n : ℕ) :
    bitStringEquivFinset n (fun _ => false) = ∅ := by
  ext i
  simp [bitStringEquivFinset]

/-- The Fourier sampling probability distribution `s ↦ (f̂(s))²` on `BitString n` for a Boolean
function `h : BitString n → Bool` encoded in `{±1}` via `signVal`. -/
noncomputable def fourierSamplingDist (n : ℕ) (h : BitString n → Bool) : PMF (BitString n) :=
  PMF.ofFintype
    (fun s => ENNReal.ofReal (fourierCoeff (fun x => signVal (h x)) (bitStringEquivFinset n s) ^ 2))
    <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        Equiv.sum_comp (bitStringEquivFinset n)
          (fun S => fourierCoeff (fun x => signVal (h x)) S ^ 2),
        sum_fourierCoeff_sq_signVal, ENNReal.ofReal_one]

/-- Pointwise `ℝ≥0∞` probability mass of `fourierSamplingDist n h`. -/
theorem fourierSamplingDist_apply (n : ℕ) (h : BitString n → Bool) (s : BitString n) :
    fourierSamplingDist n h s =
      ENNReal.ofReal (fourierCoeff (fun x => signVal (h x)) (bitStringEquivFinset n s) ^ 2) := by
  rw [fourierSamplingDist, PMF.ofFintype_apply]

/-- Pointwise real probability mass of `fourierSamplingDist n h`. -/
theorem toReal_fourierSamplingDist_apply (n : ℕ) (h : BitString n → Bool) (s : BitString n) :
    (fourierSamplingDist n h s).toReal =
      fourierCoeff (fun x => signVal (h x)) (bitStringEquivFinset n s) ^ 2 := by
  simp [fourierSamplingDist, ENNReal.toReal_ofReal (sq_nonneg _)]

/-! ### Phase states, phase unitaries, and `n`-qubit Walsh–Hadamard unitaries -/

/-- The `n`-qubit pure phase state `|ψ_f⟩ = 2^{-n/2} ∑_{x ∈ {0,1}^n} (-1)^{f(x)} |x⟩`. -/
noncomputable def phaseState {n : ℕ} (f : BitString n → Bool) :
    EuclideanSpace ℂ (BitString n) :=
  WithLp.toLp 2 fun x => ((Real.sqrt (2 ^ n : ℝ))⁻¹ * signVal (f x) : ℝ)

/-- `phaseState f` is a unit vector in `ℂ^{2^n}`. -/
theorem norm_phaseState {n : ℕ} (f : BitString n → Bool) : ‖phaseState f‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm (x : BitString n) :
      ‖(phaseState f).ofLp x‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ := by
    simp only [phaseState, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_signVal, mul_one, inv_pow, sq_abs,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- The diagonal phase oracle unitary `U_g |x⟩ = (-1)^{g(x)} |x⟩` on `ℂ^{2^n}`. -/
noncomputable def phaseUnitary {n : ℕ} (g : BitString n → Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => (signVal (g x) : ℂ)

/-- `phaseUnitary g` is unitary. -/
theorem phaseUnitary_mem_unitaryGroup {n : ℕ} (g : BitString n → Bool) :
    phaseUnitary g ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, signVal_mul_self,
      Complex.ofReal_one]
  · rfl

/-- The `n`-qubit Walsh–Hadamard unitary `H^{⊗ n}` with `(s, x)` entry `2^{-n/2} (-1)^{s · x}`. -/
noncomputable def hadamardUnitary (n : ℕ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun s x => ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x : ℝ)

/-- `hadamardUnitary n` is unitary. -/
theorem hadamardUnitary_mem_unitaryGroup (n : ℕ) :
    hadamardUnitary n ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [hadamardUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  have hreal_r :
      ∑ s : BitString n,
        ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x) *
        ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) y) =
      (2 ^ n : ℝ)⁻¹ * ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y := by
    rw [← Equiv.sum_comp (bitStringEquivFinset n) (fun S => chi ℝ S x * chi ℝ S y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsq : (Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ = (2 ^ n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc
      (Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x *
          ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) y)
          = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹) *
              (chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n s) y) := by
            ring
      _ = (2 ^ n : ℝ)⁻¹ *
            (chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n s) y) := by
            rw [hsq]
  have hreal :
      ∑ s : BitString n,
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) y : ℝ) : ℂ) =
      (((2 ^ n : ℝ)⁻¹ * ∑ S : Finset (Fin n), chi ℝ S x * chi ℝ S y : ℝ) : ℂ) := by
    rw [← hreal_r, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Complex.ofReal_mul]
  rw [hreal, sum_chi_mul_chi, Fintype.card_fin]
  split_ifs with hxy
  · have h1 : ((2 ^ n : ℝ)⁻¹ : ℝ) * (2 ^ n : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
    exact_mod_cast h1
  · simp

/-! ### Exact one-way and Bell-pair quantum Fourier sampling POVMs -/

/-- The POVM obtained by applying `phaseUnitary g`, then `hadamardUnitary n`, then measuring in
the computational basis. -/
noncomputable def fourierSamplingPOVM {n : ℕ} (g : BitString n → Bool) :
    POVM (BitString n) (BitString n) :=
  POVM.basis.comap (hadamardUnitary n * phaseUnitary g)
    (Submonoid.mul_mem _ (hadamardUnitary_mem_unitaryGroup n) (phaseUnitary_mem_unitaryGroup g))

/-- Measuring `phaseState f` with `fourierSamplingPOVM g` yields the exact Fourier sampling
distribution of the pointwise XOR `x ↦ xor (f x) (g x)`. -/
theorem fourierSamplingPOVM_measure_phaseState {n : ℕ} (f g : BitString n → Bool) :
    (fourierSamplingPOVM g).measure (phaseState f) (norm_phaseState f) =
      fourierSamplingDist n fun x => xor (f x) (g x) := by
  ext s
  rw [POVM.measure_apply, fourierSamplingPOVM, POVM.prob_comap, POVM.prob_basis,
    fourierSamplingDist_apply]
  congr 1
  have hamp :
      ((hadamardUnitary n * phaseUnitary g) *ᵥ (phaseState f).ofLp) s =
        (fourierCoeff (fun x => signVal (xor (f x) (g x))) (bitStringEquivFinset n s) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, fourierCoeff_eq_sum, Fintype.card_fin]
    have hmul (x : BitString n) :
        (phaseUnitary g *ᵥ (phaseState f).ofLp) x =
          ((Real.sqrt (2 ^ n : ℝ))⁻¹ * (signVal (f x) * signVal (g x)) : ℝ) := by
      simp only [phaseUnitary, Matrix.mulVec_diagonal, phaseState, WithLp.ofLp_toLp]
      push_cast
      ring
    simp_rw [hmul, hadamardUnitary, Matrix.of_apply]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) =
        ((2 ^ n : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
    rw [signVal_xor]
    push_cast
    calc
      ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * (chi ℝ (bitStringEquivFinset n s) x : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((signVal (f x) : ℂ) * (signVal (g x) : ℂ)))
          = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) *
              ((signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
                (chi ℝ (bitStringEquivFinset n s) x : ℂ)) := by ring
      _ = ((2 ^ n : ℝ)⁻¹ : ℂ) *
            ((signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
              (chi ℝ (bitStringEquivFinset n s) x : ℂ)) := by rw [hsq]
      _ = (signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
            (chi ℝ (bitStringEquivFinset n s) x : ℂ) / (2 : ℂ) ^ n := by
            rw [div_eq_inv_mul]
            push_cast
            rfl
  rw [WithLp.ofLp_toLp, hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The local product POVM `fourierSamplingPOVM f ⊗ fourierSamplingPOVM g` acting on a bipartite
`n`-qubit system. -/
noncomputable def bipartiteFourierSamplingPOVM {n : ℕ} (f g : BitString n → Bool) :
    POVM (BitString n × BitString n) (BitString n × BitString n) :=
  (fourierSamplingPOVM f).kronecker (fourierSamplingPOVM g)

/-- Measuring the `n`-qubit maximally entangled state with `bipartiteFourierSamplingPOVM f g`
yields outcome pair `(s, t)` with probability `2^{-n}` times the Fourier sampling weight of
`s ⊕ t`. -/
theorem bipartiteFourierSamplingPOVM_prob_maxEntangled {n : ℕ} (f g : BitString n → Bool)
    (s t : BitString n) :
    (bipartiteFourierSamplingPOVM f g).prob (maxEntangled (BitString n)) (s, t) =
      (fourierSamplingDist n (fun x => xor (f x) (g x)) (fun i => xor (s i) (t i))).toReal /
        (2 ^ n : ℝ) := by
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by simp
  set A : Matrix (BitString n) (BitString n) ℂ := hadamardUnitary n * phaseUnitary f
  set B : Matrix (BitString n) (BitString n) ℂ := hadamardUnitary n * phaseUnitary g
  have hprob :
      ((bipartiteFourierSamplingPOVM f g).prob (maxEntangled (BitString n)) (s, t) : ℂ) =
        (∑ x : BitString n, A s x * B t x) *
          star (∑ x : BitString n, A s x * B t x) / (Fintype.card (BitString n) : ℂ) := by
    have heff :
        (bipartiteFourierSamplingPOVM f g).effect (s, t) =
          (Aᴴ * Matrix.single s s 1 * A) ⊗ₖ (Bᴴ * Matrix.single t t 1 * B) := by
      simp [bipartiteFourierSamplingPOVM, fourierSamplingPOVM, POVM.kronecker, POVM.comap, A, B]
    rw [POVM.ofReal_prob, heff, star_maxEntangled_dotProduct_kronecker_mulVec]
    congr 1
    have hEntry (U : Matrix (BitString n) (BitString n) ℂ) (u i j : BitString n) :
        (Uᴴ * Matrix.single u u (1 : ℂ) * U) i j = star (U u i) * U u j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · simp [Matrix.conjTranspose_apply]
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      · intro x _ hx
        have h0 : (Uᴴ * Matrix.single u u (1 : ℂ)) i x = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hx]
        rw [h0, zero_mul]
      · simp
    simp_rw [hEntry]
    rw [star_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  have hsum :
      ∑ x : BitString n, A s x * B t x =
        (fourierCoeff (fun x => signVal (xor (f x) (g x)))
          (bitStringEquivFinset n (fun i => xor (s i) (t i))) : ℂ) := by
    have hA (x : BitString n) :
        A s x = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n s) x *
          signVal (f x) : ℝ) := by
      simp only [A, hadamardUnitary, phaseUnitary, Matrix.mul_diagonal, Matrix.of_apply]
      push_cast
      ring
    have hB (x : BitString n) :
        B t x = ((Real.sqrt (2 ^ n : ℝ))⁻¹ * chi ℝ (bitStringEquivFinset n t) x *
          signVal (g x) : ℝ) := by
      simp only [B, hadamardUnitary, phaseUnitary, Matrix.mul_diagonal, Matrix.of_apply]
      push_cast
      ring
    have hsymm :
        symmDiff (bitStringEquivFinset n s) (bitStringEquivFinset n t) =
          bitStringEquivFinset n (fun i => xor (s i) (t i)) := by
      ext i
      simp only [Finset.mem_symmDiff, mem_bitStringEquivFinset]
      cases s i <;> cases t i <;> decide
    simp_rw [hA, hB]
    rw [fourierCoeff_eq_sum, Fintype.card_fin]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) =
        ((2 ^ n : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
    have hchi : chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n t) x =
        chi ℝ (bitStringEquivFinset n (fun i => xor (s i) (t i))) x := by
      rw [chi_mul_chi, hsymm]
    rw [signVal_xor]
    push_cast
    calc
      ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * (chi ℝ (bitStringEquivFinset n s) x : ℂ) *
          (signVal (f x) : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * (chi ℝ (bitStringEquivFinset n t) x : ℂ) *
            (signVal (g x) : ℂ))
          = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ)) *
              (((chi ℝ (bitStringEquivFinset n s) x * chi ℝ (bitStringEquivFinset n t) x : ℝ) : ℂ) *
                ((signVal (f x) : ℂ) * (signVal (g x) : ℂ))) := by
              push_cast; ring
      _ = ((2 ^ n : ℝ)⁻¹ : ℂ) *
            ((chi ℝ (bitStringEquivFinset n (fun i => xor (s i) (t i))) x : ℂ) *
              ((signVal (f x) : ℂ) * (signVal (g x) : ℂ))) := by rw [hsq, hchi]
      _ = (signVal (f x) : ℂ) * (signVal (g x) : ℂ) *
            (chi ℝ (bitStringEquivFinset n (fun i => xor (s i) (t i))) x : ℂ) / (2 : ℂ) ^ n := by
            rw [div_eq_inv_mul]
            push_cast
            ring
  rw [hsum] at hprob
  apply Complex.ofReal_injective
  rw [hprob, toReal_fourierSamplingDist_apply]
  simp only [Complex.star_def, Complex.conj_ofReal, sq]
  rw [← hcard]
  push_cast
  rfl

/-- The bitwise XOR of Alice's and Bob's local measurement outcomes on `n` shared Bell pairs under
`bipartiteFourierSamplingPOVM f g` follows the exact Fourier sampling distribution of `f ⊕ g`. -/
theorem bipartiteFourierSamplingPOVM_xor_dist {n : ℕ} (f g : BitString n → Bool) :
    ((bipartiteFourierSamplingPOVM f g).measure (maxEntangled (BitString n))
        norm_maxEntangled).map (fun st => fun i => xor (st.1 i) (st.2 i)) =
      fourierSamplingDist n fun x => xor (f x) (g x) := by
  refine PMF.ext fun u : BitString n => ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hsum_eq :
      ∑ s : BitString n, ∑ t : BitString n,
        (if u = fun i => xor (s i) (t i) then
          (bipartiteFourierSamplingPOVM f g).measure (maxEntangled (BitString n))
            norm_maxEntangled (s, t)
         else 0) =
      ∑ s : BitString n,
        (bipartiteFourierSamplingPOVM f g).measure (maxEntangled (BitString n))
          norm_maxEntangled (s, fun i => xor (s i) (u i)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (fun i => xor (s i) (u i))]
    · simp
    · intro t _ ht
      have hne : u ≠ fun i => xor (s i) (t i) := by
        intro heq
        apply ht
        funext i
        have hi := congrFun heq i
        cases s i <;> cases t i <;> cases u i <;> simp_all
      simp [hne]
    · simp
  convert hsum_eq using 1
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : u = fun i => xor (s i) (t i) <;> simp [h]
  have hterm (s : BitString n) :
      (bipartiteFourierSamplingPOVM f g).measure (maxEntangled (BitString n))
        norm_maxEntangled (s, fun i => xor (s i) (u i)) =
      ENNReal.ofReal ((fourierSamplingDist n (fun x => xor (f x) (g x)) u).toReal /
        (2 ^ n : ℝ)) := by
    rw [POVM.measure_apply, bipartiteFourierSamplingPOVM_prob_maxEntangled]
    have hx : (fun i => xor (s i) (xor (s i) (u i))) = u := by
      funext i; cases s i <;> cases u i <;> decide
    rw [hx]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

end CslibFrontier.Quantum
