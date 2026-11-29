/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tsirelson Equivalence for General Nonlocal 2XOR Games

Characterization of the entangled quantum value of arbitrary finite bipartite nonlocal 2XOR games
as the exact value of their vector semidefinite programming relaxation:

* **Nonlocal 2XOR games (`Nonlocal2XORGame`)**: bipartite weighted two-prover binary-answer games
  with classical value (`classicalValue`), unit-vector SDP relaxation (`sdpValue`), and
  finite-dimensional entangled quantum value (`quantumValue`, built over
  `Cslib.PCP.QuantumStrategy`).
* **Complex Clifford algebra generators (`pauliY`, `cliffordOp`)**: inductive construction of `2k`
  Hermitian anticommuting involutions of dimension `2^k × 2^k` from `Cslib.Quantum.pauliX` and
  `Cslib.Quantum.pauliZ`, satisfying `trace (cliffordOp k i * cliffordOp k j) = 2^k δ_{ij}`.
* **Gram-matrix characterization of quantum correlations**: every finite-dimensional POVM quantum
  strategy induces a unit-diagonal positive semidefinite correlation matrix
  (`exists_unitVec_of_quantumStrategy`), and conversely every bipartite family of real unit vectors
  in `ℝ^m` is realized exactly by a maximally entangled strategy of local dimension `2^m`
  (`exists_quantumStrategy_of_unitVec`).
* **General Tsirelson equivalence (`Nonlocal2XORGame.quantumValue_eq_sdpValue`)**: for every
  finite nonempty nonlocal 2XOR game `G`, `G.quantumValue = G.sdpValue`.
-/

public section

namespace CslibFrontier.Computability.PCP.TwoProverGame

open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Kronecker ComplexOrder
open Matrix Cslib.Quantum Cslib.PCP

/-! ### Nonlocal 2XOR games -/

/-- A bipartite 2-player 1-round nonlocal 2XOR game with question sets `U`, `V` and weighted
question-pair edges `E`. -/
@[ext]
structure Nonlocal2XORGame (U V E : Type*) where
  /-- Question pair `(u, v)` sent to Alice and Bob on edge `e`. -/
  endpoints : E → U × V
  /-- Real weight `wt(e)` assigned to edge `e`. -/
  wt : E → ℝ

/-- Expected bias of a deterministic `±1` strategy `(a, b)` in a nonlocal 2XOR game. -/
noncomputable def Nonlocal2XORGame.classicalStrategyVal {U V E : Type*} [Fintype E]
    (G : Nonlocal2XORGame U V E) (a : U → ℤˣ) (b : V → ℤˣ) : ℝ :=
  (∑ e : E, G.wt e * ((a (G.endpoints e).1 : ℤ) : ℝ) * ((b (G.endpoints e).2 : ℤ) : ℝ)) /
    (Fintype.card E : ℝ)

/-- Optimal classical bias of a nonlocal 2XOR game over deterministic `±1` strategies. -/
noncomputable def Nonlocal2XORGame.classicalValue {U V E : Type*} [Fintype E]
    (G : Nonlocal2XORGame U V E) : ℝ :=
  sSup {r : ℝ | ∃ (a : U → ℤˣ) (b : V → ℤˣ), r = G.classicalStrategyVal a b}

/-- Value of a real unit-vector assignment `(x, y)` in a nonlocal 2XOR game. -/
noncomputable def Nonlocal2XORGame.vectorStrategyVal {U V E H : Type*} [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Nonlocal2XORGame U V E) (x : U → H) (y : V → H) : ℝ :=
  (∑ e : E, G.wt e * ⟪x (G.endpoints e).1, y (G.endpoints e).2⟫) /
    (Fintype.card E : ℝ)

/-- Semidefinite programming relaxation value of a nonlocal 2XOR game, maximizing over unit vectors
in `EuclideanSpace ℝ (U ⊕ V)`. -/
noncomputable def Nonlocal2XORGame.sdpValue {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    (G : Nonlocal2XORGame U V E) : ℝ :=
  sSup {r : ℝ | ∃ (x : U → EuclideanSpace ℝ (U ⊕ V)) (y : V → EuclideanSpace ℝ (U ⊕ V)),
    (∀ u, ‖x u‖ = 1) ∧ (∀ v, ‖y v‖ = 1) ∧ r = G.vectorStrategyVal x y}

/-- Expected bias of a finite-dimensional entangled quantum strategy `S` in a nonlocal 2XOR game
`G`, using `Cslib.PCP.QuantumStrategy.correlation`. -/
noncomputable def Nonlocal2XORGame.quantumStrategyVal {U V E ι κ : Type*}
    [Fintype E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Nonlocal2XORGame U V E) (S : QuantumStrategy U V Bool Bool ι κ) : ℝ :=
  (∑ e : E, G.wt e * S.correlation (G.endpoints e).1 (G.endpoints e).2) /
    (Fintype.card E : ℝ)

/-- Optimal entangled quantum value of a nonlocal 2XOR game over all finite-dimensional quantum
strategies. -/
noncomputable def Nonlocal2XORGame.quantumValue {U V E : Type*} [Fintype E]
    (G : Nonlocal2XORGame U V E) : ℝ :=
  sSup {r : ℝ | ∃ (dA dB : ℕ) (S : QuantumStrategy U V Bool Bool (Fin dA) (Fin dB)),
    r = G.quantumStrategyVal S}

private theorem correlation_reindex {U V ι κ ι' κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (S : QuantumStrategy U V Bool Bool ι κ) (e : ι ≃ ι') (f : κ ≃ κ') (u : U) (v : V) :
    (S.reindex e f).correlation u v = S.correlation u v := by
  simp only [QuantumStrategy.correlation_eq]
  have hprob : ∀ a b, (S.reindex e f).prob u v a b = S.prob u v a b := by
    intro a b
    have h := congr_arg (fun p ↦ (p (a, b)).toReal) (S.answers_reindex e f u v)
    simp only [QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq] at h
    rw [ENNReal.toReal_ofReal ((S.reindex e f).prob_nonneg u v a b),
      ENNReal.toReal_ofReal (S.prob_nonneg u v a b)] at h
    exact h
  simp only [hprob]

/-- Reindexing the local Hilbert spaces preserves the quantum value of a strategy. -/
theorem Nonlocal2XORGame.quantumStrategyVal_reindex {U V E ι κ ι' κ' : Type*}
    [Fintype E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (G : Nonlocal2XORGame U V E) (S : QuantumStrategy U V Bool Bool ι κ)
    (e : ι ≃ ι') (f : κ ≃ κ') :
    G.quantumStrategyVal (S.reindex e f) = G.quantumStrategyVal S := by
  simp only [Nonlocal2XORGame.quantumStrategyVal, correlation_reindex]

/-! ### Gram matrices of unit vectors -/

private theorem posSemidef_gram {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : ι → H) :
    (Matrix.of fun u v ↦ ⟪x u, x v⟫).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext u v
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · have hnorm : 0 ≤ ‖∑ u : ι, c u • x u‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnorm
    have hexp : ⟪∑ u : ι, c u • x u, ∑ v : ι, c v • x v⟫ =
        star c ⬝ᵥ ((Matrix.of fun u v ↦ ⟪x u, x v⟫) *ᵥ c) := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, real_inner_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    linarith

private theorem exists_unitVec_gram_eq {V : Type*} [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hdiag : ∀ v, X v v = 1) :
    ∃ x : V → EuclideanSpace ℝ V, (∀ v, ‖x v‖ = 1) ∧ ∀ u v, ⟪x u, x v⟫ = X u v := by
  let S : Matrix V V ℝ := CFC.sqrt X
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1
  have hSsq : S * S = X :=
    CFC.sqrt_mul_sqrt_self X (Matrix.nonneg_iff_posSemidef.mpr hX)
  refine ⟨fun u ↦ WithLp.toLp 2 (fun k ↦ S k u), ?_, ?_⟩
  · intro u
    have hsq : ‖WithLp.toLp 2 (fun k ↦ S k u)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
      have hdot : (fun k ↦ S k u) ⬝ᵥ star (fun k ↦ S k u) = (S * S) u u := by
        simp only [dotProduct, Matrix.mul_apply, Pi.star_apply, star_trivial]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hSk : S u k = S k u := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hSh k) u
        rw [hSk]
      rw [hdot, hSsq, hdiag u]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ S k u))]
  · intro u v
    rw [EuclideanSpace.inner_toLp_toLp]
    have hdot : (fun k ↦ S k v) ⬝ᵥ star (fun k ↦ S k u) = (S * S) u v := by
      simp only [dotProduct, Matrix.mul_apply, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hSk : S u k = S k u := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hSh k) u
      rw [hSk, mul_comm]
    rw [hdot, hSsq]

/-! ### Pauli `Y` and inductive Clifford algebra generators -/

/-- The Pauli `Y` matrix `i · σ_X σ_Z` on `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (pauliX * pauliZ)

/-- The Pauli `Y` matrix is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  rw [Matrix.IsHermitian, pauliY, conjTranspose_smul, conjTranspose_mul,
    pauliX_isHermitian.eq, pauliZ_isHermitian.eq, pauliZ_mul_pauliX]
  simp [smul_neg, neg_smul]

/-- The Pauli `Y` matrix squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  calc
    (-1 : ℂ) • (pauliX * pauliZ * (pauliX * pauliZ))
        = (-1 : ℂ) • (pauliX * (pauliZ * pauliX) * pauliZ) := by
          simp only [Matrix.mul_assoc]
    _ = (-1 : ℂ) • (pauliX * (-(pauliX * pauliZ)) * pauliZ) := by
          rw [pauliZ_mul_pauliX]
    _ = (pauliX * pauliX) * (pauliZ * pauliZ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, one_smul, neg_neg,
            Matrix.mul_assoc]
    _ = 1 := by
          rw [pauliX_mul_self, pauliZ_mul_self, Matrix.mul_one]

/-- Pauli `X` and `Y` anticommute. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = -(pauliY * pauliX) := by
  rw [pauliY, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc
    pauliX * (pauliX * pauliZ) = (pauliX * pauliX) * pauliZ := (Matrix.mul_assoc _ _ _).symm
    _ = pauliZ := by rw [pauliX_mul_self, Matrix.one_mul]
    _ = -(-(pauliZ)) := by simp
    _ = -(pauliX * (-(pauliX * pauliZ))) := by
          simp only [Matrix.mul_neg, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]
    _ = -(pauliX * (pauliZ * pauliX)) := by rw [pauliZ_mul_pauliX]
    _ = -(pauliX * pauliZ * pauliX) := by rw [Matrix.mul_assoc]

/-- Pauli `Z` and `Y` anticommute. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  rw [pauliY, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc
    pauliZ * (pauliX * pauliZ) = (pauliZ * pauliX) * pauliZ := (Matrix.mul_assoc _ _ _).symm
    _ = (-(pauliX * pauliZ)) * pauliZ := by rw [pauliZ_mul_pauliX]
    _ = -(pauliX * (pauliZ * pauliZ)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(pauliX * pauliZ * pauliZ) := by rw [Matrix.mul_assoc]

private lemma kronecker_isHermitian {ι κ : Type*} {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  have h1 := congr_fun (congr_fun hA.eq i₁) i₂
  have h2 := congr_fun (congr_fun hB.eq k₁) k₂
  simp only [conjTranspose_apply, kroneckerMap_apply, star_mul'] at h1 h2 ⊢
  rw [h1, h2, mul_comm]

private lemma kronecker_neg_left {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kroneckerMap_apply]

private lemma kronecker_neg_right {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kroneckerMap_apply]

private lemma reindex_isHermitian {ι κ : Type*} (e : ι ≃ κ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (Matrix.reindex e e A).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun hA.eq (e.symm i)) (e.symm j)
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply, conjTranspose_apply] using h

private lemma reindex_mul_eq {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : ι ≃ κ) (A B : Matrix ι ι R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))

private lemma reindex_one_eq {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R] [One R]
    (e : ι ≃ κ) : Matrix.reindex e e (1 : Matrix ι ι R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma reindex_neg_eq {ι κ R : Type*} [Neg R] (e : ι ≃ κ) (A : Matrix ι ι R) :
    Matrix.reindex e e (-A) = -(Matrix.reindex e e A) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private noncomputable def finBoolSplit (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
  Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool)

/-- Inductive family of `2k` Hermitian anticommuting involutions of size `2^k × 2^k`
generating the complex Clifford algebra `Cl_{2k}`. -/
noncomputable def cliffordOp : (k : ℕ) → Fin (2 * k) → Matrix (Fin k → Bool) (Fin k → Bool) ℂ
  | 0, i => Fin.elim0 i
  | k + 1, i =>
      let e := finBoolSplit k
      if h : i.val < 2 * k then
        Matrix.reindex e e (pauliZ ⊗ₖ cliffordOp k ⟨i.val, h⟩)
      else if i.val = 2 * k then
        Matrix.reindex e e (pauliX ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))
      else
        Matrix.reindex e e (pauliY ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))

/-- Every Clifford generator is Hermitian. -/
theorem cliffordOp_isHermitian (k : ℕ) (i : Fin (2 * k)) :
    (cliffordOp k i).IsHermitian := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [cliffordOp]
      split_ifs with h1 h2
      · exact reindex_isHermitian _ (kronecker_isHermitian pauliZ_isHermitian (ih _))
      · exact reindex_isHermitian _ (kronecker_isHermitian pauliX_isHermitian isHermitian_one)
      · exact reindex_isHermitian _ (kronecker_isHermitian pauliY_isHermitian isHermitian_one)

/-- Every Clifford generator squares to the identity. -/
theorem cliffordOp_mul_self (k : ℕ) (i : Fin (2 * k)) :
    cliffordOp k i * cliffordOp k i = 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [cliffordOp]
      split_ifs with h1 h2
      · rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, pauliZ_mul_self, ih _,
          Matrix.one_kronecker_one, reindex_one_eq]
      · rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, pauliX_mul_self, Matrix.mul_one,
          Matrix.one_kronecker_one, reindex_one_eq]
      · rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, pauliY_mul_self, Matrix.mul_one,
          Matrix.one_kronecker_one, reindex_one_eq]

/-- Distinct Clifford generators anticommute. -/
theorem cliffordOp_anticommute (k : ℕ) {i j : Fin (2 * k)} (hne : i ≠ j) :
    cliffordOp k i * cliffordOp k j = -(cliffordOp k j * cliffordOp k i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      have hi_lt : i.val < 2 * k + 2 := by omega
      have hj_lt : j.val < 2 * k + 2 := by omega
      have hXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by rw [pauliZ_mul_pauliX, neg_neg]
      have hYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by rw [pauliZ_mul_pauliY, neg_neg]
      have hYX : pauliY * pauliX = -(pauliX * pauliY) := by rw [pauliX_mul_pauliY, neg_neg]
      simp only [cliffordOp]
      by_cases hi1 : i.val < 2 * k
      · simp only [hi1, dite_true]
        by_cases hj1 : j.val < 2 * k
        · simp only [hj1, dite_true]
          have hne' : (⟨i.val, hi1⟩ : Fin (2 * k)) ≠ ⟨j.val, hj1⟩ := by
            intro h; exact hne_val (Fin.mk.inj h)
          rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ih hne', kronecker_neg_right, reindex_neg_eq]
        · simp only [hj1, dite_false]
          by_cases hj2 : j.val = 2 * k
          · simp only [hj2, ite_true]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliX, Matrix.mul_one, Matrix.one_mul,
              kronecker_neg_left, reindex_neg_eq]
          · simp only [hj2, ite_false]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliY, Matrix.mul_one, Matrix.one_mul,
              kronecker_neg_left, reindex_neg_eq]
      · simp only [hi1, dite_false]
        by_cases hi2 : i.val = 2 * k
        · simp only [hi2, ite_true]
          by_cases hj1 : j.val < 2 * k
          · simp only [hj1, dite_true]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hXZ,
              kronecker_neg_left, reindex_neg_eq]
          · simp only [hj1, dite_false]
            by_cases hj2 : j.val = 2 * k
            · exact absurd (hi2.trans hj2.symm) hne_val
            · simp only [hj2, ite_false]
              rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, pauliX_mul_pauliY, kronecker_neg_left, reindex_neg_eq]
        · simp only [hi2, ite_false]
          by_cases hj1 : j.val < 2 * k
          · simp only [hj1, dite_true]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hYZ,
              kronecker_neg_left, reindex_neg_eq]
          · simp only [hj1, dite_false]
            by_cases hj2 : j.val = 2 * k
            · simp only [hj2, ite_true]
              rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, hYX, kronecker_neg_left, reindex_neg_eq]
            · omega

/-- Trace orthogonality of Clifford generators. -/
theorem trace_cliffordOp_mul (k : ℕ) (i j : Fin (2 * k)) :
    Matrix.trace (cliffordOp k i * cliffordOp k j) = if i = j then (2 ^ k : ℂ) else 0 := by
  by_cases h : i = j
  · subst h
    simp only [ite_true, cliffordOp_mul_self, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [h, ite_false]
    have htr : Matrix.trace (cliffordOp k i * cliffordOp k j) =
        -Matrix.trace (cliffordOp k i * cliffordOp k j) := by
      calc
        Matrix.trace (cliffordOp k i * cliffordOp k j)
            = Matrix.trace (-(cliffordOp k j * cliffordOp k i)) := by
              rw [cliffordOp_anticommute k h]
        _ = -Matrix.trace (cliffordOp k j * cliffordOp k i) := Matrix.trace_neg _
        _ = -Matrix.trace (cliffordOp k i * cliffordOp k j) := by rw [Matrix.trace_mul_comm]
    have h2 : (2 : ℂ) * Matrix.trace (cliffordOp k i * cliffordOp k j) = 0 := by
      linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Tsirelson's equivalence for general nonlocal 2XOR games -/

private lemma star_dotProduct_self_re {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) :
    (star w.ofLp ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma observable_mulVec_norm_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : POVM Bool ι) (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖WithLp.toLp 2 (((M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp))‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have hpsd : (1 - M.observable * M.observable).PosSemidef :=
    M.posSemidef_one_sub_observable_mul_self
  have hpsd_kron : ((1 - M.observable * M.observable) ⊗ₖ (1 : Matrix κ κ ℂ)).PosSemidef :=
    hpsd.kronecker Matrix.PosSemidef.one
  have hquad : 0 ≤ (star ψ.ofLp ⬝ᵥ
      (((1 - M.observable * M.observable) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_kron).2 ψ.ofLp
    exact (Complex.nonneg_iff.mp h).1
  have hdiff : ((1 - M.observable * M.observable) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      1 - (M.observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [(kronecker_isHermitian M.isHermitian_observable isHermitian_one).eq,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.one_kronecker_one]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [hi, hk, kroneckerMap_apply]
  rw [hdiff, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
    star_dotProduct_self_re] at hquad
  have h2 : (star ψ.ofLp ⬝ᵥ (((M.observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *
      (M.observable ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ ψ.ofLp)).re =
      ‖WithLp.toLp 2 ((M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)‖ ^ 2 := by
    set w : ι × κ → ℂ := (M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp
    have hassoc : star ψ.ofLp ⬝ᵥ (((M.observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *
        (M.observable ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ ψ.ofLp) = star w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hassoc]
    exact star_dotProduct_self_re (WithLp.toLp 2 w)
  linarith

private lemma observable_mulVec_norm_le_right {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (N : POVM Bool κ) (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖WithLp.toLp 2 ((((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) *ᵥ ψ.ofLp))‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have hpsd : (1 - N.observable * N.observable).PosSemidef :=
    N.posSemidef_one_sub_observable_mul_self
  have hpsd_kron : ((1 : Matrix ι ι ℂ) ⊗ₖ (1 - N.observable * N.observable)).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hpsd
  have hquad : 0 ≤ (star ψ.ofLp ⬝ᵥ
      (((1 : Matrix ι ι ℂ) ⊗ₖ (1 - N.observable * N.observable)) *ᵥ ψ.ofLp)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_kron).2 ψ.ofLp
    exact (Complex.nonneg_iff.mp h).1
  have hdiff : ((1 : Matrix ι ι ℂ) ⊗ₖ (1 - N.observable * N.observable)) =
      1 - ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) := by
    rw [(kronecker_isHermitian isHermitian_one N.isHermitian_observable).eq,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.one_kronecker_one]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [hi, hk, kroneckerMap_apply]
  rw [hdiff, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
    star_dotProduct_self_re] at hquad
  have h2 : (star ψ.ofLp ⬝ᵥ ((((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)ᴴ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)) *ᵥ ψ.ofLp)).re =
      ‖WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) *ᵥ ψ.ofLp)‖ ^ 2 := by
    set w : ι × κ → ℂ := ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) *ᵥ ψ.ofLp
    have hassoc : star ψ.ofLp ⬝ᵥ ((((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)ᴴ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)) *ᵥ ψ.ofLp) = star w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hassoc]
    exact star_dotProduct_self_re (WithLp.toLp 2 w)
  linarith

/-- Every finite-dimensional POVM quantum strategy has a unit-diagonal positive semidefinite Gram
matrix whose off-diagonal blocks equal `S.correlation u v`. -/
theorem exists_unitVec_of_quantumStrategy {U V ι κ : Type*}
    [Finite U] [Finite V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy U V Bool Bool ι κ) :
    ∃ (X : Matrix (U ⊕ V) (U ⊕ V) ℝ), X.PosSemidef ∧ (∀ w, X w w = 1) ∧
      ∀ u v, X (.inl u) (.inr v) = S.correlation u v := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have : Fintype V := Fintype.ofFinite V
  let α := ((ι × κ) × Bool) ⊕ (U ⊕ V)
  let vA : U → EuclideanSpace ℂ (ι × κ) := fun u ↦
    WithLp.toLp 2 (((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ S.state.ofLp)
  let vB : V → EuclideanSpace ℂ (ι × κ) := fun v ↦
    WithLp.toLp 2 ((((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp))
  have hvA : ∀ u, ‖vA u‖ ^ 2 ≤ 1 := fun u ↦ by
    simpa [S.norm_state] using observable_mulVec_norm_le (S.alice u) S.state
  have hvB : ∀ v, ‖vB v‖ ^ 2 ≤ 1 := fun v ↦ by
    simpa [S.norm_state] using observable_mulVec_norm_le_right (S.bob v) S.state
  let vecA : U → EuclideanSpace ℝ α := fun u ↦
    WithLp.toLp 2 (Sum.elim
      (fun (p : (ι × κ) × Bool) ↦ if p.2 then ((vA u).ofLp p.1).im else ((vA u).ofLp p.1).re)
      (Sum.elim (fun u' ↦ if u = u' then Real.sqrt (1 - ‖vA u‖ ^ 2) else 0) (fun _ ↦ 0)))
  let vecB : V → EuclideanSpace ℝ α := fun v ↦
    WithLp.toLp 2 (Sum.elim
      (fun (p : (ι × κ) × Bool) ↦ if p.2 then ((vB v).ofLp p.1).im else ((vB v).ofLp p.1).re)
      (Sum.elim (fun _ ↦ 0) (fun v' ↦ if v = v' then Real.sqrt (1 - ‖vB v‖ ^ 2) else 0)))
  let vec : U ⊕ V → EuclideanSpace ℝ α := Sum.elim vecA vecB
  have hnorm_vec : ∀ w, ‖vec w‖ = 1 := by
    intro w
    have hsq : ‖vec w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      cases w with
      | inl u =>
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
          simp only [vec, vecA, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
          have h1 : ∑ ik : ι × κ, ∑ b : Bool,
              (if b then ((vA u).ofLp ik).im else ((vA u).ofLp ik).re) ^ 2 = ‖vA u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            ring
          have h2 : ∑ u' : U, (if u = u' then Real.sqrt (1 - ‖vA u‖ ^ 2) else 0) ^ 2 =
              1 - ‖vA u‖ ^ 2 := by
            rw [Finset.sum_eq_single u]
            · simp [Real.sq_sqrt (sub_nonneg.mpr (hvA u))]
            · intro u' _ hne; simp [hne.symm]
            · simp
          have h3 : (∑ _ : V, (0 : ℝ) ^ 2) = 0 := by simp
          rw [h1, h2, h3]
          ring
      | inr v =>
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
          simp only [vec, vecB, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
          have h1 : ∑ ik : ι × κ, ∑ b : Bool,
              (if b then ((vB v).ofLp ik).im else ((vB v).ofLp ik).re) ^ 2 = ‖vB v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            ring
          have h2 : (∑ _ : U, (0 : ℝ) ^ 2) = 0 := by simp
          have h3 : ∑ v' : V, (if v = v' then Real.sqrt (1 - ‖vB v‖ ^ 2) else 0) ^ 2 =
              1 - ‖vB v‖ ^ 2 := by
            rw [Finset.sum_eq_single v]
            · simp [Real.sq_sqrt (sub_nonneg.mpr (hvB v))]
            · intro v' _ hne; simp [hne.symm]
            · simp
          rw [h1, h2, h3]
          ring
    nlinarith [norm_nonneg (vec w)]
  refine ⟨Matrix.of fun w₁ w₂ ↦ ⟪vec w₁, vec w₂⟫, posSemidef_gram vec, ?_, ?_⟩
  · intro w
    simp [Matrix.of_apply, hnorm_vec w]
  · intro u v
    simp only [Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change ∑ idx : α, (vec (.inr v)).ofLp idx * (vec (.inl u)).ofLp idx = S.correlation u v
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [vec, vecA, vecB, Sum.elim_inl, Sum.elim_inr]
    have hzero1 : (∑ u' : U, (0 : ℝ) *
        (if u = u' then Real.sqrt (1 - ‖vA u‖ ^ 2) else 0)) = 0 := by simp
    have hzero2 : (∑ v' : V, (if v = v' then Real.sqrt (1 - ‖vB v‖ ^ 2) else 0) * (0 : ℝ)) = 0 := by
      simp
    have hmain : ∑ ik : ι × κ, ∑ b : Bool,
        (if b then ((vB v).ofLp ik).im else ((vB v).ofLp ik).re) *
        (if b then ((vA u).ofLp ik).im else ((vA u).ofLp ik).re) =
        S.correlation u v := by
      have hre_inner : ∑ ik : ι × κ, ∑ b : Bool,
          (if b then ((vB v).ofLp ik).im else ((vB v).ofLp ik).re) *
          (if b then ((vA u).ofLp ik).im else ((vA u).ofLp ik).re) =
          (star (vA u).ofLp ⬝ᵥ (vB v).ofLp).re := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Fintype.sum_bool, ite_true, Bool.false_eq_true,
          ite_false]
        refine Finset.sum_congr rfl fun ik _ ↦ by ring
      rw [hre_inner, QuantumStrategy.correlation]
      congr 1
      dsimp only [vA, vB]
      have hA_herm : ((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ)).IsHermitian :=
        kronecker_isHermitian (S.alice u).isHermitian_observable isHermitian_one
      calc
        star (((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ S.state.ofLp) ⬝ᵥ
            (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp)
            = (star S.state.ofLp ᵥ* ((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) ⬝ᵥ
                (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp) := by
              rw [Matrix.star_mulVec]
        _ = star S.state.ofLp ⬝ᵥ ((((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *
              ((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable)) *ᵥ S.state.ofLp) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star S.state.ofLp ⬝ᵥ
              (((S.alice u).observable ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp) := by
              rw [hA_herm.eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hmain, hzero1, hzero2]
    ring

private theorem sdpValue_bddAbove {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    (G : Nonlocal2XORGame U V E) :
    BddAbove {r : ℝ | ∃ (x : U → EuclideanSpace ℝ (U ⊕ V)) (y : V → EuclideanSpace ℝ (U ⊕ V)),
      (∀ u, ‖x u‖ = 1) ∧ (∀ v, ‖y v‖ = 1) ∧ r = G.vectorStrategyVal x y} := by
  refine ⟨(∑ e : E, |G.wt e|) / (Fintype.card E : ℝ), ?_⟩
  rintro _ ⟨x, y, hx, hy, rfl⟩
  unfold Nonlocal2XORGame.vectorStrategyVal
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hcs : |⟪x (G.endpoints e).1, y (G.endpoints e).2⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (x (G.endpoints e).1) (y (G.endpoints e).2)
    rw [hx, hy, mul_one] at h
    exact h
  have hmul : |G.wt e * ⟪x (G.endpoints e).1, y (G.endpoints e).2⟫| ≤ |G.wt e| := by
    rw [abs_mul]
    calc |G.wt e| * |⟪x (G.endpoints e).1, y (G.endpoints e).2⟫|
        ≤ |G.wt e| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = |G.wt e| := mul_one _
  exact (le_abs_self _).trans hmul

/-- Every finite-dimensional entangled quantum strategy achieves value at most `G.sdpValue`. -/
theorem Nonlocal2XORGame.quantumStrategyVal_le_sdpValue {U V E ι κ : Type*}
    [Fintype U] [Fintype V] [Fintype E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Nonlocal2XORGame U V E) (S : QuantumStrategy U V Bool Bool ι κ) :
    G.quantumStrategyVal S ≤ G.sdpValue := by
  classical
  obtain ⟨X, hX, hdiag, hcorr⟩ := exists_unitVec_of_quantumStrategy S
  obtain ⟨z, hz, hgram⟩ := exists_unitVec_gram_eq hX hdiag
  have hval : G.quantumStrategyVal S = G.vectorStrategyVal (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    simp only [Nonlocal2XORGame.quantumStrategyVal, Nonlocal2XORGame.vectorStrategyVal,
      Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hgram, hcorr]
  rw [hval]
  exact le_csSup (sdpValue_bddAbove G)
    ⟨z ∘ Sum.inl, z ∘ Sum.inr, fun u ↦ hz (.inl u), fun v ↦ hz (.inr v), rfl⟩

/-- Any bipartite correlations of real unit vectors `x : U → ℝ^m`, `y : V → ℝ^m` are realized
exactly by a maximally entangled quantum strategy of local dimension `2^m`. -/
theorem exists_quantumStrategy_of_unitVec {U V : Type*} {m : ℕ}
    (x : U → EuclideanSpace ℝ (Fin m)) (y : V → EuclideanSpace ℝ (Fin m))
    (hx : ∀ u, ‖x u‖ = 1) (hy : ∀ v, ‖y v‖ = 1) :
    ∃ S : QuantumStrategy U V Bool Bool (Fin (2 ^ m)) (Fin (2 ^ m)),
      ∀ u v, S.correlation u v = ⟪x u, y v⟫ := by
  let idx : Fin m → Fin (2 * m) := fun i ↦ ⟨i.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun i j h ↦
    Fin.ext (by simpa [idx] using congr_arg Fin.val h)
  let A : U → Matrix (Fin m → Bool) (Fin m → Bool) ℂ := fun u ↦
    ∑ i : Fin m, ((x u).ofLp i : ℂ) • cliffordOp m (idx i)
  let B : V → Matrix (Fin m → Bool) (Fin m → Bool) ℂ := fun v ↦
    ∑ j : Fin m, ((y v).ofLp j : ℂ) • (cliffordOp m (idx j))ᵀ
  have hA_herm : ∀ u, (A u).IsHermitian := by
    intro u
    rw [Matrix.IsHermitian]
    dsimp only [A]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_smul, (cliffordOp_isHermitian m (idx i)).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hB_herm : ∀ v, (B v).IsHermitian := by
    intro v
    rw [Matrix.IsHermitian]
    dsimp only [B]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    ext a b
    have h := congr_fun (congr_fun (cliffordOp_isHermitian m (idx j)).eq b) a
    simpa [conjTranspose_apply, transpose_apply] using h
  have hlin_sq : ∀ (z : EuclideanSpace ℝ (Fin m)) (hz : ‖z‖ = 1)
      (C : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
      (hCsq : ∀ i, C i * C i = 1) (hCanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)),
      (∑ i : Fin m, (z.ofLp i : ℂ) • C i) * (∑ j : Fin m, (z.ofLp j : ℂ) • C j) = 1 := by
    intro z hz C hCsq hCanti
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) =
        ∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) • (1 : Matrix _ _ ℂ) := by
      have hoff : ∑ i : Fin m, ∑ j : Fin m,
          (if i = j then (0 : Matrix _ _ ℂ)
           else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) = 0 := by
        have hneg : ∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (0 : Matrix _ _ ℂ)
             else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) =
          -(∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (0 : Matrix _ _ ℂ)
             else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j))) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij]
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ite_false, hCanti j i hji, smul_neg, mul_comm]
        ext a b
        have h := congr_fun (congr_fun hneg a) b
        simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢
        have h2 : (2 : ℂ) * (∑ i : Fin m, ∑ j : Fin m,
            if i = j then (0 : Matrix _ _ ℂ)
            else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) a b = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hdecomp : ∑ i : Fin m, ∑ j : Fin m,
          ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) =
        (∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) • (1 : Matrix _ _ ℂ)) +
        ∑ i : Fin m, ∑ j : Fin m,
          (if i = j then (0 : Matrix _ _ ℂ)
           else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hterm : ∑ j : Fin m, ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) =
            ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) • (1 : Matrix _ _ ℂ) +
            ∑ j : Fin m, if i = j then (0 : Matrix _ _ ℂ)
              else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [ite_true, zero_add, hCsq i]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hne]
        exact hterm
      rw [hdecomp, hoff, add_zero]
    rw [hsplit, ← Finset.sum_smul]
    have hsum1 : ∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) = 1 := by
      have hzsq : ∑ i : Fin m, (z.ofLp i) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq z
        rw [hz, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      calc
        ∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ))
            = ↑(∑ i : Fin m, (z.ofLp i) ^ 2) := by push_cast; simp [sq]
        _ = 1 := by rw [hzsq]; norm_num
    rw [hsum1, one_smul]
  have hA_sq : ∀ u, A u * A u = 1 := fun u ↦
    hlin_sq (x u) (hx u) (fun i ↦ cliffordOp m (idx i))
      (fun i ↦ cliffordOp_mul_self m (idx i))
      (fun i j hij ↦ cliffordOp_anticommute m (fun h ↦ hij (hidx_inj h)))
  have hB_sq : ∀ v, B v * B v = 1 := fun v ↦
    hlin_sq (y v) (hy v) (fun j ↦ (cliffordOp m (idx j))ᵀ)
      (fun j ↦ by
        rw [← Matrix.transpose_mul, cliffordOp_mul_self m (idx j), Matrix.transpose_one])
      (fun i j hij ↦ by
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul,
          cliffordOp_anticommute m (fun h ↦ hij.symm (hidx_inj h)), Matrix.transpose_neg])
  let d : ℕ := 2 ^ m
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let ψ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)) :=
    WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin m → Bool,
          ∑ b : Fin m → Bool, ‖ψ.ofLp (a, b)‖ ^ 2 = (d : ℝ)⁻¹ := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [ψ, ite_true, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd_pos.le]
        · intro b _ hba; simp [ψ, hba.symm]
        · simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd_pos.ne'
    nlinarith [norm_nonneg ψ]
  let S₀ : QuantumStrategy U V Bool Bool (Fin m → Bool) (Fin m → Bool) :=
    { state := ψ
      norm_state := hψ_norm
      alice := fun u ↦ POVM.ofObservable (A u) (hA_herm u) (hA_sq u)
      bob := fun v ↦ POVM.ofObservable (B v) (hB_herm v) (hB_sq v) }
  have hcorr₀ : ∀ u v, S₀.correlation u v = ⟪x u, y v⟫ := by
    intro u v
    rw [QuantumStrategy.correlation]
    simp only [S₀, POVM.observable_ofObservable]
    have hdot : star ψ.ofLp ⬝ᵥ ((A u ⊗ₖ B v) *ᵥ ψ.ofLp) =
        ((d : ℂ)⁻¹) * Matrix.trace (A u * (B v)ᵀ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Pi.star_apply, ψ]
      have hterm : ∀ a : Fin m → Bool,
          ∑ b : Fin m → Bool,
            star (if a = b then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0) *
              ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
                A u a a' * B v b b' * (if a' = b' then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0) =
          ((d : ℂ)⁻¹) * ∑ a' : Fin m → Bool, A u a a' * B v a a' := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [ite_true, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hinner : ∀ a' : Fin m → Bool,
              ∑ b' : Fin m → Bool,
                A u a a' * B v a b' * (if a' = b' then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0) =
              A u a a' * B v a a' * ((Real.sqrt d : ℝ)⁻¹ : ℂ) := by
            intro a'
            rw [Finset.sum_eq_single a']
            · simp
            · intro b' _ hne; simp [hne.symm]
            · simp
          simp_rw [hinner, ← Finset.sum_mul]
          have hinv : ((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ) = ((d : ℂ)⁻¹) := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt hd_pos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
          calc
            ((Real.sqrt d : ℝ)⁻¹ : ℂ) *
                ((∑ a' : Fin m → Bool, A u a a' * B v a a') * ((Real.sqrt d : ℝ)⁻¹ : ℂ))
                = (((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ)) *
                    ∑ a' : Fin m → Bool, A u a a' * B v a a' := by ring
            _ = ((d : ℂ)⁻¹) * ∑ a' : Fin m → Bool, A u a a' * B v a a' := by rw [hinv]
        · intro b _ hba; simp [hba.symm]
        · simp
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have htr : Matrix.trace (A u * (B v)ᵀ) = (d : ℂ) * (⟪x u, y v⟫ : ℂ) := by
      have hBt : (B v)ᵀ = ∑ j : Fin m, ((y v).ofLp j : ℂ) • cliffordOp m (idx j) := by
        simp only [B, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_transpose]
      rw [hBt]
      simp only [A, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_sum, Matrix.trace_smul, trace_cliffordOp_mul, smul_eq_mul]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, d]; push_cast; ring
      · intro j _ hji
        have hne : idx j ≠ idx i := fun h ↦ hji (hidx_inj h)
        simp [hne]
      · simp
    rw [hdot, htr, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by positivity)), one_mul,
      Complex.ofReal_re]
  let e : (Fin m → Bool) ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (Fin m → Bool)).trans
      (finCongr (by simp [Fintype.card_bool, Fintype.card_fin]))
  refine ⟨S₀.reindex e e, fun u v ↦ ?_⟩
  rw [correlation_reindex, hcorr₀]

/-- **Tsirelson's equivalence**: the optimal entangled quantum value of any finite nonempty nonlocal
2XOR game equals its vector SDP relaxation value. -/
theorem Nonlocal2XORGame.quantumValue_eq_sdpValue {U V E : Type*}
    [Fintype U] [Fintype V] [Fintype E] [Nonempty (U ⊕ V)]
    (G : Nonlocal2XORGame U V E) :
    G.quantumValue = G.sdpValue := by
  classical
  let SQ : Set ℝ := {r : ℝ | ∃ (dA dB : ℕ) (S : QuantumStrategy U V Bool Bool (Fin dA) (Fin dB)),
    r = G.quantumStrategyVal S}
  have hSQ_ne : SQ.Nonempty := by
    let S₀ : QuantumStrategy U V Bool Bool (Fin 1) (Fin 1) :=
      QuantumStrategy.ofDeterministic (fun _ ↦ false) (fun _ ↦ false)
    exact ⟨G.quantumStrategyVal S₀, 1, 1, S₀, rfl⟩
  have hSQ_bdd : BddAbove SQ := by
    refine ⟨G.sdpValue, ?_⟩
    rintro _ ⟨dA, dB, S, rfl⟩
    exact G.quantumStrategyVal_le_sdpValue S
  apply le_antisymm
  · exact csSup_le hSQ_ne fun r ⟨dA, dB, S, hr⟩ ↦ hr ▸ G.quantumStrategyVal_le_sdpValue S
  · let SS : Set ℝ :=
      {r : ℝ | ∃ (x : U → EuclideanSpace ℝ (U ⊕ V)) (y : V → EuclideanSpace ℝ (U ⊕ V)),
        (∀ u, ‖x u‖ = 1) ∧ (∀ v, ‖y v‖ = 1) ∧ r = G.vectorStrategyVal x y}
    have hSS_ne : SS.Nonempty := by
      obtain ⟨w₀⟩ := ‹Nonempty (U ⊕ V)›
      let u₀ : EuclideanSpace ℝ (U ⊕ V) := EuclideanSpace.single w₀ 1
      have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
      exact ⟨G.vectorStrategyVal (fun _ ↦ u₀) (fun _ ↦ u₀),
        fun _ ↦ u₀, fun _ ↦ u₀, fun _ ↦ hu₀, fun _ ↦ hu₀, rfl⟩
    refine csSup_le hSS_ne ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    let m : ℕ := Fintype.card (U ⊕ V)
    let eUV : (U ⊕ V) ≃ Fin m := Fintype.equivFin (U ⊕ V)
    let lift : EuclideanSpace ℝ (U ⊕ V) → EuclideanSpace ℝ (Fin m) := fun z ↦
      WithLp.toLp 2 (z.ofLp ∘ eUV.symm)
    have hlift_norm : ∀ z, ‖lift z‖ = ‖z‖ := by
      intro z
      have hsq : ‖lift z‖ ^ 2 = ‖z‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, lift, Function.comp_apply]
        exact Equiv.sum_comp eUV.symm (fun w ↦ ‖z.ofLp w‖ ^ 2)
      nlinarith [norm_nonneg (lift z), norm_nonneg z]
    have hlift_inner : ∀ z₁ z₂, ⟪lift z₁, lift z₂⟫ = ⟪z₁, z₂⟫ := by
      intro z₁ z₂
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, lift,
        Function.comp_apply]
      exact Equiv.sum_comp eUV.symm (fun w ↦ z₂.ofLp w * z₁.ofLp w)
    obtain ⟨S, hS⟩ := exists_quantumStrategy_of_unitVec
      (fun u ↦ lift (x u)) (fun v ↦ lift (y v))
      (fun u ↦ by rw [hlift_norm, hx]) (fun v ↦ by rw [hlift_norm, hy])
    have heq : G.vectorStrategyVal x y = G.quantumStrategyVal S := by
      simp only [Nonlocal2XORGame.vectorStrategyVal, Nonlocal2XORGame.quantumStrategyVal]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hS, hlift_inner]
    rw [heq]
    exact le_csSup hSQ_bdd ⟨2 ^ m, 2 ^ m, S, rfl⟩

end CslibFrontier.Computability.PCP.TwoProverGame
