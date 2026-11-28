module

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment Matrix Characterization and Degree-2 Sum-of-Squares Bounds

This module develops the moment matrix characterization of Sum-of-Squares pseudo-expectations
built on `Cslib.Logic.PL.SOS.PseudoExpectation`, together with pseudo-variance nonnegativity
and a degree-2 Sum-of-Squares spectral upper bound for the Maximum Clique problem on finite
simple graphs.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.MonomialLE`: monomial exponent
  vectors of total degree at most `k`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.momentMatrix`: symmetric moment
  matrix `Λ[m₁, m₂] = L (x^{m₁ + m₂})` of a linear functional on multivariate real polynomials.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.maxCliqueConstraints`: standard
  quadratic polynomial constraint system encoding cliques of a finite simple graph.

## Main results

* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.momentMatrix_posSemidef_iff`:
  equivalence between `∀ s, 2 * s.totalDegree ≤ d → 0 ≤ L (s²)` and positive semidefiniteness
  of `momentMatrix L (d / 2)`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.pseudoExpectation_sq_le`:
  Cauchy–Schwarz / pseudo-variance inequality `(E p)² ≤ E (p²)` for degree-`d` pseudo-expectations.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.degreeTwo_sos_maxClique_bound`:
  spectral degree-2 Sum-of-Squares upper bound `E[∑ i, x_i] ≤ 2 (λ + 1)` whenever
  `λ I - (A - (1 / 2) J) ⪰ 0`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

open MvPolynomial Matrix BigOperators Finset
open Cslib.Logic.PL.SOS

/-- The type of monomial exponents of total degree at most `k`. -/
abbrev MonomialLE (σ : Type*) (k : ℕ) :=
  { m : σ →₀ ℕ // m.sum (fun _ e ↦ e) ≤ k }

/-- Moment matrix of a linear map `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` at half-degree `k`:
`Λ[m₁, m₂] = L (x^{m₁} · x^{m₂})`. -/
noncomputable def momentMatrix {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (k : ℕ) :
    Matrix (MonomialLE σ k) (MonomialLE σ k) ℝ :=
  Matrix.of fun m₁ m₂ ↦ L (monomial (m₁.1 + m₂.1) 1)

/-- The moment matrix of any linear functional is symmetric. -/
theorem momentMatrix_isHermitian {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (k : ℕ) :
    (momentMatrix L k).IsHermitian := by
  ext m₁ m₂
  simp [momentMatrix, Matrix.conjTranspose_apply, add_comm]

/-- For a finitely supported coefficient vector `x` on `MonomialLE σ k`, the associated polynomial
`∑ m, x m · x^m` has total degree at most `k`. -/
private theorem totalDegree_polyOfFinsupp_le {σ : Type*} {k : ℕ}
    (x : MonomialLE σ k →₀ ℝ) :
    (x.sum fun m c ↦ monomial m.1 c).totalDegree ≤ k := by
  rw [Finsupp.sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m _ ↦ ?_
  by_cases h : x m = 0
  · simp [h]
  · rw [MvPolynomial.totalDegree_monomial _ h]
    exact m.2

/-- Quadratic form of the moment matrix equals `L (s²)` for `s = ∑ m, x m · x^m`. -/
private theorem quadForm_momentMatrix_eq {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (k : ℕ)
    (x : MonomialLE σ k →₀ ℝ) :
    (x.sum fun m₁ c₁ ↦ x.sum fun m₂ c₂ ↦ star c₁ * (momentMatrix L k m₁ m₂ * c₂)) =
      L ((x.sum fun m c ↦ monomial m.1 c) ^ 2) := by
  let s : MvPolynomial σ ℝ := x.sum fun m c ↦ monomial m.1 c
  have hs2 : s ^ 2 = x.sum fun m₁ c₁ ↦ x.sum fun m₂ c₂ ↦
      (c₁ * c₂) • monomial (m₁.1 + m₂.1) (1 : ℝ) := by
    rw [pow_two]
    dsimp only [s]
    simp only [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hs2]
  simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul, momentMatrix, Matrix.of_apply,
    star_trivial]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  ring

/-- Moment matrix PSD equivalence: a linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` satisfies
`L (s²) ≥ 0` for all polynomials `s` with `2 * s.totalDegree ≤ d` if and only if its moment
matrix `momentMatrix L (d / 2)` is positive semidefinite. -/
theorem momentMatrix_posSemidef_iff {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (d : ℕ) :
    (∀ s : MvPolynomial σ ℝ, 2 * s.totalDegree ≤ d → 0 ≤ L (s ^ 2)) ↔
      (momentMatrix L (d / 2)).PosSemidef := by
  constructor
  · intro hL
    refine ⟨momentMatrix_isHermitian L (d / 2), fun x ↦ ?_⟩
    have hdeg : 2 * (x.sum fun m c ↦ monomial m.1 c).totalDegree ≤ d := by
      have h1 := totalDegree_polyOfFinsupp_le x
      omega
    have hnn := hL _ hdeg
    rw [← quadForm_momentMatrix_eq L (d / 2) x] at hnn
    simpa [Finsupp.sum, star_trivial, mul_assoc] using hnn
  · rintro ⟨_, hpsd⟩ s hdeg
    classical
    have hdeg' : s.totalDegree ≤ d / 2 := by omega
    let x : MonomialLE σ (d / 2) →₀ ℝ :=
      ∑ m ∈ s.support.attach,
        Finsupp.single ⟨m.1, (MvPolynomial.le_totalDegree m.2).trans hdeg'⟩ (s.coeff m.1)
    have hpoly : (x.sum fun m c ↦ monomial m.1 c) = s := by
      dsimp only [x]
      rw [← Finsupp.sum_finsetSum_index (fun _ ↦ map_zero _) (fun _ _ _ ↦ map_add _ _ _)]
      have hterm : ∑ m ∈ s.support.attach,
          (Finsupp.single (⟨m.1, (MvPolynomial.le_totalDegree m.2).trans hdeg'⟩ :
              MonomialLE σ (d / 2)) (s.coeff m.1)).sum (fun m' c ↦ monomial m'.1 c) =
          ∑ m ∈ s.support.attach, monomial m.1 (s.coeff m.1) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [Finsupp.sum_single_index]
      rw [hterm, Finset.sum_attach s.support fun m ↦ monomial m (s.coeff m)]
      exact s.as_sum.symm
    have hnn := hpsd x
    rw [← hpoly, ← quadForm_momentMatrix_eq L (d / 2) x]
    simpa [Finsupp.sum, star_trivial, mul_assoc] using hnn

/-- Nonnegativity of pseudo-variance: for any degree-`d` pseudo-expectation `E` and polynomial `p`
with `2 * deg p ≤ d`, `(E p)² ≤ E (p²)`. -/
theorem pseudoExpectation_sq_le {σ : Type*} {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (E : PseudoExpectation F d) (p : MvPolynomial σ ℝ) (hp : 2 * p.totalDegree ≤ d) :
    (E.toLinearMap p) ^ 2 ≤ E.toLinearMap (p ^ 2) := by
  let c : ℝ := E.toLinearMap p
  have hdeg : 2 * (p - C c).totalDegree ≤ d := by
    have hsub : (p - C c).totalDegree ≤ max p.totalDegree (C c : MvPolynomial σ ℝ).totalDegree := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add p (-C c)).trans
        (by rw [MvPolynomial.totalDegree_neg])
    rw [MvPolynomial.totalDegree_C] at hsub
    omega
  have hnn := E.map_sq_nonneg (p - C c) hdeg
  have hexp : (p - C c) ^ 2 = p ^ 2 - (2 * c) • p + (c ^ 2) • (1 : MvPolynomial σ ℝ) := by
    rw [sub_sq, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_pow,
      map_ofNat]
    ring
  rw [hexp, map_add, map_sub, map_smul, map_smul, E.map_one, smul_eq_mul, smul_eq_mul] at hnn
  dsimp only [c] at hnn
  linarith

/-- Polynomial constraints encoding Maximum Clique on a finite simple graph:
`x_i² - x_i = 0` for all vertices `i`, and `x_i x_j = 0` for all distinct non-adjacent pairs. -/
noncomputable def maxCliqueConstraints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List (MvPolynomial V ℝ) :=
  (Finset.univ.toList.map fun i : V ↦ X i ^ 2 - X i) ++
    ((Finset.univ.product Finset.univ).toList.filterMap fun p : V × V ↦
      if p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 then some (X p.1 * X p.2) else none)

/-- Degree-2 Sum-of-Squares spectral upper bound for Maximum Clique:
if `V` is nonempty, `A` is the `{0, 1}` adjacency matrix of `G`, `J` is the all-ones matrix, and
`λ I - (A - (1 / 2) J) ⪰ 0`, then every degree-2 pseudo-expectation `E` satisfying the Maximum
Clique polynomial constraints satisfies `E[∑ i, x_i] ≤ 2 * (λ + 1)`. -/
theorem degreeTwo_sos_maxClique_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ}
    (hspec : (lam • (1 : Matrix V V ℝ) -
      (G.adjMatrix ℝ - (1 / 2 : ℝ) • Matrix.of fun _ _ : V ↦ (1 : ℝ))).PosSemidef)
    (E : PseudoExpectation (maxCliqueConstraints G) 2) :
    E.toLinearMap (∑ i : V, X i) ≤ 2 * (lam + 1) := by
  let M : Matrix V V ℝ :=
    lam • (1 : Matrix V V ℝ) -
      (G.adjMatrix ℝ - (1 / 2 : ℝ) • Matrix.of fun _ _ : V ↦ (1 : ℝ))
  have hquad_nonneg : 0 ≤ E.toLinearMap (∑ i : V, ∑ j : V, C (M i j) * (X i * X j)) := by
    have hM_spec := hspec.isHermitian.spectral_theorem
    have hM_entry : ∀ i j : V, M i j = ∑ k : V,
        hspec.isHermitian.eigenvalues k *
          ((⇑(hspec.isHermitian.eigenvectorBasis k) i) *
            (⇑(hspec.isHermitian.eigenvectorBasis k) j)) := by
      intro i j
      have h := congr_fun (congr_fun hM_spec i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_apply, star_trivial,
        Matrix.IsHermitian.eigenvectorUnitary_apply] at h
      dsimp only [M]
      rw [h]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdiag : ∑ x : V, (⇑(hspec.isHermitian.eigenvectorBasis k) i *
          if k = x then hspec.isHermitian.eigenvalues k else 0) *
          ⇑(hspec.isHermitian.eigenvectorBasis x) j =
          hspec.isHermitian.eigenvalues k *
            (⇑(hspec.isHermitian.eigenvectorBasis k) i *
              ⇑(hspec.isHermitian.eigenvectorBasis k) j) := by
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        ring
      exact hdiag
    have hpoly_eq : (∑ i : V, ∑ j : V, C (M i j) * (X i * X j)) =
        ∑ k : V, C (hspec.isHermitian.eigenvalues k) *
          (∑ i : V, C (⇑(hspec.isHermitian.eigenvectorBasis k) i) * X i) ^ 2 := by
      simp_rw [hM_entry, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul]
      ring
    rw [hpoly_eq, map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    have heig_nn : 0 ≤ hspec.isHermitian.eigenvalues k := by
      rw [Matrix.IsHermitian.eigenvalues_eq]
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hspec).2
        (hspec.isHermitian.eigenvectorBasis k)
    have hdeg_lin : 2 * (∑ i : V, C (⇑(hspec.isHermitian.eigenvectorBasis k) i) * X i).totalDegree
        ≤ 2 := by
      have hle : (∑ i : V, C (⇑(hspec.isHermitian.eigenvectorBasis k) i) * X i).totalDegree ≤
        1 := by
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      omega
    exact mul_nonneg heig_nn (E.map_sq_nonneg _ hdeg_lin)
  have hbool (i : V) : E.toLinearMap (X i ^ 2) = E.toLinearMap (X i) := by
    have hmem : (X i ^ 2 - X i : MvPolynomial V ℝ) ∈ maxCliqueConstraints G := by
      simp [maxCliqueConstraints]
    have hdeg : (1 * (X i ^ 2 - X i : MvPolynomial V ℝ)).totalDegree ≤ 2 := by
      rw [one_mul, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · rw [MvPolynomial.totalDegree_neg]; simp [totalDegree_X]
    have h0 := E.map_mul_eq_zero _ hmem 1 hdeg
    rw [one_mul, map_sub] at h0
    linarith
  have hnonedge (i j : V) (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
      E.toLinearMap (X i * X j) = 0 := by
    have hmem : (X i * X j : MvPolynomial V ℝ) ∈ maxCliqueConstraints G := by
      simp only [maxCliqueConstraints, List.mem_append, List.mem_filterMap, Finset.mem_toList]
      exact Or.inr ⟨(i, j), by simp [hne, hnadj]⟩
    have hdeg : (1 * (X i * X j : MvPolynomial V ℝ)).totalDegree ≤ 2 := by
      rw [one_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [totalDegree_X])
    simpa [one_mul] using E.map_mul_eq_zero _ hmem 1 hdeg
  have hquad_eval : E.toLinearMap (∑ i : V, ∑ j : V, C (M i j) * (X i * X j)) =
      (lam + 1) * E.toLinearMap (∑ i : V, X i) -
        (1 / 2 : ℝ) * E.toLinearMap ((∑ i : V, X i) ^ 2) := by
    have hsum_sq : (∑ i : V, X i : MvPolynomial V ℝ) ^ 2 =
        ∑ i : V, ∑ j : V, X i * X j := by
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hsum_sq]
    simp only [map_sum, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (j : V) :
        M i j * E.toLinearMap (X i * X j) =
          (if i = j then (lam + 1) * E.toLinearMap (X i) else 0) -
            (1 / 2 : ℝ) * E.toLinearMap (X i * X j) := by
      by_cases hij : i = j
      · subst hij
        have hMii : M i i = lam + 1 / 2 := by
          simp [M, SimpleGraph.adjMatrix_apply]
        have hsq : E.toLinearMap (X i * X i) = E.toLinearMap (X i) := by
          simpa [pow_two] using hbool i
        rw [hMii, hsq]
        simp only [↓reduceIte]
        ring
      · simp only [hij, ↓reduceIte, zero_sub]
        by_cases hadj : G.Adj i j
        · have hMij : M i j = -(1 / 2 : ℝ) := by
            simp [M, SimpleGraph.adjMatrix_apply, hij, hadj]
            ring
          rw [hMij]; ring
        · rw [hnonedge i j hij hadj]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hquad_eval] at hquad_nonneg
  have hdeg_s : 2 * (∑ i : V, X i : MvPolynomial V ℝ).totalDegree ≤ 2 := by
    have hle : (∑ i : V, X i : MvPolynomial V ℝ).totalDegree ≤ 1 :=
      MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ by simp [totalDegree_X]
    omega
  have hpvar := pseudoExpectation_sq_le E (∑ i : V, X i) hdeg_s
  set S : ℝ := E.toLinearMap (∑ i : V, X i)
  have hS_nn : 0 ≤ S := by
    have hsum_sq_eq : E.toLinearMap (∑ i : V, X i) = ∑ i : V, E.toLinearMap (X i ^ 2) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hbool i).symm
    dsimp only [S]
    rw [hsum_sq_eq]
    refine Finset.sum_nonneg fun i _ ↦ E.map_sq_nonneg (X i) (by simp [totalDegree_X])
  have hquad_ineq : (1 / 2 : ℝ) * S ^ 2 ≤ (lam + 1) * S := by linarith
  by_cases hS0 : S = 0
  · obtain ⟨v0⟩ := ‹Nonempty V›
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hspec).2 (Pi.single v0 1)
    have hMvv : (star (Pi.single v0 (1 : ℝ))) ⬝ᵥ (M *ᵥ Pi.single v0 1) = M v0 v0 := by
      simp [Matrix.mulVec_single]
    rw [hMvv] at hv
    have hM0 : M v0 v0 = lam + 1 / 2 := by
      simp [M, SimpleGraph.adjMatrix_apply]
    linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    nlinarith

end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

end
