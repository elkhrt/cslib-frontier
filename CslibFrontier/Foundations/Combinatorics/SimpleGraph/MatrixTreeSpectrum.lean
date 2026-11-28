module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander Mixing Lemma and Eigenvalue Matrix-Tree Theorem

This module develops spectral graph theory inequalities for finite simple graphs on `ℝ`:

- **Spectral parameters**: the second-largest adjacency eigenvalue `secondAdjEigenvalue`, the
  two-sided second-largest absolute adjacency eigenvalue `secondAbsAdjEigenvalue`, and the
  ascending Laplacian eigenvalues `ascLapEigenvalue`.
- **Expander Mixing Lemma**: for any `d`-regular graph `G` on `n` vertices and subsets `S, T`,
  `|e(S, T) - d |S| |T| / n| ≤ λ √(|S| |T|)` (`expander_mixing_lemma`), together with the
  one-sided edge expansion lower bound `((d - λ₂) / n) |S| |Sᶜ| ≤ e(S, Sᶜ)`
  (`card_interedges_compl_ge`).
- **Eigenvalue Matrix-Tree Theorem**: for any finite simple graph `G` on `Fin n` (`n > 0`),
  `n * τ(G) = ∏_{i = 1}^{n - 1} μ_i` (`matrix_tree_eigenvalue_formula`), proved via
  `det (L + (1 / n) • J)` and Kirchhoff's Matrix-Tree Theorem, together with the regular-graph
  spanning tree count lower bound `(d - λ₂) ^ (n - 1) ≤ n * τ(G)`
  (`card_spanningTrees_ge_of_isRegular`).

## Main definitions

- `CslibFrontier.SimpleGraph.secondAdjEigenvalue`
- `CslibFrontier.SimpleGraph.secondAbsAdjEigenvalue`
- `CslibFrontier.SimpleGraph.ascLapEigenvalue`

## Main results

- `CslibFrontier.SimpleGraph.expander_mixing_lemma`
- `CslibFrontier.SimpleGraph.card_interedges_compl_ge`
- `CslibFrontier.SimpleGraph.matrix_tree_eigenvalue_formula`
- `CslibFrontier.SimpleGraph.card_spanningTrees_ge_of_isRegular`
-/

public section

namespace CslibFrontier.SimpleGraph

open Finset Matrix _root_.SimpleGraph

/-! ### 1. Spectral Parameters and Rayleigh Bounds -/

/-- The second-largest eigenvalue `λ₂` of the real adjacency matrix `G.adjMatrix ℝ`
(and `0` if `|V| ≤ 1`). -/
noncomputable def secondAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 1 < Fintype.card V then (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, h⟩ else 0

/-- The two-sided second-largest absolute eigenvalue `λ = max(|λ₂|, |λ_n|)` of the real
adjacency matrix `G.adjMatrix ℝ` (and `0` if `|V| ≤ 1`). -/
noncomputable def secondAbsAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 1 < Fintype.card V then
    max |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, h⟩|
      |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩|
  else 0

/-- The `k`-th smallest eigenvalue `μ_k` (`0 = μ_0 ≤ μ_1 ≤ … ≤ μ_{n-1}`) of the real graph
Laplacian `G.lapMatrix ℝ`. -/
noncomputable def ascLapEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 1 - k.val, by omega⟩

/-- `secondAdjEigenvalue G ≤ secondAbsAdjEigenvalue G`. -/
theorem secondAdjEigenvalue_le_secondAbsAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondAdjEigenvalue G ≤ secondAbsAdjEigenvalue G := by
  unfold secondAdjEigenvalue secondAbsAdjEigenvalue
  split_ifs with h
  · exact le_trans (le_abs_self _) (le_max_left _ _)
  · exact le_rfl

/-- `secondAbsAdjEigenvalue G` is nonnegative. -/
theorem secondAbsAdjEigenvalue_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ secondAbsAdjEigenvalue G := by
  unfold secondAbsAdjEigenvalue
  split_ifs with h
  · exact le_trans (abs_nonneg _) (le_max_left _ _)
  · exact le_rfl

/-- When `1 < Fintype.card V`, `secondAdjEigenvalue G` is
`(G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, h⟩`. -/
theorem secondAdjEigenvalue_eq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : 1 < Fintype.card V) :
    secondAdjEigenvalue G = (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, h⟩ := by
  unfold secondAdjEigenvalue
  exact dite_eq_left h

/-- Helper: every eigenvector in `hM.eigenvectorBasis` has unit Euclidean norm squared. -/
private theorem eigenvec_dot_self {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (i : V) :
    ⇑(hM.eigenvectorBasis i) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1 := by
  have h := hM.eigenvectorBasis.orthonormal.1 i
  have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  simpa only [dotProduct, sq] using hsq

/-- Helper: distinct eigenvectors in `hM.eigenvectorBasis` are orthogonal. -/
private theorem eigenvec_dot_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {i j : V} (hij : i ≠ j) :
    ⇑(hM.eigenvectorBasis i) ⬝ᵥ ⇑(hM.eigenvectorBasis j) = 0 := by
  have h := hM.eigenvectorBasis.orthonormal.2 hij
  dsimp only at h
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

section SpectralRegular

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- In a `d`-regular graph, the all-ones vector is an eigenvector of `G.adjMatrix ℝ` with
eigenvalue `d`. -/
private theorem adjMatrix_mulVec_one {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
  funext v
  simp only [SimpleGraph.adjMatrix_mulVec_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hreg v]

omit [DecidableEq V] in
/-- In a `d`-regular graph, `x ⬝ᵥ (A *ᵥ x) ≤ d * (x ⬝ᵥ x)`. -/
private theorem dotProduct_adjMatrix_le {d : ℕ} (hreg : G.IsRegularOfDegree d) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ (d : ℝ) * (x ⬝ᵥ x) := by
  classical
  have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hL : G.lapMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    rw [SimpleGraph.lapMatrix, hreg.degMatrix_eq ℝ]
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [Matrix.natCast_apply]
    · simp [Matrix.natCast_apply, h]
  rw [star_trivial, hL, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hpsd
  linarith

omit [DecidableEq V] in
/-- In a `d`-regular graph, `-(d * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x)`. -/
private theorem neg_le_dotProduct_adjMatrix {d : ℕ} (hreg : G.IsRegularOfDegree d) (x : V → ℝ) :
    -((d : ℝ) * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  have hsum : 0 ≤ (∑ i : V, ∑ j : V, if G.Adj i j then (x i + x j) ^ 2 else 0) / 2 := by
    positivity
  have hid : (∑ i : V, ∑ j : V, if G.Adj i j then (x i + x j) ^ 2 else 0) / 2 =
      (d : ℝ) * (x ⬝ᵥ x) + x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    have hsq : ∀ i j : V, (if G.Adj i j then (x i + x j) ^ 2 else (0 : ℝ)) =
        (if G.Adj i j then x i ^ 2 else 0) + (if G.Adj i j then x j ^ 2 else 0) +
        2 * (if G.Adj i j then x i * x j else 0) := fun i j ↦ by
      split_ifs <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : V, ∑ j : V, (if G.Adj i j then x i ^ 2 else (0 : ℝ)) =
        (d : ℝ) * (x ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
        ext j; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
        hreg i, sq]
    have h2 : ∑ i : V, ∑ j : V, (if G.Adj i j then x j ^ 2 else (0 : ℝ)) =
        (d : ℝ) * (x ⬝ᵥ x) := by
      rw [Finset.sum_comm]
      have : ∀ j i : V, (if G.Adj i j then x j ^ 2 else (0 : ℝ)) =
          (if G.Adj j i then x j ^ 2 else 0) := fun j i ↦ if_congr (G.adj_comm i j) rfl rfl
      simp_rw [this]
      exact h1
    have h3 : ∑ i : V, ∑ j : V, (if G.Adj i j then x i * x j else (0 : ℝ)) =
        x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
        ext j; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt]
    rw [h1, h2, h3]
    ring
  linarith

/-- Helper: expansion of `x ⬝ᵥ (M *ᵥ y)` in the orthonormal eigenbasis of a real symmetric
matrix `M`. -/
private theorem dotProduct_mulVec_eq_sum_eigenvalues {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) =
      ∑ i : V, (x ⬝ᵥ ⇑(hM.eigenvectorBasis i)) * (y ⬝ᵥ ⇑(hM.eigenvectorBasis i)) *
        hM.eigenvalues i := by
  let b := hM.eigenvectorBasis
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hy : y = ∑ i : V, (y ⬝ᵥ ⇑(b i)) • ⇑(b i) := by
    have hrepr := b.sum_repr' yE
    have hcoeff : ∀ i : V, inner ℝ (b i) yE = y ⬝ᵥ ⇑(b i) := fun i ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    funext v
    have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp v) hrepr.symm
    simpa only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hcoeff] using hv
  have hMy : M *ᵥ y = ∑ i : V, ((y ⬝ᵥ ⇑(b i)) * hM.eigenvalues i) • ⇑(b i) := by
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  rw [hMy, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- Helper: Parseval identity `x ⬝ᵥ x = ∑ i, (x ⬝ᵥ b i) ^ 2` for an orthonormal eigenbasis. -/
private theorem dotProduct_self_eq_sum_sq {M : Matrix V V ℝ} (hM : M.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ x = ∑ i : V, (x ⬝ᵥ ⇑(hM.eigenvectorBasis i)) ^ 2 := by
  let b := hM.eigenvectorBasis
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hparseval := b.sum_sq_inner_right xE
  have hnorm : ‖xE‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq, xE]
  rw [hnorm] at hparseval
  rw [← hparseval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : inner ℝ (b i) xE = x ⬝ᵥ ⇑(b i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner]

/-- In a `d`-regular graph on `|V| > 1` vertices, every vector `x` with `∑ v, x v = 0` satisfies
the one-sided Rayleigh bound `x ⬝ᵥ (A *ᵥ x) ≤ λ₂ * (x ⬝ᵥ x)`. -/
private theorem dotProduct_adjMatrix_le_secondAdjEigenvalue {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hV : 1 < Fintype.card V) {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ secondAdjEigenvalue G * (x ⬝ᵥ x) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, by omega⟩
  have hlam2_eq : secondAdjEigenvalue G = hA.eigenvalues₀ ⟨1, hV⟩ := by
    unfold secondAdjEigenvalue; exact dite_eq_left hV
  have heig_le_d : ∀ i : V, hA.eigenvalues i ≤ d := fun i ↦ by
    have hnorm1 := eigenvec_dot_self hA i
    have hle := dotProduct_adjMatrix_le hreg (⇑(hA.eigenvectorBasis i))
    rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hnorm1, mul_one, mul_one] at hle
    exact hle
  by_cases htop : (d : ℝ) ≤ hA.eigenvalues₀ ⟨1, hV⟩
  · have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v)
    calc x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)
        ≤ (d : ℝ) * (x ⬝ᵥ x) := dotProduct_adjMatrix_le hreg x
      _ ≤ secondAdjEigenvalue G * (x ⬝ᵥ x) := by
        rw [hlam2_eq]; exact mul_le_mul_of_nonneg_right htop hnn
  · push Not at htop
    have horth_one : ∀ i : V, i ≠ i₀ → (1 : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 0 := by
      intro i hi
      let k := e.symm i
      have hk_ge1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ k := by
        change 1 ≤ k.val
        by_contra h0
        have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hi (by rw [show i = e k from (e.apply_symm_apply i).symm, hk0])
      have hlt : hA.eigenvalues i < d := by
        have : hA.eigenvalues i = hA.eigenvalues₀ k := rfl
        rw [this]
        exact lt_of_le_of_lt (hA.eigenvalues₀_antitone hk_ge1) htop
      have hsym : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis i)) =
          (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ ⇑(hA.eigenvectorBasis i) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_adjMatrix.eq, dotProduct_comm]
      rw [hA.mulVec_eigenvectorBasis i, adjMatrix_mulVec_one hreg, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
      nlinarith
    have hx_i₀ : x ⬝ᵥ ⇑(hA.eigenvectorBasis i₀) = 0 := by
      have h1_ne : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) ≠ 0 := by
        have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
        simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        linarith
      have h1_sq := dotProduct_self_eq_sum_sq hA (1 : V → ℝ)
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [horth_one i hi, zero_pow two_ne_zero])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)] at h1_sq
      have hc₀_ne : (1 : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i₀) ≠ 0 := by
        intro hc0; rw [hc0, zero_pow two_ne_zero] at h1_sq; exact h1_ne h1_sq
      have h1_eq : (1 : V → ℝ) = ((1 : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i₀)) •
          ⇑(hA.eigenvectorBasis i₀) := by
        let b := hA.eigenvectorBasis
        let oneE : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
        have hrepr := b.sum_repr' oneE
        have hcoeff : ∀ i : V, inner ℝ (b i) oneE = (1 : V → ℝ) ⬝ᵥ ⇑(b i) := fun i ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        funext v
        have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp v) hrepr.symm
        simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          hcoeff] at hv
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [horth_one i hi, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hv
        simpa [oneE, Pi.smul_apply, smul_eq_mul] using hv
      have hx1 : x ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hx
      rw [h1_eq, dotProduct_smul, smul_eq_mul] at hx1
      exact (mul_eq_zero.mp hx1).resolve_left hc₀_ne
    rw [dotProduct_mulVec_eq_sum_eigenvalues hA, dotProduct_self_eq_sum_sq hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [hx_i₀]
    · have hk_ge1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ e.symm i := by
        change 1 ≤ (e.symm i).val
        by_contra h0
        have hk0 : e.symm i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hi (by rw [show i = e (e.symm i) from (e.apply_symm_apply i).symm, hk0])
      have hle : hA.eigenvalues i ≤ secondAdjEigenvalue G := by
        rw [hlam2_eq]; exact hA.eigenvalues₀_antitone hk_ge1
      rw [← sq, mul_comm (secondAdjEigenvalue G)]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- In a `d`-regular graph on `|V| > 1` vertices, any zero-sum vector `x` and vector `y` satisfy
`|x ⬝ᵥ (A *ᵥ y)| ≤ secondAbsAdjEigenvalue G * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)`. -/
private theorem abs_dotProduct_adjMatrix_le_secondAbs {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hV : 1 < Fintype.card V) {x y : V → ℝ} (hx : ∑ v : V, x v = 0) :
    |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)| ≤
      secondAbsAdjEigenvalue G * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, by omega⟩
  have hlam_eq : secondAbsAdjEigenvalue G =
      max |hA.eigenvalues₀ ⟨1, hV⟩| |hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩| := by
    unfold secondAbsAdjEigenvalue; exact dite_eq_left hV
  have hcs : ∀ (c : V → ℝ), (∀ i, |c i| ≤ secondAbsAdjEigenvalue G) →
      |∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * c i| ≤
        secondAbsAdjEigenvalue G * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
    intro c hc
    have htri : |∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * c i| ≤
        secondAbsAdjEigenvalue G *
          ∑ i : V, |x ⬝ᵥ ⇑(hA.eigenvectorBasis i)| * |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)| := by
      calc |∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * c i|
          ≤ ∑ i : V, |(x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * c i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : V, |c i| *
              (|x ⬝ᵥ ⇑(hA.eigenvectorBasis i)| * |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)|) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_mul]; ring
        _ ≤ ∑ i : V, secondAbsAdjEigenvalue G *
              (|x ⬝ᵥ ⇑(hA.eigenvectorBasis i)| * |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)|) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (by positivity)
        _ = _ := by rw [← Finset.mul_sum]
    have hsq_cs : (∑ i : V, |x ⬝ᵥ ⇑(hA.eigenvectorBasis i)| * |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)|) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      rw [dotProduct_self_eq_sum_sq hA x, dotProduct_self_eq_sum_sq hA y]
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ |x ⬝ᵥ ⇑(hA.eigenvectorBasis i)|) (fun i ↦ |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)|)
    have hnn_x : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v)
    have hnn_y : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (y v)
    have hsum_le : ∑ i : V, |x ⬝ᵥ ⇑(hA.eigenvectorBasis i)| * |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)| ≤
        Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
      rw [← Real.sqrt_mul hnn_x]
      exact Real.le_sqrt_of_sq_le hsq_cs
    calc |∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * c i|
        ≤ secondAbsAdjEigenvalue G *
            ∑ i : V, |x ⬝ᵥ ⇑(hA.eigenvectorBasis i)| * |y ⬝ᵥ ⇑(hA.eigenvectorBasis i)| := htri
      _ ≤ secondAbsAdjEigenvalue G * (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left hsum_le (secondAbsAdjEigenvalue_nonneg G)
      _ = _ := by ring
  have habs_le_d : ∀ i : V, |hA.eigenvalues i| ≤ d := fun i ↦ by
    have hnorm1 := eigenvec_dot_self hA i
    have hhi := dotProduct_adjMatrix_le hreg (⇑(hA.eigenvectorBasis i))
    have hlo := neg_le_dotProduct_adjMatrix hreg (⇑(hA.eigenvectorBasis i))
    rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hnorm1, mul_one, mul_one]
      at hhi hlo
    exact abs_le.mpr ⟨hlo, hhi⟩
  rw [dotProduct_mulVec_eq_sum_eigenvalues hA]
  by_cases htop : (d : ℝ) ≤ hA.eigenvalues₀ ⟨1, hV⟩
  · refine hcs hA.eigenvalues fun i ↦ (habs_le_d i).trans ?_
    rw [hlam_eq]
    exact le_trans (le_trans htop (le_abs_self _)) (le_max_left _ _)
  · push Not at htop
    have horth_one : ∀ i : V, i ≠ i₀ → (1 : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 0 := by
      intro i hi
      let k := e.symm i
      have hk_ge1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ k := by
        change 1 ≤ k.val
        by_contra h0
        have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hi (by rw [show i = e k from (e.apply_symm_apply i).symm, hk0])
      have hlt : hA.eigenvalues i < d :=
        lt_of_le_of_lt (hA.eigenvalues₀_antitone hk_ge1) htop
      have hsym : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis i)) =
          (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ ⇑(hA.eigenvectorBasis i) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_adjMatrix.eq, dotProduct_comm]
      rw [hA.mulVec_eigenvectorBasis i, adjMatrix_mulVec_one hreg, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
      nlinarith
    have hx_i₀ : x ⬝ᵥ ⇑(hA.eigenvectorBasis i₀) = 0 := by
      have h1_ne : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) ≠ 0 := by
        have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
        simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        linarith
      have h1_sq := dotProduct_self_eq_sum_sq hA (1 : V → ℝ)
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [horth_one i hi, zero_pow two_ne_zero])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)] at h1_sq
      have hc₀_ne : (1 : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i₀) ≠ 0 := by
        intro hc0; rw [hc0, zero_pow two_ne_zero] at h1_sq; exact h1_ne h1_sq
      have h1_eq : (1 : V → ℝ) = ((1 : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i₀)) •
          ⇑(hA.eigenvectorBasis i₀) := by
        let b := hA.eigenvectorBasis
        let oneE : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
        have hrepr := b.sum_repr' oneE
        have hcoeff : ∀ i : V, inner ℝ (b i) oneE = (1 : V → ℝ) ⬝ᵥ ⇑(b i) := fun i ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        funext v
        have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp v) hrepr.symm
        simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          hcoeff] at hv
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [horth_one i hi, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hv
        simpa [oneE, Pi.smul_apply, smul_eq_mul] using hv
      have hx1 : x ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hx
      rw [h1_eq, dotProduct_smul, smul_eq_mul] at hx1
      exact (mul_eq_zero.mp hx1).resolve_left hc₀_ne
    let c : V → ℝ := fun i ↦ if i = i₀ then 0 else hA.eigenvalues i
    have hsum_eq : ∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) *
          (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * hA.eigenvalues i =
        ∑ i : V, (x ⬝ᵥ ⇑(hA.eigenvectorBasis i)) *
          (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      split_ifs with hi
      · subst hi; simp [hx_i₀]
      · rfl
    rw [hsum_eq]
    refine hcs c fun i ↦ ?_
    dsimp only [c]
    split_ifs with hi
    · rw [abs_zero]; exact secondAbsAdjEigenvalue_nonneg G
    · have hk_ge1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ e.symm i := by
        change 1 ≤ (e.symm i).val
        by_contra h0
        have hk0 : e.symm i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hi (by rw [show i = e (e.symm i) from (e.apply_symm_apply i).symm, hk0])
      have hk_le : e.symm i ≤ ⟨Fintype.card V - 1, by omega⟩ := by
        change (e.symm i).val ≤ Fintype.card V - 1; omega
      have hhi := hA.eigenvalues₀_antitone hk_ge1
      have hlo := hA.eigenvalues₀_antitone hk_le
      have heig : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := rfl
      rw [hlam_eq, heig]
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩),
            le_max_right |hA.eigenvalues₀ ⟨1, hV⟩|
              |hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩|],
         by linarith [le_abs_self (hA.eigenvalues₀ ⟨1, hV⟩),
            le_max_left |hA.eigenvalues₀ ⟨1, hV⟩|
              |hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩|]⟩

/-- Helper: `#(G.interedges S T) = 1_S ⬝ᵥ (A *ᵥ 1_T)`. -/
private theorem card_interedges_eq_dotProduct_adjMatrix (S T : Finset V) :
    (#(G.interedges S T) : ℝ) =
      (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ fun v ↦ if v ∈ T then 1 else 0) := by
  simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply]
  have h1 : ∀ v : V, (if v ∈ S then (1 : ℝ) else 0) *
        (∑ u ∈ G.neighborFinset v, if u ∈ T then (1 : ℝ) else 0) =
      if v ∈ S then ((G.neighborFinset v).filter (· ∈ T)).card else 0 := fun v ↦ by
    split_ifs with hv
    · rw [one_mul, Finset.sum_boole]
    · simp
  simp_rw [h1]
  rw [← Nat.cast_sum]
  norm_cast
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [SimpleGraph.interedges, Rel.interedges]
  have hcard : #(S ×ˢ T |>.filter fun p ↦ G.Adj p.1 p.2) =
      ∑ v ∈ S, #((G.neighborFinset v).filter (· ∈ T)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
      fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun u hu ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v p.2).mpr
        (hp.2 ▸ hp.1.2), hp.1.1.2⟩
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
      exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hv, hu.2⟩, hu.1⟩, rfl⟩, rfl⟩
  exact hcard

/-- The two-sided Expander Mixing Lemma:
For any `d`-regular graph `G` on `n` vertices and subsets `S, T ⊆ V`,
`|e(S, T) - d |S| |T| / n| ≤ λ √(|S| |T|)`, where `λ = max(|λ₂|, |λ_n|)` is
`secondAbsAdjEigenvalue G` and `e(S, T) = #(G.interedges S T)`. -/
theorem expander_mixing_lemma {d : ℕ} (hreg : G.IsRegularOfDegree d) (S T : Finset V) :
    |(#(G.interedges S T) : ℝ) - (d : ℝ) * (#S : ℝ) * (#T : ℝ) / (Fintype.card V : ℝ)| ≤
      secondAbsAdjEigenvalue G * Real.sqrt ((#S : ℝ) * (#T : ℝ)) := by
  by_cases hV : 1 < Fintype.card V
  · have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    let indT : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
    let fS : V → ℝ := fun v ↦ indS v - (#S : ℝ) / Fintype.card V
    let fT : V → ℝ := fun v ↦ indT v - (#T : ℝ) / Fintype.card V
    have hsumS : ∑ v : V, indS v = #S := by simp [indS]
    have hsumT : ∑ v : V, indT v = #T := by simp [indT]
    have hfS_zero : ∑ v : V, fS v = 0 := by
      simp only [fS, Finset.sum_sub_distrib, hsumS, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp
      ring
    have hfT_zero : ∑ v : V, fT v = 0 := by
      simp only [fT, Finset.sum_sub_distrib, hsumT, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp
      ring
    have hdecomp : indS ⬝ᵥ (G.adjMatrix ℝ *ᵥ indT) -
        (d : ℝ) * (#S : ℝ) * (#T : ℝ) / (Fintype.card V : ℝ) = fS ⬝ᵥ (G.adjMatrix ℝ *ᵥ fT) := by
      have hindS : indS = fS + ((#S : ℝ) / Fintype.card V) • (1 : V → ℝ) := by
        funext v; simp [fS]
      have hindT : indT = fT + ((#T : ℝ) / Fintype.card V) • (1 : V → ℝ) := by
        funext v; simp [fT]
      conv_lhs => rw [hindS, hindT]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, adjMatrix_mulVec_one hreg,
        add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      have h1fT : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fT) = 0 := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_adjMatrix.eq,
          adjMatrix_mulVec_one hreg, dotProduct_comm, dotProduct_smul, smul_eq_mul]
        have : fT ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hfT_zero
        rw [this, mul_zero]
      have hfS1 : fS ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hfS_zero
      have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by
        simp [dotProduct]
      rw [h1fT, hfS1, h11]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
      field_simp
      ring
    have hfS_sq : fS ⬝ᵥ fS ≤ (#S : ℝ) := by
      have : fS ⬝ᵥ fS = (#S : ℝ) - (#S : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
        simp only [dotProduct, fS]
        have hsq : ∀ v : V, (indS v - (#S : ℝ) / Fintype.card V) *
            (indS v - (#S : ℝ) / Fintype.card V) =
            indS v - 2 * ((#S : ℝ) / Fintype.card V) * indS v +
            ((#S : ℝ) / Fintype.card V) ^ 2 := fun v ↦ by
          dsimp only [indS]; split_ifs <;> ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
        ring
      rw [this]
      have : 0 ≤ (#S : ℝ) ^ 2 / (Fintype.card V : ℝ) := by positivity
      linarith
    have hfT_sq : fT ⬝ᵥ fT ≤ (#T : ℝ) := by
      have : fT ⬝ᵥ fT = (#T : ℝ) - (#T : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
        simp only [dotProduct, fT]
        have hsq : ∀ v : V, (indT v - (#T : ℝ) / Fintype.card V) *
            (indT v - (#T : ℝ) / Fintype.card V) =
            indT v - 2 * ((#T : ℝ) / Fintype.card V) * indT v +
            ((#T : ℝ) / Fintype.card V) ^ 2 := fun v ↦ by
          dsimp only [indT]; split_ifs <;> ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsumT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
        ring
      rw [this]
      have : 0 ≤ (#T : ℝ) ^ 2 / (Fintype.card V : ℝ) := by positivity
      linarith
    rw [card_interedges_eq_dotProduct_adjMatrix, hdecomp]
    calc |fS ⬝ᵥ (G.adjMatrix ℝ *ᵥ fT)|
        ≤ secondAbsAdjEigenvalue G * Real.sqrt (fS ⬝ᵥ fS) * Real.sqrt (fT ⬝ᵥ fT) :=
          abs_dotProduct_adjMatrix_le_secondAbs hreg hV hfS_zero
      _ ≤ secondAbsAdjEigenvalue G * Real.sqrt (#S : ℝ) * Real.sqrt (#T : ℝ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfS_sq) (secondAbsAdjEigenvalue_nonneg G))
            (Real.sqrt_le_sqrt hfT_sq) (Real.sqrt_nonneg _)
            (mul_nonneg (secondAbsAdjEigenvalue_nonneg G) (Real.sqrt_nonneg _))
      _ = secondAbsAdjEigenvalue G * Real.sqrt ((#S : ℝ) * (#T : ℝ)) := by
          rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
  · -- Degenerate case `|V| ≤ 1`: no edges exist, so `d = 0` and both sides are `0`.
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hinter0 : #(G.interedges S T) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hadj := (G.mem_interedges_iff.mp hp).2.2
      exact G.ne_of_adj hadj (Subsingleton.elim p.1 p.2)
    rw [hinter0, Nat.cast_zero]
    rcases isEmpty_or_nonempty V with hE | hv0
    · simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero, sub_zero, abs_zero]
      exact mul_nonneg (secondAbsAdjEigenvalue_nonneg G) (by positivity)
    · obtain ⟨v₀⟩ := hv0
      have hd0 : d = 0 := by
        have hv := hreg v₀
        have hdeg0 : G.degree v₀ = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro u hu
          exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v₀ u).mp hu) (Subsingleton.elim v₀ u)
        omega
      simp only [hd0, Nat.cast_zero, zero_mul, zero_div, sub_zero, abs_zero]
      exact mul_nonneg (secondAbsAdjEigenvalue_nonneg G) (Real.sqrt_nonneg _)

/-- One-sided edge expansion from the second-largest adjacency eigenvalue `λ₂`:
in a `d`-regular graph on `n > 1` vertices, every subset `S ⊆ V` satisfies
`((d - λ₂) / n) * |S| * |Sᶜ| ≤ e(S, Sᶜ)`. -/
theorem card_interedges_compl_ge {d : ℕ} (hreg : G.IsRegularOfDegree d) (hV : 1 < Fintype.card V)
    (S : Finset V) :
    ((d : ℝ) - secondAdjEigenvalue G) * (#S : ℝ) * (#Sᶜ : ℝ) / (Fintype.card V : ℝ) ≤
      (#(G.interedges S Sᶜ) : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  let fS : V → ℝ := fun v ↦ indS v - (#S : ℝ) / Fintype.card V
  have hsumS : ∑ v : V, indS v = #S := by simp [indS]
  have hfS_zero : ∑ v : V, fS v = 0 := by
    simp only [fS, Finset.sum_sub_distrib, hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hfS_sq : fS ⬝ᵥ fS = (#S : ℝ) * (#Sᶜ : ℝ) / (Fintype.card V : ℝ) := by
    have hcompl : (#Sᶜ : ℝ) = Fintype.card V - #S := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, Finset.card_compl_add_card]
    rw [hcompl]
    simp only [dotProduct, fS]
    have hsq : ∀ v : V, (indS v - (#S : ℝ) / Fintype.card V) *
        (indS v - (#S : ℝ) / Fintype.card V) =
        indS v - 2 * ((#S : ℝ) / Fintype.card V) * indS v +
        ((#S : ℝ) / Fintype.card V) ^ 2 := fun v ↦ by
      dsimp only [indS]; split_ifs <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have he_sum : (#(G.interedges S S) : ℝ) + (#(G.interedges S Sᶜ) : ℝ) = (d : ℝ) * (#S : ℝ) := by
    have h1 : #(G.interedges S S) + #(G.interedges S Sᶜ) = d * #S := by
      have hdisj : Disjoint (G.interedges S S) (G.interedges S Sᶜ) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_compl.mp (G.mem_interedges_iff.mp hp2).2.1)
          (G.mem_interedges_iff.mp hp1).2.1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : G.interedges S S ∪ G.interedges S Sᶜ = G.interedges S Finset.univ := by
        ext p; simp [G.mem_interedges_iff]; tauto
      rw [hunion]
      have hcard : #(G.interedges S Finset.univ) = ∑ v ∈ S, G.degree v := by
        rw [SimpleGraph.interedges, Rel.interedges]
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
          fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun u hu ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact (SimpleGraph.mem_neighborFinset G v p.2).mpr (hp.2 ▸ hp.1.2)
        · simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ u⟩,
              (SimpleGraph.mem_neighborFinset G v u).mp hu⟩, rfl⟩, rfl⟩
      rw [hcard, Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast h1
  have hind_dot : indS ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) =
      (d : ℝ) * (#S : ℝ) ^ 2 / (Fintype.card V : ℝ) + fS ⬝ᵥ (G.adjMatrix ℝ *ᵥ fS) := by
    have hindS : indS = fS + ((#S : ℝ) / Fintype.card V) • (1 : V → ℝ) := by
      funext v; simp [fS]
    conv_lhs => rw [hindS]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, adjMatrix_mulVec_one hreg,
      add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    have h1fS : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fS) = 0 := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_adjMatrix.eq,
        adjMatrix_mulVec_one hreg, dotProduct_comm, dotProduct_smul, smul_eq_mul]
      have : fS ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hfS_zero
      rw [this, mul_zero]
    have hfS1 : fS ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hfS_zero
    have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by simp [dotProduct]
    rw [h1fS, hfS1, h11]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    field_simp
    ring
  have hcut : (#(G.interedges S Sᶜ) : ℝ) =
      (d : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ) / (Fintype.card V : ℝ) - fS ⬝ᵥ (G.adjMatrix ℝ *ᵥ fS) := by
    have hSS := card_interedges_eq_dotProduct_adjMatrix (G := G) S S
    have hcompl : (#Sᶜ : ℝ) = Fintype.card V - #S := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, Finset.card_compl_add_card]
    rw [hcompl]
    have hlin : (#(G.interedges S Sᶜ) : ℝ) =
        (d : ℝ) * (#S : ℝ) - indS ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) := by
      linarith [he_sum, hSS]
    rw [hlin, hind_dot]
    field_simp
    ring
  have hray := dotProduct_adjMatrix_le_secondAdjEigenvalue hreg hV hfS_zero
  rw [hfS_sq] at hray
  rw [hcut]
  have halg : ((d : ℝ) - secondAdjEigenvalue G) * (#S : ℝ) * (#Sᶜ : ℝ) / (Fintype.card V : ℝ) =
      (d : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ) / (Fintype.card V : ℝ) -
      secondAdjEigenvalue G * ((#S : ℝ) * (#Sᶜ : ℝ) / (Fintype.card V : ℝ)) := by
    field_simp
  linarith

end SpectralRegular

/-! ### 2. Eigenvalue Matrix-Tree Theorem -/

section MatrixTreeSpectrum

/-- Algebraic determinant identity: for any graph `G` on `Fin n` (`n > 0`),
`det (G.lapMatrix ℝ + (1 / n) • J) = n * det (reduced Laplacian)`. -/
private theorem det_lapMatrix_add_inv_ones {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (G.lapMatrix ℝ + (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).det =
      (n : ℝ) * ((G.lapMatrix ℝ).submatrix
        (Subtype.val : {v : Fin n // v ≠ ⟨0, hn⟩} → Fin n) Subtype.val).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  set L := G.lapMatrix ℝ
  set J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  set M := L + ((m + 1 : ℕ) : ℝ)⁻¹ • J
  have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  -- Helper: column sums and row sums of `L` are `0`.
  have hL_rowsum : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), L i j = 0 := fun i ↦ by
    have := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hL_colsum : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), L i j = 0 := fun j ↦ by
    have hsym : ∀ i : Fin (m + 1), L i j = L j i := fun i ↦
      congrFun (congrFun (G.isSymm_lapMatrix (R := ℝ)).eq j) i
    simp_rw [hsym]
    exact hL_rowsum j
  -- Step 1: Add all rows into row 0 → row 0 becomes all 1s.
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M.updateRow 0 (fun _ ↦ 1)
  have hM₁_det : M₁.det = M.det := by
    have hsum_row : (∑ k : Fin (m + 1), (1 : ℝ) • M k) = fun _ ↦ (1 : ℝ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, M, Matrix.add_apply,
        Matrix.smul_apply, J, Matrix.of_apply, Finset.sum_add_distrib, hL_colsum j, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact mul_inv_cancel₀ hn_ne
    have h := Matrix.det_updateRow_sum M 0 (fun _ ↦ (1 : ℝ))
    rw [hsum_row, one_smul] at h
    exact h
  -- Step 2: Subtract `1 / (m + 1)` times row 0 from every row `i ≠ 0`.
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else L i j
  have hM₂_det : M₂.det = M₁.det := by
    -- Express `M₂ = E * M₁` where `E` is unit lower-triangular with `-1/(m+1)` in col 0.
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i k ↦
        if i = k then 1 else if k = 0 then -(((m + 1 : ℕ) : ℝ)⁻¹) else 0
    have hE_tri : E.IsLowerTriangular := by
      intro i k hik
      change i < k at hik
      have hne : i ≠ k := ne_of_lt hik
      have hk0 : k ≠ 0 := by intro hk; rw [hk] at hik; exact Nat.not_lt_zero _ hik
      simp [E, hne, hk0]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular E hE_tri]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [E]
    have hEM₁ : E * M₁ = M₂ := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single 0]
        · simp [E, M₁, M₂]
        · intro k _ hk; simp [E, hk, hk.symm]
        · simp
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), E i k * M₁ k j = M₁ i j := by
          rw [Finset.sum_eq_single i]
          · simp [E]
          · intro k hk hki
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            simp [E, Ne.symm hki, hk0]
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hnot
        rw [hrest]
        simp [E, hi, M₁, M₂, M, J]
    rw [← hEM₁, Matrix.det_mul, hE_det, one_mul]
  -- Step 3: Add all columns into column 0 → column 0 becomes `(m+1, 0, ..., 0)`.
  let M₃ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    M₂.updateCol 0 (fun i ↦ if i = 0 then ((m + 1 : ℕ) : ℝ) else 0)
  have hM₃_det : M₃.det = M₂.det := by
    have hsum_col : (fun k ↦ ∑ i : Fin (m + 1), (1 : ℝ) • M₂ k i) =
        fun i ↦ if i = 0 then ((m + 1 : ℕ) : ℝ) else 0 := by
      funext k
      by_cases hk : k = 0
      · subst hk
        simp [M₂]
      · simp only [hk, ↓reduceIte, M₂, Matrix.of_apply, smul_eq_mul, one_mul]
        exact hL_rowsum k
    have h := Matrix.det_updateCol_sum M₂ 0 (fun _ ↦ (1 : ℝ))
    rw [hsum_col, one_smul] at h
    exact h
  -- Step 4: Expand `M₃.det` along column 0.
  have hM₃_expand : M₃.det = ((m + 1 : ℕ) : ℝ) * (L.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero M₃]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have h00 : M₃ 0 0 = ((m + 1 : ℕ) : ℝ) := by simp [M₃]
      have hsub : M₃.submatrix Fin.succ Fin.succ = L.submatrix Fin.succ Fin.succ := by
        ext i j
        simp [M₃, M₂, Fin.succ_ne_zero]
      rw [h00, hsub]
    · intro i _ hi
      have hi0 : M₃ i 0 = 0 := by simp [M₃, hi]
      rw [hi0, mul_zero, zero_mul]
    · simp
  -- Step 5: Reindex `Fin.succ` to `{v : Fin (m + 1) // v ≠ 0}`.
  let e : Fin m ≃ {v : Fin (m + 1) // v ≠ ⟨0, hn⟩} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun v ↦ ⟨v.1.val - 1, by
        have hne : v.1.val ≠ 0 := fun h ↦ v.2 (Fin.ext h)
        omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have hne : v.1.val ≠ 0 := fun h ↦ v.2 (Fin.ext h)
        simp only [Fin.val_succ]; omega)) }
  have hreindex : (L.submatrix Fin.succ Fin.succ).det =
      (L.submatrix (Subtype.val : {v : Fin (m + 1) // v ≠ ⟨0, hn⟩} → Fin (m + 1))
        Subtype.val).det := by
    have hsub : L.submatrix Fin.succ Fin.succ =
        (L.submatrix (Subtype.val : {v : Fin (m + 1) // v ≠ ⟨0, hn⟩} → Fin (m + 1))
          Subtype.val).submatrix e e := by
      ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [← hM₁_det, ← hM₂_det, ← hM₃_det, hM₃_expand, hreindex]

/-- Spectral determinant identity: for any graph `G` on `Fin n` (`n > 0`),
`det (G.lapMatrix ℝ + (1 / n) • J) = ∏_{i > 0} ascLapEigenvalue G i`. -/
private theorem det_lapMatrix_add_inv_ones_eq_prod {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (G.lapMatrix ℝ + (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).det =
      ∏ i : {i : Fin n // 0 < i.val}, ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) := by
  let L := G.lapMatrix ℝ
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let hL := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let kLast : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by simp [hn]⟩
  let jLast : Fin n := e kLast
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_dot : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = (n : ℝ) := by simp [dotProduct]
  have hJ_mulVec : ∀ x : Fin n → ℝ, ((n : ℝ)⁻¹ • J) *ᵥ x =
      ((n : ℝ)⁻¹ * (x ⬝ᵥ (1 : Fin n → ℝ))) • (1 : Fin n → ℝ) := fun x ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, J, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, ← Finset.mul_sum]
  -- Every Laplacian eigenvalue is nonnegative, and the smallest one is `0`.
  have heig_nonneg : ∀ i : Fin n, 0 ≤ hL.eigenvalues i := fun i ↦ by
    have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (⇑(hL.eigenvectorBasis i))
    have hnorm1 := eigenvec_dot_self hL i
    rw [star_trivial, hL.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hnorm1,
      mul_one] at hpsd
    exact hpsd
  have hmin_zero : hL.eigenvalues jLast = 0 := by
    have hle0 : hL.eigenvalues jLast ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hjLast_eq : hL.eigenvalues jLast = hL.eigenvalues₀ kLast := by
        simp [Matrix.IsHermitian.eigenvalues, jLast, e]
      have hall : ∀ i : Fin n, 0 < hL.eigenvalues i := fun i ↦ by
        have hk : e.symm i ≤ kLast := by
          change (e.symm i).val ≤ Fintype.card (Fin n) - 1; omega
        rw [hjLast_eq] at hpos
        exact lt_of_lt_of_le hpos (hL.eigenvalues₀_antitone hk)
      have h0 : (1 : Fin n → ℝ) ⬝ᵥ (L *ᵥ (1 : Fin n → ℝ)) = 0 := by
        rw [G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_zero]
      rw [dotProduct_mulVec_eq_sum_eigenvalues hL] at h0
      have hsq := dotProduct_self_eq_sum_sq hL (1 : Fin n → ℝ)
      rw [h1_dot] at hsq
      have hex : ∃ i : Fin n, ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis i)) ^ 2 > 0 := by
        by_contra! hzero
        have : ∑ i : Fin n, ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis i)) ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ hzero i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hterm_pos : 0 < ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis i₀)) *
          ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis i₀)) * hL.eigenvalues i₀ := by
        rw [← sq]; exact mul_pos hi₀ (hall i₀)
      have hge := Finset.single_le_sum (f := fun i : Fin n ↦
          ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis i)) *
          ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis i)) * hL.eigenvalues i)
        (fun i _ ↦ by rw [← sq]; exact mul_nonneg (sq_nonneg _) (heig_nonneg i))
        (Finset.mem_univ i₀)
      linarith
    exact le_antisymm hle0 (heig_nonneg jLast)
  -- Relate `∏_{j ≠ jLast} hL.eigenvalues j` to `∏_{i > 0} ascLapEigenvalue G i`.
  have hprod_eq : ∏ j ∈ Finset.univ.erase jLast, hL.eigenvalues j =
      ∏ i : {i : Fin n // 0 < i.val}, ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) := by
    refine Finset.prod_bij
      (fun j hj ↦ ⟨⟨Fintype.card (Fin n) - 1 - (e.symm j).val, by
        have := (e.symm j).isLt; simp only [Fintype.card_fin] at this ⊢; omega⟩, by
        have hne : e.symm j ≠ kLast := fun h ↦
          (Finset.mem_erase.mp hj).1
            (by rw [show j = e (e.symm j) from (e.apply_symm_apply j).symm, h])
        have hlt : (e.symm j).val < Fintype.card (Fin n) - 1 := by
          have := (e.symm j).isLt
          have : (e.symm j).val ≠ Fintype.card (Fin n) - 1 := fun hval ↦ hne (Fin.ext hval)
          omega
        change 0 < Fintype.card (Fin n) - 1 - (e.symm j).val
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have hv : Fintype.card (Fin n) - 1 - (e.symm j₁).val =
            Fintype.card (Fin n) - 1 - (e.symm j₂).val :=
          congrArg (fun x : {i : Fin n // 0 < i.val} ↦ x.1.val) h
        have hlt1 := (e.symm j₁).isLt
        have hlt2 := (e.symm j₂).isLt
        have heq : e.symm j₁ = e.symm j₂ := Fin.ext (by omega)
        exact e.symm.injective heq)
      (fun i _ ↦ by
        let k : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1 - i.1.val, by
          have := i.1.isLt; simp only [Fintype.card_fin] at this ⊢; omega⟩
        refine ⟨e k, Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩, ?_⟩
        · have hk := e.injective heq
          have hval : Fintype.card (Fin n) - 1 - i.1.val = Fintype.card (Fin n) - 1 :=
            congrArg Fin.val hk
          have hi_pos := i.2
          have hi_lt := i.1.isLt
          simp only [Fintype.card_fin] at hval
          omega
        · apply Subtype.ext; apply Fin.ext
          simp only [Equiv.symm_apply_apply, k]
          have hi_lt := i.1.isLt
          simp only [Fintype.card_fin] at hi_lt ⊢
          omega)
      (fun j _ ↦ by
        unfold ascLapEigenvalue
        change hL.eigenvalues₀ (e.symm j) = _
        congr 1; apply Fin.ext
        have hlt := (e.symm j).isLt
        simp only [Fin.val_cast]
        omega)
  -- Case split on whether another eigenvalue besides `jLast` vanishes.
  by_cases hzero : ∃ j ∈ Finset.univ.erase jLast, hL.eigenvalues j = 0
  · obtain ⟨j₁, hj₁_mem, hj₁_zero⟩ := hzero
    have hrhs : ∏ i : {i : Fin n // 0 < i.val},
        ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) = 0 := by
      rw [← hprod_eq]
      exact Finset.prod_eq_zero hj₁_mem hj₁_zero
    rw [hrhs]
    -- Construct a nonzero vector in `span{b jLast, b j₁}` orthogonal to `1`!
    let v₀ : Fin n → ℝ := ⇑(hL.eigenvectorBasis jLast)
    let v₁ : Fin n → ℝ := ⇑(hL.eigenvectorBasis j₁)
    let c₀ : ℝ := v₀ ⬝ᵥ (1 : Fin n → ℝ)
    let c₁ : ℝ := v₁ ⬝ᵥ (1 : Fin n → ℝ)
    have hjne : jLast ≠ j₁ := (Finset.mem_erase.mp hj₁_mem).1.symm
    have hv01 : v₀ ⬝ᵥ v₁ = 0 := eigenvec_dot_eq_zero hL hjne
    have hv00 : v₀ ⬝ᵥ v₀ = 1 := eigenvec_dot_self hL jLast
    have hv11 : v₁ ⬝ᵥ v₁ = 1 := eigenvec_dot_self hL j₁
    have hex_ker : ∃ x : Fin n → ℝ, x ≠ 0 ∧ (L + (n : ℝ)⁻¹ • J) *ᵥ x = 0 := by
      by_cases hc₀ : c₀ = 0
      · refine ⟨v₀, fun h0 ↦ by rw [h0, zero_dotProduct] at hv00; norm_num at hv00, ?_⟩
        rw [Matrix.add_mulVec, hL.mulVec_eigenvectorBasis jLast, hmin_zero, zero_smul, zero_add,
          hJ_mulVec, show v₀ ⬝ᵥ (1 : Fin n → ℝ) = 0 from hc₀, mul_zero, zero_smul]
      · let x : Fin n → ℝ := c₁ • v₀ - c₀ • v₁
        have hx_orth : x ⬝ᵥ (1 : Fin n → ℝ) = 0 := by
          simp only [x, sub_dotProduct, smul_dotProduct, smul_eq_mul, c₀, c₁]
          ring
        have hx_kerL : L *ᵥ x = 0 := by
          simp only [x, L, Matrix.mulVec_sub, Matrix.mulVec_smul, v₀, v₁,
            hL.mulVec_eigenvectorBasis jLast, hL.mulVec_eigenvectorBasis j₁, hmin_zero, hj₁_zero,
            zero_smul, smul_zero, sub_self]
        refine ⟨x, fun hx0 ↦ ?_, ?_⟩
        · have hdot1 : x ⬝ᵥ v₁ = 0 := by rw [hx0, zero_dotProduct]
          simp only [x, sub_dotProduct, smul_dotProduct, smul_eq_mul, hv11, hv01, mul_zero,
            mul_one, zero_sub, neg_eq_zero] at hdot1
          exact hc₀ hdot1
        · rw [Matrix.add_mulVec, hx_kerL, hJ_mulVec, hx_orth, mul_zero, zero_smul, add_zero]
    obtain ⟨x, hx_ne, hx_kerM⟩ := hex_ker
    obtain ⟨k, hk⟩ : ∃ k : Fin n, x k ≠ 0 := Function.ne_iff.mp hx_ne
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hx_kerM
      (mem_nonZeroDivisors_of_ne_zero hk)
  · push Not at hzero
    -- All eigenvalues except `jLast` are nonzero, so `b jLast = ± (1 / √n) • 1`!
    have horth : ∀ j : Fin n, j ≠ jLast → (1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis j) = 0 := by
      intro j hj
      have hj_ne : hL.eigenvalues j ≠ 0 := hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have hsym : (1 : Fin n → ℝ) ⬝ᵥ (L *ᵥ ⇑(hL.eigenvectorBasis j)) =
          (L *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ ⇑(hL.eigenvectorBasis j) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq,
          dotProduct_comm]
      rw [hL.mulVec_eigenvectorBasis j, G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_smul,
        zero_dotProduct, smul_eq_mul] at hsym
      exact (mul_eq_zero.mp hsym).resolve_left hj_ne
    have h1_sq : ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis jLast)) ^ 2 = n := by
      have hsq := dotProduct_self_eq_sum_sq hL (1 : Fin n → ℝ)
      rw [h1_dot, Finset.sum_eq_single jLast
        (fun j _ hj ↦ by rw [horth j hj, zero_pow two_ne_zero])
        (fun h ↦ absurd (Finset.mem_univ jLast) h)] at hsq
      exact hsq.symm
    have h1_eq : (1 : Fin n → ℝ) = ((1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis jLast)) •
        ⇑(hL.eigenvectorBasis jLast) := by
      let b := hL.eigenvectorBasis
      let oneE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Fin n → ℝ)
      have hrepr := b.sum_repr' oneE
      have hcoeff : ∀ i : Fin n, inner ℝ (b i) oneE = (1 : Fin n → ℝ) ⬝ᵥ ⇑(b i) := fun i ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      funext v
      have hv := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp v) hrepr.symm
      simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hcoeff] at hv
      rw [Finset.sum_eq_single jLast (fun i _ hi ↦ by rw [horth i hi, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ jLast) h)] at hv
      simpa [oneE, Pi.smul_apply, smul_eq_mul] using hv
    -- Show `Uᵀ * (L + (1/n)•J) * U = diagonal d` with `d jLast = 1` and `d j = hL.eigenvalues j`.
    let U : Matrix (Fin n) (Fin n) ℝ := hL.eigenvectorUnitary
    let dvec : Fin n → ℝ := fun j ↦ if j = jLast then 1 else hL.eigenvalues j
    have hdiag : Uᵀ * (L + (n : ℝ)⁻¹ • J) * U = Matrix.diagonal dvec := by
      have hmul_col : ∀ j : Fin n, (L + (n : ℝ)⁻¹ • J) *ᵥ ⇑(hL.eigenvectorBasis j) =
          dvec j • ⇑(hL.eigenvectorBasis j) := fun j ↦ by
        rw [Matrix.add_mulVec, hL.mulVec_eigenvectorBasis j, hJ_mulVec]
        dsimp only [dvec]
        by_cases hj : j = jLast
        · subst hj
          rw [ite_eq_left rfl, hmin_zero, zero_smul, zero_add]
          conv_lhs => arg 2; rw [h1_eq]
          rw [smul_smul, dotProduct_comm, mul_assoc, ← sq, h1_sq, inv_mul_cancel₀ hn_pos.ne']
        · rw [ite_eq_right hj, dotProduct_comm, horth j hj, mul_zero, zero_smul, add_zero]
      ext i j
      have hcol : (Uᵀ * (L + (n : ℝ)⁻¹ • J) * U) *ᵥ Pi.single j 1 =
          Matrix.diagonal dvec *ᵥ Pi.single j 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hUj : U *ᵥ Pi.single j (1 : ℝ) = ⇑(hL.eigenvectorBasis j) :=
          hL.eigenvectorUnitary_mulVec j
        have hUT : Uᵀ *ᵥ ⇑(hL.eigenvectorBasis j) = Pi.single j (1 : ℝ) := by
          simpa [U, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            hL.star_eigenvectorUnitary_mulVec j
        rw [hUj, hmul_col j, Matrix.mulVec_smul, hUT, Matrix.diagonal_mulVec_single, mul_one]
        ext t
        by_cases ht : t = j <;> simp [ht]
      have hij := congrFun hcol i
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hij
    have hUdet : (Uᵀ * U).det = 1 := by
      have h := hL.eigenvectorUnitary.2.1
      change Uᵀ * U = 1 at h
      rw [h, Matrix.det_one]
    have hdet_eq : (L + (n : ℝ)⁻¹ • J).det = (Matrix.diagonal dvec).det := by
      have h1 : (Uᵀ * (L + (n : ℝ)⁻¹ • J) * U).det =
          (L + (n : ℝ)⁻¹ • J).det * (Uᵀ * U).det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
      rw [← hdiag, h1, hUdet, mul_one]
    rw [hdet_eq, Matrix.det_diagonal, ← hprod_eq]
    rw [← Finset.mul_prod_erase Finset.univ dvec (Finset.mem_univ jLast)]
    have hd0 : dvec jLast = 1 := ite_eq_left rfl
    rw [hd0, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact ite_eq_right (Finset.mem_erase.mp hj).1

/-- Eigenvalue Matrix-Tree Theorem:
For any finite simple graph `G` on `Fin n` (`n > 0`), the number of spanning trees `τ(G)` satisfies
`n * τ(G) = ∏_{i = 1}^{n - 1} μ_i`, where `0 = μ_0 ≤ μ_1 ≤ … ≤ μ_{n - 1}` are the eigenvalues of
the Laplacian `G.lapMatrix ℝ`. -/
theorem matrix_tree_eigenvalue_formula {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (n : ℝ) * (Nat.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} : ℝ) =
      ∏ i : {i : Fin n // 0 < i.val}, ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) := by
  rw [← SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree' (G := G) ℝ ⟨0, hn⟩,
    ← det_lapMatrix_add_inv_ones hn G, det_lapMatrix_add_inv_ones_eq_prod hn G]

/-- Every positive-index Laplacian eigenvalue of a `d`-regular graph satisfies `d - λ₂ ≤ μ_i`. -/
theorem sub_secondAdjEigenvalue_le_ascLapEigenvalue {n d : ℕ} (hn : 1 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d)
    (i : {i : Fin n // 0 < i.val}) :
    (d : ℝ) - secondAdjEigenvalue G ≤ ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) := by
  let hL := G.isHermitian_lapMatrix ℝ
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hL_eq : G.lapMatrix ℝ = (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - G.adjMatrix ℝ := by
    rw [SimpleGraph.lapMatrix, hreg.degMatrix_eq ℝ]
    ext a b
    rcases eq_or_ne a b with rfl | h
    · simp [Matrix.natCast_apply]
    · simp [Matrix.natCast_apply, h]
  have hpsd_eig : 0 ≤ ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) := by
    unfold ascLapEigenvalue
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let j := e ⟨Fintype.card (Fin n) - 1 - i.1.val, by omega⟩
    have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (⇑(hL.eigenvectorBasis j))
    have hnorm1 := eigenvec_dot_self hL j
    rw [star_trivial, hL.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hnorm1,
      mul_one] at hpsd
    simpa [Matrix.IsHermitian.eigenvalues, j, e] using hpsd
  by_cases hgap : (d : ℝ) ≤ secondAdjEigenvalue G
  · linarith
  · push Not at hgap
    -- Since `λ₂ < d`, `ker L = span {1}` so every non-bottom eigenvector `v` of `L` is ⊥ to `1`!
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1 - i.1.val, by omega⟩
    let j : Fin n := e k
    have hμ_eq : ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) = hL.eigenvalues j := by
      simp [ascLapEigenvalue, Matrix.IsHermitian.eigenvalues, j, k, e]
    rw [hμ_eq]
    have hker_one : ∀ x : Fin n → ℝ, ∑ v : Fin n, x v = 0 →
        ((d : ℝ) - secondAdjEigenvalue G) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
      intro x hx
      rw [hL_eq, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hray := dotProduct_adjMatrix_le_secondAdjEigenvalue hreg (by simpa using hn) hx
      linarith
    have hμ_pos : 0 < hL.eigenvalues j := by
      by_contra h0
      have hμ0 : hL.eigenvalues j = 0 := le_antisymm (not_lt.mp h0) (hμ_eq ▸ hpsd_eig)
      -- Then both `j` and `jLast` have eigenvalue `0`!
      let kLast : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by simp; omega⟩
      let jLast : Fin n := e kLast
      have hne : j ≠ jLast := by
        intro heq
        have hk := e.injective heq
        have hval : Fintype.card (Fin n) - 1 - i.1.val = Fintype.card (Fin n) - 1 :=
          congrArg Fin.val hk
        have := i.2
        have := i.1.isLt
        omega
      have hlast0 : hL.eigenvalues jLast = 0 := by
        have hle : hL.eigenvalues jLast ≤ hL.eigenvalues j := by
          simp only [Matrix.IsHermitian.eigenvalues, jLast, j, e, Equiv.symm_apply_apply]
          exact hL.eigenvalues₀_antitone (by change k.val ≤ kLast.val; simp [k, kLast])
        have hge : 0 ≤ hL.eigenvalues jLast := by
          have hpsd :=
            (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (⇑(hL.eigenvectorBasis jLast))
          have hnorm1 := eigenvec_dot_self hL jLast
          rw [star_trivial, hL.mulVec_eigenvectorBasis jLast, dotProduct_smul, smul_eq_mul,
            hnorm1, mul_one] at hpsd
          exact hpsd
        linarith
      -- Find a nonzero vector `x ∈ span{b j, b jLast}` orthogonal to `1`.
      let v₀ : Fin n → ℝ := ⇑(hL.eigenvectorBasis j)
      let v₁ : Fin n → ℝ := ⇑(hL.eigenvectorBasis jLast)
      let c₀ : ℝ := ∑ u, v₀ u
      let c₁ : ℝ := ∑ u, v₁ u
      have hv00 : v₀ ⬝ᵥ v₀ = 1 := eigenvec_dot_self hL j
      have hv11 : v₁ ⬝ᵥ v₁ = 1 := eigenvec_dot_self hL jLast
      have hv01 : v₀ ⬝ᵥ v₁ = 0 := eigenvec_dot_eq_zero hL hne
      by_cases hc0 : c₀ = 0
      · have hpos := hker_one v₀ hc0
        rw [hv00, mul_one, hL.mulVec_eigenvectorBasis j, hμ0, zero_smul, dotProduct_zero] at hpos
        linarith
      · let x : Fin n → ℝ := c₁ • v₀ - c₀ • v₁
        have hx_sum : ∑ u : Fin n, x u = 0 := by
          simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, c₀, c₁]
          ring
        have hx_dot : x ⬝ᵥ x = c₁ ^ 2 + c₀ ^ 2 := by
          simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hv00, hv11, hv01, dotProduct_comm v₁ v₀]
          ring
        have hx_pos : 0 < x ⬝ᵥ x := by rw [hx_dot]; nlinarith [sq_pos_of_ne_zero hc0]
        have hx_ker : G.lapMatrix ℝ *ᵥ x = 0 := by
          simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, v₀, v₁,
            hL.mulVec_eigenvectorBasis j, hL.mulVec_eigenvectorBasis jLast, hμ0, hlast0,
            zero_smul, smul_zero, sub_self]
        have hbound := hker_one x hx_sum
        rw [hx_ker, dotProduct_zero] at hbound
        nlinarith
    have horth : ∑ u : Fin n, ⇑(hL.eigenvectorBasis j) u = 0 := by
      have hsym : (1 : Fin n → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ ⇑(hL.eigenvectorBasis j)) =
          (G.lapMatrix ℝ *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ ⇑(hL.eigenvectorBasis j) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq,
          dotProduct_comm]
      rw [hL.mulVec_eigenvectorBasis j, G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_smul,
        zero_dotProduct, smul_eq_mul] at hsym
      have hdot0 : (1 : Fin n → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis j) = 0 :=
        (mul_eq_zero.mp hsym).resolve_left hμ_pos.ne'
      simpa [dotProduct] using hdot0
    have hnorm1 := eigenvec_dot_self hL j
    have hbound := hker_one (⇑(hL.eigenvectorBasis j)) horth
    rw [hL.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hnorm1, mul_one, mul_one]
      at hbound
    exact hbound

/-- Spanning tree count lower bound for regular graphs from the second adjacency eigenvalue:
for a `d`-regular graph `G` on `Fin n` (`n > 1`) with `λ₂ ≤ d`,
`(d - λ₂) ^ (n - 1) ≤ n * τ(G)`. -/
theorem card_spanningTrees_ge_of_isRegular {n d : ℕ} (hn : 1 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d)
    (hlam : secondAdjEigenvalue G ≤ d) :
    ((d : ℝ) - secondAdjEigenvalue G) ^ (n - 1) ≤
      (n : ℝ) * (Nat.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} : ℝ) := by
  rw [matrix_tree_eigenvalue_formula (by omega : 0 < n) G]
  have hnn : 0 ≤ (d : ℝ) - secondAdjEigenvalue G := by linarith
  have hcard : Fintype.card {i : Fin n // 0 < i.val} = n - 1 := by
    have h1 : Fintype.card {i : Fin n // 0 < i.val} =
        Fintype.card {i : Fin n // i ≠ ⟨0, by omega⟩} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by
        simp [Fin.ext_iff, Nat.pos_iff_ne_zero])
    rw [h1, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  calc ((d : ℝ) - secondAdjEigenvalue G) ^ (n - 1)
      = ∏ _i : {i : Fin n // 0 < i.val}, ((d : ℝ) - secondAdjEigenvalue G) := by
        rw [Finset.prod_const, Finset.card_univ, hcard]
    _ ≤ ∏ i : {i : Fin n // 0 < i.val},
          ascLapEigenvalue G (i.1.cast (Fintype.card_fin n).symm) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hnn) fun i _ ↦
          sub_secondAdjEigenvalue_le_ascLapEigenvalue hn G hreg i

end MatrixTreeSpectrum

end CslibFrontier.SimpleGraph
