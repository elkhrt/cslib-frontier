module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Contraction and Binary Grassmann Graphs

This module provides reusable spectral-graph and finite-geometry combinatorics over `𝔽₂`:

* Normalized adjacency matrices `normAdjMatrix` of finite regular simple graphs, positive
  semidefiniteness of the normalized graph Laplacian `I - A_norm`, and the spectral contraction
  inequality `⟨T v, T v⟩ ≤ ⟨v, T v⟩` for real symmetric operators satisfying `0 ⪯ T ⪯ I`.
* Binary Gaussian binomial coefficients `qBinom2 n k`, exact counting of codimension-1 and
  `k`-dimensional subspaces of finite-dimensional `𝔽₂`-vector spaces, and subspace existence.
* Binary Grassmann graphs `grassmannGraphOverF2 V ℓ` and `grassmannGraphF2 n ℓ` with exact vertex
  counts and regularity degree `2 * qBinom2 ℓ 1 * qBinom2 (n - ℓ) 1`.

## Main definitions

* `CslibFrontier.Combinatorics.BinaryGrassmann.normAdjMatrix`: normalized adjacency
  matrix of a `deg`-regular graph.
* `CslibFrontier.Combinatorics.BinaryGrassmann.qBinom2`: binary Gaussian binomial
  coefficient `C_2(n, k)`.
* `CslibFrontier.Combinatorics.BinaryGrassmann.GrassmannVertex`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.fintypeGrassmannVertex`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.grassmannGraphOverF2`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.grassmannGraphF2`: binary Grassmann
  graphs over `𝔽₂`-vector spaces.

## Main results

* `CslibFrontier.Combinatorics.BinaryGrassmann.one_sub_normAdjMatrix_posSemidef`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.psd_contraction_sq_le`: normalized
  Laplacian positive semidefiniteness and spectral contraction.
* `CslibFrontier.Combinatorics.BinaryGrassmann.qBinom2_one_right`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.qBinom2_pos`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.card_subspaces_codim_one`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.exists_submodule_finrank_eq_f2`:
  binary Gaussian binomial and subspace-counting formulas.
* `CslibFrontier.Combinatorics.BinaryGrassmann.card_grassmannVertex`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.grassmannGraphOverF2_isRegularOfDegree`,
  `CslibFrontier.Combinatorics.BinaryGrassmann.grassmannGraphF2_isRegularOfDegree`:
  exact vertex counts and regularity of binary Grassmann graphs.
-/

public section

namespace CslibFrontier.Combinatorics.BinaryGrassmann

open scoped BigOperators Matrix

/-! ### Spectral Contraction and Normalized Adjacency Operators -/

section SpectralContraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized adjacency matrix `(A_norm)_{u, v} = (1 / deg) * 1_{G.Adj u v}` of a `deg`-regular
graph `G`. -/
@[expose] noncomputable def normAdjMatrix (G : SimpleGraph V) (deg : ℕ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦ if G.Adj u v then (deg : ℝ)⁻¹ else 0

/-- For any `deg`-regular finite graph `G` (`deg > 0`), the normalized Laplacian `I - A_norm` is
positive semidefinite. -/
theorem one_sub_normAdjMatrix_posSemidef (G : SimpleGraph V) {deg : ℕ} (hdeg : 0 < deg)
    (hreg : open scoped Classical in G.IsRegularOfDegree deg) :
    (1 - normAdjMatrix G deg).PosSemidef := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, ?_⟩
  · ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply, normAdjMatrix,
      Matrix.of_apply, star_trivial, eq_comm, SimpleGraph.adj_comm]
  · intro x
    have hdeg_pos : (0 : ℝ) < deg := Nat.cast_pos.2 hdeg
    have hsum_deg : ∀ u : V, (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (deg : ℝ) := fun u ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfil : Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hfil, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have hquad : star x ⬝ᵥ ((1 - normAdjMatrix G deg) *ᵥ x) =
        (2 * (deg : ℝ))⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
      have h1 : star x ⬝ᵥ ((1 - normAdjMatrix G deg) *ᵥ x) =
          (∑ u : V, x u ^ 2) - (deg : ℝ)⁻¹ *
            ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, normAdjMatrix,
          Matrix.of_apply, Pi.star_apply, star_trivial, sub_mul, Finset.sum_sub_distrib, mul_sub]
        congr 1
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single u]
          · simp [sq]
          · intro v _ hvu; simp [Ne.symm hvu]
          · intro h; exact absurd (Finset.mem_univ u) h
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
      have hsq_u : (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 else 0) =
          (deg : ℝ) * ∑ u : V, x u ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have h : ∀ v, (if G.Adj u v then x u ^ 2 else 0) =
            (if G.Adj u v then (1 : ℝ) else 0) * x u ^ 2 := fun v ↦ by split_ifs <;> ring
        simp_rw [h, ← Finset.sum_mul, hsum_deg u]
      have hsq_v : (∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 else 0) =
          (deg : ℝ) * ∑ v : V, x v ^ 2 := by
        rw [Finset.sum_comm]
        have hsym : ∀ v u, (if G.Adj u v then x v ^ 2 else 0) =
            (if G.Adj v u then x v ^ 2 else 0) := fun v u ↦ by simp [SimpleGraph.adj_comm]
        simp_rw [hsym]; exact hsq_u
      have hexp : ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
          2 * (deg : ℝ) * (∑ u : V, x u ^ 2) -
            2 * ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        have hterm : ∀ u v, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
            (if G.Adj u v then x u ^ 2 else 0) + (if G.Adj u v then x v ^ 2 else 0) -
              2 * (if G.Adj u v then x u * x v else 0) := fun u v ↦ by split_ifs <;> ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsq_u, hsq_v]; ring
      rw [h1, hexp]; field_simp [hdeg_pos.ne']
    rw [hquad]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
    split_ifs <;> positivity

/-- Spectral contraction inequality: for any real symmetric matrix `T` satisfying
`0 ⪯ T ⪯ I`, every vector `v : V → ℝ` satisfies `⟨T v, T v⟩ ≤ ⟨v, T v⟩`. -/
theorem psd_contraction_sq_le {T : Matrix V V ℝ} (hT0 : T.PosSemidef)
    (hT1 : (1 - T).PosSemidef) (v : V → ℝ) :
    (T *ᵥ v) ⬝ᵥ (T *ᵥ v) ≤ v ⬝ᵥ (T *ᵥ v) := by
  have hH : T.IsHermitian := hT0.isHermitian
  set U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hUTU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : T = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have heig_bounds : ∀ i : V, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 1 := by
    intro i
    let e := ⇑(hH.eigenvectorBasis i)
    have hge0 : 0 ≤ hH.eigenvalues i := by
      have h1 := hH.eigenvalues_eq i
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hT0).2 e
      simpa [e] using h1.symm ▸ h2
    have hle1 : hH.eigenvalues i ≤ 1 := by
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hT1).2 e
      have h2 : star e ⬝ᵥ ((1 - T) *ᵥ e) = 1 - hH.eigenvalues i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        have hnorm : star e ⬝ᵥ e = 1 := by
          have hn := hH.eigenvectorBasis.orthonormal.1 i
          rw [EuclideanSpace.norm_eq] at hn
          have hsq : ∑ j : V, ‖e j‖ ^ 2 = 1 := by
            have := congrArg (· ^ 2) hn
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
          simpa [e, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
        have hT_e : star e ⬝ᵥ (T *ᵥ e) = hH.eigenvalues i := by
          simpa [e] using (hH.eigenvalues_eq i).symm
        rw [hnorm, hT_e]
      linarith
    exact ⟨hge0, hle1⟩
  set y : V → ℝ := Uᵀ *ᵥ v
  have hRHS : v ⬝ᵥ (T *ᵥ v) = ∑ i : V, hH.eigenvalues i * y i ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change y ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hLHS : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = ∑ i : V, (hH.eigenvalues i) ^ 2 * y i ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y)) ⬝ᵥ
      (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y)) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := heig_bounds i
  have heig2 : (hH.eigenvalues i) ^ 2 ≤ hH.eigenvalues i := by nlinarith only [h0, h1]
  exact mul_le_mul_of_nonneg_right heig2 (sq_nonneg (y i))

end SpectralContraction

/-! ### Binary Gaussian Binomial Coefficients and Subspace Counting over `𝔽₂` -/

section SubspaceCounting

local instance instFactPrimeTwoSubspace : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Binary Gaussian binomial coefficient `C_2(n, k)`, equal to the number of `k`-dimensional
subspaces of `𝔽₂^n`. -/
@[expose] def qBinom2 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom2 n k + 2 ^ (k + 1) * qBinom2 n (k + 1)

private lemma qBinom2_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinom2 n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom2]
      rw [ih (by omega), ih (by omega)]; simp

/-- Closed form `qBinom2 n 1 = 2^n - 1`. -/
theorem qBinom2_one_right (n : ℕ) : qBinom2 n 1 = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinom2, ih, pow_succ']
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega

/-- Positivity `0 < qBinom2 n k` for `k ≤ n`. -/
theorem qBinom2_pos {n k : ℕ} (h : k ≤ n) : 0 < qBinom2 n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => omega
  | succ n ih =>
    cases k with
    | zero => simp [qBinom2]
    | succ k =>
      simp only [qBinom2]
      have h1 := ih (k := k) (by omega)
      omega

private lemma qBinom2_mul_pow_sub_one (n k : ℕ) :
    qBinom2 n (k + 1) * (2 ^ (k + 1) - 1) = qBinom2 n k * (2 ^ (n - k) - 1) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [qBinom2]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, qBinom2, qBinom2_one_right, Nat.sub_zero, one_mul, pow_one]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [pow_succ']; omega
    | succ k =>
      by_cases hk : k + 1 ≤ n
      · simp only [qBinom2]
        have ih1 := ih (k + 1)
        have ih0 := ih k
        have h1 : (qBinom2 n (k + 1) + 2 ^ (k + 2) * qBinom2 n (k + 2)) * (2 ^ (k + 2) - 1) =
            qBinom2 n (k + 1) * (2 ^ (k + 2) - 1 + 2 ^ (k + 2) * (2 ^ (n - (k + 1)) - 1)) := by
          rw [add_mul, mul_assoc, ih1]; ring
        have h2 : (qBinom2 n k + 2 ^ (k + 1) * qBinom2 n (k + 1)) * (2 ^ (n - k) - 1) =
            qBinom2 n (k + 1) * ((2 ^ (k + 1) - 1) + 2 ^ (k + 1) * (2 ^ (n - k) - 1)) := by
          rw [add_mul, ← ih0]; ring
        have hpow1 : 2 ^ (k + 2) - 1 + 2 ^ (k + 2) * (2 ^ (n - (k + 1)) - 1) =
            2 ^ (n + 1) - 1 := by
          have ha : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ 2 (by norm_num)
          have hb : 1 ≤ 2 ^ (n - (k + 1)) := Nat.one_le_pow _ 2 (by norm_num)
          have hc : 2 ^ (k + 2) * 2 ^ (n - (k + 1)) = 2 ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          zify [ha, hb, Nat.one_le_pow (n + 1) 2 (by norm_num)]
          have hcZ : (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (n - (k + 1)) = (2 : ℤ) ^ (n + 1) := by
            exact_mod_cast hc
          linarith
        have hpow2 : (2 ^ (k + 1) - 1) + 2 ^ (k + 1) * (2 ^ (n - k) - 1) = 2 ^ (n + 1) - 1 := by
          have ha : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
          have hb : 1 ≤ 2 ^ (n - k) := Nat.one_le_pow _ 2 (by norm_num)
          have hc : 2 ^ (k + 1) * 2 ^ (n - k) = 2 ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          zify [ha, hb, Nat.one_le_pow (n + 1) 2 (by norm_num)]
          have hcZ : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (n - k) = (2 : ℤ) ^ (n + 1) := by
            exact_mod_cast hc
          linarith
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, h1, h2, hpow1, hpow2]
      · have hzero1 : qBinom2 (n + 1) (k + 2) = 0 := qBinom2_eq_zero_of_lt (by omega)
        have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [hzero1, hsub]; simp

private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

private lemma finite_of_finite_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] : Finite V :=
  Finite.of_equiv (Fin (Module.finrank (ZMod 2) V) → ZMod 2)
    (Module.finBasis (ZMod 2) V).equivFun.symm.toEquiv

private lemma card_subspaces_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] :
    Nat.card {L : Submodule (ZMod 2) V // Module.finrank (ZMod 2) L = 1} =
      2 ^ Module.finrank (ZMod 2) V - 1 := by
  classical
  have : Finite V := finite_of_finite_zmod2
  let : Fintype V := Fintype.ofFinite V
  let f : {v : V // v ≠ 0} → {L : Submodule (ZMod 2) V // Module.finrank (ZMod 2) L = 1} :=
    fun v ↦ ⟨Submodule.span (ZMod 2) {v.1}, finrank_span_singleton v.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro v w h
      have hspan : Submodule.span (ZMod 2) {v.1} = Submodule.span (ZMod 2) {w.1} :=
        congrArg Subtype.val h
      have hw : w.1 ∈ Submodule.span (ZMod 2) {v.1} := by
        rw [hspan]; exact Submodule.subset_span rfl
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
      have hc0 : c ≠ 0 := by
        rintro rfl; simp only [zero_smul] at hc; exact w.2 hc.symm
      have hc1 : c = 1 := zmod2_eq_one_of_ne_zero hc0
      subst hc1; rw [one_smul] at hc; exact Subtype.ext hc
    · intro ⟨L, hL⟩
      have hne_bot : L ≠ ⊥ := by
        rintro rfl; rw [finrank_bot] at hL; omega
      have hex : ∃ v ∈ L, v ≠ 0 := by
        by_contra h
        push Not at h
        exact hne_bot ((Submodule.eq_bot_iff L).2 h)
      obtain ⟨v, hvL, hv0⟩ := hex
      refine ⟨⟨v, hv0⟩, Subtype.ext ?_⟩
      exact Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v L).2 hvL)
        ((finrank_span_singleton hv0).trans hL.symm)
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card]
  have hcard_nz : Fintype.card {v : V // v ≠ 0} = Fintype.card V - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun v : V ↦ v = 0)
    have hzero : Fintype.card {v : V // v = 0} = 1 := by
      have : Unique {v : V // v = 0} :=
        { default := ⟨0, rfl⟩
          uniq := fun ⟨x, hx⟩ ↦ Subtype.ext hx }
      exact Fintype.card_unique
    rw [hcomp, hzero]
  rw [hcard_nz, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V),
    Nat.card_zmod]

/-- Exact number `2^(dim V) - 1` of codimension-1 subspaces of a finite-dim `𝔽₂`-space `V`. -/
theorem card_subspaces_codim_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (hpos : 1 ≤ Module.finrank (ZMod 2) V) :
    Nat.card {H : Submodule (ZMod 2) V //
        Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) V - 1} =
      2 ^ Module.finrank (ZMod 2) V - 1 := by
  classical
  have : Finite V := finite_of_finite_zmod2
  let : Fintype V := Fintype.ofFinite V
  let b := Module.finBasis (ZMod 2) V
  let eDual : (Fin (Module.finrank (ZMod 2) V) → ZMod 2) ≃ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    b.constr (ZMod 2)
  have : Finite (V →ₗ[ZMod 2] ZMod 2) := Finite.of_equiv _ eDual.toEquiv
  let : Fintype (V →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hker_dim : ∀ φ : V →ₗ[ZMod 2] ZMod 2, φ ≠ 0 →
      Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) V - 1 := by
    intro φ hφ
    have hrange_top : LinearMap.range φ = ⊤ := by
      have hex : ∃ x : V, φ x ≠ 0 := by
        by_contra h; push Not at h; exact hφ (LinearMap.ext h)
      obtain ⟨x, hx⟩ := hex
      have hx1 : φ x = 1 := zmod2_eq_one_of_ne_zero hx
      rw [eq_top_iff]
      intro c _
      refine ⟨c • x, ?_⟩
      rw [map_smul, hx1, smul_eq_mul, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self] at hrn
    omega
  let f : {φ : V →ₗ[ZMod 2] ZMod 2 // φ ≠ 0} →
      {H : Submodule (ZMod 2) V //
        Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) V - 1} :=
    fun φ ↦ ⟨LinearMap.ker φ.1, hker_dim φ.1 φ.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro φ ψ h
      have hker : LinearMap.ker φ.1 = LinearMap.ker ψ.1 := congrArg Subtype.val h
      apply Subtype.ext; apply LinearMap.ext; intro x
      by_cases hx : φ.1 x = 0
      · have hmem : x ∈ LinearMap.ker ψ.1 := by rw [← hker]; exact hx
        rw [hx]; exact hmem.symm
      · have hnot : ψ.1 x ≠ 0 := fun h0 ↦ hx (by
          change x ∈ LinearMap.ker φ.1; rw [hker]; exact h0)
        rw [zmod2_eq_one_of_ne_zero hx, zmod2_eq_one_of_ne_zero hnot]
    · intro ⟨H, hH⟩
      have hq_dim : Module.finrank (ZMod 2) (V ⧸ H) = 1 := by
        have h := Submodule.finrank_quotient_add_finrank H; omega
      let bQ := Module.finBasis (ZMod 2) (V ⧸ H)
      let ev0 : (Fin (Module.finrank (ZMod 2) (V ⧸ H)) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        LinearMap.proj ⟨0, by omega⟩
      let φ : V →ₗ[ZMod 2] ZMod 2 := ev0.comp (bQ.equivFun.toLinearMap.comp H.mkQ)
      have hker_φ : LinearMap.ker φ = H := by
        ext x
        simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearEquiv.coe_coe, ev0,
          LinearMap.proj_apply]
        constructor
        · intro h0
          have hfun : bQ.equivFun (H.mkQ x) = 0 := by
            ext ⟨i, hi⟩
            have hi0 : i = 0 := by omega
            subst hi0; exact h0
          have hmk : H.mkQ x = 0 := bQ.equivFun.injective (by simpa using hfun)
          exact (Submodule.Quotient.mk_eq_zero H).1 hmk
        · intro hx
          have hmk : H.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero H).2 hx
          simp [hmk]
      have hφ_ne : φ ≠ 0 := by
        intro h0
        have htop : H = ⊤ := by rw [← hker_φ, h0]; simp
        rw [htop, finrank_top] at hH; omega
      exact ⟨⟨φ, hφ_ne⟩, Subtype.ext hker_φ⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card]
  have hcard_nz : Fintype.card {φ : V →ₗ[ZMod 2] ZMod 2 // φ ≠ 0} =
      Fintype.card (V →ₗ[ZMod 2] ZMod 2) - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun φ : V →ₗ[ZMod 2] ZMod 2 ↦ φ = 0)
    have hzero : Fintype.card {φ : V →ₗ[ZMod 2] ZMod 2 // φ = 0} = 1 := by
      have : Unique {φ : V →ₗ[ZMod 2] ZMod 2 // φ = 0} :=
        { default := ⟨0, rfl⟩
          uniq := fun ⟨x, hx⟩ ↦ Subtype.ext hx }
      exact Fintype.card_unique
    rw [hzero] at hcomp; exact hcomp
  rw [hcard_nz, ← Nat.card_eq_fintype_card, ← Nat.card_congr eDual.toEquiv, Nat.card_pi]
  simp

private lemma card_subspaces_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (k : ℕ) :
    Nat.card {L : Submodule (ZMod 2) V // Module.finrank (ZMod 2) L = k} =
      qBinom2 (Module.finrank (ZMod 2) V) k := by
  classical
  have : Finite V := finite_of_finite_zmod2
  have : Finite (Submodule (ZMod 2) V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  induction k with
  | zero =>
    have : Unique {L : Submodule (ZMod 2) V // Module.finrank (ZMod 2) L = 0} :=
      { default := ⟨⊥, finrank_bot _ _⟩
        uniq := fun ⟨L, hL⟩ ↦ Subtype.ext ((Submodule.finrank_eq_zero (S := L)).1 hL) }
    rw [Nat.card_unique]; simp [qBinom2]
  | succ k ih =>
    by_cases hkn : Module.finrank (ZMod 2) V < k + 1
    · rw [qBinom2_eq_zero_of_lt hkn]
      have : IsEmpty {L : Submodule (ZMod 2) V // Module.finrank (ZMod 2) L = k + 1} :=
        ⟨fun ⟨L, hL⟩ ↦ by have := Submodule.finrank_le L; omega⟩
      exact Nat.card_of_isEmpty
    · let Tk := {H : Submodule (ZMod 2) V // Module.finrank (ZMod 2) H = k}
      let Tk1 := {L : Submodule (ZMod 2) V // Module.finrank (ZMod 2) L = k + 1}
      let : Fintype Tk := Fintype.ofFinite _
      let : Fintype Tk1 := Fintype.ofFinite _
      let P1 := Σ H : Tk, {L : Tk1 // H.1 ≤ L.1}
      let P2 := Σ L : Tk1, {H : Tk // H.1 ≤ L.1}
      let eSwap : P1 ≃ P2 :=
        { toFun := fun ⟨H, ⟨L, hHL⟩⟩ ↦ ⟨L, ⟨H, hHL⟩⟩
          invFun := fun ⟨L, ⟨H, hHL⟩⟩ ↦ ⟨H, ⟨L, hHL⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      have hfib1 : ∀ H : Tk, Nat.card {L : Tk1 // H.1 ≤ L.1} =
          2 ^ (Module.finrank (ZMod 2) V - k) - 1 := by
        intro H
        let eH : {L : Tk1 // H.1 ≤ L.1} ≃
            {M : Submodule (ZMod 2) (V ⧸ H.1) // Module.finrank (ZMod 2) M = 1} :=
          { toFun := fun ⟨L, hHL⟩ ↦
              ⟨L.1.map H.1.mkQ, by
                have hrn := LinearMap.finrank_range_add_finrank_ker (H.1.mkQ.domRestrict L.1)
                have hrange : LinearMap.range (H.1.mkQ.domRestrict L.1) = L.1.map H.1.mkQ := by
                  ext y; simp [Submodule.mem_map]
                have hker : LinearMap.ker (H.1.mkQ.domRestrict L.1) = H.1.comap L.1.subtype := by
                  ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
                have hker_dim : Module.finrank (ZMod 2)
                    (LinearMap.ker (H.1.mkQ.domRestrict L.1)) = k := by
                  rw [hker, (Submodule.comapSubtypeEquivOfLe hHL).finrank_eq, H.2]
                rw [hrange, hker_dim, L.2] at hrn; omega⟩
            invFun := fun M ↦
              ⟨⟨M.1.comap H.1.mkQ, by
                have hHle : H.1 ≤ M.1.comap H.1.mkQ := fun x hx ↦ by
                  simp [(Submodule.Quotient.mk_eq_zero H.1).2 hx]
                let f := H.1.mkQ.domRestrict (M.1.comap H.1.mkQ)
                have hrn := LinearMap.finrank_range_add_finrank_ker f
                have hrange : LinearMap.range f = M.1 := by
                  ext y; simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply]
                  constructor
                  · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
                  · intro hy
                    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective H.1 y
                    exact ⟨⟨x, hy⟩, rfl⟩
                have hker : LinearMap.ker f = H.1.comap (M.1.comap H.1.mkQ).subtype := by
                  ext ⟨x, hx⟩; simp [f, Submodule.Quotient.mk_eq_zero]
                have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = k := by
                  rw [hker, (Submodule.comapSubtypeEquivOfLe hHle).finrank_eq, H.2]
                rw [hrange, M.2, hker_dim] at hrn; omega⟩,
                fun x hx ↦ by simp [(Submodule.Quotient.mk_eq_zero H.1).2 hx]⟩
            left_inv := fun ⟨L, hHL⟩ ↦ by
              apply Subtype.ext; apply Subtype.ext
              change (L.1.map H.1.mkQ).comap H.1.mkQ = L.1
              rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.2 hHL]
            right_inv := fun M ↦ by
              apply Subtype.ext
              change (M.1.comap H.1.mkQ).map H.1.mkQ = M.1
              exact Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective H.1) M.1 }
        rw [Nat.card_congr eH, card_subspaces_finrank_one]
        have hq := Submodule.finrank_quotient_add_finrank H.1
        rw [H.2] at hq
        rw [show Module.finrank (ZMod 2) (V ⧸ H.1) = Module.finrank (ZMod 2) V - k by omega]
      have hfib2 : ∀ L : Tk1, Nat.card {H : Tk // H.1 ≤ L.1} = 2 ^ (k + 1) - 1 := by
        intro L
        let eL : {H : Tk // H.1 ≤ L.1} ≃
            {H' : Submodule (ZMod 2) L.1 //
              Module.finrank (ZMod 2) H' = Module.finrank (ZMod 2) L.1 - 1} :=
          { toFun := fun ⟨H, hHL⟩ ↦
              ⟨H.1.comap L.1.subtype, by
                rw [(Submodule.comapSubtypeEquivOfLe hHL).finrank_eq, H.2, L.2]; omega⟩
            invFun := fun H' ↦
              ⟨⟨H'.1.map L.1.subtype, by
                rw [← (Submodule.equivMapOfInjective L.1.subtype L.1.injective_subtype
                  H'.1).finrank_eq, H'.2, L.2]; omega⟩,
                Submodule.map_subtype_le L.1 H'.1⟩
            left_inv := fun ⟨H, hHL⟩ ↦ by
              apply Subtype.ext; apply Subtype.ext
              change (H.1.comap L.1.subtype).map L.1.subtype = H.1
              rw [Submodule.map_comap_subtype, inf_eq_right.2 hHL]
            right_inv := fun H' ↦ by
              apply Subtype.ext
              change (H'.1.map L.1.subtype).comap L.1.subtype = H'.1
              exact Submodule.comap_map_eq_of_injective L.1.injective_subtype H'.1 }
        rw [Nat.card_congr eL, card_subspaces_codim_one (by rw [L.2]; omega), L.2]
      have : ∀ H : Tk, Fintype {L : Tk1 // H.1 ≤ L.1} := fun _ ↦ Fintype.ofFinite _
      have : ∀ L : Tk1, Fintype {H : Tk // H.1 ≤ L.1} := fun _ ↦ Fintype.ofFinite _
      have hP1 : Nat.card P1 = Nat.card Tk * (2 ^ (Module.finrank (ZMod 2) V - k) - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hf : ∀ H : Tk, Fintype.card {L : Tk1 // H.1 ≤ L.1} =
            2 ^ (Module.finrank (ZMod 2) V - k) - 1 := fun H ↦ by
          rw [← Nat.card_eq_fintype_card]; exact hfib1 H
        simp [hf, Nat.card_eq_fintype_card]
      have hP2 : Nat.card P2 = Nat.card Tk1 * (2 ^ (k + 1) - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hf : ∀ L : Tk1, Fintype.card {H : Tk // H.1 ≤ L.1} = 2 ^ (k + 1) - 1 := fun L ↦ by
          rw [← Nat.card_eq_fintype_card]; exact hfib2 L
        simp [hf, Nat.card_eq_fintype_card]
      have heq : Nat.card Tk1 * (2 ^ (k + 1) - 1) =
          qBinom2 (Module.finrank (ZMod 2) V) (k + 1) * (2 ^ (k + 1) - 1) := by
        rw [← hP2, ← Nat.card_congr eSwap, hP1, ih, qBinom2_mul_pow_sub_one]
      have hpos : 0 < 2 ^ (k + 1) - 1 := by
        have h1 : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by norm_num)
        omega
      exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- Existence of a `k`-dimensional subspace of `𝔽₂^n` for `k ≤ n`. -/
theorem exists_submodule_finrank_eq_f2 {n k : ℕ} (hk : k ≤ n) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W = k := by
  let ι : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x j ↦ if h : j.1 < k then x ⟨j.1, h⟩ else 0
      map_add' := fun x y ↦ by ext j; by_cases h : j.1 < k <;> simp [h]
      map_smul' := fun c x ↦ by ext j; by_cases h : j.1 < k <;> simp [h] }
  have hinj : Function.Injective ι := by
    intro x y h
    ext i
    have hi := congrFun h ⟨i.1, by omega⟩
    simpa [ι, i.2] using hi
  refine ⟨LinearMap.range ι, ?_⟩
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end SubspaceCounting

/-! ### Binary Grassmann Graphs -/

section GrassmannSection

local instance instFactPrimeTwoGrass : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The binary Grassmann graph on `ℓ`-dimensional subspaces of any `𝔽₂`-vector space `V`:
two `ℓ`-subspaces `W₁, W₂` are adjacent iff `dim(W₁ ∩ W₂) = ℓ - 1`. -/
@[expose] noncomputable def grassmannGraphOverF2 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    (ℓ : ℕ) : SimpleGraph {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = ℓ} where
  Adj W₁ W₂ := Module.finrank (ZMod 2) ↥(W₁.1 ⊓ W₂.1) + 1 = ℓ
  symm := ⟨fun _ _ h ↦ by rwa [inf_comm]⟩
  loopless := ⟨fun W h ↦ by rw [inf_idem, W.2] at h; omega⟩

/-- Exact degree formula for `grassmannGraphOverF2 V ℓ`: every `ℓ`-subspace of an `m`-dimensional
`𝔽₂`-space `V` (`ℓ ≤ m`) has degree `2 * qBinom2 ℓ 1 * qBinom2 (m - ℓ) 1`. -/
theorem grassmannGraphOverF2_isRegularOfDegree {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] {ℓ : ℕ}
    [Fintype {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = ℓ}]
    (hℓ : ℓ ≤ Module.finrank (ZMod 2) V) :
    open scoped Classical in
    (grassmannGraphOverF2 V ℓ).IsRegularOfDegree
      (2 * qBinom2 ℓ 1 * qBinom2 (Module.finrank (ZMod 2) V - ℓ) 1) := by
  classical
  have : Finite V := finite_of_finite_zmod2
  have : Finite (Submodule (ZMod 2) V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  intro L
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · have hemp : (grassmannGraphOverF2 V 0).neighborFinset L = ∅ := by
      ext L'
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      change ¬ (Module.finrank (ZMod 2) ↥(L.1 ⊓ L'.1) + 1 = 0)
      omega
    rw [hemp, Finset.card_empty]; simp [qBinom2]
  · let HType := {H : Submodule (ZMod 2) V //
        H ≤ L.1 ∧ Module.finrank (ZMod 2) H = ℓ - 1}
    let : Fintype HType := Fintype.ofFinite _
    let MType (H : HType) := {M : {M : Submodule (ZMod 2) (V ⧸ H.1) //
        Module.finrank (ZMod 2) M = 1} // M.1 ≠ L.1.map H.1.mkQ}
    have hFinQ : ∀ H : HType, Finite (Submodule (ZMod 2) (V ⧸ H.1)) := fun H ↦ by
      have : Finite (V ⧸ H.1) := finite_of_finite_zmod2
      exact Finite.of_injective SetLike.coe SetLike.coe_injective
    have : ∀ H : HType, Fintype (MType H) := fun H ↦ by
      have := hFinQ H
      exact Fintype.ofFinite _
    have hLmap_dim : ∀ H : HType, Module.finrank (ZMod 2) (L.1.map H.1.mkQ) = 1 := by
      intro H
      have hrn := LinearMap.finrank_range_add_finrank_ker (H.1.mkQ.domRestrict L.1)
      have hrange : LinearMap.range (H.1.mkQ.domRestrict L.1) = L.1.map H.1.mkQ := by
        ext y; simp [Submodule.mem_map]
      have hker : LinearMap.ker (H.1.mkQ.domRestrict L.1) = H.1.comap L.1.subtype := by
        ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (H.1.mkQ.domRestrict L.1)) =
          ℓ - 1 := by
        rw [hker, (Submodule.comapSubtypeEquivOfLe H.2.1).finrank_eq, H.2.2]
      rw [hrange, hker_dim, L.2] at hrn; omega
    let eNb : ((grassmannGraphOverF2 V ℓ).neighborFinset L) ≃ Σ H : HType, MType H :=
      { toFun := fun ⟨L', hL'⟩ ↦
          let hadj : Module.finrank (ZMod 2) ↥(L.1 ⊓ L'.1) + 1 = ℓ :=
            (SimpleGraph.mem_neighborFinset _ _ _).1 hL'
          let H : HType := ⟨L.1 ⊓ L'.1, inf_le_left, by omega⟩
          let M : Submodule (ZMod 2) (V ⧸ H.1) := L'.1.map H.1.mkQ
          have hM_dim : Module.finrank (ZMod 2) M = 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (H.1.mkQ.domRestrict L'.1)
            have hrange : LinearMap.range (H.1.mkQ.domRestrict L'.1) = M := by
              ext y; simp [M, Submodule.mem_map]
            have hker : LinearMap.ker (H.1.mkQ.domRestrict L'.1) = H.1.comap L'.1.subtype := by
              ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
            have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (H.1.mkQ.domRestrict L'.1)) =
                ℓ - 1 := by
              rw [hker, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq, H.2.2]
            rw [hrange, hker_dim, L'.2] at hrn; omega
          have hM_ne : M ≠ L.1.map H.1.mkQ := by
            intro heq
            have hcomap := congrArg (Submodule.comap H.1.mkQ) heq
            dsimp only [M] at hcomap
            rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
              sup_eq_left.2 inf_le_right, sup_eq_left.2 inf_le_left] at hcomap
            rw [hcomap, inf_idem, L.2] at hadj; omega
          ⟨H, ⟨⟨M, hM_dim⟩, hM_ne⟩⟩
        invFun := fun ⟨H, ⟨M, hMne⟩⟩ ↦
          let L' : Submodule (ZMod 2) V := M.1.comap H.1.mkQ
          have hHle : H.1 ≤ L' := fun x hx ↦ by
            simp [L', (Submodule.Quotient.mk_eq_zero H.1).2 hx]
          have hL'_dim : Module.finrank (ZMod 2) L' = ℓ := by
            let f := H.1.mkQ.domRestrict L'
            have hrn := LinearMap.finrank_range_add_finrank_ker f
            have hrange : LinearMap.range f = M.1 := by
              ext y; simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply]
              constructor
              · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
              · intro hy
                obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective H.1 y
                exact ⟨⟨x, hy⟩, rfl⟩
            have hker : LinearMap.ker f = H.1.comap L'.subtype := by
              ext ⟨x, hx⟩; simp [f, Submodule.Quotient.mk_eq_zero]
            have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = ℓ - 1 := by
              rw [hker, (Submodule.comapSubtypeEquivOfLe hHle).finrank_eq, H.2.2]
            rw [hrange, M.2, hker_dim] at hrn; omega
          have hinf : L.1 ⊓ L' = H.1 := by
            refine le_antisymm ?_ (le_inf H.2.1 hHle)
            have hmap_le : (L.1 ⊓ L').map H.1.mkQ ≤ L.1.map H.1.mkQ ⊓ M.1 := by
              refine le_inf (Submodule.map_mono inf_le_left) ?_
              exact (Submodule.map_mono inf_le_right).trans
                (Submodule.map_comap_le H.1.mkQ M.1)
            have hinf_bot : L.1.map H.1.mkQ ⊓ M.1 = ⊥ := by
              have hle1 : Module.finrank (ZMod 2) ↥(L.1.map H.1.mkQ ⊓ M.1) ≤ 1 := by
                have := Submodule.finrank_mono (inf_le_right : L.1.map H.1.mkQ ⊓ M.1 ≤ M.1)
                omega
              have hne1 : Module.finrank (ZMod 2) ↥(L.1.map H.1.mkQ ⊓ M.1) ≠ 1 := by
                intro h1
                have heq1 := Submodule.eq_of_le_of_finrank_eq
                  (inf_le_left : L.1.map H.1.mkQ ⊓ M.1 ≤ L.1.map H.1.mkQ)
                  (h1.trans (hLmap_dim H).symm)
                have heq2 := Submodule.eq_of_le_of_finrank_eq
                  (inf_le_right : L.1.map H.1.mkQ ⊓ M.1 ≤ M.1)
                  (h1.trans M.2.symm)
                exact hMne (heq2.symm.trans heq1)
              exact (Submodule.finrank_eq_zero (S := L.1.map H.1.mkQ ⊓ M.1)).1 (by omega)
            intro x hx
            have hmem : H.1.mkQ x ∈ (⊥ : Submodule (ZMod 2) (V ⧸ H.1)) :=
              hinf_bot ▸ hmap_le (Submodule.mem_map_of_mem hx)
            exact (Submodule.Quotient.mk_eq_zero H.1).1 hmem
          ⟨⟨L', hL'_dim⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 (by
            change Module.finrank (ZMod 2) ↥(L.1 ⊓ L') + 1 = ℓ
            rw [hinf, H.2.2]; omega)⟩
        left_inv := fun ⟨L', hL'⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          change (L'.1.map (L.1 ⊓ L'.1).mkQ).comap (L.1 ⊓ L'.1).mkQ = L'.1
          rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.2 inf_le_right]
        right_inv := fun ⟨H, ⟨M, hMne⟩⟩ ↦ by
          let L' : Submodule (ZMod 2) V := M.1.comap H.1.mkQ
          have hHle : H.1 ≤ L' := fun x hx ↦ by
            simp [L', (Submodule.Quotient.mk_eq_zero H.1).2 hx]
          have hinf : L.1 ⊓ L' = H.1 := by
            refine le_antisymm ?_ (le_inf H.2.1 hHle)
            have hmap_le : (L.1 ⊓ L').map H.1.mkQ ≤ L.1.map H.1.mkQ ⊓ M.1 :=
              le_inf (Submodule.map_mono inf_le_left)
                ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le H.1.mkQ M.1))
            have hinf_bot : L.1.map H.1.mkQ ⊓ M.1 = ⊥ := by
              have hle1 : Module.finrank (ZMod 2) ↥(L.1.map H.1.mkQ ⊓ M.1) ≤ 1 := by
                have := Submodule.finrank_mono (inf_le_right : L.1.map H.1.mkQ ⊓ M.1 ≤ M.1)
                omega
              have hne1 : Module.finrank (ZMod 2) ↥(L.1.map H.1.mkQ ⊓ M.1) ≠ 1 := by
                intro h1
                have heq1 := Submodule.eq_of_le_of_finrank_eq
                  (inf_le_left : L.1.map H.1.mkQ ⊓ M.1 ≤ L.1.map H.1.mkQ)
                  (h1.trans (hLmap_dim H).symm)
                have heq2 := Submodule.eq_of_le_of_finrank_eq
                  (inf_le_right : L.1.map H.1.mkQ ⊓ M.1 ≤ M.1)
                  (h1.trans M.2.symm)
                exact hMne (heq2.symm.trans heq1)
              exact (Submodule.finrank_eq_zero (S := L.1.map H.1.mkQ ⊓ M.1)).1 (by omega)
            intro x hx
            have hmem : H.1.mkQ x ∈ (⊥ : Submodule (ZMod 2) (V ⧸ H.1)) :=
              hinf_bot ▸ hmap_le (Submodule.mem_map_of_mem hx)
            exact (Submodule.Quotient.mk_eq_zero H.1).1 hmem
          have hH_eq : (⟨L.1 ⊓ L', inf_le_left, by rw [hinf, H.2.2]⟩ : HType) = H :=
            Subtype.ext hinf
          refine Sigma.ext hH_eq ?_
          have hheq_aux : ∀ (K : HType) (hK : K = H) (h1) (h2),
              HEq (⟨⟨L'.map K.1.mkQ, h1⟩, h2⟩ : MType K) (⟨M, hMne⟩ : MType H) := by
            intro K hK h1 h2
            subst hK
            refine heq_of_eq (Subtype.ext (Subtype.ext ?_))
            exact Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) M.1
          exact hheq_aux ⟨L.1 ⊓ L', inf_le_left, by rw [hinf, H.2.2]⟩ hH_eq _ _ }
    have hcard_H : Fintype.card HType = qBinom2 ℓ 1 := by
      let eH : HType ≃ {H' : Submodule (ZMod 2) L.1 //
          Module.finrank (ZMod 2) H' = Module.finrank (ZMod 2) L.1 - 1} :=
        { toFun := fun H ↦
            ⟨H.1.comap L.1.subtype, by
              rw [(Submodule.comapSubtypeEquivOfLe H.2.1).finrank_eq, H.2.2, L.2]⟩
          invFun := fun H' ↦
            ⟨H'.1.map L.1.subtype, Submodule.map_subtype_le L.1 H'.1, by
              rw [← (Submodule.equivMapOfInjective L.1.subtype L.1.injective_subtype
                H'.1).finrank_eq, H'.2, L.2]⟩
          left_inv := fun H ↦ Subtype.ext (by
            change (H.1.comap L.1.subtype).map L.1.subtype = H.1
            rw [Submodule.map_comap_subtype, inf_eq_right.2 H.2.1])
          right_inv := fun H' ↦ Subtype.ext (by
            change (H'.1.map L.1.subtype).comap L.1.subtype = H'.1
            exact Submodule.comap_map_eq_of_injective L.1.injective_subtype H'.1) }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eH,
        card_subspaces_codim_one (by rw [L.2]; omega), L.2, qBinom2_one_right]
    have hcard_M : ∀ H : HType,
        Fintype.card (MType H) = 2 * qBinom2 (Module.finrank (ZMod 2) V - ℓ) 1 := by
      intro H
      let OneSub := {M : Submodule (ZMod 2) (V ⧸ H.1) // Module.finrank (ZMod 2) M = 1}
      have := hFinQ H
      let : Fintype OneSub := Fintype.ofFinite _
      let m0 : OneSub := ⟨L.1.map H.1.mkQ, hLmap_dim H⟩
      have hcard_all : Fintype.card OneSub = 2 ^ (Module.finrank (ZMod 2) V - (ℓ - 1)) - 1 := by
        rw [← Nat.card_eq_fintype_card, card_subspaces_finrank_one]
        have hq := Submodule.finrank_quotient_add_finrank H.1
        rw [H.2.2] at hq
        rw [show Module.finrank (ZMod 2) (V ⧸ H.1) =
          Module.finrank (ZMod 2) V - (ℓ - 1) by omega]
      have hcard_ne : Fintype.card (MType H) = Fintype.card OneSub - 1 := by
        let e' : MType H ≃ {M : OneSub // M ≠ m0} :=
          { toFun := fun ⟨M, hne⟩ ↦ ⟨M, fun h ↦ hne (congrArg Subtype.val h)⟩
            invFun := fun ⟨M, hne⟩ ↦ ⟨M, fun h ↦ hne (Subtype.ext h)⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [Fintype.card_congr e']
        have hcomp := Fintype.card_subtype_compl (fun M : OneSub ↦ M = m0)
        have hone : Fintype.card {M : OneSub // M = m0} = 1 := by
          have : Unique {M : OneSub // M = m0} :=
            { default := ⟨m0, rfl⟩
              uniq := fun ⟨x, hx⟩ ↦ Subtype.ext hx }
          exact Fintype.card_unique
        rw [hcomp, hone]
      rw [hcard_ne, hcard_all, qBinom2_one_right]
      have hexp : Module.finrank (ZMod 2) V - (ℓ - 1) = (Module.finrank (ZMod 2) V - ℓ) + 1 := by
        omega
      rw [hexp, pow_succ']
      have h1 : 1 ≤ 2 ^ (Module.finrank (ZMod 2) V - ℓ) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    rw [← Fintype.card_coe, Fintype.card_congr eNb, Fintype.card_sigma]
    simp_rw [hcard_M]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_H]
    ring

/-- Vertex type of the binary Grassmann graph `Grass(n, ℓ)`: all `ℓ`-dimensional subspaces of
`𝔽₂^n`. -/
abbrev GrassmannVertex (n ℓ : ℕ) :=
  {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W = ℓ}

/-- Canonical `Fintype` witness on `GrassmannVertex n ℓ` (without introducing an orphan global
instance on `Submodule`). -/
@[instance_reducible]
noncomputable def fintypeGrassmannVertex (n ℓ : ℕ) : Fintype (GrassmannVertex n ℓ) := by
  classical
  have : Finite (Fin n → ZMod 2) := inferInstance
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Fintype.ofFinite _

/-- The binary Grassmann graph `Grass(n, ℓ)` on `ℓ`-dimensional subspaces of `𝔽₂^n`. -/
@[expose] noncomputable def grassmannGraphF2 (n ℓ : ℕ) : SimpleGraph (GrassmannVertex n ℓ) :=
  grassmannGraphOverF2 (Fin n → ZMod 2) ℓ

/-- Exact vertex count of `Grass(n, ℓ)`: `|V(Grass(n, ℓ))| = qBinom2 n ℓ`. -/
theorem card_grassmannVertex (n ℓ : ℕ) [Fintype (GrassmannVertex n ℓ)] :
    Fintype.card (GrassmannVertex n ℓ) = qBinom2 n ℓ := by
  rw [← Nat.card_eq_fintype_card, card_subspaces_finrank_eq, Module.finrank_fin_fun]

/-- Exact degree formula for `grassmannGraphF2 n ℓ`:
`deg = 2 * qBinom2 ℓ 1 * qBinom2 (n - ℓ) 1`. -/
theorem grassmannGraphF2_isRegularOfDegree {n ℓ : ℕ} [Fintype (GrassmannVertex n ℓ)]
    (hℓn : ℓ ≤ n) :
    open scoped Classical in
    (grassmannGraphF2 n ℓ).IsRegularOfDegree (2 * qBinom2 ℓ 1 * qBinom2 (n - ℓ) 1) := by
  classical
  intro L
  have h := grassmannGraphOverF2_isRegularOfDegree (V := Fin n → ZMod 2) (ℓ := ℓ)
    (by simpa [Module.finrank_fin_fun] using hℓn) L
  rw [Module.finrank_fin_fun] at h
  unfold grassmannGraphF2
  convert h

end GrassmannSection

end CslibFrontier.Combinatorics.BinaryGrassmann
