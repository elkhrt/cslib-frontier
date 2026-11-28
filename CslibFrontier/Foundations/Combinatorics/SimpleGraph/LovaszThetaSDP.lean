module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.LovaszTheta
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lovász Theta SDP Duality, Schrijver Theta, and Transitive-Graph Ratio Formula

Defines the primal and dual semidefinite programming formulations of the Lovász theta number
(`lovaszThetaPrimal`, `lovaszThetaDual`) and Schrijver's refinement (`schrijverTheta`), proves SDP
strong duality (`lovaszThetaPrimal = lovaszThetaDual`) and equivalence with the orthonormal
representation formulation, and establishes the Hoffman–Lovász eigenvalue ratio formula
`ϑ(Gᶜ) = 1 - λ₁(G) / λ_min(G)` for vertex- and edge-transitive finite simple graphs.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

open Finset Matrix Real
open scoped MatrixOrder RealInnerProductSpace

section LovaszSDP

variable {V : Type*} [Fintype V]

/-- Primal SDP formulation of Lovász theta (eq. (1)):
`max { ∑_{i, j} X_{i j} | X ⪰ 0, Tr(X) = 1, X_{i j} = 0 for all i j ∈ E(G) }`. -/
@[expose] noncomputable def lovaszThetaPrimal (G : SimpleGraph V) : ℝ :=
  sSup {v : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
    (∀ i j, G.Adj i j → X i j = 0) ∧ v = ∑ i, ∑ j, X i j}

/-- Dual SDP formulation of Lovász theta (eq. (1)):
`min { t | ∃ X ⪰ 0, X_{i i} = t - 1 ∀ i, X_{i j} = -1 ∀ i j ∈ E(Gᶜ) }`. -/
@[expose] noncomputable def lovaszThetaDual {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = t - 1) ∧
    (∀ i j, Gᶜ.Adj i j → X i j = -1)}

/-- Orthonormal-representation infimum formulation of Lovász theta `ϑ(G)`. -/
@[expose] noncomputable def lovaszThetaRep {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)),
    G.IsOrthonormalRepresentation u ∧ ‖c‖ = 1 ∧ ∀ v, 1 ≤ t * ⟪c, u v⟫ ^ 2}

/-- Schrijver's variant `ϑ'(G)` adding entrywise nonnegativity `X_{i j} ≥ 0` to the primal SDP. -/
@[expose] noncomputable def schrijverTheta (G : SimpleGraph V) : ℝ :=
  sSup {v : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧ (∀ i j, 0 ≤ X i j) ∧
    (∀ i j, G.Adj i j → X i j = 0) ∧ v = ∑ i, ∑ j, X i j}

/-- Trace of the product of two real positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef_real {X Y : Matrix V V ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  classical
  have hHX := hX.isHermitian
  let U : Matrix V V ℝ := hHX.eigenvectorUnitary
  have hspec : X = U * Matrix.diagonal hHX.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hHX.spectral_theorem
  have htr : (X * Y).trace = ∑ i : V, hHX.eigenvalues i * (Uᴴ * Y * U) i i := by
    calc
      (X * Y).trace = (U * Matrix.diagonal hHX.eigenvalues * Uᴴ * Y).trace :=
        congrArg Matrix.trace (congrArg (· * Y) hspec)
      _ = (Matrix.diagonal hHX.eigenvalues * (Uᴴ * Y * U)).trace := by
            rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
            simp only [Matrix.mul_assoc]
      _ = ∑ i : V, hHX.eigenvalues i * (Uᴴ * Y * U) i i := by
            rw [Matrix.trace]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX.eigenvalues_nonneg i) ?_
  have hY' : (Uᴴ * Y * U).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hY.conjTranspose_mul_mul_same U
  exact hY'.diag_nonneg

/-- Weak duality: every primal-feasible `X` and dual-feasible `(t, Y)` satisfy `∑ X_{ij} ≤ t`. -/
theorem sum_le_of_primal_dual {G : SimpleGraph V} {X Y : Matrix V V ℝ} {t : ℝ}
    (hX : X.PosSemidef) (hXtr : X.trace = 1) (hXadj : ∀ i j, G.Adj i j → X i j = 0)
    (hY : Y.PosSemidef) (hYdiag : ∀ i, Y i i = t - 1)
    (hYadj : ∀ i j, Gᶜ.Adj i j → Y i j = -1) :
    ∑ i, ∑ j, X i j ≤ t := by
  classical
  have htr : 0 ≤ (X * Y).trace := trace_mul_nonneg_of_posSemidef_real hX hY
  have heval : (X * Y).trace = t - ∑ i, ∑ j, X i j := by
    have h1 : (X * Y).trace = ∑ i : V, ∑ j : V, X i j * Y j i := by
      rw [Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]
    have hterm : ∀ i j : V, X i j * Y j i = (if i = j then t * X i i else 0) - X i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, hYdiag i]; ring
      · simp only [hij, ↓reduceIte, zero_sub]
        by_cases hadj : G.Adj i j
        · rw [hXadj i j hadj]; ring
        · have hc : Gᶜ.Adj j i := by
            rw [SimpleGraph.compl_adj]
            exact ⟨Ne.symm hij, fun h ↦ hadj h.symm⟩
          rw [hYadj j i hc]; ring
    rw [h1]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdiag : (∑ i : V, ∑ j : V, if i = j then t * X i i else 0) = t := by
      have hinner : ∀ i : V, (∑ j : V, if i = j then t * X i i else 0) = t * X i i := fun i ↦ by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
        simp
      simp_rw [hinner, ← Finset.mul_sum]
      change t * X.trace = t
      rw [hXtr, mul_one]
    rw [hdiag]
  linarith

/-- Nonemptiness of the primal feasible set for a nonempty finite graph. -/
private theorem primal_nonempty [Nonempty V] (G : SimpleGraph V) :
    {v : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧ v = ∑ i, ∑ j, X i j}.Nonempty := by
  classical
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨1, (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ),
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr hcard.le), ?_, fun i j hadj ↦ ?_, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard.ne']
  · simp [Matrix.one_apply_ne hadj.ne]
  · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- Nonemptiness of the dual feasible set for any finite graph. -/
private theorem dual_nonempty {V : Type*} [Finite V] (G : SimpleGraph V) :
    {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = t - 1) ∧
      (∀ i j, Gᶜ.Adj i j → X i j = -1)}.Nonempty := by
  classical
  have := Fintype.ofFinite V
  let n : ℝ := Fintype.card V
  refine ⟨n, n • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)), ?_, fun i ↦ by simp [n],
    fun i j hadj ↦ by simp [Matrix.one_apply_ne hadj.ne]⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; simp [Matrix.one_apply, eq_comm]
  · intro x
    simp only [star_trivial]
    have hdot : x ⬝ᵥ ((n • (1 : Matrix V V ℝ) - Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ x) =
        n * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [sq, dotProduct, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hdot]
    have hcs : (∑ i : V, x i) ^ 2 ≤ n * ∑ i : V, x i ^ 2 := by
      have hnn : 0 ≤ ∑ i : V, ∑ j : V, (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have h1 : ∀ i : V, ∑ j : V, (x i - x j) ^ 2 =
          n * x i ^ 2 - 2 * x i * (∑ j : V, x j) + ∑ j : V, x j ^ 2 := fun i ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rfl
      have h2 : ∑ i : V, (2 * x i) = 2 * ∑ i : V, x i := (Finset.mul_sum ..).symm
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h2] at hnn
      change 0 ≤ n * ∑ i, x i ^ 2 - 2 * (∑ i, x i) * (∑ j, x j) + n * ∑ i, x i ^ 2 at hnn
      nlinarith
    linarith

/-- Lower bound `1 ≤ t` for any dual-feasible value on a nonempty graph. -/
private theorem one_le_of_dual {V : Type*} [Nonempty V] {t : ℝ} {Y : Matrix V V ℝ}
    (hY : Y.PosSemidef) (hYdiag : ∀ i, Y i i = t - 1) : 1 ≤ t := by
  have h0 : 0 ≤ Y (Classical.arbitrary V) (Classical.arbitrary V) := hY.diag_nonneg
  rw [hYdiag] at h0
  linarith

/-- Weak duality between `lovaszThetaPrimal` and `lovaszThetaDual`. -/
theorem lovaszThetaPrimal_le_lovaszThetaDual [Nonempty V] (G : SimpleGraph V) :
    lovaszThetaPrimal G ≤ lovaszThetaDual G := by
  refine csSup_le (primal_nonempty G) ?_
  rintro v ⟨X, hX, hXtr, hXadj, rfl⟩
  refine le_csInf (dual_nonempty G) ?_
  rintro t ⟨Y, hY, hYdiag, hYadj⟩
  exact sum_le_of_primal_dual hX hXtr hXadj hY hYdiag hYadj

/-- `1 ≤ lovaszThetaPrimal G` on any nonempty finite graph. -/
theorem one_le_lovaszThetaPrimal [Nonempty V] (G : SimpleGraph V) : 1 ≤ lovaszThetaPrimal G := by
  classical
  obtain ⟨t, Y, hY, hYdiag, hYadj⟩ := dual_nonempty G
  have hbdd : BddAbove {v : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧ v = ∑ i, ∑ j, X i j} :=
    ⟨t, fun _ ⟨X, hX, hXtr, hXadj, hv⟩ ↦ hv ▸ sum_le_of_primal_dual hX hXtr hXadj hY hYdiag hYadj⟩
  have hmem : (1 : ℝ) ∈ {v : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧ v = ∑ i, ∑ j, X i j} := by
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨(Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ),
      Matrix.PosSemidef.one.smul (inv_nonneg.mpr hcard.le), ?_,
      fun i j hadj ↦ by simp [Matrix.one_apply_ne hadj.ne], ?_⟩
    · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard.ne']
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  exact le_csSup hbdd hmem

/-- `lovaszThetaDual G = lovaszThetaRep G` for every nonempty finite graph `G`. -/
theorem lovaszThetaDual_eq_lovaszThetaRep {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    lovaszThetaDual G = lovaszThetaRep G := by
  classical
  have := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · -- `lovaszThetaDual G ≤ lovaszThetaRep G`
    have hbdd : BddBelow {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = t - 1) ∧
        (∀ i j, Gᶜ.Adj i j → X i j = -1)} :=
      ⟨1, fun t ⟨Y, hY, hYdiag, _⟩ ↦ one_le_of_dual hY hYdiag⟩
    have hne_feas : {t : ℝ | 0 < t ∧ ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d))
        (c : EuclideanSpace ℝ (Fin d)),
        G.IsOrthonormalRepresentation u ∧ ‖c‖ = 1 ∧ ∀ v, 1 ≤ t * ⟪c, u v⟫ ^ 2}.Nonempty := by
      refine ⟨Fintype.card V, Nat.cast_pos.mpr Fintype.card_pos, Fintype.card V,
        fun v ↦ EuclideanSpace.single (Fintype.equivFin V v) 1,
        WithLp.toLp 2 fun _ ↦ (Real.sqrt (Fintype.card V))⁻¹,
        ⟨fun v ↦ by simp, fun v w hvw _ ↦ by
          rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single,
            Pi.single_eq_of_ne ((Fintype.equivFin V).injective.ne hvw), mul_zero]⟩,
        ?_, fun v ↦ ?_⟩
      · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        rw [EuclideanSpace.norm_eq]
        simp [inv_pow, Real.sq_sqrt hpos.le]
      · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        rw [EuclideanSpace.inner_single_right]
        simp
    refine le_csInf hne_feas ?_
    rintro t ⟨ht, d, u, c, hu, hc, hbound⟩
    refine csInf_le hbdd ?_
    let w : V → EuclideanSpace ℝ (Fin d) := fun i ↦ (⟪c, u i⟫⁻¹) • u i - c
    have hcu_ne : ∀ i, ⟪c, u i⟫ ≠ 0 := fun i h0 ↦ by
      have h1 := hbound i; rw [h0] at h1; norm_num at h1
    let Y₀ : Matrix V V ℝ := Matrix.of fun i j ↦ ⟪w i, w j⟫
    have hY₀_psd : Y₀.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j; simp [Y₀, real_inner_comm]
      · intro x
        have hdot : x ⬝ᵥ (Y₀ *ᵥ x) = ‖∑ i : V, x i • w i‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
          rw [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [Y₀, Matrix.of_apply]; ring
        simp only [star_trivial]
        rw [hdot]; exact sq_nonneg _
    have hY₀_diag : ∀ i, Y₀ i i ≤ t - 1 := fun i ↦ by
      have h1 : Y₀ i i = (⟪c, u i⟫ ^ 2)⁻¹ - 1 := by
        simp only [Y₀, Matrix.of_apply, w, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hu.norm_eq_one, hc, one_pow,
          mul_one, real_inner_comm c (u i)]
        have hne := hcu_ne i
        field_simp [hne]; ring
      rw [h1]
      have hb := hbound i
      have hsq_pos : 0 < ⟪c, u i⟫ ^ 2 := sq_pos_of_ne_zero (hcu_ne i)
      have hle : (⟪c, u i⟫ ^ 2)⁻¹ ≤ t := by
        rw [inv_le_iff_one_le_mul₀ hsq_pos]; exact hb
      linarith
    let D : Matrix V V ℝ := Matrix.diagonal fun i ↦ (t - 1) - Y₀ i i
    have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      linarith [hY₀_diag i]
    refine ⟨Y₀ + D, hY₀_psd.add hD_psd, fun i ↦ by simp [D], fun i j hadj ↦ ?_⟩
    rw [SimpleGraph.compl_adj] at hadj
    have horth : ⟪u i, u j⟫ = 0 := hu.inner_eq_zero hadj.1 hadj.2
    have hY₀_ij : Y₀ i j = -1 := by
      simp only [Y₀, Matrix.of_apply, w, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, conj_trivial, horth, real_inner_self_eq_norm_sq, hc, one_pow,
        real_inner_comm c (u i)]
      have hi := hcu_ne i
      have hj := hcu_ne j
      field_simp [hi, hj]; ring
    simp [D, Matrix.diagonal_apply_ne _ hadj.1, hY₀_ij]
  · -- `lovaszThetaRep G ≤ lovaszThetaDual G`
    have hbdd_rep : BddBelow {t : ℝ | 0 < t ∧ ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d))
        (c : EuclideanSpace ℝ (Fin d)),
        G.IsOrthonormalRepresentation u ∧ ‖c‖ = 1 ∧ ∀ v, 1 ≤ t * ⟪c, u v⟫ ^ 2} :=
      ⟨0, fun _ ht ↦ ht.1.le⟩
    refine le_csInf (dual_nonempty G) ?_
    rintro t ⟨Y, hY, hYdiag, hYadj⟩
    have ht1 : 1 ≤ t := one_le_of_dual hY hYdiag
    have ht : 0 < t := by linarith
    have hH := hY.isHermitian
    let U : Matrix V V ℝ := hH.eigenvectorUnitary
    have hY_eq : Y = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    let a : V → EuclideanSpace ℝ V := fun i ↦
      WithLp.toLp 2 fun k ↦ Real.sqrt (hH.eigenvalues k) * U i k
    have ha_inner : ∀ i j : V, ⟪a i, a j⟫ = Y i j := fun i j ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hspec := congrFun (congrFun hY_eq i) j
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        a, star_trivial]
      calc
        ∑ k : V, Real.sqrt (hH.eigenvalues k) * U j k * (Real.sqrt (hH.eigenvalues k) * U i k)
            = ∑ k : V, U i k * hH.eigenvalues k * U j k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) =
                  hH.eigenvalues k := Real.mul_self_sqrt (hY.eigenvalues_nonneg k)
              calc
                Real.sqrt (hH.eigenvalues k) * U j k * (Real.sqrt (hH.eigenvalues k) * U i k)
                    = U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) *
                        U j k := by ring
                _ = U i k * hH.eigenvalues k * U j k := by rw [hsq]
        _ = ∑ k : V, (∑ l : V, U i l * if l = k then hH.eigenvalues l else 0) * U j k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 1
              rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
              simp
    let e : V ⊕ Unit ≃ Fin (Fintype.card (V ⊕ Unit)) := Fintype.equivFin (V ⊕ Unit)
    let u0 : V → EuclideanSpace ℝ (V ⊕ Unit) := fun i ↦
      (Real.sqrt t)⁻¹ • WithLp.toLp 2 (Sum.elim (a i).ofLp (fun _ ↦ (1 : ℝ)))
    let c0 : EuclideanSpace ℝ (V ⊕ Unit) := EuclideanSpace.single (Sum.inr ()) 1
    have hu0_inner : ∀ i j, ⟪u0 i, u0 j⟫ = t⁻¹ * (Y i j + 1) := fun i j ↦ by
      simp only [u0, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt ht.le]
      have hsum : ⟪(WithLp.toLp 2 (Sum.elim (a i).ofLp fun _ ↦ (1 : ℝ)) :
            EuclideanSpace ℝ (V ⊕ Unit)),
          WithLp.toLp 2 (Sum.elim (a j).ofLp fun _ ↦ (1 : ℝ))⟫ = Y i j + 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
        simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
          Sum.elim_inr, star_trivial, mul_one]
        have h1 : (∑ k : V, (a j).ofLp k * (a i).ofLp k) = ⟪a i, a j⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp
        rw [h1, ha_inner]
      rw [hsum, ← mul_assoc, hsq]
    have hre_inner : ∀ x y : EuclideanSpace ℝ (V ⊕ Unit),
        ⟪(WithLp.toLp 2 fun k ↦ x.ofLp (e.symm k) :
            EuclideanSpace ℝ (Fin (Fintype.card (V ⊕ Unit)))),
          WithLp.toLp 2 fun k ↦ y.ofLp (e.symm k)⟫ = ⟪x, y⟫ := fun x y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      exact Equiv.sum_comp e.symm fun p ↦ star (y.ofLp p) * x.ofLp p
    let u : V → EuclideanSpace ℝ (Fin (Fintype.card (V ⊕ Unit))) :=
      fun i ↦ WithLp.toLp 2 fun k ↦ (u0 i).ofLp (e.symm k)
    let c : EuclideanSpace ℝ (Fin (Fintype.card (V ⊕ Unit))) :=
      WithLp.toLp 2 fun k ↦ c0.ofLp (e.symm k)
    have hu_rep : G.IsOrthonormalRepresentation u :=
      ⟨fun i ↦ by
        have hsq : ‖u i‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hre_inner, hu0_inner, hYdiag i]
          field_simp [ht.ne']; ring
        nlinarith [norm_nonneg (u i)],
      fun i j hij hnot ↦ by
        have hcadj : Gᶜ.Adj i j := by rw [SimpleGraph.compl_adj]; exact ⟨hij, hnot⟩
        rw [hre_inner, hu0_inner, hYadj i j hcadj]; ring⟩
    have hc_norm : ‖c‖ = 1 := by
      have hsq : ‖c‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hre_inner, real_inner_self_eq_norm_sq]
        simp [c0]
      nlinarith [norm_nonneg c]
    refine csInf_le hbdd_rep ⟨ht, Fintype.card (V ⊕ Unit), u, c, hu_rep, hc_norm, fun i ↦ ?_⟩
    have hcu : ⟪c, u i⟫ = (Real.sqrt t)⁻¹ := by
      rw [hre_inner]
      simp [c0, u0, EuclideanSpace.inner_single_left]
    rw [hcu, inv_pow, Real.sq_sqrt ht.le, mul_inv_cancel₀ ht.ne']

/-- Comparison with `CslibFrontier`'s `SimpleGraph.lovaszTheta`:
`G.lovaszTheta ≤ lovaszThetaDual G`. -/
theorem lovaszTheta_le_lovaszThetaDual {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.lovaszTheta ≤ lovaszThetaDual G := by
  classical
  have := Fintype.ofFinite V
  refine le_csInf (dual_nonempty G) ?_
  rintro t ⟨Y, hY, hYdiag, hYadj⟩
  have ht1 : 1 ≤ t := one_le_of_dual hY hYdiag
  have ht : 0 < t := by linarith
  have hH := hY.isHermitian
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  have hY_eq : Y = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  let a : V → EuclideanSpace ℝ V := fun i ↦
    WithLp.toLp 2 fun k ↦ Real.sqrt (hH.eigenvalues k) * U i k
  have ha_inner : ∀ i j : V, ⟪a i, a j⟫ = Y i j := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hspec := congrFun (congrFun hY_eq i) j
    rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      a, star_trivial]
    calc
      ∑ k : V, Real.sqrt (hH.eigenvalues k) * U j k * (Real.sqrt (hH.eigenvalues k) * U i k)
          = ∑ k : V, U i k * hH.eigenvalues k * U j k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) =
                hH.eigenvalues k := Real.mul_self_sqrt (hY.eigenvalues_nonneg k)
            calc
              Real.sqrt (hH.eigenvalues k) * U j k * (Real.sqrt (hH.eigenvalues k) * U i k)
                  = U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) *
                      U j k := by ring
              _ = U i k * hH.eigenvalues k * U j k := by rw [hsq]
      _ = ∑ k : V, (∑ l : V, U i l * if l = k then hH.eigenvalues l else 0) * U j k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
            simp
  let u : V → EuclideanSpace ℝ (V ⊕ Unit) := fun i ↦
    (Real.sqrt t)⁻¹ • WithLp.toLp 2 (Sum.elim (a i).ofLp (fun _ ↦ (1 : ℝ)))
  let c : EuclideanSpace ℝ (V ⊕ Unit) := EuclideanSpace.single (Sum.inr ()) 1
  have hu_inner : ∀ i j, ⟪u i, u j⟫ = t⁻¹ * (Y i j + 1) := fun i j ↦ by
    simp only [u, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ht.le]
    have hsum : ⟪(WithLp.toLp 2 (Sum.elim (a i).ofLp fun _ ↦ (1 : ℝ)) :
          EuclideanSpace ℝ (V ⊕ Unit)),
        WithLp.toLp 2 (Sum.elim (a j).ofLp fun _ ↦ (1 : ℝ))⟫ = Y i j + 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
        Sum.elim_inr, star_trivial, mul_one]
      have h1 : (∑ k : V, (a j).ofLp k * (a i).ofLp k) = ⟪a i, a j⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp
      rw [h1, ha_inner]
    rw [hsum, ← mul_assoc, hsq]
  have hu_rep : G.IsOrthonormalRepresentation u :=
    ⟨fun i ↦ by
      have hsq : ‖u i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hu_inner, hYdiag i]
        field_simp [ht.ne']; ring
      nlinarith [norm_nonneg (u i)],
    fun i j hij hnot ↦ by
      have hcadj : Gᶜ.Adj i j := by rw [SimpleGraph.compl_adj]; exact ⟨hij, hnot⟩
      rw [hu_inner, hYadj i j hcadj]; ring⟩
  refine SimpleGraph.lovaszTheta_le_of_rep hu_rep (c := c) (by simp [c]) ht fun i ↦ ?_
  have hcu : ⟪c, u i⟫ = (Real.sqrt t)⁻¹ := by
    simp [c, u, EuclideanSpace.inner_single_left]
  rw [hcu, inv_pow, Real.sq_sqrt ht.le, mul_inv_cancel₀ ht.ne']

/-- **Strong duality for Lovász theta** (eq. (1)): `lovaszThetaPrimal G = lovaszThetaDual G`. -/
theorem lovaszThetaPrimal_eq_lovaszThetaDual [Nonempty V] (G : SimpleGraph V) :
    lovaszThetaPrimal G = lovaszThetaDual G := by
  classical
  refine le_antisymm (lovaszThetaPrimal_le_lovaszThetaDual G) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set t₀ := lovaszThetaPrimal G + ε
  have ht₀_gt1 : 1 < t₀ := by linarith [one_le_lovaszThetaPrimal G]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let K : Set (Matrix V V ℝ) := {X | X.PosSemidef ∧ X.trace = 1}
  let A : Set (Matrix V V ℝ) := {X | (∀ i j, G.Adj i j → X i j = 0) ∧ ∑ i, ∑ j, X i j = t₀}
  have hK_conv : Convex ℝ K := by
    intro X hX Y hY a b ha hb hab
    refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, hab]
  have hK_closed : IsClosed K := by
    have hpsd_closed : IsClosed {X : Matrix V V ℝ | X.PosSemidef} := by
      have heq : {X : Matrix V V ℝ | X.PosSemidef} =
          (⋂ i : V, ⋂ j : V, {X : Matrix V V ℝ | X i j = X j i}) ∩
          (⋂ x : V → ℝ, {X : Matrix V V ℝ | 0 ≤ x ⬝ᵥ (X *ᵥ x)}) := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          refine ⟨fun i j ↦ ?_, fun x ↦ by simpa using h.dotProduct_mulVec_nonneg x⟩
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.isHermitian.eq j) i
        · rintro ⟨hsym, hnn⟩
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ hnn
          ext i j; simp [Matrix.conjTranspose_apply, hsym j i]
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq ((continuous_apply j).comp (continuous_apply i))
            ((continuous_apply i).comp (continuous_apply j)))
        (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    have htr_closed : IsClosed {X : Matrix V V ℝ | X.trace = 1} :=
      isClosed_eq (by unfold Matrix.trace; fun_prop) continuous_const
    exact hpsd_closed.inter htr_closed
  have hK_comp : IsCompact K := by
    let B : Set (Matrix V V ℝ) :=
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : K ⊆ B := by
      intro X ⟨hX, hXtr⟩ i _ j _
      have hdiag_nn : ∀ k : V, 0 ≤ X k k := fun k ↦ hX.diag_nonneg
      have hdiag_le : ∀ k : V, X k k ≤ 1 := fun k ↦
        (Finset.single_le_sum (fun r _ ↦ hdiag_nn r) (Finset.mem_univ k)).trans_eq hXtr
      -- For `e_i ± e_j`, `(e_i ± e_j)ᵀ X (e_i ± e_j) = X_{ii} + X_{jj} ± 2 X_{ij} ≥ 0`.
      have hplus : 0 ≤ X i i + X j j + 2 * X i j := by
        have h := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
        have hsym : X j i = X i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.isHermitian.eq i) j
        have hcalc : star (Pi.single i 1 + Pi.single j 1 : V → ℝ) ⬝ᵥ
            (X *ᵥ (Pi.single i 1 + Pi.single j 1)) = X i i + X j j + 2 * X i j := by
          simp only [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
            Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hsym]
          ring
        linarith
      have hminus : 0 ≤ X i i + X j j - 2 * X i j := by
        have h := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
        have hsym : X j i = X i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.isHermitian.eq i) j
        have hcalc : star (Pi.single i 1 - Pi.single j 1 : V → ℝ) ⬝ᵥ
            (X *ᵥ (Pi.single i 1 - Pi.single j 1)) = X i i + X j j - 2 * X i j := by
          simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
            Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hsym]
          ring
        linarith
      exact ⟨by linarith [hdiag_le i, hdiag_le j], by linarith [hdiag_le i, hdiag_le j]⟩
    exact hB.of_isClosed_subset hK_closed hsub
  have hA_conv : Convex ℝ A := by
    intro X hX Y hY a b _ _ hab
    refine ⟨fun i j hadj ↦ by simp [hX.1 i j hadj, hY.1 i j hadj], ?_⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hX.2, hY.2]
    linear_combination t₀ * hab
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {X : Matrix V V ℝ | ∀ i j, G.Adj i j → X i j = 0} := by
      have heq : {X : Matrix V V ℝ | ∀ i j, G.Adj i j → X i j = 0} =
          ⋂ i : V, ⋂ j : V, ⋂ _ : G.Adj i j, {X : Matrix V V ℝ | X i j = 0} := by
        ext X; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
    have h2 : IsClosed {X : Matrix V V ℝ | ∑ i, ∑ j, X i j = t₀} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hdisj : Disjoint K A := by
    rw [Set.disjoint_left]
    intro X hXK hXA
    obtain ⟨t, Y, hY, hYdiag, hYadj⟩ := dual_nonempty G
    have hbdd : BddAbove {v : ℝ | ∃ Z : Matrix V V ℝ, Z.PosSemidef ∧ Z.trace = 1 ∧
        (∀ i j, G.Adj i j → Z i j = 0) ∧ v = ∑ i, ∑ j, Z i j} :=
      ⟨t, fun _ ⟨Z, hZ, hZtr, hZadj, hv⟩ ↦ hv ▸ sum_le_of_primal_dual hZ hZtr hZadj hY hYdiag hYadj⟩
    have hle : t₀ ≤ lovaszThetaPrimal G :=
      le_csSup hbdd ⟨X, hXK.1, hXK.2, hXA.1, hXA.2.symm⟩
    linarith
  have : LocallyConvexSpace ℝ (Matrix V V ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (V → V → ℝ))
  obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hA_conv hA_closed hdisj
  let M : Matrix V V ℝ := Matrix.of fun i j ↦ f (Matrix.single i j 1)
  have hf_eq : ∀ X : Matrix V V ℝ, f X = ∑ i, ∑ j, M i j * X i j := fun X ↦ by
    have hX : X = ∑ i : V, ∑ j : V, X i j • Matrix.single i j (1 : ℝ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [hi]) (by simp)]
      rw [Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, smul_eq_mul, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let S : Matrix V V ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
  have hS_symm : Sᵀ = S := by
    ext i j; simp [S, add_comm]
  let g : Matrix V V ℝ → ℝ := fun X ↦ ∑ i, ∑ j, S i j * X i j
  have hg_eq : ∀ X : Matrix V V ℝ, g X = (f X + f Xᵀ) / 2 := fun X ↦ by
    simp only [g, S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      hf_eq]
    have hT : (∑ i : V, ∑ j : V, M i j * X j i) = ∑ i : V, ∑ j : V, M j i * X i j := by
      rw [Finset.sum_comm]
    rw [hT, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_K : ∀ X ∈ K, g X < u := fun X hX ↦ by
    have hXT : Xᵀ = X := by simpa using hX.1.isHermitian.eq
    rw [hg_eq, hXT]; linarith [hfu X hX]
  have hg_A : ∀ X ∈ A, v < g X := fun X hX ↦ by
    have hXT : Xᵀ ∈ A :=
      ⟨fun i j hadj ↦ hX.1 j i hadj.symm, by rw [← hX.2]; exact Finset.sum_comm⟩
    rw [hg_eq]; linarith [hvf X hX, hvf Xᵀ hXT]
  let X₀ : Matrix V V ℝ := (t₀ / Fintype.card V) • (1 : Matrix V V ℝ)
  have hX₀ : X₀ ∈ A := by
    refine ⟨fun i j hadj ↦ by simp [X₀, Matrix.one_apply_ne hadj.ne], ?_⟩
    simp only [X₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  have hg_dir : ∀ H : Matrix V V ℝ,
      (∀ i j, G.Adj i j → H i j = 0) → (∑ i, ∑ j, H i j = 0) → g H = 0 := by
    intro H hHadj hHsum
    by_contra hne
    let r : ℝ := (v - g X₀) / g H
    have hmem : X₀ + r • H ∈ A := by
      refine ⟨fun i j hadj ↦ by simp [hX₀.1 i j hadj, hHadj i j hadj], ?_⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hX₀.2, hHsum, mul_zero, add_zero]
    have hgt := hg_A (X₀ + r • H) hmem
    have hlin : g (X₀ + r • H) = g X₀ + r * g H := by
      simp only [g, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, div_mul_cancel₀ _ hne] at hgt
    linarith
  have hsum_single : ∀ p q : V, ∑ a : V, ∑ b : V, Matrix.single p q (1 : ℝ) a b = 1 := fun p q ↦ by
    simp only [Matrix.single_apply]
    rw [Finset.sum_eq_single p (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (by simp)]
    rw [Finset.sum_eq_single q (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp
  have hg_single : ∀ p q : V, g (Matrix.single p q (1 : ℝ)) = S p q := fun p q ↦ by
    simp only [g, Matrix.single_apply]
    rw [Finset.sum_eq_single p (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (by simp)]
    rw [Finset.sum_eq_single q (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp
  let i₀ : V := Classical.arbitrary V
  set α := S i₀ i₀
  have hS_diag : ∀ i : V, S i i = α := fun i ↦ by
    have h0 := hg_dir (Matrix.single i i 1 - Matrix.single i₀ i₀ 1)
      (fun a b hab ↦ by
        have h1 : ¬(i = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact hab.ne rfl
        have h2 : ¬(i₀ = a ∧ i₀ = b) := by rintro ⟨rfl, rfl⟩; exact hab.ne rfl
        simp [h1, h2])
      (by simp [Finset.sum_sub_distrib, hsum_single])
    have hgcalc : g (Matrix.single i i 1 - Matrix.single i₀ i₀ 1) = S i i - S i₀ i₀ := by
      simp only [g, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) (hg_single i i) (hg_single i₀ i₀)
    linarith
  have hS_nonedge : ∀ i j : V, Gᶜ.Adj i j → S i j = α := fun i j hadj ↦ by
    rw [SimpleGraph.compl_adj] at hadj
    let H : Matrix V V ℝ := Matrix.single i j 1 + Matrix.single j i 1 - 2 • Matrix.single i i 1
    have hHadj : ∀ a b, G.Adj a b → H a b = 0 := fun a b hab ↦ by
      have h1 : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hadj.2 hab
      have h2 : ¬ (j = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact hadj.2 hab.symm
      have h3 : ¬ (i = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact hab.ne rfl
      simp [H, h1, h2, h3]
    have hHsum : ∑ a, ∑ b, H a b = 0 := by
      have h2 : ∑ a : V, ∑ b : V, (2 • Matrix.single i i (1 : ℝ)) a b = 2 := by
        simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, hsum_single,
          mul_one]
      simp only [H, Matrix.sub_apply, Matrix.add_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hsum_single, h2]
      norm_num
    have h0 := hg_dir H hHadj hHsum
    have hgcalc : g H = S i j + S j i - 2 * S i i := by
      have h2 : ∑ a : V, ∑ b : V, S a b * (2 • Matrix.single i i (1 : ℝ)) a b = 2 * S i i := by
        have hEq : ∑ a : V, ∑ b : V, S a b * (2 • Matrix.single i i (1 : ℝ)) a b =
            2 * g (Matrix.single i i (1 : ℝ)) := by
          simp only [g, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp; ring
        rw [hEq, hg_single i i]
      simp only [g, H, Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, h2]
      rw [show (∑ a, ∑ b, S a b * Matrix.single i j (1 : ℝ) a b) = S i j from hg_single i j,
        show (∑ a, ∑ b, S a b * Matrix.single j i (1 : ℝ) a b) = S j i from hg_single j i]
    have hsym : S j i = S i j := by simpa using congrFun (congrFun hS_symm i) j
    linarith [hS_diag i]
  have hX₁ : (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) ∈ K :=
    ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr hcard.le), by
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard.ne']⟩
  have hgX₁ : g ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)) = α := by
    simp only [g, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hS_diag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard.ne']
  have hgX₀ : g X₀ = α * t₀ := by
    simp only [g, X₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hS_diag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard.ne']
  have hα_lt : α < u := hgX₁ ▸ hg_K _ hX₁
  have hαt₀_gt : v < α * t₀ := hgX₀ ▸ hg_A X₀ hX₀
  have hα_pos : 0 < α := by nlinarith
  let Y : Matrix V V ℝ := t₀ • (1 : Matrix V V ℝ) - α⁻¹ • S
  have hY_psd : Y.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      have hsym : S j i = S i j := by simpa using congrFun (congrFun hS_symm i) j
      simp [Y, Matrix.one_apply, eq_comm, hsym]
    · intro x
      by_cases hx : ∑ i, x i ^ 2 = 0
      · have hx0 : x = 0 := funext fun i ↦ by
          have hsq : x i ^ 2 ≤ 0 :=
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans_eq hx
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
        simp [hx0]
      · have hnorm_pos : 0 < ∑ i, x i ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (Ne.symm hx)
        let Xx : Matrix V V ℝ := (∑ i, x i ^ 2)⁻¹ • Matrix.vecMulVec x x
        have hXx_mem : Xx ∈ K := by
          refine ⟨(Matrix.posSemidef_vecMulVec_self_star x).smul (inv_nonneg.mpr hnorm_pos.le), ?_⟩
          rw [Matrix.trace_smul, Matrix.trace, smul_eq_mul]
          have htr : (∑ i : V, (Matrix.vecMulVec x x).diag i) = ∑ i : V, x i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply, sq]
          rw [htr, inv_mul_cancel₀ hnorm_pos.ne']
        have hgXx : g Xx = (∑ i, x i ^ 2)⁻¹ * (x ⬝ᵥ (S *ᵥ x)) := by
          simp only [g, Xx, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct,
            Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hlt : (∑ i, x i ^ 2)⁻¹ * (x ⬝ᵥ (S *ᵥ x)) < u := hgXx ▸ hg_K Xx hXx_mem
        have hSbound : x ⬝ᵥ (S *ᵥ x) ≤ α * t₀ * (∑ i, x i ^ 2) := by
          have h1 : x ⬝ᵥ (S *ᵥ x) < u * (∑ i, x i ^ 2) := by
            have := mul_lt_mul_of_pos_left hlt hnorm_pos
            rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_comm] at this
          nlinarith
        have hYeval : x ⬝ᵥ (Y *ᵥ x) = t₀ * (∑ i, x i ^ 2) - α⁻¹ * (x ⬝ᵥ (S *ᵥ x)) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          congr 2
          rw [dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [star_trivial]
        rw [hYeval]
        have hmul := mul_le_mul_of_nonneg_left hSbound (inv_nonneg.mpr hα_pos.le)
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul
        linarith
  have hbdd : BddBelow {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = t - 1) ∧
      (∀ i j, Gᶜ.Adj i j → X i j = -1)} :=
    ⟨1, fun t ⟨Z, hZ, hZdiag, _⟩ ↦ one_le_of_dual hZ hZdiag⟩
  refine csInf_le hbdd ⟨Y, hY_psd, fun i ↦ ?_, fun i j hadj ↦ ?_⟩
  · simp [Y, hS_diag i, inv_mul_cancel₀ hα_pos.ne']
  · simp [Y, Matrix.one_apply_ne hadj.ne, hS_nonedge i j hadj, inv_mul_cancel₀ hα_pos.ne']

/-- Equivalence of primal SDP and orthonormal-representation Lovász theta. -/
theorem lovaszThetaPrimal_eq_lovaszThetaRep [Nonempty V] (G : SimpleGraph V) :
    lovaszThetaPrimal G = lovaszThetaRep G :=
  (lovaszThetaPrimal_eq_lovaszThetaDual G).trans (lovaszThetaDual_eq_lovaszThetaRep G)

/-- Comparison with `CslibFrontier`'s `SimpleGraph.lovaszTheta`:
`G.lovaszTheta ≤ lovaszThetaPrimal G`. -/
theorem lovaszTheta_le_lovaszThetaPrimal [Nonempty V] (G : SimpleGraph V) :
    G.lovaszTheta ≤ lovaszThetaPrimal G := by
  rw [lovaszThetaPrimal_eq_lovaszThetaDual]
  exact lovaszTheta_le_lovaszThetaDual G

/-- Every primal-feasible matrix gives a lower bound on `lovaszThetaPrimal G`. -/
theorem sum_le_lovaszThetaPrimal {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hXtr : X.trace = 1) (hXadj : ∀ i j, G.Adj i j → X i j = 0) :
    ∑ i, ∑ j, X i j ≤ lovaszThetaPrimal G := by
  obtain ⟨t, Y, hY, hYdiag, hYadj⟩ := dual_nonempty G
  have hbdd : BddAbove {v : ℝ | ∃ Z : Matrix V V ℝ, Z.PosSemidef ∧ Z.trace = 1 ∧
      (∀ i j, G.Adj i j → Z i j = 0) ∧ v = ∑ i, ∑ j, Z i j} :=
    ⟨t, fun _ ⟨Z, hZ, hZtr, hZadj, hv⟩ ↦ hv ▸ sum_le_of_primal_dual hZ hZtr hZadj hY hYdiag hYadj⟩
  exact le_csSup hbdd ⟨X, hX, hXtr, hXadj, rfl⟩

end LovaszSDP

section TransitiveGraphs

variable {V : Type*}

/-- A graph `G` is vertex-transitive if its automorphism group acts transitively on `V`. -/
@[expose] def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ σ : G ≃g G, σ u = v

/-- A graph `G` is edge-transitive if its automorphism group acts transitively on oriented edges. -/
@[expose] def IsEdgeTransitive (G : SimpleGraph V) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ σ : G ≃g G, σ u₁ = u₂ ∧ σ v₁ = v₂

open scoped Classical in
/-- Largest eigenvalue `λ₁` of the real adjacency matrix of a finite nonempty graph. -/
noncomputable def maxAdjEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℝ :=
  have hH : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  (Finset.univ.image hH.eigenvalues).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

open scoped Classical in
/-- Smallest eigenvalue `λₙ` of the real adjacency matrix of a finite nonempty graph. -/
noncomputable def minAdjEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℝ :=
  have hH : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  (Finset.univ.image hH.eigenvalues).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)

open scoped Classical in
/-- Every eigenvalue of `G.adjMatrix ℝ` lies in `[minAdjEigenvalue G, maxAdjEigenvalue G]`. -/
theorem minAdjEigenvalue_le_eigenvalue [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (i : V) :
    minAdjEigenvalue G ≤
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

open scoped Classical in
theorem eigenvalue_le_maxAdjEigenvalue [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (i : V) :
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i ≤
      maxAdjEigenvalue G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

open scoped Classical in
/-- There exists a unit eigenvector of `G.adjMatrix ℝ` with eigenvalue `minAdjEigenvalue G`. -/
theorem exists_eigenvector_minAdjEigenvalue [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ v : V → ℝ, (∑ i, v i ^ 2 = 1) ∧ G.adjMatrix ℝ *ᵥ v = minAdjEigenvalue G • v := by
  have hH : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hmem : minAdjEigenvalue G ∈ Finset.univ.image hH.eigenvalues := Finset.min'_mem _ _
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
  refine ⟨(hH.eigenvectorBasis k).ofLp, ?_, ?_⟩
  · have hn := hH.eigenvectorBasis.orthonormal.1 k
    have hsq := congrArg (· ^ 2) hn
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  · rw [← hk]
    exact hH.mulVec_eigenvectorBasis k

open scoped Classical in
/-- For any real vector `x`, the Rayleigh quotient is bounded between `minAdjEigenvalue G` and
`maxAdjEigenvalue G`. -/
theorem minAdjEigenvalue_mul_le_quadForm [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (x : V → ℝ) :
    minAdjEigenvalue G * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ∧
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ maxAdjEigenvalue G * (∑ i, x i ^ 2) := by
  have hH : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  have hspec : G.adjMatrix ℝ = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  let y : V → ℝ := Uᴴ *ᵥ x
  have hnorm : ∑ k, y k ^ 2 = ∑ i, x i ^ 2 := by
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have h1 : y ⬝ᵥ y = x ⬝ᵥ x := by
      dsimp only [y]
      calc
        (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) = (x ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ x) := by
          congr 1
          ext k
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
        _ = x ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᴴ *ᵥ x)).symm
        _ = x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1
  have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ k : V, hH.eigenvalues k * y k ^ 2 := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : x ⬝ᵥ (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y)) =
        y ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec]
      congr 1
      ext k
      simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mulVec_diagonal]; ring
  rw [hquad, ← hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (minAdjEigenvalue_le_eigenvalue G k) (sq_nonneg _),
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (eigenvalue_le_maxAdjEigenvalue G k) (sq_nonneg _)⟩

open scoped Classical in
/-- Every regular graph of degree `k` has largest adjacency eigenvalue `k`. -/
theorem maxAdjEigenvalue_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    maxAdjEigenvalue G = k := by
  refine le_antisymm ?_ ?_
  · have hH : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
    have hmem : maxAdjEigenvalue G ∈ Finset.univ.image hH.eigenvalues := Finset.max'_mem _ _
    obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hmem
    let v : V → ℝ := (hH.eigenvectorBasis m).ofLp
    have hv_ne : ∃ i : V, v i ≠ 0 := by
      have hn := hH.eigenvectorBasis.orthonormal.1 m
      by_contra hall; push Not at hall
      have hv0 : hH.eigenvectorBasis m = 0 := WithLp.ofLp_injective 2 (funext hall)
      rw [hv0, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset V) (fun i ↦ |v i|) Finset.univ_nonempty
    have hpos : 0 < |v i₀| := by
      obtain ⟨j, hj⟩ := hv_ne
      exact lt_of_lt_of_le (abs_pos.mpr hj) (hi₀_max j (Finset.mem_univ j))
    have heig := congrFun (hH.mulVec_eigenvectorBasis m) i₀
    rw [hm] at heig
    have hle : maxAdjEigenvalue G * |v i₀| ≤ (k : ℝ) * |v i₀| := by
      have h1 : |maxAdjEigenvalue G * v i₀| = |(G.adjMatrix ℝ *ᵥ v) i₀| := by
        simpa [v] using congrArg abs heig.symm
      have h2 : |(G.adjMatrix ℝ *ᵥ v) i₀| ≤ (k : ℝ) * |v i₀| := by
        rw [Matrix.mulVec, dotProduct]
        have hdeg : (Finset.univ.filter fun j : V ↦ G.Adj i₀ j).card = k := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hreg i₀
        calc
          |∑ j : V, G.adjMatrix ℝ i₀ j * v j|
              ≤ ∑ j : V, |G.adjMatrix ℝ i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.filter (fun j : V ↦ G.Adj i₀ j), |v j| := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases h : G.Adj i₀ j <;> simp [SimpleGraph.adjMatrix_apply, h]
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : V ↦ G.Adj i₀ j), |v i₀| :=
                Finset.sum_le_sum fun j _ ↦ hi₀_max j (Finset.mem_univ j)
          _ = (k : ℝ) * |v i₀| := by rw [Finset.sum_const, nsmul_eq_mul, hdeg]
      have h3 : maxAdjEigenvalue G * |v i₀| ≤ |maxAdjEigenvalue G * v i₀| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      linarith
    exact le_of_mul_le_mul_right hle hpos
  · have hquad := (minAdjEigenvalue_mul_le_quadForm G (fun _ ↦ (1 : ℝ))).2
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hlhs : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) =
        (k : ℝ) * Fintype.card V := by
      rw [dotProduct]
      have hrow : ∀ i : V, (G.adjMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) i = k := fun i ↦ by
        rw [Matrix.mulVec, dotProduct]
        have hdeg : (Finset.univ.filter fun j : V ↦ G.Adj i j).card = k := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hreg i
        have heq : (∑ j : V, G.adjMatrix ℝ i j * 1) =
            ∑ _j ∈ Finset.univ.filter (fun j : V ↦ G.Adj i j), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
        rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one, hdeg]
      simp [hrow, mul_comm]
    rw [hlhs] at hquad
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hquad
    exact le_of_mul_le_mul_right hquad hcard

open scoped Classical in
/-- Any nonempty graph with at least one edge has strictly negative minimum adjacency eigenvalue. -/
theorem minAdjEigenvalue_neg_of_exists_adj [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hE : ∃ u v, G.Adj u v) : minAdjEigenvalue G < 0 := by
  have hH : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have htr : ∑ i : V, hH.eigenvalues i = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [Matrix.trace] at ht
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    have h0 : ∑ i : V, (G.adjMatrix ℝ).diag i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [SimpleGraph.adjMatrix_apply]
    linarith
  obtain ⟨u, v, huv⟩ := hE
  have hmax_pos : 0 < maxAdjEigenvalue G := by
    let x : V → ℝ := Pi.single u 1 + Pi.single v 1
    have hx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 := by
      simp [x, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        SimpleGraph.adjMatrix_apply, huv, huv.symm]
      norm_num
    have hnorm : ∑ i : V, x i ^ 2 = 2 := by
      have hne : u ≠ v := huv.ne
      have h1 : ∀ i : V, x i ^ 2 = (if i = u then 1 else 0) + (if i = v then 1 else 0) := fun i ↦ by
        dsimp only [x]
        by_cases hiu : i = u
        · subst hiu; simp [hne]
        · by_cases hiv : i = v
          · subst hiv; simp [hne.symm]
          · simp [hiu, hiv]
      simp_rw [h1, Finset.sum_add_distrib]
      norm_num
    have hq := (minAdjEigenvalue_mul_le_quadForm G x).2
    rw [hx, hnorm] at hq
    linarith
  by_contra hnn
  push Not at hnn
  have hmem : maxAdjEigenvalue G ∈ Finset.univ.image hH.eigenvalues := Finset.max'_mem _ _
  obtain ⟨k₀, -, hk₀⟩ := Finset.mem_image.mp hmem
  have hge : maxAdjEigenvalue G ≤ ∑ i : V, hH.eigenvalues i := by
    rw [← hk₀]
    exact Finset.single_le_sum (fun i _ ↦ hnn.trans (minAdjEigenvalue_le_eigenvalue G i))
      (Finset.mem_univ k₀)
  linarith

/-- **Lemma**: if a finite nonempty graph `G` is both vertex-
and edge-transitive and has at least one edge, then
`ϑ(Gᶜ) = 1 - maxAdjEigenvalue G / minAdjEigenvalue G`. -/
theorem lovaszTheta_compl_of_vertex_edge_transitive [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hvt : IsVertexTransitive G) (het : IsEdgeTransitive G)
    (hE : ∃ u v, G.Adj u v) :
    lovaszThetaPrimal Gᶜ = 1 - maxAdjEigenvalue G / minAdjEigenvalue G := by
  classical
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hmin_neg : minAdjEigenvalue G < 0 := minAdjEigenvalue_neg_of_exists_adj hE
  -- Vertex-transitivity implies regularity: every vertex has the same degree `k`.
  let v₀ : V := Classical.arbitrary V
  set k := G.degree v₀
  have hreg : G.IsRegularOfDegree k := fun u ↦ by
    obtain ⟨σ, hσ⟩ := hvt v₀ u
    have hbij : (G.neighborFinset v₀).card = (G.neighborFinset u).card := by
      refine Finset.card_bij (fun w _ ↦ σ w)
        (fun w hw ↦ by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          rw [← hσ]; exact σ.map_rel_iff.mpr hw)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun w hw ↦ ⟨σ.symm w, by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          have h1 := σ.symm.map_rel_iff.mpr hw
          rw [← hσ, σ.symm_apply_apply] at h1
          exact h1, σ.apply_symm_apply w⟩)
    exact hbij.symm
  have hmax : maxAdjEigenvalue G = k := maxAdjEigenvalue_of_isRegularOfDegree hreg
  have hsumA : ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j = (Fintype.card V : ℝ) * k := by
    have hrow : ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j = k := fun i ↦ by
      have hdeg : (Finset.univ.filter fun j : V ↦ G.Adj i j).card = k := by
        simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using hreg i
      have heq : (∑ j : V, G.adjMatrix ℝ i j) =
          ∑ _j ∈ Finset.univ.filter (fun j : V ↦ G.Adj i j), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
      rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one, hdeg]
    simp_rw [hrow]
    simp
  refine le_antisymm ?_ ?_
  · -- Upper bound: average any primal-feasible `X` for `Gᶜ` over `G ≃g G`.
    refine csSup_le (primal_nonempty Gᶜ) ?_
    rintro val ⟨X, hX, hXtr, hXadj, rfl⟩
    let _ : Fintype (G ≃g G) :=
      Fintype.ofInjective (fun σ : G ≃g G ↦ (σ : V → V))
        (fun σ₁ σ₂ h ↦ RelIso.ext (congrFun h))
    have hAut_pos : (0 : ℝ) < Fintype.card (G ≃g G) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨SimpleGraph.Iso.refl⟩)
    let Xbar : Matrix V V ℝ :=
      (Fintype.card (G ≃g G) : ℝ)⁻¹ • ∑ σ : G ≃g G, X.submatrix σ σ
    have hXbar_psd : Xbar.PosSemidef := by
      have hsum_psd : (∑ σ : G ≃g G, X.submatrix σ σ).PosSemidef := by
        refine Finset.induction_on (Finset.univ : Finset (G ≃g G)) ?_ ?_
        · simpa using Matrix.PosSemidef.zero
        · intro a s ha ih
          rw [Finset.sum_insert ha]
          exact (hX.submatrix a).add ih
      exact hsum_psd.smul (inv_nonneg.mpr hAut_pos.le)
    have hXbar_inv : ∀ (τ : G ≃g G) (i j : V), Xbar (τ i) (τ j) = Xbar i j := fun τ i j ↦ by
      simp only [Xbar, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, smul_eq_mul]
      congr 1
      let e : (G ≃g G) ≃ (G ≃g G) :=
        { toFun := fun σ ↦ τ.trans σ
          invFun := fun σ ↦ τ.symm.trans σ
          left_inv := fun σ ↦ by ext x; simp
          right_inv := fun σ ↦ by ext x; simp }
      exact (Equiv.sum_comp e fun σ ↦ X (σ i) (σ j))
    have hXbar_diag : ∀ i : V, Xbar i i = (Fintype.card V : ℝ)⁻¹ := by
      have hconst : ∀ i : V, Xbar i i = Xbar v₀ v₀ := fun i ↦ by
        obtain ⟨τ, hτ⟩ := hvt v₀ i
        rw [← hτ, hXbar_inv τ v₀ v₀]
      have htr : Xbar.trace = 1 := by
        simp only [Xbar, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
        have hsub_tr : ∀ σ : G ≃g G, (X.submatrix σ σ).trace = 1 := fun σ ↦ by
          rw [Matrix.trace]
          change (∑ i : V, X (σ.toEquiv i) (σ.toEquiv i)) = 1
          rw [Equiv.sum_comp σ.toEquiv (fun i ↦ X i i)]
          exact hXtr
        simp [hsub_tr]
      have hsum : (Fintype.card V : ℝ) * Xbar v₀ v₀ = 1 := by
        rw [← htr, Matrix.trace]
        simp [Matrix.diag_apply, hconst]
      intro i; rw [hconst i]
      exact (eq_inv_of_mul_eq_one_right hsum)
    obtain ⟨u₀, w₀, huw₀⟩ := hE
    set a := Xbar u₀ w₀
    have hXbar_eq : Xbar = (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) + a • G.adjMatrix ℝ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hXbar_diag i, SimpleGraph.adjMatrix_apply]
      · by_cases hadj : G.Adj i j
        · obtain ⟨τ, hτ1, hτ2⟩ := het u₀ w₀ i j huw₀ hadj
          have hval : Xbar i j = a := by
            rw [← hτ1, ← hτ2, hXbar_inv τ u₀ w₀]
          simp [hval, Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply, hadj]
        · have hzero : Xbar i j = 0 := by
            simp only [Xbar, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
              smul_eq_mul]
            rw [Finset.sum_eq_zero fun σ _ ↦ hXadj (σ i) (σ j) (by
              rw [SimpleGraph.compl_adj]
              exact ⟨σ.injective.ne hij, fun h ↦ hadj (σ.map_rel_iff.mp h)⟩), mul_zero]
          simp [hzero, Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply, hadj]
    have hsum_eq : ∑ i, ∑ j, Xbar i j = ∑ i, ∑ j, X i j := by
      simp only [Xbar, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, smul_eq_mul,
        ← Finset.mul_sum]
      have hswap : (∑ i : V, ∑ j : V, ∑ σ : G ≃g G, X (σ i) (σ j)) =
          ∑ σ : G ≃g G, ∑ i : V, ∑ j : V, X (σ i) (σ j) :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [hswap]
      have hperm : ∀ σ : G ≃g G, ∑ i : V, ∑ j : V, X (σ i) (σ j) = ∑ i : V, ∑ j : V, X i j :=
        fun σ ↦ by
          change (∑ i : V, ∑ j : V, X (σ.toEquiv i) (σ.toEquiv j)) = ∑ i : V, ∑ j : V, X i j
          rw [Equiv.sum_comp σ.toEquiv (fun i ↦ ∑ j : V, X i (σ.toEquiv j))]
          exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ.toEquiv (fun j ↦ X i j)
      simp [hperm]
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_eigenvector_minAdjEigenvalue G
    have hnn : 0 ≤ v ⬝ᵥ (Xbar *ᵥ v) := by simpa using hXbar_psd.dotProduct_mulVec_nonneg v
    have hval : v ⬝ᵥ (Xbar *ᵥ v) = (Fintype.card V : ℝ)⁻¹ + a * minAdjEigenvalue G := by
      rw [hXbar_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hv_eig, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      have hvv : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hv_norm
      rw [hvv]; ring
    rw [hval] at hnn
    have ha_le : a ≤ -(Fintype.card V : ℝ)⁻¹ / minAdjEigenvalue G := by
      rw [le_div_iff_of_neg hmin_neg]
      linarith
    have hXbar_sum : ∑ i, ∑ j, Xbar i j = 1 + a * ((Fintype.card V : ℝ) * k) := by
      rw [hXbar_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsumA]
      congr 1
      simp [Matrix.one_apply]
    rw [← hsum_eq, hXbar_sum, hmax]
    have hmul : a * ((Fintype.card V : ℝ) * k) ≤
        (-(Fintype.card V : ℝ)⁻¹ / minAdjEigenvalue G) * ((Fintype.card V : ℝ) * k) :=
      mul_le_mul_of_nonneg_right ha_le (by positivity)
    have hrhs : (-(Fintype.card V : ℝ)⁻¹ / minAdjEigenvalue G) * ((Fintype.card V : ℝ) * k) =
        -((k : ℝ) / minAdjEigenvalue G) := by
      field_simp [hcard.ne', hmin_neg.ne]
    linarith
  · -- Lower bound: `X = (1 / |V|) • (1 + (-λ_min)⁻¹ • A_G)` is primal-feasible for `Gᶜ`.
    let X : Matrix V V ℝ :=
      (Fintype.card V : ℝ)⁻¹ • ((1 : Matrix V V ℝ) + (-minAdjEigenvalue G)⁻¹ • G.adjMatrix ℝ)
    have hX_psd : X.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j
        simp [X, Matrix.one_apply, SimpleGraph.adjMatrix_apply, eq_comm, SimpleGraph.adj_comm]
      · intro x
        simp only [star_trivial]
        have hq := (minAdjEigenvalue_mul_le_quadForm G x).1
        have hcalc : x ⬝ᵥ (X *ᵥ x) =
            (Fintype.card V : ℝ)⁻¹ *
              ((∑ i, x i ^ 2) + (-minAdjEigenvalue G)⁻¹ * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x))) := by
          simp only [X, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
            dotProduct_add, smul_eq_mul]
          congr 2
          rw [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hcalc]
        refine mul_nonneg (inv_nonneg.mpr hcard.le) ?_
        have hpos : 0 < -minAdjEigenvalue G := neg_pos.mpr hmin_neg
        have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hpos.le)
        have hsimp : (-minAdjEigenvalue G)⁻¹ * (minAdjEigenvalue G * ∑ i, x i ^ 2) =
            -(∑ i, x i ^ 2) := by
          rw [inv_neg, neg_mul, ← mul_assoc, inv_mul_cancel₀ hmin_neg.ne, one_mul]
        linarith
    have hX_tr : X.trace = 1 := by
      have htrA : (G.adjMatrix ℝ).trace = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [SimpleGraph.adjMatrix_apply]
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, htrA,
        smul_zero, add_zero, smul_eq_mul, inv_mul_cancel₀ hcard.ne']
    have hX_adj : ∀ i j, Gᶜ.Adj i j → X i j = 0 := fun i j hadj ↦ by
      rw [SimpleGraph.compl_adj] at hadj
      simp [X, Matrix.one_apply_ne hadj.1, SimpleGraph.adjMatrix_apply, hadj.2]
    have hX_sum : ∑ i, ∑ j, X i j = 1 - maxAdjEigenvalue G / minAdjEigenvalue G := by
      simp only [X, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsumA]
      have h1 : (∑ i : V, ∑ j : V, (1 : Matrix V V ℝ) i j) = Fintype.card V := by
        simp [Matrix.one_apply]
      rw [h1, hmax]
      field_simp [hcard.ne', hmin_neg.ne]
      ring
    rw [← hX_sum]
    exact sum_le_lovaszThetaPrimal hX_psd hX_tr hX_adj

end TransitiveGraphs

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
