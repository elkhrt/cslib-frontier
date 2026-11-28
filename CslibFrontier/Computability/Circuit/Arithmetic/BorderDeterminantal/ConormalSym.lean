/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.ConormalNonsym
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Symmetric Determinantal Critical-Flag Conormal Bound

Proves that over any characteristic-zero field, a symmetric `r × r` affine matrix pencil (`r ≥ 2`)
in `m - 1` variables (`m ≥ 3`) admits at most `2^(m - 2) * r.choose (m - 1)` distinct
Jacobian-nondegenerate critical-flag zeros where the distinguished partial derivative is nonzero,
via the symmetric conormal lifting and the two-block multihomogeneous Bézout bound.

## Main results

* `sym_det_critical_flag_bound`: upper bound `K ≤ 2^(m - 2) * r.choose (m - 1)` on nondegenerate
  critical-flag zeros of a symmetric affine matrix pencil.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix

/-- **Unconditional Symmetric Determinantal Critical-Flag Conormal Bound
(`sym_det_critical_flag_bound`)**:
Over any field `F` of characteristic zero (`m ≥ 3`, `r ≥ 2`), for any symmetric
`B: AffineMatrixPencil F (m - 1) r` (`B.IsSymmetric`) and polar scalars `c: Fin (m - 2) → F`,
any `K` pairwise distinct nondegenerate critical-flag zeros `y` satisfy
`K ≤ 2 ^ (m - 2) * r.choose (m - 1)`. -/
theorem sym_det_critical_flag_bound {F : Type*} [Field F] [CharZero F] {m r K : ℕ}
    (hm : 3 ≤ m) (hr : 2 ≤ r)
    (B : AffineMatrixPencil F (m - 1) r)
    (hsym : B.IsSymmetric)
    (c : Fin (m - 2) → F)
    (y : Fin K → Fin (m - 1) → F)
    (hy_inj : Function.Injective y)
    (hy_root : ∀ (α : Fin K) (j : Fin (m - 1)),
      MvPolynomial.eval (y α) (critFlagSys hm B.evalPoly c j) = 0)
    (hy_pderiv : ∀ α : Fin K,
      MvPolynomial.eval (y α) (MvPolynomial.pderiv ⟨m - 2, by omega⟩ B.evalPoly) ≠ 0)
    (hy_jac : ∀ α : Fin K, (polyJacobian (critFlagSys hm B.evalPoly c) (y α)).det ≠ 0) :
    K ≤ 2 ^ (m - 2) * r.choose (m - 1) := by
  classical
  by_cases hK0 : K = 0
  · subst hK0; exact Nat.zero_le _
  have hr1 : 1 ≤ r := by omega
  let lastM : Fin (m - 1) := ⟨m - 2, by omega⟩
  let lastR : Fin r := ⟨r - 1, by omega⟩
  have hdet0 : ∀ α : Fin K, (B.evalAt (y α)).det = 0 := by
    intro α
    rw [B.evalAt_det]
    simpa [critFlagSys, lastM] using hy_root α lastM
  choose u₀ hu₀ using fun α : Fin K ↦
    exists_nonzero_mulVec_eq_zero_of_det_eq_zero (hdet0 α)
  obtain ⟨ξ, hξ⟩ := exists_vec_dotProduct_ne_zero_all u₀ (fun α ↦ (hu₀ α).1)
  have hξ_nz : ξ ≠ 0 := by
    intro h0
    have h00 := hξ ⟨0, by omega⟩
    rw [h0, zero_dotProduct] at h00
    exact h00 rfl
  obtain ⟨R_mat, hR_det, hR_last⟩ := exists_invertible_lastRow_eq hr1 ξ hξ_nz
  obtain ⟨P, _, hPR, hP_det⟩ :
      ∃ P : Matrix (Fin r) (Fin r) F, R_mat * P = 1 ∧ P * R_mat = 1 ∧ P.det ≠ 0 := by
    have hR_unit : IsUnit R_mat.det := Ne.isUnit hR_det
    refine ⟨R_mat⁻¹, Matrix.mul_nonsing_inv R_mat hR_unit,
      Matrix.nonsing_inv_mul R_mat hR_unit, fun h0 ↦ ?_⟩
    have h1 : (R_mat * R_mat⁻¹).det = 1 := by
      rw [Matrix.mul_nonsing_inv R_mat hR_unit, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  let B' : AffineMatrixPencil F (m - 1) r := B.congrSym P
  have hB'_sym : B'.IsSymmetric := B.isSymmetric_congrSym P hsym
  let μ : F := P.det * P.det
  have hμ_nz : μ ≠ 0 := mul_ne_zero hP_det hP_det
  have hG'_eq : B'.evalPoly = MvPolynomial.C μ * B.evalPoly := B.evalPoly_congrSym P
  have hy_root' : ∀ (α : Fin K) (j : Fin (m - 1)),
      MvPolynomial.eval (y α) (critFlagSys hm B'.evalPoly c j) = 0 := by
    intro α j
    rw [hG'_eq, critFlagSys_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, hy_root α j,
        mul_zero]
  have hy_pderiv' : ∀ α : Fin K,
      MvPolynomial.eval (y α) (MvPolynomial.pderiv lastM B'.evalPoly) ≠ 0 := by
    intro α
    rw [hG'_eq, pderiv_C_mul_mvPoly, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    exact mul_ne_zero hμ_nz (hy_pderiv α)
  have hy_jac' : ∀ α : Fin K, (polyJacobian (critFlagSys hm B'.evalPoly c) (y α)).det ≠ 0 := by
    intro α
    have hfun : critFlagSys hm B'.evalPoly c =
        fun j ↦ MvPolynomial.C μ * critFlagSys hm B.evalPoly c j := by
      funext j; rw [hG'_eq, critFlagSys_C_mul]
    rw [hfun, polyJacobian_C_mul, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ hμ_nz) (hy_jac α)
  let uRaw : Fin K → Fin r → F := fun α ↦ R_mat *ᵥ u₀ α
  have huRaw_last : ∀ α : Fin K, uRaw α lastR ≠ 0 := by
    intro α
    have heq_dot : uRaw α lastR = dotProduct ξ (u₀ α) := by
      dsimp only [uRaw, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hR_last j]
    rw [heq_dot]; exact hξ α
  let uNorm : Fin K → Fin r → F := fun α ↦ (uRaw α lastR)⁻¹ • uRaw α
  have huNorm_last : ∀ α : Fin K, uNorm α lastR = 1 := fun α ↦
    inv_mul_cancel₀ (huRaw_last α)
  have hvNorm_ker : ∀ α : Fin K, B'.evalAt (y α) *ᵥ uNorm α = 0 := by
    intro α
    dsimp only [uNorm, uRaw, B']
    rw [B.evalAt_congrSym P, Matrix.mulVec_smul]
    have h0_vec : (P.transpose * B.evalAt (y α) * P) *ᵥ (R_mat *ᵥ u₀ α) = 0 := by
      calc
        (P.transpose * B.evalAt (y α) * P) *ᵥ (R_mat *ᵥ u₀ α)
          = (P.transpose * B.evalAt (y α)) *ᵥ (P *ᵥ (R_mat *ᵥ u₀ α)) :=
            mul_mulVec_eq (P.transpose * B.evalAt (y α)) P (R_mat *ᵥ u₀ α)
        _ = (P.transpose * B.evalAt (y α)) *ᵥ ((P * R_mat) *ᵥ u₀ α) :=
            congrArg ((P.transpose * B.evalAt (y α)) *ᵥ ·)
              (mul_mulVec_eq P R_mat (u₀ α)).symm
        _ = (P.transpose * B.evalAt (y α)) *ᵥ u₀ α := by rw [hPR, Matrix.one_mulVec]
        _ = P.transpose *ᵥ (B.evalAt (y α) *ᵥ u₀ α) :=
            mul_mulVec_eq P.transpose (B.evalAt (y α)) (u₀ α)
        _ = 0 := by rw [(hu₀ α).2, Matrix.mulVec_zero]
    rw [h0_vec, smul_zero]
  have huNorm_ker : ∀ α : Fin K, Matrix.vecMul (uNorm α) (B'.evalAt (y α)) = 0 := by
    intro α
    rw [← Matrix.mulVec_transpose, (B'.isSymm_evalAt hB'_sym (y α)).eq]
    exact hvNorm_ker α
  let B_top : Fin K → Matrix (Fin (r - 1)) (Fin (r - 1)) F := fun α ↦
    Matrix.of fun a b ↦ B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hjac_dir : ∀ (α : Fin K) (i : Fin (m - 1)),
      MvPolynomial.eval (y α) (MvPolynomial.pderiv i B'.evalPoly) =
        (B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ uNorm α) := by
    intro α i
    have h1 := B'.det_evalAt_dualNumber (y α) (Pi.single i 1)
    have hdx_mat :
        (∑ k : Fin (m - 1), (Pi.single i (1 : F) : Fin (m - 1) → F) k • B'.varMat k) =
        B'.varMat i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    have hdx_sum : (∑ k : Fin (m - 1),
        MvPolynomial.eval (y α) (MvPolynomial.pderiv k B'.evalPoly) *
          (Pi.single i (1 : F) : Fin (m - 1) → F) k) =
        MvPolynomial.eval (y α) (MvPolynomial.pderiv i B'.evalPoly) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    rw [hdx_mat, hdx_sum] at h1
    have h2 := (det_corank1_dualNumber hr1 (B'.evalAt (y α)) (B'.varMat i)
      (uNorm α) (uNorm α) (huNorm_last α) (huNorm_last α) (huNorm_ker α) (hvNorm_ker α)).2
    have heq_snd := congrArg TrivSqZeroExt.snd (h1.symm.trans h2)
    rw [dualNumber_snd_eq] at heq_snd
    have hrhs_snd : TrivSqZeroExt.snd
        (DualNumber.eps * algebraMap F (DualNumber F)
          ((B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ uNorm α))) =
        (B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ uNorm α) := by
      simpa using dualNumber_snd_eq (0 : F)
        ((B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ uNorm α))
    exact heq_snd.trans hrhs_snd
  have hBtop_det : ∀ α : Fin K, (B_top α).det ≠ 0 := by
    intro α h0
    have hp := hy_pderiv' α
    rw [hjac_dir α lastM, h0, zero_mul] at hp
    exact hp rfl
  let polarMat : Fin (m - 2) → Matrix (Fin r) (Fin r) F := fun t ↦
    B'.varMat ⟨t.val, by omega⟩ - c t • B'.varMat lastM
  have hpolar_zero : ∀ (α : Fin K) (t : Fin (m - 2)),
      dotProduct (uNorm α) (polarMat t *ᵥ uNorm α) = 0 := by
    intro α t
    have hrt := hy_root' α ⟨t.val, by omega⟩
    simp only [critFlagSys, t.2, ↓reduceDIte, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
      MvPolynomial.eval_C] at hrt
    rw [hjac_dir α ⟨t.val, by omega⟩, hjac_dir α lastM] at hrt
    have hcomb : (B_top α).det * dotProduct (uNorm α) (polarMat t *ᵥ uNorm α) = 0 := by
      dsimp only [polarMat]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      calc
        (B_top α).det *
            (dotProduct (uNorm α) (B'.varMat ⟨t.val, by omega⟩ *ᵥ uNorm α) -
              c t * dotProduct (uNorm α) (B'.varMat lastM *ᵥ uNorm α))
          = (B_top α).det * dotProduct (uNorm α) (B'.varMat ⟨t.val, by omega⟩ *ᵥ uNorm α) -
              c t * ((B_top α).det * dotProduct (uNorm α) (B'.varMat lastM *ᵥ uNorm α)) := by
            ring
        _ = 0 := hrt
    exact (mul_eq_zero.mp hcomb).resolve_left (hBtop_det α)
  let D := (m - 1) + (r - 1)
  let blk : Fin D → Fin 2 := fun i ↦ if i.val < m - 1 then 0 else 1
  let yVar : Fin (m - 1) → MvPolynomial (Fin D) F := fun i ↦
    MvPolynomial.X ⟨i.val, by omega⟩
  let uVar : Fin r → MvPolynomial (Fin D) F := fun a ↦
    if ha : a.val < r - 1 then MvPolynomial.X ⟨(m - 1) + a.val, by omega⟩ else 1
  let matPoly : Fin r → Fin r → MvPolynomial (Fin D) F := fun a b ↦
    MvPolynomial.C (B'.constMat a b) +
      ∑ i : Fin (m - 1), MvPolynomial.C (B'.varMat i a b) * yVar i
  let S : Fin D → MvPolynomial (Fin D) F := fun j ↦
    if hj : j.val < r then
      ∑ b : Fin r, matPoly ⟨j.val, hj⟩ b * uVar b
    else
      ∑ a : Fin r, ∑ b : Fin r,
        MvPolynomial.C (polarMat ⟨j.val - r, by omega⟩ a b) * (uVar a * uVar b)
  have hyVar_deg : ∀ i : Fin (m - 1), HasBlockDegLE blk (Pi.single 0 1) (yVar i) := by
    intro i
    have hX := hasBlockDegLE_X (R := F) blk ⟨i.val, by omega⟩
    have hbl : blk ⟨i.val, by omega⟩ = 0 := by simp [blk, i.2]
    rwa [hbl] at hX
  have huVar_deg : ∀ a : Fin r, HasBlockDegLE blk (Pi.single 1 1) (uVar a) := by
    intro a; dsimp only [uVar]; split_ifs with ha
    · have hX := hasBlockDegLE_X (R := F) blk ⟨(m - 1) + a.val, by omega⟩
      have hbl : blk ⟨(m - 1) + a.val, by omega⟩ = 1 := by
        dsimp only [blk]; rw [ite_eq_right (by omega)]
      rwa [hbl] at hX
    · exact hasBlockDegLE_one blk _
  have hmat_deg : ∀ a b : Fin r, HasBlockDegLE blk (Pi.single 0 1) (matPoly a b) := by
    intro a b
    refine hasBlockDegLE_add (hasBlockDegLE_C blk _ _) ?_
    exact hasBlockDegLE_sum Finset.univ _ fun i _ ↦ hasBlockDegLE_C_mul _ (hyVar_deg i)
  have hS_deg : ∀ j : Fin D,
      HasBlockDegLE blk
        (if j.val < r then
          (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) + Pi.single (1 : Fin 2) 1
         else
          (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) + Pi.single (1 : Fin 2) 1)
        (S j) := by
    intro j
    by_cases hj : j.val < r
    · simp only [S, hj, ↓reduceDIte, ↓reduceIte]
      exact hasBlockDegLE_sum Finset.univ _ fun b _ ↦
        hasBlockDegLE_mul (hmat_deg ⟨j.val, hj⟩ b) (huVar_deg b)
    · simp only [S, hj, ↓reduceDIte, ↓reduceIte]
      refine hasBlockDegLE_sum Finset.univ _ fun a _ ↦ ?_
      exact hasBlockDegLE_sum Finset.univ _ fun b _ ↦
        hasBlockDegLE_C_mul _ (hasBlockDegLE_mul (huVar_deg a) (huVar_deg b))
  let pts : Fin K → Fin D → F := fun α idx ↦
    if h1 : idx.val < m - 1 then
      y α ⟨idx.val, h1⟩
    else
      uNorm α ⟨idx.val - (m - 1), by omega⟩
  have hpts_inj : Function.Injective pts := by
    intro α₁ α₂ heq
    apply hy_inj
    ext i
    have hi := congrFun heq ⟨i.val, by omega⟩
    simpa [pts, i.2] using hi
  have heval_uVar : ∀ (α : Fin K) (a : Fin r), MvPolynomial.eval (pts α) (uVar a) = uNorm α a := by
    intro α a; dsimp only [uVar]; split_ifs with ha
    · rw [MvPolynomial.eval_X]
      dsimp only [pts]
      rw [dite_eq_right (by omega)]
      congr 1; ext; dsimp only; omega
    · have ha_eq : a = lastR := Fin.ext (by dsimp [lastR]; omega)
      rw [ha_eq, map_one, huNorm_last α]
  have heval_mat : ∀ (α : Fin K) (a b : Fin r),
      MvPolynomial.eval (pts α) (matPoly a b) = B'.evalAt (y α) a b := by
    intro α a b
    simp only [matPoly, yVar, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, AffineMatrixPencil.evalAt, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [pts, i.2, mul_comm]
  have hpts_root : ∀ (α : Fin K) (j : Fin D), MvPolynomial.eval (pts α) (S j) = 0 := by
    intro α j
    by_cases hj : j.val < r
    · simp only [S, hj, ↓reduceDIte, map_sum, map_mul, heval_uVar, heval_mat]
      exact congrFun (hvNorm_ker α) ⟨j.val, hj⟩
    · simp only [S, hj, ↓reduceDIte, map_sum, map_mul, MvPolynomial.eval_C, heval_uVar]
      have hp := hpolar_zero α ⟨j.val - r, by omega⟩
      rw [← hp]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hpts_jac : ∀ α : Fin K, (polyJacobian S (pts α)).det ≠ 0 := by
    intro α hdet_zero
    obtain ⟨δz, hδz_ne, hJδz⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero hdet_zero
    let ι : F →+* DualNumber F := algebraMap F (DualNumber F)
    let zD : Fin D → DualNumber F := fun idx ↦
      ι (pts α idx) + DualNumber.eps * ι (δz idx)
    have hS_dual : ∀ j : Fin D, MvPolynomial.aeval zD (S j) = 0 := by
      intro j
      have h := mvPoly_aeval_dualNumber (S j) (pts α) δz
      change MvPolynomial.aeval zD (S j) = _ at h
      have hsum0 : (∑ idx : Fin D,
          MvPolynomial.eval (pts α) (MvPolynomial.pderiv idx (S j)) * δz idx) =
          (polyJacobian S (pts α) *ᵥ δz) j := rfl
      rw [h, hpts_root α j, hsum0, hJδz, Pi.zero_apply, map_zero, mul_zero, add_zero]
    let δy : Fin (m - 1) → F := fun i ↦ δz ⟨i.val, by omega⟩
    let δu : Fin (r - 1) → F := fun a ↦ δz ⟨(m - 1) + a.val, by omega⟩
    let yD : Fin (m - 1) → DualNumber F := fun i ↦ ι (y α i) + DualNumber.eps * ι (δy i)
    let uD : Fin r → DualNumber F := fun a ↦ MvPolynomial.aeval zD (uVar a)
    let BD : AffineMatrixPencil (DualNumber F) (m - 1) r := B'.map ι
    let MD : Matrix (Fin r) (Fin r) (DualNumber F) := BD.evalAt yD
    have huD_last : uD lastR = 1 := by
      dsimp only [uD, uVar, lastR]; rw [dite_eq_right (by omega), map_one]
    have hmatD : ∀ a b : Fin r, MvPolynomial.aeval zD (matPoly a b) = MD a b := by
      intro a b
      simp only [matPoly, yVar, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MD, BD, AffineMatrixPencil.evalAt, AffineMatrixPencil.map,
        Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hz_i : zD ⟨i.val, by omega⟩ = yD i := by simp [zD, yD, pts, i.2, δy]
      rw [hz_i, mul_comm]
    have hvD_ker : MD *ᵥ uD = 0 := by
      funext a
      have hj := hS_dual ⟨a.val, a.2.trans_le (by omega)⟩
      simp only [S, a.2, ↓reduceDIte, map_sum, map_mul, hmatD] at hj
      exact hj
    have huD_ker : Matrix.vecMul uD MD = 0 := by
      rw [← Matrix.mulVec_transpose, (BD.isSymm_evalAt (B'.isSymmetric_map ι hB'_sym) yD).eq]
      exact hvD_ker
    have hpolarD : ∀ t : Fin (m - 2),
        dotProduct uD (((polarMat t).map ι) *ᵥ uD) = 0 := by
      intro t
      have hj := hS_dual ⟨r + t.val, by omega⟩
      have h1 : ¬ r + t.val < r := by omega
      have hsub : r + t.val - r = t.val := by omega
      simp only [S, h1, ↓reduceDIte, hsub, map_sum, map_mul, MvPolynomial.aeval_C] at hj
      change (∑ a : Fin r, ∑ b : Fin r, ι (polarMat t a b) * (uD a * uD b)) = 0 at hj
      rw [← hj]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hMD_det0 : MD.det = 0 :=
      (det_corank1_dualNumber hr1 MD 0 uD uD huD_last huD_last huD_ker hvD_ker).1
    have haeval_eq_eval_map : ∀ P : MvPolynomial (Fin (m - 1)) F,
        MvPolynomial.aeval yD P = MvPolynomial.eval yD (MvPolynomial.map ι P) := by
      intro P; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
    have hG'_yD : MvPolynomial.aeval yD B'.evalPoly = 0 := by
      rw [haeval_eq_eval_map]
      have hmap_poly : BD.evalPoly = MvPolynomial.map ι B'.evalPoly := B'.evalPoly_map ι
      have heval_det : MD.det = MvPolynomial.eval yD BD.evalPoly := BD.evalAt_det yD
      rw [hmap_poly] at heval_det
      exact heval_det.symm.trans hMD_det0
    have hpderiv_yD : ∀ i : Fin (m - 1),
        MvPolynomial.aeval yD (MvPolynomial.pderiv i B'.evalPoly) =
          (Matrix.of fun a b : Fin (r - 1) ↦ MD ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det *
            dotProduct uD (((B'.varMat i).map ι) *ᵥ uD) := by
      intro i
      have h1 := BD.det_evalAt_dualNumber yD (Pi.single i 1)
      have hdx_m : (∑ k : Fin (m - 1),
          (Pi.single i (1 : DualNumber F) : Fin (m - 1) → DualNumber F) k • BD.varMat k) =
          (B'.varMat i).map ι := by
        rw [Finset.sum_eq_single i]
        · simp [BD, AffineMatrixPencil.map]
        · intro k _ hki
          rw [Pi.single_eq_of_ne hki]
          refine Matrix.ext fun a b ↦ zero_mul _
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      have hdx_s : (∑ k : Fin (m - 1),
          MvPolynomial.eval yD (MvPolynomial.pderiv k BD.evalPoly) *
            (Pi.single i (1 : DualNumber F) : Fin (m - 1) → DualNumber F) k) =
          MvPolynomial.aeval yD (MvPolynomial.pderiv i B'.evalPoly) := by
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]
          rw [B'.evalPoly_map ι, MvPolynomial.pderiv_map, ← haeval_eq_eval_map]
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      rw [hdx_m, hdx_s] at h1
      have h2 := (det_corank1_dualNumber hr1 MD ((B'.varMat i).map ι)
        uD uD huD_last huD_last huD_ker hvD_ker).2
      have hsnd := congrArg TrivSqZeroExt.snd (h1.symm.trans h2)
      rw [dualNumber_snd_eq] at hsnd
      have hrhs_s := dualNumber_snd_eq (0 : DualNumber F)
        ((Matrix.of fun a b : Fin (r - 1) ↦ MD ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det *
          dotProduct uD (((B'.varMat i).map ι) *ᵥ uD))
      rw [map_zero, zero_add] at hrhs_s
      exact hsnd.trans hrhs_s
    have hcrit_yD : ∀ j : Fin (m - 1),
        MvPolynomial.aeval yD (critFlagSys hm B'.evalPoly c j) = 0 := by
      intro j
      unfold critFlagSys
      split_ifs with hj
      · rw [map_sub, map_mul, MvPolynomial.aeval_C, hpderiv_yD j, hpderiv_yD lastM]
        let detTopD :=
          (Matrix.of fun a b : Fin (r - 1) ↦ MD ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det
        have hpol_eq : detTopD * dotProduct uD (((B'.varMat j).map ι) *ᵥ uD) -
            ι (c ⟨j.val, hj⟩) * (detTopD * dotProduct uD (((B'.varMat lastM).map ι) *ᵥ uD)) =
            detTopD * dotProduct uD (((polarMat ⟨j.val, hj⟩).map ι) *ᵥ uD) := by
          have hm_sub : (polarMat ⟨j.val, hj⟩).map ι =
              (B'.varMat j).map ι - ι (c ⟨j.val, hj⟩) • (B'.varMat lastM).map ι := by
            refine Matrix.ext fun a b ↦ ?_
            have hj_eq : (⟨j.val, by omega⟩ : Fin (m - 1)) = j := Fin.ext rfl
            simp [polarMat, hj_eq, smul_eq_mul]
          rw [hm_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
              smul_eq_mul]
          ring
        change detTopD * _ - _ = 0
        rw [hpol_eq, hpolarD ⟨j.val, hj⟩, mul_zero]
      · exact hG'_yD
    have hJcrit_δy : polyJacobian (critFlagSys hm B'.evalPoly c) (y α) *ᵥ δy = 0 := by
      funext j
      have h := mvPoly_aeval_dualNumber (critFlagSys hm B'.evalPoly c j) (y α) δy
      change MvPolynomial.aeval yD _ = _ at h
      rw [hcrit_yD j] at h
      have hsnd := congrArg TrivSqZeroExt.snd h.symm
      simp only [dualNumber_snd_eq, TrivSqZeroExt.snd_zero] at hsnd
      exact hsnd
    have hJinv_ok : IsUnit (polyJacobian (critFlagSys hm B'.evalPoly c) (y α)).det :=
      Ne.isUnit (hy_jac' α)
    have hδy_zero : δy = 0 := by
      let Jc := polyJacobian (critFlagSys hm B'.evalPoly c) (y α)
      calc
        δy = 1 *ᵥ δy := (Matrix.one_mulVec δy).symm
        _ = (Jc⁻¹ * Jc) *ᵥ δy := by rw [Matrix.nonsing_inv_mul Jc hJinv_ok]
        _ = Jc⁻¹ *ᵥ (Jc *ᵥ δy) := mul_mulVec_eq Jc⁻¹ Jc δy
        _ = Jc⁻¹ *ᵥ 0 := by rw [hJcrit_δy]
        _ = 0 := Matrix.mulVec_zero _
    have hyD_const : yD = fun i ↦ ι (y α i) := by
      funext i; simp [yD, hδy_zero]
    have hMD_const : MD = (B'.evalAt (y α)).map ι := by
      dsimp only [MD, BD]
      rw [hyD_const]
      refine Matrix.ext fun a b ↦ ?_
      simp [AffineMatrixPencil.evalAt, AffineMatrixPencil.map, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hBtop_unit : IsUnit (B_top α).det := Ne.isUnit (hBtop_det α)
    have hδu_zero : δu = 0 := by
      have hmul0 : (B_top α) *ᵥ δu = 0 := by
        funext a
        have ha := congrFun hvD_ker ⟨a.val, by omega⟩
        rw [hMD_const] at ha
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at ha
        have hsnd := congrArg TrivSqZeroExt.snd ha
        rw [TrivSqZeroExt.snd_zero, dualNumber_snd_sum] at hsnd
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastR)] at hsnd
        have hlast_snd :
            TrivSqZeroExt.snd (ι (B'.evalAt (y α) ⟨a.val, by omega⟩ lastR) * uD lastR) = 0 := by
          rw [huD_last, mul_one]; exact dualNumber_snd_algebraMap _
        rw [hlast_snd, zero_add] at hsnd
        rw [Pi.zero_apply, ← hsnd]
        simp only [Matrix.mulVec, dotProduct, B_top, Matrix.of_apply]
        refine Finset.sum_bij (fun (b : Fin (r - 1)) _ ↦ (⟨b.val, by have := b.2; omega⟩ : Fin r))
          ?_ ?_ ?_ ?_
        · intro b _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h; have hv := congrArg Fin.val h; dsimp [lastR] at hv; omega
        · intro b₁ _ b₂ _ heq
          exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
        · intro x hx
          have hne : x ≠ lastR := (Finset.mem_erase.mp hx).1
          have hlt : x.val < r - 1 := by
            by_contra hge; apply hne; ext; dsimp [lastR]; omega
          exact ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro b _
          have hu_b : uD ⟨b.val, by omega⟩ =
              ι (uNorm α ⟨b.val, by omega⟩) + DualNumber.eps * ι (δu b) := by
            dsimp only [uD, uVar]
            rw [dite_eq_left b.2, MvPolynomial.aeval_X]
            dsimp only [zD, pts, δu]
            rw [dite_eq_right (by omega)]
            have hsub : (m - 1) + b.val - (m - 1) = b.val := by omega
            simp [hsub]
          rw [hu_b]
          have hmul_eq : ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) *
              (ι (uNorm α ⟨b.val, by omega⟩) + DualNumber.eps * ι (δu b)) =
              ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
                  uNorm α ⟨b.val, by omega⟩) +
                DualNumber.eps *
                  ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * δu b) := by
            rw [map_mul, map_mul]; ring
          rw [hmul_eq, dualNumber_snd_eq]
      calc
        δu = 1 *ᵥ δu := (Matrix.one_mulVec δu).symm
        _ = ((B_top α)⁻¹ * (B_top α)) *ᵥ δu := by rw [Matrix.nonsing_inv_mul _ hBtop_unit]
        _ = (B_top α)⁻¹ *ᵥ ((B_top α) *ᵥ δu) := mul_mulVec_eq (B_top α)⁻¹ (B_top α) δu
        _ = (B_top α)⁻¹ *ᵥ 0 := by rw [hmul0]
        _ = 0 := Matrix.mulVec_zero _
    apply hδz_ne
    ext idx
    by_cases h1 : idx.val < m - 1
    · exact congrFun hδy_zero ⟨idx.val, h1⟩
    · have hu := congrFun hδu_zero ⟨idx.val - (m - 1), by omega⟩
      dsimp only [δu] at hu
      have hidx : (⟨(m - 1) + (idx.val - (m - 1)), by omega⟩ : Fin D) = idx :=
        Fin.ext (by dsimp only; omega)
      rwa [hidx] at hu
  exact bezout_two_block_sym (by omega : 2 ≤ m) hr1 S hS_deg pts hpts_inj hpts_root hpts_jac

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
