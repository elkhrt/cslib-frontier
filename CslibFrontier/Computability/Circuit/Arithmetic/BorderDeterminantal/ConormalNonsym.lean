/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.Bezout
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.Hensel
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Nonsymmetric Determinantal Critical-Flag Conormal Bound

Proves that over any characteristic-zero field, an `r × r` affine matrix pencil (`r ≥ 2`) in
`m - 1` variables (`m ≥ 3`) admits at most `conormalFlagBound r m` distinct Jacobian-nondegenerate
critical-flag zeros where the distinguished partial derivative is nonzero, by lifting each zero
to the corank-one determinantal conormal variety and applying the three-block multihomogeneous
Bézout theorem.

## Main results

* `det_corank1_dualNumber`: first-order determinant identity at corank-one matrices.
* `det_critical_flag_bound`: upper bound `K ≤ conormalFlagBound r m` on nondegenerate critical-flag
  zeros of an affine matrix pencil.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix

/-- Partial derivative commutes with multiplication by a constant polynomial `C μ`. -/
theorem pderiv_C_mul_mvPoly {R : Type*} [CommRing R] {σ : Type*}
    (μ : R) (G : MvPolynomial σ R) (i : σ) :
    MvPolynomial.pderiv i (MvPolynomial.C μ * G) =
      MvPolynomial.C μ * MvPolynomial.pderiv i G := by
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]

/-- Scaling `G` by a constant scales every equation of `critFlagSys`. -/
theorem critFlagSys_C_mul {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (μ : R) (G : MvPolynomial (Fin (m - 1)) R) (c : Fin (m - 2) → R) (j : Fin (m - 1)) :
    critFlagSys hm (MvPolynomial.C μ * G) c j =
      MvPolynomial.C μ * critFlagSys hm G c j := by
  unfold critFlagSys
  split_ifs with hj
  · rw [pderiv_C_mul_mvPoly, pderiv_C_mul_mvPoly]
    ring
  · rfl

/-- Scaling every component polynomial by `C μ` scales the Jacobian matrix by `μ`. -/
theorem polyJacobian_C_mul {R : Type*} [CommRing R] {a b : ℕ}
    (μ : R) (F : Fin a → MvPolynomial (Fin b) R) (p : Fin b → R) :
    polyJacobian (fun j ↦ MvPolynomial.C μ * F j) p = μ • polyJacobian F p := by
  ext j i
  simp only [polyJacobian, Matrix.smul_apply, smul_eq_mul]
  rw [pderiv_C_mul_mvPoly, MvPolynomial.eval_mul, MvPolynomial.eval_C]

/-- Extracting the `ε`-coefficient of `a + ε * b` in `DualNumber R`. -/
theorem dualNumber_snd_eq {R : Type*} [CommRing R] (a b : R) :
    TrivSqZeroExt.snd
      (algebraMap R (DualNumber R) a + DualNumber.eps * algebraMap R (DualNumber R) b) = b := by
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps, DualNumber.snd_eps,
    smul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, zero_add]

/-- The `ε`-coefficient of an embedded scalar is zero. -/
theorem dualNumber_snd_algebraMap {R : Type*} [CommRing R] (a : R) :
    TrivSqZeroExt.snd (algebraMap R (DualNumber R) a) = 0 := by
  simpa using dualNumber_snd_eq a (0 : R)

/-- `TrivSqZeroExt.snd` distributes over finite sums. -/
theorem dualNumber_snd_sum {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → DualNumber R) :
    TrivSqZeroExt.snd (∑ x ∈ s, f x) = ∑ x ∈ s, TrivSqZeroExt.snd (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact TrivSqZeroExt.snd_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TrivSqZeroExt.snd_add, ih]

/-- First-order directional derivative of `B.evalPoly` via `DualNumber R`. -/
theorem AffineMatrixPencil.det_evalAt_dualNumber {R : Type*} [CommRing R] {n r : ℕ}
    (B : AffineMatrixPencil R n r) (x dx : Fin n → R) :
    ((B.evalAt x).map (algebraMap R (DualNumber R)) +
        (DualNumber.eps : DualNumber R) •
          (∑ i : Fin n, dx i • B.varMat i).map (algebraMap R (DualNumber R))).det =
      algebraMap R (DualNumber R) (MvPolynomial.eval x B.evalPoly) +
        DualNumber.eps * algebraMap R (DualNumber R)
          (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i B.evalPoly) * dx i) := by
  let xD : Fin n → DualNumber R := fun i ↦
    algebraMap R (DualNumber R) (x i) + DualNumber.eps * algebraMap R (DualNumber R) (dx i)
  have hrhs := mvPoly_aeval_dualNumber B.evalPoly x dx
  change MvPolynomial.aeval xD B.evalPoly = _ at hrhs
  rw [← hrhs]
  unfold AffineMatrixPencil.evalPoly
  let φ : MvPolynomial (Fin n) R →+* DualNumber R := (MvPolynomial.aeval xD).toRingHom
  have hφ_C : ∀ c : R, φ (MvPolynomial.C c) = algebraMap R (DualNumber R) c :=
    fun c ↦ MvPolynomial.aeval_C xD c
  have hφ_X : ∀ i : Fin n, φ (MvPolynomial.X i) = xD i :=
    fun i ↦ MvPolynomial.aeval_X xD i
  have hmat : φ.mapMatrix B.toPolyMatrix =
      (B.evalAt x).map (algebraMap R (DualNumber R)) +
        (DualNumber.eps : DualNumber R) •
          (∑ i : Fin n, dx i • B.varMat i).map (algebraMap R (DualNumber R)) := by
    refine Matrix.ext fun a b ↦ ?_
    change φ (B.toPolyMatrix a b) =
      algebraMap R (DualNumber R) (B.evalAt x a b) +
        DualNumber.eps * algebraMap R (DualNumber R) ((∑ i : Fin n, dx i • B.varMat i) a b)
    have h1 : B.toPolyMatrix a b =
        MvPolynomial.C (B.constMat a b) +
          ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (B.varMat i a b) := by
      simp only [AffineMatrixPencil.toPolyMatrix, Matrix.add_apply, Matrix.map_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : B.evalAt x a b = B.constMat a b + ∑ i : Fin n, x i * B.varMat i a b := by
      simp only [AffineMatrixPencil.evalAt, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
    have h3 : (∑ i : Fin n, dx i • B.varMat i) a b = ∑ i : Fin n, dx i * B.varMat i a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, h2, h3, map_add, map_sum, map_add, map_sum, map_sum, hφ_C]
    simp only [map_mul, hφ_X, hφ_C, xD, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  rw [← hmat]
  exact (RingHom.map_det φ B.toPolyMatrix).symm

/-- In `DualNumber R`, multiplying a product of first-order factors by `ε * d₀` kills all `ε` terms
inside the product because `ε * ε = 0`. -/
theorem eps_mul_prod_dualNumber {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (a b : α → R) (d₀ : R) :
    (DualNumber.eps * algebraMap R (DualNumber R) d₀) *
        (∏ i ∈ s, (algebraMap R (DualNumber R) (a i) +
          DualNumber.eps * algebraMap R (DualNumber R) (b i))) =
      DualNumber.eps * algebraMap R (DualNumber R) (d₀ * ∏ i ∈ s, a i) := by
  induction s using Finset.cons_induction generalizing d₀ with
  | empty => simp
  | cons i₀ s hi₀ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have heps_sq : (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    calc
      (DualNumber.eps * algebraMap R (DualNumber R) d₀) *
          ((algebraMap R (DualNumber R) (a i₀) +
              DualNumber.eps * algebraMap R (DualNumber R) (b i₀)) *
            ∏ i ∈ s, (algebraMap R (DualNumber R) (a i) +
              DualNumber.eps * algebraMap R (DualNumber R) (b i)))
        = ((DualNumber.eps * algebraMap R (DualNumber R) (d₀ * a i₀)) +
            (DualNumber.eps * DualNumber.eps) *
              (algebraMap R (DualNumber R) d₀ * algebraMap R (DualNumber R) (b i₀))) *
            ∏ i ∈ s, (algebraMap R (DualNumber R) (a i) +
              DualNumber.eps * algebraMap R (DualNumber R) (b i)) := by
            rw [map_mul]; ring
      _ = (DualNumber.eps * algebraMap R (DualNumber R) (d₀ * a i₀)) *
            ∏ i ∈ s, (algebraMap R (DualNumber R) (a i) +
              DualNumber.eps * algebraMap R (DualNumber R) (b i)) := by
            rw [heps_sq, zero_mul, add_zero]
      _ = DualNumber.eps * algebraMap R (DualNumber R) ((d₀ * a i₀) * ∏ i ∈ s, a i) := ih _
      _ = DualNumber.eps * algebraMap R (DualNumber R) (d₀ * (a i₀ * ∏ i ∈ s, a i)) := by
            rw [mul_assoc]

/-- Canonical split `Fin r ≃ Fin (r - 1) ⊕ Unit` when `1 ≤ r`. -/
@[expose]
def finSplitLast {r : ℕ} (hr : 1 ≤ r) : Fin r ≃ Fin (r - 1) ⊕ Unit where
  toFun i := if h : i.val < r - 1 then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  invFun
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr () => ⟨r - 1, by omega⟩
  left_inv i := by
    by_cases h : i.val < r - 1
    · simp [h]
    · have heq : i.val = r - 1 := by omega
      simp only [dite_eq_right h]
      exact Fin.ext heq.symm
  right_inv
    | Sum.inl j => by simp [j.2]
    | Sum.inr () => by simp

/-- Extract left summand of `α ⊕ Unit` when known not to be `Sum.inr`. -/
private def unInlSumUnit {α : Type*} : (x : α ⊕ Unit) → x ≠ Sum.inr () → α
  | Sum.inl a, _ => a
  | Sum.inr (), h => False.elim (h rfl)

private theorem inl_unInlSumUnit {α : Type*} (x : α ⊕ Unit) (hx : x ≠ Sum.inr ()) :
    Sum.inl (unInlSumUnit x hx) = x := by
  cases x with
  | inl a => rfl
  | inr u => cases u; exact False.elim (hx rfl)

/-- **Corank-1 DualNumber Determinant Identity (`det_corank1_dualNumber`)**:
Over any commutative ring `R`, if `M, D` are `r × r` matrices (`1 ≤ r`) and `u, v: Fin r → R`
have last coordinate `1` and satisfy `uᵀ M = 0` and `M v = 0`, then `M.det = 0` and
`det(M + ε • D) = ε * det(B_top) * (uᵀ D v)`. -/
theorem det_corank1_dualNumber {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (M D : Matrix (Fin r) (Fin r) R)
    (u v : Fin r → R)
    (hu_last : u ⟨r - 1, by omega⟩ = 1)
    (hv_last : v ⟨r - 1, by omega⟩ = 1)
    (hu_ker : Matrix.vecMul u M = 0)
    (hv_ker : M *ᵥ v = 0) :
    let B_top : Matrix (Fin (r - 1)) (Fin (r - 1)) R :=
      Matrix.of fun a b ↦ M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    M.det = 0 ∧
      (M.map (algebraMap R (DualNumber R)) +
          (DualNumber.eps : DualNumber R) • D.map (algebraMap R (DualNumber R))).det =
        DualNumber.eps * algebraMap R (DualNumber R) (B_top.det * dotProduct u (D *ᵥ v)) := by
  intro B_top
  let e := finSplitLast hr
  let MS : Matrix (Fin (r - 1) ⊕ Unit) (Fin (r - 1) ⊕ Unit) R := M.submatrix e.symm e.symm
  let DS : Matrix (Fin (r - 1) ⊕ Unit) (Fin (r - 1) ⊕ Unit) R := D.submatrix e.symm e.symm
  let u_top : Fin (r - 1) → R := fun a ↦ u ⟨a.val, by omega⟩
  let v_top : Fin (r - 1) → R := fun b ↦ v ⟨b.val, by omega⟩
  let uS : Fin (r - 1) ⊕ Unit → R := u ∘ e.symm
  let vS : Fin (r - 1) ⊕ Unit → R := v ∘ e.symm
  have huS_eq : uS = Sum.elim u_top (fun _ ↦ 1) := by
    ext x; rcases x with a | ⟨⟩
    · rfl
    · simpa [uS, e, finSplitLast] using hu_last
  have hvS_eq : vS = Sum.elim v_top (fun _ ↦ 1) := by
    ext x; rcases x with b | ⟨⟩
    · rfl
    · simpa [vS, e, finSplitLast] using hv_last
  let EL : Matrix (Fin (r - 1) ⊕ Unit) (Fin (r - 1) ⊕ Unit) R :=
    Matrix.fromBlocks 1 0 (Matrix.of fun (_ : Unit) j ↦ u_top j) 1
  let ER : Matrix (Fin (r - 1) ⊕ Unit) (Fin (r - 1) ⊕ Unit) R :=
    Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) ↦ v_top i) 0 1
  have hEL_det : EL.det = 1 := by
    have h := @Matrix.det_fromBlocks₁₁ (Fin (r - 1)) Unit R _ _ _ _ _
      1 0 (Matrix.of fun (_ : Unit) j ↦ u_top j) 1 invertibleOne
    dsimp only [EL]
    rw [h, Matrix.det_one]
    simp
  have hER_det : ER.det = 1 := by
    have h := @Matrix.det_fromBlocks₁₁ (Fin (r - 1)) Unit R _ _ _ _ _
      1 (Matrix.of fun i (_ : Unit) ↦ v_top i) 0 1 invertibleOne
    dsimp only [ER]
    rw [h, Matrix.det_one]
    simp
  have hEL_MS : ∀ y : Fin (r - 1) ⊕ Unit, (EL * MS) (Sum.inr ()) y = 0 := by
    intro y
    have hrow : ∀ x : Fin (r - 1) ⊕ Unit, EL (Sum.inr ()) x = u (e.symm x) := by
      intro x
      change EL (Sum.inr ()) x = uS x
      rw [huS_eq]
      rcases x with a | ⟨⟩ <;> simp [EL]
    simp only [Matrix.mul_apply, hrow, MS, Matrix.submatrix_apply]
    have hsum := Equiv.sum_comp e.symm (fun i ↦ u i * M i (e.symm y))
    rw [hsum]
    exact congrFun hu_ker (e.symm y)
  have hM_det : M.det = 0 := by
    have hMS_det : MS.det = M.det := Matrix.det_submatrix_equiv_self e.symm M
    rw [← hMS_det]
    have hmul_det : (EL * MS).det = MS.det := by rw [Matrix.det_mul, hEL_det, one_mul]
    rw [← hmul_det]
    exact Matrix.det_eq_zero_of_row_eq_zero (Sum.inr ()) hEL_MS
  refine ⟨hM_det, ?_⟩
  have hEL_MS_ER : EL * MS * ER = Matrix.fromBlocks B_top 0 0 0 := by
    ext x y
    rcases x with a | ⟨⟩
    · rcases y with b | ⟨⟩
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, EL, ER, MS,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.one_apply, Matrix.zero_apply, Matrix.submatrix_apply, mul_zero, add_zero, zero_mul]
        simp [B_top, e, finSplitLast]
      · have hcol : ∀ z : Fin (r - 1) ⊕ Unit, ER z (Sum.inr ()) = v (e.symm z) := by
          intro z
          change ER z (Sum.inr ()) = vS z
          rw [hvS_eq]
          rcases z with k | ⟨⟩ <;> simp [ER]
        have hrow_a : ∀ z : Fin (r - 1) ⊕ Unit,
            (EL * MS) (Sum.inl a) z = M ⟨a.val, by omega⟩ (e.symm z) := by
          intro z
          simp [Matrix.mul_apply, Fintype.sum_sum_type, EL, MS, Matrix.one_apply, e, finSplitLast]
        simp only [Matrix.mul_apply, hrow_a, hcol, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [Equiv.sum_comp e.symm (fun k ↦ M ⟨a.val, by omega⟩ k * v k)]
        exact congrFun hv_ker ⟨a.val, by omega⟩
    · simp only [Matrix.mul_apply, hEL_MS, zero_mul, Finset.sum_const_zero]
      rcases y with b | ⟨⟩ <;> rfl
  let D' : Matrix (Fin (r - 1) ⊕ Unit) (Fin (r - 1) ⊕ Unit) R := EL * DS * ER
  have hD'_bot : D' (Sum.inr ()) (Sum.inr ()) = dotProduct u (D *ᵥ v) := by
    have hrow : ∀ x : Fin (r - 1) ⊕ Unit, EL (Sum.inr ()) x = u (e.symm x) := by
      intro x; change EL (Sum.inr ()) x = uS x; rw [huS_eq]
      rcases x with a | ⟨⟩ <;> simp [EL]
    have hcol : ∀ z : Fin (r - 1) ⊕ Unit, ER z (Sum.inr ()) = v (e.symm z) := by
      intro z; change ER z (Sum.inr ()) = vS z; rw [hvS_eq]
      rcases z with k | ⟨⟩ <;> simp [ER]
    dsimp only [D']
    simp only [Matrix.mul_apply, hrow, hcol, DS, Matrix.submatrix_apply]
    have hs1 : ∀ z : Fin (r - 1) ⊕ Unit,
        (∑ x : Fin (r - 1) ⊕ Unit, u (e.symm x) * D (e.symm x) (e.symm z)) =
        ∑ i : Fin r, u i * D i (e.symm z) :=
      fun z ↦ Equiv.sum_comp e.symm (fun i ↦ u i * D i (e.symm z))
    simp only [hs1]
    rw [Equiv.sum_comp e.symm (fun j ↦ (∑ i : Fin r, u i * D i j) * v j)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let ι : R →+* DualNumber R := algebraMap R (DualNumber R)
  let ADual : Matrix (Fin (r - 1) ⊕ Unit) (Fin (r - 1) ⊕ Unit) (DualNumber R) :=
    (Matrix.fromBlocks B_top 0 0 0).map ι + (DualNumber.eps : DualNumber R) • D'.map ι
  have hdet_eq : (M.map ι + (DualNumber.eps : DualNumber R) • D.map ι).det = ADual.det := by
    have hsub :
        ((M.map ι + (DualNumber.eps : DualNumber R) • D.map ι).submatrix e.symm e.symm).det =
        (M.map ι + (DualNumber.eps : DualNumber R) • D.map ι).det :=
      Matrix.det_submatrix_equiv_self e.symm _
    rw [← hsub]
    have hEL_D : (EL.map ι).det = 1 := by
      change (ι.mapMatrix EL).det = 1
      rw [← RingHom.map_det, hEL_det, map_one]
    have hER_D : (ER.map ι).det = 1 := by
      change (ι.mapMatrix ER).det = 1
      rw [← RingHom.map_det, hER_det, map_one]
    have hADual_eq : ADual =
        EL.map ι *
          ((M.map ι + (DualNumber.eps : DualNumber R) • D.map ι).submatrix e.symm e.symm) *
          ER.map ι := by
      have h1 : (M.map ι + (DualNumber.eps : DualNumber R) • D.map ι).submatrix e.symm e.symm =
          MS.map ι + (DualNumber.eps : DualNumber R) • DS.map ι := by
        refine Matrix.ext fun x y ↦ ?_; simp [MS, DS]
      rw [h1, Matrix.mul_add, Matrix.add_mul]
      have hmM : EL.map ι * MS.map ι * ER.map ι = (EL * MS * ER).map ι := by
        rw [← Matrix.map_mul, ← Matrix.map_mul]
      have hmD : EL.map ι * ((DualNumber.eps : DualNumber R) • DS.map ι) * ER.map ι =
          (DualNumber.eps : DualNumber R) • D'.map ι := by
        refine Matrix.ext fun x y ↦ ?_
        dsimp only [D']
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hmM, hEL_MS_ER, hmD]
    rw [hADual_eq, Matrix.det_mul, Matrix.det_mul, hEL_D, hER_D, one_mul, mul_one]
  rw [hdet_eq, Matrix.det_apply]
  have hvanish : ∀ σ : Equiv.Perm (Fin (r - 1) ⊕ Unit),
      σ (Sum.inr ()) ≠ Sum.inr () →
      Equiv.Perm.sign σ • (∏ x : Fin (r - 1) ⊕ Unit, ADual (σ x) x) = 0 := by
    intro σ hne
    suffices hp0 : (∏ x : Fin (r - 1) ⊕ Unit, ADual (σ x) x) = 0 by rw [hp0, smul_zero]
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (r - 1), σ (Sum.inr ()) = Sum.inl i₁ := by
      rcases h : σ (Sum.inr ()) with i₁ | ⟨⟩
      · exact ⟨i₁, rfl⟩
      · exact False.elim (hne h)
    have hsymm_ne : σ.symm (Sum.inr ()) ≠ Sum.inr () := by
      intro h
      apply hne
      have h' := congrArg σ h
      rw [Equiv.apply_symm_apply] at h'
      exact h'.symm
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (r - 1), σ.symm (Sum.inr ()) = Sum.inl j₁ := by
      rcases h : σ.symm (Sum.inr ()) with j₁ | ⟨⟩
      · exact ⟨j₁, rfl⟩
      · exact False.elim (hsymm_ne h)
    have hσj₁ : σ (Sum.inl j₁) = Sum.inr () := by
      rw [← hj₁, Equiv.apply_symm_apply]
    have hx_ne : (Sum.inr () : Fin (r - 1) ⊕ Unit) ≠ Sum.inl j₁ := Sum.inr_ne_inl
    let restProd : DualNumber R :=
      ∏ x ∈ (Finset.univ.erase (Sum.inr ())).erase (Sum.inl j₁), ADual (σ x) x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Sum.inr ())),
        ← Finset.mul_prod_erase (Finset.univ.erase (Sum.inr ())) _
          (Finset.mem_erase.mpr ⟨hx_ne.symm, Finset.mem_univ _⟩)]
    change ADual (σ (Sum.inr ())) (Sum.inr ()) *
        (ADual (σ (Sum.inl j₁)) (Sum.inl j₁) * restProd) = 0
    have hf1 : ADual (σ (Sum.inr ())) (Sum.inr ()) =
        DualNumber.eps * ι (D' (Sum.inl i₁) (Sum.inr ())) := by
      rw [hi₁]; simp [ADual, smul_eq_mul]
    have hf2 : ADual (σ (Sum.inl j₁)) (Sum.inl j₁) =
        DualNumber.eps * ι (D' (Sum.inr ()) (Sum.inl j₁)) := by
      rw [hσj₁]; simp [ADual, smul_eq_mul]
    rw [hf1, hf2]
    have heps_sq : (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    calc
      (DualNumber.eps * ι (D' (Sum.inl i₁) (Sum.inr ()))) *
          ((DualNumber.eps * ι (D' (Sum.inr ()) (Sum.inl j₁))) * restProd)
        = (DualNumber.eps * DualNumber.eps) *
            (ι (D' (Sum.inl i₁) (Sum.inr ())) *
              ι (D' (Sum.inr ()) (Sum.inl j₁)) * restProd) := by
          ring
      _ = 0 := by rw [heps_sq, zero_mul]
  have hsum_filter : (∑ σ : Equiv.Perm (Fin (r - 1) ⊕ Unit),
      Equiv.Perm.sign σ • ∏ x : Fin (r - 1) ⊕ Unit, ADual (σ x) x) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r - 1) ⊕ Unit) ↦
        σ (Sum.inr ()) = Sum.inr ()),
        Equiv.Perm.sign σ • ∏ x : Fin (r - 1) ⊕ Unit, ADual (σ x) x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with h
    · rfl
    · exact hvanish σ h
  rw [hsum_filter]
  have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r - 1) ⊕ Unit) ↦
        σ (Sum.inr ()) = Sum.inr ()),
        Equiv.Perm.sign σ • ∏ x : Fin (r - 1) ⊕ Unit, ADual (σ x) x) =
      ∑ τ : Equiv.Perm (Fin (r - 1)),
        Equiv.Perm.sign τ •
          ((DualNumber.eps * ι (D' (Sum.inr ()) (Sum.inr ()))) *
            ∏ i : Fin (r - 1), ADual (Sum.inl (τ i)) (Sum.inl i)) := by
    symm
    refine Finset.sum_bij (fun τ _ ↦ Equiv.Perm.sumCongr τ 1) ?_ ?_ ?_ ?_
    · intro τ _
      simp
    · intro τ₁ _ τ₂ _ heq
      ext i
      have hi : (Sum.inl (τ₁ i) : Fin (r - 1) ⊕ Unit) = Sum.inl (τ₂ i) := by
        simpa using Equiv.congr_fun heq (Sum.inl i)
      exact congrArg Fin.val (Sum.inl.inj hi)
    · intro σ hσ
      have hfix : σ (Sum.inr ()) = Sum.inr () := (Finset.mem_filter.mp hσ).2
      have hfix_symm : σ.symm (Sum.inr ()) = Sum.inr () := by
        apply σ.injective; rw [Equiv.apply_symm_apply, hfix]
      have hne_f : ∀ i : Fin (r - 1), σ (Sum.inl i) ≠ Sum.inr () :=
        fun i h ↦ Sum.inl_ne_inr (σ.injective (h.trans hfix.symm))
      have hne_g : ∀ j : Fin (r - 1), σ.symm (Sum.inl j) ≠ Sum.inr () :=
        fun j h ↦ Sum.inl_ne_inr (σ.symm.injective (h.trans hfix_symm.symm))
      let τ : Equiv.Perm (Fin (r - 1)) :=
        { toFun := fun i ↦ unInlSumUnit (σ (Sum.inl i)) (hne_f i)
          invFun := fun j ↦ unInlSumUnit (σ.symm (Sum.inl j)) (hne_g j)
          left_inv := fun i ↦ by
            apply Sum.inl.inj
            rw [inl_unInlSumUnit, inl_unInlSumUnit, Equiv.symm_apply_apply]
          right_inv := fun j ↦ by
            apply Sum.inl.inj
            rw [inl_unInlSumUnit, inl_unInlSumUnit, Equiv.apply_symm_apply] }
      refine ⟨τ, Finset.mem_univ τ, ?_⟩
      ext x
      rcases x with i | ⟨⟩
      · dsimp only [Equiv.Perm.sumCongr_apply, Sum.map, τ]
        exact inl_unInlSumUnit _ _
      · simpa using hfix.symm
    · intro τ _
      rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one]
      congr 1
      rw [Fintype.prod_sum_type]
      simp only [Fintype.univ_punit, Finset.prod_singleton, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Equiv.Perm.coe_one, id_eq]
      have hbot_entry : ADual (Sum.inr ()) (Sum.inr ()) =
          DualNumber.eps * ι (D' (Sum.inr ()) (Sum.inr ())) := by
        simp [ADual, smul_eq_mul]
      rw [hbot_entry, mul_comm]
  rw [hbij]
  have hterm_τ : ∀ τ : Equiv.Perm (Fin (r - 1)),
      (DualNumber.eps * ι (D' (Sum.inr ()) (Sum.inr ()))) *
          (∏ i : Fin (r - 1), ADual (Sum.inl (τ i)) (Sum.inl i)) =
        DualNumber.eps *
          ι (D' (Sum.inr ()) (Sum.inr ()) * ∏ i : Fin (r - 1), B_top (τ i) i) := by
    intro τ
    have had : (∏ i : Fin (r - 1), ADual (Sum.inl (τ i)) (Sum.inl i)) =
        ∏ i : Fin (r - 1), (ι (B_top (τ i) i) +
          DualNumber.eps * ι (D' (Sum.inl (τ i)) (Sum.inl i))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [ADual, smul_eq_mul]
    rw [had]
    exact eps_mul_prod_dualNumber Finset.univ
      (fun i ↦ B_top (τ i) i) (fun i ↦ D' (Sum.inl (τ i)) (Sum.inl i))
      (D' (Sum.inr ()) (Sum.inr ()))
  simp only [hterm_τ]
  rw [hD'_bot, mul_comm (B_top.det), Matrix.det_apply, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, mul_neg, map_neg, mul_neg]

/-- Associativity of matrix-matrix and matrix-vector multiplication. -/
theorem mul_mulVec_eq {R : Type*} [CommRing R] {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b) (Fin c) R) (v : Fin c → R) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- Over a field `F`, any singular square matrix (`M.det = 0`) admits a nonzero right kernel
vector `v ≠ 0` with `M *ᵥ v = 0`. -/
theorem exists_nonzero_mulVec_eq_zero_of_det_eq_zero {F : Type*} [Field F] {r : ℕ}
    {M : Matrix (Fin r) (Fin r) F} (hdet : M.det = 0) :
    ∃ v : Fin r → F, v ≠ 0 ∧ M *ᵥ v = 0 := by
  classical
  by_contra hall
  push Not at hall
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hv_ne
    exact hall v hv_ne hv
  have hsurj : Function.Surjective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose invCol hinvCol using fun j : Fin r ↦ hsurj (Pi.single j (1 : F))
  let R_inv : Matrix (Fin r) (Fin r) F := Matrix.of fun i j ↦ invCol j i
  have hmul : M * R_inv = 1 := by
    ext i j
    have hj := congrFun (hinvCol j) i
    change (M *ᵥ invCol j) i = (Pi.single j (1 : F) : Fin r → F) i at hj
    simp only [R_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [show (∑ x : Fin r, M i x * invCol j x) = (M *ᵥ invCol j) i from rfl,
        hj, Pi.single_apply, eq_comm]
  have hdet1 : (M * R_inv).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at hdet1
  exact zero_ne_one hdet1

/-- Over a field `F` of characteristic zero, given finitely many nonzero vectors `w α ∈ F^r`,
there exists `ξ ∈ F^r` having nonzero dot product with every `w α` simultaneously. -/
theorem exists_vec_dotProduct_ne_zero_all {F : Type*} [Field F] [CharZero F] {M_cnt r : ℕ}
    (w : Fin M_cnt → Fin r → F) (hw : ∀ α : Fin M_cnt, w α ≠ 0) :
    ∃ ξ : Fin r → F, ∀ α : Fin M_cnt, dotProduct ξ (w α) ≠ 0 := by
  classical
  let polyOf : Fin M_cnt → Polynomial F := fun α ↦
    ∑ j : Fin r, Polynomial.monomial j.val (w α j)
  have hpoly_nz : ∀ α : Fin M_cnt, polyOf α ≠ 0 := by
    intro α h0
    apply hw α
    ext j
    have hc := congrArg (fun P : Polynomial F ↦ P.coeff j.val) h0
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using hc
    · intro k _ hkj
      have hval : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
      simp [hval]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  let badSet : Finset F := Finset.univ.biUnion fun α : Fin M_cnt ↦ (polyOf α).roots.toFinset
  let candSet : Finset F := (Finset.range (badSet.card + 1)).image fun m : ℕ ↦ ((m : ℕ) : F)
  have hcand_card : candSet.card = badSet.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨z, hz_cand, hz_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : badSet.card < candSet.card)
  refine ⟨fun j ↦ z ^ j.val, fun α hdot ↦ hz_not_bad ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨α, Finset.mem_univ α, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_nz α), Polynomial.IsRoot]
  simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [← hdot]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Any nonzero vector `ξ: Fin r → F` (`1 ≤ r`) over a field `F` is the last row of an invertible
`r × r` matrix `R_mat`. -/
theorem exists_invertible_lastRow_eq {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (ξ : Fin r → F) (hξ : ξ ≠ 0) :
    ∃ R_mat : Matrix (Fin r) (Fin r) F,
      R_mat.det ≠ 0 ∧ ∀ j : Fin r, R_mat ⟨r - 1, by omega⟩ j = ξ j := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, ξ i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ (funext hall)
  let last : Fin r := ⟨r - 1, by omega⟩
  let σ : Equiv.Perm (Fin r) := Equiv.swap i₀ last
  let R_mat : Matrix (Fin r) (Fin r) F := Matrix.of fun i j ↦
    if i = last then ξ j else if j = σ i then 1 else 0
  let Q_σ : Matrix (Fin r) (Fin r) F := Matrix.of fun j k ↦
    if j = σ k then 1 else 0
  have hQ_sq : Q_σ * Q_σ = 1 := by
    ext a b
    simp only [Q_σ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ b)]
    · simp [σ, Equiv.swap_apply_self]
    · intro k _ hk
      have hne : k ≠ σ b := hk
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hRQ_det : ((R_mat * Q_σ).transpose).det = ξ i₀ := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      have hdiag_last : (R_mat * Q_σ).transpose last last = ξ i₀ := by
        simp only [Matrix.transpose_apply, Matrix.mul_apply, R_mat, Q_σ, Matrix.of_apply,
          ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · have hswap : σ last = i₀ := Equiv.swap_apply_right i₀ last
          simp [hswap]
        · intro j _ hj
          have hswap : σ last = i₀ := Equiv.swap_apply_right i₀ last
          simp [hswap, hj]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
      have hdiag_other : ∏ i ∈ Finset.univ.erase last, (R_mat * Q_σ).transpose i i = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        simp only [Matrix.transpose_apply, Matrix.mul_apply, R_mat, Q_σ, Matrix.of_apply, hne,
          ↓reduceIte]
        rw [Finset.sum_eq_single (σ i)]
        · simp
        · intro j _ hj; simp [hj]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hdiag_last, hdiag_other, mul_one]
    · intro a b hlt
      have hval : b.val < a.val := hlt
      have hb_ne_last : b ≠ last := by
        intro hb; subst hb; dsimp [last] at hval; omega
      have hb_ne_a : σ b ≠ σ a := fun h ↦ (ne_of_lt hlt) (σ.injective h)
      simp only [Matrix.transpose_apply, Matrix.mul_apply, R_mat, Q_σ, Matrix.of_apply,
        hb_ne_last, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = σ b
      · subst hj; simp [hb_ne_a]
      · simp [hj]
  have hR_det_nz : R_mat.det ≠ 0 := by
    intro h0
    rw [Matrix.det_transpose, Matrix.det_mul, h0, zero_mul] at hRQ_det
    exact hi₀ hRQ_det.symm
  exact ⟨R_mat, hR_det_nz, fun j ↦ by simp [R_mat, last]⟩

/-- **Unconditional Nonsymmetric Determinantal Critical-Flag Conormal Bound
(`det_critical_flag_bound`)**:
Over any field `F` of characteristic zero (`m ≥ 3`, `r ≥ 2`), for any
`B: AffineMatrixPencil F (m - 1) r` and polar scalars `c: Fin (m - 2) → F`, any `K` pairwise
distinct points `y: Fin K → Fin (m - 1) → F` at which `critFlagSys hm B.evalPoly c` vanishes
with `(∂_{m-2} B.evalPoly)(y α) ≠ 0` and invertible critical-flag Jacobian satisfy
`K ≤ conormalFlagBound r m`. -/
theorem det_critical_flag_bound {F : Type*} [Field F] [CharZero F] {m r K : ℕ}
    (hm : 3 ≤ m) (hr : 2 ≤ r)
    (B : AffineMatrixPencil F (m - 1) r)
    (c : Fin (m - 2) → F)
    (y : Fin K → Fin (m - 1) → F)
    (hy_inj : Function.Injective y)
    (hy_root : ∀ (α : Fin K) (j : Fin (m - 1)),
      MvPolynomial.eval (y α) (critFlagSys hm B.evalPoly c j) = 0)
    (hy_pderiv : ∀ α : Fin K,
      MvPolynomial.eval (y α) (MvPolynomial.pderiv ⟨m - 2, by omega⟩ B.evalPoly) ≠ 0)
    (hy_jac : ∀ α : Fin K, (polyJacobian (critFlagSys hm B.evalPoly c) (y α)).det ≠ 0) :
    K ≤ conormalFlagBound r m := by
  classical
  by_cases hK0 : K = 0
  · subst hK0; exact Nat.zero_le _
  have hr1 : 1 ≤ r := by omega
  let lastM : Fin (m - 1) := ⟨m - 2, by omega⟩
  let lastR : Fin r := ⟨r - 1, by omega⟩
  have hdet0 : ∀ α : Fin K, (B.evalAt (y α)).det = 0 := by
    intro α
    rw [B.evalAt_det]
    have hlast := hy_root α lastM
    simpa [critFlagSys, lastM] using hlast
  choose v₀ hv₀ using fun α : Fin K ↦
    exists_nonzero_mulVec_eq_zero_of_det_eq_zero (hdet0 α)
  choose u₀ hu₀ using fun α : Fin K ↦
    exists_nonzero_mulVec_eq_zero_of_det_eq_zero
      (by rw [Matrix.det_transpose]; exact hdet0 α : (B.evalAt (y α)).transpose.det = 0)
  let uvVec : Fin (K + K) → Fin r → F := fun s ↦
    if hs : s.val < K then u₀ ⟨s.val, hs⟩ else v₀ ⟨s.val - K, by omega⟩
  have huv_nz : ∀ s : Fin (K + K), uvVec s ≠ 0 := by
    intro s; dsimp only [uvVec]; split_ifs with hs
    · exact (hu₀ ⟨s.val, hs⟩).1
    · exact (hv₀ ⟨s.val - K, by omega⟩).1
  obtain ⟨ξ, hξ⟩ := exists_vec_dotProduct_ne_zero_all uvVec huv_nz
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
  let vRaw : Fin K → Fin r → F := fun α ↦ R_mat *ᵥ v₀ α
  have huRaw_last : ∀ α : Fin K, uRaw α lastR ≠ 0 := by
    intro α
    have h := hξ ⟨α.val, by omega⟩
    simp only [uvVec, α.2, ↓reduceDIte] at h
    have heq_dot : uRaw α lastR = dotProduct ξ (u₀ α) := by
      dsimp only [uRaw, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hR_last j]
    rw [heq_dot]; exact h
  have hvRaw_last : ∀ α : Fin K, vRaw α lastR ≠ 0 := by
    intro α
    have h := hξ ⟨K + α.val, by omega⟩
    have hnot : ¬ K + α.val < K := by omega
    have hsub : K + α.val - K = α.val := by omega
    simp only [uvVec, hnot, ↓reduceDIte, hsub] at h
    have heq_dot : vRaw α lastR = dotProduct ξ (v₀ α) := by
      dsimp only [vRaw, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hR_last j]
    rw [heq_dot]; exact h
  let uNorm : Fin K → Fin r → F := fun α ↦ (uRaw α lastR)⁻¹ • uRaw α
  let vNorm : Fin K → Fin r → F := fun α ↦ (vRaw α lastR)⁻¹ • vRaw α
  have huNorm_last : ∀ α : Fin K, uNorm α lastR = 1 := fun α ↦
    inv_mul_cancel₀ (huRaw_last α)
  have hvNorm_last : ∀ α : Fin K, vNorm α lastR = 1 := fun α ↦
    inv_mul_cancel₀ (hvRaw_last α)
  have huNorm_ker : ∀ α : Fin K, Matrix.vecMul (uNorm α) (B'.evalAt (y α)) = 0 := by
    intro α
    rw [← Matrix.mulVec_transpose]
    dsimp only [uNorm, uRaw, B']
    rw [B.evalAt_congrSym P, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.mulVec_smul]
    have h0_vec : (P.transpose * (B.evalAt (y α)).transpose * P) *ᵥ (R_mat *ᵥ u₀ α) = 0 := by
      calc
        (P.transpose * (B.evalAt (y α)).transpose * P) *ᵥ (R_mat *ᵥ u₀ α)
          = (P.transpose * (B.evalAt (y α)).transpose) *ᵥ (P *ᵥ (R_mat *ᵥ u₀ α)) :=
            mul_mulVec_eq (P.transpose * (B.evalAt (y α)).transpose) P (R_mat *ᵥ u₀ α)
        _ = (P.transpose * (B.evalAt (y α)).transpose) *ᵥ ((P * R_mat) *ᵥ u₀ α) :=
            congrArg ((P.transpose * (B.evalAt (y α)).transpose) *ᵥ ·)
              (mul_mulVec_eq P R_mat (u₀ α)).symm
        _ = (P.transpose * (B.evalAt (y α)).transpose) *ᵥ u₀ α := by rw [hPR, Matrix.one_mulVec]
        _ = P.transpose *ᵥ ((B.evalAt (y α)).transpose *ᵥ u₀ α) :=
            mul_mulVec_eq P.transpose (B.evalAt (y α)).transpose (u₀ α)
        _ = 0 := by rw [(hu₀ α).2, Matrix.mulVec_zero]
    rw [h0_vec, smul_zero]
  have hvNorm_ker : ∀ α : Fin K, B'.evalAt (y α) *ᵥ vNorm α = 0 := by
    intro α
    dsimp only [vNorm, vRaw, B']
    rw [B.evalAt_congrSym P, Matrix.mulVec_smul]
    have h0_vec : (P.transpose * B.evalAt (y α) * P) *ᵥ (R_mat *ᵥ v₀ α) = 0 := by
      calc
        (P.transpose * B.evalAt (y α) * P) *ᵥ (R_mat *ᵥ v₀ α)
          = (P.transpose * B.evalAt (y α)) *ᵥ (P *ᵥ (R_mat *ᵥ v₀ α)) :=
            mul_mulVec_eq (P.transpose * B.evalAt (y α)) P (R_mat *ᵥ v₀ α)
        _ = (P.transpose * B.evalAt (y α)) *ᵥ ((P * R_mat) *ᵥ v₀ α) :=
            congrArg ((P.transpose * B.evalAt (y α)) *ᵥ ·)
              (mul_mulVec_eq P R_mat (v₀ α)).symm
        _ = (P.transpose * B.evalAt (y α)) *ᵥ v₀ α := by rw [hPR, Matrix.one_mulVec]
        _ = P.transpose *ᵥ (B.evalAt (y α) *ᵥ v₀ α) :=
            mul_mulVec_eq P.transpose (B.evalAt (y α)) (v₀ α)
        _ = 0 := by rw [(hv₀ α).2, Matrix.mulVec_zero]
    rw [h0_vec, smul_zero]
  let B_top : Fin K → Matrix (Fin (r - 1)) (Fin (r - 1)) F := fun α ↦
    Matrix.of fun a b ↦ B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hjac_dir : ∀ (α : Fin K) (i : Fin (m - 1)),
      MvPolynomial.eval (y α) (MvPolynomial.pderiv i B'.evalPoly) =
        (B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ vNorm α) := by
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
      (uNorm α) (vNorm α) (huNorm_last α) (hvNorm_last α) (huNorm_ker α) (hvNorm_ker α)).2
    have heq_snd := congrArg TrivSqZeroExt.snd (h1.symm.trans h2)
    rw [dualNumber_snd_eq] at heq_snd
    have hrhs_snd : TrivSqZeroExt.snd
        (DualNumber.eps * algebraMap F (DualNumber F)
          ((B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ vNorm α))) =
        (B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ vNorm α) := by
      simpa using dualNumber_snd_eq (0 : F)
        ((B_top α).det * dotProduct (uNorm α) (B'.varMat i *ᵥ vNorm α))
    exact heq_snd.trans hrhs_snd
  have hBtop_det : ∀ α : Fin K, (B_top α).det ≠ 0 := by
    intro α h0
    have hp := hy_pderiv' α
    rw [hjac_dir α lastM, h0, zero_mul] at hp
    exact hp rfl
  let polarMat : Fin (m - 2) → Matrix (Fin r) (Fin r) F := fun t ↦
    B'.varMat ⟨t.val, by omega⟩ - c t • B'.varMat lastM
  have hpolar_zero : ∀ (α : Fin K) (t : Fin (m - 2)),
      dotProduct (uNorm α) (polarMat t *ᵥ vNorm α) = 0 := by
    intro α t
    have hrt := hy_root' α ⟨t.val, by omega⟩
    simp only [critFlagSys, t.2, ↓reduceDIte, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
      MvPolynomial.eval_C] at hrt
    rw [hjac_dir α ⟨t.val, by omega⟩, hjac_dir α lastM] at hrt
    have hcomb : (B_top α).det * dotProduct (uNorm α) (polarMat t *ᵥ vNorm α) = 0 := by
      dsimp only [polarMat]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      calc
        (B_top α).det *
            (dotProduct (uNorm α) (B'.varMat ⟨t.val, by omega⟩ *ᵥ vNorm α) -
              c t * dotProduct (uNorm α) (B'.varMat lastM *ᵥ vNorm α))
          = (B_top α).det * dotProduct (uNorm α) (B'.varMat ⟨t.val, by omega⟩ *ᵥ vNorm α) -
              c t * ((B_top α).det * dotProduct (uNorm α) (B'.varMat lastM *ᵥ vNorm α)) := by
            ring
        _ = 0 := hrt
    exact (mul_eq_zero.mp hcomb).resolve_left (hBtop_det α)
  let D := (m - 1) + (r - 1) + (r - 1)
  let blk : Fin D → Fin 3 := fun i ↦
    if i.val < m - 1 then 0 else if i.val < (m - 1) + (r - 1) then 1 else 2
  let yVar : Fin (m - 1) → MvPolynomial (Fin D) F := fun i ↦
    MvPolynomial.X ⟨i.val, by omega⟩
  let uVar : Fin r → MvPolynomial (Fin D) F := fun a ↦
    if ha : a.val < r - 1 then MvPolynomial.X ⟨(m - 1) + a.val, by omega⟩ else 1
  let vVar : Fin r → MvPolynomial (Fin D) F := fun b ↦
    if hb : b.val < r - 1 then MvPolynomial.X ⟨(m - 1) + (r - 1) + b.val, by omega⟩ else 1
  let matPoly : Fin r → Fin r → MvPolynomial (Fin D) F := fun a b ↦
    MvPolynomial.C (B'.constMat a b) +
      ∑ i : Fin (m - 1), MvPolynomial.C (B'.varMat i a b) * yVar i
  let S : Fin D → MvPolynomial (Fin D) F := fun j ↦
    if hj1 : j.val < r then
      ∑ a : Fin r, uVar a * matPoly a ⟨j.val, hj1⟩
    else if hj2 : j.val < r + (r - 1) then
      ∑ b : Fin r, matPoly ⟨j.val - r, by omega⟩ b * vVar b
    else
      ∑ a : Fin r, ∑ b : Fin r,
        MvPolynomial.C (polarMat ⟨j.val - (r + (r - 1)), by omega⟩ a b) * (uVar a * vVar b)
  have hyVar_deg : ∀ i : Fin (m - 1), HasBlockDegLE blk (Pi.single 0 1) (yVar i) := by
    intro i
    have hX := hasBlockDegLE_X (R := F) blk ⟨i.val, by omega⟩
    have hbl : blk ⟨i.val, by omega⟩ = 0 := by simp [blk, i.2]
    rwa [hbl] at hX
  have huVar_deg : ∀ a : Fin r, HasBlockDegLE blk (Pi.single 1 1) (uVar a) := by
    intro a; dsimp only [uVar]; split_ifs with ha
    · have hX := hasBlockDegLE_X (R := F) blk ⟨(m - 1) + a.val, by omega⟩
      have hbl : blk ⟨(m - 1) + a.val, by omega⟩ = 1 := by
        dsimp only [blk]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rwa [hbl] at hX
    · exact hasBlockDegLE_one blk _
  have hvVar_deg : ∀ b : Fin r, HasBlockDegLE blk (Pi.single 2 1) (vVar b) := by
    intro b; dsimp only [vVar]; split_ifs with hb
    · have hX := hasBlockDegLE_X (R := F) blk ⟨(m - 1) + (r - 1) + b.val, by omega⟩
      have hbl : blk ⟨(m - 1) + (r - 1) + b.val, by omega⟩ = 2 := by
        dsimp only [blk]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rwa [hbl] at hX
    · exact hasBlockDegLE_one blk _
  have hmat_deg : ∀ a b : Fin r, HasBlockDegLE blk (Pi.single 0 1) (matPoly a b) := by
    intro a b
    refine hasBlockDegLE_add (hasBlockDegLE_C blk _ _) ?_
    exact hasBlockDegLE_sum Finset.univ _ fun i _ ↦ hasBlockDegLE_C_mul _ (hyVar_deg i)
  have hS_deg : ∀ j : Fin D,
      HasBlockDegLE blk
        (if j.val < r then
          (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1
         else if j.val < r + (r - 1) then
          (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) + Pi.single (2 : Fin 3) 1
         else
          (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) + Pi.single (2 : Fin 3) 1)
        (S j) := by
    intro j
    by_cases hj1 : j.val < r
    · simp only [S, hj1, ↓reduceDIte, ↓reduceIte]
      refine hasBlockDegLE_sum Finset.univ _ fun a _ ↦ ?_
      rw [add_comm]
      exact hasBlockDegLE_mul (huVar_deg a) (hmat_deg a ⟨j.val, hj1⟩)
    · by_cases hj2 : j.val < r + (r - 1)
      · simp only [S, hj1, hj2, ↓reduceDIte, ↓reduceIte]
        exact hasBlockDegLE_sum Finset.univ _ fun b _ ↦
          hasBlockDegLE_mul (hmat_deg _ b) (hvVar_deg b)
      · simp only [S, hj1, hj2, ↓reduceDIte, ↓reduceIte]
        refine hasBlockDegLE_sum Finset.univ _ fun a _ ↦ ?_
        exact hasBlockDegLE_sum Finset.univ _ fun b _ ↦
          hasBlockDegLE_C_mul _ (hasBlockDegLE_mul (huVar_deg a) (hvVar_deg b))
  let pts : Fin K → Fin D → F := fun α idx ↦
    if h1 : idx.val < m - 1 then
      y α ⟨idx.val, h1⟩
    else if h2 : idx.val < (m - 1) + (r - 1) then
      uNorm α ⟨idx.val - (m - 1), by omega⟩
    else
      vNorm α ⟨idx.val - ((m - 1) + (r - 1)), by omega⟩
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
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; ext; dsimp only; omega
    · have ha_eq : a = lastR := Fin.ext (by dsimp [lastR]; omega)
      rw [ha_eq, map_one, huNorm_last α]
  have heval_vVar : ∀ (α : Fin K) (b : Fin r), MvPolynomial.eval (pts α) (vVar b) = vNorm α b := by
    intro α b; dsimp only [vVar]; split_ifs with hb
    · rw [MvPolynomial.eval_X]
      dsimp only [pts]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; ext; dsimp only; omega
    · have hb_eq : b = lastR := Fin.ext (by dsimp [lastR]; omega)
      rw [hb_eq, map_one, hvNorm_last α]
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
    by_cases hj1 : j.val < r
    · simp only [S, hj1, ↓reduceDIte, map_sum, map_mul, heval_uVar, heval_mat]
      exact congrFun (huNorm_ker α) ⟨j.val, hj1⟩
    · by_cases hj2 : j.val < r + (r - 1)
      · simp only [S, hj1, hj2, ↓reduceDIte, map_sum, map_mul, heval_vVar, heval_mat]
        exact congrFun (hvNorm_ker α) ⟨j.val - r, by omega⟩
      · simp only [S, hj1, hj2, ↓reduceDIte, map_sum, map_mul, MvPolynomial.eval_C,
          heval_uVar, heval_vVar]
        have hp := hpolar_zero α ⟨j.val - (r + (r - 1)), by omega⟩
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
    let δv : Fin (r - 1) → F := fun b ↦ δz ⟨(m - 1) + (r - 1) + b.val, by omega⟩
    let yD : Fin (m - 1) → DualNumber F := fun i ↦ ι (y α i) + DualNumber.eps * ι (δy i)
    let uD : Fin r → DualNumber F := fun a ↦ MvPolynomial.aeval zD (uVar a)
    let vD : Fin r → DualNumber F := fun b ↦ MvPolynomial.aeval zD (vVar b)
    let BD : AffineMatrixPencil (DualNumber F) (m - 1) r := B'.map ι
    let MD : Matrix (Fin r) (Fin r) (DualNumber F) := BD.evalAt yD
    have huD_last : uD lastR = 1 := by
      dsimp only [uD, uVar, lastR]; rw [dite_eq_right (by omega), map_one]
    have hvD_last : vD lastR = 1 := by
      dsimp only [vD, vVar, lastR]; rw [dite_eq_right (by omega), map_one]
    have hmatD : ∀ a b : Fin r, MvPolynomial.aeval zD (matPoly a b) = MD a b := by
      intro a b
      simp only [matPoly, yVar, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MD, BD, AffineMatrixPencil.evalAt, AffineMatrixPencil.map,
        Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hz_i : zD ⟨i.val, by omega⟩ = yD i := by simp [zD, yD, pts, i.2, δy]
      rw [hz_i, mul_comm]
    have huD_ker : Matrix.vecMul uD MD = 0 := by
      funext b
      have hj := hS_dual ⟨b.val, by omega⟩
      simp only [S, b.2, ↓reduceDIte, map_sum, map_mul, hmatD] at hj
      exact hj
    have hvD_top : ∀ a : Fin r, a.val < r - 1 → (MD *ᵥ vD) a = 0 := by
      intro a ha
      have hj := hS_dual ⟨r + a.val, by omega⟩
      have h1 : ¬ r + a.val < r := by omega
      have h2 : r + a.val < r + (r - 1) := by omega
      have hsub : r + a.val - r = a.val := by omega
      simp only [S, h1, h2, ↓reduceDIte, hsub, map_sum, map_mul, hmatD] at hj
      exact hj
    have hvD_ker : MD *ᵥ vD = 0 := by
      funext a
      by_cases ha : a.val < r - 1
      · exact hvD_top a ha
      · have ha_eq : a = lastR := Fin.ext (by dsimp [lastR]; omega)
        subst ha_eq
        have hassoc_dot : dotProduct uD (MD *ᵥ vD) = dotProduct (Matrix.vecMul uD MD) vD := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hcomb : dotProduct uD (MD *ᵥ vD) = 0 := by
          rw [hassoc_dot, huD_ker, zero_dotProduct]
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastR)] at hcomb
        have herase0 : (∑ x ∈ Finset.univ.erase lastR, uD x * (MD *ᵥ vD) x) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x ≠ lastR := (Finset.mem_erase.mp hx).1
          have hlt : x.val < r - 1 := by
            by_contra hge; apply hne; ext; dsimp [lastR]; omega
          rw [hvD_top x hlt, mul_zero]
        rw [herase0, add_zero, huD_last, one_mul] at hcomb
        exact hcomb
    have hpolarD : ∀ t : Fin (m - 2),
        dotProduct uD (((polarMat t).map ι) *ᵥ vD) = 0 := by
      intro t
      have hj := hS_dual ⟨r + (r - 1) + t.val, by omega⟩
      have h1 : ¬ r + (r - 1) + t.val < r := by omega
      have h2 : ¬ r + (r - 1) + t.val < r + (r - 1) := by omega
      have hsub : r + (r - 1) + t.val - (r + (r - 1)) = t.val := by omega
      simp only [S, h1, h2, ↓reduceDIte, hsub, map_sum, map_mul, MvPolynomial.aeval_C] at hj
      change (∑ a : Fin r, ∑ b : Fin r, ι (polarMat t a b) * (uD a * vD b)) = 0 at hj
      rw [← hj]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hMD_det0 : MD.det = 0 :=
      (det_corank1_dualNumber hr1 MD 0 uD vD huD_last hvD_last huD_ker hvD_ker).1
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
            dotProduct uD (((B'.varMat i).map ι) *ᵥ vD) := by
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
        uD vD huD_last hvD_last huD_ker hvD_ker).2
      have hsnd := congrArg TrivSqZeroExt.snd (h1.symm.trans h2)
      rw [dualNumber_snd_eq] at hsnd
      have hrhs_s := dualNumber_snd_eq (0 : DualNumber F)
        ((Matrix.of fun a b : Fin (r - 1) ↦ MD ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det *
          dotProduct uD (((B'.varMat i).map ι) *ᵥ vD))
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
        have hpol_eq : detTopD * dotProduct uD (((B'.varMat j).map ι) *ᵥ vD) -
            ι (c ⟨j.val, hj⟩) * (detTopD * dotProduct uD (((B'.varMat lastM).map ι) *ᵥ vD)) =
            detTopD * dotProduct uD (((polarMat ⟨j.val, hj⟩).map ι) *ᵥ vD) := by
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
    have hBtopT_unit : IsUnit (B_top α).transpose.det := by
      rw [Matrix.det_transpose]; exact hBtop_unit
    have hδu_zero : δu = 0 := by
      have hmul0 : (B_top α).transpose *ᵥ δu = 0 := by
        funext b
        have hb := congrFun huD_ker ⟨b.val, by omega⟩
        rw [hMD_const] at hb
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hb
        have hsnd := congrArg TrivSqZeroExt.snd hb
        rw [TrivSqZeroExt.snd_zero, dualNumber_snd_sum] at hsnd
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastR)] at hsnd
        have hlast_snd :
            TrivSqZeroExt.snd (uD lastR * ι (B'.evalAt (y α) lastR ⟨b.val, by omega⟩)) = 0 := by
          rw [huD_last, one_mul]; exact dualNumber_snd_algebraMap _
        rw [hlast_snd, zero_add] at hsnd
        rw [Pi.zero_apply, ← hsnd]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B_top, Matrix.of_apply]
        refine Finset.sum_bij (fun (a : Fin (r - 1)) _ ↦ (⟨a.val, by have := a.2; omega⟩ : Fin r))
          ?_ ?_ ?_ ?_
        · intro a _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h; have hv := congrArg Fin.val h; dsimp [lastR] at hv; omega
        · intro a₁ _ a₂ _ heq
          exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
        · intro x hx
          have hne : x ≠ lastR := (Finset.mem_erase.mp hx).1
          have hlt : x.val < r - 1 := by
            by_contra hge; apply hne; ext; dsimp [lastR]; omega
          exact ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro a _
          have hu_a : uD ⟨a.val, by omega⟩ =
              ι (uNorm α ⟨a.val, by omega⟩) + DualNumber.eps * ι (δu a) := by
            dsimp only [uD, uVar]
            rw [dite_eq_left a.2, MvPolynomial.aeval_X]
            dsimp only [zD, pts, δu]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            have hsub : (m - 1) + a.val - (m - 1) = a.val := by omega
            simp [hsub]
          rw [hu_a]
          have hmul_eq : (ι (uNorm α ⟨a.val, by omega⟩) + DualNumber.eps * ι (δu a)) *
              ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
              ι (uNorm α ⟨a.val, by omega⟩ *
                  B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) +
                DualNumber.eps *
                  ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * δu a) := by
            rw [map_mul, map_mul]; ring
          rw [hmul_eq, dualNumber_snd_eq]
      calc
        δu = 1 *ᵥ δu := (Matrix.one_mulVec δu).symm
        _ = ((B_top α).transpose⁻¹ * (B_top α).transpose) *ᵥ δu := by
            rw [Matrix.nonsing_inv_mul _ hBtopT_unit]
        _ = (B_top α).transpose⁻¹ *ᵥ ((B_top α).transpose *ᵥ δu) :=
            mul_mulVec_eq (B_top α).transpose⁻¹ (B_top α).transpose δu
        _ = (B_top α).transpose⁻¹ *ᵥ 0 := by rw [hmul0]
        _ = 0 := Matrix.mulVec_zero _
    have hδv_zero : δv = 0 := by
      have hmul0 : (B_top α) *ᵥ δv = 0 := by
        funext a
        have ha := hvD_top ⟨a.val, by omega⟩ a.2
        rw [hMD_const] at ha
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at ha
        have hsnd := congrArg TrivSqZeroExt.snd ha
        rw [TrivSqZeroExt.snd_zero, dualNumber_snd_sum] at hsnd
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastR)] at hsnd
        have hlast_snd :
            TrivSqZeroExt.snd (ι (B'.evalAt (y α) ⟨a.val, by omega⟩ lastR) * vD lastR) = 0 := by
          rw [hvD_last, mul_one]; exact dualNumber_snd_algebraMap _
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
          have hv_b : vD ⟨b.val, by omega⟩ =
              ι (vNorm α ⟨b.val, by omega⟩) + DualNumber.eps * ι (δv b) := by
            dsimp only [vD, vVar]
            rw [dite_eq_left b.2, MvPolynomial.aeval_X]
            dsimp only [zD, pts, δv]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            have hsub : (m - 1) + (r - 1) + b.val - ((m - 1) + (r - 1)) = b.val := by omega
            simp [hsub]
          rw [hv_b]
          have hmul_eq : ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) *
              (ι (vNorm α ⟨b.val, by omega⟩) + DualNumber.eps * ι (δv b)) =
              ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
                  vNorm α ⟨b.val, by omega⟩) +
                DualNumber.eps *
                  ι (B'.evalAt (y α) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * δv b) := by
            rw [map_mul, map_mul]; ring
          rw [hmul_eq, dualNumber_snd_eq]
      calc
        δv = 1 *ᵥ δv := (Matrix.one_mulVec δv).symm
        _ = ((B_top α)⁻¹ * (B_top α)) *ᵥ δv := by rw [Matrix.nonsing_inv_mul _ hBtop_unit]
        _ = (B_top α)⁻¹ *ᵥ ((B_top α) *ᵥ δv) := mul_mulVec_eq (B_top α)⁻¹ (B_top α) δv
        _ = (B_top α)⁻¹ *ᵥ 0 := by rw [hmul0]
        _ = 0 := Matrix.mulVec_zero _
    apply hδz_ne
    ext idx
    by_cases h1 : idx.val < m - 1
    · exact congrFun hδy_zero ⟨idx.val, h1⟩
    · by_cases h2 : idx.val < (m - 1) + (r - 1)
      · have hu := congrFun hδu_zero ⟨idx.val - (m - 1), by omega⟩
        dsimp only [δu] at hu
        have hidx : (⟨(m - 1) + (idx.val - (m - 1)), by omega⟩ : Fin D) = idx :=
          Fin.ext (by dsimp only; omega)
        rwa [hidx] at hu
      · have hv := congrFun hδv_zero ⟨idx.val - ((m - 1) + (r - 1)), by omega⟩
        dsimp only [δv] at hv
        have hidx :
            (⟨(m - 1) + (r - 1) + (idx.val - ((m - 1) + (r - 1))), by omega⟩ : Fin D) = idx :=
          Fin.ext (by dsimp only; omega)
        rwa [hidx] at hv
  exact bezout_three_block_nonsym (by omega : 2 ≤ m) hr S hS_deg pts hpts_inj hpts_root hpts_jac

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
